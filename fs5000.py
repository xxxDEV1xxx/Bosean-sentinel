#!/usr/bin/env python3
"""
fs5000.py  —  Bosean FS-5000 All-In-One
============================================================
Single script. Does everything:

  1. EXTRACT   — pull all data from device over USB
  2. DECODE    — parse binary protocol, reconstruct real timestamps
  3. REPORT    — write interactive HTML graph of historical data
  4. MONITOR   — live-stream to a second HTML graph (auto-refreshes in browser)
                 with spike detection and event logging
  5. BROADCAST — optional YouTube Live broadcast via --stream-key

Data flow:
  FS-5000 LCD == FS-5000 USB serial output (~1 line per 0.6s)
    → Python serial read loop → parse → append row to live_TIMESTAMP.csv
    → Browser fetches /csv every 500ms → slices new rows → chart redraws

Usage:
  python fs5000.py                        # auto-detect port, full run
  python fs5000.py --port COM3            # specify port
  python fs5000.py --load-dir .           # skip extraction, load existing .bin files
  python fs5000.py --no-extract           # skip extraction, go straight to monitor
  python fs5000.py --report-only          # historical report only, no live
  python fs5000.py --spike-threshold 0.01 # alert above N uSv/h (default 0.01)
  python fs5000.py --out C:\\logs         # output directory
  python fs5000.py --stream-key KEY       # enable YouTube Live broadcast button
  python fs5000.py --extraction-time 2026-06-25T20:27:32Z  # re-analysis anchor

Requirements:
  pip install pyserial
  ffmpeg on PATH (only needed for --stream-key)

Files written to --out directory:
  fs5000_report_TIMESTAMP.html     interactive historical charts
  live_TIMESTAMP.csv               every live reading (source of truth for chart)
  dose_curve_TIMESTAMP.csv         decoded dose history
  rate_live_TIMESTAMP.csv          decoded live rate history from extraction
  rate_hist_TIMESTAMP.csv          decoded historical rate
  spikes_TIMESTAMP.txt             spike event log
  *.bin                            raw device data (kept for re-analysis)
"""

import argparse
import base64
import csv
import datetime
import glob
import hashlib
import http.server
import json
import os
import re
import socket
import struct
import struct as _struct
import subprocess
import sys
import threading
import time
import webbrowser
from collections import deque

try:
    import serial
    import serial.tools.list_ports
    HAS_SERIAL = True
except ImportError:
    HAS_SERIAL = False

# ═══════════════════════════════════════════════════════════════════════════
# CONSTANTS
# ═══════════════════════════════════════════════════════════════════════════

CH340_VID = 0x1A86
CH340_PID = 0x7523
BAUD      = 115200

FIRST_POWER = datetime.datetime(2024, 12,  9, tzinfo=datetime.timezone.utc)
DOSE_RESET  = datetime.datetime(2026,  3,  2, tzinfo=datetime.timezone.utc)

EXTRACTION    = None
EXTRACT_EPOCH = None

BG_LOW  = 0.05
BG_HIGH = 0.35
DEFAULT_SPIKE_THRESHOLD = 0.01
DEFAULT_SPIKE_END       = 0.35
DANGEROUS_THRESHOLD     = 0.20
PRE_CONTEXT_S           = 30
POST_CONTEXT_S          = 60

STAMP = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")

# Regex that finds a DR record anywhere in a mixed binary/ASCII buffer.
# Matches:  DR:0.09uSv/h;D:329 uSv;CPS:0000;CPM:000012;...
_LIVE_RE = re.compile(
    rb'DR:(?P<dr>[\d.]+)uSv/h;'
    rb'D:(?P<dose>[\d. ]+)uSv;'
    rb'(?:CPS:(?P<cps>[\d]+);)?'
    rb'CPM:(?P<cpm>[\d]+)'
)

# ═══════════════════════════════════════════════════════════════════════════
# EXTRACTION EPOCH RESOLVER
# ═══════════════════════════════════════════════════════════════════════════

def _resolve_extraction_epoch(iso_override=None):
    global EXTRACTION, EXTRACT_EPOCH
    if iso_override:
        try:
            EXTRACTION = datetime.datetime.fromisoformat(
                iso_override.replace('Z', '+00:00')
            )
        except ValueError as e:
            print(f"ERROR: --extraction-time could not be parsed: {e}")
            sys.exit(1)
    else:
        EXTRACTION = datetime.datetime.now(tz=datetime.timezone.utc)
    EXTRACT_EPOCH = int(EXTRACTION.timestamp())
    print(f"  Extraction epoch  : {EXTRACTION.isoformat()}  "
          f"(unix {EXTRACT_EPOCH})")

# ═══════════════════════════════════════════════════════════════════════════
# FRAMING
# ═══════════════════════════════════════════════════════════════════════════

def _cs(data: bytes) -> int:
    return sum(data) % 256

def make_packet(payload: bytes) -> bytes:
    hdr  = bytes([0xAA, len(payload) + 3])
    body = hdr + payload
    return body + bytes([_cs(body)]) + bytes([0x55])

# ═══════════════════════════════════════════════════════════════════════════
# PORT DISCOVERY
# ═══════════════════════════════════════════════════════════════════════════

def find_port(forced=None) -> str:
    if not HAS_SERIAL:
        print("ERROR: pyserial not installed.  pip install pyserial")
        sys.exit(1)
    if forced:
        return forced
    for p in serial.tools.list_ports.comports():
        if p.vid == CH340_VID and p.pid == CH340_PID:
            print(f"[AUTO] Found FS-5000 on {p.device} [{p.description}]")
            return p.device
    ports = list(serial.tools.list_ports.comports())
    if not ports:
        print("ERROR: No serial ports found. Is the CH340 driver installed?")
        sys.exit(1)
    print("CH340 not detected. Available ports:")
    for p in ports:
        print(f"  {p.device}  {p.description}")
    print("Use --port COMx to specify.")
    sys.exit(1)

# ═══════════════════════════════════════════════════════════════════════════
# RAW DRAIN
# ═══════════════════════════════════════════════════════════════════════════

def drain(port, wait: float = 3.0, silence: float = 1.5) -> bytes:
    buf      = bytearray()
    deadline = time.monotonic() + wait
    last_rx  = time.monotonic()
    while True:
        now = time.monotonic()
        if now > deadline:
            break
        if buf and (now - last_rx) > silence:
            break
        avail = port.in_waiting
        if avail:
            buf.extend(port.read(avail))
            last_rx = time.monotonic()
        else:
            time.sleep(0.05)
    return bytes(buf)

# ═══════════════════════════════════════════════════════════════════════════
# EXTRACTION
# ═══════════════════════════════════════════════════════════════════════════

def extract_all(port_name: str, out_dir: str) -> dict:
    print(f"\n{'='*60}")
    print(f"EXTRACTING from {port_name}")
    print('='*60)
    results = {}

    with serial.Serial(port_name, BAUD, timeout=5) as port:
        port.reset_input_buffer()
        time.sleep(0.2)

        port.write(make_packet(bytes([0x0e, 0x00])))
        time.sleep(0.5)
        leftover = drain(port, wait=1.0, silence=0.5)
        if leftover:
            print(f"  Cleared {len(leftover)} bytes of leftover stream data")
        port.reset_input_buffer()

        for name, payload, wait_s in [
            ("get_version", bytes([0x06]),  3.0),
            ("get_dose",    bytes([0x07]),  3.0),
            ("read_alarms", bytes([0x10]),  5.0),
        ]:
            print(f"\n[{name}]  sending {make_packet(payload).hex()}")
            port.reset_input_buffer()
            time.sleep(0.1)
            port.write(make_packet(payload))
            raw = drain(port, wait=wait_s, silence=1.5)
            if raw:
                path = os.path.join(out_dir, f"{name}_{STAMP}.bin")
                with open(path, 'wb') as f:
                    f.write(raw)
                print(f"  {len(raw)} bytes → {path}")
                results[name] = raw
            else:
                print("  NO RESPONSE")

        print(f"\n[dose_curve]  sending {make_packet(bytes([0x03])).hex()}")
        port.reset_input_buffer()
        time.sleep(0.1)
        port.write(make_packet(bytes([0x03])))
        raw_dc = bytearray()
        last_rx = time.monotonic()
        deadline = time.monotonic() + 15.0
        while time.monotonic() < deadline:
            avail = port.in_waiting
            if avail:
                raw_dc.extend(port.read(avail))
                last_rx = time.monotonic()
                sys.stdout.write(f"\r  {len(raw_dc)} bytes...")
                sys.stdout.flush()
            elif raw_dc and (time.monotonic() - last_rx) > 2.0:
                break
            else:
                time.sleep(0.05)
        print()
        raw_dc = bytes(raw_dc)
        if raw_dc:
            path = os.path.join(out_dir, f"dose_curve_{STAMP}.bin")
            with open(path, 'wb') as f:
                f.write(raw_dc)
            print(f"  dose_curve: {len(raw_dc)} bytes → {path}")
            results['dose_curve'] = raw_dc
        else:
            print("  NO RESPONSE to dose_curve")

        print(f"\n[rate_curve]  sending {make_packet(bytes([0x0f])).hex()}")
        port.reset_input_buffer()
        time.sleep(0.1)
        port.write(make_packet(bytes([0x0f])))
        raw_rc = bytearray()
        last_rx = time.monotonic()
        deadline = time.monotonic() + 15.0
        while time.monotonic() < deadline:
            avail = port.in_waiting
            if avail:
                raw_rc.extend(port.read(avail))
                last_rx = time.monotonic()
                sys.stdout.write(f"\r  {len(raw_rc)} bytes...")
                sys.stdout.flush()
            elif raw_rc and (time.monotonic() - last_rx) > 2.0:
                break
            else:
                time.sleep(0.05)
        print()
        raw_rc = bytes(raw_rc)
        if raw_rc:
            path = os.path.join(out_dir, f"rate_curve_{STAMP}.bin")
            with open(path, 'wb') as f:
                f.write(raw_rc)
            print(f"  rate_curve: {len(raw_rc)} bytes → {path}")
            results['rate_curve'] = raw_rc
        else:
            print("  NO RESPONSE to rate_curve")

        print(f"\n[live_sample]  sending live_start (0x0e 0x01)")
        port.reset_input_buffer()
        port.write(make_packet(bytes([0x0e, 0x01])))
        time.sleep(0.3)
        raw_ls = drain(port, wait=5.0, silence=2.0)
        port.write(make_packet(bytes([0x0e, 0x00])))
        time.sleep(0.3)
        port.reset_input_buffer()
        if raw_ls:
            path = os.path.join(out_dir, f"live_sample_{STAMP}.bin")
            with open(path, 'wb') as f:
                f.write(raw_ls)
            print(f"  live_sample: {len(raw_ls)} bytes → {path}")
            results['live_sample'] = raw_ls
        else:
            print("  NO RESPONSE to live_sample")

    return results

# ═══════════════════════════════════════════════════════════════════════════
# DECODE
# ═══════════════════════════════════════════════════════════════════════════

def pattern_scan(raw: bytes) -> list:
    out = []
    i   = 0
    while i + 8 <= len(raw):
        ts  = struct.unpack_from('>I', raw, i)[0]
        pad = raw[i+4:i+6]
        val = struct.unpack_from('>H', raw, i+6)[0]
        if ts > 0x30000000 and pad == b'\x00\x00':
            out.append((ts, val))
            i += 8
        else:
            i += 1
    return out

def split_sessions(records: list, gap: int = 3600) -> list:
    if not records:
        return []
    sessions: list = [[records[0]]]
    for ts, val in records[1:]:
        prev_ts = sessions[-1][-1][0]
        if ts < prev_ts - 10 or (ts - prev_ts) > gap:
            sessions.append([])
        sessions[-1].append((ts, val))
    return sessions

def fmt_utc(epoch_s) -> str:
    return datetime.datetime.fromtimestamp(
        int(epoch_s), tz=datetime.timezone.utc).isoformat()

def decode_dose(raw: bytes) -> list:
    recs = pattern_scan(raw)
    if not recs:
        return []
    sessions = split_sessions(recs)
    sess     = max(sessions, key=len)
    offset   = EXTRACT_EPOCH - sess[-1][0]
    out = []
    for ts, val in sess:
        rt = ts + offset
        out.append({
            'ts_ms':     rt * 1000,
            'timestamp': fmt_utc(rt),
            'dose_uSv':  round(val * 0.001, 3),
            'raw':       val,
        })
    return out

def _identify_rate_sessions(sessions: list) -> tuple:
    hist: list = []
    live: list = []

    def median_gap(sess):
        if len(sess) < 2:
            return 0
        gaps = sorted([abs(sess[i+1][0] - sess[i][0])
                       for i in range(len(sess)-1)])
        mid = len(gaps) // 2
        return gaps[mid] if len(gaps) % 2 else (gaps[mid-1] + gaps[mid]) / 2

    for sess in sessions:
        if len(sess) < 3:
            hist.append(sess)
            continue
        mg = median_gap(sess)
        if mg <= 10:
            live.append(sess)
        else:
            hist.append(sess)

    if len(live) > 1:
        hist.extend(live[:-1])
        live = [live[-1]]

    return hist, live


def decode_rate_hist(raw: bytes) -> list:
    recs = pattern_scan(raw)
    if not recs:
        return []
    sessions = split_sessions(recs)
    hist_sessions, live_sessions = _identify_rate_sessions(sessions)

    if not hist_sessions:
        return []

    RATE_INTERVAL = 600

    if live_sessions:
        live_sess       = live_sessions[-1]
        live_end_device = live_sess[-1][0]
        live_offset     = EXTRACT_EPOCH - live_end_device
        live_start_real = live_sess[0][0] + live_offset
        hist_end_ts     = live_start_real - RATE_INTERVAL
    else:
        all_ts      = [ts for s in hist_sessions for ts, _ in s]
        last_device = max(all_ts)
        offset      = EXTRACT_EPOCH - last_device
        hist_end_ts = last_device + offset

    all_hist = []
    for s in hist_sessions:
        all_hist.extend(s)

    out = []
    for i, (_, val) in enumerate(reversed(all_hist)):
        rt = hist_end_ts - i * RATE_INTERVAL
        dr = round(val * 0.01, 4)
        if dr > 20.0:
            continue
        if rt < 1_700_000_000 or rt > EXTRACT_EPOCH + 86400:
            continue
        out.insert(0, {
            'ts_ms':          rt * 1000,
            'timestamp':      fmt_utc(rt),
            'dose_rate_uSvh': dr,
            'raw':            val,
        })
    return out


def decode_rate_live(raw: bytes) -> list:
    if not raw:
        return []
    out     = []
    matches = _LIVE_RE.findall(raw)
    if not matches:
        return []
    n = len(matches)
    for i, (dr_b, dose_b, cps_b, cpm_b) in enumerate(matches):
        try:
            dr   = float(dr_b)
            dose = float(dose_b.strip())
            cpm  = int(cpm_b)
        except ValueError:
            continue
        rt = EXTRACT_EPOCH - (n - 1 - i)
        out.append({
            'ts_ms':          rt * 1000,
            'timestamp':      fmt_utc(rt),
            'elapsed_s':      i,
            'dose_rate_uSvh': dr,
            'dose_uSv':       dose,
            'cpm':            cpm,
            'raw':            int(dr * 100),
        })
    return out


def decode_version(raw: bytes) -> str:
    i = 0
    while i < len(raw):
        if raw[i] != 0xAA:
            i += 1
            continue
        if i + 1 >= len(raw):
            break
        length = raw[i+1]
        end    = i + 2 + length
        if end > len(raw):
            break
        payload = raw[i+2:end-2]
        if len(payload) >= 2 and payload[1] == 0x06:
            try:
                s = payload[2:].decode('ascii', errors='replace')
                return s.split('\x00')[0].strip()
            except Exception:
                pass
        i = end
    return ''

def load_bins(load_dir: str) -> dict:
    def latest(pattern):
        matches = sorted(glob.glob(os.path.join(load_dir, pattern)))
        return matches[-1] if matches else None

    raw = {}
    for key, pat in [
        ('dose_curve',  'dose_curve_*.bin'),
        ('rate_curve',  'rate_curve_*.bin'),
        ('live_sample', 'live_sample_*.bin'),
        ('read_alarms', 'read_alarms_*.bin'),
        ('get_version', 'get_version_*.bin'),
        ('get_dose',    'get_dose_*.bin'),
    ]:
        p = latest(pat)
        if p and os.path.exists(p):
            raw[key] = open(p, 'rb').read()
            print(f"  Loaded {key}: {p} ({len(raw[key])} bytes)")
        else:
            print(f"  Not found: {pat}")
    return raw

# ═══════════════════════════════════════════════════════════════════════════
# LIVE ASCII PARSER
# ═══════════════════════════════════════════════════════════════════════════

def parse_live_line(line: str) -> dict | None:
    rec: dict = {}
    for part in line.split(';'):
        part = part.strip()
        if not part or ':' not in part:
            continue
        k, _, v = part.partition(':')
        rec[k.strip()] = v.strip()

    if 'DR' not in rec:
        return None

    dr_raw = rec['DR']
    try:
        if 'mSv/h' in dr_raw:
            dr = float(dr_raw.replace('mSv/h', '').strip()) * 1000.0
        else:
            dr = float(dr_raw.replace('uSv/h', '').strip())
    except ValueError:
        return None

    d_raw = rec.get('D', '0')
    try:
        if 'mSv' in d_raw and 'uSv' not in d_raw:
            dose_uSv = float(d_raw.replace('mSv', '').strip()) * 1000.0
        else:
            dose_uSv = float(d_raw.replace('uSv', '').strip())
    except ValueError:
        dose_uSv = 0.0

    try:
        cpm = int(rec.get('CPM', '0').strip())
    except ValueError:
        cpm = 0

    now = datetime.datetime.now(tz=datetime.timezone.utc)
    return {
        'dose_rate_uSvh': dr,
        'dose_uSv':       dose_uSv,
        'cpm':            cpm,
        'ts_ms':          int(now.timestamp() * 1000),
        'wall_time':      now.isoformat(),
    }

# ═══════════════════════════════════════════════════════════════════════════
# HISTORICAL HTML REPORT
# ═══════════════════════════════════════════════════════════════════════════

REPORT_TEMPLATE = """\
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<title>FS-5000 Historical Report</title>
<script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.0/dist/chart.umd.min.js"></script>
<script src="https://cdn.jsdelivr.net/npm/chartjs-adapter-date-fns@3.0.0/dist/chartjs-adapter-date-fns.bundle.min.js"></script>
<style>
*{{box-sizing:border-box;margin:0;padding:0}}
body{{background:#0d1117;color:#e6edf3;font-family:'Segoe UI',system-ui,monospace;padding:24px}}
h1{{color:#58a6ff;font-size:1.35rem;margin-bottom:3px}}
.sub{{color:#8b949e;font-size:.8rem;margin-bottom:20px;line-height:1.7}}
.sub b{{color:#e6edf3}}
.stats{{display:flex;flex-wrap:wrap;gap:11px;margin-bottom:22px}}
.st{{background:#161b22;border:1px solid #30363d;border-radius:8px;padding:11px 16px;min-width:140px}}
.stl{{color:#8b949e;font-size:.68rem;text-transform:uppercase;letter-spacing:.06em;margin-bottom:3px}}
.stv{{font-size:1.4rem;font-weight:700;line-height:1.1}}
.stu{{color:#8b949e;font-size:.72rem;margin-top:2px}}
.blue{{color:#58a6ff}}.green{{color:#3fb950}}.orange{{color:#f0883e}}.red{{color:#f85149}}
.panel{{background:#161b22;border:1px solid #30363d;border-radius:10px;padding:18px;margin-bottom:18px}}
.ph{{color:#58a6ff;font-size:.92rem;margin-bottom:13px;display:flex;align-items:center;gap:8px;flex-wrap:wrap}}
.badge{{font-size:.68rem;padding:2px 7px;border-radius:9px;font-weight:700}}
.b-ok{{background:#1a3a2a;color:#3fb950}}
.b-warn{{background:#3d2a0a;color:#f0883e}}
.b-alert{{background:#3a1a1a;color:#f85149}}
.b-info{{background:#1a2a3a;color:#58a6ff}}
.b-grey{{background:#21262d;color:#8b949e}}
.cbox{{position:relative;height:260px}}
.note{{color:#8b949e;font-size:.74rem;margin-top:10px;padding:9px 13px;background:#0d1117;
       border-radius:5px;border-left:3px solid #30363d;line-height:1.5}}
.note b{{color:#e6edf3}}.note .hi{{color:#f0883e}}.note .ok{{color:#3fb950}}
footer{{color:#484f58;font-size:.7rem;text-align:center;margin-top:20px}}
</style>
</head>
<body>
<h1>&#9762; Bosean FS-5000 &mdash; Historical Radiation Report</h1>
<div class="sub">
  Extraction epoch <b>{extraction_iso}</b> &nbsp;&middot;&nbsp;
  Location: <b>Perris, CA</b>{ver_line}
</div>

<div class="stats">
  <div class="st"><div class="stl">Session Dose</div>
    <div class="stv blue">{final_dose}</div><div class="stu">uSv total</div></div>
  <div class="st"><div class="stl">Dose Start</div>
    <div class="stv blue">{dose_start}</div><div class="stu">uSv at window open</div></div>
  <div class="st"><div class="stl">Buffer Window</div>
    <div class="stv blue">{span_days}d</div><div class="stu">recoverable history</div></div>
  <div class="st"><div class="stl">Live Avg Rate</div>
    <div class="stv {live_cls}">{avg_live}</div><div class="stu">uSv/h (extraction window)</div></div>
  <div class="st"><div class="stl">Live Peak</div>
    <div class="stv {peak_live_cls}">{peak_live}</div><div class="stu">uSv/h</div></div>
  <div class="st"><div class="stl">Dose Records</div>
    <div class="stv blue">{n_dose}</div><div class="stu">decoded</div></div>
  <div class="st"><div class="stl">Live Records</div>
    <div class="stv blue">{n_live}</div><div class="stu">from extraction sample</div></div>
</div>

<div class="panel">
  <div class="ph">&#128200; Cumulative Dose &mdash; Ring Buffer
    <span class="badge b-info">{n_dose} records</span>
    <span class="badge b-ok">NORMAL</span>
  </div>
  <div class="cbox"><canvas id="doseChart"></canvas></div>
  <div class="note">
    <b>{n_dose} records</b> &middot; {span_days} days of history.
    Dose accumulation: <b>{dose_start} &rarr; {final_dose} uSv</b>.
  </div>
</div>

<div class="panel">
  <div class="ph">&#9889; Dose Rate &mdash; Extraction Sample
    <span class="badge b-info">{n_live} records</span>
    <span class="badge {live_badge_cls}">{live_badge}</span>
  </div>
  <div class="cbox"><canvas id="rateLiveChart"></canvas></div>
  <div class="note">
    <b>{n_live} records</b> captured during USB extraction (~5s window).
    Range: <b class="ok">{min_live:.4f} &ndash; {max_live:.4f} uSv/h</b>.
    Avg: <b class="ok">{avg_live} uSv/h</b>.
    Natural background reference band (0.05 &ndash; 0.35 uSv/h) shown.
  </div>
</div>

<div class="panel">
  <div class="ph">&#9888; Historical Rate Buffer
    <span class="badge b-grey">ARTIFACT &mdash; NOT PLOTTED</span>
  </div>
  <div class="note" style="margin-top:0">
    The rate_curve binary uses device counter ticks (not wall seconds) with
    dominant gaps of 128&ndash;896 units and values of 54&ndash;65 uSv/h.
    These are integer overflow artifacts from clock resets, not real radiation.
    All records exceeding 20 uSv/h are filtered. Live data is sourced from
    the ASCII stream captured during extraction.
    <b>Run the live monitor for continuous capture at the device broadcast rate (~0.6s).</b>
  </div>
</div>

<footer>
  FS-5000 stock firmware &middot; J321 GM tube &middot; CH340 USB &middot;
  8-byte BE record (uint32 ts + 2-byte pad + uint16 val) &middot;
  Extraction epoch: {extraction_iso}
</footer>

<script>
const DOSE  = {dose_json};
const RLIVE = {rlive_json};

Chart.defaults.color = '#8b949e';
Chart.defaults.borderColor = '#1e2630';

const TIP = {{
  backgroundColor:'#161b22',borderColor:'#30363d',borderWidth:1,
  titleColor:'#58a6ff',bodyColor:'#e6edf3',padding:10
}};
function xAx() {{
  return {{
    type:'time',
    time:{{
      tooltipFormat:'yyyy-MM-dd HH:mm:ss',
      displayFormats:{{second:'HH:mm:ss',minute:'HH:mm',hour:'MM/dd HH:mm',day:'MMM dd'}}
    }},
    grid:{{color:'#1e2630'}},
    ticks:{{color:'#8b949e',maxRotation:20}}
  }};
}}
function yAx(lbl, extra) {{
  return Object.assign({{
    title:{{display:true,text:lbl,color:'#8b949e'}},
    grid:{{color:'#1e2630'}},
    ticks:{{color:'#8b949e'}},
    beginAtZero:false
  }}, extra || {{}});
}}

new Chart(document.getElementById('doseChart'), {{
  type:'line',
  data:{{ datasets:[{{
    label:'Cumulative Dose (uSv)',
    data: DOSE.map(function(r){{ return {{x:r.ts_ms, y:r.dose_uSv}}; }}),
    borderColor:'#58a6ff',
    backgroundColor:'rgba(88,166,255,0.07)',
    borderWidth:1.5,
    pointRadius:0,
    pointHoverRadius:4,
    fill:true,
    tension:0.3
  }}]}},
  options:{{
    responsive:true,
    maintainAspectRatio:false,
    interaction:{{mode:'index',intersect:false}},
    plugins:{{legend:{{display:false}},tooltip:TIP}},
    scales:{{x:xAx(), y:yAx('Dose (uSv)')}}
  }}
}});

var bgH = RLIVE.map(function(r){{ return {{x:r.ts_ms, y:0.35}}; }});
var bgL = RLIVE.map(function(r){{ return {{x:r.ts_ms, y:0.05}}; }});

new Chart(document.getElementById('rateLiveChart'), {{
  type:'line',
  data:{{ datasets:[
    {{
      label:'Dose Rate (uSv/h)',
      data: RLIVE.map(function(r){{ return {{x:r.ts_ms, y:r.dose_rate_uSvh}}; }}),
      borderColor:'#3fb950',
      backgroundColor:'rgba(63,185,80,0.08)',
      borderWidth:1.5,
      pointRadius:2,
      pointHoverRadius:5,
      fill:false,
      tension:0.2,
      order:1
    }},
    {{
      label:'BG High 0.35',
      data:bgH,
      borderColor:'rgba(240,136,62,0.4)',
      borderWidth:1,
      borderDash:[5,4],
      pointRadius:0,
      fill:'+1',
      backgroundColor:'rgba(240,136,62,0.05)',
      order:2
    }},
    {{
      label:'BG Low 0.05',
      data:bgL,
      borderColor:'rgba(63,185,80,0.2)',
      borderWidth:1,
      borderDash:[5,4],
      pointRadius:0,
      fill:false,
      order:3
    }}
  ]}},
  options:{{
    responsive:true,
    maintainAspectRatio:false,
    interaction:{{mode:'index',intersect:false}},
    plugins:{{
      legend:{{display:true,labels:{{color:'#8b949e',boxWidth:10,font:{{size:10}}}}}},
      tooltip:TIP
    }},
    scales:{{x:xAx(), y:yAx('Dose Rate (uSv/h)', {{suggestedMax:0.5, beginAtZero:true}})}}
  }}
}});
</script>
</body>
</html>
"""

def build_report_html(dose_records: list, rlive_records: list,
                      version_str: str, out_dir: str):
    if not dose_records and not rlive_records:
        print("  No decoded records — skipping report.")
        return None

    dose_records  = dose_records  or []
    rlive_records = rlive_records or []

    final_dose = dose_records[-1]['dose_uSv'] if dose_records else 0
    dose_start = dose_records[0]['dose_uSv']  if dose_records else 0
    span_ms    = ((dose_records[-1]['ts_ms'] - dose_records[0]['ts_ms'])
                  if len(dose_records) > 1 else 0)
    span_days  = round(span_ms / 86_400_000, 1)
    n_dose     = len(dose_records)

    live_vals    = [r['dose_rate_uSvh'] for r in rlive_records] or [0.0]
    avg_live     = round(sum(live_vals) / len(live_vals), 4)
    peak_live    = round(max(live_vals), 4)
    min_live     = round(min(live_vals), 4)
    max_live     = round(max(live_vals), 4)
    n_live       = len(rlive_records)

    live_cls       = 'green'  if avg_live  < BG_HIGH else 'orange'
    peak_live_cls  = ('green' if peak_live < BG_HIGH
                      else ('orange' if peak_live < 1.0 else 'red'))
    live_badge     = 'NORMAL BACKGROUND' if avg_live < BG_HIGH else 'ABOVE BACKGROUND'
    live_badge_cls = 'b-ok'  if avg_live < BG_HIGH else 'b-warn'
    ver_line       = (f' &nbsp;&middot;&nbsp; Firmware: <b>{version_str}</b>'
                      if version_str else '')

    html = REPORT_TEMPLATE.format(
        extraction_iso = EXTRACTION.isoformat() if EXTRACTION else 'unknown',
        ver_line       = ver_line,
        final_dose     = final_dose,
        dose_start     = dose_start,
        span_days      = span_days,
        avg_live       = avg_live,
        peak_live      = peak_live,
        min_live       = min_live,
        max_live       = max_live,
        n_dose         = n_dose,
        n_live         = n_live,
        live_cls       = live_cls,
        peak_live_cls  = peak_live_cls,
        live_badge     = live_badge,
        live_badge_cls = live_badge_cls,
        dose_json      = json.dumps(dose_records),
        rlive_json     = json.dumps(rlive_records),
    )
    path = os.path.join(out_dir, f"fs5000_report_{STAMP}.html")
    with open(path, 'w', encoding='utf-8') as f:
        f.write(html)
    print(f"  Report → {path}")
    return path

# ═══════════════════════════════════════════════════════════════════════════
# WEBSOCKET RELAY → FFMPEG → RTMP
# ═══════════════════════════════════════════════════════════════════════════

def _ws_handshake(conn: socket.socket, request: bytes) -> bool:
    try:
        headers_raw = request.decode('utf-8', errors='replace')
        key = None
        for line in headers_raw.split('\r\n'):
            if line.lower().startswith('sec-websocket-key:'):
                key = line.split(':', 1)[1].strip()
                break
        if key is None:
            return False
        magic  = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11'
        accept = base64.b64encode(
            hashlib.sha1((key + magic).encode()).digest()
        ).decode()
        resp = (
            'HTTP/1.1 101 Switching Protocols\r\n'
            'Upgrade: websocket\r\n'
            'Connection: Upgrade\r\n'
            f'Sec-WebSocket-Accept: {accept}\r\n'
            '\r\n'
        )
        conn.sendall(resp.encode())
        return True
    except Exception:
        return False


def _ws_recv_frame(conn: socket.socket) -> bytes | None:
    try:
        header = b''
        while len(header) < 2:
            chunk = conn.recv(2 - len(header))
            if not chunk:
                return None
            header += chunk
        b0, b1  = header[0], header[1]
        masked  = bool(b1 & 0x80)
        pay_len = b1 & 0x7F
        if pay_len == 126:
            ext = b''
            while len(ext) < 2:
                ext += conn.recv(2 - len(ext))
            pay_len = _struct.unpack('>H', ext)[0]
        elif pay_len == 127:
            ext = b''
            while len(ext) < 8:
                ext += conn.recv(8 - len(ext))
            pay_len = _struct.unpack('>Q', ext)[0]
        mask_key = b''
        if masked:
            while len(mask_key) < 4:
                mask_key += conn.recv(4 - len(mask_key))
        payload = b''
        while len(payload) < pay_len:
            chunk = conn.recv(min(65536, pay_len - len(payload)))
            if not chunk:
                return None
            payload += chunk
        if masked:
            payload = bytes(b ^ mask_key[i % 4] for i, b in enumerate(payload))
        opcode = b0 & 0x0F
        if opcode == 0x8:
            return None
        if opcode in (0x0, 0x1, 0x2):
            return payload
        return b''
    except Exception:
        return None


class StreamRelay:
    RTMP_BASE = 'rtmp://a.rtmp.youtube.com/live2/'

    def __init__(self, stream_key: str, ws_port: int = 8766):
        self.stream_key = stream_key
        self.ws_port    = ws_port
        self._stop      = threading.Event()
        self._thread    = threading.Thread(
            target=self._serve, daemon=True, name='StreamRelay'
        )

    def start(self):
        self._thread.start()
        print(f"[STREAM] WebSocket relay → ws://localhost:{self.ws_port}/")

    def stop(self):
        self._stop.set()

    def _serve(self):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            srv.bind(('localhost', self.ws_port))
        except OSError as e:
            print(f"[STREAM] ERROR: cannot bind ws_port {self.ws_port}: {e}")
            return
        srv.listen(1)
        srv.settimeout(1.0)
        while not self._stop.is_set():
            try:
                conn, addr = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                self._handle(conn)
            except Exception as e:
                print(f"[STREAM] Handler error: {e}")
            finally:
                try:
                    conn.close()
                except Exception:
                    pass
        srv.close()

    def _handle(self, conn: socket.socket):
        req = b''
        conn.settimeout(10.0)
        while b'\r\n\r\n' not in req:
            chunk = conn.recv(4096)
            if not chunk:
                return
            req += chunk
        if not _ws_handshake(conn, req):
            return

        rtmp_url = self.RTMP_BASE + self.stream_key
        cmd = [
            'ffmpeg', '-loglevel', 'warning', '-re',
            '-i', 'pipe:0',
            '-f', 'lavfi', '-i', 'anullsrc=channel_layout=stereo:sample_rate=44100',
            '-c:v', 'libx264', '-preset', 'veryfast', '-tune', 'zerolatency',
            '-b:v', '2500k', '-maxrate', '2500k', '-bufsize', '5000k',
            '-pix_fmt', 'yuv420p', '-g', '60',
            '-c:a', 'aac', '-b:a', '128k', '-ar', '44100',
            '-map', '0:v:0', '-map', '1:a:0', '-shortest',
            '-f', 'flv', rtmp_url,
        ]
        try:
            proc = subprocess.Popen(cmd, stdin=subprocess.PIPE,
                                    stdout=subprocess.DEVNULL,
                                    stderr=subprocess.PIPE)
        except FileNotFoundError:
            print("[STREAM] ERROR: ffmpeg not found.")
            return

        threading.Thread(target=self._drain_stderr, args=(proc,),
                         daemon=True, name='FFmpegStderr').start()

        conn.settimeout(5.0)
        try:
            while not self._stop.is_set():
                frame = _ws_recv_frame(conn)
                if frame is None:
                    break
                if not frame:
                    continue
                try:
                    proc.stdin.write(frame)
                    proc.stdin.flush()
                except (BrokenPipeError, OSError):
                    break
        finally:
            try:
                proc.stdin.close()
            except Exception:
                pass
            try:
                proc.wait(timeout=8)
            except subprocess.TimeoutExpired:
                proc.kill()

    @staticmethod
    def _drain_stderr(proc):
        try:
            for raw_line in proc.stderr:
                txt = raw_line.decode('utf-8', errors='replace').rstrip()
                if txt:
                    print(f"[FFMPEG] {txt}")
        except Exception:
            pass

# ═══════════════════════════════════════════════════════════════════════════
# LIVE HTML PAGE
# ═══════════════════════════════════════════════════════════════════════════

def _build_live_html(spike_threshold: float, ws_port=None) -> str:
    html = """\
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<title>FS-5000 Live Monitor</title>
<script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.0/dist/chart.umd.min.js"></script>
<script src="https://cdn.jsdelivr.net/npm/chartjs-adapter-date-fns@3.0.0/dist/chartjs-adapter-date-fns.bundle.min.js"></script>
<style>
*{box-sizing:border-box;margin:0;padding:0}
body{background:#0d1117;color:#e6edf3;font-family:'Segoe UI',system-ui,monospace;
     padding:20px;min-height:100vh;display:flex;flex-direction:column}
h1{color:#58a6ff;font-size:1.1rem;margin-bottom:10px;
   display:flex;align-items:center;gap:10px}
.dot{width:10px;height:10px;border-radius:50%;background:#3fb950;
     animation:pulse 1.2s infinite}
@keyframes pulse{0%,100%{opacity:1}50%{opacity:0.3}}
.stats{display:flex;gap:10px;flex-wrap:wrap;margin-bottom:14px}
.st{background:#161b22;border:1px solid #30363d;border-radius:7px;
    padding:9px 14px;min-width:120px}
.stl{color:#8b949e;font-size:.66rem;text-transform:uppercase;
     letter-spacing:.05em;margin-bottom:2px}
.stv{font-size:1.3rem;font-weight:700}
.stu{color:#8b949e;font-size:.68rem;margin-top:1px}
.blue{color:#58a6ff}.green{color:#3fb950}.orange{color:#f0883e}.red{color:#f85149}
.panels{display:flex;flex-direction:column;gap:14px;flex:1}
.panel{background:#161b22;border:1px solid #30363d;border-radius:8px;
       padding:14px;flex:1}
.ph{color:#58a6ff;font-size:.85rem;margin-bottom:10px;
    display:flex;align-items:center;justify-content:space-between}
.ph-right{color:#8b949e;font-size:.72rem}
.cbox{position:relative;height:100%;min-height:220px}
.spike-banner{display:none;background:#3a1a1a;border:1px solid #f85149;
  border-radius:6px;padding:10px 16px;margin-bottom:12px;
  color:#f85149;font-weight:600;font-size:.9rem}
.spike-banner.show{display:block}
#spikes-log{margin-top:8px;font-size:.72rem;color:#8b949e;
            max-height:80px;overflow-y:auto}
.spike-entry{padding:2px 0;border-bottom:1px solid #21262d}
.spike-entry b{color:#f0883e}
.broadcast-bar{display:flex;align-items:center;gap:12px;
  background:#161b22;border:1px solid #30363d;border-radius:7px;
  padding:10px 16px;margin-bottom:14px}
.btn-live{background:#ff0000;color:#fff;border:none;border-radius:5px;
  padding:8px 20px;font-size:.9rem;font-weight:700;cursor:pointer;
  font-family:inherit;display:flex;align-items:center;gap:7px;flex-shrink:0}
.btn-live:disabled{background:#555;cursor:not-allowed}
.btn-live .dot-r{width:9px;height:9px;border-radius:50%;
  background:#fff;display:inline-block}
.btn-live.live .dot-r{animation:pulse 1s infinite}
#stream-status{font-size:.78rem;color:#8b949e}
#stream-status.live{color:#ff4444}
#stream-status.err{color:#f0883e}
#stream-timer{color:#8b949e;font-size:.78rem;font-family:monospace;margin-left:auto}
</style>
</head>
<body>
<h1>
  <span class="dot"></span>
  FS-5000 Live Monitor
  &nbsp;
  <span id="conn-status" style="font-size:.75rem;color:#8b949e">connecting...</span>
</h1>

<div class="spike-banner" id="spikeBanner">
  &#9888; SPIKE DETECTED &mdash; <span id="spikeVal"></span>
</div>

<div class="broadcast-bar" id="broadcastBar" style="display:none">
  <button class="btn-live" id="btnBroadcast" onclick="toggleBroadcast()">
    <span class="dot-r"></span>&nbsp;GO LIVE
  </button>
  <span id="stream-status">Ready &mdash; click GO LIVE to start YouTube broadcast</span>
  <span id="stream-timer"></span>
</div>

<div class="stats">
  <div class="st">
    <div class="stl">Current Rate</div>
    <div class="stv green" id="s-rate">&#8212;</div>
    <div class="stu">uSv/h</div>
  </div>
  <div class="st">
    <div class="stl">Session Peak</div>
    <div class="stv green" id="s-peak">&#8212;</div>
    <div class="stu">uSv/h</div>
  </div>
  <div class="st">
    <div class="stl">Session Avg</div>
    <div class="stv green" id="s-avg">&#8212;</div>
    <div class="stu">uSv/h</div>
  </div>
  <div class="st">
    <div class="stl">CPM</div>
    <div class="stv blue" id="s-cpm">&#8212;</div>
    <div class="stu">counts/min</div>
  </div>
  <div class="st">
    <div class="stl">Dose</div>
    <div class="stv blue" id="s-dose">&#8212;</div>
    <div class="stu">uSv session</div>
  </div>
  <div class="st">
    <div class="stl">Spike Events</div>
    <div class="stv red" id="s-spikes">0</div>
    <div class="stu">this session</div>
  </div>
  <div class="st">
    <div class="stl">Records</div>
    <div class="stv blue" id="s-count">0</div>
    <div class="stu">total</div>
  </div>
</div>

<div class="panels">
  <div class="panel">
    <div class="ph">
      <span>&#9889; Dose Rate &mdash; Rolling 10 Minutes</span>
      <span class="ph-right" id="ts-display">&#8212;</span>
    </div>
    <div class="cbox"><canvas id="rateChart"></canvas></div>
  </div>
  <div class="panel" style="flex:0 0 auto">
    <div class="ph"><span>&#128680; Spike Events</span></div>
    <div id="spikes-log">
      <span style="color:#484f58">No spikes detected yet.</span>
    </div>
  </div>
</div>

<script>
var SPIKE_THRESH = __SPIKE_THRESHOLD__;
var WS_PORT      = __WS_PORT__;
var MAX_POINTS   = 600;
var BG_HIGH      = 0.35;
var BG_LOW       = 0.05;

var sessionPeak  = 0;
var sessionSum   = 0;
var sessionCount = 0;
var spikeCount   = 0;
var inSpike      = false;
var _knownLines  = 0;

Chart.defaults.color       = '#8b949e';
Chart.defaults.borderColor = '#1e2630';

var rateDs = {
  label:'Dose Rate (uSv/h)',
  data:[],
  borderColor:'#3fb950',
  backgroundColor:'rgba(63,185,80,0.08)',
  borderWidth:1.5,
  pointRadius:0,
  pointHoverRadius:4,
  fill:false,
  tension:0.2,
  order:1
};
var spikeDs = {
  label:'Spike threshold',
  data:[],
  borderColor:'rgba(248,81,73,0.5)',
  borderWidth:1,
  borderDash:[5,4],
  pointRadius:0,
  fill:false,
  order:2
};
var bgHDs = {
  label:'BG High (0.35)',
  data:[],
  borderColor:'rgba(240,136,62,0.35)',
  borderWidth:1,
  borderDash:[4,4],
  pointRadius:0,
  fill:'+1',
  backgroundColor:'rgba(240,136,62,0.04)',
  order:3
};
var bgLDs = {
  label:'BG Low (0.05)',
  data:[],
  borderColor:'rgba(63,185,80,0.2)',
  borderWidth:1,
  borderDash:[4,4],
  pointRadius:0,
  fill:false,
  order:4
};

var chart = new Chart(document.getElementById('rateChart'), {
  type:'line',
  data:{ datasets:[rateDs, spikeDs, bgHDs, bgLDs] },
  options:{
    responsive:true,
    maintainAspectRatio:false,
    animation:{ duration:0 },
    interaction:{ mode:'index', intersect:false },
    plugins:{
      legend:{
        display:true,
        labels:{ color:'#8b949e', boxWidth:10, font:{size:10} }
      },
      tooltip:{
        backgroundColor:'#161b22',
        borderColor:'#30363d',
        borderWidth:1,
        titleColor:'#58a6ff',
        bodyColor:'#e6edf3'
      }
    },
    scales:{
      x:{
        type:'time',
        time:{
          tooltipFormat:'HH:mm:ss',
          displayFormats:{ second:'HH:mm:ss', minute:'HH:mm' }
        },
        grid:{ color:'#1e2630' },
        ticks:{ color:'#8b949e', maxRotation:0 }
      },
      y:{
        title:{ display:true, text:'uSv/h', color:'#8b949e' },
        grid:{ color:'#1e2630' },
        ticks:{ color:'#8b949e' },
        beginAtZero:true,
        suggestedMax:0.5
      }
    }
  }
});

function colorForRate(dr) {
  if (dr >= SPIKE_THRESH) return 'red';
  if (dr >= BG_HIGH)      return 'orange';
  return 'green';
}

function addPoint(ts_ms, dr, cpm, dose) {
  var now = ts_ms || Date.now();
  rateDs.data.push({ x:now, y:dr });
  spikeDs.data.push({ x:now, y:SPIKE_THRESH });
  bgHDs.data.push({ x:now, y:BG_HIGH });
  bgLDs.data.push({ x:now, y:BG_LOW });

  if (rateDs.data.length > MAX_POINTS) {
    rateDs.data.shift(); spikeDs.data.shift();
    bgHDs.data.shift();  bgLDs.data.shift();
  }

  var visRates = rateDs.data.map(function(p){ return p.y; });
  chart.options.scales.y.suggestedMax =
    Math.max(0.5, Math.max.apply(null, visRates) * 1.2);
  chart.update('none');

  sessionPeak = Math.max(sessionPeak, dr);
  sessionSum += dr;
  sessionCount++;

  var cls = colorForRate(dr);
  document.getElementById('s-rate').textContent  = dr.toFixed(4);
  document.getElementById('s-rate').className    = 'stv ' + cls;
  document.getElementById('s-peak').textContent  = sessionPeak.toFixed(4);
  document.getElementById('s-peak').className    = 'stv ' + colorForRate(sessionPeak);
  document.getElementById('s-avg').textContent   =
    (sessionSum / sessionCount).toFixed(4);
  document.getElementById('s-cpm').textContent   =
    (cpm !== undefined && cpm !== null && !isNaN(cpm)) ? cpm : '\u2014';
  document.getElementById('s-dose').textContent  =
    (dose !== undefined && dose !== null && !isNaN(dose))
      ? parseFloat(dose).toFixed(3) : '\u2014';
  document.getElementById('s-count').textContent = sessionCount;
  document.getElementById('ts-display').textContent =
    new Date(now).toISOString().replace('T', ' ').slice(0, 19) + ' UTC';

  if (dr >= SPIKE_THRESH && !inSpike) {
    inSpike = true;
    spikeCount++;
    document.getElementById('s-spikes').textContent = spikeCount;
    document.getElementById('spikeVal').textContent =
      dr.toFixed(4) + ' uSv/h at ' +
      new Date(now).toISOString().slice(11, 19) + ' UTC';
    document.getElementById('spikeBanner').classList.add('show');
    var log   = document.getElementById('spikes-log');
    var entry = document.createElement('div');
    entry.className = 'spike-entry';
    entry.innerHTML =
      '<b>SPIKE #' + spikeCount + '</b> &nbsp; ' +
      new Date(now).toISOString().replace('T', ' ').slice(0, 19) +
      ' UTC &nbsp; peak=' + dr.toFixed(4) + ' uSv/h';
    if (log.children.length === 1 &&
        log.firstElementChild.tagName === 'SPAN') {
      log.innerHTML = '';
    }
    log.prepend(entry);
  } else if (dr < BG_HIGH && inSpike) {
    inSpike = false;
    document.getElementById('spikeBanner').classList.remove('show');
  }
}

function parseCsvLine(line) {
  var parts = line.split(',');
  if (parts.length < 5) return null;
  var ts_ms = parseFloat(parts[1]);
  var dr    = parseFloat(parts[2]);
  var dose  = parseFloat(parts[3]);
  var cpm   = parseInt(parts[4], 10);
  if (isNaN(ts_ms) || isNaN(dr)) return null;
  return { ts_ms:ts_ms, dose_rate_uSvh:dr, dose_uSv:dose, cpm:cpm };
}

function poll() {
  fetch('/csv?_=' + Date.now())
    .then(function(r) {
      if (!r.ok) throw new Error(r.status);
      return r.text();
    })
    .then(function(text) {
      document.getElementById('conn-status').textContent = 'live';
      document.getElementById('conn-status').style.color = '#3fb950';
      var lines     = text.trim().split('\n');
      var dataLines = lines.slice(1);
      if (dataLines.length <= _knownLines) return;
      var newLines = dataLines.slice(_knownLines);
      _knownLines  = dataLines.length;
      for (var i = 0; i < newLines.length; i++) {
        var line = newLines[i].trim();
        if (!line) continue;
        var rec = parseCsvLine(line);
        if (!rec) continue;
        addPoint(rec.ts_ms, rec.dose_rate_uSvh, rec.cpm, rec.dose_uSv);
      }
    })
    .catch(function() {
      document.getElementById('conn-status').textContent = 'reconnecting...';
      document.getElementById('conn-status').style.color = '#f0883e';
    })
    .finally(function() {
      setTimeout(poll, 500);
    });
}

var _ws = null; var _recorder = null; var _broadcasting = false;
var _streamStart = 0; var _timerIv = null;

if (WS_PORT !== null) {
  document.getElementById('broadcastBar').style.display = 'flex';
}

function toggleBroadcast() {
  if (_broadcasting) { stopBroadcast(); } else { startBroadcast(); }
}

function startBroadcast() {
  var btn = document.getElementById('btnBroadcast');
  var st  = document.getElementById('stream-status');
  st.className = ''; st.textContent = 'Capturing canvas stream...';
  btn.disabled = true;
  var canvas = document.getElementById('rateChart');
  var stream;
  try { stream = canvas.captureStream(30); }
  catch(e) {
    st.className = 'err';
    st.textContent = 'ERROR: canvas.captureStream() not supported.';
    btn.disabled = false; return;
  }
  try { _ws = new WebSocket('ws://localhost:' + WS_PORT + '/'); }
  catch(e) {
    st.className = 'err';
    st.textContent = 'ERROR: WebSocket failed on port ' + WS_PORT + '.';
    btn.disabled = false; return;
  }
  _ws.binaryType = 'arraybuffer';
  _ws.onerror = function() {
    st.className = 'err';
    st.textContent = 'ERROR: WebSocket connection failed.';
    btn.disabled = false; _ws = null;
  };
  _ws.onclose = function() { if (_broadcasting) { stopBroadcast(); } };
  _ws.onopen = function() {
    var mimeTypes = ['video/webm;codecs=h264','video/webm;codecs=vp8','video/webm'];
    var mime = mimeTypes.find(function(m) { return MediaRecorder.isTypeSupported(m); });
    if (!mime) {
      st.className = 'err'; st.textContent = 'ERROR: No supported codec.';
      _ws.close(); _ws = null; btn.disabled = false; return;
    }
    try {
      _recorder = new MediaRecorder(stream, {
        mimeType: mime, videoBitsPerSecond: 2500000
      });
    } catch(e) {
      st.className = 'err';
      st.textContent = 'ERROR: MediaRecorder init failed: ' + e.message;
      _ws.close(); _ws = null; btn.disabled = false; return;
    }
    _recorder.ondataavailable = function(e) {
      if (e.data && e.data.size > 0 && _ws && _ws.readyState === WebSocket.OPEN) {
        e.data.arrayBuffer().then(function(buf) {
          if (_ws && _ws.readyState === WebSocket.OPEN) { _ws.send(buf); }
        }).catch(function() {});
      }
    };
    _recorder.onerror = function(e) {
      st.className = 'err';
      st.textContent = 'MediaRecorder error: ' + (e.error ? e.error.message : String(e));
      stopBroadcast();
    };
    _recorder.start(1000);
    _broadcasting = true; _streamStart = Date.now();
    btn.disabled = false; btn.classList.add('live');
    btn.innerHTML = '<span class="dot-r"></span>&nbsp;STOP BROADCAST';
    st.className = 'live'; st.textContent = 'Broadcasting to YouTube Live...';
    _timerIv = setInterval(function() {
      var e = Math.floor((Date.now() - _streamStart) / 1000);
      var h = Math.floor(e / 3600);
      var m = Math.floor((e % 3600) / 60);
      var s = e % 60;
      document.getElementById('stream-timer').textContent =
        (h ? String(h).padStart(2,'0') + ':' : '') +
        String(m).padStart(2,'0') + ':' + String(s).padStart(2,'0');
    }, 1000);
  };
}

function stopBroadcast() {
  _broadcasting = false;
  if (_recorder && _recorder.state !== 'inactive') {
    try { _recorder.stop(); } catch(e) {}
  }
  _recorder = null;
  if (_ws) { try { _ws.close(); } catch(e) {} _ws = null; }
  clearInterval(_timerIv); _timerIv = null;
  var btn = document.getElementById('btnBroadcast');
  btn.classList.remove('live');
  btn.innerHTML = '<span class="dot-r"></span>&nbsp;GO LIVE';
  btn.disabled = false;
  var st = document.getElementById('stream-status');
  st.className = ''; st.textContent = 'Broadcast stopped.';
  document.getElementById('stream-timer').textContent = '';
}

poll();
</script>
</body>
</html>
"""
    return (html
            .replace('__SPIKE_THRESHOLD__', str(spike_threshold))
            .replace('__WS_PORT__', str(ws_port) if ws_port is not None else 'null'))

# ═══════════════════════════════════════════════════════════════════════════
# LIVE DATA STORE
# ═══════════════════════════════════════════════════════════════════════════

class LiveDataStore:
    def __init__(self):
        self._records: list = []
        self._lock = threading.Lock()

    def append(self, rec: dict):
        with self._lock:
            self._records.append(rec)

    def since(self, idx: int) -> list:
        with self._lock:
            return self._records[idx:]

    def all(self) -> list:
        with self._lock:
            return list(self._records)

# ═══════════════════════════════════════════════════════════════════════════
# HTTP SERVER
# ═══════════════════════════════════════════════════════════════════════════

class LiveHTTPHandler(http.server.BaseHTTPRequestHandler):
    store:     LiveDataStore = None
    live_html: str           = None
    csv_path:  str           = None

    def log_message(self, fmt, *args):
        pass

    def _respond(self, status, content_type, body):
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        from urllib.parse import urlparse, parse_qs
        parsed = urlparse(self.path)

        if parsed.path == '/':
            self._respond(200, 'text/html; charset=utf-8',
                          self.live_html.encode('utf-8'))

        elif parsed.path == '/csv':
            if not self.csv_path or not os.path.exists(self.csv_path):
                self._respond(404, 'text/plain', b'CSV not yet available')
                return
            try:
                with open(self.csv_path, 'r', encoding='utf-8') as f:
                    body = f.read().encode('utf-8')
                self.send_response(200)
                self.send_header('Content-Type', 'text/csv; charset=utf-8')
                self.send_header('Content-Length', str(len(body)))
                self.send_header('Cache-Control', 'no-cache, no-store')
                self.send_header('Access-Control-Allow-Origin', '*')
                self.end_headers()
                self.wfile.write(body)
            except Exception as e:
                self._respond(500, 'text/plain',
                              f'Error reading CSV: {e}'.encode())

        elif parsed.path == '/live':
            from urllib.parse import parse_qs
            qs   = parse_qs(parsed.query)
            idx  = int(qs.get('from', ['0'])[0])
            recs = self.store.since(idx)
            body = json.dumps({'records': recs}).encode('utf-8')
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Content-Length', str(len(body)))
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            self.wfile.write(body)

        else:
            self._respond(404, 'text/plain', b'Not found')

# ═══════════════════════════════════════════════════════════════════════════
# SPIKE DETECTOR
# ═══════════════════════════════════════════════════════════════════════════

class SpikeDetector:
    IDLE = 0; ACTIVE = 1; COOLDOWN = 2

    def __init__(self, threshold, end_thresh, pre_records, post_s, on_spike):
        self.threshold   = threshold
        self.end_thresh  = end_thresh
        self.pre_records = pre_records
        self.post_s      = post_s
        self.on_spike    = on_spike
        self.state       = self.IDLE
        self.pre_buf     = deque(maxlen=pre_records + 5)
        self.event_buf   = []
        self.peak        = 0.0
        self.spike_start = ''
        self.cd_time     = 0.0

    def feed(self, rec: dict):
        dr  = rec['dose_rate_uSvh']
        now = time.monotonic()
        if self.state == self.IDLE:
            self.pre_buf.append(rec)
            if dr >= self.threshold:
                self.state       = self.ACTIVE
                self.event_buf   = list(self.pre_buf)
                self.peak        = dr
                self.spike_start = rec['wall_time']
        elif self.state == self.ACTIVE:
            self.event_buf.append(rec)
            self.peak = max(self.peak, dr)
            if dr < self.end_thresh:
                self.state   = self.COOLDOWN
                self.cd_time = now
        elif self.state == self.COOLDOWN:
            self.event_buf.append(rec)
            self.peak = max(self.peak, dr)
            if dr >= self.threshold:
                self.state   = self.ACTIVE
                self.cd_time = 0.0
            elif (now - self.cd_time) >= self.post_s:
                self._emit()
                self.state     = self.IDLE
                self.event_buf = []
                self.pre_buf.clear()

    def _emit(self):
        if not self.event_buf:
            return
        spike_recs = [r for r in self.event_buf
                      if r['dose_rate_uSvh'] >= self.threshold]
        dur = 0.0
        if len(spike_recs) >= 2:
            try:
                a = datetime.datetime.fromisoformat(spike_recs[0]['wall_time'])
                b = datetime.datetime.fromisoformat(spike_recs[-1]['wall_time'])
                dur = abs((b - a).total_seconds())
            except Exception:
                pass
        self.on_spike({
            'spike_start':   self.spike_start,
            'peak_uSvh':     self.peak,
            'duration_s':    round(dur, 1),
            'spike_records': len(spike_recs),
            'all_records':   self.event_buf[:],
        })

# ═══════════════════════════════════════════════════════════════════════════
# LIVE MONITOR
# ═══════════════════════════════════════════════════════════════════════════

def run_live_monitor(port_name: str, out_dir: str,
                     spike_threshold: float, spike_end: float,
                     pre_records: int, post_s: float,
                     live_store: LiveDataStore,
                     csv_path: str,
                     quiet: bool = False):
    spk_path     = os.path.join(out_dir, f"spikes_{STAMP}.txt")
    spike_events = []

    with open(csv_path, 'w', newline='', encoding='utf-8') as f:
        csv.writer(f).writerow(
            ['wall_time', 'ts_ms', 'dose_rate_uSvh', 'dose_uSv', 'cpm']
        )

    def on_spike(ev: dict):
        spike_events.append(ev)
        with open(spk_path, 'w', encoding='utf-8') as f:
            f.write("FS-5000 SPIKE EVENT LOG\n")
            f.write(f"Generated : "
                    f"{datetime.datetime.now(tz=datetime.timezone.utc).isoformat()}\n")
            f.write(f"Threshold : {spike_threshold} uSv/h\n")
            f.write(f"Events    : {len(spike_events)}\n")
            f.write("=" * 70 + "\n\n")
            for i, e in enumerate(spike_events):
                f.write(f"EVENT #{i+1}\n")
                f.write(f"  Start    : {e['spike_start']}\n")
                f.write(f"  Peak     : {e['peak_uSvh']:.4f} uSv/h\n")
                f.write(f"  Duration : {e['duration_s']:.1f}s\n")
                f.write(f"  Records  : {e['spike_records']} in-spike / "
                        f"{len(e['all_records'])} total\n\n")
                f.write("  Timeline:\n")
                for r in e['all_records']:
                    dr   = r['dose_rate_uSvh']
                    bar  = chr(0x2588) * min(50, int(dr * 10))
                    flag = ' <<< SPIKE' if dr >= spike_threshold else ''
                    f.write(f"    {r['wall_time'][11:23]}  {dr:7.4f} uSv/h  "
                            f"{bar}{flag}\n")
                f.write("\n" + "-" * 70 + "\n\n")
        print(f"\n  *** SPIKE #{len(spike_events)} — "
              f"peak={ev['peak_uSvh']:.4f} uSv/h  "
              f"dur={ev['duration_s']:.1f}s ***")

    detector = SpikeDetector(
        threshold   = spike_threshold,
        end_thresh  = spike_end,
        pre_records = pre_records,
        post_s      = post_s,
        on_spike    = on_spike,
    )

    count      = 0
    last_disp  = 0.0
    last_dr    = None
    last_cpm   = None
    buf        = bytearray()

    try:
        with serial.Serial(port_name, BAUD, timeout=3) as port:
            port.reset_input_buffer()

            port.write(make_packet(bytes([0x0e, 0x00])))
            time.sleep(0.5)
            port.reset_input_buffer()
            port.write(make_packet(bytes([0x0e, 0x01])))
            time.sleep(0.3)

            ack = port.read(port.in_waiting or 0)
            if ack:
                if ack[0] == 0xAA and len(ack) > 1:
                    skip = 2 + ack[1]
                    if len(ack) > skip:
                        buf.extend(ack[skip:])
                else:
                    buf.extend(ack)

            while True:
                avail = port.in_waiting
                if avail:
                    buf.extend(port.read(avail))
                else:
                    time.sleep(0.02)
                    continue

                matches = list(_LIVE_RE.finditer(buf))
                if not matches:
                    if len(buf) > 512:
                        buf = buf[-512:]
                    continue

                for m in matches:
                    try:
                        dr      = float(m.group('dr'))
                        dose    = float(m.group('dose').strip())
                        cpm     = int(m.group('cpm'))
                        cps_raw = m.group('cps')
                        cps     = int(cps_raw) if cps_raw is not None else (cpm // 60)
                    except (ValueError, AttributeError):
                        continue

                    if dr == last_dr and cpm == last_cpm:
                        continue
                    last_dr  = dr
                    last_cpm = cpm

                    now    = datetime.datetime.now(tz=datetime.timezone.utc)
                    ts_ms  = int(now.timestamp() * 1000)
                    wall   = now.isoformat()
                    count += 1

                    rec = {
                        'dose_rate_uSvh': dr,
                        'dose_uSv':       dose,
                        'cpm':            cpm,
                        'cps':            cps,
                        'ts_ms':          ts_ms,
                        'wall_time':      wall,
                    }

                    with open(csv_path, 'a', newline='', encoding='utf-8') as f:
                        csv.writer(f).writerow([
                            wall, ts_ms,
                            f"{dr:.4f}",
                            f"{dose:.3f}",
                            cpm,
                        ])

                    live_store.append({
                        'ts_ms':          ts_ms,
                        'dose_rate_uSvh': dr,
                        'dose_uSv':       dose,
                        'cpm':            cpm,
                    })

                    detector.feed(rec)

                    if not quiet:
                        now_m = time.monotonic()
                        if now_m - last_disp >= 1.0 or dr >= spike_threshold:
                            if dr >= DANGEROUS_THRESHOLD:
                                flag = '  !!! DANGEROUS !!!'
                            elif dr >= spike_threshold:
                                flag = '  *** SPIKE ***'
                            else:
                                flag = ''
                            bar = chr(0x2588) * min(40, int(dr * 100))
                            print(f"\r  {wall[11:19]}  "
                                  f"{dr:7.4f} uSv/h  "
                                  f"CPS={cps:>4}  CPM={cpm:>5}  "
                                  f"{bar:<40}{flag}   ",
                                  end='', flush=True)
                            last_disp = now_m

                last_end  = matches[-1].end()
                keep_from = max(0, last_end - 512)
                buf       = buf[keep_from:]

    except KeyboardInterrupt:
        pass
    except Exception as e:
        print(f"\nMonitor error: {type(e).__name__}: {e}")
    finally:
        time.sleep(0.5)
        try:
            with serial.Serial(port_name, BAUD, timeout=2) as stop_port:
                stop_port.write(make_packet(bytes([0x0e, 0x00])))
                time.sleep(0.2)
        except Exception as e:
            print(f"[live_stop] best-effort send failed: {e}")

# ═══════════════════════════════════════════════════════════════════════════
# CSV OUTPUT
# ═══════════════════════════════════════════════════════════════════════════

def write_csvs(dose_records: list, rate_hist: list,
               rlive_records: list, out_dir: str):
    def wcsv(path, rows, fields):
        if not rows:
            return
        with open(path, 'w', newline='', encoding='utf-8') as f:
            w = csv.DictWriter(f, fieldnames=fields, extrasaction='ignore')
            w.writeheader()
            w.writerows(rows)
        print(f"  CSV → {path} ({len(rows)} rows)")
    wcsv(os.path.join(out_dir, f"dose_curve_{STAMP}.csv"),
         dose_records,  ['timestamp', 'dose_uSv', 'raw'])
    wcsv(os.path.join(out_dir, f"rate_live_{STAMP}.csv"),
         rlive_records, ['timestamp', 'elapsed_s', 'dose_rate_uSvh', 'raw'])
    if rate_hist:
        wcsv(os.path.join(out_dir, f"rate_hist_{STAMP}.csv"),
             rate_hist,     ['timestamp', 'dose_rate_uSvh', 'raw'])

# ═══════════════════════════════════════════════════════════════════════════
# MAIN
# ═══════════════════════════════════════════════════════════════════════════

def main():
    ap = argparse.ArgumentParser(
        description="FS-5000 All-In-One: extract → decode → report → live monitor",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__,
    )
    ap.add_argument('--port',             help='Serial port, e.g. COM3')
    ap.add_argument('--out',              default='.', metavar='DIR')
    ap.add_argument('--load-dir',         metavar='DIR')
    ap.add_argument('--no-extract',       action='store_true')
    ap.add_argument('--report-only',      action='store_true')
    ap.add_argument('--spike-threshold',  type=float, default=DEFAULT_SPIKE_THRESHOLD)
    ap.add_argument('--spike-end',        type=float, default=DEFAULT_SPIKE_END)
    ap.add_argument('--pre',              type=int,   default=PRE_CONTEXT_S)
    ap.add_argument('--post',             type=int,   default=POST_CONTEXT_S)
    ap.add_argument('--live-port',        type=int,   default=8765)
    ap.add_argument('--quiet',            action='store_true')
    ap.add_argument('--stream-key',       metavar='KEY', default=None)
    ap.add_argument('--ws-port',          type=int,   default=8766)
    ap.add_argument('--extraction-time',  metavar='ISO', default=None)
    args = ap.parse_args()

    out_dir = os.path.abspath(args.out)
    os.makedirs(out_dir, exist_ok=True)
    print(f"Output: {out_dir}")

    raw: dict = {}
    if args.load_dir:
        print(f"\nLoading .bin files from {args.load_dir} ...")
        raw = load_bins(args.load_dir)
    elif not args.no_extract:
        if not HAS_SERIAL:
            print("ERROR: pyserial required.  pip install pyserial")
            sys.exit(1)
        port_name = find_port(args.port)
        raw = extract_all(port_name, out_dir)
    else:
        print("Skipping extraction (--no-extract). Loading from --out dir ...")
        raw = load_bins(out_dir)

    print("\nDecoding...")
    _resolve_extraction_epoch(args.extraction_time)

    dose_records  = decode_dose(raw['dose_curve'])       if raw.get('dose_curve')  else []
    rate_hist     = decode_rate_hist(raw['rate_curve'])  if raw.get('rate_curve')  else []
    rlive_records = decode_rate_live(raw['live_sample']) if raw.get('live_sample') else []
    version_str   = decode_version(raw['get_version'])   if raw.get('get_version') else ''

    print(f"  Dose records      : {len(dose_records)}")
    print(f"  Rate live records : {len(rlive_records)}")
    print(f"  Rate hist records : {len(rate_hist)}")
    print(f"  Version           : {version_str!r}")

    if dose_records or rlive_records or rate_hist:
        print("\nWriting CSVs...")
        write_csvs(dose_records, rate_hist, rlive_records, out_dir)

    print("\nBuilding historical report...")
    report_path = build_report_html(dose_records, rlive_records,
                                    version_str, out_dir)

    if args.report_only:
        if report_path:
            webbrowser.open(f"file:///{report_path.replace(os.sep, '/')}")
        print("\nDone (--report-only).")
        return

    if not HAS_SERIAL:
        print("\nERROR: pyserial required for live monitor.")
        if report_path:
            webbrowser.open(f"file:///{report_path.replace(os.sep, '/')}")
        return

    port_name     = find_port(args.port)
    live_csv_path = os.path.join(out_dir, f"live_{STAMP}.csv")

    ws_port_for_html = args.ws_port if args.stream_key else None
    store     = LiveDataStore()
    live_html = _build_live_html(
        spike_threshold = args.spike_threshold,
        ws_port         = ws_port_for_html,
    )

    LiveHTTPHandler.store     = store
    LiveHTTPHandler.live_html = live_html
    LiveHTTPHandler.csv_path  = live_csv_path

    httpd = http.server.HTTPServer(('localhost', args.live_port), LiveHTTPHandler)
    threading.Thread(target=httpd.serve_forever, daemon=True,
                     name='HTTPServer').start()

    relay = None
    if args.stream_key:
        relay = StreamRelay(stream_key=args.stream_key, ws_port=args.ws_port)
        relay.start()

    print(f"\n{'='*60}")
    print(f"LIVE MONITOR  —  {port_name}")
    print(f"  Spike threshold : {args.spike_threshold} uSv/h")
    print(f"  Dangerous level : {DANGEROUS_THRESHOLD} uSv/h")
    print(f"  Extraction epoch: {EXTRACTION.isoformat()}")
    print(f"  Live CSV        : {live_csv_path}")
    print(f"  Spike log       : {os.path.join(out_dir, f'spikes_{STAMP}.txt')}")
    print(f"  Live graph      : http://localhost:{args.live_port}/")
    if relay:
        print(f"  Stream relay    : ws://localhost:{args.ws_port}/  →  YouTube")
    print(f"  Ctrl+C to stop")
    print('='*60 + "\n")

    if report_path:
        webbrowser.open(f"file:///{report_path.replace(os.sep, '/')}")
    time.sleep(0.4)
    webbrowser.open(f"http://localhost:{args.live_port}/")

    try:
        run_live_monitor(
            port_name       = port_name,
            out_dir         = out_dir,
            spike_threshold = args.spike_threshold,
            spike_end       = args.spike_end,
            pre_records     = args.pre,
            post_s          = float(args.post),
            live_store      = store,
            csv_path        = live_csv_path,
            quiet           = args.quiet,
        )
    except KeyboardInterrupt:
        pass
    finally:
        if relay:
            relay.stop()
        httpd.shutdown()

    total = len(store.all())
    print(f"\n\nSession complete — {total} readings recorded.")
    print(f"Live CSV : {live_csv_path}")
    spk = os.path.join(out_dir, f'spikes_{STAMP}.txt')
    if os.path.exists(spk):
        print(f"Spikes   : {spk}")


if __name__ == '__main__':
    main()
