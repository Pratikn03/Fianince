#!/usr/bin/env python3
"""Download the 9 approved SEC MIDAS individual-security quarterly zips, sequentially,
generic User-Agent (no personal contact), >= 2 s between requests. Stops on HTTP 403.
Writes data/midas/download_log.json."""
import json, sys, time, urllib.request, urllib.error
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "data" / "midas"; OUT.mkdir(parents=True, exist_ok=True)
BASE = "https://www.sec.gov/files/opa/data/market-structure/metrics-individual-security/"
QS = ["2015_q4", "2016_q1", "2016_q2", "2016_q3", "2016_q4", "2017_q1", "2017_q2", "2017_q3", "2017_q4"]
UA = "research-replication-script/1.0"

log = []
for i, q in enumerate(QS):
    if i: time.sleep(2.5)
    name = f"individual_security_{q}.zip"; url = BASE + name; dest = OUT / name
    rec = {"file": name, "url": url}
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Encoding": "identity"})
        with urllib.request.urlopen(req, timeout=300) as r:
            data = r.read(); rec["http"] = r.status; rec["content_type"] = r.headers.get("Content-Type")
        dest.write_bytes(data); rec["bytes"] = len(data)
    except urllib.error.HTTPError as e:
        rec["http"] = e.code; rec["error"] = str(e)
    except Exception as e:
        rec["http"] = None; rec["error"] = repr(e)
    log.append(rec); print(rec, flush=True)
    if rec.get("http") == 403:
        print("HTTP 403: stopping as instructed", flush=True); break
(OUT / "download_log.json").write_text(json.dumps(log, indent=2))
sys.exit(0 if all(r.get("http") == 200 for r in log) and len(log) == len(QS) else 1)
