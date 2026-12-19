#!/usr/bin/env python3
"""Download FINRA/CHX Tick Size Pilot Appendix B.I (market quality) monthly files for the
turn-on (Apr 2016-Apr 2017) and turn-off (Apr 2018-Mar 2019) windows. Uses the latest
version (vN) of each month listed on FINRA's B.I index page. Raw files go to data/tick_size_pilot/raw/."""
import re, subprocess, sys, time, json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
D = ROOT / "data" / "tick_size_pilot"; RAW = D / "raw"; RAW.mkdir(parents=True, exist_ok=True)
html = (D / "tsp_index_bi.html").read_text(errors="ignore")
urls = [u for u in re.findall(r'href="([^"]+)"', html) if "/BI/" in u]
best = {}
for u in urls:
    m = re.search(r"/BI/(\d{6})/v(\d+)/", u)
    if m and (m.group(1) not in best or int(m.group(2)) > best[m.group(1)][0]):
        best[m.group(1)] = (int(m.group(2)), u)
months = [f"{y}{m:02d}" for y, m in [(2016, x) for x in range(4, 13)] + [(2017, x) for x in range(1, 5)] + [(2018, x) for x in range(4, 13)] + [(2019, x) for x in range(1, 4)]]
log = []
for mth in months:
    if mth not in best:
        log.append({"month": mth, "status": "not listed"}); continue
    v, u = best[mth]; out = RAW / u.split("/")[-1]
    t0 = time.time()
    if not out.exists():
        r = subprocess.run(["curl", "-sfL", "-A", "Mozilla/5.0", "-o", str(out) + ".part", u])
        if r.returncode != 0:
            log.append({"month": mth, "status": f"curl failed {r.returncode}", "url": u}); continue
        Path(str(out) + ".part").rename(out)
    log.append({"month": mth, "version": v, "url": u, "bytes": out.stat().st_size, "seconds": round(time.time() - t0, 1)})
    print(log[-1], flush=True)
(D / "download_log.json").write_text(json.dumps(log, indent=2))
print("total GB", round(sum(x.get("bytes", 0) for x in log) / 1e9, 2))
