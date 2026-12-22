"""Polite downloader. usage: fetch.py KIND OUT START END (or a dates file as START)."""

import concurrent.futures as cf
import datetime as d
import pathlib
import sys
import time
import urllib.error
import urllib.request

kind, out = sys.argv[1], pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
if len(sys.argv) == 4:
    days = [d.date.fromisoformat(x) for x in pathlib.Path(sys.argv[3]).read_text().split()]
else:
    a, b = (d.date.fromisoformat(x) for x in sys.argv[3:5])
    days = [a + d.timedelta(i) for i in range((b - a).days + 1)]
days = [x for x in days if x.weekday() < 5]


def get(x):
    f, miss = out / f"{x:%Y%m%d}.txt", out / f"{x:%Y%m%d}.404"
    if f.exists() or miss.exists():
        return "have"
    u = f"https://www.czce.com.cn/cn/DFSStaticFiles/Future/{x:%Y}/{x:%Y%m%d}/{kind}.txt"
    e = None
    for k in range(4):
        try:
            r = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(r, timeout=60) as h:
                f.write_bytes(h.read())
            time.sleep(0.2)
            return "ok"
        except urllib.error.HTTPError as z:
            if z.code == 404:
                miss.touch()
                return "404"
            e = z
        except Exception as z:
            e = z
        time.sleep(3 * (k + 1))
    return f"FAIL {x} {e}"


t = time.time()
with cf.ThreadPoolExecutor(4) as ex:
    res = list(ex.map(get, days))
for r in sorted(set(res)):
    print(r, res.count(r))
print("seconds", round(time.time() - t))
