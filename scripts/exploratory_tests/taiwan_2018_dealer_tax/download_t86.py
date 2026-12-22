"""Polite downloader of the free TWSE daily report T86 (shares bought and sold by investor class and stock).
usage: python -I download_t86.py RAWDIR FROM TO      (YYYYMMDD). One request at a time; stops when refused; prints no market data.
Hard limit: nothing after 2018-12-28. Dates after 2018-04-27 are refused until FREEZE.txt exists and matches PLAN.md and analyze.py."""
import datetime as dt
import glob
import gzip
import hashlib
import json
import os
import sys
import time
import urllib.request

LIMIT, LASTPRE = "20181228", "20180427"
HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.expanduser("~/Downloads/Machine_Markets_Local_Backups/")
URL = "https://www.twse.com.tw/rwd/zh/fund/T86?date={d}&selectType=ALLBUT0999&response=json"


def frozen():
    want = dict(reversed(x.split()[:2]) for x in open(HERE + "/FREEZE.txt") if len(x.split()) == 2 and len(x.split()[0]) == 64)
    return all(hashlib.sha256(open(f"{HERE}/{n}", "rb").read()).hexdigest() == want[n] for n in ("PLAN.md", "analyze.py"))


def tradedays():
    """dates only are taken from the market-total files"""
    out = set()
    for p in glob.glob(BASE + "taiwan_2017/FMTQIK/*.json.gz") + glob.glob(BASE + "P1T_raw_dev_2013_2016/FMTQIK/*.json.gz"):
        for r in json.load(gzip.open(p)).get("data", []):
            y, m, d = r[0].split("/")
            out.add(f"{int(y) + 1911}{m}{d}")
    return sorted(d for d in out if d <= LIMIT)


if __name__ == "__main__":
    RAW, A, Z = sys.argv[1:4]
    assert Z <= LIMIT, "date limit"
    if Z > LASTPRE:
        assert frozen(), "plan not frozen"
    n = 0
    for day in tradedays():
        p = f"{RAW}/T86/{day}.json.gz"
        if not A <= day <= Z or os.path.exists(p):
            continue
        assert day <= LIMIT, "date limit"
        for k in range(4):
            try:
                q = urllib.request.Request(URL.format(d=day), headers={"User-Agent": "Mozilla/5.0 (research downloader)"})
                body = urllib.request.urlopen(q, timeout=60).read()
                j = json.loads(body)
                break
            except Exception as e:
                print("retry", day, type(e).__name__, flush=True)
                time.sleep(60 * (k + 1))
        else:
            sys.exit(f"REFUSED {day}: stopped")
        assert j.get("stat") != "OK" or (j["date"] == day and j["date"] <= LIMIT), "date limit"
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with gzip.open(p, "wb") as f:
            f.write(body)
        with open(RAW + "/manifest.jsonl", "a") as f:
            f.write(json.dumps({"path": f"T86/{day}", "url": URL.format(d=day), "sha256": hashlib.sha256(body).hexdigest(),
                                "stat": j.get("stat"), "utc": dt.datetime.now(dt.timezone.utc).isoformat()}) + "\n")
        n += 1
        time.sleep(2.7)
    print("done", A, Z, "new", n, flush=True)
