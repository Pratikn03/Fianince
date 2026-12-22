"""Polite downloader of free TWSE daily reports. One request at a time, with a pause; stops when refused. Prints no market data.
Hard limit: no date after 2018-12-28 (2019-01-02 to 2023-12-29 is a reserved holdout).
usage: python download_twse.py RAWDIR DEVCACHE KIND FROM TO   (dates YYYYMMDD; KIND = IDX FMTQIK TWTB4U BFI82U MARGN MI)"""
import datetime as dt
import glob
import gzip
import hashlib
import json
import os
import sys
import time
import urllib.request

LIMIT = "20181228"
B = "https://www.twse.com.tw/rwd/zh/"
URL = {
    "IDX": B + "TAIEX/MI_5MINS_HIST?date={d}&response=json",
    "FMTQIK": B + "afterTrading/FMTQIK?date={d}&response=json",
    "TWTB4U": B + "dayTrading/TWTB4U?date={d}&selectType=All&response=json",
    "BFI82U": B + "fund/BFI82U?type=day&dayDate={d}&response=json",
    "MARGN": B + "marginTrading/MI_MARGN?date={d}&selectType=ALL&response=json",
    "MI": B + "afterTrading/MI_INDEX?date={d}&type=ALLBUT0999&response=json",
}
MONTHLY = ("IDX", "FMTQIK")


def roc(s):
    y, m, d = s.split("/")
    return f"{int(y) + 1911}{m}{d}"


def fetch(raw, kind, d):
    assert d <= LIMIT, "date limit"
    p = f"{raw}/{kind}/{d}.json.gz"
    if os.path.exists(p):
        return False
    for k in range(4):
        try:
            q = urllib.request.Request(URL[kind].format(d=d), headers={"User-Agent": "Mozilla/5.0 (research downloader)"})
            body = urllib.request.urlopen(q, timeout=60).read()
            j = json.loads(body)
            break
        except Exception as e:
            print("retry", kind, d, type(e).__name__, flush=True)
            time.sleep(60 * (k + 1))
    else:
        sys.exit(f"REFUSED {kind} {d}: stopped")
    if kind in MONTHLY:
        assert all(roc(r[0]) <= LIMIT for r in j.get("data", [])), "date limit"
    else:
        assert str(j.get("date", d)) <= LIMIT, "date limit"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with gzip.open(p, "wb") as f:
        f.write(body)
    rec = {"path": f"{kind}/{d}", "url": URL[kind].format(d=d), "sha256": hashlib.sha256(body).hexdigest(),
           "stat": j.get("stat"), "utc": dt.datetime.now(dt.timezone.utc).isoformat()}
    with open(raw + "/manifest.jsonl", "a") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return True


def tradedays(raw, cache):
    out = set()
    for f in glob.glob(cache + "/FMTQIK/*.json.gz") + glob.glob(raw + "/FMTQIK/*.json.gz"):
        out |= {roc(r[0]) for r in json.load(gzip.open(f)).get("data", [])}
    return sorted(d for d in out if d <= LIMIT)


if __name__ == "__main__":
    RAW, CACHE, KIND, A, Z = sys.argv[1:6]
    assert Z <= LIMIT, "date limit"
    if KIND in MONTHLY:
        days = [f"{y}{m:02d}01" for y in range(2013, 2019) for m in range(1, 13)]
    else:
        days = tradedays(RAW, CACHE)
    n = 0
    for day in days:
        if A <= day <= Z and fetch(RAW, KIND, day):
            n += 1
            time.sleep(2.7)
    print("done", KIND, A, Z, "new", n, flush=True)
