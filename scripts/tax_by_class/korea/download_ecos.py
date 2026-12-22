"""Download pre-event months only (January 2004 to May 2019) of the Bank of Korea table 901Y055, stock trading by investor type.
Uses the public "sample" key of the Bank's open interface, which returns ten rows a call. No login. Prints counts, never values.
usage: python -I download_ecos.py OUTDIR"""
import datetime as dt
import hashlib
import json
import os
import sys
import time
import urllib.request

OUT = sys.argv[1]
LAST = 201905  # last month before the first rate change (3 June 2019); later months are never requested
SIDES = {"S22A": "sell", "S22B": "buy"}
WHO = {"": "ALL", "A": "INST", "B": "INDIV", "C": "FOREIGN"}
BASE = "https://ecos.bok.or.kr/api/StatisticSearch/sample/json/kr"


def months():
    return [y * 100 + m for y in range(2004, 2020) for m in range(1, 13) if y * 100 + m <= LAST]


def main():
    os.makedirs(OUT + "/ecos", exist_ok=True)
    ms = months()
    for side in SIDES:
        for who in WHO:
            for i in range(0, len(ms), 10):
                a, b = ms[i], ms[min(i + 9, len(ms) - 1)]
                assert b <= LAST
                name = f"ecos/{side}{who}_{a}_{b}.json"
                if os.path.exists(f"{OUT}/{name}"):
                    continue
                url = f"{BASE}/1/10/901Y055/M/{a}/{b}/{side}{who}/VA"
                req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
                raw = urllib.request.urlopen(req, timeout=40).read()
                rows = json.loads(raw)["StatisticSearch"]["row"]
                assert len(rows) == min(10, len(ms) - i), url
                with open(f"{OUT}/{name}", "wb") as f:
                    f.write(raw)
                rec = {"path": name, "url": url, "sha256": hashlib.sha256(raw).hexdigest(),
                       "utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
                with open(OUT + "/manifest.jsonl", "a") as f:
                    f.write(json.dumps(rec) + "\n")
                time.sleep(0.8)
    print("files", len(os.listdir(OUT + "/ecos")), "months", len(ms))


if __name__ == "__main__":
    main()
