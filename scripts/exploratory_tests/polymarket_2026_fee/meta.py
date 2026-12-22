"""Market metadata by scheduled end date. Usage: meta.py START [START ...]. Refuses post-event windows unless FREEZE.txt exists."""
import concurrent.futures as cf
import gzip
import json
import os
import sys

from common import D, DATA, EVENT, LEN, get, iso, t0

KEEP = ("conditionId", "slug", "feeType", "endDate", "createdAt", "closedTime", "volumeNum", "outcomePrices", "clobTokenIds", "version")


def chunk(a):
    out, cur = [], None
    while True:
        p = dict(closed="true", limit=100, end_date_min=iso(a), end_date_max=iso(a + D // 4 - 1))
        if cur:
            p["after_cursor"] = cur
        r = get("https://gamma-api.polymarket.com/events/keyset", p)
        for e in r["events"]:
            tags = [t["slug"] for t in e.get("tags") or []]
            for m in e.get("markets", []):
                out.append(dict({k: m.get(k) for k in KEEP}, eid=e["id"], eslug=e["slug"], tags=tags))
        cur = r.get("next_cursor")
        if not cur or not r["events"]:
            return out


if __name__ == "__main__":
    os.makedirs(f"{DATA}/meta", exist_ok=True)
    for s in sys.argv[1:]:
        a = t0(s)
        if a + LEN + 3 * D > EVENT and not os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "FREEZE.txt")):
            sys.exit("post-event window before the freeze: refused")
        with cf.ThreadPoolExecutor(12) as ex:
            rows = [r for c in ex.map(chunk, range(a, a + LEN, D // 4)) for r in c]
        rows = list({r["conditionId"]: r for r in rows}.values())
        json.dump(rows, gzip.open(f"{DATA}/meta/{s}.json.gz", "wt"))
        print(s, len(rows), flush=True)
