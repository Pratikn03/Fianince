"""Category and resolution of every market that a sampled wallet traded: saved metadata first, then the market endpoint. Usage: lookup.py"""
import concurrent.futures as cf
import glob
import gzip
import json
import os
import pickle

from cats import category
from collect import ts
from common import DATA, get, jload, pload, psave


def rec(r, tags):
    try:
        p = [float(x) for x in json.loads(r.get("outcomePrices") or "[]")]
    except ValueError:
        p = []
    return (category(r.get("feeType"), r.get("slug"), tags), ts(r.get("endDate")), ts(r.get("closedTime")), p.index(1.0) if sorted(p) == [0.0, 1.0] else -1, r.get("feeType"))


def main():
    f = f"{DATA}/cond.pkl"
    have = pload(f) if os.path.exists(f) else {}
    need = {}
    for g in glob.glob(f"{DATA}/wallets/*.pkl"):
        for v in pload(g).values():
            for k in "BP":
                for r in v[k][0]:
                    if r[2] not in have:
                        need[r[2]] = r[7]
    print("needed", len(need), flush=True)
    for g in sorted(glob.glob(f"{DATA}/meta/*.json.gz")):
        for r in jload(g):
            if r["conditionId"] in need:
                have[r["conditionId"]] = rec(r, r["tags"])
                del need[r["conditionId"]]
    print("not in saved metadata", len(need), flush=True)
    todo = sorted(need)

    def ask(a):
        ids, closed = a
        return [(m["conditionId"], rec(m, [t["slug"] for t in m.get("tags") or []])) for m in get("https://gamma-api.polymarket.com/markets", dict(condition_ids=ids, limit=100, closed=closed, include_tag="true"))]

    with cf.ThreadPoolExecutor(12) as ex:
        for closed in ("true", "false"):
            left = [c for c in todo if c not in have]
            for out in ex.map(ask, [(left[i:i + 40], closed) for i in range(0, len(left), 40)]):
                have.update(out)
    left = [c for c in todo if c not in have]
    for c in left:  # not served any more: classify from the slug alone, never resolved
        have[c] = (category("crypto" if "-updown-" in need[c] else "unknown", need[c], ()), 0, 0, -1, None)
    print("still missing", len(left))
    psave(have, f)


if __name__ == "__main__":
    main()
