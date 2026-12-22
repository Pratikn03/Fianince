"""Frame pages (latest 1000 taker trades of hash-ordered markets) and wallet histories.
Usage: collect.py index | frame START... | wallets B_START P_START [N]. Refuses post-event windows before the freeze."""
import collections
import concurrent.futures as cf
import glob
import gzip
import hashlib
import json
import os
import pickle
import sys

import numpy as np
from cats import CATS, category
from common import COUNT, D, DATA, EVENT, LEN, dt, get, jload, pload, psave, t0

V = "https://data-api.polymarket.com/v2/trades"
FROZEN = os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "FREEZE.txt"))
CAP = 10  # pages of 1000 taker trades per wallet and window


def guard(a):
    if a + LEN > EVENT and not FROZEN:
        sys.exit("post-event window before the freeze: refused")


def ts(x):
    return int(dt.datetime.fromisoformat(x.replace("Z", "+00:00").replace("+00:00", "").replace(" ", "T")[:19] + "+00:00").timestamp()) if x else 0


def h(x):
    return hashlib.sha256(x.encode()).hexdigest()


def index():
    """One record per market with volume: category, end, created, closed, volume, winning index, slug, event."""
    ix = {}
    for f in sorted(glob.glob(f"{DATA}/meta/*.json.gz")):
        for r in jload(f):
            if not (r["volumeNum"] or 0) > 0 or not r["endDate"]:
                continue
            try:
                p = [float(x) for x in json.loads(r["outcomePrices"] or "[]")]
            except ValueError:
                p = []
            win = p.index(1.0) if sorted(p) == [0.0, 1.0] else -1
            ix[r["conditionId"]] = (category(r["feeType"], r["slug"], r["tags"]), ts(r["endDate"]), ts(r["createdAt"]), ts(r["closedTime"]), float(r["volumeNum"]), win)
    psave(ix, f"{DATA}/index.pkl")
    print("index", len(ix), collections.Counter(v[0] for v in ix.values()))


def pull(params, lo, hi, cap):
    rows, n = [], 0
    p = dict(params, limit=1000)
    while True:
        j = get(V, p)
        n += 1
        for r in j["data"]:
            if lo <= r["timestamp"] < hi:
                rows.append((r["proxy_wallet"], r["timestamp"], r["condition_id"], r.get("outcome_index", 999), 1 if r["side"] == "BUY" else -1, r["price"], r["size"], r["event_slug"] or r["slug"] or ""))
        c = j["pagination"].get("next_cursor")
        if not c or n >= cap:
            return rows, bool(c)
        p["cursor"] = c


def frame(s):
    a = t0(s)
    guard(a)
    out = f"{DATA}/frame/{s}.pkl"
    if os.path.exists(out):
        return
    ix = pload(f"{DATA}/index.pkl")
    by = collections.defaultdict(list)
    for c, v in ix.items():
        if a <= v[1] < a + LEN and v[0] in CATS:
            by[v[0]].append(c)
    res = {}
    with cf.ThreadPoolExecutor(20) as ex:
        for k in CATS:
            order = sorted(by[k], key=lambda c: h(f"frame|{c}"))[:240]
            tr, seen, used = {}, set(), 0
            for i in range(0, len(order), 40):
                for c, (rows, _) in zip(order[i:i + 40], ex.map(lambda c: pull(dict(condition=c), a, a + LEN, 1), order[i:i + 40])):
                    tr[c] = rows
                    seen |= {r[0] for r in rows}
                used = i + 40
                if len(seen) >= 700:
                    break
            res[k] = tr
            print(s, k, "markets", len(by[k]), "used", min(used, len(order)), "wallets", len(seen), flush=True)
    os.makedirs(f"{DATA}/frame", exist_ok=True)
    psave(res, out)


def wallets(b, p, n):
    a, z = t0(b), t0(p)
    guard(a)
    guard(z)
    out = f"{DATA}/wallets/{b}_{p}.pkl"
    if os.path.exists(out):
        return
    fr = pload(f"{DATA}/frame/{b}.pkl")
    who = {}
    for k in CATS:
        w = sorted({r[0] for rows in fr[k].values() for r in rows}, key=lambda w: h(f"{b}|{k}|{w}"))[:n]
        for x in w:
            who.setdefault(x, []).append(k)

    def one(w):
        return w, dict(strata=who[w], B=pull(dict(user=w, start=a, end=a + LEN - 1), a, a + LEN, CAP), P=pull(dict(user=w, start=z, end=z + LEN - 1), z, z + LEN, CAP))

    with cf.ThreadPoolExecutor(20) as ex:
        res = dict(ex.map(one, list(who)))
    os.makedirs(f"{DATA}/wallets", exist_ok=True)
    psave(res, out)
    print(b, p, "wallets", len(res), "rows", sum(len(v["B"][0]) + len(v["P"][0]) for v in res.values()), "cut B", sum(v["B"][1] for v in res.values()), "cut P", sum(v["P"][1] for v in res.values()), "requests", COUNT[0], flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "index":
        index()
    elif sys.argv[1] == "frame":
        for q in sys.argv[2:]:
            frame(q)
    else:
        wallets(sys.argv[2], sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 250)
