"""Secondary: do members (brokers) with a higher ratio of volume to positions lose more volume when the fee rises?

python members.py dates WORK OUTFILE         -> dates of member files needed (from the fee schedule alone)
python members.py main WORK HOLDDIR OUT      -> the frozen estimate
"""

import json
import pathlib
import sys

import numpy as np
import pandas as pd

from analyze import ols
from params import text

TURN, PRE, POST = (-18, -14), (-8, -4), (1, 5)


def episodes(work):
    ep = pd.read_csv(f"{work}/episodes.csv", parse_dates=["date"])
    f = pd.read_csv(f"{work}/fees.csv", dtype=str, usecols=["date"])
    return ep[ep.clean & (ep.n_ctl > 0)], pd.to_datetime(sorted(f.date.unique()))


def tables(path):
    """{contract: (volume, long, short)}, each a dict member -> lots for the top 20."""
    out, cur = {}, None
    for line in text(path.read_bytes()).splitlines():
        s = line.strip()
        if s.startswith("合约"):
            cur = out.setdefault(s.replace("：", ":").split(":")[1].split()[0], ({}, {}, {}))
        elif s.startswith("品种"):
            cur = None
        elif cur is not None and s[:1].isdigit():
            c = [x.strip().replace(",", "") for x in s.split("|")]
            for k in range(3):
                if len(c) > 2 + 3 * k and c[1 + 3 * k] not in ("-", "") and c[2 + 3 * k].isdigit():
                    cur[k][c[1 + 3 * k]] = float(c[2 + 3 * k])
    return out


def main(work, hold, out):
    ep, days = episodes(work)
    lg = pd.read_csv(f"{work}/legs.csv")
    cache, rows, used = {}, [], 0

    def get(t, c):
        d = days[t].strftime("%Y%m%d")
        if d not in cache:
            p = pathlib.Path(hold) / f"{d}.txt"
            cache[d] = tables(p) if p.exists() else {}
        return cache[d].get(c)

    for r in ep.itertuples():
        L = lg[(lg.e == r.e) & (lg.treated == 1)]
        best = None
        for i in L.id:
            c = i.split("_")[0]
            w = {k: [x for x in (get(r.t + a, c) for a in range(k[0], k[1] + 1)) if x and x[0]] for k in (TURN, PRE, POST)}
            if min(len(v) for v in w.values()) < 4:
                continue
            v = np.mean([sum(x[0].values()) for x in w[PRE]])
            if best is None or v > best[0]:
                best = (v, i, w)
        if best is None:
            continue
        _, i, w = best
        x = float(L[L.id == i].x.iloc[0])
        full = [z for z in w[TURN] + w[PRE] + w[POST] if len(z[0]) == 20 and len(z[1]) == 20 and len(z[2]) == 20]
        if len(full) < sum(len(v) for v in w.values()):
            continue
        used += 1

        def val(tabs, m, k):
            """Mean lots of member m; a day outside the top 20 is set to that day's 20th value (censoring point)."""
            return np.mean([z[k].get(m, min(z[k].values())) for z in tabs])

        for m in set().union(*[z[0] for z in w[PRE]]):
            if sum(m in z[0] for z in w[PRE]) < 3 or sum(m in z[0] for z in w[TURN]) < 3:
                continue
            tu = np.log(val(w[TURN], m, 0) / (val(w[TURN], m, 1) + val(w[TURN], m, 2)))
            rows.append(
                dict(
                    e=r.e,
                    p=r.p,
                    x=x,
                    m=m,
                    T=tu,
                    dy=np.log(val(w[POST], m, 0) / val(w[PRE], m, 0)),
                    dpre=np.log(val(w[PRE], m, 0) / val(w[TURN], m, 0)),
                )
            )
    d = pd.DataFrame(rows)
    res = dict(episodes_used=used, member_episodes=len(d))
    if used >= 10:
        g = d.groupby("e")
        d["T"] = (d["T"] - g["T"].transform("mean")) / d["T"].std()
        d["xT"] = (d.x - d.x.mean()) * d["T"]
        for k in ("dy", "dpre"):
            y = d[k] - g[k].transform("mean")
            b, se, p, G = ols(y, d[["T", "xT"]], d.p)
            b2, se2, p2, G2 = ols(y, d[["T", "xT"]], d.e)
            j = 0 if p[1] >= p2[1] else 1
            res[k] = dict(delta=b[1], se=(se[1], se2[1])[j], p=(p[1], p2[1])[j], cluster=("product", "episode")[j], gamma=b[0])
    pathlib.Path(out, "members.json").write_text(json.dumps(res, indent=1, default=float))
    print(json.dumps(res, indent=1, default=float))


if __name__ == "__main__":
    if sys.argv[1] == "dates":
        e, dd = episodes(sys.argv[2])
        s = {dd[t + a] for t in e.t for w in (TURN, PRE, POST) for a in range(w[0], w[1] + 1)}
        pathlib.Path(sys.argv[3]).write_text("\n".join(f"{x:%Y-%m-%d}" for x in sorted(s)))
        print(len(s), "dates")
    else:
        main(*sys.argv[2:])
