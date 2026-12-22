"""Build the list of fee episodes from fees.csv only (no trading outcome is read). Writes episodes.csv, legs.csv."""

import sys

import numpy as np
import pandas as pd

PRE2, PRE, POST = (-23, -14), (-13, -4), (1, 10)


def delivery(c, date):
    """First day of the delivery month; the year digit is resolved against the quote date."""
    y, m = date.year // 10 * 10 + int(c[2]), int(c[3:5])
    if y < date.year - 1:
        y += 10
    return pd.Timestamp(y, m, 1)


def load(path):
    f = pd.read_csv(path, dtype={"date": str, "mode": str, "poslim": str, "tradelim": str})
    f["date"] = pd.to_datetime(f["date"])
    f = f.dropna(subset=["fee", "ct"])
    f["R"] = f.fee + f.ct
    # contract codes recur after ten years: the delivery month makes the id unique
    f["deliv"] = [delivery(c, d) for c, d in zip(f.c, f.date, strict=True)]
    f["id"] = f.c + "_" + f.deliv.dt.strftime("%Y%m")
    f["p"] = f.c.str[:2]
    return f


def main(path, out):
    f = load(path)
    days = pd.DatetimeIndex(sorted(f.date.unique()))
    pos = {d: i for i, d in enumerate(days)}
    f["t"] = f.date.map(pos)
    f = f.sort_values(["id", "t"])
    piv = {k: f.pivot(index="t", columns="id", values=k) for k in ("R", "ct", "fee", "margin", "limit")}
    mode = f.assign(m=f["mode"].fillna("").map({"比例值": 1.0}).fillna(0.0)).pivot(index="t", columns="id", values="m")
    prod = f.groupby("id").p.first()
    deliv = f.groupby("id").deliv.first()
    ch = (piv["ct"].diff() != 0) & piv["ct"].notna() & piv["ct"].shift().notna()
    anych = ch | ((piv["fee"].diff() != 0) & piv["fee"].notna() & piv["fee"].shift().notna())
    modech = (mode.diff() != 0) & mode.notna() & mode.shift().notna()
    rows, legs, drop = [], [], {}

    def bump(k):
        drop[k] = drop.get(k, 0) + 1

    n = len(days)
    for t in range(1, n):
        ids = ch.columns[ch.loc[t]]
        for p in sorted({prod[i] for i in ids}):
            bump("0 raw product-days with a close-today change")
            lo, hi = t + PRE[0], t + POST[1]
            if t + PRE2[0] < 0 or hi >= n:
                bump("1 window outside data")
                continue
            tr = [i for i in ids if prod[i] == p]
            same = [
                i
                for i in ch.columns
                if prod[i] == p and pd.notna(piv["R"].at[lo, i]) and pd.notna(piv["R"].at[hi, i]) and deliv[i] > days[hi]
            ]
            other = anych.loc[lo + 1 : hi].drop(index=t)
            good = [
                i
                for i in tr
                if i in same
                and not other[i].any()
                and not modech[i].loc[lo + 1 : hi].any()
                and piv["R"].at[t, i] > 0
                and piv["R"].at[t - 1, i] > 0
            ]
            if not good:
                bump("2 treated leg reversed/changed again in window, near delivery, or unit of the fee changed")
                continue
            xs = {i: float(np.log(piv["R"].at[t, i] / piv["R"].at[t - 1, i])) for i in good}
            good = [i for i in good if xs[i] != 0]
            if not good or len({np.sign(xs[i]) for i in good}) > 1:
                bump("3 mixed or zero change")
                continue
            ctl = [i for i in same if not anych[i].loc[lo + 1 : hi].any() and not modech[i].loc[lo + 1 : hi].any()]
            x = float(np.mean(list(xs.values())))

            def gap(k, g=good, ct=ctl, a=t + PRE[1], b=hi):
                """Log change of margin or price limit from day -4 to +10, treated minus control (minus zero if no control)."""
                d = np.log(piv[k].loc[b]) - np.log(piv[k].loc[a])
                z = d[g].mean() - (d[ct].mean() if ct else 0.0)
                return 0.0 if pd.isna(z) else float(z)

            e = f"{p}{days[t]:%Y%m%d}"
            dm, dl = gap("margin"), gap("limit")
            feeonly = all(piv["fee"].at[t, i] == piv["fee"].at[t - 1, i] for i in good)
            rows.append(
                dict(
                    e=e,
                    p=p,
                    date=days[t],
                    t=t,
                    x=x,
                    n_tr=len(good),
                    n_ctl=len(ctl),
                    clean=abs(dm) < 0.10 and abs(dl) < 0.10,
                    dm=dm,
                    ctonly=feeonly,
                    months=",".join(sorted(i[3:5] for i in good)),
                )
            )
            legs += [dict(e=e, id=i, treated=1, x=xs[i]) for i in good]
            legs += [dict(e=e, id=i, treated=0, x=0.0) for i in ctl]
    ep = pd.DataFrame(rows)
    # calendar-scheduled: on the first trading day of a month, and the same product changed its fee in the same direction, for a
    # contract the same number of months from delivery, on the first trading day of at least two other months.
    leg = pd.DataFrame(legs)

    def gapm(i, d):
        return (deliv[i].year - d.year) * 12 + deliv[i].month - d.month

    hist = [
        (prod[i], np.sign(piv["R"].at[t, i] - piv["R"].at[t - 1, i]), gapm(i, days[t]), days[t])
        for t in range(1, n)
        if days[t].month != days[t - 1].month
        for i in ch.columns[ch.loc[t]]
    ]
    seen = {}
    for p, s, g, d in hist:
        seen.setdefault((p, s, g), set()).add(d)

    def sched(r):
        ids = leg[(leg.e == r.e) & (leg.treated == 1)].id
        return all(r.date in (q := seen.get((r.p, np.sign(r.x), gapm(i, r.date)), set())) and len(q) >= 3 for i in ids)

    ep["sched"] = [sched(r) for r in ep.itertuples()]
    ep["nprod"] = ep.groupby("date").p.transform("nunique")
    ep.to_csv(f"{out}/episodes.csv", index=False)
    leg.to_csv(f"{out}/legs.csv", index=False)
    for k in sorted(drop):
        print(k, drop[k])
    w = ep[ep.n_ctl > 0]
    print("episodes", len(ep), "with same-product controls", len(w), "products", w.p.nunique())
    print(w.assign(up=w.x > 0).groupby("up")[["clean", "ctonly", "sched"]].agg(["sum", "count"]))
    print(w.x.describe())


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
