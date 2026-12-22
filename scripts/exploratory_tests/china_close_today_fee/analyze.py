"""Exploratory event study of close-today fee changes on Zhengzhou futures. Frozen with PLAN.md; see there for definitions.

python analyze.py mde   DATA OUT   -> noise and minimum detectable effect from 2017 only (before the event sample)
python analyze.py main  DATA OUT   -> the frozen estimates
DATA holds fees.csv, episodes.csv, legs.csv, quotes.csv (event sample) and quotes2017.csv.
"""

import json
import sys

import numpy as np
import pandas as pd
from scipy import stats

from events import POST, PRE, PRE2, delivery

MINV, MINOI, NMIN, K, NPERM = 100, 100, 8, 5, 4999
SEED = 20261222


def panel(path):
    q = pd.read_csv(path, dtype={"date": str})
    q["date"] = pd.to_datetime(q.date)
    days = pd.DatetimeIndex(sorted(q.date.unique()))
    q["t"] = q.date.map({d: i for i, d in enumerate(days)})
    q["id"] = q.c + "_" + [delivery(c, d).strftime("%Y%m") for c, d in zip(q.c, q.date, strict=True)]
    v = q.pivot(index="t", columns="id", values="vol")
    oi = q.pivot(index="t", columns="id", values="oi")
    return dict(days=days, v=v, oi=oi, y=np.log(v + 1) - np.log(oi.shift(1) + 1), lv=np.log(v + 1), lo=np.log(oi + 1))


def wm(a, t, w, ids):
    s = a.reindex(columns=ids).loc[t + w[0] : t + w[1]]
    return s.mean().where(s.notna().sum() >= NMIN)


def liquid(P, t, ids):
    return [
        i
        for i in ids
        if i in P["v"].columns and wm(P["v"], t, PRE, [i]).iloc[0] >= MINV and wm(P["oi"], t, PRE, [i]).iloc[0] >= MINOI
    ]


def did(P, t, tr, ct, k="y", a=PRE, b=POST):
    d = wm(P[k], t, b, tr + ct) - wm(P[k], t, a, tr + ct)
    x, c = d[tr].dropna(), d[ct].dropna()
    return x.mean() - c.mean() if len(x) and len(c) else np.nan


def ols(y, X, g):
    """OLS with CR1 errors clustered by g; returns b, se, p from t(G-1)."""
    y, X = np.asarray(y, float), np.asarray(X, float)
    b, *_ = np.linalg.lstsq(X, y, rcond=None)
    u, A = y - X @ b, np.linalg.pinv(X.T @ X)
    S = pd.DataFrame(X * u[:, None]).groupby(np.asarray(g)).sum().to_numpy()
    G, (n, k) = len(S), X.shape
    if G < 3:
        return b, np.full(k, np.nan), np.full(k, np.nan), G
    V = A @ (S.T @ S) @ A * G / (G - 1) * (n - 1) / (n - k)
    se = np.sqrt(np.diag(V))
    return b, se, 2 * stats.t.sf(np.abs(b / se), G - 1), G


def slope(d, y, ctrl=None, seed=SEED):
    """Slope of y on x with an intercept: the larger SE of product and month clusters; permutation p over episodes."""
    cols = [y] + ([ctrl] if ctrl else [])
    d = d.dropna(subset=cols)
    if len(d) < 10 or d.x.nunique() < 3:
        return dict(n=len(d))
    X = np.column_stack([np.ones(len(d)), d.x] + ([d[ctrl]] if ctrl else []))
    r = {}
    for nm, g in (("product", d.p), ("month", d.date.dt.strftime("%Y%m"))):
        b, se, p, G = ols(d[y], X, g)
        r[nm] = (se[1], p[1], G)
    rng = np.random.default_rng(seed)
    yy = np.asarray(d[y], float)
    xx = np.asarray(d.x, float)
    if ctrl:
        Z = np.column_stack([np.ones(len(d)), d[ctrl]])
        yy, xx = (a - Z @ np.linalg.lstsq(Z, a, rcond=None)[0] for a in (yy, xx))
    xx, yy = xx - xx.mean(), yy - yy.mean()
    pb = np.array([rng.permutation(xx) @ yy for _ in range(NPERM)]) / (xx @ xx)
    pp = (1 + (np.abs(pb) >= abs(xx @ yy / (xx @ xx)) - 1e-12).sum()) / (NPERM + 1)
    w = max(r, key=lambda k: r[k][1])
    se, p, G = r[w]
    q = stats.t.ppf(0.975, G - 1)
    return dict(
        b=b[1],
        se=se,
        ci=[b[1] - q * se, b[1] + q * se],
        p=max(p, pp),
        p_cluster={k: v[1] for k, v in r.items()},
        p_perm=pp,
        intercept=b[0],
        n=len(d),
        products=int(d.p.nunique()),
        cluster_used=w,
    )


def mean(d, y):
    d = d.dropna(subset=[y])
    if len(d) < 5:
        return dict(n=len(d))
    out = {}
    for nm, g in (("product", d.p), ("month", d.date.dt.strftime("%Y%m"))):
        b, se, p, G = ols(d[y], np.ones((len(d), 1)), g)
        out[nm] = (b[0], se[0], p[0], G)
    w = max(out, key=lambda k: out[k][2] if np.isfinite(out[k][2]) else -1)
    return dict(b=out[w][0], se=out[w][1], p=out[w][2], n=len(d), products=int(d.p.nunique()), cluster_used=w)


def matched(P, t, tr, pool, deliv):
    """Mean gap in y change between each treated contract and its K nearest contracts of other products on pre-window traits."""
    ids = tr + pool
    m0, m1 = wm(P["y"], t, PRE, ids), wm(P["y"], t, PRE2, ids)
    dy = wm(P["y"], t, POST, ids) - m0
    Z = pd.DataFrame(
        dict(
            lev=m0,
            burst=m0 - m1,
            oi=wm(P["lo"], t, PRE, ids),
            vol=wm(P["lv"], t, PRE, ids),
            dist=np.log([max((deliv[i] - P["days"][t]).days, 1) for i in ids]),
        ),
        index=ids,
    )
    ok = Z.dropna().index.intersection(dy.dropna().index)
    T, C = [i for i in tr if i in ok], [i for i in pool if i in ok]
    if not T or len(C) < K:
        return np.nan
    Zs = Z.loc[ok] / Z.loc[C].std().replace(0, 1)
    g = [dy[i] - dy[((Zs.loc[C] - Zs.loc[i]) ** 2).sum(axis=1).nsmallest(K).index].mean() for i in T]
    return float(np.mean(g))


def main(data, out):
    P = panel(f"{data}/quotes.csv")
    ep = pd.read_csv(f"{data}/episodes.csv", parse_dates=["date"], dtype={"months": str})
    lg = pd.read_csv(f"{data}/legs.csv")
    from events import load

    f = load(f"{data}/fees.csv")
    deliv = f.groupby("id").deliv.first()
    pos = {d: i for i, d in enumerate(P["days"])}
    R = f.pivot(index="date", columns="id", values="R").reindex(P["days"])
    chg = (R.diff() != 0) & R.notna() & R.shift().notna()
    rows, nodate = [], 0
    for r in ep.itertuples():
        if r.date not in pos:
            nodate += 1
            continue
        t = pos[r.date]
        L = lg[lg.e == r.e]
        tr = liquid(P, t, list(L[L.treated == 1].id))
        ct = liquid(P, t, list(L[L.treated == 0].id))
        if not tr:
            continue
        x = float(L[(L.treated == 1) & L.id.isin(tr)].x.mean())
        o = dict(
            e=r.e,
            p=r.p,
            date=r.date,
            x=x,
            clean=r.clean,
            ctonly=r.ctonly,
            sched=r.sched,
            nprod=r.nprod,
            n_tr=len(tr),
            n_ct=len(ct),
            dm=r.dm,
        )
        if ct:
            o |= dict(
                y=did(P, t, tr, ct), pre=did(P, t, tr, ct, a=PRE2, b=PRE), lv=did(P, t, tr, ct, "lv"), lo=did(P, t, tr, ct, "lo")
            )
            bins = [(-23, -19), (-18, -14), (-13, -9), (-8, -4), (-3, 0), (1, 5), (6, 10)]
            for a in bins:
                dd = P["y"].reindex(columns=tr + ct).loc[t + a[0] : t + a[1]].mean() - wm(P["y"], t, PRE, tr + ct)
                o[f"b{a[0]}"] = dd[tr].mean() - dd[ct].mean()
        lo, hi = t + PRE2[0], t + POST[1]
        cand = [
            i
            for i in R.columns
            if i[:2] != r.p
            and i in P["v"].columns
            and pd.notna(R.iloc[lo][i])
            and pd.notna(R.iloc[hi][i])
            and deliv[i] > P["days"][hi]
            and not chg[i].iloc[lo + 1 : hi + 1].any()
        ]
        o["m"] = matched(P, t, tr, liquid(P, t, cand), deliv)
        rows.append(o)
    d = pd.DataFrame(rows)
    d.to_csv(f"{out}/episode_estimates.csv", index=False)
    c = d[d.clean].copy() if PRIMARY_CLEAN else d.copy()
    res = dict(frozen="see FREEZE.txt", n_all=len(d), n_primary_sample=len(c), dates_missing=nodate)
    res["primary"] = slope(c, "y")
    res["pretrend"] = slope(c, "pre")
    res["matched"] = slope(c, "m")
    res["cuts_mean"] = mean(c[c.x < 0], "y")
    res["rises_mean"] = mean(c[c.x > 0], "y")
    res["cuts_matched_mean"] = mean(c[c.x < 0], "m")
    res["rises_matched_mean"] = mean(c[c.x > 0], "m")
    res["cuts_pre_mean"] = mean(c[c.x < 0], "pre")
    res["broad_3plus_products_same_day"] = slope(c[c.nprod >= 3], "y")
    res["control_for_pretrend"] = slope(c, "y", "pre")
    res["log_volume"] = slope(c, "lv")
    res["log_open_interest"] = slope(c, "lo")
    res["all_episodes"] = slope(d, "y")
    res["all_episodes_pretrend"] = slope(d, "pre")
    res["all_episodes_margin_covariate"] = slope(d, "y", "dm")
    res["all_episodes_matched"] = slope(d, "m")
    res["all_cuts_mean"] = mean(d[d.x < 0], "y")
    res["scheduled_mean"] = mean(c[c.sched], "y")
    res["scheduled_matched_mean"] = mean(c[c.sched], "m")
    res["scheduled_pre_mean"] = mean(c[c.sched], "pre")
    res["close_today_fee_only"] = slope(c[c.ctonly], "y")
    res["path"] = {k: slope(c, k) for k in d.columns if k.startswith("b-") or k in ("b1", "b6")}
    # placebo dates: every episode moved 30 trading days earlier, keeping legs with no change around that date
    pl = []
    for r in ep[ep.e.isin(c.e)].itertuples():
        t = pos[r.date] - 30
        if t + PRE2[0] < 0:
            continue
        L = lg[lg.e == r.e]
        ok = [i for i in L.id if i in chg.columns and not chg[i].iloc[t + PRE[0] + 1 : t + POST[1] + 1].any()]
        tr = liquid(P, t, [i for i in L[L.treated == 1].id if i in ok])
        ct = liquid(P, t, [i for i in L[L.treated == 0].id if i in ok])
        if tr and ct:
            pl.append(dict(p=r.p, date=r.date, x=r.x, y=did(P, t, tr, ct)))
    res["placebo_minus30"] = slope(pd.DataFrame(pl), "y")
    res["verdict"] = verdict(res)
    json.dump(res, open(f"{out}/results.json", "w"), indent=1, default=float)
    print(json.dumps(res, indent=1, default=float))


def verdict(r):
    a, pre, m, cut = r["primary"], r["pretrend"], r["matched"], r["cuts_mean"]
    if "p" not in a or "p" not in pre:
        return "UNINFORMATIVE: too few episodes"
    if pre["p"] < 0.10:
        return "UNINFORMATIVE: pre-trend"
    if a["p"] < 0.05 and a["b"] > 0:
        return "AGAINST"
    if a["p"] < 0.05:
        good = m.get("b", 1) < 0 and m.get("p", 1) < 0.10 and cut.get("b", -1) > 0
        return "SUPPORTS" if good else "UNINFORMATIVE: matched-burst or cuts check failed"
    return "NULL" if a["ci"][0] > -SESOI else "UNINFORMATIVE: interval includes the effect of interest"


def mde(data, out, reps=300):
    """Placebo episodes in 2017 (quotes only): real x values, products and month offsets drawn at random; SD of the slope."""
    P = panel(f"{data}/quotes2017.csv")
    ep = pd.read_csv(f"{data}/episodes.csv")
    ep = ep[(ep.n_ctl > 0) & (ep.clean if PRIMARY_CLEAN else True)]
    rng = np.random.default_rng(SEED)
    T = len(P["days"])
    cache = {}
    for t in range(24, T - 11):
        ids = [i for i in P["v"].columns if pd.Timestamp(int(i[-6:-2]), int(i[-2:]), 1) > P["days"][t + 10]]
        d = wm(P["y"], t, POST, ids) - wm(P["y"], t, PRE, ids)
        liq = set(d.dropna().index) & set(liquid(P, t, ids)) if t % 5 == 0 else set()
        by = {}
        for i in liq:
            by.setdefault(i[:2], []).append(i)
        # the leg most traded before the date plays the treated contract, as fee changes fall on active contracts
        v = wm(P["lv"], t, PRE, ids)
        for L in by.values():
            if len(L) >= 2:
                h = max(L, key=lambda i: v[i])
                cache.setdefault(t, []).append(d[h] - d[[i for i in L if i != h]].mean())
    pool = np.array([z for L in cache.values() for z in L])
    n = len(ep)
    bs = []
    for _ in range(reps):
        y = rng.choice(pool, n)
        x = ep.x.to_numpy() - ep.x.mean()
        bs.append(x @ y / (x @ x))
    x = ep.x.to_numpy()
    s = dict(
        n=n, pool=len(pool), sd_did=pool.std(ddof=1), mean_did=pool.mean(), sd_x=x.std(ddof=1), sd_slope=float(np.std(bs, ddof=1))
    )
    s["mde80_iid"] = 2.8 * s["sd_slope"]
    # episodes on one date share shocks: inflate by a same-month design effect
    L = [z for z in cache.values() if len(z) > 1]
    pairs = [((a - pool.mean()) * (b - pool.mean())) for z in L for i, a in enumerate(z) for b in z[i + 1 :]]
    rho = max(0.0, float(np.mean(pairs) / pool.var()))
    mm = ep.groupby(ep.date.astype(str).str[:7]).size()
    deff = 1 + rho * ((mm**2).sum() / mm.sum() - 1)
    s |= dict(rho=rho, deff=float(deff), mde80=2.8 * s["sd_slope"] * float(np.sqrt(deff)))
    json.dump(s, open(f"{out}/mde.json", "w"), indent=1, default=float)
    print(json.dumps(s, indent=1, default=float))


PRIMARY_CLEAN = True
SESOI = 0.25

if __name__ == "__main__":
    {"main": main, "mde": mde}[sys.argv[1]](sys.argv[2], sys.argv[3])
