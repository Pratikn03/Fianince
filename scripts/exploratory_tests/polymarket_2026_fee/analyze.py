"""Exploratory test of the 20 November 2026 change of taker fees. Usage: analyze.py power | final
power uses pre-event windows only and writes design.json (weights, detectable effect); final reads it, never rewrites it."""
import json
import os
import pickle
import sys

import numpy as np
from cats import CATS, CHANGE, OLD, WEIGHT
from common import D, DATA, LEN, jload, pload, t0
from scipy import stats

HERE = os.path.dirname(os.path.abspath(__file__))
PLACEBO = [("2026-07-25", "2026-08-08"), ("2026-08-01", "2026-08-15"), ("2026-08-08", "2026-08-22"), ("2026-08-15", "2026-08-29"),
           ("2026-08-22", "2026-09-05"), ("2026-08-29", "2026-09-12"), ("2026-09-05", "2026-09-19"), ("2026-09-12", "2026-09-26"),
           ("2026-09-19", "2026-10-03"), ("2026-09-26", "2026-10-10")]
REAL = ("2026-11-07", "2026-11-21")
HOL_ON, HOL_OFF = ("2026-10-10", "2026-10-24"), ("2026-10-24", "2026-11-07")
HOLDOSE = dict(ALT=0, BTCFAST=0, WEATHER=5, CULTURE=5, ECON=5, MENTIONS=4, FINANCE=4, TECH=4, SPORTS=0, GEO=0)
CUTS = ["ALT", "BTCFAST", "WEATHER", "CULTURE", "ECON", "MENTIONS"]
RISES, ZERO = ["FINANCE", "TECH"], ["SPORTS", "GEO"]
X = np.array([-CHANGE[c] for c in CATS], float)  # dose: cut of the coefficient, in 0.01
NEFF = 5  # placebo pairs that do not overlap
SEED, NBOOT, MINCELL = 20261222, 500, 20
IDX = {c: i for i, c in enumerate(CATS)}


def logit(k, n):
    return np.log((k + .5) / (n - k + .5))


def load(pair, cond):
    """One row per wallet: activity by category before and after, class, tier, dollars."""
    raw = pload(f"{DATA}/wallets/{pair[0]}_{pair[1]}.pkl")
    end, out, cut = t0(pair[0]) + LEN, [], 0
    for w in sorted(raw):
        v = raw[w]
        if v["B"][1]:
            cut += 1
            continue
        nb, np_, db, dp = (np.zeros(len(CATS)) for _ in range(4))
        half, wv, fee, stake, gain, k, mk = np.zeros((2, 2)), 0., 0., 0., 0., 0, set()
        for r in v["B"][0]:
            c, _, closed, win, _ = cond[r[2]]
            if c not in IDX:
                continue
            i, usd = IDX[c], r[5] * r[6]
            nb[i] += 1
            db[i] += usd
            wv += usd * (1 - r[5]) * WEIGHT[c]
            if win >= 0 and r[3] in (0, 1) and closed <= end + 3 * D:
                g = r[6] * r[4] * ((r[3] == win) - r[5])
                gain += g
                fee += r[6] * OLD[c] * r[5] * (1 - r[5])
                stake += usd
                k += 1
                mk.add(r[2])
                half[int(r[2][-1], 16) % 2] += (g, usd)
        for r in v["P"][0]:
            c = cond[r[2]][0]
            if c in IDX:
                np_[IDX[c]] += 1
                dp[IDX[c]] += r[5] * r[6]
        ok = k >= 10 and len(mk) >= 3 and stake > 0
        out.append((nb, np_, db, dp, (1 if gain < fee else 2) if ok else 0, 3 * wv < 2000, gain / stake if ok else np.nan, fee / stake if ok else np.nan,
                    half[0, 0] / half[0, 1] if ok and half[0, 1] else np.nan, half[1, 0] / half[1, 1] if ok and half[1, 1] else np.nan))
    z = list(zip(*out))
    return dict(nb=np.array(z[0]), np=np.array(z[1]), db=np.array(z[2]), dp=np.array(z[3]), cls=np.array(z[4]), tier0=np.array(z[5]), e=np.array(z[6]), f=np.array(z[7]),
                h=np.array(z[8:10]).T, cut=cut, cutP=sum(v["P"][1] for v in raw.values()))


def cells(d, keep, w=None):
    """Continuation and entry counts by category for the wallets in keep; w are bootstrap multiplicities."""
    w = np.ones(len(d["cls"])) if w is None else w
    m = (w * keep)[:, None]
    a, p = d["nb"] > 0, d["np"] > 0
    return np.array([(m * a).sum(0), (m * a * p).sum(0), (m * ~a).sum(0), (m * ~a * p).sum(0)])


def index(q, part="both"):
    n1, k1, n0, k0 = q
    c, e = logit(k1, n1), logit(k0, n0)
    y = c if part == "cont" else e if part == "entry" else (c + e) / 2
    return np.where(n1 >= MINCELL, y, np.nan)


def slope(y, w, x):
    ok = np.isfinite(y) & (w > 0)
    w, x, y = w[ok], x[ok], y[ok]
    x = x - np.average(x, weights=w)
    return float((w * x * y).sum() / (w * x * x).sum())


def contrast(y, w, a, b):
    def m(s):
        i = [IDX[c] for c in s if np.isfinite(y[IDX[c]]) and w[IDX[c]] > 0]
        return np.average(y[i], weights=w[i]) if i else np.nan
    return float(m(a) - m(b))


def weights(Y):
    """Inverse variance over placebo pairs of the index after removing category and pair means; categories missing in over half the pairs get zero."""
    Y = np.array(Y)
    good = np.isfinite(Y).sum(0) > len(Y) / 2
    R = Y - np.nanmean(Y, 0)
    R = R - np.nanmean(R[:, good], 1)[:, None]
    v = np.nanvar(R, 0, ddof=1)
    v = np.where(good, v, np.inf)
    return 1 / np.maximum(v, np.median(v[good]) / 4)


def judge(real, plac, boot=None):
    """Real value less the placebo mean; error from the spread of placebo pairs, 5 non-overlapping pairs, 4 degrees of freedom."""
    p = np.array([q for q in plac if np.isfinite(q)])
    se = p.std(ddof=1) * np.sqrt(1 + 1 / NEFF)
    if boot is not None:
        se = max(se, float(np.std(boot, ddof=1)))
    est, q = real - p.mean(), stats.t.ppf(.975, NEFF - 1)
    t = est / se
    r = np.arange(len(p))
    return dict(est=est, se=se, lo=est - q * se, hi=est + q * se, p=float(2 * stats.t.sf(abs(t), NEFF - 1)), raw=real, placebo=[float(x) for x in p],
                rank_p=float((1 + (np.abs(p - p.mean()) >= abs(est)).sum()) / (1 + len(p))), trend_p=float(stats.linregress(r, p).pvalue))


VARIANTS = {"primary: low-margin wallets, continuation and entry": ("low", "both"), "low-margin, continuation only": ("low", "cont"),
            "low-margin, entry only": ("low", "entry"), "all wallets": ("all", "both"), "other classified wallets": ("high", "both"),
            "low-margin, no taker rebate before or after": ("low0", "both")}


def pick(d, who):
    return {"low": d["cls"] == 1, "all": d["cls"] >= 0, "high": d["cls"] == 2, "low0": (d["cls"] == 1) & d["tier0"]}[who]


def dollars(d):
    def cap(z):
        return np.minimum(z, np.quantile(z[z > 0], .99)).sum() if (z > 0).any() else 0.
    a, b = np.array([cap(d["dp"][:, i]) for i in range(len(CATS))]), np.array([cap(d["db"][:, i]) for i in range(len(CATS))])
    return np.where((a > 0) & (b > 0), np.log(np.maximum(a, 1e-9) / np.maximum(b, 1e-9)), np.nan)


def spread(s):
    """Mean gap in cents between consecutive opposite taker trades at most 5 s apart, by category, from the frame pages."""
    fr, out = pload(f"{DATA}/frame/{s}.pkl"), []
    for c in CATS:
        g = []
        for rows in fr[c].values():
            z = sorted((r[1], r[4] if r[3] == 0 else -r[4], r[5] if r[3] == 0 else 1 - r[5]) for r in rows if r[3] in (0, 1))
            g += [100 * (b[2] - a[2]) * b[1] for a, b in zip(z, z[1:]) if b[1] != a[1] and b[0] - a[0] <= 5]
        out.append(np.mean(g) if len(g) >= 50 else np.nan)
    return np.array(out)


def main(mode):
    cond = pload(f"{DATA}/cond.pkl")
    P = [load(p, cond) for p in PLACEBO]
    out = {"mode": mode, "pairs": {}}
    for p, d in zip(PLACEBO, P):
        out["pairs"]["/".join(p)] = dict(wallets=len(d["cls"]), low=int((d["cls"] == 1).sum()), other=int((d["cls"] == 2).sum()), cut_before=d["cut"], cut_after=d["cutP"], cells=cells(d, d["cls"] == 1).astype(int).tolist())
    Y = {v: [index(cells(d, pick(d, a)), b) for d in P] for v, (a, b) in VARIANTS.items()}
    main_v = next(iter(VARIANTS))
    if mode == "power":
        W = weights(Y[main_v])
        b = np.array([slope(y, W, X) for y in Y[main_v]])
        se = b.std(ddof=1) * np.sqrt(1 + 1 / NEFF)
        rel = []
        for d in P:
            h = d["h"][np.isfinite(d["h"]).all(1)]
            r = stats.spearmanr(h[:, 0], h[:, 1])[0]
            rel.append(2 * r / (1 + r))
        mde = (stats.t.ppf(.975, NEFF - 1) + stats.t.ppf(.8, NEFF - 1)) * se
        c3 = {n: np.array([contrast(y, W, a, ZERO) for y in Y[main_v]]) for n, a in (("cut", CUTS), ("rise", RISES))}
        des = dict(categories=CATS, dose=X.tolist(), weights=(W / W.sum()).tolist(), placebo_slopes=b.tolist(), se=float(se), mde=float(mde), reliability=rel,
                   arm_mde={n: float((stats.t.ppf(.975, 4) + stats.t.ppf(.8, 4)) * v.std(ddof=1) * np.sqrt(1.2)) for n, v in c3.items()},
                   mde_other={v: float((stats.t.ppf(.975, 4) + stats.t.ppf(.8, 4)) * np.std([slope(y, W, X) for y in Y[v]], ddof=1) * np.sqrt(1.2)) for v in VARIANTS},
                   index=[[None if not np.isfinite(q) else round(float(q), 3) for q in y] for y in Y[main_v]], pairs=out["pairs"])
        json.dump(des, open(f"{HERE}/design.json", "w"), indent=1)
        print(json.dumps(des, indent=None)[:6000])
        return
    des = jload(f"{HERE}/design.json")
    W = np.array(des["weights"])
    rng = np.random.default_rng(SEED)
    R, HON, HOFF = load(REAL, cond), load(HOL_ON, cond), load(HOL_OFF, cond)
    for p, d in ((REAL, R), (HOL_ON, HON), (HOL_OFF, HOFF)):
        out["pairs"]["/".join(p)] = dict(wallets=len(d["cls"]), low=int((d["cls"] == 1).sum()), other=int((d["cls"] == 2).sum()), cut_before=d["cut"], cut_after=d["cutP"], cells=cells(d, d["cls"] == 1).astype(int).tolist())
    res = {}
    for v, (a, b) in VARIANTS.items():
        k = pick(R, a)
        y = index(cells(R, k), b)
        n = len(k)
        bs = [slope(index(cells(R, k, np.bincount(rng.integers(0, n, n), minlength=n).astype(float)), b), W, X) for _ in range(NBOOT)]
        res[v] = judge(slope(y, W, X), [slope(q, W, X) for q in Y[v]], bs)
        res[v]["index_real"] = [float(q) for q in y]
        res[v]["index_less_placebo_mean"] = [float(q) for q in y - np.nanmean(Y[v], 0)]
    y, yp = index(cells(R, R["cls"] == 1)), Y[main_v]
    hi, hp = index(cells(R, R["cls"] == 2)), Y["other classified wallets"]
    res["difference: low-margin less other wallets"] = judge(slope(y, W, X) - slope(hi, W, X), [slope(a, W, X) - slope(b, W, X) for a, b in zip(yp, hp)])
    for n, a, b in (("cut categories less zero-change", CUTS, ZERO), ("raised categories less zero-change", RISES, ZERO), ("within crypto: other less BTC 5/15-minute", ["ALT"], ["BTCFAST"]), ("placebo contrast: geopolitics less sports", ["GEO"], ["SPORTS"])):
        res[n] = judge(contrast(y, W, a, b), [contrast(q, W, a, b) for q in yp])
    res["dollars traded by the sampled wallets (log change)"] = judge(slope(dollars(R), W, X), [slope(dollars(d), W, X) for d in P])
    sp = {s: spread(s) for s in {q for p in PLACEBO + [REAL] for q in p}}
    res["spread proxy (cents)"] = judge(slope(sp[REAL[1]] - sp[REAL[0]], W, X), [slope(sp[b] - sp[a], W, X) for a, b in PLACEBO])
    res["spread proxy (cents)"]["levels"] = {s: [None if not np.isfinite(q) else round(float(q), 3) for q in sp[s]] for s in REAL}
    for i, c in enumerate(CATS):
        w = W.copy()
        w[i] = 0
        res[f"primary without {c}"] = judge(slope(y, w, X), [slope(q, w, X) for q in yp])
    H = np.array([HOLDOSE[c] for c in CATS], float)
    for n, d, x in (("October holiday, fees removed", HON, H), ("October holiday, fees restored", HOFF, -H)):
        res[n] = judge(slope(index(cells(d, d["cls"] == 1)), W, x), [slope(q, W, x) for q in yp])
    m, mde = res[main_v], des["mde"]
    rise = res["raised categories less zero-change"]
    if m["trend_p"] < .05:
        verdict = "UNINFORMATIVE"
    elif m["lo"] > 0:
        verdict = "SUPPORTS" if not rise["lo"] > 0 else "UNINFORMATIVE"
    elif m["hi"] < 0:
        verdict = "AGAINST"
    else:
        verdict = "NULL" if mde <= .05 else "UNINFORMATIVE"
    out.update(verdict=verdict, mde=mde, results=res, categories=CATS, dose=X.tolist(), weights=W.tolist())
    json.dump(out, open(f"{HERE}/results.json", "w"), indent=1)
    print("VERDICT", verdict, "MDE", round(mde, 4))
    for n, r in res.items():
        print(f"{n:62s} {r['est']:+.4f} se {r['se']:.4f} [{r['lo']:+.4f},{r['hi']:+.4f}] p {r['p']:.3f} rank {r['rank_p']:.2f} trend {r['trend_p']:.2f}")


if __name__ == "__main__":
    main(sys.argv[1])
