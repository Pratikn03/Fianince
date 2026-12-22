"""Amendment 4: checks added after the results were seen. usage: posthoc.py RESULTS.json"""
import json, math, os, sys
import numpy as np
from scipy.optimize import minimize
from scipy.stats import chi2, spearmanr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gradient as G, run, tables as T
def one_floor(year):
    """Year to next year, second-year volumes known only for the ten largest listed paths of all classes together."""
    P = T.paths(run.Q[year + 1]); after = {}
    for a, b in P.values(): after.update({k: v[0] for k, v in b["rows"].items()})
    top = dict(sorted(after.items(), key=lambda x: -x[1])[:10]); f = min(top.values())
    return [(c, k, run.clip(p / mw), math.log(top.get(k, f) / mw), k in top, mw) for c, (a, b) in P.items()
            for k, (mw, p) in a["rows"].items() if not run.gone(k, run.PLAN + run.MORE)]
def intervals(rows, draws=1999, need=4, seed=5):
    """Bootstrap without class effects (with them, small resamples fit perfectly) that keeps every resample with at least `need`
    different paths seen; the frozen code kept only those with more than columns + 2. And the profile-likelihood interval, with class effects."""
    X, y, s = G.design(rows); p = G.fit(X, y, s); rng = np.random.default_rng(seed); cat = np.array([v[0] for v in rows]); bs = []; frozen_kept = 0; X0 = G.design(rows, False)[0]; p0 = G.fit(X0, y, s)
    for _ in range(draws):
        i = np.concatenate([rng.choice(np.flatnonzero(cat == c), (cat == c).sum()) for c in np.unique(cat)])
        frozen_kept += s[i].sum() > X.shape[1] + 2
        if len(set(i[s[i]])) >= need:
            try: bs.append(G.fit(X0[i], y[i], s[i], p0)[0])
            except (OverflowError, ValueError): pass
    base = G.nll(p, X, y, s)
    def dev(b):                                                   # refit the rest with the slope held at b
        f = minimize(lambda q: G.nll(np.append(np.append(b, q[:-1]), max(q[-1], -4)), X, y, s), p[1:], method="Nelder-Mead", options=dict(maxiter=20000, maxfev=20000, xatol=1e-7, fatol=1e-9))
        return 2 * (f.fun - base)
    ends = []
    for sg in (-1, 1):
        a, h = 0.0, 0.25
        while dev(p[0] + sg * h) < 3.841 and h < 60: a, h = h, 2 * h
        for _ in range(25):
            m = (a + h) / 2
            if dev(p[0] + sg * m) < 3.841: a = m
            else: h = m
        ends.append(float(p[0] + sg * a))
    return dict(bootstrap_all=[float(v) for v in np.quantile(bs, [.025, .975])] if len(bs) > draws / 2 else None, kept=len(bs), frozen_code_kept=int(frozen_kept),
                draws=draws, share_below_zero=float(np.mean(np.array(bs) <= 0)) if bs else None, profile=ends, p_lr=float(chi2.sf(dev(0.0), 1)))
def by_location(rows):
    X, y, s = G.design(rows); p = G.fit(X, y, s); out = {}
    for loc in sorted({e for r in rows for e in r[1]}):
        sub = [r for r in rows if loc not in r[1]]; X, y, s = G.design(sub)
        if len(sub) < len(rows) and s.sum() >= 3: out[loc] = (float(G.fit(X, y, s)[0]), len(sub), int(s.sum()))
    w = min(out, key=lambda k: out[k][0]); return dict(lowest=out[w], lowest_when_dropping=w, highest=max(v[0] for v in out.values()))
r = json.load(open(sys.argv[1])); a = run.frozen_rows(run.PLAN + run.MORE); q = run.q4_rows(2020, ["NORTHWEST", "NIPSCO"])[0]; o = {}
for y in (2018, 2019):
    z = one_floor(y)
    X, yy, sn = G.design(z); o[f"placebo_one_floor_{y}"] = dict(n=len(z), observed=int(sn.sum()), slope=float(G.fit(X, yy, sn)[0]), **intervals(z)) if sn.sum() >= 3 else dict(n=len(z), observed=int(sn.sum()))
o["a_by_location"], o["b_by_location"] = by_location(a), by_location(q)
for n, z in (("a", a), ("b", q)):
    sub = [v for v in z if not run.gone(v[1], ["AEPIM"])]; X, y, sn = G.design(sub); o[n + "_without_AEPIM"] = dict(n=len(sub), observed=int(sn.sum()), slope=float(G.fit(X, y, sn)[0])); o[n + "_intervals"] = intervals(z)
s = spearmanr([v[2] for v in q], [v[3] for v in q]); o["b_spearman"] = [float(s[0]), float(s[1])]
prev = {k: run.clip(p / m) for a_, b_ in T.paths(run.Q[2020]).values() for k, (m, p) in a_["rows"].items()}
sub = [v for v in q if v[1] in prev]; X, y, sn = G.design(sub); o["b_same_paths_2020_margin"] = dict(n=len(sub), slope=float(G.fit(X, y, sn)[0]))
o["margin_2019_2020_correlation"] = float(np.corrcoef([prev[v[1]] for v in sub], [v[2] for v in sub])[0, 1])
r["posthoc"] = o; json.dump(r, open(sys.argv[1], "w"), indent=1, default=float); print(json.dumps(o, default=float))
