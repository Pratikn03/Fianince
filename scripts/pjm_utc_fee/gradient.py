"""Margin gradient across UTC paths: interval-censored (Tobit) regression of the log change in cleared MW on the margin
per MWh before the change, with path-class effects. A path missing from the second year's top-ten list is known only to
lie below that list's tenth value."""
import math
import numpy as np
from scipy.optimize import minimize
from scipy.stats import norm
import tables

def sample(report, drop, lo=-0.5, hi=1.5, margin=None):
    P, rows = tables.paths(report), []
    for c, (a, b) in P.items():
        floor = min(v[0] for v in b["rows"].values())
        for k, (mw, prof) in a["rows"].items():
            if any(d in k[0] or d in k[1] for d in drop):
                continue
            m = prof / mw if margin is None else margin.get(k)
            if m is None:
                continue
            seen = k in b["rows"]
            y = math.log((b["rows"][k][0] if seen else floor) / mw)
            rows.append((c, k, min(max(m, lo), hi), y, seen, mw))
    return rows

def design(rows, fe=True):
    m = np.array([r[2] for r in rows])
    cats = sorted({r[0] for r in rows})
    D = np.array([[float(r[0] == c) for c in cats] for r in rows]) if fe else np.ones((len(rows), 1))
    return np.column_stack([m, D]), np.array([r[3] for r in rows]), np.array([r[4] for r in rows])

def nll(p, X, y, seen):
    s = math.exp(p[-1]); z = (y - X @ p[:-1]) / s
    return -(norm.logpdf(z[seen]).sum() - seen.sum() * p[-1] + norm.logcdf(z[~seen]).sum())

def grad(p, X, y, seen):
    s = math.exp(p[-1]); z = (y - X @ p[:-1]) / s
    w = np.where(seen, z, -np.exp(norm.logpdf(z) - norm.logcdf(z)))      # d loglik / d mean, times s
    return -np.append(X.T @ w / s, (np.where(seen, z * z - 1, -z * np.exp(norm.logpdf(z) - norm.logcdf(z)))).sum())

def fit(X, y, seen, start=None):
    if start is None:
        b = np.linalg.lstsq(X, y, rcond=None)[0]
        start = np.append(b, math.log(np.std(y - X @ b) + 0.1))
    r = minimize(nll, start, args=(X, y, seen), jac=grad, method="BFGS", options={"gtol": 1e-7, "maxiter": 2000})
    return r.x

def estimate(rows, draws=1999, seed=20201101, fe=True):
    X, y, seen = design(rows, fe); p = fit(X, y, seen); rng = np.random.default_rng(seed)
    n, cat = len(y), np.array([r[0] for r in rows])
    bs, pm = [], []
    for _ in range(draws):                                   # bootstrap paths within class
        i = np.concatenate([rng.choice(np.flatnonzero(cat == c), (cat == c).sum()) for c in np.unique(cat)])
        if seen[i].sum() > X.shape[1] + 2 and np.linalg.matrix_rank(X[i]) == X.shape[1]:
            bs.append(fit(X[i], y[i], seen[i], p)[0])
    for _ in range(draws):                                   # margins shuffled within class
        Z = X.copy()
        for c in np.unique(cat):
            j = np.flatnonzero(cat == c); Z[j, 0] = X[rng.permutation(j), 0]
        pm.append(fit(Z, y, seen, p)[0])
    bs = np.array(bs)
    return dict(n=n, observed=int(seen.sum()), slope=p[0], sigma=math.exp(p[-1]), se=float(bs.std(ddof=1)),
                ci=[float(q) for q in np.quantile(bs, [.025, .975])],
                p_perm=float((1 + (np.abs(pm) >= abs(p[0])).sum()) / (1 + draws)))
