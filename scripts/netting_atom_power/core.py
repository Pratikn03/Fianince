"""Atoms and estimators. A book is a set of integer arrays, one row per participant x location x hour with a cleared award:
i (participant), l (location), t (hour index), q (net MW in thousandths, may be 0)."""
import numpy as np
from math import erf, sqrt

def group(keys):
    """Return order-independent group codes 0..G-1 and first index per group."""
    k = np.zeros(len(keys[0]), dtype=np.int64)
    for a in keys: k = k * (int(a.max()) + 1) + a
    _, first, inv = np.unique(k, return_index=True, return_inverse=True); return inv, first

def aggregate(i, l, p, q):
    """Net q within participant x location x period."""
    g, f = group([i, p, l]); s = np.zeros(len(f), dtype=np.int64); np.add.at(s, g, q); return i[f], l[f], p[f], s

def atoms(i, p, q):
    """Per participant-period: n locations, whole net, number of nonzero positions, number with rest exactly 0."""
    g, f = group([i, p]); G = len(f); tot = np.zeros(G, dtype=np.int64); np.add.at(tot, g, q)
    n = np.bincount(g, minlength=G); nz = q != 0; z = nz & (tot[g] == q)
    return dict(i=i[f], p=p[f], n=n, tot=tot, npos=np.bincount(g, nz, G).astype(int), nzero=np.bincount(g, z, G).astype(int), g=g)

def ppml(y, X, c, w, fe):
    """Weighted Poisson ML of y on X with a constant (fe=False) or participant effects (fe=True). Returns slopes or nan."""
    y, X, w = np.asarray(y, float), np.asarray(X, float).reshape(len(y), -1), np.asarray(w, float)
    k = c if fe else np.zeros(len(y), int); G = k.max() + 1; Y = np.bincount(k, w * y, G); keep = (Y[k] > 0) & (w > 0)
    if keep.sum() < 3: return np.full(X.shape[1], np.nan)
    y, X, w, k = y[keep], X[keep], w[keep], k[keep]; X = X - np.average(X, axis=0, weights=w); b = np.zeros(X.shape[1])
    def ll(b):
        e = X @ b; m = np.full(G, -np.inf); np.maximum.at(m, k, e); S = np.bincount(k, w * np.exp(e - m[k]), G)
        with np.errstate(divide="ignore", invalid="ignore"): L = (w * y * e).sum() - np.where(Y > 0, Y * (np.log(np.where(S > 0, S, 1)) + np.where(Y > 0, m, 0)), 0).sum()
        return L, w * np.exp(e - m[k]) / S[k] * Y[k]
    L, mu = ll(b)
    for _ in range(100):
        g = X.T @ (w * y - mu); T = np.bincount(k, mu, G); D = np.stack([np.bincount(k, mu * X[:, j], G) for j in range(X.shape[1])], 1)
        H = (X * mu[:, None]).T @ X - (D / np.where(T > 0, T, 1)[:, None]).T @ D
        try: s = np.linalg.solve(H, g)
        except np.linalg.LinAlgError: return np.full(len(b), np.nan)
        a = 1.0
        while a > 1e-6:
            L2, m2 = ll(b + a * s)
            if L2 >= L - 1e-9 * abs(L): break
            a /= 2
        b = b + a * s; done = np.abs(a * s).max() < 1e-9; L, mu = L2, m2
        if done: return b
        if np.abs(b).max() > 50: break
    return np.full(len(b), np.nan)

def boot(f, C, B, seed):
    """Participant bootstrap: f(weights per participant) -> vector. Returns estimate, 95% percentile interval, share failed."""
    rng = np.random.default_rng(seed); e = np.atleast_1d(f(np.ones(C)))
    s = np.array([np.atleast_1d(f(np.bincount(rng.integers(0, C, C), minlength=C).astype(float))) for _ in range(B)])
    bad = float(np.isnan(s).any(1).mean()); lo, hi = np.nanquantile(s, [.025, .975], axis=0) if bad < 1 else (e * np.nan, e * np.nan)
    return dict(est=e.tolist(), lo=np.atleast_1d(lo).tolist(), hi=np.atleast_1d(hi).tolist(), failed=bad)

def cells(i, cols, y):
    """Collapse rows with identical participant and regressors: summed y, count."""
    g, f = group([i] + cols); return i[f], [c[f] for c in cols], np.bincount(g, y), np.bincount(g).astype(float)

def slope(i, m, y, fe, B, seed):
    if len(i) == 0: return dict(est=[np.nan], lo=[np.nan], hi=[np.nan], failed=1., participants=0, rows=0, mean_atom=np.nan)
    ci, (cm,), sy, cn = cells(i, [m], y); u, c = np.unique(ci, return_inverse=True); x = np.log(cm)
    return dict(boot(lambda w: ppml(sy / cn, x, c, w[c] * cn, fe), len(u), B, seed), participants=len(u), rows=int(cn.sum()), mean_atom=float(sy.sum() / cn.sum()))

def lot(q, share=.95):
    """Largest lot (integer thousandths) of which at least `share` of the nonzero positions are multiples."""
    a, n = np.unique(np.abs(q[q != 0]), return_counts=True); best = 1; need = share * n.sum(); cand = set()
    for v in a[np.argsort(-n)][:300]:
        for d in range(1, int(sqrt(v)) + 1):
            if v % d == 0: cand.add(d); cand.add(int(v // d))
    for d in sorted(cand, reverse=True):
        if n[a % d == 0].sum() >= need: best = d; break
    return best

def pred(d, s): return erf(d / (2 * sqrt(2) * s)) if s > 0 else 1.0
