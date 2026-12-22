"""Estimators for the frozen plan (PLAN.md sections 4-7). Implementation A."""
import numpy as np, pandas as pd
from scipy import stats
def ppml(y, X, cl, it=200):
    """Poisson PML by IRLS; cluster sandwich with G/(G-1)."""
    b = np.linalg.lstsq(X, np.log(y + y.mean() * .1 + 1e-9), rcond=None)[0]
    for _ in range(it):
        eta = np.clip(X @ b, -40, 40); mu = np.exp(eta); W = np.sqrt(mu)
        nb = np.linalg.lstsq(X * W[:, None], W * (eta + (y - mu) / mu), rcond=None)[0]
        d = np.abs(X @ (nb - b)).max(); b = nb
        if d < 1e-10: break
    mu = np.exp(np.clip(X @ b, -40, 40)); H = np.linalg.pinv((X * mu[:, None]).T @ X)
    s = X * (y - mu)[:, None]; u, k = np.unique(cl, return_inverse=True); G = len(u)
    M = np.zeros((G, X.shape[1])); np.add.at(M, k, s)
    return b, H @ (M.T @ M) @ H * G / (G - 1), G
def did(base, post, x, typ):
    """Two-period PPML; x is (n,k) multiplied by Post; period-by-type effects. Returns dict for x[:,0]."""
    x = np.asarray(x, float).reshape(len(base), -1); keep = (base + post) > 0
    base, post, x, typ = np.asarray(base, float)[keep], np.asarray(post, float)[keep], x[keep], np.asarray(typ)[keep]
    n = len(base); sc = (base + post).mean(); I = np.eye(n); lv = np.unique(typ)
    P = np.column_stack([x] + [(typ == l).astype(float) for l in lv])
    X = np.vstack([np.hstack([P * 0, I]), np.hstack([P, I])])
    # always- or never-active-post units are fine: their fixed effect is finite because base+post > 0
    b, V, G = ppml(np.r_[base, post] / sc, X, np.r_[np.arange(n), np.arange(n)])
    se = V[0, 0] ** .5; tc = stats.t.ppf(.975, G - 1)
    return dict(beta=float(b[0]), se=float(se), lo=float(b[0] - tc * se), hi=float(b[0] + tc * se),
                p=float(2 * stats.t.sf(abs(b[0] / se), G - 1)), n=int(n))
def clogit(base, post, X, it=60):
    T = base + post; b = np.zeros(X.shape[1])
    for _ in range(it):
        p = 1 / (1 + np.exp(-np.clip(X @ b, -35, 35))); g = X.T @ (post - T * p); H = (X * (T * p * (1 - p))[:, None]).T @ X
        s = np.linalg.solve(H + 1e-12 * np.eye(len(b)) * np.trace(H), g); s *= min(1, 3 / np.abs(s).max()); b = b + s
        if np.abs(s).max() < 1e-9: break
    return b
def permute(base, post, b, typ, beta, draws=4999, seed=20110401):
    rng = np.random.default_rng(seed); typ = np.asarray(typ); base, post, b = (np.asarray(a, float) for a in (base, post, b))
    s = (base + post).mean(); D = np.column_stack([(typ == l).astype(float) for l in np.unique(typ)]); c = 0
    for _ in range(draws):
        q = b.copy()
        for l in np.unique(typ): i = np.where(typ == l)[0]; q[i] = b[rng.permutation(i)]
        c += abs(clogit(base / s, post / s, np.column_stack([q, D]))[0]) >= abs(beta) - 1e-12
    return (c + 1) / (draws + 1)
def event(Y, b, typ, ref, leads):
    """Y: participants x months. b x month coefficients, month-by-type effects. Returns coefs and joint lead test."""
    n, m = Y.shape; keep = Y.sum(1) > 0; Y, b, typ = Y[keep], np.asarray(b)[keep], np.asarray(typ)[keep]; n = len(Y)
    pi = np.repeat(np.arange(n), m); mi = np.tile(np.arange(m), n); ms = [j for j in range(m) if j != ref]
    cols = [(mi == j) * b[pi] for j in ms]
    for l in np.unique(typ): cols += [((mi == j) & (typ[pi] == l)).astype(float) for j in ms]
    X = np.column_stack(cols + [np.eye(n)[pi]]); y = Y.ravel(); co, V, G = ppml(y / y.mean(), X, pi)
    k = [ms.index(j) for j in leads]; W = co[k] @ np.linalg.pinv(V[np.ix_(k, k)]) @ co[k] / len(k)
    return {j: (float(co[a]), float(V[a, a] ** .5)) for a, j in enumerate(ms)}, float(stats.f.sf(W, len(k), G - 1))
def dhs(base, post, x, typ):
    base, post = np.asarray(base, float), np.asarray(post, float); k = base + post > 0; g = 2 * (post - base)[k] / (post + base)[k]
    X = np.column_stack([np.asarray(x, float)[k]] + [(np.asarray(typ)[k] == l).astype(float) for l in np.unique(np.asarray(typ)[k])])
    H = np.linalg.inv(X.T @ X); b = H @ X.T @ g; e = (g - X @ b) / (1 - np.einsum("ij,jk,ik->i", X, H, X))
    se = (H @ ((X * e[:, None]).T @ (X * e[:, None])) @ H)[0, 0] ** .5; df = len(g) - X.shape[1]; tc = stats.t.ppf(.975, df)
    return dict(beta=float(b[0]), se=float(se), lo=float(b[0] - tc * se), hi=float(b[0] + tc * se), p=float(2 * stats.t.sf(abs(b[0] / se), df)), n=len(g))
def jack(base, post, x, typ):
    """Delete-one-participant jackknife SE (added by Amendment 1; reported, not part of the decision rule)."""
    base, post = np.asarray(base, float), np.asarray(post, float); k = base + post > 0; base, post = base[k], post[k]
    x, typ = np.asarray(x, float)[k], np.asarray(typ)[k]; s = (base + post).mean(); n = len(base)
    X = np.column_stack([x] + [(typ == l).astype(float) for l in np.unique(typ)])
    v = np.array([clogit(np.delete(base, i) / s, np.delete(post, i) / s, np.delete(X, i, 0))[0] for i in range(n)])
    return float(((n - 1) / n * ((v - v.mean()) ** 2).sum()) ** .5), float(v.min()), float(v.max())
