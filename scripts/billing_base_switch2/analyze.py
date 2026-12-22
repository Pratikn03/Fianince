"""Estimators of the frozen plan. A: share of exactly offset positions. B: growth on netting benefit. C: entry."""
import math, pickle
import numpy as np
from collections import defaultdict
DAY0 = 18238                       # 8 December 2019 (UTC), day of the rule change
W = 60                             # window length in days
F = ["n", "pos", "two", "off", "two_t", "off_t", "gas", "writes", "save", "other"]
I = {f: i for i, f in enumerate(F)}

def load(paths):
    rows, blocks = {}, defaultdict(int)
    for p in paths:
        d = pickle.load(open(p, "rb"))
        for k, v in d["rows"].items(): rows[k] = tuple(np.add(rows[k], v)) if k in rows else v
        for k, v in d["blocks"].items(): blocks[k] += v
    return rows, blocks

def window(data, a, b):
    """Totals per contract over days a <= day < b, and the number of sampled blocks."""
    rows, blocks = data; out = defaultdict(lambda: np.zeros(len(F)))
    for (c, d), v in rows.items():
        if a <= d < b: out[c] += v
    return dict(out), sum(v for d, v in blocks.items() if a <= d < b)

def share(data, t0, num="off", den="two", draws=1999, seed=7):
    """log ratio of the share num/den, 60 days from t0 against the 60 days before; bootstrap over contracts."""
    (B, _), (P, _) = window(data, t0 - W, t0), window(data, t0, t0 + W)
    ids = sorted(set(B) | set(P)); z = np.zeros(len(F))
    M = np.array([[B.get(c, z)[I[num]], B.get(c, z)[I[den]], P.get(c, z)[I[num]], P.get(c, z)[I[den]]] for c in ids])
    M = M[(M[:, 1] + M[:, 3]) > 0]; f = lambda s: math.log((s[2] / s[3]) / (s[0] / s[1])) if s[0] > 0 and s[2] > 0 else np.nan
    s = M.sum(0); rng = np.random.default_rng(seed)
    bs = np.array([f(M[rng.integers(0, len(M), len(M))].sum(0)) for _ in range(draws)]); bs = bs[~np.isnan(bs)]
    return dict(before=s[0] / s[1], after=s[2] / s[3], points=100 * (s[2] / s[3] - s[0] / s[1]), log_ratio=f(s), se=float(bs.std(ddof=1)),
                ci=[float(q) for q in np.quantile(bs, [.025, .975])], contracts=len(M), positions=[int(s[1]), int(s[3])],
                largest_share=[float(M[:, 0].max() / s[0]), float(M[:, 2].max() / s[2])])

def share_days(data, t0, draws=1999, seed=7, a=0, b=W):
    """Primary A. Unit: a contract on a day with at least one position touched twice or more (MISO: a participant in an hour
    with both supply and demand). Value: share of those positions that end exactly offset. Units count equally.
    Log ratio of the mean, days a..b after t0 against the 60 days before; bootstrap over contracts."""
    C = defaultdict(lambda: np.zeros(4))
    for (c, t), v in data[0].items():
        if v[I["two"]] > 0 and (t0 - W <= t < t0 or t0 + a <= t < t0 + b):
            k = 2 * int(t >= t0); C[c][k] += v[I["off"]] / v[I["two"]]; C[c][k + 1] += 1
    M = np.array([C[c] for c in sorted(C)]); s = M.sum(0); f = lambda s: math.log((s[2] / s[3]) / (s[0] / s[1])); rng = np.random.default_rng(seed)
    bs = np.array([f(M[rng.integers(0, len(M), len(M))].sum(0)) for _ in range(draws)])
    return dict(before=s[0] / s[1], after=s[2] / s[3], points=100 * (s[2] / s[3] - s[0] / s[1]), log_ratio=f(s), se=float(bs.std(ddof=1)),
                ci=[float(q) for q in np.quantile(bs, [.025, .975])], contracts=len(M), units=[int(s[1]), int(s[3])],
                largest_share=[float(M[:, 0].max() / s[0]), float(M[:, 2].max() / s[2])])

def panel(data, t0, min_ben=5, min_base=3):
    (G, _), (B, nb), (P, np_) = window(data, t0 - 2 * W, t0 - W), window(data, t0 - W, t0), window(data, t0, t0 + W)
    out = []
    for c in sorted(G):
        g = G[c]
        if g[0] >= min_ben and c in B and B[c][0] >= min_base:
            out.append((g[I["save"]] / g[I["gas"]], g[I["other"]] / g[I["gas"]], B[c][0], P[c][0] if c in P else 0.0))
    a = np.array(out); return a[:, 0], a[:, 1], a[:, 2] / nb, a[:, 3] / np_

def growth(data, t0, **k):
    """Equal weights: 2(P-B)/(P+B) on the netting saving b and the other repricings c, HC3 errors."""
    b, c, B, P = panel(data, t0, **k); y = 2 * (P - B) / (P + B); X = np.column_stack([b, np.clip(c, -1, 1), np.ones(len(b))])
    V = np.linalg.inv(X.T @ X); q = V @ X.T @ y; u = y - X @ q; h = np.einsum("ij,jk,ik->i", X, V, X)
    S = V @ (X.T * (u / (1 - h)) ** 2) @ X @ V; se = math.sqrt(S[0, 0])
    return dict(n=len(b), with_benefit=int((b >= .02).sum()), slope=float(q[0]), se=se, ci=[float(q[0] - 1.96 * se), float(q[0] + 1.96 * se)],
                other=float(q[1]), other_se=math.sqrt(S[1, 1]), mean_growth=float(y.mean()))

def ppml(data, t0, **k):
    """Contract totals, weighted by size: logit share of POST in (BASE + POST) on b and c, sandwich errors."""
    b, c, B, P = panel(data, t0, **k); w = B + P; s = P / w; X = np.column_stack([b, np.clip(c, -1, 1), np.ones(len(b))]); q = np.zeros(3)
    for _ in range(100):
        m = 1 / (1 + np.exp(-X @ q)); H = np.linalg.inv((X.T * (w * m * (1 - m))) @ X); d = H @ X.T @ (w * (s - m)); q = q + d
        if abs(d).max() < 1e-12: break
    U = X * (w * (s - m))[:, None]; V = H @ U.T @ U @ H * len(b) / (len(b) - 1); se = math.sqrt(V[0, 0])
    return dict(n=len(b), slope=float(q[0]), se=se, ci=[float(q[0] - 1.96 * se), float(q[0] + 1.96 * se)])

def entry(data, t0, min_n=3):
    """Contracts first seen in the 60 days from t0 (none in the 120 before): how many hold an exactly offset position."""
    old, _ = window(data, t0 - 2 * W, t0); new, _ = window(data, t0, t0 + W)
    e = [v for c, v in new.items() if c not in old and v[0] >= min_n]
    return dict(entrants=len(e), offsetting=int(sum(v[I["off"]] > 0 for v in e)), two_touch=int(sum(v[I["two"]] > 0 for v in e)))
