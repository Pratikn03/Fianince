"""Numerical probe of global identification at order l* for pooled markets (not a proof; 19 Dec 2026).
For (K, D) with D < K, draw configurations with separated nodes, and search (bounded least squares from random starts)
for another positive configuration, not a relabelling, with the same rescaled moments t_{j,p}, p <= l*, in every market.
Same acceptance rule as the archived global_fibres.py (residual < 1e-10, sup-distance > 1e-3 from every relabelling),
plus the smallest node gap of each solution found."""
import itertools, json, math, sys
import numpy as np
from scipy.optimize import least_squares

rng = np.random.default_rng(20261219)


def moments(x, K, D, L):
    s = x[:K]; Wm = x[K:].reshape(D, K)
    return np.array([Wm[j] @ s ** l for j in range(D) for l in range(L + 1)])


def search(x0, K, D, L, starts):
    target = moments(x0, K, D, L)
    lo = np.r_[-np.ones(K), 0.05 * np.ones(K * D)]; hi = np.r_[np.ones(K), 3 * np.ones(K * D)]
    perms = [np.r_[x0[:K][list(p)], x0[K:].reshape(D, K)[:, list(p)].ravel()] for p in itertools.permutations(range(K))]
    found = []
    for _ in range(starts):
        z0 = rng.uniform(lo, hi)
        r = least_squares(lambda z: moments(z, K, D, L) - target, z0, bounds=(lo, hi), xtol=1e-14, ftol=1e-14, gtol=1e-14)
        if np.max(np.abs(r.fun)) < 1e-10 and min(np.max(np.abs(r.x - p)) for p in perms) > 1e-3:
            if all(np.max(np.abs(r.x - f)) > 1e-4 for f in found):
                found.append(r.x)
    return found


out = {}
for K, D in ((3, 2), (4, 2)):
    lstar = K - 1 + math.ceil(K / D)
    res = []
    for trial in range(5):
        while True:
            s = np.sort(rng.uniform(-0.9, 0.9, K))
            if np.min(np.diff(s)) >= 0.2:
                break
        Wm = rng.uniform(0.4, 1.6, (D, K))
        x0 = np.r_[s, Wm.ravel()]
        sols = search(x0, K, D, lstar, starts=200)
        gaps = [float(np.min(np.diff(np.sort(z[:K])))) for z in sols]
        res.append({"x0_node_gap": float(np.min(np.diff(s))), "solutions": len(sols), "solution_node_gaps": gaps})
        print(K, D, lstar, res[-1], flush=True)
    out[f"{K},{D}"] = {"lstar": lstar, "trials": res}
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "fibres_probe.json", "w"), indent=1)
