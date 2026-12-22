"""Synthetic check: the estimator recovers a planted slope and is centred at zero without one."""
import numpy as np
import analyze as A

rng = np.random.default_rng(1)


def fake(beta, n=2300):
    a = np.zeros((n, 10), bool)
    home = rng.integers(0, 10, n)
    a[np.arange(n), home] = True
    a |= rng.random((n, 10)) < .1
    base = rng.normal(0, .1, 10)
    z = np.where(a, .5, -2.5) + base + beta * A.X
    p = rng.random((n, 10)) < 1 / (1 + np.exp(-z))
    return {"nb": a * 1., "np": p * 1., "cls": np.ones(n, int)}


for beta in (0., .05, -.05):
    est = []
    for _ in range(60):
        P = [A.index(A.cells(fake(0), np.ones(2300, bool))) for _ in range(10)]
        W = A.weights(P)
        y = A.index(A.cells(fake(beta), np.ones(2300, bool)))
        r = A.judge(A.slope(y, W, A.X), [A.slope(q, W, A.X) for q in P])
        est.append((r["est"], r["lo"] > 0 or r["hi"] < 0))
    e = np.array(est)
    print("planted", beta, "mean estimate", e[:, 0].mean().round(4), "rejection rate", e[:, 1].mean().round(2))
