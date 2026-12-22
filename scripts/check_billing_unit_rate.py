"""Numerical checks for Main Theorem thm:unit_rate (the largest billing unit sets the exponent)."""

import itertools
import math

import numpy as np

rng = np.random.default_rng(0)

print("A. lower-bound pair: slope of the l1 kernel gap in the spacing h")
RBAR, W = 0.8, 1.0
for kp in (1, 2, 3):
    p = 2 * kp - 1
    hs = np.array([0.02, 0.01, 0.005])
    gaps = []
    for h in hs:
        nodes = 0.4 + h * np.arange(p + 1)
        wts = np.array([(-1) ** i * math.comb(p, i) for i in range(p + 1)], float)
        wts *= W / 2 ** (p - 1)
        dk = (nodes[None, :] ** np.arange(400)[:, None]) @ wts
        gap = np.abs(dk).sum()
        bound = W * 2.0 ** (1 - p) * h**p * math.factorial(p) / (1 - RBAR) ** (p + 1)
        assert gap <= bound
        assert abs(wts[wts > 0].sum() - W) < 1e-12
        gaps.append(gap)
    slope = np.polyfit(np.log(hs), np.log(gaps), 1)[0]
    assert p <= slope < 1.1 * p  # the slope falls to p as h -> 0
    print(f"   K'={kp}: slope {slope:.3f} (theory {p}); cost exponent {2 * slope:.2f}")

print("B. matching lemma: random trials, near-tied point sets")
worst = 0.0
for _ in range(3000):
    U, L = int(rng.integers(2, 5)), int(rng.integers(2, 4))
    m = (L - 1) * (U + 1) ** 2 // 4 + 1
    t = np.linspace(0.1, 1, m)
    V = t[:, None] ** np.arange(L)
    a = rng.integers(0, 2, (U, L)) + 0.0
    b = a[rng.permutation(U)] + rng.normal(0, 10.0 ** rng.uniform(-4, 0), (U, L))
    eta = np.abs(np.sort(V @ a.T, 1) - np.sort(V @ b.T, 1)).max()
    cv = max(
        np.abs(np.linalg.inv(V[list(c)])).sum(1).max()
        for c in itertools.combinations(range(m), L)
    )
    d = min(
        np.abs(a - b[list(q)]).max() for q in itertools.permutations(range(U))
    )
    worst = max(worst, d / (cv * eta))
print(f"   largest ratio distance/(C_V eta) = {worst:.3f} (must be <= 1)")
assert worst <= 1

print("C. estimator, K'=1, three units, two with equal weight and close rates")
A, KAPPA, SIG = 1.0, 0.1, 1.0
w = np.array([0.3, 0.3, 0.2])
r = np.array([0.30, 0.34, 0.60])
U, L = 3, 2
m = (L - 1) * (U + 1) ** 2 // 4 + 1
t = np.linspace(0.2, 1, m)
V = t[:, None] ** np.arange(L)
taps = np.stack([w, w * r], 1)
z = A * taps @ V.T
Z = 2.0


def estimate(e, n0):
    """Bisection for the sorted sizes in each direction, then matching."""
    sizes = np.zeros((m, U))
    steps = math.ceil(math.log2(Z / (2 * e)))
    for s in range(m):
        found, delt = [], []
        for _k in range(U):
            ek, lo, hi = e + sum(delt), 0.0, Z
            for _ in range(steps):
                v = (lo + hi) / 2
                bhat = np.maximum(z[:, s] - v, 0).sum()
                bhat += rng.normal(0, SIG / KAPPA / math.sqrt(n0))
                if bhat - sum(max(q - v, 0) for q in found) > ek:
                    lo = v
                else:
                    hi = v
            found.append((lo + hi) / 2 + ek)
            delt.append(e + ek)
        sizes[s] = found
    truth = np.sort(z, 0)[::-1].T
    ok = bool((np.abs(sizes - truth) <= 2.0 ** np.arange(1, U + 1) * e).all())
    # least-squares fit over all matchings across directions
    pinv = np.linalg.pinv(A * V)
    best = (np.inf, None)
    perms = list(itertools.permutations(range(U)))
    for combo in itertools.product(perms, repeat=m - 1):
        ys = np.stack([sizes[0]] + [sizes[s + 1][list(q)] for s, q in enumerate(combo)])
        fit = pinv @ ys
        res = np.abs(A * V @ fit - ys).max()
        if res < best[0]:
            best = (res, fit.T)
    err = min(np.abs(taps - best[1][list(q)]).max() for q in perms)
    return ok, err, m * U * steps * n0


tot, errs = [], []
for e in (4e-3, 1e-3, 2.5e-4):
    n0 = math.ceil(2 * SIG**2 * math.log(2 * m * U * 12 / 0.05) / (KAPPA * e) ** 2)
    out = [estimate(e, n0) for _ in range(6)]
    med = float(np.median([o[1] for o in out]))
    print(
        f"   e={e:.5f} records={out[0][2]:.2e} error bound held {sum(o[0] for o in out)}/6"
        f" median tap error {med:.5f}"
    )
    assert all(o[0] for o in out)
    tot.append(out[0][2])
    errs.append(med)
print(f"   slope of error in records: {np.polyfit(np.log(tot), np.log(errs), 1)[0]:.3f} (theory -0.5, up to a log)")
