"""Numerical checks for the Supplement section "Beyond entry at the margin": prop:wid_feedback, prop:wid_surcharge,
rem:wid_compete and prop:wid_netF. Exact fractions for the example, seeded simulation elsewhere; no data files."""
import math
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.signal import lfilter

rng = np.random.default_rng(5)
BAD = []


def ok(name, cond, info=""):
    print(("ok   " if cond else "FAIL ") + name, info)
    if not cond:
        BAD.append(name)


# ---------- prop:wid_feedback, from second moments of the autoregression
def unit_profit(coef):
    var = 1 / (1 - coef**2)
    return (coef * var - coef**2 * var) / math.sqrt(2 * var / math.pi)


GOLD = (math.sqrt(5) - 1) / 2
for a in (0.5, 0.6, 0.7, 0.8, 0.9, 0.95):
    sup = max(unit_profit(c) for c in np.linspace(-0.9999, a, 20001))
    ok(f"feedback: least rate for every size, a = {a}", abs(sup - unit_profit(min(a, GOLD))) < 1e-6, f"margin {unit_profit(a):.4f}, every size {sup:.4f}")
ok("feedback: printed 0.191 and 0.376", round(unit_profit(0.95), 3) == 0.191 and round(unit_profit(GOLD), 3) == 0.376)
n, w = 1_000_000, 0.35
x = lfilter([1.0], [1.0, -(0.95 - w)], rng.normal(size=n))
q = -w * x[:-2]
gain, size = (q * (x[2:] - x[1:-1])).mean(), np.abs(q).mean()
ok("feedback: simulated profit per unit", abs(gain / size - unit_profit(0.95 - w)) < 0.01, f"{gain / size:.4f} against {unit_profit(0.95 - w):.4f}")
ok("feedback: a larger trade pays under the marginal lock", gain - unit_profit(0.95) * size > 0)

# ---------- prop:wid_surcharge: the four-state example, exact on a grid of step 1/20
S1, S2, MU = (1, 1, -1, -1), (-2, 0, 1, 1), (-2, 8, -3, -3)


def ip(u, v):
    return sum(Fr(p) * r for p, r in zip(u, v, strict=True)) / 4


def payoff(w1, w2, k):
    v = [w1 * p + w2 * r for p, r in zip(S1, S2, strict=True)]
    return ip(v, [m - y for m, y in zip(MU, v, strict=True)]) - k * (w1 + w2)


grid = [Fr(i, 20) for i in range(61)]
pairs = [(p, r) for p in grid for r in grid]
alone = max(grid, key=lambda z: payoff(z, 0, 1))
joint = max(pairs, key=lambda z: payoff(*z, 1))
ok("coordination: active strategy alone", alone == 1 and payoff(alone, 0, 1) == 1)
ok("coordination: unit profit of the dormant one is 1/2", ip(S2, [m - alone * p for m, p in zip(MU, S1, strict=True)]) == Fr(1, 2))
ok("coordination: joint optimum (3/2, 1/2), payoff 9/8", joint == (Fr(3, 2), Fr(1, 2)) and payoff(*joint, 1) == Fr(9, 8))
own = joint[1] * (ip(S2, [m - joint[0] * p - joint[1] * r for m, p, r in zip(MU, S1, S2, strict=True)]) - 1)
ok("coordination: the dormant one loses 3/8", own == Fr(-3, 8))
for k in (Fr(1), Fr(6, 5), Fr(5, 4), Fr(3, 2), Fr(2)):
    ok(f"coordination: lock at kink {float(k)}", (max(pairs, key=lambda z, k=k: payoff(*z, k))[1] == 0) == (k >= Fr(5, 4)))


# ---------- prop:wid_surcharge: the criterion against a direct solution in random economies
def optimum(sig, mu, lam, k):
    """Best nonnegative exposures by enumeration of supports."""
    m = len(sig)
    top, arg = 0.0, np.zeros(m)
    for mask in range(1, 2**m):
        idx = [i for i in range(m) if mask >> i & 1]
        r = np.array([(sig[i] * mu).mean() - k * abs(sig[i]).mean() for i in idx])
        y = np.linalg.solve(2 * lam * sig[idx] @ sig[idx].T / sig.shape[1], r)
        if (y >= 0).all() and 0.5 * y @ r > top:
            top, arg = 0.5 * y @ r, np.zeros(m)
            arg[idx] = y
    return arg


wrong = over = count = 0
for _ in range(2000):
    sig = rng.normal(size=(3, 7))
    sig -= sig.mean(1, keepdims=True)
    mu = rng.normal(size=7) * 2
    mu -= mu.mean()
    lam, k = rng.uniform(0.2, 2), rng.uniform(0, 0.8)
    v = optimum(sig[:1], mu, lam, k)[0] * sig[0]
    unit = [(s * (mu - lam * v)).mean() / abs(s).mean() for s in sig[1:]]
    need = [u - lam * (s * v).mean() / abs(s).mean() for u, s in zip(unit, sig[1:], strict=True)]
    if min(abs(z - k) for z in need) < 1e-9:
        continue
    count += 1
    wrong += (max(need) <= k) != (abs(optimum(sig, mu, lam, k)[1:]).max() < 1e-10)
    over += any(z > u + lam * np.ptp(v) / 2 + 1e-12 for z, u in zip(need, unit, strict=True))
ok("coordination: criterion against direct solution", wrong == 0, f"{count} economies, {wrong} mismatches")
ok("coordination: surcharge at most lambda times the half-range", over == 0)

# ---------- rem:wid_compete: one equilibrium when each strategy decides alone
spread = 0.0
for _ in range(60):
    sig = rng.normal(size=(3, 6))
    sig -= sig.mean(1, keepdims=True)
    mu = rng.normal(size=6)
    mu -= mu.mean()
    lam, fric, k = rng.uniform(0.3, 2), rng.uniform(0, 1, 3), rng.uniform(0, 0.4)
    gram = sig @ sig.T / 6
    lin = sig @ mu / 6 - k * abs(sig).mean(1)
    ends = []
    for _start in range(3):
        y = rng.uniform(0, 5, 3)
        for _it in range(2000):
            for i in range(3):
                y[i] = max(0.0, (lin[i] - lam * (gram[i] @ y - gram[i, i] * y[i])) / (fric[i] + 2 * lam * gram[i, i]))
        ends.append(y)
    spread = max(spread, np.ptp(np.array(ends), axis=0).max())
ok("competition: same equilibrium from random starts", spread < 1e-6, f"spread {spread:.1e}")


# ---------- prop:wid_netF: largest gain over all sizes under a netted fee, ceiling 1
def max_gain(r, law, side):
    sizes = sorted({abs(u) for u, _ in law} | {0.0, 1e4})
    return max(z - r * sum(p * (abs(u + side * z) - abs(u)) for u, p in law) for z in sizes)


zero_median = [(-1, 0.49), (0, 0.02), (2, 0.49)]
ok("fixed cost: zero as unique median, high rate locks", max(max_gain(1e4, zero_median, s) for s in (1, -1)) < 1e-9)
for name, law in (("median interval", [(-1, 0.5), (1, 0.5)]), ("median one", [(-1, 0.4), (1, 0.6)])):
    ok(f"fixed cost: {name}, no rate locks", all(max(max_gain(r, law, s) for s in (1, -1)) >= 1 for r in (1e2, 1e4)))

if BAD:
    sys.exit("failed: " + ", ".join(BAD))
print("all checks passed")
