"""Numerical checks for the Supplement section on the timing of the fee rate (sec:rate_notice)."""

import math
from itertools import combinations

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import least_squares, linprog

mp.mp.dps = 60
S = sp.symbols("s")
rng = np.random.default_rng(3)


def moments(k, top):
    """Moments of mu(s) as polynomials in s, exact; zero diagonal, squared off-diagonal entries 1/4."""
    h = sp.zeros(k, k)
    for i in range(k - 1):
        h[i, i + 1], h[i + 1, i] = 1, sp.Rational(1, 4)
    h[k - 1, k - 1] = S
    v, out = sp.eye(k)[:, 0], []
    for _ in range(top + 1):
        out.append(sp.Poly(sp.expand(v[0]), S))
        v = (h * v).applyfunc(sp.expand)
    return out


def power_sums(poly, top):
    c = sp.Poly(poly, S).monic().all_coeffs()[1:]
    p = [sp.Integer(len(c))]
    for m in range(1, top + 1):
        t = sum(c[i - 1] * p[m - i] for i in range(1, min(m - 1, len(c)) + 1))
        p.append(-t - (m * c[m - 1] if m <= len(c) else 0))
    return p


def check_orders():
    print("1. exact matching orders: one unit against its image, and sums over the K'+1 units")
    roots = {}
    for k in (1, 2, 3):
        cheb = sp.chebyshevt(k + 1, S)
        mom = moments(k, 3 * k)
        pa, pb = (power_sums(q, 3 * k) for q in (cheb, cheb - sp.Rational(1, 2)))
        gap = [sum(c * (pa[e[0]] - pb[e[0]]) for e, c in q.terms()) for q in mom]
        total = next(i for i, v in enumerate(gap) if v != 0)
        own = next(i for i, q in enumerate(mom) if q.degree() > 0)
        print(f"   K'={k}: {own} and {total} (theory {2 * k - 1} and {3 * k - 1}); gap of sums {gap[total]}")
        assert own == 2 * k - 1 and total == 3 * k - 1
        roots[k] = [[mp.mpf(str(r)) for r in sp.Poly(q, S).nroots(n=50)] for q in (cheb, cheb - sp.Rational(1, 2))]
    return roots


def deviations(k, h, roots):
    """Flow of each unit beyond k_0 x_{t-1}, at one fixed earlier history."""
    lag = [1 + mp.mpf(j % 3) / 5 for j in range(1, 3 * k + 4)]
    out = []
    for r in roots:
        m = mp.zeros(k)
        for i in range(k):
            m[i, i] = mp.mpf("1.2") + (r if i == k - 1 else 0)
            if i < k - 1:
                m[i, i + 1] = m[i + 1, i] = mp.mpf("0.5")
        v, q = mp.zeros(k, 1), mp.mpf(0)
        v[0] = 1
        for j, x in enumerate(lag, 1):
            v = m * v
            q += h**j * v[0] * x
        out.append(q / (k + 1))
    return out


def information(k, h, roots, react, theta=mp.mpf("0.4")):
    a, b = (deviations(k, h, r) for r in roots)

    def diff(q):
        return sum(max(q + z - theta, 0) for z in a) - sum(max(q + z - theta, 0) for z in b)

    knots = sorted(theta - z for z in a + b)
    if react:
        return max(diff(q) ** 2 for q in knots)
    u = k + 1
    tot = (sum(a) - sum(b)) ** 2 * (1 - mp.ncdf(knots[-1] * u))
    for lo, hi in zip(knots[:-1], knots[1:], strict=True):
        mid = (lo + hi) / 2
        simpson = (diff(lo) ** 2 + 4 * diff(mid) ** 2 + diff(hi) ** 2) * (hi - lo) / 6  # exact: diff is linear here
        tot += simpson * u * mp.npdf(mid * u)
    return tot


def check_information(roots):
    print("2. information per date at the hard populations: exponent in the spacing h")
    for k in (1, 2, 3):
        ex = []
        for react in (False, True):
            v = [information(k, mp.mpf(10) ** -e, roots[k], react) for e in (4, 5)]
            ex.append(float(mp.log10(v[0] / v[1])))
        print(f"   K'={k}: announced {ex[0]:.3f} (theory {6 * k - 3}), reacting {ex[1]:.3f} (theory {4 * k - 2})")
        assert abs(ex[0] - (6 * k - 3)) < 0.05 and abs(ex[1] - (4 * k - 2)) < 0.05


def check_curve_constant():
    print("3. least sup|B-B'| when one sorted size differs by 1, by linear programs over all orders")
    for u in (1, 2, 3):
        n, best = 2 * u, math.inf
        for pos in combinations(range(n), u):
            sg = np.array([1 if i in pos else -1 for i in range(n)])
            rows = [np.r_[np.eye(n)[i] - np.eye(n)[i + 1], 0] for i in range(n - 1)]
            for kn in range(-1, n):
                r = np.where(np.arange(n) > kn, sg, 0).astype(float)
                if kn >= 0:
                    r[kn] -= sg[kn + 1 :].sum()
                rows += [np.r_[r, -1], np.r_[-r, -1]]
            for a, b in zip(np.flatnonzero(sg > 0), np.flatnonzero(sg < 0), strict=True):
                eq = np.r_[np.eye(n)[a] - np.eye(n)[b], 0]
                res = linprog(np.eye(n + 1)[-1], np.array(rows), np.zeros(len(rows)), eq[None], [1.0])
                if res.status == 0:
                    best = min(best, res.fun)
        print(f"   {u} units: {best:.4f}")
        assert abs(best - (1 if u == 1 else 0.5)) < 1e-7


def check_standing():
    print("4. standing fee 0.5: log of 1/divergence per date, unit of mass 3 eps, against the bound")
    a, kap, sig, th = 0.3, 0.3, 1.0, 0.5
    sx = sig / math.sqrt(1 - a * a)
    for eps in (0.08, 0.04, 0.02):
        c = th / (3 * eps * sx)
        z = np.linspace(c, c + 12, 100001)
        f = 2 * (3 * eps * sx * z - th) ** 2 * np.exp(-(z**2 - c**2) / 2) / math.sqrt(2 * math.pi)
        val = c**2 / 2 - math.log(kap**2 * np.trapezoid(f, z) / (2 * sig**2))
        print(f"   eps={eps}: {val:.1f} >= {c**2 / 2:.1f}")
        assert val >= c**2 / 2


def check_deficiency():
    print("5. overlap of a uniform law on [-1,1] with N(0,1/n), over sqrt(log n/n): bounded above and below")
    out = []
    for n in (1e2, 1e4, 1e8, 1e16):
        y = np.linspace(-15, 15, 600001) / math.sqrt(n)
        q = np.exp(-n * y**2 / 2) * math.sqrt(n / (2 * math.pi))
        out.append(np.trapezoid(np.minimum(np.where(np.abs(y) <= 1, 0.5, 0), q), y) / math.sqrt(math.log(n) / n))
    print("   " + " ".join(f"{v:.3f}" for v in out))
    assert 0.9 < min(out) and max(out) < 1.3


A, KAP, L = 0.1, 0.35, 2  # persistence, impact; noise 1, total mass 1, memory rates at most 0.6


def flow(q, th):
    return (np.sign(q) * np.maximum(np.abs(q) - th[:, None], 0)).sum(1)


def histories(w, r, m):
    x1 = rng.normal(size=m)
    x2 = (A + KAP * w.sum()) * x1 + rng.normal(size=m)
    return np.c_[x2, x1]


def fit(x, th, y, wt, starts):
    def res(v):
        return wt * (y - flow(x @ np.c_[v[:2], v[:2] * v[2:]].T, th))

    fits = [least_squares(res, s, bounds=([0] * 4, [1, 1, 0.6, 0.6]), max_nfev=60) for s in starts]
    return min(fits, key=lambda o: o.cost).x


def one_run(n, react, m=5000):
    """Two one-rate units nearly tied at distance h of order n^(-1/3); returns the error of the kernels."""
    h = (1 / (KAP**2 * n)) ** (1 / 3)
    w, r = np.array([0.5, 0.5]), np.array([0.3 - h, 0.3 + h])
    data, est, rad = [], None, None
    for share in [0.1, 0.15, 0.25, 0.5] if react else [1.0]:
        x, cell = histories(w, r, m), n * share / m
        if est is None:
            th = 1.2 * rng.random(m)
        else:
            q = np.abs(x @ np.c_[est[:2], est[:2] * est[2:]].T)
            th = np.abs(q[np.arange(m), rng.integers(2, size=m)] + rad * rng.uniform(-1, 1, m))
        y = flow(x @ np.c_[w, w * r].T, th) + rng.normal(size=m) / (KAP * math.sqrt(cell))
        data.append((x, th, y, np.full(m, KAP * math.sqrt(cell))))
        start = [[0.4, 0.6, 0.2, 0.4], [0.6, 0.4, 0.2, 0.4], [0.5, 0.5, 0.25, 0.32]]
        est = fit(*(np.concatenate(z) for z in zip(*data, strict=True)), start + ([] if est is None else [est]))
        info = 12 / (KAP**2 * n * share)
        rad = 2 * info ** (1 / 3) if rad is None else 2 * (info * rad) ** (1 / 3)
    a, b = np.c_[w, w * r], np.c_[est[:2], est[:2] * est[2:]]
    return min(np.abs(a - b).max(), np.abs(a - b[::-1]).max())


def check_simulation():
    print("6. K'=1, two units, natural pricing errors, cell means: 75% quantile of the kernel error")
    ns = np.array([1e5, 1e8])
    for react, target in ((False, -1 / 3), (True, -1 / 2)):
        q = [np.quantile([one_run(n, react) for _ in range(40)], 0.75) for n in ns]
        slope = math.log(q[1] / q[0]) / math.log(ns[1] / ns[0])
        print(f"   {'reacting ' if react else 'announced'}: {q[0]:.2e} {q[1]:.2e}; slope {slope:.3f} (theory {target:.3f})")
        assert abs(slope - target) < 0.1


if __name__ == "__main__":
    hard = check_orders()
    check_information(hard)
    check_curve_constant()
    check_standing()
    check_deficiency()
    check_simulation()
    print("all checks passed")
