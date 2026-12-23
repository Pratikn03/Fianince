"""Second, separate test of the certificate for class (C), N >= 1151 (Technical Appendix, sec. kyle_middle).

It is not part of the proof.  It runs scripts/kyle_middle_n/verify.cpp once to obtain the stored tables W^1, W and T, and then
 1. evaluates the inequality (C1) at every corner of every cell in floating point, with its own minimisation over x;
 2. proves it in exact rational arithmetic at the 300 corners with the smallest values and at 2000 random corners;
 3. compares the functions at A = 12, 49, 100 and D = 15/2 in exact rational arithmetic at the nodes ((C5)-(C7));
 4. recomputes the rounded constants of the hand part.

usage: check_kyle_middle_n_exact.py        (about two minutes on ten cores)
"""

import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
from check_kyle_middle_n import HERE, compile_verifier


def load(name):
    raw = np.fromfile(name)
    out, i = [], 0
    while i < len(raw):
        n = int(raw[i])
        out.append(raw[i + 1 : i + 1 + n])
        i += 1 + n
    return out


def argmin(be, p):
    """Minimiser over x > 0 of x^2 + be x + p/x: bisection for the root of 2x^3 + be x^2 = p."""
    lo, hi = np.zeros_like(be), 1 + np.abs(be) + np.cbrt(p)
    for _ in range(70):
        m = (lo + hi) / 2
        neg = (2 * m + be) * m * m < p
        lo, hi = np.where(neg, m, lo), np.where(neg, hi, m)
    return (lo + hi) / 2


def exact_corner(d, a, w, j, i, e, f, k):
    """Exact lower bound of the right side of (C1) over x > 0 at one corner."""
    d0, d1, a0, a1 = (Fr(float(z)) for z in (d[i], d[i + 1], a[j], a[j + 1]))
    c = [[Fr(float(w[j + r, i + s])) for s in (0, 1)] for r in (0, 1)]
    dd, ia = (d0, d1)[e], 1 / (a0, a1)[k]
    p = (c[f][1] - c[f][0]) / (d1 - d0)
    if p <= 0:
        return Fr(-1)
    be = dd - 1 + d0 * d0 * ia
    rest = p + c[f][e] + ia * (c[f][e] - dd * p) - 2 * (c[1][e] - c[0][e]) / (a1 - a0)
    x = Fr(float(argmin(np.array([float(be)]), np.array([float(p)]))[0])).limit_denominator(10**9)
    return x * x + be * x + p / x - rest - (2 * x + be - p / x**2) ** 2 / 4


def check_table(name, d, a, w, bound, rng):
    n, m, cand = len(d) - 1, len(a) - 1, []
    grid = np.all(np.diff(d) > 0) and np.all(np.diff(a) > 0)
    for j in range(m):
        p, wa = np.diff(w[j : j + 2], axis=1) / np.diff(d), (w[j + 1] - w[j]) / (a[j + 1] - a[j])
        for q in range(8):
            e, f, k = q & 1, q >> 1 & 1, q >> 2
            ia, dd, we = 1 / a[j + k], d[e : n + e], w[j + f, e : n + e]
            be = dd - 1 + d[:-1] ** 2 * ia
            x = argmin(be, p[f])
            v = x * x + be * x + p[f] / x - (p[f] + we + ia * (we - dd * p[f]) - 2 * wa[e : n + e])
            i = int(v.argmin())
            cand.append((float(v[i]), j, i, e, f, k))
    cand.sort()
    worst = min(exact_corner(d, a, w, *c[1:]) for c in cand[:300])
    rnd = min(exact_corner(d, a, w, rng.integers(m), rng.integers(n), *rng.integers(0, 2, 3)) for _ in range(2000))
    print(f"(C1) {name}: {m} x {n} cells, all corners (floating point) >= {cand[0][0]:.4e}; exact: worst {float(worst):.4e}, random {float(rnd):.4e}")
    return grid and cand[0][0] > bound and worst > bound and rnd > bound


def w_j(dd, a, j):
    h, s = dd / a, (a - Fr(1, 10)) / (a + Fr(1, 10))
    return dd / (1 + s * dd / (2 + Fr(2, 5) * h + dd * (2 + 7 * dd) / (56 * (1 + 16 * h + j * h * h))))


def check_changes(d1, w1, d2, w2, td, t):
    """(C5)-(C7) at the nodes, the larger function at the left node where both increase."""
    f = [[Fr(float(z)) for z in v] for v in (d1, w1[0], w1[-1], d2, w2[0], w2[-1], td, t)]
    d1, w1a, w1b, d2, w2a, w2b, td, t = f
    n1 = len(d1) - 1
    g5 = min(min(w1a[i] - w_j(d1[i], Fr(12), 3) for i in range(n1 + 1)), min(w2a[i] - w_j(d2[i], Fr(12), 3) for i in range(n1, len(d2))))
    g6, k = Fr(1), 0
    for i in range(n1):
        while td[k + 1] <= d1[i]:
            k += 1
        g6 = min(g6, t[k] + (t[k + 1] - t[k]) * (d1[i] - td[k]) / (td[k + 1] - td[k]) - w1b[i + 1])
    g7 = min(min(w_j(d2[i], Fr(100), 0), Fr(13, 5) + 3 * d2[i] / 100) - w2b[i + 1] for i in range(len(d2) - 1))
    print(f"(C5) {float(g5):.3e}  (C6) {float(g6):.3e}  (C7) {float(g7):.3e}")
    return g5 > 0 and g6 > Fr(1, 10**5) and g7 > 0


def check_hand():
    """Rounded constants of the hand part, in double precision (every comparison has visible room)."""
    bad = []

    def le(name, value, bound):
        if not value <= bound:
            bad.append((name, value, bound))

    c, exp, log = 1 / 0.98, math.exp, math.log
    le("mu_1/mu_0", c * exp(-(1 - 1 / c)), 1.00021)
    b = 1 - 7.5 / 49 + 0.32
    disc = b * b - 4 * (0.32 + 0.5 / 49)
    le("discriminant of the left control", 0.04, disc)
    le("s_*/A", (b - math.sqrt(disc)) / 2, 0.5)
    le("mu/mu_0 in the crude lemma", 1.00021 * (1 + 0.2 / 49), 1.0043)
    m1 = 1.0043 * (0.5 + 2 * 1.0897) / 0.67346
    le("m_1", m1, 3.997)
    le("bracket at t=.1", 0.01 * (1.0231 + 0.00308) ** 2 * exp(1.000001 * 1.0352 * 1.1 * 3.997), 1)
    a3 = 2.4 * 16 - 6.34
    le("a_3, linear terms", 0.2 * 0.1285 + 4.2533 + 2.0603, 6.34)
    le("a_3", 32, a3)
    le("second integral", 1.0468 * exp(0.634) * 16 * (0.01 / a3 + 0.2 / a3**2 + 2 / a3**3), 0.018)
    le("first integral", 0.694, 0.998 * exp(-0.2 * 0.8035) * (1 - 1 / 16 - exp(-3.52) * 4.034))
    le("remainder of the posterior lemma", 11.1 + log(2) + 6 * log(75.9), 0.319 * 75.9**2)
    k = 0.00121
    j0 = math.sqrt(60 * (log(1 / k) + 1))
    u1, mu = j0 / 3, 0.5 * k * (1 + 0.25 / 49) * 1.00021
    m = 1.4 * (1 + u1**2 / 3)
    le("mu/kappa", mu / k, 0.5027)
    le("J_0", 21.5, j0)
    le("mu U_1", mu * u1, 0.0044)
    le("mu U_1^2", mu * u1**2, 0.0314)
    le("mu m", mu * m, 0.0155)
    le("mu(x+nu)", 0.5027 * 0.45 * 1.0091 + mu * 0.0155, 0.2284)
    le("(2/3)exp", 2 / 3 * exp(mu * (u1 + 0.0155)), 0.6697)
    le("nu terms", 3 * (1.4 * 0.0064 + 0.0091 * 3), 0.109)
    le("nu^2, nu^3 terms", 6 * 0.0155 * 1.4 * mu + 18 * 0.0091**2 + 1e-5, 0.0017)
    le("exponential", exp(0.2284) * (1.1408 * 0.0224 + 0.002 * mu), 0.0325)
    le("main", 0.46, 0.8 - 0.2412 - 2 / 3 * (0.109 + 0.0017 + 0.0325))
    le("covered interval", 7.84 * mu * (u1 + 0.063) * (1 + 0.0953 * u1**2), 0.21)
    le("H", 1.4 * 4 / 3 * 0.5027, 0.9384)
    le("mean, large cell", (1.020304 + 0.000447 + 1.010323 * 0.0174) * exp(0.020174), 1.0596)
    for i in range(100000):
        x = 2 + 0.001 * i
        le("large cell", 0, x * x * (1.1909 * log(x) - 1.2568) + 38.99 - 6.2144 * x)
    print("constants of the hand part:", bad[:5] if bad else "all within the bounds used")
    return not bad


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_verifier(tmp)
        r = subprocess.run([str(exe), str(HERE / "params.txt"), str(os.cpu_count() or 4), "40", "0", tmp], capture_output=True, text=True, check=False)
        if r.returncode:
            print(r.stdout)
            return 1
        cert, tabs = load(Path(tmp) / "cert.bin"), load(Path(tmp) / "tabs.bin")
    tables, i = [], 0
    for _ in range(2):
        d, a = cert[i], cert[i + 1]
        tables.append((d, a, np.array(cert[i + 2 : i + 2 + len(a)])))
        i += 2 + len(a)
    (d1, a1, w1), (d2, a2, w2) = tables
    ok = (d1[0], d1[-1], a1[0], a1[-1], a2[0], a2[-1]) == (0.05, 7.5, 12, 49, 12, 100)
    ok &= np.array_equal(a1, a2[: len(a1)]) and np.array_equal(d1, d2[: len(d1)])
    ok &= bool(np.all(w1[:, -1] < w2[: len(a1), len(d1) - 1]))
    rng = np.random.default_rng(20261223)
    ok &= check_table("W^1", d1, a1, w1, 1e-7, rng)
    ok &= check_table("W", d2, a2, w2, 0, rng)
    lam = tabs[1]
    ok &= check_changes(d1, w1, d2, w2, tabs[0], tabs[2 + int(np.searchsorted(lam, 49 / 1152))])
    ok &= check_hand()
    print("ALL TESTS PASSED" if ok else "SOME TEST FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
