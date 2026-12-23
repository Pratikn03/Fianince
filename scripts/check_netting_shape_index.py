#!/usr/bin/env python3
"""Checks for the Online Supplement section "Charges of any shape on net flow
under a cap on the rate" (Lemma lem:lock_see, Proposition prop:shape_index).

A unit's other flow U has law mu.  A charge is a function T with
0 <= T(n) <= tau*|n| on net flow n.  It locks a set X of trades if
E T(U+x) - E T(U) >= gbar*|x| for every x in X.  The least such tau is
gbar/iota, where the index iota is the infimum over mixtures kappa of trades of
sum_n |n| (D_kappa(n))_+ / m(kappa),  D_kappa = sum_x kappa(x) (mu(.-x) - mu),
m(kappa) = sum_x kappa(x)|x|.

What this script checks
  1. Exact rational arithmetic: the example in part (iii) whose mass is not
     convex on one side of zero although its index equals the atom at zero.
  2. Exact rational arithmetic: U uniform on {-L,...,L}.  For all whole-lot
     trades the index is (L+1) times the atom.
  3. Floating point: U a sum of n i.i.d. integer steps and X all whole-lot
     trades.  Every mixture gives an upper bound for the index and every
     charge a lower bound; both bounds are evaluated here directly from their
     definitions.  A linear program is used only to propose a better charge
     and a better mixture where the first pair does not meet, so no printed
     bound relies on the solver.  These are the numbers of Table
     tab:shape_index.
  4. Floating point: expected charge on the existing flow at the locking rate,
     for the proportional fee and for the threshold charge of part (iv).

It is a numerical check of examples.  The limit in part (iv) is proved in the
text, not here.  Run from the repository root:
    python3 scripts/check_netting_shape_index.py
"""
from fractions import Fraction as Fr
import math

import numpy as np

PHI0 = 1.0 / math.sqrt(2.0 * math.pi)
PHI1 = math.exp(-0.5) / math.sqrt(2.0 * math.pi)


# ---------------------------------------------------------------- part 1
def part1_example():
    """mu proportional to 1, 3/5, 1/10 at 0, 1, 2 and to q^k at -k, q = 7/17."""
    q = Fr(7, 17)
    w = {0: Fr(1), 1: Fr(3, 5), 2: Fr(1, 10)}
    neg = q / (1 - q)                      # sum_{k>=1} q^k
    assert neg == w[1] + w[2] == Fr(7, 10), "E sgn U = 0"
    second_diff_at_1 = w[2] + w[0] - 2 * w[1]
    assert second_diff_at_1 == Fr(-1, 10), "mass is not convex at y = 1"

    def mu(y):
        if y >= 0:
            return w.get(y, Fr(0))
        return q ** (-y)

    def d_kappa(y):                        # kappa = 2/3 on +1, 1/3 on -1
        return Fr(2, 3) * mu(y - 1) + Fr(1, 3) * mu(y + 1) - mu(y)

    assert [d_kappa(y) for y in (1, 2, 3, 4)] == [Fr(1, 10), Fr(3, 10), Fr(1, 15), 0]
    bracket = Fr(2, 3) * q * q - q + Fr(1, 3)      # d_kappa(-k) = q^(k-1) * bracket
    assert bracket == Fr(10, 289) > 0
    assert all(d_kappa(-k) == q ** (k - 1) * bracket for k in range(1, 30))
    assert d_kappa(0) < 0                  # the only negative point; |n| = 0 there
    # sum_n |n| D_kappa(n) = 1*D(1) + 2*D(2) + 3*D(3) + bracket * sum_k k q^(k-1)
    total = d_kappa(1) + 2 * d_kappa(2) + 3 * d_kappa(3) + bracket / (1 - q) ** 2
    assert total == mu(0) == 1, "index <= atom (before normalizing the mass)"
    mass = w[0] + w[1] + w[2] + neg
    print("1. example with non-convex mass: E sgn U = 0, second difference at 1 ="
          f" {second_diff_at_1 / mass}, D_kappa >= 0 off zero,")
    print(f"   sum |n| D_kappa = atom = {mu(0) / mass}  (exact)")


# ---------------------------------------------------------------- part 2
def part2_uniform(max_l=8):
    """U uniform on {-L..L}: half-sum bound and the charge |n| 1{|n| > L}."""
    for big_l in range(0, max_l + 1):
        c = Fr(1, 2 * big_l + 1)

        def mu(y, big_l=big_l, c=c):
            return c if abs(y) <= big_l else Fr(0)

        half_sum = sum(abs(y) * max(mu(y + 1) + mu(y - 1) - 2 * mu(y), Fr(0))
                       for y in range(-big_l - 2, big_l + 3)) / 2
        assert half_sum == (big_l + 1) * c

        def gain(j, big_l=big_l, c=c):     # E T(U+j) - E T(U), T(n) = |n| 1{|n| > L}
            return sum(c * abs(u + j) for u in range(-big_l, big_l + 1)
                       if abs(u + j) > big_l)

        worst = min(gain(s * j) / j for j in range(1, 2 * big_l + 3) for s in (1, -1))
        assert worst == (big_l + 1) * c == gain(1)
        # for |j| >= 2L+2 every value of U+j is charged and E|U+j| = |j|
        assert all(gain(j) == j for j in range(2 * big_l + 2, 2 * big_l + 6))
        assert (big_l + 1) * c <= 1
    print(f"2. U uniform on -L..L, L = 0..{max_l}: index = (L+1) * atom  (exact;"
          " upper bound from one lot each way, lower bound from the charge"
          " |n| 1{|n| > L})")


# ---------------------------------------------------------------- part 3
def law(step, n):
    """Exact convolution in floating point: law of the sum of n i.i.d. steps."""
    a, b = min(step), max(step)
    s = np.array([step.get(k, 0.0) for k in range(a, b + 1)])
    m = np.array([1.0])
    for _ in range(n):
        m = np.convolve(m, s)
    return n * a, m


def upper_from_mixture(lo, m, kappa):
    """sum_n |n| (D_kappa(n))_+ / m(kappa) for a mixture {lot: weight}."""
    jm = max(abs(x) for x in kappa)
    base = lo - jm
    size = len(m) + 2 * jm
    d = np.zeros(size)
    tot = sum(kappa.values())
    for x, k in kappa.items():
        d[lo + x - base: lo + x - base + len(m)] += (k / tot) * m
    d[lo - base: lo - base + len(m)] -= m
    n_abs = np.abs(np.arange(base, base + size)).astype(float)
    mk = sum(k * abs(x) for x, k in kappa.items()) / tot
    return float((n_abs * np.maximum(d, 0.0)).sum() / mk)


def lower_from_charge(lo, m, h_lo, h, mean_abs_tol=1e-9):
    """min over ALL whole lots j != 0 of (G(j)-G(0))/|j| for T(n) = |n| h(n).

    h is given on [h_lo, h_lo+len(h)-1] and equals 1 outside.  Lots up to jmax
    are computed.  Beyond jmax, T(n) >= |n| - R with R the largest |n| at which
    h < 1, and E|U+j| >= |j| because E U = 0, so the ratio is at least
    1 - (R + G(0))/(jmax+1).
    """
    hi = lo + len(m) - 1
    u = np.arange(lo, hi + 1)
    assert abs(float((u * m).sum())) < mean_abs_tol, "steps must have mean zero"
    h_hi = h_lo + len(h) - 1
    inside = np.where(h < 1.0)[0]
    big_r = 0 if len(inside) == 0 else int(max(abs(h_lo + inside[0]), abs(h_lo + inside[-1])))
    jmax = 4 * (hi - lo + 1) + 4 * big_r + 8

    def charge(v):
        out = np.abs(v).astype(float)
        ok = (v >= h_lo) & (v <= h_hi)
        out[ok] *= h[v[ok] - h_lo]
        return out

    g0 = float((charge(u) * m).sum())
    worst, at = math.inf, 0
    for j in range(1, jmax + 1):
        for s in (j, -j):
            r = (float((charge(u + s) * m).sum()) - g0) / j
            if r < worst:
                worst, at = r, s
    tail = 1.0 - (big_r + g0) / (jmax + 1)
    return min(worst, tail), at, g0


def first_pair(lo, m):
    """Mixture: one lot each way.  Charge: |n| where the second difference of
    the mass is positive."""
    d2 = np.convolve(m, [1.0, -2.0, 1.0])          # on lo-1 .. hi+1
    upper = upper_from_mixture(lo, m, {1: 0.5, -1: 0.5})
    h = (d2 > 0).astype(float)
    lower, at, _ = lower_from_charge(lo, m, lo - 1, h)
    return lower, upper, at


def lp_pair(lo, m, sigma_n):
    """A better charge and a better mixture from a linear program (HiGHS)."""
    from scipy.optimize import linprog

    hi = lo + len(m) - 1
    jj = max(4, int(math.ceil(4 * sigma_n)))
    lots = [s for j in range(1, jj + 1) for s in (j, -j)]
    base, size = lo - jj, len(m) + 2 * jj
    y = np.arange(base, base + size)
    w = np.abs(y).astype(float)

    def shifted(x):
        v = np.zeros(size)
        v[lo + x - base: lo + x - base + len(m)] = m
        return v

    a = np.array([w * (shifted(x) - shifted(0)) / abs(x) for x in lots])
    cost = np.r_[np.zeros(size), -1.0]
    a_ub = np.c_[-a, np.ones(len(lots))]
    b_ub = np.zeros(len(lots))
    best_lower = -math.inf
    for c in (1.2, 1.5, 2.0, 2.5, 3.0):            # force h = 1 far out
        floor = (np.abs(y) >= c * sigma_n).astype(float)
        res = linprog(cost, A_ub=a_ub, b_ub=b_ub,
                      bounds=[(f, 1.0) for f in floor] + [(None, None)], method="highs")
        assert res.status == 0, res.message
        h = np.clip(res.x[:size], 0.0, 1.0)
        best_lower = max(best_lower, lower_from_charge(lo, m, base, h)[0])
    res = linprog(cost, A_ub=a_ub, b_ub=b_ub,
                  bounds=[(0.0, 1.0)] * size + [(None, None)], method="highs")
    assert res.status == 0, res.message
    k = np.maximum(-res.ineqlin.marginals, 0.0)    # weights by traded size
    kappa = {x: kx / abs(x) for x, kx in zip(lots, k) if kx > 1e-14}
    upper = upper_from_mixture(lo, m, kappa)
    del hi
    return best_lower, upper


PAPER_TABLE = {
    ("(1/4, 1/2, 1/4) on -1, 0, 1", 3): (0.3125, 0.3750, 0.3951, 1.200),
    ("(1/4, 1/2, 1/4) on -1, 0, 1", 10): (0.1762, 0.2125, 0.2164, 1.206),
    ("(1/4, 1/2, 1/4) on -1, 0, 1", 50): (0.0796, 0.0961, 0.0968, 1.207),
    ("(1/4, 1/2, 1/4) on -1, 0, 1", 400): (0.0282, 0.0342, 0.0342, 1.213),
    ("(0.45, 0.1, 0.45) on -1, 0, 1", 1): (0.1000, 0.7750, 0.5101, 7.750),
    ("(0.45, 0.1, 0.45) on -1, 0, 1", 10): (0.1423, 0.2803, 0.1613, 1.970),
    ("(0.45, 0.1, 0.45) on -1, 0, 1", 50): (0.0592, 0.0718, 0.0721, 1.213),
    ("(0.45, 0.1, 0.45) on -1, 0, 1", 400): (0.0210, 0.0255, 0.0255, 1.213),
    ("uniform on -5..5", 1): (0.0909, 0.5455, 0.1530, 6.000),
    ("uniform on -5..5", 10): (0.0393, 0.0479, 0.0484, 1.219),
    ("uniform on -5..5", 50): (0.0178, 0.0216, 0.0216, 1.214),
    ("1/2 at -1, 1/4 at 0, 1/4 at 2", 400): (0.0163, 0.0198, 0.0198, 1.213),
}


def part3_table():
    laws = {
        "(1/4, 1/2, 1/4) on -1, 0, 1": {-1: 0.25, 0: 0.5, 1: 0.25},
        "(0.1, 0.8, 0.1) on -1, 0, 1": {-1: 0.1, 0: 0.8, 1: 0.1},
        "(0.45, 0.1, 0.45) on -1, 0, 1": {-1: 0.45, 0: 0.1, 1: 0.45},
        "1/2 at -1, 1/4 at 0, 1/4 at 2": {-1: 0.5, 0: 0.25, 2: 0.25},
        "uniform on -5..5": {k: 1.0 / 11 for k in range(-5, 6)},
    }
    print("3. sums of n i.i.d. steps, all whole-lot trades:  atom p_n <= index;"
          "  lower <= index <= upper")
    print(f"   {'step law':32s} {'n':>4s} {'p_n':>9s} {'lower':>10s} {'upper':>10s}"
          f" {'2phi(1)/sigma_n':>15s} {'upper/p_n':>9s}  E sgn U   source")
    rows = []
    for name, step in laws.items():
        var = sum(k * k * q for k, q in step.items())
        assert abs(sum(k * q for k, q in step.items())) < 1e-15
        for n in (1, 3, 10, 50, 400):
            if name.startswith("uniform") and n > 50:
                continue
            lo, m = law(step, n)
            sigma_n = math.sqrt(n * var)
            p = float(m[-lo])
            sgn = float((np.sign(np.arange(lo, lo + len(m))) * m).sum())
            lower, upper, _ = first_pair(lo, m)
            source = "one lot each way"
            if upper - lower > 1e-9 * upper:
                lp_lower, lp_upper = lp_pair(lo, m, sigma_n)
                lower, upper = max(lower, lp_lower), min(upper, lp_upper)
                source = "linear program"
            assert lower <= upper + 1e-12
            if abs(sgn) < 1e-12:
                assert p <= upper + 1e-12, "part (i): atom <= index"
            rows.append((name, n, sigma_n, p, lower, upper, sgn, source))
            print(f"   {name:32s} {n:4d} {p:9.6f} {lower:10.6f} {upper:10.6f}"
                  f" {2 * PHI1 / sigma_n:15.6f} {upper / p:9.4f}  {sgn:+.1e}  {source}")
    # what the text states about the table
    for name, n, sigma_n, p, lower, upper, sgn, _ in rows:
        if n == 400:
            assert upper - lower <= 1e-6 * upper, (name, lower, upper)
            assert abs(upper * sigma_n / (2 * PHI1) - 1.0) < 0.005, name
            if abs(sgn) < 1e-12:
                assert 1.20 < upper / p < 1.22, (name, upper / p)
    by = {(r[0], r[1]): r for r in rows}
    # every row printed in the paper's table: p_n, index, 2 phi(1)/sigma_n, index/p_n.
    # Both bounds must round to the printed index and to the printed ratio.
    for (name, n), (p_txt, i_txt, lim_txt, ratio_txt) in PAPER_TABLE.items():
        _, _, sigma_n, p, lower, upper, _, _ = by[(name, n)]
        assert abs(p - p_txt) <= 0.5e-4 + 1e-9, (name, n, p)
        assert abs(2 * PHI1 / sigma_n - lim_txt) <= 0.5e-4 + 1e-9, (name, n)
        for bound in (lower, upper):
            assert abs(bound - i_txt) <= 0.5e-4 + 1e-7, (name, n, lower, upper)
            assert abs(bound / p - ratio_txt) <= 0.5e-3 + 1e-6, (name, n, bound / p)
    print(f"   all {len(PAPER_TABLE)} rows of the paper's table: both bounds round to"
          " the printed index and ratio")
    busy10 = by[("(0.45, 0.1, 0.45) on -1, 0, 1", 10)]
    assert busy10[5] - busy10[4] < 1e-6 and 1.96 < busy10[5] / busy10[3] < 1.98
    uni1 = by[("uniform on -5..5", 1)]
    assert abs(uni1[5] / uni1[3] - 6.0) < 1e-9 and abs(uni1[4] / uni1[3] - 6.0) < 1e-9
    print(f"   limit of index/atom in part (iv): 2 exp(-1/2) = {2 * math.exp(-0.5):.6f};"
          f"  exp(1/2)/2 = {math.exp(0.5) / 2:.6f}")
    return rows


# ---------------------------------------------------------------- part 4
def part4_burden(n=400):
    step = {-1: 0.25, 0: 0.5, 1: 0.25}
    lo, m = law(step, n)
    sigma_n = math.sqrt(n * 0.5)
    u = np.arange(lo, lo + len(m))
    p = float(m[-lo])
    prop = float((np.abs(u) * m).sum()) / p / sigma_n ** 2
    h = (np.abs(np.arange(lo - 1, lo + len(m) + 1)) >= sigma_n).astype(float)
    lower, _, g0 = lower_from_charge(lo, m, lo - 1, h)
    thr = g0 / lower / sigma_n ** 2
    print(f"4. expected charge on existing flow at the locking rate, in units of"
          f" gbar*sigma_n^2 (steps (1/4, 1/2, 1/4), n = {n}):")
    print(f"   proportional fee {prop:.3f};  charge |n| 1{{|n| >= sigma_n}} {thr:.3f}"
          f"  (its index {lower:.6f}, 2phi(1)/sigma_n = {2 * PHI1 / sigma_n:.6f})")
    assert 1.9 < prop < 2.1 and 0.9 < thr < 1.15
    assert abs(lower * sigma_n / (2 * PHI1) - 1.0) < 0.01


if __name__ == "__main__":
    part1_example()
    part2_uniform()
    part3_table()
    part4_burden()
    print("ALL CHECKS PASSED")
