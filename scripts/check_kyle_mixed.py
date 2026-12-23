"""Checks for the subsection on mixed and correlated strategies (sec:kyle_mixed).

Part 1 is exact (rational arithmetic): the constants of the example of a best
reply that is not unique, and the arithmetic of the exponents and constants.
Part 2 is floating point and is a check, not a proof: the identities and the
entropy inequality on profiles with step orders and signals that may be
correlated across traders and with the value.  For step orders the conditional
law of V is a mixture of truncated normals, so V is not discretised.
Negative controls are included.  Runs in about one second.
"""

import math
from fractions import Fraction as Fr

import numpy as np


def exp_minus_half():
    """Enclosure of exp(-1/2) by the alternating series."""
    s, t, sums = Fr(0), Fr(1), []
    for k in range(14):
        s += t
        sums.append(s)
        t *= Fr(-1, 2 * (k + 1))
    return min(sums[-2:]), max(sums[-2:])


def int_gauss():
    """Enclosure of int_0^1 exp(-t^2/2) dt by the alternating series."""
    s, c, sums = Fr(0), Fr(1), []
    for k in range(14):
        s += c / (2 * k + 1)
        sums.append(s)
        c *= Fr(-1, 2 * (k + 1))
    return min(sums[-2:]), max(sums[-2:])


def exact_part():
    pi_lo, pi_hi = Fr(314159265, 10**8), Fr(314159266, 10**8)
    c_lo, c_hi = Fr(39894227, 10**8), Fr(39894229, 10**8)
    assert c_lo**2 * 2 * pi_hi < 1 < c_hi**2 * 2 * pi_lo  # c = 1/sqrt(2 pi)
    e_lo, e_hi = exp_minus_half()
    g_lo, g_hi = int_gauss()
    phi1 = (c_lo * e_lo, c_hi * e_hi)
    cdf1 = (Fr(1, 2) + c_lo * g_lo, Fr(1, 2) + c_hi * g_hi)
    assert Fr(8413, 10**4) < cdf1[0] and cdf1[1] < Fr(8414, 10**4)
    assert Fr(2419, 10**4) < phi1[0] and phi1[1] < Fr(2420, 10**4)
    # f_A'(11) = 0 forces A in (5.13, 5.15), and then f_A''(11) > 9
    a_lo = 18 / (cdf1[1] + 11 * phi1[1])
    a_hi = 18 / (cdf1[0] + 11 * phi1[0])
    assert Fr(513, 100) < a_lo < a_hi < Fr(515, 100)
    assert -2 + 9 * a_lo * phi1[0] > 9
    # A = 40: no maximiser at x >= 11;  f_A(1) >= 39 - 40 Phi(-9) > 0
    assert 40 - 11 - 40 * cdf1[0] < 0
    assert 39 - 40 * (1 - cdf1[0]) > 0  # Phi(-9) < Phi(-1)
    # s <= 4 exp(s^2/32): 4 + s^2/8 - s has negative discriminant
    assert 1 - 4 * Fr(4) * Fr(1, 8) < 0
    # exponents of thm:kba_tight, which carry over
    step_c = (Fr(1, 20) - Fr(9, 4)) * Fr(20, 21)
    assert step_c == Fr(-44, 21) and (2 + step_c) / 3 == Fr(-2, 63)
    # (2 pi/e)(1/2)^3/(2K)^2 = pi/(16 e K^2)
    assert Fr(2) * Fr(1, 8) / 4 == Fr(1, 16)
    print(f"exact part: A in ({float(a_lo):.4f}, {float(a_hi):.4f}) if 11 is critical; passed")


SQ2PI = math.sqrt(2 * math.pi)
Y = np.linspace(-40.0, 40.0, 16001)
DY = Y[1] - Y[0]


def phi(x):
    return np.exp(-0.5 * x * x) / SQ2PI


def cell_moments(cuts):
    """P, E[V;cell], E[V^2;cell] for the cells of the standard normal cut at cuts."""
    cdf = [0.0] + [0.5 * math.erfc(-c / math.sqrt(2)) for c in cuts] + [1.0]
    dens = [0.0] + [float(phi(c)) for c in cuts] + [0.0]
    cd = [0.0] + [c * float(phi(c)) for c in cuts] + [0.0]
    k = range(len(cdf) - 1)
    m0 = np.array([cdf[j + 1] - cdf[j] for j in k])
    m1 = np.array([dens[j] - dens[j + 1] for j in k])
    return m0, m1, m0 + np.array([cd[j] - cd[j + 1] for j in k])


def analyse(cuts, kern, orders):
    """kern[j, k]: law of the joint signal k given cell j; orders[i, j, k]."""
    m0, m1, m2 = cell_moments(cuts)
    x = orders.sum(axis=0).ravel()
    pr, ev, ev2 = ((m[:, None] * kern).ravel() for m in (m0, m1, m2))
    dens = phi(Y[None, :] - x[:, None])
    rho = pr @ dens
    good = rho > 1e-280
    p = np.where(good, (ev @ dens) / np.where(good, rho, 1), 0.0)
    m = dens @ p * DY
    a = ((Y[None, :] - x[:, None]) * dens) @ p * DY
    vu = float(1.0 - ev @ m)
    mse = float(1.0 - (p * p * rho).sum() * DY)
    xu = float((x * (ev - pr * m)).sum())
    varx = float(pr @ x**2 - (pr @ x) ** 2)
    k_cut = 1.7
    h = np.clip(Y, -k_cut, k_cut)
    hh = dens @ h * DY
    lhs = float((hh * (ev - pr * m)).sum())
    rhs = float((pr[:, None] * dens * p * (h[None, :] - hh[:, None])).sum() * DY)
    gaps_e1, gaps_e2 = [], []
    second = ev2 @ dens
    usq = pr @ (dens * (Y[None, :] - x[:, None]) ** 2)
    for lo, hi in [(-1, 1), (0, 0.5), (1, 4), (-6, 6), (2, 2.2)]:
        s = (Y >= lo) & (Y < hi)
        r = rho[s]
        cond_var = second[s] / r - p[s] ** 2
        prob = r.sum() * DY
        left = (r * np.log(cond_var)).sum() * DY
        right = (2 * r * np.log(r) + r * math.log(2 * math.pi) + second[s] + usq[s] - r).sum() * DY
        gaps_e1.append(float(left - right))
        gaps_e2.append(float((r * cond_var).sum() * DY - 2 * math.pi / math.e * prob**3 / (hi - lo) ** 2))
    return {
        "mse": mse,
        "E[Vu]": vu,
        "E[Xu]": xu,
        "E[a]": float(pr @ a),
        "E[a2]": float(pr @ a**2),
        "E[mu]": float((m * (ev - pr * m)).sum()),
        "VarX": varx,
        "trunc": lhs - rhs,
        "E1": min(gaps_e1),
        "E2": min(gaps_e2),
    }


def linear_equality(n, const=1.0):
    """(E1), with const in place of 1, is an equality at X = sqrt(n) V iff const = 1."""
    s2 = n + 1.0
    rho = np.exp(-0.5 * Y * Y / s2) / math.sqrt(2 * math.pi * s2)
    s = (Y >= -1) & (Y < 2)
    r, y = rho[s], Y[s]
    v2 = (math.sqrt(n) * y / s2) ** 2 + 1 / s2
    u2 = (y / s2) ** 2 + n / s2
    left = -math.log(s2) * r.sum()
    right = (2 * r * np.log(r) + r * (math.log(2 * math.pi) + v2 + u2 - const)).sum()
    return float((left - right) * DY)


def numerical_part():
    rng = np.random.default_rng(6)
    worst = 0.0
    for trial in range(12):
        n, cells, sig = 1 + trial % 4, 5, 6
        cuts = np.sort(rng.normal(size=cells - 1))
        kern = rng.dirichlet(np.full(sig, 0.5), size=cells)  # signals correlated with V and across traders
        orders = rng.normal(scale=1.5, size=(n, cells, sig))
        r = analyse(cuts, kern, orders)
        worst = max(worst, abs(r["mse"] - r["E[Vu]"]), abs(r["E[Xu]"] - r["E[a]"]), abs(r["trunc"]))
        assert r["E[a2]"] <= r["E[mu]"] + 1e-10
        assert r["mse"] >= 1 / (1 + r["VarX"])
        assert r["E1"] > 0 and r["E2"] > 0
        assert r["mse"] < 1
    assert worst < 1e-9
    assert max(abs(linear_equality(n)) for n in (1, 3, 10)) < 1e-10
    # negative controls: zero orders (no equilibrium) violate the bound sqrt(3)/N for N = 2;
    # a slightly stronger entropy inequality fails at the linear equilibrium
    zero = analyse(np.array([0.0]), np.ones((2, 1)), np.zeros((2, 2, 1)))
    assert zero["mse"] > math.sqrt(3) / 2
    assert linear_equality(3, const=0.99) < -1e-3
    print(f"numerical part: largest error in the identities {worst:.1e}; passed")


if __name__ == "__main__":
    exact_part()
    numerical_part()
    print("ALL CHECKS PASSED")
