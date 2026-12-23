"""Checks for the section on a rate for all pure-strategy Kyle equilibria.

Exact (Fractions): every exponent of the proof, and the two tail recursions,
which are iterated symbolically on pairs (power of s, power of A_0).
Floating point (a check, not a proof): Bayes identities, projection and
entropy inequalities and their combination on cells, for random step orders,
whose posterior is a finite normal mixture; and the bound |g''| <= 2 sup|h'|
for Stein's equation.  These orders are not equilibria; the inequalities hold
for every Borel order.  Negative controls must fail.  Runs in a few seconds.
"""

import math
import sys
from fractions import Fraction as Fr

import numpy as np

BAD = []


def check(name, ok, info=""):
    print(f"[{'ok' if ok else 'FAIL'}] {name} {info}")
    if not ok:
        BAD.append(name)


# ---------------------------------------------------------------- exponents
def exponents():
    """x stands for N^(-x); errors must have a larger exponent than bounds."""
    c = Fr(1, 72)
    delta, eta, half = 3 * c, 6 * c, Fr(1, 2)
    g2 = -2 * eta - c  # sup |g_j''|
    stein = half + g2
    diff = stein - c  # |v_j| <= C N^c
    gamma = half / 2 - eta - 2 * c
    edge = Fr(1, 3)  # P(T in a set of length sqrt eps)
    flux = c + delta  # size of b phi_j delta
    x_big, p_small = Fr(3, 2) * c, 2 * delta
    sigma = c / 2
    check("23c, 22c, 10c", (stein, diff, gamma) == (23 * c, 22 * c, 10 * c))
    check("flux inequality, relative errors", min(edge / 2, half - eta) - flux > 2 * c and eta - delta > 2 * c)
    small_d = 2 * flux - min(p_small, edge)
    check("bad cells", delta - c - x_big >= sigma and small_d == 2 * c and delta - small_d >= sigma)
    x_low = c + 2 * delta
    check("good cells: x_j", x_low == 7 * c and diff > x_low)
    check("good cells: errors", min(gamma - x_low, diff - x_low, x_big - c, edge - 2 * c - p_small) >= sigma)
    check("overlaps", diff - delta > 18 * c)
    m0 = c / 4
    check("mass outside", min(Fr(2, 3) * (eta - delta), Fr(2, 3) * sigma, Fr(9, 10) * c * Fr(7, 24)) > m0)
    check("b", m0 / 4 == Fr(1, 1152))
    step4 = m0 / 4 - c / 48
    check("position", step4 == c / 24 and c / 25 < step4 and c / 25 == Fr(1, 1800) and edge - delta > 20 * c)
    check("W, B", c / 125 == Fr(1, 9000) and c / 125 / 2 == Fr(1, 18000))
    kap, slack = Fr(1, 10**4), Fr(1, 10**6)
    check(
        "growing range",
        min(Fr(1, 9000), Fr(1, 1152), c / 60) > kap + slack and c / 30 + slack < c / 25 and kap / 2 > Fr(1, 25000),
    )
    check("NEGATIVE CONTROL: tail power 1/4 instead of 7/24 is not enough", not Fr(9, 10) * c * Fr(1, 4) > m0)


def tail_recursion():
    """Bounds are lists of terms (a, k, e): s^-a A^k eps^(e/2), eps^(1/2)<=A."""

    def weakest(terms):
        return min(a for a, _ in terms), min(k for _, k in terms)

    k_b, x_b = (Fr(0), Fr(1)), (Fr(0), Fr(0))
    hist = []
    h = Fr(1, 2)
    for _ in range(4):
        t2 = [(k_b[0] + 2, k_b[1]), (k_b[0] + 2, k_b[1] + 2), (2 + h * x_b[0], h * x_b[1] + 1), (Fr(4), Fr(2))]
        t1 = [(Fr(7, 8) * k_b[0], Fr(7, 8) * k_b[1]), (2 + h * x_b[0], h * x_b[1] + 1), (Fr(4), Fr(2))]
        k_b, x_b = weakest(t2), weakest(t1)
        hist.append((k_b, x_b))
    check("K after three passes: s^(-23/8) A", hist[2][0] == (Fr(23, 8), 1))
    check("X after four passes: s^(-161/64) A^(7/8)", hist[3][1] == (Fr(161, 64), Fr(7, 8)))
    a, k = hist[3][1]
    a = min(a, Fr(5, 2))
    check("P(s<|T|<2s) <= C s^(-1/6) A^(7/24)", ((a - 2) / 3, k / 3) == (Fr(1, 6), Fr(7, 24)))
    check("NEGATIVE CONTROL: two passes do not give a summable bound", (hist[1][1][0] - 2) / 3 <= 0)


# ------------------------------------------------------------- step orders
def pdf(x):
    return np.exp(-0.5 * x * x) / math.sqrt(2 * math.pi)


def cdf(x):
    return 0.5 * math.erfc(-x / math.sqrt(2))


class StepOrder:
    """S = s_i on (c_i, c_(i+1)); moments of V per step in closed form."""

    def __init__(self, cuts, vals, n):
        self.n, self.s = n, np.array(vals)
        c = [-np.inf, *cuts, np.inf]
        lo, hi = c[:-1], c[1:]
        self.p = np.array([cdf(b) - cdf(a) for a, b in zip(lo, hi)])
        dp = np.array([pdf(a) - pdf(b) for a, b in zip(lo, hi)])
        dq = np.array(
            [(a * pdf(a) if np.isfinite(a) else 0) - (b * pdf(b) if np.isfinite(b) else 0) for a, b in zip(lo, hi)]
        )
        self.m1 = dp / self.p
        self.m2 = 1 + dq / self.p

    def cell(self, lo, hi, m=120):
        x, w = np.polynomial.legendre.leggauss(m)
        t = lo + (hi - lo) * (x + 1) / 2
        w = w * (hi - lo) / 2
        u = math.sqrt(self.n) * (t[:, None] - self.s)
        j = self.p * math.sqrt(self.n) * pdf(u)
        rho = j.sum(1)
        pi = (j @ self.m1) / rho
        return w, u, j, rho, pi

    def price(self, t):
        z = -0.5 * self.n * (t[..., None] - self.s) ** 2
        k = np.exp(z - z.max(-1, keepdims=True)) * self.p
        return (k @ self.m1) / k.sum(-1)


def random_orders(rng, count):
    for _ in range(count):
        k = int(rng.integers(25, 60))
        cuts = np.sort(rng.normal(size=k - 1) * 1.2)
        cuts = cuts[np.concatenate(([True], np.diff(cuts) > 1e-3))]
        mid = np.concatenate(([cuts[0] - 0.4], (cuts[1:] + cuts[:-1]) / 2, [cuts[-1] + 0.4]))
        vals = rng.uniform(0.6, 1.5) * mid + rng.uniform(0, 0.5) * rng.normal(size=mid.size)
        yield StepOrder(cuts, vals, int(rng.integers(20, 300)))


def cells(rng):
    ent, proj, comb, ctrl = [], [], [], []
    for o in random_orders(rng, 60):
        for _ in range(20):
            lo = rng.uniform(-2, 1.9)
            ln = rng.uniform(0.02, 0.3)
            w, u, j, rho, pi = o.cell(lo, lo + ln)
            p = w @ rho
            d = o.n * (w @ (j @ o.m2 - rho * pi**2))
            e2 = w @ (j * u * u).sum(1)
            fl = math.sqrt(o.n) * (w @ (j * (pi[:, None] - o.m1) * u).sum(1))
            logphi = -(w @ (j @ o.m2)) / 2 / p - math.log(2 * math.pi) / 2
            ent.append(math.log(d / p) - 2 * math.log(p / ln) + 2 * logphi - (e2 / p - 1))
            proj.append(d * e2 - fl * fl)
            if fl > 0:
                comb.append(math.log(d * ln / (p * fl)) + logphi)
    check("entropy inequality", min(ent) > -1e-9, f"min {min(ent):.2e}")
    check("projection inequality", min(proj) > -1e-12, f"{min(proj):.1e}")
    check(
        "combination P*flux <= D |A| exp E[log phi(V)|T in A]",
        min(comb) > -1e-9,
        f"min log-gap {min(comb):.2e}, {len(comb)} cells",
    )
    # fine monotone staircase close to S = V: nearly an equality
    cuts = np.linspace(-6, 6, 2401)
    o = StepOrder(cuts, np.concatenate(([-6], (cuts[1:] + cuts[:-1]) / 2, [6])), 400)
    for lo in (-1.5, -0.4, 0.3, 1.2):
        w, u, j, rho, pi = o.cell(lo, lo + 0.01)
        p = w @ rho
        d = o.n * (w @ (j @ o.m2 - rho * pi**2))
        fl = math.sqrt(o.n) * (w @ (j * (pi[:, None] - o.m1) * u).sum(1))
        logphi = -(w @ (j @ o.m2)) / 2 / p - math.log(2 * math.pi) / 2
        ctrl.append(math.log(d * 0.01 / (p * fl)) + logphi)
    check("combination on S = V is nearly sharp", 0 < min(ctrl) and max(ctrl) < 0.02, f"{max(ctrl):.1e}")
    check("NEGATIVE CONTROL: constant 0.97 in the combination fails", min(ctrl) + math.log(0.97) < 0)


def bayes(rng):
    """E[M ghat] = N E Cov(pi, g) and the formula for D(g), M = N(V - Pi)."""
    x, wu = np.polynomial.hermite_e.hermegauss(160)
    wu = wu / wu.sum()
    worst = 0.0
    flux = 0.0
    for o in random_orders(rng, 25):
        t = o.s[:, None] + x / math.sqrt(o.n)
        pi = o.price(t)
        ctr, wid = rng.uniform(-1, 1), rng.uniform(0.6, 1.5)
        g = np.exp(-(((t - ctr) / wid) ** 2))
        gh, big = g @ wu, pi @ wu
        cov = (pi * g) @ wu - big * gh
        lhs = o.p @ ((o.m1 - big) * gh)
        worst = max(worst, abs(lhs - o.p @ cov))
        d = o.p @ ((o.m2[:, None] - 2 * o.m1[:, None] * pi + pi**2) * g @ wu)
        rhs = o.p @ ((o.m2 - o.m1 * big) * gh) - o.p @ (o.m1 * cov)
        worst = max(worst, abs(d - rhs))
        h = 1e-4
        der = (o.price(t + h) @ wu - o.price(t - h) @ wu) / (2 * h)
        flux = max(flux, np.max(np.abs(der - math.sqrt(o.n) * (pi * x) @ wu)))
    check("two Bayes identities (divided by N)", worst < 1e-6, f"{worst:.1e}")
    check("Pi' = sqrt(N) E[pi U]", flux < 1e-3, f"{flux:.1e}")


def stein(rng):
    """Bounded solution of g' - s g = h - E h: sup|g''| <= 2 sup|h'|."""
    s = np.linspace(-9, 9, 180001)
    dx = s[1] - s[0]
    worst = 0.0
    for _ in range(40):
        a, b, m = rng.uniform(-2, 2), rng.uniform(0.02, 1), rng.uniform(-1, 1)
        h = np.tanh((s - a) / b) + m * np.sin(s / b)
        dh = (1 / np.cosh((s - a) / b)) ** 2 / b + m * np.cos(s / b) / b
        f = pdf(s)
        f0 = (h - (h * f).sum() / f.sum()) * f
        cum = np.concatenate(([0], np.cumsum((f0[1:] + f0[:-1]) / 2) * dx))
        left = s < 0
        g = np.where(left, cum, cum - cum[-1]) / f
        g1 = s * g + h - (h * f).sum() / f.sum()
        g2 = g + s * g1 + dh
        core = np.abs(s) < 6
        worst = max(worst, np.max(np.abs(g2[core])) / np.max(np.abs(dh)))
    check("Stein: sup|g''| <= 2 sup|h'|", worst <= 2.0001, f"{worst:.3f}")


def main():
    rng = np.random.default_rng(20261223)
    exponents()
    tail_recursion()
    bayes(rng)
    cells(rng)
    stein(rng)
    print("FAILED: " + ", ".join(BAD) if BAD else "ALL CHECKS PASSED")
    return bool(BAD)


if __name__ == "__main__":
    sys.exit(main())
