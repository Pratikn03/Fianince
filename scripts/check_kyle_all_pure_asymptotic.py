"""Checks for the subsection "All pure strategies: asymptotic linearity".

The theorems are proved by hand; nothing in the proofs depends on this file.
Part 1 (exact rationals): the exponents of the bootstrap and one maximisation.
Part 2 (floating point, NOT rigorous): Bayes' rule, the Taylor remainder, the entropy
inequality and its interval form, for random step orders (not equilibria).
Part 3 (floating point): the test function of the no-descent lemma and the limit
N E[(V-p)^2] -> int phi(v) v'^3 ds, for explicit orders.
Each part has a control that must fail.
"""

import sys
from fractions import Fraction as F

import numpy as np
from scipy.special import ndtr

FAILS = []


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)


def pdf(x):
    return np.exp(-(x**2) / 2) / np.sqrt(2 * np.pi)


def exponents(taylor_gain):
    """Exponents (in s) of the bootstrap; returns the exponent of P(T in A)."""
    ebar = max(F(-2, 3) * F(3, 4), F(-2), F(-4))  # first bound for X and e-bar
    kap = max(F(-2) - 1, F(-2) * taylor_gain + ebar / 2, F(-4))  # kappa(2s)
    a = F(1, 20)
    hol = (a + kap) / (1 + a)  # E[|V||S|B; S>s], exponents 21 and 21/20
    x = max(hol, F(-2) + ebar / 2, F(-4))
    return ebar, kap, hol, x, (2 + x) / 3


def part1():
    e = exponents(1)
    check("exponents -1/2, -9/4, -44/21, -44/21, -2/63", e == (F(-1, 2), F(-9, 4), F(-44, 21), F(-44, 21), F(-2, 63)))
    check("control: with half the Taylor gain the tail bound is lost", exponents(F(1, 2))[-1] >= 0)
    x = np.linspace(1e-9, 60, 400001)
    gap = x * np.log(x) - x + 1 - (np.sqrt(x) - 1) ** 2
    check("(sqrt x - 1)^2 <= x log x - x + 1 on a grid", gap.min() > -1e-12)


GL_X, GL_W = np.polynomial.legendre.leggauss(12)
GH_X, GH_W = np.polynomial.hermite_e.hermegauss(80)
GH_W = GH_W / GH_W.sum()


class StepOrder:
    """S(v)=s[j] on the j-th cell; all moments of V on the cells are in closed form."""

    def __init__(self, cuts, s, n):
        c = np.concatenate([[-np.inf], cuts, [np.inf]])
        f = np.where(np.isfinite(c), pdf(np.where(np.isfinite(c), c, 0)), 0)
        cf = np.where(np.isfinite(c), np.where(np.isfinite(c), c, 0) * f, 0)
        self.p = np.diff(ndtr(c))
        self.m1 = -np.diff(f)
        self.m2 = self.p - np.diff(cf)
        self.s, self.n, self.sd = np.asarray(s, float), n, n**-0.5
        h = self.sd / 3
        edges = np.arange(self.s.min() - 11 * self.sd, self.s.max() + 11 * self.sd + h, h)
        mid = (edges[1:] + edges[:-1]) / 2
        self.t = (mid[:, None] + h / 2 * GL_X).ravel()
        self.wt = np.tile(h / 2 * GL_W, len(mid))
        self.u = (self.t[:, None] - self.s) / self.sd
        self.k = pdf(self.u) / self.sd
        self.rho = self.k @ self.p
        ok = self.rho > 1e-290  # elsewhere the kernel is negligible for every cell
        d = np.where(ok, self.rho, 1)
        self.pi = np.where(ok, (self.k @ self.m1) / d, 0)
        self.w = n * np.where(ok, (self.k @ self.m2) / d - self.pi**2, 0)

    def at_v(self, g):  # E_U[g(T)] for each cell
        return self.k.T @ (self.wt * g)

    def cov(self, g):
        return self.at_v(self.pi * g) - self.at_v(self.pi) * self.at_v(g)


def part2(rng):
    bayes = taylor = 0.0
    entropy = np.inf
    shell = np.inf
    bad = np.inf
    finite, used = True, 0
    for _ in range(300):
        n = int(rng.integers(2, 400))
        j = int(rng.integers(2, 9))
        m = StepOrder(np.sort(rng.normal(size=j - 1)), rng.normal(size=j) * rng.uniform(0.3, 3), n)
        c, r = rng.normal(), rng.uniform(0.2, 3)
        g = np.tanh((m.t - c) / r)
        mean = m.at_v(m.pi)
        cov = m.cov(g)
        gh = m.at_v(g)
        lhs1 = n * ((m.m1 - m.p * mean) * gh).sum()
        lhs2 = (m.wt * m.rho * m.w * g).sum()
        rhs2 = n * ((m.m2 - m.m1 * mean) * gh).sum() - n * (m.m1 * cov).sum()
        bayes = max(bayes, abs(lhs1 - n * (m.p * cov).sum()) / n, abs(lhs2 - rhs2) / n)
        # Taylor remainder; |tanh''| <= 4/(3 sqrt 3)
        slope = np.sqrt(n) * m.k.T @ (m.wt * m.pi * m.t) * np.sqrt(n) - n * m.s * mean
        dg = (1 - np.tanh((m.s - c) / r) ** 2) / r
        e = n * m.cov(m.pi)
        bound = np.sqrt(3) / 2 * 4 / (3 * np.sqrt(3)) / r**2 * n**-0.5 * np.sqrt(np.maximum(e, 0))
        taylor = max(taylor, (np.abs(n * cov - slope * dg) - bound).max() / n)
        # entropy inequality with a bump psi
        psi = np.maximum(0, 1 - ((m.t - c) / r) ** 2) ** 2
        logphi = -0.5 * np.log(2 * np.pi) * m.p - m.m2 / 2
        ok = (psi > 0) & (m.rho > 1e-200) & (m.w > 1e-9)
        q = m.wt * psi * m.rho * ok
        left = (q * np.log(np.where(ok, m.w, 1))).sum()
        kk = m.k * (m.wt * psi * ok)[:, None]
        right = 2 * (q * np.log(np.where(ok, m.rho, 1))).sum() - 2 * (kk @ logphi).sum()
        right += (kk * (m.u**2 - 1) @ m.p).sum()
        nums = [lhs1, lhs2, rhs2, left, right, float(np.abs(cov).sum()), float(bound.sum())]
        finite = finite and bool(np.isfinite(nums).all())
        if q.sum() > 1e-6:
            used += 1
            entropy = min(entropy, (left - right) / q.sum())
            bad = min(bad, (left - right) / q.sum() - 1)  # constant e replaced by 1
        lo = c - r
        inside = (m.t >= lo) & (m.t <= c + r)
        pr = (m.wt * m.rho * inside).sum()
        en = (m.wt * m.rho * m.w * inside).sum()
        if pr > 1e-6:
            shell = min(shell, en / (2 * np.pi / np.e * pr**3 / (2 * r) ** 2))
    print(
        f"      Bayes error {bayes:.1e}, Taylor excess {taylor:.1e}, least entropy gap per mass {entropy:.4f}, "
        f"interval ratio {shell:.3f}"
    )
    check(f"all numbers finite; {used} of 300 cases carry mass", finite and used > 200)
    check("Bayes identities (1e-10)", bayes < 1e-10)
    check("Taylor remainder within its bound", taylor < 1e-10)
    check("entropy inequality", entropy > -1e-9)
    check("interval inequality, ratio >= 1", shell >= 1)
    check("control: the entropy inequality with a smaller constant fails", bad < 0)


V = (np.arange(8000) + 0.5) / 8000 * 14 - 7
PV = pdf(V) / pdf(V).sum()


def smooth_model(s, n):
    sd = n**-0.5
    t = np.arange(s.min() - 9 * sd, s.max() + 9 * sd, sd / 10)
    k = pdf((t[:, None] - s) / sd) / sd
    rho = k @ PV
    ok = rho > 1e-250
    d = np.where(ok, rho, 1)
    pi = np.where(ok, (k @ (PV * V)) / d, 0)
    w = n * np.where(ok, (k @ (PV * V**2)) / d - pi**2, 0)
    return t, t[1] - t[0], k, rho, pi, w


def part3():
    s = V + 0.3 * np.sin(V)
    ds = 1 + 0.3 * np.cos(V)
    target = (PV / ds**2).sum()  # int phi(v) v'^3 ds = E[(dv/ds)^2]
    err = []
    for n in (100, 1600):
        t, h, _, rho, _, w = smooth_model(s, n)
        err.append(abs((rho * w).sum() * h - target))
    print(f"      N*MSE against int phi(v) v'^3 ds = {target:.4f}: errors {err[0]:.4f}, {err[1]:.4f}")
    check("limit of N*MSE for an increasing smooth order", err[1] < err[0] / 4 and err[1] < 0.01)
    swap = V.copy()
    swap[(V > 0.5) & (V <= 1)] += 0.5
    swap[(V > 1) & (V <= 1.5)] -= 0.5
    val = {}
    for name, order in (("descent", swap), ("increasing", V)):
        t, h, k, _, pi, _ = smooth_model(order, 1600)
        lo, hi = 0.85, 1.15
        c1, c2 = (np.clip((t - x) * 40, 0, 1) for x in (0.75, 1.25))
        pc = np.clip(pi, lo, hi)
        g = c1 * (hi - pc) + c2 * (pc - lo)
        cov = k.T @ (pi * g) * h - (k.T @ pi * h) * (k.T @ g * h)
        val[name] = 1600 * (PV * cov).sum()
    print(f"      N E Cov(pi,g): descent {val['descent']:.3f}, increasing order {val['increasing']:.3f}")
    check("test function: negative at a descent", val["descent"] < 0)
    check("control: positive for the increasing order", val["increasing"] > 0)


part1()
part2(np.random.default_rng(5))
part3()
print("ALL CHECKS PASSED" if not FAILS else f"{len(FAILS)} CHECK(S) FAILED")
sys.exit(bool(FAILS))
