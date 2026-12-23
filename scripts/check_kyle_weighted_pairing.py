"""Checks for the subsection on the weighted pairing D_N (Kyle game, no fee).

Part 1 is exact rational arithmetic: the numerical constants in the proof of D_N(4 sgn) <= -0.23 e^{8N}.
Parts 2-6 are floating-point sanity checks; no proof depends on them.

Notation: S = Q/sqrt(N), eps = 1/N, Z = S(V) + sqrt(eps) U, p(z) = E[V | Z = z], Pi = p smoothed by N(0, eps),
T = S + (Pi(S) - v)/(eps Pi'(S)), D^w(S) = int w (S - v) T dv.
Method (parts 2-5): every order is piecewise affine, so the law of V given Z is a finite mixture of truncated normals and p, p' are
closed formulas in erf. p' is a sum of nonnegative terms, so tiny values of Pi' keep their relative accuracy.
Run time: a few seconds.
"""
import sys
from fractions import Fraction as Fr
from math import exp, factorial, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, ndtr

FAILED = []
UT, DU = np.linspace(-12, 12, 481, retstep=True)
WT = np.exp(-UT**2 / 2) * DU / sqrt(2 * pi)


def check(name, ok, info=""):
    print(f"{'ok  ' if ok else 'FAIL'} {name} {info}")
    if not ok:
        FAILED.append(name)


def log_mass(lo, hi):
    """log(Ndtr(hi) - Ndtr(lo)) for lo < hi, in the tail that avoids cancellation."""
    flip = lo > 0
    a, b = np.where(flip, -hi, lo), np.where(flip, -lo, hi)
    la, lb = log_ndtr(a), log_ndtr(b)
    return lb + np.log1p(-np.exp(np.minimum(la - lb, -1e-300)))


class Order:
    """S = al_i + k_i v on (l_i, r_i); the cells cover the line."""

    def __init__(self, cells, n):
        self.l, self.r, self.al, self.k = (np.array(c, float) for c in zip(*cells))
        self.eps = 1.0 / n

    def __call__(self, v):
        i = np.clip(np.searchsorted(self.r, v), 0, len(self.r) - 1)
        return self.al[i] + self.k[i] * v

    def p_dp(self, z):
        z = np.asarray(z, float)[..., None]
        e, k = self.eps, self.k
        mu, tau = k * (z - self.al) / (k * k + e), np.sqrt(e / (k * k + e))
        lo, hi = (self.l - mu) / tau, (self.r - mu) / tau
        lm = log_mass(lo, hi)
        lw = lm - (z - self.al) ** 2 / (2 * (k * k + e)) - np.log(k * k + e) / 2
        w = np.exp(lw - lw.max(-1, keepdims=True))
        w /= w.sum(-1, keepdims=True)
        fl, fh = np.exp(-lo * lo / 2 - lm) / sqrt(2 * pi), np.exp(-hi * hi / 2 - lm) / sqrt(2 * pi)
        gl, gh = np.where(np.isinf(lo), 0, lo) * fl, np.where(np.isinf(hi), 0, hi) * fh
        m = np.clip(mu + tau * (fl - fh), self.l, self.r)
        var = np.maximum(tau**2 * (1 + gl - gh - (fl - fh) ** 2), 0)
        sm = self.al + k * m
        cov = (w * k * var).sum(-1)
        for i in range(len(k)):
            cov = cov + 0.5 * (w[..., i : i + 1] * w * (m[..., i : i + 1] - m) * (sm[..., i : i + 1] - sm)).sum(-1)
        return (w * m).sum(-1), cov / e

    def pi_dpi(self, t):
        t = np.asarray(t, float)
        p, dp = self.p_dp(t[..., None] + sqrt(self.eps) * UT)
        return p @ WT, dp @ WT


def quad(br, m=16):
    x, w = np.polynomial.legendre.leggauss(m)
    br = np.asarray(sorted(br), float)
    h = np.diff(br) / 2
    return ((br[1:] + br[:-1])[:, None] / 2 + h[:, None] * x).ravel(), (h[:, None] * w).ravel()


def pairing(order, w, br, m=16):
    v, dv = quad(br, m)
    s = order(v)
    keep = np.abs(s - v) > 1e-13
    v, dv, s = v[keep], dv[keep], s[keep]
    a, b = order.pi_dpi(s)
    return float(np.sum(dv * w(v) * (s - v) * (s + (a - v) / (order.eps * b))))


def half(v):
    return np.exp(-v * v / 4)


def phi(v):
    return np.exp(-v * v / 2) / sqrt(2 * pi)


INF = np.inf
MU, NU = sqrt(2 / pi), 2 / sqrt(pi)


def part1():
    pl, ph = Fr(314159265, 10**8), Fr(314159266, 10**8)
    nl, nh, ml, mh = Fr(11283, 10**4), Fr(11284, 10**4), Fr(7978, 10**4), Fr(7979, 10**4)
    check("1a nu", nl**2 < 4 / ph and 4 / pl < nh**2)
    check("1b mu", ml**2 < 2 / ph and 2 / pl < mh**2)
    e8 = 1 / sum(Fr(8**j, factorial(j)) for j in range(60))
    check("1c e^-8", e8 < Fr(336, 10**6))
    prod = (4 - nh) * (nl - mh - 15 * mh * Fr(336, 10**6))
    brk = 2 - 4 / ph - prod
    fac = Fr(17724, 10**4) / (2 * mh)
    check("1d sqrt(pi)", Fr(17724, 10**4) ** 2 < pl)
    check("1e bracket * factor < -0.23", brk < 0 and brk * fac < Fr(-23, 100), f"{float(brk * fac):.5f}")


def step_formula(s, n):
    q = sqrt(n) * s
    e = exp(-q * q / 2) * float(WT @ (1 / np.cosh(q * UT)))
    return 2 * sqrt(pi) / (MU * s * e) * (2 - 4 / pi - (s - NU) * (NU - MU - MU * (s * s - 1) * e))


def part2():
    for n, s in ((1, 1.0), (1, 4.0), (2, 4.0), (5, 1.5), (3, 4.0), (7, 4.0)):
        o = Order([(-INF, 0, -s, 0), (0, INF, s, 0)], n)
        d, f = pairing(o, half, np.linspace(-14, 14, 57)), step_formula(s, n)
        ok = abs(d / f - 1) < 1e-6 and (s != 4 or d <= -0.23 * exp(8 * n))
        check("2  two levels", ok, f"N={n} s={s}: formula {f:.8g}, quadrature {d:.8g}")
    for n in (1, 3, 20):
        a, b = Order([(-INF, 0, -1, 0), (0, INF, 1, 0)], n).pi_dpi(np.array([1.0]))
        check("2' H(1) = mu for sgn", abs(a[0] + b[0] / n - MU) < 1e-12, f"N={n}")


def part3():
    e = 0.002
    o = Order([(-INF, -e, -4, e), (-e, e, 0, 4 / e + e), (e, INF, 4, e)], 1)
    br = np.r_[-14:-0.9:0.5, np.linspace(-1, 1, 41), -np.geomspace(e, 1, 20), np.geomspace(e, 1, 20), np.linspace(-e, e, 21), 1:14.1:0.5]
    d = pairing(o, half, np.unique(br))
    check("3  continuous, strictly increasing, N=1", d < 0, f"D={d:.6g}")


def part4():
    for n, a, s in ((1, 3.0, 12.0), (4, 3.0, 8.0)):
        br = np.unique(np.r_[np.linspace(-12, -a, 19), np.linspace(-a, a, 41), np.linspace(a, 12, 19)])
        v, dv = quad(br)

        def moments(c, a=a, s=s, n=n, v=v, dv=dv):
            o = Order([(-INF, -a, -s, 0), (-a, a, 0, c), (a, INF, s, 0)], n)
            b = o.pi_dpi(o(v))[1]
            f = dv * phi(v) * b
            return float(f @ (o(v) ** 2 - 1)), float(f @ b), o

        c = brentq(lambda t: moments(t)[0], 0.9, 1.1, xtol=1e-14)
        m1, m2, o = moments(c)
        d = pairing(o, half, br)
        check("4  moment relations", abs(m1) < 1e-10 and m2 < sqrt(3) and d < 0, f"N={n} c={c:.6f} E[B^2]={m2:.4f} D={d:.6g}")


def part5():
    """Weight w(v) = (1+v^2)^-2 on the cell (-2, -1): continuous strictly increasing order of the proof."""
    def w(v):
        return (1 + v * v) ** -2.0

    a, b, e, big = -2.0, -1.0, 1e-7, 10.0
    v, dv = quad([a, b], 40)
    m, nu = (dv * phi(v)) @ v / (dv @ phi(v)), (dv * w(v)) @ v / (dv @ w(v))
    s = a + big
    k0, k1 = (s - a) / e, (b + e + 2 * big - s - e * (b - a - e)) / e
    top = s + e * (b - a - e)
    o = Order([(-INF, a, 0, 1), (a, a + e, a - k0 * a, k0), (a + e, b, s - e * (a + e), e), (b, b + e, top - k1 * b, k1), (b + e, INF, 2 * big, 1)], 1)
    br = np.unique(np.r_[np.linspace(a, a + e, 41), np.linspace(a + e, b, 41), np.linspace(b, b + e, 41), np.linspace(b + e, 12, 61), np.geomspace(12, 60, 20)])
    d = pairing(o, w, br)
    check("5  another weight", m < nu and d < 0, f"cell means phi {m:.4f}, w {nu:.4f}; D (|v|<60) = {d:.6g}")


def part6():
    """Weight phi: a smooth near-plateau order, D_N^phi against its limit.

    S = v + sum of Gaussian-smoothed kinks, so S - v is not exactly 0 outside a compact set but is negligible there.
    p is computed on the order axis: S(V) has density f0 = phi(W) W', W = S^{-1}.
    (For orders with kinks the limit formula does not apply: each kink adds a term of order one.)
    """
    d, h = 0.05, 0.1
    kinks = ((-4, -0.5), (1, d - 0.5), (4, 6.5 - 4 * d), (5, 3 * d - 5.5))

    def order(v):
        return v + sum(c * ((v - x) * ndtr((v - x) / h) + h * phi((v - x) / h)) for x, c in kinks)

    def slope(v):
        return 1 + sum(c * ndtr((v - x) / h) for x, c in kinks)

    knots = np.linspace(-9, 9, 200001)
    values = order(knots)

    def inverse(s):
        v = np.interp(s, values, knots)
        for _ in range(4):
            v = v - (order(v) - s) / slope(v)
        return v

    x24, w24 = np.polynomial.hermite_e.hermegauss(24)
    w24 = w24 / w24.sum()
    v, dv = quad(np.linspace(-5, 6, 221), 8)
    s, x = order(v), 1 / slope(v)
    lim = float(np.sum(dv * phi(v) * (s * (s - v) - 2 * (1 - x) + x * v * (s - v))))
    vals = []
    for n in (10**5, 10**6, 10**7):
        sd = 1 / sqrt(n)
        z = s[:, None] + sd * x24
        r = z[..., None] - sd * x24
        vr = inverse(r)
        f = w24 * phi(vr) / slope(vr)
        f /= f.sum(-1, keepdims=True)
        dvr = vr - v[:, None, None]
        m, rm = (f * dvr).sum(-1), (f * (r - s[:, None, None])).sum(-1)
        cov = (f * (dvr - m[..., None]) * (r - s[:, None, None] - rm[..., None])).sum(-1)
        t = s + (m @ w24) / (cov @ w24)
        vals.append(float(np.sum(dv * phi(v) * (s - v) * t)))
    ratio = (vals[1] - lim) / (vals[2] - lim)
    ok = lim < 0 and max(vals) < 0 and 7 < ratio < 13
    check("6  weight phi, smooth order", ok, f"limit {lim:.5f}; N=1e5,1e6,1e7: " + ", ".join(f"{q:.5f}" for q in vals))


if __name__ == "__main__":
    np.seterr(all="ignore")
    for part in (part1, part2, part3, part4, part5, part6):
        part()
    print("FAILED: " + ", ".join(FAILED) if FAILED else "all checks passed")
    sys.exit(bool(FAILED))
