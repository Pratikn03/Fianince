"""Checks for the section "A small fee: the order far in the tail" (Kyle game, N traders, fee z).

The section's results are proved by hand; nothing here is a step of a proof.
Part A is exact (rational arithmetic), part B is floating point or multiprecision.

A1  L v^n computed from the definition of L by exact Gaussian moments, against
    L He_n = lam(n) He_n + n(n-1) beta(n-2) He_{n-2}, which is the symbol identity of the transpose lemma at integers.
A2  the Euler identity sum (-1)^n q^(n(n+1)/2)/((1-q)...(1-q^n)) = prod (1-q^j), as power series.
B1  int mu (I+L) f = 0 for f = v|v| (growing), mu built at a zero nu of d; control: nu moved off the zero.
B2  h_* from its Hermite series satisfies h_* + L h_* = -1 at v = 20, 30 by direct quadrature of L, and |h_*| is large there.
B3  the nonlinear remainder K(h) is quadratic in the size of h, for h = M v cos v.
"""
import sys
from fractions import Fraction as Fr
from math import comb

import numpy as np
from mpmath import exp, findroot, log, mp, mpc, mpf, pi, sqrt
from scipy.special import gamma

FAILED = []


def report(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name, info)
    if not ok:
        FAILED.append(name)


# ---------- exact part ----------
def moment(k, var):
    out = Fr(1)
    for j in range(k - 1, 0, -2):
        out *= j * var
    return out if k % 2 == 0 else Fr(0)


def l_monomial(N, n):
    """L v^n as {power of s: coefficient}; L f(s) = E[(1+sA) N W (sig2 (s+A) - W) f(r(s+A)+W)], A~N(0,1/N), W~N(0,1/(N+1))."""
    r, sig2 = Fr(N, N + 1), Fr(1, N + 1)
    poly = {}
    for k in range(n + 1):  # (r(s+A)+W)^n
        for i in range(k + 1):  # (s+A)^k
            c = comb(n, k) * comb(k, i) * r**k
            a, b, w = i, k - i, n - k  # s^a A^b W^w
            for da, db, dw, f in ((1, 0, 1, sig2), (0, 1, 1, sig2), (0, 0, 2, Fr(-1))):
                for ea, eb in ((0, 0), (1, 1)):
                    m = moment(b + db + eb, Fr(1, N)) * moment(w + dw, sig2)
                    key = a + da + ea
                    poly[key] = poly.get(key, 0) + N * c * f * m
    return poly


def hermite(n):
    a, b = {0: Fr(1)}, {1: Fr(1)}
    if n == 0:
        return a
    for k in range(1, n):
        c = {p + 1: q for p, q in b.items()}
        for p, q in a.items():
            c[p] = c.get(p, 0) - k * q
        a, b = b, c
    return b


def clean(p):
    return {k: v for k, v in p.items() if v}


def part_a():
    def lam(N, n):
        return Fr(n * n - N * N, N * (N + 1)) * Fr(N, N + 1) ** n

    def beta(N, n, sign=1):
        return sign * Fr(n + 2 - N, N * (N + 1)) * Fr(N, N + 1) ** (n + 2)

    def holds(N, n, sign):
        left = {}
        for p, q in hermite(n).items():
            for k, v in l_monomial(N, p).items():
                left[k] = left.get(k, 0) + q * v
        right = {k: lam(N, n) * v for k, v in hermite(n).items()}
        if n >= 2:
            for k, v in hermite(n - 2).items():
                right[k] = right.get(k, 0) + n * (n - 1) * beta(N, n - 2, sign) * v
        return clean(left) == clean(right)

    cases = [(N, n) for N in (1, 2, 3, 5, 8, 20) for n in range(13)]
    report("A1 symbol identity, exact", all(holds(N, n, 1) for N, n in cases), f"{len(cases)} cases")
    report("A1 control (sign of beta reversed) is rejected", not all(holds(N, n, -1) for N, n in cases))
    top = 80
    total, term, prod = [0] * top, [1] + [0] * (top - 1), [1] + [0] * (top - 1)
    n = 0
    while any(term):
        total = [x + y for x, y in zip(total, term)]
        n += 1
        term = [0] * n + [-x for x in term[: top - n]]  # times -q^n
        for i in range(n, top):  # divided by 1 - q^n
            term[i] += term[i - n]
    for j in range(1, top):
        for i in range(top - 1, j - 1, -1):
            prod[i] -= prod[i - j]
    report("A2 Euler identity to order q^79", total == prod)


# ---------- numerical part ----------
def l_kernel(N, s, t):
    """E[(1+sA) N W (sig2(s+A)-W) | rA+W = t] in closed form (t = V - r s)."""
    r, sig2 = N / (N + 1), 1 / (N + 1)
    var = r * r / N + sig2
    ga, gw = (r / N) / var, sig2 / var  # regression coefficients
    ca = 1 / N - ga * ga * var  # Var(A|t); Var(W|t) = r^2 ca, Cov = -r ca
    a, w = ga * t, gw * t
    vw, cv = r * r * ca, -r * ca
    e_w, e_wa, e_ww = w, a * w + cv, w * w + vw
    e_waa = w * (a * a + ca) + 2 * a * cv
    e_wwa = a * (w * w + vw) + 2 * w * cv
    return N * (sig2 * (s * e_w + e_wa) - e_ww + s * (sig2 * (s * e_wa + e_waa) - e_wwa)), var


def zero(N, k):
    ell = log(mpf(N + 1) / N)
    y = 2 * k * pi / ell
    x = log((y * y + N * N) / (N * (N + 1)) + 1) / ell
    return findroot(lambda t: t * t - N * N + N * (N + 1) * exp(ell * t), mpc(x, y))


def functional(N, nu, s):
    r = N / (N + 1)
    x, w = np.polynomial.legendre.leggauss(700)
    t, w = 7 * (x + 1), 7 * w
    big, c = 0, 1.0
    for j in range(60):
        a = nu + 2 * j
        big = big + c * np.exp(a * np.log(t) - t * t / 2)
        beta = (a + 2 - N) * r ** (a + 2) / (N * (N + 1))
        c = c * beta / (1 + ((a + 2) ** 2 - N * N) * r ** (a + 2) / (N * (N + 1)))
    return np.sin(np.outer(s, t)) @ (big * w)


def apply_l(N, f, s):
    """L f(s) by Gauss-Legendre in V, split at 0."""
    x, w = np.polynomial.legendre.leggauss(600)
    v = np.concatenate((45 * (x - 1), 45 * (x + 1)))
    w = np.concatenate((w, w)) * 45
    t = v - N / (N + 1) * s[:, None]
    ker, var = l_kernel(N, s[:, None], t)
    return (ker * np.exp(-t * t / (2 * var)) / np.sqrt(2 * np.pi * var)) @ (w * f(v))


def pair_with_f(N, nu):
    """int mu v|v| dv in closed form: int_0^oo s^2 sin(ts) ds = -2/t^3 (Abel)."""
    r, c, tot = N / (N + 1), 1.0, 0.0
    for j in range(60):
        a = nu + 2 * j
        tot -= 4 * c * 2 ** (a / 2 - 2) * gamma(a / 2 - 1)
        beta = (a + 2 - N) * r ** (a + 2) / (N * (N + 1))
        c = c * beta / (1 + ((a + 2) ** 2 - N * N) * r ** (a + 2) / (N * (N + 1)))
    return tot


def part_b1():
    x, w = np.polynomial.legendre.leggauss(1800)
    s, w = 30 * (x + 1), 30 * w  # shorter ranges truncate the tail of mu visibly
    for N, k in ((2, 1), (3, 1), (5, 1)):
        lf = apply_l(N, lambda v: v * np.abs(v), s)
        nu = complex(zero(N, k))

        def ratio(nu, N=N, lf=lf):
            base = pair_with_f(N, nu)
            return abs(base + 2 * np.sum(w * functional(N, nu, s) * lf)) / abs(base)

        good, bad = ratio(nu), ratio(nu + 0.2)
        report(f"B1 N={N} nu={nu:.4f}", good < 5e-3 and bad > 0.05, f"zero {good:.1e}, control {bad:.1e}")


def hstar_series(N, nmax):
    """e_n with h_* = -sgn + sum e_n He_n, n odd."""
    r, c = mpf(N) / (N + 1), mpf(1) / (N * (N + 1))
    s = {1: 2 / sqrt(2 * pi)}
    for n in range(1, nmax + 4, 2):
        s[n + 2] = -s[n] * n / ((n + 1) * mpf(n + 2))
    e = {nmax + 2: mpf(0)}
    for n in range(nmax, 0, -2):
        lam = c * (n * n - N * N) * r**n
        b = c * (n + 2) * (n + 1) * (n + 2 - N) * r ** (n + 2)
        e[n] = (lam * s[n] + b * (s[n + 2] - e[n + 2])) / (1 + lam)
    return e


def hstar(e, nmax, v):
    a, b, tot = mpf(1), mpf(v), mpf(0)
    for n in range(1, nmax + 1):
        if n % 2:
            tot += e[n] * b
        a, b = b, v * b - n * a
    return tot - (1 if v > 0 else -1)


def part_b2():
    mp.dps = 250
    nmax = 1201
    gx, gw = np.polynomial.hermite_e.hermegauss(60)
    gw = gw / gw.sum()
    for N, s in ((1, 20), (1, 30), (2, 20), (2, 30)):
        e = hstar_series(N, nmax)
        _, var = l_kernel(N, s, 0.0)
        t = np.sqrt(var) * gx
        vals = np.array([float(hstar(e, nmax, mpf(float(N / (N + 1) * s + x)))) for x in t])
        lh = np.sum(gw * l_kernel(N, s, t)[0] * vals)
        h = float(hstar(e, nmax, mpf(s)))
        report(f"B2 N={N} v={s}", abs(h + lh + 1) < 1e-6 * abs(h) and abs(h) > 10 * (N + 1), f"h_*={h:.3f}, residual {h + lh + 1:.1e}")


def part_b3():
    N = 2
    v, w = np.polynomial.legendre.leggauss(1200)
    v, w = 14 * v, 14 * w
    gu, wu = np.polynomial.hermite_e.hermegauss(60)
    wu = wu / wu.sum()
    s = np.linspace(0.5, 6, 12)
    lam0 = np.sqrt(N) / (N + 1)

    def f(x):
        return x * np.cos(x)

    size = []
    for M in (4e-3, 2e-3, 1e-3):
        X = np.sqrt(N) * (s + M * f(s))
        y = (X[:, None] + gu).ravel()
        e = -v * v / 2 - (y[:, None] - np.sqrt(N) * (v + M * f(v))) ** 2 / 2
        e = np.exp(e - e.max(1, keepdims=True)) * w
        dp = ((e @ v) / e.sum(1) - lam0 * y).reshape(len(s), -1)
        g = dp @ wu + X / N * (dp @ (wu * gu))
        size.append(np.max(np.abs(g - M * apply_l(N, f, s))))
    q = [size[0] / size[1], size[1] / size[2]]
    report("B3 remainder is quadratic (ratio near 4)", all(3.6 < x < 4.4 for x in q), f"{q[0]:.3f} {q[1]:.3f}")


if __name__ == "__main__":
    part_a()
    part_b1()
    part_b2()
    part_b3()
    print("FAILED: " + ", ".join(FAILED) if FAILED else "all checks passed")
    sys.exit(bool(FAILED))
