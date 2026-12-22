"""Checks for the uniqueness theorem without a fee (N <= 18).

Part 1: positivity of P on the compact box, in outward-rounded interval arithmetic (numpy nextafter after every operation).

Rational coefficients in r (x = r^18), all operations +,-,*,/ of IEEE doubles,
each result moved one ulp outward. The box is (r,h,t), t = x T, on r in [1/1.9, 1], h in [0,2], t in [0,4] minus x>0.95.
Only lower bounds are propagated.
Part 2: the algebraic identities of the certificate (sympy).
"""

import sys
import time

import numpy as np
import sympy as sp

INF = np.inf


def dn(z):
    return np.nextafter(z, -INF)


def up(z):
    return np.nextafter(z, INF)


def pw(r, n, rnd):  # r>0, integer power by repeated multiplication, rounded in direction rnd
    out, base = None, r
    while n:
        if n & 1:
            out = base if out is None else rnd(out * base)
        n >>= 1
        if n:
            base = rnd(base * base)
    return out


def mlo(c, a, b):  # lower bound of c*T for T in [a,b], a>=0, true coefficient >= c
    return dn(np.where(c >= 0, c * a, c * b))


def lower(b, M):
    r0, r1, h0, h1, t0, t1 = b
    x0, x1 = pw(r0, M, dn), pw(r1, M, up)
    # s = (M r^(M-1) + r^(2M))/(M+1), increasing in r
    s0 = dn(dn(dn(M * pw(r0, M - 1, dn)) + pw(r0, 2 * M, dn)) / (M + 1))
    s0 = np.maximum(s0, x0)
    # (s-x)/x = (M/r + r^M)/(M+1) - 1, decreasing on r<1
    psi = np.maximum(dn(dn(dn(dn(M / r1) + pw(r1, M, dn)) / (M + 1)) - 1), 0)
    sig = dn(x0 * psi)
    # C = M (r^(2M+2) - r^(M+1))/(M+1) and C >= -1/4
    c = dn(dn(M * dn(pw(r0, 2 * M + 2, dn) - pw(r1, M + 1, up))) / (M + 1))
    c = np.maximum(c, -0.25)
    w0, w1 = dn(1 + h0), up(1 + h1)
    T0, T1 = dn(t0 / x1), up(t1 / x0)
    al = dn(dn(2 * dn(w0 * w0)) * dn(s0 + dn(sig / h1)))
    q0 = dn(1 - x1)
    q0 = np.maximum(q0, 0)
    c0 = np.maximum(dn(dn(c + dn(1 / x1)) - 1), dn(dn(q0 * q0) * dn(1 + dn(1 / x1))))
    # c1 = alpha - 4h - 2 + 2C + h/(w x)
    c1 = dn(dn(dn(dn(al - up(4 * h1)) - 2) + 2 * c) + dn(h0 / up(up(1 + h0) * x1)))
    c2 = dn(dn(2 * al - 2 * w1) + c)
    q = dn(c2 + dn(al * T0))  # lower bound of c2 + alpha T
    lin = dn(c1 + mlo(q, T0, T1))
    p1 = dn(c0 + mlo(lin, T0, T1))
    p2 = dn(c0 + dn(mlo(c1, T0, T1) + dn(np.where(q >= 0, q * dn(T0 * T0), q * up(T1 * T1)))))
    pos = np.where(q > 0, q, 1.0)
    neg = np.minimum(c1, 0)
    p3 = np.where(q > 0, dn(c0 - up(up(neg * neg) / dn(4 * pos))), -INF)
    return np.maximum(np.maximum(p1, p2), p3)


def box():
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    t = time.time()
    n = 12
    rmin = np.nextafter(1 / 1.9, 0) - 1e-12
    rmax = 0.95 ** (1 / M) + 1e-12
    assert pw(np.array([rmax]), M, dn)[0] >= 0.95
    rr, hh = np.linspace(rmin, rmax, n + 1), np.linspace(0, 2, n + 1)
    tt = np.concatenate([[0], np.geomspace(1e-4, 4, n)])
    tt[-1] = 4.0
    i, j, k = (z.ravel() for z in np.meshgrid(*[np.arange(n)] * 3, indexing="ij"))
    b = np.stack([rr[i], rr[i + 1], hh[j], hh[j + 1], tt[k], tt[k + 1]])
    stack, total, worst = [b], 0, INF
    while stack:
        b = stack.pop()
        if b.shape[1] > 500000:
            half = b.shape[1] // 2
            stack += [b[:, :half], b[:, half:]]
            continue
        total += b.shape[1]
        lo = lower(b, M)
        good = lo > 0
        if good.any():
            worst = min(worst, lo[good].min())
        b = b[:, ~good]
        if b.shape[1] == 0:
            continue
        wd = np.stack([(b[1] - b[0]) * M / b[1], (b[3] - b[2]) / (0.02 + b[2]), (b[5] - b[4]) / (1e-3 + b[4])])
        if wd.max(0).min() < 1e-7 or total > 3e8:
            sys.exit(f"FAILED near {b[:, 0]} after {total}")
        ax = wd.argmax(0)
        lf, rt = b.copy(), b.copy()
        for q in range(3):
            mid = (b[2 * q] + b[2 * q + 1]) / 2
            lf[2 * q + 1] = np.where(ax == q, mid, b[2 * q + 1])
            rt[2 * q] = np.where(ax == q, mid, b[2 * q])
        stack.append(np.concatenate([lf, rt], 1))
    print(f"N={M}: complete, {total} boxes, smallest accepted lower bound {worst:.2e}, {time.time() - t:.0f}s")


def identities():
    v, y, x, e, s, c, h, t, w = sp.symbols("v y x e s c h t w", positive=True)
    k, n = 1 + e, 1 / e
    q, u = sp.sqrt(n) * y * x ** (-e), y * x / (n + 1)
    a, m, mu = n * u / q, v - u, sp.sqrt(n) / (n + 1)
    ell = y**2 * (x ** (1 - e) + e * x**2) / k - v * y * x + (x ** (2 * k) - x**k) / k
    r1 = sp.simplify(sp.powsimp(sp.expand(a**2 - m * u + mu * (q * u - a) - k * n / (n + 1) ** 2 * ell), force=True))
    base = y**2 * s + c
    g = 2 * y * (y - v) / (2 * y + v**2 * (y - v))
    al = 2 * w**2 * (w * s - x) / h
    p = c + 1 / x - 1 + (al - 4 * w + 2 + 2 * c + h / (w * x)) * t + (2 * al - 2 * w + c) * t**2 + al * t**3
    sub = {w: y / v, h: y / v - 1, t: v**2 * (y - v) / (2 * y)}
    r2 = sp.simplify(base - v * y * x + sp.diff(g, v) + sp.diff(g, y) / x - v * g - (p / (1 + t) ** 2).subs(sub, simultaneous=True))
    g, d = (y - v) - v / 2 * (y - v) ** 2, v - y
    mid = base - v * y * x - 1 + 1 / x + d**2 * (v**2 - 1) / 2 + v * d / x
    r3 = sp.simplify(base - v * y * x + sp.diff(g, v) + sp.diff(g, y) / x - v * g - mid)
    g = (y + w) * (1 + w**2 / 2)  # v = -w < 0
    neg = base + w * y * x + 1 / x - 1 + w**2 / 2 * (1 / x - 1) + w**4 / 2 + w**3 * y / 2
    r4 = sp.simplify(base + w * y * x - sp.diff(g, w) + sp.diff(g, y) / x + w * g - neg)
    print("identities (all must be 0):", r1, r2, r3, r4)
    assert r1 == r2 == r3 == r4 == 0


if __name__ == "__main__":
    box()
    identities()
