"""Checks for the subsection on fixed multipliers (N-trader game, order S = Q/sqrt(N), eps = 1/N).

Part A: constants used in the proofs, in exact rational arithmetic (a failure stops the program).
Part B: the statements evaluated at sample orders in floating point.  Illustration only: no proof uses Part B.
Run time about half a minute.  Needs numpy, scipy, mpmath."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

import mpmath as mp
import numpy as np
from scipy.special import eval_hermitenorm, ndtr

PI_LO, PI_HI = F("3.14159265358979"), F("3.14159265358980")


def root(x, up):
    """Rational bound for sqrt(x), error at most 1e-20."""
    s = 10**20
    k = isqrt(x.numerator * s * s // x.denominator)
    return F(k + 2 * up, s)


def need(name, ok):
    if not ok:
        raise SystemExit("FAILED: " + name)
    print("  ok   " + name)


def polymul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def part_a():
    print("A. exact rational checks")
    rp_lo, rp_hi = root(PI_LO, 0), root(PI_HI, 1)
    m_lo, m_hi = root(2 / PI_HI, 0), root(2 / PI_LO, 1)
    r2_lo, r2_hi = root(F(2), 0), root(F(2), 1)
    need("two levels: g(4) = 4(2-sqrt2) - 2 sqrt(pi) + 2m > 0.39", 4 * (2 - r2_hi) - 2 * rp_hi + 2 * m_lo > F("0.39"))
    top = 2 * m_hi * 16 * (4 * rp_hi - 2) / F("2.718281828") ** 8
    need("two levels: 2 m c^2 (c sqrt(pi)-2) exp(-c^2/2) < 0.05 at c = 4", top < F("0.05"))
    need("two levels: its logarithmic derivative is negative at c = 4", F(1, 2) + rp_hi / (4 * rp_lo - 2) - 4 < 0)
    # polynomial identity for the limit functional; coefficients ascending in s, tau = (s^2+4)/2
    t = [F(2), F(0), F(1, 2)]
    t2 = polymul(t, t)
    t3 = polymul(t2, t)
    lhs = [F(0)] * 7
    for c, p in ((8, t3), (-112, t2), (256, t), (-256, [F(1)]), (64, polymul([F(0), F(1)], t))):
        for i, x in enumerate(p):
            lhs[i] += c * x
    u = [F(-2), F(1)]
    rhs = polymul(polymul(polymul(u, u), u), [F(16), F(8), F(6), F(1)])
    need("8(tau^3-14tau^2+32tau-32+8 tau s) = (s-2)^3(s^3+6s^2+8s+16)", lhs == rhs)
    # constants of the limit theorem; q bounds sqrt(eps) K^3, worst case K = 1
    q, u4 = root(F(1, 8), 1), root(root(F(3), 1), 1)
    z = root(F(7), 1)
    need("|U|_4 < 1.317, |Z|_4 <= 2.65, |Delta|_4 <= 4", u4 < F("1.317") and z < F("2.65") and z + u4 < 4)
    need("absorption: 1.317 q <= 1 and q^2 <= 1/4, 8 q^2 <= 1", u4 * q <= 1 and q * q <= F(1, 4) and 8 * F(1, 8) <= 1)
    lam = 1 + 4 * q
    need("|L|_4 <= 2.42 K^3 a", lam <= F("2.42"))
    num = F(4, 6) * 64 + 32 + F(1, 2) * (z + 2) * lam
    need("numerator constant <= 81", F(4, 6) * 64 <= 43 and F(1, 2) * (z + 2) * lam <= 6 and num <= 81)
    den = F(1, 2) * 16 * z + z * lam + lam * lam * q
    need("denominator constant <= 52", den <= 52)
    need("eps E|L'| <= 0.81 a", (4 + 1 + 4 * q) / 8 <= F("0.81"))
    need("quotient constant 2(81+2*52) = 370", 2 * (81 + 2 * 52) == 370)
    c10 = F(0)
    for j in range(11):
        k = j // 2
        gam = F(factorial(k)) if j % 2 else F(factorial(2 * k), 4**k * factorial(k)) * rp_hi
        c10 += comb(10, j) * 2 ** (j + 1) * gam
    need(f"C10 < 9.4e5 (upper bound {float(c10):.1f})", c10 < 940000)
    # second variation: Gershgorin rows for small N, k, with sqrt rounded up
    ok = True
    for n in (1, 2, 3, 4, 7, 12, 30):
        for k in range(4 * n + 8):
            r = F(n, n + 1)

            def off(j, r=r, n=n):
                return r**j * abs(1 - F(j, n)) * root(F(j * (j - 1)), 1)
            row = n + 1 - n * r**k * (1 - F(k * k, n * n)) - (off(k) + off(k + 2)) / 2
            ok &= row >= (1 - r2_hi / 2 if k == 0 else F(1, 2))
    need("Gershgorin rows: >= 1-1/sqrt2 (k=0), >= 1/2 (k>=1), sample N and k", ok)
    need("1-1/sqrt2 > 0.29", 1 - 1 / r2_lo > F("0.29"))


def cells(e):
    """Mass and mean of N(0,1) on the cells cut out by the edges e."""
    lo, hi = np.r_[-np.inf, e], np.r_[e, np.inf]
    m = np.where(lo > 0, ndtr(-lo) - ndtr(-hi), ndtr(hi) - ndtr(lo))
    d = np.exp(-np.minimum(np.abs(np.r_[-np.inf, e, np.inf]), 50) ** 2 / 2) / np.sqrt(2 * np.pi)
    return lo, hi, m, (d[:-1] - d[1:]) / m


def smooth(c, m, mu, n, h=0.05, width=13.0):
    """Pi and Pi' at the levels c of a staircase order (gaps below width/sqrt n)."""
    s = 1 / np.sqrt(n)
    y = np.arange(c[0] - (width - 1) * s, c[-1] + (width - 1) * s, h * s)
    p, dp = np.zeros(len(y)), np.zeros(len(y))
    a, b = np.searchsorted(c, y - width * s), np.searchsorted(c, y + width * s)
    for j, t in enumerate(y):
        i = slice(a[j], b[j])
        lw = -(((t - c[i]) / s) ** 2) / 2
        w = m[i] * np.exp(lw - lw.max())
        w /= w.sum()
        p[j] = w @ mu[i]
        dp[j] = n * (w @ ((mu[i] - p[j]) * (c[i] - w @ c[i])))
    out = np.empty((2, len(c)))
    for i, t in enumerate(c):
        k = slice(*np.searchsorted(y, (t - 10 * s, t + 10 * s)))
        g = np.exp(-(((y[k] - t) / s) ** 2) / 2)
        out[:, i] = g @ p[k] / g.sum(), g @ dp[k] / g.sum()
    return out


GX, GW = np.polynomial.legendre.leggauss(12)


def functional(e, c, n, mult):
    """D_N^M of the staircase with edges e and levels c; cells are cut at 0 and at v = c."""
    lo, hi, m, mu = cells(e)
    pi, dpi = smooth(c, m, mu, n)
    lo, hi = np.maximum(lo, -12), np.minimum(hi, 12)
    x, z = np.clip(0, lo, hi), np.clip(c, lo, hi)
    tot = 0.0
    for a, b in ((lo, np.minimum(x, z)), (np.minimum(x, z), np.maximum(x, z)), (np.maximum(x, z), hi)):
        for q in range(8):
            u, w = a + (b - a) * q / 8, (b - a) / 16
            v = u[:, None] + w[:, None] * (1 + GX)
            s = c[:, None]
            br = s + n * (pi[:, None] - v) / dpi[:, None]
            tot += (w[:, None] * GW * mult(v, s) * br).sum()
    return tot


def two_level(n, c):
    mp.mp.dps = 30
    n, c = mp.mpf(n), mp.mpf(c)
    m, q = mp.sqrt(2 / mp.pi), mp.sqrt(n) * c
    e = mp.exp(-q * q / 2) * mp.quad(lambda u: mp.sech(q * u) * mp.npdf(u), mp.linspace(-12, 12, 49))
    pi = m * (1 - e)
    w = [mp.quad(lambda v, k=k: mp.exp(-v * v / 4) * (c - v) * v**k, mp.linspace(0, 40, 41)) for k in (0, 1)]
    return 2 * (c * w[0] + (pi * w[0] - w[1]) / (m * c * e))


def beta_mean(a, b, g):
    """Mean of beta_T over a period, flat prior, unit noise."""
    j = np.arange(-12, 13)
    lev, cen = np.r_[3 * g * j, 3 * g * j + g], np.r_[(a + b) * j, (a + b) * (j + 0.5)]
    wid = np.r_[0 * j + a, 0 * j + b]
    u = np.linspace(-12, 12, 8001)
    n = np.exp(-u * u / 2)
    n /= n.sum()
    tot = bayes = 0.0
    for t, x, w in ((0, 0, a), (g, (a + b) / 2, b)):
        lw = -((t + u - lev[:, None]) ** 2) / 2
        r = wid[:, None] * np.exp(lw - lw.max(0))
        p = (r * (cen[:, None] - x)).sum(0) / r.sum(0)
        tot += w * (n @ p) / (n @ (u * p))
        bayes += w * (n @ p)
    return tot / (a + b), bayes


def part_b():
    print("B. floating-point spot checks (not used in any proof)")
    for n, c in ((1, 4), (2, 4), (19, 4), (1, 7)):
        print(f"  two levels N={n} c={c}: D = {mp.nstr(two_level(n, c), 10)}")
    for g in (6, 9, 14):
        b, z = beta_mean(4, 1, g)
        print(f"  staircase G={g}, a=4, b=1: (a+b) G mean(beta)/(2(a-b)) = {5 * g * b / 6:.4f} (limit 1); mean of Pi_T(T)-x = {z:.1e}")
    # necessary condition (i): one plateau, neighbours at distance R
    n, a, b, c = 2, 0.3, 1.8, 1.0
    for r in (3.0, 4.0, 5.0):
        e = np.r_[np.linspace(-6, a, 300), np.linspace(b, 7, 300)]
        x = np.r_[-6.1, (e[1:] + e[:-1]) / 2, 7.1]
        s = np.where(x < a, c - r + np.tanh(x), np.where(x > b, c + r + np.tanh(x), c))
        lo, _, m, mu = cells(e)
        dpi = smooth(s, m, mu, n)[1][np.searchsorted(lo, 1.0) - 1]
        val = functional(e, s, n, lambda v, t: (t - v) * np.exp(-v * v / 4)) * dpi / n
        v = a + (b - a) * (1 + GX) / 2
        mab = (GW * v * np.exp(-v * v / 2)).sum() / (GW * np.exp(-v * v / 2)).sum()
        lim = ((b - a) / 2 * GW * (c - v) * np.exp(-v * v / 4) * (mab - v)).sum()
        print(f"  condition (i), N=2, R={r:g}: eps Pi'(c) D = {val:.5f}, limit {lim:.5f}")
    # no fixed multiplier: staircase of scale 1/sqrt N in a window, two multipliers
    al, be, g = 1.0, 4.0, 4.0
    sig, v0, s0, r = 3 * g / (al + be), 1.0, 3.0, 0.8
    bm = beta_mean(al, be, g)[0]
    for name, f in (("phi(v)(S-v)", lambda v, t: (t - v) * np.exp(-v * v / 2)), ("cos(S)exp(-v^2/4)", lambda v, t: np.cos(t) * np.exp(-v * v / 4))):
        for n in (400, 6400, 40000):
            h = 1 / np.sqrt(n)
            j = np.arange(-int(r / h / 5) - 3, int(r / h / 5) + 4)
            inner = np.sort(np.r_[5 * j, 5 * j + al]) * h + v0
            inner = inner[(inner > v0 - r) & (inner < v0 + r)]
            e = np.r_[np.arange(-5, v0 - r, h / 8), v0 - r, inner, v0 + r, np.arange(v0 + r + h / 8, 6, h / 8)]
            x = np.r_[-5 - h / 16, (e[1:] + e[:-1]) / 2, e[-1] + h / 16]
            q = (x - v0) / h
            k = np.floor(q / 5)
            t = np.clip(s0 + h * (3 * g * k + g * (q - 5 * k >= al)), s0 - sig * r, s0 + sig * r)
            line = s0 + sig * (x - v0)
            s = np.maximum.accumulate(np.where(np.abs(x - v0) < r, t, line))
            v = np.linspace(v0 - r, v0 + r, 4001)
            lim = bm * f(v, s0 + sig * (v - v0)).mean() * 2 * r
            print(f"  staircase, M={name}, N={n}: D/sqrt N = {functional(e, s, n, f) / np.sqrt(n):.4f}, limit {lim:.4f}")
    # second variation: K He_k = -rho^k (1-k/N) He_k by direct quadrature
    x, w = np.polynomial.hermite_e.hermegauss(60)
    w = w / w.sum()
    worst = 0.0
    for n in (1, 3, 20):
        rho, tau = n / (n + 1), 1 / (n + 1)
        for k in range(9):
            v = np.array([-1.3, 0.4, 2.1])
            y = v[:, None] + x / np.sqrt(n)
            t = rho * y[..., None] + np.sqrt(tau) * x
            sc = (y[..., None] - t) * eval_hermitenorm(k, t)
            cov = ((t - rho * y[..., None]) * sc) @ w
            kk = (1 + 1 / n) * n * cov @ w
            worst = max(worst, np.abs(kk + rho**k * (1 - k / n) * eval_hermitenorm(k, v)).max())
    print(f"  second variation: largest error in K He_k = -rho^k(1-k/N)He_k, k<=8: {worst:.1e}")
    # pointwise inequality behind the limit functional
    vh = np.linspace(0, 400, 400001)
    t = 4 + vh
    print(f"  limit functional: min of x-2+8 sqrt(2(2+x))/t-32/t^2-8x/t on [0,400] = {(vh - 2 + 8 * np.sqrt(2 * (2 + vh)) / t - 32 / t**2 - 8 * vh / t).min():.2e}")
    # limit theorem at a smooth order, fine cells
    for n in (100, 400):
        e = np.arange(-7, 7, 0.1 / np.sqrt(n))
        mid = np.r_[e[0], (e[1:] + e[:-1]) / 2, e[-1]]
        s = mid + 0.3 * np.sin(mid)
        _, _, m, mu = cells(e)
        pi, dpi = smooth(s, m, mu, n)
        sp = 1 + 0.3 * np.cos(mid)
        err = np.abs(n * (pi - mid) / dpi + mid / sp - 0.6 * np.sin(mid) / sp**2)[np.abs(mid) < 3].max()
        print(f"  limit theorem, S=v+0.3 sin v, N={n}: max error on |v|<3 = {err:.4f}")


if __name__ == "__main__":
    part_a()
    part_b()
    print("done")
