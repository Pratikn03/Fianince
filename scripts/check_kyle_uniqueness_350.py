"""Checks for the uniqueness theorem without a fee, extension to N <= 350 (Technical Appendix, sec. kyle_350).

1. Box step: P > 0 on r in [1/3, 1], h in [0, 20], th in [0, 1] (x = r^350, th = 1/(1 + 0.0088 v^2)), except at the
   equality point x = 1, T = 0.  Interval arithmetic on IEEE doubles: after every operation the lower end is moved to
   the next double below and the upper end to the next double above.  Sub-boxes share their corners exactly.
2. The identity F (1 + T)^2 = P (sympy).
3. The constants of the hand cases, as polynomial inequalities with rational coefficients.
4. F >= 0 at random points and F < 0 at one point for N = 400, in exact rational arithmetic.

usage: check_kyle_uniqueness_350.py [N]      (about one minute; N = 350 covers every smaller N)
"""

import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

A0, B0, C0, D0, M0, N0 = Fr(62, 100), Fr(39, 10), Fr(9, 10), Fr(1, 2), Fr(115, 100), Fr(88, 10000)


class Iv:
    """Interval [lo, hi] of arrays, rounded outward."""

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, o):
        return Iv(np.nextafter(self.lo + o.lo, -np.inf), np.nextafter(self.hi + o.hi, np.inf))

    def __sub__(self, o):
        return Iv(np.nextafter(self.lo - o.hi, -np.inf), np.nextafter(self.hi - o.lo, np.inf))

    def __mul__(self, o):
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        lo = np.minimum(np.minimum(p[0], p[1]), np.minimum(p[2], p[3]))
        hi = np.maximum(np.maximum(p[0], p[1]), np.maximum(p[2], p[3]))
        return Iv(np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))

    def inv(self):
        """1/z for z > 0 (hi = inf where lo = 0)."""
        return Iv(np.maximum(np.nextafter(1 / self.hi, -np.inf), 0), np.nextafter(1 / self.lo, np.inf))

    def clip(self, hi=np.inf):
        return Iv(np.clip(self.lo, 0, hi), np.clip(self.hi, 0, hi))


def pt(z):
    return Iv(z, z)


def low(z):
    return pt(z.lo)


def const(q):
    f = np.float64(q.numerator) / np.float64(q.denominator)
    return pt(f) if Fr(float(f)) == q else Iv(np.nextafter(f, -np.inf), np.nextafter(f, np.inf))


def power(z, n):
    """z^n for z >= 0."""
    out = None
    while n:
        if n & 1:
            out = z if out is None else (out * z).clip()
        n >>= 1
        z = (z * z).clip() if n else z
    return out


ONE, TWO, FOUR = (pt(np.float64(j)) for j in (1, 2, 4))
A_, B_, C_, D_, M_, N_ = (const(q) for q in (A0, B0, C0, D0, M0, N0))


def min_q(q):
    """Lower bound of z^2 - z for z in q, a subset of [0, 1] up to rounding."""
    m = pt(np.where(q.hi <= 0.5, q.hi, np.where(q.lo >= 0.5, q.lo, 0.5)))
    return low(m * (m - ONE))


def positive(q0, q1, q2, t0, t1):
    """q0 + q1 T + q2 T^2 > 0 on [t0, t1] (t1 may be inf) for point coefficients."""
    fin = np.isfinite(t1)
    a, b = pt(t0), pt(np.where(fin, t1, 0))
    va, vb = (q0 + a * (q1 + a * q2)).lo > 0, fin & ((q0 + b * (q1 + b * q2)).lo > 0)
    convex = q2.lo >= 0
    ok = convex & (q0.lo > 0) & ((q1.lo >= 0) | ((FOUR * q0 * q2 - q1 * q1).lo > 0))
    ok |= convex & va & ((q1 + TWO * a * q2).lo >= 0)
    ok |= convex & vb & ((q1 + TWO * b * q2).hi <= 0)
    return ok | (~convex & va & vb)


def accept(n, box):
    r, h, th = Iv(box[0], box[1]), Iv(box[2], box[3]), Iv(box[4], box[5])
    e, k = const(Fr(1, n)), const(Fr(n + 1, n))
    r1, h1 = pt(r.hi), pt(h.hi)
    x1 = power(r1, n)
    x = Iv(power(pt(r.lo), n).lo, np.minimum(x1.hi, 1))
    w = ONE + h
    psi = low((r1.inv() + e * x1) * k.inv() - ONE).clip()  # s/x - 1 decreases in x
    c = low(min_q(Iv((pt(x.lo) * pt(r.lo)).lo, np.minimum((x1 * r1).hi, 1))) * k.inv())
    c0 = low(min_q((x1 * r1).clip(1)) * k.inv() + x1.inv() - ONE)  # C + 1/x - 1 decreases in x
    f = Iv((pt(h.lo) * (pt(h.lo) + D_).inv()).lo, (h1 * (h1 + D_).inv()).hi).clip(1)  # h/(h + 1/2)
    d = A_ + B_ * h + C_ * f + M_ * th
    kap = ((B_ * h + C_ * f * (ONE - f)).clip() * d.inv()).clip(1)
    g2 = TWO * M_ * N_ * th * th
    a = ((th.inv() - ONE) * N_.inv()).clip()  # v^2
    a = Iv(a.lo, np.where(th.lo > 0, a.hi, np.inf))
    t0 = np.maximum((pt(a.lo) * pt(h.lo) * pt(d.hi).inv()).lo, 0)
    fin = np.isfinite(a.hi)
    t1 = np.where(fin, (pt(np.where(fin, a.hi, 0)) * h1 * pt(d.lo).inv()).hi, np.inf)

    gx = low(pt(x.lo) * (pt(w.lo) + (psi * low(h1.inv() + TWO + pt(h.lo))).clip()))  # alpha >= D gx
    al = low(d * gx)
    base = low(d * (gx - ONE) + TWO * c - h)
    c1 = low(base + kap * (x.inv() - w))
    c2 = low(d * (TWO * gx - ONE) + c - g2)

    # (d1): T (T - t)^2 >= 0
    rad = np.sqrt(np.maximum(c2.lo**2 - 3 * al.lo * c1.lo, 0))
    ok = np.zeros(len(r.lo), bool)
    for t in (np.maximum((rad - c2.lo) / (3 * al.lo), 0), np.sqrt(kap.lo / (x.hi * al.lo)), t0, np.where(fin, t1, 0)):
        t = pt(np.where(np.isfinite(t), t, 0))
        ok |= positive(c0, low(c1 - t * t * al), low(c2 + TWO * t * al), t0, t1)

    # (d2): alpha T^3 + (kappa/x) T >= 2 T^2 (D_h (h w + w^2 psi))^(1/2)
    z = (h1 + D_).inv()
    m = np.maximum((low(B_ + C_ * D_ * z * z) * (pt(h.lo) * pt(w.lo) + pt(w.lo) * pt(w.lo) * psi)).lo, 0)
    root = pt(np.maximum(np.nextafter(np.sqrt(m), -np.inf), 0))
    ok |= positive(c0, low(base - kap * w), low(c2 + TWO * root), t0, t1)

    # (d3): quadratic form in (1 - x, T)
    xl, wl, al0 = pt(x.lo), pt(w.lo), pt(a.lo)
    sig = low(e * k.inv() * (ONE - pt(np.float64(0.5)) * (xl * xl).inv())).clip()
    q0 = low(ONE + x.inv() + pt(np.float64(1.5)) * e * power(xl, 5) + al0 * wl * wl * sig)
    q1 = low(kap - d * w - TWO)
    ex = low(d - ONE - kap)
    up_side = np.where(fin, (low(d * ex) * pt(np.where(fin, a.hi, 1)).inv()).lo, 0)
    down_side = np.where(a.lo > 0, (d * ex * pt(np.where(a.lo > 0, a.lo, 1)).inv()).lo, -np.inf)
    extra = pt(np.where(ex.lo >= 0, np.maximum(up_side, 0), down_side))
    q2 = low(d * (TWO * wl * xl - ONE) - (ONE - xl) - g2 + extra)
    return ok | ((x.lo > 0.6) & (q2.lo > 0) & ((FOUR * q0 * q2 - q1 * q1).lo > 0))


def box_step(n, chunk=200_000, limit=60_000_000):
    start = time.time()
    rr = np.append(np.linspace(np.nextafter(1 / 3, 0), 1, 20)[:-1], 1.0)
    hh = np.concatenate([[0], np.geomspace(1e-5, 20, 20)[:-1], [20.0]])
    tt = np.linspace(0, 1, 9)
    grids = np.meshgrid(*(np.arange(len(z) - 1) for z in (rr, hh, tt)), indexing="ij")
    i, j, m = (q.ravel() for q in grids)
    stack = [np.stack([rr[i], rr[i + 1], hh[j], hh[j + 1], tt[m], tt[m + 1]])]
    assert Fr(rr[0]) < Fr(1, 3) and (stack[0][::2] < stack[0][1::2]).all()
    roots, tested, accepted = len(i), 0, 0
    while stack:
        b = stack.pop()
        while stack and b.shape[1] < chunk // 2:
            b = np.concatenate([b, stack.pop()], 1)
        if b.shape[1] > chunk:
            stack.append(b[:, chunk:])
            b = b[:, :chunk]
        ok = accept(n, b)
        tested += len(ok)
        accepted += int(ok.sum())
        b = b[:, ~ok]
        if not b.shape[1]:
            continue
        x0, x1 = b[0] ** n, b[1] ** n
        psi = (1 / b[1] + x1 / n) / (1 + 1 / n) - 1
        size = np.stack(
            [
                n * (b[1] - b[0]) / b[1] * np.maximum(1, 0.3 / (1.0001 - x0)),
                (b[3] - b[2]) / (b[2] + 0.1 * (1 - x0) + psi),
                1.5 * (b[5] - b[4]) / (0.15 + b[4]),
            ]
        )
        axis = size.argmax(0)
        left, right = b.copy(), b.copy()
        for q in range(3):
            mid = (b[2 * q] + b[2 * q + 1]) / 2
            left[2 * q + 1] = np.where(axis == q, mid, b[2 * q + 1])
            right[2 * q] = np.where(axis == q, mid, b[2 * q])
        if tested > limit or not ((left[::2] < left[1::2]).all() and (right[::2] < right[1::2]).all()):
            print(f"N={n}: FAILED after {tested} boxes, for example at", b[:, 0].tolist())
            return False
        stack.append(np.concatenate([left, right], 1))
    complete = 2 * accepted == tested + roots  # every box is accepted or split in two
    print(f"N={n}: complete={complete}, {accepted} accepted sub-boxes, {time.time() - start:.0f}s")
    return complete


def deficit(a, b, c, d, m, n, h, aa):
    return a + b * h + c * h / (h + d) + m / (1 + n * aa)


def identity():
    v, y, x, s, c, a, b, cc, d, m, n = sp.symbols("v y x s C a b c d m n", positive=True)
    h, aa = y / v - 1, v**2
    w, dd = 1 + h, deficit(a, b, cc, d, m, n, h, aa)
    t = v * (y - v) / dd
    g = (y - v) / (1 + t)
    kap, al = h * (b + cc * d / (h + d) ** 2) / dd, dd * w * (w * s - x) / h
    minus_da = m * n / (1 + n * aa) ** 2
    p = c + 1 / x - 1 + (al + 2 * c - dd - h - kap * w + kap / x) * t
    p += (2 * al + c - dd - 2 * minus_da) * t**2 + al * t**3
    lhs = (y**2 * s - v * y * x + c + sp.diff(g, v) + sp.diff(g, y) / x - v * g) * (1 + t) ** 2
    gy = sp.diff(g, y) * (1 + t) ** 2 - 1 - kap * t
    ok = sp.simplify(sp.together(lhs - p)) == 0 and sp.simplify(sp.together(gy)) == 0
    print("identities:", ok)
    return ok


def constants():
    h, z, q = sp.symbols("h"), sp.symbols("z"), sp.Rational

    def pos(expr):  # positive for h >= 20
        cs = sp.Poly(sp.expand(expr.subs(h, 20 + z)), z).all_coeffs()
        return all(c >= 0 for c in cs) and cs[-1] > 0

    lo, hi, w = q(39, 10) * h + q(62, 100), q(39, 10) * h + q(267, 100), 1 + h
    lam, dp = hi + 2 * h + 1, hi + q(3, 100)
    ok = [
        pos(q(156, 10) * h * w - dp**2),
        pos(q(312, 10) * h * w + 4 * lo * w - 4 - 2 * lam * dp),
        pos(q(156, 10) * h * w + 8 * lo * w - 12 - lam**2 - 2 * dp),
        pos(7 * lo * w - 3 * (12 + 2 * lam)),
        pos(4 * lo * w - 12 - 2 * lam),
        pos(lo * w - 6 * (lo + q(28, 100))),
        pos(lo * w / 4 - lam - 1),
        pos(q(23, 100) * lo * w - 3 * (lam + 1)),
        q(62, 100) + q(115, 100) / (1 + q(88, 10000) * 41) >= q(1464, 1000),
        q(57, 10) / q(1464, 1000) <= q(39, 10),
        3 / q(351, 350) - 1 >= q(199, 100) and 4 * q(39, 10) * q(199, 100) >= q(55, 10) ** 2,
        36 * 21 < q(56, 10) * (3**350 - 2),
    ]
    print("constants of the hand cases:", all(ok))
    return all(ok)


def exact_f(n, r, v, y):
    """F at x = r^n for y > v > 0, from the definition of G and its derivatives."""
    e, x = Fr(1, n), r**n
    h, aa = y / v - 1, v * v
    d = deficit(A0, B0, C0, D0, M0, N0, h, aa)
    dh, da = B0 + C0 * D0 / (h + D0) ** 2, -M0 * N0 / (1 + N0 * aa) ** 2
    t, dv, dy = v * (y - v) / d, -dh * y / aa + 2 * v * da, dh / v
    tv, ty = (y - 2 * v) / d - t * dv / d, v / d - t * dy / d
    g = (y - v) / (1 + t)
    gv, gy = (-1 - g * tv) / (1 + t), (1 - g * ty) / (1 + t)
    lagr = y * y * (r ** (n - 1) + e * x * x) / (1 + e) - v * y * x + ((r * x) ** 2 - r * x) / (1 + e)
    return lagr + gv + gy / x - v * g


def exact_points(count=4000):
    rng = random.Random(1)
    ok = True
    for i in range(count):
        n = rng.choice([19, 60, 200, 350])
        r = 1 - Fr(rng.randrange(1, 10**6), 10**6) * Fr(6, n) * Fr(1, 10 ** rng.randrange(3))
        v = Fr(rng.randrange(1, 30000), 1000)
        y = v * (1 + Fr(rng.randrange(1, 10**6), 10**6) * Fr(3, 10 ** rng.randrange(3)))
        ok &= exact_f(n, r, v, y) > 0
    fails = exact_f(400, Fr(9939, 10000), Fr(112, 10), Fr(1188, 100)) < 0
    print(f"exact points: F > 0 at {count} points for N <= 350: {ok};  F < 0 at one point for N = 400: {fails}")
    return ok and fails


if __name__ == "__main__":
    np.seterr(all="ignore")
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 350
    results = [identity(), constants(), exact_points(), box_step(size)]
    print("ALL CHECKS PASSED" if all(results) else "CHECK FAILED")
    sys.exit(not all(results))
