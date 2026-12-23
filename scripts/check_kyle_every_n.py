"""Interval verification for the Kyle game with any number N of informed traders.

Checks statements (V1)-(V3) in the proof of the certificate lemma of the
Technical Appendix, subsection "Every number of traders".  They do not involve
N.  They do NOT imply uniqueness of equilibrium for N >= 351.

Everything is done with intervals whose end points are doubles.  After each
IEEE operation the end points are moved outwards by one unit in the last place,
so rounding cannot produce a false bound.  Only + - * / are used.

Notation: A = v^2, al = 1/A, D = v(y-v), h = D/A, w = 1/h.
  E = D(2+7D)/(56(1+16h+J h^2)), d = 2 + 2h/5 + E, s = (A-1/10)/(A+1/10),
  T = s D/d, u = 1/(1+T), W = D u,
  F(x) = (1-c)x^2 - (1-2c-D-D^2/A)x + q/x - r - c,   q = W_D,
  r = q(1-h) + W(1+1/A) - 2 W_A.
Checks:
  V1  1/10<=A<=25, J=3, c=1/20 : min_x F > 0 for every D>0; q>0 for D>=0.0156
  V2  A>=25, J=0, c=0, D<=32   : min_x F > 0 and W<13/5 if D+D^2/(2A) <= 5;
                                 otherwise min_x F > -27/10 or W > 13/5+3h
  V3  A=25, J=3                : W < 13/5+3h for every h>0
The tangent bounds in lower() need q >= 0.  In V1 (D >= 0.0156) q > 0 is part
of the test; for small D, and for J = 0, q > 0 is proved by hand in the text.
Run time: about one second.
"""
import sys
import time

import numpy as np

INF = np.inf


class Iv:
    """Vector of intervals."""

    __slots__ = ("hi", "lo")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=float)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=float)

    def __add__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        o = iv(o)
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        o = iv(o)
        return Iv(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        return iv(o) - self

    def __mul__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        o = iv(o)
        a, b = self.lo * o.lo, self.lo * o.hi
        c, e = self.hi * o.lo, self.hi * o.hi
        lo = np.minimum(np.minimum(a, b), np.minimum(c, e))
        hi = np.maximum(np.maximum(a, b), np.maximum(c, e))
        return Iv(dn(lo), up(hi))

    __rmul__ = __mul__

    def inv(self):
        if not np.all(self.lo > 0):
            raise ArithmeticError("division by an interval not known to be > 0")
        return Iv(dn(1.0 / self.hi), up(1.0 / self.lo))

    def __truediv__(self, o):
        if isinstance(o, Jet):
            return NotImplemented
        return self * iv(o).inv()

    def sq(self):
        m = np.maximum(np.abs(self.lo), np.abs(self.hi))
        z = np.where((self.lo <= 0) & (self.hi >= 0), 0.0,
                     np.minimum(np.abs(self.lo), np.abs(self.hi)))
        return Iv(np.maximum(dn(z * z), 0.0), up(m * m))


def dn(a):
    return np.nextafter(a, -INF)


def up(a):
    return np.nextafter(a, INF)


def iv(o):
    return o if isinstance(o, Iv) else Iv(float(o))


def frac(p, q):
    """Enclosure of the rational p/q."""
    return Iv(float(p)) / Iv(float(q))


class Jet:
    """Truncated power series with interval coefficients.

    n=None: value and two first partial derivatives (c = [f, f_1, f_2]).
    n=m   : Taylor coefficients c_0..c_m in one variable.
    """

    __slots__ = ("c", "n")

    def __init__(self, c, n=None):
        self.c, self.n = c, n

    def lift(self, o):
        if isinstance(o, Jet):
            return o
        return Jet([iv(o)] + [Iv(0.0)] * (len(self.c) - 1), self.n)

    def __add__(self, o):
        o = self.lift(o)
        return Jet([a + b for a, b in zip(self.c, o.c)], self.n)

    __radd__ = __add__

    def __neg__(self):
        return Jet([-a for a in self.c], self.n)

    def __sub__(self, o):
        return self + (-self.lift(o))

    def __rsub__(self, o):
        return self.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, Jet):
            o = iv(o)
            return Jet([a * o for a in self.c], self.n)
        a, b = self.c, o.c
        if self.n is None:
            return Jet([a[0] * b[0]] + [a[i] * b[0] + a[0] * b[i]
                                        for i in (1, 2)])
        out = []
        for i in range(self.n + 1):
            t = a[0] * b[i]
            for j in range(1, i + 1):
                t = t + a[j] * b[i - j]
            out.append(t)
        return Jet(out, self.n)

    __rmul__ = __mul__

    def inv(self):
        a = self.c
        g = a[0].inv()
        if self.n is None:
            m = -(g * g)
            return Jet([g, a[1] * m, a[2] * m])
        out = [g]
        for i in range(1, self.n + 1):
            t = a[1] * out[i - 1]
            for j in range(2, i + 1):
                t = t + a[j] * out[i - j]
            out.append(-(t * g))
        return Jet(out, self.n)

    def __truediv__(self, o):
        if not isinstance(o, Jet):
            return self * iv(o).inv()
        return self * o.inv()

    def __rtruediv__(self, o):
        return self.inv() * o


TENTH, C25, P56 = frac(1, 10), frac(2, 5), 56.0


def pieces(al, D, J):
    """W, q, r at (al, D); al and D are Jets (or al an Iv and D a Jet)."""
    h = D * al
    N = 1.0 + h * 16.0 + h * h * J
    E = D * (2.0 + D * 7.0) / (N * P56)
    hN = (h * 16.0 + h * h * (2.0 * J)) / N
    d = 2.0 + h * C25 + E
    den = 1.0 + al * TENTH
    s = (1.0 - al * TENTH) / den
    sp = (al * al * frac(1, 5)) / (den * den)
    Ta = D / d
    T = Ta * s
    u = (1.0 + T).inv()
    kap = (h * C25 + E * ((2.0 + D * 14.0) / (2.0 + D * 7.0) - hN)) / d
    q = (1.0 + kap * T) * u * u
    dA = (E * hN - h * C25) * al
    WA = -(D * u * u * (Ta * sp - (Ta / d) * dA * s))
    W = D * u
    r = q * (1.0 - h) + W * (1.0 + al) - WA * 2.0
    return h, W, q, r


def pieces_far(A, w, J):
    """The same quantities for h = 1/w, with W, r multiplied by w."""
    M = w * w + w * 16.0 + J
    e = w * A * (2.0 * w + 7.0 * A) / (M * P56)            # w E
    hN = (w * 16.0 + 2.0 * J) / M
    dl = 2.0 * w + C25 + e                                 # w d
    den = A + TENTH
    s = (A - TENTH) / den
    sp = (den * den).inv() * frac(1, 5)
    Ta = A / dl
    T = Ta * s
    u = (1.0 + T).inv()
    kap = (C25 + e * ((2.0 * w + 14.0 * A) / (2.0 * w + 7.0 * A) - hN)) / dl
    q = (1.0 + kap * T) * u * u
    WA = -(A * u * u * (Ta * sp - (Ta / dl) * s * ((e * hN - C25) / A)))
    r = q * (w - 1.0) + u * (1.0 + A) - WA * 2.0
    return A * u, q, r


def argmin(a, b, q):
    """Approximate minimiser of a x^2 - b x + q/x (no accuracy needed)."""
    lo, hi = np.full(b.shape, 1e-9), np.full(b.shape, 1e3)
    for _ in range(45):
        x = np.sqrt(lo * hi)
        f = 2 * a * x - b - q / (x * x)
        hi, lo = np.where(f > 0, x, hi), np.where(f > 0, lo, x)
    return x


def lower(F0, F, slope, q, x0, a_lo, r1, r2):
    """Lower bound of min_x over the box: mean value form + slope penalty."""
    val = F0.lo - up(up(np.maximum(np.abs(F.c[1].lo), np.abs(F.c[1].hi)) * r1)
                     + up(np.maximum(np.abs(F.c[2].lo), np.abs(F.c[2].hi)) * r2))
    s = np.maximum(np.abs(slope.lo), np.abs(slope.hi))
    s2 = Iv(s).sq()
    p1 = np.full(s.shape, INF)
    ok = a_lo > 0
    if np.any(ok):
        p1[ok] = (Iv(s2.lo[ok], s2.hi[ok]) / Iv(dn(4.0 * a_lo[ok]))).hi
    qlo = Iv(np.maximum(q.lo, 1e-300))
    X = Iv(x0)
    p2 = (s2 * X * X * X / (qlo * 2.0)).hi
    bad = (q.lo <= 0) | (s > (qlo / (X * X * 2.0)).lo)
    p2 = np.where(bad, INF, p2)
    return dn(dn(val) - np.minimum(p1, p2))


def box(lo, hi):
    mid = 0.5 * (lo + hi)
    rad = up(np.maximum(up(hi - mid), up(mid - lo)))
    return mid, rad


def near_eval(al0, al1, D0, D1, J, c):
    """Lower bound of min_x F on boxes al x D; also W and q enclosures."""
    m1, r1 = box(al0, al1)
    m2, r2 = box(D0, D1)
    one, zero = Iv(1.0), Iv(0.0)
    P = (Jet([Iv(m1), zero, zero]), Jet([Iv(m2), zero, zero]))
    B = (Jet([Iv(al0, al1), one, zero]), Jet([Iv(D0, D1), zero, one]))
    hm, _, qm, rm = pieces(*P, J)
    a = 1.0 - iv(c)
    bm = m2 * (1 + m1 * m2)
    x0 = argmin(float(a.lo), 1 - 2 * float(iv(c).lo) - bm, np.maximum(
        qm.c[0].lo, 1e-12))
    X = Iv(x0)
    iX = X.inv()

    def F(D, h, q, r):
        lin = D * (1.0 + h) - (1.0 - iv(c) * 2.0)
        return lin * X + q * iX - r + (a * X * X - iv(c)), lin

    F0, _ = F(P[1], hm, qm, rm)
    h, W, q, r = pieces(*B, J)
    F1, lin = F(B[1], h, q, r)
    slope = lin.c[0] + a * X * 2.0 - q.c[0] * iX * iX
    low = lower(F0.c[0], F1, slope, q.c[0], x0, np.broadcast_to(a.lo, x0.shape),
                r1, r2)
    return low, h.c[0], W.c[0], q.c[0]


def far_eval(A0, A1, w0, w1, J, c):
    m1, r1 = box(A0, A1)
    m2, r2 = box(w0, w1)
    one, zero = Iv(1.0), Iv(0.0)
    P = (Jet([Iv(m1), zero, zero]), Jet([Iv(m2), zero, zero]))
    B = (Jet([Iv(A0, A1), one, zero]), Jet([Iv(w0, w1), zero, one]))
    a = 1.0 - iv(c)
    _, qm, rm = pieces_far(*P, J)
    x0 = argmin(m2**3, m2**2 - m1 * (1 + m2), np.maximum(qm.c[0].lo, 1e-12))
    X = Iv(x0)
    iX = X.inv()

    def F(A, w, q, r):
        w2 = w * w
        lin = A * (1.0 + w) - w2 * (1.0 - iv(c) * 2.0)
        cu = w2 * w * a
        return cu * (X * X) + lin * X + q * iX - r - w * iv(c), lin, cu

    F0, _, _ = F(*P, qm, rm)
    W, q, r = pieces_far(*B, J)
    F1, lin, cu = F(*B, q, r)
    slope = lin.c[0] + cu.c[0] * X * 2.0 - q.c[0] * iX * iX
    low = lower(F0.c[0], F1, slope, q.c[0], x0, cu.c[0].lo.copy(), r1, r2)
    return low, W.c[0], q.c[0]


def series(al, D0, J, c):
    """Taylor coefficients in D (orders 0..5) of F(x0) and dF/dx(x0),

    x0 = 1 - rho D, rho = (1+s)/(2(2-c)), at every point of [0,D0].
    """
    n = al.lo.shape
    zero = np.zeros(n)
    D = Jet([Iv(zero, np.full(n, D0)), Iv(np.ones(n))]
            + [Iv(zero) for _ in range(4)], 5)
    s = (1.0 - al * TENTH) / (1.0 + al * TENTH)
    ic = iv(c)
    X = 1.0 - D * ((1.0 + s) / ((2.0 - ic) * 2.0))
    h, _, q, r = pieces(al, D, J)
    lin = D * (1.0 + h) - (1.0 - ic * 2.0)
    a = 1.0 - ic
    iX = X.inv()
    return X * X * a + lin * X + q * iX - r - ic, X * a * 2.0 + lin - q * iX * iX


def small_D(al, D0, J, c, strict_phi2):
    """min_x F > 0 for 0 < D <= D0, for the strips al (Iv vector).

    By hand the coefficients of orders 0 and 1 of F(x0) and of dF/dx(x0)
    vanish at D = 0, and that of order 2 of F(x0) is phi2.
    """
    ic = iv(c)
    F0, _s0 = series(al, 0.0, J, c)
    F, sl = series(al, D0, J, c)
    m = np.maximum(np.abs(sl.c[2].lo), np.abs(sl.c[2].hi))
    pen = up(up(m * m) / dn(4.0 * (1.0 - ic).lo))
    br = dn(dn(F0.c[4].lo - pen) + dn(D0 * np.minimum(F.c[5].lo, 0.0)))
    rest = dn(F0.c[3].lo + dn(D0 * np.minimum(br, 0.0)))
    if strict_phi2:
        s = (1.0 - al * TENTH) / (1.0 + al * TENTH)
        sp = al * al * frac(1, 5) / ((1.0 + al * TENTH) * (1.0 + al * TENTH))
        half = s * 0.5
        phi2 = (half + al * (1.0 - half) - sp
                - (1.0 + s).sq() / ((2.0 - ic) * 4.0))
        return dn(phi2.lo + dn(D0 * np.minimum(rest, 0.0))) > 0
    return rest > 0


def split(b, which):
    """Halve the boxes b = (a0,a1,b0,b1) in the flagged direction."""
    a0, a1, b0, b1 = b
    am, bm = 0.5 * (a0 + a1), 0.5 * (b0 + b1)
    one = (a0, np.where(which, am, a1), b0, np.where(which, b1, bm))
    two = (np.where(which, am, a0), a1, np.where(which, b0, bm), b1)
    return tuple(np.concatenate(t) for t in zip(one, two))


def run(name, boxes, test, scale, chunk=40000, maxit=60):
    """Adaptive subdivision until `test` accepts every box."""
    t0, total = time.time(), 0
    for _ in range(maxit):
        nb = boxes[0].size
        if nb == 0:
            print(f"{name}: all {total} boxes accepted, {time.time()-t0:.1f} s")
            return True
        if nb > 3e7:
            break
        left = []
        for i in range(0, nb, chunk):
            b = tuple(t[i:i + chunk] for t in boxes)
            ok = test(*b)
            total += int(ok.sum())
            left.append(tuple(t[~ok] for t in b))
        boxes = tuple(np.concatenate(t) for t in zip(*left))
        if boxes[0].size:
            boxes = split(boxes, scale(*boxes))
    j = 0
    print(f"{name}: FAILED near", [float(t[j]) for t in boxes])
    return False


def grid(e1, e2):
    a0, b0 = np.meshgrid(e1[:-1], e2[:-1], indexing="ij")
    a1, b1 = np.meshgrid(e1[1:], e2[1:], indexing="ij")
    return tuple(t.ravel() for t in (a0, a1, b0, b1))


def main():
    ok = True
    c = frac(1, 20)
    dmin1, dmin2 = 1 / 64, 1 / 32
    # V1, small D.  1/A runs over [1/25, 10]
    e = np.geomspace(0.0399, 10.01, 6001)
    good = small_D(Iv(e[:-1], e[1:]), dmin1, 3.0, c, True)
    print("V1 small D:", bool(good.all()), good.size, "strips")
    ok &= bool(good.all())
    # V1, D >= dmin1 and h <= 4
    b = grid(np.geomspace(0.0399, 10.01, 60), np.geomspace(0.0156, 102, 80))
    keep = dn(b[0] * b[2]) <= 4.01
    b = tuple(t[keep] for t in b)

    def t1(a0, a1, d0, d1):
        low, h, _, q = near_eval(a0, a1, d0, d1, 3.0, c)
        return ((low > 0) & (q.lo > 0)) | (h.lo > 4.0)

    ok &= run("V1 h<=4", b, t1, lambda a0, a1, d0, d1: a1 / a0 > d1 / d0)

    def t1f(a0, a1, w0, w1):
        low, _, q = far_eval(a0, a1, w0, w1, 3.0, c)
        return (low > 0) & (q.lo > 0)

    b = grid(np.geomspace(0.0999, 25.01, 60), np.linspace(0, 0.2501, 30))
    ok &= run("V1 h>=4", b, t1f,
              lambda a0, a1, w0, w1: (a1 - a0) / a1 > (w1 - w0) * 2)
    # V2.  1/A runs over [0, 1/25]
    e = np.linspace(0, 0.0401, 2001)
    good = small_D(Iv(e[:-1], e[1:]), dmin2, 0.0, 0.0, False)
    print("V2 small D:", bool(good.all()), good.size, "strips")
    ok &= bool(good.all())
    b = grid(np.linspace(0, 0.0401, 21), np.geomspace(0.0312, 32.01, 80))
    m135, m27 = frac(13, 5), frac(27, 10)

    def t2(a0, a1, d0, d1):
        low, h, W, _ = near_eval(a0, a1, d0, d1, 0.0, 0.0)
        dd, aa = Iv(d0, d1), Iv(a0, a1)
        lev = dd + aa * dd * dd * 0.5
        inside = (low > 0) & (W.hi < m135.lo)
        out = (lev.lo > 5.0) & ((low > -m27.lo) | (
            W.lo > (m135 + h * 3.0).hi))
        return inside | out

    ok &= run("V2", b, t2,
              lambda a0, a1, d0, d1: (a1 - a0) * 25 > np.log(d1 / d0))
    # V3.  A = 25: h in (0,4] through D in [0,100], then w in [0,1/4]
    al = frac(1, 25)

    def t3(a0, a1, d0, d1):
        _, _, W, _ = near_eval(a0, a1, d0, d1, 3.0, 0.0)
        return W.hi < (m135 + Iv(a0, a1) * Iv(d0, d1) * 3.0).lo

    b = grid(np.array([float(al.lo), float(al.hi)]),
             np.r_[0.0, np.geomspace(0.01, 100.01, 4000)])
    ok &= run("V3 h<=4", b, t3, lambda a0, a1, d0, d1: d0 < -1)

    def t3f(a0, a1, w0, w1):
        W = pieces_far(Iv(a0, a1), Iv(w0, w1), 3.0)[0]
        return W.hi < (m135 * Iv(w0, w1) + 3.0).lo
    b = grid(np.array([dn(25.0), up(25.0)]), np.linspace(0, 0.2501, 400))
    ok &= run("V3 h>=4", b, t3f, lambda a0, a1, w0, w1: w0 < -1)
    print("ALL CHECKS PASSED" if ok else "CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
