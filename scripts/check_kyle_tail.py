"""Computer steps of the Technical Appendix subsection "Every number of traders: the tails"
(sec:kyle_tail).  Python 3 standard library only.  Nothing here implies uniqueness of
equilibrium for N >= 351 without a hypothesis on the tails.

Part 1 is exact: integer Bernstein coefficients of integer polynomials in (a, D),
a = 1/v^2, D = v(y-v), h = aD.  If all coefficients on a box are positive, the polynomial
is positive on the box.  Boxes that fail are halved.
  W_J = D/(1 + s D/d),  d = 2 + 2h/5 + D(2+7D)/(56(1+16h+J h^2)),  s = (10-a)/(10+a),
  l = 31/50 + 2D/5,  q = dW/dD,  r = q(1-h) + W(1+a) - 2 W_A,  b = D(1+h) - 1,
  f(x) = x^2 + b x + q/x - r,   beta = D + a D^2/2.
  (T1) J=0, 0<=a<=1/25, 0<=D<=32: W<l if beta<=5; W>l or f(1/2)>0, f'(1/2)>0 if beta>5
  (T2) J=3, a=1/25, D>=0: W<l
  (V1),(V2, band),(V3): the statements of Lemma lem:kn_cert that are used, proved again
       through the discriminant of the cubic x f(x).
Part 2 uses intervals with integer end points (scaled by 2^-P), rounded outward.
  (L)  a path with values in [0,17] and negative limit functional
  (N0) the table of explicit N0; the paths are read from kyle_tail_paths.json
The nodes of the path in (L) come from a floating-point recipe.  Its accuracy is
irrelevant: the nodes are then treated as exact rationals and everything is checked.
Run time: under one minute.
"""
import json
import math
import sys
import time
from fractions import Fraction as Fr
from itertools import pairwise
from math import comb, lcm
from pathlib import Path


def report(ok, text):
    print(("PASS " if ok else "FAIL ") + text, flush=True)
    return bool(ok)


# ---------------------------------------------------------------- polynomials
def const(c):
    return {(0, 0): Fr(c)}


VA, VD = {(1, 0): Fr(1)}, {(0, 1): Fr(1)}


def add(*ps):
    out = {}
    for p in ps:
        for k, c in p.items():
            out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def mul(*ps):
    res = const(1)
    for p in ps:
        out = {}
        for (i, j), c in res.items():
            for (k, m), e in p.items():
                out[i + k, j + m] = out.get((i + k, j + m), 0) + c * e
        res = out
    return {k: c for k, c in res.items() if c}


def sc(c, p):
    return {k: Fr(c) * v for k, v in p.items()}


def neg(p):
    return sc(-1, p)


def diff(p, v):
    return {(k[0] - (v == 0), k[1] - (v == 1)): c * k[v]
            for k, c in p.items() if k[v]}


def value(p, x, y):
    return sum(c * x**i * y**j for (i, j), c in p.items())


def reverse(p):
    """D^n p(a, 1/D): D in [d, inf) becomes [0, 1/d]."""
    n = max(k[1] for k in p)
    return {(i, n - j): c for (i, j), c in p.items()}


def build(J, c):
    """W = U/P2 (P2 > 0 for 0 <= a <= 10, D >= 0: it is a sum of products of
    nonnegative factors, and m > 0); q, r+c, f(1/2), f'(1/2) times P2^2 (f with the
    parameter c of eq. kn_red); minus the discriminant of x f(x) times P2^8."""
    c = Fr(c)
    h = mul(VA, VD)
    n = add(const(1), sc(16, h), sc(J, mul(h, h)))
    m = add(sc(560, n), sc(112, mul(h, n)), sc(10, VD), sc(35, mul(VD, VD)))
    p1 = mul(m, add(const(10), VA))
    p2 = add(p1, sc(280, mul(n, VD, add(const(10), neg(VA)))))
    u = mul(VD, p1)
    q = add(mul(diff(u, 1), p2), neg(mul(u, diff(p2, 1))))
    w_a = neg(mul(VA, VA, add(mul(diff(u, 0), p2), neg(mul(u, diff(p2, 0))))))
    r = add(mul(q, add(const(1), neg(h))), mul(u, p2, add(const(1), VA)),
            sc(-2, w_a))
    s = mul(p2, p2)
    lin = add(VD, mul(VD, h))
    b = add(lin, const(2 * c - 1))
    c3, c2, c1, c0 = sc(1 - c, s), mul(b, s), neg(add(r, sc(c, s))), q
    disc = add(sc(18, mul(c3, c2, c1, c0)), sc(-4, mul(c2, c2, c2, c0)),
               mul(c2, c2, c1, c1), sc(-4, mul(c3, c1, c1, c1)),
               sc(-27, mul(c3, c3, c0, c0)))
    half = add(mul(add(sc(Fr(1, 2), lin), const(Fr(-1, 4))), s), sc(2, q), neg(r))
    slope = add(mul(lin, s), sc(-4, q))
    ndisc = neg(disc)
    if any(k[1] < 2 for k in ndisc):
        raise ArithmeticError("discriminant not divisible by D^2")
    ndisc = {(i, j - 2): v for (i, j), v in ndisc.items()}
    return {"p2": p2, "u": u, "q": q, "f": half, "slope": slope, "ndisc": ndisc}


def matmul(x, y):
    yt = list(zip(*y))
    return [[sum(s * t for s, t in zip(row, col) if s and t) for col in yt]
            for row in x]


def transpose(x):
    return [list(t) for t in zip(*x)]


def to_bern(lo, hi, n):
    """Matrix: power coefficients on [lo,hi] -> Bernstein, times a positive integer."""
    k = lcm(lo.denominator, hi.denominator)
    u, w = int(lo * k), int((hi - lo) * k)
    shift = [[comb(j, i) * u**(j - i) * w**i * k**(n - j) if i <= j else 0
              for j in range(n + 1)] for i in range(n + 1)]
    g = lcm(*(comb(n, i) for i in range(n + 1)))
    bern = [[comb(i, j) * g // comb(n, j) if j <= i else 0 for j in range(n + 1)]
            for i in range(n + 1)]
    return matmul(bern, shift)


def bernstein(p, box):
    a0, a1, d0, d1 = map(Fr, box)
    m, n = max(k[0] for k in p), max(k[1] for k in p)
    den = lcm(*(c.denominator for c in p.values()))
    co = [[int(p.get((i, j), 0) * den) for j in range(n + 1)] for i in range(m + 1)]
    return matmul(matmul(to_bern(a0, a1, m), co), transpose(to_bern(d0, d1, n)))


def halves(n):
    left = [[comb(i, j) * 2**(n - i) if j <= i else 0 for j in range(n + 1)]
            for i in range(n + 1)]
    return left, [row[::-1] for row in left[::-1]]


def subdivide(polys, box, test, depth=24):
    """Number of accepted boxes, or 0 if some box is not accepted."""
    todo, count = [([bernstein(p, box) for p in polys], 0)], 0
    while todo:
        co, d = todo.pop()
        if test([min(min(row) for row in b) for b in co]):
            count += 1
            continue
        if d >= depth:
            return 0
        for side in (0, 1):
            if d % 2 == 0 and box[0] != box[1]:
                new = [matmul(halves(len(b) - 1)[side], b) for b in co]
            else:
                new = [matmul(b, transpose(halves(len(b[0]) - 1)[side])) for b in co]
            todo.append((new, d + 1))
    return count


def exact_part():
    ok = True
    top = Fr(1, 25)
    ell = add(const(Fr(31, 50)), sc(Fr(2, 5), VD))
    old = add(const(Fr(13, 5)), sc(3, mul(VA, VD)))
    z0, z3 = build(0, 0), build(3, Fr(1, 20))
    # the polynomials agree with the definition of W (exact, sample points)
    good = True
    for J, z in ((0, z0), (3, z3)):
        for a in (Fr(1, 97), Fr(1, 25), Fr(3, 2)):
            for d in (Fr(1, 7), Fr(5), Fr(61, 3)):
                h = a * d
                dd = 2 + 2 * h / 5 + d * (2 + 7 * d) / (56 * (1 + 16 * h + J * h * h))
                w = d / (1 + (10 - a) / (10 + a) * d / dd)
                good &= value(z["u"], a, d) == w * value(z["p2"], a, d)
    ok &= report(good, "polynomials agree with the definition of W")
    def gap(line, z):
        return add(mul(line, z["p2"]), neg(z["u"]))

    beta = add(VD, sc(Fr(1, 2), mul(VA, VD, VD)), const(-5))
    g = gap(ell, z0)

    def t1(m):
        inside = m[0] > 0 and m[3] >= 0
        outside = m[2] > 0 and (m[1] > 0 or (m[4] > 0 and m[5] > 0))
        return inside or outside or (m[0] > 0 and m[4] > 0 and m[5] > 0)

    polys = [g, neg(g), beta, neg(beta), z0["f"], z0["slope"]]
    k = subdivide(polys, (0, top, 0, 32), t1)
    ok &= report(k, f"(T1) D<=32: {k} boxes")
    k = subdivide([reverse(p) for p in (neg(g), z0["f"], z0["slope"])],
                  (0, top, 0, Fr(1, 32)),
                  lambda m: m[0] > 0 or (m[1] > 0 and m[2] > 0))
    ok &= report(k, f"(T1) D>=32, repeats the hand case: {k} boxes")
    for name, line in (("(T2) W_3<l at A=25", ell), ("(V3) W_3<13/5+3h at A=25", old)):
        p = gap(line, z3)
        k1 = subdivide([p], (top, top, 0, 8), lambda m: m[0] > 0)
        k2 = subdivide([reverse(p)], (top, top, 0, Fr(1, 8)), lambda m: m[0] > 0)
        ok &= report(k1 and k2, f"{name}, every D>=0: {k1}+{k2} boxes")
    # (V2) in the band: every Bernstein coefficient positive except at a=D=0
    co = bernstein(z0["ndisc"], (0, top, 0, 5))
    bad = [(i, j) for i, row in enumerate(co) for j, c in enumerate(row) if c <= 0]
    kq = subdivide([z0["q"]], (0, top, 0, 5), lambda m: m[0] > 0)
    ok &= report(bad == [(0, 0)] and co[0][0] == 0 and kq,
                 "(V2) min f>0 for A>=25, 0<D<=5 (contains the band)")
    k = 0
    for a0, a1 in ((top, Fr(1, 5)), (Fr(1, 5), 1), (1, 3), (3, 10)):
        two = [z3["ndisc"], z3["q"]]
        ks = [subdivide(two, (a0, a1, 0, 2), min_pos),
              subdivide(two, (a0, a1, 2, 20), min_pos),
              subdivide([reverse(p) for p in two], (a0, a1, 0, Fr(1, 20)), min_pos)]
        k = k + sum(ks) if all(ks) and k >= 0 else -1
    ok &= report(k > 0, f"(V1) q>0 and min f>0, c=1/20, 1/10<=A<=25, D>0: {k} boxes")
    # control: a false statement must be rejected
    low = gap(add(const(Fr(55, 100)), sc(Fr(2, 5), VD)), z0)
    k = subdivide([low, beta], (0, top, 0, 5), lambda m: m[0] > 0 or m[1] >= 0, 14)
    ok &= report(k == 0, "control: with 0.55 for 0.62 the statement is rejected")
    return ok


def min_pos(m):
    return min(m) > 0


# ------------------------------------------------------------------ intervals
class Iv:
    """[lo, hi] * 2^-P with integers lo, hi; outward rounding."""

    __slots__ = ("hi", "lo")
    P = 400

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @classmethod
    def of(cls, x):
        if isinstance(x, Iv):
            return x
        x = Fr(x)
        n = x.numerator << cls.P
        return cls(n // x.denominator, -(-n // x.denominator))

    def __add__(self, o):
        o = Iv.of(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-Iv.of(o))

    def __rsub__(self, o):
        return Iv.of(o) + (-self)

    def __mul__(self, o):
        o = Iv.of(o)
        t = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(min(t) >> Iv.P, -((-max(t)) >> Iv.P))

    __rmul__ = __mul__

    def inv(self):
        if self.lo <= 0:
            raise ArithmeticError("division by an interval not known to be > 0")
        one = 1 << (2 * Iv.P)
        return Iv(one // self.hi, -(-one // self.lo))

    def text(self):
        ends = (float(Fr(t, 1 << Iv.P)) for t in (self.lo, self.hi))
        return "[{:.6g}, {:.6g}]".format(*ends)


def exp_point(n, upper):
    """Bound of exp(-n 2^-P), n >= 0: alternating series and squaring."""
    k = max(0, n.bit_length() - Iv.P + 8)
    z = Iv(n >> k, -((-n) >> k))
    t = s = Iv.of(1)
    j = 0
    while t.hi > 1:
        j += 1
        t = t * z * Fr(1, j)
        s = s + t if j % 2 == 0 else s - t
    s = s + Iv(-t.hi - 1, t.hi + 1)
    s = Iv(max(s.lo, 0), s.hi)
    for _ in range(k):
        s = s * s
    return s.hi if upper else s.lo


def exp_neg(x):
    """exp(-x) for an interval x >= 0."""
    if x.lo < 0:
        raise ArithmeticError("exp_neg needs x >= 0")
    return Iv(exp_point(x.hi, False), exp_point(x.lo, True))


def atanh(z):
    """0 <= z <= 1/3 (up to rounding)."""
    t = s = z
    j, sq = 1, z * z
    while t.hi > 1:
        t = t * sq
        j += 2
        s = s + t * Fr(1, j)
    return s + Iv(0, 2 * t.hi + 2)


def log_ge1(r):
    """ln r for a rational r >= 1: r = 2^k m, 1 <= m < 2."""
    k = 0
    while r >= 2:
        r, k = r / 2, k + 1
    return 2 * atanh(Iv.of((r - 1) / (r + 1))) + k * (2 * atanh(Iv.of(Fr(1, 3))))


# -------------------------------------------------------------- limit functional
def limit_nodes(top=17.0, dt=0.0065, cmax=1000.0):
    """Nodes (t, D); search recipe in floating point (see the module docstring)."""
    def rhs(lg, c):
        x = c * math.exp(lg)
        den = 2 * (2 + math.exp(lg)) * c - 6 * c * x
        return (-1 + 4 * c + 2 * x - 6 * c * x - x * x + 2 * c * x * x) / den - c

    ds, ts, xi = [top], [], 0.0
    while xi < 0.02:
        step = dt / 2 * top / (2 + top)
        xi += step
        ds.append(top - (2 + top) / top * xi * xi)
        ts.append(dt)
    lg = math.log(ds[-1])
    c = xi / ds[-1]
    while c < cmax:
        h = -min(dt * c / max(1 - c * math.exp(lg), 0.2), 0.02)
        k1 = rhs(lg, c)
        k2 = rhs(lg + h / 2, c + h / 2 * k1)
        k3 = rhs(lg + h / 2, c + h / 2 * k2)
        k4 = rhs(lg + h, c + h * k3)
        x = (c + h / 4 * (k1 + k2)) * math.exp(lg + h / 2)
        c += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        lg += h
        ds.append(math.exp(lg))
        ts.append((ds[-2] - ds[-1]) * (1 - x) / x)
    ds.reverse()
    ts.reverse()
    t = Fr(1 / c)
    out = [(Fr(0), Fr(0)), (t, Fr(ds[0]))]
    for dtime, d in zip(ts, ds[1:]):
        t += Fr(dtime)
        out.append((t, Fr(d)))
    return out


def limit_part():
    Iv.P = 400
    nodes = limit_nodes()
    good = nodes[0] == (0, 0) and nodes[-1][1] <= 17
    good &= all(q[0] > p[0] and q[1] >= p[1] for p, q in pairwise(nodes))
    total, e0 = Iv.of(0), Iv.of(1)
    for (t0, d0), (t1, d1) in pairwise(nodes):
        r = (d1 - d0) / (t1 - t0)
        e1 = exp_neg(Iv.of(t1))
        z = Iv.of(r / (1 + r))
        total = total + z * (z * (e0 - e1) - (e0 * d0 - e1 * d1))
        e0 = e1
    return report(good and total.hi < 0,
                  f"(L) limit functional in {total.text()}, {len(nodes) - 1} cells, "
                  f"end time {float(nodes[-1][0]):.2f}, "
                  f"largest D {float(nodes[-1][1])}")


# ------------------------------------------------------------------ explicit N0
CAPS = {  # name in the file: (kind, parameter, N0)
    "sqrt_v2p100": ("sqrt", "100.1", 200000), "sqrt_v2p1000": ("sqrt", "1001", 3000),
    "vp1": ("plus", "1", 200000), "vp10": ("plus", "10", 6000),
    "1.2v": ("times", "1.2", 20000), "2v": ("times", "2", 4000),
    "3v": ("times", "3", 2500), "5v": ("times", "5", 2000),
    "10v": ("times", "10", 2000), "100v": ("times", "100", 1700)}


def gauss(a, d):
    """int_0^d exp(-a t - t^2/2) dt, a d < 1, d < 1/2.  Taylor series; the absolute
    values of the coefficients are at most g_n, (n+1) g_{n+1} = a g_n + g_{n-1}, and
    for n > 8 the terms fall by a factor of at least 7."""
    if not (0 < d < Fr(1, 2) and a * d < 1):
        raise ArithmeticError("cell too wide")
    c0, c1, g0, g1 = Iv.of(1), Iv.of(-a), Iv.of(1), Iv.of(a)
    pw = s = prev = Iv.of(d)
    n = 0
    while True:
        n += 1
        pw = pw * d
        s = s + c1 * pw * Fr(1, n + 1)
        term = g1 * pw
        if n > 8 and term.hi <= 4 and prev.hi <= 4:
            return s + Iv(-16, 16)
        prev = term
        c0, c1 = c1, (-(c1 * a) - c0) * Fr(1, n + 1)
        g0, g1 = g1, (g1 * a + g0) * Fr(1, n + 1)


def path_value(nodes, n, kind, par):
    """Encloses exp(v0^2/2) [int_{v0}^{vn} phi0 L dv + phi0(vn) y(vn)] and checks
    y <= Gamma and y x^(-1/N) <= Gamma on every cell (y linear, x constant)."""
    e = Fr(1, n)
    k = 1 + e
    v0 = nodes[0][0]
    good = v0 >= 11 and nodes[0][1] == 0
    total, p = Iv.of(0), Iv.of(1)
    for (a, s0), (b, s1) in pairwise(nodes):
        d = b - a
        slope = 1 + (s1 - s0) / d
        good &= d > 0 and slope > 0 and s1 >= 0
        ln = log_ge1(slope if slope >= 1 else 1 / slope)

        def xpow(c, ln=ln, big=slope >= 1):
            w = exp_neg(ln * c)
            return w if big else w.inv()

        x = Iv.of(1 / slope)
        sx = (xpow(1 - e) + e * xpow(2)) * (1 / k)
        cx = (xpow(2 * k) - xpow(k)) * (1 / k)
        g = a + s0 - slope * a                      # y = g + slope v
        l0 = g * g * sx + cx
        l1 = 2 * g * slope * sx - g * x
        l2 = slope * slope * sx - 1
        q = exp_neg(Iv.of((b * b - v0 * v0) / 2))
        m0 = p * gauss(a, d)
        total = total + l0 * m0 + l1 * (p - q) + l2 * (p * a - q * b + m0)
        kap = xpow(e).inv()
        kap = Iv(max(kap.lo, 1 << Iv.P), max(kap.hi, 1 << Iv.P))    # max(1, x^-e)
        hump = 0 if slope >= 1 else d * d / 4
        for v, y in ((a, a + s0), (b, b + s1)):
            if kind == "times":
                room = par * v - kap * y
            elif kind == "plus":
                room = v + par - kap * y
            else:
                room = v * v + par - hump - (kap * y) * (kap * y)
            good &= room.lo >= 0
        p = q
    return total + p * (nodes[-1][0] + nodes[-1][1]), good


def table_part():
    Iv.P = 220
    data = json.loads((Path(__file__).resolve().parent
                       / "kyle_tail_paths.json").read_text())
    ok = True
    for name, (kind, par, n) in CAPS.items():
        nodes = [(Fr(v), Fr(s)) for v, s in data[name]["nodes"]]
        total, good = path_value(nodes, n, kind, Fr(par))
        ok &= report(good and total.hi < 0,
                     f"(N0) {name}: N={n}, {len(nodes) - 1} cells, value in "
                     f"{total.text()}, both cap conditions hold: {good}")
    return ok


def main():
    t0 = time.time()
    ok = exact_part()
    ok &= limit_part()
    ok &= table_part()
    print("ALL CHECKS PASSED" if ok else "CHECK FAILED", f"{time.time() - t0:.0f} s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
