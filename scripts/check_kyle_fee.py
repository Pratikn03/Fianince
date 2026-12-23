"""Computer steps of Section kyle_fee (proportional fee, Kyle model with N informed traders) for N <= 350.

  A. hand cases of Lemma kf_coer (h >= 60, and x <= r0^N): exact rational arithmetic;
     the same cases for h >= 20 and c = 1/2000, which are used for 350 < N <= 1150;
  B. Lemma kf_coer(ii) on the compact box: F >= c_N (1-x)^2 for y > w > 0, x < 1, outward-rounded intervals;
  C. Lemma kf_atom: the constants K_N, 1 <= N <= 1150, in mpmath interval arithmetic;
  D. the numerical constants in Theorems kf_dist, kf_every and Corollaries kf_econ, kf_one: the same.

Every double-precision operation of part B is an IEEE operation (+, -, *, /, sqrt) followed by one step of
nextafter in the safe direction.  Usage: python3 check_kyle_fee.py      (about two minutes, one thread)
"""

import sys
import time
from fractions import Fraction as Fr

import numpy as np
from mpmath import iv

COERCIVE = [
    (4, Fr(1)),
    (18, Fr(2, 5)),
    (50, Fr(1, 5)),
    (100, Fr(1, 10)),
    (200, Fr(1, 25)),
    (350, Fr(1, 200)),
    (1150, Fr(1, 2000)),
]
RESULTS = []


def report(name, passed, detail=""):
    RESULTS.append(bool(passed))
    print(f"{'PASS' if passed else 'FAIL'}  {name}  {detail}".rstrip(), flush=True)


# ---------------------------------------------------------------- A. exact polynomial inequalities in h
def add(*polys):
    size = max(len(p) for p in polys)
    return [sum((p[i] for p in polys if i < len(p)), Fr(0)) for i in range(size)]


def mul(*polys):
    out = [Fr(1)]
    for p in polys:
        new = [Fr(0)] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                new[i + j] += a * b
        out = new
    return out


def scale(q, p):
    return [Fr(q) * a for a in p]


def positive_from(p, start):
    """p(h) > 0 for all h >= start: the coefficients of p(start + s) are >= 0 and the constant one is > 0."""
    c = list(p)
    for i in range(len(c)):
        for j in range(len(c) - 2, i - 1, -1):
            c[j] += c[j + 1] * start
    return c[0] > 0 and all(a >= 0 for a in c)


def large_h(start, c):
    """Cases (1), (2): h >= start.  D lies between lo and hi; lam = D + 2h + 1; om = 1 + h."""
    h, om = [Fr(0), Fr(1)], [Fr(1), Fr(1)]
    lo, hi = [Fr(62, 100), Fr(39, 10)], [Fr(267, 100), Fr(39, 10)]
    lam = add(hi, [Fr(1), Fr(2)])
    lam2, dp = add(lam, [2 * c]), add(hi, [Fr(3, 100) + c])
    how, dow = mul(h, om), mul(lo, om)
    t1 = add(scale(4, dow), [Fr(-12)], scale(-2 * (1 + c), lam2))
    checks = [
        t1,
        add(scale(3, t1), scale(-(4 + (1 + c) ** 2), mul(hi, om))),  # constant term + T t1 at T = 3/(D om)
        add(scale(Fr(78, 5), how), scale(8, dow), [Fr(-12)], scale(-1, mul(lam2, lam2)), scale(-2 * (1 + c), dp)),
        add(scale(Fr(156, 5), how), scale(4, dow), [Fr(-4)], scale(-2, mul(lam2, dp))),
        add(scale(Fr(78, 5), how), scale(-1, mul(dp, dp))),
        # case (2): (D+0.28+c)T <= 1/2, worst at the smallest D because om > 6; then x >= 1/4 and x < 1/4
        add(dow, scale(-6, add(lo, [Fr(28, 100) + c]))),
        add(scale(Fr(1, 4), dow), scale(-1, lam), [-1 - 2 * c]),
        add(scale(Fr(9, 16) * (5 - c), dow), scale(-3, add(lam, [1 + 2 * c]))),
    ]
    return start > 5 and all(positive_from(p, Fr(start)) for p in checks)


def small_x():
    """Case (3): 0 < h <= 60, x <= r0^N, r0 = 1/6 for N = 4 and 1/3 for N >= 18, any c <= 1."""
    psi = Fr(184, 100)
    return (
        6**4 > 1000
        and 3**18 > 1000
        and 6 / Fr(5, 4) - 1 >= psi
        and 3 / Fr(19, 18) - 1 >= psi
        and 4 * Fr(39, 10) * psi >= Fr(53, 10) ** 2
        and Fr(13, 10) - Fr(2002, 1000) + Fr(13, 10) >= Fr(59, 100)
        and Fr(62 + 115 + 90, 100) + Fr(203, 10000) <= 4 - Fr(13, 10)  # D + 2g <= 4 om - 1.3
        and Fr(62 + 115 + 90, 100) + 1 <= 6  # D + h + kappa om <= 6 om
        and 36 * 61 < 4 * Fr(59, 100) * (1000 - 3 - Fr(2, 1000))
    )


# ---------------------------------------------------------------- B. interval verification on the box
def dn(a):
    return np.nextafter(a, -np.inf)


def up(a):
    return np.nextafter(a, np.inf)


class Iv:
    """Arrays of intervals [lo, hi]."""

    __slots__ = ("hi", "lo")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, o):
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __sub__(self, o):
        return Iv(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __mul__(self, o):
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        low = np.minimum(np.minimum(p[0], p[1]), np.minimum(p[2], p[3]))
        high = np.maximum(np.maximum(p[0], p[1]), np.maximum(p[2], p[3]))
        return Iv(dn(low), up(high))

    def inv(self):
        """Reciprocal of an interval of positive numbers."""
        return Iv(dn(1.0 / self.hi), up(1.0 / self.lo))

    def clip(self, low, high=np.inf):
        return Iv(np.clip(self.lo, low, high), np.clip(self.hi, low, high))


def point(a):
    return Iv(a, a)


def const(q):
    q = Fr(q)
    a = float(q)
    return Iv(a if Fr(a) <= q else float(dn(a)), a if Fr(a) >= q else float(up(a)))


ONE, HALF = const(1), const(Fr(1, 2))
A0, B0, C0, M0, NU = const(Fr(62, 100)), const(Fr(39, 10)), const(Fr(9, 10)), const(Fr(115, 100)), const(Fr(88, 10000))
TWO_G = const(2 * Fr(115, 100) * Fr(88, 10000))


def power(a, n):
    out = None
    while n:
        if n & 1:
            out = a if out is None else (out * a).clip(0)
        n >>= 1
        if n:
            a = (a * a).clip(0)
    return out


def quad_pos(c0, c1, c2, t0, t1):
    """c0 + c1 T + c2 T^2 > 0 on [t0, t1], 0 <= t0, t1 possibly infinite; true for all larger coefficients too."""
    fin = np.isfinite(t1)
    tf = np.where(fin, t1, 0.0)

    def value(t):
        a, b = point(t), point(c1)
        return (point(c0) + a * (b + a * point(c2))).lo

    v0, v1 = value(t0) > 0, np.where(fin, value(tf) > 0, c2 >= 0)
    disc = (c0 > 0) & (c2 > 0) & (dn(4 * dn(c0 * c2)) > up(c1 * c1))
    slope0 = dn(c1 + dn(2 * dn(c2 * t0))) >= 0
    slope1 = fin & (up(c1 + up(2 * up(c2 * tf))) <= 0)
    concave = (c2 < 0) & fin & v0 & v1
    return disc | ((c2 >= 0) & ((v0 & slope0) | (v1 & slope1))) | concave


def accept(n, c, box):
    """Sufficient conditions for P~ > 0 on boxes in (r, h, theta), x = r^n, theta = 1/(1 + 0.0088 w^2)."""
    r0, r1, h0, h1, s0, s1 = box
    eps, ik, cc = const(Fr(1, n)), const(Fr(n, n + 1)), const(c)
    x1, xk1 = power(point(r1), n), power(point(r1), n + 1)
    x = Iv(power(point(r0), n).lo, np.minimum(x1.hi, 1.0))
    xk = Iv(power(point(r0), n + 1).lo, np.minimum(xk1.hi, 1.0))
    h, th, om = Iv(h0, h1), Iv(s0, s1), ONE + Iv(h0, h1)
    xi_hi = np.maximum(up(1.0 - x.lo), 0.0)
    xi_lo = np.maximum(dn(1.0 - x.hi), 0.0)
    pen = up(cc.hi * up(xi_hi * xi_hi))  # c (1-x)^2 <= pen
    # t^2 - t on [t0, t1]: decreasing up to 1/2
    low = np.where(xk.hi <= 0.5, xk.hi, np.where(xk.lo >= 0.5, xk.lo, 0.5))
    ct = dn(np.minimum((point(low) * (point(low) - ONE) * ik).lo, 0.0) - pen)
    # C - c(1-x)^2 + 1/x - 1 decreases in x on (0,1] for c <= 1; psi = s/x - 1 decreases in x
    q1 = ONE - x1
    c0 = (xk1 * (xk1 - ONE) * ik + x1.inv() - ONE - cc * q1 * q1).lo
    psi = np.maximum(((point(r1).inv() + eps * x1) * ik - ONE).lo, 0.0)

    def frac(a):  # a/(a+1/2), increasing
        return point(a) * (point(a) + HALF).inv()

    def hump(a):  # (0.45 a)/(a+1/2)^2, largest at a = 1/2
        return C0 * HALF * point(a) * ((point(a) + HALF) * (point(a) + HALF)).inv()

    fr0, fr1 = frac(h0), frac(h1)
    d = A0 + B0 * h + C0 * Iv(np.maximum(fr0.lo, 0.0), fr1.hi) + M0 * th
    e0, e1 = hump(h0), hump(h1)
    top = np.where((h0 <= 0.5) & (h1 >= 0.5), 0.2251, np.maximum(e0.hi, e1.hi))
    hdh = B0 * h + Iv(np.minimum(e0.lo, e1.lo), top)
    kap = (hdh.clip(0) * d.inv()).clip(0, 1)
    # alpha = D x (om + (h + 2 + 1/h) psi); h + 1/h is smallest at 1
    where = np.where(h1 <= 1, h1, np.where(h0 >= 1, h0, 1.0))
    hh = (point(where) + point(where).inv()).lo
    al = np.maximum(dn(dn(d.lo * x.lo) * dn(om.lo + dn(dn(hh + 2.0) * psi))), 0.0)
    two_g = up(TWO_G.hi * up(s1 * s1))
    base = dn(dn(2 * ct - d.hi) - h1)
    c1 = dn(dn(al + base) + (kap * (x.inv() - om)).lo)
    c2 = dn(dn(dn(2 * al + ct) - d.hi) - two_g)
    # range of T = A h/D, A = (1/theta - 1)/0.0088; A h/D increases in A and in h
    a_lo = np.maximum(((point(s1).inv() - ONE) * NU.inv()).lo, 0.0)
    has = s0 > 0
    a_hi = np.where(has, ((point(np.where(has, s0, 1.0)).inv() - ONE) * NU.inv()).hi, np.inf)
    d_lo = A0 + B0 * point(h0) + C0 * fr0 + M0 * point(s1)
    d_hi = A0 + B0 * point(h1) + C0 * fr1 + M0 * point(s0)
    t0 = np.maximum(dn(dn(a_lo * h0) / d_lo.hi), 0.0)
    t1 = np.where(has, up(up(np.where(has, a_hi, 0.0) * h1) / d_hi.lo), np.inf)
    # (d1): alpha T^3 >= al (2 t T^2 - t^2 T) for any t >= 0
    ok = quad_pos(c0, c1, c2, t0, t1)
    root = np.sqrt(np.maximum(c2 * c2 - 3 * al * c1, 0.0))
    t = np.where(al > 0, (root - c2) / np.where(al > 0, 3 * al, 1.0), 0.0)
    t = np.minimum(np.maximum(t, t0), t1)
    t = np.where(np.isfinite(t) & (t < 1e100), t, 0.0)
    ok |= quad_pos(c0, dn(c1 - up(al * up(t * t))), dn(c2 + dn(2 * dn(al * t))), t0, t1)
    # (d2): alpha T^3 + kappa T/x >= 2 T^2 sqrt(D_h (h om + om^2 psi))
    dh = B0 + C0 * HALF * ((point(h1) + HALF) * (point(h1) + HALF)).inv()
    rad = dn(dh.lo * dn(dn(h0 * om.lo) + dn(dn(om.lo * om.lo) * psi)))
    amgm = np.maximum(dn(np.sqrt(np.maximum(rad, 0.0))), 0.0)
    ok |= quad_pos(c0, dn(base - up(kap.hi * om.hi)), dn(c2 + dn(2 * amgm)), t0, t1)
    # (d3): quadratic form in (1-x, T) near x = 1
    near = x.lo > 0.6
    x0 = point(np.where(near, x.lo, 1.0))
    sig = np.maximum((eps * ik * (ONE - HALF * (x0 * x0).inv())).lo, 0.0)
    q0 = (ONE + point(x.hi).inv() + const(Fr(3, 2 * n)) * power(x0, 5) - cc).lo
    q0 = dn(q0 + dn(dn(a_lo * dn(om.lo * om.lo)) * sig))
    slack = dn(dn(d.lo - 1.0) - kap.hi)
    gain = np.where(np.isfinite(a_hi), dn(dn(slack * d.lo) / np.where(np.isfinite(a_hi), a_hi, 1.0)), 0.0)
    loss = np.where(a_lo > 0, dn(dn(slack * d.hi) / np.where(a_lo > 0, a_lo, 1.0)), -np.inf)
    extra = np.where(slack >= 0, np.maximum(gain, 0.0), loss)
    q2 = (d * (const(2) * point(om.lo) * x0 - ONE)).lo
    q2 = dn(dn(dn(dn(q2 - xi_hi) - two_g) - pen) + extra)
    mix = up(up(d.hi * om.hi) + 2 * x.hi)
    mix = up(up(mix + up(2 * cc.hi * xi_hi)) - kap.lo)
    good = near & (q0 > 0) & (q2 > 0)
    ok |= good & (up(mix * mix) < dn(4 * dn(q0 * q2)))
    # the same with alpha T^3 >= al (2 t T^2 - t^2 T), t = rho xi_lo, and xi_lo <= 1-x
    rho = np.where(good, np.sqrt(np.maximum(q0, 0.0) / np.where(good, q2, 1.0)), 0.0)
    ax = dn(al * xi_lo)
    q2b = dn(q2 + dn(2 * dn(ax * rho)))
    mixb = up(mix + up(up(al * xi_lo) * up(rho * rho)))
    return ok | (good & (up(mixb * mixb) < dn(4 * dn(q0 * q2b))))


def verify_box(n, c, r_min, chunk=200000, limit=10**8):
    """Subdivide [r_min, 1] x [0, 60] x [0, 1] until every sub-box is accepted."""
    rr = np.linspace(float(r_min), 1.0, 25)
    rr[0], rr[-1] = float(dn(float(r_min))), 1.0
    if not Fr(float(rr[0])) < r_min:
        return False, 0
    hh = np.concatenate([[0.0], np.geomspace(0.01, 60.0, 24)])
    hh[-1] = 60.0
    ss = np.linspace(0.0, 1.0, 9)
    i, j, k = (g.ravel() for g in np.meshgrid(*(np.arange(len(g) - 1) for g in (rr, hh, ss)), indexing="ij"))
    stack = [np.stack([rr[i], rr[i + 1], hh[j], hh[j + 1], ss[k], ss[k + 1]])]
    accepted = tested = 0
    while stack:
        b = stack.pop()
        while stack and b.shape[1] < chunk:
            b = np.concatenate([b, stack.pop()], axis=1)
        if b.shape[1] > chunk:
            stack.append(b[:, chunk:])
            b = b[:, :chunk]
        ok = accept(n, c, b)
        tested += b.shape[1]
        accepted += int(ok.sum())
        b = b[:, ~ok]
        if b.shape[1] == 0:
            continue
        size = [n * (b[1] - b[0]), (b[3] - b[2]) / (b[2] + 0.3), (b[5] - b[4]) / (b[4] + 0.02)]
        axis, col = np.argmax(np.array(size), axis=0), np.arange(b.shape[1])
        mid = 0.5 * (b[2 * axis, col] + b[2 * axis + 1, col])
        if tested > limit or np.any((mid <= b[2 * axis, col]) | (mid >= b[2 * axis + 1, col])):
            return False, accepted
        left, right = b.copy(), b.copy()
        left[2 * axis + 1, col] = mid
        right[2 * axis, col] = mid
        stack.append(np.concatenate([left, right], axis=1))
    return True, accepted


# ---------------------------------------------------------------- C, D. interval evaluation of constants
def q(a, b=1):
    return iv.mpf(a) / iv.mpf(b)


def dens(t):
    return iv.exp(-t * t / 2) / iv.sqrt(2 * iv.pi)


ATOM = [  # N range, K, theta, beta, lambda, x1 (None: bound (B))
    (1, 1, (27, 10), (85, 10000), (18, 100), (39, 1000), (4, 5)),
    (2, 4, (22, 10), (2, 100), (11, 100), (37, 1000), (4, 5)),
    (5, 9, (19, 10), (305, 10000), (25, 100), (69, 100), None),
    (10, 1150, (15, 10), (7, 100), (3, 10), (85, 100), None),
]


def atom_constant(n, theta, beta, lam, x1):
    """Upper bounds of Delta_0/(N z) in the cases N^2 z >= theta, N^2 z <= theta, and Lambda."""
    c = next(v for top, v in COERCIVE if n <= top)
    c, k, root = q(c.numerator, c.denominator), 1 + q(1, n), iv.sqrt(iv.mpf(n))
    theta, beta, lam, p0 = q(*theta), q(*beta), q(*lam), dens(iv.mpf(0))
    z, dl, el = theta / n**2, beta / root, lam / root
    tail = dens(dl + el + z)
    if x1 is None:
        big_q = k * (beta + lam / 2 + (theta / 2 + p0 / (4 * k)) / (lam * tail))
    else:
        d2 = (theta**2 / 2 + p0 * theta / (4 * k)) / n**2
        if not (el * tail > d2 / (c * (1 - q(*x1)) ** 2)):
            return None
        big_q = (n + 1) * (beta + lam) * iv.exp(-k * iv.log(q(*x1)))
    s2 = (1 + big_q**2) * iv.exp(big_q**2) - 1
    lam_big = iv.sqrt(root / (beta * dens(dl + z)) * (k * k / c + k * s2))
    return iv.sqrt(q(1, 2) + p0 / (4 * k * theta)), 1 / iv.sqrt(iv.mpf(2)) + p0 * lam_big / (k * n), lam_big


def atom():
    for first, last, big_k, *par in ATOM:
        ok, worst = True, 0.0
        for n in range(first, last + 1):
            res = atom_constant(n, *par)
            ok &= res is not None and bool(res[0] < q(*big_k)) and bool(res[1] < q(*big_k))
            if res is not None:
                worst = max(worst, float(res[0].b), float(res[1].b))
        report(f"C  Lemma kf_atom, N = {first}..{last}", ok, f"largest value {worst:.4f} < {big_k[0] / big_k[1]}")


def constants():
    p5 = dens(iv.mpf(5)) * (q(1, 5) - q(1, 5**3) + q(3, 5**5) - q(15, 5**7) + q(105, 5**9))  # >= P(V > 5)
    p0, r2 = dens(iv.mpf(0)), iv.sqrt(iv.mpf(2))
    mean = 2 * p0  # E|V|
    lam_one = atom_constant(1, *ATOM[0][3:])[2]
    tests = {
        "2.71 P(V>5) < 7.8e-7": q(271, 100) * p5 < q(78, 10**8),
        "(2 P(V>5))^(1/2) < 7.58e-4": iv.sqrt(2 * p5) < q(758, 10**6),
        "phi(0)/4 < 1/10": p0 / 4 < q(1, 10),
        "E|V| < 0.8": mean < q(8, 10),
        "2 sqrt2 < 2.83": 2 * r2 < q(283, 100),
        "sqrt6 < 2.45": iv.sqrt(iv.mpf(6)) < q(245, 100),
        "4 sqrt(3/2) < 4.9": 4 * iv.sqrt(q(3, 2)) < q(49, 10),
        "N=1: 2.7 Lambda < 118": q(27, 10) * lam_one < 118,
        "N=1: 1/theta < 118": 1 / q(85, 10000) < 118,
        "N=1: (10 + 236 E|V|)/8 < 25": (10 + 236 * mean) / 8 < 25,
    }
    for name, value in tests.items():
        report(f"D  {name}", bool(value))


def main():
    np.seterr(all="ignore")
    iv.dps = 30
    report("A  h >= 60, c = 1 (hence every c <= 1)", large_h(60, Fr(1)))
    report("A  h >= 20, c = 1/2000 (for 350 < N <= 1150)", large_h(20, Fr(1, 2000)))
    report("A  x <= r0^N, h <= 60", small_x())
    atom()
    constants()
    for n, c in COERCIVE[:-1]:
        start = time.time()
        ok, count = verify_box(n, c, Fr(1, 6) if n == 4 else Fr(1, 3))
        report(f"B  box, N = {n}, c = {c}", ok, f"{count} boxes accepted, {time.time() - start:.0f} s")
    if "--control" in sys.argv:  # numerical infimum at N = 350 is about 0.00742, so this must not be proved
        ok, _ = verify_box(350, Fr(19, 2500), Fr(1, 3), limit=3 * 10**7)
        report("negative control N = 350, c = 0.0076 is not proved", not ok)
    print("ALL PASS" if all(RESULTS) else "FAILED")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
