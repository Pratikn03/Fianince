"""Computer step of the theorem 'every class (C) equilibrium is linear for N >= 10^8' (Technical Appendix, sec. kyle_explicit).

Checks (C1)-(C8). All accepted inequalities are statements in interval arithmetic:
double precision, each result moved outward to the neighbouring double.
Usage: python check_kyle_explicit_n.py [--control]   (--control: damaged inputs must be rejected)
Variables: i = 1/A = 1/v^2, D = v(y-v), h = D i.  f(x) = x^2+(D+D^2 i-1)x+q/x-r, r = q(1-h)+W(1+i)+2 i^2 W_i.
"""

import sys

import numpy as np

INF = np.inf


def dn(a):
    return np.nextafter(a, -INF)


def up(a):
    return np.nextafter(a, INF)


class Iv:
    """Vectorised intervals."""

    __array_ufunc__ = None

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=float)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=float)

    def __add__(self, o):
        o = iv(o)
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-iv(o))

    def __rsub__(self, o):
        return iv(o) + (-self)

    def __mul__(self, o):
        o = iv(o)
        p = np.stack(np.broadcast_arrays(self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi))
        return Iv(dn(p.min(0)), up(p.max(0)))

    __rmul__ = __mul__

    def inv(self):
        if not np.all((self.lo > 0) | (self.hi < 0)):
            raise ZeroDivisionError
        return Iv(dn(1 / self.hi), up(1 / self.lo))

    def __truediv__(self, o):
        return self * iv(o).inv()

    def __rtruediv__(self, o):
        return iv(o) * self.inv()

    def sq(self):
        m = np.maximum(np.abs(self.lo), np.abs(self.hi))
        n = np.where((self.lo <= 0) & (self.hi >= 0), 0.0, np.minimum(np.abs(self.lo), np.abs(self.hi)))
        return Iv(np.maximum(dn(n * n), 0), up(m * m))

    def sqrt(self):
        return Iv(np.maximum(dn(np.sqrt(self.lo)), 0), up(np.sqrt(self.hi)))

    def mag(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))


def iv(a):
    return a if isinstance(a, Iv) else Iv(a)


def q_(a, b):
    """Enclosure of the rational number a/b."""
    return Iv(float(a)) / Iv(float(b))


class Jet:
    """Second-order Taylor data in two variables over intervals: value, a, b, aa, ab, bb (partial derivatives)."""

    def __init__(self, *c):
        self.c = [iv(t) for t in c] + [Iv(0.0)] * (6 - len(c))

    def __add__(self, o):
        o = jet(o)
        return Jet(*[s + t for s, t in zip(self.c, o.c)])

    __radd__ = __add__

    def __neg__(self):
        return Jet(*[-s for s in self.c])

    def __sub__(self, o):
        return self + (-jet(o))

    def __rsub__(self, o):
        return jet(o) + (-self)

    def __mul__(self, o):
        f, g = self.c, jet(o).c
        return Jet(
            f[0] * g[0],
            f[1] * g[0] + f[0] * g[1],
            f[2] * g[0] + f[0] * g[2],
            f[3] * g[0] + 2.0 * (f[1] * g[1]) + f[0] * g[3],
            f[4] * g[0] + f[1] * g[2] + f[2] * g[1] + f[0] * g[4],
            f[5] * g[0] + 2.0 * (f[2] * g[2]) + f[0] * g[5],
        )

    __rmul__ = __mul__

    def inv(self):
        f = self.c
        w = f[0].inv()
        w2, w3 = w.sq(), w.sq() * w
        return Jet(
            w,
            -(f[1] * w2),
            -(f[2] * w2),
            2.0 * (f[1].sq() * w3) - f[3] * w2,
            2.0 * (f[1] * f[2] * w3) - f[4] * w2,
            2.0 * (f[2].sq() * w3) - f[5] * w2,
        )

    def __truediv__(self, o):
        return self * jet(o).inv()

    def __rtruediv__(self, o):
        return jet(o) * self.inv()


def jet(a):
    return a if isinstance(a, Jet) else Jet(a)


# ---------- the function W ----------
NODES = [0.8, 0.9, 1.0, 1.15, 1.3, 1.6, 2.0, 2.36, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 7.0]  # read as decimals
SLOPES = [551, 529, 528, 526, 524, 519, 511, 504, 480, 467, 451, 426, 389, 333, 250, 0]  # in 1/1000
OM_LOW, OM_HIGH = 1885, 1610  # omega = OM/10^6 * v below / above v = 50


def node(k):
    return q_(round(NODES[k] * 100), 100)


def rep(D, i, J):
    """W_J as a Jet in (D, i); D, i are Jets."""
    h = D * i
    t = i * jet(q_(1, 10))
    s = (1.0 - t) / (1.0 + t)
    d = 2.0 + jet(q_(2, 5)) * h + D * (2.0 + 7.0 * D) / (56.0 * (1.0 + 16.0 * h + float(J) * (h * h)))
    return D / (1.0 + s * D / d)


def var(D, i):
    return Jet(D, 1.0), Jet(i, 0.0, 1.0)


def w_table(D, i, k):
    """W on the k-th piece [node k, node k+1] as a Jet."""
    Dj, ij = var(D, i)
    w1 = rep(Jet(node(0)), ij, 0)
    p = Iv(0.0)
    for j in range(k):
        p = p + q_(SLOPES[j], 1000) * (node(j + 1) - node(j))
    lin = jet(p) + jet(q_(SLOPES[k], 1000)) * (Dj - jet(node(k)))
    return w1 + lin + 3.0 * ij * (Dj - jet(node(0)))


def fpar(W, D, i):
    """q, r, beta as first-order data (value, d/dD, d/di)."""
    q = Jet(W.c[1], W.c[3], W.c[4])
    wi = Jet(W.c[2], W.c[4], W.c[5])
    Dj, ij = var(D, i)
    w = Jet(W.c[0], W.c[1], W.c[2])
    h = Dj * ij
    r = q * (1.0 - h) + w * (1.0 + ij) + 2.0 * (ij * ij) * wi
    return q, r, Dj * (1.0 + h)


def f_at(x, q, r, b):
    x = Iv(x)
    return jet(x.sq()) + jet(x) * (b - 1.0) + q * jet(x.inv()) - r


# ---------- adaptive covering ----------
def cover(D0, D1, i0, i1, nD, ni, test, name, geo=False, depth=40, cap=4000000):
    """Prove test on [D0,D1]x[i0,i1]: test(Dl,Dh,il,ih) returns a boolean array and the axis to halve."""
    e = np.geomspace(D0, D1, nD + 1) if geo else np.linspace(D0, D1, nD + 1)
    g = np.linspace(i0, i1, ni + 1)
    e[0], e[-1], g[0], g[-1] = D0, D1, i0, i1
    a, b = np.meshgrid(np.arange(nD), np.arange(ni))
    a, b = a.ravel(), b.ravel()
    box = np.stack([e[a], e[a + 1], g[b], g[b + 1]])
    total = 0
    for _ in range(depth):
        ok, ax = test(*box)
        total += box.shape[1]
        box, ax = box[:, ~ok], ax[~ok]
        if box.shape[1] == 0:
            print(f"  {name}: proved, {total} boxes")
            return True
        if total > cap:
            break
        out = []
        for t in (0, 1):
            m = box[:, ax == t]
            mid = 0.5 * (m[2 * t] + m[2 * t + 1])
            x, y = m.copy(), m.copy()
            x[2 * t + 1], y[2 * t] = mid, mid
            out += [x, y]
        box = np.concatenate(out, axis=1)
    k = np.argmin(box[0])
    print(f"  {name}: NOT proved, {box.shape[1]} boxes left, e.g. D in [{box[0, k]:.5g},{box[1, k]:.5g}], i in [{box[2, k]:.4g},{box[3, k]:.4g}]")
    return False


def enclose(Dl, Dh, il, ih, wf, x0fun, xmin):
    """Lower bound of min f over x>=xmin (xmin=0: x>0) on boxes, from the tangent at x0; also f(x0) parts."""
    Dc, ic = 0.5 * (Dl + Dh), 0.5 * (il + ih)
    qc, rc, bc = fpar(wf(Iv(Dc), Iv(ic)), Iv(Dc), Iv(ic))
    qb, rb, bb = fpar(wf(Iv(Dl, Dh), Iv(il, ih)), Iv(Dl, Dh), Iv(il, ih))
    x0 = x0fun(qc.c[0].lo, bc.c[0].lo)
    if xmin > 0:
        x0 = np.maximum(x0, xmin)
    fc, fb = f_at(x0, qc, rc, bc), f_at(x0, qb, rb, bb)
    rD, ri = up(np.maximum(Dh - Dc, Dc - Dl)), up(np.maximum(ih - ic, ic - il))
    eD, ei = up(fb.c[1].mag() * rD), up(fb.c[2].mag() * ri)
    low = dn(dn(fc.c[0].lo - eD) - ei)
    X = Iv(x0)
    sl = 2.0 * X + bb.c[0] - 1.0 - qb.c[0] / X.sq()  # f'(x0) on the box
    gain = np.where((x0 <= xmin) & (sl.lo >= 0), 0.0, up(sl.sq().hi * 0.25))
    qpos = qb.c[0].lo >= 0
    second = (sl.mag() <= dn(qb.c[0].lo / up(2 * up(x0 * x0)))) & (qb.c[0].lo > 0)
    ql = np.where(qb.c[0].lo > 0, qb.c[0].lo, 1.0)
    alt = (sl.sq() * X.sq() * X / (2.0 * Iv(ql))).hi
    gain = np.where(second, np.minimum(gain, alt), gain)
    ax = (np.nan_to_num(ei + sl.mag() * 0, nan=0) > eD).astype(int)
    return np.where(qpos, dn(low - gain), -INF), ax


def argmin_x(q, b):
    """Floating-point minimiser of x^2+(b-1)x+q/x on x>0 (proposal only)."""
    lo, hi = np.full(q.shape, 1e-9), np.full(q.shape, 1e3)
    for _ in range(80):
        m = np.sqrt(lo * hi)
        s = 2 * m + b - 1 - q / m**2 < 0
        lo, hi = np.where(s, m, lo), np.where(s, hi, m)
    return np.sqrt(lo * hi)


def omega_hi(il, ih):
    """Upper bound of omega(v) on the box, v^2 = 1/i."""
    v = (1.0 / Iv(il, ih)).sqrt()
    low = (q_(OM_LOW, 1000000) * v).hi
    high = (q_(OM_HIGH, 1000000) * v).hi
    return np.where(ih < 1 / 2500, high, np.where(il > 1 / 2500, low, np.maximum(low, high)))


def loss_hi(Dl, Dh, il, ih):
    """Upper bound of omega*(3/4+7h/4-(D-omega/2)/4)^+."""
    o = Iv(omega_hi(il, ih))
    b = Iv(0.75) + Iv(1.75) * Iv(Dl, Dh) * Iv(il, ih) - Iv(0.25) * Iv(Dl, Dh) + o * 0.125
    return np.maximum((o * Iv(np.maximum(b.hi, 0.0))).hi, 0.0)


def min_test(wf, xmin, bound):
    def t(Dl, Dh, il, ih):
        low, ax = enclose(Dl, Dh, il, ih, wf, argmin_x, xmin)
        return low >= bound, ax

    return t


def half_test(wf, bound, prop=0.0, loss=True):
    """f(1/2)-loss (or f(1/2) alone) >= bound and >= prop*D(1+h)."""

    def t(Dl, Dh, il, ih):
        Dc, ic = 0.5 * (Dl + Dh), 0.5 * (il + ih)
        fc = f_at(0.5, *fpar(wf(Iv(Dc), Iv(ic)), Iv(Dc), Iv(ic)))
        fb = f_at(0.5, *fpar(wf(Iv(Dl, Dh), Iv(il, ih)), Iv(Dl, Dh), Iv(il, ih)))
        rD, ri = up(np.maximum(Dh - Dc, Dc - Dl)), up(np.maximum(ih - ic, ic - il))
        eD, ei = up(fb.c[1].mag() * rD), up(fb.c[2].mag() * ri)
        low = dn(dn(fc.c[0].lo - eD) - ei)
        if loss:
            low = dn(low - loss_hi(Dl, Dh, il, ih))
        need = np.maximum(bound, (Iv(prop) * Iv(Dh) * (1.0 + Iv(Dh) * Iv(ih))).hi)
        rel = (Dh - Dl) / Dh < (ih - il) / ih
        return low >= need, np.where((ei > eD) | (rel & (ei > 0.3 * eD)), 1, 0)

    return t


def w0(D, i):
    return rep(*var(D, i), 0)


def w3(D, i):
    return rep(*var(D, i), 3)


I25, IMIN = float(up(1 / 25)), float(dn(1 / 10100.25))
I20 = float(up(1 / 20.25))


def table_checks():
    ok = cover(0.0249, 0.801, 0.0, I25, 200, 8, min_test(w0, 0, 1e-8), "(C1) W0, min f>=1e-8, 1/40<=D<=4/5", geo=True)
    ok &= cover(0.0, 0.801, IMIN, I25, 40, 40, half_test(w0, 1e-3), "(C2) W0, f(1/2)-loss>=1e-3, 0<D<=4/5")
    for k in range(len(NODES)):
        a, b = NODES[k] - 1e-9, (NODES[k + 1] if k + 1 < len(NODES) else 12.0) + 1e-9
        ok &= cover(a, b, IMIN, I25, 8, 16, half_test(lambda D, i, k=k: w_table(D, i, k), 4e-3), f"(C3) piece {k}: f(1/2)-loss >= .004")
        if k + 1 == len(NODES):  # D>=7: min over x>=1/2 is f(1/2) (also for v>b); f>=-4 is proved by hand from c0
            ok &= cover(a, b, 0.0, float(up(IMIN)), 8, 4, half_test(lambda D, i, k=k: w_table(D, i, k), 4e-3, loss=False), f"(C3) piece {k}: f(1/2) >= .004 for v>=b")
            continue
        ok &= cover(a, b, 0.0, I25, 8, 8, min_test(lambda D, i, k=k: w_table(D, i, k), 0.5, 4e-3), f"(C3) piece {k}: min over x>=1/2 of f >= .004")
        ok &= cover(a, b, 0.0, I25, 8, 8, min_test(lambda D, i, k=k: w_table(D, i, k), 0, -4.0), f"(C7) piece {k}: f>=-4")
    return ok


def c0_check():
    """c0 = W0(4/5,A)+P(7) <= 3.25 for i in [0,1/25]; used by hand for D>=12 in (C3) and for D>=7 in (C7)."""
    g = np.linspace(0, I25, 201)
    w = w_table(Iv(7.0), Iv(g[:-1], g[1:]), len(NODES) - 1)
    c = (w.c[0] - 3.0 * Iv(g[:-1], g[1:]) * (7.0 - node(0))).hi.max()
    d = (rep(Jet(node(0)), Jet(Iv(g[:-1], g[1:]), 0.0, 1.0), 0).c[2]).mag().max()
    print(f"  c0 <= {c:.4f}, |d/di W0(4/5)| <= {d:.4f}")
    return bool(c <= 3.25 and d <= 0.3)  # |2 W0_A| = 2 i^2 |dW0/di| <= .00096 <= .001, the bound the text uses


def w3_checks():
    ok = cover(0.0, 480.0, float(dn(1 / 25)), I20, 400, 4, half_test(w3, 0.01, 0.01), "(C4) W3, f(1/2)-loss >= .01 and .01 beta, D<=480")
    ok &= cover(1.9, 480.0, float(dn(1 / 25)), I20, 400, 4, min_test(w3, 0, 4e-3), "(C4') W3, min f>=.004, 1.9<=D<=480", geo=True)
    # h >= 19: variables A in [20.25,25], w = 1/h in [0,1/19]; K = w W, g = w d.
    n = 300
    a, b = np.meshgrid(np.linspace(20.25, 25, n + 1)[:-1], np.linspace(0, up(1 / 19), n + 1)[:-1])
    A = Iv(dn(a.ravel()), up(a.ravel() + 4.75 / n * (1 + 1e-9)))
    w = Iv(b.ravel(), up(b.ravel() + 1 / 19 / n * (1 + 1e-9)))
    Aj, wj = Jet(A, 1.0), Jet(w, 0.0, 1.0)
    s = (Aj - jet(q_(1, 10))) / (Aj + jet(q_(1, 10)))
    E = Aj * (2.0 * wj + 7.0 * Aj) / (56.0 * (wj * wj + 16.0 * wj + 3.0))
    g = 2.0 * wj + jet(q_(2, 5)) + wj * E
    K = Aj * g / (g + s * Aj)
    q = (K.c[0] - w * K.c[2]) / A
    wr = q * (1.0 + w) + K.c[0] * (1.0 + 1.0 / A) - 2.0 * K.c[1]
    low = 2.0 * ((A * (1.0 + w) - w.sq()) * Iv(np.maximum(q.lo, 0.0), q.hi)).sqrt() - wr - 4.0 * w
    half = A * (1.0 + w) * q_(49, 100) - w.sq() * 0.26 - w * wr
    o1, o2 = bool(np.all(low.lo > 0) and np.all(q.lo > 0)), bool(np.all(half.lo > 0))
    print(f"  (C5) h>=19: min f>=4: {o1}; (C4) f(1/2)>=.01(1+beta): {o2}")
    return ok and o1 and o2


def glue():
    """(C6) W(25,D) >= W3(25,D) for D>=4/5 (0<D<=4/5: W0>=W3 because d_0>=d_3)."""
    i = q_(1, 25)
    ok = True
    for k in range(len(NODES)):
        a, b = NODES[k], NODES[k + 1] if k + 1 < len(NODES) else 1000.0
        e = np.linspace(a - 1e-9, b + 1e-9, 401) if b < 999 else np.geomspace(a - 1e-9, b, 20001)
        c = 0.5 * (e[1:] + e[:-1])
        box = Iv(e[:-1], e[1:])
        rad = up(np.maximum(e[1:] - c, c - e[:-1]))
        val = w_table(Iv(c), i, k).c[0] - w3(Iv(c), i).c[0]
        dif = w_table(box, i, k).c[1] - w3(box, i).c[1]
        low = dn(val.lo - up(dif.mag() * rad))
        if k == 0:  # at D=4/5 use monotonicity of the difference
            ok &= bool(np.all(dif.lo > 0) and (w0(node(0), i).c[0] - w3(node(0), i).c[0]).lo > 0)
        else:
            ok &= bool(np.all(low > 0))
    print(f"  (C6) glue at v=5: {ok}")
    return ok


# ---------- (C8): the one-dimensional inequality of the contact lemma ----------
def iexp(x):
    """Enclosure of exp for |x|<=32: Taylor polynomial of degree 14 at x/256, then eight squarings."""
    if x.mag().max() > 32:
        raise ValueError
    t = x * Iv(1 / 256)
    s, u = Iv(np.ones_like(t.lo)), Iv(np.ones_like(t.lo))
    for n in range(1, 15):
        u = u * t / float(n)
        s = s + u
    s = s + Iv(-1e-20, 1e-20)  # remainder <= 2*(1/8)^15/15! < 1e-25
    for _ in range(8):
        s = s * s
    return s


def contact_line():
    ok = True
    n = 40000
    r0 = np.linspace(0, 8, n + 1)
    r = Iv(r0[:-1], r0[1:])
    r2 = r.sq()
    ex = iexp((7.0 - r2) * 0.5).hi
    mills = 1.0 / (r + 1.0)  # lower bound of the Mills ratio: M(r) >= 1/(r+1)
    mills = Iv(mills.lo)
    for name, cap, th in (("v1>=45", q_(1105, 100000), q_(1, 900)), ("v1<45", q_(45, 10000), q_(1112, 100000))):
        k = Iv(np.minimum(ex, cap.hi))
        d = q_(65, 100) * k * (1.0 + r2 / 3.0)
        ratio = (r2.sq() + 4.0 * r2 + 8.0) / (r * r2 + 3.0 * (r + mills))
        e1 = (q_(10003, 10000) + q_(114, 100) * q_(5005, 10000) * k * ratio) * (q_(100001, 100000) + q_(115, 100) * d.sq())
        c = q_(13, 10) - 3.0 * (q_(2, 3) * q_(5005, 10000) * e1 + q_(404, 100) * th)
        gain = c * (1.0 + r2 / 3.0) * (r + mills)
        bad = 4.0 * d * (q_(65, 100) + q_(4984, 100000) * r2) * (r + 2.0 * d).sq()
        m = (gain - bad).lo.min()
        side = (q_(65, 300) - q_(202, 100) * th - q_(5005, 30000) * q_(104, 100)).lo
        print(f"  (C8) {name}: gain-loss >= {m:.4f}, pairs with x<r: coefficient {side:.4f}")
        ok &= bool(m > 0.12 and side > 0)
    return ok


def run():
    ok = table_checks()
    ok &= c0_check()
    ok &= w3_checks()
    ok &= glue()
    ok &= contact_line()
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return ok


def control():
    """Damaged inputs must be rejected."""
    global OM_HIGH
    res = []
    keep = OM_HIGH
    OM_HIGH = 2100
    res.append(not cover(0.0, 0.801, IMIN, I25, 40, 40, half_test(w0, 1e-3), "control omega+30%, W0", depth=14))
    k = 4
    res.append(not cover(1.3, 1.6, IMIN, I25, 8, 16, half_test(lambda D, i: w_table(D, i, k), 4e-3), "control omega+30%, piece 4", depth=14))
    OM_HIGH = keep
    old = SLOPES[3]
    SLOPES[3] = 480
    res.append(not cover(1.15, 1.3, IMIN, I25, 8, 16, half_test(lambda D, i: w_table(D, i, 3), 4e-3), "control slope 3 lowered", depth=14))
    SLOPES[3] = 900
    res.append(not cover(1.15, 1.3, 0.0, I25, 8, 8, min_test(lambda D, i: w_table(D, i, 4), 0.5, 4e-3), "control slope 3 raised, piece 4", depth=14))
    SLOPES[3] = old
    print("controls rejected:", res)
    return all(res)


if __name__ == "__main__":
    good = control() if "--control" in sys.argv else run()
    sys.exit(0 if good else 1)
