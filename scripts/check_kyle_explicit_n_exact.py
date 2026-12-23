"""Second, independent proof of (C1)-(C7): exact integers, Bernstein coefficients, discriminant of the cubic x*(f(x)-c).

No floating point and no tangent bound is used. A polynomial is positive on a box if all its Bernstein
coefficients there are positive; otherwise the box is halved. x*(f(x)-c) = x^3+(beta-1)x^2-(r+c)x+q with q>0
is positive for all x>0 if its discriminant is negative (one real root, and it is negative because the
product of the roots is -q).
"""

import sys
import time
from functools import reduce
from math import comb, lcm

import numpy as np
import sympy as sp

D, i, v, A, w = sp.symbols("D i v A w", positive=True)
R = sp.Rational
NODES = [R(s) for s in ["4/5", "9/10", "1", "23/20", "13/10", "8/5", "2", "59/25", "3", "7/2", "4", "9/2", "5", "11/2", "6", "7"]]
SLOPES = [R(s, 1000) for s in (551, 529, 528, 526, 524, 519, 511, 504, 480, 467, 451, 426, 389, 333, 250, 0)]


def rep(d_, i_, j):
    h = d_ * i_
    s = (1 - i_ / 10) / (1 + i_ / 10)
    d = 2 + R(2, 5) * h + d_ * (2 + 7 * d_) / (56 * (1 + 16 * h + j * h**2))
    return sp.together(d_ / (1 + s * d_ / d))


def parts(W):
    """q, r, beta of (f) as functions of (D,i)."""
    q = sp.diff(W, D)
    r = q * (1 - D * i) + W * (1 + i) + 2 * i**2 * sp.diff(W, i)
    return sp.cancel(q), sp.cancel(r), D * (1 + D * i)


class Poly:
    """Numerator of a rational function whose denominator is positive (its sign is certified as well)."""

    def __init__(self, e, x, y):
        num, den = sp.fraction(sp.cancel(sp.together(e)))
        self.p = [self.arr(sp.Poly(t, x, y)) for t in (num, den)]

    @staticmethod
    def arr(p):
        dx, dy = p.degree(0), p.degree(1)
        a = np.full((dx + 1, dy + 1), sp.Integer(0), dtype=object)
        for (m, n), c in p.terms():
            a[m, n] = sp.Rational(c)
        return a

    def bern(self, box):
        """Integer Bernstein coefficients on the box (numerator times sign of denominator)."""
        out = []
        for a in self.p:
            out.append(to_bern(a, box))
        return out


def basis(n, a, b):
    """Matrix from power coefficients in x to Bernstein coefficients on [a,b]."""
    m = np.full((n + 1, n + 1), sp.Integer(0), dtype=object)
    for k in range(n + 1):  # x^k=(a+(b-a)t)^k
        for j in range(k + 1):
            c = comb(k, j) * a ** (k - j) * (b - a) ** j
            for ell in range(j, n + 1):
                m[ell, k] += c * R(comb(ell, j), comb(n, j))
    return m


def to_bern(a, box):
    x0, x1, y0, y1 = box
    b = basis(a.shape[0] - 1, x0, x1).dot(a).dot(basis(a.shape[1] - 1, y0, y1).T)
    den = reduce(lcm, (int(c.q) for c in b.ravel()), 1)
    return np.array([[int(c * den) for c in row] for row in b], dtype=object)


def halve(b, ax):
    b = b if ax == 0 else b.T
    n = b.shape[0] - 1
    rows, left, right = b, [b[0] * 2**n], [b[n] * 2**n]
    for k in range(1, n + 1):
        rows = rows[1:] + rows[:-1]
        left.append(rows[0] * 2 ** (n - k))
        right.append(rows[-1] * 2 ** (n - k))
    lo, hi = np.array(left, dtype=object), np.array(right[::-1], dtype=object)
    return (lo, hi) if ax == 0 else (lo.T, hi.T)


def positive(b, strict=True):
    return bool(np.all(b > 0)) if strict else bool(np.all(b >= 0))


def prove(name, options, box, depth=40):
    """Each option is a list of polynomials; a box is done if for one option all of them are positive."""
    t = time.time()
    polys = [[Poly(e, *s) for e in opt] for opt, s in options]
    data = []
    for opt in polys:
        row = []
        for p in opt:
            num, den = p.bern(box)
            if not (positive(den) or positive(-den)):
                print(name, "denominator sign not certified at once")
                return False
            row.append(num if positive(den) else -num)
        data.append(row)
    stack, n = [(data, 0)], 0
    while stack:
        data, lev = stack.pop()
        n += 1
        if any(all(positive(b) for b in row) for row in data):
            continue
        if lev > depth or n > 60000:
            print(f"  {name}: NOT proved (level {lev}, {n} boxes)")
            return False
        pieces = [[halve(b, lev % 2) for b in row] for row in data]
        stack.append(([[p[0] for p in row] for row in pieces], lev + 1))
        stack.append(([[p[1] for p in row] for row in pieces], lev + 1))
    print(f"  {name}: proved exactly, {n} boxes, {time.time() - t:.1f} s", flush=True)
    return True


def negdisc(q, r, b, c):
    """[-disc>0, q>0] for x^3+(b-1)x^2-(r+c)x+q."""
    p, s = b - 1, -(r + c)
    return [-(18 * p * s * q - 4 * p**3 * q + p**2 * s**2 - 4 * s**3 - 27 * q**2), q]


def half(q, r, b):
    return R(1, 4) + (b - 1) / 2 + 2 * q - r


def loss_forms(fh, om, bound):
    """f(1/2)-bound and f(1/2)-omega[3/4+7h/4-(D-omega/2)/4]-bound in (D,v)."""
    g = fh.subs(i, 1 / v**2)
    o = om * v
    return [g - bound, g - o * (R(3, 4) + R(7, 4) * D / v**2 - (D - o / 2) / 4) - bound]


def pieces():
    base = rep(R(4, 5), i, 0)
    acc = sp.Integer(0)
    for k, a in enumerate(NODES):
        yield k, a, (NODES[k + 1] if k + 1 < len(NODES) else sp.Integer(12)), base + acc + SLOPES[k] * (D - a) + 3 * i * (D - NODES[0])
        if k + 1 < len(NODES):
            acc += SLOPES[k] * (NODES[k + 1] - a)


def main():
    ok = True
    di, dv = (D, i), (D, v)
    ohi, olo = R(161, 100000), R(1885, 1000000)
    i25 = R(1, 25)
    q, r, b = parts(rep(D, i, 0))
    ok &= prove("(C1)", [(negdisc(q, r, b, R(1, 10**8)), di)], (R(1, 40), R(4, 5), R(0), i25))
    for om, v0, v1 in ((olo, 5, 50), (ohi, 50, R(201, 2))):
        ok &= prove(f"(C2) v in [{v0},{v1}]", [(loss_forms(half(q, r, b), om, R(1, 1000)), dv)], (R(0), R(4, 5), sp.Integer(v0), R(v1)))
    for k, a, e, W in pieces():
        q, r, b = parts(W)
        for om, v0, v1 in ((olo, 5, 50), (ohi, 50, R(201, 2))):
            ok &= prove(f"(C3) piece {k}, loss, v in [{v0},{v1}]", [(loss_forms(half(q, r, b), om, R(4, 1000)), dv)], (a, e, sp.Integer(v0), R(v1)))
        opts = [([b - 4 * q, half(q, r, b) - R(4, 1000)], di)]
        if a < 3:
            opts.append((negdisc(q, r, b, R(4, 1000)), di))
        ok &= prove(f"(C3) piece {k}, x>=1/2, all A>=25", opts, (a, e, R(0), i25))
        if k + 1 < len(NODES):  # f>=-4: either r<3.99, as x^2+(beta-1)x>=-1/100 for D>=4/5, or 4(beta-1)q>(r-4)^2
            opts = [([R(399, 100) - r], di), ([4 * (b - 1) * q - (r - 4) ** 2, q, b - 1], di)]
            ok &= prove(f"(C7) piece {k}: f>=-4", opts, (a, e, R(0), i25))
    q, r, b = parts(rep(D, i, 3))
    fh = half(q, r, b)
    for a, e in ((0, 2), (2, 20), (20, 480)):
        fo = loss_forms(fh, olo, R(1, 100)) + [f - R(1, 100) * (b.subs(i, 1 / v**2) - 1) for f in loss_forms(fh, olo, R(1, 100))]
        ok &= prove(f"(C4) loss, D in [{a},{e}]", [(fo, dv)], (sp.Integer(a), sp.Integer(e), R(9, 2), sp.Integer(5)))
    root = [4 * (b - 1) * q - (r + R(4, 1000)) ** 2, q, b - 1]
    ok &= prove("(C4') D in [1.9,20]", [(root, di), (negdisc(q, r, b, R(4, 1000)), di)], (R(19, 10), sp.Integer(20), i25, R(4, 81)))
    ok &= prove("(C4') D in [20,480]", [(root, di)], (sp.Integer(20), sp.Integer(480), i25, R(4, 81)))
    # (C5): D=A/w; multiply 4(beta-1)q-(r+4)^2 by w^2 (r+4>0 is not needed: squares)
    sub = {D: A / w, i: 1 / A}
    q5, r5, b5 = (sp.cancel(t.subs(sub, simultaneous=True)) for t in (q, r, b))
    aw = (A, w)
    box = (R(81, 4), sp.Integer(25), R(0), R(1, 19))
    ok &= prove("(C5) h>=19", [([sp.cancel(w**2 * (4 * (b5 - 1) * q5 - (r5 + 4) ** 2)), q5, sp.cancel(w**2 * (b5 - 1))], aw)], box)
    ok &= prove("(C4) h>=19", [([sp.cancel(w**2 * (half(q5, r5, b5) - R(1, 100) * (1 + b5)))], aw)], box)
    # (C6) at A=25, dummy second variable
    w3 = rep(D, i25, 3)
    for k, a, e, W in pieces():
        e = e if k + 1 < len(NODES) else sp.Integer(1000)
        ok &= prove(f"(C6) piece {k}", [([W.subs(i, i25) - w3], di)], (a, e, R(0), R(1)))
    print("ALL PROVED EXACTLY" if ok else "FAILURE")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
