"""Symbolic proof of two identities used with check_kyle_every_n.py.

(1) Reduction: for G = W(D, A)/v with an arbitrary smooth W, D = v(y-v), A = v^2,
    L0 + G_v + G_y/x - vG - c(1-x)^2 equals the function f(x) of the text.
(2) At D = 0 the terms of order 0, 1 of f(x0) and f'(x0) vanish, and the term of
    order 2 of f(x0) is phi2, for every J and c.
"""

import sympy as sp

v, y, x, c, D, A, J = sp.symbols("v y x c D A J", positive=True)
p1, p2, w0, wd, wa = sp.symbols("p1 p2 w0 wd wa")
R = sp.Rational


def f_of(x_, D_, A_, W_, q_, wa_):
    r = q_ * (1 - D_ / A_) + W_ * (1 + 1 / A_) - 2 * wa_
    return ((1 - c) * x_**2 - (1 - 2 * c - D_ - D_**2 / A_) * x_
            + q_ / x_ - r - c)


def reduction():
    # the affine function below has arbitrary value and arbitrary first
    # derivatives at the base point (p1, p2), which is all that (1) involves
    d0, a0 = v * (y - v), v**2
    G = (w0 + wd * (d0 - p1) + wa * (a0 - p2)) / v
    lhs = (y**2 * x - v * y * x + x**2 - x + sp.diff(G, v) + sp.diff(G, y) / x
           - v * G - c * (1 - x) ** 2).subs({p1: d0, p2: a0})
    return sp.simplify(lhs - f_of(x, d0, a0, w0, wd, wa)) == 0


def expansion():
    h = D / A
    d = 2 + R(2, 5) * h + D * (2 + 7 * D) / (56 * (1 + 16 * h + J * h**2))
    s = (A - R(1, 10)) / (A + R(1, 10))
    W = D / (1 + s * D / d)
    f = f_of(x, D, A, W, sp.diff(W, D), sp.diff(W, A))
    x0 = 1 - D * (1 + s) / (2 * (2 - c))
    f0, sl = f.subs(x, x0), sp.diff(f, x).subs(x, x0)
    phi2 = (s / 2 + (1 - s / 2) / A - sp.diff(s, A)
            - (1 + s) ** 2 / (4 * (2 - c)))
    want = [(f0, 0, 0), (f0, 1, 0), (f0, 2, 2 * phi2), (sl, 0, 0), (sl, 1, 0)]
    return all(sp.simplify(sp.diff(e, D, n).subs(D, 0) - t) == 0
               for e, n, t in want)


def main():
    ok1, ok2 = reduction(), expansion()
    print("reduction identity:", ok1)
    print("expansion at D = 0:", ok2)
    return 0 if ok1 and ok2 else 1


if __name__ == "__main__":
    raise SystemExit(main())
