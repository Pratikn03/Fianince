"""Second check of the constants of Technical Appendix sec:kyle_no_jump, with rational arithmetic only (no mpmath).

An interval is a pair of integers (a, b) standing for [a, b]/2^P; every operation rounds outward by integer division.
exp, log, sqrt, pi come from series with explicit remainders and from math.isqrt. Covers use the variable Lambda itself (cells of
ratio 1.002 from 9.21 to 10^4 and one box for 1/sqrt(Lambda) in [0, .01]), not the variable of check_kyle_no_jump.py.
Usage: python check_kyle_no_jump_exact.py [--control]
"""

import sys
from fractions import Fraction as Q
from math import isqrt

P = 110
ONE = 1 << P
BAD = []
COUNT = [0]


class I:
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        if b is None:
            a = Q(a)
            self.a = (a.numerator << P) // a.denominator
            self.b = -((-a.numerator << P) // a.denominator)
        else:
            self.a, self.b = a, b
        assert self.a <= self.b

    def __add__(self, o):
        o = to(o)
        return I(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, o):
        return self + (-to(o))

    def __rsub__(self, o):
        return to(o) - self

    def __mul__(self, o):
        o = to(o)
        c = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return I(min(c) >> P, -((-max(c)) >> P))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = to(o)
        assert o.a > 0, "division by an interval that is not positive"
        c = [(x << P, y) for x in (self.a, self.b) for y in (o.a, o.b)]
        return I(min(x // y for x, y in c), max(-((-x) // y) for x, y in c))

    def __rtruediv__(self, o):
        return to(o) / self


def to(x):
    return x if isinstance(x, I) else I(x)


def hull(x, y):
    x, y = to(x), to(y)
    return I(min(x.a, y.a), max(x.b, y.b))


def lo(x):
    return I(x.a, x.a)


def hi(x):
    return I(x.b, x.b)


def sq(x):
    """x^2 for x >= 0"""
    assert x.a >= 0
    return x * x


def sqrt(x):
    x = to(x)
    assert x.a >= 0
    return I(isqrt(x.a << P), isqrt(x.b << P) + 1)


def exp_point(n):
    """exp(n/2^P): halve the argument until it is below 2^-8, 14 Taylor terms, remainder, square back."""
    k = max(0, abs(n).bit_length() - P + 8)
    t = I(n >> k, -((-n) >> k))
    s, term = I(1), I(1)
    for j in range(1, 15):
        term = term * t / j
        s = s + term
    s = s + I(-2, 2) * I(1, 1) + I(-(ONE >> 100), ONE >> 100)  # |t|^15/15! e^|t| < 2^-120 2^-40 for |t| <= 2^-8
    for _ in range(k):
        s = s * s
    return s


def exp(x):
    x = to(x)
    return I(exp_point(x.a).a, exp_point(x.b).b)


def atanh_series(z):
    """2 atanh(z), 0 <= z <= 1/3"""
    s, power, z2 = I(0), z, z * z
    for j in range(40):
        s = s + power / (2 * j + 1)
        power = power * z2
    return 2 * (s + I(0, (2 * power).b))  # the remainder is below z^81/(1-z^2)


LN2 = atanh_series(I(Q(1, 3)))


def log_point(n):
    assert n > 0
    k = n.bit_length() - 1 - P
    m = I(n, n) / I(Q(2) ** k)  # in [1, 2)
    m = I(max(m.a, ONE), max(m.b, ONE))
    return atanh_series((m - 1) / (m + 1)) + k * LN2


def log(x):
    x = to(x)
    return I(log_point(x.a).a, log_point(x.b).b)


def arctan_inv(n):
    s = I(0)
    for j in range(60):
        s = s + I(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)))
    return s + I(-(ONE >> 100), ONE >> 100)


PI = 16 * arctan_inv(5) - 4 * arctan_inv(239)
ROOT2PI = sqrt(2 * PI)


def phi(x):
    x = to(x)
    return exp(-(sq(x) / 2)) / ROOT2PI


def lt(name, x, y, show=True):
    x, y = to(x), to(y)
    good = x.b < y.a
    COUNT[0] += 1
    if not good:
        BAD.append(name)
    if show or not good:
        print(f"  {'ok' if good else 'NO'} {name}: {x.b / ONE:.7g} < {y.a / ONE:.7g}")


def u2(lam):
    return sqrt(4 * lam + 16)


def jay(lam):
    u = u2(lam)
    return u + sqrt(8 * lam + 65 + Q("1.01") * u)


def barrier_cell(lam, cut):
    """Checks for all Lambda in the cell. jay and u2 increase in Lambda."""
    j, u, us = jay(lam) - cut, u2(lam), sqrt(2 * lam + 2 * log(5) + 7)
    half = lo(j) * lo(j) / 2 - hi(j) * hi(us)
    return [
        ("U_s <= U_2", us, lo(u)),
        # (J+.501)(J-2U_2-.501) = 4 Lambda + 48.748999 + .008 U_2 identically; with J - cut the terms -2 cut (J-U_2) + cut^2 are added
        (
            "Step 1: (J+.501)(J-2U_2-.501) >= 4 Lambda + 48.4",
            Q("48.4"),
            Q("48.7489") + Q("0.008") * u - 2 * cut * (jay(lam) - u) + cut * cut,
        ),
        ("types (B)", 3 * lam + Q("26.1") + log(5) + log(25), half),
        ("types (A)", lam + log(5) + log(50) + log(Q("1.001") * sq(j + 1)) + Q("0.011") * (j + 1), half),
        ("J >= 2.4 U_2", Q("2.4") * u, j),
        ("Step 2 bracket", (257 + 2 * sqrt(lam + Q("2.5"))) / u + Q("1.42"), exp(8) * ROOT2PI / 165),
        ("(d+1/2) J' <= 14", (j + Q("0.56")) * (2 / u + (8 + Q("2.02") / u) / (2 * (jay(lam) - u))), 14),
    ]


def cover(cut):
    a, n, worst = Q("9.21"), 0, {}
    top = Q(10) ** 4
    while a < top:
        b = min(top, Q(round(a * Q("1.002") * 10**9), 10**9))
        for name, x, y in barrier_cell(hull(a, b), cut):
            x, y = to(x), to(y)
            if name not in worst or y.a - x.b < worst[name][1].a - worst[name][0].b:
                worst[name] = (x, y)
        a, n = b, n + 1
    assert a == top
    for name, (x, y) in worst.items():
        lt(f"{name} [Lambda in [9.21, 10^4], {n} cells]", x, y)
    # one box t = Lambda^(-1/2) in [0, .01], everything divided by Lambda (or its square root)
    t = hull(0, Q("0.01"))
    t2 = sq(t)
    u, us = sqrt(4 + 16 * t2), sqrt(2 + 11 * t2)
    v = sqrt(8 + 65 * t2 + Q("1.01") * t * u)
    j = u + v - cut * t
    half = lo(j) * lo(j) / 2 - hi(j) * hi(us)
    lt("tail box: 2 ln 5 + 7 <= 11", 2 * log(5) + 7, 11)
    lt("tail box: types (B)", 3 + (Q("26.1") + log(125)) * t2, half)
    # ln(1.001 (J+1)^2) <= 2 ln(6/t) and t^2 ln(1/t) <= .01^2 ln 100 on the box
    lt(
        "tail box: types (A)",
        1 + (log(250) + 2 * log(6) + Q("0.011")) * t2 + 2 * log(100) / 10**4 + Q("0.011") * j * t,
        half,
    )
    lt("tail box: J+1 <= 6 sqrt(Lambda)/1.001", Q("1.001") * (j + t), 6)
    lt("tail box: bracket", 257 * t / u + 2 * sqrt(1 + 3 * t2) / u + Q("1.42"), exp(8) * ROOT2PI / 165)
    lt("tail box: (d+1/2) J'", (j + Q("0.56") * t) * (2 / u + (8 + Q("2.02") * t / u) / (2 * v)), 14)
    lt("tail box: U_s < U_2", us, u)


def step3(cap):
    """Step 3(c) in r-cells of length 1/400, written with Mills ratio >= 2/(r + sqrt(r^2+4))."""
    worst = None
    for i in range(3600):
        r = hull(Q(i, 400), Q(i + 1, 400))
        k = exp((7 - sq(lo(r))) / 2) if i else I(cap)
        k = I(cap) if k.b >= I(cap).a else hi(k)
        e = Q("0.6") * (1 + sq(r) / 3)
        d = e * k
        nb = d + Q("0.003")
        x = sqrt(5 * log(1 / k) + 40)
        c = Q("1.1878") - Q("0.6") * (1 + sq(nb)) * exp(Q("0.3") * k * (x + nb))
        gain = c * (1 + sq(r) / 3) * (r + 2 / (r + sqrt(sq(r) + 4)))
        m = 2 * (r + 2 * d) * e - Q("0.2") * sq(r) * r
        loss = I(max(m.b, 0), max(m.b, 0)) * (1 - exp(-(2 * d * (r + d))))
        margin = gain - loss
        if worst is None or margin.a < worst.a:
            worst = margin
    lt("Step 3(c), r <= 9", Q("0.12"), worst)


def constants(cap):
    lt("Step 1: 2 ln(1/k) + 7 >= 3.66^2", Q("3.66") ** 2, 2 * log(1 / Q(cap)) + 7)
    u = Q("3.66")
    left = log(Q("1.001") * (4 * u + 1) ** 2 / (Q("0.05") * u)) + Q("0.011") * (4 * u + 1)
    lt("Step 1, types (A)", left, 4 * u * u - Q("0.501") * u - Q("0.126"))
    s4 = exp(-log(10000))
    lt("J sigma", jay(log(10000)) * s4, Q("0.0025"))
    lt("theta' J^2", sq(jay(log(40000))) / 40000, Q("0.011"))
    us2 = 2 * log(1 / Q(cap)) + 7
    lt("delta", Q("0.6") * Q(cap) * (1 + us2 / 3), Q("0.09"))
    us = sqrt(us2)
    lt("Step 4", Q("0.8") + Q("4.1") * exp(Q("-3.5")) / ROOT2PI + Q("0.05"), 1 - 2 * phi(us) * (us + 1 / us))
    # weight of the type p when v_1 may be as low as -106 (|mu_1| <= .0106, p >= -U_s - .09)
    lt("pi(p) >= .9", Q("0.9"), exp(-(Q("0.0106") * (sqrt(2 * log(10**4) + 2 * log(5) + 7) + Q("0.09"))) - Q(1, 10**6)))
    lt("Step 3, sum with pi(p) >= .9", Q("0.06"), Q("0.9") * (Q("0.12") - Q("0.0001")))


def pooled(name, n, s, len_, what, k_cost, wide):
    """wide: a >= sqrt N, t_1 <= s sqrt N + 1. Otherwise a < sqrt N, t_1 <= 2 sqrt N."""
    root = sqrt(n)
    lam = log(1000 * root) if wide else log(1000 * n)
    d = jay(lam) + Q("0.06")
    p2 = 4 * log(Q("3.6") * 40000 * n) + 2 * what**2 + 2 * sq(d + 3)
    low = 1 + log(Q("13.2")) + log(p2) / 2 + 4 * log(40000 * n) + log(2 * PI) + sq(d + Q("0.5")) + k_cost
    t1 = s * root + 1 if wide else 2 * root
    beta = (n + 1) / t1
    up1, up2 = sq(beta) / 2 - Q(1, 8), to(Q(n + 1, 4))
    lt(f"{name}: lower < upper bound of ln 1/f", low + log(2 * len_), up1 if up1.a < up2.a else up2)
    lt(f"{name}: half the main term > 33", 66, up1)


def main_part(n0, n1):
    r0, r1 = sqrt(n0), sqrt(n1)
    lt("growth: J/sqrt N <= .0063", jay(log(4 * r0)) / r0, Q("0.0063"))
    x7 = sqrt(sqrt(3 * phi(7) / 7)) / phi(1)
    lt("X'", x7, Q("0.0059"))
    lt("int B", sqrt(sqrt(3) / phi(1)), Q("2.68"))
    lt("rise", Q("0.0166"), Q("0.299") ** 2 / 2 / Q("2.6801"))
    lt("|v_0| < 7", log(Q("4.0563") / Q("0.0166")) * Q("0.0060"), Q("0.399") ** 2 / 2)
    lt("h small: K, second case", 2 * log((201 * exp(17) + Q("0.4")) / ROOT2PI) + Q("0.001"), Q("43.83"))
    pooled("first case, a >= sqrt N", n0, Q("48.11"), Q("12.01"), Q("7.1"), Q("7.1") ** 2, True)
    pooled("first case, a < sqrt N", n0, Q("48.11"), Q("12.01"), Q("7.1"), Q("7.1") ** 2, False)
    pooled("second case, a >= sqrt N", n1, Q("214.1"), Q("101.6"), Q("100.6"), Q("43.83"), True)
    pooled("second case, a < sqrt N", n1, Q("214.1"), Q("101.6"), Q("100.6"), Q("43.83"), False)
    lt("a/N <= 1/40, second case", (Q("214.1") * r1 + 1) / n1, Q(1, 40))
    e5 = phi(5) / 5
    lt("crude factor", Q("0.2500003") * exp(Q("0.08")), Q("0.271"))
    lt("|v_0| < 1", 230 * e5, Q("0.0875") * phi(1))
    lt("30 at the first cut", Q("2.6") + 3 * (Q("48.11") / 5 - 1) + Q("1.39"), 30)
    lt("E over |V| <= 5, N >= 10^7", 40 * (Q("2.6") + 3 * (Q("24.07") / 5 - 1) + Q("1.39")) * e5, Q("0.0002"))
    ylog = 215 * log(Q(n1 + 1) * Q("101.5") / 215)
    lt("sqrt N (y-S)", ylog / r1, Q("0.4"))
    lt("d + lambda", Q("100.5") * ylog / n1 + Q("100.5") ** 2 / n1, Q("0.01"))
    lt("(l1)", Q("2.4") + 2 * 101 * Q(300, n1) + Q("10.125"), Q("12.6"))
    lt("loss per side", Q("3.25") + 3 * (Q("14.08") / 5 + 1) + Q("1.39"), Q("17.1"))
    lt("flat: measures", Q("100.5") * Q("10.5") / r1, Q("0.106"))
    lt("flat: gain", Q("34.2"), 36 * (exp(2) - 1))
    lt("D < 1/20", Q("34.2") / Q("100.5") * exp(-(Q("100.5") ** 2 - 10000) / 2), Q(2, 10**12))
    lt("exponent", (log(Q("0.576") / 1) - log(ROOT2PI) - 5000) / log(10), -2171)


def run(cap="0.025", cut=0, n0=10**7, n1=10**8):
    BAD.clear()
    cover(cut)
    step3(cap)
    constants(cap)
    main_part(n0, n1)
    return list(BAD)


if __name__ == "__main__":
    if "--control" in sys.argv:
        res = [run(cap="0.05"), run(cut=3), run(n0=10**6), run(n1=10**7)]
        print("CONTROLS REJECTED" if all(res) else "CONTROL FAILURE", [len(r) for r in res])
        sys.exit(0 if all(res) else 1)
    bad = run()
    print(f"ALL {COUNT[0]} CHECKS PASSED" if not bad else f"FAILURE: {bad}")
    sys.exit(1 if bad else 0)
