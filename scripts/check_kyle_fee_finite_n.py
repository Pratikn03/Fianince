"""Check the decimal constants and tables of the subsection on a fixed fee and a given number of traders.

Rigorous: intervals with integer end points scaled by 2**192, every operation rounded outward, standard library only.
Phi comes from its alternating Taylor series, the integral in L(z) from the trapezoid rule with |f''| <= 1.
The table entries below are the printed ones; the script exits with an error if one of them is not implied.
"""

from math import isqrt

P = 192
ONE = 1 << P


def cdiv(a, b):
    return -((-a) // b)


def iroot(n, k):
    """Floor of the k-th root of the integer n >= 0."""
    if n == 0:
        return 0
    if k == 2:
        return isqrt(n)
    x = 1 << (n.bit_length() // k + 1)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            return x
        x = y


class Iv:
    """Closed interval [a, b] / 2**P."""

    def __init__(self, a, b):
        assert a <= b
        self.a, self.b = a, b

    def __add__(self, o):
        o = iv(o)
        return Iv(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return Iv(-self.b, -self.a)

    def __sub__(self, o):
        return self + (-iv(o))

    def __mul__(self, o):
        o = iv(o)
        c = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return Iv(min(c) >> P, cdiv(max(c), ONE))

    def __truediv__(self, o):
        o = iv(o)
        assert o.a > 0, "division only by positive intervals"
        lo = (self.a << P) // (o.b if self.a >= 0 else o.a)
        hi = cdiv(self.b << P, o.a if self.b >= 0 else o.b)
        return Iv(lo, hi)

    __radd__ = __add__
    __rmul__ = __mul__

    def __rsub__(self, o):
        return iv(o) - self

    def __rtruediv__(self, o):
        return iv(o) / self

    def root(self, k=2):
        assert self.a >= 0
        s = P * (k - 1)
        return Iv(iroot(self.a << s, k), iroot(self.b << s, k) + 1)

    def __lt__(self, o):
        return self.b < iv(o).a

    def __gt__(self, o):
        return self.a > iv(o).b

    def low(self):
        return self.a / ONE

    def top(self):
        return self.b / ONE


def iv(x):
    """Integer or decimal string, exactly or enclosed."""
    if isinstance(x, Iv):
        return x
    if isinstance(x, int):
        return Iv(x * ONE, x * ONE)
    whole, _, frac = x.partition(".")
    num, den = int(whole + frac), 10 ** len(frac)
    return Iv(num * ONE // den, cdiv(num * ONE, den))


def ratio(a, b):
    return iv(a) / b


def imax(x, y):
    return Iv(max(x.a, y.a), max(x.b, y.b))


def imin(x, y):
    return Iv(min(x.a, y.a), min(x.b, y.b))


def ipow(x, k):
    out = iv(1)
    for _ in range(k):
        out = out * x
    return out


def exp(x):
    """exp by halving the argument 8 times and a Taylor sum with a geometric bound for the rest."""
    x = iv(x) / 256
    assert max(abs(x.a), abs(x.b)) < ONE // 2
    tot, term = iv(1), iv(1)
    for k in range(1, 45):
        term = term * x / k
        tot = tot + term
    r = 2 * max(abs(term.a), abs(term.b)) + 1
    tot = tot + Iv(-r, r)
    for _ in range(8):
        tot = tot * tot
    return tot


def atan_inv(n):
    """arctan(1/n), alternating series."""
    tot, k, term = iv(0), 0, ratio(1, n)
    while term.b > 1:
        tot = tot + term / (2 * k + 1) if k % 2 == 0 else tot - term / (2 * k + 1)
        term = term / (n * n)
        k += 1
    return tot + Iv(-2, 2)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
PHI0 = 1 / (2 * PI).root()
CP = 2 * PHI0
CM = (PI / (2 * exp(1))).root()
S3 = iv(3).root()
Q3 = S3.root()


def phi(x):
    return PHI0 * exp(-(x * x) / 2)


def half(x):
    """Phi(x) - 1/2 for 0 <= x: phi(0) * sum (-1)^k x^(2k+1) / (2^k k! (2k+1))."""
    x2 = x * x / 2
    tot, power, k = iv(0), x, 0
    while True:
        term = power / (2 * k + 1)
        tot = tot + term if k % 2 == 0 else tot - term
        k += 1
        power = power * x2 / k
        if x2 < k and power.b < 1 << 20:  # from here the terms decrease: error at most the next term
            return PHI0 * (tot + Iv(-power.b, power.b))


def bar(x):
    return ratio(1, 2) - half(x)


def kappa(z):
    return 2 * half(z)


CELLS = 800  # per unit
F = {k: (phi(ratio(k, CELLS)) * bar(ratio(k, CELLS))).root() for k in range(CELLS // 5, 6 * CELLS + 1)}


def low_l(z100):
    """Lower bound for L(z), z = z100 / 100."""
    k0 = z100 * CELLS // 100
    tot = (F[k0] + F[6 * CELLS]) / 2
    for k in range(k0 + 1, 6 * CELLS):
        tot = tot + F[k]
    ell = tot / CELLS - ratio(6 * CELLS - k0, 12 * CELLS**3)
    return 2 * ratio(z100, 100).root() * ell


def u_fun(z):
    return (2 * z * (phi(z) - z * bar(z))).root()


def mbar(z):
    return (1 + (1 + 4 * S3 * z).root()) / (2 * z)


def nbar(z):
    m = mbar(z)
    return (m * (m + S3) / 2).root()


C1 = (exp(1) - 2).root()
C2 = (2 * exp(1) - 1).root()
K1 = kappa(iv(1))
S0 = iv("0.494")


def sigma(r):
    if r == 2:
        return iv(1)
    dbl = 1
    for j in range(1, r, 2):
        dbl *= j
    return 2 * iv(dbl).root(r)


def new_bound(z100, n, th, r):
    """Right side of the revenue theorem at z = z100/100, h = (th/100) / sqrt(n), r even."""
    z, eps, rn = ratio(z100, 100), ratio(1, n), iv(n).root()
    h = ratio(th, 100) / rn
    assert not h > 1 and h.b <= ONE and 2 * K1 * z * rn > 1
    m, nb = mbar(z), nbar(z)
    b = nb * eps / rn
    t = imin(m / (2 * z * n), 1 / (2 * z * rn)) / K1
    mu2 = (ratio(1, 2) + half(t)) / phi(t)
    d = h * m * (1 + h / 2) + b / h
    pa = (b + (2 * (C1 + eps * C2) * b * b).root(3) + (2 * C2 * eps * m * b).root()) / h
    e1 = z.root() * (2 * S0 * h + mu2.root() * (d + pa))
    e2 = z * mu2 * b / (h * h)
    e3 = (1 + eps) * (nb / rn + b.root(3)) + C1 * sigma(r) * ipow(d, r - 1).root(r) + C2 * eps * m
    return (2 * (LOW[z100] - e1) - e2 - e3) / (exp(h * t) + 1 + eps)


def old_bound(z, n):
    """m_N(z) of the theorem on explicit numbers of traders, part (ii)."""
    beta = Q3 / iv(n).root()
    s = (beta + (beta * beta + 4 * CP * z).root()) / 2
    return z * (CM / s - CP)


def cz(z):
    return imax(iv("6.47") * exp(iv("0.6221") * z * z), iv("5.02") * exp(iv("1.7607") * z * z))


def dz(z):
    return cz(z) * nbar(z) / PI.root()


def need(cond, text):
    if not cond:
        raise SystemExit(f"FAILED: {text}")


LOW = {k: low_l(k) for k in (20, 40, 57, 100, 113, 130, 150)}
TH = (45, 55, 65, 75, 85, 100)
RS = (2, 6, 8, 10, 12, 14)


def implied(z100, n, value):
    """Is value a lower bound given by the new theorem for some listed (theta, r)?"""
    return any(new_bound(z100, n, th, r) > value for th in TH for r in RS)


def constants():
    for x, positive in (("0.507", False), ("0.505", True)):
        g = phi(iv(x)) - iv(x) * (ratio(1, 2) + half(iv(x)))
        need(g > 0 if positive else g < 0, "critical point of phi * bar Phi")
    need((phi(iv("0.505")) * (ratio(1, 2) + half(iv("0.507")))).root() < S0, "s_0")
    need((2 + 1 / S3) * (2 * PI).root() < "6.47" and 2 * PI * CP < "5.02", "C(z), factors")
    need((ratio(2, 3) + 1 / S3) / 2 < "0.6221" and ratio(1, 3) + 1 / S3 + iv("0.85") < "1.7607", "C(z), exponents")
    need(C1 < "0.8476" and C2 < "2.1064" and Q3 < "1.3161" and K1 > "0.6826", "C_1, C_2, 3^(1/4), kappa(1)")
    mu2 = (ratio(1, 2) + half(iv(1))) / phi(iv(1))
    need(mu2.root() < "1.865" and mu2 < "3.478", "mu")
    need((2 * (C1 + C2)).root(3) < "1.809" and (2 * C2).root() < "2.053", "constants in P")
    need(C1 * sigma(4) / 2 < "1.116" and C1 * exp(ratio(1, 2)) < "1.398" and C2 / 2 < "1.0532", "constants in c_2, c_3")
    need((exp(1) - 1) / (4 * K1) * iv("0.354") < "0.223" and 2 * K1 * K1 > iv("0.96") * iv("0.96"), "constants in x")
    a = iv("6.47") * nbar(iv(1)) / PI.root()
    need(a < "6.81" and 681**5000 * 100**22607 < 154**22607 * 100**5000 and 3 * 5000 * 100 > 33 * 2 * 22607, "z >= 1")
    c = (ipow(exp(iv("1.7607")) * a, 3) * CP / 6).root(4)
    ten = 1 / iv(10**33).root(100)
    need(c / iv(10**9).root(8) < iv("1.54") * ten, "z <= 1, N = 10")
    need(Q3 / 3 + iv("1.54") / iv(9**33).root(100) > 1, "N <= 9")


def table_constants():
    rows = (
        ("0.2", 20, "0.1585", "19.1", "0.0011", "56", "69", "0.3184"),
        ("0.4", 40, "0.3108", "12.8", "0.0084", "45", "51", "0.3538"),
        ("0.57", 57, "0.4313", "12.8", "0.0235", "42", "46", "0.3367"),
        ("1", 100, "0.6826", "30.7", "0.1152", "38", "42", "0.2290"),
    )
    for s, k, kap, dcap, gap, c2cap, c3cap, lcap in rows:
        z = iv(s)
        m, nb = mbar(z), nbar(z)
        d = iv("1.5") * m + nb
        base = z.root() * (
            iv("0.988") + iv("1.865") * (d + nb + iv("1.809") * (nb * nb).root(3) + iv("2.053") * (m * nb).root())
        )
        base = base + iv("1.739") * z * nb + nb + nb.root(3) + iv("1.0532") * m + iv("0.223") / z + iv("0.177")
        c2 = base + iv("1.116") * ipow(d, 3).root(4)
        c3 = base + iv("1.398") * imax(iv(1), d)
        need(kappa(z) > kap and dz(z) < dcap and CP * z - kappa(z) < gap, f"constants at {s}")
        need(c2 < c2cap and c3 < c3cap and LOW[k] > lcap, f"c_2, c_3, L at {s}")
        print(f"z={s}: D<={dz(z).top():.3f} c2<={c2.top():.2f} c3<={c3.top():.2f} L>={LOW[k].low():.5f}")


NS = (10**4, 10**5, 10**6, 10**7, 10**8)
NEW = {
    20: ("0.1210", "0.2531", "0.2973", "0.3115", "0.3161"),
    40: ("0.1953", "0.3027", "0.3372", "0.3484", "0.3520"),
    57: ("0.1924", "0.2903", "0.3217", "0.3318", "0.3351"),
    100: ("0.0994", "0.1875", "0.2157", "0.2247", "0.2276"),
    113: ("0.0661", "0.1529", "0.1805", "0.1894", "0.1923"),
    130: ("0.0252", "0.1108", "0.1380", "0.1468", "0.1496"),
}
OLD = {
    (20, 10**3): "0.2016",
    (40, 10**3): "0.1995",
    (57, 10**3): "0.1681",
    (100, 10**3): "0.0334",
    (20, 10**4): "0.2147",
    (40, 10**4): "0.2127",
}
FIRST_OLD = (("0.2", 80), ("0.4", 80), ("0.57", 110), ("1", 1400))
FIRST_NEW = ((113, 5500), (130, 8800), (150, 17000))
DESIGN = {
    10**3: ("0.0414", "2.039", "0.0330", None, "0.1995"),
    10**4: ("0.0559", "1.930", "0.0445", "0.965", "0.2127"),
    10**5: ("0.132", "1.492", "0.104", "0.869", "0.3027"),
    10**6: ("0.178", "1.335", "0.141", "0.820", "0.3372"),
    10**7: ("0.196", "1.284", "0.155", "0.802", "0.3484"),
    10**8: ("0.202", "1.267", "0.159", "0.796", "0.3520"),
}


def tables():
    for k, row in NEW.items():
        for n, value in zip(NS, row, strict=True):
            need(implied(k, n, value), f"revenue at z={k / 100}, N={n}")
    for (k, n), value in OLD.items():
        need(old_bound(ratio(k, 100), n) > value, f"m_N at z={k / 100}, N={n}")
    for s, n in FIRST_OLD:
        need(old_bound(iv(s), n) > Q3 / iv(n).root(), f"N_1 at z={s}")
    for k, n in FIRST_NEW:
        need(any(new_bound(k, n, th, r) > Q3 / iv(n).root() for th in TH for r in RS), f"N_1 at z={k / 100}")
    print("revenue tables and N_1: implied")
    for n, (a, b, wlo, whi, value) in DESIGN.items():
        root = Q3 / iv(n).root()
        level = iv(value) - root
        need(level > 0 and iv(a) < "0.612" and iv(b) > "0.613", "design, sides")
        r2 = iv(value) * value
        w0 = (1 - (1 - 4 * r2).root()) / 2  # lower end from the theorem on explicit numbers of traders, part (ii)
        low_end = u_fun(iv(a)) < level or (w0.root() > root and w0 - root * w0.root() > CP * a)
        kb = kappa(iv(b))
        high_end = u_fun(iv(b)) < level or (kb > ratio(1, 2) and kb * (1 - kb) < r2)
        need(low_end and high_end and kappa(iv(a)) > wlo, f"design at N={n}")
        if whi is not None:
            n32 = iv(n**3).root() * PI.root()
            w1 = K1 + root + cz(iv(1)) * nbar(iv(a)) / n32
            w2 = kappa(iv(b)) + root + cz(iv(b)) * nbar(iv(1)) / n32
            need(w1 < whi and w2 < whi, f"pricing error at N={n}")
        print(
            f"N={n:.0e}: U at the ends {u_fun(iv(a)).top():.5f} {u_fun(iv(b)).top():.5f} < {level.low():.5f}, kappa {kappa(iv(a)).low():.5f}"
        )


def controls():
    """False statements: none may be accepted."""
    need(not implied(40, 10**6, "0.3380"), "control: revenue too large")
    need(not implied(40, 10**3, "0"), "control: N too small")
    need(not dz(iv("0.4")) < "12.7", "control: D too small")
    need(not u_fun(iv("0.25")) < iv("0.3372") - Q3 / 1000, "control: fee interval too short")
    need(not old_bound(iv("0.2"), 70) > Q3 / iv(70).root(), "control: N_1 too small")
    need(PI > "3.14159265358979323846" and PI < "3.14159265358979323847", "pi")
    need(kappa(iv("1.96")) > "0.95000420" and kappa(iv("1.96")) < "0.95000421", "Phi(1.96)")


if __name__ == "__main__":
    constants()
    table_constants()
    tables()
    controls()
    print("all checks passed, negative controls rejected")
