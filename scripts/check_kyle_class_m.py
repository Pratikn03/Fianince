"""Constants of the large-N results without a fee for aggregate orders with jumps (Technical Appendix, sec. kyle_pm).

Every accepted inequality is an outward-rounded interval statement (mpmath.iv).  k = kappa = w/sqrt(N) runs over (0, 1/1000]:
  - [1e-60, 1e-3] is covered by intervals [k/1.02, k];
  - (0, 1e-60] is one box in theta = 1/log(1/k); inequalities are taken in logarithmic form and divided by log(1/k).
The algebra of the functional is checked exactly (sympy).  The proof also needs scripts/check_kyle_large_n.py ((V1)-(V5))
and scripts/check_kyle_every_n.py, whose inequalities are used unchanged; they are separate programs.

usage: check_kyle_class_m.py       (a few seconds)
"""

import sys

import sympy as sp
from mpmath import iv, mp

iv.dps = 30
mp.dps = 30
BAD, NAMES = set(), set()


def r(text):
    return iv.mpf(text)


def pos(name, z):
    NAMES.add(name)
    if not z.a > 0:
        BAD.add(name)


def fixed():
    e = iv.exp
    lam = r("1e-6")
    # loss after w: E[e^{-t}(1+t+c)^2 (1+t/A)^2] and M/N against the factor 1.04, for c >= 0; term by term in (1+c)
    x = 1 / r("1e4")
    grow = 1 + r("1e-9")
    for m, (f0, f1, f2) in enumerate(((1, 1, 2), (2, 4, 12), (2, 6, 24))):  # moments of 1, 2t, t^2 against (1+tx)^2
        pos(f"after {m}", r("1.0399") * f0 - grow * (f0 + 2 * x * f1 + x * x * f2))
    # one side, from below
    c = r("0.26") * ((2 + r("0.1") + lam) ** 2 + 1)
    pos("floor, D>=0", r("5.4") - r("0.8") - r("3.15") - c)
    b = r("0.52") * (2 + r("0.1") + lam) - 1
    pos("floor, D<0", r("5.4") - r("0.8") - c - b * b / r("0.96"))
    pos("gain (R2)", 40 * (e(r("0.5")) - 1) - r("25.9"))
    pos("not regular", r("25.9") - r("3.95") - r("5.4") - 16)
    pos("half pays", r("12.95") - r("3.95"))
    pos("deep level", (1 - 10 / r("2500")) * 10 - r("9.9"))
    pos("gain (R1)", r("0.98") * 99 / 8 * (e(10) - 1) - 100000)
    # cap(t)-K <= .027 + 1.005 t on [0,4] (A >= 10^4, eta = 10^-3, lambda_Y <= 1.01e-6, k J0 <= .0219)
    n = 4000
    for i in range(n):
        t = iv.mpf([mp.mpf(4 * i) / n, mp.mpf(4 * (i + 1)) / n])
        zz = r("0.001") * (t + r("1.01e-6"))
        cap = (1 + t * x) * (r("7.5") + r("0.0219") + 2000 * (e(zz) - 1) - t) - r("7.5")
        pos("cap", r("0.027") + r("1.005") * t - cap)
    q = r("1.5075") / r("0.49995")
    pos("last component", r("0.49995") * (q - 1) - r("0.0405") - r("1.5075") * iv.log(q) + r("0.8"))
    pos("last component, t=4", r("0.49995") * (e(4) - 1) - r("1.5") * (r("0.027") + r("4.02")) - 20)
    pos("last component, t>4", r("0.49995") * e(4) - r("1.5") * 3 * e(r("0.0048")))  # derivative; see the text
    # delay before a regular point
    slope = 1 - r("0.0013") - r("0.91") * r("0.975") / r("0.95")
    pos("delay: slope", slope - r("0.064"))
    pos("delay: constant", r("0.053") - r("0.05") / r("0.95"))
    pos("delay: D=12", r("0.0013") - 12 / r("0.95") / 10000)
    pos("delay: drift", r("0.01") - 20 / r("95") ** 2)
    pos("delay: R", r("0.064") * r("0.05") - r("0.053") / 10000 - r("0.003"))
    pos("c0", r("1.7") - 2 * (r("0.053") / r("0.064") + r("1.1e-6")))
    pos("c1", r("31.3") - 2 / r("0.064"))
    pos("R1", 2000 * r("30.3") - r("1.001") * (r("1.7") + r("31.3") * r("1.1")))
    # posterior
    pos("noise", (1 - 1 / r("29")) ** 2 / 2 - r("0.466"))
    pos("far types", r("0.466") - 1 / r("9") - r("1.01") / 10**6 - r("0.35"))
    pos("P", 130 - 2 * (r("1.7") + r("62.6") * r("1.0021")))
    pos("mu P", 70 - r("0.5005") * 130 - (r("0.5") * 130 / 100) ** 2 / 2)
    # flatness, density, pooled block
    pos("order at w", r("1.003") - 1 / (1 - r("0.002") - r("1e-6")))
    pos("order at w, below", 1 / (1 + r("0.0012") + r("0.0220") / 10**4) - r("0.99"))
    pos("flat: value", 28 - r("16.8") * e(r("0.5")))
    pos("flat: exponent", r("0.99") ** 2 / 2 - r("0.49"))
    pos("type below", r("16.7") - (r("1.01") + r("0.053")) / r("0.064") - r("2e-6"))
    pos("density", r("1.6") - r("0.4") * e(1) - r("0.001"))
    pos("weights", e(r("-0.0161")) - r("0.98"))
    phi1 = e(r("-0.5")) / iv.sqrt(2 * iv.pi)
    pos("phi(1)", phi1 - r("0.24"))
    pos("pool", 2000 - r("2.56") * 28 * 2 * iv.pi / (r("0.98") * r("0.24")))
    pos("block length", r("2.8") * r("0.36") - r("1.002"))
    pos("block weight", e(r("-1.0031")) - r("0.36"))
    good = r("0.978") * r("0.993") * 18
    pos("block mean", good - r("1.023") * r("1.003") * (r("0.5") + r("2.8") ** 2 / 2 + r("2.8")) - 10)
    pos("block exponentials", e(r("-0.022")) - r("0.978"))
    pos("block exponentials+", r("1.023") - e(r("0.022")))
    pos("types below 2", 9 - (e(2) + 1 + r("0.001") * (e(2) - 1)))
    pos("types beyond 2", r("0.128") - r("0.0531") - r("0.0108") - r("0.00005") - r("0.064"))
    pos("(c)", 100000 - 240 * 1000 / iv.sqrt(2 * iv.pi))


def kappa_checks(ell, k, j, z):
    """ell >= log(1000); k = e^-ell; j = J0/ell and z = (J0+20)/ell enclose the scaled quantities on the interval."""
    th = 1 / ell
    kl = k * ell  # the caller passes enclosures; k*ell is small
    u = j / 3
    u2 = r("20") / 3 * (th + th * th)  # U1^2/ell^2
    k2 = 1 / (k * k) / ell  # kappa^-2 / ell
    pos("k J0", r("0.0219") - kl * j)
    pos("window", r("0.0108") - kl * z / 4 * r("1.01") - k * k)
    pos("gap shift", r("0.008") - r("1.003") * kl)
    pos("last type", r("0.0119") - kl)  # a spare bound on kappa*ln(1/kappa); the text does not use it
    # all below are logarithms divided by ell.  crude: 6 k^-2 e^{.18U} phi(2U)(1+...) <= .01 * .9 P phi(U+1)(1-e^-..), U = U1
    ex = iv.log(600 * r("1.01") / (r("0.9") * r("3.4") * r("0.99")))
    pos("crude", -(ex * th + 1 - r("1.5") * u2 * ell + r("1.18") * u + th / 2) - r("2e-6") * u2 * ell)
    # Lambda: 4 k^-2 e^{-J0^2/6} <= k^6 * .5 k * 1.25
    pos("Lambda", 10 * (1 + th) - 2 - 7 + iv.log(r("0.625") / 4) * th)
    # H: 2(1.7/k + 62.6) phi(U1) <= .05 k, with phi(U1) = (2 pi)^-1/2 (k/e)^{10/3}
    pos("H", r("10") / 3 * (1 + th) - 2 - iv.log(2 * (r("1.7") + 62 * r("1.01") * r("0.001") + 1) / (r("0.05") * r("2.5"))) * th)
    le = iv.log(2000) * th + (z + th) ** 2 * ell  # log of eps1 without the flatness factor
    pos("eps1", r("0.09") * k2 - le - 5)
    # everything against k^2 phi(z/4), each summand at most a tenth
    base = 2 + z * z * ell / 32 + iv.log(100) * th
    pos("types within 2", r("0.749") ** 2 / 2 * z * z * ell - iv.log(9) * th - base)
    pos("types beyond 2, sum", r("0.0019") * k2 - base)
    pos("exceptional sets", r("0.4") * k2 - 5 - iv.log(4) * th - base + 2)
    pos("types beyond R", 180 * k2 - base)
    pos("lower tail", z * z * ell / 32 - iv.log(20000) * th - 1)
    pos("large x", r("0.049") / k - r("10.8"))


def cover():
    k = mp.mpf((iv.mpf(1) / 1000).b)
    while k > mp.mpf("1e-60"):
        lo = k / mp.mpf("1.02")
        kk = iv.mpf([lo, k])
        ell = iv.log(1 / kk)
        j0 = iv.sqrt(60 * ell + 60)
        kappa_checks(ell, kk, j0 / ell, (j0 + 20) / ell)
        k = lo


class Tail:
    """The box k <= 1e-60: ell in [L, oo).  Products that grow or decay are replaced by their bound at L."""

    def run(self):
        L = 60 * iv.log(10) - 1  # slightly smaller than log(1e60)
        th = iv.mpf([0, (1 / L).b])
        j = iv.sqrt(60 * (th + th * th))
        z = j + 20 * th
        jj = 60 * (1 + th)  # J0^2/ell
        u2 = jj / 9
        u = j / 3
        z2 = jj + 40 * j + 400 * th  # z^2/ell
        kl = iv.mpf([0, (L * iv.exp(-L)).b])  # k ell, decreasing in ell
        k2 = iv.exp(2 * L) / L  # lower bound of k^-2/ell, increasing in ell
        pos("k J0", r("0.0219") - kl * j)
        pos("window", r("0.0108") - kl * z / 4 * r("1.01") - kl * kl)
        pos("gap shift", r("0.008") - r("1.003") * kl)
        ex = iv.log(600 * r("1.01") / (r("0.9") * r("3.4") * r("0.99")))
        pos("crude", -(ex * th + 1 - r("1.5") * u2 + r("1.18") * u + th / 2) - r("2e-6") * u2)
        pos("Lambda", 10 * (1 + th) - 9 + iv.log(r("0.625") / 4) * th)
        pos("H", r("10") / 3 * (1 + th) - 2 - iv.log(2 * r("2.8") / (r("0.05") * r("2.5"))) * th)
        # (z+1)^2/ell = z^2/ell + 2 z/ell + 1/ell
        pos("eps1", r("0.09") * k2 - (iv.log(2000) * th + z2 + 2 * z + th) - 5)
        base = 2 + z2 / 32 + iv.log(100) * th
        pos("types within 2", r("0.749") ** 2 / 2 * z2 - iv.log(9) * th - base)
        pos("types beyond 2, sum", r("0.0019") * k2 - base)
        pos("exceptional sets", r("0.4") * k2 - 3 - iv.log(4) * th - base)
        pos("types beyond R", 180 * k2 - base)
        pos("lower tail", z2 / 32 - iv.log(20000) * th - 1)
        pos("large x", r("0.049") * iv.exp(L) - r("10.8"))


def algebra():
    n, s, x, v = sp.symbols("N S X v", positive=True)
    m = n + 1
    a, q = sp.sqrt(n) / m * x, sp.sqrt(n) * s
    u, mu = a * q / n, sp.sqrt(n) / m
    left = m * (a**2 - (v - u) * u + mu * (q * u - a))
    bb = v * s - n * (s**2 - 1) / m
    s1 = n * s / m
    ok = sp.simplify(left - ((n + s**2) / m * x**2 - bb * x)) == 0
    ok = ok and sp.simplify(bb - (m / n * s1 * (v - s1) + n / m)) == 0
    NAMES.add("algebra")
    if not ok:
        BAD.add("algebra")


def main():
    fixed()
    cover()
    Tail().run()
    algebra()
    print(f"{len(NAMES)} conditions; " + ("ALL PROVED" if not BAD else f"FAILED: {sorted(BAD)}"))
    return int(bool(BAD))


if __name__ == "__main__":
    sys.exit(main())
