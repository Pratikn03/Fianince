"""Constants of Technical Appendix sec:kyle_no_jump: no jump of a monotone aggregate order at |v| <= 5 for N >= 10^7 and
at |v| <= 100.5 for N >= 10^8. No fee, pure strategies.

Every accepted inequality is a statement in outward-rounded interval arithmetic (mpmath.iv, 30 digits).
A cover of an interval is a list of cells whose common end points are the same numbers; the program builds them
from one list of nodes and checks the first and the last node, so the cells cover the interval.
Usage: python check_kyle_no_jump.py [--control]    --control: damaged inputs must be rejected.
"""

import itertools
import sys

from mpmath import iv, mp

iv.dps = 30
mp.dps = 30
F = iv.mpf
CAP = "0.025"  # upper bound of k
LOG = []


def chk(name, lhs, rhs):
    """lhs < rhs for all values in the two intervals."""
    good = bool(F(lhs).b < F(rhs).a)
    LOG.append((name, good, mp.nstr(mp.mpf(F(lhs).b), 8), mp.nstr(mp.mpf(F(rhs).a), 8)))
    return good


def report(show):
    for name, good, a, b in LOG:
        if show or not good:
            print(f"  {'ok' if good else 'NO'} {name}: {a} < {b}")
    bad = [r[0] for r in LOG if not r[1]]
    LOG.clear()
    return bad


def cells(a, b, n):
    """n cells with common nodes from a to b (decimal strings)."""
    lo, hi = mp.mpf(a), mp.mpf(b)
    nodes = [lo + (hi - lo) * j / n for j in range(n + 1)]
    nodes[0], nodes[-1] = F(a).a, F(b).b
    assert nodes[0] <= F(a).a and nodes[-1] >= F(b).b and all(s < t for s, t in itertools.pairwise(nodes))
    return [iv.mpf([s, t]) for s, t in itertools.pairwise(nodes)]


def worst(name, pairs, cap):
    """All cells lhs < rhs; the log shows the cell with the smallest margin."""
    margin, keep, good = None, None, True
    for lhs, rhs in pairs:
        m = F(rhs).a - F(lhs).b
        good &= bool(m > 0)
        if margin is None or m < margin:
            margin, keep = m, (lhs, rhs)
    LOG.append(
        (
            f"{name} [{len(pairs)} cells, {cap}]",
            good,
            mp.nstr(mp.mpf(F(keep[0]).b), 8),
            mp.nstr(mp.mpf(F(keep[1]).a), 8),
        )
    )


def phi(x):
    return iv.exp(-(F(x) ** 2) / 2) / iv.sqrt(2 * iv.pi)


def u_two(lam):
    return iv.sqrt(4 * lam + 16)


def jay(lam, cut=0):
    u = u_two(lam)
    return u + iv.sqrt(u * u + 4 * lam + 49 + F("1.01") * u) - cut


def barrier(cap, cut):
    """The constants of the barrier proposition. The variable t = 1/sqrt(Lambda) in [0, .33] covers Lambda >= 9.21."""
    chk("Lambda >= 9.21 gives t <= .33", 1 / iv.sqrt(F("9.21")), F("0.33"))
    chk("sigma <= 10^-4 gives Lambda >= 9.21", F("9.21"), iv.log(F(10) ** 4))
    chk("J sigma <= .0025 at sigma = 10^-4", jay(iv.log(F(10) ** 4)) / 10**4, F("0.0025"))
    chk("Step 1, ln(1.9 U) >= 1.9", F("1.9"), iv.log(F("1.9") * F("3.66")))
    chk("Step 1, U_s >= 3.66", F("3.66") ** 2, 2 * iv.log(1 / F(cap)) + 7)
    u = F("3.66")
    left = iv.log(F("1.001") * (4 * u + 1) ** 2 / (F("0.05") * u)) + F("0.011") * (4 * u + 1)
    chk("Step 1, types (A) at U = 3.66", left, 4 * u * u - F("0.501") * u - F("0.126"))
    lines, pairs_b, pairs_a, pairs_u, pairs_z, pairs_j = [], [], [], [], [], []
    ln5 = iv.log(F(5))
    for t in cells("0", "0.33", 6000):
        t2 = t * t
        u2 = iv.sqrt(4 + 16 * t2)  # U_2/sqrt(Lambda)
        v2 = iv.sqrt(8 + 65 * t2 + F("1.01") * t * u2)
        j = u2 + v2 - cut * t
        us = iv.sqrt(2 + (2 * ln5 + 7) * t2)
        # (J+.501)(J-2U_2-.501) >= 4 Lambda + 48.4, divided by Lambda; J1 is an identity up to the constant
        lines.append(
            (4 + F("48.4") * t2, j * j - 2 * u2 * j - F("1.002") * t * u2 - F("0.252") * t2) if cut else (F(0), F(1))
        )
        half = j * j / 2 - j * us
        pairs_b.append((3 + (F("26.1") + ln5 + iv.log(F(25))) * t2, half))
        tl = (
            -(t2 * iv.log(t)) if t.a > 0 else iv.mpf([0, (-(F(t.b) ** 2) * iv.log(F(t.b))).b])
        )  # t^2 ln(1/t) increases on (0,.6)
        big = 2 * (tl + t2 * iv.log(j + t)) + F("0.011") * (j * t + t2)
        pairs_a.append((big + t2 * iv.log(F("1.001") * 5 * 50) + 1, half))
        pairs_u.append((us, u2))
        pairs_z.append(
            (
                257 * t / u2 + 2 * iv.sqrt(1 + F("2.5") * t2) / u2 + F("1.42"),
                iv.exp(F(8)) * iv.sqrt(2 * iv.pi) / (100 * F("1.65")),
            )
        )
        # (d+1/2) J'(Lambda) <= 14
        pairs_j.append(((u2 + v2 + F("0.56") * t) * (2 / u2 + (8 + F("2.02") * t / u2) / (2 * v2)), F(14)))
    if cut:
        worst("Step 1, (J1)", lines, "all Lambda >= 9.21")
    else:
        chk("Step 1, (J1): 48.4 + .251 + (1.002-1.01) U_2 <= 49", F("48.4") + F("0.252"), F(49))
    worst("Step 3(d), types (B)", pairs_b, "all Lambda >= 9.21")
    worst("Step 3(d), types (A)", pairs_a, "all Lambda >= 9.21")
    worst("U_s <= U_2", pairs_u, "all Lambda >= 9.21")
    worst("Step 2, bracket", pairs_z, "all Lambda >= 9.21")
    worst("(d+1/2) J' <= 14", pairs_j, "all Lambda >= 9.21")
    worst("J >= 2.4 U_2", [(F("2.4"), (u + iv.sqrt(2 * u * u)) / u) for u in [F(8)]], "from 4 Lambda + 49 >= U_2^2")
    chk("theta' J^2 <= .011, sigma >= 1/40000", jay(iv.log(F(40000))) ** 2 / 40000, F("0.011"))
    # Step 3(c)
    pairs, kc = [], F(cap)
    for r in cells("0", "9", 9000):
        top = iv.exp((7 - F(r.a) ** 2) / 2)
        k = kc if top.b >= kc.a else F(top.b)
        x = iv.sqrt(5 * iv.log(1 / k) + 40)
        e = F("0.6") * (1 + r * r / 3)
        delta = e * k
        nbar = delta + F("0.003")
        c = F("1.2") - F("0.0122") - F("0.6") * iv.exp(F("0.3") * k * (x + nbar)) * (1 + nbar**2)
        gain = c * (1 + r * r / 3) * (r + 1 / (r + 1))
        top_r = 2 * (r + 2 * delta) * e - F("0.2") * r**3
        loss = F(max(top_r.b, 0)) * (1 - iv.exp(-2 * delta * (r + delta)))
        pairs.append((F("0.12") + loss, gain))
    worst("Step 3(c)", pairs, f"0 <= r <= 9, k <= {cap}")
    ls = iv.log(1 / kc)
    x = iv.sqrt(5 * ls + 40)
    chk("eps <= .003", F("0.00202") * kc * x * x, F("0.003"))
    r2 = 2 * ls + 7
    dmax = F("0.6") * kc * (1 + r2 / 3)
    chk("delta <= .09", dmax, F("0.09"))
    chk("Step 3(a), E_1", iv.exp(F("0.3") * kc * (x + F("0.1"))), F("1.07"))
    chk("Step 3(a), coefficient of r^2", F("0.0202") + F("0.1") * F("1.07"), F("0.2"))
    # k^{1/2} e^{-16.5}(.6 X^2+2 delta (X+1)) is largest at the cap up to the factor below
    chk("Step 3(c), tails", iv.exp(F("-16.5")) * (F("0.6") * (5 * 2 / iv.exp(F(1)) + 40) + 200), F("0.0001"))
    # pi(p) = exp(-mu_1 p - ...) with mu_1 <= .00625, mu_1 >= -106 sigma, |p| <= U_s + .09; largest at sigma = 10^-4
    reach = iv.sqrt(2 * iv.log(F(10) ** 4) + 2 * ln5 + 7) + F("0.09")
    chk("Step 3, 106 sigma (U_s + .09) <= .058", F("0.0106") * reach, F("0.058"))
    chk("Step 3, pi(p) >= .9", F("0.9"), iv.exp(F("-0.058") - (reach / 10**4) ** 2))
    chk("Step 3, sum", F("0.06"), F("0.9") * (F("0.12") - F("0.0001")))
    us = iv.sqrt(r2)
    m2 = 1 - 2 * (us * phi(us) + phi(us) / us)
    chk("Step 4, second moment", F("0.9974"), m2)
    chk("Step 4", F("0.8") + F("4.1") * phi(0) * iv.exp(F("-3.5")) + F("0.05"), F("0.9974"))
    chk("Step 4, H(0)", phi(0) * F("0.6") * kc * F(5) / 3, F("0.49"))
    chk("Step 4, H(U_s)", F("0.8") * kc * us, F("0.9"))
    chk("types (B): 212*106.01+3 <= e^10.1", F(212) * F("106.01") + 3, iv.exp(F("10.1")))


def pooled(name, n, smax, wmax, len_, cost, small):
    """Upper against lower bound of f(t_1); cost = -ln(phi(w)^2/n(y)^2)."""
    n = F(n)
    root, big = iv.sqrt(n), n + 1
    base = iv.log(2 * F(len_)) + 1 + iv.log(F(12) * F("1.1")) + 4 * iv.log(40000 * n) + F(cost) + iv.log(2 * iv.pi)
    ok = True
    for tag, lam, t1 in (
        ("a >= sqrt N", iv.log(1000 * root), F(smax) * root + 1),
        ("a < sqrt N", iv.log(1000 * n), 2 * root),
    ):
        d = jay(lam) + F("0.06")
        logp = iv.log(4 * iv.log(F("3.6") * 40000 * n) + 2 * F(wmax) ** 2 + 2 * (d + 3) ** 2) / 2
        rhs = base + logp + (d + F("0.5")) ** 2
        beta = big / t1
        lhs = F(min((beta**2 / 2 - F(1) / 8).a, (big / 4).a))
        ok &= chk(f"{name}, {tag}", rhs, lhs)
        chk(f"{name}, {tag}: growth in N", F(4 + 1 + 28), lhs)
    chk(f"{name}: k <= {small}", (F(smax) * root + 1) / n, F(small))
    chk(f"{name}: (S+...)<=.03", (F(smax) * root + 40) / n, F("0.03"))
    return ok


def main_constants(n0, n1):
    """n0: range of the first part (10^7), n1: of the second (10^8)."""
    a, b = F(n0), F(n1)
    r0, r1 = iv.sqrt(a), iv.sqrt(b)
    chk("growth from v_0: sigma <= 10^-4", 1 / (4 * r0), F("0.0001"))
    chk("growth from v_0: .05+J/sqrt N <= .06", F("0.05") + jay(iv.log(4 * r0)) / r0, F("0.06"))
    # |v_0| < 7
    x7 = iv.sqrt(iv.sqrt(3 * phi(7) / 7)) / phi(1)
    chk("X' <= .0059", x7, F("0.0059"))
    b1 = iv.sqrt(iv.sqrt(F(3)) / phi(1))
    chk("int_0^1 B <= 2.68", b1, F("2.68"))
    rise = F("0.299") ** 2 / (2 * F("2.681"))
    chk("S(a_1)-S(a_0) >= .0166", F("0.0166"), rise)
    ratio = iv.log((F("0.06") + 4) / F("0.0166"))
    chk("log of the ratio <= 5.51", ratio, F("5.51"))
    chk("contradiction for v_0 <= -7", F("5.51") * F("0.0060"), F("0.399") ** 2 / 2)
    chk("a_0: u B is small", (21 * F("0.0059")) * (21 * F("2.68")) / a, F("0.0001"))
    # leap at the first part, v_0 >= -7
    s0 = 4 * F("12.01") + F("0.06")
    chk("S <= 48.1", s0, F("48.11"))
    pooled("part 1", n0, "48.11", "7.1", "12.01", F("7.1") ** 2, CAP)
    # energy at c = 5
    e5 = phi(5) / 5
    chk("factor 1.0833 in the crude bound", F(1000001) / 4000000 * iv.exp(F("0.08")), F("0.271"))
    crude = F("0.271") * (F("2.01") ** 2 + 1)
    chk("crude, D >= 0", crude, F("1.37"))
    chk("crude, D < 0 (maximum of a parabola)", crude + (F("0.271") * F("4.02") - 1) ** 2 / (4 * F("0.229")), F("1.39"))
    chk("d + lambda <= .01 (c <= 5)", 5 * F("48.2") * iv.log(12 * (a + 1) / F("48.2")) / a + 25 / a, F("0.01"))
    chk("first cut: loss <= 30", F("2.6") + 3 * (F("48.11") / 5 - 1) + F("1.39"), F(30))
    chk("other side not started", F("0.271") * (F("27.01") ** 2 + 1), F(200))
    chk("|v_0| < 1", 230 * e5, F(7) / 80 * phi(1))
    chk("E over |V|<=5, N >= 10^7", 20 * 2 * (F("2.6") + 3 * (F("24.07") / 5 - 1) + F("1.39")) * e5, F("0.0002"))
    # second part
    chk("y <= 214.1", F("22.07") + 2 * 96 + F("0.0019"), F("214.1"))
    phase = F("8.83") + 34 + 1
    chk(
        "n^2 <= e^43.9 phi(w)^2",
        2 * iv.log(phi(0) * (201 * iv.exp(F(17)) + F("0.4"))) + F("0.001") - 2 * iv.log(phi(0)),
        2 * iv.log(F(201)) + 34 + F("0.01"),
    )
    chk("cost", 2 * iv.log(F(201)) + 34 + F("0.02") - F("1.8"), phase)
    pooled("part 2", n1, "214.1", "100.6", "101.6", phase, CAP)
    chk("sqrt N (y-S) <= .4", 215 * iv.log((b + 1) * F("101.5") / 215) / r1, F("0.4"))
    chk("types below w-h: (l1) <= 12.6", 2 + F("0.4") + F("10.125") + 2 * 101 * 300 / b, F("12.6"))
    chk(
        "d + lambda <= .01 (c <= 100.5)",
        F("100.5") * 215 * iv.log((b + 1) * F("101.5") / 215) / b + F("100.5") ** 2 / b,
        F("0.01"),
    )
    lossc = F("3.25") + 3 * (F("14.08") / 5 + 1) + F("1.39")
    chk("loss per side <= 17.1", lossc, F("17.1"))
    chk("flat stretch: measures", F("100.5") * F("10.5") / r1, F("0.106"))
    chk("flat stretch: gain", 2 * F("17.1"), 36 * (iv.exp(F(2)) - 1))
    chk("F >= 36, y <= v", F(36), F("0.45") * 81)
    chk("F >= 36, D >= 4/5", F(36), 90 - F("4.89"))
    chk("r <= 4.89 for D <= 7", F("0.671") + F("3.994") * F("1.04") + F("0.001") + 6 * F("6.2") / 625, F("4.89"))
    chk("F >= 36, v < 5", F(36), F(49) ** 2 / 20)
    chk(
        "D < 1/20: 34.2 phi(b)/b against the gain",
        F("34.2") / F("100.5") * iv.exp(-(F("100.5") ** 2 - 100**2) / 2),
        F(2) / 10**12,
    )
    chk(
        "last bound, exponent",
        (iv.log(20 * 2 * (F("0.05") + F("1.39")) * phi(0) / 100) - 5000) / iv.log(F(10)),
        F(-2171),
    )


def run(cap=CAP, cut=0, n0="1e7", n1="1e8", show=True):
    barrier(cap, cut)
    main_constants(n0, n1)
    return report(show)


def main():
    if "--control" in sys.argv:
        tests = {
            "k <= .05": {"cap": "0.05"},
            "J smaller by 3": {"cut": 3},
            "N0 = 10^6": {"n0": "1e6"},
            "N1 = 10^7": {"n1": "1e7"},
        }
        ok = True
        for name, kw in tests.items():
            bad = run(show=False, **kw)
            print(f"control {name}: rejected by {len(bad)} checks")
            ok &= bool(bad)
        print("CONTROLS REJECTED" if ok else "CONTROL FAILURE")
        return ok
    bad = run()
    print("ALL PASSED" if not bad else f"FAILURE: {bad}")
    return not bad


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
