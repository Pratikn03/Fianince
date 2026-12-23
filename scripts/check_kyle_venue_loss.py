"""Interval check of the constants in the subsection on revenue and loss.

mpmath.iv arithmetic (outward rounded, 40 digits). The normal distribution
function is an alternating Taylor series with an explicit remainder.  Every
check is a strict inequality between intervals; the negative controls are false
statements that must be rejected.  Run time: a few seconds.
"""

import sys

from mpmath import iv, mp

mp.dps = 40
iv.dps = 40
FAILED = []
COUNT = 0


def q(text):
    """Interval enclosing a decimal written as a string."""
    return iv.mpf(text)


def lt(x, y):
    """True only if every point of x is below every point of y."""
    return iv.mpf(x).b < iv.mpf(y).a


def check(name, ok):
    global COUNT
    COUNT += 1
    if not ok:
        FAILED.append(name)
    print(("ok    " if ok else "FAIL  ") + name)


def reject(name, ok):
    check("rejects false statement: " + name, not ok)


def phi(z):
    return iv.exp(-z * z / 2) / iv.sqrt(2 * iv.pi)


def half_mass(z):
    """int_0^z phi for a thin interval 0 <= z <= 4: alternating series.

    The terms t_k = z^(2k+1)/(2^k k! (2k+1)) decrease once 2(k+1) > z^2, so the
    first omitted term bounds the error."""
    assert 0 <= z.a and z.b <= 4
    total, power = iv.mpf(0), z
    for k in range(120):
        term = power / (2 * k + 1)
        total += term if k % 2 == 0 else -term
        power = power * z * z / (2 * (k + 1))
    err = (power / 241).b
    return (total + iv.mpf([-err, err])) / iv.sqrt(2 * iv.pi)


def upper_tail(z):
    return iv.mpf(1) / 2 - half_mass(z)


def kappa(z):
    return 2 * half_mass(z)


def psi(z):
    return phi(z) - z * upper_tail(z)


def big_u(z):
    return iv.sqrt(2 * z * psi(z))


B0 = iv.sqrt(iv.sqrt(iv.mpf(3)))
CP = iv.sqrt(2 / iv.pi)


def beta(n):
    return B0 / iv.sqrt(iv.mpf(n))


def d_upper(n, z):
    b = beta(n)
    val = (b + iv.sqrt(b * b + 4 * big_u(z) ** 2)) / 2
    return iv.mpf(min(val.b, iv.mpf("0.5").b))


def gap_bound(n, z):
    d = d_upper(n, z)
    return d / iv.sqrt(iv.mpf(n)) * iv.sqrt(1 + 32 * d * d / (27 * z * z))


def constant_works(c):
    """The two-line argument for Delta_N <= c/sqrt(N)."""
    cc = q(c)
    rhs = iv.mpf(1) / 4 + 64 / (27 * iv.pi) * (cc / (cc - B0)) ** 2
    return lt(B0, cc) and lt(rhs, cc * cc)


def cover(c, cells=400):
    """Independent check of Delta_N <= c/sqrt(N) for all z in (0, oo), N >= 1.

    Let alpha=sqrt(N D). If alpha <= c nothing is to prove. Otherwise
    D(1-b/c) < D-b*sqrt(D/N) <= U(z)^2, so D <= min(1/4, c U^2/(c-b)), and
    N nu^2 <= D + (32/27)(D/z)^2, where U^2/z = 2 psi(z), psi decreasing.
    [0, z1]: cells, the lowest one including z=0.  [z1, oo): D <= 1/4."""
    cc = q(c)
    z1 = iv.mpf(1) / 4
    fac = cc / (cc - B0)
    ok = lt(iv.mpf(1) / 4 + iv.mpf(32) / 27 / (16 * z1 * z1), cc * cc)
    reached = iv.mpf(0)
    for k in range(cells):
        lo, hi = iv.mpf(k) / (4 * cells), iv.mpf(k + 1) / (4 * cells)
        if not (lo.a <= reached.b and lo.b <= hi.a):
            return False
        ratio = fac * 2 * psi(lo)
        dd = min((ratio * hi).b, iv.mpf("0.25").b)
        rr = ratio.b
        ok = ok and lt(iv.mpf(dd) + iv.mpf(32) / 27 * iv.mpf(rr) ** 2, cc * cc)
        reached = hi
    return ok and reached.b >= z1.a


TABLE = {
    "0.2": ("0.106", "0.0266", "0.00781", "0.00242", "0.000758"),
    "0.4": ("0.0845", "0.0226", "0.00677", "0.00211", "0.000662"),
    "0.57": ("0.0692", "0.0201", "0.00605", "0.00189", "0.000594"),
    "1": ("0.0541", "0.0150", "0.00456", "0.00143", "0.000448"),
}
MBARS = (("0.2", "57.2"), ("0.4", "30.6"), ("0.57", "22.6"), ("1", "14.4"), ("0.333333", "36.0"))


def mbar_below(z, m):
    """root of z M^4 = 4*48^(1/4)*(M+15^(1/6))^3 is below m."""
    zz, mm = q(z), q(m)
    c6 = iv.exp(iv.log(iv.mpf(15)) / 6)
    k = 4 * iv.sqrt(iv.sqrt(iv.mpf(48)))
    return lt(k * (mm + c6) ** 3, zz * mm**4)


def pricing_gap(n, z, m):
    """(earlier bound, new bound) for w - kappa(z); m is an upper bound of Mbar."""
    c = iv.mpf(max((q("6.47") * iv.exp(q("0.6221") * z * z)).b, (q("5.02") * iv.exp(q("1.7607") * z * z)).b))
    new = B0 * m / (2 * n) + c * m * m / (2 * iv.sqrt(iv.pi) * iv.mpf(n) ** 2)
    k = kappa(z)
    b = beta(n)
    # the last term of the earlier bound is dropped, which only lowers it
    s = (b + iv.sqrt(b * b + 4 * k)) / 2
    return s * s - k, new


def main():
    check("3^(1/4) < 1.3161", lt(B0, q("1.3161")))
    rhs = iv.mpf(1) / 4 + 64 / (27 * iv.pi) * (q("2.21") / (q("2.21") - B0)) ** 2
    check("1/4+(64/27pi)(2.21/(2.21-b))^2 < 4.863 < 2.21^2", lt(rhs, q("4.863")) and lt(q("4.863"), q("2.21") ** 2))
    check("constant 2.21 (two-line argument)", constant_works("2.21"))
    check("constant 2.21 (cover of all fees z in (0,oo))", cover("2.21"))
    reject("constant 2.19 by the two-line argument", constant_works("2.19"))
    reject("constant 2.0 by the cover", cover("2.0"))
    check("0.450^2 + 64/(27 pi) < 0.958 < 1", lt(q("0.450") ** 2 + 64 / (27 * iv.pi), q("0.958")))
    reject("0.450^2 + 64/(27 pi) < 0.95", lt(q("0.450") ** 2 + 64 / (27 * iv.pi), q("0.95")))
    for z, row in TABLE.items():
        for n, val in zip((10**2, 10**3, 10**4, 10**5, 10**6), row, strict=True):
            check(f"l-R <= {val} at z={z}, N>={n}", lt(gap_bound(n, q(z)), q(val)))
    reject("l-R <= 0.0060 at z=0.4, N=10^4 from this bound", lt(gap_bound(10**4, q("0.4")), q("0.0060")))
    ratios = []
    for z in ("0.2", "0.4", "0.57", "1"):
        zz = q(z)
        mb = (1 + iv.sqrt(1 + 4 * iv.sqrt(iv.mpf(3)) * zz)) / (2 * zz)
        nb = iv.sqrt(mb * (mb + iv.sqrt(iv.mpf(3))) / 2)
        ratios.append(nb / (100 * gap_bound(10**4, zz)))
        print(f"      nbar/(sqrt N * bound) at N=10^4, z={z}: {float(ratios[-1].mid):.3f}")
    check("these four ratios are between 4 and 6.6", all(lt(4, r) and lt(r, q("6.6")) for r in ratios))
    for z, m in MBARS:
        check(f"Mbar({z}) < {m}", mbar_below(z, m))
    reject("Mbar(0.4) < 26", mbar_below("0.4", "26"))
    for z, new, old in (
        ("0.2", "0.00383", "0.0053"),
        ("0.4", "0.00204", "0.0074"),
        ("0.57", "0.00151", "0.0087"),
        ("1", "0.000967", "0.0109"),
    ):
        lo, hi = pricing_gap(10**4, q(z), q(dict(MBARS)[z]))
        check(f"w-kappa <= {new} at z={z}, N=10^4; earlier bound > {old}", lt(hi, q(new)) and lt(q(old), lo))
    check(
        "Mbar(1/3)^2/(2N) < 2.21/sqrt(N) from N=86000 on, not at 85000",
        lt(648 / iv.sqrt(iv.mpf(86000)), q("2.21")) and lt(q("2.21"), 648 / iv.sqrt(iv.mpf(85000))),
    )
    third = iv.mpf(1) / 3
    check("0.3343 > 1/3", lt(third, q("0.3343")))
    check("U(0.3343) < 0.412", lt(big_u(q("0.3343")), q("0.412")))
    check("U(0.9792) < 0.412", lt(big_u(q("0.9792")), q("0.412")))
    reject("U(0.34) < 0.412", lt(big_u(q("0.34")), q("0.412")))
    check("U(0.441), U(0.812) < 0.43727", lt(big_u(q("0.441")), q("0.43727")) and lt(big_u(q("0.812")), q("0.43727")))
    check(
        "kappa at 0.3343, 0.9792, 0.441, 0.812",
        lt(q("0.2618"), kappa(q("0.3343")))
        and lt(kappa(q("0.9792")), q("0.6726"))
        and lt(q("0.340"), kappa(q("0.441")))
        and lt(kappa(q("0.812")), q("0.584")),
    )
    d1 = phi(q("0.612")) - 2 * q("0.612") * upper_tail(q("0.612"))
    d2 = phi(q("0.613")) - 2 * q("0.613") * upper_tail(q("0.613"))
    check("(U^2)'/2 changes sign in (0.612, 0.613)", lt(0, d1) and lt(d2, 0))
    tops = [2 * (q("0.612") + iv.mpf(k + 1) / 10**5) * psi(q("0.612") + iv.mpf(k) / 10**5) for k in range(100)]
    check("max U < 0.450 (100 cells of (0.612,0.613))", all(lt(x, q("0.450") ** 2) for x in tops))
    reject("max U < 0.449", all(lt(x, q("0.449") ** 2) for x in tops))
    # Corollary for a given N. m_N(2/5) is evaluated here; the entries for
    # N >= 10^5 are quoted from the earlier corollary on revenue at a given N.
    cm = iv.sqrt(iv.pi / (2 * iv.exp(iv.mpf(1))))
    low = {10**3: "0.1995", 10**4: "0.2127", 10**5: "0.3027", 10**6: "0.3372", 10**7: "0.3484", 10**8: "0.3520"}
    for n in (10**3, 10**4):
        s = (beta(n) + iv.sqrt(beta(n) ** 2 + 4 * CP * q("0.4"))) / 2
        check(f"m_N(2/5) > {low[n]} at N={n}", lt(q(low[n]), q("0.4") * (cm / s - CP)))
    ends = {10**5: ("0.132", "1.492"), 10**6: ("0.178", "1.335"), 10**7: ("0.196", "1.284"), 10**8: ("0.202", "1.267")}
    for n, (z1, z2) in ends.items():
        check(
            f"interval ({z1},{z2}) at N={n}",
            lt(big_u(q(z1)) + beta(n), q(low[n])) and lt(big_u(q(z2)) + beta(n), q(low[n])),
        )
    check("upper end 1.930 at N=10^4", lt(big_u(q("1.930")) + beta(10**4), q(low[10**4])))
    for n, z1 in ((10**3, "0.0414"), (10**4, "0.0559")):
        r = q(low[n])
        w0 = (1 - iv.sqrt(1 - 4 * r * r)) / 2
        check(f"lower end {z1} at N={n}", lt(CP * q(z1), w0 - beta(n) * iv.sqrt(w0)))
    k = kappa(q("2.039"))
    check("upper end 2.039 at N=10^3", lt(k * (1 - k), q("0.1995") ** 2))
    reject("lower end 0.140 at N=10^5", lt(big_u(q("0.140")) + beta(10**5), q(low[10**5])))
    print(f"{COUNT} checks, {len(FAILED)} failed")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
