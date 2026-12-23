"""Orders with upward jumps, N >= 10^8 (Technical Appendix, sec. kyle_pm_explicit): the constants that differ from class (C).

1. Hand constants of the growth step and of the accounting step, at N = 10^8 (mpmath interval arithmetic).
2. (C1)-(C8) with the larger omega = .00191 v (v < 50), .00164 v (v >= 50): the interval program check_kyle_explicit_n.py
   run with these two numbers.
3. (C1)-(C7) with the larger omega: the exact program check_kyle_explicit_n_exact.py run with these two numbers.
Both programs must be in the same folder. Usage: python check_kyle_explicit_jumps.py [--no-exact | --control]
--no-exact skips part 3 (about 13 s). --control: the class (C) omega and the damaged inputs must be rejected.
"""

import sys

import check_kyle_explicit_n as interval
from mpmath import iv, mp

LOW, HIGH = (1910, 1640)  # omega/v in 1/10^6 below and above v = 50
OLD_LOW, OLD_HIGH = (1885, 1610)  # class (C)
iv.dps = 30
F = iv.mpf


def hand(low, high, quiet=False):
    """All left sides are nonincreasing in N, so N = 10^8 is the worst case. Returns the names of the failed checks."""
    bad = []

    def chk(name, lhs, rhs):
        good = lhs.b <= rhs.a
        if not quiet:
            print(f"  {'ok' if good else 'NO'} {name}: {mp.nstr(mp.mpf(lhs.b), 9)} <= {mp.nstr(mp.mpf(rhs.a), 9)}")
        if not good:
            bad.append(name)

    def jump(a):
        """(M(1+1/a))^(1/N)-1"""
        return iv.exp(iv.log(m * (1 + 1 / a)) / n) - 1

    def phi(x):
        return iv.exp(-x * x / 2) / iv.sqrt(2 * iv.pi)

    n, b = F(10) ** 8, F("100.5")
    m, root, log = n + 1, iv.sqrt(n), iv.log(n)
    u1 = iv.sqrt(2 * log + 6)
    big = u1 + iv.sqrt(4 * log + F("9.7") + F("1.01") * u1)
    j_hi, j_lo = big / root + 600 / m, (big + F("2.6")) / root + 600 / m
    a0, a1 = F("4.5"), F(50)
    om_lo, om_hi = F(low) / 10**6, F(high) / 10**6
    chk("e_N(4.5)", jump(a0), F("1.87e-7"))
    chk("first round, y <= 293", (100 + 2 * (b - a0) + j_lo) * (1 + jump(a0)), F(293))
    chk("j_1 = j + 293 e_N", j_lo + 293 * jump(a0), F("0.00193"))
    chk("a < 50: j_2 <= omega/a", j_lo + (2 * b - a0 + 5 / a0 + F("0.0019")) * jump(a0), om_lo)
    chk("a >= 50: j_2 <= omega/a", j_hi + (2 * b - a1 + 5 / a1 + F("0.0019")) * jump(a1), om_hi)
    chk("D >= 5: loss bracket", F("0.75") - 5 * (F("0.25") - F(7) / 81), F(0))
    chk("omega <= .17", om_hi * b, F("0.17"))
    lower = phi(a0) / a0 * (1 - a0**-2 + 3 * a0**-4 - 15 * a0**-6) - phi(F(5)) / 5 * (1 - F(5) ** -2 + 3 * F(5) ** -4)
    chk("P(4.5<V<5) >= 3.1e-6", F("3.1e-6"), lower)
    chk("payment at 4.5", phi(a0) / 4 * F("0.00193"), F("0.005") * F("3.1e-6"))
    chk("payment at c_0 > 4.5", F("0.125") * 101 * F("0.002"), F("0.9"))
    chk("W_J >= .9 D for D <= .17", F("0.9") * (1 + F("0.17") / 2), F(1))
    chk("D > 1.9 in (iii)", F("1.9"), a0 * (iv.sqrt(F("24.25")) - a0))
    chk("loss in (iii)", 8 * iv.exp(F(-8)), F("0.0027"))
    chk("gain in (iii)", F("0.00398"), F("0.004") * (1 - iv.exp(F(-6))))
    return bad


def exact_run():
    """The exact program with the two values of omega replaced; it raises KeyError if its own values have changed."""
    import check_kyle_explicit_n_exact as exact

    r = exact.R
    new = {r(OLD_LOW, 10**6): r(LOW, 10**6), r(OLD_HIGH, 10**6): r(HIGH, 10**6)}
    plain, used = exact.loss_forms, set()

    def with_new_omega(half, om, bound):
        used.add(om)
        return plain(half, new[om], bound)

    exact.loss_forms = with_new_omega
    return bool(exact.main()) and used == set(new)


def main():
    if (interval.OM_LOW, interval.OM_HIGH) != (OLD_LOW, OLD_HIGH):
        print("check_kyle_explicit_n.py has other values of omega than expected")
        return False
    interval.OM_LOW, interval.OM_HIGH = LOW, HIGH
    if "--control" in sys.argv:
        failed = hand(OLD_LOW, OLD_HIGH, quiet=True)
        print("class (C) omega rejected by:", failed)
        return len(failed) == 2 and interval.control()
    print("Hand constants at N = 10^8")
    ok = not hand(LOW, HIGH)
    print("Interval arithmetic, larger omega")
    ok &= interval.run()
    if "--no-exact" not in sys.argv:
        print("Exact arithmetic, larger omega")
        ok &= exact_run()
    print("ALL PASSED" if ok else "FAILURE")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
