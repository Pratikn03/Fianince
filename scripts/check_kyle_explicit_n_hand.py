"""Hand constants of the growth proposition and of the accounting step, in mpmath interval arithmetic at N=10^8,
and (C8) with the true Mills ratio replaced by the two-sided bound 2/(r+sqrt(r^2+4)) <= M(r)."""

import sys

from mpmath import iv, mp

iv.dps = 30
mp.dps = 30
F = iv.mpf
bad = []


def chk(name, lhs, rhs):
    """lhs <= rhs certified."""
    ok = lhs.b <= rhs.a
    print(f"  {'ok ' if ok else 'NO '} {name}: {mp.nstr(mp.mpf(lhs.b), 8)} <= {mp.nstr(mp.mpf(rhs.a), 8)}")
    if not ok:
        bad.append(name)


def d(s):
    return F(s)


sq, ln, ex = iv.sqrt, iv.log, iv.exp
N = F(10) ** 8
L = ln(N)
rN = sq(N)
U1 = sq(2 * L + 6)
JI = U1 + sq(4 * L + d("9.7") + d("1.01") * U1)
JII = JI + d("2.6")
lam = 300 / (N + 1)
phi0 = 1 / sq(2 * iv.pi)


def phi(x):
    return phi0 * ex(-x * x / 2)


def tail(x):
    """Upper bound of int_x^oo phi."""
    return phi(x) / x


chk("j(a), a>=50", JI / rN + 2 * lam, d("0.00161"))
chk("j(a), a<50", JII / rN + 2 * lam, d("0.001885"))
chk("J-U1", d("9.4"), JI - U1)
kmax = d("110.5") / rN
chk("kappa max (equality at N=10^8)", kmax, d("0.0110500001"))
chk("4<=U_s", F(4), sq(2 * ln(1 / kmax) + 7))
chk("U_s<=sqrt(L+4)", -2 * ln(d("4.499")) + 7, F(4))
chk("T slope", d("110.5") / (2 * rN), d("0.0056"))
chk("a lambda0", d("100.5") * lam, d("0.0004"))
chk("sigma p", (sq(L + 4) + 1) / (2 * rN), d("0.0003"))
# Lemma B, second bound: xi=.0056 s+.0004, D'=8+xi; it is enough at both ends in xi (linear against convex)
for s in (0, 100):
    xi = d("0.0056") * s + d("0.0004")
    Dp = 8 + xi
    val = ex(Dp) * (Dp - 1 + Dp / 8 + F(1) / 64) + 1
    chk(f"int T e^min, s={s}", val, d("8.02") * ex(8 + d("1.2") * xi))
chk("factor", d("1.0103") * d("1.0208") * d("8.02") + d("0.0003") * d("1.149") * d("110.5"), d("8.312"))
chk("v'/v1", d("0.9797"), sq(1 - 100 / d("49.99") ** 2))
# Step 1
chk("(B1) a>=50", 2 * ln(4 * N * d("8.32") / (d("49.99") ** 2 * d("7.6"))) + d("16.002"), (JI + d("0.501")) * (JI - 2 * U1 - d("0.501")))
chk("(B1) a<50", 2 * ln(d("16.8") * N * d("110.5") ** 2 / d("7.6")) + d("36.26"), (JII + d("0.501")) * (JII - 2 * U1 - d("0.501")))
chk("(B1) a>=50 against 2L+3.32", 2 * ln(4 * d("8.32") / (d("49.99") ** 2 * d("7.6"))) + d("16.002"), d("3.32"))
chk("(B1) a<50 against 2L+56.7", 2 * ln(d("16.8") * d("110.5") ** 2 / d("7.6")) + d("36.26"), d("56.7"))
chk("jump at s=100", ln(d("4.2") / d("8.32") * d("110.5") ** 4) + d("10.2"), F(30))
# Step 2
v1 = d("4.499")
Z = d("1.004") * 2 * phi0 * ex(F(-3)) * ((d("2.4143") + (2 * sq(d("2.7") + L / 2) + d("0.71")) / v1) / U1 + d("1.4143") / v1)
chk("Z/kappa", Z, d("0.04"))
chk("ln(14.2)", ln(d("14.2")), d("2.7"))
# Step 3
Us2 = 2 * ln(1 / kmax) + 7
dl = d("0.65") * kmax * (1 + Us2 / 3)
chk("delta max against .0456", dl, d("0.0456"))
chk("mu-bar", JII / rN / d("4.499"), d("0.0005"))
chk("E1 exponent", d("0.5005") * kmax * (JII + sq(L + 4) + d("0.05")), d("0.13"))
t = sq(L)
chk("Step 3 (B) a<50", d("1.5") * L + ln(d("16.8") * d("110.5") / d("0.05")) + d("18.13"), JII * (JII - 2 * sq(L + 4)) / 2)
chk("Step 3 (B) a>=50", d("1.5") * L + ln(d("33.28") / (d("0.05") * d("49.99") ** 3)) + d("8.001"), JI * (JI - 2 * t) / 2)
chk("Step 3 (A)", ln(40 * (JII + 1) ** 2 * rN / d("4.499")), JI * (JI - 2 * sq(L + 4)) / 2)
chk("pi(p)", d("0.97"), ex(-kmax * sq(L + 4) / 2 - sq(L + 4) ** 2 / (8 * N)))
# Step 4
chk("second moment lower", d("0.9988"), 1 - 2 * (4 * phi(F(4)) + tail(F(4))))
chk("mean", d("0.65") * 4 / 3 + d("4.01") * phi0 * ex(d("-3.5")) + d("0.04"), d("0.9988"))
# Section 4
ph45 = tail(d("4.5")) * (1 - d("4.5") ** -2 + 3 * d("4.5") ** -4 - 15 * d("4.5") ** -6) - tail(F(5)) * (
    1 - F(5) ** -2 + 3 * F(5) ** -4
)  # lower bound of P(4.5<V<5)
chk("P(4.5<V<5)>=3.1e-6", d("3.1e-6"), ph45)
chk("last term", phi(d("4.5")) / 4 * d("0.001885"), d("0.005") * d("3.1e-6"))
chk("D>1.9", d("1.9"), d("4.5") * (sq(d("24.25")) - d("4.5")))
chk("(iii)", d("0.0027") / 4 * 4, d("0.00398"))
chk("8e^-8", 8 * ex(F(-8)), d("0.0027"))
chk("(iv)", 8 * tail(d("100.5")) / phi(F(100)), d("2e-12"))
# (C8), Mills ratio bounded below by 2/(r+sqrt(r^2+4))
n = 20000
low = {}
for nm, cap, th in (("v1>=45", d("0.01105"), F(1) / 900), ("v1<45", d("0.0045"), d("0.01112"))):
    best = mp.inf
    for m in range(n):
        r = F([mp.mpf(8 * m) / n, mp.mpf(8 * (m + 1)) / n])
        k = F(min(cap.b, ex((7 - r * r) / 2).b))
        M = 2 / (r + sq(r * r + 4))
        de = d("0.65") * k * (1 + r * r / 3)
        e1 = (d("1.0003") + d("1.14") * d("0.5005") * k * (r**4 + 4 * r**2 + 8) / (r**3 + 3 * (r + M))) * (d("1.00001") + d("1.15") * de**2)
        c = d("1.3") - 3 * (F(2) / 3 * d("0.5005") * e1 + d("4.04") * th)
        g = c * (1 + r * r / 3) * (r + M) - 4 * de * (d("0.65") + d("0.04984") * r * r) * (r + 2 * de) ** 2
        best = min(best, g.a)
    low[nm] = best
    chk(f"(C8) {nm}", d("0.12"), F(best))
print("FAILED:", bad if bad else "none")
sys.exit(1 if bad else 0)
