"""Checks for Proposition A (richness from primitive conditions).

Finite public sigma-field with n atoms of positive P_tau-probability.
Bounded signals = vectors s in R^n.  Linear functionals (all under P_tau):
  a0(s) = E[s * rho0_tilde]   (baseline marginal profit, change of measure absorbed)
  a1(s) = E[s * rho_tau]      (post-intervention marginal profit)
  m(s)  = E[s * eta]          (netted marginal fee, eta = E[tau'(u0)|H])
Claims checked:
 (1) IVT construction: for gbar < gstar = min(ess sup rho, ess sup(-rho)), a nonnegative
     (resp. nonpositive) signal with a1(s) = gbar * E|s| exists (exact (R)).
 (2) H2 system {a0 <= 0, a1 > 0, a1 - m > 0} is solvable iff NOT exists
     (l0>=0, l1>=0, l2>=0, (l1,l2)!=0) with (l1+l2) rho - l2 eta = l0 rho0_tilde a.s.
     Solvability tested by LP; certificate tested by LP; they must be complementary.
 (3) Dilution: with n >= 4 a z in the common kernel with E|z|>0 exists, and s + lam z
     keeps (a0,a1,m) and drives a1/E|.| below any gbar.
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261218)


def E(p, x):
    return float(np.dot(p, x))


def ivt_exact(p, rho, gbar, sigma):
    r = sigma * rho
    A1 = (r > gbar).astype(float)
    A2 = (r < 0).astype(float)
    assert A1 @ p > 0 and A2 @ p > 0
    ratio = lambda lam: E(p, (lam * A1 + (1 - lam) * A2) * r) / E(p, lam * A1 + (1 - lam) * A2)
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if ratio(mid) < gbar:
            lo = mid
        else:
            hi = mid
    lam = 0.5 * (lo + hi)
    s = sigma * (lam * A1 + (1 - lam) * A2)
    return s


def h2_solvable(p, r0, r1, eta):
    # maximise t s.t. a0(s) <= 0, a1(s) >= t, a1(s)-m(s) >= t, -1 <= s <= 1, t <= 1
    n = len(p)
    c = np.zeros(n + 1); c[-1] = -1.0
    A = []; b = []
    A.append(np.r_[p * r0, 0.0]); b.append(0.0)
    A.append(np.r_[-p * r1, 1.0]); b.append(0.0)
    A.append(np.r_[-p * (r1 - eta), 1.0]); b.append(0.0)
    bounds = [(-1, 1)] * n + [(None, 1.0)]
    res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds, method="highs")
    return res.status == 0 and -res.fun > 1e-9, res


def motzkin_certificate(p, r0, r1, eta):
    # find l0,l1,l2 >= 0 with l1 + l2 = 1 and (l1+l2) r1 - l2 eta - l0 r0 = 0 (atomwise)
    n = len(p)
    Aeq = np.zeros((n + 1, 3)); beq = np.zeros(n + 1)
    for i in range(n):
        Aeq[i] = [-r0[i], r1[i], r1[i] - eta[i]]
    Aeq[n] = [0, 1, 1]; beq[n] = 1
    res = linprog(np.zeros(3), A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * 3, method="highs")
    return res.status == 0


fails = 0
# (1) IVT exact richness
for trial in range(2000):
    n = rng.integers(3, 12)
    p = rng.dirichlet(np.ones(n))
    rho = rng.standard_t(4, size=n)
    if rho.max() <= 0 or rho.min() >= 0:
        continue
    gstar = min(rho.max(), -rho.min())
    gbar = gstar * rng.uniform(0.01, 0.99)
    for sigma in (+1, -1):
        s = ivt_exact(p, rho, gbar, sigma)
        if not (np.all(sigma * s >= -1e-15)):
            fails += 1
        ratio = E(p, s * rho) / E(p, np.abs(s))
        if abs(ratio - gbar) > 1e-9:
            fails += 1
    # every nonnegative signal has ratio <= ess sup rho (sanity of the bound)
    s = rng.uniform(0, 1, size=n)
    if E(p, s * rho) / E(p, s) > rho.max() + 1e-12:
        fails += 1
print("(1) IVT exact-richness failures:", fails)

# (2) Motzkin alternative: exactly one of {solvable, certificate} holds
mismatch = 0; nsolv = 0; ncert = 0
for trial in range(3000):
    n = rng.integers(2, 8)
    p = rng.dirichlet(np.ones(n))
    r0 = rng.standard_normal(n); r1 = rng.standard_normal(n); eta = rng.standard_normal(n)
    kind = trial % 6
    if kind == 1:   # rho_tau positive multiple of baseline -> gross part already fails
        r1 = rng.uniform(0.1, 3) * r0
    elif kind == 2:  # eta = (1+c) rho_tau  -> netted fee dominates
        eta = (1 + rng.uniform(0, 2)) * r1
    elif kind == 3:  # efficient baseline and u0 orthogonal: eta = 0
        r0 = np.zeros(n); eta = np.zeros(n)
    elif kind == 4:  # rho_tau = 0
        r1 = np.zeros(n)
    elif kind == 5:  # mixed dependent: (l1+l2) r1 - l2 eta = l0 r0
        l0, l1, l2 = rng.uniform(0, 2, 3)
        eta = ((l1 + l2) * r1 - l0 * r0) / l2
    solv, _ = h2_solvable(p, r0, r1, eta)
    cert = motzkin_certificate(p, r0, r1, eta)
    nsolv += solv; ncert += cert
    if solv == cert:
        mismatch += 1
print(f"(2) Motzkin alternative mismatches: {mismatch} / 3000  (solvable {nsolv}, certificate {ncert})")

# linear independence of (rho0_tilde, rho_tau, eta) => solvable
indep_fail = 0
for trial in range(1000):
    n = rng.integers(3, 9)
    p = rng.dirichlet(np.ones(n))
    M = rng.standard_normal((3, n))
    if np.linalg.matrix_rank(M) < 3:
        continue
    solv, _ = h2_solvable(p, M[0], M[1], M[2])
    indep_fail += (not solv)
print("(2b) independent triples that were NOT solvable:", indep_fail)

# (3) dilution with n >= 4
dil_fail = 0
for trial in range(1000):
    n = rng.integers(4, 10)
    p = rng.dirichlet(np.ones(n))
    M = rng.standard_normal((3, n))
    solv, res = h2_solvable(p, M[0], M[1], M[2])
    if not solv:
        continue
    s = res.x[:-1]
    F = M * p  # rows: functionals as vectors
    _, _, Vt = np.linalg.svd(F)
    z = Vt[-1]  # in kernel of all three functionals
    assert np.allclose(F @ z, 0, atol=1e-10)
    gbar = 10 ** rng.uniform(-3, 0)
    lam = 0.0
    a1 = E(p, s * M[1])
    while a1 / E(p, np.abs(s + lam * z)) > gbar:
        lam = 2 * lam + 1
    sl = s + lam * z
    ok = (E(p, sl * M[0]) <= 1e-9 and E(p, sl * M[1]) > 0 and E(p, sl * (M[1] - M[2])) > 0
          and E(p, sl * M[1]) / E(p, np.abs(sl)) <= gbar)
    dil_fail += (not ok)
print("(3) dilution failures:", dil_fail)
