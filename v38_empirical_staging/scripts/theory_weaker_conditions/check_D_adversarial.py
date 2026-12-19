"""Adversarial checks for results.tex (written by the checker; does not modify other files).

1. Prop A(ii)/Rem fp_generic at an EFFICIENT baseline (rho0_tilde = 0): the triple
   (0, rho, eta) is always linearly dependent, so the "linear independence" sufficient
   condition is vacuous; the Motzkin certificate reduces to rho = theta*eta, theta in [0,1].
   Verify by LP that (H2)-system solvable  <=>  rho not in the segment [0, eta].
2. Rem fp_generic replacement of efficiency: with g(1_A;P0) <= 0 for the indicators,
   the sigma = -1 twin s = -(lam 1_A1' + (1-lam) 1_A2') has g(s;P0) >= 0, > 0 if strict:
   NOT dormant.  Construct an explicit instance.
3. Prop B(iii): in the AR toy economy with background u0 = theta*s, the first-order shift
   in the background flow's GROSS profit (gamma) is of the same order as beta, so a sleeve
   that internalizes beta (firm-level fee) but not gamma is internally inconsistent.
4. Prop A(i): exact-(R) construction fails for gbar > gstar (sanity: no one-signed signal
   exceeds ess sup).
"""
import numpy as np
import sympy as sp
from scipy.optimize import linprog

rng = np.random.default_rng(5)


def solvable(p, r0, r1, eta):
    n = len(p)
    c = np.zeros(n + 1); c[-1] = -1.0
    A = [np.r_[p * r0, 0.0], np.r_[-p * r1, 1.0], np.r_[-p * (r1 - eta), 1.0]]
    res = linprog(c, A_ub=np.array(A), b_ub=np.zeros(3),
                  bounds=[(-1, 1)] * n + [(None, 1.0)], method="highs")
    return res.status == 0 and -res.fun > 1e-9


# ---- 1 ----
mism = 0; tot = 0; seg_cases = 0
for t in range(3000):
    n = rng.integers(4, 10)
    p = rng.dirichlet(np.ones(n))
    eta = rng.standard_normal(n)
    mode = t % 3
    if mode == 0:
        th = rng.uniform(0, 1); rho = th * eta            # in segment -> should FAIL
    elif mode == 1:
        th = rng.choice([-0.5, 1.5, 3.0]); rho = th * eta  # on line, outside segment -> solvable
    else:
        rho = rng.standard_normal(n)                      # generic -> solvable
    in_seg = mode == 0
    seg_cases += in_seg
    ok = solvable(p, np.zeros(n), rho, eta)
    tot += 1
    if ok == in_seg:
        mism += 1
print(f"1) efficient baseline: mismatches of 'solvable <=> rho not in [0,eta]': {mism}/{tot}"
      f" (in-segment cases {seg_cases}); triple (0,rho,eta) always dependent.")

# ---- 2 ----
p = np.array([0.25, 0.25, 0.25, 0.25])
rho = np.array([0.6, -0.6, 0.1, -0.1])          # post-intervention predicted returns
r0 = np.array([-0.2, -0.2, -0.2, -0.2])          # baseline: g(1_A;P0) < 0 for every indicator
gbar = 0.3
# sigma = -1: r = -rho; A1 = {r > gbar} = {rho < -gbar} = atom 1 ; A2 = {r < 0} = {rho > 0} = atoms 0,2
A1 = (-rho > gbar).astype(float); A2 = (-rho < 0).astype(float)
lam = sp.symbols('lam')
ratio = (lam * np.dot(p, A1 * -rho) + (1 - lam) * np.dot(p, A2 * -rho)) / (lam * np.dot(p, A1) + (1 - lam) * np.dot(p, A2))
lstar = float(sp.nsolve(ratio - gbar, lam, 0.8))
s = -(lstar * A1 + (1 - lstar) * A2)
print(f"2) sigma=-1 twin: lam*={lstar:.4f}, g(s;Ptau)/mu={np.dot(p, s*rho)/np.dot(p, abs(s)):.4f},"
      f" g(1_A1;P0)={np.dot(p, A1*r0):.3f}, g(1_A2;P0)={np.dot(p, A2*r0):.3f},"
      f" g(s;P0)={np.dot(p, s*r0):+.4f}  (>0 => NOT dormant at baseline)")

# ---- 3 ----
w, phi, lamb, sig, k, th = sp.symbols('w phi lam sigma k theta', positive=True)
b = phi - lamb * w
V = lamb**2 * sig**2 / (1 - b**2)
beta = sp.diff(k * sp.sqrt(2 * th**2 * V / sp.pi), w).subs(w, 0)
gamma = sp.diff(th * b * (1 - b) * V, w).subs(w, 0)   # background gross profit E[u0 dx], u0 = theta*s
vals = {phi: sp.Rational(1, 2), lamb: 1, sig: 1, k: sp.Rational(2, 5), th: 1}
print(f"3) beta = {float(beta.subs(vals)):+.5f}, gamma (background gross-profit shift) = "
      f"{float(gamma.subs(vals)):+.5f}, g = {float((phi*lamb**2*sig**2/(1+phi)).subs(vals)):.5f}")

# ---- 4 ----
viol = 0
for t in range(2000):
    n = rng.integers(3, 9); p = rng.dirichlet(np.ones(n)); rho = rng.standard_normal(n)
    s = rng.uniform(0, 1, n)
    if np.dot(p, s * rho) / np.dot(p, s) > rho.max() + 1e-12:
        viol += 1
print(f"4) nonnegative signals with g/mu > ess sup rho: {viol}/2000")
