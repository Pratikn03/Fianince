#!/usr/bin/env python3
"""
check_remarks.py -- numerical checks for Online Supplement Remarks rem:h1_strategic (own linear
impact is a quadratic friction) and rem:mf_opt_dyn_fee (pointwise-least fee under the
state-by-state kink condition).

Run with:  .venv/bin/python -I scripts/theory_h1/check_remarks.py   (from the bundle root)
(needs numpy, scipy; all random draws use fixed seeds). Exits non-zero if any check fails.

Part A (rem:h1_strategic), class L of Main Definition def:h1_linear_class:
  sleeve k in S_strat maximises w_k <s_k, f - lam(b + sum_j w_j s_j)> - C_k(w_k), taking w_-k given;
  price-taking sleeves keep the KKT conditions of class L.  Claim: the profile satisfies all
  best-response / KKT conditions iff it minimises
      Phi(w) = sum_k Ct_k(w_k) + lam/2 ||v||^2 - <f - lam b, v>,  Ct_k = C_k + lam/2 1{k strat} ||s_k||^2 w^2.
  Magnitudes in the instance of Remark rem:h1_informed (z ~ N(0,1), f = z, b = 0, s_1 = z,
  s_2 = sgn z, lam = sigma_eta = 1) under a gross quadratic fee gamma/2 u^2 on every sleeve:
  W_x = 1 + ||m||^2 with m = w_1 z + W_2 sgn z, <z, sgn z> = sqrt(2/pi).
Part B (rem:mf_opt_dyn_fee), two-regime economy of Main Proposition prop:mf_dynamic_state(iv):
  z = +-1, regime Z in {0,1}, P(Z=0) = q, xi = beta_Z z + eta, fast desk u_1 = W^(Z) (-z),
  rho = -alpha(Z) z with alpha = beta_Z - W^(Z);  Wbar = beta_1^2 / 2;  W_rho = E[alpha(Z)^2],
  W_x = 1 + W_rho.
"""
import itertools
import math
import sys

import numpy as np
from scipy.optimize import minimize

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")


C = math.sqrt(2.0 / math.pi)  # <z, sgn z> = E|z|


# ---------------------------------------------------------------------------------------------
# Part A.1: exact potential identity when every sleeve is strategic (random finite-dim games)
# ---------------------------------------------------------------------------------------------
print("\n=== A.1: exact potential identity for strategic sleeves ===")
rng = np.random.default_rng(20261219)
max_err = 0.0
for trial in range(200):
    n, d = 4, 6
    S = rng.normal(size=(n, d)); f = rng.normal(size=d); b = 0.3 * rng.normal(size=d)
    lam = rng.uniform(0.5, 2.0); th = rng.uniform(0, 0.5, n); ga = rng.uniform(0, 0.5, n)
    q = (S ** 2).sum(1)
    mask = np.ones(n)

    def cost(w):
        return th * w + 0.5 * ga * w ** 2

    def payoff(k, w):
        return w[k] * S[k] @ (f - lam * (b + S.T @ w)) - cost(w)[k]

    def Phi(w):
        v = S.T @ w
        return cost(w).sum() + 0.5 * lam * (mask * q * w ** 2).sum() + 0.5 * lam * v @ v - (f - lam * b) @ v

    w = rng.uniform(0, 2, n); k = int(rng.integers(0, n)); w2 = w.copy(); w2[k] = rng.uniform(0, 2)
    max_err = max(max_err, abs((payoff(k, w2) - payoff(k, w)) + (Phi(w2) - Phi(w))))
check("A.1 unilateral payoff change = -(change in Phi), all strategic (200 games)", max_err < 1e-10,
      f"max err {max_err:.2e}")


# ---------------------------------------------------------------------------------------------
# Part A.2: KKT / best-response profile = argmin Phi (analytic gradient), mixed and all-strategic
# ---------------------------------------------------------------------------------------------
def nash_br(S, f, b, lam, th, ga, mask, iters=200000):
    n = len(th); w = np.zeros(n); q = (S ** 2).sum(1)
    for _ in range(iters):
        w_old = w.copy()
        for k in range(n):
            v_o = S.T @ w - w[k] * S[k]
            a = S[k] @ (f - lam * (b + v_o)) - th[k]
            w[k] = max(a / ((2.0 if mask[k] else 1.0) * lam * q[k] + ga[k]), 0.0)
        if np.max(abs(w - w_old)) < 1e-14:
            break
    return w


print("\n=== A.2: best-response/KKT profile minimises Phi (analytic gradient) ===")
rng = np.random.default_rng(11)
worst_kkt = worst_gap = worst_dw = 0.0
br_ok = True
for trial in range(100):
    n, d = 4, 6
    mask = rng.integers(0, 2, n).astype(float); mask[0] = 1
    if trial % 2 == 0:
        mask[:] = 1
    S = rng.normal(size=(n, d)); f = rng.normal(size=d); b = 0.3 * rng.normal(size=d); lam = rng.uniform(0.5, 2)
    th = rng.uniform(0, 0.5, n); ga = rng.uniform(0.05, 0.55, n); q = (S ** 2).sum(1)

    def Phi(w):
        v = S.T @ w
        return (th * w + 0.5 * ga * w ** 2).sum() + 0.5 * lam * (mask * q * w ** 2).sum() + 0.5 * lam * v @ v - (f - lam * b) @ v

    def grad(w):
        return th + ga * w + lam * mask * q * w + lam * S @ (S.T @ w) - S @ (f - lam * b)

    wn = nash_br(S, f, b, lam, th, ga, mask)
    g = grad(wn)
    kkt = max(np.max(abs(g[wn > 0])) if (wn > 0).any() else 0.0,
              np.max(np.maximum(-g[wn == 0], 0)) if (wn == 0).any() else 0.0)
    worst_kkt = max(worst_kkt, kkt)
    res = minimize(Phi, np.ones(n), jac=grad, bounds=[(0, None)] * n, method="L-BFGS-B",
                   options=dict(ftol=1e-16, gtol=1e-13, maxiter=100000))
    worst_gap = max(worst_gap, Phi(wn) - res.fun); worst_dw = max(worst_dw, np.max(abs(res.x - wn)))
    for k in np.where(mask == 1)[0]:  # each strategic sleeve is at a true best response (grid check)
        grid = np.linspace(0, wn[k] + 2, 4001)
        v_o = S.T @ wn - wn[k] * S[k]
        a = S[k] @ (f - lam * (b + v_o))
        pay = grid * a - lam * q[k] * grid ** 2 - th[k] * grid - 0.5 * ga[k] * grid ** 2
        pay_n = wn[k] * a - lam * q[k] * wn[k] ** 2 - th[k] * wn[k] - 0.5 * ga[k] * wn[k] ** 2
        br_ok &= bool(pay.max() <= pay_n + 1e-9)
check("A.2 KKT residual of Phi at the best-response profile", worst_kkt < 1e-10, f"max {worst_kkt:.2e}")
check("A.2 Phi(best-response profile) - min Phi", worst_gap < 1e-10, f"max {worst_gap:.2e}")
check("A.2 |argmin Phi - best-response profile|", worst_dw < 1e-6, f"max {worst_dw:.2e}")
check("A.2 strategic sleeves are at grid best responses", br_ok)


# ---------------------------------------------------------------------------------------------
# Part A.3: strategic floor of rem:h1_strategic(2) at the equilibrium (random mixed games)
# ---------------------------------------------------------------------------------------------
print("\n=== A.3: floor with mu~_B = min_j (C'_{2j,+} + lam 1{strat} ||s_2||^2 w_{2,j}) ===")
rng = np.random.default_rng(7)
viol = 0
for trial in range(400):
    d = 6; K = 2; N = int(rng.integers(1, 5)); n = K + N
    S = rng.normal(size=(n, d)); S[K:] = S[K]
    f = rng.normal(size=d); b = 0.3 * rng.normal(size=d); lam = rng.uniform(0.5, 2); sig = rng.uniform(0, 1)
    mask = rng.integers(0, 2, n).astype(float)
    th = rng.uniform(0, 0.4, n); ga = rng.uniform(0.01, 0.5, n)
    w = nash_br(S, f, b, lam, th, ga, mask)
    m = b + S.T @ w; Wx = lam ** 2 * (m @ m + sig ** 2)
    q2 = S[K] @ S[K]; iota = S[K] @ f
    mu_t = min(th[j] + ga[j] * w[j] + lam * mask[j] * q2 * w[j] for j in range(K, n))
    if Wx < lam ** 2 * sig ** 2 + max(iota - mu_t, 0) ** 2 / q2 - 1e-9:
        viol += 1
check("A.3 W_x >= lam^2 sigma^2 + (iota_2 - mu~_B)_+^2/||s_2||^2 (400 games)", viol == 0, f"violations {viol}")


# ---------------------------------------------------------------------------------------------
# Part A.4: magnitudes in the instance of Remark rem:h1_informed
# ---------------------------------------------------------------------------------------------
def Wx_inst(w1, W2):
    return 1 + w1 ** 2 + W2 ** 2 + 2 * C * w1 * W2


def eq_inst(gamma, N, inc_strat, cop_strat):
    """Symmetric equilibrium: incumbent s1=z; N copycats s2=sgn z; gross fee gamma/2 u^2 on all sleeves.
    N=None: no twin; N=inf: free-entry limit (each copycat's gamma and strategic wedges vanish)."""
    a1 = 2.0 if inc_strat else 1.0
    if N is None:
        return 1.0 / (a1 + gamma), 0.0
    if N == math.inf:
        A = np.array([[a1 + gamma, C], [C, 1.0]])
    else:
        A = np.array([[a1 + gamma, C], [C, 1.0 + ((1.0 if cop_strat else 0.0) + gamma) / N]])
    w1, W2 = np.linalg.solve(A, np.array([1.0, C]))
    assert w1 >= 0 and W2 >= 0
    return w1, W2


print("\n=== A.4a: price-taking incumbent, gamma calibrated so that W_x(P_A) = Wbar ===")
claimed = {1.8: (1.77, 0.52, 1.80, 2.43), 1.7: (3.39, 1.14, 3.95, 5.32), 1.6: (5.18, 1.99, 6.90, 9.29)}
for Wbar, cl in claimed.items():
    gamma = 1.0 / math.sqrt(Wbar - 1) - 1.0
    out = []
    for N, cs in ((1, False), (1, True), (10, True), (math.inf, True)):
        out.append(100 * (Wx_inst(*eq_inst(gamma, N, False, cs)) / Wbar - 1))
    pt_inf = 100 * (Wx_inst(*eq_inst(gamma, math.inf, False, False)) / Wbar - 1)
    ok = all(round(x, 2) == y for x, y in zip(out, cl)) and abs(pt_inf - out[3]) < 1e-12
    check(f"A.4a Wbar={Wbar}: price-taking N=1, strategic N=1, strategic N=10, N->inf (%)", ok,
          f"gamma={gamma:.4f} -> {[round(float(x), 2) for x in out]} (price-taking N->inf {pt_inf:.2f}); text {cl}")

print("\n=== A.4b: all sleeves strategic ===")
w1_0, _ = eq_inst(0.0, None, True, True)
WA0 = Wx_inst(w1_0, 0.0)
g2_base = C * (1 - w1_0)  # <sgn z, rho_0>, rho_0 = z - w1 z
floor = 1 + 2 / math.pi
check("A.4b baseline w_1^A = 1/2, rho_0 = z/2, W_x(P_A;0) = 1.25 < floor 1.6366",
      abs(w1_0 - 0.5) < 1e-12 and abs((1 - w1_0) - 0.5) < 1e-12 and abs(WA0 - 1.25) < 1e-12 and round(floor, 4) == 1.6366 and WA0 < floor,
      f"w1={w1_0:.4f}, W_x={WA0:.4f}, floor={floor:.4f}")
check("A.4b copycat on sgn z: g_2(P_0) = (1/2) sqrt(2/pi) > 0 (active at tau = 0)",
      abs(g2_base - 0.5 * C) < 1e-12 and g2_base > 0, f"g2={g2_base:.4f}")
claimed_b = {0.0: (1.25, 1.3740, 1.5897, 1.6624), 1.0: (1.1111, 1.2023, 1.4895, 1.6452)}
for gamma, cl in claimed_b.items():
    WA = Wx_inst(*eq_inst(gamma, None, True, True))
    vals = [WA] + [Wx_inst(*eq_inst(gamma, N, True, True)) for N in (1, 10, math.inf)]
    check(f"A.4b gamma={gamma:g}: W_x(P_A), N=1, N=10, N->inf", all(round(x, 4) == y for x, y in zip(vals, cl)),
          f"{[round(float(x), 4) for x in vals]}; text {cl}")

print("\n=== A.4c: free-entry wedge is O(1/N) (price-taking incumbent, gamma = 0.25) ===")
w1i, W2i = eq_inst(0.25, math.inf, False, True)
gaps = {}
for N in (10, 100, 1000, 10000):
    w1, W2 = eq_inst(0.25, N, False, True)
    gaps[N] = Wx_inst(w1i, W2i) - Wx_inst(w1, W2)
    print(f"   N={N}: per-copycat wedge lam||s_2||^2 w_2j = W_2^N/N = {W2 / N:.3e}, W_2^N = {W2:.4f}, W_x gap to limit = {gaps[N]:.2e}")
check("A.4c W_2^N -> 0.325", round(W2i, 3) == 0.325, f"limit {W2i:.4f}")
check("A.4c W_x gaps 3.2e-2, 4.1e-3, 4.2e-4, 4.2e-5",
      [float(f"{gaps[N]:.1e}") for N in (10, 100, 1000, 10000)] == [3.2e-2, 4.1e-3, 4.2e-4, 4.2e-5],
      f"{[f'{gaps[N]:.1e}' for N in (10, 100, 1000, 10000)]}")


# ---------------------------------------------------------------------------------------------
# Part B: rem:mf_opt_dyn_fee in the two-regime economy
# ---------------------------------------------------------------------------------------------
print("\n=== B: pointwise-least state-contingent kink (beta_0 = 0.5, beta_1 = 1, q = 0.8) ===")
b0, b1, q = 0.5, 1.0, 0.8
Wbar = 0.5 * b1 ** 2
k1 = (1 - 2 ** -0.5) * b1


def desk(beta, mfee):
    """Price-taking desk exposure W >= 0 solving beta - W in marginal fee (bisection on the right derivative)."""
    if beta <= mfee(0.0):
        return 0.0
    lo, hi = 0.0, beta
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if beta - mid - mfee(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def evaluate(fee):
    """fee: regime -> (kp, km, gam): tau(u) = kp u_+ + km u_- + gam/2 u^2 (convex, tau(0) = 0)."""
    out = {}
    for r, beta in ((0, b0), (1, b1)):
        kp, km, gam = fee[r]
        mf = lambda W, kp=kp, km=km, gam=gam: 0.5 * (kp + gam * W) + 0.5 * (km + gam * W)
        W = desk(beta, mf); alpha = beta - W
        pay = 0.5 * (kp * W + 0.5 * gam * W * W) + 0.5 * (km * W + 0.5 * gam * W * W)
        locked = (alpha <= kp + 1e-12) and (alpha <= km + 1e-12)  # prop:mf_dynamic_state(ii)-(iii)
        out[r] = dict(W=W, alpha=alpha, pay=pay, locked=locked)
    safe = out[1]["W"] ** 2 <= Wbar + 1e-12 and out[0]["locked"] and out[1]["locked"]
    Wrho = q * out[0]["alpha"] ** 2 + (1 - q) * out[1]["alpha"] ** 2
    return dict(safe=safe, Wrho=Wrho, Wx=1 + Wrho, pay=q * out[0]["pay"] + (1 - q) * out[1]["pay"],
                W0=out[0]["W"], W1=out[1]["W"])


opt = evaluate({0: (0, 0, 0), 1: (k1, k1, 0)})
stat = evaluate({0: (k1, k1, 0), 1: (k1, k1, 0)})
none = evaluate({0: (0, 0, 0), 1: (0, 0, 0)})
check("B k_1* = (1 - 2^{-1/2}) beta_1 = 0.2929", round(k1, 4) == 0.2929, f"{k1:.6f}")
check("B tau_opt feasible: Var(u_1 | Z=1) = Wbar = 0.5 and all bounded twins locked",
      opt["safe"] and abs(opt["W1"] ** 2 - Wbar) < 1e-9, f"Var={opt['W1'] ** 2:.6f}")
check("B static k_1*|u| feasible", stat["safe"])
check("B W_rho: 0.0172 (tau_opt) vs 0.0858 (static); W_x = 1 + W_rho",
      round(opt["Wrho"], 4) == 0.0172 and round(stat["Wrho"], 4) == 0.0858 and abs(opt["Wx"] - 1 - opt["Wrho"]) < 1e-15,
      f"{opt['Wrho']:.6f} vs {stat['Wrho']:.6f}")
check("B incumbent fee payment: 0.0414 (tau_opt) vs 0.0899 (static)",
      round(opt["pay"], 4) == 0.0414 and round(stat["pay"], 4) == 0.0899, f"{opt['pay']:.6f} vs {stat['pay']:.6f}")
check("B calm-state distortion removed = min(beta_0, k_1*) = 0.2929",
      abs((b0 - stat["W0"]) - min(b0, k1)) < 1e-9 and abs(opt["W0"] - b0) < 1e-9 and round(b0 - stat["W0"], 4) == 0.2929,
      f"{b0 - stat['W0']:.6f}")
check("B W_x, W_rho fall by q min(beta_0,k_1*)^2 = 0.0686",
      abs((stat["Wrho"] - opt["Wrho"]) - q * min(b0, k1) ** 2) < 1e-9 and round(q * min(b0, k1) ** 2, 4) == 0.0686,
      f"{stat['Wrho'] - opt['Wrho']:.6f}")
check("B fee payment falls by q k_1* (beta_0 - k_1*)_+ = 0.0485",
      abs((stat["pay"] - opt["pay"]) - q * k1 * max(b0 - k1, 0)) < 1e-9 and round(q * k1 * max(b0 - k1, 0), 4) == 0.0485,
      f"{stat['pay'] - opt['pay']:.6f}")
check("B both remain above the no-fee values W_x = 1, W_rho = 0 (no fee is unsafe)",
      opt["Wx"] > none["Wx"] == 1.0 and opt["Wrho"] > none["Wrho"] == 0.0 and not none["safe"])

# least element: scan regime-contingent elastic-net fees; every feasible fee has stressed kinks >= k_1*
grid = np.linspace(0, 1.2, 25)
least_ok = True; n_feas = 0
for kp1, km1, g1, kp0, km0, g0 in itertools.product(grid, grid, [0, 0.25, 1, 5], [0, 0.1, k1, 0.5], [0, 0.1, k1, 0.5], [0, 1]):
    e = evaluate({0: (kp0, km0, g0), 1: (kp1, km1, g1)})
    if e["safe"]:
        n_feas += 1
        if kp1 < k1 - 1e-9 or km1 < k1 - 1e-9:
            least_ok = False
check("B every feasible fee on the scan has both stressed kinks >= k_1* (tau_opt least)", least_ok and n_feas > 0,
      f"{n_feas} feasible fees")
pro = evaluate({0: (0, 0, 0), 1: (b1, b1, 0)})
check("B the kink beta_1 1{Z=1}|u| is feasible and collects nothing", pro["safe"] and pro["pay"] == 0.0,
      f"payment {pro['pay']}")

# not least among fees that also condition on z_{t-1}: direction-contingent one-sided stressed kinks
W1 = desk(b1, lambda W: 0.5 * k1 + 0.5 * k1)
alpha1 = b1 - W1
worst = -1e9
vals = np.linspace(-1, 1, 9)
for sp, sm in itertools.product(vals, repeat=2):  # twin signal at (Z=1,z=+1), (Z=1,z=-1); calm rho = 0
    D = (1 - q) * (0.5 * (-alpha1 * sp - k1 * max(-sp, 0)) + 0.5 * (alpha1 * sm - k1 * max(sm, 0)))
    worst = max(worst, D)
check("B direction-contingent fee on (Z,z) is feasible yet below tau_opt on part of the domain",
      W1 ** 2 <= Wbar + 1e-12 and worst <= 1e-12, f"Var(u_1|Z=1)={W1 ** 2:.6f}, max D_+ = {worst:.1e}")

# one-sided kinks suffice when the conditional ess sups of rho and -rho differ
a, bb, p = 0.2, 1.0, 0.7
worstD = -1e9
for s1, s2 in itertools.product(np.linspace(-1, 1, 41), repeat=2):
    D = p * (a * s1 - a * max(s1, 0) - bb * max(-s1, 0)) + (1 - p) * (-bb * s2 - a * max(s2, 0) - bb * max(-s2, 0))
    worstD = max(worstD, D)
check("B asymmetric predictability: one-sided kinks a u_+ + b u_- lock every twin with a < gbar = max(a,b)",
      worstD <= 1e-12, f"max D_+ = {worstD:.1e}")

n_fail = sum(1 for _, ok in RESULTS if not ok)
print(f"\n{len(RESULTS) - n_fail}/{len(RESULTS)} checks passed.")
sys.exit(1 if n_fail else 0)
