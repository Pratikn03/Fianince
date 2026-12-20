"""check_welfare.py -- checks for Online Supplement Section app:h1_welfare (welfare cost of the
certificate in class L: Lemmas lem:w_lock, lem:w_implement, Propositions prop:w_fullclass,
prop:w_compare, Remarks rem:w_instance, rem:w_partial, rem:w_bayes, rem:w_scope) and for the
corrected cap statement of Remark rem:h1_informed (a cap per signal does not shrink the class).

Run from the bundle root:  .venv/bin/python -I scripts/theory_h1/check_welfare.py
Prints PASS/FAIL per check and exits non-zero if any check fails.

Worked instance (Online Supplement Remark rem:h1_informed): z ~ N(0,1), f = z, b = 0,
s_1 = z (incumbent), s_2 = sgn z (copycat signal), lambda = sigma_eta = phi = 1,
gbar = sqrt(2/pi).  Gaussian expectations are computed on a deterministic midpoint-quantile
grid of N(0,1) (n = 400001 points) unless a closed form is used; the time-series Monte Carlo
uses a fixed seed.
"""
import sys
import math
import numpy as np
import sympy as sp
from scipy import optimize, special, stats

FAILS = []


def check(name, ok, detail=""):
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- grid for E[.] over z
n = 400001
Z = stats.norm.ppf((np.arange(n) + 0.5) / n)
E = lambda x: float(np.mean(x))
SQ2PI = math.sqrt(2 / math.pi)
gbar = SQ2PI
mu1 = SQ2PI            # E|z|
iota1 = 1.0            # <s_1, f> = E z^2
lam = 1.0
sig_eta = 1.0
w0 = 1.0               # efficient no-fee exposure iota1/(lam*sigma11)
theta = gbar * mu1 / iota1
wg = w0 * (1 - theta)  # incumbent exposure under the cheapest locking kink

# ================================================================ 1. symbolic (sympy)
k, w, W0, th, lm, s11, mu, sg = sp.symbols("kappa w w0 theta lambda sigma11 mu sigma", positive=True)
Lfun = lm**2 * sg**2 + lm**2 * s11 * (w**2 + k * (W0 - w)**2)   # L_kappa = W_x + kappa W_rho
wstar = sp.solve(sp.diff(Lfun, w), w)[0]
check("sympy: argmin of L_kappa is kappa w0/(1+kappa)", sp.simplify(wstar - k * W0 / (1 + k)) == 0)
excess = sp.simplify(Lfun - Lfun.subs(w, wstar) - lm**2 * s11 * (1 + k) * (w - wstar)**2)
check("sympy: exact excess L(w)-L(w*) = lam^2 s11 (1+kappa)(w-w*)^2", excess == 0)
price = sp.simplify(Lfun.subs(w, W0 * (1 - th)) - Lfun.subs(w, wstar)
                    - lm**2 * s11 * W0**2 * (1 - th * (1 + k))**2 / (1 + k))
check("sympy: price of certification closed form", price == 0)
nofee_gap = sp.simplify(Lfun.subs(w, W0 * (1 - th)) - Lfun.subs(w, W0)
                        - lm**2 * s11 * W0**2 * th * (th * (1 + k) - 2))
check("sympy: L(w_gbar)-L(w0) = lam^2 s11 w0^2 theta(theta(1+kappa)-2)", nofee_gap == 0)
gam = sp.symbols("gamma", positive=True)
wq = lm * W0 / (lm + gam)  # quadratic fee gamma/2 u^2: FOC lam s11 (w0-w) = gamma s11 w
check("sympy: quadratic fee gamma = lam/kappa implements w*",
      sp.simplify(wq.subs(gam, lm / k) - wstar) == 0)
kstar = lm * s11 * W0 / ((1 + k) * mu)
check("sympy: gross linear rate k* = iota1/((1+kappa) mu1) satisfies incumbent FOC at w*",
      sp.simplify(lm * s11 * (W0 - wstar) - kstar * mu) == 0)
# Harberger triangle = W_rho/(2 lam)
x = sp.symbols("x")
dwl = sp.integrate(lm * s11 * (W0 - x), (x, w, W0))
check("sympy: Harberger DWL = W_rho/(2 lam)",
      sp.simplify(dwl - lm**2 * s11 * (W0 - w)**2 / (2 * lm)) == 0)
check("sympy: instance kappa_bar = (pi-2)/2",
      sp.simplify((1 - 2 / sp.pi) / (2 / sp.pi) - (sp.pi - 2) / 2) == 0)
check("sympy: instance kappa_2 = pi-1",
      sp.simplify((2 - 2 / sp.pi) / (2 / sp.pi) - (sp.pi - 1)) == 0)

# ================================================================ 2. instance constants
kap_bar = (math.pi - 2) / 2
kap_2 = math.pi - 1
check("theta = 2/pi", abs(theta - 2 / math.pi) < 1e-15, f"{theta:.6f}")
check("grid E|z| = sqrt(2/pi)", abs(E(np.abs(Z)) - SQ2PI) < 2e-6, f"{E(np.abs(Z)):.7f}")
Wx = lambda w1: lam**2 * (w1**2 + sig_eta**2)
Wrho = lambda w1: lam**2 * (w0 - w1)**2
check("W_x(P_A; gbar|u|) = 1+(1-2/pi)^2 = 1.1320", abs(Wx(wg) - 1.1320) < 5e-5, f"{Wx(wg):.6f}")
check("informational floor 1+2/pi = 1.6366", abs(1 + 2 / math.pi - 1.6366) < 5e-5)
L = lambda w1, kap: Wx(w1) + kap * Wrho(w1)

# ================================================================ 3. equilibrium solver on P_A
def eq_incumbent(mc):
    """Solve lam*(w0 - w) = mc(w) for w in [0, w0] (incumbent KKT), mc nondecreasing, mc(0+)>=0."""
    gfun = lambda w1: lam * (w0 - w1) - mc(w1)
    if gfun(1e-14) <= 0:
        return 0.0
    return optimize.brentq(gfun, 1e-14, w0, xtol=1e-14)

sig0 = 1 / math.sqrt(2)   # incumbent firm's background sd (eta split evenly, as in the paper)
mc_netted = lambda tau: (lambda w1: tau * SQ2PI * w1 / math.sqrt(sig0**2 + w1**2))
# closed form E[z sgn(u0 + w z)] = sqrt(2/pi) w / sqrt(sig0^2 + w^2)
for wtest in [0.1, 0.5, 0.9]:
    lhs = E(Z * special.erf(wtest * Z / (sig0 * math.sqrt(2))))
    rhs = SQ2PI * wtest / math.sqrt(sig0**2 + wtest**2)
    check(f"netted marginal factor closed form at w={wtest}", abs(lhs - rhs) < 1e-5, f"{lhs:.6f} vs {rhs:.6f}")


def tau_net_for(wt):
    return lam * (w0 - wt) * math.sqrt(sig0**2 + wt**2) / (SQ2PI * wt)


# ================================================================ 4. implementation equivalence
rows = []
for kap in [0.25, kap_bar, 1.0, 2.0, kap_2, 4.0]:
    ws = kap * w0 / (1 + kap)
    g = lam / kap
    kk = iota1 / ((1 + kap) * mu1)
    tn = tau_net_for(ws)
    w_q = eq_incumbent(lambda w1: g * w1)
    w_k = eq_incumbent(lambda w1: kk * mu1)
    w_n = eq_incumbent(mc_netted(tn))
    ok = max(abs(w_q - ws), abs(w_k - ws), abs(w_n - ws)) < 1e-9
    check(f"kappa={kap:.4f}: quadratic, gross linear and netted linear all implement w*={ws:.4f}", ok,
          f"gamma*={g:.4f}, k*={kk:.4f}, tau_net*={tn:.4f}")
    wl = min(ws, wg)
    price = L(wl, kap) - L(ws, kap)
    price_cf = (1 - theta * (1 + kap))**2 / (1 + kap) if kap > kap_bar else 0.0
    check(f"kappa={kap:.4f}: price of certification closed form", abs(price - price_cf) < 1e-12,
          f"{price:.6f}")
    rows.append((kap, ws, L(ws, kap), g, kk, tn, L(wl, kap), price, Wx(ws)))

# locking family implements exactly [0, w_gbar]: kinks k in [gbar, iota1/mu1]
ks = np.linspace(gbar, iota1 / mu1, 7)
wk = [eq_incumbent(lambda w1, kk=kk: kk * mu1) for kk in ks]
check("locking kinks k in [gbar, iota1/mu1] span w in [0, w_gbar]",
      abs(wk[0] - wg) < 1e-9 and abs(wk[-1]) < 1e-9 and all(np.diff(wk) < 0), f"{wk[0]:.4f} .. {wk[-1]:.2e}")
# any fee with jump >= 2 gbar: incumbent marginal cost >= gbar mu1 -> w <= w_gbar; one-sided 2gbar u_+
w_one = eq_incumbent(lambda w1: 2 * gbar * E(np.maximum(Z, 0)))
check("one-sided fee 2*gbar*u_+ (jump 2 gbar) implements the same w_gbar (mean-zero s_1)",
      abs(w_one - wg) < 1e-5, f"{w_one:.6f}")
# quadratic on top of the kink moves w below w_gbar
w_kq = eq_incumbent(lambda w1: gbar * mu1 + 0.5 * w1)
check("kink gbar + quadratic 0.5 gives w < w_gbar", w_kq < wg, f"{w_kq:.4f}")

# thresholds
check("kappa_bar: w*(kappa_bar) = w_gbar", abs(kap_bar / (1 + kap_bar) - wg) < 1e-12)
check("kappa_2: L(w_gbar) = L(w0) at kappa_2", abs(L(wg, kap_2) - L(w0, kap_2)) < 1e-12,
      f"{L(wg, kap_2):.6f}")
check("kappa=1: L(w_gbar)=1.537330, L(w*)=1.5, price=0.037330",
      abs(L(wg, 1) - 1.537330) < 5e-7 and abs(L(0.5, 1) - 1.5) < 1e-12)

# ================================================================ 5. full-class worst case of smooth / netted rules
# twins on s_t = z + t(z^2-1) and -e = 1 - z^2 (e = z^2 - 1 is orthogonal to rho_A, a multiple of z)
e = Z**2 - 1
check("e = z^2-1 is orthogonal to s_1 = z", abs(E(Z * e)) < 1e-6)


def admissible(s, rhoA):
    return abs(E(s * rhoA)) <= gbar * E(np.abs(s)) + 1e-12


def solve_PB(cost_inc, bloc_costs, signals):
    """Minimize the potential Phi = C1(w1) + sum_j Cbloc_j(W_j) + 0.5*||z - w1 z - sum W_j s_j||^2
    over R_+^(1+J) (lambda=1, b=0, f=z).  Returns (w1, W, m) with m the predictable flow."""
    S = np.vstack([Z] + list(signals))
    G = S @ S.T / n
    fz = S @ Z / n

    def phi(x):
        q = 0.5 * (x @ G @ x) - fz @ x
        return q + cost_inc[0](x[0]) + sum(c[0](xj) for c, xj in zip(bloc_costs, x[1:]))

    def grad(x):
        gq = G @ x - fz
        gc = np.array([cost_inc[1](x[0])] + [c[1](xj) for c, xj in zip(bloc_costs, x[1:])])
        return gq + gc

    x0 = np.full(1 + len(signals), 0.1)
    r = optimize.minimize(phi, x0, jac=grad, method="L-BFGS-B",
                          bounds=[(0, None)] * len(x0), options=dict(ftol=1e-15, gtol=1e-12, maxiter=20000))
    m = r.x @ S
    return r.x, m


# (a) quadratic fee gamma* = 1 (kappa = 1): P_A has w1 = 1/2, rho_A = z/2
gq = 1.0
w1A = lam * w0 / (lam + gq)
rhoA = (1 - w1A) * Z
t = 1.0
s_t = Z + t * e
check("quadratic rule: s_t = z+(z^2-1) and -e are admissible twins (|g|/mu <= gbar at P_A)",
      admissible(s_t, rhoA) and admissible(-e, rhoA),
      f"ratio s_t = {abs(E(s_t * rhoA)) / E(np.abs(s_t)):.4f} <= {gbar:.4f}")
wx_seq = []
for N in [1, 10, 100, 1000, 10**4, 10**5]:
    inc = (lambda x: 0.5 * gq * x**2, lambda x: gq * x)
    blocs = [(lambda W, s=s: 0.5 * gq * W**2 * E(s**2) / N, lambda W, s=s: gq * W * E(s**2) / N)
             for s in (s_t, -e)]
    xs, m = solve_PB(inc, blocs, [s_t, -e])
    wx_seq.append(1 + E(m**2))
print("   W_x(P_B^N), quadratic gamma=1, N=1..1e5:", [round(v, 5) for v in wx_seq])
check("quadratic gamma*=1: W_x(P_B^N) increases to W_x(P_A;0)=2 (full class)",
      all(np.diff(wx_seq) > -1e-9) and abs(wx_seq[-1] - 2) < 1e-3 and wx_seq[0] > Wx(w1A),
      f"N=1e5: {wx_seq[-1]:.5f}")
check("upper bound W_x <= lam^2 sig^2 + ||f||^2 = 2 holds along the sequence", max(wx_seq) <= 2 + 1e-6)

# (b) netted linear tax tau_net*(kappa=1) ~ 1.0854 > gbar, copycats netted against kappa_N v_j
tn = tau_net_for(0.5)
w1A_n = eq_incumbent(mc_netted(tn))
rhoA_n = (1 - w1A_n) * Z
check("netted rule: same twins admissible", admissible(s_t, rhoA_n) and admissible(-e, rhoA_n))


def gabs_excess(a, kN):
    """E|a + kN v| - E|kN v| for v ~ N(0,1), computed stably."""
    xx = a / kN
    return kN * (xx * special.erf(xx / math.sqrt(2)) + SQ2PI * np.expm1(-xx**2 / 2))


def gabs_excess_d(a, kN):
    return special.erf((a / kN) / math.sqrt(2))   # d/da E|a + kN v|


inc_net = (lambda x: tn * SQ2PI * (math.sqrt(sig0**2 + x**2) - sig0),
           lambda x: tn * SQ2PI * x / math.sqrt(sig0**2 + x**2))
wx_net = []
Ns = [1, 10, 100, 10**4, 10**6, 10**8]
for N in Ns:
    kN = math.sqrt(0.5 / (2 * N))   # 2N copycat firms share the twin firms' half of Var(eta)
    blocs = []
    for s in (s_t, -e):
        blocs.append((lambda W, s=s, N=N, kN=kN: N * tn * E(gabs_excess(W / N * s, kN)),
                      lambda W, s=s, N=N, kN=kN: tn * E(gabs_excess_d(W / N * s, kN) * s)))
    xs, m = solve_PB(inc_net, blocs, [s_t, -e])
    wx_net.append(1 + E(m**2))
print("   W_x(P_B^N), netted tau=%.4f, N=" % tn, Ns, ":", [round(v, 5) for v in wx_net])
check("netted tau_net*: W_x(P_B^N) -> 2 (full class)", abs(wx_net[-1] - 2) < 5e-3 and wx_net[-1] > wx_net[0],
      f"N=1e8: {wx_net[-1]:.5f}")

# (c) against copycats of sgn z only (the paper's condition (S)), frictionless-bloc limit
def sgn_copycat_limit(mc):
    # incumbent FOC on the frictionless locus: (1-w1)(1-2/pi) = mc(w1)
    w1 = optimize.brentq(lambda w1: (1 - w1) * (1 - 2 / math.pi) - mc(w1), 1e-12, 1)
    return 1 + 2 / math.pi + (1 - 2 / math.pi) * w1**2


v_q = sgn_copycat_limit(lambda w1: gq * w1)
v_n = sgn_copycat_limit(mc_netted(tn))
check("sgn-z copycat limit at gamma*=1 equals 1.6624 (> floor 1.6366)", abs(v_q - 1.662434) < 5e-6 and v_q > 1.6366,
      f"{v_q:.6f}")
check("sgn-z copycat limit at tau_net*(1) is above the floor", v_n > 1 + 2 / math.pi, f"{v_n:.6f}")
# cross-check the sgn-z limit by direct large-N potential minimization (quadratic)
sg2 = np.sign(Z)
N = 10**6
xs, m = solve_PB((lambda x: 0.5 * gq * x**2, lambda x: gq * x),
                 [(lambda W: 0.5 * gq * W**2 / N, lambda W: gq * W / N)], [sg2])
check("sgn-z copycats, N=1e6, direct solve matches frictionless limit", abs(1 + E(m**2) - v_q) < 1e-4,
      f"{1 + E(m**2):.6f}")

# (d) locking kink gbar|u|: the same twins stay dormant (marginal fee gbar*E|s| >= g at P_A)
rhoK = (1 - wg) * Z
for nm, s in [("s_t", s_t), ("-e", -e), ("sgn z", sg2)]:
    xs, m = solve_PB((lambda x: gbar * mu1 * x, lambda x: gbar * mu1),
                     [(lambda W, s=s: gbar * E(np.abs(s)) * W, lambda W, s=s: gbar * E(np.abs(s)))], [s])
    check(f"kink gbar|u| locks twin {nm} (W=0, W_x unchanged)", xs[1] < 1e-7 and abs(1 + E(m**2) - Wx(wg)) < 1e-5,
          f"W={xs[1]:.2e}, W_x={1 + E(m**2):.6f}")

# ================================================================ 6. partial kink (k < gbar): identity Delta W_x = ||rho_B - rho_A||^2
kp = 0.7
w1Ap = 1 - kp * mu1
rhoAp = (1 - w1Ap) * Z
band = (np.abs(Z) >= 1.25) & (np.abs(Z) <= 1.40)
sb = np.sign(Z) * band
ratio = E(sb * rhoAp) / E(np.abs(sb))
check("partial kink 0.7: band twin admissible (ratio <= gbar) and profitable (ratio > k)",
      kp < ratio <= gbar, f"ratio {ratio:.4f}")
# P_A on the same grid (twin present but forced dormant by a prohibitive cost), then P_B
xA, mA = solve_PB((lambda x: kp * E(np.abs(Z)) * x, lambda x: kp * E(np.abs(Z))),
                  [(lambda W: 1e6 * W, lambda W: 1e6)], [sb])
xs, m = solve_PB((lambda x: kp * E(np.abs(Z)) * x, lambda x: kp * E(np.abs(Z))),
                 [(lambda W: kp * E(np.abs(sb)) * W, lambda W: kp * E(np.abs(sb)))], [sb])
rhoA_g, rhoB = Z - mA, Z - m
dWx = E(m**2) - E(mA**2)
check("partial kink: twin awakens, incumbent stays active", xs[1] > 1e-4 and xs[0] > 1e-3 and xA[1] == 0,
      f"W={xs[1]:.4f}, w1: {xA[0]:.4f} -> {xs[0]:.4f}")
check("partial kink: Delta W_x = ||rho_B - rho_A||^2 > 0", dWx > 0 and abs(dWx - E((rhoB - rhoA_g)**2)) < 1e-3 * dWx,
      f"dWx={dWx:.4e}, ||drho||^2={E((rhoB - rhoA_g)**2):.4e}")

# ================================================================ 7. time-series Monte Carlo of P_A (kappa = 1)
rng = np.random.default_rng(20261219)
T = 2_000_000


def simulate(w1, label):
    z = rng.standard_normal(T + 2)
    eps = rng.standard_normal(T + 2)
    eta = rng.standard_normal(T + 2)
    # index t: Q_t uses z_{t-1}; F_{t+1}-F_t = f(z_{t-1}) + eps_{t+1}
    zlag = z[:-1]                       # z_{t-1} for t = 1..T+1
    Q = w1 * zlag + eta[1:]             # b = 0, m = w1 z
    dF = zlag + eps[1:]                 # F_{t+1} - F_t indexed by t (uses z_{t-1})
    F = np.concatenate([[0.0], np.cumsum(dF)])[:-1]   # F_t
    p = F + lam * Q
    x = p - F
    dp = p[1:] - p[:-1]                 # Delta p_{t+1}
    s1 = zlag[:-1]
    g1 = np.mean(s1 * dp)
    Fnext = F[1:]
    msef = np.mean((Fnext - p[:-1])**2) - 1.0 - lam**2 * sig_eta**2
    return np.var(x), g1, msef


for lab, w1 in [("quadratic gamma*=1", eq_incumbent(lambda w1: 1.0 * w1)),
                ("netted tau_net*(1)", eq_incumbent(mc_netted(tau_net_for(0.5)))),
                ("gross linear k*(1)", eq_incumbent(lambda w1: (1 / (2 * mu1)) * mu1)),
                ("locking kink gbar|u|", wg)]:
    vx, g1, wr = simulate(w1, lab)
    ok = abs(vx - Wx(w1)) < 0.01 and abs(g1 - (1 - w1)) < 0.01 and abs(wr - Wrho(w1)) < 0.01
    check(f"MC ({lab}): Var(p-F), g_1, and E(F_(t+1)-p_t)^2 - const match W_x, 1-w1, W_rho", ok,
          f"Var={vx:.4f}/{Wx(w1):.4f}, g1={g1:.4f}/{1 - w1:.4f}, Wrho={wr:.4f}/{Wrho(w1):.4f}")

# ================================================================ 8. table for welfare.tex
print("\n kappa   w*      L(w*)   gamma*   k*      tau_net*  L(w_gbar)  price    W_x(w*)")
for r in rows:
    print(" " + "  ".join(f"{v:7.4f}" for v in r))
print(f"\n w_gbar={wg:.6f}  W_x(gbar)={Wx(wg):.6f}  W_rho(gbar)={Wrho(wg):.6f}  "
      f"kappa_bar={kap_bar:.6f}  kappa_2={kap_2:.6f}")
qstar = (L(wg, 1) - L(0.5, 1)) / (L(w0, 1) - L(0.5, 1))
print(f" Bayesian switching prior at kappa=1: q* = {qstar:.5f}")
# alternative criterion (b): S_c = G(w) - c W_x, G = w*lam*s11*(w0-w); argmax w0/(2(1+c lam))
c_b = 1 / (2 * (1 - theta)) - 1
check("criterion (b): argmax w0/(2(1+c)) equals w_gbar at c = 1/(2(1-theta)) - 1", abs(1 / (2 * (1 + c_b)) - wg) < 1e-12,
      f"c_b = {c_b:.5f}")

# ================================================================ cap per signal vs cap on the total number of sleeves
# (Remark rem:h1_informed, paragraph 2; Main Scope paragraph).  Quadratic fee gamma/2 u^2 on every sleeve,
# lambda = 1, f = z, b = 0, incumbent s_1 = z.  N sleeves on the DISTINCT signals j*sgn z, j = 1..N, one each.
# Sleeve j maximizes w j g_2 - gamma/2 j^2 w^2 (E[(j sgn z)^2] = j^2), so its flow is (g_2/gamma) sgn z for every j:
# normalized profitability is invariant to rescaling a signal and the N sleeves reproduce an N-copycat bloc.
print("\n=== cap per signal vs total cap (gamma = 50) ===")
K_ = SQ2PI


def per_signal_cap_Wx(gam, N):
    # unknowns: incumbent w1 and sleeve exposures w_j (j=1..N); KKT (all interior):
    #   gam*w1 = 1 - w1 - K*X,  gam*j*w_j = K*(1 - w1) - X  with X := sum_j j*w_j (sgn z loading)
    # solve the reduced 2x2 system in (w1, X), then rebuild every w_j explicitly
    A = np.array([[1 + gam, K_], [K_ * N / gam, 1 + N / gam]])
    rhs = np.array([1.0, K_ * N / gam])
    w1, X = np.linalg.solve(A, rhs)
    g2 = K_ * (1 - w1) - X
    wj = np.array([g2 / (gam * j) for j in range(1, N + 1)])          # exposure of the sleeve on j*sgn z
    assert np.all(wj > 0) and abs(np.sum(wj * np.arange(1, N + 1)) - X) < 1e-9 * max(1, X)
    assert abs(gam * w1 - (1 - w1 - K_ * X)) < 1e-12
    return 1 + w1**2 + 2 * K_ * w1 * X + X**2


gam50 = 50.0
wxA50 = 1 + (1 / (1 + gam50))**2
cap_seq = {N: per_signal_cap_Wx(gam50, N) for N in (1, 100, 1000, 10**6)}
print("   W_x(P_A) =", round(wxA50, 6), "; sleeves on j sgn z, j=1..N:", {k: round(v, 6) for k, v in cap_seq.items()})
check("one appended sleeve in total, gamma=50: W_x(P_A)=1.0004 and W_x(P_B)=1.0011, both < 1.2",
      round(wxA50, 4) == 1.0004 and round(cap_seq[1], 4) == 1.0011 and cap_seq[1] < 1.2)
check("one sleeve per signal on j sgn z: W_x = 1.2862 (N=100), 1.5779 (N=1000), -> floor 1.6366 (> 1.2)",
      round(cap_seq[100], 4) == 1.2862 and round(cap_seq[1000], 4) == 1.5779
      and abs(cap_seq[10**6] - (1 + 2 / math.pi)) < 1e-3 and cap_seq[100] > 1.2,
      f"N=1e6: {cap_seq[10**6]:.5f}; floor 1+2/pi = {1 + 2 / math.pi:.5f}")

print()
if FAILS:
    print(f"{len(FAILS)} check(s) FAILED:", FAILS)
    sys.exit(1)
print("ALL CHECKS PASSED")
