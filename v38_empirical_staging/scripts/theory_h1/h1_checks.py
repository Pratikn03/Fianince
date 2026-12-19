#!/usr/bin/env python3
"""
h1_checks.py -- numerical and symbolic checks for the main-text section "Deriving (H1) instead of
assuming it" (after Proposition prop:mf_joint_sat) and Online Supplement Section sec:h1_supp.

Run with:  .venv/bin/python scripts/theory_h1/h1_checks.py   (from the bundle root)
(needs numpy, scipy, sympy; Monte Carlo uses fixed seeds). Exits non-zero if any check fails.

Setting L (linear price-taking class), all quantities per period:
  public state z_{t-1} i.i.d.;  <u,v> := E[u(z) v(z)]  (all signals mean zero)
  Delta F_{t+1} = f(z_{t-1}) + eps'_{t+1},  xi_t = b(z_{t-1}) + eta_t,
  p_t = F_t + lam Q_t,  Q_t = xi_t + sum_k w_k s_k(z_{t-1}),
  m := b + sum_k w_k s_k,  rho := E[Delta p_{t+1} | H_{t-1}] = f - lam m,
  sleeve k (price-taking) maximises w <s_k,rho> - C_k(w), C_k convex.
  W_x := Var(x_t) = lam^2 (||m||^2 + sigma_eta^2),  x_t := p_t - F_t = lam Q_t.
  W_rho := E[rho^2] = ||f - lam m||^2.
Each numbered CHECK prints PASS/FAIL and the numbers used in the manuscript text.
"""
import math
import numpy as np
from scipy.stats import norm
import sympy as sp

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")


K = math.sqrt(2.0 / math.pi)  # E|z| = E[z sgn z] for z ~ N(0,1)

# ---------------------------------------------------------------------------
# CHECK 1: exact breach identity (Main Prop. prop:h1_identity) in a random Hilbert space
# ---------------------------------------------------------------------------
print("\n=== CHECK 1: exact breach identity, random R^n inner-product spaces ===")
rng = np.random.default_rng(20261219)
max_err = 0.0
for trial in range(2000):
    n = rng.integers(2, 9)
    A = rng.normal(size=(n, n))
    G = A @ A.T + 0.1 * np.eye(n)  # random Gram (positive definite)
    ip = lambda u, v: float(u @ G @ v)
    s1, s2, b, f, mstar = (rng.normal(size=n) for _ in range(5))
    lam = rng.uniform(0.1, 3.0)
    kap = rng.uniform(0.1, 3.0)
    w1A, w1B, w2 = rng.uniform(0, 3, size=3)
    mA = b + w1A * s1
    mB = b + w1B * s1 + w2 * s2
    D = mB - mA
    rhoB = f - lam * mB
    rhostar = f - lam * mstar
    dW_direct = kap * (ip(mB - mstar, mB - mstar) - ip(mA - mstar, mA - mstar))
    e1, e2 = ip(s1, rhostar), ip(s2, rhostar)
    g1B, g2B = ip(s1, rhoB), ip(s2, rhoB)
    dW_ident = (2 * kap / lam) * ((w1B - w1A) * (e1 - g1B) + w2 * (e2 - g2B)) - kap * ip(D, D)
    max_err = max(max_err, abs(dW_direct - dW_ident) / (1 + abs(dW_direct)))
check("identity (H1-1) holds to rounding", max_err < 1e-10, f"max rel err = {max_err:.2e}")

# ---------------------------------------------------------------------------
# CHECK 2: symbolic closed form, linear marginal costs (Supp. Prop. prop:h1_linear)
# ---------------------------------------------------------------------------
print("\n=== CHECK 2: sympy, closed form with linear marginal costs ===")
lam, kap = sp.symbols('lambda kappa', positive=True)
s11, s12, s22 = sp.symbols('sigma11 sigma12 sigma22', real=True)
th1, th2, ga1, ga2 = sp.symbols('theta1 theta2 gamma1 gamma2', nonnegative=True)
P1, P2, E1, E2, w1A = sp.symbols('P1 P2 E1 E2 w1A', real=True)   # P_k=<s_k,rho_A>, E_k=<s_k,rho*>
dw1, w2 = sp.symbols('dw1 w2', real=True)
# FOCs: A: P1 = th1 + ga1 w1A ;  B: <s_k, rho_A - lam*Delta> = th_k + ga_k w_k^B
ipD1 = dw1 * s11 + w2 * s12   # <s1, Delta>
ipD2 = dw1 * s12 + w2 * s22   # <s2, Delta>
sol = sp.solve([sp.Eq(P1 - lam * ipD1, th1 + ga1 * (w1A + dw1)),
                sp.Eq(P2 - lam * ipD2, th2 + ga2 * w2)], [dw1, w2], dict=True)[0]
sol = {k_: v.subs(P1, th1 + ga1 * w1A) for k_, v in sol.items()}
normD = dw1**2 * s11 + 2 * dw1 * w2 * s12 + w2**2 * s22
# Delta W = kappa (2<Delta, m_A - m*> + ||Delta||^2), <s_k, m_A - m*> = (E_k - P_k)/lam
dW_direct = kap * (2 * (dw1 * (E1 - P1) + w2 * (E2 - P2)) / lam + normD)
dW_direct = sp.simplify(dW_direct.subs(P1, th1 + ga1 * w1A).subs(sol))
# closed form of Prop H1-2
D1 = lam * s11 + ga1
beta = lam * s12 / D1
MC1A = th1 + ga1 * w1A
g2A = P2
r = g2A - beta * MC1A
ed = E2 - beta * E1
dd = s22 - 2 * beta * s12 + beta**2 * s11
H = lam * (s22 - lam * s12**2 / D1) + ga2
w2cf = (g2A - th2) / H
dW_cf = kap * w2cf * (2 * (ed - r) / lam + w2cf * dd)
diff = sp.simplify(sp.together(dW_direct - dW_cf))
check("closed form (H1-2) == direct solution of FOC system", diff == 0, f"(simplified difference = {diff})")
check("twin exposure w2 closed form", sp.simplify(sol[w2] - w2cf) == 0)
check("incumbent response dw1 = -beta w2", sp.simplify(sol[dw1] + beta * sol[w2]) == 0)
# special case gamma1=gamma2=theta2=0, kappa=lam^2, E=0 (W_rho): ((beta th1)^2 - r^2)/sigma_{2|1}
spc = dW_cf.subs({ga1: 0, ga2: 0, th2: 0, kap: lam**2, E1: 0, E2: 0, w1A: 0})
r0 = (P2 - s12 / s11 * th1)
target = ((s12 / s11 * th1)**2 - r0**2) / (s22 - s12**2 / s11)
check("kinked-incumbent / frictionless-twin special case", sp.simplify(spc - target) == 0)

# ---------------------------------------------------------------------------
# Equilibrium solver on the Gaussian basis {z, sgn z}
# ---------------------------------------------------------------------------
GRAM = np.array([[1.0, K], [K, 1.0]])


def ipg(u, v):
    return float(np.asarray(u) @ GRAM @ np.asarray(v))


def mc_quad(gamma, ss):           # gross quadratic fee 0.5*gamma*u^2 on u = w s:  gamma*w*E s^2
    return lambda w: gamma * w * ss


def mc_kink(theta, Eabs):         # gross L1 fee theta|u|:  theta * E|s|  (w > 0)
    return lambda w: theta * Eabs


def mc_net_gauss(tau, sig0):      # netted L1 on u0 + w z, u0~N(0,sig0^2):  tau*sqrt(2/pi)*w/sqrt(sig0^2+w^2)
    return lambda w: tau * K * w / math.sqrt(sig0**2 + w**2)


def mc_net_sign(tau, sig0):       # netted L1 on u0 + w s, |s| = 1:  tau*(2 Phi(w/sig0) - 1)
    return lambda w: tau * (2 * norm.cdf(w / sig0) - 1)


def bisect(fun, lo, hi, it=200):
    flo = fun(lo)
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        fm = fun(mid)
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_eq(econ, MC1, MC2=None, N=1):
    """Price-taking equilibrium. econ: dict with lam, f, b, s1, s2 (coefficient vectors).
    MC2 is per-sleeve marginal cost; N identical twin sleeves (aggregate W2)."""
    lam, f, b, s1, s2 = (econ[k_] for k_ in ("lam", "f", "b", "s1", "s2"))
    f, b, s1, s2 = map(np.asarray, (f, b, s1, s2))

    def w1_given(W2):
        h = lambda w1: ipg(s1, f - lam * (b + w1 * s1 + W2 * s2)) - MC1(w1)
        if h(1e-14) <= 0:
            return 0.0
        hi = 1.0
        while h(hi) > 0:
            hi *= 2
        return bisect(h, 0.0, hi)

    if MC2 is None:
        return w1_given(0.0), 0.0

    def h2(W2):
        w1 = w1_given(W2)
        return ipg(s2, f - lam * (b + w1 * s1 + W2 * s2)) - MC2(W2 / N)

    if h2(1e-14) <= 0:
        return w1_given(0.0), 0.0
    hi = 1.0
    while h2(hi) > 0:
        hi *= 2
    W2 = bisect(h2, 0.0, hi)
    return w1_given(W2), W2


def stats(econ, w1, W2, sig_eta):
    lam = econ["lam"]
    m = np.asarray(econ["b"]) + w1 * np.asarray(econ["s1"]) + W2 * np.asarray(econ["s2"])
    rho = np.asarray(econ["f"]) - lam * m
    return dict(Wx=lam**2 * (ipg(m, m) + sig_eta**2), Wrho=ipg(rho, rho), m=m, rho=rho,
                g1=ipg(econ["s1"], rho), g2=ipg(econ["s2"], rho))


# ---------------------------------------------------------------------------
# CHECK 3: Monte Carlo time series confirms rho = f - lam m, Var(x), FOCs
# ---------------------------------------------------------------------------
print("\n=== CHECK 3: Monte Carlo time series of the economy ===")


def simulate(econ, w1, W2, sig_eta, T=2_000_000, seed=1):
    rg = np.random.default_rng(seed)
    z = rg.normal(size=T + 3)
    basis = lambda zz: np.vstack([zz, np.sign(zz)])          # (z, sgn z)
    Bz = basis(z)
    lam = econ["lam"]
    m = np.asarray(econ["b"]) @ Bz + w1 * (np.asarray(econ["s1"]) @ Bz) + W2 * (np.asarray(econ["s2"]) @ Bz)
    fz = np.asarray(econ["f"]) @ Bz
    eta = sig_eta * rg.normal(size=T + 3)
    epsp = rg.normal(size=T + 3)
    # index convention: Q[t] uses z[t-1]; dF[t+1] = f(z[t-1]) + eps'
    Q = np.empty(T + 3); Q[0] = 0
    Q[1:] = m[:-1] + eta[1:]
    dF = np.zeros(T + 3)
    dF[2:] = fz[:-2] + epsp[2:]
    F = np.cumsum(dF)
    p = F + lam * Q
    x = p - F
    t = np.arange(2, T + 1)
    dp_next = p[t + 1] - p[t]
    s1z = np.asarray(econ["s1"]) @ Bz[:, t - 1]
    s2z = np.asarray(econ["s2"]) @ Bz[:, t - 1]
    return dict(Varx=float(np.var(x[t])), Es1dp=float(np.mean(s1z * dp_next)),
                Es2dp=float(np.mean(s2z * dp_next)), se=float(np.std(s1z * dp_next) / math.sqrt(len(t))))


# informed economy (Main Remark rem:h1_informed): f = phi z, b = 0, s1 = z, s2 = sgn z
phi, sig_eta = 1.0, 1.0
INF = dict(lam=1.0, f=[phi, 0.0], b=[0.0, 0.0], s1=[1.0, 0.0], s2=[0.0, 1.0])
gam = 0.5
w1, W2 = solve_eq(INF, mc_quad(gam, 1.0), mc_quad(gam, 1.0))
st = stats(INF, w1, W2, sig_eta)
sim = simulate(INF, w1, W2, sig_eta)
print(f"  informed, smooth gamma={gam}: w1={w1:.5f} W2={W2:.5f}; theory Var(x)={st['Wx']:.5f}, MC Var(x)={sim['Varx']:.5f}")
print(f"  theory <s1,rho>={st['g1']:.5f} (MC1={gam*w1:.5f}); MC E[s1 dp]={sim['Es1dp']:.5f} (se {sim['se']:.4f})")
print(f"  theory <s2,rho>={st['g2']:.5f} (MC2={gam*W2:.5f}); MC E[s2 dp]={sim['Es2dp']:.5f}")
check("MC Var(x) matches lam^2(||m||^2+sig_eta^2)", abs(sim['Varx'] - st['Wx']) < 0.01)
check("MC E[s1 dp] matches <s1,rho> = MC1", abs(sim['Es1dp'] - st['g1']) < 5 * sim['se'] + 1e-3 and abs(st['g1'] - gam * w1) < 1e-9)
check("MC E[s2 dp] matches <s2,rho> = MC2", abs(sim['Es2dp'] - st['g2']) < 5 * sim['se'] + 1e-3 and abs(st['g2'] - gam * W2) < 1e-9)

# ---------------------------------------------------------------------------
# CHECK 4: the paper's own witness economy (Prop. mf_joint_sat) with W = Var(x)
# ---------------------------------------------------------------------------
print("\n=== CHECK 4: witness economy of Prop. joint_sat with the natural W = Var(x) ===")
JS = dict(lam=1.0, f=[0.0, 0.0], b=[1.0, 0.0], s1=[-1.0, 0.0], s2=[0.0, -1.0])
sig_eta_js = 1.0
st0 = stats(JS, *solve_eq(JS, lambda w: 0.0), sig_eta_js)
print(f"  tau=0: Var(x)={st0['Wx']:.5f} (minimum possible = sig_eta^2 = {sig_eta_js**2})")
check("joint_sat: tau=0 attains the minimum of Var(x) (premise W(P_A;0)>W-bar >= W(P_A;tau*) impossible)",
      abs(st0['Wx'] - sig_eta_js**2) < 1e-9)
sig0 = 1 / math.sqrt(2)
rows = []
for label, MC1, MC2 in [("smooth gamma=0.25", mc_quad(0.25, 1), mc_quad(0.25, 1)),
                        ("smooth gamma=1", mc_quad(1, 1), mc_quad(1, 1)),
                        ("smooth gamma=4", mc_quad(4, 1), mc_quad(4, 1)),
                        ("netted L1 tau=0.45", mc_net_gauss(0.45, sig0), mc_net_sign(0.45, sig0)),
                        ("netted L1 tau=1.0", mc_net_gauss(1.0, sig0), mc_net_sign(1.0, sig0))]:
    a = stats(JS, *solve_eq(JS, MC1), sig_eta_js)
    w1b, W2b = solve_eq(JS, MC1, MC2)
    bb = stats(JS, w1b, W2b, sig_eta_js)
    rows.append((label, a['Wx'], bb['Wx'], W2b))
    print(f"  {label:22s} Var_A={a['Wx']:.5f} Var_B={bb['Wx']:.5f} dVar={bb['Wx']-a['Wx']:+.5f} "
          f"({100*(bb['Wx']-a['Wx'])/a['Wx']:+.2f}%), twin W2={W2b:.4f}")


def closed_form(econ, th1, ga1, th2, ga2, w1A, rhoA, rhostar, kap):
    """Supp. Prop. prop:h1_linear closed form (interior incumbent, linear marginal costs)."""
    lam = econ["lam"]; s1 = np.asarray(econ["s1"]); s2 = np.asarray(econ["s2"])
    s11, s12, s22 = ipg(s1, s1), ipg(s1, s2), ipg(s2, s2)
    D1 = lam * s11 + ga1
    beta_ = lam * s12 / D1
    d = s2 - beta_ * s1
    MC1A = th1 + ga1 * w1A
    g2A = ipg(s2, rhoA)
    r_ = g2A - beta_ * MC1A
    ed = ipg(d, rhostar)
    H = lam * (s22 - lam * s12**2 / D1) + ga2
    w2 = (g2A - th2) / H
    return kap * w2 * (2 * (ed - r_) / lam + w2 * ipg(d, d)), w2, beta_, r_, ed


ok = True
for g in [0.05, 0.1, 0.2, 0.25, 0.3, 0.5, 1.0, 4.0]:
    w1A, _ = solve_eq(JS, mc_quad(g, 1)); a = stats(JS, w1A, 0.0, sig_eta_js)
    w1b, W2b = solve_eq(JS, mc_quad(g, 1), mc_quad(g, 1)); bb = stats(JS, w1b, W2b, sig_eta_js)
    cf, w2cf_, beta_, r_, ed = closed_form(JS, 0.0, g, 0.0, g, w1A, a['rho'], np.zeros(2), 1.0)
    ok &= abs((bb['Wx'] - a['Wx']) - cf) < 1e-8 and w1b > 0
print(f"  smooth-fee rows: numerical dVar equals closed form (H1-2): {ok}")
check("joint_sat smooth: dVar(x) equals closed form (H1-2)", ok)


def dvar_js(g):
    a = stats(JS, *solve_eq(JS, mc_quad(g, 1)), sig_eta_js)
    b_ = stats(JS, *solve_eq(JS, mc_quad(g, 1), mc_quad(g, 1)), sig_eta_js)
    return b_['Wx'] - a['Wx'], a['Wx']


gstar = bisect(lambda g: dvar_js(g)[0], 0.05, 1.0)
gs = np.linspace(0.01, gstar, 200)
best = max(gs, key=lambda g: dvar_js(g)[0] / dvar_js(g)[1])
print(f"  joint_sat smooth fee: awakening raises Var(x) iff gamma < gamma* = {gstar:.4f}; "
      f"largest relative rise {100*dvar_js(best)[0]/dvar_js(best)[1]:.3f}% at gamma={best:.3f}")
check("joint_sat: sign of dVar(x) is ambiguous (H1 is not implied by awakening)",
      dvar_js(0.1)[0] > 0 and dvar_js(1.0)[0] < 0)
# Without the awakening indicator, the incumbent's own term Var(u_1) = w1^2 E[s1^2] falls on awakening
ok = True
for g in [0.25, 1.0]:
    w1A, _ = solve_eq(JS, mc_quad(g, 1))
    w1b, _ = solve_eq(JS, mc_quad(g, 1), mc_quad(g, 1))
    print(f"  smooth gamma={g}: Var(u_1) A={w1A**2:.4f} -> B={w1b**2:.4f}")
    ok &= w1b**2 < w1A**2
check("joint_sat: incumbent's Var(u_1) falls when the twin awakens (incumbent retreats)", ok)
net_rows = [r_ for r_ in rows if r_[0].startswith("netted")]
print("  netted rows: dVar signs =", [f"{r_[2]-r_[1]:+.5f}" for r_ in net_rows])

# ---------------------------------------------------------------------------
# CHECK 5: fee-arbitrage vs fresh information (Supp. Cor. cor:h1_feearb), W_rho
# ---------------------------------------------------------------------------
print("\n=== CHECK 5: kinked incumbent + frictionless twin: dW_rho = ((beta th)^2 - r^2)/sigma_{2|1} ===")
theta = 0.3
ok_all = True
signs = []
for c in np.linspace(-0.9, 0.9, 19):
    # b = 5 z + c (sgn z - K z): incumbent stays interior; c moves the twin's fresh predictability r
    E = dict(lam=1.0, f=[0.0, 0.0], b=[5.0 - c * K, c], s1=[-1.0, 0.0], s2=[0.0, -1.0])
    MC1 = mc_kink(theta, K)                 # marginal cost theta*E|z| per unit exposure
    th1 = theta * K
    w1A, _ = solve_eq(E, MC1)
    a = stats(E, w1A, 0.0, 1.0)
    w1b, W2b = solve_eq(E, MC1, lambda w: 0.0)
    bb = stats(E, w1b, W2b, 1.0)
    s1v, s2v = np.array(E['s1']), np.array(E['s2'])
    beta_ = ipg(s1v, s2v) / ipg(s1v, s1v)
    dvec = s2v - beta_ * s1v
    r_ = ipg(dvec, a['rho'])
    pred = ((beta_ * th1)**2 - r_**2) / ipg(dvec, dvec)
    dWrho = bb['Wrho'] - a['Wrho']
    aw = a['g2'] > 0
    if aw:
        ok_all &= (w1b > 0) and abs(dWrho - pred) < 1e-8 and ((dWrho > 0) == (abs(r_) < beta_ * th1))
        signs.append(dWrho > 0)
    print(f"  c={c:+.2f}: awake={aw}, beta*th={beta_*th1:.4f}, r={r_:+.4f}, dW_rho={dWrho:+.6f}, formula={pred:+.6f}, w1B={w1b:.4f}")
check("fee-arbitrage formula and sign switch at |r| = beta*theta (interior incumbent)",
      ok_all and any(signs) and not all(signs))

# ---------------------------------------------------------------------------
# CHECK 6: informed economy (Main Remark rem:h1_informed): floor, copycat splitting, sizes
# ---------------------------------------------------------------------------
print("\n=== CHECK 6: informed economy f = phi z: twin floor, splitting, breach sizes ===")
phi, sig_eta = 1.0, 1.0
W0 = sig_eta**2 + phi**2
floor = sig_eta**2 + K**2 * phi**2
print(f"  W(P_A;0) = {W0:.5f}; twin floor sig^2 + (2/pi) phi^2 = {floor:.5f}")
# exact N=inf identity: ||m_B||^2 = K^2 phi^2 + (1-K^2) w1^2
ok = True
for w1 in np.linspace(0, phi, 11):
    W2 = K * (phi - w1)
    m = np.array([w1, W2])
    ok &= abs(ipg(m, m) - (K**2 * phi**2 + (1 - K**2) * w1**2)) < 1e-12
check("||m_B||^2 = (2/pi)phi^2 + (1-2/pi) w1^2 on the frictionless-twin locus", ok)


def calibrate(make, Wbar, lo=1e-6, hi=1e4):
    fun = lambda g: stats(INF, *solve_eq(INF, make(g)[0]), sig_eta)['Wx'] - Wbar
    return bisect(fun, lo, hi, it=120)


# Netted rules use a consistent background decomposition of eta (Var(eta) = sig_eta^2 = 1):
# the incumbent's firm nets against u0 ~ N(0, 1/2) (sig0 = 1/sqrt2); the twin bloc's firms
# together carry the other half, so each of N copycats nets against its own u0^(j,N) = kappa_N v_j
# with kappa_N = kappa_1/sqrt(N), kappa_1 = 1/sqrt2, v_j ~ N(0,1) (sd sqrt(0.5/N) each).
SIG0_INC = 1 / math.sqrt(2)


def sig0_twin(N):
    return math.sqrt(0.5 / N)


NET_ROWS = {}
for Wbar in [1.80, 1.70, 1.60]:
    print(f"  --- target W-bar = {Wbar} (required cut of excess variance {100*(W0-Wbar)/(W0-sig_eta**2):.1f}%) ---")
    for name, make in [("smooth quad", lambda g, N=1: (mc_quad(g, 1), mc_quad(g, 1))),
                       ("netted L1 (sig0=1/sqrt2)",
                        lambda g, N=1: (mc_net_gauss(g, SIG0_INC), mc_net_sign(g, sig0_twin(N))))]:
        try:
            g = calibrate(make, Wbar)
        except Exception as ex:
            print("   calib failed", ex); continue
        MC1, _ = make(g)
        a = stats(INF, *solve_eq(INF, MC1), sig_eta)
        line = f"   {name:24s} param={g:8.4f}  W_A={a['Wx']:.4f}"
        for N in [1, 10, 100, 10_000]:
            MC1, MC2 = make(g, N)
            bb = stats(INF, *solve_eq(INF, MC1, MC2, N=N), sig_eta)
            pct = 100 * (bb['Wx'] - a['Wx']) / a['Wx']
            NET_ROWS[(name, Wbar, N)] = pct
            line += f" | N={N}: W_B={bb['Wx']:.4f} ({pct:+.2f}%)"
        print(line)
        MC1, MC2 = make(g, 10**8)
        bb_inf = stats(INF, *solve_eq(INF, MC1, MC2, N=10**8), sig_eta)
        check(f"   W_B(N->inf) >= floor for {name}, W-bar={Wbar}", bb_inf['Wx'] >= floor - 1e-6,
              f"W_B={bb_inf['Wx']:.5f} floor={floor:.5f}; breach of W-bar: {bb_inf['Wx'] > Wbar}")
        print(f"   {name}: N=1e8 rise {100*(bb_inf['Wx']-a['Wx'])/a['Wx']:+.2f}%")

# cross-check of the netted rows against an independent two-equation solve (referee's netfix.py logic)
from scipy.optimize import brentq, fsolve


def netfix(Wbar, s0A, s0B, N):
    w1A = math.sqrt(Wbar - 1)
    mc1 = lambda t, w, s0: t * 2 * (w / s0) / math.sqrt(2 * math.pi * (1 + (w / s0)**2))
    mc2 = lambda t, w, s0: t * (2 * norm.cdf(w / s0) - 1)
    t = brentq(lambda t: (1 - w1A) - mc1(t, w1A, s0A), 1e-6, 100)
    Fn = lambda x: [1 - x[0] - K * x[1] - mc1(t, x[0], s0A), K - K * x[0] - x[1] - mc2(t, x[1] / N, s0B)]
    w1, W = fsolve(Fn, [w1A, 0.1], xtol=1e-13)
    WB = 1 + w1 * w1 + 2 * K * w1 * W + W * W
    return 100 * (WB - Wbar) / Wbar


ok = True
for Wbar in [1.80, 1.70, 1.60]:
    for N in [1, 10_000]:
        ref = netfix(Wbar, SIG0_INC, sig0_twin(N), N)
        ours = NET_ROWS[("netted L1 (sig0=1/sqrt2)", Wbar, N)]
        ok &= abs(ref - ours) < 1e-3
        print(f"  netted cross-check W-bar={Wbar} N={N}: solver {ours:+.4f}%  independent {ref:+.4f}%")
check("netted breach sizes agree with an independent solve", ok)

# (H3) in the worked instance: gross kink tau* = g-bar |u| with g-bar = sqrt(2/pi) phi
gstar_k = K * phi
a_star = stats(INF, *solve_eq(INF, mc_kink(gstar_k, K)), sig_eta)
b_star = stats(INF, *solve_eq(INF, mc_kink(gstar_k, K), mc_kink(gstar_k, 1.0), N=10**6), sig_eta)
print(f"  gross kink tau*=sqrt(2/pi)|u|: W_x(P_A;tau*)={a_star['Wx']:.5f} (1+(1-2/pi)^2={1+(1-K**2)**2:.5f}); "
      f"copycat bloc W_B={b_star['Wx']:.5f}")
check("worked instance: W_x(P_A;tau*) = 1+(1-2/pi)^2 and tau* locks the copycats",
      abs(a_star['Wx'] - (1 + (1 - K**2)**2)) < 1e-9 and abs(b_star['Wx'] - a_star['Wx']) < 1e-9)

# gross kink with g-bar: locks the twin
gbar = 0.5
MC1 = mc_kink(gbar, K)
a = stats(INF, *solve_eq(INF, MC1), sig_eta)
bb = stats(INF, *solve_eq(INF, MC1, mc_kink(gbar, 1.0), N=10**6), sig_eta)
print(f"  gross kink g-bar={gbar}: W_A={a['Wx']:.5f} (= 1+(phi - gbar*K)^2 = {1+(phi-gbar*K)**2:.5f}); twin bloc W_B={bb['Wx']:.5f}")
check("gross kink keeps copycat twins dormant (W_B = W_A)", abs(bb['Wx'] - a['Wx']) < 1e-9)

# strong smooth fee, single twin: (A) and (C) compatible without splitting
g = 50.0
a = stats(INF, *solve_eq(INF, mc_quad(g, 1)), sig_eta)
b1 = stats(INF, *solve_eq(INF, mc_quad(g, 1), mc_quad(g, 1), N=1), sig_eta)
binf = stats(INF, *solve_eq(INF, mc_quad(g, 1), mc_quad(g, 1), N=10**8), sig_eta)
print(f"  strong smooth gamma={g}: W_A={a['Wx']:.5f}, single twin W_B={b1['Wx']:.5f}, copycat bloc W_B={binf['Wx']:.5f}")
check("without splitting a strong smooth fee keeps P_A and the single twin below W-bar=1.2",
      a['Wx'] < 1.2 and b1['Wx'] < 1.2 and binf['Wx'] > 1.2)

# ---------------------------------------------------------------------------
# CHECK 7: distribution-free floor with heavy-tailed public state (Student-t_3)
# ---------------------------------------------------------------------------
print("\n=== CHECK 7: floor is distribution-free in z (Student-t_3 state, sample Hilbert space) ===")
rg = np.random.default_rng(7)
zt = rg.standard_t(3, size=400_000)
zt /= zt.std()
S1, S2, Fz = zt, np.sign(zt), phi * zt
ipm = lambda u, v: float(np.mean(u * v))
ok = True
for gam in [0.1, 1.0, 10.0]:
    # frictionless twin bloc (N=inf), smooth-quad incumbent; solve 2x2 linear FOCs in the sample space
    G2 = np.array([[ipm(S1, S1) + gam, ipm(S1, S2)], [ipm(S1, S2), ipm(S2, S2)]])
    rhs = np.array([ipm(S1, Fz), ipm(S2, Fz)])
    w1, W2 = np.linalg.solve(G2, rhs)
    mB = w1 * S1 + W2 * S2
    lhs = ipm(mB, mB)
    fl = ipm(S2, Fz)**2 / ipm(S2, S2)
    ok &= (lhs >= fl - 1e-12) and w1 >= 0 and W2 >= 0
    print(f"  gamma={gam}: ||m_B||^2={lhs:.5f} >= <s2,f>^2/||s2||^2={fl:.5f}  (w1={w1:.4f}, W2={W2:.4f})")
check("Cauchy-Schwarz floor holds under heavy tails", ok)

# ---------------------------------------------------------------------------
# CHECK 8: distribution-free variance identity and exact iff (Supp. Lemma lem:h1_distfree)
# ---------------------------------------------------------------------------
print("\n=== CHECK 8: Var(Q_A + D) - Var(Q_A) = Var(D) + 2 Cov(Q_A, D); iff threshold ===")
rg = np.random.default_rng(8)
ok = True
for corr_target in [-0.9, -0.5, -0.2, 0.0, 0.3]:
    QA = rg.standard_t(4, size=500_000)
    noise = rg.standard_t(4, size=500_000)
    D = 0.4 * (corr_target * QA / QA.std() + math.sqrt(1 - corr_target**2) * noise / noise.std())
    lhs = np.var(QA + D) - np.var(QA)
    rhs = np.var(D) + 2 * np.cov(QA, D, bias=True)[0, 1]
    corr = np.corrcoef(QA, D)[0, 1]
    thresh = -D.std() / (2 * QA.std())
    ok &= abs(lhs - rhs) < 1e-8 and ((lhs > 0) == (corr > thresh))
    print(f"  corr={corr:+.3f} threshold={thresh:+.3f}: dVar={lhs:+.5f} (identity err {abs(lhs-rhs):.1e})")
check("variance identity and iff threshold", ok)

# ---------------------------------------------------------------------------
print("\n=== SUMMARY ===")
npass = sum(ok for _, ok in RESULTS)
print(f"{npass}/{len(RESULTS)} checks passed")
if npass != len(RESULTS):
    for n_, ok in RESULTS:
        if not ok:
            print("  FAILED:", n_)
    raise SystemExit(1)
