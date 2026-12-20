"""check_dynamic.py -- numerical checks for Online Supplement Section app:h1_dynamic (feedback dynamics
and anticipating dealers): Target A = activation of feedback flow, Regime-A profitability of
pricing-error twins, the dynamic news-and-feedback class D; Target B = anticipating dealers,
the informational ceiling and its limits, announcements and pre-positioning.

Run from the bundle root:  .venv/bin/python -I scripts/theory_h1/check_dynamic.py
(exit code 1 on any FAIL)
"""
import math
import sys
import numpy as np
from numpy.polynomial import polynomial as P
from scipy.linalg import solve_discrete_lyapunov
from scipy.signal import lfilter
from scipy.optimize import brentq

FAILS = []


def check(name, cond, info=""):
    tag = "PASS" if cond else "FAIL"
    print(f"{tag}  {name}  {info}")
    if not cond:
        FAILS.append(name)


rng = np.random.default_rng(20261219)
SQ = np.sqrt(2 / np.pi)

# ---------------------------------------------------------------------------
# Canonical feedback economy:  x_t = a x_{t-1} + kappa * sum_i c_i ytilde_{i,t} + e_t,
# ytilde_{i,t} = r_i ytilde_{i,t-1} + x_{t-1}.  Gamma(z) = z (a + kappa sum c_i/(1-r_i z)).
# Psi = 1/(1-Gamma) = prod(1-r_i z) / D(z).
# ---------------------------------------------------------------------------


def rational_psi(a, kappa, groups):
    num = np.array([1.0])
    for _, r in groups:
        num = P.polymul(num, [1.0, -r])
    # z*(a*num + kappa*sum c_i prod_{j!=i}(1-r_j z))
    inner = a * num
    for i, (c, _) in enumerate(groups):
        pi = np.array([1.0])
        for j, (_, rj) in enumerate(groups):
            if j != i:
                pi = P.polymul(pi, [1.0, -rj])
        inner = P.polyadd(inner, kappa * c * pi)
    zinner = P.polymul([0.0, 1.0], inner)
    den = P.polysub(num, zinner)
    return num, den


def psi_coeffs(a, kappa, groups, n):
    num, den = rational_psi(a, kappa, groups)
    imp = np.zeros(n)
    imp[0] = 1.0
    return lfilter(num, den, imp)


def gamma_coeffs(a, kappa, groups, n):
    G = np.zeros(n)
    G[1] = a
    m = np.arange(n - 1)
    for c, r in groups:
        G[1:] += kappa * c * r ** m
    return G


def psi_recursion(G, n):
    psi = np.zeros(n)
    psi[0] = 1.0
    for j in range(1, n):
        psi[j] = np.dot(G[1:j + 1], psi[j - 1::-1][:j])
    return psi


def is_stable(a, kappa, groups):
    _, den = rational_psi(a, kappa, groups)
    roots = np.roots(den[::-1]) if len(den) > 1 else np.array([])
    # stability: all roots of den(z) outside the closed unit disk
    return np.all(np.abs(roots) > 1 + 1e-12)


def var_lyap(a, kappa, groups, sig2=1.0):
    K = len(groups)
    c = np.array([g[0] for g in groups])
    r = np.array([g[1] for g in groups])
    T = np.zeros((K + 1, K + 1))
    T[0, 0] = a
    T[0, 1:] = kappa * c
    T[1:, 0] = a
    T[1:, 1:] = np.diag(r) + kappa * np.outer(np.ones(K), c)
    R = np.ones((K + 1, 1))
    Sig = solve_discrete_lyapunov(T, sig2 * R @ R.T)
    return Sig[0, 0]


def budget(a, kappa, groups):
    return a + kappa * sum(c / (1 - r) for c, r in groups)


def mu_slope(a, kappa, groups):
    return a + kappa * sum(c / (1 - r) ** 2 for c, r in groups)


def var_one_group(a, kappa, w, r, sig2=1.0):
    num = (1 - r ** 2) * (1 - a * r) - 2 * kappa * r * w
    den = (1 - a * r) * ((1 - a) * (1 - r) - kappa * w) * ((1 + a) * (1 + r) + kappa * w)
    return sig2 * num / den


print("=== Target A: dynamic feedback economy ===")

# A0: rational psi agrees with the convolution recursion
for trial in range(5):
    K = rng.integers(1, 4)
    groups = [(rng.uniform(0, 0.3), rng.uniform(0, 0.9)) for _ in range(K)]
    a = rng.uniform(0, 0.5)
    while budget(a, 0.7, groups) >= 0.95:  # keep the stable (S<1) region
        groups = [(c / 2, r) for c, r in groups]
    n = 300
    p1 = psi_coeffs(a, 0.7, groups, n)
    p2 = psi_recursion(gamma_coeffs(a, 0.7, groups, n), n)
    check(f"A0 psi rational==recursion trial{trial}", np.max(np.abs(p1 - p2)) < 1e-9,
          f"maxdiff={np.max(np.abs(p1 - p2)):.1e}")

# A1: positive feedback monotonicity, lower bound, sandwich, budget increment
ok_all = True
worst = {}
n = 6000
n_trials = 400
for trial in range(n_trials):
    K = rng.integers(0, 4)
    kappa = rng.uniform(0.2, 1.5)
    a = rng.uniform(0, 0.6)
    groups = [(rng.uniform(0, 1), rng.uniform(0, 0.95)) for _ in range(K)]
    r2 = rng.uniform(0, 0.95)
    c2 = rng.uniform(0, 1)
    # rescale feedback so S_B < 1
    SA = budget(a, kappa, groups)
    SB = SA + kappa * c2 / (1 - r2)
    target = rng.uniform(max(a, 0.05) + 1e-3, 0.97) if SB > 0.97 else SB
    if SB > target:
        s = (target - a) / (SB - a)
        groups = [(c * s, r) for c, r in groups]
        c2 *= s
    SA = budget(a, kappa, groups)
    SB = budget(a, kappa, groups + [(c2, r2)])
    sig2 = rng.uniform(0.5, 2)
    psiA = psi_coeffs(a, kappa, groups, n)
    psiB = psi_coeffs(a, kappa, groups + [(c2, r2)], n)
    VA = var_lyap(a, kappa, groups, sig2) if K > 0 else sig2 / (1 - a ** 2)
    VB = var_lyap(a, kappa, groups + [(c2, r2)], sig2)
    # coefficientwise domination
    dom = np.all(psiB >= psiA - 1e-12) and np.all(psiA >= -1e-14)
    # simple lower bound
    LB1 = sig2 * kappa * c2 * (2 * psiA[1] + kappa * c2)
    # sharper bound: delta = coefficients of kappa c2 z Psi_A^2/(1-r2 z)
    PsiA2 = np.convolve(psiA, psiA)[:n]
    geo = r2 ** np.arange(n)
    delta = np.zeros(n)
    delta[1:] = kappa * c2 * np.convolve(PsiA2, geo)[: n - 1]
    LB2 = sig2 * (2 * np.dot(psiA, delta) + np.dot(delta, delta))
    # sandwich
    muB = mu_slope(a, kappa, groups + [(c2, r2)])
    lo = sig2 / ((1 - SB) * (1 - SB + np.pi * muB))
    hi = sig2 / (1 - SB) ** 2
    lyap_ok = abs(VB - sig2 * np.dot(psiB, psiB)) < 1e-6 * VB
    cond = dom and (VB - VA >= LB2 * (1 - 1e-9) - 1e-12) and (LB2 >= LB1 * (1 - 1e-9) - 1e-12) \
        and (lo <= VB * (1 + 1e-9)) and (VB <= hi * (1 + 1e-9)) and lyap_ok and (VB > VA)
    if not cond:
        ok_all = False
        print("  A1 failure detail", trial, dom, VB - VA, LB1, LB2, lo, VB, hi, lyap_ok, SB)
check("A1 positive-feedback: psi_B>=psi_A, Var_B-Var_A>=LB2>=LB1>0, sandwich, Lyapunov",
      ok_all, f"({n_trials} random configurations)")

# exact budget increment
check("A1 budget increment S_B-S_A = kappa c/(1-r2)",
      abs(budget(0.3, 0.8, [(0.2, 0.5), (0.1, 0.9)]) - budget(0.3, 0.8, [(0.2, 0.5)]) - 0.8 * 0.1 / 0.1) < 1e-12)

# one-group closed form
ok = True
for trial in range(200):
    a = rng.uniform(0, 0.9)
    r = rng.uniform(0, 0.95)
    kappa = rng.uniform(0.1, 2)
    wmax = (1 - a) * (1 - r) / kappa
    w = rng.uniform(0, 0.99) * wmax
    v1 = var_one_group(a, kappa, w, r)
    v2 = var_lyap(a, kappa, [(w, r)])
    ok &= abs(v1 - v2) < 1e-9 * v2
check("A1 one-group closed-form variance == Lyapunov", ok, "(200 draws)")

# blow-up near S=1 (one incumbent + twin), explicit lower bound grows
a, kappa = 0.2, 1.0
inc = [(0.15, 0.5)]
r2 = 0.8
SA = budget(a, kappa, inc)
cstar = (1 - SA) * (1 - r2) / kappa
vals = []
for frac in [0.5, 0.9, 0.99, 0.999]:
    VB = var_lyap(a, kappa, inc + [(frac * cstar, r2)])
    vals.append(VB)
print("   Var_B as twin weight -> budget-critical weight:", [f"{v:.3f}" for v in vals])
check("A1 Var_B increasing and unbounded as S_B -> 1", all(np.diff(vals) > 0) and vals[-1] > 50 * vals[0])

# A2: first-order derivative formula (any signs)


def dvar_formula(a, kappa, groups, r2, sig2=1.0, n=8000):
    psi = psi_coeffs(a, kappa, groups, n)
    # autocovariances gamma(h) = sig2 sum psi_j psi_{j+h}
    f = np.fft.rfft(np.concatenate([psi, np.zeros(n)]))
    acov = np.fft.irfft(f * np.conj(f))[:n] * sig2
    # G = sum_l sum_m psi_l r2^m gamma(l+m+1)
    # inner(h) = sum_m r2^m gamma(h+m) computed backward
    inner = np.zeros(n + 1)
    for h in range(n - 1, -1, -1):
        inner[h] = acov[h] + r2 * inner[h + 1]
    G = np.dot(psi[: n - 1], inner[1:n])
    return 2 * kappa * G


ok = True
for trial in range(60):
    K = rng.integers(0, 3)
    kappa = rng.uniform(0.3, 1.2)
    a = rng.uniform(-0.3, 0.6)
    groups = [(rng.uniform(-0.3, 0.4), rng.uniform(0, 0.9)) for _ in range(K)]
    if not is_stable(a, kappa, groups):
        continue
    r2 = rng.uniform(0, 0.9)
    h = 1e-5
    if not (is_stable(a, kappa, groups + [(h, r2)]) and is_stable(a, kappa, groups + [(-h, r2)])):
        continue
    if K == 0:
        groups_l = [(0.0, 0.3)]
    else:
        groups_l = groups
    fd = (var_lyap(a, kappa, groups_l + [(h, r2)]) - var_lyap(a, kappa, groups_l + [(-h, r2)])) / (2 * h)
    fo = dvar_formula(a, kappa, groups_l, r2)
    ok &= abs(fd - fo) < 1e-5 * max(1, abs(fd))
check("A2 first-order formula dVar/dc = 2 kappa sum psi_l r2^m gamma(l+m+1) (mixed signs)", ok)

# A2: AR(1) + zero-memory twin exact harmless interval [-2a/kappa, 0]
a, kappa = 0.4, 0.8
VA = 1 / (1 - a ** 2)
cs = np.linspace(-(1 + a) / kappa + 1e-3, (1 - a) / kappa - 1e-3, 2001)
VB = 1 / (1 - (a + kappa * cs) ** 2)
harmless = cs[VB <= VA + 1e-12]
check("A2 AR(1)+zero-memory twin: harmless set = [-2a/kappa, 0]",
      abs(harmless.min() + 2 * a / kappa) < 2e-3 and abs(harmless.max()) < 2e-3,
      f"numerical [{harmless.min():.4f},{harmless.max():.4f}] vs [{-2 * a / kappa:.4f},0]")

# A2: contrarian twin with memory, positive incumbents: locally harmless, harmful for large weight
a, kappa = 0.3, 1.0
inc = [(0.2, 0.5)]
VA = var_lyap(a, kappa, inc)
r2 = 0.8
G0 = dvar_formula(a, kappa, inc, r2)
grid = -np.linspace(0, 1.5, 3001)[1:]
VBs = []
for c in grid:
    gr = inc + [(c, r2)]
    VBs.append(var_lyap(a, kappa, gr) if is_stable(a, kappa, gr) else np.inf)
VBs = np.array(VBs)
harm = grid[VBs > VA]
cstar = harm.max() if harm.size else np.nan
print(f"   A2 instance a=0.3,kappa=1,(w1,r1)=(0.2,0.5), contrarian twin r2=0.8: dVar/dc(0)={G0:.4f}, "
      f"Var_A={VA:.4f}, min Var_B={VBs.min():.4f} at c={grid[np.argmin(VBs)]:.3f}, harmless for c in ({cstar:.3f},0)")
check("A2 contrarian twin lowers Var locally (derivative>0) and raises it for large |c|",
      G0 > 0 and VBs[0] < VA and np.isfinite(cstar))
# contrarian destabilization point
cdest = [c for c in grid if not is_stable(a, kappa, inc + [(c, r2)])]
print(f"   contrarian twin destabilizes at c <= {max(cdest) if cdest else 'none in grid'}")

# A2 aside: profitability of a feedback twin in the canonical model with random-walk F
# g(+twin) = sum_m r2^m (gamma(m+2)-gamma(m+1))


def g_feedback_twin(a, kappa, groups, r2, n=8000):
    psi = psi_coeffs(a, kappa, groups, n)
    f = np.fft.rfft(np.concatenate([psi, np.zeros(n)]))
    acov = np.fft.irfft(f * np.conj(f))[:n]
    m = np.arange(n - 2)
    return np.sum(r2 ** m * (acov[m + 2] - acov[m + 1]))


for (a_, inc_, r2_) in [(0.3, [(0.2, 0.5)], 0.0), (0.3, [(0.2, 0.5)], 0.8), (0.05, [(0.04, 0.95)], 0.5)]:
    gmom = g_feedback_twin(a_, 1.0, inc_, r2_)
    print(f"   momentum-twin gross marginal profit (a={a_},inc={inc_},r2={r2_}): {gmom:+.4f}  (contrarian twin: {-gmom:+.4f})")

# A2b (Prop. D3): Kaluza -> psi nonincreasing, autocovariance nonincreasing, momentum twins on x never
# strictly profitable, contrarian twins weakly profitable (random-walk fundamental, positive feedback)
ok = True
maxinc = -1e9
maxg = -1e9
for trial in range(1500):
    K = rng.integers(1, 4)
    kappa = 1.0
    a = rng.uniform(0, 0.9)
    groups = [(rng.uniform(0, 1), rng.uniform(0, 0.99)) for _ in range(K)]
    S = budget(a, kappa, groups)
    if S >= 0.99:
        s_ = (rng.uniform(max(a, 0.0) + 0.01, 0.985) - a) / (S - a)
        groups = [(c * s_, r) for c, r in groups]
    if budget(a, kappa, groups) >= 1:
        continue
    n = 12000
    psi = psi_coeffs(a, kappa, groups, n)
    # Kaluza ingredients: R_n = 1 - sum_{j<=n} Gamma_j positive and log-convex
    G = gamma_coeffs(a, kappa, groups, 400)
    R = 1 - np.cumsum(G)
    lc = np.all(R[1:-1] ** 2 <= R[:-2] * R[2:] * (1 + 1e-10) + 1e-15) and np.all(R > 0)
    f = np.fft.rfft(np.concatenate([psi, np.zeros(n)]))
    acov = np.fft.irfft(f * np.conj(f))[:n]
    inc_psi = np.max(np.diff(psi[:3000]))
    inc_g = np.max(np.diff(acov[:3000])) / acov[0]
    r2 = rng.uniform(0, 0.99)
    mm = np.arange(n - 2)
    gmom = np.sum(r2 ** mm * (acov[mm + 2] - acov[mm + 1])) / acov[0]
    ok &= lc and inc_psi <= 1e-12 and inc_g <= 1e-12 and gmom <= 1e-12
    maxinc = max(maxinc, inc_g)
    maxg = max(maxg, gmom)
check("A2b (Kaluza) R log-convex, psi and gamma_x nonincreasing, momentum twin g<=0 (1500 configs)", ok,
      f"max normalized gamma increment={maxinc:.1e}, max normalized momentum g={maxg:.2e}")


def g_contra_B(a, kappa, inc, c, r2, n=20000):
    psi = psi_coeffs(a, kappa, inc + [(c, r2)], n)
    f = np.fft.rfft(np.concatenate([psi, np.zeros(n)]))
    acov = np.fft.irfft(f * np.conj(f))[:n]
    mm = np.arange(n - 2)
    return -np.sum(r2 ** mm * (acov[mm + 2] - acov[mm + 1]))


for (a_, inc_, r2_, lo_) in [(0.3, [(0.2, 0.5)], 0.8, -1.0), (0.3, [(0.2, 0.5)], 0.0, -0.6)]:
    c0 = brentq(lambda c: g_contra_B(a_, 1.0, inc_, c, r2_), lo_, -1e-4)
    VA_ = var_lyap(a_, 1.0, inc_)
    VB_ = var_lyap(a_, 1.0, inc_ + [(c0, r2_)])
    print(f"   free-entry contrarian bloc (zero cost) a={a_}, inc={inc_}, r2={r2_}: kernel weight {c0:.4f}, "
          f"Var_A={VA_:.4f} -> Var_B={VB_:.4f} ({100 * (VB_ / VA_ - 1):+.2f}%)")
    check(f"A2b free-entry contrarian bloc lowers Var (r2={r2_})", VB_ < VA_)

# ---------------------------------------------------------------------------
# A3/A4: dynamic news class = static class L with lambda_eff = kappa (1-psi_1),
# W_x = ||psi||^2 (sig_n^2 + kappa^2 ||m||^2)
# ---------------------------------------------------------------------------
print("=== Target A: news + feedback class (dynamic L) ===")


def simulate_news(a, kappa, groups, w1, W2, phi, sig_eps, sig_eta, T, seed):
    rg = np.random.default_rng(seed)
    z = rg.standard_normal(T + 2)
    eps = sig_eps * rg.standard_normal(T + 2)
    eta = sig_eta * rg.standard_normal(T + 2)
    epsF = rg.standard_normal(T + 2)
    zl = np.concatenate([[0.0], z[:-1]])  # z_{t-1}
    e = eps + kappa * eta + kappa * (w1 * zl + W2 * np.sign(zl))
    num, den = rational_psi(a, kappa, groups)
    x = lfilter(num, den, e)
    dF = phi * zl + epsF  # Delta F_t = f(z_{t-2})? no: F_{t+1}-F_t = f(z_{t-1}); index t+1
    return z, zl, x, epsF


a, kappa = 0.2, 1.0
inc = [(0.2, 0.5)]
phi, sig_eps, sig_eta = 1.0, 0.5, 1.0
w1, W2 = 0.6, 0.3
T = 2_000_000
z, zl, x, epsF = simulate_news(a, kappa, inc, w1, W2, phi, sig_eps, sig_eta, T, 7)
burn = 1000
t = np.arange(burn, T)
# signal for trade at t: s(z_{t-1}) = s(zl[t]); Delta p_{t+1} = phi z_{t-1} + epsF_{t+1} + x_{t+1} - x_t
dp = phi * zl[t] + epsF[t + 1] + x[t + 1] - x[t]
g1_mc = np.mean(zl[t] * dp)
g2_mc = np.mean(np.sign(zl[t]) * dp)
psi = psi_coeffs(a, kappa, inc, 4000)
lam_eff = kappa * (1 - psi[1])
iota1, iota2 = phi, phi * SQ
m_dot_z = w1 + W2 * SQ
m_dot_s = w1 * SQ + W2
g1_th = iota1 - lam_eff * m_dot_z
g2_th = iota2 - lam_eff * m_dot_s
mnorm2 = w1 ** 2 + W2 ** 2 + 2 * w1 * W2 * SQ
Wx_th = np.dot(psi, psi) * (sig_eps ** 2 + kappa ** 2 * sig_eta ** 2 + kappa ** 2 * mnorm2)
Wx_mc = np.var(x[t])


def batch_se(v, nb=200):
    b = v[: len(v) // nb * nb].reshape(nb, -1).mean(axis=1)
    return b.std(ddof=1) / np.sqrt(nb)


se1 = batch_se(zl[t] * dp)
se2 = batch_se(np.sign(zl[t]) * dp)
check("A3 reduction: g_1 = <s1, f - kappa(1-psi1) m> (Monte Carlo)", abs(g1_mc - g1_th) < 4 * se1,
      f"MC={g1_mc:.4f} theory={g1_th:.4f} se={se1:.4f}")
check("A3 reduction: g_2 = <s2, f - kappa(1-psi1) m> (Monte Carlo)", abs(g2_mc - g2_th) < 4 * se2,
      f"MC={g2_mc:.4f} theory={g2_th:.4f} se={se2:.4f}")
sev = batch_se((x[t] - x[t].mean()) ** 2)
check("A3 reduction: W_x = ||psi||^2 (sig_n^2 + kappa^2||m||^2) (Monte Carlo)", abs(Wx_mc - Wx_th) < 4 * sev,
      f"MC={Wx_mc:.4f} theory={Wx_th:.4f} se={sev:.4f}")

# --- static-class solver (used for both A and B) ---


def solve_L(lam, Gram, iota, theta, gam, bvec=None):
    """Equilibrium of class L with linear marginal costs theta_k + gam_k w (n<=3), exact active set."""
    n = len(iota)
    if bvec is None:
        bvec = np.zeros(n)
    H = lam * Gram + np.diag(gam)
    q = iota - lam * bvec - theta  # gradient of -Phi at 0 is q - H w
    best = None
    for mask in range(1 << n):
        S = [k for k in range(n) if mask >> k & 1]
        w = np.zeros(n)
        if S:
            HS = H[np.ix_(S, S)]
            if abs(np.linalg.det(HS)) < 1e-14:
                continue
            w[S] = np.linalg.solve(HS, q[S])
            if np.any(w[S] < -1e-13):
                continue
        grad = q - H @ w  # = g_k - MC_k
        Sc = [k for k in range(n) if k not in S]
        if all(grad[k] <= 1e-12 for k in Sc):
            best = np.maximum(w, 0)
            break
    if best is None:
        raise RuntimeError("no KKT point")
    return best


Gram2 = np.array([[1.0, SQ], [SQ, 1.0]])


def Wx_static(lam, w, Gram, sig_eta):
    return lam ** 2 * (w @ Gram @ w + sig_eta ** 2)


# validate solver against the paper's static numbers (Remark h1_informed)
paper = {1.8: (1.77, 2.43), 1.7: (3.39, 5.32), 1.6: (5.18, 9.29)}
for Wbar, (p1, pinf) in paper.items():
    gam = 1 / np.sqrt(Wbar - 1) - 1  # (1/(1+gam))^2 = Wbar-1 with lam=phi=sig=1
    wA = solve_L(1.0, np.array([[1.0]]), np.array([1.0]), np.array([0.0]), np.array([gam]))
    WA = Wx_static(1.0, wA, np.array([[1.0]]), 1.0)
    wB = solve_L(1.0, Gram2, np.array([1.0, SQ]), np.zeros(2), np.array([gam, gam]))
    WB = Wx_static(1.0, wB, Gram2, 1.0)
    wBi = solve_L(1.0, Gram2, np.array([1.0, SQ]), np.zeros(2), np.array([gam, 1e-12]))
    WBi = Wx_static(1.0, wBi, Gram2, 1.0)
    check(f"solver reproduces static paper breach at Wbar={Wbar}",
          abs(WA - Wbar) < 1e-9 and abs(100 * (WB / WA - 1) - p1) < 0.006 and abs(100 * (WBi / WA - 1) - pinf) < 0.006,
          f"single {100 * (WB / WA - 1):.2f}% (paper {p1}), bloc {100 * (WBi / WA - 1):.2f}% (paper {pinf})")

# dynamic instance: kappa=1, a=0.2, one feedback group (0.2,0.5), sig_eps=0, sig_eta=1, phi=1, s1=z, s2=sgn z
a, kappa = 0.2, 1.0
inc = [(0.2, 0.5)]
sig_eps, sig_eta, phi = 0.0, 1.0, 1.0
psi = psi_coeffs(a, kappa, inc, 6000)
P2 = np.dot(psi, psi)
psi1 = psi[1]
lam_e = kappa * (1 - psi1)
sn2 = sig_eps ** 2 + kappa ** 2 * sig_eta ** 2


def Wdyn(w, Gram):
    return P2 * (sn2 + kappa ** 2 * (w @ Gram @ w))


floor_dyn = P2 * (sn2 + (phi * SQ) ** 2 / (1 - psi1) ** 2)
w1_0 = phi / lam_e
W_A0 = Wdyn(np.array([w1_0]), np.array([[1.0]]))
gbar = SQ * phi
theta1 = gbar * SQ  # kink gbar|u| on s1=z: theta = gbar E|z|
w1_k = (phi - theta1) / lam_e
W_Ak = Wdyn(np.array([w1_k]), np.array([[1.0]]))
print(f"   dynamic instance: S={budget(a, kappa, inc):.3f}, psi1={psi1:.3f}, ||psi||^2={P2:.4f}, lambda_eff={lam_e:.3f}")
print(f"   W_x(P_A;0)={W_A0:.4f}, floor={floor_dyn:.4f}, W_x(P_A;kink)={W_Ak:.4f}  -> (F)&(H3) window [{W_Ak:.4f},{floor_dyn:.4f})")
check("A4 dynamic instance: window W(P_A;kink) < floor < W(P_A;0)", W_Ak < floor_dyn < W_A0)
# twin dormant at tau=0
g2_0 = phi * SQ - lam_e * w1_0 * SQ
check("A4 copycat dormant at baseline (g2=0)", abs(g2_0) < 1e-12)
# floor holds and is approached by copycat blocs under growing smooth fees
okf = True
outs = []
for gam in [0.0, 0.5, 2.0, 10.0, 100.0, 1e4]:
    for N in [1, 10, 1e6]:
        w = solve_L(lam_e, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gam, gam / N]))
        Wb = Wdyn(w, Gram2)
        muB = (gam / N) * (w[1] / N) * N if w[1] > 0 else 0.0  # per-copycat MC = (gam/N) W2  (each w=W2/N, gam_k=gam)
        muB = gam * w[1] / N
        fl_mu = P2 * (sn2 + max(phi * SQ - muB, 0) ** 2 / (1 - psi1) ** 2)
        okf &= Wb >= fl_mu * (1 - 1e-9)
        if N == 1e6:
            outs.append(Wb)
w = solve_L(lam_e, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([1e6, 1e-9]))
outs.append(Wdyn(w, Gram2))
check("A4 copycat bloc respects floor with its own mu_B (any fee size, N in {1,10,1e6})", okf)
print("   bloc outcome as smooth incumbent fee grows (N=1e6; last: gamma=1e6, N=inf):", [f"{v:.4f}" for v in outs], " floor", f"{floor_dyn:.4f}")
check("A4 bloc outcome -> floor as smooth fee -> inf", abs(outs[-1] - floor_dyn) < 1e-3)

# calibrated breaches in the dynamic instance
for Wbar in [W_A0 * 0.95, (W_A0 + floor_dyn) / 2, floor_dyn * 1.0]:
    f = lambda g: Wdyn(solve_L(lam_e, np.array([[1.0]]), np.array([phi]), np.zeros(1), np.array([g])), np.array([[1.0]])) - Wbar
    gam = brentq(f, 0, 1e6)
    wA = solve_L(lam_e, np.array([[1.0]]), np.array([phi]), np.zeros(1), np.array([gam]))
    WA = Wdyn(wA, np.array([[1.0]]))
    wB = solve_L(lam_e, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gam, gam]))
    wBi = solve_L(lam_e, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gam, 1e-12]))
    print(f"   calibrated Wbar={Wbar:.4f}: gamma={gam:.4f}, single twin +{100 * (Wdyn(wB, Gram2) / WA - 1):.2f}%, "
          f"bloc +{100 * (Wdyn(wBi, Gram2) / WA - 1):.2f}%")

# A5: awakening of a positive-feedback dormant group raises W_x for every rule in the news class
ok = True
rows = []
for (theta_rule, gam_rule) in [(0.0, 0.0), (0.0, 0.5), (0.3, 0.0), (theta1, 0.0), (0.2, 2.0)]:
    for (c2, r2) in [(0.05, 0.0), (0.1, 0.8), (0.15, 0.3)]:
        grpB = inc + [(c2, r2)]
        if budget(a, kappa, grpB) >= 1:
            continue
        psiB = psi_coeffs(a, kappa, grpB, 6000)
        lamB = kappa * (1 - psiB[1])
        wA = solve_L(lam_e, np.array([[1.0]]), np.array([phi]), np.array([theta_rule * SQ]), np.array([gam_rule]))
        wB = solve_L(lamB, np.array([[1.0]]), np.array([phi]), np.array([theta_rule * SQ]), np.array([gam_rule]))
        WA = P2 * (sn2 + kappa ** 2 * wA[0] ** 2)
        WB = np.dot(psiB, psiB) * (sn2 + kappa ** 2 * wB[0] ** 2)
        ok &= (WB > WA) and (wB[0] >= wA[0] - 1e-12)
        rows.append((theta_rule, gam_rule, c2, r2, WA, WB))
check("A5 positive-feedback awakening raises W_x under every tested rule; news exposure weakly rises", ok)
for rrow in rows[:4]:
    print("   rule(theta,gamma)=(%.3f,%.2f) twin(c,r)=(%.2f,%.1f): W_A=%.4f W_B=%.4f (+%.2f%%)" %
          (rrow[0], rrow[1], rrow[2], rrow[3], rrow[4], rrow[5], 100 * (rrow[5] / rrow[4] - 1)))

# monotone comparative statics ||m|| nonincreasing in lambda (random QPs)
ok = True
for trial in range(300):
    n_ = 3
    A_ = rng.standard_normal((n_, 5))
    Gm = A_ @ A_.T / 5
    io = rng.standard_normal(n_)
    th = rng.uniform(0, 0.5, n_)
    gm = rng.uniform(0, 1, n_)
    b = rng.standard_normal(n_) * 0.3
    # signals as columns; b expressed in signal coords so that ||m||^2 = (w+b)^T Gm (w+b)
    l1, l2 = sorted(rng.uniform(0.1, 3, 2))
    w1_ = solve_L(l1, Gm, io, th, gm, Gm @ b)
    w2_ = solve_L(l2, Gm, io, th, gm, Gm @ b)
    n1 = (w1_ + b) @ Gm @ (w1_ + b)
    n2 = (w2_ + b) @ Gm @ (w2_ + b)
    ok &= n2 <= n1 + 1e-9
check("A5 lemma: ||m_lambda|| nonincreasing in lambda (300 random QPs)", ok)

# ---------------------------------------------------------------------------
# Target B: anticipating dealers
# ---------------------------------------------------------------------------
print("=== Target B: anticipating dealers and announced fees ===")
# B1: kink gbar|u| locks the copycat for every lambda>0 (instance phi=1)
ok = True
for lam in [0.1, 0.25, 0.5, 1, 2, 4, 10]:
    wA = solve_L(lam, np.array([[1.0]]), np.array([phi]), np.array([theta1]), np.array([0.0]))
    w_full = solve_L(lam, Gram2, np.array([phi, phi * SQ]), np.array([theta1, gbar * 1.0]), np.array([0.0, 0.0]))
    g2 = phi * SQ - lam * wA[0] * SQ
    ok &= abs(g2 - SQ * (2 / np.pi) * phi) < 1e-12 and w_full[1] == 0 and g2 < gbar
check("B1 kink gbar|u| locks copycat for every lambda; g2=(2/pi)sqrt(2/pi)phi lambda-free", ok)
# B1: netted L1 fee: copycat awakens for every lambda (marginal netted fee 0 < g2)
ok = True
sig0 = np.sqrt(0.5)
for lam in [0.25, 1, 4]:
    tl = 0.5
    # incumbent netted cost marginal: tl*SQ*w/sqrt(sig0^2+w^2); solve phi - lam w = MC
    h = lambda w: phi - lam * w - tl * SQ * w / np.sqrt(sig0 ** 2 + w ** 2)
    w1n = brentq(h, 0, phi / lam)
    g2 = SQ * (phi - lam * w1n)
    ok &= g2 > 0
check("B1 netted L1 fee: copycat awakens for every lambda (g2>0=netted marginal fee)", ok)
# B1 scope: the lambda-free ceiling equals gbar only for s2 = sgn z.  The tail signal
# s = 1{z>3} - P(z>3) is nonnegatively correlated with z and sgn z, dormant at tau = 0 (rho_0 = 0),
# and has iota/mu ~ 1.64 phi > gbar; under tau* = gbar|u| its normalized margin is (2/pi) iota/mu ~ 1.05 phi.
from scipy.stats import norm as _norm
_p = _norm.sf(3.0)
_iota = phi * _norm.pdf(3.0)                      # <s, phi z> = phi E[z 1{z>3}]
_mu = 2 * _p * (1 - _p)                            # E|1{z>3} - p|
_corr_z = _norm.pdf(3.0)                           # <s, z>
_corr_sgn = _p                                     # <s, sgn z> = P(z>3) - p E[sgn z] = p
_ratio = _iota / _mu
_margin = (2 / np.pi) * _ratio                     # rho_A = (phi - lambda w1) z = (2/pi) phi z under tau*
print(f"   tail signal 1{{z>3}}-P(z>3): iota/mu = {_ratio:.4f} phi, normalized margin under tau* = {_margin:.4f} phi, gbar = {SQ:.4f} phi")
check("B1 scope: tail signal is nonnegatively correlated, iota/mu ~ 1.64 phi > gbar, margin under tau* ~ 1.05 phi > gbar",
      _corr_z >= 0 and _corr_sgn >= 0 and round(_ratio, 2) == 1.64 and round(_margin, 2) == 1.05 and _margin > SQ)

# B2: anticipating Kyle+inventory dealer lambda = lam0 + <f,m>/(||m||^2+sig^2), lam0=1/2 -> lambda_A(0)=1


def dealer_rule(w, Gram, fvec, lam0=0.5, sig2=1.0):
    return lam0 + (fvec @ w) / (w @ Gram @ w + sig2)


def fixed_point(Gram, iota, theta, gam, fvec, lam0=0.5, grid=np.linspace(0.02, 6, 600)):
    hvals = []
    for lam in grid:
        w = solve_L(lam, Gram, iota, theta, gam)
        hvals.append(dealer_rule(w, Gram, fvec, lam0) - lam)
    hvals = np.array(hvals)
    roots = []
    for i in range(len(grid) - 1):
        if hvals[i] == 0 or hvals[i] * hvals[i + 1] < 0:
            rt = brentq(lambda L: dealer_rule(solve_L(L, Gram, iota, theta, gam), Gram, fvec, lam0) - L, grid[i], grid[i + 1])
            roots.append(rt)
    return roots


G1 = np.array([[1.0]])
f1 = np.array([phi])  # <f, s1>
f2 = np.array([phi, phi * SQ])
rootsA0 = fixed_point(G1, np.array([phi]), np.zeros(1), np.zeros(1), f1)
check("B2 anticipating dealer reproduces lambda_A(0)=1, unique fixed point", len(rootsA0) == 1 and abs(rootsA0[0] - 1) < 1e-8,
      f"roots={rootsA0}")
# under the kink
rootsAk = fixed_point(G1, np.array([phi]), np.array([theta1]), np.zeros(1), f1)
lamAk = rootsAk[0]
wAk = solve_L(lamAk, G1, np.array([phi]), np.array([theta1]), np.zeros(1))
WAk = Wx_static(lamAk, wAk, G1, 1.0)
print(f"   kink under anticipating dealer: lambda={lamAk:.4f}, W_x(P_A;kink)={WAk:.4f} (fixed-lambda value 1.1320)")
rootsBk = fixed_point(Gram2, np.array([phi, phi * SQ]), np.array([theta1, gbar]), np.zeros(2), f2)
wBk = solve_L(rootsBk[0], Gram2, np.array([phi, phi * SQ]), np.array([theta1, gbar]), np.zeros(2))
check("B2 kink locks twin under anticipating dealer (unique fixed point, w2=0, same lambda)",
      len(rootsBk) == 1 and wBk[1] == 0 and abs(rootsBk[0] - lamAk) < 1e-9)
# floor under anticipating dealer: lambda along copycat bloc as smooth fee grows
res = []
for Wbar in [1.8, 1.7, 1.6]:
    def WAgam(g):
        L = fixed_point(G1, np.array([phi]), np.zeros(1), np.array([g]), f1)
        if len(L) != 1:
            raise RuntimeError("non-unique")
        w = solve_L(L[0], G1, np.array([phi]), np.zeros(1), np.array([g]))
        return Wx_static(L[0], w, G1, 1.0), L[0]
    gcal = brentq(lambda g: WAgam(g)[0] - Wbar, 1e-6, 50)
    WA, lamA = WAgam(gcal)
    # anticipating dealer, single twin
    LB = fixed_point(Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gcal]), f2)
    wB = solve_L(LB[0], Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gcal]))
    WB_ant = Wx_static(LB[0], wB, Gram2, 1.0)
    # naive dealer keeps lambda_A
    wBn = solve_L(lamA, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gcal]))
    WB_nai = Wx_static(lamA, wBn, Gram2, 1.0)
    # copycat bloc
    LBi = fixed_point(Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, 1e-12]), f2)
    wBi = solve_L(LBi[0], Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, 1e-12]))
    WBi_ant = Wx_static(LBi[0], wBi, Gram2, 1.0)
    wBin = solve_L(lamA, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, 1e-12]))
    WBi_nai = Wx_static(lamA, wBin, Gram2, 1.0)
    floor_ant = LBi[0] ** 2 * 1.0 + 2 / np.pi
    res.append((Wbar, gcal, lamA, LB[0], WB_ant / WA - 1, WB_nai / WA - 1, LBi[0], WBi_ant / WA - 1, WBi_nai / WA - 1, floor_ant, WBi_ant, len(LB), len(LBi)))
okB2 = True
for rrow in res:
    (Wbar, gcal, lamA, lamB, d_ant, d_nai, lamBi, di_ant, di_nai, fl, WBi, nB, nBi) = rrow
    print(f"   Wbar={Wbar}: gamma={gcal:.4f} lambda_A={lamA:.4f}; single twin: lambda_B={lamB:.4f}, "
          f"breach anticipating {100 * d_ant:+.2f}% vs naive {100 * d_nai:+.2f}%; bloc: lambda={lamBi:.4f}, "
          f"anticipating {100 * di_ant:+.2f}% vs naive {100 * di_nai:+.2f}%; bloc W={WBi:.4f} >= floor(lam)={fl:.4f}")
    okB2 &= (WBi >= fl - 1e-9) and nB == 1 and nBi == 1
check("B2 anticipating-dealer bloc respects floor lambda^2 sig^2 + iota^2/||s||^2; unique fixed points", okB2)
# relative change of the breach under anticipation (anticipating / naive - 1), single twins and blocs
relK = [r[4] / r[5] - 1 for r in res] + [r[7] / r[8] - 1 for r in res]
print(f"   break-even-plus-constant rule: anticipation changes the breach by {100 * min(relK):+.1f}% .. {100 * max(relK):+.1f}% of its naive size")
check("B2 break-even-plus-constant rule shrinks every breach but never removes it", all(-1 < x < 0 for x in relK))

# B2b: a second anticipating rule, increasing in flow variance: lambda = lam1 (||m||^2 + sig^2), lam1 = 1/2


def rule_var(w, Gram, fvec, lam0=None, sig2=1.0):
    return 0.5 * (w @ Gram @ w + sig2)


def fixed_point_rule(rule, Gram, iota, theta, gam, fvec, grid=np.linspace(0.02, 6, 600)):
    hv = np.array([rule(solve_L(L, Gram, iota, theta, gam), Gram, fvec) - L for L in grid])
    roots = []
    for i in range(len(grid) - 1):
        if hv[i] == 0 or hv[i] * hv[i + 1] < 0:
            roots.append(brentq(lambda L: rule(solve_L(L, Gram, iota, theta, gam), Gram, fvec) - L, grid[i], grid[i + 1]))
    return roots


r0 = fixed_point_rule(rule_var, G1, np.array([phi]), np.zeros(1), np.zeros(1), f1)
check("B2b variance rule reproduces lambda_A(0)=1 (unique on grid)", len(r0) == 1 and abs(r0[0] - 1) < 1e-8, f"roots={r0}")
rk = fixed_point_rule(rule_var, G1, np.array([phi]), np.array([theta1]), np.zeros(1), f1)
wk = solve_L(rk[0], G1, np.array([phi]), np.array([theta1]), np.zeros(1))
rkB = fixed_point_rule(rule_var, Gram2, np.array([phi, phi * SQ]), np.array([theta1, gbar]), np.zeros(2), f2)
wkB = solve_L(rkB[0], Gram2, np.array([phi, phi * SQ]), np.array([theta1, gbar]), np.zeros(2))
print(f"   variance rule, kink: lambda={rk[0]:.4f}, W_x(P_A;kink)={Wx_static(rk[0], wk, G1, 1.0):.4f}")
check("B2b variance rule: kink locks twin (w2=0, same lambda)", len(rkB) == 1 and wkB[1] == 0 and abs(rkB[0] - rk[0]) < 1e-9)
okv = True
relV = []
for Wbar in [1.8, 1.7, 1.6]:
    def WAg(g):
        L = fixed_point_rule(rule_var, G1, np.array([phi]), np.zeros(1), np.array([g]), f1)
        if len(L) != 1:
            raise RuntimeError("non-unique")
        w = solve_L(L[0], G1, np.array([phi]), np.zeros(1), np.array([g]))
        return Wx_static(L[0], w, G1, 1.0), L[0]
    gcal = brentq(lambda g: WAg(g)[0] - Wbar, 1e-6, 50)
    WA, lamA = WAg(gcal)
    outs = []
    for gtw in [gcal, 1e-12]:
        LB = fixed_point_rule(rule_var, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gtw]), f2)
        wB = solve_L(LB[0], Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gtw]))
        wBn = solve_L(lamA, Gram2, np.array([phi, phi * SQ]), np.zeros(2), np.array([gcal, gtw]))
        outs.append((LB[0], Wx_static(LB[0], wB, Gram2, 1.0) / WA - 1, Wx_static(lamA, wBn, Gram2, 1.0) / WA - 1, len(LB)))
        okv &= len(LB) == 1
        relV.append(outs[-1][1] / outs[-1][2] - 1)
    print(f"   variance rule Wbar={Wbar}: gamma={gcal:.4f} lambda_A={lamA:.4f}; single twin lambda_B={outs[0][0]:.4f} "
          f"anticipating {100 * outs[0][1]:+.2f}% vs naive {100 * outs[0][2]:+.2f}%; bloc lambda={outs[1][0]:.4f} "
          f"anticipating {100 * outs[1][1]:+.2f}% vs naive {100 * outs[1][2]:+.2f}%")
check("B2b variance rule: unique fixed points in all calibrations", okv)
print(f"   variance rule: anticipation changes the breach by {100 * min(relV):+.1f}% .. {100 * max(relV):+.1f}% of its naive size")
check("B2b variance rule enlarges every breach", all(x > 0 for x in relV))

# B4: pre-positioning by a forward-looking twin with convex adjustment cost


def preposition_path(g, theta, gam, k, beta, Ta, Te, H):
    """Plan made at Ta (fee path known from Ta on); w_t for t in [Ta, H), w_{Ta-1}=0.
    Objective sum_{t>=Ta} beta^t [ w_t g_t - theta_t w_t - gam_t w_t^2/2 - k (w_t-w_{t-1})^2/2 ],
    g_t = 0, theta_t=gam_t=0 for t<Te; g_t=g, theta, gam for t>=Te. Solve strictly concave QP w>=0 by active set
    (projected Newton via scipy NNLS-free approach: solve unconstrained, then verify KKT)."""
    n = H - Ta
    t = np.arange(Ta, H)
    disc = beta ** (t - Ta)
    post = t >= Te
    # Hessian of -J (positive definite)
    Hm = np.zeros((n, n))
    lin = np.zeros(n)
    for i in range(n):
        Hm[i, i] += disc[i] * (gam if post[i] else 0.0) + disc[i] * k
        if i + 1 < n:
            Hm[i, i] += disc[i + 1] * k
            Hm[i, i + 1] -= disc[i + 1] * k
            Hm[i + 1, i] -= disc[i + 1] * k
        lin[i] = disc[i] * ((g - theta) if post[i] else 0.0)
    # minimize 0.5 w'Hw - lin'w, w>=0 : active set via iterative clamping
    act = np.ones(n, bool)
    for _ in range(200):
        w = np.zeros(n)
        if act.any():
            w[act] = np.linalg.solve(Hm[np.ix_(act, act)], lin[act])
        grad = lin - Hm @ w
        viol_neg = act & (w < -1e-13)
        viol_kkt = (~act) & (grad > 1e-12)
        if not viol_neg.any() and not viol_kkt.any():
            return t, np.maximum(w, 0), grad
        act = (act & ~viol_neg) | viol_kkt
    raise RuntimeError("active set did not converge")


beta, kadj, Ta, Te, H = 0.99, 1.0, 10, 20, 400
g_post, gam_post = 0.3, 1.0
for theta_, label in [(0.4, "kink above g (locks)"), (0.3, "kink exactly g"), (0.1, "kink below g"), (0.0, "smooth fee")]:
    t, w, grad = preposition_path(g_post, theta_, gam_post, kadj, beta, Ta, Te, H)
    pre = w[(t >= Ta) & (t < Te)]
    if theta_ >= g_post:
        check(f"B4 {label}: no pre-positioning, w==0 on whole path", np.all(w == 0))
    else:
        check(f"B4 {label}: strict pre-positioning on [Ta,Te)", np.all(pre > 0),
              f"w_Ta={pre[0]:.4f}, w_(Te-1)={pre[-1]:.4f}, w_Te={w[t == Te][0]:.4f}, long-run={w[-100]:.4f}")

print()
if FAILS:
    print(f"{len(FAILS)} FAIL(s):", FAILS)
    sys.exit(1)
print("ALL PASS")
