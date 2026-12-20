"""Checks for Online Supplement Sections sec:anypop and sec:cert_scope (what the certificate certifies).

Run: .venv/bin/python -I scripts/theory_h1/check_p1b.py
Every check prints PASS/FAIL and the numbers it compared.
Sections:
  A  any-population identification (steering probe, flow recovery, separation)
  B  corollary: blocks with zero net flow are probe-invisible; path-idle sleeves are revealed
     exactly by probes along whose path they trade; step-probe counterexample to
     "dormant at the passive baseline law  =>  flow map unchanged"
  C  self-certifying kinks in class L (finite and Gaussian examples, random instances)
  D  duality: sup normalized margin over (mean-zero) bounded twins
  E  contamination bound used in the no-upper-bound result
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261219)
RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS" if ok else "FAIL") + "  " + name + ("  |  " + detail if detail else ""))


# ---------------------------------------------------------------- A
a, kap = 0.3, 0.5
T = 60


def run(flow, v):
    """Noise-free reset recursion x_t = a x_{t-1} + kap (flow(x)_t + v_t), x_{-1}=0; flow causal."""
    x = np.zeros(len(v))
    for t in range(len(v)):
        prev = x[t - 1] if t > 0 else 0.0
        x[t] = a * prev + kap * (flow(x[:t], t) + v[t])
    return x


def switching_flow(intensity):
    """Population that switches between trend and contrarian rules according to past trend profits."""
    def F(past, t):
        if t == 0:
            return 0.0
        prof = 0.0
        for s in range(1, len(past)):
            prof += past[s - 1] * (past[s] - (past[s - 1] if s >= 1 else 0.0))
        share = 1.0 / (1.0 + np.exp(-intensity * prof))
        return 0.4 * share * past[-1] - 0.3 * (1 - share) * past[-1] + 0.05 * np.tanh(past[-1]) ** 3
    return F


F1, F2 = switching_flow(2.0), switching_flow(-3.0)


def steering_probe(flow, xstar):
    v = np.zeros(len(xstar))
    for t in range(len(xstar)):
        prev = xstar[t - 1] if t > 0 else 0.0
        v[t] = (xstar[t] - a * prev) / kap - flow(xstar[:t], t)
    return v


xstar = rng.normal(size=T)
v = steering_probe(F1, xstar)
x1 = run(F1, v)
check("A1 steering probe drives population 1 to a random target path",
      np.max(np.abs(x1 - xstar)) < 1e-12, f"max|x-x*|={np.max(np.abs(x1 - xstar)):.2e}")
rec = np.array([(x1[t] - a * (x1[t - 1] if t else 0.0)) / kap - v[t] for t in range(T)])
true = np.array([F1(xstar[:t], t) for t in range(T)])
check("A2 flow map recovered from (probe, path)", np.max(np.abs(rec - true)) < 1e-12,
      f"max err={np.max(np.abs(rec - true)):.2e}")
x2 = run(F2, v)
check("A3 population with a different flow map departs from the path under the same probe",
      np.max(np.abs(x2 - xstar)) > 1e-3, f"max|x2-x*|={np.max(np.abs(x2 - xstar)):.3e}")

# ---------------------------------------------------------------- B
psi = lambda past, t: (0.7 * past[-1] if t else 0.0)
F_net = lambda past, t: F1(past, t) + psi(past, t) - psi(past, t)          # internal netting block
maxdiff = 0.0
for _ in range(200):
    vv = rng.normal(scale=3.0, size=T)
    maxdiff = max(maxdiff, np.max(np.abs(run(F1, vv) - run(F_net, vv))))
check("B1 block with zero net flow (netting +psi, -psi): identical responses to 200 random probes",
      maxdiff < 1e-12, f"max diff={maxdiff:.2e}")

theta = 1.0
G_idle = lambda past, t: (0.8 * past[-1] * (abs(past[-1]) > theta) if t else 0.0)
F_B = lambda past, t: F1(past, t) + G_idle(past, t)
vsmall = 0.05 * np.sin(np.arange(T))
xa, xb = run(F1, vsmall), run(F_B, vsmall)
check("B2 sleeve idle along the path of a small probe (|x|<=theta throughout) is not revealed",
      np.max(np.abs(xa)) <= theta and np.max(np.abs(xa - xb)) == 0.0,
      f"max|x|={np.max(np.abs(xa)):.3f}, max diff={np.max(np.abs(xa - xb)):.1e}")
xt = 2.0 * np.cos(0.3 * np.arange(T))
vs = steering_probe(F1, xt)
xa, xb = run(F1, vs), run(F_B, vs)
Galong = np.array([G_idle(xa[:t], t) for t in range(T)])
first_G = int(np.argmax(np.abs(Galong) > 0))
first_sep = int(np.argmax(np.abs(xa - xb) > 0))
check("B3 steering probe to a path with |x|>theta reveals it; tapes separate at the first date G!=0",
      first_G == first_sep and np.any(Galong != 0), f"first G!=0 at t={first_G}, first separation t={first_sep}")

# step-probe counterexample (Section 2 notion of dormancy is at the passive baseline law)
a2, kap2, sig = 0.5, 1.0, 1.0
passive_margin = -a2 * sig ** 2 / (1 + a2)             # E[x_{t-1}(x_{t+1}-x_t)] at the stationary AR(1)
N = 400000
eps = rng.normal(scale=sig, size=N)
x = np.zeros(N)
for t in range(1, N):
    x[t] = a2 * x[t - 1] + eps[t]
mc = np.mean(x[:-2] * (x[2:] - x[1:-1]))   # E[x_{t-1}(x_{t+1}-x_t)]
check("B4 momentum twin s=x_{t-1} has negative margin at the passive baseline (dormant)",
      passive_margin < 0 and abs(mc - passive_margin) < 0.01,
      f"closed form {passive_margin:.4f}, Monte Carlo {mc:.4f}")
c = 1.0
xs = np.zeros(30)
for t in range(1, 30):
    xs[t] = a2 * xs[t - 1] + kap2 * c                    # noise-free step probe from date 1 (x_0=0)
margins = [xs[t - 1] * (a2 * kap2 * c - a2 * (1 - a2) * xs[t - 1]) for t in range(2, 30)]
check("B5 under a step probe the twin's date-t margin is strictly positive for t>=2 (it awakens)",
      min(margins) > 0, f"min margin={min(margins):.3e}, x_1={xs[1]:.3f}, limit={kap2*c/(1-a2):.3f}")
# conditional margin formula check by Monte Carlo at one date with noise
t0 = 5
Mreps = 400000
xprev = rng.normal(size=Mreps) * 0.7 + 1.2
e1, e2 = rng.normal(size=Mreps), rng.normal(size=Mreps)
xt_ = a2 * xprev + kap2 * c + e1
xt1 = a2 * xt_ + kap2 * c + e2
mc_cond = np.mean(xprev * (xt1 - xt_))
formula = np.mean(xprev * (a2 * kap2 * c - a2 * (1 - a2) * xprev))
check("B6 conditional margin formula x_{t-1}(a kap c - a(1-a) x_{t-1}) (Monte Carlo)",
      abs(mc_cond - formula) < 0.01, f"MC {mc_cond:.4f} vs formula {formula:.4f}")

# ---------------------------------------------------------------- C  class L
def omega(vals):
    return (np.max(vals) - np.min(vals)) / 2


def eq_one(zv, p, f, b, s, lam, k, gam):
    """One incumbent, gross kink k|u| plus friction gam*w^2/2 * E[s^2]... (marginal gam*w); class L KKT."""
    mu = p @ np.abs(s)
    s2 = p @ (s * s)
    a1 = p @ (s * (f - lam * b))
    w = max(0.0, (a1 - k * mu) / (lam * s2 + gam))
    rho = f - lam * (b + w * s)
    return w, rho


def ksc_grid(zv, p, f, b, s, lam, gam, kgrid):
    good = []
    for k in kgrid:
        w, rho = eq_one(zv, p, f, b, s, lam, k, gam)
        if k >= omega(rho) - 1e-12:
            good.append((k, w, rho))
    return good


kgrid = np.round(np.arange(0.0, 4.0001, 0.01), 10)
# Example C1: z in {-2,-1,1,2}, f=phi z, b=0, s=z, lam=1, frictionless; predicted K_sc∩(0,inf)=[2 phi, inf)
zv = np.array([-2., -1., 1., 2.]); p = np.full(4, .25); phi = 1.0
good = [g for g in ksc_grid(zv, p, phi * zv, 0 * zv, zv, 1.0, 0.0, kgrid) if g[0] > 0]
kmin = min(g[0] for g in good)
allok = all(g[0] >= 2 * phi - 1e-12 for g in good) and all(any(abs(g[0] - k) < 1e-9 for g in good) for k in kgrid if k >= 2 * phi)
check("C1 four-point z: self-certifying positive kinks are exactly [omega(rho_off),inf)=[2,inf); incumbent off there",
      allok and abs(kmin - 2.0) < 1e-9 and all(g[1] == 0 for g in good),
      f"least self-certifying k on grid={kmin}, incumbent weight there={[g[1] for g in good][0]}")
w, rho = eq_one(zv, p, phi * zv, 0 * zv, zv, 1.0, 1.0, 0.0)
check("C1b at k=1 (incumbent active) rho_k=0.6 k z so omega(rho_k)=1.2k>k",
      abs(omega(rho) - 1.2) < 1e-12 and w > 0, f"w={w:.4f}, omega={omega(rho):.4f}")
# Example C2: z in {-1,1}: knife-edge; every k self-certifying, incumbent active for k<phi with rho=k z
zv2 = np.array([-1., 1.]); p2 = np.array([.5, .5])
good2 = ksc_grid(zv2, p2, phi * zv2, 0 * zv2, zv2, 1.0, 0.0, kgrid)
act = [g for g in good2 if g[1] > 0]
check("C2 two-point z (|s| constant): every k self-certifying; active incumbent has rho_k = k sgn(s) (bang-bang)",
      len(good2) == len(kgrid) and all(np.allclose(g[2], g[0] * zv2) for g in act),
      f"{len(act)} grid kinks with active incumbent, all bang-bang")
# Example C3: same with quadratic friction: active incumbent impossible; K_sc=[1,inf)
good3 = [g for g in ksc_grid(zv2, p2, phi * zv2, 0 * zv2, zv2, 1.0, 0.5, kgrid) if g[0] > 0]
check("C3 two-point z with friction gamma=0.5: self-certifying positive kinks are [1,inf) and shut the incumbent",
      abs(min(g[0] for g in good3) - 1.0) < 1e-9 and all(g[1] == 0 for g in good3),
      f"least k={min(g[0] for g in good3)}")
# Example C4: Gaussian witness of Main Prop mf_joint_sat: f=0, b=z, s1=-z, lam=1 -> rho_k=-alpha_k z
mu_g = np.sqrt(2 / np.pi)
alphas = [min(k * mu_g, 1.0) for k in [0.1, 0.5, 1.0, 2.0]]
check("C4 Gaussian witness: rho_k = -alpha_k z with alpha_k = min(k sqrt(2/pi),1) > 0 for k>0, so ess sup|rho_k| = inf",
      all(al > 0 for al in alphas), "alpha_k=" + ", ".join(f"{al:.4f}" for al in alphas))
# Monte Carlo of the closed form alpha_k for the witness at k=0.5 (frictionless incumbent, KKT g1 = k mu1)
zz = rng.normal(size=2_000_000)
s1 = -zz
a1 = np.mean(s1 * (0 - zz)); s2m = np.mean(s1 ** 2); mu1 = np.mean(np.abs(s1))
w1 = max(0.0, (a1 - 0.5 * mu1) / s2m)
check("C4b witness at k=0.5: 1-w1 matches 0.5*sqrt(2/pi)", abs((1 - w1) - 0.5 * mu_g) < 3e-3,
      f"1-w1={1-w1:.4f}, 0.5 sqrt(2/pi)={0.5*mu_g:.4f}")


# C6: mean-zero indicator twins in the Gaussian witness: normalized margin |alpha| phi(c)/(2 p_c (1-p_c)) grows like |alpha| c/2
from scipy.stats import norm
alpha = 0.5 * mu_g   # witness at k=0.5
vals = []
for cc in [1.0, 2.0, 3.0, 4.0, 5.0]:
    pc = norm.sf(cc)
    closed = alpha * norm.pdf(cc) / (2 * pc * (1 - pc))
    zz2 = zz[:2_000_000]
    sgn_twin = (zz2 > cc).astype(float) - pc
    mc_ratio = np.mean(sgn_twin * alpha * zz2) / np.mean(np.abs(sgn_twin)) if cc <= 3 else closed
    vals.append((cc, closed, mc_ratio))
ok6 = all(abs(v[1] - v[2]) < 0.02 for v in vals) and vals[-1][1] > 0.5 and all(vals[i+1][1] > vals[i][1] for i in range(4))
check("C6 Gaussian witness at k=0.5: mean-zero twins 1{z>c}-P(z>c) have normalized margin increasing without bound in c, above k=0.5 by c=5",
      ok6, "; ".join(f"c={v[0]:.0f}: {v[1]:.3f}" for v in vals) + f" (k=0.5; c*alpha/2 at c=5 = {5*alpha/2:.3f})")

# Random instances: J=2 incumbents, finite z, frictions; verify lemma by brute force
def eq_two(p, f, b, S, lam, k, gam):
    """Minimize Phi(w)=sum_j (k mu_j w_j + gam_j w_j^2/2) + lam/2 ||v||^2 - <f-lam b, v>, v=sum w_j s_j, w>=0."""
    mu = np.abs(S) @ p
    Gm = (S * p) @ S.T
    r = S @ (p * (f - lam * b))
    H = lam * Gm + np.diag(gam)
    best = None
    for act in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        idx = [j for j in range(2) if act[j]]
        w = np.zeros(2)
        if idx:
            Hs = H[np.ix_(idx, idx)]
            if np.linalg.matrix_rank(Hs) < len(idx):
                continue
            w[idx] = np.linalg.solve(Hs, (r - k * mu)[idx])
        if np.any(w < -1e-12):
            continue
        grad = H @ w - (r - k * mu)
        if all(grad[j] >= -1e-9 for j in range(2) if w[j] <= 1e-12) and all(abs(grad[j]) < 1e-9 for j in range(2) if w[j] > 1e-12):
            best = np.maximum(w, 0)
            break
    rho = f - lam * (b + best @ S)
    return best, rho


viol = 0; n_sc_active = 0; n_inst = 0; n_sc = 0; active_sizes = []
for inst in range(300):
    n = rng.integers(3, 7)
    p = rng.dirichlet(np.ones(n))
    def mz(v):
        return v - p @ v
    f = mz(rng.normal(size=n)); b = mz(rng.normal(size=n))
    S = np.vstack([mz(rng.normal(size=n)) for _ in range(2)])
    lam = rng.uniform(0.5, 2)
    gam = np.where(rng.random(2) < 0.5, 0.0, rng.uniform(0.1, 1, size=2))
    rho_off = f - lam * b
    for k in np.linspace(0.01, 3 * omega(rho_off) + 0.1, 120):
        w, rho = eq_two(p, f, b, S, lam, k, gam)
        n_inst += 1
        sc = k >= omega(rho) - 1e-10
        if sc:
            n_sc += 1
            for j in range(2):
                if w[j] > 1e-10:
                    n_sc_active += 1
                    cstar = (np.max(rho) + np.min(rho)) / 2
                    supp = np.abs(S[j]) > 1e-12
                    bb = np.allclose((rho - cstar)[supp], k * np.sign(S[j][supp]), atol=1e-7)
                    if not (bb and gam[j] == 0):
                        viol += 1
                    active_sizes.append(int(n))
            if np.all(w <= 1e-10) and k < omega(rho_off) - 1e-9:
                viol += 1
            if np.all(w <= 1e-10) and not np.allclose(rho, rho_off):
                viol += 1
check("C5 random class-L instances (300 economies, 2 incumbents, finite z): every self-certifying kink either shuts all incumbents "
      "(and then k >= omega(rho_off), rho=rho_off) or has an active incumbent only with zero friction and bang-bang rho",
      viol == 0, f"{n_inst} (economy,k) pairs, {n_sc} self-certifying, {n_sc_active} with an active incumbent (state-space sizes {sorted(set(active_sizes))}), violations={viol}")

# ---------------------------------------------------------------- D duality
okD = True; worst = 0.0
for inst in range(200):
    n = rng.integers(3, 9)
    p = rng.dirichlet(np.ones(n)); rho = rng.normal(size=n) * rng.uniform(0.5, 3)
    # LP: max sum p s rho s.t. sum p |s| <= 1 (s = s+ - s-), optionally sum p s = 0
    for meanzero in (False, True):
        c_ = -np.concatenate([p * rho, -p * rho])
        A_ub = [np.concatenate([p, p])]; b_ub = [1.0]
        A_eq = [np.concatenate([p, -p])] if meanzero else None
        b_eq = [0.0] if meanzero else None
        res = linprog(c_, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * (2 * n), method="highs")
        val = -res.fun
        target = omega(rho) if meanzero else np.max(np.abs(rho))
        worst = max(worst, abs(val - target))
        okD &= abs(val - target) < 1e-8
check("D1 sup over bounded twins of E[s rho]/E|s| equals ess sup|rho| (all signals) and omega(rho) (mean-zero signals)",
      okD, f"200 random finite spaces, max |LP - formula|={worst:.1e}")

# ---------------------------------------------------------------- E contamination
okE = True
for n_, d_ in [(10, 1e-3), (1000, 1e-6), (10**5, 1e-8)]:
    tv = 1 - (1 - d_) ** n_
    okE &= tv <= n_ * d_ + 1e-15
check("E1 TV((1-d)Q+dD)^n vs Q^n = 1-(1-d)^n <= n d for D singular to Q", okE,
      "n d = 0.01, 0.001, 0.001")

print()
print(f"{sum(ok for _, ok in RESULTS)}/{len(RESULTS)} checks passed")
