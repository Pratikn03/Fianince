"""check_attribution.py -- numerical checks for Online Supplement Section app:attribution
(splitting, merging and the billing unit: Proposition prop:attr_bill, Theorem thm:attr_proof,
Remarks rem:attr_atom and rem:attr_scope).

Run from the bundle root:  .venv/bin/python -I scripts/theory_h1/check_attribution.py
Every check prints PASS or FAIL with the quantities compared; the script exits non-zero if any
check fails.  No randomness is used except in C2/C8/C9, which use a fixed seed.
"""
import math
import sys
import numpy as np
from scipy import integrate, optimize
from scipy.stats import norm

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")


def kink(a, b):
    return lambda x: a * np.maximum(x, 0.0) + b * np.maximum(-x, 0.0)


# ---------------------------------------------------------------- C1 splitting
# n*tau(u/n) is nonincreasing in n and tends to the kink-linearisation ell(u).
a, b = 0.3, 0.7
tau = lambda x: a * np.maximum(x, 0) + b * np.maximum(-x, 0) + 0.5 * x**2 + 0.1 * x**4
ell = kink(a, b)
us = np.array([-3.0, -0.4, 0.2, 1.0, 5.0])
ns = np.array([1, 2, 3, 5, 10, 100, 10**4, 10**6])
vals = np.array([[n * tau(u / n) for n in ns] for u in us])
mono = np.all(np.diff(vals, axis=1) <= 1e-15)
lim_err = np.max(np.abs(vals[:, -1] - ell(us)))
report("C1 splitting n*tau(u/n) nonincreasing in n", mono, f"monotone={mono}")
report("C1 splitting limit equals ell(u)=a u_+ + b u_-", lim_err < 1e-4,
       f"max|n tau(u/n)-ell(u)| at n=1e6: {lim_err:.2e}")

# ------------------------------------------------ C2 envelope under split+merge
# For any finite family (v_j) with sum U: sum tau(v_j) >= ell(U); the theta-allocation
# 'merge everything, then split into n equal units' attains ell(U)+O(1/n).
rng = np.random.default_rng(20261219)
worst = np.inf
for _ in range(20000):
    J = rng.integers(1, 8)
    v = rng.normal(0, 2, size=J) * (rng.random(J) < 0.8)
    worst = min(worst, np.sum(tau(v)) - ell(np.sum(v)))
report("C2 lower envelope sum tau(v_j) >= ell(sum v_j) (20000 random families)", worst >= -1e-12,
       f"min slack {worst:.3e}")
U = 1.7
gap = [n * tau(U / n) - ell(U) for n in (1, 10, 100, 1000)]
nscaled = [g * n for g, n in zip(gap, (1, 10, 100, 1000))]
report("C2 free attribution attains ell(U) in the limit, gap = O(1/n)",
       all(np.diff(gap) < 0) and abs(nscaled[-1] - nscaled[-2]) < 1e-2 * nscaled[-1],
       f"gaps n=1,10,100,1000: {[f'{g:.2e}' for g in gap]}; n*gap: {[f'{x:.4f}' for x in nscaled]}")

# ------------------------------------------------ C3 split-proof twin margin
# Twin flow w*s split into n(w,s) units by ANY policy: incremental fee / w -> E ell(s).
s_vals = np.array([-2.0, -0.5, 0.3, 1.5])
s_prob = np.array([0.1, 0.3, 0.4, 0.2])
El = np.sum(s_prob * ell(s_vals))
ok = True
msg = []
for policy in ("none", "n=ceil(1/w)", "n=7 if s>0 else 2", "inf (ell)"):
    for w in (1e-3, 1e-5, 1e-7):
        if policy == "none":
            fee = tau(w * s_vals)
        elif policy == "n=ceil(1/w)":
            n = math.ceil(1 / w)
            fee = n * tau(w * s_vals / n)
        elif policy == "n=7 if s>0 else 2":
            n = np.where(s_vals > 0, 7, 2)
            fee = n * tau(w * s_vals / n)
        else:
            fee = ell(w * s_vals)
        q = np.sum(s_prob * fee) / w
        # the margin is a limit: the smooth part adds O(w), so the error must be below 1e-5 + w at
        # every w tested (and hence below 1.1e-5 at w = 1e-7)
        ok &= abs(q - El) < 1e-5 + w
    msg.append(f"{policy}: {q:.7f} at w=1e-7")
report("C3 split policies leave the dormancy margin at E[a s_+ + b s_-] (error <= 1e-5 + w for w = 1e-3, 1e-5, 1e-7)", ok,
       f"E ell(s)={El:.7f}; " + "; ".join(msg))

# ------------------------------------------------ C4 merge with convex fees
# u0 ~ N(m,1) independent of s; merged incremental fee E[tau(u0+ws)-tau(u0)].
def E_abs_normal(mu):  # E|N(mu,1)|
    return mu * (2 * norm.cdf(mu) - 1) + 2 * norm.pdf(mu)


def E_tau_merged(y, m, lin=0.3, quad=0.5):  # tau = lin|x| + quad x^2, u0 ~ N(m,1), shift y
    return lin * E_abs_normal(m + y) + quad * ((m + y) ** 2 + 1)


s_pos = np.array([0.5, 2.0]); p_pos = np.array([0.5, 0.5]); mu = float(np.sum(p_pos * s_pos))
ok = True
lines = []
gbar = 1e-3
awake_all = True
for (lin, quad) in ((1.0, 0.0), (0.3, 0.5)):
    for m in (0.0, 0.5, -1.2):
        w = 1e-6
        mp = sum(p * (E_tau_merged(w * s, m, lin, quad) - E_tau_merged(0, m, lin, quad)) for s, p in zip(s_pos, p_pos)) / w
        mm = sum(p * (E_tau_merged(-w * s, m, lin, quad) - E_tau_merged(0, m, lin, quad)) for s, p in zip(s_pos, p_pos)) / w
        pred = (lin * (2 * norm.cdf(m) - 1) + 2 * quad * m) * mu  # E[tau'(u0)] E[s]
        ok &= abs(mp - pred) < 1e-4 and abs(mm + pred) < 1e-4 and abs(mp + mm) < 2e-4
        awake_all &= min(mp, mm) < gbar * mu
        lines.append(f"lin={lin},quad={quad},m={m}: m+={mp:.6f}, m-={mm:.6f}, pred=+-{pred:.6f}")
report("C4 merged margin = +-E[tau'(u0)]E[s]; the two sign-twins' margins sum to 0", ok, " | ".join(lines))
report("C4 => in every case tested one sign-twin awakens (min margin < gbar*mu, gbar=1e-3)", ok and awake_all,
       f"all {len(lines)} (fee, background) cases; gbar*mu={gbar*mu:.1e}")

# ------------------------------------------------ C5 background smoothing (any fee)
# phi arbitrary Borel with linear growth; u0 ~ N(m, sd^2) has a W^{1,1} density.
# Margin of the merged twin should equal c_phi E[s], c_phi = -int phi f0'.
fees = {
    "fixed per-unit charge 0.2*1{x!=0}": (lambda x: 0.2 * (x != 0), [0.0]),
    "step 1{x>0}": (lambda x: 1.0 * (x > 0), [0.0]),
    "sqrt|x| (concave)": (lambda x: np.sqrt(np.abs(x)), [0.0]),
    "volume discount 0.5|x| / 0.5+0.1(|x|-1)": (lambda x: np.where(np.abs(x) < 1, 0.5 * np.abs(x), 0.5 + 0.1 * (np.abs(x) - 1)), [-1.0, 0.0, 1.0]),
    "minimum fee max(0.2,0.1|x|)1{x!=0}": (lambda x: np.maximum(0.2, 0.1 * np.abs(x)) * (x != 0), [-2.0, 0.0, 2.0]),
    "pure kink 0.8|x|": (lambda x: 0.8 * np.abs(x), [0.0]),
}


def H(phi, bps, y, m, sd):  # E phi(u0 + y)
    f = lambda x: phi(np.array(x)) * norm.pdf(x - y, m, sd)
    pts = sorted(set(bps + [m + y]))
    lo, hi = m + y - 12 * sd, m + y + 12 * sd
    edges = [lo] + [p for p in pts if lo < p < hi] + [hi]
    return sum(integrate.quad(f, edges[i], edges[i + 1], epsabs=1e-13, epsrel=1e-12, limit=200)[0] for i in range(len(edges) - 1))


def c_phi(phi, bps, m, sd):  # -int phi f0' = int phi(x) (x-m)/sd^2 f0(x) dx
    f = lambda x: phi(np.array(x)) * (x - m) / sd**2 * norm.pdf(x, m, sd)
    edges = [m - 12 * sd] + [p for p in sorted(set(bps)) if m - 12 * sd < p < m + 12 * sd] + [m + 12 * sd]
    return sum(integrate.quad(f, edges[i], edges[i + 1], epsabs=1e-13, epsrel=1e-12, limit=200)[0] for i in range(len(edges) - 1))


ok_all = True
for name, (phi, bps) in fees.items():
    for (m, sd) in ((0.0, 1.0), (0.4, 0.7)):
        w = 1e-4
        H0 = H(phi, bps, 0.0, m, sd)
        mp = sum(p * (H(phi, bps, w * s, m, sd) - H0) for s, p in zip(s_pos, p_pos)) / w
        mm = sum(p * (H(phi, bps, -w * s, m, sd) - H0) for s, p in zip(s_pos, p_pos)) / w
        c = c_phi(phi, bps, m, sd)
        ok = abs(mp - c * mu) < 5e-4 and abs(mm + c * mu) < 5e-4
        ok_all &= ok
        print(f"     {name:45s} m={m},sd={sd}: m+={mp:+.6f} m-={mm:+.6f} c_phi*E s={c*mu:+.6f} {'ok' if ok else 'MISMATCH'}")
report("C5 any fee on a merged unit: margin = c_phi E[s], odd in the twin's sign", ok_all,
       "6 fees x 2 backgrounds; tolerance 5e-4 (finite difference w=1e-4)")

# ------------------------------------------------ C6 counterexample: sum_j |v_j| is not merge-invariant
u0, ws = 1.0, -0.5
gross = abs(u0) + abs(ws); merged = abs(u0 + ws)
report("C6 pure kink on sum of |unit flows| changes under merging (refutes partition invariance)",
       gross != merged, f"separate units {gross}, merged unit {merged}")
# and with u0 ~ N(0,1), s=+-1 indep, merged margin is 0 while gross margin is 1
w = 1e-7
mg = (E_abs_normal(w) - E_abs_normal(0)) / w
report("C6 merged pure-kink margin 0 vs separate-unit margin E|s|=1", abs(mg) < 1e-6, f"merged margin {mg:.2e}")

# ------------------------------------------------ C7 the paper's witness economy
# lambda=1, f=0, b(z)=z, s1=-z, s2=-sgn z, z~N(0,1), gbar=sqrt(2/pi), tau*=gbar|u|.
kap = math.sqrt(2 / math.pi); gbar = kap
w1 = 1 - 2 / math.pi                          # incumbent KKT under gross kink: 1-w1 = gbar*E|z|
g2 = (1 - w1) * kap                           # twin's post-rule marginal profit (mu_2 = 1)
report("C7 witness: gross kink locks the twin (g2 <= gbar*mu2)", g2 <= gbar, f"g2={g2:.6f}, gbar*mu2={gbar:.6f}")
for sig0 in (1.0, 1 / math.sqrt(2), 0.25):
    # twin billed jointly with independent u0~N(0,sig0^2): C2'(w)=gbar(2Phi(w/sig0)-1); incumbent stays gross.
    F = lambda W2: (2 / math.pi) * kap - W2 * (1 - kap**2) - gbar * (2 * norm.cdf(W2 / sig0) - 1)
    W2 = optimize.brentq(F, 1e-12, 5.0)
    W1 = 1 - 2 / math.pi - kap * W2
    corner = W1 < 0
    if corner:  # incumbent at its corner w1=0; twin KKT: kap - w2 = gbar(2Phi(w2/sig0)-1)
        W1 = 0.0
        W2 = optimize.brentq(lambda x: kap - x - gbar * (2 * norm.cdf(x / sig0) - 1), 1e-12, 5.0)
        assert 1 - kap * W2 <= gbar * kap + 1e-12  # incumbent's corner KKT: g1 <= C1'(0+)
    m2A = (1 - w1) ** 2
    m2B = (1 - W1) ** 2 - 2 * (1 - W1) * W2 * kap + W2 ** 2
    report(f"C7 witness, merged billing sig0={sig0:.4f}: twin awakens (margin 0 < g2): KKT equilibrium with w2>0",
           W2 > 0 and W1 >= 0,
           f"{'corner w1=0; ' if corner else ''}w2={W2:.6f}, w1: {w1:.6f}->{W1:.6f}, ||m||^2 (=W_rho here): {m2A:.6f}->{m2B:.6f}, W_x=1+||m||^2: {1+m2A:.6f}->{1+m2B:.6f}")

# ------------------------------------------------ C8 atom, pure kink, free attribution
# u0 in {0,+1,-1} w.p. (p0,P+,P-); s independent. margin = E s_+ [a(P+ + p0) - b P-] + E s_- [b(P- + p0) - a P+]
p0, Pp, Pm = 0.3, 0.45, 0.25
gb = 0.2
aa = gb * (2 * Pm + p0) / p0; bb = gb * (2 * Pp + p0) / p0
lk = kink(aa, bb)
U0 = np.array([0.0, 1.0, -1.0]); PU = np.array([p0, Pp, Pm])
ok = True; worst = np.inf
for _ in range(3000):
    sv = rng.normal(0, 1, 3) * rng.exponential(1, 3); sp = rng.dirichlet(np.ones(3))
    w = 1e-7
    marg = sum(PU[i] * sp[j] * (lk(U0[i] + w * sv[j]) - lk(U0[i])) for i in range(3) for j in range(3)) / w
    Esp = np.sum(sp * np.maximum(sv, 0)); Esm = np.sum(sp * np.maximum(-sv, 0))
    pred = Esp * (aa * (Pp + p0) - bb * Pm) + Esm * (bb * (Pm + p0) - aa * Pp)
    ok &= abs(marg - pred) < 1e-6
    worst = min(worst, marg - gb * (Esp + Esm))
report("C8 atom formula for the merged pure-kink margin (3000 random independent twins)", ok, "finite differences match")
report("C8 asymmetric kink a=gbar(2P-+p0)/p0, b=gbar(2P++p0)/p0 locks every independent twin", worst >= -1e-6,
       f"min(margin - gbar*E|s|) = {worst:.2e}; (a+b)p0/2 = {(aa+bb)*p0/2:.4f} = gbar = {gb}")

# ------------------------------------------------ C9 split-invariance <=> pure kink; merge-invariance => 0
pure = kink(0.4, 0.9)
fam_ok = True
for _ in range(2000):
    v = np.abs(rng.normal(size=rng.integers(1, 6))) * rng.choice([-1, 1])
    fam_ok &= abs(np.sum(pure(v)) - pure(np.sum(v))) < 1e-12
report("C9 pure kink: bill invariant to every same-sign split", fam_ok, "2000 random same-sign families")
strict = 2 * tau(1.0 / 2) < tau(1.0) - 1e-9
report("C9 fee with a smooth part strictly rewards splitting", strict, f"2 tau(1/2)={2*tau(0.5):.4f} < tau(1)={tau(1.0):.4f}")
report("C9 no nonzero nonnegative fee is merge-invariant (tau(x)+tau(-x) != tau(0))",
       pure(1.0) + pure(-1.0) != pure(0.0), f"ell(1)+ell(-1)={pure(1.0)+pure(-1.0)} vs ell(0)=0")

print()
print(f"{sum(RESULTS)}/{len(RESULTS)} checks PASS" + ("" if all(RESULTS) else "  -- SOME FAIL"))
if not all(RESULTS):
    sys.exit(1)
print("ALL CHECKS PASSED")
