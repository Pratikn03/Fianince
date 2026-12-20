"""check_p3.py -- numeric checks for Online Supplement Section sec:p3 (moving populations, informed and
misspecified dealers, agents who respond to the monitor).

Every check prints PASS/FAIL and the numbers it quotes.  Run:
    .venv/bin/python -I scripts/theory_h1/check_p3.py            (writes check_p3_results.json in the current directory)
No repository file is read or written.  Seeds are fixed.
"""
import json, math
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from numpy.polynomial import legendre as Lg
from scipy.stats import norm
from scipy import integrate, optimize

OUT, FAILS = {}, []


def check(name, ok, **vals):
    OUT[name] = dict(ok=bool(ok), **{k: (float(v) if isinstance(v, (np.floating, float, int, np.integer)) and not isinstance(v, bool) else v) for k, v in vals.items()})
    print(("PASS " if ok else "FAIL ") + name + "  " + json.dumps(OUT[name], default=str))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- A. same root, opposite branches (Rev. 99 witness)
D = sp.symbols('D', positive=True)
abar, A, sF, sX = sp.Rational(3, 10), sp.Rational(3, 10), sp.Integer(1), sp.Rational(1, 2)
kminus = D * ((D - abar) - sp.sqrt((D - abar) ** 2 - (2 * A * sF * sX) ** 2)) / (2 * A * sX ** 2)
econ = {1: (sp.Rational(9, 40), sp.Rational(1, 5)), 2: (sp.Rational(3, 80), sp.Rational(7, 10))}
D0 = sp.Rational(4, 5)
Dmin = abar + 2 * A * sF * sX
res = {}
for e, (w, r) in econ.items():
    SM = w / (D - r)
    F = D - 1 + kminus * SM
    Fp = sp.simplify(sp.diff(F, D).subs(D, D0))
    Sstar = 1 - (1 - abar / D0) * (SM.subs(D, 1) / SM.subs(D, D0))
    res[e] = dict(kappa=sp.nsimplify(kminus.subs(D, D0)), SM=SM.subs(D, D0), F=sp.simplify(F.subs(D, D0)), Fprime=Fp, Sstar=sp.nsimplify(Sstar))
check("A1_witness_exact", res[1]['kappa'] == sp.Rational(8, 15) and res[1]['SM'] == res[2]['SM'] == sp.Rational(3, 8)
      and res[1]['F'] == 0 and res[2]['F'] == 0 and res[1]['Fprime'] == sp.Rational(5, 12) and res[2]['Fprime'] == sp.Rational(-5, 4)
      and res[1]['Sstar'] == sp.Rational(17, 32) and res[2]['Sstar'] == sp.Rational(19, 24) and Dmin == sp.Rational(3, 5),
      kappa_minus_D0=str(res[1]['kappa']), SM_D0=str(res[1]['SM']), Fprime_1=str(res[1]['Fprime']), Fprime_2=str(res[2]['Fprime']),
      Sstar_1=str(res[1]['Sstar']), Sstar_2=str(res[2]['Sstar']), D_min=str(Dmin))


def roots_of(e, theta, lo, hi, n=200001):
    w, r = [float(x) for x in econ[e]]
    f = sp.lambdify(D, D - 1 + theta * kminus * w / (D - r), 'numpy')
    xs = np.linspace(lo, hi, n)
    ys = f(xs)
    rts = []
    for i in range(n - 1):
        if ys[i] == 0 or ys[i] * ys[i + 1] < 0:
            rts.append(optimize.brentq(f, xs[i], xs[i + 1]))
    return rts


def budget(e, Dv):
    w, r = [float(x) for x in econ[e]]
    return 1 - (1 - 0.3 / Dv) * ((w / (1 - r)) / (w / (Dv - r)))


lo1 = max(float(Dmin), 0.2) + 1e-9
lo2 = max(float(Dmin), 0.7) + 1e-9
r1 = roots_of(1, 1.0, lo1, 1.0)
r2 = roots_of(2, 1.0, lo2, 1.0)
check("A2_branches", len(r1) >= 1 and abs(max(r1) - 0.8) < 1e-9 and len(r2) == 2 and abs(min(r2) - 0.8) < 1e-9 and max(r2) > 0.8,
      roots_econ1=r1, roots_econ2=r2,
      note="econ1: D0=0.8 is the largest root on (D_min,1] (principal); econ2: D0=0.8 is the lower root, principal root above it")
# a 50% cut: continuation roots and budgets
c1 = roots_of(1, 0.5, lo1, 1.0)
c2 = roots_of(2, 0.5, lo2, 1.0)
b0_1, b0_2 = budget(1, 0.8), budget(2, 0.8)
cont1 = min([x for x in c1 if x > 0.8], default=None)
cont2 = max([x for x in c2 if x < 0.8], default=None)
ok = cont1 is not None and budget(1, cont1) < b0_1
if cont2 is not None:
    ok = ok and budget(2, cont2) > b0_2
check("A3_opposite_comparative_statics_50pct_cut", ok, post_cut_roots_econ1=c1, post_cut_roots_econ2=c2,
      budget_before_1=b0_1, budget_after_1=(budget(1, cont1) if cont1 else None),
      budget_before_2=b0_2, budget_after_2=(budget(2, cont2) if cont2 else None),
      note="econ2 lower-branch continuation exists only if F2(.;0.5) changes sign below 0.8 inside (max(D_min,r),0.8)")
# prices distinguish the two economies: same phi_0, different phi_1
phi = {}
for e, (w, r) in econ.items():
    w, r = float(w), float(r)
    kap = float(res[1]['kappa']); Dv = 0.8
    astar, kstar = 0.3 / Dv, kap / Dv
    wt = (Dv - 0.3) / (Dv - r) * w
    phi[e] = (astar + kstar * wt, kstar * wt * r, kstar * wt * r * r)
check("A4_prices_differ", abs(phi[1][0] - phi[2][0]) < 1e-12 and abs(phi[1][1] - phi[2][1]) > 1e-3,
      phi_econ1=phi[1], phi_econ2=phi[2], phi0_equals_1_plus_abar_minus_D=1 + 0.3 - 0.8)

# ---------------------------------------------------------------- B. persistent-misspecification witness
Dth, Dh, dl, k0, w = Fr(3, 4), Fr(4, 5), Fr(-11, 160), Fr(1, 2), Fr(3, 8)
SMf = lambda x: w / x
okB = (Dth - 1 + k0 * SMf(Dth) == 0) and (Dh - 1 + k0 * (SMf(Dh) + dl) == 0)
Strue = 1 - (1 - 0 / Dth) * (SMf(1) / SMf(Dth))
Sreal = 1 - ((Dh - 0) * (SMf(1) + dl) / (SMf(Dh) + dl) + k0 * dl) / (Dh + k0 * dl)
check("B1_bias_floor_witness", okB and abs(Sreal - Strue) == Fr(1, 196), S_true=str(Strue), S_realized=str(Sreal), gap=str(abs(Sreal - Strue)),
      note="constant impact 1/2, abar=0, one group at memory 0: an algebraic witness, not a CARA dealer equilibrium")

# ---------------------------------------------------------------- C. swapped-impact counterexample (Rev. 99, 1A)
kmin, kmax, q1c, q2c, rr, th, dd = 0.5, 1.5, 0.3, 0.1, (0.3, 0.8), 0.5, 0.2
k1, k2 = (kmin, kmax), (kmax, kmin)
qa = (q1c / kmin, q2c / kmax); qb = (q1c / kmax, q2c / kmin)
wa = [qa[i] * (1 - rr[i]) for i in range(2)]; wb = [qb[i] * (1 - rr[i]) for i in range(2)]
ker = lambda kk, ww, m: sum(kk[i] * ww[i] * rr[i] ** m for i in range(2))
same = max(abs(ker(k1, wa, m) - ker(k2, wb, m)) for m in range(200))
gap = sum((k1[i] + dd) * th * qa[i] for i in range(2)) - sum((k2[i] + dd) * th * qb[i] for i in range(2))
pred = th * dd * (q1c - q2c) * (kmax - kmin) / (kmin * kmax)
check("C1_swapped_impact", same < 1e-15 and abs(gap - pred) < 1e-14, max_kernel_gap=same, budget_gap=gap, formula=pred)

# ---------------------------------------------------------------- D. misspecified dealer root bound, on economy 1
w1, rr1 = 9 / 40, 1 / 5
km = sp.lambdify(D, kminus, 'numpy')
Ffun = lambda x, eps: x - 1 + km(x) * (w1 / (x - rr1) + eps)
J = np.linspace(0.8 - 0.05, 1.0, 20001)
dF = np.gradient(Ffun(J, 0.0), J)
nu, kap_max, kap_min = dF.min(), km(J).max(), km(J).min()
LF = np.abs(dF).max()
rows = []
okD = nu > 0
for eps in (1e-4, 1e-3, 5e-3, -5e-3):
    Dh_ = optimize.brentq(lambda x: Ffun(x, eps), 0.75, 1.0)
    up = kap_max * abs(eps) / nu; low = kap_min * abs(eps) / LF
    rows.append(dict(eps=eps, root_shift=abs(Dh_ - 0.8), upper=up, lower=low))
    okD = okD and (low - 1e-12 <= abs(Dh_ - 0.8) <= up + 1e-12)
check("D1_misspecified_root_bounds", okD, nu=nu, kappa_max=kap_max, kappa_min=kap_min, L_F=LF, rows=rows)

# ---------------------------------------------------------------- E. informed dealer, hard caps (port of dealer_anticipation.py)
def e_clip(mu, sd):
    a_, b_ = (-1 - mu) / sd, (1 - mu) / sd
    return -norm.cdf(a_) + (1 - norm.cdf(b_)) + mu * (norm.cdf(b_) - norm.cdf(a_)) + sd * (norm.pdf(a_) - norm.pdf(b_))


P = [(1.0, 0.1)]; Pp = [(0.25, 0.2), (1.0, 0.05)]   # (cap u_bar, gain b); same weight u_bar*b = 0.1 at one memory
rowsE, okE = [], True
for Em in (1.0, 2.0, 3.0):
    for s in (0.5, 1.0, 2.0):
        fP = sum(c * e_clip(l * Em, abs(l) * s) for c, l in P); fPp = sum(c * e_clip(l * Em, abs(l) * s) for c, l in Pp)
        bnd = sum(c * math.sqrt(2 / math.pi) * abs(l) * s * math.exp(-(1 - abs(l * Em)) ** 2 / (2 * (l * s) ** 2)) for c, l in P + Pp)
        rowsE.append(dict(E_state=Em, sd_state=s, gap=abs(fP - fPp), bound=bnd))
        okE = okE and abs(fP - fPp) <= bnd
r21 = [x for x in rowsE if x['E_state'] == 2.0 and x['sd_state'] == 1.0][0]
r22 = [x for x in rowsE if x['E_state'] == 2.0 and x['sd_state'] == 2.0][0]
check("E1_caps_leak_within_bound", okE, example_state2_sd1=r21, example_state2_sd2=r22, rows=rowsE)

# ---------------------------------------------------------------- F. dormant twins: E[(g)_+] for g ~ N(-delta, s^2)
rowsF, okF = [], True
for dl_, s_ in ((0.2, 0.1), (0.1, 0.1), (0.3, 0.1), (0.05, 0.1)):
    z = dl_ / s_
    closed = s_ * norm.pdf(z) - dl_ * (1 - norm.cdf(z))
    quad = integrate.quad(lambda y: y * norm.pdf((y + dl_) / s_) / s_, 0, np.inf)[0]
    bnd = s_ * norm.pdf(z)
    prob = 1 - norm.cdf(z)
    rowsF.append(dict(delta=dl_, sd=s_, E_pos=closed, quad=quad, bound=bnd, awakening_prob=prob))
    okF = okF and abs(closed - quad) < 1e-10 and closed <= bnd
rng = np.random.default_rng(7)
g = rng.normal(-0.2, 0.1, 2_000_000)
mc = float(np.maximum(g, 0).mean())
check("F1_twin_leak_gaussian", okF and abs(mc - rowsF[0]['E_pos']) < 5e-5, rows=rowsF, monte_carlo_delta2sd=mc)

# ---------------------------------------------------------------- G. the family R_c (Lemma everyK) used by the tracking theorem
def orthonormal_legendre(n):          # orthonormal for the uniform probability on [-1,1]: sqrt(2n+1) P_n
    c = np.zeros(n + 1); c[n] = math.sqrt(2 * n + 1); return c


def rule(K, c):
    q = Lg.legsub(orthonormal_legendre(K), np.concatenate([c * orthonormal_legendre(K - 1), [0.0]]))
    x = np.sort(Lg.legroots(q).real)
    V = np.vander(x, K, increasing=True).T
    mom = [(1 + (-1) ** j) / (2 * (j + 1)) for j in range(K)]   # moments of the uniform probability
    wts = np.linalg.solve(V, mom)
    return x, wts


okG, rowsG = True, []
for K in (2, 3):
    x0, w0 = rule(K, 0.0)
    lam = 1 / sum(np.polynomial.legendre.legval(x0, orthonormal_legendre(j)) ** 2 for j in range(K))
    h = 1e-6
    xs, ws = rule(K, 0.05)
    xh, wh = rule(K, 0.05 + h)
    dw = (wh - ws) / h
    m_lo = max(abs(sum(ws * xs ** p) - sum(w0 * x0 ** p)) for p in range(2 * K - 1))
    m_hi = abs(sum(ws * xs ** (2 * K - 1)) - sum(w0 * x0 ** (2 * K - 1)))
    rowsG.append(dict(K=K, weights_eq_christoffel=float(np.max(np.abs(lam - w0))), moment_gap_below_2K_1=m_lo,
                      moment_gap_at_2K_1=m_hi, dweight_dc=dw.tolist()))
    okG = okG and np.max(np.abs(lam - w0)) < 1e-12 and m_lo < 1e-12 and m_hi > 1e-4 and np.max(np.abs(dw)) > 1e-3
check("G1_family_Rc", okG, rows=rowsG)

# ---------------------------------------------------------------- H. nonlinear traders (prop. on nonlinear composition): C4 of open_checks3
a4, kap4 = 0.2, 0.5


def taps(th_, Amp, T=40):
    w1_, w2_, l1, l2, r1_, r2_ = th_
    c = np.array([w1_ / l1, w2_ / l2]); l = np.array([l1, l2]); r = np.array([r1_, r2_])
    x = np.zeros(T); mm = np.zeros(2); x[0] = kap4 * Amp
    for t in range(1, T):
        mm = r * mm + x[t - 1]; x[t] = a4 * x[t - 1] + kap4 * np.sum(c * np.tanh(l * mm))
    return x


def sigQ(th_, As=(0.25, 0.5, 1.0, 1.5)):
    th_ = np.array(th_, float); h = 1e-6; Jm = []
    for k in range(6):
        e = np.zeros(6); e[k] = h
        Jm.append(np.concatenate([(taps(th_ + e, Amp) - taps(th_ - e, Amp)) / (2 * h) for Amp in As]))
    Jm = np.array(Jm).T; I = Jm.T @ Jm; w1_, w2_ = th_[0], th_[1]
    gg = np.zeros(6); gg[0] = w2_ / (w1_ + w2_) ** 2; gg[1] = -w1_ / (w1_ + w2_) ** 2
    return float(gg @ np.linalg.solve(I, gg))


des = [0.1, 0.05, 0.025, 0.0125]
eq = [sigQ([0.15, 0.15, 1.0, 1.0, 0.5 - d_, 0.5 + d_]) for d_ in des]
di = [sigQ([0.15, 0.15, 1.0, 2.0, 0.5 - d_, 0.5 + d_]) for d_ in des]
re_ = [eq[i + 1] / eq[i] for i in range(3)]; rd_ = [di[i + 1] / di[i] for i in range(3)]
zero_di = sigQ([0.15, 0.15, 1.0, 2.0, 0.5, 0.5])
try:
    sigQ([0.15, 0.15, 1.0, 1.0, 0.5, 0.5]); sing = False
except np.linalg.LinAlgError:
    sing = True
check("H1_nonlinear_composition", sing and np.isfinite(zero_di) and all(50 < x < 80 for x in re_) and rd_[0] > rd_[1] > rd_[2] and rd_[-1] < 4,
      ratio_per_halving_equal=re_, ratio_per_halving_distinct=rd_, variance_distinct_at_zero_spacing=zero_di, equal_singular_at_zero=sing)

# ---------------------------------------------------------------- I. hidden slow feedback: exact Gaussian KL vs the bound
def resp_matrix(a_, kap, q0, q1, r, T):
    # x_t = a x_{t-1} + kap(q0 y0_{t-1} + q1 y1_{t-1}) + eps_t,  y0 = x (memory 0), y1_t = r y1_{t-1} + (1-r) x_t; x_0 = 0
    # x = B eps, B lower triangular Toeplitz with unit diagonal (impulse response h, h_0 = 1)
    h = np.zeros(T); y1 = 0.0; xprev = 0.0
    for t in range(T):
        e = 1.0 if t == 0 else 0.0
        xt = a_ * xprev + kap * (q0 * xprev + q1 * y1) + e
        y1 = r * y1 + (1 - r) * xt; xprev = xt; h[t] = xt
    B = np.zeros((T, T))
    for i in range(T):
        B[i, :i + 1] = h[:i + 1][::-1]
    return B


def kl_gauss(B0, B1):
    # KL(N(0,s^2 B0 B0') || N(0,s^2 B1 B1')) with unit-diagonal triangular B: log-determinants vanish
    from scipy.linalg import solve_triangular
    M = solve_triangular(B1, B0, lower=True, unit_diagonal=True)
    return 0.5 * (float(np.sum(M ** 2)) - B0.shape[0])


okI, rowsI = True, []
a_, kap, c, mu, sig = 0.2, 0.5, 0.3, 0.1, 1.0
q0 = (1 - c - a_) / kap; q1 = (c + mu) / kap
for T in (10, 40):
    B0 = resp_matrix(a_, kap, q0, 0.0, 0.5, T)
    for r in (0.9, 0.99, 0.999):
        B1 = resp_matrix(a_, kap, q0, q1, r, T)
        kl = kl_gauss(B0, B1); bnd = (c + mu) ** 2 * (1 - r) ** 2 * T ** 3 / (2 * c)
        rowsI.append(dict(T=T, r=r, KL=kl, bound=bnd, TV_upper=math.sqrt(kl / 2)))
        okI = okI and kl <= bnd
check("I1_hidden_slow_feedback_KL", okI, budget_E0=a_ + kap * q0, budget_Er=a_ + kap * (q0 + q1), rows=rowsI)

# ---------------------------------------------------------------- J. continuous throttle: unique admission, margin floor
def admit(g_, a_, kap, Q):
    hfun = lambda al: al - g_(1 - a_ - kap * al * Q)
    return optimize.brentq(hfun, 0.0, 1.0) if hfun(0.0) < 0 else 0.0


Mmin, Mmax = 0.02, 0.10
glin = lambda m: float(np.clip((m - Mmin) / (Mmax - Mmin), 0.0, 1.0))
okJ, rowsJ = True, []
prev = 1.0
for Q in np.linspace(0, 20, 401):
    al = admit(glin, 0.5, 0.5, Q); M = 1 - 0.5 - 0.5 * al * Q
    grid = np.linspace(0, 1, 2001); hv = grid - np.array([glin(1 - 0.5 - 0.5 * g * Q) for g in grid])
    incr = bool(np.all(np.diff(hv) > 0))          # h strictly increasing => at most one root
    okJ = okJ and incr and (M >= min(Mmin, 0.5) - 1e-12) and (al <= prev + 1e-12) and (al == 0 or M > Mmin - 1e-12) and abs(al - glin(M)) < 1e-9
    prev = al
    if Q in (0.0, 1.0, 5.0, 20.0):
        rowsJ.append(dict(Q=float(Q), alpha=al, margin=M))
check("J1_throttle", okJ, rows=rowsJ)

# ---------------------------------------------------------------- K. injected i.i.d. flow does not bias the passive budget estimate
from scipy.signal import lfilter
rng = np.random.default_rng(5)
a_, kap, T, Lg_ = 0.3, 0.5, 100_000, 30
w_, r_ = np.array([0.15, 0.05]), np.array([0.3, 0.8])
S_true = a_ + kap * float(np.sum(w_ / (1 - r_)))
Pl = np.array([1.0])                      # lag-operator polynomials, ascending powers
for rv in r_:
    Pl = np.convolve(Pl, [1.0, -rv])
Dl = np.convolve(Pl, [1.0, -a_])
for i in range(2):
    Qi = np.array([1.0])
    for j in range(2):
        if j != i:
            Qi = np.convolve(Qi, [1.0, -r_[j]])
    term = kap * w_[i] * np.concatenate([[0.0], Qi]); term = np.concatenate([term, np.zeros(len(Dl) - len(term))])
    Dl = Dl - term                         # x (1 - aL - kap L sum w/(1-rL)) = innovation


def sim(sig_nu):
    e = rng.standard_normal(T) + kap * sig_nu * rng.standard_normal(T)   # news plus injected flow kap*nu
    x = lfilter(Pl, Dl, e)
    X = np.column_stack([x[Lg_ - 1 - j:T - 1 - j] for j in range(Lg_)])
    yv = x[Lg_:] - a_ * x[Lg_ - 1:T - 1]
    return a_ + float(np.linalg.lstsq(X, yv, rcond=None)[0].sum())


reps0 = [sim(0.0) for _ in range(40)]; reps3 = [sim(3.0) for _ in range(40)]
m0, m3 = float(np.mean(reps0)), float(np.mean(reps3))
se0, se3 = float(np.std(reps0) / np.sqrt(40)), float(np.std(reps3) / np.sqrt(40))
check("K1_injected_flow", abs(m0 - S_true) < 4 * se0 + 1e-3 and abs(m3 - S_true) < 4 * se3 + 1e-3, S_true=S_true,
      mean_S_hat_no_injection=m0, se_no_injection=se0, mean_S_hat_injection_sd3=m3, se_injection=se3, reps=40, T=T, lags=Lg_)

json.dump(OUT, open("check_p3_results.json", "w"), indent=1, default=str)
print("\nSUMMARY:", "ALL PASS" if not FAILS else "FAILED: " + ", ".join(FAILS))
