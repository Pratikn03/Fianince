"""Temporal aggregation: what a daily estimate says about a loop that closes within the day (master plan, Fix 10).

Minute economy (main text, Section 3), composite shock u_t = kappa v_t + eps_t with unit variance:
    x_t     = a x_{t-1} + kappa sum_i q_i y_{i,t-1} + u_t,
    y_{i,t} = r_i y_{i,t-1} + (1 - r_i) x_t,            budget S = a + kappa sum_i q_i.
Tagged flow of class i in minute t: f_{i,t} = q_i y_{i,t-1}. A day has n = 390 minutes. Daily data: the close
X_d = x_{dn} and the day's class flows F_{i,d} = sum of f_{i,t} over the day's minutes.

Daily estimator (the estimator of Supplement Section S15, with the model's pricing error in place of its proxy):
    F_{i,d} = r_i F_{i,d-1} + w_i X_{d-1} + error            (one regression per class)
    X_d     = sum_{j=1..5} a_j X_{d-j} + kappa U_{d-1} + error,   U = sum_i F_i
    feedback U_hat = kappa_hat sum_i w_hat_i / (1 - r_hat_i),      with stock fixed effects in a panel.

Parts.
  A  Checks of Proposition `prop:aggregation`: the bracket max(S, r_max) <= rho <= 1 - (1 - S)(1 - r_max), with
     equality on the right for one class and a = 0; the impulse bound 0 <= psi_m <= rho^m; and the identity
     "predictable share of the close = tail energy of the impulse response".
  B  Exact population value of the daily estimator on a grid fixed before any value was computed: one class, a = 0,
     budgets 0.5, 0.75, 0.85 and memory half-lives 1, 5, 15, 30, 60, 120, 240, 390, 780, 1950 minutes.
  C  T10.1. Designs and rule fixed before any value was computed:
       primary design: one class, a = 0, S = 0.75, half-life 60 minutes, n = 390;
       companions: the same with half-lives 5 and 390 minutes;
       panel of 300 independent stocks, 1,000 days after a burn-in of 20 days, Gaussian shocks, seed 20261204;
       pass if the panel estimate of the primary design lies in [0.0005, 0.01] (the plan's window).
     Reported as well: the population value, the standardized distance of the panel estimate from it (bootstrap over
     stocks, 999 draws), and the share of single-stock estimates inside the window.
  D  The fold of Supplement Theorem S8.1 for the dealer primitives of Supplement Section S8 (abar 0.6, A 0.2,
     sigma_F^2 1, sigma_xi^2 0.25) and one group at r = 0.7 with weight 0.02, scaled by lambda: the threshold, the
     branch as lambda rises to it, V < 2 sigma_F^2, the reduced-form budget, and the daily trace of the economy at
     the fold when its period is read as a minute. The parameters are stated design choices, not estimates.

`--dry` writes to the path given after it, uses another seed and a smaller panel, and is for debugging only.
`--reproduce` repeats the official run (same seed, same panel) and writes to the path given after it.
Without a flag the script writes temporal_aggregation_results.json next to this file, once: it refuses to overwrite it.
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import solve_discrete_lyapunov
from scipy.optimize import brentq, minimize_scalar

OUT = Path(__file__).with_name('temporal_aggregation_results.json')
N_MIN = 390
WINDOW = (0.0005, 0.01)
SEED = 20261204
HALF_LIVES = [1, 5, 15, 30, 60, 120, 240, 390, 780, 1950]
BUDGETS = [0.5, 0.75, 0.85]
PRIMARY = dict(S=0.75, half_life=60)
COMPANIONS = [dict(S=0.75, half_life=5), dict(S=0.75, half_life=390)]
LAGS = 5


def rate(half_life):
    return 0.5 ** (1.0 / half_life)


def matrices(a, kappa, q, r):
    q, r = np.asarray(q, float), np.asarray(r, float)
    K = len(q)
    eta = 1 - r
    A = np.zeros((K + 1, K + 1))
    A[0, 0] = a
    A[0, 1:] = kappa * q
    A[1:, 0] = eta * a
    A[1:, 1:] = np.diag(r) + np.outer(eta, kappa * q)
    b = np.concatenate([[1.0], eta])
    C = np.hstack([np.zeros((K, 1)), np.diag(q)])
    return A, b, C


def impulse(a, kappa, q, r, M):
    """psi_m by the autoregression x_t = sum_j c_j x_{t-j} + u_t, c_1 = a + kappa k_0, c_j = kappa k_{j-1}."""
    q, r = np.asarray(q, float), np.asarray(r, float)
    w = q * (1 - r)
    j = np.arange(M)
    c = kappa * (w[None, :] * r[None, :] ** j[:, None]).sum(1)
    c[0] += a
    psi = np.zeros(M + 1)
    psi[0] = 1.0
    for m in range(1, M + 1):
        psi[m] = np.dot(c[:m], psi[m - 1::-1][:m])
    return psi


def impulse_state(A, b, M):
    """psi_m = e_x' A^m b, by iteration of the state equation (independent of the autoregression above)."""
    psi = np.zeros(M + 1)
    v = b.copy()
    for m in range(M + 1):
        psi[m] = v[0]
        v = A @ v
    return psi


def daily_population(a, kappa, q, r, n=N_MIN, lags=LAGS):
    """Exact population limits of the daily estimator, from the minute state-space model."""
    A, b, C = matrices(a, kappa, q, r)
    K = len(q)
    dim = K + 1
    Gam = solve_discrete_lyapunov(A, np.outer(b, b))
    Apow = [np.eye(dim)]
    for _ in range(n):
        Apow.append(Apow[-1] @ A)
    P = [np.zeros((dim, dim))]
    for k in range(n):
        P.append(P[-1] + Apow[k])
    Phi, G = Apow[n], C @ P[n]
    Qxx = np.zeros((dim, dim))
    Qzz = np.zeros((K, K))
    Qxz = np.zeros((dim, K))
    for i in range(1, n + 1):
        v = Apow[n - i] @ b
        Qxx += np.outer(v, v)
        if i <= n - 1:
            g = C @ P[n - i] @ b
            Qzz += np.outer(g, g)
            Qxz += np.outer(v, g)
    lyap_err = float(np.abs(Phi @ Gam @ Phi.T + Qxx - Gam).max())
    e = np.zeros(dim)
    e[0] = 1.0
    one = np.ones(K)
    varF = G @ Gam @ G.T + Qzz
    cov_s_F = Phi @ Gam @ G.T + Qxz                    # Cov(s_d, F_d)
    covFF1 = G @ cov_s_F                               # Cov(F_d, F_{d-1})
    covF_X1 = G @ Gam @ e                              # Cov(F_d, X_{d-1})
    covF1_X1 = cov_s_F.T @ e                           # Cov(F_{d-1}, X_{d-1})
    varX = Gam[0, 0]
    r_hat, w_hat = np.zeros(K), np.zeros(K)
    for i in range(K):
        M2 = np.array([[varF[i, i], covF1_X1[i]], [covF1_X1[i], varX]])
        rhs = np.array([covFF1[i, i], covF_X1[i]])
        r_hat[i], w_hat[i] = np.linalg.solve(M2, rhs)
    Phipow = [np.eye(dim)]
    for _ in range(lags + 1):
        Phipow.append(Phipow[-1] @ Phi)
    gx = [float(e @ Phipow[h] @ Gam @ e) for h in range(lags + 1)]     # Cov(X_d, X_{d-h})
    R = np.zeros((lags + 1, lags + 1))
    rhs = np.zeros(lags + 1)
    for i in range(lags):
        for j in range(lags):
            R[i, j] = gx[abs(i - j)]
        rhs[i] = gx[i + 1]
    # U_{d-1} against X_{d-j}, j = 1..lags
    cu = [float(e @ cov_s_F @ one)]
    for j in range(2, lags + 1):
        cu.append(float(e @ Gam @ Phipow[j - 2].T @ G.T @ one))
    for i in range(lags):
        R[i, lags] = R[lags, i] = cu[i]
    R[lags, lags] = float(one @ varF @ one)
    rhs[lags] = float(e @ Phi @ cov_s_F @ one)
    coef = np.linalg.solve(R, rhs)
    kap_hat = coef[lags]
    U_hat = float(kap_hat * np.sum(w_hat / (1 - r_hat)))
    R2n = float(e @ Phi @ Gam @ Phi.T @ e / varX)
    R2_price = float(coef @ rhs / varX)
    rho = float(np.abs(np.linalg.eigvals(A)).max())
    return dict(U_hat=U_hat, kappa_hat=float(kap_hat), r_hat=r_hat.tolist(), w_hat=w_hat.tolist(),
                a_sum=float(coef[:lags].sum()), R2_n=R2n, R2_price=R2_price, rho=rho, rho_n=rho ** n,
                var_x=float(varX), lyap_err=lyap_err)


def one_class(S, half_life):
    r = rate(half_life)
    return dict(a=0.0, kappa=1.0, q=np.array([S]), r=np.array([r]))


def part_a():
    rng = np.random.default_rng(7)
    worst_lo, worst_hi, worst_imp, worst_id, worst_two = np.inf, np.inf, -np.inf, 0.0, 0.0
    cases = []
    for trial in range(200):
        K = int(rng.integers(1, 5))
        r = rng.uniform(0.0, 0.995, K)
        S = rng.uniform(0.05, 0.98)
        a = rng.uniform(0, S) if trial % 2 else 0.0
        share = rng.dirichlet(np.ones(K))
        q = (S - a) * share
        A, b, C = matrices(a, 1.0, q, r)
        rho = float(np.abs(np.linalg.eigvals(A)).max())
        lo, hi = max(S, r.max()), 1 - (1 - S) * (1 - r.max())
        worst_lo = min(worst_lo, rho - lo)
        worst_hi = min(worst_hi, hi - rho)
        M = 600
        psi = impulse(a, 1.0, q, r, M)
        worst_imp = max(worst_imp, float((psi - rho ** np.arange(M + 1)).max()), float((-psi).max()))
        # identity: predictable share n steps ahead = tail energy share (tail summed far out)
        n = 25
        Gam = solve_discrete_lyapunov(A, np.outer(b, b))
        An = np.linalg.matrix_power(A, n)
        share_state = float((An @ Gam @ An.T)[0, 0] / Gam[0, 0])
        long = impulse_state(A, b, 40000)
        worst_two = max(worst_two, float(np.abs(long[:M + 1] - psi).max()))
        share_tail = float((long[n:] ** 2).sum() / (long ** 2).sum())
        worst_id = max(worst_id, abs(share_state - share_tail))
        if trial < 3:
            cases.append(dict(K=K, S=float(S), a=float(a), rho=rho, lower=float(lo), upper=float(hi)))
    eq = []
    for S in BUDGETS:
        for h in (1, 60, 1950):
            d = one_class(S, h)
            A, b, C = matrices(d['a'], d['kappa'], d['q'], d['r'])
            rho = float(np.abs(np.linalg.eigvals(A)).max())
            eq.append(abs(rho - (1 - (1 - S) * (1 - d['r'][0]))))
    ok = (worst_lo > -1e-12 and worst_hi > -1e-12 and worst_imp < 1e-12 and worst_id < 1e-9 and max(eq) < 1e-12
          and worst_two < 1e-10)
    return dict(trials=200, min_rho_minus_lower=float(worst_lo), min_upper_minus_rho=float(worst_hi),
                max_impulse_excess=float(worst_imp), max_identity_gap=float(worst_id),
                max_gap_between_two_impulse_computations=float(worst_two), one_class_equality_gap=float(max(eq)),
                examples=cases, passed=bool(ok))


def part_b():
    rows = []
    for S in BUDGETS:
        for h in HALF_LIVES:
            d = one_class(S, h)
            p = daily_population(**d)
            rows.append(dict(S=S, half_life=h, r=float(d['r'][0]), rho=p['rho'], rho_n=p['rho_n'], R2_n=p['R2_n'],
                             R2_price=p['R2_price'], r_hat=p['r_hat'][0], w_hat=p['w_hat'][0],
                             kappa_hat=p['kappa_hat'], U_hat=p['U_hat'], attenuation=S / p['U_hat'] if p['U_hat'] > 0 else None,
                             in_window=bool(WINDOW[0] <= p['U_hat'] <= WINDOW[1]), lyap_err=p['lyap_err']))
    return rows


def simulate_panel(d, n_stocks, n_days, burn, rng, n=N_MIN):
    """Minute simulation of n_stocks independent markets; returns daily closes and daily class flows."""
    a, kappa, q, r = d['a'], d['kappa'], d['q'], d['r']
    K = len(q)
    eta = 1 - r
    x = np.zeros(n_stocks)
    y = np.zeros((n_stocks, K))
    X = np.zeros((n_days, n_stocks))
    Fd = np.zeros((n_days, n_stocks, K))
    for day in range(-burn, n_days):
        u = rng.standard_normal((n, n_stocks))
        acc = np.zeros((n_stocks, K))
        for t in range(n):
            f = y * q                                  # flows of this minute: q_i y_{i,t-1}
            acc += f
            x = a * x + kappa * f.sum(1) + u[t]
            y = y * r + x[:, None] * eta
        if day >= 0:
            X[day] = x
            Fd[day] = acc
    return X, Fd


def stock_moments(X, Fd, lags=LAGS):
    """Per-stock within-stock cross-products of the two daily regressions."""
    n_days, n_stocks, K = Fd.shape
    idx = np.arange(lags, n_days)
    out = []
    for s in range(n_stocks):
        xs, fs = X[:, s], Fd[:, s, :]
        U = fs.sum(1)
        Z = np.column_stack([xs[idx - j] for j in range(1, lags + 1)] + [U[idx - 1]])
        yv = xs[idx]
        Z = Z - Z.mean(0)
        yv = yv - yv.mean()
        flows = []
        for i in range(K):
            W = np.column_stack([fs[idx - 1, i], xs[idx - 1]])
            yy = fs[idx, i]
            W = W - W.mean(0)
            yy = yy - yy.mean()
            flows.append((W.T @ W, W.T @ yy))
        out.append((Z.T @ Z, Z.T @ yv, flows))
    return out


def estimate(moms, which, lags=LAGS):
    ZZ = sum(moms[s][0] for s in which)
    Zy = sum(moms[s][1] for s in which)
    coef = np.linalg.solve(ZZ, Zy)
    kap = coef[lags]
    K = len(moms[0][2])
    tot = 0.0
    rs, ws = [], []
    for i in range(K):
        WW = sum(moms[s][2][i][0] for s in which)
        Wy = sum(moms[s][2][i][1] for s in which)
        rh, wh = np.linalg.solve(WW, Wy)
        rs.append(float(rh))
        ws.append(float(wh))
        tot += wh / (1 - rh)
    return dict(U_hat=float(kap * tot), kappa_hat=float(kap), r_hat=rs, w_hat=ws, a_sum=float(coef[:lags].sum()))


def run_design(spec, n_stocks, n_days, burn, rng, boot_rng, n_boot):
    d = one_class(spec['S'], spec['half_life'])
    pop = daily_population(**d)
    X, Fd = simulate_panel(d, n_stocks, n_days, burn, rng)
    moms = stock_moments(X, Fd)
    panel = estimate(moms, range(n_stocks))
    boots = np.array([estimate(moms, boot_rng.integers(0, n_stocks, n_stocks))['U_hat'] for _ in range(n_boot)])
    se = float(boots.std(ddof=1))
    singles = np.array([estimate(moms, [s])['U_hat'] for s in range(n_stocks)])
    inwin = float(np.mean((singles >= WINDOW[0]) & (singles <= WINDOW[1])))
    return dict(S=spec['S'], half_life=spec['half_life'], r=float(d['r'][0]), population=pop, panel=panel,
                bootstrap_se=se, z_vs_population=(panel['U_hat'] - pop['U_hat']) / se if se > 0 else None,
                in_window=bool(WINDOW[0] <= panel['U_hat'] <= WINDOW[1]),
                single_stock=dict(median=float(np.median(singles)), q05=float(np.quantile(singles, 0.05)),
                                  q95=float(np.quantile(singles, 0.95)), share_in_window=inwin,
                                  share_negative=float(np.mean(singles < 0))),
                attenuation=spec['S'] / panel['U_hat'] if panel['U_hat'] > 0 else None,
                stock_days=int(n_stocks * (n_days - LAGS)))


def part_c(dry):
    n_stocks, n_days, burn, n_boot = (40, 300, 10, 199) if dry else (300, 1000, 20, 999)
    seed = 99 if dry else SEED
    rng = np.random.default_rng(seed)
    boot_rng = np.random.default_rng(seed + 1)
    prim = run_design(PRIMARY, n_stocks, n_days, burn, rng, boot_rng, n_boot)
    comps = [run_design(c, n_stocks, n_days, burn, rng, boot_rng, n_boot) for c in COMPANIONS]
    return dict(seed=seed, n_stocks=n_stocks, n_days=n_days, burn_days=burn, minutes_per_day=N_MIN, bootstrap=n_boot,
                window=list(WINDOW), primary=prim, companions=comps, passed=bool(prim['in_window']))


def kappa_minus(D, abar, A, sF2, sX2):
    disc = (D - abar) ** 2 - 4 * A ** 2 * sF2 * sX2
    return D * ((D - abar) - np.sqrt(disc)) / (2 * A * sX2)


def part_d():
    abar, Ad, sF2, sX2 = 0.6, 0.2, 1.0, 0.25
    w, r = np.array([0.02]), np.array([0.7])
    Dmin = abar + 2 * Ad * np.sqrt(sF2 * sX2)
    Dstar = max(Dmin, r.max())

    def SM(D):
        return float(np.sum(w / (D - r)))

    def ratio(D):
        return (1 - D) / (kappa_minus(D, abar, Ad, sF2, sX2) * SM(D))

    res = minimize_scalar(lambda D: -ratio(D), bounds=(Dstar + 1e-10, 1 - 1e-10), method='bounded',
                          options=dict(xatol=1e-13))
    Dcrit, lam_crit = float(res.x), float(-res.fun)
    kap1 = kappa_minus(1.0, abar, Ad, sF2, sX2)
    upper = 1.0 / (kap1 * SM(1.0))

    def reduced(D, lam):
        kap = kappa_minus(D, abar, Ad, sF2, sX2)
        V = sF2 + kap ** 2 * sX2 / D ** 2
        a_s, k_s = abar / D, kap / D
        wt = lam * w * (D - abar) / (D - r)
        S_star = a_s + k_s * float(np.sum(wt / (1 - r)))
        return kap, V, a_s, k_s, wt, S_star

    rows = []
    for frac in (0.0, 0.25, 0.5, 0.75, 0.9, 0.99, 0.999, 0.9999, 1.0):
        lam = frac * lam_crit
        if frac == 0.0:
            D = 1.0
        elif frac == 1.0:
            D = Dcrit
        else:
            D = brentq(lambda z: z - 1 + lam * kappa_minus(z, abar, Ad, sF2, sX2) * SM(z), Dcrit, 1.0, xtol=1e-15)
        kap, V, a_s, k_s, wt, S_star = reduced(D, lam)
        # the reduced form read at the minute scale: daily trace
        q_eff = wt / (1 - r)
        Amat, b, C = matrices(a_s, k_s, q_eff, r)
        rho = float(np.abs(np.linalg.eigvals(Amat)).max())
        psi = impulse_state(Amat, b, 4000)
        R2n = float((psi[N_MIN:] ** 2).sum() / (psi ** 2).sum())
        rows.append(dict(frac=frac, lam=lam, D=float(D), kappa=float(kap), V_over_sF2=float(V / sF2),
                         depth=float(D / kap), S_star=float(S_star), rho=rho, R2_n=R2n,
                         sqrt_ratio=float((D - Dcrit) / np.sqrt(lam_crit - lam)) if frac < 1.0 else None))
    ok = (all(row['V_over_sF2'] < 2 for row in rows) and rows[-1]['S_star'] < 1 and 0 < lam_crit < upper
          and Dcrit > Dstar)
    near = [row['sqrt_ratio'] for row in rows if row['frac'] in (0.99, 0.999, 0.9999)]
    return dict(primitives=dict(abar=abar, A=Ad, sF2=sF2, sX2=sX2, w=w.tolist(), r=r.tolist()), D_min=float(Dmin),
                D_crit=Dcrit, lam_crit=lam_crit, lam_upper=float(upper), rows=rows, sqrt_ratios_near_fold=near,
                passed=bool(ok))


def main():
    dry = '--dry' in sys.argv
    again = '--reproduce' in sys.argv
    if dry:
        out_path = Path(sys.argv[sys.argv.index('--dry') + 1])
    elif again:
        out_path = Path(sys.argv[sys.argv.index('--reproduce') + 1])
    elif OUT.exists():
        sys.exit('results file exists; the official run is made once (use --reproduce PATH to repeat it elsewhere)')
    else:
        out_path = OUT
    res = dict(dry=dry, part_a=part_a(), part_b=part_b(), part_c=part_c(dry), part_d=part_d())
    out_path.write_text(json.dumps(res, indent=1))
    a, c, d = res['part_a'], res['part_c'], res['part_d']
    print('part A', 'PASS' if a['passed'] else 'FAIL', 'bracket slack', a['min_rho_minus_lower'], a['min_upper_minus_rho'],
          'impulse excess', a['max_impulse_excess'], 'identity gap', a['max_identity_gap'])
    for row in res['part_b']:
        if row['S'] == 0.75:
            print('part B  S 0.75  half-life', row['half_life'], ' population daily feedback', row['U_hat'],
                  ' R2_n', row['R2_n'])
    p = c['primary']
    print('T10.1', 'PASS' if c['passed'] else 'FAIL', 'panel estimate', p['panel']['U_hat'], 'population',
          p['population']['U_hat'], 'z', p['z_vs_population'], 'single-stock share in window',
          p['single_stock']['share_in_window'])
    for comp in c['companions']:
        print('  companion half-life', comp['half_life'], 'panel', comp['panel']['U_hat'], 'population',
              comp['population']['U_hat'], 'z', comp['z_vs_population'])
    print('part D', 'PASS' if d['passed'] else 'FAIL', 'lam_crit', d['lam_crit'], 'D_crit', d['D_crit'],
          'V/sF2 at fold', d['rows'][-1]['V_over_sF2'], 'S* at fold', d['rows'][-1]['S_star'])


if __name__ == '__main__':
    main()
