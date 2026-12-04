"""Class-specific price impact: numerical checks for Technical Appendix Section app:hetimpact
(Fix 9 of the master plan of 4 December 2026).

Model. The baseline of the main text, equation (eq:baseline), with one impact per class:

    x_t = a x_{t-1} + sum_i kappa_i q_i y_{i,t-1} + eps_t,      y_{i,t} = r_i y_{i,t-1} + (1 - r_i) x_t.

With w_i = q_i (1 - r_i), the impact-weighted kernel is ktilde_m = sum_i kappa_i w_i r_i^m and the budget is
Stilde = a + sum_i kappa_i q_i. Prices depend on the classes through ktilde alone.

Part A  (test T9.1) the homogeneous reduction. With kappa_i = lam for every class, the objects computed by this
        file's class-specific code must equal the common-impact objects of the main text:
        Theorem 4.1: kernel, price impulse response, spectrum, budget (lam times the kernel of the merged measure);
        Theorem 5.1: the dealer equilibrium (kappa, D, V) of equation (eq:eq-system) with execution shares e_i = 1,
                     solved here by an independent routine and compared with equilibrium_uniform_cut_check.roots;
        Theorem 6.1: the Gauss and Gauss-Radau hard pair still matches every moment through degree 2K - 2 and
                     differs at degree 2K - 1 by lam times the common-impact gap.
        Pass: every difference at most 1e-12.
Part B  scale indeterminacy. Economies (kappa_i / c_i, c_i q_i) for random c_i > 0 have the same ktilde: the price
        impulse response and the spectrum must agree to 1e-12, and the divergence rate between the two price laws
        must be below 1e-12.
Part C  (test T9.2) two three-class economies with kappa_Dealer < 0 < kappa_Foreign < kappa_Trust.
        C1: the point estimates printed in the paper for Taiwan, 2013-2016 (main-text Table tab:taiwan and
            Supplement Section S15): r = (0.35, 0.41, 0.33), w = (0.24, 0.066, -0.022),
            kappa = (0.0035, 0.012, -0.00037), a = 0.97. No data file is read.
        C2: a stress design with the same signs of the impacts and a positive-feedback dealer class, so that the
            impact-weighted measure is signed: r as in C1, w = (0.3, 0.1, 0.2), kappa = (0.5, 1.2, -0.4), a = 0.3.
        For each: a stationary law exists (spectral radius of the state matrix below one, and every root of
        1 - z (a + sum_m ktilde_m z^m) outside the unit circle), Stilde < 1, and the autocovariances of simulated
        prices at lags 0 to 20 agree with the autocovariances computed from ktilde alone.
        Rule fixed before the run: REPS = 400 paths of length T = 20,000 started from the stationary law, seed
        20261204; the estimator at lag l is the mean of x_t x_{t+l} (the mean of x is known to be zero); the Monte
        Carlo standard error is the standard deviation across paths over sqrt(REPS). Pass: every standardized
        difference below 4 in absolute value in both designs. The share below 2 is reported.
Part D  the wedge with tags. Two classes with the same memory: economies with impacts (kappa_1, kappa_2) and
        (kappa_1 + d / q_1, kappa_2 - d / q_2) have the same joint law of prices and tagged flows (covariance
        matrices of (x, y_1, y_2) agree to 1e-12) and budgets after a halt of class 1 that differ by d.

The parameters of Parts A, B, D and of C2 are design choices; C1 uses printed estimates. Writes
heterogeneous_impact_results.json next to this file (or to the path given as first argument). With --dry, Part C
runs with 20 short paths and another seed, to test the code, and the output is marked as a dry run.
Needs numpy and scipy.
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import solve_discrete_lyapunov
from scipy.optimize import brentq

from equilibrium_uniform_cut_check import gauss_pair, roots

HERE = Path(__file__).resolve().parent
ARGS = [x for x in sys.argv[1:] if x != '--dry']
DRY = '--dry' in sys.argv[1:]
OUT = Path(ARGS[0]) if ARGS else HERE / 'heterogeneous_impact_results.json'

SEED, REPS, T, LAGS = 20261204, 400, 20000, 21
LAG = 200
TOL = 1e-12


def state_matrices(a, kap, q, r):
    """State (x, y_1, ..., y_K); x_t = a x_{t-1} + sum kap_i q_i y_{i,t-1} + eps_t."""
    k = len(r)
    A = np.zeros((k + 1, k + 1))
    A[0, 0] = a
    A[0, 1:] = kap * q
    for i in range(k):
        A[1 + i, 0] = (1 - r[i]) * a
        A[1 + i, 1:] = (1 - r[i]) * kap * q
        A[1 + i, 1 + i] += r[i]
    B = np.concatenate([[1.0], 1 - r])
    return A, B


def ktilde(kap, q, r, m=LAG):
    om = kap * q * (1 - r)
    return np.array([float(np.sum(om * r ** j)) for j in range(m)])


def impulse(a, kap, q, r, m=LAG):
    A, B = state_matrices(a, kap, q, r)
    s, out = B.copy(), []
    for _ in range(m):
        out.append(s[0])
        s = A @ s
    return np.array(out)


def spectrum_from_measure(a, om, r, omega, sigma=1.0):
    """Spectral density of x (times 2 pi) from the impact-weighted atoms (om_i, r_i) alone."""
    z = np.exp(-1j * omega)
    Q = 1 - a * z - sum(om[i] * z / (1 - r[i] * z) for i in range(len(r)))
    return sigma ** 2 / np.abs(Q) ** 2


def autocov_from_measure(a, om, r, lags, n=1 << 20):
    """Autocovariances of x from the impact-weighted measure alone, by integrating the spectrum."""
    omega = (np.arange(n) + 0.5) * 2 * np.pi / n
    f = spectrum_from_measure(a, om, r, omega)
    return np.array([float(np.mean(f * np.cos(l * omega))) for l in range(lags)])


def kl_rate(pa, pb, n=1 << 16):
    omega = (np.arange(n) + 0.5) * 2 * np.pi / n
    ratio = spectrum_from_measure(*pa, omega) / spectrum_from_measure(*pb, omega)
    return float(np.mean(ratio - 1 - np.log(ratio)) / 2)


def budget(a, kap, q):
    return float(a + np.sum(kap * q))


def stieltjes(D, om, r):
    return float(np.sum(om / (D - r)))


def dealer_roots(e, w, r, prim, grid=200001):
    """Roots D in (max(D_min, max r), 1] of the dealer system (eq:eq-system) for the execution-weighted measure
    sum_i e_i w_i delta_{r_i}: D = 1 - kappa S(D), kappa (D - abar) = A V D, V = sF2 + kappa^2 sxi2 / D^2, on the
    low-impact branch. Independent of equilibrium_uniform_cut_check.roots."""
    abar, Arisk, sF2, sxi2 = prim
    om = e * w

    def kappa_minus(D):
        disc = (D - abar) ** 2 - 4 * Arisk ** 2 * sF2 * sxi2
        if disc < 0:
            return None
        return (D * (D - abar) - D * np.sqrt(disc)) / (2 * Arisk * sxi2)

    def F(D):
        k = kappa_minus(D)
        return None if k is None else 1 - D - k * stieltjes(D, om, r)

    lo = max(abar + 2 * Arisk * np.sqrt(sF2 * sxi2), float(np.max(r))) + 1e-9
    xs = np.linspace(lo, 1.0, grid)
    vals = [F(x) for x in xs]
    out = []
    for x0, x1, v0, v1 in zip(xs[:-1], xs[1:], vals[:-1], vals[1:]):
        if v0 is None or v1 is None:
            continue
        if v0 == 0.0:
            out.append(float(x0))
        elif v0 * v1 < 0:
            out.append(float(brentq(F, x0, x1, xtol=1e-15, rtol=1e-15)))
    return sorted(out), kappa_minus


def hard_pair(K, rc, deta, W):
    """The K-point Gauss-Legendre and left Gauss-Radau rules scaled to rc + deta [-1, 1], total weight W: the hard
    pair of main-text Theorem 6.1. They agree on every moment through degree 2K - 2."""
    from numpy.polynomial import legendre
    sg, wg = legendre.leggauss(K)
    c = np.zeros(K + 1)
    c[K - 1] = c[K] = 1
    sr = np.sort(np.real(legendre.legroots(c)))
    mom = np.array([(1 - (-1) ** (j + 1)) / (2 * (j + 1)) for j in range(K)])
    wr = np.linalg.solve(np.vander(sr, K, increasing=True).T, mom)
    return (W * wg / 2, rc + deta * sg), (W * wr, rc + deta * sr)


def part_a():
    """T9.1: the homogeneous reduction."""
    rows = []
    rng = np.random.default_rng(91)
    worst = 0.0
    for lam in (0.0038, 0.5, 1.0, 2.5):
        for K in (2, 3, 4):
            r = np.sort(rng.uniform(0.05, 0.9, K))
            q = rng.uniform(0.02, 0.2, K)
            a = 0.3
            kap = np.full(K, lam)
            scale = 0.6 / (lam * q.sum())                    # keep the budget at 0.9
            q = q * scale
            w = q * (1 - r)
            k_common = lam * np.array([float(np.sum(w * r ** j)) for j in range(LAG)])
            d_kernel = float(np.max(np.abs(ktilde(kap, q, r) - k_common)))
            # common-impact impulse response from the AR(infinity) form x_t = a x_{t-1} + lam sum_j k_j x_{t-1-j}
            h = np.zeros(LAG)
            h[0] = 1.0
            kk = k_common
            for t in range(1, LAG):
                h[t] = a * h[t - 1] + float(np.dot(kk[:t], h[t - 1::-1][:t]))
            d_impulse = float(np.max(np.abs(impulse(a, kap, q, r) - h)))
            d_budget = abs(budget(a, kap, q) - (a + lam * q.sum()))
            omega = np.linspace(0.01, np.pi, 500)
            z = np.exp(-1j * omega)
            common = 1.0 / np.abs(1 - a * z - lam * sum(w[i] * z / (1 - r[i] * z) for i in range(K))) ** 2
            d_spec = float(np.max(np.abs(spectrum_from_measure(a, kap * w, r, omega) / common - 1)))
            row = dict(lam=lam, K=K, kernel=d_kernel, impulse=d_impulse, budget=d_budget, spectrum_relative=d_spec)
            worst = max(worst, d_kernel, d_impulse, d_budget, d_spec)
            rows.append(row)
    # Theorem 5.1: dealer equilibrium with execution shares e_i = 1 against the routine of the main text
    prim = (0.4, 0.16 / 0.85, 1.0, 0.25)
    (wG, rG), (wR, rR) = gauss_pair(2, 0.6, 0.05, 0.2, 0.8, 0.4)
    dealer = []
    for name, (w, r) in (('Gauss', (wG, rG)), ('Gauss-Radau', (wR, rR))):
        mine, kappa_minus = dealer_roots(np.ones(len(r)), np.asarray(w), np.asarray(r), prim)
        theirs = sorted(d for d, _ in roots(1.0, w, r, prim))
        same_count = len(mine) == len(theirs)
        gap = max(abs(x - y) for x, y in zip(mine, theirs)) if same_count and mine else float('nan')
        dealer.append(dict(population=name, roots_here=mine, roots_main_text_routine=theirs, same_count=same_count,
                           largest_root_difference=gap, kappa_at_principal_root=float(kappa_minus(max(mine)))))
        worst = max(worst, gap if same_count else 1.0)
    # Theorem 6.1: the hard pair under a common impact lam
    hard = []
    for K in (2, 3):
        (w1, r1), (w2, r2) = hard_pair(K, 0.6, 0.05, 0.2)
        for lam in (0.0038, 1.0, 2.5):
            kap = np.full(K, lam)
            # centred moments, int (r - rc)^m d Mtilde, computed with the class-specific code path
            het = [float(np.sum(kap * w1 * (r1 - 0.6) ** m) - np.sum(kap * w2 * (r2 - 0.6) ** m))
                   for m in range(2 * K)]
            base = [float(np.sum(w1 * (r1 - 0.6) ** m) - np.sum(w2 * (r2 - 0.6) ** m)) for m in range(2 * K)]
            matched = max(abs(x) for x in het[:2 * K - 1])
            ratio_gap = abs(het[2 * K - 1] - lam * base[2 * K - 1])
            hard.append(dict(K=K, lam=lam, largest_matched_moment_difference=matched,
                             first_unmatched_difference=het[2 * K - 1], minus_lam_times_common=ratio_gap))
            worst = max(worst, matched, ratio_gap)
    ok = worst <= TOL and all(d['same_count'] for d in dealer)
    print('A', 'largest difference', worst, 'rows', max(max(v for k, v in r.items() if k not in ('lam', 'K'))
                                                         for r in rows),
          'dealer', [(d['population'], d['roots_here'], d['largest_root_difference']) for d in dealer],
          'hard pair', [(h['K'], h['lam'], h['largest_matched_moment_difference'], h['first_unmatched_difference'])
                        for h in hard], flush=True)
    return dict(rows=rows, dealer=dealer, hard_pair=hard, largest_difference=worst, tolerance=TOL, passed=bool(ok))


def part_b():
    """Scale indeterminacy."""
    rng = np.random.default_rng(92)
    a, r = 0.3, np.array([0.3, 0.6, 0.9])
    q = np.array([0.3, 0.15, 0.05])
    kap = np.array([0.5, 1.2, 1.0])
    worst_imp = worst_spec = worst_kl = 0.0
    omega = np.linspace(0.01, np.pi, 500)
    for _ in range(50):
        c = np.exp(rng.uniform(-3, 3, 3))
        kap2, q2 = kap / c, q * c
        worst_imp = max(worst_imp, float(np.max(np.abs(impulse(a, kap, q, r) - impulse(a, kap2, q2, r)))))
        s1 = spectrum_from_measure(a, kap * q * (1 - r), r, omega)
        s2 = spectrum_from_measure(a, kap2 * q2 * (1 - r), r, omega)
        worst_spec = max(worst_spec, float(np.max(np.abs(s2 / s1 - 1))))
        worst_kl = max(worst_kl, abs(kl_rate((a, kap * q * (1 - r), r), (a, kap2 * q2 * (1 - r), r))))
    ok = max(worst_imp, worst_spec, worst_kl) <= TOL
    print('B', worst_imp, worst_spec, worst_kl, flush=True)
    return dict(draws=50, scale_range=[float(np.exp(-3)), float(np.exp(3))], impulse=worst_imp,
                spectrum_relative=worst_spec, kl_rate=worst_kl, tolerance=TOL, passed=bool(ok))


DESIGNS = {
    'C1': dict(label='printed Taiwan point estimates', a=0.97, r=[0.35, 0.41, 0.33], w=[0.24, 0.066, -0.022],
               kappa=[0.0035, 0.012, -0.00037]),
    'C2': dict(label='stress design, same signs of the impacts', a=0.3, r=[0.35, 0.41, 0.33], w=[0.3, 0.1, 0.2],
               kappa=[0.5, 1.2, -0.4]),
}
CLASSES = ('Foreign', 'Trust', 'Dealer')


def simulate(A, B, P, reps, T, rng):
    """Paths of x started from the stationary law N(0, P); returns the lagged products' means per path."""
    k = len(B)
    L = np.linalg.cholesky(P + 1e-18 * np.eye(k))
    out = np.empty((reps, LAGS))
    for j in range(reps):
        s = L @ rng.standard_normal(k)
        eps = rng.standard_normal(T)
        x = np.empty(T)
        for t in range(T):
            s = A @ s + B * eps[t]
            x[t] = s[0]
        out[j] = [float(np.mean(x[:T - l] * x[l:])) for l in range(LAGS)]
    return out


def part_c():
    """T9.2: the sign-heterogeneity calibration."""
    reps, T_, seed = (20, 2000, 7) if DRY else (REPS, T, SEED)
    rng = np.random.default_rng(seed)
    res = {}
    for name, d in DESIGNS.items():
        a, r, w, kap = d['a'], np.array(d['r']), np.array(d['w']), np.array(d['kappa'])
        q = w / (1 - r)
        om = kap * w
        A, B = state_matrices(a, kap, q, r)
        rho = float(max(abs(np.linalg.eigvals(A))))
        # roots of 1 - z (a + sum_m ktilde_m z^m): clear the denominators prod (1 - r_i z)
        den = np.poly1d([1.0])
        for ri in r:
            den = den * np.poly1d([-ri, 1.0])
        num = den * np.poly1d([-a, 1.0])
        for i in range(len(r)):
            rest = np.poly1d([1.0])
            for j, rj in enumerate(r):
                if j != i:
                    rest = rest * np.poly1d([-rj, 1.0])
            num = num - np.poly1d([1.0, 0.0]) * rest * float(om[i])
        zroots = np.roots(num.coeffs)
        min_root = float(np.min(np.abs(zroots)))
        S = budget(a, kap, q)
        contrib = (kap * q).tolist()
        P = solve_discrete_lyapunov(A, np.outer(B, B))
        theory = autocov_from_measure(a, om, r, LAGS)
        lyap = np.array([float((np.linalg.matrix_power(A, l) @ P)[0, 0]) for l in range(LAGS)])
        sims = simulate(A, B, P, reps, T_, rng)
        mean, se = sims.mean(axis=0), sims.std(axis=0, ddof=1) / np.sqrt(reps)
        zs = (mean - theory) / se
        exists = rho < 1 and min_root > 1
        ok = exists and S < 1 and float(np.max(np.abs(zs))) < 4
        res[name] = dict(label=d['label'], a=a, r=d['r'], w=d['w'], kappa=d['kappa'], q=q.tolist(),
                         impact_weighted_weights=om.tolist(), contributions=contrib, budget=S,
                         budget_after_dealer_halt=float(S - contrib[2]), spectral_radius=rho,
                         smallest_root_modulus=min_root, stationary_law_exists=bool(exists),
                         autocov_from_kernel=theory.tolist(), autocov_lyapunov_max_relative_difference=float(
                             np.max(np.abs(lyap / theory - 1))),
                         autocov_simulated=mean.tolist(), monte_carlo_se=se.tolist(), z=zs.tolist(),
                         max_abs_z=float(np.max(np.abs(zs))), share_abs_z_below_2=float(np.mean(np.abs(zs) < 2)),
                         share_abs_z_below_1=float(np.mean(np.abs(zs) < 1)), passed=bool(ok))
        print('C', name, 'rho', rho, 'min root', min_root, 'S', S, 'max |z|', res[name]['max_abs_z'],
              'share < 2', res[name]['share_abs_z_below_2'], flush=True)
    return dict(reps=reps, T=T_, seed=seed, lags=LAGS, rule='max |z| < 4 in both designs', dry_run=DRY,
                designs=res, passed=bool(all(v['passed'] for v in res.values())))


def part_d():
    """Tags do not separate the impacts of two classes with the same memory."""
    a, rr = 0.3, 0.6
    r = np.array([rr, rr])
    q = np.array([0.3, 0.2])
    kap = np.array([1.0, 0.8])
    d = 0.1
    kap2 = kap + np.array([d / q[0], -d / q[1]])
    out = {}
    for name, k in (('first', kap), ('second', kap2)):
        A, B = state_matrices(a, k, q, r)
        P = solve_discrete_lyapunov(A, np.outer(B, B))
        P1 = A @ P                                             # lag-one cross-covariances
        out[name] = dict(kappa=k.tolist(), budget=budget(a, k, q), budget_after_halting_class_1=float(a + k[1] * q[1]),
                         P=P.tolist(), P1=P1.tolist())
    gap0 = float(np.max(np.abs(np.array(out['first']['P']) - np.array(out['second']['P']))))
    gap1 = float(np.max(np.abs(np.array(out['first']['P1']) - np.array(out['second']['P1']))))
    halt_gap = abs(out['first']['budget_after_halting_class_1'] - out['second']['budget_after_halting_class_1'])
    ok = max(gap0, gap1) <= TOL and abs(out['first']['budget'] - out['second']['budget']) <= TOL \
        and abs(halt_gap - d) <= TOL
    print('D', gap0, gap1, halt_gap, flush=True)
    for v in out.values():
        del v['P'], v['P1']
    return dict(a=a, r=rr, q=q.tolist(), d=d, economies=out, joint_covariance_difference=gap0,
                lag_one_covariance_difference=gap1, halt_budget_gap=halt_gap, tolerance=TOL, passed=bool(ok))


def main():
    res = dict(T9_1=part_a(), part_b=part_b(), T9_2=part_c(), part_d=part_d(),
               python=sys.version.split()[0], numpy=np.__version__, scipy=__import__('scipy').__version__)
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print('T9.1', 'PASS' if res['T9_1']['passed'] else 'FAIL', 'largest difference', res['T9_1']['largest_difference'])
    print('part B', 'PASS' if res['part_b']['passed'] else 'FAIL')
    print('T9.2', 'PASS' if res['T9_2']['passed'] else 'FAIL', '(dry run)' if DRY else '',
          {k: v['max_abs_z'] for k, v in res['T9_2']['designs'].items()})
    print('part D', 'PASS' if res['part_d']['passed'] else 'FAIL')


if __name__ == '__main__':
    main()
