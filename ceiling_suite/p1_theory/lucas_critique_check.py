"""Endogenous trading rules (the Lucas critique): numerical checks for Technical Appendix Section app:lucas
(Fix 8 of the master plan of 4 December 2026).

Model. The baseline of the main text, equation (eq:baseline): x_t = a x_{t-1} + kappa sum_i q_i y_{i,t-1} + eps_t,
y_{i,t} = r_i y_{i,t-1} + (1 - r_i) x_t. Class i is a unit mass of the desks of Supplement Section S20 with its own
belief and risk parameters (beta_i, b_i). A desk picks its scale q >= 0 to maximize the perceived surplus

    (beta_i V_i - tau T_i) q - (1/2) (b_i V_i + nu D_i) q^2,
    V_i = Var(y_i),  D_i = Var(y_{i,t} - y_{i,t-1}),  T_i = sqrt(2 D_i / pi),

so that q_i = beta_i / b_i before the policy, q_i = q_i^0 / (1 + nu D_i / (b_i V_i)) under a quadratic charge nu and
q_i = q_i^0 (1 - tau T_i / (beta_i V_i))_+ under a proportional tax tau. The moments (V_i, D_i) are those of the
stationary price law that the desks' own choices produce (a fixed point), or the pre-policy moments (the partial
equilibrium of Proposition S20.1). The retention of class i is phi_i = q_i / q_i^0.

Part A  (test T8.1) the rigid limit. Scale every class's (beta_i, b_i) by lam at fixed beta_i / b_i. As lam grows the
        retentions go to one, with |phi_i - 1| <= 4 nu / (lam b_i). The script reports, against the economy with
        fixed rules, the largest differences of the kernel (Theorem 4.1), of the price impulse response and the
        divergence rate of the price law and the budget (Theorem 6.2), and of the post-cut budget in the dealer
        equilibrium (Theorem 7.3, in the realization of Supplement Section S-sec:eqcut). Pass: every difference is
        below 1e-10 at lam = 1e13 and is exactly zero at lam = infinity, and the bound holds at every lam.
Part B  (test T8.2) two economies with two classes each, the same pre-policy weights and memories (so the same
        pre-policy price law: the divergence is computed and must be exactly zero) and different (beta_i, b_i).
        Under the same charge their budgets must differ by more than 0.1. The equilibria are solved forward from
        the parameters, not built from target retentions.
Part C  every retention vector on a grid in (0,1)^2 is produced by some (b_1, b_2) (built by the formula of the
        proposition, then verified by solving the equilibrium forward), and the knife-edge: with b_i proportional to
        D_i / V_i the charge is a uniform cut.

The parameters of Parts A to C are design choices of an example and a counterexample; nothing is estimated. Writes
lucas_critique_results.json next to this file (or to the path given as first argument). Needs numpy and scipy.
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import solve_discrete_lyapunov

from equilibrium_uniform_cut_check import gauss_pair, reduced, roots

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'lucas_critique_results.json'

A0, KAPPA, SIGMA = 0.3, 1.0, 1.0
R = np.array([0.3, 0.9])
Q0 = np.array([0.5, 0.1])                      # pre-policy activity weights: budget 0.3 + 0.6 = 0.9
NU = 1.0
LAMBDAS = [1.0, 1e2, 1e4, 1e6, 1e8, 1e10, 1e12, 1e13, 1e14, float('inf')]
LAG = 200


def state_matrices(a, kappa, q, r):
    k = len(r)
    A = np.zeros((k + 1, k + 1))
    A[0, 0] = a
    A[0, 1:] = kappa * q
    for i in range(k):
        A[1 + i, 0] = (1 - r[i]) * a
        A[1 + i, 1:] = (1 - r[i]) * kappa * q
        A[1 + i, 1 + i] += r[i]
    B = np.concatenate([[1.0], 1 - r])
    return A, B


def moments(a, kappa, q, r, sigma=SIGMA):
    """V_i = Var(y_i) and D_i = Var(y_{i,t} - y_{i,t-1}) in the stationary law, and the spectral radius."""
    A, B = state_matrices(a, kappa, q, r)
    rho = float(max(abs(np.linalg.eigvals(A))))
    if rho >= 1:
        raise ValueError('not stationary')
    P = solve_discrete_lyapunov(A, sigma ** 2 * np.outer(B, B))
    k = len(r)
    V = np.array([P[1 + i, 1 + i] for i in range(k)])
    G = A - np.eye(k + 1)
    D = np.array([G[1 + i] @ P @ G[1 + i] + sigma ** 2 * B[1 + i] ** 2 for i in range(k)])
    return V, D, rho


def retention_charge(nu, b, V, D):
    with np.errstate(divide='ignore'):
        return 1.0 / (1.0 + nu * D / (b * V))


def equilibrium(a, kappa, q0, r, b, nu, tol=1e-15, itmax=100000):
    """Fixed point q_i = q_i^0 / (1 + nu D_i(q) / (b_i V_i(q))), by damped iteration from q^0."""
    q = q0.copy()
    for it in range(itmax):
        V, D, _ = moments(a, kappa, q, r)
        new = q0 * retention_charge(nu, b, V, D)
        step = float(np.max(np.abs(new - q)))
        q = 0.5 * q + 0.5 * new
        if step < tol:
            break
    V, D, rho = moments(a, kappa, q, r)
    resid = float(np.max(np.abs(q - q0 * retention_charge(nu, b, V, D))))
    return q, dict(iterations=it + 1, residual=resid, spectral_radius=rho, V=V.tolist(), D=D.tolist())


def kernel(q, r, m=LAG):
    w = q * (1 - r)
    return np.array([float(np.sum(w * r ** j)) for j in range(m)])


def impulse(a, kappa, q, r, m=LAG):
    A, B = state_matrices(a, kappa, q, r)
    s, out = B.copy(), []
    for _ in range(m):
        out.append(s[0])
        s = A @ s
    return np.array(out)


def spectrum(a, kappa, q, r, omega, sigma=SIGMA):
    z = np.exp(-1j * omega)
    w = q * (1 - r)
    Q = 1 - a * z - kappa * sum(w[i] * z / (1 - r[i] * z) for i in range(len(r)))
    return sigma ** 2 / np.abs(Q) ** 2


def kl_rate(pa, pb, n=1 << 14):
    """Divergence rate per observation between two stationary Gaussian laws (Whittle's formula)."""
    omega = (np.arange(n) + 0.5) * 2 * np.pi / n
    ratio = spectrum(*pa, omega) / spectrum(*pb, omega)
    return float(np.mean(ratio - 1 - np.log(ratio)) / 2)


def budget(a, kappa, q):
    return float(a + kappa * np.sum(q))


def part_a():
    """T8.1: the rigid limit."""
    bbar = np.array([1.0, 1.0])
    base = (A0, KAPPA, Q0, R)
    k0, i0, s0 = kernel(Q0, R), impulse(*base), budget(A0, KAPPA, Q0)
    # dealer equilibrium: the realization of exact_rate_check.realization(), 50% cut
    prim = (0.4, 0.16 / 0.85, 1.0, 0.25)
    (wG, rG), _ = gauss_pair(2, 0.6, 0.05, 0.2, 0.8, 0.4)
    D_pre = max(d for d, s in roots(1.0, wG, rG, prim) if s > 0)
    red = reduced(D_pre, 1.0, wG, rG, prim)
    q_red = np.asarray(red['wt']) / (1 - rG)                    # activity weights of the pre-policy reduced form
    sig_e = red['kappa_star'] * np.sqrt(prim[3])
    Vd, Dd, _ = moments(red['a_star'], red['kappa_star'], q_red, rG, sig_e)

    def post_cut(w):
        Dt = max(d for d, s in roots(0.5, w, rG, prim) if s > 0)
        return reduced(Dt, 0.5, w, rG, prim)['S_direct']
    s_cut0 = post_cut(wG)
    rows = []
    for lam in LAMBDAS:
        b = lam * bbar
        q, info = equilibrium(A0, KAPPA, Q0, R, b, NU)
        phi = q / Q0
        phi_d = retention_charge(NU, b, Vd, Dd)                 # dealer economy, pre-policy moments
        with np.errstate(divide='ignore'):
            bound = float(np.max(4 * NU / b))
        row = dict(lam=lam, max_abs_phi_minus_1=float(np.max(np.abs(phi - 1))), bound_4nu_over_b=bound,
                   bound_holds=bool(np.max(np.abs(phi - 1)) <= bound + 1e-18),
                   kernel=float(np.max(np.abs(kernel(q, R) - k0))),
                   impulse=float(np.max(np.abs(impulse(A0, KAPPA, q, R) - i0))),
                   budget=abs(budget(A0, KAPPA, q) - s0),
                   kl_rate=abs(kl_rate((A0, KAPPA, q, R), base)),
                   dealer_post_cut_budget=abs(post_cut(phi_d * wG) - s_cut0),
                   fixed_point_residual=info['residual'])
        row['largest'] = max(row[k] for k in ('kernel', 'impulse', 'budget', 'kl_rate', 'dealer_post_cut_budget'))
        rows.append(row)
        print('A', {k: (f'{v:.3e}' if isinstance(v, float) else v) for k, v in row.items()}, flush=True)
    at13 = next(r for r in rows if r['lam'] == 1e13)
    atinf = next(r for r in rows if r['lam'] == float('inf'))
    ok = at13['largest'] < 1e-10 and atinf['largest'] == 0.0 and all(r['bound_holds'] for r in rows)
    return dict(bbar=bbar.tolist(), rows=rows, largest_at_1e13=at13['largest'], largest_at_infinity=atinf['largest'],
                dealer_post_cut_budget_fixed_rules=s_cut0, passed=bool(ok))


def part_b():
    """T8.2: same pre-policy law, different elasticities."""
    econ = {'A': np.array([0.5, 50.0]), 'B': np.array([50.0, 0.5])}     # b_i: who is elastic differs
    out = {}
    for name, b in econ.items():
        q, info = equilibrium(A0, KAPPA, Q0, R, b, NU)
        out[name] = dict(b=b.tolist(), beta=(b * Q0).tolist(), q_pre=Q0.tolist(), q_post=q.tolist(),
                         retention=(q / Q0).tolist(), budget_pre=budget(A0, KAPPA, Q0),
                         budget_post=budget(A0, KAPPA, q), **info)
    # the pre-policy laws: parameters (a, kappa, beta_i / b_i, r_i) of each economy
    pre = {n: (A0, KAPPA, np.array(out[n]['beta']) / np.array(out[n]['b']), R) for n in econ}
    kl = kl_rate(pre['A'], pre['B'])
    kern = float(np.max(np.abs(kernel(pre['A'][2], R) - kernel(pre['B'][2], R))))
    gap = abs(out['A']['budget_post'] - out['B']['budget_post'])
    kl_post = kl_rate((A0, KAPPA, np.array(out['A']['q_post']), R), (A0, KAPPA, np.array(out['B']['q_post']), R))
    ok = kl == 0.0 and kern == 0.0 and gap > 0.1
    print('B', {n: (round(out[n]['budget_post'], 6), [round(x, 4) for x in out[n]['retention']]) for n in out},
          'pre-policy KL rate', kl, 'kernel difference', kern, 'budget gap', round(gap, 6), flush=True)
    return dict(economies=out, pre_policy_kl_rate=kl, pre_policy_kernel_difference=kern, budget_gap=gap,
                post_policy_kl_rate=kl_post, nu=NU, passed=bool(ok))


def part_c():
    """Every retention vector is produced by some curvatures; the knife-edge."""
    grid = [0.05, 0.25, 0.5, 0.75, 0.95]
    worst, budgets = 0.0, []
    for p1 in grid:
        for p2 in grid:
            phi = np.array([p1, p2])
            V, D, _ = moments(A0, KAPPA, phi * Q0, R)            # moments of the target post-policy law
            b = NU * D * phi / ((1 - phi) * V)                   # the proposition's construction
            q, info = equilibrium(A0, KAPPA, Q0, R, b, NU)       # solved forward from (b_1, b_2)
            worst = max(worst, float(np.max(np.abs(q / Q0 - phi))))
            budgets.append(budget(A0, KAPPA, q))
    # knife-edge: common elasticity e = D_i / (b_i V_i) = 1, so theta = 1 / (1 + nu)
    theta = 1 / (1 + NU)
    V, D, _ = moments(A0, KAPPA, theta * Q0, R)
    b = D / V
    q, info = equilibrium(A0, KAPPA, Q0, R, b, NU)
    knife = dict(b=b.tolist(), retention=(q / Q0).tolist(), theta=theta,
                 retention_spread=float(abs(q[0] / Q0[0] - q[1] / Q0[1])),
                 budget_post=budget(A0, KAPPA, q), uniform_cut_formula=A0 + theta * (budget(A0, KAPPA, Q0) - A0),
                 kernel_vs_theta_times_kernel=float(np.max(np.abs(kernel(q, R) - theta * kernel(Q0, R)))))
    # equal b_i is not the knife-edge: the retentions differ
    q_eq, _ = equilibrium(A0, KAPPA, Q0, R, np.array([1.0, 1.0]), NU)
    equal_b = dict(b=[1.0, 1.0], retention=(q_eq / Q0).tolist())
    ok = worst < 1e-12 and knife['retention_spread'] < 1e-12 and \
        abs(knife['budget_post'] - knife['uniform_cut_formula']) < 1e-12
    print('C', 'largest retention error on the grid', worst, 'budgets from', min(budgets), 'to', max(budgets),
          'knife-edge', knife, 'equal b', equal_b, flush=True)
    return dict(grid=grid, largest_retention_error=worst, budget_min=min(budgets), budget_max=max(budgets),
                budget_bounds=[A0, budget(A0, KAPPA, Q0)], knife_edge=knife, equal_b=equal_b, passed=bool(ok))


def main():
    res = dict(parameters=dict(a=A0, kappa=KAPPA, sigma=SIGMA, r=R.tolist(), q0=Q0.tolist(), nu=NU),
               T8_1=part_a(), T8_2=part_b(), part_c=part_c(),
               python=sys.version.split()[0], numpy=np.__version__, scipy=__import__('scipy').__version__)
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print('T8.1', 'PASS' if res['T8_1']['passed'] else 'FAIL', 'largest difference at lam = 1e13:',
          res['T8_1']['largest_at_1e13'], '; at infinity:', res['T8_1']['largest_at_infinity'])
    print('T8.2', 'PASS' if res['T8_2']['passed'] else 'FAIL', 'pre-policy KL rate:', res['T8_2']['pre_policy_kl_rate'],
          '; budget gap:', res['T8_2']['budget_gap'])
    print('part C', 'PASS' if res['part_c']['passed'] else 'FAIL')


if __name__ == '__main__':
    main()
