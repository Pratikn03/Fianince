"""The finite-sample check of the near-instability proposition, with divergence and rate in one direction
(blind panel round 12, R3-002; written and run 6 December 2026; no data).

finite_sample_check.py divides the exact divergence KL(A || B) of n stationary observations by n times a rate computed
from u = f_B / f_A, which is the rate of KL(B || A). The two directions differ, so its ratios (97.8% to 99.8%) mix
them. This script recomputes the ratio in each direction separately, with the functions of finite_sample_check.py
copied without change, for the same grid: K = 2, spacings 0.2 and 0.1, margins 1e-1, 1e-2, 1e-3, n = 250, 1000, 4000,
and the Figure S2 parameters (centre 0.5, total weight 0.3, impact 0.5). It also reports the mixed ratio, which must
reproduce the saved rows of the first script.
"""
import json
from pathlib import Path

import numpy as np
from scipy.linalg import cho_factor, cho_solve, solve_discrete_lyapunov, toeplitz

from fragility_scan import rules

HERE = Path(__file__).resolve().parent
OUT = HERE / 'finite_sample_check_1206_results.json'


def D(z, a, kappa, r, w):
    return z - a - kappa * np.sum(w[None, :] * z[:, None] / (z[:, None] - r[None, :]), axis=1)


def pops(K, dEta, eps, rc=0.5, W=0.3, kappa=0.5):
    (xg, wg), (xr, wr) = rules(K)
    out = []
    for x, w in ((xg, wg), (xr, wr)):
        r, ww = rc + dEta * x, W * w
        a = 1 - eps - kappa * np.sum(ww / (1 - r))
        out.append((a, kappa, r, ww))
    return out


def autocov(a, kappa, r, w, n):
    eta = 1 - r
    q = w / eta
    K = len(r)
    A0 = np.zeros((K + 1, K + 1))
    A0[0, 0] = a
    A0[0, 1:] = kappa * q
    A = A0.copy()
    A[1:, :] = eta[:, None] * A0[0, :][None, :]
    A[1:, 1:] += np.diag(r)
    b = np.zeros(K + 1)
    b[0] = 1.0
    b[1:] = eta
    P = solve_discrete_lyapunov(A, np.outer(b, b))
    g = np.empty(n)
    v = P[:, 0].copy()
    for h in range(n):
        g[h] = v[0]
        v = A @ v
    return g


def kl_exact(gA, gB):
    """KL(N(0, S_A) || N(0, S_B))."""
    SA, SB = toeplitz(gA), toeplitz(gB)
    M = cho_solve(cho_factor(SB), SA)
    _, ldA = np.linalg.slogdet(SA)
    _, ldB = np.linalg.slogdet(SB)
    return 0.5 * (np.trace(M) - len(gA) - (ldA - ldB))


def rate(pA, pB, m=400001):
    """Per-observation rate of KL(A || B): (1/4 pi) int (f_A/f_B - 1 - log(f_A/f_B)), with f proportional to 1/|D|^2."""
    om = np.concatenate([-np.logspace(-9, np.log10(np.pi), m // 2)[::-1], np.logspace(-9, np.log10(np.pi), m // 2)])
    z = np.exp(1j * om)
    u = np.abs(D(z, *pB)) ** 2 / np.abs(D(z, *pA)) ** 2          # f_A / f_B
    return float(np.trapezoid(u - 1 - np.log(u), om) / (4 * np.pi))


def main():
    saved = json.loads((HERE / 'finite_sample_check_results.json').read_text())['rows']
    rows = []
    for K, d in ((2, 0.2), (2, 0.1)):
        for eps in (1e-1, 1e-2, 1e-3):
            pA, pB = pops(K, d, eps)
            rAB, rBA = rate(pA, pB), rate(pB, pA)
            for n in (250, 1000, 4000):
                gA, gB = autocov(*pA, n), autocov(*pB, n)
                kAB, kBA = kl_exact(gA, gB), kl_exact(gB, gA)
                rows.append({'K': K, 'spacing': d, 'eps': eps, 'n': n, 'kl_AB': kAB, 'kl_BA': kBA,
                             'rate_AB': rAB, 'rate_BA': rBA, 'ratio_AB': kAB / (n * rAB), 'ratio_BA': kBA / (n * rBA),
                             'mixed_ratio_of_first_script': kAB / (n * rBA)})
                print(rows[-1], flush=True)
    same = [x for r in rows for x in (r['ratio_AB'], r['ratio_BA'])]
    mixed = [r['mixed_ratio_of_first_script'] for r in rows]
    out = {'note': 'exact Gaussian KL of n stationary observations over n times the Whittle rate, same direction',
           'rows': rows, 'same_direction_range': [min(same), max(same)], 'mixed_range': [min(mixed), max(mixed)],
           'mixed_reproduces_first_script': bool(np.allclose(mixed, [r['ratio'] for r in saved], rtol=1e-6)),
           'all_same_direction_ratios_at_most_one': bool(max(same) <= 1.0)}
    OUT.write_text(json.dumps(out, indent=1))
    print({k: v for k, v in out.items() if k != 'rows'})


if __name__ == '__main__':
    main()
