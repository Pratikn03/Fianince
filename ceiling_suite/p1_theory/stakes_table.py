"""What a halt chosen from prices costs when feedback is large (Paper 1, 'what is at stake'; no data).

The two-class construction of Supplement Section S-app:revisiondecision (a = 0.3, r_c = 0.5, W = 0.2, Delta = 0.05):
M0 has nodes r_c +- Delta/sqrt(3) with weights (W/2, W/2), M1 has nodes (r_c - Delta, r_c + Delta/3) with weights
(W/4, 3W/4) rescaled by 1 + O(Delta^3) so that the two budgets agree; their moments agree through order two, so
their price records differ at order Delta^3. The impact kappa
is scaled so that the budget S = a + kappa sum_i w_i/(1 - r_i) takes the values in BUDGETS; at S = 0.5 this is the
paper's example.

For each budget: the budgets after halting the largest class (by activity w_i/(1 - r_i)) in each economy; the ceiling
halfway between them, which the halt meets in one economy and misses in the other; the stationary variance of the
pricing error (news variance 1) after the halt, at the ceiling, and after the uniform cut that meets the ceiling in
both; the share of feedback activity each policy removes; and the passive record length that any test needs to tell
the two economies apart with both errors at most 1/4 (Whittle divergence rate; KL >= 1/2 by Pinsker).
"""
import json
from pathlib import Path

import numpy as np

A, RC, W, DELTA = 0.3, 0.5, 0.2, 0.05
BUDGETS = (0.5, 0.8, 0.9, 0.95, 0.99)
M_GRID = 1 << 16
HORIZON = 20000

M0 = (np.array([RC - DELTA / np.sqrt(3), RC + DELTA / np.sqrt(3)]), np.array([W / 2, W / 2]))
_M1 = (np.array([RC - DELTA, RC + DELTA / 3]), np.array([W / 4, 3 * W / 4]))
# rescale M1's weights by 1 + O(Delta^3) so that both economies have the same budget at every kappa (as in Supplement
# Proposition S-prop:nearcrit); otherwise the budget gap, not the composition, drives the divergence near S = 1
_SCALE = float(np.sum(M0[1] / (1 - M0[0])) / np.sum(_M1[1] / (1 - _M1[0])))
M1 = (_M1[0], _M1[1] * _SCALE)


def budget(a, kap, r, w):
    return a + kap * float(np.sum(w / (1 - r)))


def impulse(a, kap, r, w, T=HORIZON):
    """Response of x to a unit news shock: x_t = a x_{t-1} + kap sum_i y_{i,t-1} + e_t, y_i = r_i y_i + w_i x."""
    h = np.zeros(T); y = np.zeros(len(r))
    x_prev = 0.0
    for t in range(T):
        x = a * x_prev + kap * y.sum() + (1.0 if t == 0 else 0.0)
        y = r * y + w * x
        h[t] = x; x_prev = x
    return h


def variance(a, kap, r, w):
    h = impulse(a, kap, r, w)
    assert abs(h[-1]) < 1e-10, "impulse response not converged"
    return float(np.sum(h ** 2))


def A_of(a, kap, r, w, z):
    """Inverse transfer function of model (1): x_t = a x_{t-1} + kap sum_i y_{i,t-1} + e_t with
    y_{i,t} = r_i y_{i,t-1} + w_i x_t, so the feedback term is kap z sum_i w_i/(1 - r_i z) (one lag, the recursion
    of impulse() above). Corrected 5 December 2026: an earlier version had z*z here (a two-lag loop), which made the
    record lengths of the last column inconsistent with the variances of the same table."""
    return 1 - a * z - kap * sum(wi * z / (1 - ri * z) for ri, wi in zip(r, w))


def kl_rate(a, kap, M, Mp):
    om = 2 * np.pi * (np.arange(M_GRID) + 0.5) / M_GRID
    z = np.exp(-1j * om)
    R = np.abs(A_of(a, kap, *Mp, z)) ** 2 / np.abs(A_of(a, kap, *M, z)) ** 2
    return float(0.5 * np.mean(R - 1 - np.log(R)))


def halt_largest(r, w):
    k = int(np.argmax(w / (1 - r)))
    keep = np.arange(len(r)) != k
    return r[keep], w[keep], float((w / (1 - r))[k] / np.sum(w / (1 - r)))


def row(S):
    base = sum(W / 2 / (1 - r) for r in M0[0])          # sum w/(1-r) in M0
    kap = (S - A) / base
    S0, S1 = budget(A, kap, *M0), budget(A, kap, *M1)
    r0, w0, share0 = halt_largest(*M0)
    r1, w1, share1 = halt_largest(*M1)
    P0, P1 = budget(A, kap, r0, w0), budget(A, kap, r1, w1)
    ceil = 0.5 * (P0 + P1)
    hi, lo = (0, 1) if P0 > P1 else (1, 0)
    theta = (ceil - A) / (S0 - A)
    Vpost = [variance(A, kap, r0, w0), variance(A, kap, r1, w1)]
    V_unif = [variance(A, kap * theta, *M0), variance(A, kap * theta, *M1)]
    U0, U1 = budget(A, kap * theta, *M0), budget(A, kap * theta, *M1)
    rate = kl_rate(A, kap, M0, M1)
    return {"S_target": S, "kappa": kap, "S": [S0, S1], "feedback_share_of_budget": (S0 - A) / S0,
            "post_halt_budget": [P0, P1], "ceiling": ceil,
            "halt_misses_in_economy": hi, "halt_meets_in_economy": lo,
            "variance_pre": [variance(A, kap, *M0), variance(A, kap, *M1)],
            "variance_post_halt": Vpost, "variance_ratio_miss_to_meet": Vpost[hi] / Vpost[lo],
            "uniform_theta": theta, "uniform_budget": [U0, U1], "variance_uniform": V_unif,
            "activity_removed_halt": [share0, share1], "activity_removed_uniform": 1 - theta,
            "whittle_rate": rate, "passive_record_length_errors_quarter": 0.5 / rate if rate > 0 else float("inf")}


def main():
    out = {"construction": {"a": A, "r_c": RC, "W": W, "Delta": DELTA, "M0": [m.tolist() for m in M0],
                            "M1": [m.tolist() for m in M1], "M1_weight_scale": _SCALE},
           "rows": [row(S) for S in BUDGETS]}
    Path(__file__).with_name("stakes_table_results.json").write_text(json.dumps(out, indent=1))
    for r in out["rows"]:
        print(f"S={r['S'][0]:.4f} share={r['feedback_share_of_budget']:.2f} post={r['post_halt_budget'][0]:.4f}/{r['post_halt_budget'][1]:.4f} "
              f"ceil={r['ceiling']:.4f} V_post={r['variance_post_halt'][0]:.3f}/{r['variance_post_halt'][1]:.3f} ratio={r['variance_ratio_miss_to_meet']:.3f} "
              f"theta={r['uniform_theta']:.3f} V_unif={r['variance_uniform'][0]:.3f} removed halt={r['activity_removed_halt']} unif={r['activity_removed_uniform']:.3f} "
              f"T={r['passive_record_length_errors_quarter']:.3g} Vpre={r['variance_pre'][0]:.2f}")


if __name__ == "__main__":
    main()
