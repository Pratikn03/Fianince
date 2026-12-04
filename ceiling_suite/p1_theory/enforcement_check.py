"""Audits with fines, and repeated surveillance: numerical checks (master plan of 4 December 2026, Fix 13, test T13.1).

No market data. Every check and its pass rule were fixed in this docstring before any value was computed.

Part A. Audits and fines in the disclosure game of Supplement Proposition `n:relabel`.
  A share chi of activity is harmful (net value nH < 0, private gain bH per retained unit), the rest benign (net
  value nB > 0). With class tags the supervisor sets retentions thetaH <= thetaB; harmful traders route a share z of
  their activity through the benign label at cost cR z^2 / 2 and pay an expected fine pi = p_a F per routed unit.
  Fines are transfers. Best response: z* = min(1, max(0, (bH (thetaB - thetaH) - pi) / cR)).
  Welfare: chi nH (thetaH + z (thetaB - thetaH)) + (1 - chi) nB thetaB - chi cR z^2 / 2.
  Closed form of the tag value V_C(cR, pi) (Technical Appendix, Proposition `prop:auditfine`), with alpha = -nH,
  sB = (1 - chi) nB, nbar = chi nH + sB, g = cR / (bH (2 alpha + bH)), d0 = pi / bH, V_A = sB - max(0, nbar):
    pi >= bH:            V_C = V_A  (policy (0, 1), no routing);
    pi < bH, nbar >= 0:  e = min(1 - d0, alpha g max(0, 1 - pi / cR)),
                         V_C = chi (alpha d0 + alpha (1 - pi / cR) e - e^2 / (2 g));
    pi < bH, nbar < 0:   e = min(1 - d0, (g / chi) max(0, sB - chi alpha pi / cR)),
                         V_C = sB d0 + (sB - chi alpha pi / cR) e - chi e^2 / (2 g).
  Checks on 400 random economies (seed 20261204), each with pi / bH drawn from [0, 1.5]:
    A1 the maximum of welfare over a 401 x 401 grid of policies, refined three times on a window of two grid steps
       around the best point (201 x 201 points each time), never exceeds the closed form by more than 1e-9 at any
       evaluated point, and falls short of it by at most 1e-6 V_A;
    A2 the closed-form policy attains the closed form to 1e-10;
    A3 threshold: V_C = V_A (to 1e-12) if pi >= bH, and V_A - V_C > 0 if pi < bH;
    A4 bounds: max(V_C(cR, 0), V_A min(1, pi / bH)) <= V_C(cR, pi) <= min(V_A, V_C(cR, 0) + V_A pi / bH);
    A5 V_C(cR, 0) equals the closed form of Supplement Proposition `n:relabel` (typed here from that proposition);
    A6 limits (T13.1): as pi -> 0 at fixed cR, V_C(cR, pi) -> V_C(cR, 0); as (pi, cR) -> 0 together, V_C -> 0;
       as cR -> 0 at fixed pi, V_C -> V_A min(1, pi / bH).
  Part A passes if A1-A6 hold for every economy.

Part B. Repeated surveillance. Stage game of Supplement Proposition `prop:endogenous_supervisor` with the one-sided
  Gaussian test: detection probability P_d(delta) = Phi(sqrt(2 c N delta^n) - z_alpha); the group's stage loss is
  L P_d(delta) + c_d (delta0 - delta)^2. The supervisor monitors in normal periods; after a normal period without a
  rejection it applies for T periods a restriction that costs the group B per period (no test), then returns to
  normal. Discount factor dS. The group's values solve
    V_p = -B a_T + dS^T V_n,   a_T = (1 - dS^T) / (1 - dS),
    V_n = max_delta { -L P_d(delta) - c_d (delta0 - delta)^2 + dS (P_d(delta) V_n + (1 - P_d(delta)) V_p) }.
  Design, fixed here: n = 4, c = 1, delta0 = 0.2, c_d = 1, alpha = 0.05, L = 1 (high stakes: L (1 - alpha) = 0.95
  against c_d delta0^2 = 0.04), V_det = 1, monitoring cost 0.1, supervisor's cost of the restriction 0.5 per period.
  The values are stated design choices and not estimates.
  Checks:
    B1 threshold (Proposition `prop:repeated`(ii)): on the grid B / L in {1.5, 2, 4}, T in {1, 5, 20, infinity},
       dS in {0.05, 0.10, ..., 0.95}, N in {1e4, 1e6}, the solved effective stake L - dS (V_n - V_p) is nonpositive
       exactly when dS a_T (B - L) >= L (at a tie, where the two sides differ by less than 1e-9, the stake must be
       below 1e-9 in absolute value), and whenever the stake is nonpositive the solved distance is delta0.
       (A first draft of this check, in a dry run, asked for "distance equal to delta0 exactly when the inequality
       holds". That is true but cannot be seen on a grid: at N = 1e6 the density of the test statistic at delta0 is
       below 1e-600, so a small positive stake moves the optimum away from delta0 by less than any grid step. The
       check was restated on the stake before the official run.)
    B2 effective stakes (part (i)): the solved distance minimizes the static loss with L replaced by
       L - dS (V_n - V_p), to the grid's resolution; and the solved values satisfy the closed form of the gap,
       (V_n - V_p) (1 + dS (1 - P) a_T) = a_T (B - l), with P the rejection probability and l the stage loss at
       the solved distance, to 1e-9;
       reported without a rule: at how many grid points where the inequality fails the solved distance is within
       one grid step of delta0, and at how many it is below delta0 / 2;
    B3 myopic limit (T13.1): for B = 2 L, T = infinity and dS in {0.1, 0.01, 0.001, 0.0001} the solved distance
       converges to the static best response and the supervisor's stage payoff to its static value, which is
       negative at N in {1e6, 1e8};
    B4 no collapse (part (iii)): at dS = 0.9, B = 2 L, T in {5, infinity} the group separates and the supervisor's
       value of the rule is positive at N in {1e4, 1e6, 1e8}, while its static committed payoff is negative at
       N in {1e6, 1e8};
    B5 the smallest discount factor that sustains separation, for the table of the section: L / B for a permanent
       restriction, and the root of dS (1 - dS^T) (B - L) = L (1 - dS) for T periods.
  Part B passes if B1-B4 hold.

`--dry PATH` writes to PATH (debugging). Without a flag the script writes enforcement_results.json next to this file,
once: it refuses to overwrite it. `--reproduce PATH` repeats the run and writes elsewhere.
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm

OUT = Path(__file__).with_name('enforcement_results.json')
SEED = 20261204


# ---------------------------------------------------------------------------------------------------------------
# Part A
# ---------------------------------------------------------------------------------------------------------------

def routing(d, bH, cR, pi):
    return np.minimum(1.0, np.maximum(0.0, (bH * d - pi) / cR))


def welfare(thH, thB, chi, nH, nB, bH, cR, pi):
    d = thB - thH
    z = routing(d, bH, cR, pi)
    return chi * nH * (thH + z * d) + (1 - chi) * nB * thB - chi * cR * z ** 2 / 2


def audit_value(chi, nH, nB):
    sB = (1 - chi) * nB
    return sB - max(0.0, chi * nH + sB)


def tag_value(chi, nH, nB, bH, cR, pi):
    """Closed form of V_C(cR, pi) and the policy (thetaH, thetaB) that attains it."""
    alpha, sB = -nH, (1 - chi) * nB
    nbar = chi * nH + sB
    g = cR / (bH * (2 * alpha + bH))
    d0 = pi / bH
    if d0 >= 1:
        return sB - max(0.0, nbar), (0.0, 1.0)
    if nbar >= 0:
        e = min(1 - d0, alpha * g * max(0.0, 1 - pi / cR))
        return chi * (alpha * d0 + alpha * (1 - pi / cR) * e - e * e / (2 * g)), (1 - d0 - e, 1.0)
    e = min(1 - d0, (g / chi) * max(0.0, sB - chi * alpha * pi / cR))
    return sB * d0 + (sB - chi * alpha * pi / cR) * e - chi * e * e / (2 * g), (0.0, d0 + e)


def tag_value_no_audit(chi, nH, nB, bH, cR):
    """Supplement Proposition n:relabel(ii), typed from the proposition."""
    alpha, sB = -nH, (1 - chi) * nB
    nbar = chi * nH + sB
    g = cR / (bH * (2 * alpha + bH))
    if nbar >= 0:
        return chi * alpha ** 2 * g / 2 if alpha * g <= 1 else chi * alpha - chi / (2 * g)
    return sB ** 2 * g / (2 * chi) if sB * g <= chi else sB - chi / (2 * g)


def grid_value(chi, nH, nB, bH, cR, pi, m=401, zooms=3, mz=201):
    """Largest welfare gain over a grid of policies, refined around the best point. Every evaluated point counts."""
    loH, hiH, loB, hiB = 0.0, 1.0, 0.0, 1.0
    best, k = -np.inf, m
    for _ in range(zooms + 1):
        aH, aB = np.linspace(loH, hiH, k), np.linspace(loB, hiB, k)
        thH, thB = np.meshgrid(aH, aB, indexing='ij')
        W = np.where(thH <= thB, welfare(thH, thB, chi, nH, nB, bH, cR, pi), -np.inf)
        i, j = np.unravel_index(int(np.argmax(W)), W.shape)
        best = max(best, float(W[i, j]))
        sH, sB_ = (hiH - loH) / (k - 1), (hiB - loB) / (k - 1)
        loH, hiH = max(0.0, aH[i] - 2 * sH), min(1.0, aH[i] + 2 * sH)
        loB, hiB = max(0.0, aB[j] - 2 * sB_), min(1.0, aB[j] + 2 * sB_)
        k = mz
    return best - max(0.0, chi * nH + (1 - chi) * nB)


def part_a(n_econ=400, seed=SEED):
    rng = np.random.default_rng(seed)
    worst = {'grid_above': 0.0, 'grid_below_rel': 0.0, 'policy_gap': 0.0, 'no_audit_gap': 0.0}
    ok = {k: True for k in ('A1', 'A2', 'A3', 'A4', 'A5', 'A6')}
    below, at_or_above, min_gap_below = 0, 0, np.inf
    for _ in range(n_econ):
        chi = rng.uniform(0.1, 0.9)
        nH, nB = -rng.uniform(0.2, 2.0), rng.uniform(0.2, 2.0)
        bH, cR = rng.uniform(0.2, 2.0), 10 ** rng.uniform(-2, 1.5)
        pi = bH * rng.uniform(0, 1.5)
        VA = audit_value(chi, nH, nB)
        V, (thH, thB) = tag_value(chi, nH, nB, bH, cR, pi)
        Vg = grid_value(chi, nH, nB, bH, cR, pi)
        worst['grid_above'] = max(worst['grid_above'], Vg - V)
        worst['grid_below_rel'] = max(worst['grid_below_rel'], (V - Vg) / VA)
        ok['A1'] &= (Vg - V <= 1e-9) and (V - Vg <= 1e-6 * VA)
        gap = abs(float(welfare(thH, thB, chi, nH, nB, bH, cR, pi)) - max(0.0, chi * nH + (1 - chi) * nB) - V)
        worst['policy_gap'] = max(worst['policy_gap'], gap)
        ok['A2'] &= gap <= 1e-10
        if pi >= bH:
            at_or_above += 1
            ok['A3'] &= abs(V - VA) <= 1e-12
        else:
            below += 1
            min_gap_below = min(min_gap_below, (VA - V) / VA)
            ok['A3'] &= VA - V > 0
        V0, _ = tag_value(chi, nH, nB, bH, cR, 0.0)
        lower = max(V0, VA * min(1.0, pi / bH))
        upper = min(VA, V0 + VA * pi / bH)
        ok['A4'] &= (lower - 1e-12 <= V <= upper + 1e-12)
        gap0 = abs(V0 - tag_value_no_audit(chi, nH, nB, bH, cR))
        worst['no_audit_gap'] = max(worst['no_audit_gap'], gap0)
        ok['A5'] &= gap0 <= 1e-12
        seq = [tag_value(chi, nH, nB, bH, cR, bH * 10.0 ** (-k))[0] for k in (2, 4, 6, 8)]
        ok['A6'] &= abs(seq[-1] - V0) <= 1e-7 * VA and all(abs(a - V0) >= abs(b - V0) - 1e-15 for a, b in zip(seq, seq[1:]))
        joint = [tag_value(chi, nH, nB, bH, 10.0 ** (-k), bH * 10.0 ** (-k))[0] for k in (2, 4, 6, 8)]
        ok['A6'] &= joint[-1] <= 1e-7 * (VA + 1) and all(a >= b for a, b in zip(joint, joint[1:]))
        p_half = tag_value(chi, nH, nB, bH, 1e-9, 0.5 * bH)[0]
        ok['A6'] &= abs(p_half - 0.5 * VA) <= 1e-9
    # the table of the section: V_C / V_A for three stated economies
    econs = [dict(name='E1', chi=0.3, nH=-1.0, nB=1.0, bH=0.5), dict(name='E2', chi=0.6, nH=-1.0, nB=0.5, bH=0.5),
             dict(name='E3', chi=0.3, nH=-0.5, nB=1.0, bH=1.5)]
    fines, costs = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25], [1e-4, 1e-2, 1.0, 100.0]
    table = []
    for e in econs:
        VA = audit_value(e['chi'], e['nH'], e['nB'])
        nbar = e['chi'] * e['nH'] + (1 - e['chi']) * e['nB']
        rows = [[tag_value(e['chi'], e['nH'], e['nB'], e['bH'], cR, f * e['bH'])[0] / VA for f in fines] for cR in costs]
        hiding = [[float(routing(*(lambda p: (p[1] - p[0],))(tag_value(e['chi'], e['nH'], e['nB'], e['bH'], cR,
                                                                         f * e['bH'])[1]), e['bH'], cR, f * e['bH']))
                   for f in fines] for cR in costs]
        table.append({**e, 'V_A': VA, 'nbar': nbar, 'ratio': rows, 'hiding_share': hiding})
    return {'economies': n_econ, 'seed': seed, 'grid': [401, 201, 3], 'checks': ok, 'worst': worst,
            'below_threshold': below, 'at_or_above_threshold': at_or_above,
            'smallest_relative_shortfall_below_threshold': float(min_gap_below),
            'fines_over_gain': fines, 'routing_costs': costs, 'table': table, 'passed': bool(all(ok.values()))}


# ---------------------------------------------------------------------------------------------------------------
# Part B
# ---------------------------------------------------------------------------------------------------------------

DESIGN = dict(n=4, c=1.0, delta0=0.2, c_d=1.0, alpha=0.05, L=1.0, V_det=1.0, cost=0.1, K=0.5)
GRID = np.linspace(0.0, DESIGN['delta0'], 40001)


def detect(delta, N, d=DESIGN):
    return norm.cdf(np.sqrt(2 * d['c'] * N * delta ** d['n']) - norm.ppf(1 - d['alpha']))


def static_response(N, stake, d=DESIGN):
    loss = stake * detect(GRID, N) + d['c_d'] * (d['delta0'] - GRID) ** 2
    k = int(np.argmin(loss))
    return float(GRID[k]), float(loss[k])


def a_T(dS, T):
    return 1.0 / (1 - dS) if T is None else (1 - dS ** T) / (1 - dS)


def solve_group(N, dS, B, T, d=DESIGN):
    """Value iteration on V_n (a contraction of modulus dS). T None is a permanent restriction."""
    P = detect(GRID, N)
    stage = -d['L'] * P - d['c_d'] * (d['delta0'] - GRID) ** 2
    a = a_T(dS, T)
    back = 0.0 if T is None else dS ** T
    Vn = 0.0
    for _ in range(100000):
        Vp = -B * a + back * Vn
        new = float(np.max(stage + dS * (P * Vn + (1 - P) * Vp)))
        if abs(new - Vn) < 1e-14:
            Vn = new
            break
        Vn = new
    Vp = -B * a + back * Vn
    k = int(np.argmax(stage + dS * (P * Vn + (1 - P) * Vp)))
    return {'delta': float(GRID[k]), 'Vn': Vn, 'Vp': Vp, 'stake': d['L'] - dS * (Vn - Vp), 'P': float(P[k])}


def supervisor_value(N, dS, T, d=DESIGN):
    """Value of the rule when the group separates in every normal period."""
    P1 = float(detect(d['delta0'], N))
    a = a_T(dS, T)
    v = d['V_det'] * (P1 - d['alpha']) - d['cost']
    Wn = (v - dS * (1 - P1) * d['K'] * a) / ((1 - dS) * (1 + dS * (1 - P1) * a))
    return {'P1': P1, 'stage': v, 'Wn': Wn, 'condition': bool(v > dS * (1 - P1) * d['K'] * a)}


def min_discount(B_over_L, T):
    if B_over_L <= 1:
        return None
    if T is None:
        return 1.0 / B_over_L
    f = lambda x: x * (1 - x ** T) * (B_over_L - 1) - (1 - x)
    return float(brentq(f, 1e-12, 1 - 1e-12)) if f(1 - 1e-12) > 0 else None


def part_b(d=DESIGN):
    L, top = d['L'], float(GRID[-1])
    ok = {k: True for k in ('B1', 'B2', 'B3', 'B4')}
    # B1, B2
    n_points, n_cond, n_stay, n_crowd, worst_b2, worst_gap = 0, 0, 0, 0, 0.0, 0.0
    disagreements = []
    step = float(GRID[1] - GRID[0])
    for N in (1e4, 1e6):
        for ratio in (1.5, 2.0, 4.0):
            for T in (1, 5, 20, None):
                for dS in np.round(np.arange(0.05, 0.951, 0.05), 2):
                    dS = float(dS)
                    s = solve_group(N, dS, ratio * L, T)
                    a = a_T(dS, T)
                    margin = dS * a * (ratio * L - L) - L
                    n_points += 1
                    if abs(margin) < 1e-9:
                        good = abs(s['stake']) < 1e-9 and s['delta'] == top
                    elif margin > 0:
                        good = s['stake'] <= 0 and s['delta'] == top
                    else:
                        good = s['stake'] > 0
                    n_cond += int(margin >= -1e-9)
                    if margin < -1e-9:
                        n_stay += int(top - s['delta'] <= step)
                        n_crowd += int(s['delta'] < top / 2)
                    if not good:
                        ok['B1'] = False
                        disagreements.append([N, ratio, T, dS])
                    ds, _ = static_response(N, s['stake'])
                    worst_b2 = max(worst_b2, abs(ds - s['delta']))
                    loss = L * s['P'] + d['c_d'] * (d['delta0'] - s['delta']) ** 2
                    lhs = (s['Vn'] - s['Vp']) * (1 + dS * (1 - s['P']) * a)
                    worst_gap = max(worst_gap, abs(lhs - a * (ratio * L - loss)))
    ok['B2'] = bool(worst_b2 <= 2 * step and worst_gap <= 1e-9)
    # B3
    myopic = []
    for N in (1e6, 1e8):
        ds, _ = static_response(N, L)
        vs = d['V_det'] * (float(detect(ds, N)) - d['alpha']) - d['cost']
        row = {'N': N, 'static_distance': ds, 'static_stage_payoff': vs, 'path': []}
        for dS in (0.1, 0.01, 0.001, 0.0001):
            s = solve_group(N, dS, 2 * L, None)
            v = d['V_det'] * (s['P'] - d['alpha']) - d['cost']
            row['path'].append({'dS': dS, 'distance': s['delta'], 'stake': s['stake'], 'stage_payoff': v})
        gaps = [abs(p['distance'] - ds) for p in row['path']]
        ok['B3'] &= vs < 0 and gaps[-1] <= 2 * (GRID[1] - GRID[0]) and all(a >= b - 1e-15 for a, b in zip(gaps, gaps[1:]))
        ok['B3'] &= abs(row['path'][-1]['stage_payoff'] - vs) <= 1e-3
        myopic.append(row)
    # B4
    nocollapse = []
    for N in (1e4, 1e6, 1e8):
        ds, _ = static_response(N, L)
        vs = d['V_det'] * (float(detect(ds, N)) - d['alpha']) - d['cost']
        for T in (5, None):
            s = solve_group(N, 0.9, 2 * L, T)
            w = supervisor_value(N, 0.9, T)
            nocollapse.append({'N': N, 'T': T, 'group_distance': s['delta'], 'separates': s['delta'] == top,
                               'supervisor_value': w['Wn'], 'P1': w['P1'], 'static_distance': ds,
                               'static_committed_payoff': vs})
            ok['B4'] &= s['delta'] == top and w['Wn'] > 0 and w['condition']
            if N >= 1e6:
                ok['B4'] &= vs < 0
    # B5
    table = [{'B_over_L': r, 'min_discount': {('inf' if T is None else str(T)): min_discount(r, T)
                                               for T in (1, 5, 20, None)}} for r in (1.5, 2.0, 4.0)]
    return {'design': d, 'grid_points': len(GRID), 'checks': ok, 'threshold_points': n_points,
            'threshold_points_where_the_inequality_holds': n_cond,
            'inequality_fails_distance_within_one_step_of_delta0': n_stay,
            'inequality_fails_distance_below_half_delta0': n_crowd, 'threshold_disagreements': disagreements,
            'largest_gap_to_static_response_at_effective_stake': worst_b2,
            'largest_error_of_the_gap_formula': worst_gap, 'myopic_limit': myopic,
            'no_collapse': nocollapse, 'min_discount_table': table, 'passed': bool(all(ok.values()))}


def _plain(o):
    """numpy scalars to Python scalars for json."""
    if isinstance(o, np.generic):
        return o.item()
    raise TypeError(type(o).__name__)


def main():
    dry = '--dry' in sys.argv
    if dry:
        out = Path(sys.argv[sys.argv.index('--dry') + 1])
        res = {'dry': True, 'part_a': part_a(40, 99), 'part_b': part_b()}
    else:
        if '--reproduce' in sys.argv:
            out = Path(sys.argv[sys.argv.index('--reproduce') + 1])
        elif OUT.exists():
            sys.exit('results file exists; the run is made once (use --reproduce PATH to repeat it elsewhere)')
        else:
            out = OUT
        res = {'dry': False, 'part_a': part_a(), 'part_b': part_b()}
    res['T13_1_passed'] = bool(res['part_a']['passed'] and res['part_b']['passed'])
    out.write_text(json.dumps(res, indent=1, default=_plain))
    print('part A', res['part_a']['checks'], res['part_a']['worst'])
    print('part B', res['part_b']['checks'], 'threshold points', res['part_b']['threshold_points'],
          'disagreements', len(res['part_b']['threshold_disagreements']))
    print('T13.1', 'PASS' if res['T13_1_passed'] else 'FAIL')


if __name__ == '__main__':
    main()
