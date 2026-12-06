"""The same-activity uniform cut of Main Section 8.1 (blind panel round 10, R5-008; written and run 6 December 2026).

Section 8.1 says that a uniform cut removing the same share of feedback activity as the halt that misses the ceiling
leaves a variance only slightly lower and misses the ceiling too. stakes_table.py did not save those numbers. This
script computes them with the functions of stakes_table.py (no data): for each budget S, in the economy where the halt
misses, the halt's activity share, the uniform cut theta = 1 - share at the same impact, its budget and its stationary
pricing-error variance, next to the halt's.
"""
import json
from pathlib import Path

import stakes_table as s

OUT = Path(__file__).with_name('stakes_same_activity_1206_results.json')


def row(S):
    r = s.row(S)
    hi = r['halt_misses_in_economy']
    M = (s.M0, s.M1)[hi]
    share = r['activity_removed_halt'][hi]
    theta = 1 - share
    v_cut = s.variance(s.A, r['kappa'] * theta, *M)
    v_halt = r['variance_post_halt'][hi]
    return {'S_target': S, 'economy': hi, 'activity_removed': share, 'theta': theta,
            'ceiling': r['ceiling'], 'budget_same_activity_cut': s.budget(s.A, r['kappa'] * theta, *M),
            'budget_post_halt': r['post_halt_budget'][hi], 'variance_same_activity_cut': v_cut,
            'variance_post_halt': v_halt, 'cut_variance_lower_by': 1 - v_cut / v_halt}


def main():
    rows = [row(S) for S in s.BUDGETS]
    OUT.write_text(json.dumps({'spec': __doc__, 'rows': rows}, indent=1) + '\n')
    for r in rows:
        print(f"S={r['S_target']:.2f} share={r['activity_removed']:.4f} budget cut {r['budget_same_activity_cut']:.4f} "
              f"halt {r['budget_post_halt']:.4f} ceiling {r['ceiling']:.4f} variance cut {r['variance_same_activity_cut']:.5f} "
              f"halt {r['variance_post_halt']:.5f} lower by {100 * r['cut_variance_lower_by']:.2f}%")


if __name__ == '__main__':
    main()
