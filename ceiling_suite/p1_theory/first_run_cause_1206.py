"""Why two runs of one seeded simulation differ (blind panel round 12, R4-005; written and run 6 December 2026).

Section S17(d) reports two 20-record runs of part (d) of exact_rate_check.py from seed 20261129 whose medians differ at
125,000 and 500,000 returns. The first run was saved at commit 54607663 (29 November 2026). The root search it calls,
equilibrium_uniform_cut_check.post_cut_from_phi, was rewritten in commit 458b641d later that day: it gained
admissibility checks (a pre-cut root in (D_min, 1], a positive transform at the root and at one) and a failed check
counts as no root. The second run (4 December 2026, raw_return_penalty.py part A) used the rewritten search.

This script loads the two files as they stood at commit 54607663 (git show; a full clone is needed), repeats the
moment-estimator and pricing-error cells at the first two record lengths from the same seed, and compares them with
the saved first run. It reads no data. The Whittle fits are skipped; they draw no random numbers.
"""
import importlib.util
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.linalg import solve, toeplitz

HERE = Path(__file__).resolve().parent
OUT = HERE / 'first_run_cause_1206_results.json'
COMMIT = '54607663'
FILES = ('equilibrium_uniform_cut_check.py', 'exact_rate_check.py')


def old_module(tmp):
    for name in FILES:
        src = subprocess.run(['git', 'show', f'{COMMIT}:ceiling_suite/p1_theory/{name}'], cwd=HERE, check=True,
                             capture_output=True, text=True).stdout
        (Path(tmp) / name).write_text(src)
    sys.path.insert(0, tmp)
    spec = importlib.util.spec_from_file_location('exact_rate_check_old', Path(tmp) / 'exact_rate_check.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    sys.path.remove(tmp)
    return mod


def main():
    saved = {r['T']: r for r in json.loads((HERE / 'exact_rate_check_results.json').read_text())['returns_simulation']}
    rerun = {r['T']: r for r in
             json.loads((HERE / 'raw_return_penalty_results.json').read_text())['part_a_fresh']['returns_simulation']}
    with tempfile.TemporaryDirectory() as tmp:
        E = old_module(tmp)
        prim, _, rG, _, _, phi, S_true, sig_e, rho = E.realization()
        rng = np.random.default_rng(20261129)
        rows = []
        for T in (125000, 500000):
            L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
            Lp = int(np.ceil(np.log(T) / (2 * np.log(1 / rho)))) + 5
            ex, mo = [], []
            for _ in range(20):
                x = E.simulate_ar(phi, T + 1, rng, sigma=sig_e)
                dp = np.diff(x) + rng.standard_normal(T) * np.sqrt(prim[2])
                ex.append(abs(E.post_cut_from_phi(E.long_ar(x, L), prim, 0.5)[0] - S_true))
                d = E.acov(dp, Lp + 1)
                c = np.array([-sum((i - h) * d[i] for i in range(h + 1, Lp + 1)) for h in range(L + 1)])
                try:
                    S2 = E.post_cut_from_phi(solve(toeplitz(c[:L]), c[1:L + 1]), prim, 0.5)[0]
                except Exception:
                    S2 = np.nan
                mo.append(abs(S2 - S_true) if np.isfinite(S2) else np.inf)
            row = dict(T=T, old_code_moment_median=float(np.median(mo)),
                       old_code_no_root_share=float(np.mean(~np.isfinite(mo))),
                       old_code_x_median=float(np.median(ex)),
                       saved_first_run_moment_median=saved[T]['returns_moment_median'],
                       saved_first_run_no_root_share=saved[T]['returns_moment_no_root_share'],
                       second_run_moment_median=rerun[T]['returns_moment_median'],
                       second_run_no_root_share=rerun[T]['returns_moment_no_root_share'])
            row['old_code_reproduces_first_run'] = bool(
                abs(row['old_code_moment_median'] - row['saved_first_run_moment_median']) < 1e-9
                and row['old_code_no_root_share'] == row['saved_first_run_no_root_share'])
            rows.append(row)
            print(row, flush=True)
    res = dict(commit_of_first_run=COMMIT, commit_that_rewrote_the_root_search='458b641d', seed=20261129, rows=rows,
               numpy=np.__version__, all_reproduced=all(r['old_code_reproduces_first_run'] for r in rows))
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print('wrote', OUT)


if __name__ == '__main__':
    main()
