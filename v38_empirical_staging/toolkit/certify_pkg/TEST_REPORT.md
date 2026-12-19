# certify: test report

Run on 2026-12-18 from the toolkit folder with `python -m pytest -v` in a virtual environment (shown below as `<venv>`). The environment was Python 3.14.3, numpy 2.5.5, scipy 1.18.1 and pytest 9.2.0. The same 28 tests also pass under Python 3.11, and they pass when the toolkit folder is copied to another location. Paths below are relative to the toolkit folder.

Note: pytest was installed into that venv during an earlier run because it was missing.

Result: **28 passed, 0 failed, 0 skipped.**

## What the tests establish

- **Benchmark (paper Section 6.4 table, seeds 0..39).** Every cell of the four regime rows matches the paper's printed values within half a unit in the last printed digit. The cells are: post Var P_A, post Var P_B, the certifiability gap, the overshoot, the post w2 and the wake rate. The table note's pre-policy values (3.0663, 3.0671, w2 0.0005) also match, and the gross-L1 gap is below 1e-15. Every regime statistic and the net-L1 atom sweep (p_atom in {0, .25, .5, .75, 1}, 24 seeds) match the archived replication output shipped in `tests/data/frontier_benchmark_results.json` (a verbatim copy of the `regimes` and `atom_sim_net_l1` entries of the replication script's output) to rtol 1e-12. These two tests now run on any machine.
- **Intro example.** S = 0.5007 and 0.5006. The uniform cut to 1/3 gives 0.367 (0.3669). Halting the largest group gives 0.395 (0.3945, a breach of 0.375) and 0.345 (0.3455). The label-swapped named halt gives 0.455. The two weight measures agree in moments through order 2.
- **Clarke law.** The MC half-width of E|u0 + w s| at w=0 matches p_atom * E[|s| given u0=0] within 5e-3 for p_atom in {0, .25, .5, .75, 1}, with N = 2e5 and Student-t draws.
- **Dormancy check.** On synthetic data with E[sR] = 0.2: a smooth fee fails; a gross L1 kink with tau = 0.45 locks dormancy (tau = 0.1 does not); a netted L1 fee fails when p_atom = 0 and holds when p_atom = 0.9.
- **Public-price equivalence.** P_A and P_B produce bit-identical pre-intervention price tapes on seeds where the twin stays at w2 = 0.

## Benchmark values produced by the package

| Regime | Post Var P_A | Post Var P_B | Gap | Overshoot % | Post w2 | Wake |
|---|---|---|---|---|---|---|
| none | 2.94362 | 2.95200 | 0.00841 | 0.2848 | 0.0037 | 0% |
| smooth_quad | 0.67643 | 0.98093 | 0.30450 | 45.0164 | 0.83138 | 100% |
| net_l1 | 0.65204 | 0.66080 | 0.01382 | 1.3444 | 0.30108 | 100% |
| gross_l1 | 0.74739 | 0.74739 | 0.00000 | 0.0000 | 0.00000 | 0% |

## Raw pytest output

```
============================= test session starts ==============================
platform darwin -- Python 3.14.3, pytest-9.2.0, pluggy-1.7.0 -- <venv>/bin/python3
rootdir: .
configfile: pyproject.toml
testpaths: tests
plugins: platformdirs-4.16.0
collecting ... collected 28 items

tests/test_benchmark.py::test_table_row[none] PASSED                     [  3%]
tests/test_benchmark.py::test_table_row[smooth_quad] PASSED              [  7%]
tests/test_benchmark.py::test_table_row[net_l1] PASSED                   [ 10%]
tests/test_benchmark.py::test_table_row[gross_l1] PASSED                 [ 14%]
tests/test_benchmark.py::test_table_note PASSED                          [ 17%]
tests/test_benchmark.py::test_matches_archived_json_exactly PASSED       [ 21%]
tests/test_benchmark.py::test_parameterized_override_changes_result PASSED [ 25%]
tests/test_benchmark.py::test_atom_sweep_matches_archive PASSED          [ 28%]
tests/test_budget.py::test_moment_matching_through_order_two PASSED      [ 32%]
tests/test_budget.py::test_budgets_before_intervention PASSED            [ 35%]
tests/test_budget.py::test_uniform_cut_one_third PASSED                  [ 39%]
tests/test_budget.py::test_halt_largest_class PASSED                     [ 42%]
tests/test_budget.py::test_label_swap_named_halt PASSED                  [ 46%]
tests/test_budget.py::test_cut_vs_halt_summary PASSED                    [ 50%]
tests/test_budget.py::test_cut_depends_only_on_S PASSED                  [ 53%]
tests/test_budget.py::test_invalid_memory_rate PASSED                    [ 57%]
tests/test_definitions.py::test_clarke_halfwidth_matches_closed_form[0.0] PASSED [ 60%]
tests/test_definitions.py::test_clarke_halfwidth_matches_closed_form[0.25] PASSED [ 64%]
tests/test_definitions.py::test_clarke_halfwidth_matches_closed_form[0.5] PASSED [ 67%]
tests/test_definitions.py::test_clarke_halfwidth_matches_closed_form[0.75] PASSED [ 71%]
tests/test_definitions.py::test_clarke_halfwidth_matches_closed_form[1.0] PASSED [ 75%]
tests/test_definitions.py::test_clarke_reproduces_script_sequence PASSED [ 78%]
tests/test_definitions.py::test_dormancy_smooth_fee_fails PASSED         [ 82%]
tests/test_definitions.py::test_dormancy_gross_l1_kink_locks PASSED      [ 85%]
tests/test_definitions.py::test_dormancy_netted_l1_without_atom_fails PASSED [ 89%]
tests/test_definitions.py::test_dormancy_callable_fee_matches_gross PASSED [ 92%]
tests/test_definitions.py::test_public_price_equivalence_pretape PASSED  [ 96%]
tests/test_definitions.py::test_distributional_equivalence_runs PASSED   [100%]

============================= 28 passed in 13.49s ==============================
```
