# Where the paper's simulation and numerical results come from

Scope: every numerical table and figure in the main text and Online Supplement, plus paragraphs found by searching both files for simulation words
(Monte Carlo, seeds, replications, draws, solver, quadrature, numerical). Sources were searched by file name, figure name and value across
about 1,600 code files and the result files of the repository. Hand-arithmetic illustrations inside proofs were not all traced.
Not opened: hold-out, readout and unlock files, the JEDC revision v2 folder, and the Hyperliquid, dYdX and Taiwan hold-out data.

"Matched" = the printed value was found in a stored result, or recomputed here. "Script only" = a script exists but was not rerun and stores no result.
"No source found" is a statement about this repository, not proof that none ever existed.

## No source found

| Item | Where | Note |
|---|---|---|
| tab:mf_frontier_bench, tab:learner_boundary, fig:headline | Main l. 814-871 | The cited script gives different output and lacks several rows. The figure file `fig_frozen_benchmark_v50.pdf` has no generating script (nor v43, v49). Printed SHA-256 0350d623... matches no file and appears in history only in the commit that added the text |
| p_atom sweep and wake counts; wake-threshold sensitivity; Fisher tests | Main l. 880-882; Supp. l. 2994-3013 | Cited script gives deadband share 0 at every p |
| Copycat-N Monte Carlo, both parameter sets | Main l. 881; Supp. l. 3017-3030 | Cited script's variance is a noise proxy (0.9990 in every cell) and has no c = 2.0 cells. Theory columns are correct. Rebuild agrees with most printed cells |
| 50-seed "endogenous best-response check" | Main l. 875 | The cited function has no market, no fast desk and no 201-point grid, and only a kink case |
| tab:t5_endogenous_bench and the t5 deadband shares | Supp. l. 4025-4046; Main l. 877 | No t5 code found |
| Colab GPU tracks 1, 1b, 2, 3, 4, 5 and fig:colab_pro_gpu_benchmarks | Supp. l. 4530-4560; Main l. 920 | The named notebook `MachineMarkets_ColabPro_Empirical_and_Lean_Suite.ipynb`, `DormantPolicyNet`, 1,016,073, 57.71 and the figure script are not in the repository (the Hyperliquid folders were not opened, so tracks 1 and 1b are only "not found outside them"). Track 6 (a Lean build) was not checked |
| Nonlinear Bayesian Kyle-Nash solver: every "Bayes NL", N = 2/3 and buy-only value in tab:kyle_partial_dormancy; solver, Richardson and error columns of tab:kyle_perturbation_verify | Supp. l. 4104-4152, 3380-3382 | No such solver in the repository |
| Operator norms, Hilbert-Schmidt norms, 160-digit Hermite and high-precision quadrature values | Supp. l. 3398, 4287, 4327, 4460, 4508 | None |
| fig:open_resolved (partial-kink overshoot, lot-size Monte Carlo with 2x10^5 draws, dealer entry, estimator error and power) | Supp. l. 3623 | No script names `fig_open_problems_solved.pdf` |
| `verify_kinked_level2_bridge.py` (ratios 0.315 and 0.045) | Supp. l. 1331, 3984 | Cited by name; file absent from the working tree and from git history |
| Closed-loop tail check (excess kurtosis 0.630); quadrature checks of the minimax sandwich and of the marginal KL bound | Supp. l. 3251, 3284, 3329 | None |

## Source found

| Item | Where | Source | Status |
|---|---|---|---|
| "2.03 million tests", fig:intervention | Main l. 160; Supp. l. 2997 | Figure: `ceiling_suite/papers/paper1_jedc_short/make_fig1_jedc.py`, `research_extension/paper1_publication_revision/build_revision.py` | Recomputed here from the stated parameters: 2,026,828. Matched |
| Budgeted finite-N numbers (N* = 8, W_9(2) = 18/85) | Supp. l. 3182 | `scripts/check_main_theorems.py` | Matched (arithmetic). This is not output of `run_frozen_benchmark.py`, which the traceability table cites |
| tab:kyle_partial_dormancy: smooth, linear-kink and firm-netted columns, N = 1 | Supp. l. 4126 | No script in the repository | Recomputed here: lambda and mean abs x for all; profit and dormancy for the smooth and linear-kink cells. All agree to within 0.0001 |
| tab:real_market_calibration, Panel B | Supp. l. 4155 | Formula in the caption | Recomputed here, all 20 cells. Panel A is documentary |
| Passive records under a per-unit kink (errors 0.17, 0.16) | Main l. 717 | `scripts/check_kink_reveals.py` | Rerun (5 s): 0.167, 0.155; pooled 0.52, 0.50. Matched |
| tab:lagdepth | Supp. l. 1005 | `ceiling_suite/p1_theory/feasible_lag_choice_1212.py`, `..._results.json` | Matched |
| Stage 2 sharp-rate benchmark | Supp. l. 1022 | `ceiling_suite/p1_theory/stage2_sharp_rate_benchmark.py`, its results and an independent audit file | Main slopes and errors matched |
| fig:exactrate | Supp. l. 916 | `ceiling_suite/p1_theory/make_exactrate_figure.py` | Script only |
| Passive-estimator simulation (slope -0.42, s.e. 0.29) | Supp. l. 582 | `ceiling_suite/p1_theory/slope_se_1205.py`, results file | Matched (those two values) |
| tab:recordlength | Supp. l. 1263 | `v38_empirical_staging/scripts/theory_h1/finite_sample_table.py` | Script only. The supplement cites it as `scripts/theory_h1/`, where it is not present |
| Non-exponential families check | Supp. l. 1164 | `research_extension/universal_law/universal_law_results.json`, `research_extension/paper1_uplift_1212/extensions_check_1212_results.json` | Several values matched |
| CARA calibration: 0.2451, 0.2573, 2.209 to 0.278, 63.5%-97.8% | Main l. 158, 920; Supp. l. 1366, 3036 | `elevated_adaptive_ai/scripts/theory_probes/results_frontier2_optimal_mechanism.json`, `results_sec67_robust_r2_welfare.json` | Matched |
| fig:opt_mechanism_main | Supp. l. 1406 | `v38_empirical_staging/scripts/verify_frontier2_optimal_mechanism.py` | Script only |
| Welfare table and copycat blocs; T = 2x10^6 runs | Supp. l. 2110, 2379 | `v38_empirical_staging/scripts/theory_h1/check_welfare.py`, `check_dynamic.py` | Script only |
| Fold illustration 3.2583 | Supp. l. 2938 | None needed | Recomputed by hand from the formula. 0.26352 and 0.13120 not checked |
| Fisher ratios 2.08x10^6, 3.77x10^4, 1,117, 483-11,971 | Supp. l. 2948 | `elevated_adaptive_ai/scripts/crypto_causal/results_test6_fisher.json` | Matched |
| ETF drift: 21,150 ETF-days, -0.2503, -0.3596 | Supp. l. 2949 | `elevated_adaptive_ai/scripts/results_empirical_letf_clean.json` | Matched |
| VIX numbers: 16,920, 26.70, +2.85 bps, -0.3264 | Supp. l. 2949 | `elevated_adaptive_ai/scripts/crypto_causal/results_test10_dealer_fold.json` | Matched |
| ProShares AUROCs 0.432-0.810, 0.724 | Supp. l. 2950 | `elevated_adaptive_ai/scripts/theory_probes/results_test_s4_etf_nav_funding.json` | Matched |
| 118/121 = 0.975 demeaning persistence | Supp. l. 2946 | Not traced; it concerns Taiwan data, which were off limits | Open |
| Numerical checks at Supp. l. 1667, 2243, 2493, 2612 | | Probably `theory_h1` and `theory_weaker_conditions` scripts | Not traced |
