# Final Computational Validation Report (Phase 3)

**Project:** Paper 1 — *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Worktree:** `/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree` (`branch: paper1-jedc-revision-v2`, base commit `dd6ce54a347fef6eb273f4e891352928515e1f7b`)  
**Master Reference Repository (untouched):** `/Users/pratik_n/Downloads/Machine_Markets_Master_Release` (`HEAD == dd6ce54a`)

---

## Executive Summary of Phase 3 Obligations

| Task | Scope | Final Status | Verified Evidence |
|:--|:--|:--|:--|
| **3.1** | Restore `python-flint` & rerun `certify_numerics_1202.py` | `VERIFIED_PASS` | Isolated Python `3.13.5` + `python-flint==0.9.0` (200-bit Arb); exit code `0`; `all_certified: true`; byte-exact match against frozen baseline |
| **3.2** | Independently audit & reproduce Stage 2 (`S1` vs `S2-WC` vs `S2-MSE` vs `Whittle` vs Oracle) | `VERIFIED_PASS` | `exact_reproduction_max_median_diff: 0.0` in `1901.17s` (`124.63 MiB` peak traced RAM); full bias/RMSE/median/quantile/fallback/solver telemetry; Stage 1 vs Stage 2 tradeoff preserved |
| **3.3** | Robustness audit (`T5.1`, `T5.2`, `T8.x`, `T9.x`, `T10.1`, `T13.1`, `endogenous_supervisor`) | `VERIFIED_PASS` | All unfavorable/pre-asymptotic outcomes (`T5.1 FAIL`, `T5.2`, `T11.3 FAIL`, `T12.1`) preserved untouched; all robustness scripts verified |
| **3.4** | Machine-readable strict RFC-8259 JSON compliance | `VERIFIED_PASS` | New Stage 2 benchmark & audit JSONs strictly RFC-8259 (`allow_nan=False`, explicit `null` + failure counts); `6/6` `portable_json/` strict mirrors verified alongside untouched legacy raw outputs |

---

## Task 3.1 — Restored 200-Bit Arb Numerical Certification (`python-flint`)

- **Isolated Execution Environment:** Created on-demand isolated environment without touching `.venv`:
  `uv run --isolated --no-project --python 3.13 --with python-flint==0.9.0 python3 ceiling_suite/p1_theory/certify_numerics_1202.py`
- **Versions & Status:** Python `3.13.5`, `python-flint==0.9.0` (200-bit precision `ctx.prec = 200`), exit code `0`, `"all_certified": true`.
- **Sample Certified Outputs Matching Frozen [`certify_numerics_1202_results.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/certify_numerics_1202_results.json):**
  - `h(z) > gamma(z)` pairs: `(rbar=0.5, z=0.55) -> gamma=0.138, h=0.335`; `(0.5, 0.9) -> gamma=0.848, h=0.902`; `(0.9, 0.91) -> gamma=0.105, h=0.294`; `(0.9, 0.93) -> gamma=0.311, h=0.516` (`h_greater_than_gamma: true` on all pairs).
  - Non-principal & Theorem 7.3 example values: `fixed_impact_budget = 0.557`, `post_lower_root = 0.702`, `pre_lower_budget = 0.755`, `post_lower_budget = 0.913`.
  - Section 7.4(iii) / Remark `c`: `D = 0.9533`, `w(0) = 0.062054`, `w(0.93) = 0.00032288`, `S_star_one_group = S_star_two_groups = 0.6871`, `post_budget_one_group = 0.6379`, `post_budget_two_groups = 0.6286`. Zero discrepancies vs. frozen results.

---

## Task 3.2 — Independent Reproduction & Diagnostic Audit of Stage 2

- **Audited Code & Protocol:** [`stage2_benchmark_protocol.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/stage2_benchmark_protocol.md) (`sha256: c3063cff...`), [`stage2_benchmark_config.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/stage2_benchmark_config.json) (`sha256: 60b0b4f1...`), [`stage2_sharp_rate_benchmark.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/stage2_sharp_rate_benchmark.py), and [`stage2_independent_repro_audit.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/stage2_independent_repro_audit.py) -> [`stage2_independent_repro_audit_results.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/stage2_independent_repro_audit_results.json).
- **Exact Reproduction Metrics:**
  - `exact_reproduction_max_median_diff = 0.0` (exact match across every suite and sample size `T`).
  - Total runtime: **`1,901.17` seconds**; peak traced Python memory (`tracemalloc`): **`124.63 MiB`**.

### 2.1 Pricing-Error Record Suites (`200` Replications per Cell; Matched Information Sets)

#### Summary Log-Log Slopes vs. Theoretical Exponents (`df = 4`, 95% CIs)
*(Caution: Fitted finite-sample log-log slopes are descriptive empirical diagnostics over pre-asymptotic sample sizes $T \le 64{,}000$, NOT proofs of asymptotic optimality.)*

| Economy / `\bar r` Setting | Theory `-h(D_\theta)/2` | Theory `-\gamma(D_\theta)/2` | Stage 1 (`S1`) [95% CI] | Stage 2-WC (`S2-WC`) [95% CI] | Stage 2-MSE (`S2-MSE`) [95% CI] |
|:--|:--:|--:|:--|:--|:--|
| `econ1_baseline` (`oracle_rbar = 0.6289`, `324.9s`) | `-0.4667` | `-0.4479` | `-0.3924` `[-0.4854, -0.2995]` | `-0.4221` `[-0.5123, -0.3318]` | `-0.4283` `[-0.6086, -0.2479]` |
| `econ1_baseline` (`conservative_rbar = 0.7500`, `455.6s`) | `-0.4462` | `-0.4161` | `-0.3000` `[-0.4047, -0.1953]` | `-0.4772` `[-0.5567, -0.3977]` | `-0.4430` `[-0.4964, -0.3897]` |
| `econ2_slow` (`oracle_rbar = 0.7200`, `410.0s`) | `-0.4368` | `-0.4015` | `-0.5452` `[-0.6173, -0.4731]` | `-0.4700` `[-0.5712, -0.3687]` | `-0.4963` `[-0.5668, -0.4258]` |
| `econ2_slow` (`conservative_rbar = 0.7800`, `327.2s`) | `-0.4161` | `-0.3698` | `-0.4748` `[-0.5704, -0.3791]` | `-0.4479` `[-0.5385, -0.3573]` | `-0.4383` `[-0.5064, -0.3703]` |

#### Detailed Per-`T` Error, Bias, Quantile, Oracle & Modulus Comparison (`econ1_baseline`)

| Setting & `T` | Modulus Ratio (`S1/S2-WC`) | Oracle `S_M(1)` MedErr | Estimator | Fallback Share | Med Bias | RMSE | Med Abs Err | (`q10`, `q90`) |
|:--|--:|--:|:--|--:|--:|--:|--:|:--|
| `oracle_rbar`, `T=1,000` (`L=8`) | `1.681x` | `0.03697` | `S1` | `0.000` | `-0.00024` | `0.01140` | **`0.00757`** | (`0.00134`, `0.01908`) |
| | | | `S2-WC` | `0.000` | `-0.00001` | `0.03669` | `0.02345` | (`0.00660`, `0.06297`) |
| | | | `S2-MSE` | `0.000` | `-0.00363` | `0.03264` | `0.02284` | (`0.00361`, `0.05388`) |
| `oracle_rbar`, `T=8,000` (`L=10`) | `1.862x` | `0.01455` | `S1` | `0.000` | `+0.00071` | `0.00423` | **`0.00291`** | (`0.00062`, `0.00674`) |
| | | | `S2-WC` | `0.000` | `+0.00134` | `0.01543` | `0.01108` | (`0.00202`, `0.02441`) |
| | | | `S2-MSE` | `0.000` | `-0.00257` | `0.01543` | `0.01139` | (`0.00166`, `0.02535`) |
| `oracle_rbar`, `T=32,000` (`L=12`) | `2.163x` | `0.00686` | `S1` | `0.000` | `+0.00063` | `0.00278` | **`0.00191`** | (`0.00050`, `0.00433`) |
| | | | `S2-WC` | `0.000` | `-0.00083` | `0.00831` | `0.00559` | (`0.00089`, `0.01375`) |
| | | | `S2-MSE` | `0.000` | `-0.00011` | `0.00784` | `0.00513` | (`0.00086`, `0.01306`) |
| `conserv_rbar`, `T=1,000` (`L=13`) | `1.734x` | `0.03955` | `S1` | `0.000` | `+0.00341` | `0.01904` | **`0.01248`** | (`0.00358`, `0.03052`) |
| | | | `S2-WC` | `0.005` (`1 root_not_found`) | `-0.03788` | `0.05903` | `0.04320` | (`0.00664`, `0.09362`) |
| | | | `S2-MSE` | `0.005` (`1 root_not_found`) | `-0.01052` | `0.04272` | `0.03002` | (`0.00703`, `0.07172`) |
| `conserv_rbar`, `T=32,000` (`L=18`) | `2.141x` | `0.00888` | `S1` | `0.000` | `+0.00068` | `0.00646` | **`0.00464`** | (`0.00105`, `0.01064`) |
| | | | `S2-WC` | `0.000` | `-0.00642` | `0.01292` | `0.00909` | (`0.00154`, `0.02089`) |
| | | | `S2-MSE` | `0.000` | `+0.00037` | `0.00979` | `0.00659` | (`0.00121`, `0.01639`) |

*(All `lemma_b_nonconv_nodes_wc = 0` and `lemma_b_nonconv_nodes_mse = 0` across all 24 pricing-error cells. Similarly in `econ2_slow`: `oracle T=64,000` gives `S1 med 0.00246`, `S2-WC 0.00445`, `S2-MSE 0.00393`; `conservative T=64,000` gives `S1 med 0.00343`, `S2-WC 0.00617`, `S2-MSE 0.00476`.)*

**Preserved Critical Methodological Finding:** Stage 2 shrinks worst-case Lemma-B modulus by **`1.67x–2.16x`** across all boundary populations (eliminating Stage 1's conservative-`\bar r` flattening `-0.3000 -> -0.4772`/`-0.4430`), **yet Stage 1 typically achieves lower median error and RMSE in finite samples on fixed interior economies** (e.g., `0.00191` vs. `0.00559` at `T=32,000`), and `Stage 2-WC` exhibits finite-sample shrinkage bias under conservative `\bar r`. Worst-case minimax modulus dominance does not imply finite-sample MSE dominance at non-adversarial truth.

### 2.2 Returns-Only Suites (`econ1_baseline_returns`, `100` Replications/Cell, `S_true = 0.48822`)

| Setting & `T` | Estimator | Fallback Share | Failure Breakdown (`n=100`) | Solver Nonconv | Uncond Med (RMSE) | Cond Med (RMSE) |
|:--|---|--:|:--|--:|--:|--:|
| `oracle_rbar`, `T=125k` (`L=13, L'=30`) | `S1` | `0.55` | `ok:45, yw_non_pd:48, root_fail:7` | `—` | `0.08822` (`0.09427`) | `0.05277` (`0.10117`) |
| | `S2-WC` | `0.55` | `ok:45, yw_non_pd:48, pilot_fail:7` | `0` | `0.08822` (`0.22553`) | `0.30797` (`0.32175`) |
| | `S2-MSE` | `0.62` | `ok:38, yw:48, pilot:7, root:7` | `0` | `0.08822` (`0.13363`) | `0.09779` (`0.18518`) |
| | `Whittle` | `0.63` | `ok:37, wh_root_fail:63` | `0` | `0.08822` (`0.13698`) | `0.09510` (`0.19355`) |
| `oracle_rbar`, `T=500k` (`L=15, L'=33`) | `S1` | `0.56` | `ok:44, yw_non_pd:50, root_fail:6` | `—` | `0.08822` (`0.08967`) | `0.05852` (`0.09149`) |
| | `S2-WC` | `0.56` | `ok:44, yw_non_pd:50, pilot_fail:6` | `0` | `0.08822` (`0.22242`) | `0.32885` (`0.32020`) |
| | `S2-MSE` | `0.57` | `ok:43, yw:50, pilot:6, root:1` | `0` | `0.08822` (`0.14018`) | `0.10273` (`0.18811`) |
| | `Whittle` | **`0.29`** | `ok:71, wh_root_fail:29` | `0` | **`0.07726`** (`0.10056`) | **`0.05593`** (`0.10518`) |
| `oracle_rbar`, `T=2.0M` (`L=16, L'=36`) | `S1` | `0.45` | `ok:55, yw_non_pd:38, root_fail:7` | `—` | `0.08822` (`0.07097`) | `0.02979` (`0.05283`) |
| | `S2-WC` | `0.46` | `ok:54, yw:38, pilot:7, root:1` | `0` | `0.08822` (`0.14022`) | `0.14392` (`0.17257`) |
| | `S2-MSE` | `0.47` | `ok:53, yw:38, pilot:7, root:2` | `0` | `0.08822` (`0.12243`) | `0.10117` (`0.14622`) |
| | `Whittle` | `—` | `Not run at T=2M per frozen config` | `—` | `—` | `—` |
| `conserv_rbar`, `T=500k` (`L=23, L'=33`) | `S1` | `0.68` | `ok:32, yw_non_pd:46, root_fail:22` | `—` | `0.08822` (`0.12878`) | `0.17433` (`0.18786`) |
| | `S2-WC` | `0.70` | `ok:30, yw:46, pilot:22, root:2` | **`2` nonconv** | `0.08822` (`0.10714`) | **`0.03136`** (`0.14179`) |
| | `S2-MSE` | `0.71` | `ok:29, yw:46, pilot:22, root:3` | `0` | `0.08822` (`0.09296`) | `0.05273` (`0.10366`) |
| | `Whittle` | `0.40` | `ok:60, wh_root_fail:40` | `0` | `0.08822` (`0.17283`) | `0.14798` (`0.21118`) |
| `conserv_rbar`, `T=2.0M` (`L=26, L'=36`) | `S1` | `0.51` | `ok:49, yw_non_pd:42, root_fail:9` | `—` | `0.08822` (`0.15023`) | `0.16186` (`0.19483`) |
| | `S2-WC` | `0.53` | `ok:47, yw:42, pilot:9, root:2` | `0` | `0.08822` (`0.09747`) | **`0.05006`** (`0.10696`) |
| | `S2-MSE` | `0.53` | `ok:47, yw:42, pilot:9, root:2` | `0` | `0.08822` (`0.09761`) | `0.06245` (`0.10721`) |

All returns-only estimators remain deeply pre-asymptotic through $T = 2 \times 10^6$ due to `38–53%` Yule–Walker positive-definiteness failures (`yw_non_pd`) and `6–22%` pilot/root localization failures.

---

## Task 3.3 — Robustness & Registered Outcome Preservation Audit

| Experiment / Test | Registered Outcome Status | Verified Result & Interpretation |
|:--|:--|:--|
| **Non-Gaussian Bootstrap (`T5.1`, `T5.2`, `I1_posthoc_noise_stationary.json`)** | `T5.1 FAIL`, `T5.2 REPORTED` (**preserved**) | Registered 21-day archive (`30,219` changes, excess kurtosis `16.4308`) drives 4th-moment variance at $N=10^4$ (`sb12`: `10.7`, `sb60`: `18.1`); coarse-grid slope (`-6.27`) aligns with `-5.96` once `d_eta > 0.32` is excluded. |
| **Temporal Aggregation (`T10.1`, `temporal_aggregation_results.json`)** | `PASS` | 200 trials `identity gap <= 3.33e-16`; horizon attenuation verified up to `2.45e51x` (`half_life = 1`); fold scaling `sqrt_ratios_near_fold = [0.0980, 0.0986, 0.0987]` (`passed: true`). |
| **Heterogeneous Impact (`T9.1`, `T9.2`, `heterogeneous_impact_results.json`)** | `PASS` | `T9.1` spectrum relative error `<= 3.33e-15`; `T9.2` `max_abs_z = 2.483` (`passed: true`); `part_d` joint cov diff `4.44e-16`, halt gap `0.100` (`passed: true`). |
| **Enforcement & Endogenous Supervisor (`T13.1`, `enforcement_results.json`, `endogenous_supervisor_check.py`)** | `PASS` | `400` random economies (`A1..A6: true`), `E1` fine/gain `0..1.25` regime transitions (`hiding_share = 0.40 -> 0.0`), min discount table verified; `endogenous_supervisor_check.py` exits `0`. |
| **Slit Certificate & Four Proof Gaps (`slit_certificate_check_results.json`, `test_four_proof_gaps.py`)** | `PASS` | Slit boundary residual `|Psi(R)-b| = 2.12e-22`, `max|zeta0 - R^(1-h)| <= 2.76e-12`; `test_four_proof_gaps.py` `8/8 tests OK`. |
| **TWSE (`T11.3 FAIL`) & DEX (`T12.1 NOT RUN`)** | **Preserved** | Left untouched (see Phase 4 report). |

---

## Task 3.4 — Strict RFC-8259 JSON Audit (`allow_nan=False`)

Using Python's `json.loads(..., parse_constant=reject)` across `ceiling_suite/p1_theory/`:
- **`PASS` (22 strict RFC-8259 JSON files):** `certify_numerics_1202_results.json`, `enforcement_results.json`, `equilibrium_uniform_cut_check_results.json`, `exact_rate_check_results.json`, `heterogeneous_impact_results.json`, `passive_upper_check_results.json`, `pilot_check_results.json`, `record_value_check_results.json`, `slit_certificate_check_results.json`, `slope_se_1205_results.json`, `stage2_benchmark_config.json`, **`stage2_independent_repro_audit_results.json`**, `stage2_sharp_rate_benchmark_results.json`, `stakes_same_activity_1206_results.json`, `stakes_table_results.json`, `temporal_aggregation_results.json`, and all `6` mirrored files inside [`ceiling_suite/p1_theory/portable_json/`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_theory/portable_json/).
- **`RAW` (6 untouched historical files):** `estimator_as_defined_1205_results.json`, `estimator_as_defined_1205b_results.json`, `first_run_cause_1206_results.json`, `lucas_critique_results.json`, `raw_return_penalty_results.json`, and `return_median_intervals_1205_results.json` retain original bare `Infinity` literals so baseline reproducibility hashes remain undisturbed, with strict RFC-8259 `{"__nonfinite__": "Infinity"}` mirrors validated in `portable_json/`.
- In `stage2_independent_repro_audit_results.json`, unavailable conditional quantiles/evaluations and fallback failures are explicitly logged via `null`, `fallback_share`, `n_no_fallback`, `failure_breakdown`, and `lemma_b_nonconv_nodes_*` counts without discarding failed paths.
