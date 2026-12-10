# Final Empirical Integrity and Statistical Audit Report (Phase 4)

**Project:** Paper 1 — *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Worktree:** `/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree` (`branch: paper1-jedc-revision-v2`, base commit `dd6ce54a347fef6eb273f4e891352928515e1f7b`)  
**Master Reference Repository (untouched):** `/Users/pratik_n/Downloads/Machine_Markets_Master_Release` (`HEAD == dd6ce54a`)

---

## Executive Summary of Phase 4 Obligations

| Task | Scope | Final Status | Key Evidence |
|:--|:--|:--|:--|
| **4.1** | Taiwan Evidence Audit (11 sub-checks + causal distinction) | `VERIFIED_PASS` | Registered holdout `D = 0.0426`, reverse-causality `-0.0083`, `T11.1 PASS`, `T11.2 PASS`, `T11.3 FAIL`, `252` claims / `1,308` numbers (`0` uncovered) |
| **4.2** | Resolve `T12.2` Test Failure | `VERIFIED_PASS` | Root-caused as string-matching drift (`"one-sided 5%"` inserted in manuscript); fixed expectation at `master_1204_tests.py:1123`; math verified (`0.0964`, `0.0413`); `statuses that differ from the record: none` |
| **4.3** | Protect Prospective Research & Preserve Negative/Void Results | `VERIFIED_PASS` | `H1_unlock.json` (`opens: 0`), `P1H_unlock.json` (`opens: 0`), `P1H_spec.json` hashes exact, unregistered failed Korea short-sale design preserved (earlier Main phrasing `"registered Korea short-sale screen"` corrected to `"unregistered Korea short-sale design study"` in Phase 6), `T12.1 NOT RUN` preserved |

---

## Task 4.1 — Comprehensive Audit of Taiwan Stock Exchange (TWSE) Evidence

### 1. Registered Primary Holdout Outcome (`P1T` / `P1T-A4`)
- **Saved Frozen Readout (`ceiling_suite/p1_empirics/results/p1t_holdout_results_full_A4.json`, executor SHA `8d8a70a3...`, computed `2026-11-08T17:07:04Z`):**
  - Fit window: `20141205`–`20181227` (`1,000` origins). Holdout window: `20190102`–`20231229` (`1,216` days; total panel `2,691` days, `300` constituent stocks).
  - Foreign investor response `D = 0.04259`, 95% stationary date-block bootstrap interval `[0.02063, 0.06433]`, one-sided `p = 0.0` (`B = 9,999`, `mean_block = 20`), decision threshold `D* = 0.0035`, `n_stocks = 284`, `share_stocks_positive = 0.7958`, registered verdict: **`supportive`**.
- **Updated Rebuilt Panel (`ceiling_suite/p1_empirics/p1_round3_sensitivity_results.json`, executor SHA `7dbadc5e...`):**
  - `D = 0.04103`, `ci95 [0.01967, 0.06233]`, `p = 0.0` (`b = 20`), `ci95 [0.01455, 0.06816]`, `p = 0.0019` (`b = 60`), `n_stocks = 283`, `share_stocks_positive = 0.7951`, verdict: **`supportive`**.

### 2. Reverse-Causality Diagnostic
- In `p1_round3_sensitivity_results.json` (`p1t_updated_holdout.diagnostics.reverse_causality`), reversing lead/lag order gives `D_rc = -0.00827`, `95% CI [-0.03318, 0.01496]`, `p_one_sided = 1.0`, `verdict = "inconclusive"` (`median_d_descriptive = 0.01226`, `B = 1,999`, `mean_block = 20`).
- **Low-Power Qualification (`T12.2`):** Because both `D` and `D_rc` rely on noisy per-stock IV reductions, a post hoc simulation yields **one-sided 5% statistical power of only ~10% (`0.0964`) for the registered statistic and ~4% (`0.0413`) for reverse causality** (`Section 8.3`, Table `T3`). Therefore, an inconclusive reverse-causality p-value cannot establish directional causality.

### 3. Foreign-Response Specification Instability (`T11.3 FAIL`)
- **Registered failure preserved untouched:** On the 2013–2016 development panel (`300` stocks, `982` days), `T11.3` explicitly **FAILS** the pre-specified sign-stability check (`same sign with both intervals excluding zero: False`):
  - Registered level proxy: `+0.2375 [0.2050, 0.2702]`.
  - Proxy innovations: `-1.4031 [-1.7006, -1.1023]`.
  - First-differenced proxy: `-1.5302 [-1.8191, -1.2428]`.
  - Pooled joint rule (`u_t = r u_{t-1} + c_1 x_{t-1} + c_2 x_{t-2}`): `+0.2600 [0.2289, 0.2917]` to the level and `-1.6065 [-1.8916, -1.3241]` to the last change.
  - Local projections at horizons `h = 0, 1, 2, 3, 5`: `{0: 3.3019, 1: -0.2821, 2: 0.2436, 3: 0.304, 5: 0.3426}` (contemporaneous `h = 0` reflects joint daily equilibrium clearing, not causal flow response).

### 4. Heterogeneous Impact, Signed Dealer Flows & Calibration Bounds (`P1M`)
- **Saved Frozen Baseline (`p1m_results.json`, `20130102`–`20161230`, `982` days, `300` stocks):**
  - Persistence rates: Foreign `0.3486` (`[0.3114, 0.3827]`), Investment Trusts `0.4137` (`[0.3940, 0.4339]`), Dealers `0.3345` (`[0.2240, 0.4154]`).
  - Impact sensitivities `w`: Foreign `+0.2381`, Trusts `+0.0658`, Dealers **`-0.0225`** (`[-0.0278, -0.0172]`, negative/contrarian).
  - Price equation impact `kappa = 0.003753`, baseline persistence sum `sum_a = 0.9720`, total feedback contribution `U = 0.001666` (`H_Foreign = 0.001372`, `H_Trust = 0.000421`, `H_Dealers = -0.000127`) inside budget `S = 0.9737`, minimum inverse polynomial root modulus `1.02718 > 1` (`stationary = true`).
  - Updated panel (`p1_round3_sensitivity_results.json`): `U = 0.001658`, `S = 0.9737`, `kappa = 0.003746`, `H = [0.001366, 0.000419, -0.000127]`.
  - Heterogeneous price impact (`price_by_class`): adding class-specific lagged impacts reduces residual variance insignificantly (`sigma2 = 0.0003541` -> `0.0003533`).
  - **Calibration Bound & Scope Caveat:** Because Dealers exhibit negative weight (`-0.0225`), the calibrated TWSE economy is **signed**, lying outside the positive-weight class of Theorem 7.4(ii), while Whittle divergence, Pinsker's inequality, and relabeling invariance do not require positivity. Under the whole-panel tight box, `H_Foreign` fills `[-0.002552, +0.002552]` (`hbar = 0.002552`), and under the wide box (`904` records) fills `[-0.02754, +0.02754]` by construction via opposite-sign offsetting atoms.

### 5. AR(2) Weak Identification & Sensitivity (`p1_rule_residual_autocorr_1206.json`)
- **Breusch–Godfrey diagnostic:** Centered date-block bootstrap strongly rejects white-noise residuals across all three classes (`centred_bootstrap_p = 0.001`, `wald = 542.14` Foreign, `317.97` Trust, `122.76` Dealers).
- **Bimodal AR(2) local minima:** Extending errors from white noise to quasi-differenced AR(2) produces nearly flat SSR surfaces with well-separated local minima:
  - Foreign: `(r, w) = (0.7017, 0.0941)` (`ssr/row = 0.82570`) vs `(-0.1654, 0.1440)` (`ssr/row = 0.83656`).
  - Trusts: `(0.6330, 0.0306)` (`0.80722`) vs `(-0.1247, 0.1451)` (`0.80752`).
  - Dealers: `(-0.2542, -0.1595)` (`0.82025`) vs `(0.7382, -0.0168)` (`0.82129`).
- Across all `2^3 = 8` stationary AR(2) mode combinations, total feedback remains small (`U in [0.00030, 0.00143]`) while exploratory spectral information ratios vary from `1.47e3` to `3.22e6` (compared to `4.68e5` frequency-domain / `4.75e5` baseline OLS).

### 6. March 2020 TWSE Trading Regime Split (`p1_round3_sensitivity_results.json`)
- TWSE transitioned from a 5-second periodic call auction to continuous intraday matching on `2020-03-23`. Splitting the `20190102`–`20231229` holdout reconciles regime stability:
  - **Pre-2020-03-23 (Call Auction 5s, `291` days, `284` stocks):** `D = 0.03191`, `ci95 [0.02186, 0.04151]` (`b=20`), `p = 0.0`, `share_positive = 0.6761`.
  - **Post-2020-03-23 (Continuous Matching, `925` days, `282` stocks):** `D = 0.04209`, `ci95 [0.01453, 0.07006]` (`b=20`), `p = 0.0016` (`b=60: p = 0.0090`), `share_positive = 0.7766`.

### 7. Bootstrap Procedures, Cross-Sectional Dependence & Per-Stock vs. Pooled Contrast (`S2`/`S3`)
- Stationary date-block bootstraps preserve contemporaneous cross-stock correlation on each trading day (`mean_block = 20` primary, `60` sensitivity).
- By contrast, calendar-year sample-size conversions (`904` records, `T_{eff}`) treat the `300` stocks as independent, explicitly flagged in Section 8.2 as leaving effective cross-sectional sample size open.
- Asymptotic per-stock formula vs. bootstrap ratio (`S3`): `median_ratio_formula_to_bootstrap = 0.0467` (IQR `[0.0225, 0.2889]`, `7` valid stocks, `286` excluded with `|r| >= 1`, `agreement = false`), demonstrating severe finite-sample breakdown of per-stock asymptotic standard errors relative to pooled panel estimation.

### 8. Stationarity & Proxy Artifact Tests (`T11.1`, `T11.2`)
- **`T11.2 PASS` (executed with `SCIPY_PYTHON=/opt/anaconda3/bin/python`):** Across `300` stocks (`982` days, `20130102`–`20161230`, `2060` fetched responses, `0` post-2016 leaks), share with `|r| < 1` and `ADF p < 0.05` is `99.7%` (Foreign), `100%` (Trust), `99.7%` (Dealers) (threshold `> 90%` met).
- **`T11.1 PASS`:** Under synthetic random-walk prices (`300` stocks, `982` days, `20` panels, seed `20261204`), the registered proxy produces mean AR sum `0.9728` (failing `< 0.02`), whereas the first-differenced proxy gives `-0.0035` and white-noise prices under the registered proxy give `-0.0047`. The authors explicitly report this random-walk artifact beside the registered table without altering the registered estimator.

### 9. Data Provenance & Manuscript Correspondence
- **SHA-256 Lineage Verified:** `ceiling_suite/p1_empirics/code_20261121/p1m_core.py` (`50df914b5448...`) matches `P1M_SHA256SUMS` and frozen `results/p1m_results.json`. Current `ceiling_suite/p1_empirics/p1m_core.py` (`e5bcc2f74dfb...`) adds solely `exclude_limits` and `price_diff` (verified by `diff -u`), matching `p1_round3_sensitivity_results.json` (`core_sha256: e5bcc2f7...`). Similarly `p1_round3_sensitivity_results.json` records `executor_sha256: 7dbadc5e...`, while `P1T_SHA256SUMS` and `results/p1t_holdout_results_full_A4.json` record `8d8a70a3...`. `results/p1t_validation_results.zip` and `results/p1t_holdout_results.zip` pass `shasum -a 256 -c SHA256SUMS`.
- **Manuscript Number Verification (`verify_taiwan_numbers.py`):** Exits `0` across `252` claims and `1,308` numbers (`1,133` data values), `uncovered = 0`, `all_ok = True`.
- **Epistemic Boundary (Calibration / Forecasting / Identification / Causation):** The Taiwan section provides **in-sample equilibrium calibration and reduced-form predictive/kernel-equivalence quantification**, NOT causal identification of structural algorithmic feedback. Reverse causality, `T11.1` random-walk spuriosity, `T11.3` proxy-transformation sign flips, `h = 0` simultaneity, and bimodal AR(2) error minima are all reported transparently.

---

## Task 4.2 — Resolution of `T12.2` Test Failure

- **Observed Failure on Baseline (`dd6ce54a`):** `T12.2` failed in `ceiling_suite/papers/paper1_jedc_short/master_1204_tests.py` despite the manuscript preserving both underpowered holdout rows (`0.10` and `0.04`).
- **Root-Cause Diagnosis:** Inspection of `master_1204_tests.py:1123` showed the stripped-text assertion looked for `'theirpowerwasthereforeabout10%and4%'`, whereas an editorial clarity revision in `Paper1_JEDC_main.tex` (via `jedc_revision_v2.py`) accurately specified `"their one-sided 5% power was therefore about 10% and 4%"`.
- **Mathematical Verification:** Under a one-sided `alpha = 0.05` normal test (`z_alpha = 1.6448536`), with holdout magnitude `0.00380 ± 0.0111` and reverse-causality `-0.00112 ± 0.0123`:
  - `1 - Phi(1.6448536 - 0.00380 / 0.0111) = 0.0964` (`~10%`)
  - `1 - Phi(1.6448536 - (-0.00112) / 0.0123) = 0.0413` (`~4%`)
- **Minimal Targeted Fix Applied:** Updated line 1123 of `ceiling_suite/papers/paper1_jedc_short/master_1204_tests.py` to `'theirone-sided5%powerwasthereforeabout10%and4%'`, preserving the original `INTENTIONAL TRANSPARENCY EXCEPTION` logic, `master_1204_expected.json` expectations, and all power checks.
- **Verification Command:**
  `SCIPY_PYTHON=/opt/anaconda3/bin/python /Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin/python master_1204_tests.py T11.1 T11.2 T11.3 T12.1 T12.2 --expect master_1204_expected.json`
  **Output:** `exit code 0`, `T11.1 PASS`, `T11.2 PASS`, `T11.3 FAIL`, `T12.1 NOT RUN - FALLBACK TO OPTION 1`, `T12.2 INTENTIONAL TRANSPARENCY EXCEPTION`, **`statuses that differ from the record: none`**.

> **Environment Finding for CI Reproducibility:** Running `T11.1` / `T11.2` without `SCIPY_PYTHON=/opt/anaconda3/bin/python` evaluates `p1_stationarity_checks` under the partial `.venv` (which lacks `statsmodels` and has differing BLAS float rounding), falsely failing `T11.1` and `T11.2`. Passing `SCIPY_PYTHON=/opt/anaconda3/bin/python` matches the exact reference Python/SciPy/statsmodels environment (`exit 0`, zero status diffs).

---

## Task 4.3 — Protection of Prospective Research & Negative/Inconclusive Record

1. **Sealed Data Locks Intact:**
   - [`H1_unlock.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/thesis/checks/prereg/H1_unlock.json): `{"opens": 0}` (untouched).
   - [`P1H_unlock.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/p1_empirics/P1H_unlock.json): `{"opens": 0}` (untouched).
   - `P1H_spec.json`, `P1H_spec.md`, `P1H_Colab.ipynb`, `p1h_executor.py`: `shasum -a 256` exact match (`4/4` recorded hashes). No prospective Hyperliquid trade data accessed.
2. **Failed Korea Short-Sale Design (`p1ks`) Preserved & Mislabeling Flagged:**
   - `test_p1ks_dev.py` and `test_p1ks_power.py` pass against frozen artifacts (`ceiling_suite/p1_empirics/p1ks/p1ks_power_results.json`: simulated power `~0.055`, well below target, requiring `N=200` per arm).
   - Per `P1KS_power_criteria.md:126` and Technical Appendix Table `T3`, `p1ks` was **not registered**. The earlier wording (`"the registered Korea short-sale screen failed..."`) was caught in Phase 4 and corrected in Phase 6 (`Paper1_JEDC_main.tex`: `"the unregistered Korea short-sale design study failed..."`).
3. **DEX Microstructure Fallback (`T12.1`) Preserved:**
   - `T12.1 NOT RUN - FALLBACK TO OPTION 1` (public Hyperliquid tape lacks trader identity; fills without address return HTTP 400; dYdX archive returns HTTP 403 requester-pays) preserved verbatim in Technical Appendix Table `T3`.
4. **Empirical Unit Test Suites Executed Cleanly:**
   - `ceiling_suite/p1_empirics` (`pytest` 26 passed); `test_p1m_core.py`, `test_p1_dev_checks.py`, `test_p1ks_dev.py`, `test_p1ks_power.py`, `test_round2_fixes.py`, `validate_p1k3.py`, and `margin_monitor/tests/test_core.py` (27 passed) all verified cleanly.
