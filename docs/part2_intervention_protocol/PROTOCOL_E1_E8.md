# Paper 1 Part II: Prospective Intervention Protocol & Econometric Verification Specification (Workstreams E1–E8)

> **GOVERNANCE & INTEGRITY BANNER**
> - **Protocol ID:** `PAPER1-PART2-PROSPECTIVE-E1E8-V1` (Version `1.0.0`)
> - **Isolation from H1 / P1H:** This protocol and all files under `docs/part2_intervention_protocol/` and `validation/paper1/part2_protocol/` are **100% independent** of any locked H1 / P1H prospective outcome files. Zero H1 / P1H files were read, opened, modified, or referenced.
> - **External Execution Status:** **`BLOCKED_EXTERNAL`** for live partner acquisition, live treatment execution, and empirical outcome analysis.
> - **Simulation Watermark:** All numerical tables in Section E5 and all dry-run verification outputs from Section E8 are strictly **`PRE_EXPERIMENTAL_SIMULATION_CALIBRATION_NOT_EMPIRICAL_OUTCOMES`** or **`SYNTHETIC_DRY_RUN_NOT_EMPIRICAL_EVIDENCE`** — never empirical evidence or realized venue/participant outcomes.

---

## E1. Experimental Design Hierarchy (Designs A, B, and C)

Paper 1 Part II evaluates whether operational class-tagged interventions outperform aggregate price-guided restrictions and whether aggregate price-guided restrictions outperform unthrottled control markets when calibrated to an identical prudential target ceiling. Because causal validity depends on data provenance and exogenous assignment, prospective empirical execution follows a strict three-tier hierarchy:

| Tier | Design | Randomization / Identification Unit | Data & Provenance Basis | Key Causal Assumption | Current Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Design A (First-Best)** | Prospective Field Cluster RCT on Live Multi-Asset / Multi-Session Venue | Stratified asset-session / venue-window clusters ($G \ge 160$) | Custodian-held beneficial-owner linkage (`KYC_CUSTODIAN` / `CLEARING_MEMBER_LEI`), direct account equity (`CUSTODIAN_LEDGER` / `CLEARING_HOUSE_MARGIN_REPORT`), verified liquidations, cross-venue spot/NAV fundamental oracle | Conditional exchangeability within strata; washout $\ge 72$ h; modeled interference $W$ | **`BLOCKED_EXTERNAL`** (pending venue partner & custodian MOU) |
| **Design B (Second-Best)** | Controlled Incentive-Compatible Lab / Sandbox Double-Auction Market | Experimental market cohort-sessions ($G \ge 160$) with human & algorithmic traders | Lab registry (`EXPERIMENTAL_LAB_REGISTRY`), real cash-equivalent payoff stakes, `EXPERIMENTAL_ACCOUNT_LEDGER`, `EXPERIMENTAL_TRUE_FUNDAMENTAL` | Incentive compatibility; pre-treatment class lock (`FAST_FEEDBACK`, `SLOW_REBALANCING`, `MARKET_MAKER`, `DISCRETIONARY_OTHER`) | **`BLOCKED_EXTERNAL`** (pending lab/sandbox execution funding & IRB approval) |
| **Design C (Third-Best)** | Quasi-Experimental Staggered Natural Experiment + Synthetic Control | Clearing-house / exchange rule-change events with matched unaffected control clusters | Custodian-linked clearing records (`CLEARING_MEMBER_LEI`, `CLEARING_HOUSE_MARGIN_REPORT`) passing E2 Data-Access Gate | Parallel trends / synthetic-control balance conditional on pre-treatment covariates; no anticipation | **`BLOCKED_EXTERNAL`** (pending clearing-house historical + prospective feed access) |

---

## E2. Participant-Level Relational Data Schema & Strict Data-Access Gate

Implemented in `validation/paper1/part2_protocol/schema.py`. All participant-level and mechanism-level claims are governed by a **7-table relational schema** and an automated **Data-Access Gate** (`evaluate_data_access_gate`).

### 2.1 Seven-Table Relational Schema (`TABLE_SCHEMAS`)

1. **`participants_owner_map`** *(custodian-restricted)*
   - Required columns: `beneficial_owner_id`, `account_id`, `venue_id`, `owner_verification_method`, `owner_linkage_confidence`, `raw_address_flag`, `is_multi_account_consolidated`, `effective_start_ts`, `effective_end_ts`.
   - Allowed `owner_verification_method`: `KYC_CUSTODIAN`, `CLEARING_MEMBER_LEI`, `EXPERIMENTAL_LAB_REGISTRY`.
   - Prohibited: `PSEUDONYMOUS_ADDRESS_ONLY`, `WALLET_HEURISTIC_ONLY`, `UNVERIFIED`, `raw_address_flag=True`, or raw EVM/hex wallet patterns (`^0x[0-9a-fA-F]{40}$` or 64-char hex) as `beneficial_owner_id`. Minimum `owner_linkage_confidence >= 0.99`.
2. **`orders_executions`**
   - Required columns: `execution_id`, `order_id`, `account_id`, `beneficial_owner_id`, `cluster_id`, `asset_id`, `venue_id`, `timestamp_utc`, `side` (`BUY`/`SELL`), `order_type`, `quantity`, `exec_price`, `mid_price_pre`, `notional_usd`, `is_maker`, `slippage_bps`, `class_id`.
3. **`positions_equity_margin`**
   - Required columns: `snapshot_id`, `beneficial_owner_id`, `account_id`, `cluster_id`, `asset_id`, `timestamp_utc`, `signed_position_notional`, `gross_position_notional`, `account_equity_usd`, `equity_observation_source`, `initial_margin_usd`, `maintenance_margin_usd`, `realized_leverage`, `margin_utilization`.
   - Allowed `equity_observation_source`: `CUSTODIAN_LEDGER`, `CLEARING_HOUSE_MARGIN_REPORT`, `EXPERIMENTAL_ACCOUNT_LEDGER`.
   - Prohibited: `IMPUTED_FROM_NOTIONAL`, `INFERRED_FROM_MARGIN_ONLY`, `UNOBSERVED`.
   - Numerical accounting identity: `realized_leverage == gross_position_notional / account_equity_usd` within relative tolerance `0.02` (2%).
4. **`liquidations`**
   - Required columns: `liquidation_id`, `beneficial_owner_id`, `account_id`, `cluster_id`, `asset_id`, `timestamp_utc`, `liquidated_notional_usd`, `liquidation_loss_usd`, `liquidation_fee_usd`, `equity_pre_liq_usd`, `equity_post_liq_usd`, `ownership_verified`.
   - Requires `ownership_verified == True` on all records.
5. **`fees_funding_transfers`**
   - Required columns: `transfer_id`, `beneficial_owner_id`, `account_id`, `cluster_id`, `asset_id`, `timestamp_utc`, `trading_fee_usd`, `funding_payment_usd`, `rebate_usd`, `external_deposit_withdrawal_usd`, `net_pnl_before_fees_usd`, `net_pnl_after_fees_usd`.
6. **`class_assignments`**
   - Required columns: `beneficial_owner_id`, `cluster_id`, `pre_experiment_window_id`, `class_id`, `assignment_timestamp_utc`, `assignment_rule_version`, `baseline_memory_rate_eta`, `baseline_weight_w`, `relabel_audit_hash`.
   - Allowed `class_id`: `FAST_FEEDBACK`, `SLOW_REBALANCING`, `MARKET_MAKER`, `DISCRETIONARY_OTHER`.
   - Hard lock: `assignment_timestamp_utc < treatment_start_ts` (post-treatment class relabelling triggers `POST_TREATMENT_CLASS_RELABELLING`).
7. **`market_fundamental_proxy`**
   - Required columns: `cluster_id`, `asset_id`, `timestamp_utc`, `market_price`, `fundamental_proxy_price`, `fundamental_source_type`, `pricing_error`, `dealer_inventory_notional`, `dealer_adverse_selection_bps`, `bid_ask_spread_bps`, `realized_volatility`.
   - Allowed `fundamental_source_type`: `CROSS_VENUE_SPOT_ORACLE`, `NAV_ETF_BASKET`, `EXPERIMENTAL_TRUE_FUNDAMENTAL`, `REGULATED_PRIMARY_REFERENCE_EXCHANGE`.
   - Prohibited: `TRAILING_PRICE_FILTER_ONLY`, `IN_SAMPLE_SMOOTHED_PRICE`.
   - Numerical identity: `pricing_error` must equal `(market_price - fundamental_proxy_price)` or `log(market_price / fundamental_proxy_price)` within `1e-4`.

### 2.2 Claim Tiers & Automated Gate Stripping

| Claim Tier | Required Provenance | Gate Behaviour When Missing / Violated |
| :--- | :--- | :--- |
| `PRUDENTIAL_MARKET` | Valid `orders_executions` + `class_assignments` + positive `market_fundamental_proxy` | Hard reject if missing |
| `MECHANISM_DECOMPOSITION` | Above + verified `participants_owner_map` + independent `fundamental_source_type` | Stripped if trailing price filter only or owner map missing |
| `PARTICIPANT_LIQUIDATION` | Verified `participants_owner_map` + direct `positions_equity_margin` + `liquidations` (`ownership_verified=True`) | **Automatically stripped** (`GATE_STRIP` / `DataAccessGateError` in `strict_mode=True`) |
| `PARTICIPANT_WELFARE` | All of `PARTICIPANT_LIQUIDATION` + `fees_funding_transfers` | **Automatically stripped** (`GATE_STRIP` / `DataAccessGateError` in `strict_mode=True`) |

---

## E3. Four-Arm Stratified Cluster Randomization, Calibration Parity & Interference

Implemented in `validation/paper1/part2_protocol/randomization.py`.

### 3.1 Experimental Arms & Pre-Randomization Calibration Parity

- **`C` (Control):** Baseline market rules; zero active intervention.
- **`U-A` (Uniform, Aggregate-Price):** Uniform intervention applied identically across all participant classes, triggered by aggregate price / volatility signals.
- **`T-A` (Targeted, Aggregate-Price):** Intensity-modulated intervention triggered by aggregate price signals without operational class tags.
- **`T-C` (Targeted, Class-Tagged):** Intervention conditioned on pre-treatment locked operational class tags (`class_assignments`, targeting `FAST_FEEDBACK` while preserving `SLOW_REBALANCING` / `MARKET_MAKER`).

Before randomization, `verify_arm_calibration_parity` verifies that `U-A`, `T-A`, and `T-C` are calibrated to an identical ex ante `target_prudential_ceiling` (relative error $\le 1\%$) and comparable ex ante `expected_intervention_cost` (relative spread $\le 5\%$).

### 3.2 Three Pre-Committed Primary Contrasts (`PRIMARY_CONTRASTS`)

1. **`T-C vs T-A`** (`value_of_class_tags_for_targeting`): Marginal causal value of operational class tags holding targeting architecture and prudential ceiling fixed.
2. **`U-A vs C`** (`efficacy_of_price_guided_uniform_restriction`): Causal efficacy of aggregate price-guided uniform restrictions relative to unthrottled control.
3. **`U-A vs T-C`** (`uniform_price_guided_vs_class_tagged_targeted`): Relative regulatory-loss performance of uniform aggregate restrictions versus class-tagged targeted intervention.

### 3.3 Stratification, Balance, Washout & Interference Exposure

- **Multivariate Recursive Stratification (`stratified_cluster_randomize`):** Deterministic canonical sort on `cluster_id`, recursive binary partitioning into strata of size $\ge 8$ (multiples of 4) across `(baseline_vol, baseline_volume, baseline_leverage, baseline_fast_class_share)`, and balanced `1:1:1:1` within-stratum assignment using `SHA-256` derived seeds.
- **Covariate Balance Audit (`check_covariate_balance`):** Computes all 24 pairwise Standardized Mean Differences (warning threshold `0.10`, alert threshold `0.20`) and an omnibus within-stratum Randomization Inference $F$-test.
- **Washout Enforcement (`audit_washout_windows`):** Enforces a minimum **72.0-hour** washout window between consecutive experimental periods sharing any `unit_group_id` (venue, asset class, or consolidated dealer desk).
- **Spillover Exposure Matrix (`compute_exposure_matrix`):** Computes $E_{g,a} = \sum_{h \neq g} W_{gh}\,\mathbf{1}\{Z_h = a\}$ and `exposure_any_treated` from a pre-specified economic linkage matrix $W$ (cross-asset return correlation, shared dealer desk, or beneficial-owner overlap) and audits collinearity via VIF conditional on arm and stratum fixed effects.

---

## E4. Pre-Specified Outcomes & Causal Estimands

Implemented in `validation/paper1/part2_protocol/locked_analysis.py`.

### 4.1 Single Primary Prudential Outcome

$$\text{regulatory\_loss}_g = \psi \cdot \max\bigl(0,\; \hat{M}_g - \bar{M}\bigr)^2 + \lambda \cdot \text{intervention\_cost}_g$$

- **Locked Constants:** Prudential ceiling $\bar{M} = 30.0\text{ bps}$, quadratic breach penalty weight $\psi = 0.05$, intervention cost weight $\lambda = 1.0$, evaluation horizon $= 30\text{ days}$.
- **Scope Guard:** Prudential regulatory loss measures regulator target-breach penalty plus intervention cost. Improvement in `regulatory_loss` is **not** a participant welfare theorem.

### 4.2 Secondary Families (Multiplicity-Controlled & Gate-Restricted)

- **Secondary Mechanism Family** *(gated by `MECHANISM_DECOMPOSITION`)*: `realized_feedback_budget`, `pricing_error_var`, `stability_margin`, `fast_class_flow_response`, `dealer_adverse_selection_bps`.
- **Secondary Participant Family** *(strictly gated by `PARTICIPANT_LIQUIDATION` & `PARTICIPANT_WELFARE`)*: `liquidation_incidence`, `liquidation_loss_usd` (heavy-tail battery), `max_drawdown` (heavy-tail battery), `realized_leverage`, `margin_utilization`, `turnover`, `execution_slippage_bps`, `net_pnl_after_fees_usd` (heavy-tail battery).

### 4.3 Causal Estimands

1. **Intent-to-Treat (ITT):** Within-stratum difference in means with Lin (2013) centered pre-treatment covariate interactions and stratum fixed effects.
2. **Treatment-on-the-Treated (ToT / LATE):** Two-stage least squares (2SLS) using randomized arm indicators $Z_g$ as instruments for realized rule-engine compliance intensity $D_g = \text{compliance}_g \cdot \mathbf{1}\{Z_g = a\}$, reporting partial first-stage $F$-statistics and weak-IV flags ($F < 10$).
3. **Direct, Spillover & Total Market Effects:** Cluster OLS augmenting arm and stratum indicators with neighbor exposure $E_{g,\text{treated}}$, estimating direct effect $\tau_a$, neighbor spillover $\gamma_{\text{spill}}$, and total market-wide effect $\tau_a + \gamma_{\text{spill}}$.

---

## E5. Formal Pre-Experimental Power Analysis & MDE Tables

> **SIMULATION WATERMARK:** Every number in this section is extracted verbatim from `validation/paper1/part2_protocol/power_analysis_results.json` (`PRE_EXPERIMENTAL_SIMULATION_CALIBRATION_NOT_EMPIRICAL_OUTCOMES`), generated by `power_analysis.py` (`n_mc=400`, `n_perm=399`, `alpha=0.05` FWER across 3 contrasts, calibration scale `25.0 bps / SD`). **Zero empirical venue or participant outcomes were used.**

### 5.1 Why a Generic "30 Calendar Days" Heuristic Fails (ICC & $\text{DEFF}$)

In a cluster-randomized market design with $m$ periods per cluster and intra-cluster correlation $\rho$, the Variance Inflation / Design Effect is $\text{DEFF} = 1 + (m - 1)\rho$, giving residual cluster-mean SD $\sigma_c = \sqrt{\rho(1 - R^2_{\text{strat}}) + (1-\rho)/m}$ (with $R^2_{\text{strat}} = 0.20$). Because $\rho > 0$ creates a non-vanishing cluster floor $\sqrt{\rho(1-R^2_{\text{strat}})}$, **cluster count $G$—not calendar duration $m$—governs statistical power** ($\rho=0.15$, `compliance=0.90`, `spillover=0.15`, `delta=0.50 SD`):

| Clusters $G$ | Periods $m$ (days) | $\text{DEFF}$ | Cluster Mean SD $\sigma_c$ | RW Step-1 FWER Power | Analytic 90% MDE (SD) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 8 | 14 | 2.95 | 0.4251 | 0.0167 | 5.2982 |
| 8 | 30 | 5.35 | 0.3851 | 0.0167 | 4.8001 |
| 8 | 60 | 9.85 | 0.3663 | 0.0258 | 4.5652 |
| 8 | 120 | 18.85 | 0.3565 | 0.0267 | 4.4430 |
| 20 | 14 | 2.95 | 0.4251 | 0.1033 | 1.5508 |
| 20 | 30 | 5.35 | 0.3851 | 0.1417 | 1.4050 |
| 20 | 60 | 9.85 | 0.3663 | 0.1525 | 1.3362 |
| 20 | 120 | 18.85 | 0.3565 | 0.1633 | 1.3005 |
| 80 | 14 | 2.95 | 0.4251 | 0.6408 | 0.6693 |
| 80 | 30 | 5.35 | 0.3851 | 0.7217 | 0.6064 |
| 80 | 60 | 9.85 | 0.3663 | 0.7625 | 0.5767 |
| 80 | 120 | 18.85 | 0.3565 | 0.8083 | 0.5613 |
| 120 | 14 | 2.95 | 0.4251 | 0.8350 | 0.5397 |
| 120 | 30 | 5.35 | 0.3851 | 0.9175 | 0.4890 |
| 120 | 60 | 9.85 | 0.3663 | 0.9292 | 0.4651 |
| 120 | 120 | 18.85 | 0.3565 | 0.9492 | 0.4526 |

At $G=20$, quadrupling duration from $m=30$ to $m=120$ days increases RW Step-1 power from **0.1417** to only **0.1633**. Conversely, expanding clusters to $G=120$ at $m=30$ days achieves **0.9175**.

### 5.2 Core Cluster $\times$ ICC Power & MDE Table (`m=30`, `compliance=0.90`, `attrition=0.00`, `spillover=0.00`, `delta=0.50 SD`)

| $G$ ($G/4$ per arm) | ICC $\rho$ | $\text{DEFF}$ | Raw RI Power | Holm RI Power | RW Stepdown Power | RW Step-1 FWER Power | Analytic 90% MDE (SD) | RI 90% MDE (SD) | RI 90% MDE (bps equiv) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 20 (5) | 0.05 | 2.45 | 0.6367 | 0.4542 | 0.4908 | 0.4183 | 0.8301 | 0.9484 | 23.71 |
| 20 (5) | 0.15 | 5.35 | 0.3533 | 0.2042 | 0.2333 | 0.2067 | 1.1943 | 1.3469 | 33.67 |
| 20 (5) | 0.30 | 9.70 | 0.2167 | 0.1017 | 0.1158 | 0.1100 | 1.5912 | 1.7312 | 43.28 |
| 40 (10) | 0.05 | 2.45 | 0.9308 | 0.9075 | 0.9100 | 0.8392 | 0.5280 | 0.5594 | 13.98 |
| 40 (10) | 0.15 | 5.35 | 0.6717 | 0.5608 | 0.5742 | 0.4967 | 0.7597 | 0.8031 | 20.08 |
| 40 (10) | 0.30 | 9.70 | 0.4542 | 0.3125 | 0.3358 | 0.3033 | 1.0122 | 1.0609 | 26.52 |
| 80 (20) | 0.05 | 2.45 | 1.0000 | 0.9983 | 0.9983 | 0.9967 | 0.3583 | 0.3625 | 9.06 |
| 80 (20) | 0.15 | 5.35 | 0.9567 | 0.9358 | 0.9367 | 0.8717 | 0.5154 | 0.5125 | 12.81 |
| 80 (20) | 0.30 | 9.70 | 0.7292 | 0.6250 | 0.6342 | 0.5583 | 0.6868 | 0.7141 | 17.85 |
| 120 (30) | 0.05 | 2.45 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.2889 | 0.2969 | 7.42 |
| 120 (30) | 0.15 | 5.35 | 0.9942 | 0.9942 | 0.9942 | 0.9767 | 0.4156 | 0.4234 | 10.59 |
| 120 (30) | 0.30 | 9.70 | 0.9042 | 0.8858 | 0.8858 | 0.8217 | 0.5538 | 0.5500 | 13.75 |
| 200 (50) | 0.05 | 2.45 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.2217 | 0.2219 | 5.55 |
| 200 (50) | 0.15 | 5.35 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.3189 | 0.3203 | 8.01 |
| 200 (50) | 0.30 | 9.70 | 0.9933 | 0.9917 | 0.9925 | 0.9783 | 0.4249 | 0.4188 | 10.47 |

### 5.3 Heavy-Tail Degradation & Robust RI Recovery (`icc=0.15`, `compliance=0.90`, `attrition=0.10`, `spillover=0.15`, `delta=0.50 SD`)

Using core-IQR matching to $\mathcal{N}(0,1)$ ($\text{IQR}=1.3490$), fat-tailed Student-$t_3$ (infinite kurtosis) and right-skewed Pareto($\alpha=2.5$) shocks sharply degrade raw studentized-mean RI power, while pre-specified 5% Winsorized and stratified van Elteren rank RI estimators recover substantial power and reduce MDEs:

| $G$ | Tail Distribution | Estimator | Holm RI Power | RW Stepdown Power | RW Step-1 FWER Power | RI 90% MDE (SD) |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: |
| 120 | `gaussian` | `studentized_mean` | 0.9325 | 0.9367 | 0.8717 | 0.5312 |
| 120 | `student_t5` | `studentized_mean` | 0.8100 | 0.8217 | 0.7392 | 0.6250 |
| 120 | `student_t5` | `winsorized_5pct` | 0.8442 | 0.8500 | 0.7758 | 0.6062 |
| 120 | `student_t3` | `studentized_mean` | 0.6433 | 0.6575 | 0.5783 | 0.7750 |
| 120 | `student_t3` | `winsorized_5pct` | 0.7192 | 0.7292 | 0.6383 | 0.6813 |
| 120 | `pareto_alpha2p5` | `studentized_mean` | 0.4033 | 0.4183 | 0.3758 | 1.1781 |
| 120 | `pareto_alpha2p5` | `within_stratum_rank` | 0.6050 | 0.6283 | 0.5492 | 0.8406 |
| 200 | `gaussian` | `studentized_mean` | 0.9942 | 0.9942 | 0.9808 | 0.4094 |
| 200 | `student_t3` | `studentized_mean` | 0.8658 | 0.8758 | 0.8117 | 0.5875 |
| 200 | `student_t3` | `winsorized_5pct` | 0.9325 | 0.9308 | 0.8850 | 0.5219 |
| 200 | `pareto_alpha2p5` | `studentized_mean` | 0.5717 | 0.5842 | 0.5275 | 0.9062 |
| 200 | `pareto_alpha2p5` | `within_stratum_rank` | 0.8542 | 0.8592 | 0.7983 | 0.6062 |

### 5.4 Minimum Cluster Count $G^*$ Achieving $\ge 90\%$ FWER-Controlled Power (`icc=0.15`, `m=30`, `compliance=0.90`, `attrition=0.10`, `spillover=0.15`, $\alpha_{\text{FWER}}=0.05$)

| Design Profile | Tail / Estimator | Target ToT (SD / bps equiv) | $G^*$ ($G^*/4$ per arm) | RW Step-1 FWER Power | RW Stepdown Power |
| :--- | :--- | :---: | :---: | :---: | :---: |
| Primary Regulatory Loss (Moderate) | `gaussian` / `studentized_mean` | 0.50 SD (12.50 bps) | **160 (40/arm)** | **0.9633** | **0.9825** |
| Primary Regulatory Loss (Small) | `gaussian` / `studentized_mean` | 0.40 SD (10.00 bps) | **200 (50/arm)** | **0.9075** | **0.9608** |
| Primary Regulatory Loss (Large) | `gaussian` / `studentized_mean` | 0.65 SD (16.25 bps) | **80 (20/arm)** | **0.9158** | **0.9525** |
| Heavy-Tail $t_3$ (Raw Mean) | `student_t3` / `studentized_mean` | 0.50 SD (12.50 bps) | **280 (70/arm)** | **0.9075** | **0.9492** |
| Heavy-Tail $t_3$ (5% Winsorized) | `student_t3` / `winsorized_5pct` | 0.50 SD (12.50 bps) | **240 (60/arm)** | **0.9500** | **0.9792** |
| Heavy-Tail Pareto(2.5) (Raw Mean) | `pareto_alpha2p5` / `studentized_mean` | 0.50 SD (12.50 bps) | **>320 (`None`)** | — | — |
| Heavy-Tail Pareto(2.5) (Rank RI) | `pareto_alpha2p5` / `within_stratum_rank` | 0.50 SD (12.50 bps) | **280 (70/arm)** | **0.9258** | **0.9667** |

Null FWER calibration checks at $G=120$ confirm empirical Romano-Wolf FWER near nominal $\alpha=0.05$: `0.0400` (`gaussian`), `0.0650` (`student_t3`), and `0.0525` (`pareto_alpha2p5`).

---

## E6. Pre-Registration & Immutable Lock Rules

See `docs/part2_intervention_protocol/PRE_REGISTRATION.md` and `docs/part2_intervention_protocol/PRE_REGISTRATION_LOCK.json`.
1. **Hash Verification:** Every Python module in `validation/paper1/part2_protocol/` and `PROTOCOL_E1_E8.md` is SHA-256 hashed into `PRE_REGISTRATION_LOCK.json` prior to any data collection.
2. **Custodian Unlock Gate:** Real outcome execution requires `lock_status == "UNLOCKED_BY_CUSTODIAN"` plus a valid `custodian_unlock_receipt` containing `custodian_id`, `unlock_timestamp_utc`, `dataset_sha256`, and `code_hashes_verified: true`.

---

## E7. Blinded Operational Monitoring Gate (`monitoring_gate.py`)

While `lock_status != "UNLOCKED_BY_CUSTODIAN"`, `MonitoringGate` computes **only** outcome-blinded operational telemetry:
- Ingestion coverage, column missingness ($\le 0.02$), rule-engine compliance ($\ge 0.70$), pooled operational attrition ($\le 0.20$), pre-treatment covariate balance, washout compliance, and E2 schema provenance.
- **Hard Refusal:** Any call to `compute_treatment_effects()`, `run_significance_test()`, or `summarize_outcomes_by_arm()`—or any presence of `FORBIDDEN_OUTCOME_COLUMNS` when `allow_outcome_columns_dropped=False`—immediately raises `OutcomePeekingViolationError`.
- **Non-Outcome Safety Stops:** Matching-engine downtime ($>15$ min), custodian feed lag ($>300$ s), systemic circuit-breaker halts ($>3$), low compliance ($<0.70$), high pooled attrition ($>0.20$), excess missingness ($>0.02$), or washout violations.

---

## E8. Locked-Analysis Engine & External Blockers (`locked_analysis.py`)

Upon custodian unlock (or `--synthetic-dry-run` on explicitly labelled `is_synthetic_fixture=True` software verification fixtures), `run_locked_analysis` executes the complete E8 econometric pipeline:
1. Primary ITT OLS with stratum FEs, Lin (2013) centered covariate interactions, CR2 (Bell-McCaffrey) & CR1 (Liang-Zeger) SEs.
2. Exact within-stratum studentized Randomization Inference with Holm-Bonferroni & Romano-Wolf stepdown FWER control across the 3 primary contrasts.
3. 2SLS ToT / LATE IV estimation with cluster-robust covariance and first-stage partial $F$-statistics.
4. Direct + spillover exposure model decomposing direct, neighbor spillover, and total market-wide effects.
5. Heavy-tail robust battery (2.5% Winsorized OLS-CR2 + RI, Huber M-estimator, stratified van Elteren rank RI + Hodges-Lehmann shift).
6. Lee (2009) sharp attrition trimming bounds, pre-treatment & negative-control placebo tests, pre-specified median-split heterogeneity, and E2 Data-Access-Gated secondary mechanism and participant families.

### Current External Blockers (`BLOCKED_EXTERNAL`)

| Workstream Milestone | Status | Required External Unblock |
| :--- | :---: | :--- |
| Live venue / clearing partner acquisition (Design A / C) | `BLOCKED_EXTERNAL` | Executed data-use & rule-engine randomization MOU with custodian verification |
| Lab / sandbox cohort execution (Design B) | `BLOCKED_EXTERNAL` | IRB/ethics approval, participant recruitment, and incentive funding |
| Live treatment rollout & custodian unlock | `BLOCKED_EXTERNAL` | Completion of pre-registered trial window and independent custodian unlock receipt |
| Empirical Part II / Part III manuscript integration | `BLOCKED_EXTERNAL` | Successful `UNLOCKED_BY_CUSTODIAN` execution of `locked_analysis.py` |
