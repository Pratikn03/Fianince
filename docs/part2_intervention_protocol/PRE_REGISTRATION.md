# Prospective Pre-Registration: Paper 1 Part II Experimental & Quasi-Experimental Intervention Study

- **Protocol ID:** `PAPER1-PART2-PROSPECTIVE-E1E8-V1`
- **Version:** `1.0.0`
- **Lock Status:** `LOCKED_PROSPECTIVE`
- **Live Execution Status:** `BLOCKED_EXTERNAL`
- **Independence Certification:** **100% independent** of locked H1 / P1H prospective files. Zero H1 / P1H files were accessed, referenced, or linked in this registration.

---

## 1. Study Objectives & Primary Hypotheses

This prospective pre-registration governs the causal evaluation of aggregate versus class-tagged market-microstructure interventions (Paper 1 Part II, Workstreams E1–E8). All designs (A: live venue cluster RCT; B: incentive-compatible lab/sandbox market; C: quasi-experimental clearing natural experiment) are evaluated under a unified pre-committed schema, calibration parity rule, and econometric pipeline.

### Pre-Committed Primary Contrasts ($H_1, H_2, H_3$)

All three active interventions (`U-A`, `T-A`, `T-C`) are calibrated prior to randomization to an identical ex ante prudential ceiling ($\bar{M} = 30.0\text{ bps}$, tolerance $\le 1\%$) and comparable ex ante expected intervention cost (relative spread $\le 5\%$):

1. **H-P2.1 (`T-C vs T-A` — `value_of_class_tags_for_targeting`):** Conditional on targeting architecture and matched ex ante prudential ceiling, class-tagged targeting (`T-C`) achieves lower primary `regulatory_loss` than aggregate-price targeting (`T-A`).
2. **H-P2.2 (`U-A vs C` — `efficacy_of_price_guided_uniform_restriction`):** Aggregate price-guided uniform restrictions (`U-A`) achieve lower primary `regulatory_loss` than unthrottled control (`C`).
3. **H-P2.3 (`U-A vs T-C` — `uniform_price_guided_vs_class_tagged_targeted`):** Evaluates the relative `regulatory_loss` between uniform aggregate restrictions (`U-A`) and class-tagged targeted restrictions (`T-C`).

---

## 2. Single Primary Outcome & Claim Boundaries

- **Single Primary Outcome:**
  $$\text{regulatory\_loss}_g = 0.05 \cdot \max\bigl(0,\; \hat{M}_g - 30.0\bigr)^2 + 1.0 \cdot \text{intervention\_cost}_g$$
  evaluated over a 30-day cluster evaluation horizon.
- **Strict Interpretation Guard:** Improvements in prudential `regulatory_loss` establish prudential/market efficiency gains (`PRUDENTIAL_MARKET`) and **do not** constitute participant welfare theorems.
- **Secondary Families & E2 Data-Access Gate:**
  - *Mechanism Family* (`realized_feedback_budget`, `pricing_error_var`, `stability_margin`, `fast_class_flow_response`, `dealer_adverse_selection_bps`) requires `MECHANISM_DECOMPOSITION` (rejects trailing-price-filter-only fundamental proxies).
  - *Participant Liquidation & Welfare Family* (`liquidation_incidence`, `liquidation_loss_usd`, `max_drawdown`, `realized_leverage`, `margin_utilization`, `turnover`, `execution_slippage_bps`, `net_pnl_after_fees_usd`) is **strictly gated**: automatically stripped unless `participants_owner_map` (`KYC_CUSTODIAN` / `CLEARING_MEMBER_LEI` / `EXPERIMENTAL_LAB_REGISTRY`), directly observed `account_equity_usd` in `positions_equity_margin`, verified `liquidations` (`ownership_verified=True`), and `fees_funding_transfers` all pass E2 schema validation.

---

## 3. Sample Size & Power Commitments (Pre-Experimental Calibration)

Based on formal E5 Randomization Inference simulations (`power_analysis.py`, `power_analysis_results.json`, explicitly labelled `PRE_EXPERIMENTAL_SIMULATION_CALIBRATION_NOT_EMPIRICAL_OUTCOMES`), assuming $\rho = 0.15$, $m=30$ periods, $90\%$ compliance, $10\%$ attrition, $15\%$ spillover attenuation, and $\alpha_{\text{FWER}} = 0.05$ across 3 contrasts:

- **Primary Prudential Target ($0.50\text{ SD}$ moderate ToT effect):** Minimum **$G^* = 160$ clusters** (**40 per arm**), yielding **96.33%** Romano-Wolf Step-1 FWER power (**98.25%** RW stepdown power).
- **Small Prudential Target ($0.40\text{ SD}$):** Minimum **$G^* = 200$ clusters** (**50 per arm**, **90.75%** RW Step-1 FWER power).
- **Heavy-Tailed Participant Tails ($t_3$ / Pareto $\alpha=2.5$):** Requires **$G^* = 240\text{--}280$ clusters** (**60–70 per arm**) using pre-specified **5% Winsorized RI** (`240` clusters, **95.00%** RW Step-1 power under $t_3$) or **within-stratum van Elteren Rank RI** (`280` clusters, **92.58%** RW Step-1 power under Pareto $\alpha=2.5$).

---

## 4. Randomization, Blinding & Lock/Unlock Governance

1. **Deterministic Stratified Assignment:** Clusters are partitioned deterministically into multivariate strata of size $\ge 8$ on `(baseline_vol, baseline_volume, baseline_leverage, baseline_fast_class_share)` and assigned `1:1:1:1` to `(C, U-A, T-A, T-C)` using `SHA-256` derived seed `20261214`.
2. **Washout & Spillover:** Consecutive periods sharing a venue/asset/desk unit require $\ge 72.0$ hours washout. Cross-cluster exposure $E_{g,a}$ is computed from a pre-committed linkage matrix $W$.
3. **Blinded Monitoring Only (E7):** Prior to custodian unlock, only `monitoring_gate.py` may run; it computes coverage, missingness, aggregate compliance, pooled attrition, baseline balance, washout checks, and non-outcome safety stops, and raises `OutcomePeekingViolationError` on any attempt to compute treatment effects or outcome summaries.
4. **Locked Analysis Execution (E8):** `locked_analysis.py` refuses real-data execution unless `PRE_REGISTRATION_LOCK.json` carries `lock_status == "UNLOCKED_BY_CUSTODIAN"` with a verified `custodian_unlock_receipt` matching the pre-committed SHA-256 code hashes in `PRE_REGISTRATION_LOCK.json`.
5. **Multiplicity & Decision Rule:** Primary statistical inference uses within-stratum studentized Randomization Inference with Romano-Wolf stepdown FWER control ($\alpha = 0.05$), supplemented by CR2 OLS with Lin (2013) covariate adjustment, 2SLS ToT, spillover decomposition, heavy-tail robust battery, Lee (2009) attrition bounds, and placebo/negative controls.
