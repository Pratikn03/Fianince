# Machine Markets

[![CI](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-315b84)](research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

**What can a supervisor learn from public pricing errors alone?** Two populations of feedback-trading algorithms can generate nearly indistinguishable market-wide price dynamics while contributing very different shares of amplification. Public pricing errors identify the effect of a market-wide uniform cut, whereas certifying a targeted class halt hits an exponential composition barrier unless verified class-flow reports or cross-sectional pilots are available.

[Read Main Manuscript](pdf_delivered/Paper1_JEDC_main.pdf) · [Read Online Supplement](pdf_delivered/Paper1_JEDC_online_supplement.pdf) · [Reproduce Results](#replication) · [Cite](CITATION.cff)

## Paper 1 · What Public Prices Certify: Market-Wide Restrictions, Targeted Halts, and Adaptive Feedback

Pratik Niroula, Prashant Niroula, and Sujan Khatiwada (December 2026)

| Document | Contents | Pages |
| --- | --- | ---: |
| [Main Manuscript](pdf_delivered/Paper1_JEDC_main.pdf) | Model, kernel sufficiency, dealer equilibrium (Proposition 3.6 & Theorem 6.9), minimax harmonic-measure rates, supervisory separation, adaptive AI & Unified One-Model LQG-DREE / co-evolving CARA–adaptive equilibrium (Section 6, Theorems 6.10–6.12), quantitative magnitudes, cross-venue diagnostics (Table 7, Figure 4), and machine-checked verification (Section 8.1) | 52 |
| [Online Supplement](pdf_delivered/Paper1_JEDC_online_supplement.pdf) | Complete proofs, equilibrium fragility, endogenous trading rules & real-world instruments, unknown dealer primitives, enforcement economics, bounded-order, linear-FTT & non-oracle robustness (Sections S29–S30), Lean 4 audit table (Section S31), deferred Section 6 / Prop. 3.6 / Prop. 5.6 proofs (Section S32), supporting tables/figures (Section S33), and extended cross-venue empirical suite (Tests 5–13) & theory stress-tests (Section S34) | 141 |
| [Double-Blind Main](elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/Main_BLIND.pdf) · [Double-Blind Supplement](elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/Supp_BLIND.pdf) | Anonymized submission builds (zero blind leaks verified via `pdftotext`) | 52 / 141 |

### Empirical Diagnostics & Theory Stress-Tests

- **Cross-Venue & U.S. ETF–NAV Public-Data Diagnostics (Main Table 7, Online Supplement Tables S28 & S35):** 14-test diagnostic suite (`elevated_adaptive_ai/scripts/crypto_causal/` & `test_s4_etf_nav_funding.py`) spanning ProShares U.S. credit/Treasury/equity ETFs (`UJB` AUROC `0.810`, `IGHG` `0.765`, `SQQQ` `0.739`, `UBT` `0.609`; `LQD`/`HYG` Amihud `0.756`/`0.884`), intraday index-futures bases (`SPY/ES=F`, `QQQ/NQ=F`), FRED VIX/SOFR–IORB funding spreads, Arbitrum Timeboost, dYdX v4 CLOB vs. Uniswap v3 AMM, GMX v2, and the 2016 SEC Tick Size Pilot, plus historical TWSE (`2013–2016`), CFTC, and Binance negative diagnostics (`ceiling_suite/p1_empirics/`).
- **`CertifyBench` v1.0 Open Benchmark Suite (`certifybench/`):** Pip-installable reproducible evaluation suite (`B1` static separation & Fisher collapse, `B2` 100-grid continuum PDE & VaR fold, `B3` Huber-$L_1$ vs. smooth-tax mechanism leaderboard, `B4` SEC CAT, ETF–NAV & GMX v2 structural bridges).
- **Theory Stress-Tests, Unified One-Model Equilibrium & Frontiers 1–3 (`elevated_adaptive_ai/scripts/theory_probes/`):** Two-period CARA inventory carry & VaR margin fold collapse (`thm69_multiperiod_probe.py`), square-root impact & volatility targeting (`sec6_sqrt_impact_voltarget.py`), holding-targeter boundary (`sec3_holding_target_boundary.py`), Rational Kalman + VaR $K=2$ Jury sweep (`verify_rational_kalman_var_k2.py`), Unified Co-Evolving CARA–Adaptive ODE (`verify_unified_cara_adaptive_ode.py`), **Frontier 1** 100-grid Continuum Master-Equation Flash-Crash PDE (`verify_frontier1_master_equation.py`), **Frontier 2** Optimal Huber-$L_1$ Dynamic Supervisory Mechanism & Pareto Trilemma (`verify_frontier2_optimal_mechanism.py`), and **Frontier 3** Two-Stage Structural Whittle-GMM / Kalman Estimator (`verify_frontier3_structural_estimator.py`).

### Formal Verification (Lean 4.34.1)

The [Lean 4 audit receipt](research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json) and [AxiomAudit_Extensions.lean](research_extension/current_manuscript_lean_20261008/AxiomAudit_Extensions.lean) verify **1,754 named zero-`sorry` declarations** across **198 `CurrentProofs/` modules** (zero `admit`, zero `native_decide`, standard classical axioms `[propext, Classical.choice, Quot.sound]` only):
- **1,489** static-regime declarations (89/89 ledger entries, `Paper1PartialClosures.lean`, 49 interval-arithmetic enclosures, and 27 executable rational decision-checker certificates);
- **55** Section 6 / CARA / strip-corner declarations (`Paper1AdaptiveAI_{Core,Dynamics,Lyapunov,JuryAndLimits}.lean`, `Paper1CARAAndStrip.lean`);
- **210** extension, analytic-limit, unified-equilibrium, continuum master-equation, optimal-mechanism, identifiability, and deep Mathlib foundation declarations across **34 modules** (including `LQG_Dynamic_REE_Theorems.lean`, `UnifiedCARAAdaptiveEquilibrium.lean`, `MasterEquationFlashCrash.lean`, `OptimalSupervisoryMechanism.lean`, `FundingFoldMonotonicity.lean`, `TwoStageIdentifiability.lean`, `BenchmarkCertificateChecker.lean`, `EndogenousKKTVaR.lean`, `InfiniteHorizonCarry.lean`, `CrossVenueMigration.lean`, `InternalNetting.lean`, and `SocialWelfareFrontier.lean`).

In total the receipt lists 1754 named theorems. In the baseline coverage matrix ([COVERAGE.md](COVERAGE.md)), 76 environments are mapped across Papers 1 and 2 (30 `full`, 27 `conditional`, and 19 `arithmetic`).

See Main Section 8.1 and Online Supplement Section S31 for the full theorem-to-declaration audit mapping.

## Replication

```bash
git clone --depth 1 https://github.com/Pratikn03/Fianince.git machine-markets
cd machine-markets
python3 -m venv .venv-paper1 && source .venv-paper1/bin/activate
pip install -r research_extension/paper1_publication_revision/requirements-validation.txt

# 1. Master JSON-to-LaTeX number & byte-parity audit (465/465 checks)
python elevated_adaptive_ai/scripts/theory_probes/master_repro_audit.py

# 2. Unified One-Model Equilibrium (SymPy + coupled CARA-adaptive ODE)
python elevated_adaptive_ai/scripts/theory_probes/verify_unified_cara_adaptive_ode.py

# 3. Core theory, simulation & proof-gap tests
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
pytest -q research_extension/paper1_publication_revision/validation/test_revision.py \
          research_extension/paper1_publication_revision/validation/test_incoming.py
```

## Related Working Paper

- **Paper 2:** *From Human Markets to Machine Markets: Transient Amplification, an Exact Depth Condition, and a Maximal Pre-Trade Guard* ([PDF](ceiling_suite/paper2/paper2.pdf)).
