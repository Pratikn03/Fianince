# Machine Markets

[![CI](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-315b84)](lean_proofs/lean_counts.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25492961-blue)](https://doi.org/10.5281/zenodo.25492961)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

**Which fee rules can a supervisor certify from public prices alone?** Dormant trading strategies and internal netting leave the public tape unchanged. Under stated richness conditions, no smooth fee with zero slope at zero can be certified to keep dormant strategies asleep, and for spread twins a fee netted at the firm keeps only the netting-atom share of its kink. A gross kink charged on billing units that do not commingle strategies keeps dormant strategies asleep up to a posited profit bound. Varying the rate of the same kink reveals the number and sizes of the active units, but not the dormant ones. See the main manuscript for the full results, proofs (with Lean 4 checks of their algebraic and measure-theoretic cores), and empirical checks.

[Read Main Manuscript (v77)](pdf_delivered/What_Public_Prices_Certify_v77_Main.pdf) · [Read Online Supplement (v77)](pdf_delivered/What_Public_Prices_Certify_v77_Online_Supplement.pdf) · [Zenodo Archive (DOI: 10.5281/zenodo.25492961)](https://doi.org/10.5281/zenodo.25492961) · [Reproduce Results](#replication) · [Cite](CITATION.cff)

## Paper 1 · What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design (`v77`)

Mansi Bhavsar, Pratik Niroula, and Prashant Niroula (December 2026)

| Document | Contents | Pages |
| --- | --- | ---: |
| [Main Manuscript (`v77`)](pdf_delivered/What_Public_Prices_Certify_v77_Main.pdf) | Public-price equivalence and invisibility, the billing-base rule (a gross kink locks dormant strategies and fee sweeps reveal active ones), the netting atom, audits and merging, identification limits from prices, a rebuilt 200-seed simulation with frozen specification, and real-data tests reported with their verdicts | 43 |
| [Online Supplement (`v77`)](pdf_delivered/What_Public_Prices_Certify_v77_Online_Supplement.pdf) | Complete proofs, restored and corrected side results, recomputed numerical tables, the account-level netting measurement, the electricity-market billing-base test, the Tick Size Pilot, Uniswap and transaction-tax checks, and the Lean 4 audit table | 215 |
| [Double-Blind Main (`v77`)](pdf_delivered/What_Public_Prices_Certify_v77_Main_Blind.pdf) · [Double-Blind Supplement (`v77`)](pdf_delivered/What_Public_Prices_Certify_v77_Online_Supplement_Blind.pdf) | Anonymized SIFIN submission builds (zero blind leaks verified via `pdftotext`) | 43 / 215 |

### Empirical Diagnostics & Theory Stress-Tests

- **Cross-Venue & U.S. ETF–NAV Public-Data Diagnostics:** Diagnostic suite (`elevated_adaptive_ai/scripts/crypto_causal/` & `test_s4_etf_nav_funding.py`) spanning ProShares U.S. credit/Treasury/equity ETFs (`UJB`, `IGHG`, `SQQQ`, `UBT`; `LQD`/`HYG`), intraday index-futures bases (`SPY/ES=F`, `QQQ/NQ=F`), FRED VIX/SOFR–IORB funding spreads, Arbitrum Timeboost, dYdX v4 CLOB vs. Uniswap v3 AMM, GMX v2, and the 2016 SEC Tick Size Pilot, plus a historical TWSE measurement (`2013–2016`, `ceiling_suite/p1_empirics/`) and registered CFTC, Binance and Kraken tests with mixed results (19 of 39 tested hypotheses passed; `ceiling_suite/p11res/results/`, `thesis/evidence/`, `ceiling_suite/p1_oct/results/`).
- **`CertifyBench` v1.0 Open Benchmark Suite (`certifybench/`):** Pip-installable reproducible evaluation suite (`B1` static separation & Fisher collapse, `B2` 100-grid continuum PDE & VaR fold, `B3` Huber-$L_1$ vs. smooth-tax mechanism leaderboard, `B4` SEC CAT, ETF–NAV & GMX v2 structural bridges).
- **Theory Stress-Tests, Unified One-Model Equilibrium & Frontiers 1–3 (`elevated_adaptive_ai/scripts/theory_probes/`):** Two-period CARA inventory carry & VaR margin fold collapse (`thm69_multiperiod_probe.py`), square-root impact & volatility targeting (`sec6_sqrt_impact_voltarget.py`), holding-targeter boundary (`sec3_holding_target_boundary.py`), Rational Kalman + VaR $K=2$ Jury sweep (`verify_rational_kalman_var_k2.py`), Unified Co-Evolving CARA–Adaptive ODE (`verify_unified_cara_adaptive_ode.py`), **Frontier 1** 100-grid Continuum Master-Equation Flash-Crash PDE (`verify_frontier1_master_equation.py`), **Frontier 2** numerical comparison of Huber-$L_1$, linear and quadratic fees (`verify_frontier2_optimal_mechanism.py`), and **Frontier 3** Two-Stage Structural Whittle-GMM / Kalman Estimator (`verify_frontier3_structural_estimator.py`).

### Formal Verification (Lean 4.34.1)

The [Lean 4 counts manifest](lean_proofs/lean_counts.json) and [formal verification receipt](formal_verification_receipt.json) record the unified verified Lean 4.34.1 build (`cd lean_proofs && lake build`):
- **38 compiled modules**, **302 public theorems** (**+27 private helpers**, **160 definitions**), **0 `sorry`**, **0 `admit`**, **0 `axiom`**, and **0 `native_decide`** (standard classical axioms `[propext, Classical.choice, Quot.sound]` only).

These modules check rational-arithmetic cores. The limit and one-sided-derivative arguments of Section 2 are checked with Mathlib in `v38_empirical_staging/lean_verification` (76 modules, 1,030 public theorems; the 25 `V77_` modules formalize the billing-base results of the current main text).

In the legacy baseline coverage matrix ([COVERAGE.md](COVERAGE.md); `research_extension/current_manuscript_lean_20261008/`), the archive lists 1754 named theorems across 76 environments (30 `full`, 27 `conditional`, and 19 `arithmetic`).

See Main Section 5.1 and Online Supplement Table S11 for the Lean 4 theorem-to-declaration mapping.

## Replication

```bash
git clone --depth 1 https://github.com/Pratikn03/Fianince.git machine-markets
cd machine-markets
python3 -m venv .venv-paper1 && source .venv-paper1/bin/activate
pip install -r research_extension/paper1_publication_revision/requirements-validation.txt

# 1. Verify Lean 4.34.1 formal proofs (38 modules, 302 public theorems, 0 sorry)
(cd lean_proofs && lake build)

# 2. Simulation of Main Section 4 (200 seeds; protocol in scripts/frozen_benchmark_v2/SPEC.md)
python -I scripts/frozen_benchmark_v2/run.py

# 3. Core theory, simulation & proof-gap tests
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
pytest -q research_extension/paper1_publication_revision/validation/test_revision.py \
          research_extension/paper1_publication_revision/validation/test_incoming.py
```

## Related Working Paper

- **Paper 2:** *From Human Markets to Machine Markets: Transient Amplification, an Exact Depth Condition, and a Maximal Pre-Trade Guard* ([PDF](ceiling_suite/paper2/paper2.pdf)).
