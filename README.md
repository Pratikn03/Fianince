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
| [Main Manuscript](pdf_delivered/Paper1_JEDC_main.pdf) | Model, kernel sufficiency, dealer equilibrium (including CARA return-EMA Proposition 3.6 and Theorem 6.9), minimax harmonic-measure rates, supervisory separation, return-feedback adaptive AI extension (Section 6), quantitative magnitudes, machine-checked verification (Section 8.1), and data-requirements diagnostics | 43 |
| [Online Supplement](pdf_delivered/Paper1_JEDC_online_supplement.pdf) | Complete proofs, equilibrium fragility, endogenous trading rules & real-world instruments, unknown dealer primitives, enforcement economics, bounded-order, linear-FTT & non-oracle robustness (Sections S29–S30), empirical diagnostics, Lean 4 audit table (Section S31), and deferred Section 6 / Prop. 3.6 / Prop. 5.6 proofs & supporting tables/figures (Sections S32–S33) | 142 |

### Data-Requirements Diagnostics

- **Taiwan Stock Exchange Daily Class Flows (Main Table 8):** Diagnostic exercise across 300 stocks (2013–2016; 270,060 stock-days) illustrating why 60-day price detrending induces mechanical persistence ($118/121 = 0.975$) and daily aggregation cannot bound intraday feedback loops. See `ceiling_suite/p1_empirics/`.
- **CFTC Futures & Binance Specification Checks (Online Supplement Table S9):** 8 of 19 self-registered checks pass; reported strictly as transparency diagnostics rather than structural tests.

### Formal Verification (Lean 4.34.1)

The [Lean 4 audit receipt](research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json) verifies **1544 named theorems** across `CurrentProofs` (`4,303` scanned constants, including 54 Section 6 / CARA / strip-corner declarations in `Paper1AdaptiveAI_Core.lean`, `Paper1AdaptiveAI_Dynamics.lean`, `Paper1AdaptiveAI_Lyapunov.lean`, `Paper1AdaptiveAI_JuryAndLimits.lean`, and `Paper1CARAAndStrip.lean`, plus 12 partial-closure theorems in `Paper1PartialClosures.lean`), with zero `sorry` placeholders and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). In the baseline coverage matrix ([COVERAGE.md](COVERAGE.md)), 76 environments are mapped across Papers 1 and 2 (30 `full`, 27 `conditional`, and 19 `arithmetic`). See Main Section 8 and Online Supplement Section S31 for the full theorem-to-declaration audit mapping.

## Replication

```bash
git clone --depth 1 https://github.com/Pratikn03/Fianince.git machine-markets
cd machine-markets
python3 -m venv .venv-paper1 && source .venv-paper1/bin/activate
pip install -r research_extension/paper1_publication_revision/requirements-validation.txt

# 1. Taiwan Stock Exchange diagnostics (Table 8)
(cd ceiling_suite/papers/paper1_jedc_short && python verify_taiwan_numbers.py)

# 2. Core theory, simulation & proof-gap tests
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
pytest -q research_extension/paper1_publication_revision/validation/test_revision.py \
          research_extension/paper1_publication_revision/validation/test_incoming.py
```

## Related Working Paper

- **Paper 2:** *From Human Markets to Machine Markets: Transient Amplification, an Exact Depth Condition, and a Maximal Pre-Trade Guard* ([PDF](ceiling_suite/paper2/paper2.pdf)).
