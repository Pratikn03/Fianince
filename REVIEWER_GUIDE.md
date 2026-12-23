# Paper 1 Reviewer Guide

- **Title:** *What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design*
- **Authors:** Mansi Bhavsar, Pratik Niroula, and Prashant Niroula
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`, `elevated_adaptive_ai/tex/`, and `elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/`)
- `Paper1_Elevated_Adaptive_AI_Main.pdf` (**32 pages**): Main manuscript (Sections 1–5: introduction with Theorems A, B and C; distribution-free bounds for certifiable market design, including the netting atom, audits and merging; what prices reveal about active strategies with and without a kink; an illustrative simulation and exploratory evidence; conclusion and limitations, with the Lean 4 scope in Section 5.1).
- `Paper1_Elevated_Adaptive_AI_Online_Supplement.pdf` (**205 pages**): Online Supplement (Sections S1–S14, Tables S1–S27, Figures S1–S3; proofs of the main results, results moved from the main text in Section S9, limits and extensions beyond entry at the margin in Section S11, what a kink does to a bound on pricing errors in Section S12, charges of any shape on net flow under a cap on the rate in Section S14, the Lean 4 audit in Table S7, the statement-to-code map in Table S8, and the public-data tests).
- `Paper1_Elevated_Adaptive_AI_Technical_Appendix.pdf` (**373 pages**): Technical Appendix (Sections T1–T12, Tables T1–T8, Figures T1–T3; parametric results: dealer equilibrium, repricing, the cost of composition beyond exponential memory, welfare, exploring learners, and Kyle–Nash equilibria).
- `Paper1_Repository_Technical_Companion.pdf` (**74 pages**): Repository Technical Companion (Sections C1–C17, Tables C1–C20, Figures C1–C2, extended numerical, microstructure, and historical robustness tables).
- Double-blind TeX sources: `Paper1_Elevated_Adaptive_AI_Main_Blind.tex`, `Paper1_Elevated_Adaptive_AI_Online_Supplement_Blind.tex` and `Paper1_Elevated_Adaptive_AI_Technical_Appendix_Blind.tex` (`Main_BLIND.tex` and `Supp_BLIND.tex` are copies of the first two). The `*_v35_BLIND.tex`, `*_v39_BLIND.tex` and `Companion_BLIND.tex` files are earlier versions.

## Formal Verification Scope
- Current bundles: `lean_proofs/` (38 modules, 302 public theorems, 27 private helpers) and the Mathlib bundle `v38_empirical_staging/lean_verification/` (122 modules, 3,190 public theorems; its 71 `V77_` modules, with 2,548 declarations, cover results of the current paper; `V77_COVERAGE_MAP.md` lists what is checked in full, in part and not at all). The projects below formalize earlier versions of the paper; their section and theorem numbers refer to those versions.
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,754** named zero-`sorry` declarations across **198 `CurrentProofs/` modules** (zero `admit`, zero `native_decide`, standard classical axioms `[propext, Classical.choice, Quot.sound]` only): **1,489** static-regime declarations, **55** Section 6 / CARA / strip-corner declarations, and **210** audited extension, unified-equilibrium, continuum master-equation, optimal-mechanism, identifiability, and deep Mathlib foundation declarations across **34 modules** in `AxiomAudit_Extensions.lean` (including `LQG_Dynamic_REE_Theorems.lean`, `UnifiedCARAAdaptiveEquilibrium.lean`, `MasterEquationFlashCrash.lean`, `OptimalSupervisoryMechanism.lean`, `FundingFoldMonotonicity.lean`, `TwoStageIdentifiability.lean`, `BenchmarkCertificateChecker.lean`, `EndogenousKKTVaR.lean`, `InfiniteHorizonCarry.lean`, `CrossVenueMigration.lean`, `InternalNetting.lean`, and `SocialWelfareFrontier.lean`).
- Companion revision modules (`PublicationRevision35`–`103`) cover general finite positive Borel/Radon measures, unconditional expected $L^1$ minimax risk, infinite-series duality (`eq:exactdual`), conformal harmonic measure / Kakutani's identity, and stochastic-clock batch restoration (`Section S18`).

## Replication Commands
```bash
# Numerical checks of the current paper (the CI list is in .github/workflows/ci_verify.yml)
python scripts/check_main_theorems.py
python scripts/check_worked_example.py
python scripts/check_billing_unit_rate.py
# Checks of earlier versions
python elevated_adaptive_ai/scripts/theory_probes/verify_unified_cara_adaptive_ode.py
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
python research_extension/current_manuscript_lean_20261008/verify_formalization.py
```
