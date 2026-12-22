# Paper 1 Reviewer Guide

- **Title:** *What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design*
- **Authors:** Mansi Bhavsar, Pratik Niroula, and Prashant Niroula
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`, `elevated_adaptive_ai/tex/`, and `elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/`)
- `Paper1_Elevated_Adaptive_AI_Main.pdf` (**43 pages**): Main manuscript (Sections 1–5: introduction; distribution-free bounds for certifiable market design, including the netting atom, audits and merging; what prices reveal about active strategies with and without a kink; an illustrative simulation and exploratory evidence; conclusion and limitations, with the Lean 4 scope in Section 5.1).
- `Paper1_Elevated_Adaptive_AI_Online_Supplement.pdf` (**216 pages**): Online Supplement (Sections S1–S15, Tables S1–S28, Figures S1–S4, full proofs, the Lean 4 audit in Table S10, the statement-to-code map in Table S11, and the public-data tests).
- `Paper1_Repository_Technical_Companion.pdf` (**72 pages**): Repository Technical Companion (Sections C1–C17.1, Tables C1–C20, Figures C1–C2, extended numerical, microstructure, and historical robustness tables).
- Double-blind TeX sources: `Paper1_Elevated_Adaptive_AI_Main_Blind.tex` and `Paper1_Elevated_Adaptive_AI_Online_Supplement_Blind.tex`. The `*_v39_BLIND.tex` and `*_BLIND.tex` files are earlier versions.

## Formal Verification Scope
- Current bundles: `lean_proofs/` (38 modules, 302 public theorems, 27 private helpers) and the Mathlib bundle `v38_empirical_staging/lean_verification/` (76 modules, 1,030 public theorems; its 25 `V77_` modules cover the billing-base results). The projects below formalize earlier versions of the paper; their section and theorem numbers refer to those versions.
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,754** named zero-`sorry` declarations across **198 `CurrentProofs/` modules** (zero `admit`, zero `native_decide`, standard classical axioms `[propext, Classical.choice, Quot.sound]` only): **1,489** static-regime declarations, **55** Section 6 / CARA / strip-corner declarations, and **210** audited extension, unified-equilibrium, continuum master-equation, optimal-mechanism, identifiability, and deep Mathlib foundation declarations across **34 modules** in `AxiomAudit_Extensions.lean` (including `LQG_Dynamic_REE_Theorems.lean`, `UnifiedCARAAdaptiveEquilibrium.lean`, `MasterEquationFlashCrash.lean`, `OptimalSupervisoryMechanism.lean`, `FundingFoldMonotonicity.lean`, `TwoStageIdentifiability.lean`, `BenchmarkCertificateChecker.lean`, `EndogenousKKTVaR.lean`, `InfiniteHorizonCarry.lean`, `CrossVenueMigration.lean`, `InternalNetting.lean`, and `SocialWelfareFrontier.lean`).
- Companion revision modules (`PublicationRevision35`–`103`) cover general finite positive Borel/Radon measures, unconditional expected $L^1$ minimax risk, infinite-series duality (`eq:exactdual`), conformal harmonic measure / Kakutani's identity, and stochastic-clock batch restoration (`Section S18`).

## Replication Commands
```bash
python elevated_adaptive_ai/scripts/theory_probes/master_repro_audit.py
python elevated_adaptive_ai/scripts/theory_probes/verify_unified_cara_adaptive_ode.py
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
python research_extension/current_manuscript_lean_20261008/verify_formalization.py
```
