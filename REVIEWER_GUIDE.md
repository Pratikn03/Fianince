# Paper 1 Reviewer Guide

- **Title:** *What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design*
- **Authors:** Pratik Niroula, Prashant Niroula, and Sujan Khatiwada
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`, `elevated_adaptive_ai/tex/`, and `elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/`)
- `Paper1_Elevated_Adaptive_AI_Main.pdf` (**49 pages**): Main manuscript (Sections 1–8, including the three-equation merged-measure model, the netting atom & Huber-$L_1$ fee design, Proposition 3.6 & Theorem 6.9 CARA return-EMA equilibria, Section 6.6 Unified LQG-DREE / co-evolving CARA–adaptive equilibrium, empirical diagnostics, and Section 8.1 machine-checked verification).
- `Paper1_Elevated_Adaptive_AI_Online_Supplement.pdf` (**159 pages**): Self-contained Online Supplement (Sections S1–S22, Tables S1–S25, Figures S1–S13, full proofs, Lean 4 theorem-to-declaration audit Table S10, and Tests S4 / 5–13 / Agents A–C summaries).
- `Paper1_Repository_Technical_Companion.pdf` (**72 pages**): Repository Technical Companion (Sections C1–C17.1, Tables C1–C20, Figures C1–C2, extended numerical, microstructure, and historical robustness tables).
- Double-blind TeX sources (`Main_v39_BLIND.tex`, `Supp_v39_BLIND.tex`, `Companion_v39_BLIND.tex` and `Main_BLIND.tex`, `Supp_BLIND.tex`, `Companion_BLIND.tex`): 0 blind leaks verified.

## Formal Verification Scope
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,754** named zero-`sorry` declarations across **198 `CurrentProofs/` modules** (zero `admit`, zero `native_decide`, standard classical axioms `[propext, Classical.choice, Quot.sound]` only): **1,489** static-regime declarations, **55** Section 6 / CARA / strip-corner declarations, and **210** audited extension, unified-equilibrium, continuum master-equation, optimal-mechanism, identifiability, and deep Mathlib foundation declarations across **34 modules** in `AxiomAudit_Extensions.lean` (including `LQG_Dynamic_REE_Theorems.lean`, `UnifiedCARAAdaptiveEquilibrium.lean`, `MasterEquationFlashCrash.lean`, `OptimalSupervisoryMechanism.lean`, `FundingFoldMonotonicity.lean`, `TwoStageIdentifiability.lean`, `BenchmarkCertificateChecker.lean`, `EndogenousKKTVaR.lean`, `InfiniteHorizonCarry.lean`, `CrossVenueMigration.lean`, `InternalNetting.lean`, and `SocialWelfareFrontier.lean`).
- Companion revision modules (`PublicationRevision35`–`103`) cover general finite positive Borel/Radon measures, unconditional expected $L^1$ minimax risk, infinite-series duality (`eq:exactdual`), conformal harmonic measure / Kakutani's identity, and stochastic-clock batch restoration (`Section S18`).

## Replication Commands
```bash
python elevated_adaptive_ai/scripts/theory_probes/master_repro_audit.py
python elevated_adaptive_ai/scripts/theory_probes/verify_unified_cara_adaptive_ode.py
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
python research_extension/current_manuscript_lean_20261008/verify_formalization.py
```
