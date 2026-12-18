# Paper 1 Reviewer Guide

- **Title:** *What Public Prices Certify: Market-Wide Restrictions, Targeted Halts, and Adaptive Feedback*
- **Authors:** Pratik Niroula, Prashant Niroula, and Sujan Khatiwada
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/` and `elevated_adaptive_ai/submission_kit_qe_jedc/pdfs/`)
- `Paper1_JEDC_main.pdf` / `Paper1_Elevated_Adaptive_AI_Main.pdf` (**48 pages**): Main manuscript (Sections 1–8, including Proposition 3.6 & Theorem 6.9 CARA return-EMA equilibria, Section 6.6 Unified One-Model LQG-DREE / co-evolving CARA–adaptive equilibrium [Theorems 6.10–6.12], cross-venue diagnostics [Table 7, Figure 4], and Section 8.1 machine-checked verification).
- `Paper1_JEDC_online_supplement.pdf` / `Paper1_Elevated_Adaptive_AI_Online_Supplement.pdf` (**146 pages**): Self-contained Online Supplement with full proofs, extensions, bounded-order/linear-FTT/non-oracle robustness (Sections S29–S30), the Lean 4 theorem-to-declaration audit table (Section S31), deferred Section 6 / Prop. 3.6 / Prop. 5.6 proofs and supporting tables/figures (Sections S32–S33), and Tests 5–13 / Agents A–C summary (Section S34).
- `Main_BLIND.pdf` (**47 pages**) & `Supp_BLIND.pdf` (**146 pages**): Double-blind submission builds (0 blind leaks).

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
