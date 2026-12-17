# Paper 1 Reviewer Guide

- **Title:** *Uniform Cuts, Targeted Halts, and Adaptive AI Collapse: What Public Prices Identify under Static and Learning Feedback Trading*
- **Authors:** Pratik Niroula, Prashant Niroula, and Sujan Khatiwada
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`)
- `Paper1_JEDC_main.pdf` (**52 pages**): Main manuscript (Sections 1–9, including Section 6 adaptive-AI extension and Section 8 machine-checked verification).
- `Paper1_JEDC_online_supplement.pdf` (**133 pages**): Self-contained Online Supplement with full proofs, extensions, bounded-order/non-oracle robustness (Sections S29–S30), empirical diagnostics, and the Lean 4 theorem-to-declaration audit table (Section S31).

## Formal Verification Scope
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,532** core named declarations (`4,284` scanned constants, including 42 Section 6 adaptive-AI declarations in `Paper1AdaptiveAI_Core.lean`, `Paper1AdaptiveAI_Dynamics.lean`, `Paper1AdaptiveAI_Lyapunov.lean`, and `Paper1AdaptiveAI_JuryAndLimits.lean`, plus 12 partial-closure theorems in `Paper1PartialClosures.lean`) verified with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]`.
- Companion revision modules (`PublicationRevision35`–`103`) cover general finite positive Borel/Radon measures, unconditional expected $L^1$ minimax risk, infinite-series duality (`eq:exactdual`), conformal harmonic measure / Kakutani's identity, and stochastic-clock batch restoration (`Section S18`).

## Replication Commands
```bash
(cd ceiling_suite/papers/paper1_jedc_short && python verify_taiwan_numbers.py)
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
python research_extension/current_manuscript_lean_20261008/verify_formalization.py
```
