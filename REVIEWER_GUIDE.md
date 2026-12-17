# Paper 1 Reviewer Guide

- **Title:** *Uniform Cuts, Targeted Halts: What Public Pricing Errors Identify under Feedback Trading*
- **Authors:** Pratik Niroula, Prashant Niroula, and Sujan Khatiwada
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`)
- `Paper1_JEDC_main.pdf` (**37 pages**): Main manuscript (Sections 1–9, 3 figures, 8 tables).
- `Paper1_JEDC_online_supplement.pdf` (**127 pages**): Self-contained Online Supplement with full proofs, extensions, empirical diagnostics, and the Lean 4 theorem-to-declaration audit table (Section S29).

## Formal Verification Scope
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,477** core named declarations (`4,114` project constants across `158` modules) verified with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]`.
- Finite-coefficient Sion duality is checked in Lean (`PublicationRevision68.lean`, `PublicationRevision69.lean`); infinite-series duality (`eq:exactdual`), complex-analytic steps (conformal-mapping bounds, Kakutani Brownian identity), and continuous-book batch restoration (`Section S18`) are proved on paper or remain open conjectures.

## Replication Commands
```bash
(cd ceiling_suite/papers/paper1_jedc_short && python verify_taiwan_numbers.py)
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
python research_extension/current_manuscript_lean_20261008/verify_formalization.py
```
