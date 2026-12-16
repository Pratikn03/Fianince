# Paper 1 Reviewer Guide

- **Title:** *When Can Prices Guide Trading Restrictions?*
- **Authors:** Pratik Niroula, Prashant Niroula, Sujan Khatiwada
- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (pinned in `research_extension/current_manuscript_lean_20261008/lean-toolchain`)
- **CI Workflow:** `.github/workflows/ci.yml`

## Delivered PDFs (`pdf_delivered/`)
- `Paper1_JEDC_main.pdf` (36 pages): Main manuscript (Sections 1–11, including Route 2 ETF/LETF application and model-boundary glossary).
- `Paper1_JEDC_online_supplement.pdf` (129 pages): Online Supplement (including repaired Result S24.1 witness `Q_B = 1/5 \delta_{9/50} + 4/5 \delta_{41/200}`).
- `Paper1_Technical_Appendix.pdf` (105 pages): Technical Appendix.
- `Paper1_SSRN.pdf` (270 pages): Combined working paper.
- `Paper1_JEDC_anonymous_submission.pdf` (94 pages): Anonymous JEDC referee submission.
- `Paper1_Lean_Statements.pdf` (166 pages): Printed Lean statements for comparison.

## Formal Verification Scope (`full_manuscript_formalization_complete = false`)
- `CurrentProofs` (`research_extension/current_manuscript_lean_20261008/`): **1,477** named mathematical declarations verified with `-DwarningAsError=true` and standard axioms `[propext, Classical.choice, Quot.sound]`.
- `PublicationRevision97`–`103` (`research_extension/paper1_publication_revision/`): **254** additional Lean 4 theorems covering Workstreams T1–T4 (non-vacuity witnesses, 6-regime global frontier, economic relaxations, Radon/mollifier/Carathéodory, end-to-end sub-exponential risk) and Conjecture T7.2 (`PublicationRevision103_BatchRestoration.lean`: stochastic-clock restoration + wall-clock decay counterexample).
- `validation/paper1/lean_full/ledger.py`: **89/89** non-conjecture ledger items `PROVED` (`12/12` main, `43/43` supplement, `28/28` appendix, `6/6` outside-numbering; `0 PARTIAL`).
- **Remaining paper-only / external items:** `hSpijker` external constant in `PublicationRevision97`, 1,800-interval numerical sweep, Kakutani identity, and ball-arithmetic tables.

## Replication Commands
```bash
.venv/bin/python research_extension/current_manuscript_lean_20261008/verify_formalization.py
.venv/bin/python validation/paper1/lean_full/ledger.py
.venv/bin/python validation/paper1/test_workstreams_t1_t4.py --lean
.venv/bin/python ceiling_suite/p1_etf_route2/test_route2.py
.venv/bin/python ceiling_suite/papers/paper1_jedc_short/test_jedc_audit_runner.py
```
