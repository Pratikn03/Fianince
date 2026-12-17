# Paper 1 — Updated JEDC research package (v2)

**Start with `REVISION_PLAN.pdf` and `AGENT_PROMPT.md`.** This replaces the earlier broad revision plan. No weekly schedule. Existing code must be reused; only evidence-backed gaps trigger new work.

Inspected baseline: `Pratikn03/Fianince`, main, `dd6ce54a347fef6eb273f4e891352928515e1f7b` (December 7, 2026). The full tree had 9,653 tracked blobs. The revision log describes a 40-page main manuscript, 99-page online supplement and 88-page technical appendix. These are reported page counts, not a new PDF byte comparison. The included 117-page PDF is the **historical user-uploaded reference**, not the latest GitHub PDF. Do not substitute it for current sources.

## Files
- `REVISION_PLAN.pdf`, `.tex`, `.md`: updated phase gates and manuscript architecture.
- `AGENT_PROMPT.md`: copy-ready agent instructions; `validation/THEOREM_74_REPAIR.md`: precise proposed lower-bound repair and remaining proof obligations.
- `validation/SCIENTIFIC_VALIDATION.md`, `validation/independent_checks.py`, `validation/independent_results.json`: separate limited numerical/algebraic checks and their actual receipt.
- `registers/GAP_REGISTER.csv`, `CODE_INVENTORY.csv`, `RESULT_REGISTER.csv`, `THEOREM_AUDIT.csv`, `PHASE_GATE_REGISTER.csv`, and release checklist: scope-aware tracking.
- `protocols/`: targeted computational and empirical protocols; no sealed outcomes included or accessed.
- `manuscript/`: updated structural starters only, never submit as research articles. Edit real repository sources.
- `figures/`: planning figures and labeled reported/illustrative quantities, with generation scripts.
- `baseline/`: immutable historical upload.

## Commands
```sh
python3 scripts/verify_baseline.py
python3 validation/independent_checks.py --output /tmp/paper1_checks.json
python3 scripts/make_figures.py
python3 scripts/make_audit_figure.py
pdflatex -interaction=nonstopmode -halt-on-error REVISION_PLAN.tex
pdflatex -interaction=nonstopmode -halt-on-error REVISION_PLAN.tex
```
Dependencies for checks: Python, NumPy, SciPy, mpmath; figures: matplotlib. Verify latest source hashes, approval and toolchain before actual repository execution. Exact JEDC rules are not confirmed. No repository modified, no empirical result invented, no independent human peer review claimed. This package supplies a limited separate implementation and a repair blueprint, not a certificate of the full paper.
