# Reproduction Instructions (Clean Environment)

**Worktree:** `/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree` (`branch: paper1-jedc-revision-v2`)  
**Required Toolchains:**
- Lean `v4.34.1` via `elan` (`research_extension/current_manuscript_lean_20261008/lean-toolchain`) + Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`
- Python `3.12+` virtualenv (`.venv`) + Python `3.13` with `numpy`, `scipy`, `statsmodels` (`SCIPY_PYTHON=/opt/anaconda3/bin/python`) for `p1_stationarity_checks`
- `uv` (`--isolated --no-project --python 3.13 --with python-flint==0.9.0`) for 200-bit Arb interval certification (`certify_numerics_1202.py`)
- TeX Live (`pdflatex`) & Poppler (`pdfinfo`, `pdftoppm`) on `PATH` (e.g., `/opt/homebrew/bin`)

> **Important Note on `.venv`:** Never invoke bare `uv run` inside the repository root without `--no-project`, as `uv` syncs to `pyproject.toml` and removes extra empirical dependencies. Always invoke `.venv/bin/python` or `uv run --isolated --no-project ...`.

---

## 1. Lean 4 Clean DAG Build & Axiom Audits

```bash
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
WT=/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree
PUB="$WT/research_extension/paper1_publication_revision"
LAKE=/Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/current_manuscript_lean_20261008

# 1a. Baseline CurrentProofs (1,454 theorems) & lean_proofs (439 theorems)
(cd "$WT/lean_proofs" && lake build && lake env lean AxiomAudit.lean)
(cd "$WT/research_extension/current_manuscript_lean_20261008" && python3 verify_formalization.py)

# 1b. Clean DAG Build + Rev 27-34 + Rev 80 + Theorem74Audit + ClosureAudit (-DwarningAsError=true)
# (Or run pytest tests/test_theorem_code_bridge.py when idle)
```

---

## 2. Numerical Certification & Computational Experiments

```bash
WT=/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree
PY=/Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin/python

# 2a. 200-bit Arb Interval Certification (python-flint==0.9.0)
uv run --isolated --no-project --python 3.13 --with python-flint==0.9.0 \
  python3 "$WT/ceiling_suite/p1_theory/certify_numerics_1202.py" --reproduce

# 2b. Theory Scripts & Robustness Audits
(cd "$WT/ceiling_suite/p1_theory" && \
  /opt/anaconda3/bin/python test_four_proof_gaps.py && \
  "$PY" heterogeneous_impact_check.py --reproduce /tmp/het_repro.json && \
  "$PY" temporal_aggregation_check.py --reproduce /tmp/temp_agg_repro.json && \
  "$PY" endogenous_supervisor_check.py && \
  "$PY" enforcement_check.py --reproduce /tmp/enforcement_repro.json && \
  /opt/anaconda3/bin/python stage2_independent_repro_audit.py)
```

---

## 3. Empirical Integrity & Suite Tests

```bash
WT=/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree
PY=/Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin/python

# 3a. Empirical unit tests + Korea design tests + Margin Monitor
(cd "$WT/ceiling_suite/p1_empirics" && "$PY" -m pytest -q)
(cd "$WT/ceiling_suite/p1_empirics/p1ks" && "$PY" test_p1ks_dev.py && "$PY" test_p1ks_power.py)
(cd "$WT/margin_monitor" && "$PY" -m pytest -q tests/test_core.py)

# 3b. Manuscript build + Master Verification (T1.1 - T13.1 + 83 Audit Checks + Taiwan Numbers)
export PATH="/opt/homebrew/bin:$PATH"
(cd "$WT/ceiling_suite/papers/paper1_jedc_short" && \
  "$PY" make_fig1_jedc.py && \
  "$PY" make_short.py && \
  "$PY" build_short.py && \
  SCIPY_PYTHON=/opt/anaconda3/bin/python "$PY" master_1204_tests.py --expect master_1204_expected.json && \
  "$PY" verify_taiwan_numbers.py && \
  "$PY" test_jedc_audit_runner.py)
```

---

## 4. Checksum Verification

```bash
cd "$WT/final_scientific_closure" && shasum -a 256 -c MANIFEST.sha256
```
