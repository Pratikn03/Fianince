# Reproducing the Paper 1 checks

All commands run from the root of a fresh checkout. No path outside the checkout is needed.
The same steps run on a clean Ubuntu machine in [`.github/workflows/ci.yml`](../.github/workflows/ci.yml); if this page
and the workflow disagree, the workflow is right. Some steps rewrite tracked files, so use a checkout you can discard.

| Step | Needs | Market data needed |
| --- | --- | --- |
| 1 Lean proofs | Elan, network for the first build | no |
| 2 Numerical certificates | Python 3.13, `python-flint==0.9.0` | no |
| 3 Build the papers and run the audit | Python 3.13, `pypdf`, TeX Live, Poppler | no |
| 4 Number checks | Python 3.13 | no: they compare the text with saved results |
| 5 Plan tests | Python 3.13, `numpy`, `scipy`, `statsmodels==0.15.0` | no |
| 6 Information ratio with AR(2) errors | Python 3.13, `numpy`, `scipy` | no: it reads saved estimates |

Versions are pinned by `research_extension/current_manuscript_lean_20261008/lean-toolchain` and `lake-manifest.json`
(Lean 4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) and by
`research_extension/paper1_publication_revision/requirements-validation.txt`.

## Set up

```bash
python3.13 -m venv .venv-paper1
source .venv-paper1/bin/activate
python -m pip install -r research_extension/paper1_publication_revision/requirements-validation.txt
python -m pip install pypdf python-flint==0.9.0 statsmodels==0.15.0
```

On Ubuntu the papers also need `texlive-latex-base texlive-latex-recommended texlive-latex-extra
texlive-fonts-recommended lmodern poppler-utils`.

## 1. Lean proofs

```bash
(cd research_extension/current_manuscript_lean_20261008 && lake exe cache get && lake build && python verify_formalization.py)
(cd lean_proofs && lake build && lake env lean AxiomAudit.lean)
```

The revision files (`PublicationRevision27` to `80`), their axiom receipts, the closure audit and the audit of
Theorem 7.4 are compiled in dependency order by the first job of the workflow. A successful build shows that the formal
statements are proved, not that they say what the paper says; `PublicationRevisionTheorem74Audit_CORRESPONDENCE.md` lists
the differences for Theorem 7.4.

## 2. Numerical certificates

```bash
python ceiling_suite/p1_theory/certify_numerics_1202.py
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
```

## 3. Papers and audit

```bash
(cd ceiling_suite/papers/paper1_jedc_short && python make_short.py && python build_short.py && python test_jedc_audit_runner.py)
```

## 4. Number checks

```bash
(cd ceiling_suite/papers/paper1_jedc_short && python verify_taiwan_numbers.py && python verify_gmx_numbers.py)
```

These checks trace printed numbers to saved results. They do not rebuild the results from raw data.

## 5. Plan tests

```bash
(cd ceiling_suite/papers/paper1_jedc_short && PLAN_TESTS_CI=1 python master_1204_tests.py --expect master_1204_expected.json)
```

The run succeeds when every status equals the recorded one. Recorded scientific failures stay failures: T5.1 and T11.3
are recorded as `FAIL`, T5.2 as 6 of 32 intervals steeper than the exponent, T12.1 as not run and T12.2 as a disclosed
exception. Without `PLAN_TESTS_CI=1` the tests also compile Lean statements and need `LEAN_OLEAN`, the folder of compiled
revision files; `SCIPY_PYTHON` selects another interpreter with SciPy.

## 6. Information ratio with AR(2) rule errors

```bash
python ceiling_suite/p1_empirics/p1_ar2_ratio_1211.py --check
```

## What cannot be reproduced from the checkout

- **Raw Taiwan Stock Exchange files** (daily `T86`, `MI_INDEX`, `TWT49U`, `FMTQIK`) are not redistributed. The scripts
  that read them take the folder from `P1T_RAW_DIR`.
- **The holdout and the prospective tests H1 and P1H** are governed by their own registered rules. Nothing on this page
  opens them, and no general test command should.
- **`verify_episode_sources.py`** downloads official reports; some hosts refuse automated requests.

## The other files in this folder

The reports, the gap register and `MANIFEST.sha256` describe the closure snapshot of 9 December 2026 (two authors, main
text of 33 pages). They are kept as a record of that snapshot. Later files differ from its checksums by design; the
current PDFs are described in `FINAL_BUILD_RECEIPT.json`, and later changes in
`ceiling_suite/papers/paper1_jedc_short/REVISION_LOG.md`.
