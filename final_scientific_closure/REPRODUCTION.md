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
| 7 Value of a record and the matched comparison | Python 3.13 | no: they compare the text with saved results |
| 8 GMX checks of 12 December 2026 | Python 3.13, `numpy`, `scipy`, `pandas`, `matplotlib` | no: the archived on-chain records are in the checkout |
| 9 Taiwan checks of 12 December 2026 | the same, and the development files 2013-2016 | yes (`P1T_RAW_DIR`) |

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

The revision files (`PublicationRevision27` to `81`), their axiom receipts, the closure audit and the audit of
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

## 7. Value of a record and the matched comparison

```bash
python validation/paper1/decision_revision/check_revision.py
python validation/paper1/decision_revision/fee_curve.py --check
python validation/paper1/decision_revision/check_print.py
cd validation/paper1/decision_revision
python purchase.py --check && python same_history.py --check && python targets_and_roots.py --check
OPENBLAS_NUM_THREADS=1 python deferral.py --check --replay 3
python deferral_designs.py --check
python test_corruption.py
```

`deferral.py` without options simulates all 4,800 records again (about a minute). The returns estimator with a computable lag
depth is `ceiling_suite/p1_theory/feasible_lag_choice_1212.py`: `--depths` prints the depths at once, the full run takes about
half an hour and must reproduce the saved oracle estimates exactly.

## 8. GMX checks of 12 December 2026

```bash
python exploratory_dex_shock/run_full_gmx_study.py
python exploratory_dex_shock/gmx_robustness_1212.py
python exploratory_dex_shock/gmx_round15_1212.py
```

These rewrite the result files. Every value should agree with the saved one except the last printed digit of a few
floating-point numbers (15 of 2,074 values in the 17-market file on the machine used on 12 December).

## 9. Taiwan checks of 12 December 2026

```bash
P1T_RAW_DIR=<folder> python ceiling_suite/p1_empirics/p1_dev_robustness_1212.py
P1T_RAW_DIR=<folder> python ceiling_suite/p1_empirics/p1_dev_robustness_r15_1212.py
```

Both read the development period 2013-2016 only and stop if a later file is in the list.

## 10. Second checkout and archive

```bash
git clone . ../paper1-second && (cd ../paper1-second/ceiling_suite/papers/paper1_jedc_short && python make_short.py && python build_short.py)
python validation/paper1/compare_builds.py ../paper1-second
python ceiling_suite/papers/paper1_jedc_short/make_archive_1129.py paper1_archive.zip
python ceiling_suite/papers/paper1_jedc_short/make_archive_1129.py --verify paper1_archive.zip
```

The comparison needs `pypdf` and Poppler. Two builds of the same commit have different bytes (build times) and must have the same text.

## Environments

The environment to use is the one pinned in `requirements-validation.txt` with Python 3.13; the workflow uses it.
Earlier files were written with other versions, which `FINAL_BUILD_RECEIPT.json` records for the paired simulation
(Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, pandas 2.2.3). `check_print.py` and the two number checks compare the
printed values with the saved files, so they do not depend on those versions.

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
