# Machine Markets

[![CI](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Pratikn03/Fianince/actions/workflows/ci.yml)
[![Lean 4.34.1](https://img.shields.io/badge/Lean-4.34.1-315b84)](research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

**What can a supervisor learn from prices alone?** Two groups of algorithms can generate the same market response while contributing very different shares of the feedback. A supervisor may therefore have enough information to evaluate a market-wide restriction while still lacking the evidence to target a particular group.

[Read Paper 1](pdf_delivered/Paper1_JEDC_main.pdf) · [Read Paper 2](ceiling_suite/paper2/paper2.pdf) · [Explore the evidence](#empirical-evidence) · [Reproduce the checks](#replication) · [Cite the project](CITATION.cff)

## Paper 1 · When Can Prices Guide Trading Restrictions?

Pratik Niroula, Prashant Niroula and Sujan Khatiwada

The paper compares what prices, verified trader records and policy pilots reveal about heterogeneous trading algorithms. Under the model assumptions, distinguishing groups becomes harder as their trading memories converge. Section 7.8 values a verified report for a supervisor that keeps the price record: in the example two reports are worth a fee when read together with prices and nothing without them. See the [change register](validation/paper1/revision_plan_1212/README.md) and the [earlier revision evidence](validation/paper1/decision_revision/README.md).

| Reading path | Contents | Pages |
| --- | --- | ---: |
| [Main manuscript](pdf_delivered/Paper1_JEDC_main.pdf) | Model, results and empirical applications | 36 |
| [Online supplement](pdf_delivered/Paper1_JEDC_online_supplement.pdf) | Supporting proofs and extensions | 129 |
| [Technical appendix](pdf_delivered/Paper1_Technical_Appendix.pdf) | Additional derivations and empirical details | 105 |
| [Full working paper](pdf_delivered/Paper1_SSRN.pdf) | Main manuscript, supplement and appendix | 270 |
| [Lean statements](pdf_delivered/Paper1_Lean_Statements.pdf) | Formal statements for comparison with the paper | 166 |

Physical page counts follow the [build receipt](final_scientific_closure/FINAL_BUILD_RECEIPT.json). The [combined manuscript and supplement](pdf_delivered/Paper1_JEDC_main_and_supplement.pdf) omits the technical appendix. The [anonymous version](pdf_delivered/Paper1_JEDC_anonymous_submission.pdf) includes it.

### Empirical evidence

- **Taiwan Stock Exchange.** The ratio of fitted information from tags to that from prices depends on the comparison. Against the same no-feedback alternative it is 216 with common impact and 87 with class-specific impacts, and simulated panels without feedback give about 390, so it is no evidence of feedback. The data reject common impact. See the [empirical code](ceiling_suite/p1_empirics/).
- **GMX v2.** In an exploratory, unregistered study of 130,072 trades across 17 markets, wallets that already used high leverage took up most of the newly allowed leverage. A wallet's own history predicted take-up with pooled AUROC 0.893. The market-only model reached 0.551 pooled and 0.458 within markets. Five addresses supply 70% of the volume that new addresses traded above 55x. Several outcomes failed pre-trend tests, and the study tests no theorem. See Section T20 of the Technical Appendix. The [numerical audit](ceiling_suite/papers/paper1_jedc_short/gmx_numbers_verified.json) checks reported numbers against saved results. It does not independently reconstruct trades or establish causality.

### Formal verification

The [Lean 4 audit](research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json) records 1,477 named theorems in `CurrentProofs` plus 254 theorems across `PublicationRevision97`–`103` (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only). The count measures Lean declarations. A single paper result can use many lemmas, and some arguments remain on paper (`full_manuscript_formalization_complete = false`). See Online Supplement Table S11 for assumptions and scope.

## Paper 2 · From Human Markets to Machine Markets

*Transient Amplification, an Exact Depth Condition, and a Maximal Pre-Trade Guard*  
Pratik Niroula, S. Alkhushayni, Y. Chen, M. Bhavsar and Prashant Niroula

The [working paper](ceiling_suite/paper2/paper2.pdf) studies how feedback can temporarily amplify disturbances in a limit order book and how a pre-trade rule can account for uncertainty about market depth.

## Repository guide

| Resource | Where to start |
| --- | --- |
| Current Paper 1 | [PDFs and notebook](pdf_delivered/) · [LaTeX, builders and audits](ceiling_suite/papers/paper1_jedc_short/) |
| Proofs | [Lean project](research_extension/current_manuscript_lean_20261008/) · [Revision lemmas and numerical checks](research_extension/paper1_publication_revision/) · [Rational arithmetic](lean_proofs/) |
| Related work | [Breach cascades and nonlinear rules](pdf_delivered/paper1b_companion.pdf) · [Independent research monograph (working draft)](thesis/thesis.pdf) · [Draft status](thesis/READINESS.md) |
| Software | [Margin monitor](margin_monitor/README.md) · [Regression tests](tests/) · [CI workflow](.github/workflows/ci.yml) |
| Historical material | [Earlier Paper 1 PDFs](research_extension/paper1_publication_revision/pdfs/) retained for regression checks |

## Replication

Use a fresh checkout for builds because some checks regenerate tracked files. Record the commit so another reader can reproduce the same revision. The commands below use Bash and assume Git and the indicated Python versions with virtual environment support.

```bash
git clone --depth 1 https://github.com/Pratikn03/Fianince.git machine-markets
cd machine-markets
git rev-parse HEAD
```

Run each section from the repository root. Keep the two Python environments separate because the validation suite pins pandas 3 while the general runtime requires pandas below 3.

<details>
<summary><strong>Paper 1 · Run validation tests and check reported numbers</strong></summary>

```bash
python3.13 -m venv .venv-paper1
source .venv-paper1/bin/activate
revision=research_extension/paper1_publication_revision
python -m pip install -r "$revision/requirements-validation.txt"
python -m pytest -q "$revision/validation/test_revision.py" \
  "$revision/validation/test_incoming.py" "$revision/validation/test_notebook_candidate.py"
python ceiling_suite/p1_theory/test_four_proof_gaps.py -v
(cd ceiling_suite/papers/paper1_jedc_short && python verify_taiwan_numbers.py && python verify_gmx_numbers.py)
deactivate
```

Check the test summary for failures. The GMX checker writes `gmx_numbers_verified.json` and reports whether all checks passed. The [checker source](ceiling_suite/papers/paper1_jedc_short/verify_gmx_numbers.py) explains which sections it covers.

</details>

<details>
<summary><strong>Paper 1 · Rebuild the PDFs on Ubuntu</strong></summary>

Create the Paper 1 environment above first. The build uses TeX Live and Poppler.

```bash
sudo apt-get update
sudo apt-get install -y texlive-latex-base texlive-latex-recommended \
  texlive-latex-extra texlive-fonts-recommended lmodern poppler-utils
source .venv-paper1/bin/activate
(cd ceiling_suite/papers/paper1_jedc_short && python make_short.py && python build_short.py && python test_jedc_audit_runner.py)
git status --short
deactivate
```

The workflow compares extracted text tokens from the rebuilt and committed working papers. PDF metadata and binary hashes can vary between builds.

</details>

<details>
<summary><strong>Software · Run the margin monitor regression tests</strong></summary>

```bash
python3.11 -m venv .venv-software
source .venv-software/bin/activate
python -m pip install -r requirements-runtime.txt -r requirements-artifacts.txt pypdf
python -m pip install --no-deps ./margin_monitor
python -m pytest margin_monitor/tests -q
deactivate
```

These tests exercise the standalone package. The full repository test suite also uses artifacts from the Lean job in CI.

</details>

<details>
<summary><strong>Lean · Build and audit the named proofs</strong></summary>

Install [Elan](https://github.com/leanprover/elan) and Python 3. The first build needs network access for the pinned dependencies and Mathlib cache.

```bash
cd research_extension/current_manuscript_lean_20261008
elan toolchain install leanprover/lean4:v4.34.1
lake exe cache get
lake build
python3 verify_formalization.py
cd ../..
```

Inspect `formal_verification_receipt.json` for the toolchain, theorem inventory and observed axioms. The [workflow](.github/workflows/ci.yml) also checks revision modules and additional proof projects.

</details>

## Citation and license

Cite the specific paper and authors listed above. For reproducibility, include the commit SHA and the relevant section or theorem number. [Citation metadata](CITATION.cff) · [Apache License 2.0](LICENSE)
