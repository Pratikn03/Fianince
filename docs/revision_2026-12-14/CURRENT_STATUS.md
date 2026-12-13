# Paper 1 submission revision: current status

**Branch:** `paper1-submission-revision`  
**Revision date:** 14 December 2026  
**Aggregate internal status:** `PASS_WITH_DOCUMENTED_EXCEPTIONS`

This is the authoritative summary for the current revision. Earlier files under `final_scientific_closure/` remain historical evidence, not current sign-off. In particular, an unqualified aggregate `VERIFIED_PASS`, a two-author roster, a non-constructive description of the Theorem 7.4 estimator, and an approval attached to an earlier text must not be applied to this revision.

## What changed

| Phase | Current implementation | Boundary |
|---|---|---|
| 1. Economic framing | Abstract and introduction distinguish analytical benchmarks from deployable interventions; prudential ceilings remain distinct from welfare optima; implementation prerequisites are explicit. | No welfare theorem, ready-to-deploy rule, or participant-level causal claim added. |
| 2. Theory | Theorem dependency map added; Theorem 7.3(iii) and Theorem 7.5(iv) are expressly conditional; Theorem 7.4 documentation identifies the two-stage estimator. | General global pooling sharpness remains open. No analytic non-vacuity witness is claimed for Theorem 7.3(iii) or the stronger before/after display in Theorem 7.5(iv). |
| 3. Empirics | Taiwan proxy, sign, common-impact, reverse-causality, and power qualifications retained; the reverse-causality simulation is described qualitatively as underpowered in the main text; GMX confounding and address boundaries are stated beside the result. | No H1 outcome file opened or analyzed. No account, owner, leverage, liquidation, or welfare inference added. |
| 4. Manuscript | A single final source pass synchronizes named and anonymous main text, supplement, and technical appendix. | Numbered theorem statements were left unchanged; existing Lean statement hashes therefore remain comparable. |
| 5. Reproducibility | Clean-build entry point, an idempotent Tectonic fallback, and exact legacy-audit extraction compatibility added; all delivered PDFs and current checks were rebuilt or rerun. | Pinned Lean installation and Mathlib cache retrieval succeeded and compilation started, but the full build did not complete: `STARTED_NOT_COMPLETED`, not `VERIFIED_PASS`. |
| 6. Review package | Mathematical, novelty, and empirical external-review instructions added. | Internal audits are not independent external review; no external review has been received. |
| 7. Submission package | Cover letter, data statement, approval register, and checklist distinguish drafts from submission-ready documents. | Exact-text author approval, persistent-identifier deposit, journal-instruction check, and final submission authorization remain pending. |

## Checks actually run on this revision

- `python ceiling_suite/papers/paper1_jedc_short/build_submission_revision.py`: completed with Tectonic 0.17.0; all seven delivered PDFs were rebuilt after the final idempotence fix. Page counts are main 35, supplement 124, technical appendix 105, Lean statements 166, combined main/supplement 159, SSRN 264, and anonymous submission 264.
- `python test_jedc_audit_runner.py`: 83/83 checks passed after the final rebuild. These checks guard specified fixes; they do not certify the paper.
- `python verify_taiwan_numbers.py`: 306 claims, 1,521 numbers, 1,327 matched data values, zero uncovered numbers. `python verify_gmx_numbers.py`: 159 claims, 870 numbers, 682 matched data values, zero uncovered numbers. These are saved-result coverage checks, not raw-data re-estimation.
- `python validation/paper1/lean_full/ledger.py --check`: passed; 91 rows: 88 `PROVED`, one `MODEL`, one `OPEN`, one `PARTIAL`. `release.py check`: passed. `test_release.py`: 42/42 damaged-artifact cases passed.
- All 27 master-plan statuses match `master_1204_expected.json` under the documented `PLAN_TESTS_CI=1` cross-version tolerances. Recorded failures, skips, and transparency exceptions remain visible below.
- `T6.1` re-executed all 24 return-penalty table values in a fresh process after an algebraically identical FFT memory release; largest relative difference was `1.44e-06`, and every printed string matched. The standalone AR(2) check also reproduced its saved file and printed digits.
- Eight proof-gap tests passed. With `python-flint==0.9.0`, the ball-arithmetic certificate finished with `all certified: True`. All 47 deliberate decision-artifact corruptions were caught.
- Every page of all seven delivered PDFs—1,117 rendered pages in total—was rendered after the final rebuild. Every contact sheet was inspected; no document or page warnings were reported. Sparse declaration and section-ending pages were intentional.
- Normalized extracted-text comparison found zero mismatched pages in the 159-page combined file and zero in the 264-page SSRN file. Combined, SSRN, and anonymous files had respectively 1,109, 1,752, and 1,743 links, with zero missing named destinations and zero external-file actions.

These checks do not constitute a completed fresh Lean build, numerical verification of every printed number, independent scholarly review, or exact prose/formal equivalence. The Tectonic assembler uses the established lenient compatibility path for unresolved pdfTeX-oriented anchors; printed text and the remaining internal action structure were checked separately. Exact commands, versions, hashes, and exceptions are in `FINAL_BUILD_RECEIPT.json`.

## Preserved scientific and governance exceptions

- `T7.2` remains an explicit open conjecture.
- `T8.2` remains partial because the cited Ing–Wei result is not itself formalized.
- `T4.1` is `RESOLVED-BY-TRANSPARENCY`, with all nine pre-specified rows retained and labelled.
- `T5.0` is recorded `PASS` with its four heavy archived runs skipped (`REPRODUCE=1` was not set); this is not a fresh reproduction of those four runs.
- `T5.1` remains `FAIL`; `T5.2` remains `REPORTED - 6 OF 32 INTERVALS STEEPER THAN THE EXPONENT`; `T11.3` remains `FAIL`. None was converted into a pass.
- `T12.1` remains `NOT RUN - FALLBACK TO OPTION 1`; `T12.2` remains an `INTENTIONAL TRANSPARENCY EXCEPTION`.
- BigQuery extraction was historically skipped when its dependency was unavailable; that skip is not an empty empirical result.
- Independent human review: `BLOCKED_EXTERNAL`.
- H1/P1H prospective outcomes: `BLOCKED_EXTERNAL`; coverage monitoring alone is permitted.
- Exact-final-text approval by every author: `PENDING`.
- Persistent-identifier archive deposit: `PENDING`.
- Journal submission: `NOT_SUBMITTED`; requires the authors' final approval.

## Historical reports superseded for current status

`FINAL_GAP_REGISTER.csv` and `PHASE8_AUTHOR_DECISION_BRIEF.md` describe earlier snapshots. Their G02 estimator description, G17 nonatomic-alternative framing, G13 two-author roster, and G19 sign-off language are not current descriptions of this branch. The raw files are retained for audit history; this document and the current build receipt govern the revision.
