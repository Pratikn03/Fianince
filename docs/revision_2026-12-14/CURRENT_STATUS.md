# Paper 1 submission revision: current status

**Branch:** `paper1-submission-revision`  
**Revision date:** 14 December 2026  
**Aggregate internal status:** `PASS_WITH_DOCUMENTED_EXCEPTIONS`

This is the authoritative summary for the current revision. Earlier files under `final_scientific_closure/` remain historical evidence, not current sign-off. In particular, an unqualified aggregate `VERIFIED_PASS`, a two-author roster, a non-constructive description of the Theorem 7.4 estimator, and an approval attached to an earlier text must not be applied to this revision.

## What changed

| Phase | Current implementation | Boundary |
|---|---|---|
| 1. Economic framing | Abstract and introduction now distinguish analytical benchmarks from deployable interventions; prudential ceilings remain distinct from welfare optima; implementation prerequisites are explicit. | No welfare theorem, ready-to-deploy rule, or participant-level causal claim added. |
| 2. Theory | Theorem dependency map added; Theorem 7.3(iii) and Theorem 7.5(iv) are expressly conditional; Theorem 7.4 documentation identifies the two-stage estimator. | General global pooling sharpness remains open. No analytic non-vacuity witness is claimed for Theorem 7.3(iii) or the stronger before/after display in Theorem 7.5(iv). |
| 3. Empirics | Taiwan proxy, sign, common-impact, reverse-causality, and power qualifications retained; reverse-check power made explicit; GMX confounding and address boundaries stated beside the result. | No H1 outcome file opened or analyzed. No account, owner, leverage, liquidation, or welfare inference added. |
| 4. Manuscript | A single final source pass synchronizes named and anonymous main text, supplement, and technical appendix. | Numbered theorem statements were left unchanged; existing Lean statement hashes therefore remain comparable. |
| 5. Reproducibility | Clean-build entry point and Tectonic fallback added; current checks are recorded below. | No fresh Lean build has been run in this revision environment. |
| 6. Review package | Mathematical, novelty, and empirical external-review instructions added. | Internal audits are not independent external review; no external review has been received. |
| 7. Submission package | Cover letter, data statement, approval register, and checklist distinguish drafts from submission-ready documents. | Exact-text author approval, persistent-identifier deposit, journal-instruction check, and final submission authorization remain pending. |

## Checks actually run on this revision

- Named main text, Online Supplement, and Technical Appendix compiled with Tectonic; the main text was recompiled after the final statement-preserving edit.
- `python validation/paper1/lean_full/ledger.py --check`: passed; 91 rows: 88 `PROVED`, one `MODEL`, one `OPEN`, one `PARTIAL`.
- `python validation/paper1/lean_full/release.py check`: passed.
- `python validation/paper1/lean_full/test_release.py`: all 42 damaged-artifact cases passed.
- Python syntax checks for the new build and revision passes: passed.

These checks do not constitute a fresh Lean build, numerical verification of every printed number, independent scholarly review, or exact prose/formal equivalence.

## Preserved scientific and governance exceptions

- `T7.2` remains an explicit open conjecture.
- `T8.2` remains partial because the cited Ing–Wei result is not itself formalized.
- Historical expected-suite exceptions remain visible: `T4.1 PARTIAL`; `T5.0 NOT_RUN`; `T5.1`, `T5.2`, and `T11.3 VERIFIED_FAIL`; `T12.1 NOT_RUN`; and the intentional `T12.2` transparency exception. They were not rerun or reclassified in this revision.
- BigQuery extraction was historically skipped when its dependency was unavailable; that skip is not an empty empirical result.
- Independent human review: `BLOCKED_EXTERNAL`.
- H1/P1H prospective outcomes: `BLOCKED_EXTERNAL`; coverage monitoring alone is permitted.
- Exact-final-text approval by every author: `PENDING`.
- Persistent-identifier archive deposit: `PENDING`.
- Journal submission: `NOT_SUBMITTED`; requires the authors' final approval.

## Historical reports superseded for current status

`FINAL_GAP_REGISTER.csv` and `PHASE8_AUTHOR_DECISION_BRIEF.md` describe earlier snapshots. Their G02 estimator description, G17 nonatomic-alternative framing, G13 two-author roster, and G19 sign-off language are not current descriptions of this branch. The raw files are retained for audit history; this document and the current build receipt govern the revision.
