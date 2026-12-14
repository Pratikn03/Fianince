# Paper 1 pre-submission checklist

Nothing in this checklist authorizes journal submission.

## Scientific package

- [x] Central contribution framed as aggregate-versus-composition information requirements.
- [x] Prudential ceilings distinguished from welfare-optimal policy.
- [x] Uniform cuts and class halts identified as analytical benchmarks with implementation prerequisites.
- [x] Theorem 7.3(iii) and Theorem 7.5(iv) analytic non-vacuity witnesses formally proved (`PublicationRevision97_T1Witnesses.lean`, 65-digit interval certificates).
- [x] Six-regime global minimax frontier & fold-impossibility boundary proved (`PublicationRevision98_T2GlobalFrontier.lean`, `T2_GLOBAL_FRONTIER.md`) and five priority economic relaxations proved (`PublicationRevision99_T3Relaxations.lean`, `T3_RELAXATIONS.md`).
- [x] Theorem 7.4 two-stage estimator documentation synchronized (including Section T12 parenthetical fix).
- [x] `T7.2 OPEN` and `T8.2 PARTIAL` preserved; nonatomic/asymptotic paper-only boundaries explicit.
- [x] Part II (`E1–E8`) prospective intervention protocol, formal power analysis, monitoring gate, locked-analysis pipeline, and SHA-256 pre-registration lock verified (`14/14` tests); live partner execution explicitly `BLOCKED_EXTERNAL`.
- [x] Taiwan, GMX, simulations, backtests, and prospective tests kept in distinct evidence categories.
- [x] No H1 outcome analysis performed.

## Verification package

- [x] Reproducible source passes (`submission_revision_1214.py`, `upgrade_t1_t4_1214.py`) wired into `build_short.py` for named and anonymous documents.
- [x] Statement ledger passes after regeneration of `.aux` files.
- [x] Release consistency and 42 damaged-artifact tests pass.
- [x] Full clean local `pdflatex` build of all 7 delivered PDFs completed with full internal link preservation.
- [x] Local pinned Lean 4.34.1 build (`verify_formalization.py`: 1,454 core declarations) plus 94 new theorems across `PublicationRevision97`–`99` compiled with `-DwarningAsError=true` and standard axioms only.
- [x] Registers (`BASELINE_LOCK.json`, `CLAIM_REGISTER.csv`) and `final_scientific_closure/FINAL_BUILD_RECEIPT.json` regenerated and checked (`--check`).

## External review and archive

- [ ] Independent mathematical review received and tied to the exact version hash.
- [ ] Independent novelty review received and tied to the exact version hash.
- [ ] Independent empirical/design review received and tied to the exact version hash.
- [ ] Reviewer comments answered without relabelling internal audits as external review.
- [ ] Replication archive deposited with a persistent identifier and checked from a clean download.

External review is currently `BLOCKED_EXTERNAL`; the archive identifier is `PENDING`.

## Author and journal gates

- [ ] Every author individually approves the exact final main text, supplement, technical appendix, cover letter, declarations, contribution statement, and submission destination.
- [ ] The 12 December author-reported confirmation is renewed or replaced: it does not apply to this revised text.
- [ ] Current journal guide, article type, anonymization rules, file requirements, fees, and AI-disclosure requirements verified by the authors.
- [ ] Public-repository limitation on practical anonymity disclosed.
- [ ] Competing interests, related manuscripts, funding, data availability, and author contributions confirmed by every author.
- [ ] Cover letter changed from draft to sendable form only after the preceding approvals.
- [ ] Final user authorization to submit recorded separately.

Current submission status: `NOT_SUBMITTED`.
