# Revision log: master revision plan of 4 December 2026

One entry per fix: what changed, the command of each test, a summary of its output, and PASS or FAIL. A fix is marked
complete only when all its tests pass. The tests are in `master_1204_tests.py`; the text changes are in
`master_1204.py`, applied by `build_short.py`. Written by an AI system (Claude) for the authors; it is a work log, not
an independent review.

Baseline: commit `e669453e` (Lean Revisions 68-73). `Paper1_SSRN.pdf` has 120 pages (main 39, supplement 81).

## Fix 1: one date for all documents — complete

- **Found:** the main text said December 2026; the Online Supplement, the Technical Appendix and the Lean companion
  said November 2026 in their title blocks.
- **Change:** the date is the macro `\paperdate`, defined once in `paperdate.tex` and read by all four documents and
  the two anonymous copies. The other occurrences of "November 2026" are dates of events (registrations, downloads,
  earlier working papers) and are unchanged.
- **T1.1** `python master_1204_tests.py T1.1` → `T1.1 PASS stale title/header dates: []`
- **T1.2** `python master_1204_tests.py T1.2` → `T1.2 PASS undefined in logs: 0; "??" in PDFs: 0`
- Build: `make_short.py`, `build_short.py` (0 LaTeX problems in every document), `test_jedc_audit_runner.py` 76/76.

## Fix 2: `Paper1_SSRN.pdf` is self-contained — complete

- **Found:** the posted file held the main text and the Online Supplement only. They cite 18 results, tables and
  sections of the Technical Appendix (T1.2–T1.7, T2.1, T2.2, T3, T4, T4.4, T5, T7.1, T8, T8.1–T8.3, T9.1), which
  was a separate file. Eleven links on one supplement page pointed at the file of the companion paper
  (Niroula et al., 2026c).
- **Change:** `Paper1_SSRN.pdf` is now main text + Online Supplement + Technical Appendix (166 pages = 39 + 81 + 46),
  with the links between the three parts rewritten to work inside the file. The main text, the supplement and the
  appendix say where the appendix is. The Lean listing is described as an optional file in the replication archive on
  which no argument depends. The companion paper is a separate working paper, cited in the paragraph on open
  problems; no claim of this paper rests on it. Its result numbers stay in the text and the dead links are removed.
  `Paper1_JEDC_main_and_supplement.pdf` stays main + supplement (120 pages).
- **Not changed:** the paper gives no repository address or DOI (the authors have not decided on one; audit check 26
  forbids a GitHub link). The replication archive is "available from the authors on request".
- **T2.1** `python master_1204_tests.py T2.1` → `T2.1 PASS pages 166 = 39 + 81 + 46: True; T-numbers cited 18, not
  found in the bundled appendix: []; links to other files: 0`
- Pointers to the replication archive that remain (reviewed by hand, none is a proof step): the download manifest and
  data, `certify_numerics_1202.py` and `exact_rate_check.py` (numerical checks the proofs do not use), the Lean build
  receipt and axiom scan, and the optional Lean listing.
- Build: 0 LaTeX problems; `test_jedc_audit_runner.py` 76/76; T1.1 and T1.2 still pass.
