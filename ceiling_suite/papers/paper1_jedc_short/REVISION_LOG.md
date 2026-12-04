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
