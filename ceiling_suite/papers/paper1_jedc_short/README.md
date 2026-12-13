# Paper 1: sources and build

`python3 make_short.py && python3 build_short.py` rebuilds every PDF from the sources (needs pdflatex, Poppler and pypdf). The `.tex` files are
generated: change the pass that writes the passage, never the `.tex`.

| File | Role |
|---|---|
| `make_short.py`, `build_short.py` | The pass chain; the order is in `build_short.py` |
| `decision_revision.py`, `round15_1212.py`, `plan16_1212.py`, `lean17_1212.py` | The last four passes, applied to the named and the anonymous sources |
| `author_signoff.py` | Individual approvals and the author-reported confirmation, each for one exact text |
| `test_jedc_audit_runner.py` | 83 consistency checks |
| `master_1204_tests.py` | Plan tests; `--expect master_1204_expected.json` compares with the recorded statuses, failures included |
| `verify_taiwan_numbers.py`, `verify_gmx_numbers.py` | Every printed market number against its saved result |
| `lean_statements.py` | Elaborates every cited Lean declaration and prints its axioms |
| `make_archive_1129.py` | Replication archive from tracked files only |
| `REVISION_LOG.md` | What changed and why, with the unfavorable results |
