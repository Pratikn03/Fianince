# Axiom receipts

Current outputs (12 December 2026; Lean 4.34.1, the pinned Mathlib, warnings as errors):

* `closure_audit_output_20261212_rev85.txt`: output of compiling `PublicationRevisionClosureAudit.lean` (every theorem of
  the modules of Revisions 35-85, private lemmas aside: 2,168 theorems, fields of structures included; it fails unless each
  depends only on `propext`, `Classical.choice` and `Quot.sound`).
* `theorem74_audit_output_20261212_rev85.txt`: output of compiling `PublicationRevisionTheorem74Audit.lean` (the 46
  declarations cited for Main Theorem 7.4).
* `decision_axioms_output_20261212.txt`: output of compiling `Paper1DecisionAxioms.lean` (the five theorems of
  `Paper1Decision.lean`).

The two audits were run against compiled copies of Revisions 35-77 made on 4 December 2026, whose sources have not
changed since, and of Revisions 78-80, which were compiled again on 12 December and came out byte-identical. Revision
81 (36 theorems) was added and compiled on 12 December, after which the closure audit was run again. CI compiles every
module from source and runs the same three files. Revisions 82-85 (69 theorems) were added later on 12 December and both
audits were run again.

Earlier outputs, kept as a record and superseded where a file above covers the same audit:

* `closure_audit_output_20261212_rev81.txt`: the closure audit when it covered Revisions 35-81 (2,057 theorems).
* `theorem74_audit_output_20261212.txt`: the Theorem 7.4 audit when 36 declarations were cited for it.
* `closure_audit_output_20261212.txt`: the closure audit when it covered Revisions 35-80 (2,021 theorems).
* `closure_audit_output_20261205.txt`: the closure audit when it covered Revisions 35-79 (1,995 theorems).
* `theorem74_audit_output_20261205.txt`: the Theorem 7.4 audit when 32 declarations were cited for it.
* `theorem74_supporting_axioms_20261205_lean_source.txt` (the file compiled) and `theorem74_supporting_axioms_20261205.txt`:
  the six supporting declarations of Table T6 and their `#print axioms` output.

Every Lean declaration cited in the paper is listed, with its elaborated statement and the output of `#print axioms`, in
`ceiling_suite/papers/paper1_jedc_short/lean_statements.json` (written by `lean_statements.py`; typeset as
`Paper1_Lean_Statements.pdf`). The field `cited` of that file is the number of names the paper prints: 540 before the
changes of 12 December 2026 546 with `absorption` and the five theorems of `Paper1Decision.lean` cited in the Lean
tables, and 559 with thirteen theorems of `PublicationRevision81.lean`. All depend only on the three standard axioms.
