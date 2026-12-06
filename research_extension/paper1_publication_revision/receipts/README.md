# Axiom receipts (5 December 2026)

* `closure_audit_output_20261205.txt`: output of compiling `PublicationRevisionClosureAudit.lean` (every theorem of the
  modules of Revisions 35-79; it fails unless each depends only on `propext`, `Classical.choice` and `Quot.sound`).
* `theorem74_audit_output_20261205.txt`: output of compiling `PublicationRevisionTheorem74Audit.lean` (the 32
  declarations cited for Main Theorem 7.4).
* `theorem74_supporting_axioms_20261205_lean_source.txt` (the file compiled) and `theorem74_supporting_axioms_20261205.txt`: the six supporting declarations of Table T6 and their
  `#print axioms` output.
* Every Lean declaration cited in the paper (528 names) is listed, with its elaborated statement and the output
  of `#print axioms`, in `ceiling_suite/papers/paper1_jedc_short/lean_statements.json` (written by
  `lean_statements.py`; typeset as `Paper1_Lean_Statements.pdf`). On 6 December 2026 all 528 depend only on the
  three standard axioms.
