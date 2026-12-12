# Revision plans of 12 December 2026: change register

`CHANGE_REGISTER.csv` lists each task of the plan (A1 to L4) and of the final plan that followed (F01 to F28), what the paper says now, the kind of change and the code, proof or test
behind it. Labels (`n:fee`, `T-prop:primitives`) are the LaTeX labels, which survive renumbering. "Done" means changed and
checked by the listed script; it does not mean that an author or an outside reader has checked it. The work was done with
AI tools. Approvals are recorded only in `docs/submission_package/JEDC/author_approval_register.md`.

Results that went against the paper:

- The range of dealer primitives in the proposition on unknown primitives was too wide; the statement is corrected.
- The earlier fee comparison made the buyer give up the prices. For a buyer that keeps them the fee does not fall to zero at
  a finite length.
- Two verified reports without prices are worth nothing in the example; with prices they are worth at least 0.0034.
- Class tags do not settle a memory cutoff at a cost free of the spacing.
- With a lag depth that a supervisor can compute, the returns estimator finds a root in 38% or 10% of the 32-million runs.
- The screened decision with estimated persistence loses to the better fixed action at every ceiling tried.
- A rule that reads only the announced ceiling costs less than the screened rule, on average over the ceilings, in both samples.
- One sentence in the proof of the zero-value case was wrong for a negative gap. The result holds by another argument.

`LITERATURE_RECORDS.md` says which version of each closest work was read. `compare_builds_1212.json` is the comparison of the seven PDFs with
those built in a second checkout.
