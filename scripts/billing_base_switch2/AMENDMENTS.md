# Amendments
## 1. Fault in the frozen code: the value "before" a write was misread. Everything recomputed
Time: 2026-12-22T05:47Z, AFTER the full run, all outcomes seen. The second implementation disagreed with the first (A: -0.025 against 0.136; B: 1.32 against
1.48), which exposed the fault. For every write the node reports the slot's value at the start of the transaction, not its current
value. core.py took it for the current value, so a round trip 0-1-0 was read as "0 to 1, then 0 to 0" and was not counted. Proof: in the sampled
blocks of two ranges (8.90-8.96m, 9.10-9.16m), for all 52,390 writes where the two readings differ, the reported value was the starting one; and for one slot the node's own before
and after state (544, 546 in hexadecimal) fits only the chained reading. second.py chains the written values and was right.
Fix: core.slots chains the values. Nothing else in the frozen code, the estimators, the windows, or the wording of the decision
rule was changed. The numbers that the plan prints in section 5 and in brackets in section 6 (placebo values, precision) came from the
faulty code. They are recomputed by the same script from the same pre-change blocks (precision.json is now the corrected version); the rule "above
every placebo" is applied to the corrected values. The frozen version stays in commit 4c43e9d0. The estimator chosen
before freezing "by precision" was chosen on faulty numbers and was NOT chosen again.
Results of the faulty run, for the record: A 0.136 [-0.112, 0.398], B 1.48 [-0.13, 3.09], C 34 of 905 entrants, p 0.003; UNINFORMATIVE.
