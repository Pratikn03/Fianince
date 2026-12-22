# Amendments
None to the plan or to any frozen file after the freeze (2026-12-22T19:16:48Z). The eight hashes in FREEZE.txt still match. analyze.py final was run once.

For the record:
1. Before the freeze the design was developed on pre-event data (categories, windows, weights, precision). The precision run printed the placebo spread of six versions of the outcome. The primary version had been written in the plan before that and was not changed, nor was the 0.05 bound for a NULL.
2. rates.py (not hashed, no part of the estimate) had an unused import removed after the freeze. It then read the coefficient of 49 trades of 23-29 November on chain.
3. selftest.py and precision.py are diagnostics and are not hashed.
