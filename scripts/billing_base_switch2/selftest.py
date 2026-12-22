"""Checks the two gas rules against the worked cases printed in EIP-2200 / EIP-1283 (value sequences, starting value -> gas, refund)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
# (original, written values, gas of the SSTOREs, refund) with SLOAD_GAS = 800, from the table in EIP-2200 "Test Cases" less the 6 stack gas per write
CASES = [(0, [0, 0], 1600, 0), (0, [0, 1], 20800, 0), (0, [1, 0], 20800, 19200), (0, [1, 2], 20800, 0), (0, [1, 1], 20800, 0),
         (1, [0, 0], 5800, 15000), (1, [0, 1], 5800, 4200), (1, [0, 2], 5800, 0), (1, [2, 0], 5800, 15000), (1, [2, 3], 5800, 0),
         (1, [2, 1], 5800, 4200), (1, [2, 2], 5800, 0), (1, [1, 0], 5800, 15000), (1, [1, 2], 5800, 0), (1, [1, 1], 1600, 0),
         (0, [1, 0, 1], 40800, 19200), (1, [0, 1, 0], 10800, 19200)]
for o, seq, g, r in CASES:
    w, c = [], o
    for v in seq: w.append((c, v)); c = v
    assert core.new_gas(w) == (g, r), (o, seq, core.new_gas(w), (g, r))
assert core.old_gas([(0, 1), (1, 0)]) == (25000, 15000) and core.old_gas([(5, 5)]) == (5000, 0)
print("gas rules agree with", len(CASES), "published cases")
