"""Cut-versus-halt calculator: the paper's two-market intervention example.

Paper (main text, introduction): budgets 0.5007 / 0.5006; uniform cut to one third
gives 0.367 in both; halting the largest group leaves 0.395 (breach of the 0.375
ceiling) and 0.345 (safe). Supplement: 0.3945 / 0.3455 / 0.3669. Label swap in
market 1 flips the named-class halt to 0.455.
"""

import numpy as np
import pytest

from certify import (feedback_budget, budget_after_uniform_cut, budget_after_halt,
                     largest_class, cut_vs_halt)
from certify.budget import intro_example_markets

EX = intro_example_markets()
A, K = EX["a"], EX["kappa"]


def test_moment_matching_through_order_two():
    (w0, r0), (w1, r1) = EX["M0"], EX["M1"]
    for k in range(3):
        assert np.isclose(np.sum(w0 * r0 ** k), np.sum(w1 * r1 ** k), atol=1e-15)


def test_budgets_before_intervention():
    S0 = feedback_budget(A, K, *EX["M0"])
    S1 = feedback_budget(A, K, *EX["M1"])
    assert round(S0, 4) == 0.5007
    assert round(S1, 4) == 0.5006
    assert S0 < 1 and S1 < 1


def test_uniform_cut_one_third():
    for m in ("M0", "M1"):
        s = budget_after_uniform_cut(A, K, *EX[m], theta=1 / 3)
        assert round(s, 3) == 0.367
        assert round(s, 4) == 0.3669
        assert s <= 0.375


def test_halt_largest_class():
    h0 = budget_after_halt(A, K, *EX["M0"])
    h1 = budget_after_halt(A, K, *EX["M1"])
    assert round(h0, 3) == 0.395 and round(h0, 4) == 0.3945
    assert round(h1, 3) == 0.345 and round(h1, 4) == 0.3455
    assert h0 > 0.375 >= h1


def test_label_swap_named_halt():
    # halting the *other* class of market 1 (label swap) gives 0.455
    big = largest_class(*EX["M1"])
    other = 1 - big
    assert round(budget_after_halt(A, K, *EX["M1"], halted=other), 3) == 0.455


def test_cut_vs_halt_summary():
    r0 = cut_vs_halt(A, K, *EX["M0"], theta=1 / 3, ceiling=0.375)
    r1 = cut_vs_halt(A, K, *EX["M1"], theta=1 / 3, ceiling=0.375)
    assert r0["uniform_cut_meets_ceiling"] and r1["uniform_cut_meets_ceiling"]
    assert not r0["halt_meets_ceiling"] and r1["halt_meets_ceiling"]


def test_cut_depends_only_on_S():
    w, r = EX["M0"]
    S = feedback_budget(A, K, w, r)
    assert np.isclose(budget_after_uniform_cut(A, K, w, r, 0.4), A + 0.4 * (S - A))


def test_invalid_memory_rate():
    with pytest.raises(ValueError):
        feedback_budget(0.3, 0.5, [0.1], [1.0])
