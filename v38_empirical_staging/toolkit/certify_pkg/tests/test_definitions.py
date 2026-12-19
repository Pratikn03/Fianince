"""Definitions: Clarke half-width law, dormancy check, public-price equivalence."""

import numpy as np
import pytest

from certify import (clarke_halfwidth_mc, clarke_halfwidth_closed_form,
                     dormancy_right_derivative, is_dormant,
                     public_price_equivalent, distributional_price_equivalence,
                     simulate_market)


def _draws(p0, N=200_000, seed=20261218):
    """Same draws as verify_clarke_atom_law in the replication script."""
    rng = np.random.default_rng(seed)
    y = rng.standard_t(df=4, size=N) / np.sqrt(2.0)
    u_cont = rng.standard_t(df=5, size=N) / np.sqrt(5.0 / 3.0) * 0.55
    return rng, y, u_cont


@pytest.mark.parametrize("p0", [0.0, 0.25, 0.5, 0.75, 1.0])
def test_clarke_halfwidth_matches_closed_form(p0):
    rng = np.random.default_rng(1234 + int(100 * p0))
    N = 200_000
    s = rng.standard_t(df=4, size=N) / np.sqrt(2.0)
    u_cont = rng.standard_t(df=5, size=N) / np.sqrt(5.0 / 3.0) * 0.55
    u0 = np.where(rng.random(N) < p0, 0.0, u_cont)
    mc = clarke_halfwidth_mc(u0, s)["halfwidth"]
    cf = clarke_halfwidth_closed_form(u0, s)
    assert abs(mc - cf) < 5e-3
    # population form with s independent of u0: p_atom * E|s|
    cf_pop = clarke_halfwidth_closed_form(p_atom=p0, mean_abs_s_given_atom=float(np.mean(np.abs(s))))
    assert abs(mc - cf_pop) < 1e-2


def test_clarke_reproduces_script_sequence():
    """Reproduce verify_clarke_atom_law (sequential atom draws from one generator)."""
    rng, y, u_cont = _draws(None)
    N = y.size
    errs = []
    for p0 in [0.0, 0.25, 0.50, 0.75, 1.0]:
        u0 = np.where(rng.random(N) < p0, 0.0, u_cont)
        hw = clarke_halfwidth_mc(u0, y)["halfwidth"]
        errs.append(abs(hw - p0 * float(np.mean(np.abs(y)))))
    assert max(errs) < 5e-3
    assert errs[0] < 1e-3  # no atom: kink vanishes


def _signal_return(g, N=400_000, seed=7):
    """Signal s and return R with E[s R] = g exactly in population."""
    rng = np.random.default_rng(seed)
    s = rng.standard_normal(N)
    R = g * s + rng.standard_normal(N)
    return rng, s, R


def test_dormancy_smooth_fee_fails():
    _, s, R = _signal_return(0.2)
    # smooth fee has zero first-order distortion at 0: profitable twin wakes
    assert dormancy_right_derivative(s, R, "smooth_quad", tau=0.28) > 0.15
    assert not is_dormant(s, R, "smooth_quad", tau=0.28)


def test_dormancy_gross_l1_kink_locks():
    _, s, R = _signal_return(0.2)
    # gross kink tau * E|s| = tau * sqrt(2/pi) ~ 0.359 > 0.2 for tau = 0.45
    assert is_dormant(s, R, "gross_l1", tau=0.45)
    assert not is_dormant(s, R, "gross_l1", tau=0.1)


def test_dormancy_netted_l1_without_atom_fails():
    rng, s, R = _signal_return(0.2)
    u0 = rng.standard_normal(s.size)  # continuous background flow, p_atom = 0
    assert not is_dormant(s, R, "net_l1", tau=0.45, u0=u0)
    # with a large atom the kink comes back: p_atom * tau * E|s| > g
    u0_atom = np.where(rng.random(s.size) < 0.9, 0.0, u0)
    assert is_dormant(s, R, "net_l1", tau=0.45, u0=u0_atom)


def test_dormancy_callable_fee_matches_gross():
    _, s, R = _signal_return(0.2)
    d_callable = dormancy_right_derivative(s, R, lambda u: 0.45 * np.abs(u))
    d_gross = dormancy_right_derivative(s, R, "gross_l1", tau=0.45)
    assert abs(d_callable - d_gross) < 1e-6


def test_public_price_equivalence_pretape():
    """P_A and P_B share the pre-intervention tape exactly whenever the twin stays at w2 = 0."""
    found = 0
    for seed in range(10):
        b = simulate_market("none", "P_B", seed, return_paths=True)
        if b["max_pre_w2"] != 0.0:
            continue
        a = simulate_market("none", "P_A", seed, return_paths=True)
        T_pre = 1450
        res = public_price_equivalent(a["p"][:T_pre], b["p"][:T_pre])
        assert res["equivalent"] and res["max_abs_gap"] == 0.0
        found += 1
    assert found >= 1


def test_distributional_equivalence_runs():
    rng = np.random.default_rng(0)
    res = distributional_price_equivalence(rng.standard_normal(2000), rng.standard_normal(2000))
    assert 0.0 <= res["p_value"] <= 1.0
    res2 = distributional_price_equivalence(rng.standard_normal(2000), 1.0 + rng.standard_normal(2000))
    assert res2["reject_equal_laws"]
