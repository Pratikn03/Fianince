"""The benchmark reproduces the paper's Section 6.4 table (40 paired seeds, seeds 0..39)."""

import json
from pathlib import Path

import numpy as np
import pytest

from certify import run_benchmark, simulate_market

# Values printed in the paper's table (tab:mf_frontier_bench) and its note.
PAPER_TABLE = {
    #               PA var   PB var   gap      overshoot%  post w2  wake
    "none":        (2.9436, 2.9520, 0.00841, 0.28, 0.0037, 0.0),
    "smooth_quad": (0.6764, 0.9809, 0.30450, 45.02, 0.8314, 1.0),
    "net_l1":      (0.6520, 0.6608, 0.01382, 1.34, 0.3011, 1.0),
    "gross_l1":    (0.7474, 0.7474, 0.00000, 0.00, 0.0000, 0.0),
}
PAPER_PRE = (3.0663, 3.0671, 0.0005)

# Archived output of the replication script, shipped with the tests (regimes and atom sweep).
ARCHIVE = Path(__file__).resolve().parent / "data" / "frontier_benchmark_results.json"


@pytest.fixture(scope="module")
def bench():
    return run_benchmark(seeds=range(40))


@pytest.mark.parametrize("regime", list(PAPER_TABLE))
def test_table_row(bench, regime):
    pa, pb, gap, over, w2, wake = PAPER_TABLE[regime]
    r = bench[regime]
    assert abs(r["post_var_x_PA"] - pa) <= 5e-5
    assert abs(r["post_var_x_PB"] - pb) <= 5e-5
    assert abs(r["mean_post_cert_gap"] - gap) <= 5e-6
    assert abs(r["overshoot_pct"] - over) <= 5e-3
    assert abs(r["post_w2_PB"] - w2) <= 5e-5
    assert r["wake_rate_PB"] == wake


def test_table_note(bench):
    r = bench["none"]
    assert abs(r["pre_var_x_PA"] - PAPER_PRE[0]) <= 5e-5
    assert abs(r["pre_var_x_PB"] - PAPER_PRE[1]) <= 5e-5
    assert abs(r["pre_w2_PB"] - PAPER_PRE[2]) <= 5e-5
    # gross sleeve L1: floating-point-zero certifiability gap
    assert bench["gross_l1"]["mean_post_cert_gap"] < 1e-15


def test_matches_archived_json_exactly(bench):
    arch = json.loads(ARCHIVE.read_text())["regimes"]
    for reg, stats in arch.items():
        for k, v in stats.items():
            assert np.isclose(bench[reg][k], v, rtol=1e-12, atol=1e-15), (reg, k)


def test_parameterized_override_changes_result():
    base = simulate_market("net_l1", "P_B", 0)
    atom = simulate_market("net_l1", "P_B", 0, p0_atom=1.0)
    assert base != atom


def test_atom_sweep_matches_archive():
    from certify import atom_sweep
    arch = json.loads(ARCHIVE.read_text())["atom_sim_net_l1"]
    ours = atom_sweep()
    for a, o in zip(arch, ours):
        for k, v in a.items():
            assert np.isclose(o[k], v, rtol=1e-12, atol=1e-15), (a["p0"], k)
