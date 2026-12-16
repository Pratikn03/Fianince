#!/usr/bin/env python3
"""Offline verification test for the Route 2 ETF/LETF application."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def test_raw_manifest_and_results() -> None:
    manifest = json.loads((HERE / "raw_manifest_sha256.json").read_text())
    assert manifest["proshares_count"] == 11
    assert manifest["nasdaq_count"] == 15
    assert len(manifest["files"]) == 26
    for entry in manifest["files"]:
        p = HERE / entry["file"]
        assert p.exists(), f"missing raw file: {entry['file']}"
        assert hashlib.sha256(p.read_bytes()).hexdigest() == entry["sha256"]

    res = json.loads((HERE / "route2_results.json").read_text())
    assert res["verified_raw_files"] == 26
    ndx = res["panels"]["NDX_LETFs"]
    assert ndx["twoway_fe"]["first_stage_F"] > 30.0
    assert abs(ndx["twoway_fe"]["pretrend_reb_to_x_lag1_t"]) < 1.5
    assert ndx["funds"]["TQQQ"]["decision_strict_030_price_only"] == "CANNOT-IDENTIFY"
    assert ndx["funds"]["TQQQ"]["decision_strict_030_price_plus_flows"] == "ACT"
    assert ndx["funds"]["SQQQ"]["decision_strict_030_price_only"] == "CANNOT-IDENTIFY"
    assert ndx["funds"]["SQQQ"]["decision_strict_030_price_plus_flows"] == "ACT"
    spx = res["panels"]["SP500_LETFs"]
    assert spx["funds"]["SPXU"]["decision_strict_030_price_only"] == "CANNOT-IDENTIFY"
    assert spx["funds"]["SPXU"]["decision_strict_030_price_plus_flows"] == "ACT"
    tsy = res["panels"]["Treasury_LETFs"]
    assert tsy["funds"]["UBT"]["decision_strict_030_price_plus_flows"] == "CANNOT-IDENTIFY"
    assert tsy["funds"]["TBT"]["decision_strict_030_price_plus_flows"] == "CANNOT-IDENTIFY"


if __name__ == "__main__":
    test_raw_manifest_and_results()
    print("route2_tests: PASS")
    sys.exit(0)
