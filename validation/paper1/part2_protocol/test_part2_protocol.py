"""Comprehensive unit & integration test suite for Paper 1 Part II (Workstreams E1-E8).

All tests use clearly labelled synthetic software verification fixtures — NEVER real
venue/participant outcomes and NEVER any locked H1 / P1H files.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

from validation.paper1.part2_protocol import (
    ARMS,
    INDEPENDENT_OF_H1_P1H,
    LIVE_EXECUTION_STATUS,
    PROTOCOL_ID,
)
from validation.paper1.part2_protocol.locked_analysis import (
    DRY_RUN_WATERMARK,
    LockedProtocolViolationError,
    compute_lee_attrition_bounds,
    generate_synthetic_fixture,
    run_locked_analysis,
    verify_custodian_unlock,
)
from validation.paper1.part2_protocol.monitoring_gate import (
    MonitoringGate,
    OutcomePeekingViolationError,
)
from validation.paper1.part2_protocol.power_analysis import (
    PowerScenario,
    analytic_mde,
    design_effect,
    simulate_ri_power,
)
from validation.paper1.part2_protocol.randomization import (
    audit_washout_windows,
    check_covariate_balance,
    compute_exposure_matrix,
    stratified_cluster_randomize,
    verify_arm_calibration_parity,
)
from validation.paper1.part2_protocol.schema import (
    ALL_CLAIM_TIERS,
    CLAIM_TIER_MECHANISM_DECOMPOSITION,
    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
    CLAIM_TIER_PARTICIPANT_WELFARE,
    CLAIM_TIER_PRUDENTIAL_MARKET,
    DataAccessGateError,
    evaluate_data_access_gate,
)


def _build_valid_e2_tables(treatment_start_ts: str = "2027-02-01T00:00:00Z") -> dict[str, pd.DataFrame]:
    """Construct minimal valid 7-table E2 relational fixture for schema testing."""
    owner_map = pd.DataFrame(
        {
            "beneficial_owner_id": ["BO_001", "BO_002", "BO_003"],
            "account_id": ["ACC_101", "ACC_102", "ACC_103"],
            "venue_id": ["VENUE_A", "VENUE_A", "VENUE_A"],
            "owner_verification_method": ["KYC_CUSTODIAN", "CLEARING_MEMBER_LEI", "KYC_CUSTODIAN"],
            "owner_linkage_confidence": [1.0, 0.995, 1.0],
            "raw_address_flag": [False, False, False],
            "is_multi_account_consolidated": [False, True, False],
            "effective_start_ts": ["2027-01-01T00:00:00Z"] * 3,
            "effective_end_ts": [None, None, None],
        }
    )
    orders = pd.DataFrame(
        {
            "execution_id": ["EX_1", "EX_2", "EX_3"],
            "order_id": ["ORD_1", "ORD_2", "ORD_3"],
            "account_id": ["ACC_101", "ACC_102", "ACC_103"],
            "beneficial_owner_id": ["BO_001", "BO_002", "BO_003"],
            "cluster_id": ["CLU_01", "CLU_01", "CLU_02"],
            "asset_id": ["ASSET_X", "ASSET_X", "ASSET_Y"],
            "venue_id": ["VENUE_A", "VENUE_A", "VENUE_A"],
            "timestamp_utc": ["2027-02-02T01:00:00Z"] * 3,
            "side": ["BUY", "SELL", "BUY"],
            "order_type": ["MARKET", "LIMIT", "MARKET"],
            "quantity": [10.0, 5.0, 8.0],
            "exec_price": [100.2, 100.1, 50.0],
            "mid_price_pre": [100.0, 100.15, 49.95],
            "notional_usd": [1002.0, 500.5, 400.0],
            "is_maker": [False, True, False],
            "slippage_bps": [20.0, -5.0, 10.0],
            "class_id": ["FAST_FEEDBACK", "MARKET_MAKER", "SLOW_REBALANCING"],
        }
    )
    positions = pd.DataFrame(
        {
            "snapshot_id": ["SN_1", "SN_2", "SN_3"],
            "beneficial_owner_id": ["BO_001", "BO_002", "BO_003"],
            "account_id": ["ACC_101", "ACC_102", "ACC_103"],
            "cluster_id": ["CLU_01", "CLU_01", "CLU_02"],
            "asset_id": ["ASSET_X", "ASSET_X", "ASSET_Y"],
            "timestamp_utc": ["2027-02-02T02:00:00Z"] * 3,
            "signed_position_notional": [20000.0, -10000.0, 5000.0],
            "gross_position_notional": [20000.0, 10000.0, 5000.0],
            "account_equity_usd": [5000.0, 5000.0, 2500.0],
            "equity_observation_source": [
                "CUSTODIAN_LEDGER",
                "CLEARING_HOUSE_MARGIN_REPORT",
                "CUSTODIAN_LEDGER",
            ],
            "initial_margin_usd": [2000.0, 1000.0, 500.0],
            "maintenance_margin_usd": [1000.0, 500.0, 250.0],
            "realized_leverage": [4.0, 2.0, 2.0],
            "margin_utilization": [0.4, 0.2, 0.2],
        }
    )
    liquidations = pd.DataFrame(
        {
            "liquidation_id": ["LIQ_1"],
            "beneficial_owner_id": ["BO_001"],
            "account_id": ["ACC_101"],
            "cluster_id": ["CLU_01"],
            "asset_id": ["ASSET_X"],
            "timestamp_utc": ["2027-02-02T03:00:00Z"],
            "liquidated_notional_usd": [8000.0],
            "liquidation_loss_usd": [450.0],
            "liquidation_fee_usd": [40.0],
            "equity_pre_liq_usd": [1200.0],
            "equity_post_liq_usd": [710.0],
            "ownership_verified": [True],
        }
    )
    fees = pd.DataFrame(
        {
            "transfer_id": ["TR_1", "TR_2", "TR_3"],
            "beneficial_owner_id": ["BO_001", "BO_002", "BO_003"],
            "account_id": ["ACC_101", "ACC_102", "ACC_103"],
            "cluster_id": ["CLU_01", "CLU_01", "CLU_02"],
            "asset_id": ["ASSET_X", "ASSET_X", "ASSET_Y"],
            "timestamp_utc": ["2027-02-02T04:00:00Z"] * 3,
            "trading_fee_usd": [12.0, -3.0, 4.0],
            "funding_payment_usd": [-5.0, 2.0, 0.0],
            "rebate_usd": [0.0, 3.0, 0.0],
            "external_deposit_withdrawal_usd": [0.0, 0.0, 0.0],
            "net_pnl_before_fees_usd": [-300.0, 180.0, 50.0],
            "net_pnl_after_fees_usd": [-317.0, 185.0, 46.0],
        }
    )
    class_assign = pd.DataFrame(
        {
            "beneficial_owner_id": ["BO_001", "BO_002", "BO_003"],
            "cluster_id": ["CLU_01", "CLU_01", "CLU_02"],
            "pre_experiment_window_id": ["PRE_2027_01"] * 3,
            "class_id": ["FAST_FEEDBACK", "MARKET_MAKER", "SLOW_REBALANCING"],
            # Strictly prior to treatment_start_ts
            "assignment_timestamp_utc": ["2027-01-31T23:59:00Z"] * 3,
            "assignment_rule_version": ["V1.0"] * 3,
            "baseline_memory_rate_eta": [0.8, 0.2, 0.1],
            "baseline_weight_w": [0.5, 0.2, 0.3],
            "relabel_audit_hash": ["hash1", "hash2", "hash3"],
        }
    )
    # pricing_error = log(market_price) - log(fundamental_proxy_price)
    m_p = np.array([100.5, 50.1])
    f_p = np.array([100.0, 50.0])
    fund_proxy = pd.DataFrame(
        {
            "cluster_id": ["CLU_01", "CLU_02"],
            "asset_id": ["ASSET_X", "ASSET_Y"],
            "timestamp_utc": ["2027-02-02T02:00:00Z", "2027-02-02T02:00:00Z"],
            "market_price": m_p,
            "fundamental_proxy_price": f_p,
            "fundamental_source_type": ["CROSS_VENUE_SPOT_ORACLE", "NAV_ETF_BASKET"],
            "pricing_error": np.log(m_p) - np.log(f_p),
            "dealer_inventory_notional": [15000.0, 8000.0],
            "dealer_adverse_selection_bps": [3.5, 2.1],
            "bid_ask_spread_bps": [4.0, 3.0],
            "realized_volatility": [0.35, 0.22],
        }
    )
    return {
        "participants_owner_map": owner_map,
        "orders_executions": orders,
        "positions_equity_margin": positions,
        "liquidations": liquidations,
        "fees_funding_transfers": fees,
        "class_assignments": class_assign,
        "market_fundamental_proxy": fund_proxy,
    }


def _build_cluster_covariates(n_clusters: int = 80, seed: int = 42) -> pd.DataFrame:
    rng = np.random.default_rng(seed)
    return pd.DataFrame(
        {
            "cluster_id": [f"CLU_{g:03d}" for g in range(n_clusters)],
            "baseline_vol": rng.lognormal(3.0, 0.25, size=n_clusters),
            "baseline_volume": rng.lognormal(13.5, 0.5, size=n_clusters),
            "baseline_leverage": rng.uniform(2.0, 9.0, size=n_clusters),
            "baseline_fast_class_share": rng.beta(3.0, 5.0, size=n_clusters),
        }
    )


# ---------------------------------------------------------------------------
# E1 / Governance Isolation Tests
# ---------------------------------------------------------------------------


def test_e1_governance_isolation_constants_and_no_h1_file_refs() -> None:
    assert INDEPENDENT_OF_H1_P1H is True
    assert LIVE_EXECUTION_STATUS == "BLOCKED_EXTERNAL"
    assert ARMS == ("C", "U-A", "T-A", "T-C")

    pkg_dir = Path(__file__).resolve().parent
    for py_file in pkg_dir.glob("*.py"):
        if py_file.name == "test_part2_protocol.py":
            continue
        text = py_file.read_text(encoding="utf-8")
        assert "h1_prospective" not in text.lower()
        assert "p1h_" not in text.lower()
        assert "frozen_h1" not in text.lower()


# ---------------------------------------------------------------------------
# E2 Schema & Data-Access Gate Tests
# ---------------------------------------------------------------------------


def test_e2_schema_accepts_complete_custodian_verified_tables() -> None:
    tables = _build_valid_e2_tables()
    report = evaluate_data_access_gate(
        tables,
        treatment_start_ts="2027-02-01T00:00:00Z",
        requested_claim_tiers=ALL_CLAIM_TIERS,
        strict_mode=True,
    )
    assert report.schema_valid_for_requested_claims is True
    assert set(report.permitted_claim_tiers) == set(ALL_CLAIM_TIERS)
    assert report.owner_linkage_verified is True
    assert report.equity_directly_observed is True
    assert report.liquidation_ownership_verified is True
    assert report.independent_fundamental_verified is True
    assert report.pre_treatment_class_lock_verified is True
    assert len(report.violations) == 0


def test_e2_rejects_missing_or_imputed_equity_and_strips_welfare_claims() -> None:
    # Case 1: Missing equity table
    tables_no_eq = _build_valid_e2_tables()
    tables_no_eq["positions_equity_margin"] = None
    report = evaluate_data_access_gate(
        tables_no_eq, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    assert report.equity_directly_observed is False
    assert CLAIM_TIER_PARTICIPANT_LIQUIDATION not in report.permitted_claim_tiers
    assert CLAIM_TIER_PARTICIPANT_WELFARE not in report.permitted_claim_tiers
    assert CLAIM_TIER_PRUDENTIAL_MARKET in report.permitted_claim_tiers

    with pytest.raises(DataAccessGateError):
        evaluate_data_access_gate(
            tables_no_eq,
            treatment_start_ts="2027-02-01T00:00:00Z",
            requested_claim_tiers=(CLAIM_TIER_PARTICIPANT_WELFARE,),
            strict_mode=True,
        )

    # Case 2: Imputed equity source (prohibited)
    tables_imp = _build_valid_e2_tables()
    tables_imp["positions_equity_margin"]["equity_observation_source"] = "IMPUTED_FROM_NOTIONAL"
    rep_imp = evaluate_data_access_gate(
        tables_imp, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    assert any(v.code == "IMPUTED_OR_INVALID_EQUITY_SOURCE" for v in rep_imp.violations)
    assert CLAIM_TIER_PARTICIPANT_WELFARE not in rep_imp.permitted_claim_tiers

    # Case 3: Inconsistent leverage != gross / equity
    tables_bad_lev = _build_valid_e2_tables()
    tables_bad_lev["positions_equity_margin"].loc[0, "realized_leverage"] = 12.5
    rep_lev = evaluate_data_access_gate(
        tables_bad_lev, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    assert any(v.code == "LEVERAGE_EQUITY_IDENTITY_VIOLATION" for v in rep_lev.violations)


def test_e2_rejects_pseudonymous_address_as_beneficial_owner() -> None:
    # Case 1: raw EVM hex address used as beneficial_owner_id
    tables = _build_valid_e2_tables()
    fake_evm = "0x1234567890abcdef1234567890abcdef12345678"
    tables["participants_owner_map"].loc[0, "beneficial_owner_id"] = fake_evm
    tables["participants_owner_map"].loc[0, "owner_verification_method"] = "PSEUDONYMOUS_ADDRESS_ONLY"
    tables["participants_owner_map"].loc[0, "raw_address_flag"] = True

    rep = evaluate_data_access_gate(
        tables, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    codes = {v.code for v in rep.violations}
    assert "PSEUDONYMOUS_OR_UNVERIFIED_OWNER_METHOD" in codes
    assert "RAW_ADDRESS_FLAG_TRUE" in codes
    assert "RAW_WALLET_PATTERN_AS_OWNER_ID" in codes
    assert CLAIM_TIER_PARTICIPANT_LIQUIDATION not in rep.permitted_claim_tiers
    assert CLAIM_TIER_PARTICIPANT_WELFARE not in rep.permitted_claim_tiers


def test_e2_rejects_missing_or_unverified_liquidation_ownership() -> None:
    tables_missing = _build_valid_e2_tables()
    tables_missing["liquidations"] = None
    rep1 = evaluate_data_access_gate(
        tables_missing, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    assert rep1.liquidation_ownership_verified is False
    assert CLAIM_TIER_PARTICIPANT_LIQUIDATION not in rep1.permitted_claim_tiers
    assert CLAIM_TIER_PARTICIPANT_WELFARE not in rep1.permitted_claim_tiers

    tables_unver = _build_valid_e2_tables()
    tables_unver["liquidations"].loc[0, "ownership_verified"] = False
    rep2 = evaluate_data_access_gate(
        tables_unver, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    assert any(v.code == "UNVERIFIED_LIQUIDATION_OWNERSHIP" for v in rep2.violations)
    assert CLAIM_TIER_PARTICIPANT_LIQUIDATION not in rep2.permitted_claim_tiers


def test_e2_rejects_post_treatment_class_relabelling_and_trailing_filter_proxy() -> None:
    tables = _build_valid_e2_tables()
    tables["class_assignments"].loc[0, "assignment_timestamp_utc"] = "2027-02-05T12:00:00Z"
    tables["market_fundamental_proxy"].loc[0, "fundamental_source_type"] = "TRAILING_PRICE_FILTER_ONLY"
    rep = evaluate_data_access_gate(
        tables, treatment_start_ts="2027-02-01T00:00:00Z", strict_mode=False
    )
    codes = {v.code for v in rep.violations}
    assert "POST_TREATMENT_CLASS_RELABELLING" in codes
    assert "INVALID_FUNDAMENTAL_PROXY_SOURCE" in codes
    assert CLAIM_TIER_MECHANISM_DECOMPOSITION not in rep.permitted_claim_tiers


# ---------------------------------------------------------------------------
# E3 Randomization, Calibration Parity, Washout & Spillover Tests
# ---------------------------------------------------------------------------


def test_e3_calibration_parity_gate() -> None:
    ok_cal = {
        "U-A": {"calibrated_prudential_ceiling": 30.0, "expected_intervention_cost": 10.0},
        "T-A": {"calibrated_prudential_ceiling": 30.1, "expected_intervention_cost": 10.2},
        "T-C": {"calibrated_prudential_ceiling": 29.9, "expected_intervention_cost": 9.9},
    }
    rep_ok = verify_arm_calibration_parity(ok_cal, target_prudential_ceiling=30.0)
    assert rep_ok.passed is True

    bad_cal = {
        "U-A": {"calibrated_prudential_ceiling": 30.0, "expected_intervention_cost": 10.0},
        "T-A": {"calibrated_prudential_ceiling": 40.0, "expected_intervention_cost": 10.0},
        "T-C": {"calibrated_prudential_ceiling": 30.0, "expected_intervention_cost": 14.0},
    }
    rep_bad = verify_arm_calibration_parity(bad_cal, target_prudential_ceiling=30.0)
    assert rep_bad.passed is False
    assert len(rep_bad.violations) == 2


def test_e3_stratified_cluster_randomization_balance_and_determinism() -> None:
    base = _build_cluster_covariates(n_clusters=160, seed=101)
    assigned_1 = stratified_cluster_randomize(base, seed=20261214, min_stratum_size=8)
    # Shuffle input rows — output assignment must be identical
    assigned_2 = stratified_cluster_randomize(
        base.sample(frac=1.0, random_state=999), seed=20261214, min_stratum_size=8
    )
    pd.testing.assert_frame_equal(assigned_1, assigned_2)

    # Exact 1:1:1:1 balance across the 4 arms
    counts = assigned_1["arm"].value_counts().to_dict()
    assert counts == {arm: 40 for arm in ARMS}
    # Every stratum has exact balance
    for _, grp in assigned_1.groupby("stratum_id"):
        s_counts = grp["arm"].value_counts().to_dict()
        assert len(set(s_counts.values())) == 1

    bal = check_covariate_balance(assigned_1, n_perm=199, seed=123)
    assert bal.passed_alert_threshold is True
    assert bal.omnibus_ri_pvalue > 0.05


def test_e3_washout_and_spillover_exposure_matrix() -> None:
    sched_ok = pd.DataFrame(
        {
            "unit_group_id": ["DESK_1", "DESK_1"],
            "cluster_id": ["C1", "C2"],
            "period_start_utc": ["2027-02-01T00:00:00Z", "2027-02-10T00:00:00Z"],
            "period_end_utc": ["2027-02-05T00:00:00Z", "2027-02-14T00:00:00Z"],
        }
    )
    assert audit_washout_windows(sched_ok, min_washout_hours=72.0)["passed"] is True

    sched_bad = sched_ok.copy()
    sched_bad.loc[1, "period_start_utc"] = "2027-02-06T00:00:00Z"  # Only 24h gap
    res_bad = audit_washout_windows(sched_bad, min_washout_hours=72.0)
    assert res_bad["passed"] is False
    assert res_bad["n_violations"] == 1

    assigned = stratified_cluster_randomize(_build_cluster_covariates(32, seed=7), seed=7)
    rng = np.random.default_rng(7)
    W = rng.uniform(0.0, 0.2, size=(32, 32))
    exp_df, diag = compute_exposure_matrix(assigned, W)
    sum_active = (
        exp_df["exposure_U_A"] + exp_df["exposure_T_A"] + exp_df["exposure_T_C"]
    )
    assert np.allclose(exp_df["exposure_any_treated"], sum_active)
    assert np.isfinite(diag["exposure_vif"])


# ---------------------------------------------------------------------------
# E5 Formal Power Analysis & Heavy-Tail Invariants
# ---------------------------------------------------------------------------


def test_e5_power_analysis_invariants_icc_cluster_threshold_and_heavy_tails() -> None:
    # 1. DEFF & calendar-days vs cluster-count invariant:
    # With only G=20 clusters and ICC=0.15, lengthening duration from m=30 to m=120
    # CANNOT reach 90% power!
    assert design_effect(30, 0.15) == pytest.approx(5.35)
    sc_g20_m120 = PowerScenario(
        n_clusters=20, m_periods=120, icc=0.15, compliance=0.90, spillover_attenuation=0.15
    )
    res_g20 = simulate_ri_power(sc_g20_m120, n_mc=150, n_perm=199, seed=11)
    assert res_g20["power_rw_step1_conservative_mean"] < 0.40

    # 2. Cluster count G=160 achieves >= 90% FWER-controlled RI power at moderate 0.50 SD
    sc_g160 = PowerScenario(
        n_clusters=160,
        m_periods=30,
        icc=0.15,
        compliance=0.90,
        attrition=0.10,
        spillover_attenuation=0.15,
        tail_dist="gaussian",
        effect_size_sd=0.50,
    )
    res_g160 = simulate_ri_power(sc_g160, n_mc=200, n_perm=199, seed=22)
    assert res_g160["power_rw_step1_conservative_mean"] >= 0.90

    # 3. Heavy-tail degradation & robust estimator recovery under Student-t(3) and Pareto(2.5)
    sc_gauss = PowerScenario(
        n_clusters=120, m_periods=30, icc=0.15, compliance=0.90, attrition=0.10,
        spillover_attenuation=0.15, tail_dist="gaussian", effect_size_sd=0.50, estimator="studentized_mean"
    )
    sc_t3_raw = PowerScenario(
        n_clusters=120, m_periods=30, icc=0.15, compliance=0.90, attrition=0.10,
        spillover_attenuation=0.15, tail_dist="student_t3", effect_size_sd=0.50, estimator="studentized_mean"
    )
    sc_t3_win = PowerScenario(
        n_clusters=120, m_periods=30, icc=0.15, compliance=0.90, attrition=0.10,
        spillover_attenuation=0.15, tail_dist="student_t3", effect_size_sd=0.50, estimator="winsorized_5pct"
    )
    sc_par_raw = PowerScenario(
        n_clusters=120, m_periods=30, icc=0.15, compliance=0.90, attrition=0.10,
        spillover_attenuation=0.15, tail_dist="pareto_alpha2p5", effect_size_sd=0.50, estimator="studentized_mean"
    )
    sc_par_rank = PowerScenario(
        n_clusters=120, m_periods=30, icc=0.15, compliance=0.90, attrition=0.10,
        spillover_attenuation=0.15, tail_dist="pareto_alpha2p5", effect_size_sd=0.50, estimator="within_stratum_rank"
    )
    p_g = simulate_ri_power(sc_gauss, n_mc=180, n_perm=199, seed=33)["power_rw_step1_conservative_mean"]
    p_t3_raw = simulate_ri_power(sc_t3_raw, n_mc=180, n_perm=199, seed=33)["power_rw_step1_conservative_mean"]
    p_t3_win = simulate_ri_power(sc_t3_win, n_mc=180, n_perm=199, seed=33)["power_rw_step1_conservative_mean"]
    p_par_raw = simulate_ri_power(sc_par_raw, n_mc=180, n_perm=199, seed=33)["power_rw_step1_conservative_mean"]
    p_par_rank = simulate_ri_power(sc_par_rank, n_mc=180, n_perm=199, seed=33)["power_rw_step1_conservative_mean"]

    assert p_t3_raw < p_g
    assert p_par_raw < p_g
    assert p_t3_win > p_t3_raw
    assert p_par_rank > p_par_raw

    # Analytic MDE decreases monotonically in G
    mde_40 = analytic_mde(n_clusters=40)["mde_tot_sd"]
    mde_160 = analytic_mde(n_clusters=160)["mde_tot_sd"]
    assert mde_160 < mde_40


# ---------------------------------------------------------------------------
# E7 Monitoring Gate Hard-Refusal & Blinding Tests
# ---------------------------------------------------------------------------


def test_e7_monitoring_gate_hard_refuses_treatment_effects_and_blinds_outcomes() -> None:
    locked_manifest = {"protocol_id": PROTOCOL_ID, "lock_status": "LOCKED_PROSPECTIVE"}
    gate = MonitoringGate(lock_state=locked_manifest)

    with pytest.raises(OutcomePeekingViolationError):
        gate.compute_treatment_effects()
    with pytest.raises(OutcomePeekingViolationError):
        gate.run_significance_test()
    with pytest.raises(OutcomePeekingViolationError):
        gate.summarize_outcomes_by_arm()

    assigned = stratified_cluster_randomize(_build_cluster_covariates(32, seed=55), seed=55)
    ops_log = pd.DataFrame(
        {
            "cluster_id": assigned["cluster_id"],
            "period_id": [1] * len(assigned),
            "rule_applied": [True] * len(assigned),
            "cluster_active": [True] * len(assigned),
            # Deliberately inject outcome column to test blinding sanitizer
            "regulatory_loss": np.ones(len(assigned)) * 99.0,
        }
    )

    with pytest.raises(OutcomePeekingViolationError):
        gate.run_monitoring_audit(
            assigned, ops_log, expected_cluster_periods=32, allow_outcome_columns_dropped=False
        )

    rep = gate.run_monitoring_audit(
        assigned, ops_log, expected_cluster_periods=32, allow_outcome_columns_dropped=True
    )
    assert rep.outcome_peeking_performed is False
    assert rep.treatment_effects_computed is False
    assert rep.coverage_summary["stripped_outcome_columns_count"] == 1
    assert rep.overall_operational_status == "GREEN"
    assert "regulatory_loss" not in rep.missingness_summary["operational_log"]

    # Safety stop triggers on excessive downtime (non-outcome-peeking)
    rep_stop = gate.run_monitoring_audit(
        assigned,
        ops_log,
        expected_cluster_periods=32,
        telemetry_metrics={"matching_engine_downtime_minutes": 45.0},
    )
    assert rep_stop.overall_operational_status == "SAFETY_STOP_TRIGGERED"
    assert rep_stop.safety_stops_triggered[0]["trigger"] == "MATCHING_ENGINE_DOWNTIME"


# ---------------------------------------------------------------------------
# E8 Locked Analysis Engine Tests (Lock Refusal + Synthetic Dry-Run Recovery)
# ---------------------------------------------------------------------------


def test_e8_refuses_execution_without_unlock_or_proper_synthetic_flag() -> None:
    locked_manifest = {"protocol_id": PROTOCOL_ID, "lock_status": "LOCKED_PROSPECTIVE"}
    df, W, meta = generate_synthetic_fixture(n_clusters=64, seed=99)

    # 1. Refuses on locked manifest when synthetic_dry_run=False
    with pytest.raises(LockedProtocolViolationError):
        verify_custodian_unlock(locked_manifest, {"is_synthetic_fixture": False}, synthetic_dry_run=False)

    with pytest.raises(LockedProtocolViolationError):
        run_locked_analysis(df, locked_manifest, meta, linkage_weights=W, synthetic_dry_run=False)

    # 2. Refuses synthetic_dry_run=True if dataset is NOT explicitly marked synthetic
    with pytest.raises(LockedProtocolViolationError):
        run_locked_analysis(
            df,
            locked_manifest,
            {"is_synthetic_fixture": False},
            linkage_weights=W,
            synthetic_dry_run=True,
        )

    # 3. Refuses unlocked manifest if custodian_unlock_receipt is incomplete
    bad_unlock = {"lock_status": "UNLOCKED_BY_CUSTODIAN", "custodian_unlock_receipt": {"custodian_id": "C1"}}
    with pytest.raises(LockedProtocolViolationError):
        verify_custodian_unlock(bad_unlock, {"is_synthetic_fixture": False}, synthetic_dry_run=False)


def test_e8_synthetic_dry_run_recovers_itt_tot_spillover_fwer_heavy_tail_and_lee_bounds() -> None:
    locked_manifest = {"protocol_id": PROTOCOL_ID, "lock_status": "LOCKED_PROSPECTIVE"}
    df, W, meta = generate_synthetic_fixture(
        n_clusters=120,
        seed=20261240,
        true_tot_effects={"C": 0.0, "U-A": -10.0, "T-A": -6.0, "T-C": -18.0},
        true_spillover=-3.0,
        mean_compliance=0.85,
        heavy_tail_liquidation=True,
    )
    res = run_locked_analysis(
        cluster_df=df,
        lock_state=locked_manifest,
        dataset_metadata=meta,
        linkage_weights=W,
        permitted_claim_tiers=ALL_CLAIM_TIERS,
        synthetic_dry_run=True,
        n_perm=399,
    )

    assert res["execution_mode"] == DRY_RUN_WATERMARK
    assert res["empirical_evidence_claim"] is False

    # 1. Primary ITT recovery & multiplicity ordering (RW >= raw, Holm >= raw)
    itt_c = res["primary_itt_lin_cr2_ri"]["contrasts"]
    # Note: T-C has mild heterogeneity bonus (-4 for half) so T-C mean ToT ~ -20, T-A = -6 => diff*0.85 ~ -11.9
    assert -15.0 < itt_c["value_of_class_tags_for_targeting"]["itt_lin_estimate"] < -8.0
    assert -11.0 < itt_c["efficacy_of_price_guided_uniform_restriction"]["itt_lin_estimate"] < -6.0
    assert 5.0 < itt_c["uniform_price_guided_vs_class_tagged_targeted"]["itt_lin_estimate"] < 12.0

    for c_dict in itt_c.values():
        assert c_dict["se_cr2"] > 0.0
        assert c_dict["se_cr1"] > 0.0
        assert c_dict["ri_pvalue_romano_wolf"] >= c_dict["ri_pvalue_raw"] - 1e-9
        assert c_dict["ri_pvalue_holm"] >= c_dict["ri_pvalue_raw"] - 1e-9
        assert c_dict["ri_pvalue_romano_wolf"] < 0.05

    # 2. ToT / 2SLS IV recovery & strong first-stage F
    tot = res["primary_tot_2sls_iv"]
    assert tot["weak_instrument_warning"] is False
    assert tot["min_first_stage_f"] > 50.0
    tot_ua = tot["contrasts"]["efficacy_of_price_guided_uniform_restriction"]["tot_2sls_estimate"]
    assert -13.0 < tot_ua < -7.0  # True ToT = -10.0

    # 3. Direct + spillover recovery
    spill_est = res["primary_direct_and_spillover"]["spillover_slope_treated_neighbors"]["estimate"]
    assert -9.0 < spill_est < 2.0  # Near ground truth -3.0

    # 4. Heavy-tail battery on liquidation_loss_usd (Student-t3)
    liq_entry = res["secondary_participant_family"]["outcomes"]["liquidation_loss_usd"]
    assert "heavy_tail_robust_battery" in liq_entry
    ht = liq_entry["heavy_tail_robust_battery"]["contrasts"]["value_of_class_tags_for_targeting"]
    assert ht["winsorized_2p5pct"]["estimate"] < 0.0
    assert ht["huber_m_estimator"]["estimate"] < 0.0
    assert ht["rank_van_elteren_hodges_lehmann"]["hodges_lehmann_shift"] < 0.0

    # 5. Placebo / Negative control checks show null effects (no spurious significance)
    neg_c = res["placebo_and_negative_controls"]["negative_control_outcome"]["contrasts"]
    assert all(v["ri_pvalue_romano_wolf"] > 0.05 for v in neg_c.values())

    # 6. Lee attrition bounds under differential attrition
    df_attr = df.copy()
    tc_idx = df_attr.index[df_attr["arm"] == "T-C"][:5]
    df_attr.loc[tc_idx, "outcome_observed"] = False
    bounds = compute_lee_attrition_bounds(df_attr, "regulatory_loss")
    b_tc = bounds["value_of_class_tags_for_targeting"]
    assert b_tc["trimming_fraction"] > 0.0
    assert b_tc["lee_lower_bound"] <= b_tc["naive_diff"] <= b_tc["lee_upper_bound"]

    # 7. E2 Gate enforcement inside E8: omitting participant tiers strips all 8 participant outcomes
    res_gated = run_locked_analysis(
        cluster_df=df,
        lock_state=locked_manifest,
        dataset_metadata=meta,
        linkage_weights=W,
        permitted_claim_tiers=(CLAIM_TIER_PRUDENTIAL_MARKET, CLAIM_TIER_MECHANISM_DECOMPOSITION),
        synthetic_dry_run=True,
        n_perm=199,
    )
    assert res_gated["secondary_participant_family"]["outcomes"] == {}
    assert len(res_gated["secondary_participant_family"]["stripped_outcomes"]) == 8


def test_cli_entrypoints_monitoring_refusal_and_locked_dry_run(tmp_path: Path) -> None:
    lock_file = tmp_path / "LOCK.json"
    lock_file.write_text(
        json.dumps({"protocol_id": PROTOCOL_ID, "lock_status": "LOCKED_PROSPECTIVE"}),
        encoding="utf-8",
    )
    repo_root = Path(__file__).resolve().parents[3]

    # Monitoring gate ready check succeeds
    ok_proc = subprocess.run(
        [sys.executable, "-m", "validation.paper1.part2_protocol.monitoring_gate", "--lock-file", str(lock_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert ok_proc.returncode == 0
    assert "MONITORING_GATE_READY_OUTCOME_BLINDED" in ok_proc.stdout

    # Monitoring gate --compute-effects hard-refuses with non-zero exit & OutcomePeekingViolationError
    bad_proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "validation.paper1.part2_protocol.monitoring_gate",
            "--lock-file",
            str(lock_file),
            "--compute-effects",
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert bad_proc.returncode != 0
    assert "OutcomePeekingViolationError" in bad_proc.stderr

    # Locked analysis without --synthetic-dry-run hard-refuses
    refuse_e8 = subprocess.run(
        [sys.executable, "-m", "validation.paper1.part2_protocol.locked_analysis", "--lock-file", str(lock_file)],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert refuse_e8.returncode != 0
    assert "LockedProtocolViolationError" in refuse_e8.stderr

    # Locked analysis --synthetic-dry-run succeeds and prints watermark
    dry_e8 = subprocess.run(
        [
            sys.executable,
            "-m",
            "validation.paper1.part2_protocol.locked_analysis",
            "--lock-file",
            str(lock_file),
            "--synthetic-dry-run",
            "--n-perm",
            "199",
        ],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
    )
    assert dry_e8.returncode == 0
    assert DRY_RUN_WATERMARK in dry_e8.stdout
