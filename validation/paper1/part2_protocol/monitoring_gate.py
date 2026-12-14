"""Workstream E7: Blinded Operational Monitoring Gate (Hard-Refuses Outcome Peeking).

Strict governance invariant:
  While lock_status != "UNLOCKED_BY_CUSTODIAN", this script computes ONLY
  outcome-blinded operational monitoring metrics:
    - Ingestion coverage & table presence
    - Column missingness & E2 schema integrity
    - Assignment implementation compliance (rule-engine active rate)
    - Aggregate operational attrition
    - Pre-treatment baseline randomization balance (pre-treatment covariates ONLY)
    - Washout window compliance
    - Non-outcome-peeking operational safety-stop circuit breakers

  Any attempt to compute treatment effects, arm-level outcome comparisons, or
  significance tests while locked raises OutcomePeekingViolationError (a RuntimeError).
"""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import pandas as pd

from . import LIVE_EXECUTION_STATUS, PROTOCOL_ID
from .randomization import (
    DEFAULT_STRAT_COVARIATES,
    audit_washout_windows,
    check_covariate_balance,
)
from .schema import ALL_CLAIM_TIERS, evaluate_data_access_gate

LOCK_UNLOCKED_TOKEN = "UNLOCKED_BY_CUSTODIAN"

# Columns strictly banned from any arm-grouped summary inside the E7 monitoring gate
FORBIDDEN_OUTCOME_COLUMNS = frozenset(
    {
        "regulatory_loss",
        "prudential_breach_penalty",
        "intervention_cost",
        "pricing_error",
        "pricing_error_var",
        "realized_feedback_budget",
        "post_restriction_root",
        "stability_margin",
        "class_flow_response",
        "dealer_adverse_selection_bps",
        "dealer_inventory_notional",
        "liquidation_loss_usd",
        "liquidation_incidence",
        "max_drawdown",
        "net_pnl_after_fees_usd",
        "net_pnl_before_fees_usd",
        "slippage_bps",
        "realized_leverage",
        "margin_utilization",
        "turnover",
        "outcome",
        "y",
        "Y",
    }
)


class OutcomePeekingViolationError(RuntimeError):
    """Hard governance failure raised whenever outcome analysis is attempted before custodian unlock."""


@dataclass
class SafetyStopThresholds:
    max_matching_engine_downtime_minutes: float = 15.0
    max_custodian_feed_lag_seconds: float = 300.0
    max_systemic_circuit_breaker_halts: int = 3
    min_operational_compliance_rate: float = 0.70
    max_aggregate_attrition_rate: float = 0.20
    max_required_column_missingness: float = 0.02


@dataclass
class MonitoringReport:
    protocol_id: str
    audit_timestamp_utc: str
    audit_scope: str
    lock_status: str
    live_execution_status: str
    outcome_peeking_performed: bool
    treatment_effects_computed: bool
    coverage_summary: dict[str, Any]
    missingness_summary: dict[str, dict[str, float]]
    compliance_summary: dict[str, Any]
    attrition_summary: dict[str, Any]
    baseline_balance_audit: dict[str, Any]
    washout_audit: dict[str, Any] | None
    e2_schema_gate_summary: dict[str, Any] | None
    safety_stops_triggered: list[dict[str, Any]] = field(default_factory=list)
    overall_operational_status: str = "GREEN"

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


class MonitoringGate:
    """Enforces E7 separation between operational monitoring and locked outcome analysis."""

    def __init__(
        self,
        lock_state: Mapping[str, Any],
        thresholds: SafetyStopThresholds | None = None,
    ) -> None:
        self.lock_state = dict(lock_state)
        self.thresholds = thresholds or SafetyStopThresholds()

    @classmethod
    def from_lock_file(
        cls,
        lock_file: str | Path,
        thresholds: SafetyStopThresholds | None = None,
    ) -> "MonitoringGate":
        payload = json.loads(Path(lock_file).read_text(encoding="utf-8"))
        return cls(lock_state=payload, thresholds=thresholds)

    @property
    def lock_status(self) -> str:
        return str(self.lock_state.get("lock_status", "LOCKED_UNKNOWN"))

    def _refuse_if_locked(self, attempted_operation: str) -> None:
        if self.lock_status != LOCK_UNLOCKED_TOKEN:
            raise OutcomePeekingViolationError(
                f"E7 GOVERNANCE HARD-BLOCK: Attempted '{attempted_operation}' while "
                f"lock_status='{self.lock_status}' (must be '{LOCK_UNLOCKED_TOKEN}'). "
                "Outcome peeking, treatment-effect estimation, and significance testing "
                "are strictly prohibited prior to independent custodian unlock."
            )

    def compute_treatment_effects(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly forbidden in monitoring gate; hard-refuses with RuntimeError while locked."""
        self._refuse_if_locked("compute_treatment_effects")
        raise OutcomePeekingViolationError(
            "E7 SEPARATION RULE: Even after unlock, treatment effects must be computed "
            "exclusively via locked_analysis.py (E8), never inside monitoring_gate.py."
        )

    def run_significance_test(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly forbidden in monitoring gate; hard-refuses with RuntimeError while locked."""
        self._refuse_if_locked("run_significance_test")
        raise OutcomePeekingViolationError(
            "E7 SEPARATION RULE: Significance tests are prohibited inside monitoring_gate.py; "
            "use locked_analysis.py (E8) after custodian unlock."
        )

    def summarize_outcomes_by_arm(self, *args: Any, **kwargs: Any) -> Any:
        """Strictly forbidden in monitoring gate; hard-refuses with RuntimeError while locked."""
        self._refuse_if_locked("summarize_outcomes_by_arm")
        raise OutcomePeekingViolationError(
            "E7 SEPARATION RULE: Outcome summaries by arm are prohibited in monitoring_gate.py."
        )

    def run_monitoring_audit(
        self,
        assigned_clusters_df: pd.DataFrame,
        operational_log_df: pd.DataFrame,
        expected_cluster_periods: int,
        telemetry_metrics: Mapping[str, float | int] | None = None,
        schedule_df: pd.DataFrame | None = None,
        e2_tables: Mapping[str, pd.DataFrame | None] | None = None,
        treatment_start_ts: str | pd.Timestamp | None = None,
        strat_covariates: Sequence[str] = DEFAULT_STRAT_COVARIATES,
        allow_outcome_columns_dropped: bool = True,
    ) -> MonitoringReport:
        """Execute blinded operational monitoring audit.

        Any post-treatment outcome columns present in operational_log_df or assigned_clusters_df
        are explicitly stripped (or rejected if allow_outcome_columns_dropped=False) so that
        no outcome information can ever leak into monitoring outputs.
        """
        leaked_in_assigned = FORBIDDEN_OUTCOME_COLUMNS.intersection(assigned_clusters_df.columns)
        leaked_in_ops = FORBIDDEN_OUTCOME_COLUMNS.intersection(operational_log_df.columns)
        if not allow_outcome_columns_dropped and (leaked_in_assigned or leaked_in_ops):
            raise OutcomePeekingViolationError(
                f"E7 BLINDING VIOLATION: Outcome columns detected in monitoring inputs: "
                f"assigned={sorted(leaked_in_assigned)}, ops={sorted(leaked_in_ops)}."
            )

        # Explicitly strip any forbidden outcome columns before computation
        clean_assigned = assigned_clusters_df.drop(
            columns=list(leaked_in_assigned), errors="ignore"
        ).copy()
        clean_ops = operational_log_df.drop(
            columns=list(leaked_in_ops), errors="ignore"
        ).copy()

        required_ops = {"cluster_id", "period_id", "rule_applied", "cluster_active"}
        missing_ops = required_ops - set(clean_ops.columns)
        if missing_ops:
            raise ValueError(
                f"operational_log_df missing required monitoring columns: {sorted(missing_ops)}"
            )

        # 1. Coverage summary (aggregate operational receipt rate)
        observed_cluster_periods = int(len(clean_ops))
        coverage_rate = (
            observed_cluster_periods / float(expected_cluster_periods)
            if expected_cluster_periods > 0
            else 0.0
        )
        unique_clusters_seen = int(clean_ops["cluster_id"].nunique())
        total_enrolled_clusters = int(clean_assigned["cluster_id"].nunique())

        coverage_summary = {
            "expected_cluster_periods": int(expected_cluster_periods),
            "observed_cluster_periods": observed_cluster_periods,
            "period_coverage_rate": round(coverage_rate, 4),
            "enrolled_clusters": total_enrolled_clusters,
            "reporting_clusters": unique_clusters_seen,
            "cluster_reporting_rate": round(
                unique_clusters_seen / max(total_enrolled_clusters, 1), 4
            ),
            "stripped_outcome_columns_count": len(leaked_in_assigned) + len(leaked_in_ops),
        }

        # 2. Missingness summary (strictly on non-outcome operational columns)
        missingness_summary: dict[str, dict[str, float]] = {
            "assigned_clusters": {
                col: round(float(clean_assigned[col].isna().mean()), 5)
                for col in clean_assigned.columns
            },
            "operational_log": {
                col: round(float(clean_ops[col].isna().mean()), 5)
                for col in clean_ops.columns
            },
        }

        # 3. Assignment compliance summary (aggregate rule-engine active rate — NEVER outcome-linked)
        active_ops = clean_ops[clean_ops["cluster_active"].astype(bool)]
        overall_compliance = (
            float(active_ops["rule_applied"].astype(bool).mean())
            if len(active_ops) > 0
            else 0.0
        )
        compliance_summary = {
            "active_cluster_periods": int(len(active_ops)),
            "rule_engine_compliance_rate": round(overall_compliance, 4),
            "meets_min_compliance_threshold": (
                overall_compliance >= self.thresholds.min_operational_compliance_rate
            ),
        }

        # 4. Aggregate operational attrition (strictly pooled across arms, never outcome-stratified)
        attrition_rate = 1.0 - float(clean_ops["cluster_active"].astype(bool).mean()) if len(clean_ops) > 0 else 1.0
        attrition_summary = {
            "aggregate_attrition_rate": round(attrition_rate, 4),
            "within_attrition_tolerance": (
                attrition_rate <= self.thresholds.max_aggregate_attrition_rate
            ),
        }

        # 5. Pre-treatment baseline balance audit (pre-treatment covariates ONLY)
        balance_report = check_covariate_balance(
            clean_assigned, covariates=strat_covariates, n_perm=299, seed=20261216
        ).to_dict()

        # 6. Optional washout audit
        washout_res = (
            audit_washout_windows(schedule_df) if schedule_df is not None else None
        )

        # 7. Optional E2 schema integrity audit (structural & provenance only — zero outcome summaries)
        e2_summary = None
        if e2_tables is not None and treatment_start_ts is not None:
            gate = evaluate_data_access_gate(
                e2_tables,
                treatment_start_ts=treatment_start_ts,
                requested_claim_tiers=ALL_CLAIM_TIERS,
                strict_mode=False,
            )
            e2_summary = {
                "schema_valid_for_all_tiers": gate.schema_valid_for_requested_claims,
                "permitted_claim_tiers": gate.permitted_claim_tiers,
                "stripped_claim_tiers_keys": sorted(gate.stripped_claim_tiers.keys()),
                "n_violations": len(gate.violations),
                "table_row_counts": gate.table_row_counts,
            }

        # 8. Non-outcome-peeking operational safety-stop triggers
        safety_stops: list[dict[str, Any]] = []
        telemetry = dict(telemetry_metrics or {})

        downtime = float(telemetry.get("matching_engine_downtime_minutes", 0.0))
        if downtime > self.thresholds.max_matching_engine_downtime_minutes:
            safety_stops.append(
                {
                    "trigger": "MATCHING_ENGINE_DOWNTIME",
                    "observed": downtime,
                    "threshold": self.thresholds.max_matching_engine_downtime_minutes,
                    "action": "PAUSE_ROLLOUT_AND_NOTIFY_CUSTODIAN",
                }
            )

        feed_lag = float(telemetry.get("custodian_feed_lag_seconds", 0.0))
        if feed_lag > self.thresholds.max_custodian_feed_lag_seconds:
            safety_stops.append(
                {
                    "trigger": "CUSTODIAN_FEED_LAG",
                    "observed": feed_lag,
                    "threshold": self.thresholds.max_custodian_feed_lag_seconds,
                    "action": "HALT_INGESTION_VERIFY_AUDIT_TRAIL",
                }
            )

        cb_halts = int(telemetry.get("systemic_circuit_breaker_halts", 0))
        if cb_halts > self.thresholds.max_systemic_circuit_breaker_halts:
            safety_stops.append(
                {
                    "trigger": "SYSTEMIC_CIRCUIT_BREAKER_HALTS",
                    "observed": cb_halts,
                    "threshold": self.thresholds.max_systemic_circuit_breaker_halts,
                    "action": "IMMEDIATE_SAFETY_PAUSE_NO_OUTCOME_PEEK",
                }
            )

        if overall_compliance < self.thresholds.min_operational_compliance_rate:
            safety_stops.append(
                {
                    "trigger": "LOW_OPERATIONAL_COMPLIANCE",
                    "observed": round(overall_compliance, 4),
                    "threshold": self.thresholds.min_operational_compliance_rate,
                    "action": "RULE_ENGINE_ENGINEERING_AUDIT",
                }
            )

        if attrition_rate > self.thresholds.max_aggregate_attrition_rate:
            safety_stops.append(
                {
                    "trigger": "HIGH_AGGREGATE_ATTRITION",
                    "observed": round(attrition_rate, 4),
                    "threshold": self.thresholds.max_aggregate_attrition_rate,
                    "action": "LOG_PROTOCOL_DEVIATION_TO_CUSTODIAN",
                }
            )

        max_miss = max(
            (max(cols.values(), default=0.0) for cols in missingness_summary.values()),
            default=0.0,
        )
        if max_miss > self.thresholds.max_required_column_missingness:
            safety_stops.append(
                {
                    "trigger": "EXCESS_OPERATIONAL_MISSINGNESS",
                    "observed": round(max_miss, 5),
                    "threshold": self.thresholds.max_required_column_missingness,
                    "action": "DATA_PIPELINE_REPAIR_BEFORE_LOCK_CLOSE",
                }
            )

        if washout_res is not None and not washout_res["passed"]:
            safety_stops.append(
                {
                    "trigger": "WASHOUT_WINDOW_VIOLATION",
                    "observed": washout_res["n_violations"],
                    "threshold": 0,
                    "action": "FLAG_CONTAMINATED_PERIODS_TO_CUSTODIAN",
                }
            )

        status = "SAFETY_STOP_TRIGGERED" if safety_stops else "GREEN"
        return MonitoringReport(
            protocol_id=PROTOCOL_ID,
            audit_timestamp_utc=datetime.now(timezone.utc).isoformat(),
            audit_scope="MONITORING_ONLY_OUTCOME_BLINDED",
            lock_status=self.lock_status,
            live_execution_status=LIVE_EXECUTION_STATUS,
            outcome_peeking_performed=False,
            treatment_effects_computed=False,
            coverage_summary=coverage_summary,
            missingness_summary=missingness_summary,
            compliance_summary=compliance_summary,
            attrition_summary=attrition_summary,
            baseline_balance_audit=balance_report,
            washout_audit=washout_res,
            e2_schema_gate_summary=e2_summary,
            safety_stops_triggered=safety_stops,
            overall_operational_status=status,
        )


def _cli() -> None:
    parser = argparse.ArgumentParser(
        description="Paper 1 Part II (E7): Blinded Operational Monitoring Gate."
    )
    parser.add_argument(
        "--lock-file",
        required=True,
        help="Path to PRE_REGISTRATION_LOCK.json",
    )
    parser.add_argument(
        "--compute-effects",
        action="store_true",
        help="Prohibited flag (exists to verify hard-refusal governance).",
    )
    parser.add_argument(
        "--significance-test",
        action="store_true",
        help="Prohibited flag (exists to verify hard-refusal governance).",
    )
    args = parser.parse_args()
    gate = MonitoringGate.from_lock_file(args.lock_file)
    if args.compute_effects:
        gate.compute_treatment_effects()
    if args.significance_test:
        gate.run_significance_test()
    print(
        json.dumps(
            {
                "protocol_id": PROTOCOL_ID,
                "lock_status": gate.lock_status,
                "status": "MONITORING_GATE_READY_OUTCOME_BLINDED",
                "live_execution_status": LIVE_EXECUTION_STATUS,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    _cli()
