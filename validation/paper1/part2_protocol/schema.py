"""Workstream E2: Participant-Level Relational Data Schema & Strict Data-Access Gate.

Enforces the exact 7-table schema required for credible participant-level causal
inference in Paper 1 Part II:
  1. participants_owner_map   (custodian-held beneficial-owner linkage)
  2. orders_executions        (order & execution audit trail)
  3. positions_equity_margin  (directly observed account equity, positions, leverage)
  4. liquidations             (verified-ownership forced liquidation events)
  5. fees_funding_transfers   (fees, funding, external cashflows, net PnL)
  6. class_assignments        (pre-treatment locked operational class tags)
  7. market_fundamental_proxy (independently measured fundamental benchmark)

Hard governance rules enforced by code:
  - Prohibits relabelling pseudonymous addresses as beneficial owners.
  - Prohibits imputing leverage without directly observed account equity.
  - Prohibits post-treatment class assignment / relabelling.
  - Prohibits claiming direct pricing-error measurement from a trailing price filter alone.
  - Data-Access Gate explicitly strips PARTICIPANT_LIQUIDATION and PARTICIPANT_WELFARE
    claims whenever verified equity or liquidation ownership is unavailable.
"""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass, field
from typing import Any, Mapping, Sequence

import numpy as np
import pandas as pd


# Claim tiers governed by the E2 Data-Access Gate
CLAIM_TIER_PRUDENTIAL_MARKET = "PRUDENTIAL_MARKET"
CLAIM_TIER_MECHANISM_DECOMPOSITION = "MECHANISM_DECOMPOSITION"
CLAIM_TIER_PARTICIPANT_LIQUIDATION = "PARTICIPANT_LIQUIDATION"
CLAIM_TIER_PARTICIPANT_WELFARE = "PARTICIPANT_WELFARE"

ALL_CLAIM_TIERS = (
    CLAIM_TIER_PRUDENTIAL_MARKET,
    CLAIM_TIER_MECHANISM_DECOMPOSITION,
    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
    CLAIM_TIER_PARTICIPANT_WELFARE,
)

# Allowed & prohibited domain values
VALID_OWNER_VERIFICATION_METHODS = frozenset(
    {
        "KYC_CUSTODIAN",
        "CLEARING_MEMBER_LEI",
        "EXPERIMENTAL_LAB_REGISTRY",
    }
)
PROHIBITED_OWNER_VERIFICATION_METHODS = frozenset(
    {
        "PSEUDONYMOUS_ADDRESS_ONLY",
        "WALLET_HEURISTIC_ONLY",
        "UNVERIFIED",
    }
)

VALID_EQUITY_SOURCES = frozenset(
    {
        "CUSTODIAN_LEDGER",
        "CLEARING_HOUSE_MARGIN_REPORT",
        "EXPERIMENTAL_ACCOUNT_LEDGER",
    }
)
PROHIBITED_EQUITY_SOURCES = frozenset(
    {
        "IMPUTED_FROM_NOTIONAL",
        "INFERRED_FROM_MARGIN_ONLY",
        "UNOBSERVED",
    }
)

VALID_FUNDAMENTAL_SOURCES = frozenset(
    {
        "CROSS_VENUE_SPOT_ORACLE",
        "NAV_ETF_BASKET",
        "EXPERIMENTAL_TRUE_FUNDAMENTAL",
        "REGULATED_PRIMARY_REFERENCE_EXCHANGE",
    }
)
PROHIBITED_FUNDAMENTAL_SOURCES = frozenset(
    {
        "TRAILING_PRICE_FILTER_ONLY",
        "IN_SAMPLE_SMOOTHED_PRICE",
    }
)

VALID_CLASS_IDS = frozenset(
    {
        "FAST_FEEDBACK",
        "SLOW_REBALANCING",
        "MARKET_MAKER",
        "DISCRETIONARY_OTHER",
    }
)

# Regex detecting raw EVM / hex / Solana-like raw addresses conflated as owner IDs
RAW_HEX_ADDRESS_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
RAW_LONG_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")

TABLE_SCHEMAS: dict[str, dict[str, Any]] = {
    "participants_owner_map": {
        "required_columns": (
            "beneficial_owner_id",
            "account_id",
            "venue_id",
            "owner_verification_method",
            "owner_linkage_confidence",
            "raw_address_flag",
            "is_multi_account_consolidated",
            "effective_start_ts",
            "effective_end_ts",
        ),
        "non_null_columns": (
            "beneficial_owner_id",
            "account_id",
            "venue_id",
            "owner_verification_method",
            "owner_linkage_confidence",
            "raw_address_flag",
            "effective_start_ts",
        ),
        "custodian_restricted": True,
    },
    "orders_executions": {
        "required_columns": (
            "execution_id",
            "order_id",
            "account_id",
            "beneficial_owner_id",
            "cluster_id",
            "asset_id",
            "venue_id",
            "timestamp_utc",
            "side",
            "order_type",
            "quantity",
            "exec_price",
            "mid_price_pre",
            "notional_usd",
            "is_maker",
            "slippage_bps",
            "class_id",
        ),
        "non_null_columns": (
            "execution_id",
            "order_id",
            "account_id",
            "beneficial_owner_id",
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "side",
            "quantity",
            "exec_price",
            "notional_usd",
            "class_id",
        ),
        "custodian_restricted": False,
    },
    "positions_equity_margin": {
        "required_columns": (
            "snapshot_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "signed_position_notional",
            "gross_position_notional",
            "account_equity_usd",
            "equity_observation_source",
            "initial_margin_usd",
            "maintenance_margin_usd",
            "realized_leverage",
            "margin_utilization",
        ),
        "non_null_columns": (
            "snapshot_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "timestamp_utc",
            "gross_position_notional",
            "account_equity_usd",
            "equity_observation_source",
            "realized_leverage",
            "margin_utilization",
        ),
        "custodian_restricted": False,
    },
    "liquidations": {
        "required_columns": (
            "liquidation_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "liquidated_notional_usd",
            "liquidation_loss_usd",
            "liquidation_fee_usd",
            "equity_pre_liq_usd",
            "equity_post_liq_usd",
            "ownership_verified",
        ),
        "non_null_columns": (
            "liquidation_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "timestamp_utc",
            "liquidated_notional_usd",
            "liquidation_loss_usd",
            "ownership_verified",
        ),
        "custodian_restricted": False,
    },
    "fees_funding_transfers": {
        "required_columns": (
            "transfer_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "trading_fee_usd",
            "funding_payment_usd",
            "rebate_usd",
            "external_deposit_withdrawal_usd",
            "net_pnl_before_fees_usd",
            "net_pnl_after_fees_usd",
        ),
        "non_null_columns": (
            "transfer_id",
            "beneficial_owner_id",
            "account_id",
            "cluster_id",
            "timestamp_utc",
            "trading_fee_usd",
            "net_pnl_before_fees_usd",
            "net_pnl_after_fees_usd",
        ),
        "custodian_restricted": False,
    },
    "class_assignments": {
        "required_columns": (
            "beneficial_owner_id",
            "cluster_id",
            "pre_experiment_window_id",
            "class_id",
            "assignment_timestamp_utc",
            "assignment_rule_version",
            "baseline_memory_rate_eta",
            "baseline_weight_w",
            "relabel_audit_hash",
        ),
        "non_null_columns": (
            "beneficial_owner_id",
            "cluster_id",
            "pre_experiment_window_id",
            "class_id",
            "assignment_timestamp_utc",
            "assignment_rule_version",
        ),
        "custodian_restricted": False,
    },
    "market_fundamental_proxy": {
        "required_columns": (
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "market_price",
            "fundamental_proxy_price",
            "fundamental_source_type",
            "pricing_error",
            "dealer_inventory_notional",
            "dealer_adverse_selection_bps",
            "bid_ask_spread_bps",
            "realized_volatility",
        ),
        "non_null_columns": (
            "cluster_id",
            "asset_id",
            "timestamp_utc",
            "market_price",
            "fundamental_proxy_price",
            "fundamental_source_type",
            "pricing_error",
        ),
        "custodian_restricted": False,
    },
}


class SchemaViolationError(ValueError):
    """Raised when an E2 relational schema invariant is violated."""


class DataAccessGateError(PermissionError):
    """Raised when requested claim tiers exceed what E2 data provenance permits."""


@dataclass
class Violation:
    code: str
    table: str
    severity: str  # "HARD_REJECT" | "GATE_STRIP" | "WARNING"
    message: str
    affected_claims: tuple[str, ...] = ()


@dataclass
class DataAccessGateReport:
    schema_valid_for_requested_claims: bool
    permitted_claim_tiers: list[str]
    stripped_claim_tiers: dict[str, list[str]]
    violations: list[Violation] = field(default_factory=list)
    table_row_counts: dict[str, int] = field(default_factory=dict)
    owner_linkage_verified: bool = False
    equity_directly_observed: bool = False
    liquidation_ownership_verified: bool = False
    independent_fundamental_verified: bool = False
    pre_treatment_class_lock_verified: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_valid_for_requested_claims": self.schema_valid_for_requested_claims,
            "permitted_claim_tiers": self.permitted_claim_tiers,
            "stripped_claim_tiers": self.stripped_claim_tiers,
            "violations": [asdict(v) for v in self.violations],
            "table_row_counts": self.table_row_counts,
            "owner_linkage_verified": self.owner_linkage_verified,
            "equity_directly_observed": self.equity_directly_observed,
            "liquidation_ownership_verified": self.liquidation_ownership_verified,
            "independent_fundamental_verified": self.independent_fundamental_verified,
            "pre_treatment_class_lock_verified": self.pre_treatment_class_lock_verified,
        }


def _to_utc_series(series: pd.Series) -> pd.Series:
    return pd.to_datetime(series, utc=True, errors="coerce")


def _validate_table_columns(
    table_name: str,
    df: pd.DataFrame,
    violations: list[Violation],
) -> bool:
    spec = TABLE_SCHEMAS[table_name]
    missing_cols = [c for c in spec["required_columns"] if c not in df.columns]
    if missing_cols:
        violations.append(
            Violation(
                code="MISSING_REQUIRED_COLUMNS",
                table=table_name,
                severity="HARD_REJECT",
                message=f"Missing required columns: {missing_cols}",
                affected_claims=ALL_CLAIM_TIERS,
            )
        )
        return False

    for col in spec["non_null_columns"]:
        n_null = int(df[col].isna().sum())
        if n_null > 0:
            violations.append(
                Violation(
                    code="NULL_IN_REQUIRED_COLUMN",
                    table=table_name,
                    severity="HARD_REJECT",
                    message=f"Column '{col}' contains {n_null} null/NaN values.",
                    affected_claims=ALL_CLAIM_TIERS,
                )
            )
    return True


def validate_owner_map(
    df: pd.DataFrame,
    violations: list[Violation],
    min_confidence: float = 0.99,
) -> bool:
    """Validate custodian beneficial-owner table; hard-rejects pseudonymous address conflation."""
    if df is None or len(df) == 0:
        violations.append(
            Violation(
                code="MISSING_OWNER_MAP",
                table="participants_owner_map",
                severity="GATE_STRIP",
                message="participants_owner_map is missing or empty; beneficial-owner linkage unverified.",
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                    CLAIM_TIER_MECHANISM_DECOMPOSITION,
                ),
            )
        )
        return False

    if not _validate_table_columns("participants_owner_map", df, violations):
        return False

    ok = True
    # 1. Hard prohibition on pseudonymous address conflation
    methods = set(df["owner_verification_method"].astype(str).unique())
    bad_methods = methods - VALID_OWNER_VERIFICATION_METHODS
    if bad_methods:
        ok = False
        violations.append(
            Violation(
                code="PSEUDONYMOUS_OR_UNVERIFIED_OWNER_METHOD",
                table="participants_owner_map",
                severity="HARD_REJECT",
                message=(
                    f"Prohibited owner_verification_method values detected: {sorted(bad_methods)}. "
                    "Relabelling pseudonymous addresses as beneficial owners is strictly forbidden (E2)."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                    CLAIM_TIER_MECHANISM_DECOMPOSITION,
                ),
            )
        )

    # 2. Raw address flag MUST be False
    raw_flag_count = int(df["raw_address_flag"].astype(bool).sum())
    if raw_flag_count > 0:
        ok = False
        violations.append(
            Violation(
                code="RAW_ADDRESS_FLAG_TRUE",
                table="participants_owner_map",
                severity="HARD_REJECT",
                message=(
                    f"{raw_flag_count} rows have raw_address_flag=True. "
                    "Raw wallet/blockchain addresses cannot substitute for beneficial_owner_id."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    # 3. Inspect beneficial_owner_id strings for raw EVM/hex wallet patterns
    owner_ids = df["beneficial_owner_id"].astype(str)
    hex_like = owner_ids.apply(
        lambda s: bool(RAW_HEX_ADDRESS_RE.match(s) or RAW_LONG_HEX_RE.match(s))
    )
    if bool(hex_like.any()):
        ok = False
        violations.append(
            Violation(
                code="RAW_WALLET_PATTERN_AS_OWNER_ID",
                table="participants_owner_map",
                severity="HARD_REJECT",
                message=(
                    f"{int(hex_like.sum())} beneficial_owner_id values match raw wallet hex patterns. "
                    "Use custodian-issued opaque beneficial-owner identifiers (e.g. 'BO_...')."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    # 4. Linkage confidence threshold
    low_conf = int((df["owner_linkage_confidence"].astype(float) < min_confidence).sum())
    if low_conf > 0:
        ok = False
        violations.append(
            Violation(
                code="LOW_OWNER_LINKAGE_CONFIDENCE",
                table="participants_owner_map",
                severity="HARD_REJECT",
                message=(
                    f"{low_conf} rows have owner_linkage_confidence < {min_confidence:.2f}."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    # 5. Unique mapping: one account_id maps to one active beneficial_owner_id per venue
    acct_owner_nunique = df.groupby(["venue_id", "account_id"])["beneficial_owner_id"].nunique()
    ambiguous = int((acct_owner_nunique > 1).sum())
    if ambiguous > 0:
        ok = False
        violations.append(
            Violation(
                code="AMBIGUOUS_ACCOUNT_OWNER_MAPPING",
                table="participants_owner_map",
                severity="HARD_REJECT",
                message=f"{ambiguous} (venue_id, account_id) pairs map to multiple beneficial owners.",
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    return ok


def validate_positions_equity_margin(
    df: pd.DataFrame | None,
    violations: list[Violation],
    leverage_rel_tol: float = 0.02,
) -> bool:
    """Validate direct observation of account equity and consistency of realized leverage."""
    if df is None or len(df) == 0:
        violations.append(
            Violation(
                code="MISSING_EQUITY_MARGIN_TABLE",
                table="positions_equity_margin",
                severity="GATE_STRIP",
                message=(
                    "positions_equity_margin table is absent or empty. "
                    "Leverage, liquidation, and participant-welfare claims MUST be stripped (E2 Gate)."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )
        return False

    if not _validate_table_columns("positions_equity_margin", df, violations):
        return False

    ok = True
    # 1. Hard prohibition against imputed equity / leverage without equity
    sources = set(df["equity_observation_source"].astype(str).unique())
    bad_sources = sources - VALID_EQUITY_SOURCES
    if bad_sources:
        ok = False
        violations.append(
            Violation(
                code="IMPUTED_OR_INVALID_EQUITY_SOURCE",
                table="positions_equity_margin",
                severity="HARD_REJECT",
                message=(
                    f"Prohibited equity_observation_source values: {sorted(bad_sources)}. "
                    "Imputing leverage without directly observed account equity is strictly forbidden (E2)."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    # 2. Check numerical consistency between gross_position_notional / account_equity_usd and realized_leverage
    equity = df["account_equity_usd"].astype(float).to_numpy()
    gross = df["gross_position_notional"].astype(float).to_numpy()
    lev = df["realized_leverage"].astype(float).to_numpy()

    if np.any(gross < -1e-9):
        ok = False
        violations.append(
            Violation(
                code="NEGATIVE_GROSS_NOTIONAL",
                table="positions_equity_margin",
                severity="HARD_REJECT",
                message="gross_position_notional contains negative values.",
                affected_claims=(CLAIM_TIER_PARTICIPANT_WELFARE,),
            )
        )

    pos_mask = equity > 1e-6
    if np.any(pos_mask):
        implied_lev = gross[pos_mask] / equity[pos_mask]
        rel_err = np.abs(lev[pos_mask] - implied_lev) / np.maximum(1.0, implied_lev)
        n_mismatch = int(np.sum(rel_err > leverage_rel_tol))
        if n_mismatch > 0:
            ok = False
            violations.append(
                Violation(
                    code="LEVERAGE_EQUITY_IDENTITY_VIOLATION",
                    table="positions_equity_margin",
                    severity="HARD_REJECT",
                    message=(
                        f"{n_mismatch} rows violate realized_leverage == gross_position_notional / "
                        f"account_equity_usd beyond tolerance {leverage_rel_tol:.2%}."
                    ),
                    affected_claims=(
                        CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                        CLAIM_TIER_PARTICIPANT_WELFARE,
                    ),
                )
            )

    return ok


def validate_liquidations(
    df: pd.DataFrame | None,
    violations: list[Violation],
) -> bool:
    """Validate forced-liquidation ownership provenance."""
    if df is None:
        violations.append(
            Violation(
                code="MISSING_LIQUIDATIONS_TABLE",
                table="liquidations",
                severity="GATE_STRIP",
                message=(
                    "liquidations table is absent. Liquidation and participant-welfare "
                    "claims MUST be stripped (E2 Gate)."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )
        return False

    if not _validate_table_columns("liquidations", df, violations):
        return False

    if len(df) == 0:
        # Zero observed liquidations with a valid schema is legally possible in low-vol regimes
        return True

    ok = True
    unverified = int((~df["ownership_verified"].astype(bool)).sum())
    if unverified > 0:
        ok = False
        violations.append(
            Violation(
                code="UNVERIFIED_LIQUIDATION_OWNERSHIP",
                table="liquidations",
                severity="GATE_STRIP",
                message=(
                    f"{unverified} liquidation records lack ownership_verified=True. "
                    "Liquidation ownership and participant welfare claims MUST be stripped (E2 Gate)."
                ),
                affected_claims=(
                    CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                    CLAIM_TIER_PARTICIPANT_WELFARE,
                ),
            )
        )

    if bool((df["liquidated_notional_usd"].astype(float) < 0).any()):
        ok = False
        violations.append(
            Violation(
                code="NEGATIVE_LIQUIDATED_NOTIONAL",
                table="liquidations",
                severity="HARD_REJECT",
                message="liquidated_notional_usd contains negative values.",
                affected_claims=(CLAIM_TIER_PARTICIPANT_LIQUIDATION,),
            )
        )

    return ok


def validate_class_assignments(
    df: pd.DataFrame | None,
    treatment_start_ts: str | pd.Timestamp,
    violations: list[Violation],
) -> bool:
    """Validate pre-treatment class locks (no post-treatment relabelling)."""
    if df is None or len(df) == 0:
        violations.append(
            Violation(
                code="MISSING_CLASS_ASSIGNMENTS",
                table="class_assignments",
                severity="HARD_REJECT",
                message="class_assignments table is missing or empty; T-C arm and class flows cannot be audited.",
                affected_claims=(
                    CLAIM_TIER_MECHANISM_DECOMPOSITION,
                    CLAIM_TIER_PRUDENTIAL_MARKET,
                ),
            )
        )
        return False

    if not _validate_table_columns("class_assignments", df, violations):
        return False

    ok = True
    t_start = pd.Timestamp(treatment_start_ts)
    if t_start.tzinfo is None:
        t_start = t_start.tz_localize("UTC")
    else:
        t_start = t_start.tz_convert("UTC")

    assign_ts = _to_utc_series(df["assignment_timestamp_utc"])
    if bool(assign_ts.isna().any()):
        ok = False
        violations.append(
            Violation(
                code="INVALID_ASSIGNMENT_TIMESTAMP",
                table="class_assignments",
                severity="HARD_REJECT",
                message="class_assignments contains unparseable assignment_timestamp_utc values.",
                affected_claims=ALL_CLAIM_TIERS,
            )
        )
    else:
        post_treat = int((assign_ts >= t_start).sum())
        if post_treat > 0:
            ok = False
            violations.append(
                Violation(
                    code="POST_TREATMENT_CLASS_RELABELLING",
                    table="class_assignments",
                    severity="HARD_REJECT",
                    message=(
                        f"{post_treat} class assignments have assignment_timestamp_utc >= "
                        f"treatment_start_ts ({t_start.isoformat()}). Class tags MUST be locked pre-treatment."
                    ),
                    affected_claims=ALL_CLAIM_TIERS,
                )
            )

    invalid_classes = set(df["class_id"].astype(str).unique()) - VALID_CLASS_IDS
    if invalid_classes:
        ok = False
        violations.append(
            Violation(
                code="UNKNOWN_CLASS_ID",
                table="class_assignments",
                severity="HARD_REJECT",
                message=f"Unknown class_id values not in pre-specified taxonomy: {sorted(invalid_classes)}.",
                affected_claims=ALL_CLAIM_TIERS,
            )
        )

    # Check uniqueness per (beneficial_owner_id, cluster_id)
    dup_count = int(df.duplicated(subset=["beneficial_owner_id", "cluster_id"]).sum())
    if dup_count > 0:
        ok = False
        violations.append(
            Violation(
                code="DUPLICATE_CLASS_ASSIGNMENT",
                table="class_assignments",
                severity="HARD_REJECT",
                message=f"{dup_count} duplicate (beneficial_owner_id, cluster_id) class assignments.",
                affected_claims=ALL_CLAIM_TIERS,
            )
        )

    return ok


def validate_market_fundamental_proxy(
    df: pd.DataFrame | None,
    violations: list[Violation],
) -> bool:
    """Validate independent fundamental benchmark; rejects trailing-price-filter-only proxy."""
    if df is None or len(df) == 0:
        violations.append(
            Violation(
                code="MISSING_FUNDAMENTAL_PROXY",
                table="market_fundamental_proxy",
                severity="HARD_REJECT",
                message="market_fundamental_proxy table is missing or empty.",
                affected_claims=(
                    CLAIM_TIER_PRUDENTIAL_MARKET,
                    CLAIM_TIER_MECHANISM_DECOMPOSITION,
                ),
            )
        )
        return False

    if not _validate_table_columns("market_fundamental_proxy", df, violations):
        return False

    ok = True
    sources = set(df["fundamental_source_type"].astype(str).unique())
    bad_sources = sources - VALID_FUNDAMENTAL_SOURCES
    if bad_sources:
        ok = False
        violations.append(
            Violation(
                code="INVALID_FUNDAMENTAL_PROXY_SOURCE",
                table="market_fundamental_proxy",
                severity="GATE_STRIP",
                message=(
                    f"Prohibited fundamental_source_type values: {sorted(bad_sources)}. "
                    "A trailing price filter is NOT an independently measured public fundamental."
                ),
                affected_claims=(CLAIM_TIER_MECHANISM_DECOMPOSITION,),
            )
        )

    # Check pricing_error matches log or level consistency (allow level or log-price error)
    m_price = df["market_price"].astype(float).to_numpy()
    f_price = df["fundamental_proxy_price"].astype(float).to_numpy()
    p_err = df["pricing_error"].astype(float).to_numpy()
    if np.any(m_price <= 0) or np.any(f_price <= 0):
        ok = False
        violations.append(
            Violation(
                code="NON_POSITIVE_PRICES",
                table="market_fundamental_proxy",
                severity="HARD_REJECT",
                message="market_price and fundamental_proxy_price must be strictly positive.",
                affected_claims=(
                    CLAIM_TIER_PRUDENTIAL_MARKET,
                    CLAIM_TIER_MECHANISM_DECOMPOSITION,
                ),
            )
        )
    else:
        level_err = np.abs(p_err - (m_price - f_price))
        log_err = np.abs(p_err - (np.log(m_price) - np.log(f_price)))
        if np.max(np.minimum(level_err, log_err)) > 1e-4:
            ok = False
            violations.append(
                Violation(
                    code="PRICING_ERROR_DEFINITION_MISMATCH",
                    table="market_fundamental_proxy",
                    severity="HARD_REJECT",
                    message=(
                        "pricing_error matches neither (market_price - fundamental_proxy_price) "
                        "nor log(market_price / fundamental_proxy_price) within 1e-4."
                    ),
                    affected_claims=(CLAIM_TIER_MECHANISM_DECOMPOSITION,),
                )
            )

    return ok


def validate_referential_integrity(
    tables: Mapping[str, pd.DataFrame | None],
    violations: list[Violation],
) -> None:
    """Verify beneficial_owner_id and account_id referential integrity against participants_owner_map."""
    owner_map = tables.get("participants_owner_map")
    if owner_map is None or len(owner_map) == 0:
        return
    if not {"beneficial_owner_id", "account_id"}.issubset(owner_map.columns):
        return

    valid_owners = set(owner_map["beneficial_owner_id"].astype(str).unique())
    valid_pairs = set(
        zip(
            owner_map["account_id"].astype(str),
            owner_map["beneficial_owner_id"].astype(str),
        )
    )

    for tname in (
        "orders_executions",
        "positions_equity_margin",
        "liquidations",
        "fees_funding_transfers",
        "class_assignments",
    ):
        df = tables.get(tname)
        if df is None or len(df) == 0:
            continue
        if "beneficial_owner_id" not in df.columns:
            continue
        orphans = set(df["beneficial_owner_id"].astype(str).unique()) - valid_owners
        if orphans:
            violations.append(
                Violation(
                    code="ORPHAN_BENEFICIAL_OWNER_ID",
                    table=tname,
                    severity="HARD_REJECT",
                    message=(
                        f"{len(orphans)} beneficial_owner_id values in '{tname}' "
                        "are missing from custodian participants_owner_map."
                    ),
                    affected_claims=(
                        CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                        CLAIM_TIER_PARTICIPANT_WELFARE,
                    ),
                )
            )
        if "account_id" in df.columns:
            pairs = set(
                zip(
                    df["account_id"].astype(str),
                    df["beneficial_owner_id"].astype(str),
                )
            )
            bad_pairs = pairs - valid_pairs
            if bad_pairs:
                violations.append(
                    Violation(
                        code="ACCOUNT_OWNER_LINKAGE_MISMATCH",
                        table=tname,
                        severity="HARD_REJECT",
                        message=(
                            f"{len(bad_pairs)} (account_id, beneficial_owner_id) pairs in '{tname}' "
                            "contradict custodian participants_owner_map."
                        ),
                        affected_claims=(
                            CLAIM_TIER_PARTICIPANT_LIQUIDATION,
                            CLAIM_TIER_PARTICIPANT_WELFARE,
                        ),
                    )
                )


def evaluate_data_access_gate(
    tables: Mapping[str, pd.DataFrame | None],
    treatment_start_ts: str | pd.Timestamp,
    requested_claim_tiers: Sequence[str] = ALL_CLAIM_TIERS,
    strict_mode: bool = False,
) -> DataAccessGateReport:
    """Run full E2 relational validation and enforce the Data-Access Gate.

    If verified equity or liquidation ownership is absent, PARTICIPANT_LIQUIDATION
    and PARTICIPANT_WELFARE are automatically stripped from permitted_claim_tiers.
    When strict_mode=True, any stripped or rejected requested claim raises
    DataAccessGateError.
    """
    violations: list[Violation] = []
    row_counts: dict[str, int] = {}
    for tname in TABLE_SCHEMAS:
        df = tables.get(tname)
        row_counts[tname] = 0 if df is None else int(len(df))

    # Validate core tables
    owner_ok = validate_owner_map(tables.get("participants_owner_map"), violations)
    equity_ok = validate_positions_equity_margin(
        tables.get("positions_equity_margin"), violations
    )
    liq_ok = validate_liquidations(tables.get("liquidations"), violations)
    class_ok = validate_class_assignments(
        tables.get("class_assignments"), treatment_start_ts, violations
    )
    fund_ok = validate_market_fundamental_proxy(
        tables.get("market_fundamental_proxy"), violations
    )

    # Validate orders_executions and fees_funding_transfers columns/values if present
    orders_df = tables.get("orders_executions")
    if orders_df is None or len(orders_df) == 0:
        violations.append(
            Violation(
                code="MISSING_ORDERS_EXECUTIONS",
                table="orders_executions",
                severity="HARD_REJECT",
                message="orders_executions table is missing or empty.",
                affected_claims=ALL_CLAIM_TIERS,
            )
        )
    else:
        _validate_table_columns("orders_executions", orders_df, violations)
        if "side" in orders_df.columns:
            bad_sides = set(orders_df["side"].astype(str).str.upper().unique()) - {
                "BUY",
                "SELL",
            }
            if bad_sides:
                violations.append(
                    Violation(
                        code="INVALID_ORDER_SIDE",
                        table="orders_executions",
                        severity="HARD_REJECT",
                        message=f"Invalid side values in orders_executions: {sorted(bad_sides)}.",
                        affected_claims=ALL_CLAIM_TIERS,
                    )
                )

    fees_df = tables.get("fees_funding_transfers")
    fees_ok = False
    if fees_df is None or len(fees_df) == 0:
        violations.append(
            Violation(
                code="MISSING_FEES_FUNDING_TRANSFERS",
                table="fees_funding_transfers",
                severity="GATE_STRIP",
                message="fees_funding_transfers is missing or empty; net-profit welfare claims stripped.",
                affected_claims=(CLAIM_TIER_PARTICIPANT_WELFARE,),
            )
        )
    else:
        fees_ok = _validate_table_columns("fees_funding_transfers", fees_df, violations)

    # Cross-table referential integrity
    validate_referential_integrity(tables, violations)

    # Determine permitted vs stripped claim tiers
    stripped: dict[str, list[str]] = {}
    for v in violations:
        if v.severity in ("HARD_REJECT", "GATE_STRIP"):
            for claim in v.affected_claims:
                stripped.setdefault(claim, []).append(f"{v.code} ({v.table}): {v.message}")

    # Explicit E2 Data-Access Gate rule: welfare requires verified owner + direct equity + liquidations + fees
    if not (owner_ok and equity_ok and liq_ok and fees_ok):
        stripped.setdefault(CLAIM_TIER_PARTICIPANT_WELFARE, []).append(
            "E2_DATA_ACCESS_GATE: Participant welfare requires verified beneficial ownership, "
            "directly observed account equity, verified liquidation ownership, and fee/PnL ledger."
        )
    if not (owner_ok and equity_ok and liq_ok):
        stripped.setdefault(CLAIM_TIER_PARTICIPANT_LIQUIDATION, []).append(
            "E2_DATA_ACCESS_GATE: Liquidation claims require verified beneficial ownership, "
            "directly observed account equity, and verified liquidation ownership."
        )

    permitted = [c for c in ALL_CLAIM_TIERS if c not in stripped]
    requested_set = list(requested_claim_tiers)
    all_requested_permitted = all(c in permitted for c in requested_set)

    report = DataAccessGateReport(
        schema_valid_for_requested_claims=all_requested_permitted,
        permitted_claim_tiers=permitted,
        stripped_claim_tiers=stripped,
        violations=violations,
        table_row_counts=row_counts,
        owner_linkage_verified=owner_ok,
        equity_directly_observed=equity_ok,
        liquidation_ownership_verified=liq_ok,
        independent_fundamental_verified=fund_ok,
        pre_treatment_class_lock_verified=class_ok,
    )

    if strict_mode and not all_requested_permitted:
        blocked = [c for c in requested_set if c not in permitted]
        raise DataAccessGateError(
            f"E2 Data-Access Gate blocked requested claim tiers {blocked}. "
            f"Permitted tiers: {permitted}. Reasons: "
            + "; ".join(
                f"{c}: {stripped[c][0]}" for c in blocked if c in stripped
            )
        )

    return report
