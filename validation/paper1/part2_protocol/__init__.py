"""Paper 1 Part II (Workstreams E1-E8): Prospective Intervention Protocol & Verification Package.

Governance invariants:
- 100% independent of locked H1 / P1H prospective files (none accessed or referenced).
- Live partner venue acquisition, live rollout, and empirical Part III integration
  remain BLOCKED_EXTERNAL until custodian-verified data are collected under lock.
- All power calculations and unit-test fixtures are explicitly labelled as
  pre-experimental simulation calibration or synthetic software verification fixtures.
"""

from __future__ import annotations

PROTOCOL_ID = "PAPER1-PART2-PROSPECTIVE-E1E8-V1"
PROTOCOL_VERSION = "1.0.0"
INDEPENDENT_OF_H1_P1H = True
LIVE_EXECUTION_STATUS = "BLOCKED_EXTERNAL"

ARMS = ("C", "U-A", "T-A", "T-C")
PRIMARY_CONTRASTS = (
    ("T-C", "T-A", "value_of_class_tags_for_targeting"),
    ("U-A", "C", "efficacy_of_price_guided_uniform_restriction"),
    ("U-A", "T-C", "uniform_price_guided_vs_class_tagged_targeted"),
)

__all__ = [
    "PROTOCOL_ID",
    "PROTOCOL_VERSION",
    "INDEPENDENT_OF_H1_P1H",
    "LIVE_EXECUTION_STATUS",
    "ARMS",
    "PRIMARY_CONTRASTS",
]
