#!/usr/bin/env python3
"""One-command v38 master replication and SHA-256 verification runner."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SCRIPTS = [
    "scripts/verify_lqg_dree_sympy.py",
    "scripts/verify_cara_return_ema.py",
    "scripts/verify_cara_underreaction_theorem.py",
    "scripts/verify_inf_horizon_carry.py",
    "scripts/verify_endogenous_kkt_var.py",
    "scripts/verify_cross_venue_migration.py",
    "scripts/verify_internal_netting.py",
    "scripts/verify_welfare_frontier.py",
    "scripts/verify_unified_cara_adaptive_ode.py",
    "scripts/verify_frontier2_optimal_mechanism.py",
    "scripts/run_frontier_benchmark.py",
    "scripts/theory_weaker_conditions/check_A_richness.py",
    "scripts/theory_weaker_conditions/check_B_firstorder.py",
    "scripts/theory_weaker_conditions/check_C_atom.py",
    "scripts/theory_weaker_conditions/check_D_adversarial.py",
    "scripts/theory_h1/h1_checks.py",
    "scripts/theory_h1/check_remarks.py",
    "scripts/theory_h1/check_attribution.py",
    "scripts/theory_h1/check_welfare.py",
    "scripts/theory_h1/check_dynamic.py",
    "scripts/theory_h1/check_p1a.py",
    "scripts/theory_h1/check_p1b.py",
    "scripts/theory_h1/check_attr_enforcement.py",
    "scripts/theory_h1/check_p3.py",
    "scripts/verify_dynamic_state_fee.py",
    "scripts/supervisory_protocol_template.py",
]


def main():
    for rel in SCRIPTS:
        print(f"--> Running {rel}")
        res = subprocess.run([sys.executable, str(ROOT / rel)], cwd=str(ROOT), capture_output=True, text=True)
        if res.returncode != 0:
            print(res.stdout)
            print(res.stderr, file=sys.stderr)
            sys.exit(res.returncode)
    print("--> Verifying SHA-256 receipt")
    res = subprocess.run(
        [sys.executable, str(ROOT / "scripts/refresh_receipt_hashes.py"), "--check"],
        cwd=str(ROOT),
        check=True,
    )
    print("ALL v38 REPLICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
