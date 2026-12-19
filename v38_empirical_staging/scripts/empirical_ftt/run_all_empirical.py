#!/usr/bin/env python3
"""Master runner for Empirical Runs 1, 2, and 3 (French FTT, Italian FTT, Event Study & Placebos)."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EMP_SCRIPTS = [
    "scripts/empirical_ftt/run1_french_ftt_did.py",
    "scripts/empirical_ftt/run2_italian_ftt_did.py",
    "scripts/empirical_ftt/run3_placebos_and_event_study.py",
]


def main() -> None:
    for rel in EMP_SCRIPTS:
        print(f"=== Running {rel} ===")
        subprocess.run([sys.executable, str(ROOT / rel)], cwd=str(ROOT), check=True)
    print("ALL 3 EMPIRICAL FTT RUNS COMPLETED.")


if __name__ == "__main__":
    main()
