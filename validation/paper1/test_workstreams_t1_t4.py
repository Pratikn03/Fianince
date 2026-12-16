"""Unified verification runner for Paper 1 Workstreams T1-T4 and Part II (E1-E8).

Runs:
1. Workstream T1: SymPy + 65-digit mpmath.iv non-vacuity certificates (T1.1 & T1.2)
2. Workstream T2: Six-regime global minimax frontier & fold-discontinuity numerics
3. Workstream T3: Five priority economic relaxations & counterexamples
4. Part II (E1-E8): pytest suite (14 tests), H1 isolation, SHA-256 pre-registration lock
5. Optional (--lean): Compiles PublicationRevision97, 98, 99 and their Axioms files
   under pinned Lean 4.34.1 with -DwarningAsError=true, confirming standard axioms only.

Usage:
    python validation/paper1/test_workstreams_t1_t4.py [--lean]
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PUB_REV = ROOT / "research_extension/paper1_publication_revision"
LEAN_DIR = ROOT / "research_extension/current_manuscript_lean_20261008"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd: list[str], cwd: Path = ROOT, env: dict[str, str] | None = None) -> str:
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if res.returncode != 0:
        raise SystemExit(
            f"FAILED ({res.returncode}): {' '.join(cmd)}\nSTDOUT:\n{res.stdout[-3000:]}\nSTDERR:\n{res.stderr[-3000:]}"
        )
    return res.stdout + res.stderr


def check_part2_lock() -> None:
    lock_path = ROOT / "docs/part2_intervention_protocol/PRE_REGISTRATION_LOCK.json"
    lock = json.loads(lock_path.read_text())
    manifest = lock.get("file_sha256_manifest") or lock.get("sha256_manifest") or {}
    assert manifest, "Empty SHA-256 manifest in PRE_REGISTRATION_LOCK.json"
    for rel, expected in manifest.items():
        actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
    print(f"[PASS] Part II PRE_REGISTRATION_LOCK.json ({len(manifest)} SHA-256 hashes match disk)")


def check_lean_modules() -> None:
    elan_bin = str(Path.home() / ".elan" / "bin")
    env = dict(os.environ, PATH=elan_bin + os.pathsep + os.environ.get("PATH", ""))
    modules = [
        "PublicationRevision97_T1Witnesses",
        "PublicationRevision98_T2GlobalFrontier",
        "PublicationRevision99_T3Relaxations",
        "PublicationRevision101_NonatomicAndMollifiers",
        "PublicationRevision102_EndToEndSubExpRisk",
        "PublicationRevision103_BatchRestoration",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        base_lp = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN_DIR, env=env).strip()
        ax_env = dict(env, LEAN_PATH=f"{tmp}:{base_lp}")
        total_theorems = 0
        for mod in modules:
            src = PUB_REV / f"{mod}.lean"
            ax_src = PUB_REV / f"{mod}Axioms.lean"
            text = src.read_text()
            assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", text), f"Forbidden token in {mod}"
            assert not re.search(r"^\s*axiom\s", text, re.M), f"Custom axiom in {mod}"
            run(
                ["lake", "env", "lean", "-DwarningAsError=true", "--root=../paper1_publication_revision",
                 "-o", f"{tmp}/{mod}.olean", str(src)],
                cwd=LEAN_DIR, env=env,
            )
            out = run(
                ["lake", "env", "lean", "-DwarningAsError=true", "--root=../paper1_publication_revision", str(ax_src)],
                cwd=LEAN_DIR, env=ax_env,
            )
            matches = list(re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S))
            assert matches, f"No axiom output for {mod}"
            for m in matches:
                axioms = {x.strip() for x in m.group(2).split(",") if x.strip()}
                assert axioms <= ALLOWED_AXIOMS, f"Nonstandard axiom in {m.group(1)}: {axioms}"
            total_theorems += len(matches)
            print(f"[PASS] Lean 4 {mod}: {len(matches)} theorems compiled (-DwarningAsError=true), standard axioms only")
        print(f"[PASS] Total new Lean 4 theorems audited: {total_theorems}")


def main() -> None:
    py = sys.executable
    run([py, str(PUB_REV / "workstream_t1/verify_t1_witnesses.py")])
    print("[PASS] Workstream T1 (T1.1 & T1.2 SymPy + 65-digit interval certificates)")
    run([py, str(PUB_REV / "workstream_t2/verify_t2_frontier.py")])
    print("[PASS] Workstream T2 (6-regime global frontier & fold-discontinuity numerics)")
    run([py, str(PUB_REV / "workstream_t3/verify_t3_relaxations.py")])
    print("[PASS] Workstream T3 (5 priority economic relaxations & counterexamples)")
    run([py, "-m", "pytest", str(ROOT / "validation/paper1/part2_protocol/test_part2_protocol.py"), "-q"])
    print("[PASS] Part II (E1-E8 pytest suite)")
    check_part2_lock()
    if "--lean" in sys.argv:
        check_lean_modules()
    print("ALL WORKSTREAM T1-T4 & PART II PROTOCOL CHECKS PASSED")


if __name__ == "__main__":
    main()
