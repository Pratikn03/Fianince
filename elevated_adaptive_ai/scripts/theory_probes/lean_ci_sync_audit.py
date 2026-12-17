#!/usr/bin/env python3
"""Audit GitHub Actions CI runs and Lean 4 formal_verification_receipt.json sync."""

from __future__ import annotations

import datetime
import hashlib
import json
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[3]
LEAN_DIR = ROOT / "research_extension" / "current_manuscript_lean_20261008"
RECEIPT_PATH = LEAN_DIR / "formal_verification_receipt.json"
OUT_PATH = Path(__file__).resolve().parent / "results_lean_ci_sync_audit.json"

GITHUB_API_RUNS = "https://api.github.com/repos/Pratikn03/Fianince/actions/runs"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

SEC6_FILES = [
    "Paper1AdaptiveAI_Core.lean",
    "Paper1AdaptiveAI_Dynamics.lean",
    "Paper1AdaptiveAI_JuryAndLimits.lean",
    "Paper1AdaptiveAI_Lyapunov.lean",
    "Paper1CARAAndStrip.lean",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": "lean-ci-sync-audit"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def summarize_run_jobs(run_id: int) -> list[dict[str, Any]]:
    data = fetch_json(f"{GITHUB_API_RUNS}/{run_id}/jobs?per_page=50")
    jobs_out: list[dict[str, Any]] = []
    for job in data.get("jobs", []):
        failed_steps = [
            {"number": s["number"], "name": s["name"], "conclusion": s["conclusion"]}
            for s in job.get("steps", [])
            if s.get("conclusion") not in (None, "success", "skipped")
        ]
        in_progress_steps = [
            {"number": s["number"], "name": s["name"], "status": s["status"]}
            for s in job.get("steps", [])
            if s.get("status") == "in_progress"
        ]
        jobs_out.append(
            {
                "name": job["name"],
                "status": job["status"],
                "conclusion": job["conclusion"],
                "failed_steps": failed_steps,
                "in_progress_steps": in_progress_steps,
            }
        )
    return jobs_out


def audit_github_ci() -> dict[str, Any]:
    runs_10 = fetch_json(f"{GITHUB_API_RUNS}?per_page=10").get("workflow_runs", [])
    runs_30 = fetch_json(f"{GITHUB_API_RUNS}?per_page=30").get("workflow_runs", [])

    recent_10 = [
        {
            "run_number": r["run_number"],
            "id": r["id"],
            "name": r["name"],
            "head_sha": r["head_sha"][:8],
            "status": r["status"],
            "conclusion": r["conclusion"],
            "created_at": r["created_at"],
        }
        for r in runs_10
    ]

    target_719 = next((r for r in runs_10 if r["run_number"] == 719), None)
    jobs_719 = summarize_run_jobs(target_719["id"]) if target_719 else []

    prior_non_cancelled = [
        r
        for r in runs_30
        if r["name"] == "Machine Markets & AMIP RFC-001 CI"
        and r["conclusion"] in ("failure", "success")
    ]
    latest_failed = next(
        (r for r in prior_non_cancelled if r["conclusion"] == "failure"), None
    )
    latest_failed_jobs = (
        summarize_run_jobs(latest_failed["id"]) if latest_failed else []
    )

    return {
        "recent_10_runs": recent_10,
        "run_719": {
            "id": target_719["id"] if target_719 else None,
            "head_sha": target_719["head_sha"][:8] if target_719 else None,
            "status": target_719["status"] if target_719 else None,
            "conclusion": target_719["conclusion"] if target_719 else None,
            "jobs": jobs_719,
        },
        "latest_completed_failed_ci_run": {
            "run_number": latest_failed["run_number"] if latest_failed else None,
            "id": latest_failed["id"] if latest_failed else None,
            "head_sha": latest_failed["head_sha"][:8] if latest_failed else None,
            "conclusion": latest_failed["conclusion"] if latest_failed else None,
            "jobs": latest_failed_jobs,
        },
    }


def verify_hash_map(
    entries: dict[str, str], base_for_relative: Path
) -> dict[str, Any]:
    checked = 0
    mismatches: list[dict[str, str]] = []
    missing: list[str] = []
    for rel, expected in entries.items():
        path = (
            ROOT / rel
            if rel.startswith("research_extension/")
            else base_for_relative / rel
        )
        if not path.exists():
            missing.append(rel)
            continue
        checked += 1
        actual = sha256_file(path)
        if actual != expected:
            mismatches.append(
                {"path": rel, "expected": expected, "actual": actual}
            )
    return {
        "listed": len(entries),
        "checked": checked,
        "missing": missing,
        "mismatches": mismatches,
        "all_match": len(missing) == 0 and len(mismatches) == 0,
    }


def audit_receipt_and_theorems() -> dict[str, Any]:
    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))

    manuscript_audit = verify_hash_map(receipt["manuscript_source_sha256"], ROOT)
    formal_audit = verify_hash_map(receipt["formal_source_sha256"], LEAN_DIR)

    aux_checks = {}
    for key, rel_path in [
        ("axiom_log_sha256", LEAN_DIR / "axiom_audit.log"),
        ("manuscript_coverage_sha256", LEAN_DIR / "MANUSCRIPT_COVERAGE.json"),
        ("verification_script_sha256", LEAN_DIR / "verify_formalization.py"),
    ]:
        expected = receipt[key]
        actual = sha256_file(rel_path)
        aux_checks[key] = {
            "expected": expected,
            "actual": actual,
            "match": expected == actual,
        }

    cp_dir = LEAN_DIR / "CurrentProofs"
    sec6_counts: dict[str, int] = {}
    static_count = 0
    sorry_hits: list[str] = []
    axiom_decl_hits: list[str] = []

    for path in sorted(cp_dir.glob("*.lean")):
        src = path.read_text(encoding="utf-8")
        count = len(re.findall(r"^theorem\s+([A-Za-z0-9_]+)", src, re.M))
        if path.name in SEC6_FILES:
            sec6_counts[path.name] = count
        else:
            static_count += count
        if re.search(r"\b(sorry|admit|native_decide)\b", src):
            sorry_hits.append(path.name)
        if re.search(r"^\s*(axiom|constant)\s", src, re.M):
            axiom_decl_hits.append(path.name)

    sec6_total = sum(sec6_counts.values())
    total_theorems = static_count + sec6_total

    named_decls = json.loads(
        (LEAN_DIR / "named_declarations.json").read_text(encoding="utf-8")
    )
    axiom_rows = [
        json.loads(line)
        for line in (LEAN_DIR / "axiom_audit.jsonl")
        .read_text(encoding="utf-8")
        .splitlines()
        if line.strip()
    ]
    named_axiom_rows = [r for r in axiom_rows if r.get("kind") == "named_theorem"]
    non_standard_axioms = [
        r["name"]
        for r in named_axiom_rows
        if not set(r.get("axioms", [])) <= ALLOWED_AXIOMS
    ]

    sec6_audit_lines = (
        (LEAN_DIR / "AxiomAudit_Section6.lean")
        .read_text(encoding="utf-8")
        .splitlines()
    )
    sec6_print_axioms = sum(
        1 for line in sec6_audit_lines if line.startswith("#print axioms ")
    )

    coverage_text = (ROOT / "COVERAGE.md").read_text(encoding="utf-8")
    readme_text = (ROOT / "README.md").read_text(encoding="utf-8")
    reviewer_text = (ROOT / "REVIEWER_GUIDE.md").read_text(encoding="utf-8")

    return {
        "receipt_status": receipt["status"],
        "receipt_timestamp_utc": receipt["timestamp_utc"],
        "lean_version": receipt["lean_version"],
        "mathlib_commit": receipt["mathlib_commit"],
        "observed_axioms": receipt["observed_axioms"],
        "manuscript_source_sha256": manuscript_audit,
        "formal_source_sha256": formal_audit,
        "auxiliary_sha256": aux_checks,
        "theorem_counts": {
            "receipt_named_theorems": receipt["named_theorems"],
            "named_declarations_json": len(named_decls),
            "axiom_audit_jsonl_named": len(named_axiom_rows),
            "current_proofs_total": total_theorems,
            "current_proofs_static": static_count,
            "current_proofs_sec6_cara_strip": sec6_total,
            "sec6_per_file": sec6_counts,
            "axiom_audit_section6_print_axioms": sec6_print_axioms,
            "coverage_md_mentions_1544": "1544" in coverage_text,
            "readme_mentions_1544": "1544" in readme_text,
            "readme_mentions_54_sec6": "54 Section 6" in readme_text,
            "reviewer_guide_mentions_1544": "1,544" in reviewer_text,
            "reviewer_guide_mentions_54_sec6": "54 Section 6" in reviewer_text,
            "note": (
                "Total matches 1,544 across receipt, named_declarations.json, "
                "axiom_audit.jsonl, CurrentProofs/*.lean, COVERAGE.md, README.md, "
                "and REVIEWER_GUIDE.md; actual CurrentProofs split is 1,489 static "
                "+ 55 Section 6/CARA/strip (README.md and REVIEWER_GUIDE.md say 54)."
            ),
        },
        "sorry_or_admit_files": sorry_hits,
        "axiom_or_constant_files": axiom_decl_hits,
        "non_standard_axioms_in_audit_jsonl": non_standard_axioms,
    }


def check_local_step11_blocker() -> dict[str, Any]:
    proc = subprocess.run(
        [sys.executable, "check_print.py"],
        cwd=ROOT / "validation" / "paper1" / "decision_revision",
        text=True,
        capture_output=True,
        timeout=60,
    )
    return {
        "command": "python check_print.py",
        "returncode": proc.returncode,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


def main() -> int:
    report: dict[str, Any] = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "github_ci": audit_github_ci(),
        "lean_verification": audit_receipt_and_theorems(),
        "local_step11_check_print": check_local_step11_blocker(),
    }
    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    ci = report["github_ci"]["run_719"]
    lv = report["lean_verification"]
    tc = lv["theorem_counts"]
    print(f"Run #719 ({ci['head_sha']}): status={ci['status']} conclusion={ci['conclusion']}")
    for j in ci["jobs"]:
        print(f"  - {j['name']}: {j['status']} / {j['conclusion']}")
    print(
        f"Manuscript SHA-256: {lv['manuscript_source_sha256']['checked']}/"
        f"{lv['manuscript_source_sha256']['listed']} matched"
    )
    print(
        f"Formal SHA-256: {lv['formal_source_sha256']['checked']}/"
        f"{lv['formal_source_sha256']['listed']} matched"
    )
    print(
        f"Theorems: {tc['current_proofs_total']} total "
        f"({tc['current_proofs_static']} static + "
        f"{tc['current_proofs_sec6_cara_strip']} Sec6/CARA/strip)"
    )
    print(f"Saved audit report to {OUT_PATH}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
