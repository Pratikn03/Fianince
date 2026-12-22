#!/usr/bin/env python3
"""
Refresh SHA-256 hashes for finalized TeX sources, figures, simulation scripts,
and Lean 4 modules in a local formal_verification_receipt.json manifest.

Usage (from your local repository root after running `lake build`):
    python3 refresh_receipt_hashes.py \
        --receipt formal_verification_receipt.json \
        --files Paper1_Elevated_Adaptive_AI_Main.tex \
                Paper1_Elevated_Adaptive_AI_Online_Supplement.tex \
                Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex \
                AdaptiveAITheorems.lean \
                sim_sec6_position_caps.py \
                sim_nonoracle_deferral.py
"""
import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser(description="Refresh SHA-256 hashes in formal_verification_receipt.json")
    ap.add_argument("--receipt", default="formal_verification_receipt.json", help="Path to receipt JSON")
    ap.add_argument("--files", nargs="+", required=True, help="Files to hash and record")
    args = ap.parse_args()

    receipt_path = Path(args.receipt)
    if receipt_path.exists():
        data = json.loads(receipt_path.read_text())
    else:
        data = {}

    hashes = data.get("artifact_sha256", {})
    for fp_str in args.files:
        p = Path(fp_str)
        if not p.exists():
            raise FileNotFoundError(f"Missing file: {p}")
        hashes[p.name] = sha256_file(p)
        print(f"  {p.name}: {hashes[p.name]}")

    data["artifact_sha256"] = hashes
    data["hashes_refreshed_utc"] = datetime.now(timezone.utc).isoformat()
    receipt_path.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Updated {receipt_path}")


if __name__ == "__main__":
    main()
