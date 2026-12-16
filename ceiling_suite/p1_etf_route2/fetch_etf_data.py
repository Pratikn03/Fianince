#!/usr/bin/env python3
"""Fetch and archive official ProShares NAV/AUM/Shares CSVs and Nasdaq daily closing prices
for the Route 2 ETF/LETF empirical application, recording SHA-256 checksums for offline
reproducibility.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"

PROSHARES_SYMS = ["SSO", "SDS", "UPRO", "SPXU", "QLD", "QID", "TQQQ", "SQQQ", "UBT", "TBT", "SJB"]
NASDAQ_SYMS = ["SPY", "QQQ", "TLT", "HYG"] + PROSHARES_SYMS


def fetch_to_file(url: str, dest: Path) -> dict:
    data = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "20", "-A", "Mozilla/5.0", url]
    )
    dest.write_bytes(data)
    return {
        "url": url,
        "file": str(dest.relative_to(HERE)),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def main() -> None:
    RAW.mkdir(parents=True, exist_ok=True)
    entries = []
    for sym in PROSHARES_SYMS:
        url = f"https://accounts.profunds.com/etfdata/ByFund/{sym}-historical_nav.csv"
        entries.append(fetch_to_file(url, RAW / f"proshares_{sym}.csv"))
        print(f"Fetched ProShares {sym}")
    for sym in NASDAQ_SYMS:
        url = (
            f"https://api.nasdaq.com/api/quote/{sym}/historical"
            "?assetclass=etf&fromdate=2016-01-01&limit=3500&todate=2026-12-16"
        )
        entries.append(fetch_to_file(url, RAW / f"nasdaq_{sym}.json"))
        print(f"Fetched Nasdaq {sym}")
    manifest = {
        "fetched_utc": datetime.now(timezone.utc).isoformat(),
        "proshares_count": len(PROSHARES_SYMS),
        "nasdaq_count": len(NASDAQ_SYMS),
        "files": entries,
    }
    (HERE / "raw_manifest_sha256.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Wrote {len(entries)} files + raw_manifest_sha256.json")


if __name__ == "__main__":
    main()
