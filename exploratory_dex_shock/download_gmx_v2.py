#!/usr/bin/env python3
"""
Download complete universe of active GMX v2 Arbitrum perpetual markets
around the May-June 2024 staggered 50x -> 100x leverage-cap rollout.

Window: 2024-05-10 00:00:00 UTC to 2024-06-25 00:00:00 UTC (46 full days).
Endpoint: Public unauthenticated GMX v2 Arbitrum Subsquid GraphQL.
Exploratory standalone module (does not touch frozen Paper 1 artifacts).
"""

import datetime
import gzip
import hashlib
import json
import time
import urllib.request
from pathlib import Path

GQL_URL = "https://gmx.squids.live/gmx-synthetics-arbitrum:prod/api/graphql"

# Complete universe of active GMX v2 Arbitrum perpetual markets during May-June 2024
MARKETS = {
    "BTC":      {"address": "0x47c031236e19d024b42f8AE6780E44A573170703", "label": "BTC/USD [WBTC.b-USDC]"},
    "ETH":      {"address": "0x70d95587d40A2caf56bd97485aB3Eec10Bee6336", "label": "ETH/USD [ETH-USDC]"},
    "BTC_PLUS": {"address": "0x7C11F78Ce78768518D743E81Fdfa2F860C6b9A77", "label": "BTC/USD [WBTC.b-WBTC.b]"},
    "ETH_PLUS": {"address": "0x450bb6774Dd8a756274E0ab4107953259d2ac541", "label": "ETH/USD [ETH-ETH]"},
    "SOL":      {"address": "0x09400D9DB990D5ed3f35D7be61DfAEB900Af03C9", "label": "SOL/USD [SOL-USDC]"},
    "LINK":     {"address": "0x7f1fa204bb700853D36994DA19F830b6Ad18455C", "label": "LINK/USD [LINK-USDC]"},
    "ARB":      {"address": "0xC25cEf6061Cf5dE5eb761b50E4743c1F5D7E5407", "label": "ARB/USD [ARB-USDC]"},
    "DOGE":     {"address": "0x6853EA96FF216fAb11D2d930CE3C508556A4bdc4", "label": "DOGE/USD [ETH-USDC]"},
    "LTC":      {"address": "0xD9535bB5f58A1a75032416F2dFe7880C30575a41", "label": "LTC/USD [ETH-USDC]"},
    "UNI":      {"address": "0xc7Abb2C5f3BF3CEB389dF0Eecd6120D451170B50", "label": "UNI/USD [UNI-USDC]"},
    "XRP":      {"address": "0x0CCB4fAa6f1F1B30911619f1184082aB4E25813c", "label": "XRP/USD [ETH-USDC]"},
    "BNB":      {"address": "0x2d340912Aa47e33c90Efb078e69E70EFe2B34b9B", "label": "BNB/USD [BNB-USDC]"},
    "AAVE":     {"address": "0x1CbBa6346F110c8A5ea739ef2d1eb182990e4EB2", "label": "AAVE/USD [AAVE-USDC]"},
    "ATOM":     {"address": "0x248C35760068cE009a13076D573ed3497A47bCD4", "label": "ATOM/USD [ETH-USDC]"},
    "NEAR":     {"address": "0x63Dc80EE90F26363B3FCD609007CC9e14c8991BE", "label": "NEAR/USD [ETH-USDC]"},
    "AVAX":     {"address": "0x7BbBf946883a5701350007320F525c5379B8178A", "label": "AVAX/USD [AVAX-USDC]"},
    "OP":       {"address": "0x4fDd333FF9cA409df583f306B6F5a7fFdE790739", "label": "OP/USD [OP-USDC]"},
    "GMX":      {"address": "0x55391D178Ce46e7AC8eaAEa50A72D1A5a8A622Da", "label": "GMX/USD [GMX-USDC]"},
}

T_START = int(datetime.datetime(2024, 5, 10, 0, 0, 0, tzinfo=datetime.UTC).timestamp())
T_END = int(datetime.datetime(2024, 6, 25, 0, 0, 0, tzinfo=datetime.UTC).timestamp())

OUT_DIR = Path(__file__).resolve().parent / "data"


def post_gql(query: str, retries: int = 5) -> dict:
    payload = json.dumps({"query": query}).encode("utf-8")
    for attempt in range(retries):
        req = urllib.request.Request(
            GQL_URL,
            data=payload,
            headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0"},
        )
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                if "errors" in data:
                    raise RuntimeError(f"GraphQL errors: {data['errors']}")
                return data["data"]
        except Exception as exc:
            if attempt == retries - 1:
                raise
            wait = 1.5 * (attempt + 1)
            print(f"  [retry {attempt+1}/{retries}] {exc}; sleeping {wait:.1f}s", flush=True)
            time.sleep(wait)
    raise RuntimeError("Unreachable")


def fetch_paginated(entity: str, addr_field: str, addr: str, extra_where: str, fields: str) -> list[dict]:
    all_rows: dict[str, dict] = {}
    cur_ts = T_START
    while cur_ts <= T_END:
        q = f"""{{
          {entity}(
            limit: 1000
            orderBy: [timestamp_ASC, id_ASC]
            where: {{
              {addr_field}_eq: "{addr}"
              {extra_where}
              timestamp_gte: {cur_ts}
              timestamp_lte: {T_END}
            }}
          ) {{
            {fields}
          }}
        }}"""
        rows = post_gql(q)[entity]
        if not rows:
            break
        for r in rows:
            all_rows[r["id"]] = r
        last_ts = int(rows[-1]["timestamp"])
        if len(rows) < 1000:
            break
        cur_ts = (last_ts + 1) if last_ts == cur_ts else last_ts
    return sorted(all_rows.values(), key=lambda r: (int(r["timestamp"]), r["id"]))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def summarize_file(path: Path) -> dict:
    n = 0
    matched = 0
    wallets = set()
    first_ts = None
    last_ts = None
    first_gt75_ts = None
    n_gt75 = 0
    with gzip.open(path, "rt", encoding="utf-8") as gz:
        for line in gz:
            r = json.loads(line)
            n += 1
            if r.get("index_price_raw", 0) > 0:
                matched += 1
            wallets.add(r["account"])
            ts = int(r["ts"])
            if first_ts is None or ts < first_ts:
                first_ts = ts
            if last_ts is None or ts > last_ts:
                last_ts = ts
            if r["type"] == "increase" and 75.0 < float(r["leverage"]) <= 150.0:
                n_gt75 += 1
                if first_gt75_ts is None or ts < first_gt75_ts:
                    first_gt75_ts = ts
    first_gt75_iso = (
        datetime.datetime.fromtimestamp(first_gt75_ts, datetime.UTC).isoformat()
        if first_gt75_ts is not None
        else None
    )
    return {
        "n_position_changes": n,
        "n_matched_oracle": matched,
        "unique_wallets": len(wallets),
        "first_ts": first_ts,
        "last_ts": last_ts,
        "n_gt75x_increases": n_gt75,
        "first_gt75x_ts": first_gt75_ts,
        "first_gt75x_iso": first_gt75_iso,
    }


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    manifest = {
        "source": GQL_URL,
        "window_utc": [
            datetime.datetime.fromtimestamp(T_START, datetime.UTC).isoformat(),
            datetime.datetime.fromtimestamp(T_END, datetime.UTC).isoformat(),
        ],
        "downloaded_utc": datetime.datetime.now(datetime.UTC).isoformat(),
        "markets": {},
    }

    pc_fields = (
        "id orderKey type account isLong sizeInUsd sizeDeltaUsd "
        "collateralAmount collateralTokenPriceMin executionPrice priceImpactUsd "
        "basePnlUsd feesAmount block timestamp"
    )
    ta_fields = (
        "id orderKey orderType isLong sizeDeltaUsd executionPrice "
        "indexTokenPriceMin indexTokenPriceMax priceImpactUsd timestamp"
    )

    for sym, meta in MARKETS.items():
        out_path = OUT_DIR / f"gmx_v2_{sym.lower()}_20240510_20240625.jsonl.gz"
        if out_path.exists() and out_path.stat().st_size > 100:
            stats_d = summarize_file(out_path)
            print(
                f"[CACHED] {sym:8s}: {stats_d['n_position_changes']:6,d} rows, "
                f"{stats_d['unique_wallets']:5,d} wallets, >75x={stats_d['n_gt75x_increases']:4d}, "
                f"first>75x={stats_d['first_gt75x_iso']}",
                flush=True,
            )
            manifest["markets"][sym] = {
                **meta,
                "file": out_path.name,
                "sha256": sha256_file(out_path),
                **stats_d,
            }
            continue

        t0 = time.time()
        addr = meta["address"]
        print(f"=== Downloading {sym:8s} ({meta['label']}) ===", flush=True)
        pcs = fetch_paginated("positionChanges", "market", addr, "", pc_fields)
        tas = fetch_paginated(
            "tradeActions",
            "marketAddress",
            addr,
            'eventName_eq: "OrderExecuted"',
            ta_fields,
        )
        ta_by_key = {t["orderKey"]: t for t in tas if t.get("orderKey")}
        with gzip.open(out_path, "wt", encoding="utf-8") as gz:
            for p in pcs:
                t = ta_by_key.get(p["orderKey"])
                if t is not None:
                    idx_min = float(t["indexTokenPriceMin"]) if t.get("indexTokenPriceMin") else 0.0
                    idx_max = float(t["indexTokenPriceMax"]) if t.get("indexTokenPriceMax") else 0.0
                    idx_mid = 0.5 * (idx_min + idx_max) if (idx_min > 0 and idx_max > 0) else 0.0
                    order_type = t.get("orderType")
                else:
                    idx_mid = 0.0
                    order_type = None

                sz_usd = float(p["sizeInUsd"]) / 1e30
                sz_delta = float(p["sizeDeltaUsd"]) / 1e30
                col_raw = float(p["collateralAmount"]) * float(p["collateralTokenPriceMin"]) / 1e30
                lev = (sz_usd / col_raw) if (col_raw > 0 and sz_usd > 0) else 0.0
                exec_px = float(p["executionPrice"])
                imp_usd = float(p["priceImpactUsd"]) / 1e30 if p.get("priceImpactUsd") else 0.0
                basis_bps = ((exec_px - idx_mid) / idx_mid * 1e4) if (idx_mid > 0 and exec_px > 0) else None
                is_long = bool(p["isLong"])
                is_inc = p["type"] == "increase"
                sign = 1.0 if ((is_inc and is_long) or ((not is_inc) and (not is_long))) else -1.0

                rec = {
                    "id": p["id"],
                    "ts": int(p["timestamp"]),
                    "block": int(p["block"]),
                    "account": p["account"],
                    "type": p["type"],
                    "order_type": order_type,
                    "is_long": is_long,
                    "size_usd": sz_usd,
                    "size_delta_usd": sz_delta,
                    "signed_flow_usd": sign * sz_delta,
                    "collateral_usd": col_raw,
                    "leverage": lev,
                    "exec_price_raw": exec_px,
                    "index_price_raw": idx_mid,
                    "basis_bps": basis_bps,
                    "price_impact_usd": imp_usd,
                }
                gz.write(json.dumps(rec) + "\n")

        stats_d = summarize_file(out_path)
        print(
            f"  Saved {sym:8s} ({time.time()-t0:4.1f}s): {stats_d['n_position_changes']:6,d} rows, "
            f"{stats_d['unique_wallets']:5,d} wallets, >75x={stats_d['n_gt75x_increases']:4d}, "
            f"first>75x={stats_d['first_gt75x_iso']}",
            flush=True,
        )
        manifest["markets"][sym] = {
            **meta,
            "file": out_path.name,
            "sha256": sha256_file(out_path),
            **stats_d,
        }

    manifest_path = OUT_DIR / "DOWNLOAD_MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 18 MARKETS COMPLETE! Manifest: {manifest_path}", flush=True)


if __name__ == "__main__":
    main()
