#!/usr/bin/env python3
"""
Build trade-level event table and uniform 1-minute panel for GMX v2 (Arbitrum One)
from the verified local archive in `exploratory_dex_shock/data/`.

Outputs (under `elevated_adaptive_ai/scripts/crypto_causal/data/`):
  - gmx_v2_trades.csv.gz
  - gmx_v2_1m_panel.csv.gz
  - gmx_v2_provenance.json
"""

from __future__ import annotations

import gzip
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd

REPO_ROOT = Path(__file__).resolve().parents[3]
RAW_DATA_DIR = REPO_ROOT / "exploratory_dex_shock" / "data"
OUT_DIR = Path(__file__).resolve().parent / "data"

# Shock event: GMX v2 DataStore parameter update on Arbitrum One
# Block 219359444, tx 0xf443787a3c2b4c2f7d85d701e94dc0b5e7fba934924dfe70f93eed524f606bf2
SHOCK_ISO = "2024-06-07T13:12:14+00:00"
SHOCK_TS = int(datetime.fromisoformat(SHOCK_ISO).timestamp())  # 1717765934
SHOCK_BLOCK = 219359444

# Markets whose POSITION_IMPACT_* parameters changed at SHOCK_TS (2024-06-07T13:12:14Z)
TREATED_MARKETS = {"BTC", "BTC_PLUS", "ETH", "ETH_PLUS", "SOL", "LINK"}

# GMX/USD was listed mid-sample (29 May 2024) and is excluded from the 17-market panel
EXCLUDED_MARKETS = {"GMX"}

# Known DEX routers / aggregators / MEV contracts to filter explicitly if present in account
KNOWN_ROUTER_CONTRACTS = {
    "0x1111111254eeb25477b68fb85ed929f73a960582",  # 1inch v5
    "0x111111125421ca6dc452d289314280a0f8842a65",  # 1inch v6
    "0xdef1c0ded9bec7f1a1670819833240f027b25eff",  # 0x Exchange Proxy
    "0x3fc91a3afd70395cd496c647d5a6cc9d4b2b7fad",  # Uniswap Universal Router
    "0xef1c6e67703c7bd7107eed8303fbe6ec2554bf6b",  # Uniswap Universal Router (old)
    "0xdef171fe48cf0115b1d80b88dc8eab59176fee57",  # Paraswap v5 Augustus
    "0x6a000f20005980200259b80c5102003040001068",  # Paraswap v6 Augustus
    "0x7c68c7866a64fa2160f78eeae12217ffbf871fa8",  # GMX v2 ExchangeRouter
    "0x1c3fa76e6e1088bce750f23a5bfcffa1efefd6a4",  # GMX v2 Router
}


def load_manifest_and_events() -> tuple[dict[str, Any], dict[str, Any]]:
    manifest = json.loads((RAW_DATA_DIR / "DOWNLOAD_MANIFEST.json").read_text())
    param_events = json.loads((RAW_DATA_DIR / "gmx_parameter_events.json").read_text())
    return manifest, param_events


def load_trades(manifest: dict[str, Any]) -> tuple[pd.DataFrame, dict[str, int]]:
    rows: list[dict[str, Any]] = []
    counts = {
        "raw_records": 0,
        "dropped_invalid_price": 0,
        "filtered_router_contracts": 0,
        "retained_trades": 0,
    }

    for market, meta in manifest["markets"].items():
        if market in EXCLUDED_MARKETS:
            continue
        gz_path = RAW_DATA_DIR / meta["file"]
        is_treated = market in TREATED_MARKETS
        pool_label = meta["label"]

        with gzip.open(gz_path, "rt", encoding="utf-8") as gz:
            for line in gz:
                counts["raw_records"] += 1
                rec = json.loads(line)

                wallet = str(rec["account"]).lower()
                if wallet in KNOWN_ROUTER_CONTRACTS:
                    counts["filtered_router_contracts"] += 1
                    continue

                exec_px = float(rec.get("exec_price_raw") or 0.0)
                oracle_px = float(rec.get("index_price_raw") or 0.0)
                if exec_px <= 0.0 or oracle_px <= 0.0:
                    counts["dropped_invalid_price"] += 1
                    continue

                ts = int(rec["ts"])
                minute_epoch = (ts // 60) * 60
                signed_flow = float(rec.get("signed_flow_usd") or 0.0)
                size_delta = float(rec.get("size_delta_usd") or 0.0)
                side = "buy" if signed_flow >= 0.0 else "sell"

                rows.append(
                    {
                        "ts": ts,
                        "minute_epoch": minute_epoch,
                        "market": market,
                        "side": side,
                        "size_usd": size_delta,
                        "signed_flow_usd": signed_flow,
                        "wallet_id": wallet,
                        "exec_price": exec_px,
                        "oracle_or_ref_price": oracle_px,
                        "is_treated_market": is_treated,
                        "post_shock": ts >= SHOCK_TS,
                        "trade_type": rec.get("type", ""),
                        "is_long": bool(rec.get("is_long", False)),
                        "order_type": rec.get("order_type"),
                        "price_impact_usd": float(rec.get("price_impact_usd") or 0.0),
                        "pool_label": pool_label,
                        "is_router_filtered": False,
                    }
                )
                counts["retained_trades"] += 1

    df = pd.DataFrame(rows)
    df["x_bps"] = (np.log(df["exec_price"]) - np.log(df["oracle_or_ref_price"])) * 1e4
    df["timestamp_utc"] = pd.to_datetime(df["ts"], unit="s", utc=True).dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    df["minute_ts"] = pd.to_datetime(df["minute_epoch"], unit="s", utc=True).dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    df = df.sort_values(["ts", "market", "wallet_id"], kind="mergesort").reset_index(drop=True)
    return df, counts


def build_1m_panel(trades: pd.DataFrame, markets: list[str]) -> pd.DataFrame:
    min_epoch = int(trades["minute_epoch"].min())
    max_epoch = int(trades["minute_epoch"].max())
    grid_epochs = np.arange(min_epoch, max_epoch + 60, 60, dtype=np.int64)

    # Precompute size-weighted numerators for fast groupby aggregation
    w = trades["size_usd"].to_numpy(dtype=np.float64)
    has_w = w > 0.0
    trades = trades.copy()
    trades["_wx"] = np.where(has_w, trades["x_bps"] * w, trades["x_bps"])
    trades["_we"] = np.where(has_w, trades["exec_price"] * w, trades["exec_price"])
    trades["_wo"] = np.where(has_w, trades["oracle_or_ref_price"] * w, trades["oracle_or_ref_price"])
    trades["_w_eff"] = np.where(has_w, w, 1.0)

    # Dominant wallet per (market, minute_epoch) by trade size
    dom_idx = trades.groupby(["market", "minute_epoch"], sort=False)["size_usd"].idxmax()
    dom_wallets = trades.loc[dom_idx, ["market", "minute_epoch", "wallet_id"]].set_index(["market", "minute_epoch"])["wallet_id"]

    agg = trades.groupby(["market", "minute_epoch"], as_index=True).agg(
        size_usd=("size_usd", "sum"),
        signed_flow_usd=("signed_flow_usd", "sum"),
        n_trades=("size_usd", "size"),
        n_unique_wallets=("wallet_id", "nunique"),
        _wx=("_wx", "sum"),
        _we=("_we", "sum"),
        _wo=("_wo", "sum"),
        _w_eff=("_w_eff", "sum"),
        price_impact_usd=("price_impact_usd", "sum"),
    )
    agg["wallet_id"] = dom_wallets
    agg["exec_price"] = agg["_we"] / agg["_w_eff"]
    agg["oracle_or_ref_price"] = agg["_wo"] / agg["_w_eff"]
    agg["x_bps"] = agg["_wx"] / agg["_w_eff"]
    agg["side"] = np.where(
        agg["signed_flow_usd"] > 0.0,
        "buy",
        np.where(agg["signed_flow_usd"] < 0.0, "sell", "flat"),
    )
    agg = agg.drop(columns=["_wx", "_we", "_wo", "_w_eff"])

    # Full uniform (market x minute_epoch) Cartesian grid
    full_idx = pd.MultiIndex.from_product(
        [sorted(markets), grid_epochs],
        names=["market", "minute_epoch"],
    )
    panel = agg.reindex(full_idx).reset_index()

    panel["n_trades"] = panel["n_trades"].fillna(0).astype(np.int32)
    panel["n_unique_wallets"] = panel["n_unique_wallets"].fillna(0).astype(np.int32)
    panel["size_usd"] = panel["size_usd"].fillna(0.0)
    panel["signed_flow_usd"] = panel["signed_flow_usd"].fillna(0.0)
    panel["price_impact_usd"] = panel["price_impact_usd"].fillna(0.0)
    panel["side"] = panel["side"].fillna("none")
    panel["wallet_id"] = panel["wallet_id"].fillna("")

    panel["is_treated_market"] = panel["market"].isin(TREATED_MARKETS)
    # A minute bar is strictly post-shock once its epoch >= SHOCK_TS (2024-06-07T13:13:00Z)
    panel["post_shock"] = panel["minute_epoch"] >= SHOCK_TS
    panel["is_router_filtered"] = False

    epoch_to_iso = pd.Series(
        pd.to_datetime(grid_epochs, unit="s", utc=True).strftime("%Y-%m-%dT%H:%M:%SZ"),
        index=grid_epochs,
    )
    panel["minute_ts"] = panel["minute_epoch"].map(epoch_to_iso)
    panel["timestamp_utc"] = panel["minute_ts"]

    cols = [
        "timestamp_utc",
        "minute_ts",
        "market",
        "side",
        "size_usd",
        "wallet_id",
        "exec_price",
        "oracle_or_ref_price",
        "x_bps",
        "is_treated_market",
        "post_shock",
        "signed_flow_usd",
        "n_trades",
        "n_unique_wallets",
        "price_impact_usd",
        "is_router_filtered",
    ]
    return panel[cols]


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    manifest, param_events = load_manifest_and_events()
    trades, counts = load_trades(manifest)

    markets = sorted(trades["market"].unique().tolist())
    panel = build_1m_panel(trades, markets)

    trade_cols = [
        "timestamp_utc",
        "minute_ts",
        "market",
        "side",
        "size_usd",
        "wallet_id",
        "exec_price",
        "oracle_or_ref_price",
        "x_bps",
        "is_treated_market",
        "post_shock",
        "signed_flow_usd",
        "trade_type",
        "is_long",
        "order_type",
        "price_impact_usd",
        "pool_label",
        "is_router_filtered",
    ]

    trades_out = OUT_DIR / "gmx_v2_trades.csv.gz"
    panel_out = OUT_DIR / "gmx_v2_1m_panel.csv.gz"
    prov_out = OUT_DIR / "gmx_v2_provenance.json"

    trades[trade_cols].to_csv(trades_out, index=False, compression="gzip")
    panel.to_csv(panel_out, index=False, compression="gzip")

    x = trades["x_bps"].to_numpy(dtype=np.float64)
    x_stats = {
        "n_obs": int(x.size),
        "mean": float(np.mean(x)),
        "sd": float(np.std(x, ddof=1)),
        "p10": float(np.percentile(x, 10)),
        "median": float(np.percentile(x, 50)),
        "p90": float(np.percentile(x, 90)),
    }

    x_panel = panel["x_bps"].dropna().to_numpy(dtype=np.float64)
    x_panel_stats = {
        "n_active_market_minutes": int(x_panel.size),
        "n_total_market_minutes": int(len(panel)),
        "mean": float(np.mean(x_panel)),
        "sd": float(np.std(x_panel, ddof=1)),
        "p10": float(np.percentile(x_panel, 10)),
        "median": float(np.percentile(x_panel, 50)),
        "p90": float(np.percentile(x_panel, 90)),
    }

    provenance = {
        "venue": "GMX v2 (Arbitrum One)",
        "source_archive": str(RAW_DATA_DIR.relative_to(REPO_ROOT)),
        "subgraph_source": manifest.get("source"),
        "shock_event": {
            "description": "DataStore POSITION_IMPACT_* parameter update on Arbitrum One",
            "utc": SHOCK_ISO,
            "unix_ts": SHOCK_TS,
            "block": SHOCK_BLOCK,
            "tx": "0xf443787a3c2b4c2f7d85d701e94dc0b5e7fba934924dfe70f93eed524f606bf2",
            "treated_markets": sorted(TREATED_MARKETS),
            "control_markets": sorted(set(markets) - TREATED_MARKETS),
            "excluded_markets": {
                "GMX": "Listed mid-sample on 2024-05-29; excluded from 17-market panel."
            },
            "other_impact_events_note": (
                "DOGE had a later POSITION_IMPACT_FACTOR update on 2024-06-11T12:51:32Z (block 220733402); "
                "OP had an earlier update on 2024-05-20T20:02:28Z (block 213300015). "
                "MIN_COLLATERAL_FACTOR was also updated on 2024-05-29T14:10:40Z (BTC/ETH) and 2024-06-07T13:12:14Z (10 markets)."
            ),
        },
        "price_and_spread_definition": {
            "exec_price": "Contract executionPrice from GMX v2 positionChanges (includes contract-computed price impact).",
            "oracle_or_ref_price": "Mid-price 0.5*(indexTokenPriceMin + indexTokenPriceMax) from GMX v2 OrderExecuted tradeActions (pure oracle reference).",
            "x_bps": "(ln(exec_price) - ln(oracle_or_ref_price)) * 1e4",
            "size_usd": "sizeDeltaUsd / 1e30 (actual trade notional in USD).",
        },
        "counts": {
            **counts,
            "n_markets": len(markets),
            "n_treated_markets": len(TREATED_MARKETS),
            "n_control_markets": len(set(markets) - TREATED_MARKETS),
            "unique_wallets": int(trades["wallet_id"].nunique()),
            "date_range_utc": [
                trades["timestamp_utc"].iloc[0],
                trades["timestamp_utc"].iloc[-1],
            ],
            "minute_grid_range_utc": [
                panel["minute_ts"].iloc[0],
                panel["minute_ts"].iloc[-1],
            ],
        },
        "x_bps_trade_level": x_stats,
        "x_bps_1m_panel_active": x_panel_stats,
        "outputs": {
            "trades_csv_gz": str(trades_out.relative_to(REPO_ROOT)),
            "panel_1m_csv_gz": str(panel_out.relative_to(REPO_ROOT)),
            "note_on_format": "Saved as .csv.gz because pyarrow/fastparquet are not installed in .venv.",
        },
        "parameter_events_source_note": param_events.get("note"),
    }

    prov_out.write_text(json.dumps(provenance, indent=2) + "\n", encoding="utf-8")

    print(json.dumps({
        "counts": provenance["counts"],
        "x_bps_trade_level": x_stats,
        "x_bps_1m_panel_active": x_panel_stats,
    }, indent=2))


if __name__ == "__main__":
    main()
