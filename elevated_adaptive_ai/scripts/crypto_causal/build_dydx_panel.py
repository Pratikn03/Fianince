"""Fetch real dYdX v4 1-minute candles, recent trades, funding/oracle snapshots,
Coinbase 1-minute spot reference prices, and governance proposals, and build a
uniform 1-minute panel under elevated_adaptive_ai/scripts/crypto_causal/data/.
"""

from __future__ import annotations

import json
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
import requests

DYDX_BASE = "https://indexer.dydx.trade/v4"
COINBASE_BASE = "https://api.exchange.coinbase.com"
GOV_URL = "https://dydx-rest.publicnode.com/cosmos/gov/v1/proposals"

MARKETS = [
    "ETH-USD",
    "BTC-USD",
    "SOL-USD",
    "ARB-USD",
    "LINK-USD",
    "OP-USD",
    "AVAX-USD",
    "DOGE-USD",
]

OUT_DIR = Path(__file__).resolve().parent / "data"


def get_json(url: str, params: dict[str, Any] | None = None, retries: int = 4) -> Any:
    """HTTP GET with exponential backoff for public indexer APIs."""
    for attempt in range(retries):
        try:
            resp = requests.get(url, params=params, timeout=20)
            if resp.status_code == 429:
                time.sleep(1.5 * (attempt + 1))
                continue
            resp.raise_for_status()
            return resp.json()
        except Exception as exc:
            if attempt == retries - 1:
                raise RuntimeError(f"GET failed for {url} params={params}: {exc}") from exc
            time.sleep(1.0 * (attempt + 1))
    return None


def fetch_dydx_candles_1m(market: str, start_dt: datetime, end_dt: datetime) -> pd.DataFrame:
    """Paginate dYdX v4 1MIN candles backwards from end_dt to start_dt."""
    rows: list[dict[str, Any]] = []
    cursor_to = end_dt
    while cursor_to > start_dt:
        data = get_json(
            f"{DYDX_BASE}/candles/perpetualMarkets/{market}",
            params={
                "resolution": "1MIN",
                "limit": 1000,
                "toISO": cursor_to.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            },
        )
        candles = data.get("candles", [])
        if not candles:
            break
        rows.extend(candles)
        oldest_str = candles[-1]["startedAt"]
        oldest_dt = datetime.fromisoformat(oldest_str.replace("Z", "+00:00"))
        if oldest_dt >= cursor_to:
            break
        cursor_to = oldest_dt - timedelta(seconds=1)
        time.sleep(0.12)

    if not rows:
        return pd.DataFrame()

    df = pd.DataFrame(rows)
    df["ts"] = pd.to_datetime(df["startedAt"], utc=True)
    df = df[(df["ts"] >= start_dt) & (df["ts"] < end_dt)].drop_duplicates(subset=["ts"])
    for col in [
        "open",
        "high",
        "low",
        "close",
        "baseTokenVolume",
        "usdVolume",
        "startingOpenInterest",
        "orderbookMidPriceOpen",
        "orderbookMidPriceClose",
    ]:
        if col in df.columns:
            df[col] = pd.to_numeric(df[col], errors="coerce")
    df["trades"] = pd.to_numeric(df.get("trades", 0), errors="coerce").fillna(0).astype(int)
    df["minute_ts"] = df["ts"].dt.as_unit("s").astype("int64")
    return df.sort_values("minute_ts").reset_index(drop=True)


def fetch_dydx_funding(market: str, start_dt: datetime, end_dt: datetime) -> pd.DataFrame:
    """Fetch hourly historical funding & oracle price snapshots from dYdX v4."""
    rows: list[dict[str, Any]] = []
    cursor_to = end_dt
    for _ in range(10):
        data = get_json(
            f"{DYDX_BASE}/historicalFunding/{market}",
            params={
                "limit": 100,
                "effectiveBeforeOrAt": cursor_to.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            },
        )
        items = data.get("historicalFunding", [])
        if not items:
            break
        rows.extend(items)
        oldest_dt = datetime.fromisoformat(items[-1]["effectiveAt"].replace("Z", "+00:00"))
        if oldest_dt <= start_dt or oldest_dt >= cursor_to:
            break
        cursor_to = oldest_dt - timedelta(seconds=1)
        time.sleep(0.1)

    if not rows:
        return pd.DataFrame(columns=["minute_ts", "dydx_funding_rate", "dydx_hourly_oracle_price"])

    df = pd.DataFrame(rows)
    df["ts"] = pd.to_datetime(df["effectiveAt"], utc=True).dt.floor("min")
    df["minute_ts"] = df["ts"].dt.as_unit("s").astype("int64")
    df["dydx_funding_rate"] = pd.to_numeric(df["rate"], errors="coerce")
    df["dydx_hourly_oracle_price"] = pd.to_numeric(df["price"], errors="coerce")
    df = df.drop_duplicates(subset=["minute_ts"]).sort_values("minute_ts")
    return df[["minute_ts", "dydx_funding_rate", "dydx_hourly_oracle_price"]].reset_index(drop=True)


def fetch_dydx_trades(market: str, start_dt: datetime, end_dt: datetime, max_pages: int = 120) -> pd.DataFrame:
    """Fetch individual trades from /v4/trades/perpetualMarket/{market}."""
    rows: list[dict[str, Any]] = []
    cursor_to = end_dt
    for _ in range(max_pages):
        data = get_json(
            f"{DYDX_BASE}/trades/perpetualMarket/{market}",
            params={
                "limit": 100,
                "createdBeforeOrAt": cursor_to.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            },
        )
        trades = data.get("trades", [])
        if not trades:
            break
        rows.extend(trades)
        oldest_dt = datetime.fromisoformat(trades[-1]["createdAt"].replace("Z", "+00:00"))
        if oldest_dt <= start_dt or oldest_dt >= cursor_to:
            break
        cursor_to = oldest_dt - timedelta(milliseconds=1)
        time.sleep(0.08)

    if not rows:
        return pd.DataFrame()

    df = pd.DataFrame(rows)
    df["ts"] = pd.to_datetime(df["createdAt"], utc=True)
    df = df[(df["ts"] >= start_dt) & (df["ts"] < end_dt)].drop_duplicates(subset=["id"])
    df["price"] = pd.to_numeric(df["price"], errors="coerce")
    df["size"] = pd.to_numeric(df["size"], errors="coerce")
    df["size_usd"] = df["price"] * df["size"]
    df["minute_ts"] = df["ts"].dt.floor("min").dt.as_unit("s").astype("int64")
    df["market"] = market
    df["wallet_id"] = "UNAVAILABLE_ANONYMIZED_FEED"
    return df.sort_values("ts").reset_index(drop=True)


def fetch_coinbase_candles_1m(market: str, start_dt: datetime, end_dt: datetime) -> pd.DataFrame:
    """Fetch 1-minute spot candles from Coinbase Exchange API (300-bar chunks)."""
    rows: list[list[float]] = []
    chunk = timedelta(minutes=300)
    cur = start_dt
    while cur < end_dt:
        nxt = min(cur + chunk, end_dt)
        data = get_json(
            f"{COINBASE_BASE}/products/{market}/candles",
            params={
                "granularity": 60,
                "start": cur.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "end": nxt.strftime("%Y-%m-%dT%H:%M:%SZ"),
            },
        )
        if isinstance(data, list) and data:
            rows.extend(data)
        cur = nxt
        time.sleep(0.15)

    if not rows:
        return pd.DataFrame(columns=["minute_ts", "cb_close", "cb_volume"])

    df = pd.DataFrame(rows, columns=["minute_ts", "cb_low", "cb_high", "cb_open", "cb_close", "cb_volume"])
    df["minute_ts"] = df["minute_ts"].astype(int)
    df = df.drop_duplicates(subset=["minute_ts"]).sort_values("minute_ts")
    return df[["minute_ts", "cb_close", "cb_volume"]].reset_index(drop=True)


def fetch_gov_proposals(limit: int = 20) -> list[dict[str, Any]]:
    """Fetch recent dYdX Chain governance proposals from public Cosmos REST."""
    try:
        data = get_json(GOV_URL, params={"pagination.limit": limit, "pagination.reverse": "true"})
        props = data.get("proposals", [])
        return [
            {
                "id": p.get("id"),
                "status": p.get("status"),
                "title": p.get("title"),
                "voting_end_time": p.get("voting_end_time"),
                "submit_time": p.get("submit_time"),
            }
            for p in props
        ]
    except Exception as exc:
        return [{"error": str(exc)}]


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    now_utc = datetime.now(timezone.utc).replace(second=0, microsecond=0)
    end_dt = now_utc - timedelta(minutes=2)
    start_dt = end_dt - timedelta(days=7)
    trades_start_dt = end_dt - timedelta(days=3)

    print(f"Building dYdX v4 1m panel from {start_dt.isoformat()} to {end_dt.isoformat()}")
    markets_meta = get_json(f"{DYDX_BASE}/perpetualMarkets").get("markets", {})
    gov_props = fetch_gov_proposals(20)

    grid_ts = np.arange(int(start_dt.timestamp()), int(end_dt.timestamp()), 60, dtype=np.int64)
    panel_frames: list[pd.DataFrame] = []
    all_trades: list[pd.DataFrame] = []
    per_market_stats: dict[str, Any] = {}

    for mkt in MARKETS:
        print(f"  Fetching {mkt}...")
        mkt_info = markets_meta.get(mkt, {})
        candles = fetch_dydx_candles_1m(mkt, start_dt, end_dt)
        funding = fetch_dydx_funding(mkt, start_dt, end_dt)
        cb = fetch_coinbase_candles_1m(mkt, start_dt, end_dt)
        trades = fetch_dydx_trades(mkt, trades_start_dt, end_dt)

        if not trades.empty:
            all_trades.append(trades)

        base = pd.DataFrame({"minute_ts": grid_ts})
        base["timestamp_utc"] = pd.to_datetime(base["minute_ts"], unit="s", utc=True).dt.strftime("%Y-%m-%dT%H:%M:%SZ")
        base["market"] = mkt

        if not candles.empty:
            base = base.merge(
                candles[
                    [
                        "minute_ts",
                        "open",
                        "high",
                        "low",
                        "close",
                        "baseTokenVolume",
                        "usdVolume",
                        "trades",
                        "startingOpenInterest",
                        "orderbookMidPriceClose",
                    ]
                ],
                on="minute_ts",
                how="left",
            )
        else:
            for c in [
                "open",
                "high",
                "low",
                "close",
                "baseTokenVolume",
                "usdVolume",
                "trades",
                "startingOpenInterest",
                "orderbookMidPriceClose",
            ]:
                base[c] = np.nan

        if not funding.empty:
            base = pd.merge_asof(
                base.sort_values("minute_ts"),
                funding.sort_values("minute_ts"),
                on="minute_ts",
                direction="backward",
            )
        else:
            base["dydx_funding_rate"] = np.nan
            base["dydx_hourly_oracle_price"] = np.nan

        if not cb.empty:
            base = base.merge(cb, on="minute_ts", how="left")
            base["cb_close"] = base["cb_close"].ffill()
        else:
            base["cb_close"] = np.nan
            base["cb_volume"] = np.nan

        if not trades.empty:
            t_agg = (
                trades.assign(
                    buy_usd=np.where(trades["side"] == "BUY", trades["size_usd"], 0.0),
                    sell_usd=np.where(trades["side"] == "SELL", trades["size_usd"], 0.0),
                )
                .groupby("minute_ts", as_index=False)
                .agg(
                    trade_buy_usd=("buy_usd", "sum"),
                    trade_sell_usd=("sell_usd", "sum"),
                    raw_trade_count=("id", "count"),
                )
            )
            base = base.merge(t_agg, on="minute_ts", how="left")
        else:
            base["trade_buy_usd"] = np.nan
            base["trade_sell_usd"] = np.nan
            base["raw_trade_count"] = np.nan

        base["exec_price"] = base["close"].ffill()
        base["oracle_or_ref_price"] = base["cb_close"]
        base["size_usd"] = base["usdVolume"].fillna(0.0)
        base["wallet_id"] = "UNAVAILABLE_ANONYMIZED_FEED"

        net_flow = base["trade_buy_usd"].fillna(0.0) - base["trade_sell_usd"].fillna(0.0)
        candle_dir = np.where(base["close"] >= base["open"], "BUY", "SELL")
        base["side"] = np.where(
            base["size_usd"] == 0,
            "FLAT",
            np.where(
                base["trade_buy_usd"].notna(),
                np.where(net_flow >= 0, "BUY", "SELL"),
                candle_dir,
            ),
        )

        valid_px = (base["exec_price"] > 0) & (base["oracle_or_ref_price"] > 0)
        base["x_bps"] = np.where(
            valid_px,
            (np.log(base["exec_price"]) - np.log(base["oracle_or_ref_price"])) * 1e4,
            np.nan,
        )
        base["market_status"] = mkt_info.get("status", "UNKNOWN")
        base["tick_size"] = mkt_info.get("tickSize")
        base["step_size"] = mkt_info.get("stepSize")
        base["is_router_filtered"] = False

        cols_order = [
            "timestamp_utc",
            "minute_ts",
            "market",
            "side",
            "size_usd",
            "wallet_id",
            "exec_price",
            "oracle_or_ref_price",
            "x_bps",
            "open",
            "high",
            "low",
            "close",
            "baseTokenVolume",
            "trades",
            "startingOpenInterest",
            "orderbookMidPriceClose",
            "dydx_funding_rate",
            "dydx_hourly_oracle_price",
            "cb_volume",
            "trade_buy_usd",
            "trade_sell_usd",
            "raw_trade_count",
            "market_status",
            "tick_size",
            "step_size",
            "is_router_filtered",
        ]
        base = base[cols_order]
        panel_frames.append(base)

        per_market_stats[mkt] = {
            "status": mkt_info.get("status"),
            "grid_minutes": int(len(base)),
            "nonzero_volume_minutes": int((base["size_usd"] > 0).sum()),
            "total_usd_volume": float(base["size_usd"].sum()),
            "raw_trades_3d_fetched": int(len(trades)),
            "x_bps_median": float(base["x_bps"].median()) if base["x_bps"].notna().any() else None,
            "x_bps_std": float(base["x_bps"].std()) if base["x_bps"].notna().any() else None,
        }
        print(
            f"    {mkt}: {len(base)} 1m bars, nonzero_vol={per_market_stats[mkt]['nonzero_volume_minutes']}, "
            f"trades_3d={len(trades)}, status={mkt_info.get('status')}"
        )

    panel_df = pd.concat(panel_frames, ignore_index=True)
    panel_path = OUT_DIR / "dydx_1m_panel.csv.gz"
    panel_df.to_csv(panel_path, index=False, compression="gzip")

    trades_path = OUT_DIR / "dydx_trades_3d.csv.gz"
    if all_trades:
        trades_df = pd.concat(all_trades, ignore_index=True)
        trades_df.to_csv(trades_path, index=False, compression="gzip")
        total_trades_3d = int(len(trades_df))
    else:
        total_trades_3d = 0

    provenance = {
        "venue": "dYdX v4",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "panel_window_utc": {"start": start_dt.isoformat(), "end": end_dt.isoformat(), "days": 7},
        "trades_window_utc": {"start": trades_start_dt.isoformat(), "end": end_dt.isoformat(), "days": 3},
        "endpoints": {
            "perpetualMarkets": f"{DYDX_BASE}/perpetualMarkets",
            "candles_1m": f"{DYDX_BASE}/candles/perpetualMarkets/{{market}}?resolution=1MIN",
            "trades": f"{DYDX_BASE}/trades/perpetualMarket/{{market}}",
            "historicalFunding": f"{DYDX_BASE}/historicalFunding/{{market}}",
            "coinbase_spot_1m": f"{COINBASE_BASE}/products/{{market}}/candles?granularity=60",
            "governance_rest": GOV_URL,
        },
        "wallet_id_note": (
            "dYdX v4 public indexer /v4/trades/perpetualMarket/{market} does NOT expose subaccount "
            "or wallet addresses (only id, side, size, price, type, createdAt, createdAtHeight). "
            "wallet_id is recorded honestly as UNAVAILABLE_ANONYMIZED_FEED."
        ),
        "oracle_ref_note": (
            "dYdX v4 indexer does not provide 1-minute oracle price candles; hourly oracle prices "
            "from /v4/historicalFunding are included as dydx_hourly_oracle_price, while "
            "oracle_or_ref_price uses Coinbase Exchange 1-minute spot close (cb_close) for x_bps."
        ),
        "panel_rows": int(len(panel_df)),
        "trades_3d_rows": total_trades_3d,
        "per_market_stats": per_market_stats,
        "recent_governance_proposals": gov_props,
        "outputs": {
            "panel_csv_gz": str(panel_path),
            "trades_csv_gz": str(trades_path),
        },
    }
    prov_path = OUT_DIR / "dydx_provenance.json"
    prov_path.write_text(json.dumps(provenance, indent=2))
    print(f"Saved {panel_path} ({len(panel_df)} rows), {trades_path} ({total_trades_3d} rows), {prov_path}")


if __name__ == "__main__":
    main()
