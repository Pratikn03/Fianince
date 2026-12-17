"""Fetch real Arbitrum Uniswap v3 Swap event logs for ETH/USDC pools (0.05% and 0.30%,
both native USDC and USDC.e), verify pool addresses via Uniswap v3 Factory, decode
on-chain Swap fields and tx.from, filter known DEX routers/aggregators/MEV contracts,
align with Coinbase ETH-USD 1-minute spot candles, and save swap-level microdata +
uniform 1-minute panel under elevated_adaptive_ai/scripts/crypto_causal/data/.
"""

from __future__ import annotations

import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
import requests

ARB_RPC = "https://arb1.arbitrum.io/rpc"
ARB_BATCH_RPC = "https://arbitrum-one-rpc.publicnode.com"
COINBASE_BASE = "https://api.exchange.coinbase.com"
FACTORY_ADDR = "0x1F98431c8aD98523631AE4a59f267346ea31F984"
WETH_ADDR = "0x82aF49447D8a07e3bd95BD0d56f35241523fBab1"
USDC_NATIVE_ADDR = "0xaf88d065e77c8cC2239327C5EDb3A432268e5831"
USDC_E_ADDR = "0xFF970A61A04b1cA14834A43f5dE4533eBDDB5CC8"

SWAP_TOPIC0 = "0xc42079f94a6350d7e6235f29174924f928cc2ac818eb64fed8004e115fbcca67"
OUT_DIR = Path(__file__).resolve().parent / "data"

# Known DEX routers, aggregators, and MEV/arb contracts on Arbitrum (lowercase)
KNOWN_FILTER_CONTRACTS: dict[str, str] = {
    # Uniswap Routers
    "0x3fc91a3afd70395cd496c647d5a6cc9d4b2b7fad": "UNISWAP_UNIVERSAL_ROUTER",
    "0xec8b0f7ffe3ae75d7ffab09429e3675bb63503e4": "UNISWAP_UNIVERSAL_ROUTER_OLD",
    "0x4c60051384bd2d3c01bfc845cf5f4b44bcbe9de5": "UNISWAP_UNIVERSAL_ROUTER_V1",
    "0xa51afafe0263b40edaef0df8781ea9aa03e381a3": "UNISWAP_UNIVERSAL_ROUTER_ARB",
    "0x68b3465833fb72a70ecdf485e0e4c7bd8665fc45": "UNISWAP_SWAP_ROUTER_02",
    "0xe592427a0aece92de3edee1f18e0157c05861564": "UNISWAP_SWAP_ROUTER_V1",
    # 1inch
    "0x1111111254fb6c44bac0bed2854e76f90643097d": "1INCH_AGGREGATION_ROUTER_V4",
    "0x1111111254eeb25477b68fb85ed929f73a960582": "1INCH_AGGREGATION_ROUTER_V5",
    "0x111111125421ca6dc452d289314280a0f8842a65": "1INCH_AGGREGATION_ROUTER_V6",
    # 0x
    "0xdef1c0ded9bec7f1a1670819833240f027b25eff": "0X_EXCHANGE_PROXY",
    # ParaSwap
    "0xdef171fe48cf0115b1d80b88dc8eab59176fee57": "PARASWAP_AUGUSTUS_V5",
    "0x6a000f20005980200259b80c5102003040001068": "PARASWAP_AUGUSTUS_V6",
    # Odos
    "0xa669e7a0d4b3e4fa48af2de86bd4cd7126be4e13": "ODOS_ROUTER_V2",
    # Known Arbitrum MEV / Wintermute / Arb bots
    "0x51c72848c68a965f66fa7a88855f9f7784502a7f": "MEV_WINTERMUTE_ARB_BOT",
    "0x93c30e6e09f698cfea99b09b5166ed90cfaedd17": "MEV_ARB_CONTRACT",
    "0x96daa0b8a5499ea9323421ed0cda06b345caab73": "MEV_ARB_CONTRACT",
    "0x00000000d4cee3e89907a84df07aea423a6dcade": "MEV_ZERO_PREFIX_BOT",
    "0xe200007fb83b7916a300dfa97c00000073e2edd2": "MEV_ARB_BOT",
}


def rpc_call(method: str, params: list[Any], retries: int = 5) -> Any:
    """Single JSON-RPC call with retry/backoff."""
    payload = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    for attempt in range(retries):
        try:
            r = requests.post(ARB_RPC, json=payload, timeout=25)
            if r.status_code == 429:
                time.sleep(1.5 * (attempt + 1))
                continue
            r.raise_for_status()
            data = r.json()
            if "error" in data:
                raise RuntimeError(f"RPC error: {data['error']}")
            return data["result"]
        except Exception as exc:
            if attempt == retries - 1:
                raise RuntimeError(f"RPC {method} failed: {exc}") from exc
            time.sleep(1.0 * (attempt + 1))
    return None


def rpc_batch(calls: list[dict[str, Any]], retries: int = 6) -> list[dict[str, Any]]:
    """Batch JSON-RPC call with retry/backoff using publicnode (fallback to arb1)."""
    urls = [ARB_BATCH_RPC, ARB_RPC]
    for attempt in range(retries):
        url = urls[attempt % len(urls)] if attempt >= 2 else ARB_BATCH_RPC
        try:
            r = requests.post(url, json=calls, timeout=35)
            if r.status_code == 429:
                time.sleep(2.0 * (attempt + 1))
                continue
            r.raise_for_status()
            data = r.json()
            if not isinstance(data, list):
                raise RuntimeError(f"Unexpected batch response: {data}")
            return data
        except Exception as exc:
            if attempt == retries - 1:
                raise RuntimeError(f"RPC batch failed (len={len(calls)}): {exc}") from exc
            time.sleep(1.5 * (attempt + 1))
    return []


def verify_pools() -> dict[str, dict[str, Any]]:
    """Verify exact pool addresses via Uniswap v3 Factory getPool(token0, token1, fee)."""
    specs = [
        ("WETH-USDC_native_500", WETH_ADDR, USDC_NATIVE_ADDR, 500),
        ("WETH-USDC_native_3000", WETH_ADDR, USDC_NATIVE_ADDR, 3000),
        ("WETH-USDC.e_500", WETH_ADDR, USDC_E_ADDR, 500),
        ("WETH-USDC.e_3000", WETH_ADDR, USDC_E_ADDR, 3000),
    ]
    verified: dict[str, dict[str, Any]] = {}
    for name, tok_a, tok_b, fee in specs:
        a = tok_a.lower().replace("0x", "").rjust(64, "0")
        b = tok_b.lower().replace("0x", "").rjust(64, "0")
        f_hex = hex(fee)[2:].rjust(64, "0")
        res = rpc_call("eth_call", [{"to": FACTORY_ADDR, "data": "0x1698ee82" + a + b + f_hex}, "latest"])
        pool_addr = ("0x" + res[-40:]).lower()
        t0 = "0x" + rpc_call("eth_call", [{"to": pool_addr, "data": "0x0dfe1681"}, "latest"])[-40:].lower()
        t1 = "0x" + rpc_call("eth_call", [{"to": pool_addr, "data": "0xd21220a7"}, "latest"])[-40:].lower()
        verified[name] = {
            "address": pool_addr,
            "fee_tier": fee,
            "fee_pct": fee / 1e4,
            "token0": t0,
            "token1": t1,
        }
    return verified


def decode_int256(hex_word: str) -> int:
    val = int(hex_word, 16)
    if val >= (1 << 255):
        val -= 1 << 256
    return val


def fetch_swap_logs(pool_addr: str, from_block: int, to_block: int, chunk_size: int = 50_000) -> list[dict[str, Any]]:
    """Fetch all Swap logs for a pool over [from_block, to_block] in block chunks."""
    all_logs: list[dict[str, Any]] = []
    cur = from_block
    while cur <= to_block:
        end = min(cur + chunk_size - 1, to_block)
        logs = rpc_call(
            "eth_getLogs",
            [
                {
                    "fromBlock": hex(cur),
                    "toBlock": hex(end),
                    "address": pool_addr,
                    "topics": [SWAP_TOPIC0],
                }
            ],
        )
        if logs:
            all_logs.extend(logs)
        cur = end + 1
        time.sleep(0.05)
    return all_logs


def fetch_block_timestamps(block_nums: list[int], batch_size: int = 100, workers: int = 4) -> dict[int, int]:
    """Batch-fetch block headers (without tx bodies) to map block_num -> timestamp."""
    block_ts: dict[int, int] = {}
    batches = [block_nums[i : i + batch_size] for i in range(0, len(block_nums), batch_size)]

    def _run(chunk: list[int]) -> list[tuple[int, int]]:
        calls = [
            {"jsonrpc": "2.0", "id": bn, "method": "eth_getBlockByNumber", "params": [hex(bn), False]}
            for bn in chunk
        ]
        res = rpc_batch(calls)
        out: list[tuple[int, int]] = []
        for item in res:
            blk = item.get("result")
            if blk:
                out.append((int(blk["number"], 16), int(blk["timestamp"], 16)))
        return out

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_run, b) for b in batches]
        for idx, fut in enumerate(as_completed(futs), 1):
            for bn, ts in fut.result():
                block_ts[bn] = ts
            if idx % 25 == 0 or idx == len(batches):
                print(f"    block timestamps: {idx}/{len(batches)} batches", flush=True)
    return block_ts


def fetch_tx_from(tx_hashes: list[str], batch_size: int = 100, workers: int = 4) -> dict[str, str]:
    """Batch-fetch transaction receipts/objects for swap tx hashes to get tx.from."""
    tx_from: dict[str, str] = {}
    batches = [tx_hashes[i : i + batch_size] for i in range(0, len(tx_hashes), batch_size)]

    def _run(chunk: list[str]) -> list[tuple[str, str]]:
        calls = [
            {"jsonrpc": "2.0", "id": i, "method": "eth_getTransactionByHash", "params": [h]}
            for i, h in enumerate(chunk)
        ]
        res = rpc_batch(calls)
        out: list[tuple[str, str]] = []
        for item in res:
            tx = item.get("result")
            if tx and tx.get("hash") and tx.get("from"):
                out.append((tx["hash"].lower(), tx["from"].lower()))
        return out

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_run, b) for b in batches]
        for idx, fut in enumerate(as_completed(futs), 1):
            for h, frm in fut.result():
                tx_from[h] = frm
            if idx % 25 == 0 or idx == len(batches):
                print(f"    tx.from: {idx}/{len(batches)} batches", flush=True)
    return tx_from


def fetch_coinbase_eth_1m(start_dt: datetime, end_dt: datetime) -> pd.DataFrame:
    """Fetch Coinbase ETH-USD 1-minute spot candles covering [start_dt, end_dt]."""
    rows: list[list[float]] = []
    chunk = timedelta(minutes=300)
    cur = start_dt
    while cur < end_dt:
        nxt = min(cur + chunk, end_dt)
        for attempt in range(4):
            try:
                r = requests.get(
                    f"{COINBASE_BASE}/products/ETH-USD/candles",
                    params={
                        "granularity": 60,
                        "start": cur.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "end": nxt.strftime("%Y-%m-%dT%H:%M:%SZ"),
                    },
                    timeout=20,
                )
                if r.status_code == 429:
                    time.sleep(1.5 * (attempt + 1))
                    continue
                r.raise_for_status()
                data = r.json()
                if isinstance(data, list) and data:
                    rows.extend(data)
                break
            except Exception:
                if attempt == 3:
                    raise
                time.sleep(1.0 * (attempt + 1))
        cur = nxt
        time.sleep(0.12)

    df = pd.DataFrame(rows, columns=["minute_ts", "cb_low", "cb_high", "cb_open", "cb_close", "cb_volume"])
    df["minute_ts"] = df["minute_ts"].astype(int)
    df = df.drop_duplicates(subset=["minute_ts"]).sort_values("minute_ts").reset_index(drop=True)
    return df[["minute_ts", "cb_close", "cb_volume"]]


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("Verifying Uniswap v3 Arbitrum pools via Factory...")
    pools = verify_pools()
    for name, info in pools.items():
        print(f"  {name}: {info['address']} (fee={info['fee_tier']}, t0={info['token0']}, t1={info['token1']})")

    latest_hex = rpc_call("eth_blockNumber", [])
    latest_bn = int(latest_hex, 16)
    # ~6 hours of Arbitrum blocks (~0.25s/block => 86,400 blocks, ~7,500 swaps)
    lookback_blocks = 86_400
    from_bn = latest_bn - lookback_blocks
    print(f"Fetching Swap logs from block {from_bn} to {latest_bn} ({lookback_blocks} blocks)...")

    raw_records: list[dict[str, Any]] = []
    for pool_name, info in pools.items():
        logs = fetch_swap_logs(info["address"], from_bn, latest_bn)
        print(f"  {pool_name}: {len(logs)} raw Swap logs")
        for lg in logs:
            data_hex = lg["data"][2:]
            amount0 = decode_int256(data_hex[0:64])
            amount1 = decode_int256(data_hex[64:128])
            sqrt_price_x96 = int(data_hex[128:192], 16)
            liquidity = int(data_hex[192:256], 16)
            tick = decode_int256(data_hex[256:320])

            # token0 = WETH (18 dec), token1 = USDC (6 dec)
            pool_price = ((sqrt_price_x96 / (1 << 96)) ** 2) * 1e12
            abs_weth = abs(amount0) / 1e18
            abs_usdc = abs(amount1) / 1e6
            exec_price = (abs_usdc / abs_weth) if abs_weth > 0 else pool_price

            raw_records.append(
                {
                    "block_number": int(lg["blockNumber"], 16),
                    "tx_hash": lg["transactionHash"].lower(),
                    "log_index": int(lg["logIndex"], 16),
                    "pool_name": pool_name,
                    "pool_address": info["address"],
                    "fee_tier": info["fee_tier"],
                    "sender": ("0x" + lg["topics"][1][26:]).lower(),
                    "recipient": ("0x" + lg["topics"][2][26:]).lower(),
                    "amount0_weth": amount0 / 1e18,
                    "amount1_usdc": amount1 / 1e6,
                    "size_usd": abs_usdc,
                    "side": "SELL" if amount0 > 0 else "BUY",
                    "sqrtPriceX96": str(sqrt_price_x96),
                    "liquidity": str(liquidity),
                    "tick": tick,
                    "pool_price": pool_price,
                    "exec_price": exec_price,
                }
            )

    swaps_df = pd.DataFrame(raw_records)
    unique_blocks = sorted(swaps_df["block_number"].unique().tolist())
    unique_txs = sorted(swaps_df["tx_hash"].unique().tolist())
    print(f"Fetching timestamps for {len(unique_blocks)} blocks and tx.from for {len(unique_txs)} txs...")
    block_ts = fetch_block_timestamps(unique_blocks, batch_size=50, workers=1)
    tx_from = fetch_tx_from(unique_txs, batch_size=50, workers=1)

    swaps_df["block_ts"] = swaps_df["block_number"].map(block_ts)
    swaps_df["wallet_id"] = swaps_df["tx_hash"].map(tx_from).fillna("UNKNOWN")
    swaps_df = swaps_df.dropna(subset=["block_ts"]).copy()
    swaps_df["block_ts"] = swaps_df["block_ts"].astype(int)
    swaps_df["minute_ts"] = (swaps_df["block_ts"] // 60) * 60
    swaps_df["timestamp_utc"] = pd.to_datetime(swaps_df["block_ts"], unit="s", utc=True).dt.strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )

    # Router / aggregator / MEV filtering across sender, recipient, tx.from
    def classify_filter(row: pd.Series) -> str:
        reasons = []
        for field in ("sender", "recipient", "wallet_id"):
            addr = row[field]
            if addr in KNOWN_FILTER_CONTRACTS:
                reasons.append(f"{field}:{KNOWN_FILTER_CONTRACTS[addr]}")
        return "|".join(reasons)

    swaps_df["filter_reason"] = swaps_df.apply(classify_filter, axis=1)
    swaps_df["is_router_filtered"] = swaps_df["filter_reason"] != ""

    # Fetch Coinbase ETH-USD 1-minute spot candles for the exact block timestamp span
    min_dt = datetime.fromtimestamp(int(swaps_df["minute_ts"].min()), tz=timezone.utc)
    max_dt = datetime.fromtimestamp(int(swaps_df["minute_ts"].max()) + 60, tz=timezone.utc)
    print(f"Fetching Coinbase ETH-USD 1m candles for {min_dt.isoformat()} -> {max_dt.isoformat()}...")
    cb_df = fetch_coinbase_eth_1m(min_dt, max_dt)

    swaps_df = swaps_df.merge(cb_df, on="minute_ts", how="left")
    swaps_df["cb_close"] = swaps_df["cb_close"].ffill().bfill()
    swaps_df["oracle_or_ref_price"] = swaps_df["cb_close"]
    swaps_df["market"] = swaps_df["pool_name"]
    swaps_df["x_bps"] = (np.log(swaps_df["pool_price"]) - np.log(swaps_df["oracle_or_ref_price"])) * 1e4

    total_swaps = int(len(swaps_df))
    filtered_swaps = int(swaps_df["is_router_filtered"].sum())
    retained_swaps = total_swaps - filtered_swaps
    print(f"Swap filtering summary: total={total_swaps}, filtered={filtered_swaps}, retained={retained_swaps}")

    swaps_path = OUT_DIR / "uniswap_arb_swaps.csv.gz"
    swaps_df.sort_values(["block_number", "log_index"]).to_csv(swaps_path, index=False, compression="gzip")

    # Build uniform 1-minute panel across all 4 pools using RETAINED (non-router-filtered) swaps
    grid_ts = np.arange(int(min_dt.timestamp()), int(max_dt.timestamp()), 60, dtype=np.int64)
    panel_frames: list[pd.DataFrame] = []
    per_pool_stats: dict[str, Any] = {}

    for pool_name, info in pools.items():
        sub_all = swaps_df[swaps_df["pool_name"] == pool_name]
        sub_ret = sub_all[~sub_all["is_router_filtered"]].copy()

        per_pool_stats[pool_name] = {
            "pool_address": info["address"],
            "fee_tier": info["fee_tier"],
            "total_swaps": int(len(sub_all)),
            "filtered_swaps": int(sub_all["is_router_filtered"].sum()),
            "retained_swaps": int(len(sub_ret)),
            "retained_volume_usd": float(sub_ret["size_usd"].sum()),
            "retained_x_bps_median": float(sub_ret["x_bps"].median()) if len(sub_ret) else None,
        }

        base = pd.DataFrame({"minute_ts": grid_ts})
        base["timestamp_utc"] = pd.to_datetime(base["minute_ts"], unit="s", utc=True).dt.strftime("%Y-%m-%dT%H:%M:%SZ")
        base["market"] = pool_name
        base["pool_address"] = info["address"]
        base["fee_tier"] = info["fee_tier"]

        base = base.merge(cb_df, on="minute_ts", how="left")
        base["cb_close"] = base["cb_close"].ffill().bfill()
        base["oracle_or_ref_price"] = base["cb_close"]

        # Count filtered swaps per minute for auditability
        filt_counts = (
            sub_all[sub_all["is_router_filtered"]]
            .groupby("minute_ts", as_index=False)
            .size()
            .rename(columns={"size": "filtered_swaps_in_min"})
        )
        base = base.merge(filt_counts, on="minute_ts", how="left")
        base["filtered_swaps_in_min"] = base["filtered_swaps_in_min"].fillna(0).astype(int)

        if not sub_ret.empty:
            sub_ret["pv_pool"] = sub_ret["pool_price"] * sub_ret["size_usd"]
            sub_ret["pv_exec"] = sub_ret["exec_price"] * sub_ret["size_usd"]
            sub_ret["buy_usd"] = np.where(sub_ret["side"] == "BUY", sub_ret["size_usd"], 0.0)
            sub_ret["sell_usd"] = np.where(sub_ret["side"] == "SELL", sub_ret["size_usd"], 0.0)
            agg = sub_ret.groupby("minute_ts", as_index=False).agg(
                size_usd=("size_usd", "sum"),
                pv_pool=("pv_pool", "sum"),
                pv_exec=("pv_exec", "sum"),
                buy_usd=("buy_usd", "sum"),
                sell_usd=("sell_usd", "sum"),
                retained_swaps_in_min=("tx_hash", "count"),
                unique_wallets=("wallet_id", "nunique"),
                wallet_id=("wallet_id", "first"),
            )
            agg["pool_price_vwap"] = np.where(agg["size_usd"] > 0, agg["pv_pool"] / agg["size_usd"], np.nan)
            agg["exec_price_vwap"] = np.where(agg["size_usd"] > 0, agg["pv_exec"] / agg["size_usd"], np.nan)
            base = base.merge(
                agg[
                    [
                        "minute_ts",
                        "size_usd",
                        "pool_price_vwap",
                        "exec_price_vwap",
                        "buy_usd",
                        "sell_usd",
                        "retained_swaps_in_min",
                        "unique_wallets",
                        "wallet_id",
                    ]
                ],
                on="minute_ts",
                how="left",
            )
        else:
            base["size_usd"] = 0.0
            base["pool_price_vwap"] = np.nan
            base["exec_price_vwap"] = np.nan
            base["buy_usd"] = 0.0
            base["sell_usd"] = 0.0
            base["retained_swaps_in_min"] = 0
            base["unique_wallets"] = 0
            base["wallet_id"] = "NONE"

        base["size_usd"] = base["size_usd"].fillna(0.0)
        base["buy_usd"] = base["buy_usd"].fillna(0.0)
        base["sell_usd"] = base["sell_usd"].fillna(0.0)
        base["retained_swaps_in_min"] = base["retained_swaps_in_min"].fillna(0).astype(int)
        base["unique_wallets"] = base["unique_wallets"].fillna(0).astype(int)
        base["wallet_id"] = base["wallet_id"].fillna("NONE")

        base["side"] = np.where(
            base["size_usd"] == 0,
            "FLAT",
            np.where(base["buy_usd"] >= base["sell_usd"], "BUY", "SELL"),
        )
        base["pool_price"] = base["pool_price_vwap"].ffill()
        base["exec_price"] = base["exec_price_vwap"].ffill()
        base["x_bps"] = np.where(
            (base["pool_price"] > 0) & (base["oracle_or_ref_price"] > 0),
            (np.log(base["pool_price"]) - np.log(base["oracle_or_ref_price"])) * 1e4,
            np.nan,
        )
        base["is_router_filtered"] = False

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
            "pool_price",
            "pool_address",
            "fee_tier",
            "buy_usd",
            "sell_usd",
            "retained_swaps_in_min",
            "filtered_swaps_in_min",
            "unique_wallets",
            "is_router_filtered",
        ]
        panel_frames.append(base[cols])

    panel_df = pd.concat(panel_frames, ignore_index=True)
    panel_path = OUT_DIR / "uniswap_arb_1m_panel.csv.gz"
    panel_df.to_csv(panel_path, index=False, compression="gzip")

    provenance = {
        "venue": "Uniswap v3 (Arbitrum One)",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "rpc_endpoint": ARB_RPC,
        "factory_address": FACTORY_ADDR,
        "block_range": {"from_block": from_bn, "to_block": latest_bn, "blocks": lookback_blocks},
        "utc_window": {"start": min_dt.isoformat(), "end": max_dt.isoformat()},
        "coinbase_reference": f"{COINBASE_BASE}/products/ETH-USD/candles?granularity=60",
        "filtering": {
            "total_swaps": total_swaps,
            "filtered_swaps": filtered_swaps,
            "retained_swaps": retained_swaps,
            "filter_rate": filtered_swaps / total_swaps if total_swaps else 0.0,
            "known_filter_contracts": KNOWN_FILTER_CONTRACTS,
        },
        "per_pool_stats": per_pool_stats,
        "panel_rows": int(len(panel_df)),
        "outputs": {
            "swaps_csv_gz": str(swaps_path),
            "panel_csv_gz": str(panel_path),
        },
    }
    prov_path = OUT_DIR / "uniswap_arb_provenance.json"
    prov_path.write_text(json.dumps(provenance, indent=2))
    print(f"Saved {swaps_path} ({total_swaps} swaps), {panel_path} ({len(panel_df)} rows), {prov_path}")


if __name__ == "__main__":
    main()
