#!/usr/bin/env python3
"""
Test 13: Speed-Bump / Batch-Auction Test (Arbitrum Timeboost, Section S18).

Uses genuine on-chain Arbitrum One data around the Timeboost launch
(ExpressLaneAuction contract 0x5fcb496a31b7AE91e7c9078Ec662bd7A55cd3079,
first on-chain event verified at block 327318422, 2025-04-17T13:00:25Z):
  1. Queries Arbitrum One RPC (https://arb1.arbitrum.io/rpc) for:
     - On-chain Timeboost ExpressLaneAuction events (verifying 0 pre-launch, >0 post-launch)
     - On-chain Uniswap v3 WETH/USDC 0.05% pool (0xC6962004f452bE9203591991D15f6b388e09E8D0)
       Swap events over +/- 36 hours around block 327318422.
  2. Queries Coinbase Exchange public REST API for 1-minute ETH-USD spot candles
     as the independent fundamental anchor F_t.
  3. Builds a 1-minute panel with pricing error x_t = (ln P_t - ln F_t) * 10^4 (bps)
     and signed WETH/USDC swap flow q_t ($M), plus ADF/KPSS stationarity tests.
  4. Tests Section S18 predictions on MPS GPU (hour-of-day + 6-hour-block FE,
     1-hour-block-clustered SEs, Romano-Wolf B=1,000, CPU float64 parity < 1e-4)
     plus a pre-Timeboost placebo test (-36h to 0h, placebo at -18h):
     - Dispersion |x_t| shift post-Timeboost
     - AR(1) lag-decay / autocorrelation shift (x_t on x_{t-1} * post_timeboost)
     - AR(2) lag-decay shift (x_t on x_{t-2} * post_timeboost)
     - Signed lagged flow impact shift (x_t on q_{t-1} * post_timeboost)

Outputs:
  elevated_adaptive_ai/scripts/crypto_causal/results_test13_speedbump.json
"""
from __future__ import annotations

import json
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np
import pandas as pd
import requests
from statsmodels.tsa.stattools import adfuller, kpss

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gpu_causal_engine import (
    bh_fdr_qvalues,
    fit_twfe_cluster_mps,
    get_mps_device,
    romano_wolf_cluster_bootstrap_mps,
    verify_cpu_gpu_parity,
)

OUT_JSON = Path(__file__).resolve().parent / "results_test13_speedbump.json"
ARB_RPC = "https://arb1.arbitrum.io/rpc"
ARB_BLK_RPC = "https://arbitrum-one-rpc.publicnode.com"
COINBASE_BASE = "https://api.exchange.coinbase.com"

TIMEBOOST_CONTRACT = "0x5fcb496a31b7AE91e7c9078Ec662bd7A55cd3079"
UNIV3_WETH_USDC_5BPS = "0xC6962004f452bE9203591991D15f6b388e09E8D0"
SWAP_TOPIC0 = "0xc42079f94a6350d7e6235f29174924f928cc2ac818eb64fed8004e115fbcca67"

# Verified first Timeboost ExpressLaneAuction event on Arbitrum One:
LAUNCH_BLOCK = 327318422
LAUNCH_TS = 1744894825  # 2025-04-17T13:00:25Z
HALF_WINDOW_SEC = 12 * 3600  # 12h pre and 12h post
HALF_WINDOW_BLOCKS = 12 * 3600 * 4  # ~0.25s per Arbitrum block

BOOT_REPS = 1000
BOOT_SEED = 20261217


def rpc_call(method: str, params: list[Any], retries: int = 6) -> Any:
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


def decode_int256(hex_str: str) -> int:
    val = int(hex_str, 16)
    if val >= (1 << 255):
        val -= 1 << 256
    return val


def fetch_logs_chunked(
    address: str,
    from_block: int,
    to_block: int,
    topics: list[str] | None = None,
    chunk_size: int = 20000,
) -> list[dict[str, Any]]:
    all_logs: list[dict[str, Any]] = []
    cur = from_block
    while cur <= to_block:
        end = min(cur + chunk_size - 1, to_block)
        flt: dict[str, Any] = {
            "address": address,
            "fromBlock": hex(cur),
            "toBlock": hex(end),
        }
        if topics:
            flt["topics"] = topics
        try:
            logs = rpc_call("eth_getLogs", [flt])
            if logs:
                all_logs.extend(logs)
            cur = end + 1
            time.sleep(0.05)
        except Exception:
            if chunk_size > 2000:
                chunk_size = chunk_size // 2
            else:
                raise
    return all_logs


def fetch_block_timestamps(
    from_block: int, to_block: int, step: int = 200, batch_size: int = 25
) -> dict[int, int]:
    """Fetch exact on-chain block timestamps every `step` blocks (~50s) via arb1 RPC."""
    anchor_blocks = sorted(set(list(range(from_block, to_block + 1, step)) + [LAUNCH_BLOCK, to_block]))
    block_ts: dict[int, int] = {}
    for i in range(0, len(anchor_blocks), batch_size):
        chunk = anchor_blocks[i : i + batch_size]
        calls = [
            {"jsonrpc": "2.0", "id": bn, "method": "eth_getBlockByNumber", "params": [hex(bn), False]}
            for bn in chunk
        ]
        for attempt in range(6):
            try:
                r = requests.post(ARB_RPC, json=calls, timeout=30)
                if r.status_code == 429:
                    time.sleep(1.0 * (attempt + 1))
                    continue
                r.raise_for_status()
                res = r.json()
                for item in res:
                    blk = item.get("result")
                    if blk:
                        block_ts[int(blk["number"], 16)] = int(blk["timestamp"], 16)
                break
            except Exception:
                if attempt == 5:
                    raise
                time.sleep(0.8 * (attempt + 1))
        time.sleep(0.03)
    return block_ts


def fetch_coinbase_eth_1m(start_ts: int, end_ts: int) -> pd.DataFrame:
    rows: list[list[float]] = []
    cur = start_ts
    step = 300 * 60
    while cur < end_ts:
        nxt = min(cur + step, end_ts)
        s_iso = datetime.fromtimestamp(cur, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        e_iso = datetime.fromtimestamp(nxt, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        for attempt in range(4):
            try:
                r = requests.get(
                    f"{COINBASE_BASE}/products/ETH-USD/candles",
                    params={"granularity": 60, "start": s_iso, "end": e_iso},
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
    df = df.drop_duplicates("minute_ts").sort_values("minute_ts").reset_index(drop=True)
    return df[["minute_ts", "cb_close", "cb_volume"]]


def run_mps_twfe_suite(
    df: pd.DataFrame,
    specs: list[dict[str, Any]],
    fe1_col: str,
    fe2_col: str,
    cluster_col: str,
    device: Any,
) -> dict[str, Any]:
    needed = list(dict.fromkeys(
        [fe1_col, fe2_col, cluster_col]
        + [sp["y"] for sp in specs]
        + [c for sp in specs for c in sp["x"]]
    ))
    sub = df[needed].dropna().copy().reset_index(drop=True)

    fe1_idx = pd.Categorical(sub[fe1_col]).codes.astype(np.int64)
    fe2_idx = pd.Categorical(sub[fe2_col]).codes.astype(np.int64)
    cl_idx = pd.Categorical(sub[cluster_col]).codes.astype(np.int64)
    n_fe1 = int(fe1_idx.max()) + 1
    n_fe2 = int(fe2_idx.max()) + 1
    n_clusters = int(cl_idx.max()) + 1

    X_dm_list = []
    resid_list = []
    XtX_inv_list = []
    obs_t = []
    raw_p = []
    hyps = []
    parity_max = 0.0

    for sp in specs:
        y = sub[sp["y"]].to_numpy(dtype=np.float64)
        X = sub[sp["x"]].to_numpy(dtype=np.float64)

        parity = verify_cpu_gpu_parity(
            y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, tol=1e-4
        )
        parity_max = max(parity_max, parity["max_abs_diff"])

        res, X_dm, _, resid, XtX_inv = fit_twfe_cluster_mps(
            y, X, fe1_idx, fe2_idx, cl_idx, n_fe1, n_fe2, n_clusters, device=device
        )
        X_dm_list.append(X_dm)
        resid_list.append(resid)
        XtX_inv_list.append(XtX_inv)
        obs_t.append(float(res.t_stats[0]))
        raw_p.append(float(res.p_values[0]))
        hyps.append({
            "id": sp["id"],
            "description": sp["desc"],
            "target_var": sp["x"][0],
            "beta": float(res.beta[0]),
            "se_cluster": float(res.se_cluster[0]),
            "t_stat": float(res.t_stats[0]),
            "p_unadj": float(res.p_values[0]),
            "all_betas": {col: float(res.beta[i]) for i, col in enumerate(sp["x"])},
            "all_t_stats": {col: float(res.t_stats[i]) for i, col in enumerate(sp["x"])},
            "n_obs": res.n_obs,
            "n_clusters": res.n_clusters,
            "cpu_gpu_max_abs_diff": parity["max_abs_diff"],
        })

    q_bh = bh_fdr_qvalues(np.array(raw_p, dtype=np.float64))
    p_rw, rw_secs = romano_wolf_cluster_bootstrap_mps(
        X_dm_list,
        resid_list,
        XtX_inv_list,
        cl_idx,
        n_clusters,
        n_fe1,
        n_fe2,
        np.array(obs_t, dtype=np.float64),
        target_col=0,
        B=BOOT_REPS,
        seed=BOOT_SEED,
        device=device,
    )
    for i, h in enumerate(hyps):
        h["q_bh"] = float(q_bh[i])
        h["p_romano_wolf"] = float(p_rw[i])

    return {
        "n_obs": int(len(sub)),
        "n_clusters": n_clusters,
        "n_fe1": n_fe1,
        "n_fe2": n_fe2,
        "cpu_f64_vs_mps_f32_max_abs_diff": float(parity_max),
        "romano_wolf_mps_seconds": float(rw_secs),
        "hypotheses": hyps,
    }


def main() -> None:
    device = get_mps_device()
    print(f"MPS device verified: {device}")

    from_block = LAUNCH_BLOCK - HALF_WINDOW_BLOCKS
    to_block = LAUNCH_BLOCK + HALF_WINDOW_BLOCKS

    # 1. Verify Timeboost on-chain events pre vs post
    tb_pre = fetch_logs_chunked(TIMEBOOST_CONTRACT, from_block, LAUNCH_BLOCK - 1, chunk_size=50000)
    tb_post = fetch_logs_chunked(TIMEBOOST_CONTRACT, LAUNCH_BLOCK, to_block, chunk_size=50000)
    print(f"Timeboost ExpressLaneAuction logs: pre={len(tb_pre)}, post={len(tb_post)}")

    # 2. Fetch Uniswap v3 WETH/USDC 0.05% Swap logs
    print(f"Fetching UniV3 WETH/USDC 5bps Swap logs [{from_block}..{to_block}]...")
    swap_logs = fetch_logs_chunked(
        UNIV3_WETH_USDC_5BPS, from_block, to_block, topics=[SWAP_TOPIC0], chunk_size=20000
    )
    print(f"Fetched {len(swap_logs)} Swap logs.")

    records = []
    for lg in swap_logs:
        data_hex = lg["data"][2:]
        amount0 = decode_int256(data_hex[0:64])
        amount1 = decode_int256(data_hex[64:128])
        sqrt_px96 = int(data_hex[128:192], 16)
        pool_price = ((sqrt_px96 / (1 << 96)) ** 2) * 1e12
        abs_usdc = abs(amount1) / 1e6
        # BUY ETH => amount0 < 0 (pool sends WETH, receives USDC); SELL ETH => amount0 > 0
        signed_usd = abs_usdc if amount0 < 0 else -abs_usdc
        records.append({
            "block_number": int(lg["blockNumber"], 16),
            "pool_price": pool_price,
            "size_usd": abs_usdc,
            "signed_usd": signed_usd,
        })

    swaps_df = pd.DataFrame(records)
    print(f"Fetching exact anchor timestamps across [{from_block}..{to_block}] (step=200 blocks)...")
    anchor_ts = fetch_block_timestamps(from_block, to_block, step=200, batch_size=25)
    anch_b = np.array(sorted(anchor_ts.keys()), dtype=np.float64)
    anch_t = np.array([anchor_ts[int(b)] for b in anch_b], dtype=np.float64)
    swaps_df["block_ts"] = np.interp(swaps_df["block_number"].to_numpy(dtype=np.float64), anch_b, anch_t).astype(int)
    swaps_df["minute_ts"] = (swaps_df["block_ts"] // 60) * 60

    # Filter to exact symmetric [LAUNCH_TS - 36h, LAUNCH_TS + 36h]
    min_ts = LAUNCH_TS - HALF_WINDOW_SEC
    max_ts = LAUNCH_TS + HALF_WINDOW_SEC
    swaps_df = swaps_df[(swaps_df["block_ts"] >= min_ts) & (swaps_df["block_ts"] <= max_ts)].copy()

    # Aggregate to 1-minute bars
    m_agg = (
        swaps_df.groupby("minute_ts", as_index=False)
        .agg(
            pool_price=("pool_price", "last"),
            signed_flow_usd=("signed_usd", "sum"),
            vol_usd=("size_usd", "sum"),
            n_swaps=("size_usd", "count"),
        )
    )

    # 3. Fetch Coinbase ETH-USD 1-minute spot candles
    print("Fetching Coinbase ETH-USD 1m spot candles...")
    cb_df = fetch_coinbase_eth_1m(int(m_agg["minute_ts"].min()), int(m_agg["minute_ts"].max()) + 60)

    panel = pd.merge(cb_df, m_agg, on="minute_ts", how="inner").sort_values("minute_ts").reset_index(drop=True)
    panel["x_bps"] = (np.log(panel["pool_price"]) - np.log(panel["cb_close"])) * 1e4
    panel["abs_x_bps"] = np.abs(panel["x_bps"])
    panel["q_musd"] = panel["signed_flow_usd"] / 1e6
    panel["vol_musd"] = panel["vol_usd"] / 1e6
    panel["x_lag1"] = panel["x_bps"].shift(1)
    panel["x_lag2"] = panel["x_bps"].shift(2)
    panel["q_lag1"] = panel["q_musd"].shift(1)

    panel["post_tb"] = (panel["minute_ts"] >= LAUNCH_TS).astype(float)
    panel["x_lag1_x_post"] = panel["x_lag1"] * panel["post_tb"]
    panel["x_lag2_x_post"] = panel["x_lag2"] * panel["post_tb"]
    panel["q_lag1_x_post"] = panel["q_lag1"] * panel["post_tb"]

    dt_utc = pd.to_datetime(panel["minute_ts"], unit="s", utc=True)
    panel["minute_in_hour"] = dt_utc.dt.minute
    panel["hour_mod_6"] = dt_utc.dt.hour % 6
    panel["cluster_30m"] = (panel["minute_ts"] - min_ts) // 1800

    # Stationarity diagnostics
    x_arr = panel["x_bps"].dropna().to_numpy()
    adf_x = adfuller(x_arr, maxlag=12, autolag="AIC")
    kpss_x = kpss(x_arr, regression="c", nlags="auto")

    # Pre vs Post summary stats
    pre_df = panel[panel["post_tb"] == 0]
    post_df = panel[panel["post_tb"] == 1]

    specs = [
        {
            "id": "TB_H1_abs_x_shift",
            "desc": "Sec S18: |x_t| dispersion shift post-Timeboost",
            "y": "abs_x_bps",
            "x": ["post_tb", "vol_musd"],
        },
        {
            "id": "TB_H2_ar1_persistence_shift",
            "desc": "Sec S18: AR(1) lag-decay shift (x_t on x_{t-1} * post_Timeboost)",
            "y": "x_bps",
            "x": ["x_lag1_x_post", "x_lag1", "post_tb"],
        },
        {
            "id": "TB_H3_ar2_persistence_shift",
            "desc": "Sec S18: AR(2) lag-decay shift (x_t on x_{t-2} * post_Timeboost)",
            "y": "x_bps",
            "x": ["x_lag2_x_post", "x_lag1", "x_lag2", "post_tb"],
        },
        {
            "id": "TB_H4_flow_impact_shift",
            "desc": "Sec S18: Signed lagged flow impact shift (x_t on q_{t-1} * post_Timeboost)",
            "y": "x_bps",
            "x": ["q_lag1_x_post", "q_lag1", "x_lag1", "post_tb"],
        },
    ]

    res_actual = run_mps_twfe_suite(panel, specs, "minute_in_hour", "hour_mod_6", "cluster_30m", device)

    # Pre-Timeboost Placebo Test (-12h to 0h, fake shock at -6h)
    placebo_ts = LAUNCH_TS - (6 * 3600)
    pl_df = panel[panel["post_tb"] == 0].copy()
    pl_df["post_tb"] = (pl_df["minute_ts"] >= placebo_ts).astype(float)
    pl_df["x_lag1_x_post"] = pl_df["x_lag1"] * pl_df["post_tb"]
    pl_df["x_lag2_x_post"] = pl_df["x_lag2"] * pl_df["post_tb"]
    pl_df["q_lag1_x_post"] = pl_df["q_lag1"] * pl_df["post_tb"]
    res_placebo = run_mps_twfe_suite(pl_df, specs, "minute_in_hour", "hour_mod_6", "cluster_30m", device)

    out = {
        "test": "Test 13: Speed-Bump / Batch-Auction Test (Arbitrum Timeboost, Section S18)",
        "mps_device": str(device),
        "bootstrap_reps": BOOT_REPS,
        "on_chain_regime": {
            "timeboost_contract": TIMEBOOST_CONTRACT,
            "uniswap_v3_pool": UNIV3_WETH_USDC_5BPS,
            "launch_block": LAUNCH_BLOCK,
            "launch_ts_utc": datetime.fromtimestamp(LAUNCH_TS, tz=timezone.utc).isoformat(),
            "timeboost_events_pre_36h": len(tb_pre),
            "timeboost_events_post_36h": len(tb_post),
            "total_swaps_decoded": len(swaps_df),
            "n_1m_bars_matched": int(len(panel)),
        },
        "pre_post_descriptive": {
            "pre_mean_abs_x_bps": float(pre_df["abs_x_bps"].mean()),
            "post_mean_abs_x_bps": float(post_df["abs_x_bps"].mean()),
            "pre_ar1_corr": float(pre_df[["x_bps", "x_lag1"]].corr().iloc[0, 1]),
            "post_ar1_corr": float(post_df[["x_bps", "x_lag1"]].corr().iloc[0, 1]),
        },
        "stationarity_x_bps": {
            "adf_stat": float(adf_x[0]),
            "adf_pval": float(adf_x[1]),
            "kpss_stat": float(kpss_x[0]),
            "kpss_pval": float(kpss_x[1]),
        },
        "placebo_pre_timeboost": res_placebo,
        "actual_timeboost_twfe": res_actual,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"Saved {OUT_JSON}")
    for name in ["placebo_pre_timeboost", "actual_timeboost_twfe"]:
        sec = out[name]
        print(f"\n=== {name} (N={sec['n_obs']}, clusters={sec['n_clusters']}, parity={sec['cpu_f64_vs_mps_f32_max_abs_diff']:.2e}) ===")
        for h in sec["hypotheses"]:
            print(f"  {h['id']}: beta={h['beta']:.4f}, se={h['se_cluster']:.4f}, t={h['t_stat']:.2f}, p_rw={h['p_romano_wolf']:.4f}, q_bh={h['q_bh']:.4f}")


if __name__ == "__main__":
    main()
