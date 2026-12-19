#!/usr/bin/env python3
"""
Drop-in supervisory test protocol for the open-agenda item on order-level identification of p_atom in:
"What Public Prices Certify: Dormant Strategies, Netting, and Certifiable Fee Design"

Implements the three-step protocol on MiFID II RTS 24 (Commission Delegated
Regulation (EU) 2017/580, Annex Table 2) or SEC CAT Industry Member order records:
  (a) Sleeve flow construction from proprietary order/trade records.
  (b) Unconditional and regime-conditional zero-atom estimators (p_hat_atom,
      p_hat_atom(z)) and dependent kink-retention share (kappa_hat) with
      trading-day block-bootstrap standard errors.
  (c) Falsifiable dormant-sleeve awakening DiD regression on
      Post_t * (1 - p_hat_atom_pre) with firm-sleeve and time fixed effects.

Running this script directly executes a self-contained synthetic benchmark
using RTS 24 / CAT-aligned column names to verify end-to-end execution.
"""

from __future__ import annotations

import numpy as np
import pandas as pd


def construct_sleeve_flows(
    orders: pd.DataFrame,
    schema: str = "rts24",
    bin_freq: str = "1min",
) -> pd.DataFrame:
    """Step (a): Filter proprietary flow and aggregate signed sleeve flow u_{i,k,t}."""
    df = orders.copy()
    if schema.lower() == "rts24":
        df = df[df["trading_capacity"] == "DEAL"].copy()
        df["firm_id"] = df["entity_lei"]
        df["sleeve_id"] = (
            df["investment_decision_within_firm"].astype(str)
            + "|"
            + df["execution_within_firm"].astype(str)
        )
        ts_col = "event_datetime"
    elif schema.lower() == "cat":
        df = df[df["accountHolderType"].isin(["P", "E"])].copy()
        df["firm_id"] = df["CATReporterIMID"]
        sleeve_col = "sleeveHash" if "sleeveHash" in df.columns else "firmDesignatedID"
        df["sleeve_id"] = df["firmDesignatedID"].astype(str) + "|" + df[sleeve_col].astype(str)
        ts_col = "eventTimestamp"
    else:
        raise ValueError("schema must be 'rts24' or 'cat'")

    sign = np.where(df["side"].astype(str).str.upper().isin(["B", "BUY", "1"]), 1.0, -1.0)
    df["signed_qty"] = sign * df["quantity"].astype(float)
    df["time_bin"] = pd.to_datetime(df[ts_col]).dt.floor(bin_freq)
    df["trade_date"] = df["time_bin"].dt.date

    agg = (
        df.groupby(["firm_id", "sleeve_id", "trade_date", "time_bin"], as_index=False)["signed_qty"]
        .sum()
        .rename(columns={"signed_qty": "u_ikt"})
    )
    return agg


def estimate_zero_atom_and_kappa(
    panel: pd.DataFrame,
    n_boot: int = 200,
    seed: int = 42,
) -> pd.DataFrame:
    """Step (b): Compute p_hat_atom, p_hat_atom(z), kappa_hat, and day-block bootstrap SEs."""
    rng = np.random.default_rng(seed)

    # Complete grid across (firm_id, sleeve_id) x observed time_bins
    firms_sleeves = panel[["firm_id", "sleeve_id"]].drop_duplicates()
    bins_meta = panel[["trade_date", "time_bin", "regime_z"]].drop_duplicates()
    grid = firms_sleeves.merge(bins_meta, how="cross").merge(
        panel[["firm_id", "sleeve_id", "time_bin", "u_ikt"]],
        on=["firm_id", "sleeve_id", "time_bin"],
        how="left",
    )
    grid["u_ikt"] = grid["u_ikt"].fillna(0.0)

    firm_total = grid.groupby(["firm_id", "time_bin"])["u_ikt"].transform("sum")
    grid["u0_minus_k"] = firm_total - grid["u_ikt"]
    grid["is_zero_bg"] = (grid["u0_minus_k"] == 0.0).astype(float)

    rows = []
    for (firm, sleeve), grp in grid.groupby(["firm_id", "sleeve_id"]):
        p_atom = grp["is_zero_bg"].mean()
        denom_abs = np.abs(grp["u_ikt"]).sum()
        kappa = (
            (np.abs(grp["u_ikt"]) * grp["is_zero_bg"]).sum() / denom_abs
            if denom_abs > 0
            else p_atom
        )

        # Regime-conditional p_atom(z)
        reg_map = {}
        for z_val, z_grp in grp.groupby("regime_z"):
            reg_map[f"p_atom_z{z_val}"] = z_grp["is_zero_bg"].mean()

        # Trading-day block bootstrap SE
        day_groups = [g["is_zero_bg"].to_numpy() for _, g in grp.groupby("trade_date")]
        n_days = len(day_groups)
        boot_vals = np.empty(n_boot)
        for b in range(n_boot):
            idx = rng.integers(0, n_days, size=n_days)
            sample = np.concatenate([day_groups[i] for i in idx])
            boot_vals[b] = sample.mean()
        se_boot = float(boot_vals.std(ddof=1)) if n_days > 1 else 0.0

        row = {
            "firm_id": firm,
            "sleeve_id": sleeve,
            "p_hat_atom": float(p_atom),
            "se_block_boot": se_boot,
            "kappa_hat": float(kappa),
        }
        row.update(reg_map)
        rows.append(row)

    return pd.DataFrame(rows)


def run_awakening_did(
    panel: pd.DataFrame,
    pre_atom_df: pd.DataFrame,
    post_col: str = "post",
) -> dict[str, float]:
    """Step (c): Within-transformed DiD of sleeve activation on Post_t * (1 - p_hat_atom_pre)."""
    df = panel.merge(pre_atom_df[["firm_id", "sleeve_id", "p_hat_atom"]], on=["firm_id", "sleeve_id"])
    df["unit"] = df["firm_id"].astype(str) + "::" + df["sleeve_id"].astype(str)
    df["active"] = (df["u_ikt"] != 0.0).astype(float)
    df["x_treat"] = df[post_col].astype(float) * (1.0 - df["p_hat_atom"])

    # Two-way within transformation (unit FE + time_bin FE)
    for col in ["active", "x_treat"]:
        unit_mean = df.groupby("unit")[col].transform("mean")
        time_mean = df.groupby("time_bin")[col].transform("mean")
        grand_mean = df[col].mean()
        df[f"{col}_dm"] = df[col] - unit_mean - time_mean + grand_mean

    x = df["x_treat_dm"].to_numpy()
    y = df["active_dm"].to_numpy()
    denom = float(np.dot(x, x))
    beta = float(np.dot(x, y) / denom) if denom > 0 else np.nan
    resid = y - beta * x
    # Cluster-robust SE by unit
    scores = []
    for _, grp in df.assign(xr=x * resid).groupby("unit"):
        scores.append(grp["xr"].sum())
    n_u = len(scores)
    var_cluster = (n_u / max(n_u - 1, 1)) * sum(s * s for s in scores) / (denom**2)
    se = float(np.sqrt(var_cluster))
    return {"beta_did": beta, "se_cluster_unit": se, "t_stat": beta / se if se > 0 else np.nan}


def _run_synthetic_verification() -> None:
    """Self-contained synthetic RTS 24 test verifying zero-atom recovery and DiD sign."""
    rng = np.random.default_rng(2026)
    n_days = 10
    bins_per_day = 20
    times = []
    regimes = []
    posts = []
    for d in range(n_days):
        base = pd.Timestamp("2026-01-05 09:30:00") + pd.Timedelta(days=d)
        for b in range(bins_per_day):
            times.append(base + pd.Timedelta(minutes=b))
            regimes.append(1 if b >= 10 else 0)
            posts.append(1 if d >= n_days // 2 else 0)

    records = []
    # Firm A: multi-sleeve continuous background (p_atom ~ 0.05) -> target sleeve awakens post
    # Firm B: sparse background (p_atom ~ 0.80) -> target sleeve stays mostly dormant post
    firms = [(f"LEI_MULTI_{i}", 0.92) for i in range(5)] + [(f"LEI_SPARSE_{i}", 0.20) for i in range(5)]
    for firm, bg_active_prob in firms:
        for t_idx, (ts, z, post) in enumerate(zip(times, regimes, posts)):
            if rng.random() < bg_active_prob:
                records.append(
                    {
                        "entity_lei": firm,
                        "trading_capacity": "DEAL",
                        "investment_decision_within_firm": "ALGO_BG",
                        "execution_within_firm": "EXEC_BG",
                        "event_datetime": ts,
                        "side": "BUY" if rng.random() < 0.5 else "SELL",
                        "quantity": float(rng.integers(10, 100)),
                        "regime_z": z,
                        "post": post,
                    }
                )
            # Candidate dormant sleeve: awakens in post period proportionally to (1 - p_atom)
            wake_prob = 0.02 if post == 0 else (0.02 + 0.50 * bg_active_prob)
            if rng.random() < wake_prob:
                records.append(
                    {
                        "entity_lei": firm,
                        "trading_capacity": "DEAL",
                        "investment_decision_within_firm": "ALGO_DORM",
                        "execution_within_firm": "EXEC_DORM",
                        "event_datetime": ts,
                        "side": "BUY" if rng.random() < 0.5 else "SELL",
                        "quantity": float(rng.integers(5, 30)),
                        "regime_z": z,
                        "post": post,
                    }
                )

    orders = pd.DataFrame(records)
    flows = construct_sleeve_flows(orders, schema="rts24", bin_freq="1min")
    meta = pd.DataFrame({"time_bin": times, "regime_z": regimes, "post": posts})
    meta["trade_date"] = pd.to_datetime(meta["time_bin"]).dt.date

    # Complete balanced panel for pre-period estimation and full DiD
    units = pd.DataFrame(
        [(f, s) for f, _ in firms for s in ("ALGO_BG|EXEC_BG", "ALGO_DORM|EXEC_DORM")],
        columns=["firm_id", "sleeve_id"],
    )
    full_panel = units.merge(meta, how="cross").merge(
        flows[["firm_id", "sleeve_id", "time_bin", "u_ikt"]],
        on=["firm_id", "sleeve_id", "time_bin"],
        how="left",
    )
    full_panel["u_ikt"] = full_panel["u_ikt"].fillna(0.0)

    pre_est = estimate_zero_atom_and_kappa(full_panel[full_panel["post"] == 0])
    dorm_panel = full_panel[full_panel["sleeve_id"] == "ALGO_DORM|EXEC_DORM"]
    did_res = run_awakening_did(dorm_panel, pre_est)

    print("=== Synthetic RTS 24 Verification ===")
    print(pre_est.to_string(index=False))
    print("\nDormant-sleeve DiD on Post * (1 - p_hat_atom_pre):")
    print(f"  beta_did = {did_res['beta_did']:.4f}, SE = {did_res['se_cluster_unit']:.4f}, t = {did_res['t_stat']:.2f}")


if __name__ == "__main__":
    _run_synthetic_verification()
