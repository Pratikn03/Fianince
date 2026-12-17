#!/usr/bin/env python3
"""
Route 2 Full-Scale Daily Empirical Test (2010-2026, ~20,000+ ETF-days) + M5 Pro MPS GPU Training.

Uses 16+ years of full daily bars for US Leveraged ETFs (SSO, SPXL, SDS, TQQQ, SQQQ)
anchored against SPY and QQQ:
1. Genuine fundamental-anchored pricing error: x_t = (R_LETF - L * R_und) * 10,000 (bps).
2. Predetermined exogenous rebalancing shock: z_rebal = L * (L - 1) * R_und(t) predicting t+1.
3. HAC + 1,000-rep block-bootstrap 95% CIs for feedback budget S and uniform-cut [theta_lo, theta_hi].
4. Explicit Act / Abstain / Cannot-Identify policy decision.
5. Multi-epoch (200 epochs) PyTorch MLP on Apple M5 Pro GPU (MPS) comparing Prices-Only vs.
   Prices + Verified Rebalancing Flows on out-of-sample tail dislocation (F1, Precision, Recall, AUC, Mean).
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import pandas as pd
import statsmodels.api as sm
import torch
import torch.nn as nn
import yfinance as yf
from sklearn.metrics import accuracy_score, f1_score, precision_score, recall_score, roc_auc_score
from sklearn.preprocessing import StandardScaler

PAIRS = [
    {"letf": "SSO", "und": "SPY", "L": 2.0},
    {"letf": "SPXL", "und": "SPY", "L": 3.0},
    {"letf": "SDS", "und": "SPY", "L": -2.0},
    {"letf": "TQQQ", "und": "QQQ", "L": 3.0},
    {"letf": "SQQQ", "und": "QQQ", "L": -3.0},
]

START_DATE = "2010-02-15"  # TQQQ/SQQQ inception Feb 2010
SAFETY_CEILING = 0.50
BOOT_REPS = 1000
EPOCHS = 200
SEED = 20261217


class DislocationMLP(nn.Module):
    def __init__(self, in_dim: int) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(in_dim, 64),
            nn.GELU(),
            nn.Dropout(0.15),
            nn.Linear(64, 32),
            nn.GELU(),
            nn.Linear(32, 1),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.net(x).squeeze(-1)


def train_and_eval_mps(
    X_tr: np.ndarray,
    y_tr: np.ndarray,
    X_te: np.ndarray,
    y_te: np.ndarray,
    device: torch.device,
    epochs: int = EPOCHS,
) -> dict:
    torch.manual_seed(SEED)
    scaler = StandardScaler()
    X_tr_s = scaler.fit_transform(X_tr).astype(np.float32)
    X_te_s = scaler.transform(X_te).astype(np.float32)

    xt = torch.tensor(X_tr_s, device=device)
    yt = torch.tensor(y_tr.astype(np.float32), device=device)
    xe = torch.tensor(X_te_s, device=device)

    pos_rate = float(y_tr.mean())
    pos_weight = torch.tensor([(1.0 - pos_rate) / max(pos_rate, 1e-6)], device=device)
    criterion = nn.BCEWithLogitsLoss(pos_weight=pos_weight)

    model = DislocationMLP(X_tr.shape[1]).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-3)

    loss_history = []
    model.train()
    for ep in range(epochs):
        opt.zero_grad()
        logits = model(xt)
        loss = criterion(logits, yt)
        loss.backward()
        opt.step()
        if ep in (0, 49, 99, 149, epochs - 1):
            loss_history.append({"epoch": ep + 1, "loss": float(loss.item())})

    model.eval()
    with torch.no_grad():
        probs_tr = torch.sigmoid(model(xt)).cpu().numpy()
        probs_te = torch.sigmoid(model(xe)).cpu().numpy()

    # Select threshold on train set maximizing F1, then evaluate strictly OOS on test set
    best_th, best_tr_f1 = 0.5, -1.0
    for th in np.linspace(0.25, 0.75, 51):
        f1_val = f1_score(y_tr, (probs_tr >= th).astype(int), zero_division=0)
        if f1_val > best_tr_f1:
            best_tr_f1 = f1_val
            best_th = float(th)

    preds_te = (probs_te >= best_th).astype(int)
    return {
        "device": str(device),
        "epochs": epochs,
        "loss_history": loss_history,
        "train_best_threshold": best_th,
        "oos_f1": float(f1_score(y_te, preds_te, zero_division=0)),
        "oos_precision": float(precision_score(y_te, preds_te, zero_division=0)),
        "oos_recall": float(recall_score(y_te, preds_te, zero_division=0)),
        "oos_accuracy": float(accuracy_score(y_te, preds_te)),
        "oos_roc_auc": float(roc_auc_score(y_te, probs_te)),
        "oos_mean_pred_prob": float(probs_te.mean()),
        "oos_true_pos_rate": float(y_te.mean()),
        "oos_brier_score": float(np.mean((probs_te - y_te) ** 2)),
    }


def main() -> None:
    device = torch.device("mps" if torch.backends.mps.is_available() else "cpu")
    tickers = sorted({p["letf"] for p in PAIRS} | {p["und"] for p in PAIRS})
    print(f"Downloading full daily dataset ({START_DATE} -> present) for {tickers} on {device}...")
    df = yf.download(tickers, start=START_DATE, interval="1d", progress=False, auto_adjust=False)
    close = df["Close"].dropna(how="all")
    vol = df["Volume"].dropna(how="all")

    rows = []
    for pair in PAIRS:
        letf, und, lev = pair["letf"], pair["und"], pair["L"]
        rebal_mult = lev * (lev - 1.0)
        s_letf = close[letf].dropna()
        s_und = close[und].dropna()
        v_letf = vol[letf].reindex(s_letf.index).fillna(0.0)
        idx = s_letf.index.intersection(s_und.index)
        r_letf = s_letf.loc[idx].pct_change()
        r_und = s_und.loc[idx].pct_change()
        x_bps = (r_letf - lev * r_und) * 10000.0
        dvol = np.log1p(v_letf.loc[idx] * s_letf.loc[idx])

        sub = pd.DataFrame(
            {
                "date": idx,
                "letf": letf,
                "L": lev,
                "rebal_mult": rebal_mult,
                "x_bps": x_bps,
                "x_next_bps": x_bps.shift(-1),
                "abs_x_bps": x_bps.abs(),
                "abs_x_next_bps": x_bps.abs().shift(-1),
                "r_und_pct": r_und * 100.0,
                "abs_r_und_pct": (r_und * 100.0).abs(),
                "r_und_lag1_pct": (r_und * 100.0).shift(1),
                "vol5_und_pct": (r_und * 100.0).rolling(5).std(),
                "z_rebal_pct": rebal_mult * (r_und * 100.0),
                "abs_z_rebal_pct": (rebal_mult * (r_und * 100.0)).abs(),
                "log_dvol": dvol,
            }
        ).dropna()
        rows.append(sub)

    panel = pd.concat(rows, ignore_index=True).sort_values(["date", "letf"]).reset_index(drop=True)

    # 1. HAC AR(1) and 1,000-rep date-block bootstrap on daily pricing error x_t -> x_{t+1}
    X_ar = sm.add_constant(panel["x_bps"].to_numpy())
    y_ar = panel["x_next_bps"].to_numpy()
    fit_ar = sm.OLS(y_ar, X_ar).fit(cov_type="HAC", cov_kwds={"maxlags": 5})
    S_pt = float(fit_ar.params[1])

    rng = np.random.default_rng(SEED)
    dates = panel["date"].unique()
    by_date = {d: g[["x_next_bps", "x_bps"]].to_numpy() for d, g in panel.groupby("date")}
    s_boot = np.empty(BOOT_REPS)
    for b in range(BOOT_REPS):
        chosen = rng.choice(dates, size=len(dates), replace=True)
        arr = np.vstack([by_date[d] for d in chosen])
        xm = arr[:, 1] - arr[:, 1].mean()
        ym = arr[:, 0] - arr[:, 0].mean()
        s_boot[b] = float(np.dot(xm, ym) / np.dot(xm, xm))
    s_lo, s_hi = float(np.percentile(s_boot, 2.5)), float(np.percentile(s_boot, 97.5))

    # 2. First-stage causal test: predetermined z_rebal(t) -> next-day dislocation |x_{t+1}|
    y_abs = panel["abs_x_next_bps"].to_numpy()
    Xp = sm.add_constant(panel[["abs_x_bps", "abs_r_und_pct", "vol5_und_pct"]].to_numpy())
    Xf = sm.add_constant(panel[["abs_x_bps", "abs_r_und_pct", "vol5_und_pct", "abs_z_rebal_pct", "log_dvol"]].to_numpy())
    fit_p = sm.OLS(y_abs, Xp).fit(cov_type="HC1")
    fit_f = sm.OLS(y_abs, Xf).fit(cov_type="HC1")
    f_rebal = fit_f.f_test("x4 = 0")
    first_stage_f = float(np.asarray(f_rebal.fvalue).item())
    first_stage_p = float(np.asarray(f_rebal.pvalue).item())

    # 3. Walk-forward split (first 50% dates train, second 50% dates OOS test)
    cutoff = sorted(dates)[len(dates) // 2]
    tr = panel["date"] <= cutoff
    te = panel["date"] > cutoff

    thresh_90 = float(np.percentile(panel.loc[tr, "abs_x_next_bps"], 90))
    y_cls_tr = (panel.loc[tr, "abs_x_next_bps"].to_numpy() > thresh_90).astype(int)
    y_cls_te = (panel.loc[te, "abs_x_next_bps"].to_numpy() > thresh_90).astype(int)

    cols_prices = ["abs_x_bps", "x_bps", "r_und_pct", "abs_r_und_pct", "r_und_lag1_pct", "vol5_und_pct"]
    cols_flows = cols_prices + ["z_rebal_pct", "abs_z_rebal_pct", "L", "log_dvol"]

    mlp_prices = train_and_eval_mps(
        panel.loc[tr, cols_prices].to_numpy(),
        y_cls_tr,
        panel.loc[te, cols_prices].to_numpy(),
        y_cls_te,
        device=device,
    )
    mlp_flows = train_and_eval_mps(
        panel.loc[tr, cols_flows].to_numpy(),
        y_cls_tr,
        panel.loc[te, cols_flows].to_numpy(),
        y_cls_te,
        device=device,
    )

    decision = (
        "ABSTAIN"
        if (first_stage_f >= 10.0 and s_hi < SAFETY_CEILING)
        else ("ACT" if (first_stage_f >= 10.0 and s_lo > SAFETY_CEILING) else "CANNOT-IDENTIFY")
    )

    out = {
        "sample_start": str(panel["date"].min().date()),
        "sample_end": str(panel["date"].max().date()),
        "n_etf_days": int(len(panel)),
        "n_trading_days": int(len(dates)),
        "n_train": int(tr.sum()),
        "n_oos_test": int(te.sum()),
        "tail_dislocation_threshold_bps": thresh_90,
        "daily_wedge_summary_bps": {
            "mean": float(panel["x_bps"].mean()),
            "std": float(panel["x_bps"].std()),
            "abs_mean": float(panel["abs_x_bps"].mean()),
            "abs_p90": float(np.percentile(panel["abs_x_bps"], 90)),
        },
        "feedback_budget_daily": {
            "S_point": S_pt,
            "S_hac_se": float(fit_ar.bse[1]),
            "S_ci95": [s_lo, s_hi],
            "safety_ceiling": SAFETY_CEILING,
            "theta_point": 0.0 if S_pt <= SAFETY_CEILING else float(1.0 - SAFETY_CEILING / S_pt),
            "theta_ci95": [0.0, 0.0] if s_hi <= SAFETY_CEILING else [0.0, float(1.0 - SAFETY_CEILING / s_hi)],
        },
        "exogenous_rebal_first_stage": {
            "prices_only_r2": float(fit_p.rsquared),
            "prices_plus_flows_r2": float(fit_f.rsquared),
            "rebal_coef_bps_per_pct": float(fit_f.params[4]),
            "rebal_se_hc1": float(fit_f.bse[4]),
            "rebal_fstat": first_stage_f,
            "rebal_pvalue": first_stage_p,
        },
        "policy_decision": decision,
        "mps_gpu_200epoch_prices_only": mlp_prices,
        "mps_gpu_200epoch_prices_plus_flows": mlp_flows,
    }
    out_path = Path(__file__).resolve().parent / "results_route2_daily_fullscale.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
