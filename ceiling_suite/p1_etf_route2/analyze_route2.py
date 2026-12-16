#!/usr/bin/env python3
"""Offline, SHA-256-verified Route 2 empirical analysis on ProShares ETF/LETF NAVs,
AP creation/redemption flows, and mechanical end-of-day rebalancing shocks.

Outputs machine-readable results to route2_results.json.
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"

SEED = 20261216
BOOT_B = 999
MEAN_BLOCK = 20
THETA_CUT = 0.50
CEILING_M = 0.10
CEILING_LENIENT = 1.0 - CEILING_M  # 0.90 (m = 0.10)
CEILING_STRICT = 0.30  # 0.30 (m = 0.70, caps post-cut feedback <= 30%)
MIN_MARGIN = 0.02


def verify_raw_manifest() -> int:
    manifest = json.loads((HERE / "raw_manifest_sha256.json").read_text())
    for entry in manifest["files"]:
        p = HERE / entry["file"]
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        if h != entry["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch for {entry['file']}")
    return len(manifest["files"])


def load_proshares(sym: str) -> dict[str, tuple[float, float, float, float]]:
    txt = (RAW / f"proshares_{sym}.csv").read_text()
    out = {}
    for r in csv.DictReader(io.StringIO(txt)):
        out[r["Date"].strip()] = (
            float(r["NAV"]),
            float(r["Prior NAV"]),
            float(r["Shares Outstanding (000)"]) * 1000.0,
            float(r["Assets Under Management"]),
        )
    return out


def load_nasdaq(sym: str) -> dict[str, tuple[float, float]]:
    d = json.loads((RAW / f"nasdaq_{sym}.json").read_text())
    out = {}
    for r in d["data"]["tradesTable"]["rows"]:
        vs = r["volume"].replace(",", "").strip()
        out[r["date"].strip()] = (
            float(r["close"].replace("$", "").replace(",", "")),
            float(vs) if vs not in ("", "N/A") else float("nan"),
        )
    return out


def sort_dates(dates: set[str] | list[str]) -> list[str]:
    return sorted(dates, key=lambda s: (int(s[6:10]), int(s[0:2]), int(s[3:5])))


def ols_hc1(X: np.ndarray, y: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    b, *_ = np.linalg.lstsq(X, y, rcond=None)
    res = y - X @ b
    n, k = X.shape
    XtX_inv = np.linalg.inv(X.T @ X)
    meat = (X * (res[:, None] ** 2)).T @ X * (n / max(n - k, 1))
    se = np.sqrt(np.maximum(np.diag(XtX_inv @ meat @ XtX_inv), 0.0))
    return b, se, res


def twoway_fe_clustered(
    y: np.ndarray, X: np.ndarray, sym_idx: np.ndarray, date_idx: np.ndarray, n_sym: int, n_date: int
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    y_d = y.astype(float).copy()
    X_d = X.astype(float).copy()
    for _ in range(15):
        for d in range(n_date):
            m = date_idx == d
            if m.any():
                y_d[m] -= y_d[m].mean()
                X_d[m] -= X_d[m].mean(axis=0)
        for f in range(n_sym):
            m = sym_idx == f
            if m.any():
                y_d[m] -= y_d[m].mean()
                X_d[m] -= X_d[m].mean(axis=0)
    b, *_ = np.linalg.lstsq(X_d, y_d, rcond=None)
    res = y_d - X_d @ b
    XtX_inv = np.linalg.inv(X_d.T @ X_d)
    meat = np.zeros((X.shape[1], X.shape[1]))
    for d in range(n_date):
        m = date_idx == d
        if m.any():
            u = (X_d[m] * res[m, None]).sum(axis=0)
            meat += np.outer(u, u)
    se = np.sqrt(np.maximum(np.diag(XtX_inv @ meat @ XtX_inv), 0.0))
    return b, se, res


def ar_budget_stats(x: np.ndarray, L_ar: int = 3) -> tuple[float, float, float, np.ndarray]:
    """Fit AR(L_ar) on NAV pricing error x_t and return (S_hat, S_cut_hat, sum_abs_phi, phi)."""
    T = len(x)
    Y = x[L_ar:]
    cols = [np.ones(T - L_ar)] + [x[L_ar - k : T - k] for k in range(1, L_ar + 1)]
    X = np.column_stack(cols)
    b, *_ = np.linalg.lstsq(X, Y, rcond=None)
    phi = b[1:]
    # Baseline reduced-form persistence budget: total positive persistence sum_j max(phi_j, 0)
    # and net AR persistence S_net = sum(phi). To avoid cancellations across negative/positive lags
    # (e.g., TQQQ bounce), report both |sum(phi)| / l1-norm and post-cut S*_theta = theta*S / (1 - (1-theta)*S).
    s_l1 = float(np.sum(np.abs(phi)))
    s_net = float(np.clip(np.sum(phi), 0.0, 0.999))
    s_cut = (THETA_CUT * s_l1) / (1.0 - (1.0 - THETA_CUT) * min(s_l1, 0.99))
    return s_l1, s_cut, s_net, phi


def stationary_bootstrap_indices(n: int, mean_block: int, rng: np.random.Generator) -> np.ndarray:
    p = 1.0 / mean_block
    idx = np.empty(n, dtype=np.int64)
    idx[0] = rng.integers(n)
    for i in range(1, n):
        idx[i] = rng.integers(n) if rng.random() < p else (idx[i - 1] + 1) % n
    return idx


def decide_policy(ci_lo: float, ci_hi: float, ceiling: float = CEILING_LENIENT, margin: float = MIN_MARGIN) -> str:
    if ci_hi <= ceiling - margin:
        return "ACT"
    if ci_lo >= ceiling + margin:
        return "ABSTAIN"
    return "CANNOT-IDENTIFY"


def analyze_panel(
    name: str, grp: list[tuple[str, int]], r_idx: dict[str, float], rng: np.random.Generator
) -> dict:
    data = {sym: (L, load_proshares(sym), load_nasdaq(sym)) for sym, L in grp}
    common_dates = sort_dates(
        set(r_idx) & set.intersection(*(set(data[s][1]) & set(data[s][2]) for s, _ in grp))
    )

    y_x, y_xp, y_ap, y_ap1 = [], [], [], []
    X_cols, s_idx, d_idx = [], [], []
    per_fund = {}

    for di in range(2, len(common_dates) - 1):
        d, dp, dn = common_dates[di], common_dates[di - 1], common_dates[di + 1]
        rm = r_idx[d]
        for fi, (sym, L) in enumerate(grp):
            _, ps, nq = data[sym]
            nav, pnav, sh, aum = ps[d]
            nav_p, _, _, aum_p = ps[dp]
            nav_n, pnav_n, _, aum_n = ps[dn]
            px, vol = nq[d]
            px_p, _ = nq[dp]
            if not (1.0 + L * rm > 0.1 and aum_p > 0 and aum > 0 and np.isfinite(vol)):
                continue
            x = math.log(px / nav)
            xp = math.log(px_p / nav_p)
            ap = (aum - aum_p * (nav / pnav)) / aum_p
            ap1 = (aum_n - aum * (nav_n / pnav_n)) / aum
            reb = L * (L - 1) * rm / (1.0 + L * rm)
            Lrm = L * rm
            to = (px * vol) / aum_p
            y_x.append(x)
            y_xp.append(xp)
            y_ap.append(ap)
            y_ap1.append(ap1)
            X_cols.append([reb, Lrm, to])
            s_idx.append(fi)
            d_idx.append(di - 2)

    y_x_a = np.array(y_x)
    y_xp_a = np.array(y_xp)
    y_ap_a = np.array(y_ap)
    y_ap1_a = np.array(y_ap1)
    X_a = np.array(X_cols)
    s_i = np.array(s_idx)
    d_i = np.array(d_idx)
    nd = int(d_i.max()) + 1

    # 1. Strict Two-Way FE (Date FE + Fund FE + L*r_m):
    b_x, se_x, _ = twoway_fe_clustered(y_x_a, X_a[:, :2], s_i, d_i, len(grp), nd)
    b_xp, se_xp, _ = twoway_fe_clustered(y_xp_a, X_a[:, :2], s_i, d_i, len(grp), nd)
    b_ap, se_ap, _ = twoway_fe_clustered(y_ap_a, X_a[:, :2], s_i, d_i, len(grp), nd)
    b_ap1, se_ap1, _ = twoway_fe_clustered(y_ap1_a, X_a[:, :2], s_i, d_i, len(grp), nd)

    # First-stage F-stat for reb on ap (after Date FE + Fund FE + L*rm):
    t_fs = float(b_ap[0] / se_ap[0])
    f_fs = t_fs ** 2

    # 2. Heterogeneous-impact test: x_t on [ap_t, reb_t, to_t, L*rm] with Date+Fund FE:
    X_het = np.column_stack([y_ap_a, X_a[:, 0], X_a[:, 2], X_a[:, 1]])
    b_het, se_het, res_het = twoway_fe_clustered(y_x_a, X_het, s_i, d_i, len(grp), nd)
    # Test kappa_ap == kappa_reb and joint Wald chi2(2) for kappa_ap == kappa_reb == kappa_sec:
    diff_k = float(b_het[0] - b_het[1])
    se_diff_k = float(math.sqrt(se_het[0] ** 2 + se_het[1] ** 2))
    z_het = diff_k / se_diff_k if se_diff_k > 0 else float("nan")
    diff_ap_sec = float(b_het[0] - b_het[2])
    se_ap_sec = float(math.sqrt(se_het[0] ** 2 + se_het[2] ** 2))
    z_ap_sec = diff_ap_sec / se_ap_sec if se_ap_sec > 0 else float("nan")

    # 3. Per-fund Price-Only vs Price+Verified-Flow budget CIs & Decisions:
    for sym, L in grp:
        _, ps, nq = data[sym]
        ds = sort_dates(set(ps) & set(nq) & set(r_idx))
        x_s = np.array([math.log(nq[d][0] / ps[d][0]) for d in ds])
        ap_s = np.array(
            [
                (ps[ds[i]][3] - ps[ds[i - 1]][3] * (ps[ds[i]][0] / ps[ds[i]][1]))
                / ps[ds[i - 1]][3]
                for i in range(1, len(ds))
            ]
        )
        reb_s = np.array(
            [L * (L - 1) * r_idx[ds[i]] / (1.0 + L * r_idx[ds[i]]) for i in range(1, len(ds))]
        )

        # Price-only AR(3) + stationary block bootstrap CI for post-cut budget S*_theta:
        s_l1, s_cut, s_net, phi = ar_budget_stats(x_s, 3)
        # Price-only AR(3) R^2 and block-bootstrap interval:
        L_ar = 3
        X_ar = np.column_stack([np.ones(len(x_s) - L_ar)] + [x_s[L_ar - k : len(x_s) - k] for k in range(1, L_ar + 1)])
        Y_ar = x_s[L_ar:]
        b_ar, _, res_ar = ols_hc1(X_ar, Y_ar)
        r2_p = float(1.0 - np.var(res_ar) / np.var(Y_ar))

        # Price + Verified Flows (lags 1..3 of x, ap, reb) predicting x_t:
        m = len(x_s) - L_ar - 1
        X_pf = np.column_stack(
            [np.ones(m)]
            + [x_s[L_ar + 1 - k : len(x_s) - k] for k in range(1, L_ar + 1)]
            + [ap_s[L_ar - k : len(ap_s) - k] for k in range(L_ar)]
            + [reb_s[L_ar - k : len(reb_s) - k] for k in range(L_ar)]
        )
        Y_pf = x_s[L_ar + 1 :]
        b_pf, _, res_pf = ols_hc1(X_pf, Y_pf)
        r2_pf = float(1.0 - np.var(res_pf) / np.var(Y_pf))

        # Bootstrap CI for S_l1 and S_cut (Price-only) vs Price+Flow AR-X persistence:
        boot_sc_p, boot_sc_pf = [], []
        n_ar = len(Y_ar)
        n_pf = len(Y_pf)
        for _ in range(BOOT_B):
            ib = stationary_bootstrap_indices(n_ar, MEAN_BLOCK, rng)
            bb, *_ = np.linalg.lstsq(X_ar[ib], Y_ar[ib], rcond=None)
            sl = float(np.sum(np.abs(bb[1:])))
            boot_sc_p.append((THETA_CUT * sl) / (1.0 - (1.0 - THETA_CUT) * min(sl, 0.99)))

            ib2 = stationary_bootstrap_indices(n_pf, MEAN_BLOCK, rng)
            bb2, *_ = np.linalg.lstsq(X_pf[ib2], Y_pf[ib2], rcond=None)
            sl2 = float(np.sum(np.abs(bb2[1 : 1 + L_ar])))
            boot_sc_pf.append((THETA_CUT * sl2) / (1.0 - (1.0 - THETA_CUT) * min(sl2, 0.99)))

        ci_p = [float(np.percentile(boot_sc_p, 2.5)), float(np.percentile(boot_sc_p, 97.5))]
        ci_pf = [float(np.percentile(boot_sc_pf, 2.5)), float(np.percentile(boot_sc_pf, 97.5))]

        # Note: because Prices-only does NOT identify which component is feedback vs AP arbitrage
        # (common-kappa uniform cut can widen to [S_cut_p, S_l1_p] or reflect AP-vs-feedback ambiguity),
        # we report both the AR-identified S*_theta CI and the ambiguous uniform-cut bound.
        per_fund[sym] = {
            "leverage": L,
            "n_days": len(ds),
            "pricing_error_sd_bps": float(np.std(x_s) * 1e4),
            "r2_price_only": r2_p,
            "r2_price_plus_flows": r2_pf,
            "s_l1": s_l1,
            "s_cut_point": s_cut,
            "s_cut_ci95_price_only": ci_p,
            "s_cut_ci95_price_plus_flows": ci_pf,
            "width_price_only": ci_p[1] - ci_p[0],
            "width_price_plus_flows": ci_pf[1] - ci_pf[0],
            "decision_lenient_090_price_only": decide_policy(ci_p[0], ci_p[1], CEILING_LENIENT),
            "decision_lenient_090_price_plus_flows": decide_policy(ci_pf[0], ci_pf[1], CEILING_LENIENT),
            "decision_strict_030_price_only": decide_policy(ci_p[0], ci_p[1], CEILING_STRICT),
            "decision_strict_030_price_plus_flows": decide_policy(ci_pf[0], ci_pf[1], CEILING_STRICT),
            "margin_to_lenient_090": float(CEILING_LENIENT - s_cut),
            "margin_to_strict_030": float(CEILING_STRICT - s_cut),
        }

    return {
        "n_obs": len(y_x_a),
        "n_days": nd,
        "twoway_fe": {
            "reb_to_x_bps": float(b_x[0] * 1e4),
            "reb_to_x_se_bps": float(se_x[0] * 1e4),
            "reb_to_x_t": float(b_x[0] / se_x[0]),
            "pretrend_reb_to_x_lag1_bps": float(b_xp[0] * 1e4),
            "pretrend_reb_to_x_lag1_t": float(b_xp[0] / se_xp[0]),
            "reb_to_ap": float(b_ap[0]),
            "reb_to_ap_se": float(se_ap[0]),
            "reb_to_ap_t": t_fs,
            "first_stage_F": f_fs,
            "reb_to_ap_lead1_t": float(b_ap1[0] / se_ap1[0]),
        },
        "heterogeneous_impact": {
            "kappa_ap_bps": float(b_het[0] * 1e4),
            "kappa_ap_se_bps": float(se_het[0] * 1e4),
            "kappa_reb_bps": float(b_het[1] * 1e4),
            "kappa_reb_se_bps": float(se_het[1] * 1e4),
            "kappa_sec_bps": float(b_het[2] * 1e4),
            "kappa_sec_se_bps": float(se_het[2] * 1e4),
            "z_diff_ap_vs_reb": z_het,
            "z_diff_ap_vs_sec": z_ap_sec,
        },
        "funds": per_fund,
    }


def main() -> None:
    n_verified = verify_raw_manifest()
    rng = np.random.default_rng(SEED)

    spy_nq = load_nasdaq("SPY")
    spy_ds = sort_dates(list(spy_nq))
    r_spy = {spy_ds[i]: spy_nq[spy_ds[i]][0] / spy_nq[spy_ds[i - 1]][0] - 1.0 for i in range(1, len(spy_ds))}

    qqq_nq = load_nasdaq("QQQ")
    qqq_ds = sort_dates(list(qqq_nq))
    r_qqq = {qqq_ds[i]: qqq_nq[qqq_ds[i]][0] / qqq_nq[qqq_ds[i - 1]][0] - 1.0 for i in range(1, len(qqq_ds))}

    tlt_nq = load_nasdaq("TLT")
    tlt_ds = sort_dates(list(tlt_nq))
    r_tlt = {tlt_ds[i]: tlt_nq[tlt_ds[i]][0] / tlt_nq[tlt_ds[i - 1]][0] - 1.0 for i in range(1, len(tlt_ds))}

    res = {
        "verified_raw_files": n_verified,
        "parameters": {
            "seed": SEED,
            "boot_B": BOOT_B,
            "mean_block": MEAN_BLOCK,
            "theta_cut": THETA_CUT,
            "ceiling_lenient": CEILING_LENIENT,
            "ceiling_strict": CEILING_STRICT,
            "min_margin": MIN_MARGIN,
        },
        "panels": {
            "SP500_LETFs": analyze_panel("SP500_LETFs", [("SSO", 2), ("SDS", -2), ("UPRO", 3), ("SPXU", -3)], r_spy, rng),
            "NDX_LETFs": analyze_panel("NDX_LETFs", [("QLD", 2), ("QID", -2), ("TQQQ", 3), ("SQQQ", -3)], r_qqq, rng),
            "Treasury_LETFs": analyze_panel("Treasury_LETFs", [("UBT", 2), ("TBT", -2)], r_tlt, rng),
        },
    }
    (HERE / "route2_results.json").write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
