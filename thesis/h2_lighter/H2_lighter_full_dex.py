#!/usr/bin/env python3
"""
H2_lighter_full_dex.py
Pre-Registered Full-DEX Test of Theorems A & B on Lighter Core Mainnet.
- Verifies H2_spec.json SHA-256 and enforces single-open lock (H2_unlock.json).
- Includes 20-rep Monte Carlo simulation gate (Null FPR & Alt Power) before touching real data.
- Streams daily Parquet files one day at a time using PyArrow column projection (free Colab CPU safe).
"""
from __future__ import annotations
import datetime as dt
import gc
import hashlib
import json
import math
import pathlib
import urllib.request
from typing import Dict, List

import numpy as np
import pandas as pd
import pyarrow.parquet as pq
from scipy import optimize, special, stats

USER_AGENT = "PratikNiroula-MSU-Mankato-Research/1.0 (pratik.niroula@mnsu.edu)"

REQUIRED_COLS = [
    "market_id",
    "timestamp",
    "price",
    "size",
    "usdc_amount",
    "is_maker_ask",
    "taker_fee",
    "taker_position_size_before",
    "taker_allocated_margin_usdc_before",
    "taker_allocated_margin_usdc_after",
]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def holm_bonferroni(pvals: Dict[str, float]) -> Dict[str, float]:
    keys = list(pvals.keys())
    m = len(keys)
    order = sorted(range(m), key=lambda i: pvals[keys[i]])
    adj = [0.0] * m
    running_max = 0.0
    for rank, idx in enumerate(order):
        val = min(1.0, (m - rank) * pvals[keys[idx]])
        running_max = max(running_max, val)
        adj[idx] = running_max
    return {keys[i]: float(adj[i]) for i in range(m)}


def exact_roc_auc(y_true: np.ndarray, scores: np.ndarray) -> float:
    y = np.asarray(y_true, dtype=np.int64)
    n_pos = int((y == 1).sum())
    n_neg = int((y == 0).sum())
    if n_pos == 0 or n_neg == 0:
        return 0.5
    ranks = stats.rankdata(scores)
    pos_rank_sum = float(ranks[y == 1].sum())
    return float((pos_rank_sum - n_pos * (n_pos + 1) / 2.0) / (n_pos * n_neg))


def fit_predict_logit_auc(X_tr: np.ndarray, y_tr: np.ndarray, X_te: np.ndarray, y_te: np.ndarray, l2: float = 1.0) -> float:
    mu = X_tr.mean(axis=0)
    sd = X_tr.std(axis=0)
    sd = np.where(sd < 1e-8, 1.0, sd)
    Z_tr = np.hstack([np.ones((len(X_tr), 1)), (X_tr - mu) / sd])
    Z_te = np.hstack([np.ones((len(X_te), 1)), (X_te - mu) / sd])
    y = y_tr.astype(np.float64)
    n = float(len(y))

    def loss_and_grad(w: np.ndarray):
        z = Z_tr @ w
        p = special.expit(z)
        # stable log-loss + L2 on non-intercept weights
        loss = np.mean(np.logaddexp(0.0, z) - y * z) + 0.5 * (l2 / n) * np.dot(w[1:], w[1:])
        grad = (Z_tr.T @ (p - y)) / n
        grad[1:] += (l2 / n) * w[1:]
        return loss, grad

    res = optimize.minimize(loss_and_grad, np.zeros(Z_tr.shape[1]), jac=True, method="L-BFGS-B", options={"maxiter": 200})
    scores = special.expit(Z_te @ res.x)
    return exact_roc_auc(y_te, scores)


def evaluate_market_panel(panel: pd.DataFrame, alpha: float = 0.05) -> Dict:
    """Run the 3 pre-registered cross-market tests with Holm-Bonferroni correction."""
    if len(panel) < 3:
        return {"ok": False, "reason": f"Too few qualifying markets ({len(panel)})"}

    d1 = panel["log_med_usdc_posfee"] - panel["log_med_usdc_zerofee"]
    w1_stat, p1_two = stats.wilcoxon(d1, alternative="two-sided", zero_method="wilcox")
    n1_pos = int((d1 > 0).sum())
    sign_p1 = float(stats.binomtest(n1_pos, len(d1), 0.5, alternative="two-sided").pvalue)

    d2 = panel["mean_margin_delta_net"] - panel["mean_margin_delta_expand"]
    w2_stat, p2_two = stats.wilcoxon(d2, alternative="two-sided", zero_method="wilcox")
    n2_neg = int((d2 < 0).sum())
    sign_p2 = float(stats.binomtest(n2_neg, len(d2), 0.5, alternative="two-sided").pvalue)

    d3 = panel["auc_account"] - panel["auc_public"]
    w3_stat, p3_two = stats.wilcoxon(d3, alternative="two-sided", zero_method="wilcox")
    n3_pos = int((d3 > 0).sum())
    sign_p3 = float(stats.binomtest(n3_pos, len(d3), 0.5, alternative="two-sided").pvalue)

    raw_p = {
        "H2_P1_TheoremA_FeeLockability": float(p1_two),
        "H2_P2_TheoremB_NettingAtom": float(p2_two),
        "H2_P3_PublicTapeNonCertification": float(p3_two),
    }
    holm_p = holm_bonferroni(raw_p)

    p1_pass = bool((d1.median() > 0) and (holm_p["H2_P1_TheoremA_FeeLockability"] < alpha))
    p2_pass = bool((d2.median() < 0) and (holm_p["H2_P2_TheoremB_NettingAtom"] < alpha))
    p3_pass = bool((d3.median() > 0) and (holm_p["H2_P3_PublicTapeNonCertification"] < alpha))

    return {
        "ok": True,
        "n_qualifying_markets": int(len(panel)),
        "H2_P1_TheoremA_FeeLockability": {
            "median_log_ratio": float(d1.median()),
            "mean_log_ratio": float(d1.mean()),
            "median_ratio_multiplier": float(math.exp(d1.median())),
            "markets_positive": n1_pos,
            "markets_total": int(len(d1)),
            "wilcoxon_stat": float(w1_stat),
            "p_raw_two_sided": float(p1_two),
            "p_sign_two_sided": sign_p1,
            "p_holm": holm_p["H2_P1_TheoremA_FeeLockability"],
            "pass": p1_pass,
        },
        "H2_P2_TheoremB_NettingAtom": {
            "median_margin_diff_usdc": float(d2.median()),
            "mean_margin_diff_usdc": float(d2.mean()),
            "markets_negative": n2_neg,
            "markets_total": int(len(d2)),
            "wilcoxon_stat": float(w2_stat),
            "p_raw_two_sided": float(p2_two),
            "p_sign_two_sided": sign_p2,
            "p_holm": holm_p["H2_P2_TheoremB_NettingAtom"],
            "pass": p2_pass,
        },
        "H2_P3_PublicTapeNonCertification": {
            "median_auc_public": float(panel["auc_public"].median()),
            "median_auc_account": float(panel["auc_account"].median()),
            "median_auc_gap": float(d3.median()),
            "markets_account_beats_public": n3_pos,
            "markets_total": int(len(d3)),
            "wilcoxon_stat": float(w3_stat),
            "p_raw_two_sided": float(p3_two),
            "p_sign_two_sided": sign_p3,
            "p_holm": holm_p["H2_P3_PublicTapeNonCertification"],
            "pass": p3_pass,
        },
        "all_three_pass": bool(p1_pass and p2_pass and p3_pass),
    }


def run_h2_simulation_gate(n_reps: int = 20, n_markets: int = 24, alpha: float = 0.05, seed: int = 20261224) -> Dict:
    """Verify Type-I error (Null FPR), Power (Alt), AND end-to-end logit AUC pipeline."""
    rng = np.random.default_rng(seed)

    # Sanity check pure-scipy logit + ROC-AUC on synthetic trade matrix
    X_syn = rng.normal(size=(600, 7))
    y_syn = (X_syn[:, 6] + 0.5 * rng.normal(size=600) < 0).astype(int)
    auc_pub_check = fit_predict_logit_auc(X_syn[:300, :4], y_syn[:300], X_syn[300:, :4], y_syn[300:])
    auc_acc_check = fit_predict_logit_auc(X_syn[:300, :7], y_syn[:300], X_syn[300:, :7], y_syn[300:])

    null_hits = {"P1": 0, "P2": 0, "P3": 0}
    alt_hits = {"P1": 0, "P2": 0, "P3": 0}

    for mode in ("null", "alt"):
        for _ in range(n_reps):
            rows = []
            for m in range(n_markets):
                if mode == "null":
                    log_med_zero = rng.normal(5.0, 0.4)
                    log_med_pos = log_med_zero + rng.normal(0.0, 0.15)
                    dm_exp = rng.normal(0.0, 20.0)
                    dm_net = dm_exp + rng.normal(0.0, 5.0)
                    auc_pub = np.clip(rng.normal(0.55, 0.03), 0.50, 0.99)
                    auc_acc = np.clip(auc_pub + rng.normal(0.0, 0.02), 0.50, 0.99)
                else:
                    log_med_zero = rng.normal(5.0, 0.4)
                    log_med_pos = log_med_zero + rng.normal(0.35, 0.12)
                    dm_exp = rng.normal(35.0, 10.0)
                    dm_net = rng.normal(-30.0, 10.0)
                    auc_pub = np.clip(rng.normal(0.54, 0.02), 0.50, 0.99)
                    auc_acc = np.clip(rng.normal(0.94, 0.02), 0.50, 0.99)
                rows.append({
                    "market_id": m,
                    "log_med_usdc_zerofee": log_med_zero,
                    "log_med_usdc_posfee": log_med_pos,
                    "mean_margin_delta_net": dm_net,
                    "mean_margin_delta_expand": dm_exp,
                    "auc_public": auc_pub,
                    "auc_account": auc_acc,
                })
            res = evaluate_market_panel(pd.DataFrame(rows), alpha=alpha)
            target = null_hits if mode == "null" else alt_hits
            target["P1"] += int(res["H2_P1_TheoremA_FeeLockability"]["pass"])
            target["P2"] += int(res["H2_P2_TheoremB_NettingAtom"]["pass"])
            target["P3"] += int(res["H2_P3_PublicTapeNonCertification"]["pass"])

    report = {
        "n_reps": n_reps,
        "n_markets": n_markets,
        "alpha": alpha,
        "logit_auc_sanity": {"auc_pub_noise": round(auc_pub_check, 4), "auc_acc_signal": round(auc_acc_check, 4)},
        "null_fpr": {k: round(v / n_reps, 4) for k, v in null_hits.items()},
        "alt_power": {k: round(v / n_reps, 4) for k, v in alt_hits.items()},
    }
    report["gate_pass"] = bool(
        all(v <= 0.15 for v in report["null_fpr"].values())
        and all(v >= 0.90 for v in report["alt_power"].values())
        and (auc_acc_check > 0.85)
        and (auc_pub_check < 0.65)
    )
    return report


def _to_float(series: pd.Series) -> np.ndarray:
    return pd.to_numeric(series, errors="coerce").to_numpy(dtype=np.float64)


def download_day_parquet(date_str: str, url_template: str, cache_dir: pathlib.Path) -> pathlib.Path:
    cache_dir.mkdir(parents=True, exist_ok=True)
    out_path = cache_dir / f"trades_{date_str}.parquet"
    if out_path.exists() and out_path.stat().st_size > 10000:
        return out_path
    url = url_template.format(date=date_str)
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=180) as resp, open(out_path, "wb") as f:
        while True:
            chunk = resp.read(1 << 20)
            if not chunk:
                break
            f.write(chunk)
    return out_path


def run_preregistered_h2(
    base_dir: pathlib.Path,
    allow_unlock: bool = False,
    max_rows_per_market_clf: int = 8000,
) -> Dict:
    spec_path = base_dir / "H2_spec.json"
    unlock_path = base_dir / "H2_unlock.json"
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    unlock = json.loads(unlock_path.read_text(encoding="utf-8"))

    actual_sha = sha256_file(spec_path)
    if actual_sha != unlock["spec_sha256"]:
        raise RuntimeError(f"Spec SHA-256 mismatch! Expected {unlock['spec_sha256']}, got {actual_sha}")

    if unlock["opens"] >= unlock["max_opens"]:
        raise RuntimeError(
            f"H2_unlock.json is already LOCKED (opens={unlock['opens']}). "
            "Pre-registration policy forbids re-opening."
        )

    if not allow_unlock:
        raise RuntimeError("Set allow_unlock=True explicitly to consume the single pre-registered open.")

    sim_report = run_h2_simulation_gate()
    if not sim_report["gate_pass"]:
        raise RuntimeError(f"Simulation gate failed: {sim_report}")

    d_start = dt.date.fromisoformat(spec["date_window"]["start_date"])
    d_end = dt.date.fromisoformat(spec["date_window"]["end_date"])
    dates = []
    cur = d_start
    while cur <= d_end:
        dates.append(cur.isoformat())
        cur += dt.timedelta(days=1)

    train_set = set(spec["date_window"]["train_days"])
    cache_dir = base_dir / "data_raw_h2"
    manifest = []

    rng = np.random.default_rng(20261115)
    mkt_stats: Dict[int, Dict] = {}
    clf_train: Dict[int, List[np.ndarray]] = {}
    clf_test: Dict[int, List[np.ndarray]] = {}

    total_rows_processed = 0

    for d_str in dates:
        print(f"Streaming {d_str}...", flush=True)
        p_path = download_day_parquet(d_str, spec["url_template"], cache_dir)
        f_sha = sha256_file(p_path)
        manifest.append({"date": d_str, "bytes": p_path.stat().st_size, "sha256": f_sha})

        pf = pq.ParquetFile(p_path)
        avail = set(pf.schema_arrow.names)
        cols = [c for c in REQUIRED_COLS if c in avail]
        df = pd.read_parquet(p_path, columns=cols)
        total_rows_processed += len(df)

        mkt = df["market_id"].to_numpy(dtype=np.int64)
        price = _to_float(df["price"])
        size = _to_float(df["size"])
        usdc = _to_float(df["usdc_amount"]) if "usdc_amount" in df.columns else (price * size)
        is_ma = df["is_maker_ask"].astype(bool).to_numpy()
        tfee = _to_float(df["taker_fee"]) if "taker_fee" in df.columns else np.zeros(len(df))
        tfee = np.nan_to_num(tfee, nan=0.0)
        pos_before = _to_float(df["taker_position_size_before"])
        m_before = _to_float(df["taker_allocated_margin_usdc_before"]) if "taker_allocated_margin_usdc_before" in df.columns else np.full(len(df), np.nan)
        m_after = _to_float(df["taker_allocated_margin_usdc_after"]) if "taker_allocated_margin_usdc_after" in df.columns else np.full(len(df), np.nan)

        signed_qty = np.where(is_ma, size, -size)
        is_netting = (signed_qty * pos_before) < 0.0
        is_zero_fee = (tfee <= 0.0)
        margin_delta = m_after - m_before

        order = np.argsort(mkt, kind="mergesort")
        mkt_s = mkt[order]
        splits = np.flatnonzero(np.diff(mkt_s)) + 1
        starts = np.concatenate(([0], splits))
        ends = np.concatenate((splits, [len(mkt_s)]))
        is_train_day = d_str in train_set

        for s_idx, e_idx in zip(starts, ends):
            idx = order[s_idx:e_idx]
            m_id = int(mkt_s[s_idx])
            n_m = len(idx)
            if m_id not in mkt_stats:
                mkt_stats[m_id] = {
                    "n_total": 0, "n_zero": 0, "n_pos": 0, "n_net": 0, "n_exp": 0,
                    "sum_dm_net": 0.0, "cnt_dm_net": 0, "sum_dm_exp": 0.0, "cnt_dm_exp": 0,
                    "micro50_zero": 0, "micro50_pos": 0,
                    "usdc_zero_sample": [], "usdc_pos_sample": [],
                }
            st = mkt_stats[m_id]
            u_m = usdc[idx]
            zf_m = is_zero_fee[idx]
            net_m = is_netting[idx]
            dm_m = margin_delta[idx]
            p_m = price[idx]
            sz_m = size[idx]
            ma_m = is_ma[idx]
            pb_m = pos_before[idx]

            valid_u = np.isfinite(u_m) & (u_m > 0)
            st["n_total"] += int(n_m)

            z_mask = zf_m & valid_u
            p_mask = (~zf_m) & valid_u
            st["n_zero"] += int(z_mask.sum())
            st["n_pos"] += int(p_mask.sum())
            st["micro50_zero"] += int((u_m[z_mask] < 50.0).sum())
            st["micro50_pos"] += int((u_m[p_mask] < 50.0).sum())

            if z_mask.any():
                vals = u_m[z_mask]
                if len(vals) > 4000:
                    vals = rng.choice(vals, size=4000, replace=False)
                st["usdc_zero_sample"].append(vals.astype(np.float32))
            if p_mask.any():
                vals = u_m[p_mask]
                if len(vals) > 4000:
                    vals = rng.choice(vals, size=4000, replace=False)
                st["usdc_pos_sample"].append(vals.astype(np.float32))

            st["n_net"] += int(net_m.sum())
            st["n_exp"] += int((~net_m).sum())

            valid_dm_net = net_m & np.isfinite(dm_m)
            valid_dm_exp = (~net_m) & np.isfinite(dm_m)
            st["sum_dm_net"] += float(dm_m[valid_dm_net].sum())
            st["cnt_dm_net"] += int(valid_dm_net.sum())
            st["sum_dm_exp"] += float(dm_m[valid_dm_exp].sum())
            st["cnt_dm_exp"] += int(valid_dm_exp.sum())

            valid_clf = np.isfinite(p_m) & (p_m > 0) & np.isfinite(sz_m) & (sz_m > 0) & np.isfinite(u_m) & (u_m > 0) & np.isfinite(pb_m) & np.isfinite(dm_m)
            if valid_clf.sum() >= 20:
                v_idx = np.flatnonzero(valid_clf)
                log_p = np.log(p_m[v_idx])
                ret1 = np.zeros_like(log_p)
                ret1[1:] = np.diff(log_p)
                take_n = min(1200, len(v_idx))
                sel = rng.choice(len(v_idx), size=take_n, replace=False) if len(v_idx) > take_n else np.arange(len(v_idx))
                sub = v_idx[sel]
                feats = np.column_stack([
                    ret1[sel],
                    np.log1p(sz_m[sub]),
                    np.log1p(u_m[sub]),
                    ma_m[sub].astype(np.float64),
                    np.log1p(np.abs(pb_m[sub])),
                    np.sign(pb_m[sub]),
                    np.clip(dm_m[sub], -1e5, 1e5),
                    net_m[sub].astype(np.float64),
                ]).astype(np.float32)
                bucket = clf_train if is_train_day else clf_test
                bucket.setdefault(m_id, []).append(feats)

        del df
        gc.collect()

    rules = spec["universe_inclusion_rules"]
    panel_rows = []
    for m_id, st in sorted(mkt_stats.items()):
        if (
            st["n_total"] < rules["min_total_trades"]
            or st["n_zero"] < rules["min_zero_fee_taker_trades"]
            or st["n_pos"] < rules["min_pos_fee_taker_trades"]
            or st["n_net"] < rules["min_netting_trades"]
            or st["n_exp"] < rules["min_expanding_trades"]
            or st["cnt_dm_net"] < 100
            or st["cnt_dm_exp"] < 100
        ):
            continue
        if m_id not in clf_train or m_id not in clf_test:
            continue

        tr = np.vstack(clf_train[m_id])
        te = np.vstack(clf_test[m_id])
        if len(tr) > max_rows_per_market_clf:
            tr = tr[rng.choice(len(tr), size=max_rows_per_market_clf, replace=False)]
        if len(te) > max_rows_per_market_clf:
            te = te[rng.choice(len(te), size=max_rows_per_market_clf, replace=False)]

        y_tr, y_te = tr[:, -1].astype(int), te[:, -1].astype(int)
        if len(np.unique(y_tr)) < 2 or len(np.unique(y_te)) < 2:
            continue

        auc_pub = fit_predict_logit_auc(tr[:, 0:4], y_tr, te[:, 0:4], y_te)
        auc_acc = fit_predict_logit_auc(tr[:, 0:7], y_tr, te[:, 0:7], y_te)

        med_zero = float(np.median(np.concatenate(st["usdc_zero_sample"])))
        med_pos = float(np.median(np.concatenate(st["usdc_pos_sample"])))

        panel_rows.append({
            "market_id": m_id,
            "n_total": st["n_total"],
            "n_zero_fee": st["n_zero"],
            "n_pos_fee": st["n_pos"],
            "n_netting": st["n_net"],
            "n_expanding": st["n_exp"],
            "median_usdc_zerofee": med_zero,
            "median_usdc_posfee": med_pos,
            "log_med_usdc_zerofee": math.log(max(med_zero, 1e-9)),
            "log_med_usdc_posfee": math.log(max(med_pos, 1e-9)),
            "micro50_share_zerofee": st["micro50_zero"] / max(st["n_zero"], 1),
            "micro50_share_posfee": st["micro50_pos"] / max(st["n_pos"], 1),
            "mean_margin_delta_net": st["sum_dm_net"] / max(st["cnt_dm_net"], 1),
            "mean_margin_delta_expand": st["sum_dm_exp"] / max(st["cnt_dm_exp"], 1),
            "auc_public": auc_pub,
            "auc_account": auc_acc,
            "auc_gap": auc_acc - auc_pub,
        })

    panel_df = pd.DataFrame(panel_rows)
    panel_df.to_csv(base_dir / "H2_market_panel.csv", index=False)

    eval_res = evaluate_market_panel(panel_df, alpha=spec["multiple_testing"]["alpha"])

    results = {
        "experiment_id": spec["experiment_id"],
        "spec_sha256": actual_sha,
        "executed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "date_window": spec["date_window"],
        "total_rows_processed": int(total_rows_processed),
        "total_markets_observed": int(len(mkt_stats)),
        "simulation_gate": sim_report,
        "manifest": manifest,
        "results": eval_res,
    }

    (base_dir / "H2_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")

    unlock["opens"] = int(unlock["opens"]) + 1
    unlock["locked_at_utc"] = results["executed_at_utc"]
    unlock_path.write_text(json.dumps(unlock, indent=2), encoding="utf-8")

    if eval_res.get("ok"):
        p1 = eval_res["H2_P1_TheoremA_FeeLockability"]
        p2 = eval_res["H2_P2_TheoremB_NettingAtom"]
        p3 = eval_res["H2_P3_PublicTapeNonCertification"]
        tex = (
            "% Auto-generated by H2_lighter_full_dex.py (single-open pre-registered run)\n"
            f"\\newcommand{{\\HTwoTotalTrades}}{{{total_rows_processed:,}}}\n"
            f"\\newcommand{{\\HTwoMarketsQual}}{{{eval_res['n_qualifying_markets']}}}\n"
            f"\\newcommand{{\\HTwoPOneRatio}}{{{p1['median_ratio_multiplier']:.2f}}}\n"
            f"\\newcommand{{\\HTwoPOnePos}}{{{p1['markets_positive']}}}\n"
            f"\\newcommand{{\\HTwoPOnePHolm}}{{{p1['p_holm']:.2e}}}\n"
            f"\\newcommand{{\\HTwoPTwoDiff}}{{{p2['median_margin_diff_usdc']:.2f}}}\n"
            f"\\newcommand{{\\HTwoPTwoNeg}}{{{p2['markets_negative']}}}\n"
            f"\\newcommand{{\\HTwoPTwoPHolm}}{{{p2['p_holm']:.2e}}}\n"
            f"\\newcommand{{\\HTwoPThreeAucPub}}{{{p3['median_auc_public']:.3f}}}\n"
            f"\\newcommand{{\\HTwoPThreeAucAcc}}{{{p3['median_auc_account']:.3f}}}\n"
            f"\\newcommand{{\\HTwoPThreePHolm}}{{{p3['p_holm']:.2e}}}\n"
        )
        (base_dir / "H2_numbers.tex").write_text(tex, encoding="utf-8")

    return results


if __name__ == "__main__":
    rep = run_h2_simulation_gate()
    print(json.dumps(rep, indent=2))
    assert rep["gate_pass"], "H2 simulation gate failed!"
    print("H2 SIMULATION GATE PASSED.")
