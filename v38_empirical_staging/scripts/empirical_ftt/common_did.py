#!/usr/bin/env python3
"""Shared data-download, microstructure outcome construction, and two-way clustered DiD engine.

Implements:
- Public daily OHLCV downloading via yfinance with local CSV caching
- Microstructure outcomes mapped to Theorem 2.7 (intraday netting vs. end-of-day turnover):
  1. log_turnover: log(Volume * Close)
  2. vol_oc_bps: |log(Close / Open)| * 10_000 (open-to-close intraday volatility, bps)
  3. vol_gk_bps: Garman-Klass (1980) intraday range volatility (bps)
  4. spread_cs_bps: Corwin-Schultz (2012) high-low bid-ask spread estimator (bps)
  5. intraday_share: (log(C/O))^2 / ((log(C/O))^2 + (log(O/prev_C))^2)
- Exact two-way fixed effects (firm + trading day) via alternating projections (Frisch-Waugh-Lovell)
- Cameron-Gelbach-Miller (2011) two-way clustered standard errors (firm and trading day)
"""
from __future__ import annotations

import math
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
import pandas as pd
from scipy import stats


ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = ROOT / "data"
CACHE_DIR = DATA_DIR / "cache"
RESULTS_DIR = ROOT / "results"
TABLES_DIR = ROOT / "tables"
FIGURES_DIR = ROOT / "figures"


def ensure_dirs() -> None:
    for d in (CACHE_DIR, RESULTS_DIR, TABLES_DIR, FIGURES_DIR):
        d.mkdir(parents=True, exist_ok=True)


def download_ticker_ohlcv(ticker: str, start: str, end: str, force: bool = False) -> pd.DataFrame:
    """Download daily OHLCV via yfinance and cache locally as CSV."""
    ensure_dirs()
    safe_name = ticker.replace("/", "_").replace("^", "_")
    cache_path = CACHE_DIR / f"{safe_name}_{start}_{end}.csv"
    if cache_path.exists() and not force:
        df = pd.read_csv(cache_path, parse_dates=["Date"])
        return df

    import yfinance as yf  # local runtime dependency

    raw = yf.download(ticker, start=start, end=end, auto_adjust=False, progress=False, threads=False)
    if raw is None or raw.empty:
        return pd.DataFrame()
    if isinstance(raw.columns, pd.MultiIndex):
        raw.columns = [c[0] for c in raw.columns]
    raw = raw.reset_index()
    date_col = "Date" if "Date" in raw.columns else raw.columns[0]
    raw = raw.rename(columns={date_col: "Date"})
    keep = [c for c in ["Date", "Open", "High", "Low", "Close", "Adj Close", "Volume"] if c in raw.columns]
    df = raw[keep].copy()
    df["Date"] = pd.to_datetime(df["Date"]).dt.tz_localize(None)
    df.to_csv(cache_path, index=False)
    return df


def compute_corwin_schultz_bps(high: pd.Series, low: pd.Series) -> pd.Series:
    """Corwin & Schultz (2012, JF) two-day high-low bid-ask spread estimator in basis points."""
    h = high.to_numpy(dtype=float)
    l = low.to_numpy(dtype=float)
    n = len(h)
    spread = np.full(n, np.nan)
    k_const = 3.0 - 2.0 * math.sqrt(2.0)
    for t in range(1, n):
        if not (h[t] > 0 and l[t] > 0 and h[t - 1] > 0 and l[t - 1] > 0):
            continue
        if h[t] < l[t] or h[t - 1] < l[t - 1]:
            continue
        beta = math.log(h[t] / l[t]) ** 2 + math.log(h[t - 1] / l[t - 1]) ** 2
        h2 = max(h[t], h[t - 1])
        l2 = min(l[t], l[t - 1])
        gamma = math.log(h2 / l2) ** 2
        alpha = (math.sqrt(2.0 * beta) - math.sqrt(beta)) / k_const - math.sqrt(gamma / k_const)
        if alpha <= 0.0:
            spread[t] = 0.0
        else:
            s = 2.0 * (math.exp(alpha) - 1.0) / (1.0 + math.exp(alpha))
            spread[t] = max(0.0, s) * 10_000.0
    return pd.Series(spread, index=high.index)


def build_panel(universe_df: pd.DataFrame, start: str, end: str, min_obs: int = 120) -> Tuple[pd.DataFrame, Dict]:
    """Download and assemble firm-day panel with microstructure outcomes and coverage diagnostics."""
    frames: List[pd.DataFrame] = []
    audit = {"requested_tickers": int(len(universe_df)), "loaded_tickers": 0, "dropped_tickers": []}

    for _, row in universe_df.iterrows():
        tkr = str(row["ticker"]).strip()
        df = download_ticker_ohlcv(tkr, start=start, end=end)
        if df.empty or len(df) < min_obs:
            audit["dropped_tickers"].append({"ticker": tkr, "group": row["group"], "n_obs": int(len(df))})
            continue

        df = df.sort_values("Date").drop_duplicates("Date").reset_index(drop=True)
        for col in ["Open", "High", "Low", "Close", "Volume"]:
            df[col] = pd.to_numeric(df[col], errors="coerce")

        valid = (df["Open"] > 0) & (df["High"] > 0) & (df["Low"] > 0) & (df["Close"] > 0) & (df["High"] >= df["Low"])
        df = df.loc[valid].copy()
        if len(df) < min_obs:
            audit["dropped_tickers"].append({"ticker": tkr, "group": row["group"], "n_obs": int(len(df))})
            continue

        prev_close = df["Close"].shift(1)
        ret_oc = np.log(df["Close"] / df["Open"])
        ret_co = np.log(df["Open"] / prev_close)
        hl = np.log(df["High"] / df["Low"])

        gk_var = 0.5 * (hl ** 2) - (2.0 * math.log(2.0) - 1.0) * (ret_oc ** 2)
        gk_var = np.maximum(gk_var, 0.0)

        df["ticker"] = tkr
        df["country"] = row["country"]
        df["group"] = row["group"]
        df["log_turnover"] = np.where(df["Volume"] > 0, np.log(df["Volume"] * df["Close"]), np.nan)
        df["vol_oc_bps"] = np.abs(ret_oc) * 10_000.0
        df["vol_gk_bps"] = np.sqrt(gk_var) * 10_000.0
        df["spread_cs_bps"] = compute_corwin_schultz_bps(df["High"], df["Low"])
        denom = (ret_oc ** 2) + (ret_co ** 2)
        df["intraday_share"] = np.where(denom > 1e-12, (ret_oc ** 2) / denom, np.nan)

        frames.append(df[["Date", "ticker", "country", "group", "log_turnover", "vol_oc_bps", "vol_gk_bps", "spread_cs_bps", "intraday_share"]])
        audit["loaded_tickers"] += 1

    if not frames:
        raise RuntimeError("No tickers downloaded successfully. Check internet access or ticker symbols.")
    panel = pd.concat(frames, ignore_index=True)
    return panel, audit


def twoway_demean(v: np.ndarray, firm_idx: np.ndarray, date_idx: np.ndarray, n_firms: int, n_dates: int, tol: float = 1e-10, max_iter: int = 200) -> np.ndarray:
    """Alternating projections to absorb firm and date fixed effects."""
    x = v.astype(float).copy()
    firm_counts = np.bincount(firm_idx, minlength=n_firms).astype(float)
    date_counts = np.bincount(date_idx, minlength=n_dates).astype(float)
    firm_counts[firm_counts == 0] = 1.0
    date_counts[date_counts == 0] = 1.0
    for _ in range(max_iter):
        prev = x.copy()
        f_means = np.bincount(firm_idx, weights=x, minlength=n_firms) / firm_counts
        x -= f_means[firm_idx]
        d_means = np.bincount(date_idx, weights=x, minlength=n_dates) / date_counts
        x -= d_means[date_idx]
        if np.max(np.abs(x - prev)) < tol:
            break
    return x


def run_twoway_fe_did(df: pd.DataFrame, y_col: str, treat_col: str = "treated_post") -> Dict[str, float]:
    """Estimate Y_{it} = alpha_i + gamma_t + beta * D_{it} + eps_{it} with CGM two-way clustered SEs."""
    sub = df[["ticker", "Date", y_col, treat_col]].dropna().copy()
    # Winsorize extreme 0.5% tails on microstructure ratios/spreads to prevent bad-tick distortion
    lo, hi = sub[y_col].quantile([0.005, 0.995])
    sub[y_col] = sub[y_col].clip(lo, hi)

    firms, firm_idx = np.unique(sub["ticker"].to_numpy(), return_inverse=True)
    dates, date_idx = np.unique(sub["Date"].to_numpy(), return_inverse=True)
    n_firms, n_dates = len(firms), len(dates)
    n = len(sub)

    y_tilde = twoway_demean(sub[y_col].to_numpy(dtype=float), firm_idx, date_idx, n_firms, n_dates)
    d_tilde = twoway_demean(sub[treat_col].to_numpy(dtype=float), firm_idx, date_idx, n_firms, n_dates)

    denom = float(np.dot(d_tilde, d_tilde))
    if denom <= 1e-12:
        return {"beta": float("nan"), "se": float("nan"), "t_stat": float("nan"), "p_val": float("nan"), "n_obs": n, "n_firms": n_firms, "n_dates": n_dates}

    beta = float(np.dot(d_tilde, y_tilde) / denom)
    resid = y_tilde - beta * d_tilde
    score = d_tilde * resid

    # Cameron-Gelbach-Miller (2011) two-way clustered variance: V_firm + V_date - V_het
    firm_scores = np.bincount(firm_idx, weights=score, minlength=n_firms)
    date_scores = np.bincount(date_idx, weights=score, minlength=n_dates)

    v_firm = (n_firms / max(n_firms - 1, 1)) * float(np.sum(firm_scores ** 2)) / (denom ** 2)
    v_date = (n_dates / max(n_dates - 1, 1)) * float(np.sum(date_scores ** 2)) / (denom ** 2)
    v_het = float(np.sum(score ** 2)) / (denom ** 2)
    var_cgm = max(v_firm + v_date - v_het, v_het)
    se = math.sqrt(var_cgm)
    t_stat = beta / se if se > 0 else float("nan")
    dof = max(min(n_firms, n_dates) - 1, 1)
    p_val = float(2.0 * stats.t.sf(abs(t_stat), df=dof))

    return {
        "beta": beta,
        "se": se,
        "t_stat": t_stat,
        "p_val": p_val,
        "n_obs": int(n),
        "n_firms": int(n_firms),
        "n_dates": int(n_dates),
    }


def fmt_coef(res: Dict[str, float], digits: int = 3) -> str:
    b, p = res["beta"], res["p_val"]
    if math.isnan(b):
        return "--"
    stars = "***" if p < 0.01 else ("**" if p < 0.05 else ("*" if p < 0.10 else ""))
    return f"${b:+.{digits}f}^{{{stars}}}$" if stars else f"${b:+.{digits}f}$"


def fmt_se(res: Dict[str, float], digits: int = 3) -> str:
    s = res["se"]
    return "--" if math.isnan(s) else f"$({s:.{digits}f})$"


def run_twoway_fe_multi(df: pd.DataFrame, y_col: str, x_cols: List[str]) -> Dict:
    """Joint two-way FE regression of y on several regressors with the full CGM two-way clustered
    covariance matrix (firm and trading day). Returns coefficients, covariance and fit sizes."""
    sub = df[["ticker", "Date", y_col] + x_cols].dropna().copy()
    lo, hi = sub[y_col].quantile([0.005, 0.995])
    sub[y_col] = sub[y_col].clip(lo, hi)
    firms, fi = np.unique(sub["ticker"].to_numpy(), return_inverse=True)
    dates, di = np.unique(sub["Date"].to_numpy(), return_inverse=True)
    nf, nd = len(firms), len(dates)
    cols = [twoway_demean(sub[c].to_numpy(dtype=float), fi, di, nf, nd) for c in [y_col] + x_cols]
    yt = cols[0]; X = np.column_stack(cols[1:])
    A = X.T @ X
    Ainv = np.linalg.pinv(A)
    b = Ainv @ X.T @ yt
    e = yt - X @ b
    sc = X * e[:, None]
    def meat(idx, G):
        S = np.column_stack([np.bincount(idx, weights=sc[:, j], minlength=G) for j in range(X.shape[1])])
        return (G / max(G - 1, 1)) * S.T @ S
    Mh = sc.T @ sc
    V = Ainv @ (meat(fi, nf) + meat(di, nd) - Mh) @ Ainv
    Vh = Ainv @ Mh @ Ainv
    w, Q = np.linalg.eigh((V + V.T) / 2)
    if w.min() < 0:  # CGM matrix not PSD: clip negative eigenvalues (Cameron, Gelbach and Miller, 2011, Sec. 2.3)
        V = Q @ np.diag(np.maximum(w, 0)) @ Q.T
    se = np.sqrt(np.maximum(np.diag(V), np.diag(Vh)))  # same fallback as run_twoway_fe_did: floor at the heteroskedastic variance
    dof = max(min(nf, nd) - 1, 1)
    t = np.divide(b, se, out=np.full_like(b, np.nan), where=se > 0)
    p = 2 * stats.t.sf(np.abs(t), df=dof)
    return {"beta": b, "se": se, "t": t, "p": p, "V": V, "n_obs": int(len(sub)), "n_firms": int(nf), "n_dates": int(nd), "dof": int(dof)}


def wald_joint_zero(res: Dict, idx: List[int]) -> Dict[str, float]:
    """Joint Wald test that the listed coefficients are all zero (F form with min-cluster dof)."""
    b = res["beta"][idx]; V = res["V"][np.ix_(idx, idx)]
    W = float(b @ np.linalg.pinv(V) @ b); q = len(idx)
    F = W / q
    p_chi2 = float(stats.chi2.sf(W, q)); p_F = float(stats.f.sf(F, q, res["dof"]))
    return {"chi2": W, "q": q, "p_chi2": p_chi2, "F": F, "p_F": p_F, "dof": res["dof"]}
