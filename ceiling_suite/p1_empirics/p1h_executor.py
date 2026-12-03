"""P1H: the supervisory separation on wallet-tagged intraday data (specification: P1H_spec.md; registered in
P1H_spec.json before the registered Test H1 was opened).

Data: exactly the record of Test H1 (thesis/evidence/h1_hyperliquid.py): its universe, its loaders, its valid-day rule
and its evaluable-coin rule, all called unchanged. P1H reads no trade before H1 has been run and its result committed,
and it runs once.

Per evaluable coin, on five-minute bars of its valid days (x_k: H1's displacement at the end of bar k, in basis points;
flows in millions of dollars):
  tagged accounts  the ten accounts with the largest taker notional on valid days;
  account rule     u_{j,k+1} = c_j + sum_{l=0..11} rho_{j,l} u_{j,k-l} + w_j x_k + e   (u_j: account j's signed taker notional)
  price equation   x_{k+1}   = c + sum_{l=1..12} a_l x_{k+1-l} + kappa F_k + e   (F: signed taker notional of all accounts)
  contribution     H_j = kappa w_j / (1 - sum_l rho_{j,l}), where |sum_l rho_{j,l}| < 0.99;  f = sum_j H_j  (tagged feedback share)
Twelve lags of the account's own flow keep order splitting from being read as feedback (with one lag, a simulated market
with split orders and no feedback passed A3b). The paper's Taiwan measurement (p1m_core.py) uses one lag; that form is
fitted too and feeds the measurements A2 and A3a, with accounts in place of classes. The information
rates and the search over compositions that prices cannot tell apart use p1m_core's functions (A_of, kl_rate,
q1_price, stationary) unchanged, and its tagged-record rate and range search written for any number of accounts.

Primaries (two; constants below; all fixed at registration):
  A1   the median over evaluable coins of |f| is at least 0.05;
  A3b  the halt of the three largest tagged accounts is pinned down by the tags: its tagged 95% interval excludes zero in
       at least half of the evaluable coins, and it does so in more coins than a placebo in which each account's rule is
       fitted to the next valid day's displacement, which it cannot have responded to (exact one-sided McNemar p below
       0.05 / 2).
Measurements, reported and not scored (in simulations they hold whether or not there is feedback):
  A2   coins in which the tagged information rate is at least 100 times the price information rate;
  A3a  coins in which the price-consistent range of the halt effect contains zero and reaches half of |f|.
Usage: python p1h_executor.py --selftest   (synthetic data only);   p1h_executor.run(out_dir, counter=...)   (once).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import sys
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "thesis/evidence"))
sys.path.insert(0, str(HERE))
import h1_hyperliquid as H  # noqa: E402
import p1m_core as PM  # noqa: E402

SPEC = HERE / "P1H_spec.json"
COUNTER = HERE / "P1H_unlock.json"
RESULT = HERE / "P1H_results.json"
NUMBERS = HERE / "P1H_numbers.tex"
PIPELINE = (("p1h_executor.py", HERE / "p1h_executor.py"), ("p1m_core.py", HERE / "p1m_core.py"),
            ("P1H_spec.md", HERE / "P1H_spec.md"), ("P1H_Colab.ipynb", HERE / "P1H_Colab.ipynb"))

L_LAGS, TOP_K, HALT_K, DELAY = 12, 10, 3, 1
A1_MIN, A2_FACTOR, A3B_SHARE, ALPHA, N_PRIMARY = 0.05, 100.0, 0.5, 0.05, 2
B_BOOT, SEED, R_MAX, J0 = H.B_BOOT, H.SEED, PM.R_MAX, PM.J0
BURN, N_RANDOM, MAXITER, MIN_DRAWS, LONG_LAGS = 48, 8, 300, 0.9, 12


# ------------------------------------------------------------------------------------------------------- data
def day_taker(tr, date):
    """Signed taker notional ($ million) per account and bar, per bar in total, and taker notional per account.
    The aggressor is the buyer when side is 'B' and the seller otherwise (the collector's `side` field)."""
    t0 = pd.Timestamp(date, tz="UTC").value // 10 ** 6
    b = ((tr["time"].to_numpy() - t0) // 300000).astype(int)
    ok = (b >= 0) & (b < 288)
    buy = tr["side"].to_numpy() == "B"
    n = tr["px"].to_numpy(float) * tr["sz"].to_numpy(float) / 1e6
    df = pd.DataFrame({"acct": np.where(buy, tr["buyer"].to_numpy(), tr["seller"].to_numpy()), "bar": b,
                       "u": np.where(buy, n, -n), "n": n})[ok]
    F = df.groupby("bar")["u"].sum().reindex(range(288)).fillna(0.0).to_numpy()
    return df.groupby(["acct", "bar"])["u"].sum(), F, df.groupby("acct")["n"].sum()


def coin_frames(out_dir, coin, dates):
    """H1's valid days and displacement (H.coin_data, unchanged), then taker flows on those days."""
    _, valid, _, _, xs, _ = H.coin_data(out_dir, coin, dates)
    if len(valid) < H.MIN_DAYS:
        return {"n_days": len(valid), "excluded": f"fewer than {H.MIN_DAYS} valid days"}
    by_day, Fs, ntl = {}, {}, defaultdict(float)
    for date in valid:
        u, F, n = day_taker(H.load_trades(out_dir, coin, date), date)
        by_day[date], Fs[date] = u, F
        for k, v in n.items():
            ntl[k] += v
    top = sorted(ntl, key=lambda k: (-ntl[k], str(k)))[:TOP_K]
    U = {}
    for date in valid:
        M, s = np.zeros((len(top), 288)), by_day[date]
        have = set(s.index.get_level_values(0))
        for i, a in enumerate(top):
            if a in have:
                v = s.loc[a]
                M[i, v.index.to_numpy()] = v.to_numpy()
        U[date] = M
    return {"valid": list(valid), "x": {d: xs[d] for d in valid}, "F": Fs, "U": U, "accounts": top,
            "notional": [float(ntl[a]) for a in top]}


# ------------------------------------------------------------------------------------------------------- estimation
def _rows(fr):
    """Regression rows: bars k = L-1 .. 286 of each valid day with x_{k-L+1..k+1} finite. Returns per-day arrays."""
    out = []
    for d in fr["valid"]:
        x, F, U = fr["x"][d], fr["F"][d], fr["U"][d]
        k = np.arange(L_LAGS - 1, 287)
        lags = np.column_stack([x[k - l] for l in range(L_LAGS)])
        ok = np.isfinite(lags).all(1) & np.isfinite(x[k + 1])
        k = k[ok]
        out.append({"date": d, "k": k, "y": x[k + 1], "lags": lags[ok], "F": F[k], "u0": U[:, k], "u1": U[:, k + 1]})
    return out


def _solve(A, b):
    try:
        return np.linalg.solve(A, b)
    except np.linalg.LinAlgError:
        return np.full(len(b), np.nan)


def estimate(fr, j):
    """Point estimates and H1's day-block bootstrap (same resampled days for every equation of the coin).
    Primary account rule: twelve lags of the account's own flow, so that order splitting is not read as feedback.
    The one-lag rule (the Taiwan form) is fitted as well; the measurements A2 and A3a use it."""
    rows = _rows(fr)
    n_acc, n_days = len(fr["accounts"]), len(rows)
    Ap, bp, Aa, ba, Ac, bc, A1, b1 = [], [], [], [], [], [], [], []
    for d, r in enumerate(rows):
        one = np.ones(len(r["k"]))
        X = np.column_stack([one, r["lags"], r["F"]])
        Ap.append(X.T @ X); bp.append(X.T @ r["y"])
        U = fr["U"][r["date"]]
        xp = fr["x"][rows[(d + 1) % n_days]["date"]][r["k"]]      # placebo: the next valid day's displacement, same bars
        okp = np.isfinite(xp)
        A_, b_, C_, c_, D_, d_ = [], [], [], [], [], []
        for i in range(n_acc):
            own = np.column_stack([U[i, r["k"] - l] for l in range(LONG_LAGS)])
            Z = np.column_stack([one, own, r["lags"][:, 0]])
            A_.append(Z.T @ Z); b_.append(Z.T @ r["u1"][i])
            Zp = np.column_stack([one[okp], own[okp], xp[okp]])
            C_.append(Zp.T @ Zp); c_.append(Zp.T @ r["u1"][i][okp])
            Z1 = np.column_stack([one, r["u0"][i], r["lags"][:, 0]])
            D_.append(Z1.T @ Z1); d_.append(Z1.T @ r["u1"][i])
        Aa.append(A_); ba.append(b_); Ac.append(C_); bc.append(c_); A1.append(D_); b1.append(d_)
    Ap, bp = np.stack(Ap), np.stack(bp)
    Aa, ba, Ac, bc, A1, b1 = (np.array(v) for v in (Aa, ba, Ac, bc, A1, b1))
    rng = np.random.default_rng([SEED, j])
    W = np.vstack([np.ones(n_days)] + [np.bincount(rng.integers(0, n_days, n_days), minlength=n_days)
                                       for _ in range(B_BOOT)]).astype(float)
    fit = lambda w, A, b: np.array([_solve(np.tensordot(w, A[:, i], 1), np.tensordot(w, b[:, i], 1)) for i in range(n_acc)])

    def contributions(kap, co):
        """H_j = kappa w_j / (1 - sum of own-flow coefficients), where that sum is below R_MAX in absolute value."""
        rho, w = co[:, 1:-1].sum(1), co[:, -1]
        return np.where(np.abs(rho) < R_MAX, kap * w / (1 - rho), np.nan)
    draws = []
    for w in W:
        bprice = _solve(np.tensordot(w, Ap, 1), np.tensordot(w, bp, 1))
        draws.append((bprice, fit(w, Aa, ba), fit(w, Ac, bc)))
    bprice, acc, plc = draws[0]
    Hj = contributions(bprice[-1], acc)
    adm = np.isfinite(Hj)

    def summary(bp_, co):
        h = contributions(bp_[-1], co)
        return (np.sum(h[adm]) if np.isfinite(h[adm]).all() else np.nan,
                h[:HALT_K].sum() if np.isfinite(h[:HALT_K]).all() else np.nan)
    fb, tb = np.array([summary(d[0], d[1]) for d in draws[1:]]).T
    pb = np.array([summary(d[0], d[2])[1] for d in draws[1:]])
    wb = np.array([d[1][:, -1] for d in draws[1:]])

    def ci(v):
        v = v[np.isfinite(v)]
        return [float(np.percentile(v, 2.5)), float(np.percentile(v, 97.5))] if len(v) >= MIN_DRAWS * B_BOOT else [np.nan, np.nan]
    # the one-lag rule (Taiwan form), for the measurements and as a secondary figure
    one_lag = fit(W[0], A1, b1)
    th1 = {"a": bprice[1:1 + L_LAGS], "kappa": float(bprice[-1]), "r": one_lag[:, 1], "w": one_lag[:, 2]}
    adm1 = np.abs(th1["r"]) < R_MAX
    H1 = np.where(adm1, th1["kappa"] * th1["w"] / (1 - th1["r"]), np.nan)
    res = np.concatenate([r["u1"] - (one_lag[:, [0]] + one_lag[:, [1]] * r["u0"] + one_lag[:, [2]] * r["lags"][:, 0][None, :])
                          for r in rows], 1)
    f_plc = summary(bprice, plc)[0]
    return {"rows": rows, "kappa": float(bprice[-1]), "sum_own": acc[:, 1:-1].sum(1), "w": acc[:, -1], "admissible_primary": adm,
            "H": Hj, "f": float(np.nansum(Hj)), "f_ci": ci(fb), "H_top": float(Hj[:HALT_K].sum()) if adm[:HALT_K].all() else np.nan,
            "H_top_ci": ci(tb), "H_top_placebo_ci": ci(pb), "f_placebo": float(f_plc) if np.isfinite(f_plc) else np.nan,
            "w_ci": [ci(wb[:, i]) for i in range(n_acc)],
            "theta_all": th1, "admissible": adm1, "top_ok": bool(adm1[:HALT_K].all()), "f_one_lag": float(np.nansum(H1)),
            "resid": res, "n_rows": int(sum(len(r["k"]) for r in rows)), "sum_a": float(th1["a"].sum())}


def theta_of(est):
    t, adm = est["theta_all"], est["admissible"]
    return {"a": np.asarray(t["a"]), "kappa": t["kappa"], "r": t["r"][adm], "w": t["w"][adm], "delay": DELAY}


# ------------------------------------------------------------------------------------------------------- information rates
def tag_rate(th, est):
    """p1m_core.q1_tags for any number of accounts: divergence rate per bar of the tagged record between the estimated
    rules and the closest rules with one common memory R (weights free): (1/2) E[d' Omega^{-1} d],
    d_j = w_j s - W_j q_j(R), q_j = (1 - r_j L) / (1 - R L) s, with s_k = x_k the regressor of the account rule. The
    filter runs across consecutive valid days and restarts after a gap; a row counts after BURN bars of the filter."""
    adm = est["admissible"]
    Oi = np.linalg.pinv(np.cov(est["resid"][adm]).reshape(adm.sum(), adm.sum()))
    w, r = th["w"], th["r"]
    segs, prev = [], None
    for row in est["rows"]:
        d = pd.Timestamp(row["date"])
        if prev is None or (d - prev).days != 1:
            segs.append([])
        segs[-1].append(row); prev = d

    def at(R):
        s_all, q_all = [], [[] for _ in r]
        for seg in segs:
            G, age = 0.0, 0
            for row in seg:
                s = row["lags"][:, 0]; kk = row["k"]
                Gs = np.empty(len(s)); Gl = np.empty(len(s)); use = np.zeros(len(s), bool)
                last = None
                for i, (k, v) in enumerate(zip(kk, s)):
                    if last is not None and k != last + 1:
                        G, age = 0.0, 0
                    Gl[i] = G; G = R * G + v; Gs[i] = G; age += 1; use[i] = age > BURN; last = k
                s_all.append(s[use])
                for c, rc in enumerate(r):
                    q_all[c].append((Gs - rc * Gl)[use])
        s = np.concatenate(s_all); q = [np.concatenate(v) for v in q_all]
        if len(s) == 0:
            return np.nan, None
        S0 = float(np.mean(s * s)); n = len(r)
        Q = np.array([[np.mean(q[c] * q[e]) for e in range(n)] for c in range(n)])
        Cq = np.array([np.mean(q[c] * s) for c in range(n)])
        Mq = Oi * Q; bq = (Oi * Cq[:, None]) @ w
        Wk = np.linalg.lstsq(Mq, bq, rcond=None)[0]
        return 0.5 * float(w @ (Oi * S0) @ w - 2 * Wk @ bq + Wk @ Mq @ Wk), Wk

    grid = np.linspace(-R_MAX, R_MAX, 67)
    vals = [at(R)[0] for R in grid]
    k = int(np.nanargmin(vals))
    from scipy.optimize import minimize_scalar
    opt = minimize_scalar(lambda R: at(R)[0], bounds=(grid[max(k - 1, 0)], grid[min(k + 1, len(grid) - 1)]),
                          method="bounded", options={"xatol": 1e-6})
    R = float(opt.x) if opt.fun <= vals[k] else float(grid[k])
    return {"rate": max(float(at(R)[0]), 0.0), "R": R}


# ------------------------------------------------------------------------------------------------------- halt range
def halt_range(th, top_idx, n_rec, hbar, seed, need, n_random=N_RANDOM):
    """p1m_core.ranges for any number of accounts: min and max of the halt effect sum_{j in top} kappa w'_j / (1 - r'_j)
    over rules with n_rec * rate(theta, theta') <= J0, |H'_j| <= hbar and a stationary price process. Starts: the
    estimate, the relabelings that put the smallest and the largest contributions on the halted accounts (their rate is
    exactly zero), and random rules pulled into the set. The values returned are attained by rules checked to be in
    the set; the true range can only be wider. The search stops as soon as the values found contain zero and reach
    `need` (criterion A3a), so the range reported is a certified inner range, not an extreme."""
    from scipy.optimize import minimize
    n, kap, A1 = len(th["r"]), th["kappa"], PM.A_of(th)
    unpack = lambda v: (R_MAX * np.tanh(v[:n]), v[n:])
    pack = lambda r, w: np.r_[np.arctanh(np.clip(np.asarray(r) / R_MAX, -0.999999, 0.999999)), w]

    def cons(v):
        r, w = unpack(v); Hh = kap * w / (1 - r)
        return np.r_[J0 - n_rec * PM.kl_rate(th, r, w, A1), hbar - Hh, hbar + Hh]

    def f(v):
        r, w = unpack(v)
        return float(np.sum((kap * w / (1 - r))[top_idx]))
    Hh = kap * th["w"] / (1 - th["r"])
    order = np.argsort(Hh)
    rest = [i for i in range(n) if i not in top_idx]

    def relabel(src_for_top):
        perm = np.empty(n, int); perm[list(top_idx)] = src_for_top
        perm[rest] = [i for i in range(n) if i not in set(src_for_top)]
        return pack(th["r"][perm], th["w"][perm])
    starts = [pack(th["r"], th["w"]), relabel(list(order[:len(top_idx)])), relabel(list(order[-len(top_idx):]))]
    rng = np.random.default_rng(seed)
    wscale = max(float(np.abs(th["w"]).max()), 1e-9)
    for _ in range(n_random):
        v = pack(np.clip(th["r"] + rng.normal(0, 0.3, n), -0.95, 0.95), th["w"] + rng.normal(0, 1, n) * wscale)
        base = starts[rng.integers(3)]
        for _ in range(60):
            if np.all(cons(v) >= 0):
                break
            v = base + 0.5 * (v - base)
        starts.append(v)
    best = {"min": np.inf, "max": -np.inf}

    def take(c):
        if np.all(np.isfinite(c)) and np.all(cons(c) >= -1e-12) and PM.stationary(th, *unpack(c))[0]:
            val = f(c); best["min"] = min(best["min"], val); best["max"] = max(best["max"], val)
    done = lambda: best["min"] <= 0 <= best["max"] and max(abs(best["min"]), abs(best["max"])) >= need
    for v0 in starts:                                     # the starts themselves first: no search is needed if they decide
        take(v0)
    n_opt = 0
    for v0 in starts:
        for sgn in (1, -1):
            if done():
                break
            n_opt += 1
            try:
                take(minimize(lambda q: sgn * f(q), v0, method="SLSQP", constraints=[{"type": "ineq", "fun": cons}],
                              options={"maxiter": MAXITER, "ftol": 1e-14}).x)
            except Exception:                             # noqa: BLE001
                pass
    return {"min": float(best["min"]), "max": float(best["max"]), "n_starts": len(starts), "searches_run": n_opt,
            "hbar": float(hbar), "n_rec": int(n_rec)}


# ------------------------------------------------------------------------------------------------------- per coin
def coin_eval(fr, j, n_random=N_RANDOM):
    if "excluded" in fr:
        return fr
    est = estimate(fr, j)
    th = theta_of(est)
    out = {"n_days": len(fr["valid"]), "n_rows": est["n_rows"], "accounts": fr["accounts"], "notional": fr["notional"],
           "kappa": est["kappa"], "sum_a": est["sum_a"], "sum_own": est["sum_own"].tolist(), "w": est["w"].tolist(),
           "w_ci": est["w_ci"], "admissible": est["admissible_primary"].tolist(), "H": est["H"].tolist(), "f": est["f"],
           "one_lag": {"r": est["theta_all"]["r"].tolist(), "w": est["theta_all"]["w"].tolist(), "f": est["f_one_lag"]},
           "f_ci": est["f_ci"], "H_top": est["H_top"], "H_top_ci": est["H_top_ci"], "H_top_placebo_ci": est["H_top_placebo_ci"],
           "f_placebo": est["f_placebo"],
           "vol_bp": float(np.std(np.concatenate([r["y"] - r["lags"][:, 0] for r in est["rows"]])))}
    ok = bool(est["admissible"].sum() >= 2 and np.isfinite(th["kappa"]) and np.all(np.isfinite(th["a"])))
    out["stationary"] = bool(ok and PM.stationary(th)[0])
    out["A2_pass"] = out["A3a_pass"] = False
    if out["stationary"]:
        try:                                              # measurements: an error here is recorded, never fatal
            pr = PM.q1_price(th); tg = tag_rate(th, est)
            out.update({"price_rate": pr["rate"], "tag_rate": tg["rate"], "single_memory_price": pr["R"],
                        "single_memory_tags": tg["R"],
                        "info_ratio": (tg["rate"] / pr["rate"]) if pr["rate"] > 0 else (float("inf") if tg["rate"] > 0 else 0.0)})
            out["A2_pass"] = bool(out["info_ratio"] >= A2_FACTOR)
            if est["top_ok"]:
                top_idx = [int(i) for i in np.cumsum(est["admissible"])[:HALT_K] - 1]
                Hh = th["kappa"] * th["w"] / (1 - th["r"])
                m = 1 - est["sum_a"]
                hbar = max(m if m >= 0.01 else 0.01, 2 * float(np.abs(Hh).max()))
                need = 0.5 * abs(est["f_one_lag"])
                rg = halt_range(th, top_idx, est["n_rows"], hbar, [SEED, j, 1], need, n_random)
                out["halt_range"] = rg
                out["A3a_pass"] = bool(rg["min"] <= 0 <= rg["max"] and max(abs(rg["min"]), abs(rg["max"])) >= need)
        except Exception as err:                          # noqa: BLE001
            out["measurement_error"] = repr(err)[:200]
    excl = lambda c: bool(np.isfinite(c[0]) and (c[0] > 0 or c[1] < 0))
    out["A3b_pass"], out["A3b_placebo_pass"] = excl(est["H_top_ci"]), excl(est["H_top_placebo_ci"])
    out["f_ci_excludes_zero"] = excl(est["f_ci"])
    return out


def evaluate(per):
    ev = {s: v for s, v in per.items() if "excluded" not in v}
    n = len(ev); out = {"n_evaluable": n, "void": n < H.MIN_COINS}
    if out["void"]:
        return out
    need_b = math.ceil(A3B_SHARE * n)
    med = float(np.median([abs(v["f"]) for v in ev.values()]))
    a3b = sum(v["A3b_pass"] for v in ev.values()); plc = sum(v["A3b_placebo_pass"] for v in ev.values())
    b = sum(v["A3b_pass"] and not v["A3b_placebo_pass"] for v in ev.values())
    c = sum(v["A3b_placebo_pass"] and not v["A3b_pass"] for v in ev.values())
    p = float(stats.binom.sf(b - 1, b + c, 0.5)) if b + c else 1.0
    fs = np.array([v["f"] for v in ev.values()]); vol = np.array([v.get("vol_bp", np.nan) for v in ev.values()])
    Hs = np.array([h for v in ev.values() for h in v.get("H", []) if h is not None and np.isfinite(h)])
    tot = lambda v, sel: sum(nn for nn, ci_ in zip(v["notional"], v["w_ci"]) if sel(ci_)) / max(sum(v["notional"]), 1e-300)
    full = [v for v in ev.values() if "error" not in v]
    med_of = lambda key: float(np.nanmedian([abs(v.get(key, np.nan)) for v in full])) if full else None
    out.update({"median_abs_f": med, "A1_pass": bool(med >= A1_MIN),
                "A3b_count": a3b, "A3b_threshold": need_b, "A3b_placebo_count": plc, "mcnemar_b": b, "mcnemar_c": c,
                "A3b_p": p, "A3b_pass": bool(a3b >= need_b and b > c and p < ALPHA / N_PRIMARY),
                "measurements": {"A2_count": sum(v["A2_pass"] for v in ev.values()),
                                 "median_info_ratio": float(np.nanmedian([v.get("info_ratio", np.nan) for v in ev.values()])),
                                 "A3a_count": sum(v["A3a_pass"] for v in ev.values()),
                                 "coins_stationary": sum(v.get("stationary", False) for v in ev.values()),
                                 "coins_with_error": sum("error" in v for v in ev.values())},
                "secondary": {
                    "f_by_coin": {s: v["f"] for s, v in ev.items()},
                    "coins_f_ci_excludes_zero": sum(v.get("f_ci_excludes_zero", False) for v in ev.values()),
                    "median_abs_f_placebo": med_of("f_placebo"),
                    "median_abs_f_one_lag": float(np.nanmedian([abs(v["one_lag"]["f"]) for v in full])) if full else None,
                    "H_quantiles": [float(q) for q in np.percentile(Hs, [5, 25, 50, 75, 95])] if len(Hs) else None,
                    "median_contrarian_share": float(np.median([tot(v, lambda q: np.isfinite(q[1]) and q[1] < 0) for v in full])) if full else None,
                    "median_momentum_share": float(np.median([tot(v, lambda q: np.isfinite(q[0]) and q[0] > 0) for v in full])) if full else None,
                    "corr_abs_f_volatility": float(stats.spearmanr(np.abs(fs), vol, nan_policy="omit")[0]) if n > 2 else None}})
    return out


def numbers_tex(e):
    if e["void"]:
        return "% generated by p1h_executor.py\n\\newcommand{\\PoneHVoid}{void}\n"
    v = lambda k: "passed" if e[k] else "failed"
    m = e["measurements"]
    return "\n".join(["% generated by p1h_executor.py; do not edit",
                      f"\\newcommand{{\\PoneHCoins}}{{{e['n_evaluable']}}}\\newcommand{{\\PoneHMedianF}}{{{e['median_abs_f']:.4f}}}",
                      f"\\newcommand{{\\PoneHHalt}}{{{e['A3b_count']}}}\\newcommand{{\\PoneHHaltPlacebo}}{{{e['A3b_placebo_count']}}}",
                      f"\\newcommand{{\\PoneHInfoCoins}}{{{m['A2_count']}}}\\newcommand{{\\PoneHRangeCoins}}{{{m['A3a_count']}}}",
                      f"\\newcommand{{\\PoneHAone}}{{{v('A1_pass')}}}\\newcommand{{\\PoneHAthreeB}}{{{v('A3b_pass')}}}"]) + "\n"


# ------------------------------------------------------------------------------------------------------- gate and run
def gate(skip=False):
    if skip:
        return None, None, None
    assert SPEC.exists(), "P1H is not registered"
    sha = hashlib.sha256(SPEC.read_bytes()).hexdigest()
    assert sha == SPEC.with_suffix(".sha256").read_text().strip(), "registration file hash mismatch"
    spec = json.loads(SPEC.read_text())
    for name, path in PIPELINE:
        assert hashlib.sha256(path.read_bytes()).hexdigest() == spec["sha256"][name], f"{name} changed after registration"
    reg = subprocess.check_output(["git", "log", "-1", "--format=%H", "--", str(SPEC.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    assert reg, "the registration file is not committed"
    return spec, sha, reg


def h1_done():
    """H1 runs first: its counter reads 1 and its result file is in the repository (both committed with its result)."""
    H.gate()
    return bool(H.RESULT.exists() and json.loads(H.COUNTER.read_text()).get("opens") == 1)


def failed_coin(fr, err):
    """A coin whose estimation raises an error stays evaluable and counts against both primaries (f = 0, no interval)."""
    return {"n_days": len(fr.get("valid", [])), "error": repr(err)[:300], "f": 0.0, "notional": fr.get("notional", []),
            "w_ci": [], "A2_pass": False, "A3a_pass": False, "A3b_pass": False, "A3b_placebo_pass": False}


def run(out_dir, counter=COUNTER, skip_gate=False, today=None, n_random=N_RANDOM, resume=False, log=print):
    """The registered run. A failure while reading files stops it; it is then continued with resume=True (the counter
    stays at 1, coins already done are kept in P1H_partial.json and are not computed again)."""
    spec, sha, reg = gate(skip_gate)
    if not skip_gate:
        assert h1_done(), "H1 has not been run and committed; P1H runs only after it"
    part = Path(out_dir) / "P1H_partial.json"
    if resume:
        c = json.loads(Path(counter).read_text()); assert c["opens"] == 1 and part.exists(), "nothing to resume"
        saved = json.loads(part.read_text()); dg, per = saved["data_gate"], saved["per_coin"]
    else:
        dg = H.data_gate(out_dir, today)
        log(f"data gate: {dg}")
        assert dg["opens"] or skip_gate, "H1's opening rule has not fired"
        if not skip_gate:
            c = json.loads(Path(counter).read_text()); assert c["opens"] == 0, "P1H was already opened; it runs once"
            Path(counter).write_text(json.dumps({"opens": 1, "spec_sha256": sha, "registration_commit": reg,
                                                 "opened_utc": datetime.now(timezone.utc).isoformat(), "data_gate": dg}, indent=2) + "\n")
        per = {}
        part.write_text(json.dumps({"data_gate": dg, "per_coin": per}))
    syms = json.loads((Path(out_dir) / "H1_universe.json").read_text())["symbols"]
    dates = [d for d in H.collected_dates(out_dir) if d < dg["today"]]
    for j, s in enumerate(syms):
        if s in per:
            continue
        fr = coin_frames(out_dir, s, dates)               # an error here (files) stops the run; resume it
        try:
            per[s] = coin_eval(fr, j, n_random)
        except Exception as err:                          # noqa: BLE001
            per[s] = failed_coin(fr, err)
        part.write_text(json.dumps({"data_gate": dg, "per_coin": per}, default=float))
        v = per[s]
        log(f"  {s}: days={v['n_days']} f={v.get('f')} halt interval excludes zero={v.get('A3b_pass')} "
            f"placebo={v.get('A3b_placebo_pass')} ratio={v.get('info_ratio')} {v.get('error', '')}")
    res = {"test": "P1H", "spec_sha256": sha, "registration_commit": reg, "run_utc": datetime.now(timezone.utc).isoformat(),
           "data_gate": dg, "symbols": syms, "per_coin": per, "evaluation": evaluate(per)}
    for path in {Path(out_dir) / RESULT.name, RESULT}:
        path.write_text(json.dumps(res, indent=1, default=float) + "\n")
    NUMBERS.write_text(numbers_tex(res["evaluation"]))
    log(json.dumps({k: v for k, v in res["evaluation"].items() if k != "secondary"}, indent=1, default=float))
    return res


# ------------------------------------------------------------------------------------------------------- synthetic data
SCENARIOS = {  # the paper's model with known rules; kappa in bp per $ million, w in $ million per bp
    "large_feedback": {"a": 0.75, "kappa": 0.5, "r": [0.35, 0.40, 0.45, 0.30, 0.50, 0.42, 0.38, 0.33, 0.47, 0.36],
                       "w": [0.05, 0.04, 0.04, -0.03, 0.03, 0.03, -0.02, 0.02, 0.02, 0.01], "sd_u": 0.3, "sd_n": 1.0, "sd_x": 8.0},
    "no_feedback": {"a": 0.85, "kappa": 0.5, "r": [0.35, 0.40, 0.45, 0.30, 0.50, 0.42, 0.38, 0.33, 0.47, 0.36],
                    "w": [0.0] * 10, "sd_u": 0.3, "sd_n": 1.0, "sd_x": 8.0},
    "small_feedback": {"a": 0.85, "kappa": 0.5, "r": [0.35, 0.40, 0.45, 0.30, 0.50, 0.42, 0.38, 0.33, 0.47, 0.36],
                       "w": [0.0006, 0.0005, 0.0005, -0.0004, 0.0004, 0.0004, -0.0003, 0.0003, 0.0002, 0.0002],
                       "sd_u": 0.3, "sd_n": 1.0, "sd_x": 8.0},
    "order_splitting": {"a": 0.80, "kappa": 0.5, "r": [0.3] * 10, "w": [0.0] * 10, "sd_u": 0.3, "sd_n": 1.0, "sd_x": 8.0,
                        "split": True}}


SPLIT_RHO = (0.3, 0.2, 0.15, 0.1, 0.1)      # scenario "order_splitting": own-flow memory of five bars, no response to prices


def true_f(p):
    return float(sum(p["kappa"] * w / (1 - r) for r, w in zip(p["r"], p["w"])))


def simulate_frames(p, rng, n_days=30):
    """Bars generated by the model itself: u_{j,k+1} = r_j u_{j,k} + w_j x_k + noise, F = sum_j u_j + other taker flow,
    x_{k+1} = a x_k + kappa F_k + news. Returned in the structure of coin_frames."""
    n, T = len(p["r"]), 288 * n_days + 500
    r, w = np.array(p["r"]), np.array(p["w"])
    x, u = np.zeros(T), np.zeros((n, T)); F = np.zeros(T)
    for k in range(T - 1):
        F[k] = u[:, k].sum() + p["sd_n"] * rng.normal()
        own = r * u[:, k] if not p.get("split") else sum(c * u[:, k - l] for l, c in enumerate(SPLIT_RHO) if k >= l)
        u[:, k + 1] = own + w * x[k] + p["sd_u"] * rng.normal(size=n)
        x[k + 1] = p["a"] * x[k] + p["kappa"] * F[k] + p["sd_x"] * rng.normal()
    x, u, F = x[500:], u[:, 500:], F[500:]
    dates = list(pd.date_range("2026-11-01", periods=n_days).strftime("%Y-%m-%d"))
    sl = lambda i: slice(288 * i, 288 * (i + 1))
    return {"valid": dates, "x": {d: x[sl(i)] for i, d in enumerate(dates)}, "F": {d: F[sl(i)] for i, d in enumerate(dates)},
            "U": {d: u[:, sl(i)] for i, d in enumerate(dates)}, "accounts": [f"0x{i:02d}" for i in range(n)],
            "notional": [float(np.abs(u[i]).sum()) for i in range(n)]}


def simulate_test(name, n_coins=21, seed=0, n_random=2, log=print):
    p = SCENARIOS[name]; rng = np.random.default_rng([SEED, seed, sorted(SCENARIOS).index(name)])
    per = {f"C{j}": coin_eval(simulate_frames(p, rng), j, n_random) for j in range(n_coins)}
    e = evaluate(per)
    m = e["measurements"]
    log(f"{name}: true f = {true_f(p):+.4f} | median |f| = {e['median_abs_f']:.4f} (placebo {e['secondary']['median_abs_f_placebo']:.4f}, "
        f"one-lag rule {e['secondary']['median_abs_f_one_lag']:.4f}) A1 {e['A1_pass']} | halt interval excludes zero in "
        f"{e['A3b_count']}/{n_coins}, placebo {e['A3b_placebo_count']}, p = {e['A3b_p']:.4f}, A3b {e['A3b_pass']} | "
        f"measurements: ratio >= 100 in {m['A2_count']}, range in {m['A3a_count']}")
    return e, per


def _synthetic_files(out_dir, n_coins=2, n_days=31, rng=None):
    """Trades in the collector's format: ten planted taker accounts following the rule, a market maker on the other side."""
    rng = rng or np.random.default_rng(5)
    out = Path(out_dir); syms = [f"C{i}" for i in range(n_coins)]
    (out / "H1_universe.json").write_text(json.dumps({"symbols": syms}))
    dates = pd.date_range("2026-11-01", periods=n_days).strftime("%Y-%m-%d")
    for d in dates:
        (out / "coverage").mkdir(parents=True, exist_ok=True)
        (out / "coverage" / f"{d}.json").write_text(json.dumps({"0": 86400.0}))
    rs = np.array([0.35, 0.40, 0.45, 0.30, 0.50, 0.42, 0.38, 0.33, 0.47, 0.36])
    ws = np.array([0.05, 0.04, 0.04, -0.03, 0.03, 0.03, -0.02, 0.02, 0.02, 0.01])
    for s in syms:
        p, u, xbar = 100.0, np.zeros(10), np.log(100.0) * 1e4
        for d in dates:
            t0 = pd.Timestamp(d, tz="UTC").value // 10 ** 6; rows = []; tid = 0
            for k in range(288):
                x = np.log(p) * 1e4 - xbar
                u = rs * u + ws * x + rng.normal(0, 0.3, 10) * (1.0 + 0.1 * np.arange(10)[::-1])
                for i in range(10):
                    side = "B" if u[i] > 0 else "A"; a = f"0xT{i}"
                    p *= np.exp(0.2e-4 * u[i])
                    rows.append([t0 + 300000 * k + 1000 * i, side, p, abs(u[i]) * 1e6 / p, a if u[i] > 0 else "0xMM",
                                 "0xMM" if u[i] > 0 else a, tid]); tid += 1
                for mnt in range(5):
                    q = rng.exponential(0.02); side = "B" if rng.random() < 0.5 else "A"; a = f"0xN{rng.integers(200)}"
                    p *= np.exp((1 if side == "B" else -1) * q * 0.2e-4 + rng.normal(0, 3e-4))
                    rows.append([t0 + 300000 * k + 60000 * mnt + 30000, side, p, q * 1e6 / p, a if side == "B" else "0xMM",
                                 "0xMM" if side == "B" else a, tid]); tid += 1
                xbar = xbar + (2 / 13) * (np.log(p) * 1e4 - xbar)
            df = pd.DataFrame(rows, columns=H.COLS)
            for h in range(24):
                f = out / "trades" / s / d / f"{h:02d}.csv.gz"; f.parent.mkdir(parents=True, exist_ok=True)
                df[(df.time >= t0 + 3600000 * h) & (df.time < t0 + 3600000 * (h + 1))].to_csv(f, index=False, compression="gzip")
    return syms, list(dates), rs, ws


def selftest(log=print):
    import tempfile
    # 1. the estimators recover the planted rules on bars generated by the model
    p = SCENARIOS["large_feedback"]
    est = estimate(simulate_frames(p, np.random.default_rng(1), n_days=60), 0)
    t = est["theta_all"]
    log(f"planted kappa {p['kappa']}, f {true_f(p):.4f}; estimated kappa {t['kappa']:.3f}, f {est['f']:.4f} {est['f_ci']}")
    assert abs(t["kappa"] - p["kappa"]) < 0.05 and np.abs(t["r"] - p["r"]).max() < 0.05 and np.abs(t["w"] - p["w"]).max() < 0.005
    assert abs(est["f"] - true_f(p)) < 0.03 and est["f_ci"][0] < true_f(p) < est["f_ci"][1] and abs(est["f_one_lag"] - est["f"]) < 0.01
    # 2. the registered verdicts on three small synthetic markets (two random starts for speed)
    e, _ = simulate_test("large_feedback", n_coins=20, n_random=1, log=log)
    assert e["A1_pass"] and e["A3b_pass"] and e["A3b_placebo_count"] <= 4
    e0, _ = simulate_test("no_feedback", n_coins=20, n_random=1, log=log)
    assert not e0["A1_pass"] and not e0["A3b_pass"]
    es, _ = simulate_test("order_splitting", n_coins=20, n_random=1, log=log)
    assert not es["A1_pass"] and not es["A3b_pass"]
    bad = evaluate({**{f"C{i}": failed_coin({}, ValueError("x")) for i in range(20)}})
    assert not bad["A1_pass"] and not bad["A3b_pass"] and numbers_tex(bad).startswith("%")
    # 3. end to end on files in the collector's format, through H1's loaders
    with tempfile.TemporaryDirectory() as td:
        syms, dates, rs, ws = _synthetic_files(td)
        fr = coin_frames(td, syms[0], dates)
        assert fr["accounts"][0] == "0xT0" and set(fr["accounts"]) == {f"0xT{i}" for i in range(10)}, fr["accounts"]
        v = coin_eval(fr, 0, n_random=1)
        got = {a: (round(r, 2), round(w, 3)) for a, r, w in zip(v["accounts"], v["one_lag"]["r"], v["one_lag"]["w"])}
        log(f"files: kappa {v['kappa']:.3f} (planted 0.2), f {v['f']:.3f}, rules {got}")
        idx = [int(a[3:]) for a in v["accounts"]]
        assert np.abs(np.array(v["one_lag"]["r"]) - rs[idx]).max() < 0.08 and np.sign(v["w"][0]) == np.sign(ws[idx[0]])
        assert v["A3b_pass"] and numbers_tex({"void": True}).startswith("%")
        res = run(td, counter=Path(td) / "c.json", skip_gate=True, today="2026-12-15", n_random=1, log=lambda s: None)
        again = run(td, counter=Path(td) / "c.json", skip_gate=True, today="2026-12-15", n_random=1, log=lambda s: None)
        assert res["evaluation"]["void"] and list(res["per_coin"]) == syms and (Path(td) / "P1H_partial.json").exists()
        assert json.dumps(res["per_coin"], default=float) == json.dumps(again["per_coin"], default=float), "not reproducible"
        for f_ in (RESULT, NUMBERS):
            f_.unlink()                                   # written by the dry run above; never part of the repository
        try:
            run(td, counter=Path(td) / "c.json", today="2026-12-15")
            raise SystemExit("gate should refuse an unregistered test")
        except AssertionError as err:
            log(f"gate refuses as expected: {err}")
    log("selftest: PASS")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--selftest", action="store_true"); ap.add_argument("--simulate", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        selftest()
    if a.simulate:
        for nm in SCENARIOS:
            simulate_test(nm)
