#!/usr/bin/env python3
"""POST HOC robustness check of the Idea A Tick Size Pilot classifier with SEC MIDAS public
market-structure metrics. Plan: scripts/tick_size_pilot/midas/PLAN_POST_HOC.md (Sections 0-6 written
before any MIDAS data; Section 7 "Amendment before data (19 Dec 2026)" written after reading CSV
headers and READMEs only; Section 8 corrects a date-parsing error found in the first run, whose results
are kept in the output under first_run_with_date_parsing_error).

Run (isolated mode, from any directory that is NOT the unzipped MIDAS folder):
    .venv/bin/python -I scripts/tick_size_pilot/midas/midas_classifier.py
    .venv/bin/python -I scripts/tick_size_pilot/midas/midas_classifier.py --dry   # code-path test only:
        tiny permutation/bootstrap counts, prints no result numbers, writes no files

Reuses, unchanged, from idea_a_classifier.py: assignments, build (sample), fit_set (60/20/20 stock-level
split, seed, two model families, validation selection, training-median imputation), perm_test
(1,000 within-training label shuffles) and the 2,000-draw stock-level bootstrap scheme (same generator,
same draws). Makes no network request: a stub replaces yfinance and raises if a download is attempted.

Outputs: results/midas_classifier.json, results/MIDAS_SUMMARY.txt.
"""
import json, re, sys, time, types
from pathlib import Path
import numpy as np, pandas as pd
from scipy import stats
from sklearn.metrics import roc_auc_score

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DRY = "--dry" in sys.argv

# --- no-network guard (amendment A9): any attempted Yahoo download stops the run -----------------
_stub = types.ModuleType("yfinance")
def _no_network(*a, **k):
    raise RuntimeError("network access attempted (yfinance.download); this run must use cached files only")
_stub.download = _no_network
sys.modules["yfinance"] = _stub

sys.path.insert(0, str(HERE.parent))
import idea_a_classifier as A  # noqa: E402  (original Idea A code, imported unchanged)

MIDAS = ROOT / "data" / "midas" / "unzipped"
RES = ROOT / "results"
STORED = RES / "idea_a_classifier.json"
CHANGES = ROOT / "data" / "tick_size_pilot" / "TSPilotChanges.txt"
QUARTERS = {"primary": ["2016_q4", "2017_q1", "2017_q2"], "placebo": ["2016_q2", "2016_q3"], "reversal": ["2018_q4", "2019_q1"]}
WINS = ["primary", "placebo", "reversal"]
N_PERM, N_BOOT = (2, 20) if DRY else (1000, 2000)
TOL = 1e-12
COLMAP = {"LitVol('000)": "LitVol", "OrderVol('000)": "OrderVol", "HiddenVol('000)": "HiddenVol",
          "TradeVolForHidden('000)": "TradeVolForHidden", "OddLotVol('000)": "OddLotVol",
          "TradeVolForOddLots('000)": "TradeVolForOddLots"}
CNT = ["Cancels", "LitTrades", "LitVol", "OrderVol", "OddLots", "TradesForOddLots", "OddLotVol", "TradeVolForOddLots",
       "Hidden", "TradesForHidden", "HiddenVol", "TradeVolForHidden"]
# feature: (numerator, denominator, scale)  -- plan Section 2 / amendment A4
MDEF = {"M_cancel_to_trade": ("Cancels", "LitTrades", 1.0),
        "M_trade_to_order_vol": ("LitVol", "OrderVol", 100.0),
        "M_oddlot_rate": ("OddLots", "TradesForOddLots", 100.0),
        "M_oddlot_vol_share": ("OddLotVol", "TradeVolForOddLots", 100.0),
        "M_hidden_rate": ("Hidden", "TradesForHidden", 100.0),
        "M_hidden_vol_share": ("HiddenVol", "TradeVolForHidden", 100.0)}
MCOLS = list(MDEF)
JD = lambda o: o.tolist() if hasattr(o, "tolist") else str(o)


def norm(t):
    """Ticker normalization (plan Section 3): upper case, strip, '/', '-' and space separators -> '.'."""
    return re.sub(r"[/\- ]+", ".", str(t).strip().upper())


def public(fit):
    return {k: v for k, v in fit.items() if not k.startswith("_")}


def boot(fits, pairs):
    """Stock-level bootstrap on the common test set, same generator and draws as idea_a_classifier.main."""
    ref = next(iter(fits.values())); te, y = ref["_te"], ref["_y"]
    for n in fits:
        assert np.array_equal(te, fits[n]["_te"]) and np.array_equal(y, fits[n]["_y"])
    rng = np.random.default_rng(A.SEED); D = {k: [] for k in pairs}
    for _ in range(N_BOOT):
        b = rng.integers(0, len(te), len(te)); yb = y[te][b]
        if yb.min() == yb.max(): continue
        a = {n: roc_auc_score(yb, fits[n]["_p"][b]) for n in fits}
        for k, (a1, a2) in pairs.items():
            D[k].append(a[a1] - a[a2])
    out = {}
    for k, (a1, a2) in pairs.items():
        d = np.array(D[k])
        out[k] = {"estimate": fits[a1]["test_auc"] - fits[a2]["test_auc"], "ci95": [float(np.quantile(d, .025)), float(np.quantile(d, .975))],
                  "p_one_sided_le0": float(np.mean(d <= 0)), "n_boot": int(len(d))}
    return out


def compare(new, old, path, acc):
    if isinstance(new, dict) and isinstance(old, dict):
        if set(new) != set(old): acc["mismatch"].append(f"{path}: keys differ")
        for k in sorted(set(new) & set(old)): compare(new[k], old[k], f"{path}/{k}", acc)
    elif isinstance(new, list) and isinstance(old, list):
        if len(new) != len(old): acc["mismatch"].append(f"{path}: list length {len(new)} vs {len(old)}")
        else:
            for i, (x, y) in enumerate(zip(new, old)): compare(x, y, f"{path}[{i}]", acc)
    elif isinstance(new, float) or isinstance(old, float):
        if not isinstance(new, (int, float)) or not isinstance(old, (int, float)):
            acc["mismatch"].append(f"{path}: type"); return
        acc["n_floats"] += 1
        if new != new and old != old: return
        d = abs(new - old); acc["max_abs_diff"] = max(acc["max_abs_diff"], d)
        if new != old: acc["n_not_bit_identical"] += 1
        if not d <= TOL: acc["mismatch"].append(f"{path}: {new!r} vs {old!r}")
    else:
        acc["n_discrete"] += 1
        if new != old: acc["mismatch"].append(f"{path}: {new!r} vs {old!r}")


def load_midas(quarters, tickers, s, e):
    """Read the quarter CSVs (data only), keep rows of the wanted normalized tickers inside [s, e]."""
    fr, info = [], {"files": {}, "date_format": None}
    for q in quarters:
        files = sorted((MIDAS / q).glob("*.csv")); assert len(files) == 1, (q, files)
        d = pd.read_csv(files[0], dtype=str, keep_default_na=False)
        d.columns = [c.strip() for c in d.columns]
        d = d.rename(columns=COLMAP)
        missing = [c for c in ["Date", "Ticker"] + CNT if c not in d.columns]
        assert not missing, f"{q}: missing columns {missing}"
        # Plan Section 8 (correction after the first run): the 2016 files write dates as 'YYYYMMDD.0',
        # later files as 'YYYYMMDD'. Accept 8 digits optionally followed by '.0'; stop on anything else.
        raw = d["Date"].str.strip()
        ok = raw.str.fullmatch(r"\d{8}(\.0+)?")
        fmt = "YYYYMMDD" if raw.str.fullmatch(r"\d{8}").all() else ("YYYYMMDD.0" if raw.str.fullmatch(r"\d{8}\.0+").all() else "mixed")
        d["date"] = raw.str[:8].where(ok); d["tick"] = d["Ticker"].map(norm)
        info["files"][q] = {"file": files[0].name, "rows": int(len(d)), "tickers": int(d.tick.nunique()), "date_format": fmt,
                            "date_example": str(raw.iloc[0]), "date_min": str(d.date.min()), "date_max": str(d.date.max()),
                            "trading_days": int(d.date.nunique()), "unparsed_dates": int((~ok).sum())}
        if not ok.all():
            raise RuntimeError(f"{q}: {int((~ok).sum())} unparsed Date entries, e.g. {raw[~ok].iloc[0]!r}; stopping (plan Section 8)")
        info["date_format"] = fmt if info["date_format"] in (None, fmt) else "mixed across files (each parsed; see files)"
        d = d[d.tick.isin(tickers) & (d.date >= s.replace("-", "")) & (d.date <= e.replace("-", ""))].copy()
        for c in CNT:
            d[c] = pd.to_numeric(d[c].str.strip(), errors="coerce")
        fr.append(d[["tick", "date"] + CNT])
    return pd.concat(fr, ignore_index=True), info


def midas_features(mid):
    dup = mid.groupby(["tick", "date"]).size()
    g = mid.groupby(["tick", "date"])[CNT].sum(min_count=1)
    daily = pd.DataFrame(index=g.index)
    notes = {"duplicate_ticker_dates_summed": int((dup > 1).sum()), "negative_denominator_days": {}, "negative_numerator_days": {}}
    for f, (num, den, k) in MDEF.items():
        daily[f] = k * g[num] / g[den].where(g[den] != 0)   # missing when denominator zero/missing or numerator missing
        notes["negative_denominator_days"][f] = int((g[den] < 0).sum()); notes["negative_numerator_days"][f] = int((g[num] < 0).sum())
    daily["LitVol"] = g["LitVol"]
    stock = daily[MCOLS].groupby(level="tick").mean()          # mean of daily values, missing days skipped
    return daily.reset_index(), stock, notes


def listing_exchange(symbols, window_end):
    c = pd.read_csv(CHANGES, sep="|", dtype=str)
    c = c[c.Posting_Date.str.fullmatch(r"\d{8}", na=False) & c.Listing_Exchange.notna()].copy()
    c["tick"] = c.Ticker_Symbol.map(norm); c = c.sort_values("Posting_Date", kind="stable")
    end = window_end.replace("-", ""); out = {}
    for s in symbols:
        r = c[c.tick == norm(s)]
        if r.empty: out[s] = "unknown"; continue
        b = r[r.Posting_Date <= end]
        out[s] = b.Listing_Exchange.iloc[-1] if len(b) else r.Listing_Exchange.iloc[0]
    return out


def coverage(df):
    def one(x):
        yd, md = int(x.yahoo_days.sum()), int(x.matched_days.sum())
        return {"n_stocks": int(len(x)), "n_midas_matched": int(x.matched.sum()), "stock_match_rate": float(x.matched.mean()) if len(x) else None,
                "yahoo_days": yd, "matched_days": md, "stock_day_match_rate": md / yd if yd else None,
                "feature_coverage": {f: float(x[f].notna().mean()) if len(x) else None for f in MCOLS},
                "n_all_six_present": int(x[MCOLS].notna().all(axis=1).sum())}
    out = {"all": one(df), "by_group": {g: one(df[df.y == v]) for g, v in [("G2", 0), ("G3", 1)]},
           "by_listing_exchange": {ex: one(x) for ex, x in sorted(df.groupby("listing_exchange"))},
           "by_listing_exchange_and_group": {f"{ex}|{'G3' if v else 'G2'}": one(x) for (ex, v), x in sorted(df.groupby(["listing_exchange", "y"]))}}
    m = df.matched.to_numpy(bool); y = df.y.to_numpy()
    tab = [[int((m & (y == 0)).sum()), int((~m & (y == 0)).sum())], [int((m & (y == 1)).sum()), int((~m & (y == 1)).sum())]]
    out["match_balance_fisher_two_sided_p"] = float(stats.fisher_exact(tab)[1])
    return out


def fit_tiers(df, tiers, fits=None):
    fits = dict(fits or {})
    for name, cols in tiers:
        if name not in fits: fits[name] = A.fit_set(df, cols)
    return fits


def perms(fits, done=None):
    out = dict(done or {})
    for name, f in fits.items():
        if name not in out:
            out[name] = A.perm_test(f, n=N_PERM)
    return out


def main():
    t0 = time.time()
    stored = json.loads(STORED.read_text())
    first = None   # results of the first run (date-parsing error, plan Section 8) are kept, not discarded
    prev = RES / "midas_classifier.json"
    if prev.exists():
        old_run = json.loads(prev.read_text())
        if "first_run_with_date_parsing_error" in old_run: first = old_run["first_run_with_date_parsing_error"]
        elif old_run.get("primary", {}).get("midas_files", {}).get("files", {}).get("2016_q4", {}).get("unparsed_dates", 0) > 0: first = old_run
    on, off, a16, a18 = A.assignments()
    R = {"status": "POST HOC (not part of the pre-analysis plan); plan scripts/tick_size_pilot/midas/PLAN_POST_HOC.md incl. Section 7 amendment of 19 Dec 2026",
         "seed": A.SEED, "n_perm": N_PERM, "n_boot": N_BOOT, "windows": {w: list(A.WINDOWS[w]) for w in WINS},
         "midas_quarters": QUARTERS, "midas_column_mapping": COLMAP,
         "midas_feature_definitions": {f: f"{k:g} * {n} / {d}" for f, (n, d, k) in MDEF.items()}}

    # ---------- Phase 1: re-fit P and O in every window and compare with the stored Idea A results ----------
    S = {}; acc = {"mismatch": [], "max_abs_diff": 0.0, "n_floats": 0, "n_not_bit_identical": 0, "n_discrete": 0}
    for w in WINS:
        panel, assign = (on, a16) if w != "reversal" else (off, a18)
        df, attr = A.build(w, panel, assign)
        P = [c for c in df.columns if c.startswith("P_")]; O = [c for c in df.columns if c.startswith("O_")]
        fits = fit_tiers(df, [("P", P), ("O", O)])
        pm = perms(fits)
        new = {"attrition": attr, "n_stocks": int(len(df)), "auc_differences": {"O_minus_P": boot(fits, {"O_minus_P": ("O", "P")})["O_minus_P"]}}
        for n in ["P", "O"]: new[n] = {**public(fits[n]), "permutation": pm[n]}
        new = json.loads(json.dumps(new, default=JD))
        old = {"attrition": stored[w]["attrition"], "n_stocks": stored[w]["n_stocks"], "P": stored[w]["P"], "O": stored[w]["O"],
               "auc_differences": {"O_minus_P": stored[w]["auc_differences"]["O_minus_P"]}}
        if DRY:  # permutation/bootstrap counts differ in a dry run; compare only what does not depend on them
            for d in (new, old):
                d.pop("auc_differences"); [d[n].pop("permutation") for n in ["P", "O"]]
        compare(new, old, w, acc)
        S[w] = {"df": df, "attr": attr, "P": P, "O": O, "fits": fits, "perm": pm}
        print(f"[{time.time()-t0:6.0f}s] phase 1 {w}: P and O re-fitted", flush=True)
    R["reproduction_check"] = {"reproduced": not acc["mismatch"], "tolerance": TOL, "max_abs_float_diff": acc["max_abs_diff"],
                               "all_floats_bit_identical": acc["n_not_bit_identical"] == 0, "n_floats_compared": acc["n_floats"],
                               "n_floats_not_bit_identical": acc["n_not_bit_identical"], "n_discrete_compared": acc["n_discrete"],
                               "mismatches": acc["mismatch"],
                               "compared": "per window: attrition (lists, counts, balance tests), n_stocks, P and O (selected model, boosting parameters, split sizes, validation and test AUROC, permutation outputs), O-P bootstrap (estimate, CI, p, n)"}
    if acc["mismatch"]:
        print("REPRODUCTION CHECK FAILED; stopping before any MIDAS model is fitted:", *acc["mismatch"][:40], sep="\n  ", flush=True)
        if not DRY:
            R["run_failed"] = "P/O reproduction check failed; no MIDAS model fitted"
            (RES / "midas_classifier.json").write_text(json.dumps(R, indent=2, default=JD))
            (RES / "MIDAS_SUMMARY.txt").write_text("POST HOC MIDAS run FAILED: the original P and O results were not reproduced; no MIDAS model was fitted.\n" + "\n".join(acc["mismatch"]) + "\n")
        sys.exit(2)
    print(f"reproduction check passed: max abs float diff {acc['max_abs_diff']:.3g}, bit-identical={acc['n_not_bit_identical'] == 0}", flush=True)

    # ---------- Phase 2: MIDAS features, matching, M and P∪M tiers, differences, sensitivity ----------
    PAIRS = {"O_minus_P": ("O", "P"), "M_minus_P": ("M", "P"), "O_minus_M": ("O", "M"), "PM_minus_P": ("P_and_M", "P")}
    SPAIRS = {"O_minus_P": ("O", "P"), "M_minus_P": ("M", "P"), "O_minus_M": ("O", "M")}
    for w in WINS:
        s, e = A.WINDOWS[w]; st = S[w]; df = st["df"].copy()
        df["tick"] = df.Symbol.map(norm); assert df.tick.is_unique
        mid, info = load_midas(QUARTERS[w], set(df.tick), s, e)
        daily, stock, notes = midas_features(mid)
        df = df.merge(stock, left_on="tick", right_index=True, how="left").reset_index(drop=True); assert len(df) == len(st["df"]) and (df.Symbol.values == st["df"].Symbol.values).all()
        # matching diagnostics against the Yahoo trading days used by the original build
        tag = "2016_17" if w != "reversal" else "2018_19"
        ystart, yend = ("2016-03-25", "2017-05-05") if tag == "2016_17" else ("2018-09-25", "2019-04-05")
        ys = A.yahoo(sorted(df.Symbol), ystart, yend, tag)
        by_tick = {t: g for t, g in daily.groupby("tick")}
        yd, md, rho = [], [], []
        for sym, t in zip(df.Symbol, df.tick):
            d = ys[sym]; d = d[(d.Date >= s) & (d.Date <= e)]
            dates = d.Date.dt.strftime("%Y%m%d"); g = by_tick.get(t)
            if g is None:
                yd.append(len(d)); md.append(0); rho.append(np.nan); continue
            m = pd.merge(pd.DataFrame({"date": dates.values, "Volume": d.Volume.values}), g[["date", "LitVol"]], on="date")
            yd.append(len(d)); md.append(len(m))
            mm = m.dropna()
            rho.append(stats.spearmanr(mm.Volume, mm.LitVol).correlation if len(mm) >= 10 else np.nan)
        df["yahoo_days"] = yd; df["matched_days"] = md; df["matched"] = df.matched_days > 0; df["midas_vol_corr"] = rho
        df["midas_days_in_window"] = df.tick.map(daily.groupby("tick").size()).fillna(0).astype(int)
        ex = listing_exchange(list(df.Symbol), e); df["listing_exchange"] = df.Symbol.map(ex)
        r = df.midas_vol_corr.dropna()
        out = {"n_stocks": int(len(df)), "kept": st["attr"]["kept"], "midas_files": info, "midas_data_notes": notes,
               "match": coverage(df),
               "unmatched_symbols": sorted(df.Symbol[~df.matched]),
               "midas_days_in_window_per_matched_stock": {"min": int(df.midas_days_in_window[df.matched].min()) if df.matched.any() else None,
                                                          "median": float(df.midas_days_in_window[df.matched].median()) if df.matched.any() else None,
                                                          "max": int(df.midas_days_in_window[df.matched].max()) if df.matched.any() else None},
               "diagnostic_spearman_midas_litvol_vs_yahoo_volume": {"n_stocks_computed": int(len(r)), "min_common_days": 10,
                    "q25": float(r.quantile(.25)) if len(r) else None, "median": float(r.median()) if len(r) else None, "q75": float(r.quantile(.75)) if len(r) else None,
                    "min": float(r.min()) if len(r) else None, "share_below_0.20": float((r < 0.20).mean()) if len(r) else None}}
        fits = fit_tiers(df, [("M", MCOLS), ("P_and_M", st["P"] + MCOLS)], st["fits"])
        pm = perms(fits, st["perm"])
        for n in ["P", "O", "M", "P_and_M"]:
            out[n] = {**public(fits[n]), "permutation": pm[n]}
        out["auc_differences"] = boot({n: fits[n] for n in ["P", "O", "M", "P_and_M"]}, PAIRS)
        print(f"[{time.time()-t0:6.0f}s] phase 2 {w}: M and P∪M fitted", flush=True)
        # pre-specified sensitivity: stocks with all six M features present; new split from the same seed
        sub = df[df[MCOLS].notna().all(axis=1)].reset_index(drop=True)
        sens = {"n_stocks": int(len(sub)), "kept": {"G2": int((sub.y == 0).sum()), "G3": int((sub.y == 1).sum())},
                "dropped": {"G2": int((df.y == 0).sum() - (sub.y == 0).sum()), "G3": int((df.y == 1).sum() - (sub.y == 1).sum())},
                "identical_to_main_sample": bool(len(sub) == len(df))}
        try:
            sf = fit_tiers(sub, [("P", st["P"]), ("O", st["O"]), ("M", MCOLS)])
            sp = perms(sf)
            for n in ["P", "O", "M"]:
                sens[n] = {**public(sf[n]), "permutation": sp[n]}
            sens["auc_differences"] = boot(sf, SPAIRS)
        except Exception as err:  # reported, not hidden
            sens["error"] = repr(err)
        out["sensitivity_all_six_present"] = sens
        R[w] = out
        print(f"[{time.time()-t0:6.0f}s] phase 2 {w}: sensitivity done", flush=True)

    # ---------- deviations and rule-based interpretation (rules fixed in plan Sections 6 and 7/A10) ----------
    R["deviations_from_plan"] = [
        "Files: 7 quarters obtained (2016 Q2-Q3, 2016 Q4-2017 Q2, 2018 Q4-2019 Q1) instead of the 9 listed in Section 1; the 4 quarters not obtained entered no window (amendment A1).",
        "Reversal window (1 Oct 2018 - 31 Mar 2019) is run; the original plan said it could not be (amendment A2, written before data).",
        "Column names: volume columns carry a ('000) suffix and were mapped as in midas_column_mapping; no Trades/TradeVol columns (not needed); TradesForOddLots and TradeVolForOddLots present, so the main odd-lot formulas are used, not the fallbacks (amendment A3).",
        "Listing exchange: MIDAS files have no listing-exchange column; taken from FINRA's TSPilotChanges.txt, descriptive only (amendment A5).",
        "Reproduction check 'exactly' operationalized as identical discrete outputs and floats within 1e-12, bit-identity also reported (amendment A8).",
        "Spearman diagnostic computed for stocks with at least 10 common days (threshold not stated in the plan; diagnostic only, no filter).",
        "CORRECTION AFTER RESULTS WERE SEEN (plan Section 8, written before the corrected run): the first run failed to parse the 'YYYYMMDD.0' dates of the 2016 Q2, Q3 and Q4 files, "
        "so its placebo window had zero MIDAS matches and its primary window used Jan-Apr 2017 MIDAS days only. Only the date parsing was changed. The first-run results are kept under "
        "first_run_with_date_parsing_error and listed in the summary; they are superseded for the primary and placebo windows.",
    ]
    I = {}
    for w in WINS:
        o = R[w]; m = o["M"]; d = o["auc_differences"]
        I[w] = {"M_perm_p_lt_0.05": bool(m["permutation"]["p_one_sided"] < 0.05), "M_above_null_band": bool(m["test_auc"] > m["permutation"]["null_q975"]),
                "M_below_null_band": bool(m["test_auc"] < m["permutation"]["null_q025"]),
                "M_minus_P_ci_above_0": bool(d["M_minus_P"]["ci95"][0] > 0), "O_minus_M_ci_above_0": bool(d["O_minus_M"]["ci95"][0] > 0),
                "PM_minus_P_ci_above_0": bool(d["PM_minus_P"]["ci95"][0] > 0)}
        sn = o["sensitivity_all_six_present"]
        if "M" in sn:
            I[w]["sensitivity_M_perm_p_lt_0.05"] = bool(sn["M"]["permutation"]["p_one_sided"] < 0.05)
            I[w]["sensitivity_M_minus_P_ci_above_0"] = bool(sn["auc_differences"]["M_minus_P"]["ci95"][0] > 0)
    pr = I["primary"]; sep = pr["M_perm_p_lt_0.05"] and pr["M_minus_P_ci_above_0"]
    T = []
    if sep:
        T.append("Primary window: M SEPARATES G3 from G2 by the pre-fixed criterion (permutation p < 0.05 and M-P bootstrap CI above 0). By the rule fixed in the plan this supports "
                 "'public daily prices alone do not suffice to certify composition' and shows that some public composition statistics can reveal the change. It does NOT support "
                 "'order-level records are required'; it weakens that stronger reading, because MIDAS metrics are public composition aggregates.")
    elif pr["M_perm_p_lt_0.05"] or pr["M_minus_P_ci_above_0"]:
        T.append(f"Primary window: the pre-fixed two-part criterion is NOT met (permutation p < 0.05: {pr['M_perm_p_lt_0.05']}; M-P CI above 0: {pr['M_minus_P_ci_above_0']}). "
                 "Only one of the two conditions holds, so by the rule M is not counted as separating the groups; the partial evidence is reported as such. "
                 "A non-separating M is consistent with public data (prices and published aggregates) not revealing this composition change, but does not by itself show "
                 "order-level records are necessary (M covers exchange venues only).")
    else:
        T.append("Primary window: M does NOT separate G3 from G2 (pre-fixed criterion not met: neither permutation p < 0.05 nor M-P CI above 0). By the rule fixed in the plan this is "
                 "consistent with public data (prices and published aggregates) not revealing this composition change, but it does not by itself show order-level records are "
                 "necessary (M covers exchange venues only, while trade-at moves volume between off-exchange and exchange venues).")
    T.append("Primary window, O vs M: " + ("the O-M bootstrap CI is above 0, so the order-level tier classifies better than the public MIDAS aggregates."
             if pr["O_minus_M_ci_above_0"] else "the O-M bootstrap CI includes 0 (or is below it), so the order-level tier is not shown to classify better than the public MIDAS aggregates."))
    T.append("Primary window, P∪M vs P: " + ("the (P∪M)-P bootstrap CI is above 0." if pr["PM_minus_P_ci_above_0"] else "the (P∪M)-P bootstrap CI includes 0 (or is below it)."))
    for w, why in [("placebo", "assignment was random and the rule was not yet in force"), ("reversal", "the trade-at rule had ended")]:
        if R[w]["match"]["all"]["n_midas_matched"] == 0:
            T.append(f"{w.capitalize()} window: M was NOT TESTED (no kept stock has MIDAS data; every M feature is imputed, so the AUROC of 0.5 is an artefact).")
        elif I[w]["M_above_null_band"] or I[w]["M_perm_p_lt_0.05"]:
            T.append(f"{w.capitalize()} window: M is ABOVE chance (above its permutation band: {I[w]['M_above_null_band']}; permutation p < 0.05: {I[w]['M_perm_p_lt_0.05']}) although {why}. "
                     "By the rule this is reported as a balance/chance concern (sample imbalance, chance across tests, or a lasting difference), not explained away.")
        else:
            T.append(f"{w.capitalize()} window: M is at chance (inside or below the upper end of its permutation band; permutation p >= 0.05), as expected because {why}."
                     + (" Its AUROC is below the lower end of the band, which is reported." if I[w]["M_below_null_band"] else ""))
    if "sensitivity_M_perm_p_lt_0.05" in pr:
        ssep = pr["sensitivity_M_perm_p_lt_0.05"] and pr["sensitivity_M_minus_P_ci_above_0"]
        T.append(f"Sensitivity (all six M features present), primary window: the criterion is {'met' if ssep else 'not met'} "
                 f"(permutation p < 0.05: {pr['sensitivity_M_perm_p_lt_0.05']}; M-P CI above 0: {pr['sensitivity_M_minus_P_ci_above_0']}); "
                 f"this {'agrees with' if ssep == sep else 'DIFFERS from'} the main run.")
    T.append("Scope: post hoc, one composition change (trade-at), small test sets (about 70 stocks), 12 main level tests with no multiplicity correction; MIDAS covers exchange venues only.")
    if R["primary"]["match"]["all"]["n_midas_matched"] == 0:
        T.insert(0, "Primary window: no kept stock has MIDAS data; M was NOT TESTED and the statements below about M in the primary window are void.")
    R["interpretation_flags"] = I; R["interpretation_rule_based"] = T
    if first is not None: R["first_run_with_date_parsing_error"] = first
    R["runtime_seconds"] = round(time.time() - t0, 1)

    # ---------- summary ----------
    L = ["POST HOC robustness check (not pre-registered): Idea A classifier with SEC MIDAS public market-structure features.",
         "Plan: scripts/tick_size_pilot/midas/PLAN_POST_HOC.md (Sections 0-6 before any data; Section 7 amendment of 19 Dec 2026 before any data row was read;",
         "Section 8 correction of a date-parsing error, written after a first run's results were seen and before this corrected run).",
         f"Seed {A.SEED}; {N_PERM} permutations (one-sided p); {N_BOOT} stock-level bootstrap draws (95% percentile CI; one-sided p = share of draws <= 0).",
         "M features (stock-level means of daily values): " + "; ".join(f"{f} = {v}" for f, v in R["midas_feature_definitions"].items()), ""]
    rc = R["reproduction_check"]
    L.append(f"Reproduction of the original P and O tiers (results/idea_a_classifier.json): {'REPRODUCED' if rc['reproduced'] else 'FAILED'}; "
             f"{rc['n_floats_compared']} floats and {rc['n_discrete_compared']} discrete values compared; max abs float difference {rc['max_abs_float_diff']:.3g}; "
             f"all floats bit-identical: {rc['all_floats_bit_identical']}.")
    def cov_line(tag, c):
        fc = " ".join(f"{f[2:]}={v:.3f}" for f, v in c["feature_coverage"].items())
        return (f"    {tag:12s} n={c['n_stocks']:3d} matched={c['n_midas_matched']:3d} ({c['stock_match_rate']:.3f}); stock-days {c['matched_days']}/{c['yahoo_days']} "
                f"({c['stock_day_match_rate']:.4f}); all six present={c['n_all_six_present']}; feature coverage: {fc}")
    for w in WINS:
        o = R[w]; mt = o["match"]
        L += ["", f"== {w} {tuple(A.WINDOWS[w])}: stocks kept G2={o['kept']['G2']} G3={o['kept']['G3']} (n={o['n_stocks']}); MIDAS quarters {QUARTERS[w]}; date format by file { {q: v['date_format'] for q, v in o['midas_files']['files'].items()} }"]
        L.append("  MIDAS match and coverage (share of kept stocks with a non-missing stock-level value):")
        L.append(cov_line("all", mt["all"]))
        for g, c in mt["by_group"].items(): L.append(cov_line(g, c))
        for ex, c in mt["by_listing_exchange"].items(): L.append(cov_line("listed " + ex, c))
        for ex, c in mt["by_listing_exchange_and_group"].items(): L.append(cov_line(ex, c))
        L.append(f"    match balance G2 vs G3 (Fisher two-sided p) = {mt['match_balance_fisher_two_sided_p']:.3f}; unmatched symbols: {o['unmatched_symbols'] or 'none'}")
        sd = o["diagnostic_spearman_midas_litvol_vs_yahoo_volume"]; nt = o["midas_data_notes"]
        if sd["n_stocks_computed"]:
            L.append(f"    diagnostic Spearman(MIDAS LitVol, Yahoo volume) per stock: n={sd['n_stocks_computed']}, q25={sd['q25']:.3f}, median={sd['median']:.3f}, q75={sd['q75']:.3f}, min={sd['min']:.3f}, share<0.20={sd['share_below_0.20']:.3f}")
        L.append(f"    data notes: duplicate ticker-dates summed={nt['duplicate_ticker_dates_summed']}; negative-denominator days={nt['negative_denominator_days']}; negative-numerator days={nt['negative_numerator_days']}")
        def tier_lines(src, names, ind="  "):
            for n in names:
                x = src[n]; pm = x["permutation"]
                L.append(f"{ind}{n:8s} model={x['selected']:8s} test AUROC={x['test_auc']:.4f} (val logistic={x['val_auc']['logistic']:.4f}, boosting={x['val_auc']['boosting']:.4f}); "
                         f"permutation p={pm['p_one_sided']:.4f}, null 95% band [{pm['null_q025']:.3f}, {pm['null_q975']:.3f}]; n train/val/test={x['n_train']}/{x['n_val']}/{x['n_test']}")
            for k, d in src["auc_differences"].items():
                L.append(f"{ind}{k}: {d['estimate']:+.4f}, bootstrap 95% CI [{d['ci95'][0]:+.4f}, {d['ci95'][1]:+.4f}], one-sided p = {d['p_one_sided_le0']:.4f}")
        tier_lines(o, ["P", "O", "M", "P_and_M"])
        sn = o["sensitivity_all_six_present"]
        L.append(f"  Sensitivity, stocks with all six M features present: G2={sn['kept']['G2']} G3={sn['kept']['G3']} (n={sn['n_stocks']}; dropped G2={sn['dropped']['G2']} G3={sn['dropped']['G3']}; identical to main sample: {sn['identical_to_main_sample']}); new split from the same seed")
        if "error" in sn: L.append(f"    NOT RUN: {sn['error']}")
        else: tier_lines(sn, ["P", "O", "M"], ind="    ")
    if first is not None:
        L += ["", "FIRST RUN (superseded for primary and placebo; kept for the record; plan Section 8): dates of the 2016 Q2-Q4 files were not parsed, so the placebo window had no MIDAS match",
              "and the primary window used Jan-Apr 2017 MIDAS days only. Numbers from that run:"]
        for w in WINS:
            o = first[w]; a = o["match"]["all"]
            L.append(f"  first run, {w}: MIDAS-matched stocks {a['n_midas_matched']}/{a['n_stocks']}, stock-days {a['matched_days']}/{a['yahoo_days']}")
            for n in ["M", "P_and_M"]:
                x = o[n]; pm = x["permutation"]
                L.append(f"    {n:8s} model={x['selected']:8s} test AUROC={x['test_auc']:.4f}; permutation p={pm['p_one_sided']:.4f}, null 95% band [{pm['null_q025']:.3f}, {pm['null_q975']:.3f}]")
            for k in ["M_minus_P", "O_minus_M", "PM_minus_P"]:
                d = o["auc_differences"][k]
                L.append(f"    {k}: {d['estimate']:+.4f}, bootstrap 95% CI [{d['ci95'][0]:+.4f}, {d['ci95'][1]:+.4f}], one-sided p = {d['p_one_sided_le0']:.4f}")
            sn = o["sensitivity_all_six_present"]
            if "M" in sn:
                L.append(f"    sensitivity (n={sn['n_stocks']}): " + "; ".join(f"{n} {sn[n]['selected']} AUROC={sn[n]['test_auc']:.4f} (p={sn[n]['permutation']['p_one_sided']:.4f})" for n in ["P", "O", "M"]))
                for k, d in sn["auc_differences"].items():
                    L.append(f"      {k}: {d['estimate']:+.4f}, bootstrap 95% CI [{d['ci95'][0]:+.4f}, {d['ci95'][1]:+.4f}], one-sided p = {d['p_one_sided_le0']:.4f}")
            else:
                L.append(f"    sensitivity: not run (n={sn['n_stocks']}): {sn.get('error', '')}")
    L += ["", "Deviations from the plan (all written into the plan's Section 7 before data, except where noted):"] + [f"  - {d}" for d in R["deviations_from_plan"]]
    L += ["", "Interpretation (generated from the numbers by the rules fixed in plan Sections 6 and 7/A10; text written before results were seen):"] + [f"  - {t}" for t in T]
    L.append(f"runtime {R['runtime_seconds']} s")
    if DRY:
        print(f"dry run OK: windows {[w for w in WINS if w in R]}, keys per window {sorted(R['primary'])}, summary lines {len(L)}; no files written")
        return
    (RES / "midas_classifier.json").write_text(json.dumps(R, indent=2, default=JD))
    (RES / "MIDAS_SUMMARY.txt").write_text("\n".join(L) + "\n"); print("\n".join(L))


if __name__ == "__main__":
    main()
