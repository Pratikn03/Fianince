#!/usr/bin/env python3
"""POST HOC calibration (19 Dec 2026; not registered): how large is the benchmark's kink g-bar in basis
points, and how does that compare with spreads and access fees? Uses only data already in the
repository: the FINRA/CHX Appendix B.I stock-day panel (data/tick_size_pilot/panel) and the cached
Yahoo daily bars of the Tick Size Pilot G2/G3 stocks (data/tick_size_pilot/yahoo_daily, tag 2016_17).
No download. Writes results/posthoc_robustness/calib_gbar_bps.json.

Assumptions (all stated in README):
 A1 FINRA eff_spread and realized_sprd are full (two-sided) spreads in dollars per share, Rule 605
    convention (2 x |price - midpoint|; realized measured against a later midpoint). FINRA publishes no
    field layout on the pilot pages, so this is a reading, not a verified definition. Half-spreads = /2.
 A2 Price impact (half) = (eff_spread - realized_sprd)/2 under A1.
 A3 bps conversion uses the same stock-day Yahoo close (unadjusted 'Close').
 A4 Benchmark-to-market mapping: g-bar in benchmark price units divided by the benchmark's one-period
    return SD gives g-bar in "one-period return SDs per unit traded"; multiplying by a stock's one-period
    return SD in bps gives bps. The one-period SD is daily close-to-close SD / sqrt(periods per day)
    (i.i.d. scaling), for periods of 1 day, 30 min (13/day), 5 min (78/day) and 1 min (390/day).
 A5 Access-fee caps: $0.003/share (Rule 610(c) as adopted in 2005, in force during the pilot) and
    $0.001/share (2024 amendment, compliance first business day of November 2025), SEC Release 34-101070.
"""
import json, os
from pathlib import Path
import numpy as np, pandas as pd

ROOT = Path(os.environ.get("POSTHOC_ROOT", Path(__file__).resolve().parents[2]))  # replication package root (read only)
V = ROOT
HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("POSTHOC_OUT", ROOT / "results" / "posthoc_robustness"))
PANEL = V / "data" / "tick_size_pilot" / "panel"
YC = V / "data" / "tick_size_pilot" / "yahoo_daily"


def load(months):
    fr = [pd.read_csv(PANEL / f"stock_day_{m}.csv.gz", dtype={"Date": str, "Symbol": str, "label": str}) for m in months]
    d = pd.concat(fr, ignore_index=True); d["Date"] = pd.to_datetime(d.Date, format="%Y%m%d"); return d


def q(x):
    x = np.asarray(x, float); x = x[np.isfinite(x)]
    return {"n": int(len(x)), "p10": float(np.quantile(x, .10)), "p25": float(np.quantile(x, .25)), "median": float(np.median(x)),
            "p75": float(np.quantile(x, .75)), "p90": float(np.quantile(x, .90)), "mean": float(x.mean())}


def main():
    bench1 = json.loads((OUT / "posthoc_benchmark.json").read_text())
    sw = bench1["gross_l1_tau_sweep_gradient"]["0.45"]
    stage2 = OUT / "posthoc_benchmark_stage2.json"
    # benchmark quantities at tau_lin = 0.45 (gross L1), post window, P_A path
    sd_dp = sw["post_sd_dp_PA_mean"]
    B = {"tau_lin": 0.45, "gbar_clip_mean": sw["gbar_clip_post_PA_mean"], "gbar_clip_seed_max": sw["gbar_clip_post_PA_max"],
         "gbar_raw_mean": sw["gbar_raw_post_PA_mean"], "worst_batch_ratio": sw["max_batch_ratio_PB_max"], "post_sd_dp": sd_dp}
    B["in_return_sds"] = {k: B[k] / sd_dp for k in ["tau_lin", "gbar_clip_mean", "gbar_clip_seed_max", "gbar_raw_mean", "worst_batch_ratio"]}

    R = {"note": "POST HOC calibration; assumptions A1-A5 in the script docstring and README", "benchmark": B, "windows": {}}
    for wname, months, s, e in [("pre_pilot_Apr_Sep_2016", [f"2016{m:02d}" for m in range(4, 10)], "2016-04-01", "2016-09-30"),
                                ("pilot_Nov2016_Apr2017", ["201611", "201612", "201701", "201702", "201703", "201704"], "2016-11-01", "2017-04-30")]:
        pan = load(months); pan = pan[(pan.Date >= s) & (pan.Date <= e)]
        rows = []
        syms = sorted({p.name.rsplit("_", 2)[0] for p in YC.glob("*_2016_17.csv")})
        for sym in syms:
            y = pd.read_csv(YC / f"{sym}_2016_17.csv", parse_dates=["Date"]) if (YC / f"{sym}_2016_17.csv").stat().st_size > 40 else pd.DataFrame()
            if y.empty or "Close" not in y: continue
            y = y[(y.Date >= s) & (y.Date <= e) & (y.Close > 0)].sort_values("Date")
            p = pan[pan.Symbol == sym]
            m = pd.merge(p, y[["Date", "Close"]], on="Date")
            if len(m) < 60 or len(y) < 60: continue
            r = np.log(y.Close).diff().dropna()
            px = m.Close
            rows.append({"Symbol": sym, "label": m.label.iloc[-1], "median_close": float(px.median()),
                         "half_quoted_bps": float(np.nanmedian(0.5 * m.quoted_spread / px * 1e4)),
                         "half_eff_bps": float(np.nanmedian(0.5 * m.eff_spread / px * 1e4)),
                         "half_realized_bps": float(np.nanmedian(0.5 * m.realized_sprd / px * 1e4)),
                         "half_price_impact_bps": float(np.nanmedian(0.5 * (m.eff_spread - m.realized_sprd) / px * 1e4)),
                         "fee_cap_30mils_bps": float(np.median(0.003 / px * 1e4)), "fee_cap_10mils_bps": float(np.median(0.001 / px * 1e4)),
                         "daily_ret_sd_bps": float(r.std() * 1e4)})
        df = pd.DataFrame(rows)
        W = {"n_stocks": int(len(df)), "labels": df.label.value_counts().to_dict()}
        for c in ["median_close", "half_quoted_bps", "half_eff_bps", "half_realized_bps", "half_price_impact_bps",
                  "fee_cap_30mils_bps", "fee_cap_10mils_bps", "daily_ret_sd_bps"]:
            W[c] = q(df[c])
        # implied g-bar in bps per stock, for each period assumption, then cross-stock quantiles
        W["implied_bps"] = {}
        for per, n in [("1day", 1), ("30min", 13), ("5min", 78), ("1min", 390)]:
            sd_per = df.daily_ret_sd_bps / np.sqrt(n)
            W["implied_bps"][per] = {}
            for k, v in B["in_return_sds"].items():
                g = v * sd_per
                W["implied_bps"][per][k] = q(g)
                W["implied_bps"][per][k]["share_stocks_above_half_quoted"] = float(np.mean(g > df.half_quoted_bps))
                W["implied_bps"][per][k]["share_stocks_above_fee_cap_30mils"] = float(np.mean(g > df.fee_cap_30mils_bps))
                W["implied_bps"][per][k]["median_ratio_to_fee_cap_30mils"] = float(np.median(g / df.fee_cap_30mils_bps))
                W["implied_bps"][per][k]["median_ratio_to_half_quoted"] = float(np.median(g / df.half_quoted_bps))
        R["windows"][wname] = W
        print(wname, W["n_stocks"], {c: round(W[c]["median"], 2) for c in W if isinstance(W.get(c), dict) and "median" in W[c]})
        for per in W["implied_bps"]:
            print("  ", per, {k: round(v["median"], 2) for k, v in W["implied_bps"][per].items()},
                  "share>halfq", round(W["implied_bps"][per]["gbar_clip_mean"]["share_stocks_above_half_quoted"], 3))
    (OUT / "calib_gbar_bps.json").write_text(json.dumps(R, indent=1) + "\n")


if __name__ == "__main__":
    main()
