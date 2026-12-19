#!/usr/bin/env python3
"""Collapse FINRA/CHX Appendix B.I monthly files to a stock-day panel (regular session only).

Outcomes per stock-day (FINRA-reported trading centers and CHX only; not exchange-wide):
  quoted_spread  order-count-weighted mean of WA_NBBO_Spd (NBBO spread at order receipt, $)
  depth          order-count-weighted mean of Same_Sd_Qt_Sz (same-side NBBO size at receipt, shares)
  eff_spread     executed-share-weighted mean of WA_Eff_Spd over market and marketable limit orders
                 (Order_Type 10 and 11), $
  realized_sprd  executed-share-weighted mean of WARS_Ex_TC over the same orders, $ (field-name reading;
                 FINRA publishes no layout on the TSP pages)
  ex_shares      shares executed at the reporting trading centers (sum of Orders_Ex_TC), all order types
  n_orders       orders received (sum of Order_Count), all order types
  label          Test_Group reported that day (C, G1, G2, G3)
Output: data/tick_size_pilot/panel/stock_day_YYYYMM.csv.gz
"""
import gzip, sys, time
from pathlib import Path
import numpy as np, pandas as pd

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "data" / "tick_size_pilot" / "raw"
OUT = ROOT / "data" / "tick_size_pilot" / "panel"; OUT.mkdir(parents=True, exist_ok=True)
COLS = ["F", "Date", "Symbol", "Test_Group", "Order_Type", "Trdng_Session", "Order_Count", "Orders_Ex_TC",
        "WARS_Ex_TC", "WA_NBBO_Spd", "WA_Eff_Spd", "Same_Sd_Qt_Sz"]
NUM = ["Order_Count", "Orders_Ex_TC", "WARS_Ex_TC", "WA_NBBO_Spd", "WA_Eff_Spd", "Same_Sd_Qt_Sz"]

def process(path: Path):
    ym = path.name.split("_")[-1][:6]
    out = OUT / f"stock_day_{ym}.csv.gz"
    if out.exists():
        return ym, "cached"
    t0 = time.time(); acc = []; labels = []; n_rows = 0
    reader = pd.read_csv(path, sep="|", skiprows=1, usecols=lambda c: c in COLS, dtype=str,
                         chunksize=2_000_000, compression="gzip")
    for ch in reader:
        ch = ch[(ch["F"] == "D") & (ch["Trdng_Session"] == "R")]
        n_rows += len(ch)
        for c in NUM:
            ch[c] = pd.to_numeric(ch[c], errors="coerce")
        ch["Order_Type"] = pd.to_numeric(ch["Order_Type"], errors="coerce")
        oc = ch["Order_Count"].fillna(0); ex = ch["Orders_Ex_TC"].fillna(0)
        mk = ch["Order_Type"].isin([10, 11])
        q_ok = ch["WA_NBBO_Spd"].notna() & (oc > 0)
        d_ok = ch["Same_Sd_Qt_Sz"].notna() & (oc > 0)
        e_ok = mk & ch["WA_Eff_Spd"].notna() & (ex > 0)
        r_ok = mk & ch["WARS_Ex_TC"].notna() & (ex > 0)
        g = pd.DataFrame({
            "Date": ch["Date"], "Symbol": ch["Symbol"],
            "n_orders": oc, "ex_shares": ex,
            "q_num": np.where(q_ok, ch["WA_NBBO_Spd"] * oc, 0.0), "q_den": np.where(q_ok, oc, 0.0),
            "d_num": np.where(d_ok, ch["Same_Sd_Qt_Sz"] * oc, 0.0), "d_den": np.where(d_ok, oc, 0.0),
            "e_num": np.where(e_ok, ch["WA_Eff_Spd"] * ex, 0.0), "e_den": np.where(e_ok, ex, 0.0),
            "r_num": np.where(r_ok, ch["WARS_Ex_TC"] * ex, 0.0), "r_den": np.where(r_ok, ex, 0.0),
        }).groupby(["Date", "Symbol"]).sum()
        acc.append(g)
        labels.append(ch.groupby(["Date", "Symbol"])["Test_Group"].agg(lambda s: "|".join(sorted(set(s.dropna())))))
    tot = pd.concat(acc).groupby(level=[0, 1]).sum()
    lab = pd.concat(labels).groupby(level=[0, 1]).agg(lambda s: "|".join(sorted(set("|".join(s).split("|")))))
    df = tot.join(lab.rename("label")).reset_index()
    df["quoted_spread"] = df.q_num / df.q_den.replace(0, np.nan)
    df["depth"] = df.d_num / df.d_den.replace(0, np.nan)
    df["eff_spread"] = df.e_num / df.e_den.replace(0, np.nan)
    df["realized_sprd"] = df.r_num / df.r_den.replace(0, np.nan)
    df = df[["Date", "Symbol", "label", "n_orders", "ex_shares", "quoted_spread", "depth", "eff_spread", "realized_sprd"]]
    df.to_csv(out, index=False, compression="gzip")
    return ym, f"{len(df)} stock-days from {n_rows} regular-session rows in {time.time()-t0:.0f}s"

if __name__ == "__main__":
    files = sorted(RAW.glob("FINRA_CHX_MKTQUALITYSTATS_*.dat.gzip"))
    for f in files:
        print(*process(f), flush=True)
