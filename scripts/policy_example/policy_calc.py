"""Worked fee-design calculation with published Indian figures. An illustration, not evidence and not advice.
usage: python policy_calc.py            prints every number used in the text
       python policy_calc.py NSEDIR     also recounts the class contracts from the exchange's daily files (NSEDIR/pv/YYYYMMDD.csv)
All inputs are listed here; nothing below this block is typed in by hand."""
import csv
import glob
import os
import sys

import numpy as np

# ---- published inputs -------------------------------------------------------------------------------------------------
TAX_OLD, TAX_NEW = 2.0, 5.0        # bp of price, on the SALE of a future: to 31 Mar 2026, from 1 Apr 2026. NSE/FATAX/73524, 31 Mar 2026
LOT = 65                           # units per NIFTY 50 contract. NSE/FAOP/70616, 3 Oct 2025 (all monthly contracts from the Jan 2026 expiry)
NIFTY = 22679.40                   # NIFTY 50 close, 1 Apr 2026. NSE file ind_close_all_01042026.csv
PROFIT = {"Proprietary": 5.8, "Foreign": 6.6}      # FY2023-24 gross FUTURES profit, Rs '000 crore, NSE. SEBI study of 23 Sep 2024, Chart 2
PROFIT_ALL = {"Proprietary": 33.0, "Foreign": 28.0}  # same, futures and options. SEBI press release PR 22/2024
ROUND = 0.05                       # half a unit in the last printed digit of Chart 2
# FY2023-24 futures traded at NSE, one-sided contracts and turnover in Rs crore. SEBI Bulletin, April 2024, annexure Table 35
FUT = {"index": (85826189, 7417117), "stock": (325399952, 25546966)}
# FY2023-24 contracts bought plus sold by class (index futures, stock futures, all options), summed over the exchange's daily files
# fao_participant_vol_DDMMYYYY.csv: 243 of the 246 trading days (no class file for the other three)
SIDES = {"Proprietary": (58115263, 231754434, 113259685802), "Foreign": (23806702, 157941516, 11140667810)}
SIDES_TOTAL = (170883896, 647998518)
# ---- assumptions ------------------------------------------------------------------------------------------------------
MULT = (1, 2, 5)                   # best strategy's unit profit as a multiple of the class average
CELLS = (1, 10, 100, 1000)         # (other strategies in the firm) x (periods netted in one bill)
ASSESS = (2, 5, 10)                # total assessment as a multiple of the tax evaded
AUDIT = 0.01                       # audit probability at which the needed fine is quoted
VALUE_ERR = 0.20                   # error allowed in a class's average contract value
CR, BP = 1e7, 1e-4                 # rupees in a crore; one basis point


def atom(n):
    """P(sum of n independent steps = 0), each step -1, 0 or +1 lot with probability 1/3"""
    p = np.array([1.0])
    for _ in range(n):
        p = np.convolve(p, np.ones(3) / 3)
    return p[n]


def recount(d):
    tot = {k: np.zeros(3) for k in ("PRO", "FII", "TOTAL")}
    rows_by_day = {}
    for f in sorted(glob.glob(os.path.join(d, "pv", "*.csv"))):
        s = os.path.basename(f)[:8]
        if not "20230401" <= s <= "20240331":
            continue
        with open(f, encoding="latin-1") as fh:
            rows = list(csv.reader(fh))
        i = next(j for j, r in enumerate(rows) if r and r[0].strip().upper().replace("_", " ") == "CLIENT TYPE")
        h, day = [x.strip() for x in rows[i]], {}
        for r in rows[i + 1:]:
            if r and r[0].strip().upper() in tot:
                v = {k: float(x.replace(",", "") or 0) for k, x in zip(h[1:], r[1:]) if k}
                day[r[0].strip().upper()] = np.array([v["Future Index Long"] + v["Future Index Short"],
                    v["Future Stock Long"] + v["Future Stock Short"],
                    sum(x for k, x in v.items() if k.startswith("Option"))])
        rows_by_day[s] = day
    for s, day in rows_by_day.items():
        for k in tot:
            tot[k] += day[k]
    print("recount over", len(rows_by_day), "files (no short session removed):", {k: [int(x) for x in v] for k, v in tot.items()})


def main():
    lock_old, lock_new = TAX_OLD / 2, TAX_NEW / 2
    value = LOT * NIFTY
    print("1. WHAT THE TAX LOCKS (per unit traded, signals with mean zero)")
    print(f"   NIFTY contract value Rs {value:,.0f}")
    for t, k in ((TAX_OLD, lock_old), (TAX_NEW, lock_new)):
        print(f"   tax {t:.0f} bp on the sale = Rs {value*t*BP:,.0f}; locks unit profit up to {k:.1f} bp = Rs {value*k*BP:,.0f} per contract traded")
    print("   sell-only signals: locked up to", TAX_NEW, "bp; buy-only signals: 0 bp, so the symmetric ceiling under (R) is 0")
    iv, sv = (FUT[k][1] * CR / FUT[k][0] for k in ("index", "stock"))
    print(f"\n2. CLASS AVERAGES, FY2023-24\n   average contract value: index Rs {iv:,.0f}, stock Rs {sv:,.0f}")
    two = 2 * (FUT["index"][0] + FUT["stock"][0])
    print(f"   class files cover {sum(SIDES_TOTAL)/two:.2%} of the futures volume in the Bulletin")
    for c, prof in PROFIT.items():
        a, b, o = SIDES[c]
        notional, rs = a * iv + b * sv, prof * 1e3 * CR
        bp = rs / notional / BP
        lo, hi = ((prof + s * ROUND) * 1e3 * CR / notional / BP for s in (-1, 1))
        print(f"   {c}: {(a+b)/1e6:.1f} million contracts bought or sold, value Rs {notional/1e12:.1f} trillion")
        print(f"      futures profit per contract Rs {rs/(a+b):,.0f} = {bp:.2f} bp (rounding of profit alone {lo:.2f} to {hi:.2f})")
        print(f"      contract value {VALUE_ERR:.0%} higher or lower: {bp/(1+VALUE_ERR):.2f} to {bp/(1-VALUE_ERR):.2f} bp")
        print(f"      pooled with options: Rs {PROFIT_ALL[c]*1e3*CR/(a+b+o):.1f} per contract; futures are {(a+b)/(a+b+o):.2%} of its contracts")
        print("      ceiling = multiple x average -> bp on every trade / bp on sales only: "
              + "; ".join(f"{m}x {m*bp:.1f}/{2*m*bp:.1f}" for m in MULT))
    print(f"\n3. NETTING (one-lot steps -1,0,+1 with equal probability; tax {TAX_NEW:.0f} bp)")
    for n in CELLS:
        p = atom(n)
        print(f"   M x B = {n}: atom {p:.4f} (limit formula {1/np.sqrt(2*np.pi*n*2/3):.4f}); lock {lock_new*p:.3f} bp = Rs {value*lock_new*p*BP:,.1f};"
              f" sale tax needed to lock {lock_new:.1f} bp: {TAX_NEW/p:.0f} bp")
    print("\n4. AUDIT AGAINST MERGING")
    print("   total assessment m x tax evaded -> audit probability 1/m:", {m: f"{1/m:.0%}" for m in ASSESS})
    fine = lock_new / AUDIT
    print(f"   at audit probability {AUDIT:.0%}: fine {fine:.0f} bp = Rs {value*fine*BP:,.0f} per NIFTY contract; worst case {2*fine:.0f} bp = Rs {2*value*fine*BP:,.0f}")
    print(f"\n5. TWO RATES\n   sale rates {TAX_OLD:.0f} and {TAX_NEW:.0f} bp; spacing {TAX_NEW-TAX_OLD:.0f} bp; the buy rate is 0 at both")


if __name__ == "__main__":
    main()
    if len(sys.argv) > 1:
        recount(sys.argv[1])
