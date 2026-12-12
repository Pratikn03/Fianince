#!/usr/bin/env python3
"""
Address counts, concentration, schedule and reporting numbers for the exploratory GMX v2 leverage study
(17 markets, 10 May - 24 June 2024). Written on 12 December 2026 after a review of the text.

STATUS. Post hoc, exploratory, unregistered; tests no theorem. Descriptive counts only: no new estimate, no p-value, no
selection among specifications. The list below was fixed before the first full run, with the reviewer's figures known.
Every number computed is written to the JSON. Departures after the first run are listed at the end of this docstring.

COMMAND (from the repository root; no arguments, deterministic, no network):
    .venv/bin/python exploratory_dex_shock/gmx_round15_1212.py
Reads exploratory_dex_shock/data and the three saved result files; writes results/gmx_round15_1212.json and nothing else.

DEFINITIONS (loader, windows and cohorts are those of run_full_gmx_study.py)
  raised market        one of the 14 markets of Wave 1 and Wave 2
  post-change window   W1 and W2 for Wave 1, W2 for Wave 2 (the two rollout dates are left out, as in the paper)
  increase             position increase with recorded leverage in [0.1, 150]
  new address          no increase in any of the 17 markets in W0 (10-28 May)
  cohort H, M, L       highest W0 leverage in any market >= 35x, 15-35x, < 15x
  volume               sum of size_delta_usd

DESIGN
A  New addresses in the raised markets after the change: with an increase; with any record; with an increase above 55x.
   Shares of the volume above 55x held by the five largest new addresses (of the new-address volume and of all of it), by
   the largest address and by the ten largest addresses of any kind; cohorts of those ten; number of addresses of each
   cohort behind its share; effective number of addresses (inverse Herfindahl index); cohort shares without the five
   largest new addresses and without the ten largest addresses of any kind. By wave and by market: the new-address share
   and the largest address's share.
B  Like for like: new-address and cohort-H shares of post-change INCREASE volume and of ALL-RECORD volume.
C  Increases above the interface limit written into the scripts, after the scripted change time, by market and above
   tolerances of 0, 1, 2 and 5 percent; addresses; share of the market's increases above 55x; the same with increases
   outside [0.1, 150] dropped (the reviewer's 220) and kept (221).
D  Increases dropped because recorded leverage is outside [0.1, 150]: by reason, side of the change, market, volume.
E  Change times. For every market: first increase above 75x in the manifest, first increase above 51x and above 55x at or
   after the scripted time, and their distance from it. Comparison with the transactions that changed the contract
   parameter MIN_COLLATERAL_FACTOR (constants below). Records between the transaction block and the scripted time, and the
   counts above 50x and 55x before the change when the block of the transaction replaces the scripted time. Largest
   recorded leverage on each side against the maximum implied by the contract parameter.
F  Numbers already saved elsewhere that the revised text prints, with file, JSON path, value and the reviewer's figure.

SCHEDULE CONSTANTS. Read on 12 December 2026 from event logs of the GMX v2 EventEmitter on Arbitrum One
(0xC8ee91A54287DB53897056e12D9819156D3822Fb, eventName "SetUint", baseKey keccak256(abi.encode("MIN_COLLATERAL_FACTOR")))
through the public endpoint https://arb1.arbitrum.io/rpc, over all blocks of the data window (209628452 to 225385985).
These 14 events and one for the GMX/USD market (0.01, at its listing) are the only ones of that key in the window; AAVE,
NEAR and OP have none. The stored values at blocks 209628452, 216272342, 216272343, 219359443, 219359444 and 225385985
(DataStore 0xFD70de6b91282D8017aA4E741e9Ae325CAb992d8, getUint, archive endpoint https://arbitrum.gateway.tenderly.co) are
0.01 before and the values below after, and 0.01 throughout in AAVE, NEAR and OP. SAME_TX lists the position price-impact
parameters that the 7 June transaction also changed, read the same way. The web interface offered half of the contract maximum (gmx-interface, src/domain/synthetics/
markets/utils.ts, getMaxAllowedLeverageByMinCollateralFactor). The contract maximum ignores the open-interest term of the
collateral rule, fees and price impact.

CHANGES AFTER THE FIRST RUN. Two, none of them to a computed number: in block F the standard error by day is read from the
main result file (day bootstrap, the printed one) and not from the checks file (cluster formula by day, 0.00895); and the
constants SAME_TX were added to block E.
"""
import datetime as dt
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gmx_robustness_1212 as rob  # noqa: E402  (data preparation and window definitions; main() is not run)

base = rob.base
MK, WAVE, META = rob.MK, rob.WAVE, rob.META
CAP = {m: META[m]["post_cap"] for m in MK}
TX = {1: {"tx": "0x721e9d66fd615e03d01f0afaddc8937114767939da40496140cd6e00cda0652e", "block": 216272343, "utc": "2024-05-29T14:10:40+00:00"},
      2: {"tx": "0xf443787a3c2b4c2f7d85d701e94dc0b5e7fba934924dfe70f93eed524f606bf2", "block": 219359444, "utc": "2024-06-07T13:12:14+00:00"}}
MCF_BEFORE = 0.01
MCF_AFTER = {**{m: 0.005 for m in ["BTC", "ETH", "BTC_PLUS", "ETH_PLUS", "SOL", "LINK", "DOGE", "BNB", "XRP", "LTC"]},
             "ARB": 0.00667, "AVAX": 0.00833, "ATOM": 0.00833, "UNI": 0.00833}
SAME_TX = {"note": "position price-impact parameters before and after the 7 June transaction; no other of the 17 markets changed them in it",
           "negative_impact_factor": {**{m: [1.5e-10, 1.2e-10] for m in ["BTC", "ETH", "BTC_PLUS", "ETH_PLUS"]}, "LINK": [5e-10, 4e-10], "SOL": [6.5e-11, 2.5e-9]},
           "positive_impact_factor": {**{m: [9e-11, 6e-11] for m in ["BTC", "ETH", "BTC_PLUS", "ETH_PLUS"]}, "LINK": [2.5e-10, 2e-10], "SOL": [3.25e-11, 1.25e-9]},
           "impact_exponent": {"SOL": [2.3, 2.0]}}


def r(x, k=4):
    return None if x is None or not np.isfinite(x) else round(float(x), k)


def iso(t):
    return dt.datetime.fromtimestamp(int(t), dt.UTC).isoformat()


def get(d, path):
    for k in path.split("/"):
        d = d[int(k)] if isinstance(d, list) else d[k]
    return d


def main():
    files = {"FULL": "gmx_v2_full_17market_results.json", "ROB": "gmx_robustness_1212.json", "PILOT": "gmx_v2_empirical_pilot_results.json"}
    saved = {k: json.loads((base.OUT_DIR / v).read_text()) for k, v in files.items()}
    man = json.loads((base.DATA_DIR / "DOWNLOAD_MANIFEST.json").read_text())["markets"]
    df = rob.prep()
    out = {"meta": {"script": "exploratory_dex_shock/gmx_round15_1212.py", "status": "post hoc, exploratory, unregistered; descriptive counts",
                    "records": len(df), "addresses": int(df.account.nunique()), "numpy": np.__version__, "pandas": pd.__version__}}

    # ---------------------------------------------------------------- A, B
    ok = df.valid_lev.notna()
    top = df[(df.window == 0) & ok].groupby("account").valid_lev.max()
    coh = df.account.map(top)
    df["coh"] = np.where(coh.isna(), "new", np.where(coh >= 35, "H", np.where(coh >= 15, "M", "L")))
    post = df[rob.is_post(df) & (df.wave > 0)]
    inc = post[post.valid_lev.notna()]
    hi = inc[inc.valid_lev > 55]
    v = hi.groupby(["account", "coh"]).size_delta_usd.sum().reset_index().sort_values("size_delta_usd", ascending=False)
    V = v.size_delta_usd.sum()
    new = v[v.coh == "new"]
    ten, five = v.head(10), new.head(5)

    def shares(x):
        return {c: r(x[x.coh == c].size_delta_usd.sum() / x.size_delta_usd.sum()) for c in ["H", "M", "L", "new"]}

    def eff(x):
        p = x.size_delta_usd / x.size_delta_usd.sum()
        return r(1 / (p ** 2).sum(), 1)

    n_new_inc = int(inc[inc.coh == "new"].account.nunique())
    A = {"new_addresses_with_increase_in_raised_market": n_new_inc,
         "new_addresses_with_any_record_in_raised_market": int(post[post.coh == "new"].account.nunique()),
         "new_addresses_with_increase_above_55x": len(new),
         "share_of_new_addresses_with_increase_above_55x": r(len(new) / n_new_inc),
         "addresses_with_increase_by_cohort": {c: int(inc[inc.coh == c].account.nunique()) for c in ["H", "M", "L", "new"]},
         "addresses_above_55x_by_cohort": {c: int((v.coh == c).sum()) for c in ["H", "M", "L", "new"]},
         "addresses_above_55x": len(v), "records_above_55x": len(hi), "volume_above_55x_usd": r(V, 0),
         "volume_share_above_55x_by_cohort": shares(v),
         "five_largest_new_share_of_new_volume_above_55x": r(five.size_delta_usd.sum() / new.size_delta_usd.sum()),
         "five_largest_new_share_of_all_volume_above_55x": r(five.size_delta_usd.sum() / V),
         "largest_address_share_of_all_volume_above_55x": r(v.size_delta_usd.iloc[0] / V), "largest_address_cohort": v.coh.iloc[0],
         "five_largest_addresses_share_of_all_volume_above_55x": r(v.head(5).size_delta_usd.sum() / V),
         "ten_largest_addresses_share_of_all_volume_above_55x": r(ten.size_delta_usd.sum() / V),
         "ten_largest_addresses_cohorts": ten.coh.value_counts().to_dict(),
         "ten_largest_addresses_shares": [[c, r(x / V)] for c, x in zip(ten.coh, ten.size_delta_usd)],
         "five_largest_H_share_of_H_volume_above_55x": r(v[v.coh == "H"].head(5).size_delta_usd.sum() / v[v.coh == "H"].size_delta_usd.sum()),
         "effective_number_of_addresses_above_55x": {"all": eff(v), "H": eff(v[v.coh == "H"]), "new": eff(new)},
         "cohort_shares_without_five_largest_new": shares(v[~v.account.isin(five.account)]),
         "cohort_shares_without_ten_largest": shares(v.iloc[10:]),
         "H_share_among_addresses_with_record_without_ten_largest": r(v.iloc[10:].query("coh=='H'").size_delta_usd.sum() / v.iloc[10:].query("coh!='new'").size_delta_usd.sum())}

    def conc(x):
        w = x.groupby("account").size_delta_usd.sum()
        return {"records": len(x), "addresses": int(w.size), "new_share": r(x[x.coh == "new"].size_delta_usd.sum() / w.sum()), "largest_address_share": r(w.max() / w.sum())}
    A["above_55x_by_wave"] = {f"wave{w}": conc(hi[hi.wave == w]) for w in (1, 2)}
    A["above_55x_by_market"] = {m: conc(hi[hi.market == m]) for m in MK if (hi.market == m).any()}
    out["A_new_addresses_and_concentration"] = A
    B = {}
    for k, x in [("increase_volume", inc), ("all_record_volume", post)]:
        t = x.size_delta_usd.sum()
        B[k] = {"volume_usd": r(t, 0), "share_by_cohort": {c: r(x[x.coh == c].size_delta_usd.sum() / t) for c in ["H", "M", "L", "new"]}}
    out["B_like_for_like_raised_markets_after_change"] = B

    # ---------------------------------------------------------------- C
    ai = df[df.type == "increase"]
    aft = ai[~ai.pre & (ai.wave > 0)]
    C = {"note": "after the scripted change time, rollout dates included, as in gmx_robustness_1212.json/1_above_cap_after"}
    cap = aft.market.map(CAP)
    for nme, x, cp in [("all_recorded_leverage", aft, cap), ("leverage_within_0.1_150", aft[aft.valid_lev.notna()], cap[aft.valid_lev.notna()])]:
        C[nme] = {f"more_than_{t}pct_above": {"total": int((x.leverage > cp * (1 + t / 100)).sum()),
                                             "by_market": x[x.leverage > cp * (1 + t / 100)].market.value_counts().reindex(MK).dropna().astype(int).to_dict()} for t in (0, 1, 2, 5)}
    a = aft[(aft.market == "ARB")]
    e = a[a.leverage > 1.02 * 75]
    big = e.account.value_counts()
    pre55 = ai[ai.pre & (ai.wave > 0) & (ai.leverage > 55)]
    C["ARB"] = {"increases_above_76.5x": len(e), "addresses": len(big), "by_largest_address": int(big.iloc[0]), "max_leverage": r(e.leverage.max(), 2),
                "increases_above_55x": int((a.valid_lev > 55).sum()), "share_of_increases_above_55x": r(len(e) / (a.valid_lev > 55).sum()),
                "volume_share_of_increases_above_55x": r(e.size_delta_usd.sum() / a[a.valid_lev > 55].size_delta_usd.sum()),
                "records_of_that_address_above_55x_before_the_change": int((pre55.account == big.index[0]).sum()),
                "address_above_55x_in_ARB_before": int(((pre55.account == big.index[0]) & (pre55.market == "ARB")).sum()), "ARB_above_55x_before": int((pre55.market == "ARB").sum())}
    out["C_above_scripted_limit"] = C

    # ---------------------------------------------------------------- D
    d = ai[ai.valid_lev.isna()]
    out["D_dropped_increases"] = {
        "total": len(d), "of_increases": len(ai), "share_of_increases": r(len(d) / len(ai), 6),
        "leverage_zero": int((d.leverage == 0).sum()), "leverage_between_0_and_0.1": int(((d.leverage > 0) & (d.leverage < .1)).sum()), "leverage_above_150": int((d.leverage > 150).sum()),
        "before_change_or_unchanged_market": int((d.pre | (d.wave == 0)).sum()), "after_change": int((~d.pre & (d.wave > 0)).sum()),
        "above_150_after_change": int((~d.pre & (d.wave > 0) & (d.leverage > 150)).sum()),
        "by_market": d.market.value_counts().reindex(MK).dropna().astype(int).to_dict(), "addresses": int(d.account.nunique()),
        "volume_usd": r(d.size_delta_usd.sum(), 0), "volume_share_of_increases": r(d.size_delta_usd.sum() / ai.size_delta_usd.sum(), 6), "max_leverage": r(d.leverage.max(), 2)}

    # ---------------------------------------------------------------- E
    E = {"scripted_change_times_utc": {"wave1": iso(rob.T_CHANGE[1]), "wave2": iso(rob.T_CHANGE[2])},
         "contract_transactions": {f"wave{w}": {**TX[w], "scripted_minus_transaction_seconds": int(rob.T_CHANGE[w] - dt.datetime.fromisoformat(TX[w]["utc"]).timestamp())} for w in (1, 2)},
         "source": "Arbitrum One event logs of the GMX v2 EventEmitter, key MIN_COLLATERAL_FACTOR; see docstring",
         "other_parameters_changed_by_the_7_June_transaction": SAME_TX}
    bm = {}
    for m in MK:
        x, w = ai[ai.market == m], WAVE[m]
        g = man[m]["first_gt75x_ts"]
        q = {"wave": w, "interface_limit_after": CAP[m], "manifest_first_above_75x_utc": man[m]["first_gt75x_iso"]}
        if w:
            t0 = rob.T_CHANGE[w]
            af = x[x.ts >= t0]
            q["manifest_first_above_75x_in_scripted_minute"] = bool(g is not None and t0 <= g < t0 + 60)
            q["seconds_from_scripted_time_to_first_above"] = {str(t): int(af[af.leverage > t].ts.min() - t0) if (af.leverage > t).any() else None for t in (51, 55, 75)}
            b = TX[w]["block"]
            q["min_collateral_factor"] = [MCF_BEFORE, MCF_AFTER[m]]
            q["contract_maximum_leverage"] = [r(1 / MCF_BEFORE, 1), r(1 / MCF_AFTER[m], 1)]
            q["max_recorded_leverage"] = [r(x[x.block < b].leverage.max(), 2), r(x[x.block >= b].leverage.max(), 2)]
            q["increases_above_contract_maximum"] = [int((x[x.block < b].leverage > 1 / MCF_BEFORE).sum()), int((x[x.block >= b].leverage > 1 / MCF_AFTER[m]).sum())]
        else:
            q["min_collateral_factor"] = [MCF_BEFORE, MCF_BEFORE]
            q["contract_maximum_leverage"] = [100.0, 100.0]
            q["max_recorded_leverage_all_window"] = r(x.leverage.max(), 2)
        bm[m] = q
    E["by_market"] = bm
    gap = {}
    for w in (1, 2):
        x = ai[(ai.wave == w) & (ai.block >= TX[w]["block"]) & (ai.ts < rob.T_CHANGE[w])]
        fi = ai[(ai.wave == w) & (ai.block >= TX[w]["block"]) & (ai.leverage > 51)].sort_values("ts").iloc[0]
        gap[f"wave{w}"] = {"increases": len(x), "above_50x": int((x.leverage > 50).sum()), "above_55x": int((x.leverage > 55).sum()), "max_leverage": r(x.leverage.max(), 2),
                           "first_above_51x_from_transaction_block": {"market": fi.market, "utc": iso(fi.ts), "leverage": r(fi.leverage, 2), "seconds_after_transaction": int(fi.ts - dt.datetime.fromisoformat(TX[w]["utc"]).timestamp())}}
    E["increases_between_transaction_block_and_scripted_time"] = gap
    blk = ai.wave.map({0: 10 ** 12, 1: TX[1]["block"], 2: TX[2]["block"]})
    p1 = ai[(ai.block < blk)]
    p0 = ai[ai.pre]
    E["increases_before_change"] = {k: {"increases": len(x), "above_50x": int((x.leverage > 50).sum()), "above_55x": int((x.leverage > 55).sum()),
                                        "addresses_above_50x": int(x[x.leverage > 50].account.nunique()), "addresses_above_55x": int(x[x.leverage > 55].account.nunique()), "max_leverage": r(x[x.leverage <= 1e9].leverage.max(), 2)}
                                    for k, x in [("by_scripted_time", p0), ("by_transaction_block", p1)]}
    out["E_change_times"] = E

    # ---------------------------------------------------------------- F
    t2, t5, d1 = "test2_within_wallet_ddd/", "test5_oos_horse_race/cross_market_loocv_N17/", "test1_staggered_did_vol_controlled/"
    h, g, p = "3_hourly/POOLED/with_controls/", "5_group_time/", "7_prediction/"
    items = [  # finding, label, file, path, reviewer's printed figure
        ("R3-1", "share of volume above 55x, new addresses", "FULL", t2 + "post_gt55x_decomposition_all_14_treated/NEW_fresh_wallet/share_volume", 0.406),
        ("R3-1", "new addresses above 55x", "FULL", t2 + "post_gt55x_decomposition_all_14_treated/NEW_fresh_wallet/unique_wallets", 407),
        ("R3-1", "share of volume above 55x, cohort H", "FULL", t2 + "post_gt55x_decomposition_all_14_treated/H/share_volume", 0.566),
        ("R3-1", "cohort H addresses above 55x", "FULL", t2 + "post_gt55x_decomposition_all_14_treated/H/unique_wallets", 235),
        ("R3-1", "five largest new addresses, share of new-address volume above 55x", "ROB", "8_addresses/volume_above_T_share_of_addresses_at_or_above_H/T55/share_of_no_record_volume_from_largest_5", 0.703),
        ("R3-1", "largest address, share of volume above 55x", "ROB", "8_addresses/volume_above_T_share_of_addresses_at_or_above_H/T55/largest_address_share", 0.111),
        ("R3-1", "new addresses, share of increase volume", "ROB", "8_addresses/all_post_increase_volume_raised/no_W0_record", 0.271),
        ("R3-1", "new addresses, share of all-record volume", "FULL", t2 + "fresh_wallet_all_volume_share/treated_14_mkts", 0.258),
        ("R3-4", "share above 55x, SE by market", "ROB", h + "sh55/se_market", 0.0195), ("R3-4", "share above 55x, SE by day", "FULL", d1 + "pooled_dosage_vol_controlled/share_gt55x/se_day_boot", 0.0087),
        ("R3-4", "share above 55x, wild bootstrap by market", "ROB", h + "sh55/p_wild_market", None),
        ("R3-4", "p95 leverage, SE by market", "ROB", h + "p95_lev/se_market", 4.51), ("R3-4", "p95 leverage, wild bootstrap by market", "ROB", h + "p95_lev/p_wild_market", None),
        ("R3-4", "mean leverage, SE by market", "ROB", h + "mean_lev/se_market", 1.47), ("R3-4", "mean leverage, wild bootstrap by market", "ROB", h + "mean_lev/p_wild_market", None),
        ("R3-4", "liquidation share, wild bootstrap by market", "ROB", h + "liq_share/p_wild_market", None),
        ("R3-4", "log volume, wild bootstrap by market", "ROB", h + "log_volume/p_wild_market", 0.017), ("R3-4", "log |net flow|, wild bootstrap by market", "ROB", h + "log_abs_net_flow/p_wild_market", 0.057),
        ("R3-4", "log volume, equal weight, contrast", "ROB", g + "log_volume/daily_mean/all14_vs_unchanged/att", 0.68), ("R3-4", "log volume, equal weight, permutation p", "ROB", g + "log_volume/daily_mean/all14_vs_unchanged/p_randomization", 0.059),
        ("R3-4", "log |net flow|, equal weight, contrast", "ROB", g + "log_abs_net_flow/daily_mean/all14_vs_unchanged/att", 0.30), ("R3-4", "log |net flow|, equal weight, permutation p", "ROB", g + "log_abs_net_flow/daily_mean/all14_vs_unchanged/p_randomization", 0.28),
        ("R3-4", "triple difference mean leverage, wild bootstrap by market", "ROB", "8_addresses/triple_difference_samples/baseline/d_mean/p_wild_market", 0.13),
        ("R3-4", "triple difference maximum leverage, wild bootstrap by market", "ROB", "8_addresses/triple_difference_samples/baseline/d_max/p_wild_market", None),
        ("R3-4", "triple difference share above 55x, wild bootstrap by market", "ROB", "8_addresses/triple_difference_samples/baseline/d55/p_wild_market", 0.13),
        ("R3-4", "triple difference mean leverage, permutation p", "ROB", "8_addresses/triple_difference_samples/baseline/d_mean/p_randomization", 0.019),
        ("R3-4", "triple difference share above 55x, permutation p", "ROB", "8_addresses/triple_difference_samples/baseline/d55/p_randomization", 0.0015),
        ("R3-4", "number of permutations", "ROB", "8_addresses/triple_difference_samples/baseline/d55/n_assignments", 680),
        *[("R3-5", f"H{x}: share of later volume above 55x among addresses with a record", "ROB", f"8_addresses/volume_above_T_share_of_addresses_at_or_above_H/T55/H{x}/0", y) for x, y in [(25, 0.9791), (30, None), (35, 0.9525), (40, None), (45, 0.9294)]],
        ("R3-5", "H35: share of all later increase volume among addresses with a record", "ROB", "8_addresses/all_post_increase_volume_raised/H35_share_among_addresses_with_record", 0.558),
        ("R3-5", "H35: share of W0 increase volume in raised markets", "ROB", "8_addresses/all_W0_volume_share_of_H35_in_raised_markets", 0.534),
        ("R3-6", "market-level AUROC, five folds", "ROB", p + "five_fold_wallet/market_level/all_17/auroc", 0.551), ("R3-6", "market-level AUROC within markets, five folds", "ROB", p + "five_fold_wallet/market_level/all_17/auroc_within_market", 0.458),
        ("R3-6", "market-level AUROC within markets, ten 100x markets", "ROB", p + "five_fold_wallet/market_level/raised_to_100x_10/auroc_within_market", 0.458),
        ("R3-6", "market-level AUROC, 14 raised markets", "ROB", p + "five_fold_wallet/market_level/raised_14/auroc", 0.517),
        ("R3-6", "market-level AUROC, each market held out", "ROB", p + "leave_one_market_out/market_level/plain/all_17/auroc", 0.476), ("R3-6", "the same, 14 raised markets", "ROB", p + "leave_one_market_out/market_level/plain/raised_14/auroc", 0.455),
        ("R3-6", "the same, within markets", "ROB", p + "leave_one_market_out/market_level/plain/all_17/auroc_within_market", 0.5),
        ("R3-6", "market-level AUROC, smallest of 20 fold seeds", "ROB", p + "twenty_fold_seeds_auroc_range/market_level/0", None), ("R3-6", "market-level AUROC, largest of 20 fold seeds", "ROB", p + "twenty_fold_seeds_auroc_range/market_level/1", None),
        *[("R3-7", f"R2 leave-one-out, {y}, {m}", "FULL", f"{t5}{y}/{m}/r2_oos", z) for y, zs in [("d_p95_lev", (0.978, 0.972, 0.975, None)), ("d_mean_lev", (0.548, 0.455, 0.452, None)), ("post_gt55x", (0.394, 0.331, 0.392, None))]
          for m, z in zip(["dosage_only", "price_only_plus_dosage", "wallet_tagged_H_plus_dosage", "wallet_tagged_45x_plus_dosage"], zs)],
        ("R3-8", "first stage, |basis| coefficient (bps)", "PILOT", "test1_staggered_did/did_pooled_staggered/abs_basis_bps/beta", 5.56), ("R3-8", "first stage, interval low", "PILOT", "test1_staggered_did/did_pooled_staggered/abs_basis_bps/ci95/0", 3.09),
        ("R3-8", "first stage, interval high", "PILOT", "test1_staggered_did/did_pooled_staggered/abs_basis_bps/ci95/1", 7.92), ("R3-8", "first stage, split check (bps)", "PILOT", "test1_staggered_did/pretrend_placebo_W0/abs_basis_bps/beta", -8.78),
        ("R3-8", "first stage, split check p", "PILOT", "test1_staggered_did/pretrend_placebo_W0/abs_basis_bps/p_two_sided", 0.0), ("R3-8", "17 markets, |basis| coefficient (bps)", "FULL", d1 + "pooled_dosage_vol_controlled/abs_basis_bps/beta", -0.84),
        ("R3-9", "increases dropped, leverage outside [0.1, 150]", "ROB", "1_support/increases_outside_0.1_150", 35),
        *[("R3-9", f"increases more than 2 percent above the scripted limit, {m}", "ROB", f"1_above_cap_after/{m}/records", z) for m, z in [("BTC", 24), ("ETH", 17), ("SOL", 115), ("LINK", 3), ("ARB", 59), ("AVAX", 1), ("UNI", 2)]],
        ("R3-9", "ARB, by the largest address", "ROB", "1_above_cap_after/ARB/largest_address", 57), ("R3-9", "ARB, largest leverage", "ROB", "1_above_cap_after/ARB/max_leverage", 99.75),
        ("R3-13", "split check p, log |net flow|", "FULL", d1 + "pretrend_placebo_W0_vol_controlled/log_abs_net_flow/p_two_sided", 0.054),
        ("R3-13", "return coefficient, 5-minute ETH after the change", "PILOT", "test3_highfreq_rules/markets/ETH/5min/W12_post/cohort_fits/Aggregate/ret_rule/w", 0.290), ("R3-13", "its t", "PILOT", "test3_highfreq_rules/markets/ETH/5min/W12_post/cohort_fits/Aggregate/ret_rule/w_t", 2.32),
        ("R3-13", "return coefficient, 15-minute ETH after the change", "PILOT", "test3_highfreq_rules/markets/ETH/15min/W12_post/cohort_fits/Aggregate/ret_rule/w", 0.597), ("R3-13", "its t", "PILOT", "test3_highfreq_rules/markets/ETH/15min/W12_post/cohort_fits/Aggregate/ret_rule/w_t", 2.6)]
    F = []
    for f, lab, k, path, z in items:
        val = get(saved[k], path)
        dp = len(str(z).split(".")[1]) if isinstance(z, float) else 0
        F.append({"finding": f, "label": lab, "file": files[k], "path": path, "value": val, "reviewer": z, "agrees": None if z is None else bool(abs(val - z) <= 0.5001 * 10 ** -dp)})
    out["F_saved_elsewhere"] = F
    fits = {f"{s}_{b}_{w}": [q["w"], q["w_t"]] for s in ["BTC", "ETH"] for b in ["5min", "15min"] for w in ["W0_pre", "W12_post"]
            for q in [saved["PILOT"]["test3_highfreq_rules"]["markets"][s][b][w]["cohort_fits"]["Aggregate"]["ret_rule"]]}
    out["F_return_coefficients_aggregate_flow_5_and_15_minutes"] = fits
    path = base.OUT_DIR / "gmx_round15_1212.json"
    path.write_text(json.dumps(out, indent=1, allow_nan=False) + "\n")
    print(json.dumps({k: x for k, x in out.items() if k != "F_saved_elsewhere"}, indent=1))
    for q in F:
        print(q["finding"], q["label"], q["value"], q["reviewer"], q["agrees"])
    print("wrote", path, rob.sha(path))


if __name__ == "__main__":
    main()
