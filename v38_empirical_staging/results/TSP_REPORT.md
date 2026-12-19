# Tick Size Pilot DiD: FINRA/CHX Appendix B.I (run 18 Dec 2026)

Report only; the paper TeX is untouched. Scripts: `scripts/tick_size_pilot/` (download_tsp.py, build_panel_tsp.py, tsp_did.py, tsp_did_heterogeneity.py). Results: `results/tsp_did.json`, `results/tsp_did_heterogeneity.json`.

## Phase 1 findings (schema and coverage)
- FINRA's TSP pages list monthly Appendix B.I (market quality, 350–640 MB/month gz) and B.II (order-level market/marketable-limit data, 2–5 GB/month gz) files for **FINRA-reported trading centers plus the Chicago Stock Exchange only** (`FINRA_CHX_*`), Apr 2016–Mar 2019 (36 months, all present). NYSE, Nasdaq, Cboe and IEX published their own Appendix B files elsewhere; they are not included here. The SEC data-resources page refused automated access (HTTP 403) and was not read.
- `TSPilotSecurities.txt` is now empty (end-of-file marker dated 2019-04-01). `TSPilotChanges.txt` has 7,142 change records (Sept 2016 onward), not the initial assignment.
- B.I carries the stock's `Test_Group` per day, so assignment comes from FINRA's own historical labels. Labels show *current* status: test stocks read `C` until their phase-in date (10 Oct–31 Oct 2016, staggered; a handful later). Pre-pilot months label all 3,078 covered stocks `C`, so the pre-period sample is restricted to stocks assigned by end-October 2016.
- Outcomes available per stock-day (regular session): NBBO quoted spread at order receipt ($), effective spread ($), `WARS_Ex_TC` (read as realized spread; FINRA posts no field layout on these pages), same-side NBBO depth at receipt, executed shares and orders received at the reporting centers. **Not available:** intraday volatility, dollar volume, off-exchange/dark share of total volume (no exchange totals in these files).

## Sample

| Group | Assigned (end Oct 2016) | With pre data | With post data | Last seen before Apr 2017 | Stock-days (turn-on sample) |
|---|---:|---:|---:|---:|---:|
| C | 1202 | 1199 | 1192 | 57 | 294,495 |
| G1 | 401 | 397 | 400 | 16 | 97,760 |
| G2 | 399 | 396 | 396 | 15 | 97,752 |
| G3 | 395 | 393 | 395 | 9 | 97,307 |

Turn-off sample (assignment = modal label Apr–Sep 2018): C: 1106 stocks (1068 with post data), 265,970 stock-days; G1: 351 stocks (340 with post data), 85,003 stock-days; G2: 346 stocks (326 with post data), 82,311 stock-days; G3: 337 stocks (324 with post data), 81,195 stock-days. All post-turn-off rows are labelled C.

**Attrition.** The assignment is fixed from FINRA's historical labels and delisted stocks stay in the panel until they stop trading, so there is no survivorship *selection*; there is attrition from delistings (97 assigned stocks stop before Apr 2017; the 2018 assignment has 2,140 stocks versus 2,397 in 2016).

## Results (TWFE, stock + day FE, CGM two-way clustered SE; G_k vs Control)

### (a) Turn-on: Apr–Sep 2016 vs Nov 2016–Apr 2017 (Oct 2016 phase-in dropped), levels in $

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| quoted_spread | -0.0114 (0.0061) 0.0630 | -0.0069 (0.0051) 0.1744 | -0.0149 (0.0053) 0.0052 |
| eff_spread | +0.0058 (0.0037) 0.1179 | +0.0107 (0.0035) 0.0022 | -0.0120 (0.0037) 0.0013 |
| realized_sprd | -0.0006 (0.0029) 0.8367 | +0.0066 (0.0027) 0.0131 | -0.0097 (0.0027) 0.0003 |
| log_depth | +0.7944 (0.0312) 0.0000 | +0.7671 (0.0293) 0.0000 | +0.9094 (0.0338) 0.0000 |
| log_ex_shares | +0.0667 (0.0317) 0.0362 | +0.0638 (0.0333) 0.0566 | -0.3794 (0.0334) 0.0000 |
| log_orders | -0.3113 (0.0333) 0.0000 | -0.3039 (0.0351) 0.0000 | -0.8926 (0.0388) 0.0000 |

### (a') Turn-on, log spreads (added after seeing (a))

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| log_quoted_spread | +0.2144 (0.0275) 0.0000 | +0.2233 (0.0257) 0.0000 | +0.2047 (0.0262) 0.0000 |
| log_eff_spread | +0.3946 (0.0255) 0.0000 | +0.3845 (0.0246) 0.0000 | -0.1270 (0.0269) 0.0000 |

### (a'') Turn-on by baseline spread — pre-pilot median quoted spread < $0.05 (tick binds); stocks C/G1/G2/G3 = 317/100/101/122

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| quoted_spread | +0.0273 (0.0013) 0.0000 | +0.0268 (0.0013) 0.0000 | +0.0246 (0.0011) 0.0000 |
| log_quoted_spread | +0.8344 (0.0470) 0.0000 | +0.8034 (0.0449) 0.0000 | +0.7464 (0.0361) 0.0000 |
| eff_spread | +0.0209 (0.0008) 0.0000 | +0.0202 (0.0007) 0.0000 | +0.0046 (0.0007) 0.0000 |
| log_eff_spread | +0.9027 (0.0368) 0.0000 | +0.8741 (0.0344) 0.0000 | +0.1894 (0.0388) 0.0000 |
| log_depth | +1.1320 (0.0685) 0.0000 | +1.1615 (0.0617) 0.0000 | +1.4104 (0.0576) 0.0000 |
| log_ex_shares | +0.0484 (0.0544) 0.3743 | +0.0128 (0.0536) 0.8120 | -0.3633 (0.0553) 0.0000 |

### (a'') Turn-on by baseline spread — pre-pilot median quoted spread ≥ $0.05; stocks C/G1/G2/G3 = 885/301/298/273

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| quoted_spread | -0.0260 (0.0083) 0.0020 | -0.0199 (0.0069) 0.0042 | -0.0322 (0.0081) 0.0001 |
| log_quoted_spread | +0.0032 (0.0243) 0.8958 | +0.0258 (0.0224) 0.2506 | -0.0380 (0.0239) 0.1133 |
| eff_spread | -0.0001 (0.0053) 0.9799 | +0.0069 (0.0049) 0.1637 | -0.0190 (0.0060) 0.0018 |
| log_eff_spread | +0.2156 (0.0255) 0.0000 | +0.2098 (0.0245) 0.0000 | -0.2794 (0.0310) 0.0000 |
| log_depth | +0.6790 (0.0311) 0.0000 | +0.6361 (0.0295) 0.0000 | +0.6786 (0.0325) 0.0000 |
| log_ex_shares | +0.0715 (0.0381) 0.0617 | +0.0801 (0.0407) 0.0505 | -0.3859 (0.0415) 0.0000 |

### (b) Turn-off: Apr–28 Sep 2018 vs Oct 2018–Mar 2019

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| quoted_spread | +0.0153 (0.0068) 0.0251 | +0.0314 (0.0071) 0.0000 | +0.0157 (0.0069) 0.0235 |
| eff_spread | +0.0020 (0.0039) 0.6093 | +0.0137 (0.0046) 0.0029 | +0.0260 (0.0045) 0.0000 |
| realized_sprd | +0.0018 (0.0031) 0.5647 | +0.0091 (0.0034) 0.0072 | +0.0177 (0.0033) 0.0000 |
| log_depth | -0.7256 (0.0287) 0.0000 | -0.7115 (0.0285) 0.0000 | -0.7940 (0.0297) 0.0000 |
| log_ex_shares | -0.0492 (0.0308) 0.1117 | -0.1190 (0.0290) 0.0001 | +0.3918 (0.0292) 0.0000 |
| log_orders | +0.1495 (0.0276) 0.0000 | +0.0945 (0.0294) 0.0015 | +0.7338 (0.0301) 0.0000 |

### (b') Turn-off, log spreads

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| log_quoted_spread | -0.2149 (0.0342) 0.0000 | -0.1487 (0.0343) 0.0000 | -0.1896 (0.0342) 0.0000 |
| log_eff_spread | -0.2842 (0.0319) 0.0000 | -0.1520 (0.0330) 0.0000 | +0.3130 (0.0320) 0.0000 |

### (c) Placebo: pre-pilot only, fake post from 1 Jul 2016

| Outcome | G1 β (SE) p | G2 β (SE) p | G3 β (SE) p |
|---|---|---|---|
| quoted_spread | -0.0018 (0.0038) 0.6309 | +0.0040 (0.0036) 0.2662 | -0.0040 (0.0036) 0.2746 |
| eff_spread | +0.0005 (0.0022) 0.8317 | +0.0030 (0.0023) 0.1889 | +0.0004 (0.0021) 0.8459 |
| realized_sprd | -0.0015 (0.0022) 0.5111 | +0.0025 (0.0019) 0.1984 | -0.0016 (0.0019) 0.3907 |
| log_depth | +0.0090 (0.0141) 0.5229 | -0.0183 (0.0144) 0.2078 | +0.0108 (0.0131) 0.4101 |
| log_ex_shares | +0.0197 (0.0290) 0.4994 | -0.0067 (0.0252) 0.7914 | +0.0268 (0.0271) 0.3253 |
| log_orders | -0.0030 (0.0307) 0.9227 | -0.0031 (0.0309) 0.9209 | -0.0004 (0.0281) 0.9894 |

### (d) Weekly event study around each stock's phase-in date (weeks −12..+12, ref. −1; levels)

- G1 quoted_spread: pre-weeks with p<0.05: 0/11; post-weeks: 5/13
- G1 eff_spread: pre-weeks with p<0.05: 0/11; post-weeks: 10/13
- G1 log_ex_shares: pre-weeks with p<0.05: 2/11; post-weeks: 2/13
- G2 quoted_spread: pre-weeks with p<0.05: 0/11; post-weeks: 0/13
- G2 eff_spread: pre-weeks with p<0.05: 0/11; post-weeks: 11/13
- G2 log_ex_shares: pre-weeks with p<0.05: 1/11; post-weeks: 1/13
- G3 quoted_spread: pre-weeks with p<0.05: 4/11; post-weeks: 0/13
- G3 eff_spread: pre-weeks with p<0.05: 2/11; post-weeks: 1/13
- G3 log_ex_shares: pre-weeks with p<0.05: 3/11; post-weeks: 13/13

## Disk and runtime
- Raw B.I archives: 25 months, 11.05 GB (`data/tick_size_pilot/raw/`, gitignored), downloaded in 3.5 min; sample Oct 2016 B.I included. B.II not downloaded (only the first 20,000 lines of Oct 2016 streamed to read its columns).
- Stock-day panel: 56 MB (`data/tick_size_pilot/panel/`), built in 12.2 min (single core). DiD: 16 s; heterogeneity run: under 1 min. Free disk after: ~93 GB.

## Caveats
1. Venue coverage: FINRA-reported centers + CHX only. Spreads and depth are those seen by orders routed there; for G3 the trade-at rule moves volume to exchanges, so G3's composition at these venues changes.
2. Levels vs logs: the level quoted-spread average is negative because wide-spread stocks (tick not binding) dominate dollar levels; the log and baseline-split specifications were added after seeing that result and are post hoc.
3. `realized_sprd` relies on reading the field name `WARS_Ex_TC`.
4. Staggered phase-in handled by dropping October 2016 in (a); the event study uses own phase-in dates in levels only.
5. Placebo (c): all 18 coefficients insignificant (smallest p = 0.19).
