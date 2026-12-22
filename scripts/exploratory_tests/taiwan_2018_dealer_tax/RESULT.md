# Taiwan, 28 April 2018, dealers' day-trade tax halved: UNINFORMATIVE (exploratory, not registered)
Hashes: see FREEZE.txt (frozen 2026-12-22T18:11:46Z; post-event files requested after that). results.json comes from one full run.

## Primary
Change in log matched share of dealers' own account, ordinary shares, 60 sessions (30 Apr-24 Jul 2018) against 60 (23 Jan-27 Apr 2018):
- estimate +0.1097 (37.66% to 42.02%); SE 0.0813 (placebo RMS; Newey-West alone 0.0315); t(6) 95% interval [-0.0893, 0.3087]; p 0.226; rank p 0.215 (143 placebos).
- N = 120 sessions in the windows; 833 sessions before and 172 from the event loaded; six non-overlapping placebo pairs.
- Sign as predicted, not significant. Upper end 0.309 is above R = 0.274, so the frozen rule gives UNINFORMATIVE, not NULL.
- With the Newey-West error alone the estimate would look significant. The plan fixed the larger error, because steps of this size are common without a tax change
  (largest placebo 0.187).

## Checks
| Check | Estimate | 95% interval | p | Result |
|---|---|---|---|---|
| C1 pre-trend, step 60 sessions earlier | -0.018 | [-0.225, 0.189] | 0.84 | holds |
| C2 dealers minus foreigners | +0.106 | [-0.101, 0.312] | 0.26 | same sign, over half: holds |
| C3 120/120 sessions | +0.032 | [-0.220, 0.284] | 0.71 | same sign: holds, but small |
| Placebo dates 28 Apr 2015, 2016, 2017 | -0.035, -0.082, -0.141 | - | - | seen before freezing |

## Secondary (no weight; none significant)
Foreigners +0.004 [-0.081, 0.090]; hedging account +0.047 [-0.193, 0.286]; dealers' funds, tax unchanged, -0.119 [-0.423, 0.184]; dealers minus hedging +0.063
[-0.179, 0.306]; shares minus funds +0.229 [-0.145, 0.603]; dealers' over foreigners' volume, value +0.144 [-0.200, 0.488], shares +0.050 [-0.467, 0.567];
40 sessions +0.138 [-0.040, 0.316]; all 172 later sessions +0.027; first 10 skipped +0.086.
By 20 sessions the dealers' share was 0.39, 0.39, 0.35 before and 0.42, 0.43, 0.41, 0.34, 0.35, 0.40, 0.40, 0.36 after: the rise did not last beyond about three months, and
the last block before the event was low. Both remarks were made after seeing the numbers.

## Limits
- Detectable effect at 80% power 0.27 log points, against the scout's 0.20. Few independent windows, so the error is itself uncertain.
- Ordinary cost sensitivity predicts the same sign. Even a pass could not have identified a kink.
- The record is by class. Matched volume mixes one firm's round trips with trades of different firms, and shows nothing about netting inside a firm.
- One event. Dealer volume at this date had been computed by an earlier test of the project; one file (3 May 2018) had been downloaded unread by the scout.
- Search for other dealer rule changes was not exhaustive; the content of the 5 December 2017 amendment to the securities-firm regulations was not read.
- Data after 28 December 2018 stay closed; none was requested.

## Supplement paragraph and table row
supp_insert.tex, table_row.tex; exact edits in tex_edits.md. No table of that shape was found in the Supplement; the row's columns are: event; change; outcome; predicted
sign; estimate; verdict.

## Files
Raw data: ~/Downloads/Machine_Markets_Local_Backups/taiwan_2018_dealers/ (493 daily files, manifest with sha256, rule texts); older days in P1T_raw_dev_2013_2016/T86; values in taiwan_2017/BFI82U.
