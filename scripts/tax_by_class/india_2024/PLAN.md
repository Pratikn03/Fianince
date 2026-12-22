# India, securities transaction tax, 1 October 2024: frozen analysis plan
Status: exploratory, plan frozen before the estimate below was computed. NOT registered. NOT BLIND (section 1).

## 1. Seen before freezing
- The 2026 test already computed the same outcome for this event, as one point of its dose-response (dose/2024 in tax_by_class.json):
  D, October-December against July-September 2024 = -0.0045, 95% interval [-0.162, 0.153], rank p 0.94. The project and the author of this plan
  have read that number. The primary window below lies inside that half-year, so its answer is partly known: a large effect is unlikely.
- The placebo pool of the 2026 test had windows using July-September 2024 as an end period and October-December 2024 as a base period. They
  were pooled, not reported one by one. Reported one by one: only April placebos (post-hoc list; April 2024: D -0.010, F -0.086).
- Not computed before: any estimate for 1 October to 13 November 2024, and separate legs, futures or options parts for this event.
- design.py blanks July-December 2024 (apart from the count of trading days and the filter for short sessions).

## 2. Rule and nearby changes (copies and hashes with the raw data, india_2024/rules)
Tax on the sale of a future 0.0125% to 0.02% of price; on the sale of an option 0.0625% to 0.1% of premium; equity and exercised options
unchanged. Trades on or after 1 October 2024. Sources: NSE circular NSE/FATAX/63809 (9 Sep 2024); Finance (No. 2) Bill 2024, clause 155, and
memorandum. Proposed 23 July 2024; assent 16 August 2024.
SAME DAY, 1 Oct 2024:
- NSE transaction charges go from volume slabs to one rate: futures Rs 1.73, options Rs 35.03, cash Rs 2.97 per lakh and side (NSE/FA/64232;
  ordered by SEBI circular 2024/92 of 1 July 2024). Old slabs, NSE/FA/56129 of March 2023: futures 1.90 to 1.75, options 50 to 30, cash 3.25
  to 3.00; press reports a 1% cut in April 2024 (options 49.50 to 29.50; circular not found). Large members, which paid the low slabs in
  options, now pay MORE; small ones pay less. This hits proprietary firms and clients in opposite directions on the date of the tax.
- SEBI announces its index-derivatives measures (circular 2024/132). Income tax on share buy-backs changes (memorandum).
LATER: 13, 18, 19 Nov last weekly expiry of Bank Nifty, Midcap Select and Financial Services options (NSE/FAOP/64506); 20 Nov larger index contracts
(new contracts), one weekly index per exchange, extra 2% margin on short options at expiry; 29 Nov 45 new stocks (NSE/FAOP/65064);
1 Feb 2025 premium upfront, no calendar-spread benefit at expiry; 1 Apr 2025 intraday position limits. EARLIER: 30 Aug 2024 new
eligibility rules for stocks (SEBI 2024/116).
Window free of LATER changes: 1 October to 13 November 2024. No window is free of the same-day fee change. There is no clean design.

## 3. Prediction
Proprietary traders have the least profit per contract (FY24, see ../india_stt_2026/PLAN.md). Cost before, round trip (ASSUMPTIONS, the bases
of the 2026 plan at the lower tax): futures 4.25 bp proprietary, 9.25 bp others; tax +0.75 bp. Unit elasticity gives F = -0.085 for futures.
Options are taxed too: +3.75 bp of premium. With costs of 40 bp (proprietary) and 80 bp (others) of premium, their share of options falls by
0.044, so D = -0.041. With costs of 20/40 bp D = -0.002; with 100/200 bp D = -0.066. Scaling the 2026 estimate by the tax step gives -0.065.
With the fee change (large members +1.07 bp, small -2.89 bp of premium a round trip) D = +0.110, +0.019, -0.042 for the three cost cases.
REFERENCE D = -0.041. The sign of D is NOT fixed by the theory once options tax and fees are counted. F alone has a clear sign but no control.
Other control: proprietary share of cash equities (tax unchanged). Not usable: NSE's daily files show PRO-TRADES in files checked for 2019 and
2020, but in the files of 15 February 2024 and 14 May 2026 proprietary trades are merged into OTHERS. The cash fee also changed that day, and in
the 2013 variant this control had a half-width of 0.205, no better than options. Options stay the control, for comparability only.

## 4. Data, estimate, inference
Files, volumes, filter and outcome D as in the 2026 test (../india_core.py): D_t = mean over index and stock products of log-odds(proprietary share
of futures) minus log-odds(proprietary share of options). Primary: mean D over the 30 trading days 1 Oct-13 Nov 2024 minus the 30 trading
days before (20 Aug-30 Sep, all after assent). Placebos: same shape at every month start 2012-2025, no tax change inside, none touching July-December
2024: 145 windows, 48 non-overlapping. SE = placebo SD x sqrt(1 + 1/48), t with 47 d.f., and rank p.
Precision from placebos only: SE 0.075, half-width 0.152, detectable effect (80% power) 0.215 = five times the reference. Power against the
reference 8%. F alone: SE 0.064, detectable 0.183 against 0.085. Injected effect of -0.2 in a placebo window recovered.

## 5. Verdict rule
Gates, both known now: G1 detectable effect no larger than the reference: FAILS. G2 predicted sign of D the same in all six cost cases of
section 3: FAILS. If a gate fails the verdict is UNINFORMATIVE BY DESIGN whatever the estimate. The estimate is then only descriptive.
For the record, the label without gates is also stored: SUPPORTS if significant (interval excludes 0, rank p < 0.05), D < 0, C1 (30 days before
against the 30 before those, p > 0.05), C2 (both legs negative), C3 (futures part negative); AGAINST if significant with D > 0 and C1; NULL if not
significant and the interval's lower end is above the reference; UNINFORMATIVE otherwise. This label must not be quoted as the verdict.

## 6. Secondary (no weight)
Legs, futures and options parts, proprietary against foreign, volumes; estimate centred on the placebo mean (+0.026, windows start at different points
of the expiry cycle); post window to 19 November; October against the same number of days before; base ending 22 July 2024, before the budget; shares.

## 7. Threats
Same-day fee change; anticipation from 23 July; announcement of 1 October; both products taxed; market moves in October 2024; NSE only; class labels
are the broker's; a smaller share is also what ordinary cost sensitivity gives, so no result would identify dormancy.

## 8. Code
core.py, design.py, run.py; second implementation second.py (standard library), tolerance 1e-9. Deviations go to AMENDMENTS.md.
