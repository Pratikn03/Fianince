# MISO virtual-supply billing base, 1 April 2011: frozen analysis plan

Status: exploratory test with a frozen plan. It is NOT a registered test.

## 0. What was known before freezing
- Aggregate outcome is not blind: cleared virtual volume rose about 33% in 2011 (market monitor), mostly from
  financial participants; price-insensitive demand bids rose from 14% to 30%; the monitor attributes part of the rise to
  this rule. Birge et al. (CEEPR 2017-003) and Mercadal (AEJ) study the event's aggregate and competitive effects.
- Not known to the author of this plan: any participant-level result by netting benefit.
- Bid data seen before freezing: HTTP sizes of the monthly zips, and from 200908_bids_cb_csv.zip the file list, the header
  and about 10 rows, to confirm the format. No totals, no participant statistics.

## 1. The rule (verified)
- Before (Interim Rate, 10 Nov 2008 to 31 Mar 2011): the whole cleared virtual supply volume is charged a footprint-wide
  hourly rate, charge = MW_supply x rate, no offset. Virtual demand is not charged.
  Sources: FERC 155 FERC 61,082 PP 2, 4 (https://www.ferc.gov/sites/default/files/2020-05/E-25_11.pdf);
  Birge et al. App. B (https://ceepr.mit.edu/wp-content/uploads/2021/09/2017-003.pdf);
  2010 State of the Market p. 34-35 (https://www.potomaceconomics.com/wp-content/uploads/2017/02/2010-State-of-the-Market-Report.pdf).
- After (from 1 Apr 2011; filed 1 Dec 2010 for 1 Mar, moved on 15 Feb 2011 to 1 Apr; order issued 31 Mar 2011, 134 FERC
  61,264, described in 155 FERC 61,075, https://www.ferc.gov/sites/default/files/2020-05/E-26_5.pdf):
  (a) DDC, about 90% of allocated cost Apr-Dec 2011: base = positive part of the sum, per asset owner and HOUR, over the
      WHOLE FOOTPRINT, of deviations fixed before the notification deadline. Cleared virtual supply enters with +, cleared
      virtual demand with -. Other pre-deadline deviations of the same owner (load, generation, imports, exports,
      financial schedules) enter the same sum and are not observed here.
  (b) CMC, about 7%: constraint-specific, weighted by contribution factors, implemented with a sign error for virtuals.
  Sources: tariff 40.3.3.2.c.iii(5) and c.iv, and settlement guide MS-OP-029 D.14.6 (DDC_DEV_VOL, DDC_NDL_VIRT_VOL). These
  are the CURRENT texts; that the 2011 rule netted at participant level is confirmed by the 2011 State of the Market,
  p. 21 and p. 31 note 17 (https://potomaceconomics.com/wp-content/uploads/2017/02/2011-State-of-the-Market-Report.pdf).
  The order 134 FERC 61,264 itself was not obtained.
- Source conflict: Birge et al. and Mercadal print the DDC as a sum over nodes of max(supply-demand, 0), i.e. netting
  node by node. The tariff, settlement guide and monitor net over the footprint. This plan uses the footprint; node-level
  netting is a robustness definition.
- The RATE changed too: $2.04/MWh average in 2010, $0.96 in 2011 (monitor). Everyone gains from the lower rate, so only
  the cross-participant contrast speaks to the base. Difference in charge relief, benefit 1 against 0, is
  (new rate) x 1.
- Other changes near the date: FirstEnergy left on 1 Jun 2011; Dispatchable Intermittent Resources began Jun 2011; a
  marginal-loss modelling fix during 2011 ended one participant's strategy.
- Asset owner is not observed; the file's participant code is used. Affiliates cannot be linked.

## 2. Data
MISO monthly archives, Aug 2009 to Dec 2012: {YYYYMM}_bids_cb_csv.zip, {YYYYMM}_da_lmp_csv.zip,
{YYYYMM}_rt_lmp_final_csv.zip at https://docs.misoenergy.org/marketreports/ . Bid types: I = virtual supply, D = virtual
demand, F/P = physical demand. Quantity = |MW| (cleared), stored in integer tenths of a MW. Exact duplicate rows dropped
and counted. Hour = Date/Time Beginning (EST). "Node" = Bid ID (treated as a location identifier; its persistence is a
QA item, not assumed). ISO New England is not used as a control: its files hold submitted, not cleared, bids.

QA gates (failure => UNINFORMATIVE, stop): any calendar month Apr 2010-Sep 2011 with more than 5 missing days; or evidence
that participant codes were re-assigned, i.e. the share of a month's virtual-active codes seen again next month falls below
half its median at any month boundary Oct 2010-Sep 2011.

## 3. Definitions
S_ih, D_ih = cleared virtual supply and demand of participant i in hour h, footprint. O_ih = min(S_ih, D_ih).
Windows: BENEFIT 1 Apr-30 Sep 2010; BASE 1 Oct 2010-31 Mar 2011; POST 1 Apr-30 Sep 2011.
b_i = sum O_ih / sum S_ih over BENEFIT only. Effective post charge = rate x (1 - b_i).
Physical_i = 1 if i has any F or P row between Aug 2009 and Mar 2011.
Sample: cleared S > 0 on at least 20 days in BENEFIT and at least 10 days in BASE. No condition on POST; exits are zeros.

## 4. Primary estimate
Poisson pseudo-maximum likelihood, participant-day panel over BASE and POST:
E[S_it] = exp(a_i + d_(t,Physical) + beta x b_i x Post_t).
Because b_i x Post_t varies only by participant and period, beta equals the estimate on participant-by-period totals with
participant and period-by-Physical effects; the collapsed form is computed. Standard errors CR1 clustered by participant,
t with N-1 d.f.; also a permutation p-value (b shuffled within Physical, 4,999 draws, two-sided, seed 20110401).
Prediction: beta > 0.
Smallest effect of interest: 0.285 = log(1.33), the known aggregate rise, for b from 0 to 1.
Minimum detectable effect (MDE): 2.8 x the standard error of the same estimator with BASE split into Oct-Dec 2010 and
Jan-Mar 2011. It is computed and written to disk before any POST outcome is read.

## 5. Decision rule (primary)
Checks: (C1) event-study leads Oct 2010-Feb 2011 (reference Mar 2011) not jointly significant at 5% (F with N-1 d.f.);
(C2) placebo at 1 Apr 2010 not significantly positive; (C3) fewer than two of the four placebos significantly positive;
(C4) equal-weighted check positive (Section 6.1).
- SUPPORTS: beta > 0, cluster 95% interval excludes 0, permutation p < 0.05, and C1-C4 all hold.
- AGAINST: beta < 0, interval excludes 0, permutation p < 0.05, and C1 holds and the 1 Apr 2010 placebo is not significantly
  negative.
- NULL: neither of the above, and MDE <= 0.285, and the interval's upper end is below 0.285.
- UNINFORMATIVE: anything else, including a significant beta that fails a check, or fewer than 20 participants, or fewer
  than 8 with b_i >= 0.05, or fewer than 8 with b_i < 0.05.

## 6. Secondary (reported whatever the primary says; Holm across the p-values of 6.1-6.4)
6.1 Equal-weighted: g_i = 2(POST-BASE)/(POST+BASE) of mean daily S, OLS on b_i and Physical, HC3.
6.2 Same PPML for offsetting volume O and, as contrast, for unmatched supply S-O and for D. Participants with zero in both
    periods drop out. O is related to b by construction, so 6.2 cannot upgrade the verdict.
6.3 Matched share M = sum O / sum S, all participants, BASE to POST change, participant bootstrap (4,999), against the
    same change at the two one-year placebos. The net rule predicts a rise. Also share of two-sided participant-hours with
    S = D exactly.
6.4 P1, entry: codes with cleared S > 0 in the six months from the date and none in the eight months before. Event
    1 Apr 2011 against 1 Apr 2010 and 1 Apr 2012. SUPPORTS if the event count exceeds both and the conditional Poisson
    exact test of the event against the placebo mean (two placebo windows pooled) has one-sided p < 0.05; else NULL.
    Split: codes wholly new to virtuals and physical files versus codes already present. Monthly entry counts reported.
6.5 Dose response: terciles of b (ties kept together; if more than a third have b = 0, groups are zero, and below and
    above the median of positives).
6.6 Netting atom, descriptive, on BENEFIT+BASE and separately on POST. For each participant, node and netting period
    (hour, day, month) with non-zero own net flow, share in which the participant's net flow at all OTHER nodes is exactly
    zero; by number of nodes active in the period (1, 2, 3-5, 6-10, 11-25, 26+); equal-weighted by position and weighted
    by |MWh|. Also the share of supply MWh in hours with net supply > 0 (where a marginal supply MWh is charged under the
    net rule).
6.7 Records versus prices (P4): daily mean over hubs of DA-RT and |DA-RT|, POST minus BASE, Newey-West 14 lags, next to the
    same change a year earlier. "Prices show the change" if |t| > 1.96 and the change exceeds the year-earlier one in size.

## 7. Placebos (same pipeline)
1 Apr 2010 (benefit Aug-Sep 2009, base Oct 2009-Mar 2010, post Apr-Sep 2010; benefit activity minimum 10 days as the window
is short); 1 Apr 2012 (all windows +1 year); 1 Jan 2011 (benefit as main, base Oct-Dec 2010, post Jan-Mar 2011); 1 Jul 2011
(benefit as main, base Apr-Jun 2011, post Jul-Sep 2011). Sample rules use each placebo's own windows.

## 8. Robustness (reported, cannot change the verdict)
R1 non-physical codes only. R2 base Oct-Nov 2010 only (before the 1 Dec filing). R3 post Apr-May 2011 only (before
FirstEnergy left). R4 log base volume x Post added. R5 post extended to Mar 2012. R6 b from node-level netting.
R7 b_marg = share of supply MWh in hours with D >= S. R8 drop the largest participant by BASE supply; also leave-one-out
range.

## 9. Threats
Mean reversion: b and base volume come from different windows. Mechanical: before the change nothing in the published file
depends on netting, and cleared MW are recorded gross on both sides of the date. Omitted offsets of physical companies
bias b toward error. Splitting or merging of codes cannot be seen. Balanced traders may differ in strategy (congestion
spreads), so a shock to spread profitability could mimic the effect; the 1 Apr 2010 and 2012 placebos only partly address it.
A pass would support the mechanism in this market and would not prove any theorem.

## 10. Code
Self-test on synthetic data with a known beta before the real run; a second implementation of the primary by weighted
fractional logit of POST/(BASE+POST) on b and Physical, written without the first's functions. Tolerance 1e-4 in beta.
Deviations go to AMENDMENTS.md with time and whether outcomes had been seen.
