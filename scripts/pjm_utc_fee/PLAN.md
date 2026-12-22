# PJM up-to-congestion trades start paying uplift, 1 November 2020: frozen analysis plan

Status: exploratory test with a frozen plan. It is NOT a registered test.

## 0. What was known before freezing
- The aggregate fall is published (arXiv 2607.06316: average cleared UTC volume 456.6 to 180.3, INC 64.3 to 55.9, DEC 87.2 to
  102.2, units as printed there). Everything about the aggregate here is therefore a REPLICATION. Only the margin gradient is new.
- Seen before freezing: market monitor section 3 for 2018, 2019 and January-September 2020 (all data end 30 Sep 2020), and,
  on PJM's Data Miner page, the daily UTC, INC and DEC volumes of 1-18 December 2026 and 1-18 November 2019 (display check).
- Not seen: any path-level figure after 30 September 2020.

## 1. The rule (verified)
- FERC, 172 FERC 61,046 (16 July 2020, EL14-37): a UTC is to be charged uplift as if it were a decrement bid (DEC) at its sink.
  https://www.ferc.gov/sites/default/files/2020-07/07-2020-E-6.pdf . Before, INC and DEC paid and UTC did not.
- Date and mechanics: PJM Market Settlements Subcommittee, 15 Oct 2020: effective date requested 1 Nov 2020; settlement reports
  changed for trade dates from 11/01/2020. The UTC's sink side enters the withdrawal deviation and "nets against real-time
  withdrawals at the same location". The source leg gives no offset.
- CONFOUND found while verifying: on 1 October 2020, one month earlier, PJM ended virtual bidding at the NORTHWEST interface
  (PJM MIC notice, 2 Sep 2020; read through a search extract, the file itself could not be downloaded). The monitor says this
  one point made 50.2% of all UTC profit in January-June 2020. On 1 June 2021 SOUTHIMP and SOUTHEXP were merged into SOUTH.
  So part of the published aggregate fall is not due to the charge.

## 2. Data
PJM's Data Miner shows the daily feed without an account, but scripted access needs an account and the page's CSV button needs
a save dialog; no key was taken from the page. PJM publishes NO UTC volume by path. The market monitor (Monitoring Analytics)
does: in each quarterly report, for four classes (import, export, wheel, internal), the ten largest source-sink paths with
cleared MW and realised profit (day-ahead minus real-time, before charges), for the same months of two years; and monthly
average hourly cleared MW of UTC, INC and DEC. These tables are the data. "Daily" becomes "monthly".
Primary: 2021 Q3 report (January-September 2020 against January-September 2021).

## 3. Primary: margin gradient
Unit: a path in a 2020 top-ten list. Paths with an end at NORTHWEST, SOUTHIMP or SOUTHEXP are dropped (the point disappeared).
m = profit / MW, January-September 2020, clipped to [-0.5, 1.5] $/MWh. y = log(MW 2021 / MW 2020). A path absent from the 2021 list
is known only to lie below that list's tenth value: interval-censored normal regression of y on m with class effects.
Interval: percentile bootstrap of paths within class (1,999, seed 20201101). Permutation p: m shuffled within class.
Prediction: slope > 0 (paths with the smallest margin lose the most).
Precision, computed from pre-event reports (precision.json): 23 paths, margin s.d. 0.21, noise 0.55, 43% below the floor: standard
error 0.67, minimum detectable slope 1.88 per $/MWh. A path with $1 more margin would have to keep exp(1.88) = 6.6 times as
much of its volume. THE TEST CAN ONLY DETECT A VERY LARGE GRADIENT; UNINFORMATIVE is the likely outcome.
Natural variation: the same slope is +0.53 [0.10, 1.14] for 2018 to 2019 and +0.07 [-0.52, 1.05] for 2019 to 2020.

## 4. Decision rule
- SUPPORTS: slope > 0, 95% interval excludes 0, permutation p < 0.05, and slope above both placebo slopes (0.534 and 0.071).
- AGAINST: slope < 0, interval excludes 0, permutation p < 0.05; or the interval's upper end is below 0.5 (the smallest slope of
  interest: $1 more margin keeps 1.65 times as much).
- UNINFORMATIVE: anything else, or fewer than 15 paths, or fewer than 6 paths observed in both years.

## 5. Secondary (cannot change the verdict)
5.1 Aggregate replication: monthly log UTC minus log(INC+DEC), November 2020-October 2021 against November 2019-October 2020,
    Newey-West with 3 lags; same for UTC alone and with INC and DEC separately. Placebo: the same change one year earlier.
    Pre-trend: slope over the 12 months before. Also September 2020 against November 2020.
5.2 How much NORTHWEST could account for: its top-ten MW as a share of all UTC MW in January-September 2020, and the fall in
    total UTC MW, January-September 2020 to 2021, with those MW removed from the 2020 base.
5.3 Class totals (never censored): change in total MW by class next to the class margin. Four points, no test.
5.4 Entry list: margins of paths that enter the 2021 lists against those that leave.

## 6. Placebos and robustness
Placebo: 2018 to 2019, 2019 to 2020 (above), and 2021 to 2022 (2022 Q3 report). Robustness: no class effects; margin unclipped;
January-March pair (2021 Q1 report, before SOUTH was merged, SOUTH paths kept); margin from January-September 2019 where the path
was listed then; NORTHWEST paths kept (they must be at zero, shown only to display the confound); leave-one-path-out range.

## 7. Threats
Top-ten lists select large paths. Margin and base volume come from the same months, so a lucky year inflates m and mean
reversion pushes the slope down. Realised profit is not expected profit. Paths share end points, so they are not independent.
Congestion patterns changed after 2020 (pandemic year). No trader identity. A pass would support the mechanism in this market
and would not prove any theorem.

## 8. Code
tables.py, gradient.py, precision.py frozen with this plan. Second implementation of the primary written separately (own parser of
the table and an EM algorithm for the censored regression); tolerance 1e-3 in the slope. Deviations go to AMENDMENTS.md.
