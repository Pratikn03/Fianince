# Netting atom in other electricity markets: frozen analysis plan

Status: exploratory test with a frozen plan. It is NOT a registered test.

## 0. What was known before freezing
- Pilot (MISO, Apr 2010-Mar 2011, read descriptively): share of positions whose owner's other net flow is exactly zero is
  4.3 / 1.4 / 0.8 / 0.4% per hour and 1.0 / 0.3 / 0.1 / 0.1% per day at 3-5 / 6-10 / 11-25 / 26+ locations. Rough log-log slopes
  read off that table: about -0.9 in M (steeper than -1/2) and -0.4 to -0.65 in B from hour to day.
- A crypto-account measurement went against the rate because most accounts were idle.
- From the new sources: file lists, headers, a few rows, row counts by bid type for one ISO-NE day, publication lists, and for
  one NYISO month the number of location codes per bidder. No net flow, balance or atom was computed.
- Synthetic data only: selftest.py (Section 5). Downloads were started before freezing; no downloaded file was analysed.

## 1. Sources
| Source | Decision |
|---|---|
| ERCOT 60-Day DAM Disclosure (report 13051), no login | USED. Cleared awards by named QSE, settlement point, hour |
| ISO New England day-ahead demand bid report, no login, masked participant and location | USED. Submitted bids; clearing rule below |
| NYISO P-27 load bids, no login | NOT USED. No virtual flag, no cleared MW; 331 of 376 virtual-supply location codes belong to one bidder, so a bidder's supply and demand at one zone cannot be linked (the fault that broke the MISO node table); at most 11 zones |
| CAISO OASIS convergence bids (PUB_CB_DAM_GRP) | NOT USED. Server answered "in processing" to every request. The general bid file has no convergence bids |
| SPP | NOT USED. No open listing of participant-level virtual bids found |

Window, both markets: delivery days 1 Aug 2024 to 31 Jul 2026 (24 calendar months). The four clock-change days are dropped.
Missing days are counted; more than 15 missing days in a market, or masked ISO-NE codes that are re-assigned (share of a
month's codes seen again next month below half its median at any month boundary) => that market is UNINFORMATIVE.

## 2. Definitions
- Participant: ERCOT QSE name (one QSE can serve several owners; this cannot be seen); ISO-NE masked lead participant ID.
- Unit: a location. ERCOT settlement point; ISO-NE masked location ID (codes are shared across participants).
- Flow, ERCOT: energy-only offer awards (+) and energy bid awards (-), awarded MW as published. Point-to-point obligations
  are left out: each is a source-sink pair that nets to zero by construction. Generator awards are left out (different file).
- Flow, ISO-NE: INC (+) and DEC (-) segments. The file has submitted segments and masked locations, so cleared MW is not
  published. Primary treatment: an INC segment clears if its price <= the day-ahead Internal Hub LMP of that hour, a DEC
  segment if its price >= it. Congestion makes this wrong for some segments. Sensitivity I1: all submitted MW, no clearing.
  Sensitivity I2: only participant-hours in which no segment is priced within $5 of the hub LMP. Fixed and price-sensitive
  physical demand is left out.
- MW are integers of 0.001 MW, so "exactly zero" is exact.
- Active location: any cleared award in the period (its net may be zero). M = active locations of the participant in the
  period; M_rest = M - 1.
- Position: participant x location x period with non-zero own net flow.
- Rest of book: net flow at all the participant's other locations in the period. Atom event: rest of book = 0 exactly.
- a_ip: share of the participant's positions in the period with the atom event. One row per participant-period.
- Whole-book atom: net over all locations = 0. This is what a dormant, currently flat strategy would face.
- Periods: hour, calendar day, ISO week, calendar month (Central / Eastern time as in the files); incomplete weeks dropped.

## 3. Idle and one-sided participants
The theorem is for active units with mean-zero flow. An idle hour has no row (it would give an atom of 1 by definition);
idle shares are reported. M_rest = 0 (atom 1) and M_rest = 1 (atom 0 unless that location nets to 0) are fixed by definition;
all estimates use M_rest >= 2.
Eligible participant (fixed now): at least 200 hours with M_rest >= 2, and two-sided: the smaller of gross cleared supply
and demand is at least 10% of their sum over the window. Sensitivity F1: activity rule only, one-sided included.

## 4. Predictions, estimates, verdicts
Band: a slope is "consistent with -1/2" if it lies in [-0.75, -0.25]. The band, not the point, is used because the theorem is
asymptotic: with units that satisfy it exactly the self-test gives -0.55 to -0.63 at these M. It excludes 0 (no fall) and -1.
Slope verdict: SUPPORTS if the whole 95% interval is inside the band; AGAINST if the whole interval is outside it; otherwise
UNINFORMATIVE. Separately stated: whether the atom falls at all (interval below 0), and whether the interval contains -0.5.
(a) Falls with M. Hour rows, Poisson pseudo-ML of a_ip on log M_rest.
    a1: pooled, constant only (cross-section, as in the pilot). a2: participant fixed effects (same firm, lot and habits).
    Predicted -0.5 in both. Verdict (a) = verdict of a1, except that a1 SUPPORTS with a2 AGAINST gives UNINFORMATIVE.
    The pilot suggests something steeper, near -0.9, which would be AGAINST the -1/2 rate.
(b) Falls with the period. Rows for all four period lengths stacked, participant fixed effects, regressors log H (hours in the
    period with any cleared award; H = 1 for hours) and log of the mean over those hours of M_rest; rows with that mean >= 2.
    Predicted coefficient on log H: -0.5 (pilot -0.4 to -0.65). Slope verdict on it. Each period length gets equal total weight.
(c) Lot formula. For participant and M_rest bin (2-4, 5-9, 10-24, 25+), on odd days of the window: lot d = largest size of which at
    least 95% of the participant's non-zero hourly positions are multiples; s = standard deviation of the hourly rest of book over
    positions. Prediction erf(d / (2 sqrt2 s)). Observed: share of atom events on even days. Cells need 200 positions on each side.
    Participants weigh equally. Estimates: b from Poisson pseudo-ML of observed on log predicted (predicted 1); ratio = weighted
    mean observed / weighted mean predicted (predicted 1).
    SUPPORTS if the interval of b contains 1, excludes 0 and is narrower than 1, and the interval of the ratio is inside [0.5, 2].
    AGAINST if the interval of b excludes 1, or the interval of the ratio is wholly outside [0.5, 2]. Else UNINFORMATIVE.
    Sensitivity: prediction times exp(-mean^2 / (2 s^2)) for books that are not mean zero.
(d) Placebos on the hour data of eligible participants, 20 draws each, no verdict of their own:
    d1 random sign for each position: independence and mean zero hold, the real sizes and lots are kept. Slope a1, a2 and level.
    d2 each location's own hourly flows are permuted across that location's active hours in the same calendar month: M, sizes and
       each location's direction are kept, dependence between locations is broken.
    Reported: observed atom / placebo atom, and slopes. If d1 itself falls outside the band, the comparison with -1/2 is
    weak because sizes differ with M; this is said next to the verdict but does not change it. For (b), d1 is also run
    (independent signs by hour).
Secondary S1: the whole-book atom with the same regressions (log M) and the same verdict rule. It is reported next to (a) and
(b) whatever it shows. Exact balance on purpose (matched supply and demand) raises it, and the theorem does not cover that.
Across markets: SUPPORTS if both markets support, AGAINST if both are against, MIXED or UNINFORMATIVE otherwise, spelled out.

## 5. Precision
Synthetic participants with unequal books, lots and sizes, 1,500 hours each: with 30 participants the half-width of the 95%
interval is about 0.15 (a1) and 0.05 (a2); with 80, 0.19 and 0.09. A band of half-width 0.25 can therefore be met, but only just
for a1 if real participants differ more than the synthetic ones. Intervals are likely too short with few participants.
The placebo (d1) intervals are written to disk before the observed atoms are computed.

## 6. Inference and checks
95% percentile intervals from 1,999 bootstrap draws of whole participants, seed 20261221. Draws without an estimate are counted.
Fewer than 10 eligible participants => UNINFORMATIVE.
Table as in the pilot, all participants: atom by M (1, 2, 3-5, 6-10, 11-25, 26+) and period, equal weight by position and by MWh.
Leave-one-participant-out range of a1. Yearly split of a1 (Aug-Jul). Second implementation of atom counts (plain Python on the raw
files, no shared functions) on 10 random days per market; must match exactly.
Only aggregates are published; no names or codes. Deviations go to AMENDMENTS.md when they happen, saying whether outcomes were seen.

## 7. Limits known now
Location is one way to cut a book into "units", not the strategies of the theorem. ERCOT bids include physical hedges. ISO-NE
clearing is approximated. Neither market charges fees on every participant's net flow, so this measures the atom, not a fee.
