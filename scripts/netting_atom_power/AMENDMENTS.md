# Amendments
## 1. Code only: empty subsample returns "no estimate"
Before any real data were read. Running the pipeline on synthetic data stopped on an empty calendar year; core.slope now returns nan
for an empty sample. No number changed. extract.py, analyze.py and second.py were written after the freeze, before real data.
## 2. Post-hoc: slope at larger M
Time: 2026-12-22T04:52:10Z, after all ISO New England results were seen, before any ERCOT atom was seen (ERCOT was still running).
In ISO New England the sign placebo (independence and mean zero hold by construction) itself gives a slope near -1.2, outside the band.
The plan said such a case would be stated and would not change the verdict; that stands. Added for information: the same slope using only
M_rest >= 6 and >= 11, for the data and the sign placebo, and the difference between the two with a paired participant bootstrap (999 draws).
No weight in any verdict.
## 3. Added check of the slope estimator
After all outcomes were seen. The plan's second implementation covers atom counts only. check_slope.py refits a1 and a2 for ISO New
England with pandas and a statsmodels Poisson GLM. It gives the same numbers (-1.566, -1.209). Nothing else changed.
## 4. Quality gates (record, not a deviation)
No deviation: 730 of 730 days in both markets; lowest month-to-month share of codes seen again 0.86 (ISO-NE) and 0.88 (ERCOT), medians 0.93.
