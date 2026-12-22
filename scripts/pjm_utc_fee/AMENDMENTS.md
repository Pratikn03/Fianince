# Amendments
## 1. The primary table stopped being published; a fourth-quarter version is added beside it
Time: 2026-12-22T04:47Z. Outcomes seen at this time: the monitor's single 2021 top-ten list and class totals (January-September 2021), and the
statement that total UTC volume fell 64.3%. Not seen: the path tables of the 2020 annual report used below.
From 2021 the monitor prints one top-ten list for all classes together instead of four. The frozen primary needs a tenth value per
class, so it cannot be computed as written. What is done:
(a) The frozen primary is run with the one list that exists: a 2020 path absent from it lies below its tenth value (629,077 MWh).
    The frozen rule (fewer than 6 paths seen in both years, or a wide interval, gives UNINFORMATIVE) is applied to this.
    This is the reported verdict.
(b) Added estimate, no power to change the verdict: the 2020 ANNUAL report still has the four lists. Fourth-quarter 2020 MW of a path =
    annual minus January-September. y = log(Q4 MW / (January-September MW / 3)), m from January-September as planned, same
    regression. A path absent from the annual list has Q4 MW below (annual tenth value minus its January-September MW). Q4 holds one
    month without the charge (October) and two with it, so the effect is diluted. SOUTH paths are kept (merged only in June 2021).
    Placebos: the same construction in 2018 and 2019.
## 2. NIPSCO paths dropped as well
Same time. The 2021 report says that the NIPSCO interface was eliminated on 1 June 2020; the plan did not know this. Paths with an end there
are dropped in (a) and (b), for the reason the plan gives for NORTHWEST. The version with the plan's own list of dropped points is reported.
## 3. Robustness lines that no longer exist
The January-March 2021 pair and the 2021 to 2022 placebo relied on class lists. They are run on the single lists where that is
possible (3 January-March; 2021 to 2022 has only ten paths and is not run).
## 4. Extra checks after seeing the results
Time: 2026-12-22T04:55Z. All outcomes seen: (a) slope 2.49 [1.00, 3.99], (b) 3.08 [0.58, 4.82], and (b) with 2019 margins 0.68 [-0.64, 5.62].
Added in posthoc.py, no weight in the verdict: (i) placebos built exactly like (a), with one floor for all classes, because the frozen
placebos use class lists; (ii) the slope after leaving out every path that touches one location, since three of the six
paths seen in both years end at the same sink; (iii) permutation and leave-one-location-out for (b); (iv) rank correlation.
Status of the verdict: the frozen primary, as written, could not be computed. The label below comes from applying the frozen rule to the
amended input, which was fixed after the 2021 list had been seen. It should be read as weaker than a clean pass.
## 5. Fault in the frozen bootstrap
Time: 2026-12-22T05:03Z, after all outcomes. gradient.py keeps a bootstrap resample only if more than (columns + 2) = 7 paths are seen in both years. The amended
primary has 6, so only 396 of 1,999 resamples were kept and the interval [1.00, 3.99] comes from an unusual minority. Two correct
intervals were added (posthoc.py): bootstrap without class effects, all resamples with at least 4 different paths seen (1,376 kept),
[1.26, 3.88]; profile likelihood with class effects [0.86, 4.79], p 0.004. The label does not change. The frozen code was left as it is.
