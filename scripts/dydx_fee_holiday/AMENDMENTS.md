# Deviations and events after the freeze (plan frozen 2026-12-22T04:47:30Z)

No planned estimate, rule, market list or window was changed.

1. 2026-12-22T04:53Z, outcomes not known. Added `check_fee.py` (not in the plan): counts fills with a non-zero fee in blocks just before and after each switch. Descriptive only.
2. 2026-12-22T06:04:39Z, outcomes not known. The download was killed from outside during the last step (hourly trade statistics for the post-event weeks, 2,040 of 2,711 files done). At 06:06Z every file on disk was checked against its download hash (`verify_raw.py`, also new): none truncated, all 1,574 snapshots present, frozen files unchanged. Only the 671 missing hourly files were then fetched.
3. 2026-12-22T06:24Z, **main results known**. `second_check.py` was written after the freeze and before any result (the plan asks for it but it was not frozen). It stopped with an error on hours with an empty record: five hours on 10-11 October 2025, during the chain halt. One line was added to skip empty records. It then agreed with the main run on both primary estimates and p-values. The main code was not touched.
4. P2 kept 27 controls after the minimum-size rule, not the 29 seen in pre-event data, so its smallest possible p-value is 1/28 = 0.036.
