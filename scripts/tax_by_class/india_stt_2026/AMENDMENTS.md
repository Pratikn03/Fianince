# Amendments and post-hoc checks
A1 (2026-12-22, AFTER the primary result was seen). Post-hoc checks, no weight in the verdict, in posthoc.py: (a) April-only placebos, since 1 April is
also the start of the fiscal year; (b) placebo dates of the last five years only; (c) search over break days near the date; (d) volume levels by
class; (e) July-December 2026, read only now, after the bank-lending rule of 1 July; (f) each class's share of futures; (g) leave out one month.
A2 (2026-12-22, after A1). The A1 scan puts the largest 20-day drop at 24-27 March, before the rule date. Those are the days before the monthly expiry,
when positions are rolled. expiry.py compares each day with the same distance to expiry in other months.
