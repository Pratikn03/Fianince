# Amendments to PLAN.md (the plan itself is unchanged)

## A1. 2026-12-21, about 20:10 CST (2026-12-22 02:10 UTC), before `analyze.py` was run on any real data
Data problem. The API serves about the 10,000 most recent fills *up to the time of the request*. The window ended at
00:00 UTC and downloading began about 01:45 UTC, so fills made after the window use up part of that allowance. The rule in
`analyze.py` (a pod is cut off if it has at least 9,900 fills inside the window) therefore misses some cut-off pods.
Seen while looking only at fill counts and first-fill times: one pod with 9,842 in-window fills that begin 48.9 hours
into the window. No measure had been computed.
Fix. `probe_truncation.py` asks the API, for every pod of every kept firm, whether any fill before the window start is
still served. If one is, the pod was not cut off. If none is, the pod is cut off when the API serves at least 9,000
fills in total for it (all dates); its cut-off time is its earliest served fill. The firm's window then starts at the
latest cut-off, exactly as the plan says. Pods already caught by the 9,900 rule stay treated as cut off. The probe can
only shorten windows. The result without the probe is also reported.
The probe also lists pods whose download hit the collector's 12-page limit, since that would cut the end of the window.

## A2. 2026-12-21, about 20:11 CST (2026-12-22 02:11 UTC), before `analyze.py` was run on any real data
Bug fix. The plan says perpetuals only. `analyze.py` dropped spot markets (`@n` and `A/B`) but not outcome markets,
whose names start with `#`. They are now dropped too. Seen in a count of fills by coin name; no measure had been computed.
Builder-deployed perpetuals (names such as `xyz:...`) are perpetuals and stay in.

## Note, after the results (2026-12-21)
A1 changed nothing: 9 of 342 pods were cut off, and the output with and without the probe is identical. No pod hit
the 12-page limit. No code was changed after results were seen.
The collector kept a firm if it had at least 3 accounts and at least one of them had a fill. Of the 60 kept firms, 30 had
fewer than 2 active pods and were dropped as the plan says, so the measures use 29 firms, not 60.
Post-hoc checks, not in the plan, are labelled as such in `results/NETTING_ATOM_SUMMARY.txt`.
