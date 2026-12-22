# Amendments
## 1. Jackknife interval added; self-test criterion changed
Time: 2026-12-22 UTC, before any bid file was parsed. Outcomes seen: none.
On synthetic data with very unequal participant sizes the planned CR1 interval covered the truth 83-87% of the time, not
95% (the point estimate is unbiased). My first self-test required coverage above 85% and failed for this reason. The
decision rule is unchanged (it also requires the permutation p-value). Added: a delete-one-participant jackknife
standard error next to every main estimate, for information, and the self-test now reports coverage and checks bias and the size of the
permutation test instead of asserting a coverage level. The MDE, built from the CR1 error, is therefore
optimistic (too small); the MDE from the jackknife error is reported beside it.
## 2. "Hubs" means nodes named *.HUB
Before any price or bid outcome was read (file header and node names only). The price files give type "Hub" to many zone
aggregates (*.AZ). Section 6.7 uses only nodes whose name ends in .HUB and that are present on every day used.
## 3. Bid ID is not a location; netting atom and R6 redone with a price fingerprint
Time: 2026-12-22 UTC, AFTER the full run, all outcomes seen. The plan treated Bid ID as a location and made that a QA item.
It fails: in 1-3 March 2011 every Bid ID (10,632) belongs to one participant and one bid type, while there are only
about 1,050 distinct 24-hour price vectors a day. So the planned table "by number of nodes" counted bids, not
locations, and R6 (node-level netting) was zero for everybody by construction. The primary estimate, its checks, and
6.1-6.5, 6.7 do not use Bid ID and are unchanged. Replacement (atom_locations.py): a location on a day is the vector of
its 24 day-ahead prices; two locations with identical prices all day are merged. Hour and day netting periods only, since
the fingerprint cannot be linked across days. The original numbers stay in the results file, marked invalid.
## 4. Post-hoc: interval for the exact-balance share
Time: as 3, after outcomes were seen. The plan (6.3) reports the share of two-sided participant-hours with S = D exactly.
A participant-bootstrap interval and the same change at the two one-year placebo dates were added after seeing it rise.
Exploratory; no weight in the verdict.
## 5. Bug in second.py
The first run of the second implementation stopped with an error (dictionary changed during iteration) before printing an
estimate; the loop now runs over a copied list. Nothing else changed.
