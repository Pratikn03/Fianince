# A second dated switch from gross to net billing: Ethereum storage gas, 8 December 2019. Frozen analysis plan

Status: exploratory test with a frozen plan. It is NOT a registered test.

## 0. Why this event, and what it is not
The aim is to test as a prediction the pattern found after the fact in the MISO data: the share of exactly offset positions rises
when the billing base becomes net. Candidates looked at, and why they were not used:
| Candidate | Rule found | Why not |
|---|---|---|
| Australia, frequency-control cost recovery, 8 Jun 2025 | Old: 28-day unit factors summed over an owner's portfolio, "allows positive performance from one unit ... to offset negative performance" (AEMO procedure, 7.2). New: factors per unit and 5 minutes | Payment formula, period, unit and sign of payments all changed that day. Deviations are continuous, so an exactly offset position is not defined, and there is no entry decision |
| Australia, other non-energy costs, 2 Jun 2024 | Net to gross: "removes the ability for a participant to net energy flows at a connection point or among its connection points" (AEMC final determination, Dec 2021) | Right kind of change; meter data by connection point are not public |
| PJM, 1 Nov 2020 | UTC charged as a DEC at the sink; a netting version (paired INC and DEC) was rejected | New charge, not a change of base; no participant identity published. Used in scripts/pjm_utc_fee |
| ISO New England | Virtual demand nets across locations, virtual supply does not (FERC RM17-2, par. 19) | No dated change found; files hold submitted, not cleared, bids |
| SPP, NYISO, CAISO | SPP nets at a location; NYISO charges load; CAISO has netted since virtual bids began in 2011 (FERC RM17-2, pars. 17-21; ER10-1559) | No dated change of base found |
| ERCOT | Named day-ahead awards are public | No change of base found in one search |
| FTR collateral minimum per MWh (PJM, MISO, SPP) | A charge on capital, not a fee | No dated gross-to-net change found |
Ethereum is a market for block space, not a securities or power market. Its "positions" are changes to stored values made by
computer programs, among them token balances. The arithmetic of the billing base is the paper's: a flow is billed write by write
(gross) or on its net change within a transaction (net). The behaviour is that of programmers and users, not of traders alone. A
result here, either way, says little about the size of effects among trading desks.

## 1. The rule (verified)
- EIP-2200 (https://eips.ethereum.org/EIPS/eip-2200), in force from block 9,069,000 (EIP-1679), 8 December 2019, 00:25 UTC.
- Before: each storage write pays by itself: 20,000 gas from zero to non-zero, else 5,000; 15,000 refunded when cleared.
- After: only the change from the value at the start of the transaction pays the full price; other writes pay 800 and what was
  overpaid is refunded. A round trip 0-1-0 falls from 10,000 net gas to 1,600; x-y-x from 10,000 to 1,600. The rate for a position that
  is changed once is the same before and after: here, unlike MISO, the base changed and the rate did not.
- Netting unit: one storage slot, one transaction.
- Same-day changes: reading storage 200 to 800, BALANCE and EXTCODEHASH 400 to 700 (EIP-1884); input data 68 to 16 per non-zero byte
  (EIP-2028); two cryptographic precompiles cheaper. Controlled through c below, except the precompiles.
- The date was public weeks ahead, so programs could be prepared earlier. The text of EIP-2200 itself expects round trips to gain.

## 2. Data
One block drawn at random from every 100 (fixed seed), all transactions re-executed by a public archive node (eth.drpc.org, no
account), recording every storage write with the value before and after. Pre-change sample: blocks 6,620,000 to 9,068,999 (31 Oct 2018 on).
Post-change: to 5 April 2020 (120 days). Dropped: contract creations, plain transfers, and transactions with any failed or reverted call.
Seen before freezing: the pre-change blocks only. No later block was parsed (one was requested to test the node; only its first
characters were displayed). No published count of round trips before and after is known to me.
Days are UTC; timestamps inside a file of 50 blocks may be interpolated (error of minutes).

## 3. Definitions
Participant = contract called by the transaction. Position = one slot in one transaction whose value changed at least once. Two-touch =
changed at least twice. Exactly offset = two-touch and final value equal to the first. Windows: BENEFIT days -120 to -61, BASE -60 to -1,
POST 0 to 59 around 8 December 2019.
b_i = gas that contract i would have saved under the net rule in BENEFIT, as a share of gas paid. c_i = the same for the other repricings.

## 4. Primary estimates
A (exact offset). Unit: a contract on a day with at least one two-touch position (MISO: a participant in an hour with both sides). Value:
share of its two-touch positions that are exactly offset. Mean over units; log ratio POST to BASE. Percentile bootstrap over
contracts (1,999). Prediction: > 0. In MISO: log(27.3/14.3) = 0.65.
B (in proportion to the netting benefit). Contracts with at least 5 sampled transactions in BENEFIT and 3 in BASE. Growth
g = 2(P-B)/(P+B) of transactions per sampled block, OLS on b and c, HC3. Exits count as zero. Prediction: slope on b > 0.
C (entry). Contracts first seen in POST (none in the 120 days before, at least 3 transactions): share with an exactly offset position,
against the same share at the eight placebo dates pooled, one-sided Fisher test.
The estimators were chosen between alternatives (pooled positions, contract totals, weighting by size, activity limits) on pre-change data only,
by precision.

## 5. Precision and natural variation (precision.json; eight placebo dates every 30 days, 13 March to 9 October 2019)
A: standard error about 0.17, so the minimum detectable effect from sampling is 0.48. But the share also moves by itself: the placebo log
ratios are -0.23, -0.19, -0.02, 0.33, 0.54, 0.30, 0.04, 0.02 (s.d. 0.27). An effect the size of MISO's (0.65) is just outside this range.
B: 1,905 contracts, 277 with b of 2% or more at the last placebo date; standard error about 0.7, minimum detectable slope 1.9;
placebo slopes -1.36 to 0.68, mean about -0.6. A price elasticity of one would give a slope of about 1: B IS UNDERPOWERED.
C: placebo share 197 of 9,100 entrants (2.2%).

## 6. Decision rule
A SUPPORTS: interval above 0 and log ratio above every placebo (0.539). AGAINST: interval below 0 and below every placebo, or upper end
below 0.33 (half of MISO). Otherwise UNINFORMATIVE.
B SUPPORTS: interval above 0 and slope above every placebo (0.679). AGAINST: interval below 0 and below every placebo, or upper end below
0.5. Otherwise UNINFORMATIVE.
C SUPPORTS: p < 0.05 and share above every placebo share. Otherwise NOT SUPPORTED. C cannot change the verdict.
OVERALL: SUPPORTS if A and B both support; AGAINST if one is against and none supports; otherwise UNINFORMATIVE. A and B are always reported
separately.

## 7. Secondary (no weight)
Pooled positions; offset positions as a share of all positions; two-touch as a share of all positions; token contracts only (their
slots are mostly balances); days 60 to 119; stayers against new and departed contracts; change inside contracts; growth by three
groups of b; size-weighted version of B; stricter activity limit; monthly series.

## 8. Threats
Contracts cannot be edited once deployed, so A moves mainly through which contracts are used. Popular programs come and go (large
placebo movements). Safety locks that write and restore a flag are round trips by design and may spread for reasons of security.
One developer can own many contracts. A one per cent sample misses rare contracts, so "first seen" is approximate.

## 9. Code
core.py, build.py, analyze.py, main.py, precision.py, download.py frozen with this plan; selftest.py checks the gas rules on the 17 cases printed in
EIP-2200. Second implementation of A and B from the raw blocks: second.py, sharing no code; tolerance 1e-6. Deviations go to AMENDMENTS.md.
