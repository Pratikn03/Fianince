# dYdX fee holiday: plan for one exploratory test

Exploratory. Not registered anywhere, and it amends no registered file. Written and frozen before any account data after the event were read (see "What was already known").

## 1. Event (checked on chain governance records)
- Proposal 307, "Fee Holiday for BTC & SOL Markets - November 2025": `MsgSetMarketFeeDiscountParams`, charge_ppm = 0 for order books 0 (BTC-USD) and 5 (SOL-USD). Its start_time field is 2025-11-01, but it was submitted 2025-11-06 and passed 2025-11-07T19:17:37Z (block 62,396,482). **Fees went to zero at that block, not on 1 November.** Software v9.4, which introduced the feature, went live 2025-11-06T18:44Z (block 62,250,000).
- Proposal 320 passed 2025-11-28 and extended the zero fee to 2025-12-31; proposal 330 (January) failed; proposal 332 passed 2025-12-24 and extended it to 2026-01-31 23:59:59Z. The holiday therefore ran without a break for 85 days.
- Proposal 339 (passed 2026-01-24): BTC-USD and BONK-USD, February 2026. **SOL's fee returned on 2026-02-01 00:00Z; BTC stayed free; BONK became free.** Proposals 346, 370, 380, 384 extended BTC and BONK to 2026-06-30 (fees were charged by mistake 30 March 02:39Z to 1 April 00:00Z; refunded by 375). Proposal 389 (July, BTC) was rejected, so both fees returned 2026-07-01.
- Fees before: tier 1 pays 5 bp taker, 1 bp maker; higher tiers pay less, and the highest maker tiers receive a rebate. charge_ppm = 0 also removes the maker rebate.

**Things that changed at or near the same time**
1. Surge rebates, all markets. October: 100% of positive fees rebated to users of the official front ends and 50% to API traders. From 1 November: 50% to everyone. So for front-end users the fee after rebate was already near zero in October, then 2.5 bp in untreated markets and zero in treated ones. The change in the net fee is smaller than 5 bp for everybody, and for front-end users it is a rise in the controls rather than a fall in the treated markets. The kink in the fee charged at the time of the fill did vanish.
2. The $1M monthly pool for front-end users is paid in proportion to positive fees paid. A zero-fee market earns none of it (a trader says so in the forum on 8 November). This works against awakening in treated markets.
3. A trading league with prizes (proposal 300) from November, front-end users, all markets. Dynamic leverage and staking fee discounts (v9.4; staking tiers 14 November), all markets. Liquidation rebates from 1 December.
4. Default funding rate set to zero in about 34 other markets, 13-19 November (proposals 314-318).
5. The crash of 10 October 2025 and the chain halt after it fall in pre-event week -4.
6. 1 February 2026: Surge season 11 starts, with a BONK contest.
Items 1 (rebate level), 3 and 5 hit all markets and difference out only if they move log hazards equally. Items 2 and 4 do not.

## 2. What is tested, and what is not
Prediction: an account that sends no orders in a market is unseen until trading there becomes worthwhile. A proportional fee on each fill is a gross kink at zero. Removing it should make accounts dormant in BTC-USD and SOL-USD start trading them, more than accounts dormant in untreated markets start trading those. When the fee returns, the newly awakened accounts should stop more than incumbents.
This tests awakening after a gross kink is **removed**. It does not test netting: the fee was charged per fill before and is absent after, whatever an owner's subaccounts do. It cannot show that smooth or netted fees wake strategies. The split by number of subaccounts (section 7) is descriptive.
Relation to earlier work in this repository: an exercise called "Test 8" compares linear and smooth cost curves using dYdX and Uniswap trade data without accounts. Its results were not opened. This test uses a different question, period, unit (the account) and source.

## 3. Data
Source: historical chain state from a public archive node (`dydx-ops-archive-rpc.kingnodes.com`), no account needed.
- `SubaccountAll` at a past height: every subaccount and its open positions by market. Taken every 6 hours, at E-1s+6h*k with E = 2025-11-07T19:17:37Z. Pre-event k = -896..0 (28 March to 7 November 2025); post-event k = 1..452 (to 28 February 2026) and k = 828..1052 (2 June to 28 July 2026).
- The chain's hourly trade statistics (`Epoch` records of the stats module): taker and maker notional by address, all markets together.
The official indexer's account endpoint answers "GEOBLOCKED" from this machine. It was tried three times on a July 2025 date and then left alone; no route around it was used. Its market-level endpoints (trades without addresses, candles) are open and are used only for the detection check and volatility.

**What is measured.** A position in market m at a snapshot proves a fill in m. A round trip opened and closed between two snapshots is missed. So "awakening" here means *taking a position that lasts to a 6-hour mark*, and an owner who only trades intraday can be classed as dormant. The miss applies to all markets, but if free trading shifts owners to shorter holding the effect is understated, and rapid wash trading is mostly invisible. Pre-event size of the miss (validate.json, week of 12-19 September): SOL-USD: 34,629 trades in 13,769 blocks, 500 blocks drawn, 152 owners seen trading, 96% of them show a position in the 28 snapshots (95% of those seen once); BTC-USD: 93,917 trades in 46,204 blocks, 500 blocks drawn, 160 owners seen trading, 94% of them show a position in the 28 snapshots (92% of those seen once). Blocks are drawn, so frequent traders are over-represented.

## 4. Population
Every owner address in the chain state: a census, no sampling. Vault-module owners are excluded. Owners are integer codes; addresses stay outside the repository.
Weeks are 28 snapshots, counted from E. For market m and week w starting at snapshot s:
- **dormant in m**: no position in m at any snapshot in the 28 days up to s;
- **active** (primary risk set): dormant in m and traded something on dYdX in those 28 days;
- **inactive**: dormant, no trade anywhere in those 28 days, account exists at s; **new**: no account and no trade before the week (counted, no risk set);
- **awakening**: a position in m at one or more snapshots in week w;
- **incumbent in m**: held m in the 28 days up to s.
The primary risk set needs earlier trading elsewhere, so it can include migration between markets. The inactive group is the cleaner analogue of a strategy that sends no orders.

## 5. Markets
Treated: BTC-USD, SOL-USD. Controls, chosen from pre-event data only, leaving out any market changed by governance proposals 285-341 (wind-down, liquidity tier, isolated-to-cross):
- P1: every perpetual with at least 20 active-owner awakenings in each of the seven 4-week blocks of weeks -28..-1 (18 markets: ETH, DOGE, XRP, LINK, BNB, AVAX, ADA, SUI, LTC, DYDX, ATOM, AAVE, UNI, PEPE, DOT, NEAR, APT, JUP).
- P2: at least 12 in each of the last three blocks (39 markets: `controls.json`), then the minimum group size below.
How the P1 rule was reached: a first draft took the 30 largest markets; it let in newly listed and thin markets and needed an effect of about 7-fold to be detected. Five rules and five baseline lengths were compared on pre-event data and chosen for power. Their pre-trend and pseudo-event values were printed in the same output, so the choice was not blind to them (pre-trend p ranged from 0.047 to 0.184; the rule kept has the lowest).

## 6. Primary estimates
**P1, fee removal.** h(m,w) = awakenings / active dormant owners. delta(m) = log hazard over weeks 0..3 (7 November to 5 December) minus log hazard over weeks -8..-1, 0.5 added to counts. theta = mean delta of BTC and SOL minus mean delta of controls. exp(theta) is a ratio of ratios.
**P2, fee return.** SOL at 1 February 2026 (rev = snapshot 340). Among owners with a position change in m in the four weeks before rev: *awakened* = no position in m in the 28 days before E; *incumbent* = had one. *Stop* = no position change in m in weeks 2-4 after rev (week 1 is left out so that closing the position does not count as trading on). D(m) = stop rate of awakened minus stop rate of incumbents. D depends on how busy a market is, so the same quantity at a pre-event pseudo event with the same spacing (pseudo event k = -452, pseudo return k = -112) is subtracted. theta_R = that for SOL minus the control mean. Controls are the P2 list. Markets with fewer than 20 owners in any group are dropped; if SOL is, P2 is not estimable.

**Inference.** Only two markets are treated (one for P2), so owner-level standard errors would be wrong: shocks are common to a market. The p-value is the share of all relabelings of the treated pair (P2: treated market) among treated plus controls with an absolute statistic at least as large (two-sided). Floors: P1 1/190 = 0.0053 (18 controls, 2 treated), P2 about 1/30 = 0.033 (29 controls met the size rule in pre-event data). With Holm, P2 can only be rejected if P1 is rejected too. The 95% interval inverts the same test. The relabeling assumes that markets are exchangeable; BTC and SOL are the largest, so this is an approximation. Two checks: 17 pseudo events in time (weeks -20..-4, same estimator, pre-event data only; they overlap, so they are fewer than 17 independent draws) and an adjustment for volatility and size.
**Multiple testing.** Holm across P1 and P2. Secondary estimates: raw p and Benjamini-Hochberg q within the secondary family; they cannot change the verdict.

## 7. Secondary estimates (all reported)
BTC alone; SOL alone (floor 1/19 = 0.053 each, so neither can reach 5%); inactive owners; new owners; persistent awakenings (position on at least 3 days of the first 14) and one-off ones; without wash-like awakenings (at least 100k USDC traded that week with maker share 25-75%); owners with several parent subaccounts and with one; 56-day dormancy; dropping week -4 (crash), week -1 (rebate change), both; ten largest controls; controls without the funding change (none of the 18 changed, so this repeats P1); without ETH; the wider P2 control list; ETH as pseudo-treated (spillover); all 12 holiday weeks; incumbents' trading rate, and awakening minus it; adjustment for change in realised volatility and market size; BONK removal, February 2026; BTC at 1 February 2026 (still free: should be null); BTC and BONK return, July 2026 (no pseudo difference is possible, wound-down markets dropped). Event study, weeks -12..11.

The number of owners holding positions through several parent subaccounts at once is very small (about 20 at a time), so that split is not expected to say anything.

## 8. Pre-trend
Slope of the weekly treated-minus-control log hazard over weeks -8..-1, same relabeling test. Pre-event result, known before freezing: slope +0.117 per week, p = 0.047. **The pre-trend test already fails.** The weekly gap (treated minus control log hazard) averages about 1.57 over 28 weeks; in weeks -4 to -1 it is 1.86, 2.33, 2.27, 1.66. So after the 10 October crash dormant accounts came to BTC and SOL more than to other markets for about three weeks, and the gap was back near its mean in the week before the event. This looks like a hump, not a steady trend, but it cannot be proved. Pseudo events at weeks -5 and -4 give theta = +0.41 and +0.40 with no fee change. Removing a linear trend was tried on pre-event data and doubled the noise, so it is not used. Instead the decision rule asks for two further things (section 10).

## 9. Power (pre-event data only, `power.json`)
P1: the relabeling test rejects at 5% when |theta| is about 0.60; 80% power needs 0.87, that is, a relative awakening rate 2.4 times higher (mean over 17 pre-event dates). Pseudo events: s.d. 0.20, largest 0.41. **Only a very large effect, more than a doubling, can be detected reliably.** A plausible effect of 20-50% would most likely come out uninformative.
P2: s.d. of the triple difference across controls 0.30; 5% critical value about 0.55; 80% power needs 0.80, i.e. 80 percentage points of stopping. **P2 has almost no power for any plausible effect.** It is run and reported anyway.

## 10. Decision rule
P1: **support** if all hold: theta > 0; Holm p <= 0.05; theta above the largest pseudo event (0.41); and the same estimate with the long baseline, weeks -28..-1, is positive with p <= 0.05. (A pre-trend p above 0.10 cannot be asked for, because it is known to fail; the write-up must say so.) **Contradiction** if theta < 0 with Holm p <= 0.05, or if the upper end of the 95% interval is below log 1.25 (an effect of the predicted sign, if any, is under 25%). Otherwise **uninformative**.
P2: **support** if theta_R > 0 with Holm p <= 0.05. **Contradiction** if theta_R < 0 with Holm p <= 0.05, or if the upper end is below 0.05. Otherwise **uninformative**.
Overall: the prediction is *supported* only if both are; *partly supported* if P1 is and P2 is uninformative; *contradicted* if either is contradicted; otherwise *uninformative*. If P1 is supported but the inactive or the persistent estimate is not positive, the write-up must say that the effect is not shown to be awakening rather than migration or one-off use.
Even full support would not separate the fee from marketing of the free markets: the announcement and the fee change came together.

## 11. Code check on simulated data (`simulate.py`, 40 panels each, 2 treated + 22 control markets)
No effect: mean theta -0.03, rejected 5%, interval covered 95%. True theta 0.80: mean 0.73, rejected 100%, covered 97.5%. Return: no effect, mean -0.04, rejected 2.5%; half of awakened owners made to stop, mean +0.11, rejected 30%. P2 has a small negative bias and modest power.

## 12. What was already known at freezing
No account-level data dated after E had been analysed. Seen while checking the event: forum and press statements that volume rose in BTC and SOL during November ("SOL volume overtaking ETH", "positive results"), so a rise in *market volume* was known; that 281 addresses paid over 1 USDC in BTC or BONK fees on 30-31 March 2026; and current (December 2026) indexer market data. While testing access, one store query that looked historical returned the node's present state (December 2026); only record counts and the first few key prefixes were printed, and the files were deleted. No awakening count was seen.

## 13. Order of work
Freeze (hash, UTC time, commit), download k >= 1, run `run.py main`, then a separate second implementation of P1 and P2 from the raw files. Deviations go to AMENDMENTS.md with a UTC time.
