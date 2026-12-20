# PLAN_UNISWAP: do dormant strategies awaken when a lower fee tier appears? (pre-analysis plan, DRAFT)

**Date:** 19 December 2026. Drafted by an AI system for the authors. This is judgement, not independent review.

**Status:**
- **Exploratory and post hoc relative to the paper.** The paper's theory was written first. This plan was drafted
  afterwards, from the theory and from public documents.
- **Not registered with any external registry.** The only tamper evidence is a SHA-256 hash of this file, recorded
  before any outcome data are read. That shows the file was not changed afterwards; it does not show the plan came
  before the theory, or before what the authors already know (section 0).
- No outcome data (swaps, liquidity, volume or address activity in any event window) have been read for this plan.
- Running the plan needs the authors' approval (section 11).

Companion file: `EVENTS_AND_DATA_ACCESS.md` (events with sources, and the data-access table).

---------------------------------------------------------------------------------------------------------------------

## 0. What is already known, so cannot be "predicted"

Information already in hand:
- The 1 bp tier was proposed to pull stablecoin flow from Curve (3–4 bp) and DODO (1 bp). That rationale is in the
  governance post.
- The December 2026 audit notes industry reports of stablecoin volume moving to 1 bp pools.
- The audit also summarises a recent LP-side study of the 2025 fee switch that reports no large depth response. That
  study was not read, so this is UNVERIFIED.
- The Lehar–Parlour–Zoican paper (arXiv 2307.13772) documents fragmentation of liquidity across fee tiers. Low-fee
  pools trade more, and high-fee pools are deeper.

Consequence: a rise in 1 bp pool volume is expected and is **not** a test of the theory. The plan's informative content
is the **decomposition** of who enters (awakening versus migration versus new capital) and the **edge band** of those
who enter.

## 1. The theory and what an AMM can and cannot test

**Section 2 of the paper.** The relevant result is the gross-kink characterization (Theorem `thm:mf_clarke_char`).
Take a convex fee charged on each sleeve's own gross flow. A dormant sleeve stays at zero if its normalized marginal
profit g_k/μ_k is no larger than the fee's one-sided slopes at zero. Under richness, a kink of at least ḡ is also
necessary to keep every twin with unit profit up to ḡ dormant. Lowering the kink from τ_old to τ_new therefore wakes
exactly the sleeves with g_k/μ_k in (τ_new, τ_old]. Before the change, those sleeves were invisible in the public tape
(Proposition `prop:mf_invisibility`).

**Mapping to Uniswap v3.** A pool charges a proportional fee (1, 5, 30 or 100 bp) on each swap's input. That is a gross
L1 kink assessed per trade, which is the theorem's object.

Three mismatches are stated now, so they cannot be used later to explain a result away:
1. **A new tier adds a venue; it does not lower an existing fee.** The relevant kink is the cheapest one available
   for the pair. It falls only once a pool at the new tier exists and has liquidity.
2. **Gas is a fixed cost per transaction.** It is not a convex fee. The theorem's local argument (w → 0) is
   therefore not tested literally. What is tested is the qualitative prediction: strategies whose edge lies between
   the new and the old tier start trading the pair.
3. **The new pool also changes the public law.** It opens a basis between tiers. Strategies that start trading to
   arbitrage between tiers have woken because g(P_τ) rose, which is the law-shift channel of (H2) in Corollary
   `thm:mf_trilemma`. They have not woken because their own kink fell. The plan measures this group separately.

Not tested: the netting law (Theorem `thm:mf_netting_atom`), smooth fees (Lemma `thm:mf_smooth_imposs`), and (H1),
harm from awakening. See section 1.4 of the companion file. Netting measures in this plan are descriptive only.

## 2. Events and windows

**Primary events.**
- **E1:** 1 bp tier on Ethereum mainnet, verified on-chain at 13 Nov 2021 01:15:41 UTC, block 13604706.
- **E3:** 1 bp tier on Arbitrum. The L1 proposal was executed 27 Feb 2023. The L2 time must be read from the
  Arbitrum factory's `FeeAmountEnabled` event before any outcome read.

**Secondary events.** E8 (v4 protocol-fee activation, a mirror test), and only if the authors release P1A's test
window: E4 (Base 2/3/4 bp tiers) and E5/E6 (the fee switch). E2a/E2b (Polygon, Optimism) are run only if the
BigQuery route is approved.

**Windows for E1** (calendar weeks Saturday–Friday UTC; event week 0 starts at the block above):
- Announcement exclusion: 30 Oct 2021 (consensus check) to 12 Nov 2021. These weeks are kept in the event study but
  left out of the main pre/post contrast.
- Pre-period: the 8 full weeks ending 29 Oct 2021.
- Post-period: weeks 0–7 after enablement.
- Classification lookback: the 180 days before each week. Robustness: 365 days, and all history since 5 May 2021
  (the v3 launch; the date is from memory and UNVERIFIED, so take it from the factory deployment block).

**Windows for E3:**
- The post-period is truncated before 10 Mar 2023, which leaves about 1.5 weeks after the L2 activation. This avoids
  the USDC depeg of 10–13 Mar 2023 and the ARB airdrop of 23 Mar 2023. Both are widely reported; neither was verified
  here.
- Robustness: a post-period through week 7 that drops 10–17 Mar and 23–31 Mar 2023.
- E3 is a short replication. Its power is low (section 9).

**Placebo dates:** pseudo-events at −10 and −18 weeks before E1 (and E3). These use the same rules with the windows
shifted. They must lie entirely in periods without a tier change.

## 3. Units and samples

**Pair.** An unordered pair of token contracts on one chain. Wrapped and native ETH are merged as WETH. No other
merging is done.

**Venue.** Every pool that trades the pair on the chain: Uniswap v2/v3 at every tier, plus other DEX pools. Other DEX
pools are identified through ERC-20 transfers, so no list of venues has to be complete (see Y-all below).

**Unit of analysis:** pair × chain × week. **Cluster:** the pair.

**Eligible ("treated") pairs, fixed before any outcome read.**
- E1: pairs in which both tokens are USD stablecoins (USDC, USDT, DAI, FRAX, LUSD, TUSD, USDP, GUSD, BUSD, sUSD) or
  are pegged to the same asset (WETH/stETH, WETH/wstETH, WETH/rETH, WETH/sETH2, WBTC/renBTC, WBTC/sBTC). Token
  addresses are read from official token documentation or the contracts. That this list was live in 2021 is
  UNVERIFIED and is checked from contract creation dates only.
- To be included, a pair must have had a Uniswap v3 5 bp pool created before the pre-period starts.
- Pair eligibility depends on token type, not on outcomes. It must not depend on whether a 1 bp pool was later
  created.

**Control pairs.** Volatile pairs that had a Uniswap v3 5 bp pool before the pre-period. Token list: WETH, WBTC, USDC,
USDT, DAI, LINK, UNI, MATIC, AAVE, MKR, CRV, SNX, COMP, YFI, SUSHI, LDO, GRT, 1INCH, BAL, ENS. A pair is a control if
it is not on the pegged list.

Rationale: the theory places awakening mass where edges fall inside (1 bp, 5 bp]. That band is mostly empty for
volatile pairs at 12-second blocks.

**Cross-chain control (E1, secondary).** The same pegged pairs on Arbitrum during E1's windows, when Arbitrum had no
1 bp tier.

**Activity floor.** A pair is kept only if it has at least 20 swaps across all venues in every pre-period week. The
floor uses pre-period data only, and is applied identically to treated and control pairs.

## 4. Address classes (the identification core)

**Trader.** The EOA `tx.from` of the swap transaction. `Swap.sender` is usually a router, so it is not used.
- Robustness unit 1: the executing contract (the `Swap.sender`) when it is not on the router list.
- Robustness unit 2: a cluster of EOAs that share a deployer of that contract, or whose first incoming ETH came from
  the same funder.

**Router list.** Fixed before the read, from official documentation: Uniswap SwapRouter, SwapRouter02 and
UniversalRouter versions; 1inch v4/v5; 0x Exchange Proxy; ParaSwap; CoW GPv2Settlement; and the others in
`elevated_adaptive_ai/scripts/crypto_causal/build_uniswap_panel.py`, re-verified for mainnet.

**Pair trade (all venues).** A successful transaction in which `tx.from`'s address, or a contract the transaction
called, ends with a net inflow of one token of the pair and a net outflow of the other, according to the
`token_transfers` table. This captures Curve, DODO, Sushi, Balancer and others without a list of venue events. Any
Uniswap pool Swap event in the pair also counts.

**Entrant.** In week w, an address whose first pair trade in the lookback window falls in week w.

Each entrant is classified using only data from before week w:

| Class | Definition at entry | Interpretation |
|---|---|---|
| **M1, cross-tier migrant** | Traded the pair on another Uniswap pool earlier in the lookback, without a 30-day gap before w | Not an entrant: excluded from entrant counts, and counted in the decomposition only |
| **M2-reentry** | Traded the pair in the lookback but not in the 30 days before w | Churn or reactivation; reported separately |
| **M3, pair-dormant operator** | No pair trade in the lookback, but at least 50 DEX swaps in other pairs on the chain in the lookback. **Sophisticated** subset (M3s): at least 50% of its swaps go through a non-router contract it calls directly | **Dormant-twin candidate:** an existing operator that already had the capability, with zero activity in this pair, that starts. **Primary.** |
| **M4, new or thin address** | Fewer than 50 other-pair DEX swaps in the lookback (including brand-new addresses) | New capital, a redeployed bot, or retail. Ambiguous by design. |
| **Retail-routed** | Entrant whose pair trades go only through routers or the interface, with no own contract | Demand response. Not the theory's strategy. |
| **X, cross-tier arbitrageur** | Entrant whose first-week pair trades include a transaction that touches two Uniswap tiers of the pair with opposite signs | Law-shift awakening (the (H2) channel). Reported as its own class, overlapping M3/M4. |

Cross-venue migration out of Curve or DODO does not create M3 entrants, because those traders already traded the pair
on another venue. All-venue pair trades are what separate awakening from migration. If `token_transfers` misses some
venues (e.g. native ETH legs, or tokens with nonstandard events), those traders would be misread as M3. Section 7 has
a check.

The same rules apply in every week, before and after the event. Baseline churn (bot redeployment, new addresses)
therefore enters both periods and differences out.

## 5. Outcomes

**Primary.** Y1 is used for the event-time series; Y1–Y3 for the tests.
- **Y1:** count of M3s entrants per pair-week.
- **Y2:** share of the pair's all-venue weekly USD volume that comes from addresses that entered as M3s in or after
  the pre-period's first week, so that pre and post are built the same way. USD prices come from the pair itself for
  stable pairs, and otherwise from the WETH/USDC 5 bp pool price in the same block.
- **Y3:** among swaps by M3s entrants in their first 4 weeks, the share whose **gross edge** lies in (new tier, old
  lowest tier] = (1, 5] bp.
  - Gross edge is the swap's execution price against the reference mid at the same block.
  - Reference mid for stable pairs: the volume-weighted mid of the pair's other on-chain venues in the previous
    block.
  - Reference mid for pegged ETH/BTC pairs: the same, as no CEX reference fits them.
  - The comparison group is entrants of all other classes over the same weeks, and M3s entrants in the pre-period.

**Secondary:**
- **Y-all:** all-venue weekly pair volume (log). Theory: net new activity, so treated pairs rise relative to
  controls. Pure migration: no change, apart from a price-elasticity effect that cannot be separated. So a rise
  supports the theory only weakly.
- **D (decomposition):** shares of 1 bp pool volume from M1, M2-reentry, M3, M4, retail-routed and X.
- **Y1 variants:** Y1 for M3 (all, not only sophisticated), M4, retail-routed and X.
- **Mirror test (E8):** the count of v4-pool exits in the pair. An exit is an address active in at least 3 of the
  4 pre-weeks that is absent in post-weeks 1–4. Also its migration to the same pair's v3 pools, and the edge band
  (old fee, new fee] of exiting addresses.
- **Prices versus address features (the paper's composition claim, exploratory):**
  - Across treated pairs, predict the post-minus-pre change in Y1 by leave-one-pair-out ridge regression on two
    feature sets:
    - (P) pre-period public pool features: price volatility, volume, number of swaps, spread proxy, depth at mid;
    - (A) pre-period address features: the number of sophisticated operators active in pairs that share a token
      with the target pair, and their volume.
  - Report out-of-sample R² for each set and the difference, with a pair bootstrap.
  - Theory: dormant sleeves are invisible in the pair's own tape, while operators active elsewhere are visible in
    address records. Prediction: R²(A) > R²(P).
- **Netting descriptives (not a test of Theorem `thm:mf_netting_atom`):**
  - Population: entities active in at least 2 pools of the pair.
  - At billing cadences of block, hour and day, report p̂_atom = the share of bins in which the entity's other-pool
    flow in the pair is exactly zero.
  - Report κ̂ = the |flow|-weighted share of its 1 bp pool flow that falls in such bins.
  - These measure how much of the kink a hypothetical firm-netted fee would keep for these entities.
  - Also the share of entity transactions with opposite-signed swaps in the pair inside one transaction or block.
    Each such leg pays the fee gross today.

## 6. Hypotheses (signs)

H1–H4 form the primary family. Signs are for treated pairs relative to control pairs, post relative to pre.

- **H1 (E1):** Y1 rises (rate ratio > 1).
- **H2 (E1):** Y2 rises (difference > 0).
- **H3 (E1):** Y3 is higher for post-event M3s entrants in treated pairs than for (a) other entrant classes in the
  same weeks and (b) pre-period M3s entrants (difference > 0).
- **H4 (E3):** Y1 rises (rate ratio > 1). This replicates H1 on Arbitrum.

Secondary hypotheses:
- **S1:** Y-all rises.
- **S2:** the M3 share of D is at least 10% of 1 bp pool volume in post-weeks 0–7. This is descriptive; there is no
  test.
- **S3:** Y1 for M4 and for retail-routed entrants: no sign prediction (reported).
- **S4:** X entrants rise in treated pairs (sign +). This is the law-shift channel.
- **S5 (E8 mirror):** v4-pool exits rise and migration to v3 in the same pair rises (+). Exiting addresses' edges
  fall more often in (old, new] than those of stayers (+).
- **S6:** R²(A) − R²(P) > 0.
- **S7:** event-study coefficients in pre-weeks −8 to −2 are jointly zero (parallel trends). If this fails, H1–H4
  are reported as uninformative.

## 7. Estimation, inference and multiplicity

**Y1, H4, Y1 variants.**
- Poisson pseudo-maximum likelihood with pair and week fixed effects and a treated × post interaction.
- Event-study version with weekly leads and lags, with week −3 (the last full pre-announcement week) as reference.
- Standard errors clustered by pair.
- Because there are few clusters, the primary p-value is a **wild cluster bootstrap** (Webb weights, 9,999 draws,
  null imposed).
- Also reported: a randomization-inference p-value that permutes the treated label across pairs within the chain,
  using all permutations if there are fewer than 10,000, otherwise 10,000 draws.

**Y2 and Y-all.** OLS on the share and on log volume, with pair and week fixed effects, and the same inference.

**Y3.** Swap-level linear probability model of in-band on class × period, clustered by pair. Wild cluster bootstrap.

**Multiplicity.**
- The primary family {H1, H2, H3, H4} uses Holm–Bonferroni at familywise α = 0.05, two-sided.
- The secondary family uses Benjamini–Hochberg q-values and is labelled exploratory.
- Unadjusted and adjusted p-values are both reported in one table.

**Smallest effects of interest**, fixed now:
- Y1: rate ratio 1.5.
- Y2: 5 percentage points.
- Y3: 10 percentage points.
- A null is called "contradicting" only if the 95% interval excludes the smallest effect of interest (section 10).

**Checks run before outcomes are compared:**
- Partition completeness: block numbers are contiguous.
- Decoding is validated on 5 known transactions.
- Coverage of the `token_transfers` classifier: in a 1-week sample from the pre-period, the share of Curve and DODO
  swap events in eligible pairs that it captures. These venues' event signatures come from their documentation. If
  coverage is below 95%, the M3 class is reported only for addresses with no pair transfer in any form, and this is
  flagged.

## 8. Exclusion rules (fixed now)

- Failed transactions; swaps under $10 or with zero output; pools whose token has fee-on-transfer or rebasing
  behaviour (checked from contract code or documentation).
- Pair-weeks in which either pegged token traded more than 2% from its peg for at least 1 hour (computed from
  pre-specified on-chain prices).
- Router and settlement contracts as traders. Swaps whose `tx.from` is a known builder or MEV relay contract.
- Addresses in the top 0.1% of weekly swap counts are kept, but a robustness run drops them.
- Pairs with an activity floor failure (section 3).
- Days with incomplete data partitions.
- No other exclusions. Anything else added after the read is reported as a deviation, with both results.

## 9. Power (assumptions only; no event data used)

No pair counts or entry rates are known without reading data. The numbers below come from
`scripts/power_table.py` and use assumed values.

**(a) Minimum detectable effect, in standard deviations of the pair-level change**, at 80% power with G_C = 2 G_T:

| G_T (treated pairs) | α = 0.05 | α = 0.0125 (Holm, first of 4) |
|---|---|---|
| 5 | 1.53 | 1.83 |
| 10 | 1.09 | 1.29 |
| 20 | 0.77 | 0.91 |
| 40 | 0.54 | 0.65 |

**(b) Minimum detectable rate ratio for Y1** (Poisson, 8+8 weeks, α = 0.0125, φ = overdispersion). This ignores
between-pair heterogeneity, so it is a lower bound:

| λ (M3s entrants per pair-week) | G_T = 5, φ=1 / φ=5 | G_T = 10 | G_T = 20 |
|---|---|---|---|
| 0.25 | 6.2 / 59.7 | 3.6 / 18.0 | 2.5 / 7.7 |
| 1 | 2.5 / 7.7 | 1.9 / 4.3 | 1.6 / 2.8 |
| 5 | 1.5 / 2.5 | 1.3 / 1.9 | 1.2 / 1.6 |

What this means:
- E1 has a plausible eligible set of about 5–15 pegged pairs in late 2021, from the token list. That count is
  UNVERIFIED.
- So E1 can detect only large effects (a rate ratio of about 2 or more, unless entrants are frequent).
- E3, with about 1.5 post-weeks, is underpowered and serves only as a sign check.

**Rule fixed now.** Before any post-period read, count the eligible pairs and the pre-period M3s entrant rate λ̂.
This uses pre-period data only, read after the hash is recorded. If the minimum detectable rate ratio at the realized
G_T and λ̂ exceeds 3, H1–H4 are reported as "not informative by design". The decomposition D and S2 are then reported
descriptively only.

## 10. How results will be read

**Supports the empirical relevance of dormant awakening at a lowered gross kink.** All of the following:
- H1 is rejected in the predicted direction after Holm adjustment.
- H4 has the same sign.
- S7 shows no pre-trend, and the placebo dates are null.
- M3s entry starts at enablement or at the pair's 1 bp pool creation, not at the announcement.
- At least one of H2 or H3 is significant.
- The M3 share of D is at least 10%.

Even then, this is evidence that the mechanism operates. It is not a test of the theorem: the theorem is a
mathematical statement under its assumptions.

**Contradicts it.** All of the following:
- The 95% interval for the H1 rate ratio excludes 1.5.
- The new-tier volume is mostly M1/M2 migrants and retail-routed flow.
- The M3s entrants that do exist do not concentrate in the (1, 5] bp band.

That is, lowering the kink reallocates existing activity and wakes no detectable mass of pair-dormant operators.

**Uninformative.** Any of the following:
- the power rule in section 9 triggers;
- S7 fails;
- M4 (new or thin addresses) dominates entry and cannot be split, so awakening cannot be told apart from new capital
  or a bot redeployed under a new address (the robustness units in section 4 are the only partial remedy);
- the `token_transfers` coverage check fails;
- pegged and volatile pairs differ so much before the event that no common trend is credible.

**Prices versus address features (S6).** A positive gap is consistent with the paper's claim that public prices do
not certify composition. A zero gap with wide intervals says nothing. As in the Tick Size Pilot section, the sample is
small, so this is not presented as a test.

## 11. Procedure and approvals

0. **Before any outcome read:**
   - The authors approve this file. Its SHA-256 is recorded in a local note.
   - Treatment timestamps are read from the chain (`FeeAmountEnabled` on the Ethereum and Arbitrum factories;
     `PoolCreated` for the pair's 1 bp pools).
   - The data schema is probed on a date before Uniswap v3 existed.
1. Pre-period only: build the eligible sets, apply the activity floor, measure λ̂, run the coverage check, and apply
   the power rule. Record the outcome of the rule before reading any post-period data.
2. One run over the full windows. Report every pre-specified estimate, whether or not it is significant.
3. Write up as an exploratory, post hoc, unregistered on-chain check, with these limits stated:
   - an AMM is not the paper's market;
   - an address is not a strategy;
   - gas is a fixed cost;
   - the netting law and (H1) are not tested.
4. Do not run E4, E5 or E6 while P1A's test window (2024-07-01 to 2026-06-28) is reserved.
5. Do not claim author approval for any text that uses these results. Approval must be renewed after any text change.
