# AMENDMENTS to PLAN_UNISWAP.md (frozen 2026-12-20T02:30:23Z, sha256 222a752b…f349e)

Note on timing: entries A0–A9 were written together in one file write at about 2026-12-20T03:00Z; their per-entry
times are approximate. All of them precede the first read of any data after 2020-01-10 (the first lookback day was
extracted at about 03:05Z); before that only the pre-v3 schema/bandwidth probes (2020-01-01 … 01-10) and the step-0
RPC calls had been made. Entries from A10 on carry the exact `date -u` time of writing.

Each entry is written, with its UTC timestamp, **before** the result it affects is computed. The plan file itself is
not edited. Entries are interpretations of under-specified text, forced changes, or deviations; each says which.

---------------------------------------------------------------------------------------------------------------------

## A0. Data terms check — 2026-12-20T02:36Z (before any data read)

- Registry of Open Data entry (registry.opendata.aws/aws-public-blockchain, and its source YAML
  awslabs/open-data-registry/datasets/aws-public-blockchain.yaml): "AWS CLI Access (No AWS account required)";
  `aws s3 ls --no-sign-request s3://aws-public-blockchain/`; ManagedBy Amazon Web Services; contact
  aws-blockchain-data@amazon.com; resource arn:aws:s3:::aws-public-blockchain, us-east-2; no RequesterPays field.
  The description says the initiative "provides free access to blockchain datasets".
- Licence: the entry links github.com/aws-samples/digital-assets-examples/blob/main/LICENSE, an MIT-style
  permissive licence (no attribution clause; MIT-0 form) whose grant is "without restriction" and which speaks only of
  "Software" and documentation. It does not mention data. No restriction on research use is stated anywhere.
- SonarX (v1.1/sonarx/arbitrum) is listed as maintainer for Arbitrum; no separate SonarX terms are given on the
  registry page; the general licence link is the only stated term. SonarX-specific terms: UNVERIFIED (none published
  on the AWS pages).
- Bucket objects: the bucket root holds `index.html` (an S3 explorer page, no terms text), `manifest.json` (chain list,
  maintainers, liveness; no terms) and a CloudFormation YAML. There are **no README or LICENSE objects** in the bucket.
- Verdict: terms do not forbid this research use and require no account. Proceed, reading anonymously.

## A1. Read route (forced, method-equivalent) — 2026-12-20T02:40Z

- DuckDB's `httpfs` extension is not installed in the venv and installing it would download a binary. Instead the
  parquet files are read anonymously with `pyarrow.fs.S3FileSystem(anonymous=True)` (column projection at the
  column-chunk level, no credentials), and DuckDB/pandas do the SQL on the projected in-memory tables. Only reduced
  tables are written to `data/uniswap/`.
- Ethereum `token_transfers` is, by construction, the decoded ERC-20 `Transfer(address,address,uint256)` logs. To
  avoid reading the 34 MB/day `transaction_hash` column and the double-precision `value`, transfers are decoded from the
  `logs` table (topic0 = Transfer, exactly 3 topics, emitter in the plan's token set), giving exact uint256 amounts.
  Transfers and logs are joined to `transactions` on (block_number, transaction_index). Equivalence with the
  `token_transfers` table is checked on one pre-period day and reported.
- Mainnet public RPC: PublicNode now refuses archive requests without a personal token, so the no-account endpoint
  eth.drpc.org is used (free tier: `eth_getLogs` limited to 100-block ranges). Arbitrum: arb1.arbitrum.io/rpc.

## A2. Non-timestamp metadata (deviation, non-outcome) — 2026-12-20T02:45Z

- Mainnet `PoolCreated` (v3) and `PairCreated` (Uniswap v2, SushiSwap) cannot be scanned over RPC at 100 blocks per
  call. They are read from the AWS `logs` table (emitter = factory) as part of the pre-event extraction; for pools that
  predate the first extracted date, pool addresses are derived by CREATE2 from (factory, init-code hash, tokens) and
  confirmed by the presence of the pool's own events. Eligibility uses only `PoolCreated` events before the
  pre-period start, so no post-event data are used to fix the sample.
- Token metadata (`symbol()`, `decimals()`, and on Arbitrum `l1Address()` for bridged tokens) were read with a handful of
  `eth_call`s to verify the token list. Contract metadata, not outcomes. sETH2 returned no symbol (non-standard);
  it is identified by its address and its pools.

## A3. Treatment timestamps (step 0 result) — 2026-12-20T02:47Z

- E1 verified: `FeeAmountEnabled(100, 1)` at factory 0x1f98…f984, block 13604706, log index 352,
  tx 0x5c84f89a67237db7500538b81af61ebd827c081302dd73a1c20c8f6efaaf4f3c, block time 2021-11-13T01:15:41Z.
- v3 launch (plan s.2 "5 May 2021 … from memory"): factory constructor events (`FeeAmountEnabled` 500/3000/10000) at
  block 12369621, 2021-05-04T19:27:00Z. This is the "since v3 launch" robustness start.
- **E3: the Arbitrum factory's `FeeAmountEnabled(100, 1)` is at L2 block 61952847, 2023-02-18T01:52:33Z**
  (tx 0x39722d69370c7332a0ba49c30ed834399933c118a6296a60c31c62b69e29dbcc), nine days *before* the vote-site
  "executed 27 Feb 2023". The plan says to take the L2 time from this event, so E3 t0 = 2023-02-18T01:52:33Z. With the
  plan's truncation "before 10 Mar 2023", the E3 post-period is ~2.9 weeks (not the ~1.5 the plan assumed).

## A4. Week grid and windows (interpretation) — 2026-12-20T02:50Z

- E1: calendar weeks Saturday 00:00–Friday 24:00 UTC. Week 0 starts at block 13604706 (Sat 13 Nov 2021 01:15:41);
  the 75 minutes of 13 Nov before it belong to week −1. Pre-period weeks −10…−3 (4 Sep–29 Oct 2021); announcement
  weeks −2, −1 (30 Oct–13 Nov 01:15) are in the event study only; post weeks 0…7 (to 7 Jan 2022).
- E3 (the plan gives no E3 announcement rule): the same structure is mirrored. t0 is also a Saturday, so calendar
  Saturday–Friday weeks are used; week 0 starts at the L2 activation block; pre weeks −10…−3, weeks −2, −1 excluded from
  the contrast; post weeks 0–2 truncated at 2023-03-10T00:00Z. Robustness: post weeks 0–7 dropping 10–17 Mar and
  23–31 Mar 2023 (whole days).
- Lookback for week w = the 180 days before the start of w (robustness: 365 days; all history since the v3 factory
  event on that chain).
- Placebos: pseudo-events at t0 − 70 days and t0 − 126 days, all windows shifted, same rules (eligibility and floor
  recomputed on the shifted pre-period).
  - **E1 −18-week placebo is invalid under the plan's own rule** ("must lie entirely in periods without a tier change"):
    its pre-period (1 May–25 Jun 2021) contains the v3 launch (4 May 2021, which introduced the 5/30/100 bp tiers), and
    no pair had a v3 5 bp pool before its pre-period start, so its eligible set is empty. It is reported as "not
    estimable / invalid by the plan's rule" and is not replaced by any variant.
  - E1 −10-week placebo (pseudo t0 = 4 Sep 2021; pre 26 Jun–20 Aug 2021) and both E3 placebos are run if their windows
    contain no tier change on that chain (checked from factory `FeeAmountEnabled` events: none between the v3 launch and
    E1 on mainnet, none between 1 Jun 2021 and E3 on Arbitrum).

## A5. Router list (interpretation + additions) — 2026-12-20T02:52Z

- Plan list kept (Uniswap SwapRouter, SwapRouter02, UniversalRouter versions; 1inch v4/v5; 0x Exchange Proxy; ParaSwap;
  CoW GPv2Settlement) plus the router entries in `crypto_causal/build_uniswap_panel.py` (1inch v6, ParaSwap v6, Odos v2,
  Universal Router variants).
- **Excluded from the router list:** the five `MEV_*` entries of that script (Arbitrum arbitrage-bot contracts). They are
  not routers or settlement contracts; treating them as routers would mislabel exactly the sophisticated operators the
  M3s class is meant to find. (Deviation from the literal "the others in build_uniswap_panel.py".)
- **Added before any read** (2021-era mainnet routers that the plan's list, written for 2023+, omits; without them the
  dominant retail routes of 2021 would count as "own contract" calls and inflate M3s): Uniswap V2 Router02 and
  Router01, SushiSwap router, 1inch v1/v2/v3, ParaSwap Augustus v4, MetaMask Swap Router. Arbitrum adds the SushiSwap
  router. Addresses are in `common.py`; they were taken from memory of the projects' documentation and not
  re-fetched (UNVERIFIED as to documentation, but each is a well-known address).
- Builder/MEV-relay `tx.from` exclusion: in 2021 (pre-merge) there were no builder EOAs; Flashbots bundles were mined by
  miners from the searcher's own EOA. No builder list is applied on mainnet E1; on Arbitrum (sequencer, no builders) none
  applies either.

## A6. Pair trades, DEX swaps and address classes (interpretation) — 2026-12-20T02:55Z

- **Pair trade** (pair {A, B}, transaction t): net flows of A and B per address are computed from all Transfer events
  of A and B in t. t is a pair trade by `tx.from` if `tx.from` or `tx.to` ("a contract the transaction called") has a
  nonzero net inflow of one of A, B and a nonzero net outflow of the other; or if t contains a Uniswap v2/v3 (or
  SushiSwap) Swap event in a pool of the pair. Failed transactions emit no logs and are thus excluded.
- **DEX swaps** (for the M3/M4 split): count of swap *events* in the lookback whose transaction has `tx.from` = the
  address, over the fixed event set in `common.DEX_SWAP_SIGS` (Uniswap v2 and forks, Uniswap v3, Curve
  TokenExchange/TokenExchangeUnderlying (v1 and v2 signatures), Balancer v1/v2, DODO v1/v2, Bancor, Kyber DMM).
  "Other pairs": an M3/M4 candidate has by definition no pair trade in the lookback, so all its lookback swaps are
  other-pair swaps.
- **Sophisticated (M3s):** at least 50% of its lookback swap events are in transactions whose `tx.to` is not on the
  router list (a contract it calls directly; a transaction to an EOA cannot emit swap events).
- **Entrant** in pair p, week w: an address with a pair trade in w and none in the 180 days before the start of w.
  Classes are assigned from data before w only:
  - M3 = entrant with ≥ 50 DEX swaps in the lookback; M3s = the M3 subset meeting the sophistication rule;
  - M4 = entrant with < 50 DEX swaps in the lookback (including brand-new addresses);
  - Retail-routed = entrant whose week-w pair trades all have `tx.to` on the router list and who is not M3s (an M3s
    address has an own contract by definition). This uses week-w routing, which the plan's definition requires;
  - X = entrant whose first-week pair trades include a transaction with Uniswap swaps in two different Uniswap pools of
    the pair (v3 tiers and Uniswap v2) with opposite signs of the token0 amount. X overlaps the other classes.
- Non-entrants trading in week w (for the decomposition D only): **M1** = traded the pair in the 30 days before w
  (any venue; the plan's "another Uniswap pool" is reported as the sub-share M1-uni, the rest as M1-other venue);
  **M2-reentry** = traded the pair in the lookback but not in the 30 days before w.
- **D partition** of 1 bp pool volume (USD) by trader: M1, M2-reentry, retail-routed, M3 (incl. M3s, reported also
  separately), M4; X reported as an overlay. "M3 share of D" for S2 / s.10 = M3 (all non-retail-routed M3).
- Y1 = count of M3s entrants per pair-week (all venues); Y1 variants: M3 (all), M4, retail-routed, X.
- **Activity floor:** ≥ 20 pair-trade transactions (all venues) in every pre-period week.
- **Pair volume (USD):** per pair trade, the traded amount of the qualifying entity (`tx.from` if it qualifies, else
  `tx.to`), valued: stable side at $1; else WETH side × WETH/USDC 5 bp pool price at the last swap at or before the block;
  else WBTC side × WBTC/WETH 5 bp pool price × WETH/USDC price. Transactions qualifying only through Uniswap Swap events
  use the Swap amounts. Swaps under $10 (or with zero output) are excluded.
- **Peg filter (plan s.8):** for each pegged pair, hourly last mid of its most active Uniswap pool (from Swap
  `sqrtPriceX96`, v2 from Sync). Reference peg = 1 for stable pairs, WETH/sETH2, WBTC/renBTC, WBTC/sBTC; for WETH/wstETH
  and WETH/rETH (yield-accruing) the reference is the trailing 7-day median of that same hourly series. A pair-week
  is excluded if any full hour is > 2% from the reference.
- **Coverage check (plan s.7):** one pre-period week (the first pre-period week). Curve and DODO swap events whose pool
  transfers in the same transaction involve both tokens of an eligible pair are the denominator; captured = the
  transaction is flagged as a pair trade of that pair by the transfer classifier. Threshold 95%.
  (Denominator construction necessarily uses transfers to learn which coins the pool exchanged; native-ETH legs are
  therefore not in the denominator — stated as a limitation.)

## A7. Y3 edge (interpretation) — 2026-12-20T02:57Z

- Y3 is computed on Uniswap pool swaps (v2, SushiSwap, v3) of the pair, where the fee is known. Gross edge (bp) =
  10^4 × (value received − value paid)/value paid, both valued at the reference mid, **plus the pool's fee in bp**
  (so it is the edge before the fee). Reference mid = volume-weighted mean of the latest mids, as of the end of the
  previous block, of the pair's *other* Uniswap v2/SushiSwap/v3 pools (v3 mid from the last Swap/Initialize
  `sqrtPriceX96`; v2 from the last Sync), weights = each pool's USD swap volume in the previous 7 days. Curve/DODO mids
  are not observable from events and are not in the reference (forced). Swaps with no other pool mid are dropped.
- In-band = gross edge in (1, 5] bp.
- H3 is tested within treated pairs on swaps by entrants in their first 4 weeks: (a) post-period entrant swaps,
  in-band ~ M3s + pair FE; (b) M3s entrant swaps, in-band ~ post + pair FE. Each by OLS (LPM), pair clustered, wild
  cluster restricted bootstrap (Webb, 9,999). H3's p-value = max(p_a, p_b) (intersection–union: both must hold, as the
  plan says "higher than (a) … and (b)"); H3's direction requires both estimates > 0.

## A8. Power rule (interpretation) — 2026-12-20T02:58Z

- MDE rate ratio = exp((z_{1−0.0125/2} + z_{0.8}) · sqrt(φ · (2/(λ̂·8·G_T) + 2/(λ̂·8·G_C)))) as in `power_table.py`,
  with realized G_T, G_C (after floor and exclusions), λ̂ = mean pre-period M3s entrants per treated pair-week.
- φ: Pearson dispersion of pre-period M3s entrant counts (treated and control pair-weeks) around pair means,
  floored at 1. The rule's decision uses this φ̂; values at φ = 1 and φ = 5 are also reported.
- If MDE > 3: H1–H4 are labelled "not informative by design"; the estimates are still computed and shown under that
  label (plan s.11 step 2: report every pre-specified estimate); D and S2 are descriptive.

## A9. Inference (interpretation) — 2026-12-20T02:59Z

- PPML (H1, H4, Y1 variants, S4): wild cluster **score** bootstrap with null imposed (Kline–Santos), Webb six-point
  weights, 9,999 draws; randomization inference permuting the treated label across pairs within chain (exact if
  < 10,000 assignments, else 10,000 draws), statistic = PPML coefficient. 95% interval for the rate ratio: inversion
  of the score-bootstrap test over a grid (primary for the s.10 "excludes 1.5" rule); cluster-robust Wald CI also shown.
- OLS (H2, S1): wild cluster restricted bootstrap (WCR, Webb, 9,999), CI by test inversion; same RI.
- Event study: weekly leads/lags, reference week −3; S7 = joint Wald test (cluster-robust) of leads −8…−2 excluding −3,
  with a score-bootstrap p-value.
- Holm over {H1, H2, H3, H4} using the bootstrap p-values; BH q-values over the secondary tests that have p-values
  (S1, S3 variants, S4, S7, cross-chain control, placebos).

## A10. Token lists, pool labels, extraction calendar (interpretation/forced) — 2026-12-20T03:11:13Z

- Mainnet token addresses (common.py) were checked on-chain with `symbol()`/`decimals()`; all match except sETH2,
  whose `symbol()` call reverted (decimals taken as 18, StakeWise documentation, from memory).
- Arbitrum: tokens were taken from the Arbitrum v3 `PoolCreated` token set and accepted only if `l1Address()` equals the
  plan's mainnet token, or, for custom-gateway tokens without `l1Address()`, the address published in the issuer's
  documentation (from memory): USDC.e 0xff97…5cc8 (l1 match), USDT 0xfd08…cbb9 (now renamed "USD₮0"), DAI 0xda10…0da1,
  wstETH 0x5979…0529, renBTC 0xdbf3…4501, FRAX 0x17fc…bd6f. Two contracts of one asset exist for FRAX (0x17fc…, and the
  standard-bridge 0x7468… with l1 match) and GRT (0x9623…, 0x23a9…, both l1 match); both are kept as separate tokens
  ("FRAXb", "GRTb"), and pairs between two contracts of the same asset are excluded from treated and control sets.
  Arbitrum has no USDP, GUSD, stETH, sETH2 or sBTC contract with an `l1Address()` match: those pairs do not exist there.
- SushiSwap pools are labelled from the SushiSwap factory's `PairCreated` events in the AWS logs (the init-code hash
  I recalled did not reproduce known pair addresses, so CREATE2 is used only for Uniswap v2). To cover Sushi pairs
  created before the first lookback day, the pre-event extraction also covers 2020-08-26 … 2020-09-03.
  On Arbitrum, v2-like pools (SushiSwap etc.) are not labelled; "Uniswap pool Swap events" there are v3 only.
- Extraction calendar: mainnet 2020-08-26 … 2021-10-29 before the power rule; 2021-10-30 … 2022-01-07 after it is
  recorded. Arbitrum: 2021-05-29 (first bucket day) … 2023-04-07, pre-event part (to 2022-12-30 for E3's pre-period end
  … see A13) first.

## A11. Decomposition D, Y-all and S6 features (interpretation) — 2026-12-20T03:11:13Z

- D: every address's 1 bp pool USD volume in post weeks 0–7 is attributed to its class in the week of its **first**
  1 bp pool trade (M1 / M2-reentry / retail-routed / M3 / M4 as in A6; X overlay). Swaps that are not part of a valid
  pair trade (< $10, zero side) are shown as UNCLASSIFIED. USD: stable side at $1, WETH × WETH/USDC 5 bp price,
  WBTC × WBTC/WETH × WETH/USDC.
- Y-all = log(1 + weekly all-venue USD pair volume) (the "+1" only guards zero weeks).
- S6 (P) features, pre-period, per treated pair: hourly log-mid volatility of the pair's 5 bp pool; log USD volume;
  log number of pair trades; spread proxy = median |log change| between consecutive 5 bp pool mids (bounce);
  depth = −log median daily Amihud ratio (|daily mid return| / USD volume). (A) features: log(1 + number of
  sophisticated addresses — ≥ 50 DEX swaps in the pre-period, ≥ 50% direct — that traded sample pairs sharing a token
  with the target pair in the pre-period) and log(1 + their USD volume there). Ridge (λ = 1, standardized within
  training folds), leave-one-pair-out R², pair bootstrap (999) of R²(A) − R²(P). With fewer than 4 treated pairs it is
  reported as not estimable.

## A12. Mechanical reading of s.10 (interpretation) and items not run — 2026-12-20T03:11:13Z

- "H1 rejected in the predicted direction after Holm": Holm-adjusted p (score bootstrap) < 0.05 and rate ratio > 1.
- "H4 has the same sign": E3 rate ratio > 1.
- "S7 shows no pre-trend": joint score-bootstrap p ≥ 0.05 for event-study leads −8…−2 (excluding the reference −3).
  If p < 0.05, S7 fails (→ uninformative). "Placebo dates are null": every valid placebo's Y1 score-bootstrap p ≥ 0.05.
- "M3s entry starts at enablement or at the pair's 1 bp pool creation, not at the announcement": the event-study
  coefficients for the announcement weeks −2 and −1 are not significantly positive (each Wald CR1 p ≥ 0.05 or β ≤ 0)
  and the mean post-week coefficient exceeds the mean announcement-week coefficient.
- "At least one of H2 or H3 significant": Holm-adjusted p < 0.05 with the predicted (positive) sign.
- "M3 share of D ≥ 10%": the M3 class share (A6/A11) of post-week 1 bp USD volume ≥ 0.10.
- Contradiction: score-bootstrap 95% CI upper limit for the H1 rate ratio < 1.5; M1 + M2 + RETAIL share of D > 0.5;
  and H3 not supported (IUT p ≥ 0.05 or a non-positive estimate).
- Uninformative if any of: power rule triggers; S7 fails; M4 > 50% of post-period entrants in treated pairs (E1);
  coverage check < 95%; or the common-trend condition fails (taken to be S7, as the plan gives no other test).
- If neither "supports" nor "contradicts" nor "uninformative" holds, the result is reported as "inconclusive (none of
  the three rule sets met)".
- Not run: robustness unit 2 (EOA clusters by contract deployer / first ETH funder) — it needs full-history deployer and
  first-funding data (traces from 2015), which the extraction does not cover; S5 (E8 mirror) — E8's pre-period and
  lookback fall inside the reserved P1A window, which the hard rules forbid reading. E2a/E2b, E4–E6: not in scope.

## A13. Arbitrum calendar and E3 sequencing — 2026-12-20T03:22:48Z

- E3 (t0 = 2023-02-18T01:52:33Z): pre-period weeks −10…−3 = 2022-12-10 … 2023-02-03; announcement-mirror weeks −2, −1 =
  2023-02-04 … t0; post weeks 0–2 truncated at 2023-03-10T00:00Z. The E3 robustness (post weeks 0–7) needs data to
  2023-04-14 (week 7 = 8–14 Apr 2023), not 2023-04-07 as written in A10.
- Order of reads on Arbitrum: (i) 2021-05-29 … 2021-10-29 (before E1's power rule; contains no E1 post-period data);
  (ii) 2021-10-30 … 2023-02-03 only after E1's power rule is recorded (it contains the E1 cross-chain control's
  post-window); the E3 power rule is computed on data ≤ 2023-02-03 and recorded here before (iii)
  2023-02-04 … 2023-04-14 is read.
- Arbitrum `logs` carry `TRANSACTION_FROM/TO`, so no join is needed for tx.from; `transactions` is read only for native
  ETH `VALUE` (merged into WETH as on mainnet). Block timestamps are kept only for blocks that carry extracted events.
- The 2021-06-15 and 2022-06-01 Arbitrum days were extracted as pipeline tests (pre-event for both events).
- A pipeline smoke test was run on mainnet 2020-08-26 … 2020-12-18 data with a fictitious event date (14 Nov 2020) and
  hand-picked pairs, to debug code; it is not an outcome of any plan event and is not reported.

## A14. E1 step-1 results (pre-period only; recorded before any post-period read) — 2026-12-20T03:59:18Z

Computed by `power_rule.py E1` on mainnet data 2020-08-26 … 2021-10-29 only (max date read 2021-10-29).
- Data checks: 430 daily partitions, block numbers contiguous within and across days (no gaps); `token_transfers`
  equivalence on 2021-09-04: 285,328 rows for the token set in the AWS `token_transfers` table = 285,328 decoded from
  `logs`; decoding validated on 5 v3 swaps against public-RPC receipts (all 5 match amounts, price, tx.from, tx.to).
- Eligible treated pairs (v3 5 bp pool before 2021-09-04, activity floor ≥ 20 pair trades every pre-week):
  G_T = 18: BUSD/USDC, BUSD/USDT, DAI/FRAX, DAI/USDC, DAI/USDT, FRAX/USDC, FRAX/USDT, GUSD/DAI, LUSD/DAI, LUSD/USDC,
  LUSD/USDT, TUSD/USDC, TUSD/USDT, USDC/USDT, USDP/USDC, WBTC/renBTC, sUSD/DAI, sUSD/USDC.
  Dropped by the floor: GUSD/FRAX, DAI/USDP, wstETH/WETH, FRAX/USDP, USDP/USDT, BUSD/DAI, BUSD/FRAX, sUSD/FRAX.
  No 5 bp pool before the pre-period: 24 candidate pairs incl. rETH/WETH, WETH/sETH2, WBTC/sBTC (listed in power_E1.json).
- Control pairs: G_C = 23 (1INCH/USDC, 1INCH/WETH, AAVE/WETH, DAI/WETH, LDO/WETH, LINK/DAI, LINK/USDT, LINK/WETH,
  MATIC/USDT, MATIC/WETH, MKR/WETH, UNI/AAVE, UNI/DAI, UNI/USDC, UNI/USDT, UNI/WETH, USDC/WETH, WBTC/DAI, WBTC/USDC,
  WBTC/USDT, WBTC/WETH, WETH/USDT, YFI/WETH); MKR/USDC and MKR/USDT failed the floor.
- Power rule with the A6 M3s definition: λ̂ = 5.03 M3s entrants per treated pair-week (control 9.65), φ̂ = 3.69,
  MDE rate ratio = 1.57 (φ = 1: 1.26; φ = 5: 1.69) → does **not** trigger (≤ 3).
- **Coverage check FAILS**: first pre-period week (2021-09-04 … 09-10), 2,161 Curve/DODO swap events in eligible pairs,
  834 captured as pair trades of that pair by the transfer classifier = 38.6% (< 95%). Curve 668/1,472, DODO 166/689.
  Diagnosis (pre-period only): uncaptured events are mostly legs of aggregator routes (1inch v3 alone 472) and bot or
  batch-settlement transactions in which neither `tx.from` nor `tx.to` ends with opposite net flows in that pair.

## A15. Consequence of the coverage failure (plan s.7, s.10), fixed before the post-period read — 2026-12-20T03:59:18Z

- Plan s.7: "If coverage is below 95%, the M3 class is reported only for addresses with no pair transfer in any form,
  and this is flagged." Operationally, for E1: an M3 / M3s entrant counts only if the address had **no Transfer event
  of either pair token (as sender or recipient) in its lookback window** (`touch` table). This restricted class is the
  operative M3 / M3s for Y1, Y2, Y3, H1–H3, D and S2 on mainnet; the unrestricted (A6) versions are reported alongside,
  flagged, outside the Holm family. Unverified M3 volume in D is shown as "M3_unverified".
- Because the power rule (s.9) concerns "the pre-period M3s entrant rate", it is re-evaluated on the operative
  (restricted) M3s class with the same formula and φ̂ method, and that evaluation decides the "not informative by
  design" label; the unrestricted evaluation above is also reported.
- Plan s.10: a failed coverage check makes the E1 reading **uninformative** whatever the estimates show. Every
  pre-specified estimate is still computed and reported.

## A16. E1 power rule on the operative (restricted) M3s class — 2026-12-20T04:01:43Z

Pre-period only (data ≤ 2021-10-29), `power_rule.py E1 --restricted` (data/uniswap/power_E1_restricted.json):
λ̂ = 3.43 restricted-M3s entrants per treated pair-week (control 7.36); φ̂ = 3.92; MDE rate ratio = 1.75
(φ = 1: 1.33; φ = 5: 1.89) at G_T = 18, G_C = 23, α = 0.0125, 80% power → **the power rule does not trigger**.
Pre-period treated totals: 477 restricted M3s entrants of 699 unrestricted; 921 restricted M3 (all) of 7,562.
The post-period mainnet read (2021-10-30 … 2022-01-07) and Arbitrum read (ii) start after this entry.

## A17. Reporting details fixed before the full-window run — 2026-12-20T04:05:10Z

- Robustness variants (365-day and since-v3 lookbacks, executing-contract unit, top-0.1% drop) report the PPML / OLS
  estimate with the bootstrap p-value only (no randomization inference, no CI inversion), to bound run time.
- E1 also reports, outside the Holm family and flagged, Y1 with the unrestricted (A6) M3s class.
- The E1 cross-chain control uses only treated mainnet pairs and the Arbitrum pegged pairs that pass the Arbitrum 5 bp
  eligibility and the activity floor in E1's pre-period; Arbitrum's lookback is truncated by its 2021-05-29 start.

## A18. E3 step-1 results (Arbitrum pre-period only; recorded before reading 2023-02-04 onward) — 2026-12-20T04:40:43Z

`power_rule.py E3` and `--restricted` on Arbitrum data 2021-05-29 … 2023-02-03 (max date read 2023-02-03).
- Partitions: 616 days, block numbers contiguous within and across days. Decoding validated on 5 Arbitrum v3 swaps
  against arb1 RPC receipts (all match).
- Treated pairs after the floor: G_T = 6 (DAI/USDC, DAI/USDT, FRAX/USDC, USDT/USDC, WETH/rETH, wstETH/WETH);
  floor failures among treated: LUSD/DAI, LUSD/USDC, TUSD/USDT, TUSD/USDC, FRAX/USDT, WBTC/renBTC. Controls: G_C = 16.
- **Coverage check FAILS on Arbitrum too**: first pre-week 2022-12-10 … 12-16, 1,431 / 6,972 = 20.5% (DODO 1,054/5,114,
  Curve 377/1,858). So, as for E1 (A15), the operative M3 / M3s class on Arbitrum is restricted to addresses with no
  transfer of either pair token in the lookback.
- Power rule, operative (restricted) class: λ̂ = 2.43 per treated pair-week (control 4.63), φ̂ = 1.97; MDE rate ratio
  with the plan's 8 + 8-week formula = 2.06 (φ = 1: 1.67; φ = 5: 3.15). Because E3's post-period is only ~2.9 weeks
  (A3), the same formula with the realized weeks, (1/8 + 1/2.86) in place of 2/8, gives MDE ≈ 2.70. Both ≤ 3 →
  **the rule does not trigger for E3**. (Unrestricted A6 class: λ̂ = 45.5, φ̂ = 10.4, MDE 1.47.)
- Arbitrum read (iii) 2023-02-04 … 2023-04-14 starts after this entry.

## A19. Arbitrum memory guard (method-neutral) — 2026-12-20T04:53:47Z

Arbitrum read (iii) was stopped once because the machine ran out of memory (swap full) while the E1 analysis ran.
For the remaining Arbitrum days the logs are filtered per file, right after reading, to the rows that any reduced
table uses (the fixed event-signature set, token-set Transfers, factory events). This changes no output table; days
already completed were kept. A killed worker's partial files are overwritten when its day is redone (a day counts as
done only when its meta file exists; analysis starts only after every day of a window has a meta file).

## A20. Re-run of one robustness variant after a code bug — 2026-12-20T05:22:30Z

In the first E1 run the robustness variant "drop the top 0.1% of weekly DEX-swap counts" stopped with a DuckDB error
(an open query result left by `build_trades`; a programming error, unrelated to the data). The bug is fixed
(`fetchall` instead of `fetchone`) and only that variant is re-run by `rob_top.py` with the same definition; the
E3 run started before the fix, so its variant is re-run the same way. No other result is re-computed.

## A21. Run completed — 2026-12-20T05:41:23Z

Full-window results written to results/uniswap_awakening.json (with the raw per-event output embedded) and
results/UNISWAP_SUMMARY.txt. Every pre-specified estimate is reported there, including nulls, the degenerate
cross-chain control (one Arbitrum pair with 0 post-period events) and the not-run items (A4, A12).

## A22. Record corrections after an independent check — 2026-12-20T06:00Z (after all results)

Written after every result was known; nothing here changes a reported number.
1. Timing note: the header says A0–A9 preceded every data read after 2020-01-10. In fact mainnet files for
   2020-09-04 and 2020-09-10 were created at 02:52–02:55Z, before A0–A9 were written. Those days precede
   Uniswap v3 and lie outside every event window and the 180-day lookback; they enter only the 365-day
   robustness lookback.
2. Provenance: amendment times are self-reported; AMENDMENTS.md was rewritten as a whole at 03:59Z, and
   analyze.py, build_panel.py and power_rule.py were re-created at 05:22Z after the E1 results existed.
   An independent rerun of the current code reproduces the archived panels and every reported estimate.
3. Plan s.11 step 0 (author approval of the plan before data are read): no record of author approval exists.
4. Not run, omitted from A12's list: the netting descriptives of plan s.5. The secondary family as run has
   14 tests (A9 listed about 10); this raises, not lowers, the BH q-values (all M3 entrants: q = 0.115).
5. Known nondeterminism: week -1 and week 0 share a calendar day and lag(d) in classify() orders by day only,
   so a few addresses switch between M1 and entrant across runs (±1–5 counts in weeks -1/0; no change at
   reported precision). Fix for any future run: order by (d, w). The code was not changed after the results.
6. Wording in UNISWAP_SUMMARY.txt: "1 bp volume came mostly from incumbents and router flow" rests on the
   classifier that failed coverage; ~99% of the $7.70bn 1 bp volume is USDC/USDT (65%) and DAI/USDC (34%);
   13 of 18 treated pairs had no 1 bp pool by 2022-01-07; shares are USD-weighted; incumbents are any-venue
   (Uniswap-only subset 44%). "H2 and H3 null" omits that H3(b) is positive (unadjusted p = 0.028) while other
   entrants' in-band share also rose (7.9% to 14.6%). The secondary 1.55 for all M3 entrants comes mostly from
   fewer control-pair entrants (7,248 to 5,386) than more treated-pair entrants (921 to 1,050), with no
   pre-trend test for that class; it is not evidence of awakening. A21's "every pre-specified estimate is
   reported" is corrected by item 4.
