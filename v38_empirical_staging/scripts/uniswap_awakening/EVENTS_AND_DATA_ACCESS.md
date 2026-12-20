# Uniswap fee events and data access (scoping report, 19 December 2026)

Status: scoping only. No swap, liquidity, volume or address-activity data were downloaded or opened.
What was read: governance pages, contract source code (event definitions), documentation pages, data-access terms,
bucket and Hugging Face file listings (names and byte sizes only), and dataset cards.
Anything not confirmed from an official or primary source is marked UNVERIFIED.

Drafted by an AI system for the authors. It is judgement, not independent review.

---------------------------------------------------------------------------------------------------------------------

## 1. Events

### 1.1 A warning about dates

The Uniswap Foundation vote site (vote.uniswapfoundation.org) gives execution dates that disagree with the chain
in both cases checked:

| Proposal | Vote site "Executed" | On-chain (Etherscan transaction page) |
|---|---|---|
| #9, add 1 bp tier | 31 Dec 2021, 4:09 pm | 13 Nov 2021, 01:15:41 UTC, block 13604706 |
| #93, UNIfication | 29 Dec 2025, 5:43 am | 27 Dec 2025, 20:33:11 UTC, block 24106378 |

The forum thread headers repeat the vote-site dates. So every date below that is not marked "on-chain verified"
is UNVERIFIED. Each must be read from the chain before any outcome data are touched:
- for new fee tiers, the factory's `FeeAmountEnabled(fee, tickSpacing)` event on that chain;
- for the v3 protocol fee, each pool's `SetFeeProtocol` event;
- for v2, the `setFeeTo` call (the v2 factory emits no event for it);
- for v4, the PoolManager's protocol-fee events (event name UNVERIFIED).

For cross-chain proposals, the L1 execution time is not the L2 activation time.

### 1.2 Event table

Fee units: 1 bp = 0.01%. The v3 fee is fixed for each pool. A new tier therefore means a new pool for the pair, not a
lower fee on an existing pool.

| ID | Event | Date | Mechanism | Trader-facing fee change | Source | Prediction tested |
|---|---|---|---|---|---|---|
| E1 | 1 bp tier on Ethereum mainnet v3 | **13 Nov 2021 01:15:41 UTC, block 13604706 (on-chain verified)**. Forum proposal posted 2 Nov 2021; consensus check 30 Oct 2021. | Governance proposal #9 calls `enableFeeAmount(100, 1)` on factory 0x1F98431c8aD98523631AE4a59f267346ea31F984; `FeeAmountEnabled(100, 1)` is in log 352 of tx 0x5c84f89a…4f3c | A new pool option at 1 bp for any pair, beside the existing 5/30/100 bp pools. The lowest available kink for a pair falls from 5 bp to 1 bp once a 1 bp pool exists and has liquidity. | gov.uniswap.org/t/proposal-add-1-basis-point-fee-tier/14745; vote.uniswapfoundation.org/proposals/9; etherscan.io/tx/0x5c84f89a67237db7500538b81af61ebd827c081302dd73a1c20c8f6efaaf4f3c | **Primary.** Gross-kink characterization (Theorem `thm:mf_clarke_char`): sleeves whose normalized marginal profit lies in (1 bp, 5 bp] should leave dormancy in the pair. Pegged pairs (stablecoin/stablecoin, ETH/stETH-type) are where most edges fall inside that band. The governance post gives the rationale: take stablecoin flow from Curve (3–4 bp) and DODO (1 bp). So migration is the expected null channel and must be separated from awakening. |
| E2a | 1 bp tier on Polygon v3 | Vote site: executed 14 May 2022 (proposal #14). A forum reply dated 6 May 2022 says it was already executed. UNVERIFIED. | Cross-chain message through FxRoot calling `enableFeeAmount(100,1)` on the Polygon factory. The mainnet payload was not decoded on the page. | As E1, on Polygon | gov.uniswap.org/t/polygon-1bp-fee-tier/16488; vote.uniswapfoundation.org/proposals/14 | Replication of E1. **Confounded:** the window overlaps the May 2022 UST/Terra collapse (widely reported; not verified here from an official source). |
| E2b | 1 bp tier on Optimism v3 | Vote site: executed 5 Aug 2022 (proposal #23). A forum reply of 18 Jul 2022 says the tier was already enabled. UNVERIFIED. | Cross-chain message through the OVM L1CrossDomainMessenger | As E1, on Optimism | gov.uniswap.org/t/deploy-a-1bp-fee-tier-to-uniswapv3-on-optimism/16930; vote.uniswapfoundation.org/proposals/23 | Replication of E1. Optimism is not in the no-account AWS bucket (section 2). |
| E3 | 1 bp tier on Arbitrum v3 | Vote site: executed 27 Feb 2023, 10:47 pm (proposal #32), tx 0x199b729d…8728. The L2 activation time is UNVERIFIED (retryable ticket). | `createRetryableTicket` to Arbitrum factory 0x1F98…F984 with calldata `enableFeeAmount(100, 1)` (selector 0x8a7c195f, args 0x64, 0x01) | As E1, on Arbitrum | gov.uniswap.org/t/rfc-enable-a-1bp-fee-tier-for-uniswapv3-on-arbitrum/20116; vote.uniswapfoundation.org/proposals/32 | **Second primary (replication).** Same prediction as E1. **Confounds:** the USDC depeg of 10–13 Mar 2023 and the ARB airdrop of 23 Mar 2023, which brought a large wave of new addresses. Both are widely reported; neither was verified here. The usable post-window is therefore short. |
| E4 | 2, 3 and 4 bp tiers on Base v3 | Vote site: executed 20 Sep 2024 (proposal #69); proposed 5 Sep 2024; RFC 31 Jul 2024. Tick spacings UNVERIFIED. | Cross-chain message to Base | Intermediate kinks between 1 and 5 bp for volatile pairs. The stated target is ETH/USDC, competing with Aerodrome's 4 bp pool. | gov.uniswap.org/t/rfc-proposal-to-active-2-3-4-bps-fee-tiers-on-base/24346; vote.uniswapfoundation.org/proposals/69 | Finer test of the band prediction: entrants' edges should fall between the new and the old tier. Cross-venue migration from Aerodrome is the named alternative. **Overlaps the reserved P1A test window** (section 1.3). |
| E5 | Protocol-fee switch, Ethereum mainnet (UNIfication) | **27 Dec 2025 20:33:11 UTC, block 24106378 (on-chain verified, proposal #93)**. Discussion posted 10 Nov 2025; on-chain 18 Dec; voting from 19 Dec 2025. | v2: `setFeeTo(TokenJar)` on v2 factory 0x5C69…aA6f, so the protocol takes 0.05% of the 0.30% fee. v3: factory owner set to V3FeeAdapter 0x5E74C9f4…867d. v3 pool fees were switched on per pool, for an allowlisted pool set covering 80–95% of LP fees, through a Merkle-root allowlist and `triggerFeeUpdate`; each pool's activation time comes from its `SetFeeProtocol` event. v3 shares: 1/4 of LP fees on the 1 and 5 bp tiers, 1/6 on the 30 and 100 bp tiers. **The forum notes that the contract-spec defaults (10,8,6,4) do not match these fractions.** Same transaction: 100M UNI burned. | **None for traders.** The swap fee is unchanged; LPs receive less. **Confound:** the Uniswap Labs interface fee was set to 0% effective 27 Dec 2025, the same day (from a search snippet of support.uniswap.org; the page itself returned HTTP 403, so UNVERIFIED). | blog.uniswap.org/unification; gov.uniswap.org/t/unification-proposal/25881; vote.uniswapfoundation.org/proposals/93; etherscan tx 0x091f0083…2c1e; developers.uniswap.org/docs/protocols/protocol-fee/concepts/fees | The law-shift channel of (H2) in Corollary `thm:mf_trilemma`: the rule changes the public law (LP depth), not the sleeve's own fee. Awakening happens only if g(P_τ) rises above the unchanged gross kink. It needs a first stage (a depth change). The audit summary reports a recent LP-side study finding no large depth response; that study was not read, so UNVERIFIED. **Overlaps the reserved P1A test window.** Secondary or descriptive only. |
| E6 | Protocol-fee expansion: all mainnet v3 pools plus 8 chains (Arbitrum, Base, OP Mainnet, Celo, Soneium, X Layer, Worldchain, Zora) | Vote site: #94 executed 7 Mar 2026 8:44 am; #95 executed 8 Mar 2026 3:49 pm. Temp check posted 18 Feb 2026. UNVERIFIED on-chain. | V3OpenFeeAdapter (mainnet 0xf2371551…bF5A): each pool takes its tier default, applied by a permissionless `triggerFeeUpdate`. On the L2s, v2 `feeTo` is set to the TokenJar. | None for v2/v3 traders (LP share only) | gov.uniswap.org/t/temp-check-protocol-fee-expansion-eight-more-chains-and-remaining-mainnet-v3-pools/26035; vote.uniswapfoundation.org/proposals/94, /95 | As E5, with staggered timing across chains and pools. It is a better control structure than E5 because the remaining mainnet pools are the "not yet treated" group of E5. **Overlaps the reserved P1A test window.** |
| E7 | Protocol-fee expansion to BNB Chain, Polygon, Celo | Vote site: 1 Jun 2026 (#96). UNVERIFIED. | As E6 | None for v2/v3 traders | vote.uniswapfoundation.org/proposals/96 | As E5/E6 |
| E8 | v4 protocol-fee activation | Vote site: #100 (Part 1: Ethereum, Arbitrum, Base, BNB, Polygon, Optimism, Robinhood Chain) executed 27 Jul 2026, 8:00 pm, time zone not stated. Part 2 (5 more chains) has no number. UNVERIFIED. The fee is pushed to each pool by a permissionless batch update, so pool timings are staggered. | V4FeeAdapter set as ProtocolFeeController on each PoolManager. Static-fee and CCA pools follow a curve (e.g. 5 bp LP fee gives 1.25 bp protocol fee; 30 bp gives 5 bp). Aggregator-hook pools pay a flat 10 bp (3 bp on Base). | **An increase for v4 swappers.** In v4-core `Pool.swap`, `swapFee = protocolFee == 0 ? lpFee : calculateSwapFee(protocolFee, lpFee)`, commented "LP fee + protocol fee". The protocol-fee docs say the fee is "additive to the swapper". The temp check calls it "a share of the LP fee". The source code settles it as additive, unless a hook lowers the LP fee. | gov.uniswap.org/t/temp-check-activate-v4-protocol-fees/26162; vote.uniswapfoundation.org/proposals/100; github.com/Uniswap/v4-core src/libraries/Pool.sol and ProtocolFeeLibrary.sol | **Mirror test** of the gross-kink characterization: raising the gross kink on an existing pool should send active sleeves with unit profit in (old, new] back to dormancy in that pool. They should move to the same pair's v3 pools, where the trader fee did not change. This is the only event in the list that raises a trader-facing kink on existing pools. It falls after the P1A test window. Secondary. |
| E9 | v4 fee-policy upgrade | Vote site: 17 Dec 2026 (#104). It "keeps most existing fee levels unchanged" and sets the global default fee to 0. | `setPolicy` on V4FeeAdapter per chain | Small or mixed | vote.uniswapfoundation.org/proposals/104 | Too recent (2 days ago) and too small. Excluded. |
| E10 | Uniswap Labs interface fee (front end only, not the protocol) | 0.15% from 17 Oct 2023 on swaps where both tokens are on a list (ETH, WETH, USDC, USDT, DAI, WBTC, …), excluding stable-to-stable swaps; later raised to 0.25%; 0% from 27 Dec 2025. All from news and search snippets; the official support page returned 403. UNVERIFIED. | Collected in the output token by the Labs interface and router | Raises the kink only for users of the Labs interface, who are mostly retail | theblock.co/post/257798; support.uniswap.org/hc/en-us/articles/20131678274957 (not readable) | Not a dormant-strategy test: bots do not use the Labs interface. Relevant only as a **confound for E5**, which falls on the same day. Excluded. |

### 1.3 Conflict with the reserved P1A test window

`ceiling_suite/p1_empirics/p1a_liquidity/P1A_liquidity_spec_DRAFT.md` reserves Uniswap v3 data from 2024-07-01 to
2026-06-28 as P1A's test window. That data is to be read "only after registration". Arbitrum and Base pools are named
as likely additions. P1A's development window (2024-01-01 to 2024-06-30) has already been read on mainnet.

E4, E5, E6 and E7 fall inside the reserved window on the chains and pairs that P1A would use. Reading them for this
test would spend P1A's holdout. **E1 and E3 do not overlap. E8 falls after the window**, although P1A could still
want to extend into it. This is the main reason the plan makes E1 and E3 primary.

### 1.4 What none of the events can test

- **The netting law (Theorem `thm:mf_netting_atom`) and branch (B).** Every Uniswap fee is charged per swap on that
  swap's own input, which is gross billing. No event changed the billing base from gross to netted. Batch systems that
  net orders (CoW Protocol, UniswapX fillers) net across unrelated users, not inside one firm. The December audit
  rejected that route. Netting measures can therefore only be descriptive.
- **Smooth fees (Lemma `thm:mf_smooth_imposs`, branch (A)).** No event introduced a fee with zero slope at zero.
  v4 dynamic-fee hooks could in principle do so, but no dated, rule-wide event exists.
- **(H1), harm from awakening.** No safety functional is observed. The plan measures awakening, not harm.

---------------------------------------------------------------------------------------------------------------------

## 2. Data access

Window sizes assume E1: a 180-day classification lookback, 8 pre-weeks and 8 post-weeks, about 292 days in all
(about 1.9M mainnet blocks). The byte counts are S3 object sizes from bucket listings; no file was opened.

| Source | Account or key needed? | Terms / license | Rate limits | Coverage relevant here | Approx. size for E1 | Verdict |
|---|---|---|---|---|---|---|
| **AWS Public Blockchain Data**, s3://aws-public-blockchain (us-east-2). `v1.0/eth/` is maintained by AWS; `v1.1/sonarx/{arbitrum,base}/` by SonarX. | **No.** `aws s3 … --no-sign-request` or plain HTTPS; listing worked anonymously. | Registry page: free, governed by the license in github.com/aws-samples/digital-assets-examples, which is MIT-0. That license text covers the code. Whether it also covers the data, and SonarX's own terms for v1.1, are UNVERIFIED. | None stated; S3 egress is free for an anonymous requester, to the best of my knowledge (UNVERIFIED). | Ethereum tables: blocks, transactions (with `from_address`, `to_address`, `receipt_status`), logs (address, topics, data), token_transfers, traces, contracts. Daily Parquet files from 2015-08-08 onward. Arbitrum (logs, receipts, transactions, transfers, traces) from 2021-05-29; Base likewise. Polygon and Optimism are **not** in the bucket. | Mainnet logs: one file per day, 207 MB (2021-11-13) to 324 MB (2021-10-01), so about 60–100 GB for E1. Transactions: 316 MB/day in Nov 2021 including the large `input` column; reading only the needed columns cuts this a lot (UNVERIFIED until measured). Arbitrum logs: about 0.3 GB/day in Feb 2023 (3 of the files listed). Base logs: 3.3 GB/day (36 files) in Sep 2024. | **Recommended** (no account) |
| **Google BigQuery public crypto datasets**: legacy `bigquery-public-data.crypto_ethereum`; Blockchain Analytics datasets for Ethereum, Arbitrum, Optimism, Polygon; Base as `base-data-pdp.base_mainnet` (inferred from a console link) | **Yes**: a Google account and a Cloud project, accepting Google's terms. The sandbox needs no credit card. The first author **already used** this route in Colab for P1A (Nov 2026). | Google Cloud terms; Blockchain Analytics is "Pre-GA … as is". | Sandbox: 1 TiB of queries a month, 10 GiB lifetime storage, tables expire after 60 days. | All chains needed, including Polygon and Optimism. Legacy-dataset freshness after mid-2024 is UNVERIFIED, though P1A read 2024 data from it. | Not estimated. Must be measured by dry run. E1 likely uses a large share of one month's 1 TiB because the logs table is scanned by date partition (UNVERIFIED). | Best option **if** the user is willing to use the existing Google account. Not a no-account route. |
| **Public JSON-RPC endpoints**: PublicNode (no account) and the Arbitrum Foundation's arb1.arbitrum.io/rpc | **No** for basic calls. PublicNode archive requests need a token. | PublicNode: "free to use without an account"; terms page not read. Arbitrum docs: "No uptime, latency, or rate-limit guarantees", for development and low-volume reads. | Shared rate limits; `eth_getLogs` block-range limits not stated (UNVERIFIED). | Any chain. `eth_getLogs` filtered by address and topic returns only matching events, so it is good for treatment-defining events. Getting `tx.from` for every swap needs one receipt or transaction call per transaction or block. | Treatment events: a handful of calls. The full E1 panel needs about 1.9M block-receipt calls (infeasible on a shared endpoint). | Use only for step 0: reading `FeeAmountEnabled`, `PoolCreated` and `SetFeeProtocol` timestamps. |
| **The Graph** (Uniswap v3 subgraph; its Swap entity has an `origin` field) | **Yes**: an API key from Subgraph Studio, which needs a wallet connection. The hosted service shut down on 12 Jun 2024. Pay-per-query with USDC on Base (x402) needs no key but needs a funded wallet. | The Graph terms | Free plan has a monthly query allowance; the number is not on the billing page (UNVERIFIED; older sources say 100,000/month). | Ethereum and L2 subgraphs | — | Not recommended: needs a key or a wallet. |
| **Dune** | **Yes**: an account. Official docs say the free plan is view-only (no query execution, no API); a 7-day trial gives 2,500 credits. | Dune terms | Credits | All chains, decoded Uniswap tables | — | Not recommended: needs an account, and paid use after the trial. |
| **Hugging Face Hub** (searched through the public API, metadata only) | **No** for public, ungated datasets | Per dataset | — | Nothing fits. `arthurneuron/USDC-WETH-Uniswap-V3-2021-to-2023` (MIT, 446 MB CSV): its download script pulls pool-level block snapshots of one USDC/WETH pool from the old hosted subgraph, with no addresses. `yssf-io/eth-usdc-uniswap` (MIT, 17 MB, 2024): card empty, contents unknown. `Zenodo-ML/Graph-Neural-Networks-Bridge-Swap-Link-Prediction-Uniswap-v3` (card license "other", source cc-by-4.0, 3.0 GB): liquidity transactions and hourly pool data, not swaps by address. `Chainticks/dex-swaps` (CC-BY-4.0, 157 MB, daily partitions, first file 2026-05-11): chain and protocol coverage UNVERIFIED. `DataStore/*`: fewer than 1K rows. | — | Not usable for E1/E3. Chainticks might cover E8; check its manifest first. |
| **Kaggle** | **Yes**: the official kaggle-api README says "First, you will need a Kaggle account", and downloads need an API token. | Per dataset | — | Not searched (the site needs JavaScript and sign-in to download) | — | Not recommended |
| **Binance public data** (data.binance.vision), for CEX reference prices | **No** | Terms not read (UNVERIFIED) | — | Spot klines, including 1s for later years (coverage per date UNVERIFIED) | Small | Optional, for the edge measure |

**Recommendation.** The cheapest feasible route with no account is the AWS Open Data bucket:
- Ethereum mainnet (`v1.0/eth`) for E1;
- Arbitrum (`v1.1/sonarx/arbitrum`) for E3;
- a public RPC endpoint only for the step-0 treatment timestamps.

Use DuckDB over HTTPS with column projection, in an empty working directory, running Python with `-I`. Before any
event-window read:
1. Probe the schema on one date before Uniswap v3 existed (for example 2020-01-01), so that no outcome can be seen.
2. Check partition completeness against the blocks table.

Polygon (E2a), Optimism (E2b) and the full staggered cross-chain design would need BigQuery, which needs the user's
existing Google account. The user must decide whether to use it; it is not a no-account route.
