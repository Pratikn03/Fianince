# Exploratory on-chain study: leverage take-up on GMX v2 (Arbitrum, 10 May to 24 June 2024)

A description of who used higher leverage after the venue raised the largest leverage it offered, in 14 of 17 perpetual
markets, on 29 May and 7 June 2024. It covers 130,072 position changes by 12,369 addresses.

**Status.** Unregistered and exploratory. Run in December 2026, after every other result of the paper was known. No
specification was fixed in advance for the first two scripts; the two check scripts list their design in the docstring and
are post hoc. The study tests no theorem, prediction or registered hypothesis. The venue chose which markets to raise, when
and by how much, so comparisons between markets are descriptive. Where this folder and the paper differ in wording, the
paper governs.

## Files

| File | Content |
|---|---|
| `download_gmx_v2.py` | Download from the public GMX index. The hosted index can change; the hashed files in `data/` are the record. |
| `data/` | 18 market files and `DOWNLOAD_MANIFEST.json` (SHA-256). GMX/USD was listed on 29 May and is not used. |
| `data/gmx_parameter_events.json` | Contract parameter changes in the window: event logs and stored values, read on 12 December 2026. Source of the schedule below; no script reads it. |
| `analyze_gmx_shock.py` | First stage, five markets; writes `results/gmx_v2_empirical_pilot_results.json`. The appendix uses its high-frequency fits. |
| `run_full_gmx_study.py` | 17 markets; writes `results/gmx_v2_full_17market_results.json` and the figure. |
| `gmx_robustness_1212.py` | Checks added afterwards; writes `results/gmx_robustness_1212.json`. |
| `gmx_round15_1212.py` | Address counts, concentration, records above the limit, schedule; writes `results/gmx_round15_1212.json`. |

## How to run

From the repository root, in this order (no arguments, no network; numpy, pandas, scipy, matplotlib). Each script
overwrites its own result file.

    .venv/bin/python exploratory_dex_shock/analyze_gmx_shock.py
    .venv/bin/python exploratory_dex_shock/run_full_gmx_study.py
    .venv/bin/python exploratory_dex_shock/gmx_robustness_1212.py
    .venv/bin/python exploratory_dex_shock/gmx_round15_1212.py

## The schedule

The scripts hold the schedule as constants. "Cap" in the scripts is the largest leverage the web interface
offered (50x before; 100x, 75x or 60x after). The contract enforces a minimum collateral factor, and the interface offered
half of the leverage that factor implies. Two transactions changed the factor: `0x721e9d66...652e` (29 May 2024, 14:10:40 UTC;
BTC, ETH and their single-token pools) and `0xf443787a...6bf2` (7 June 2024, 13:12:14 UTC; the ten others), from 1% to 0.5%
(0.667% for ARB; 0.833% for AVAX, ATOM and UNI). AAVE, NEAR and OP stayed at 1%. The contract therefore allowed up to about
100x before the change, so records above 50x were possible then. The second transaction also changed price-impact parameters in
BTC, ETH, their single-token pools, SOL and LINK. Full hashes are in
`gmx_round15_1212.py` and `data/gmx_parameter_events.json`. The clock times in the scripts
(14:12 and 13:23 UTC) are the minutes of the first increases above 75x after each change, 80 seconds and 10 minutes 46 seconds
after the transactions; they enter only the counts of records before and after the change, since the windows leave out both days.

## Key names that predate the paper's wording

The keys and labels in the saved JSON files are kept so that the files stay identical. Read them as follows.

| Key or label | Meaning |
|---|---|
| `EXPLORATORY_ONCHAIN_NATURAL_EXPERIMENT`, `shock` | An exploratory event description. Nothing was assigned at random. |
| `EXPLORATORY_POST_CLOSURE_PILOT` | First stage, run after the other results of the paper were closed. |
| `test1` ... `test5`, `horse_race`, `paper1_...` | Section labels. None is a test of the paper. |
| `treated`, `never_treated_50x_controls` | Raised markets; the three markets left at 50x in the sample window. |
| `placebo`, `pretrend_placebo_W0` | Split check inside the first window. |
| `price_only_market`, `price_only_plus_dosage`, `w0_price_...` | Market-level features (limit change, volume, volatility, gap to the oracle price), one value per market. Not a price-only model. |
| `wallet_tagged_...` | Features from the address's own earlier leverage. |
| `NEW_fresh_wallet`, `NEW_post_shock_wallet`, `no_W0_record` | No position increase in 10 to 28 May. It can be an old address, a new trader or a second address. `unique_wallets` beside it counts only addresses with an increase above 55x. |
| `H_cap_constrained_ge35x`, `L_unconstrained_lt15x` | Highest leverage in the first window at least 35x, or below 15x. Whether the limit bound them is not observed. |
| `Algo_ge15`, `Retail_lt15` | At least 15 records in the first window, or fewer. |
| `se_day_boot`, `p_two_sided` | From resampled calendar days. They understate the uncertainty, since the limit varies by market. A stored 0.0 means that no draw had the opposite sign (p of at most 0.002 with 999 draws, 0.001 with 1,999). |
| `delta_eta_...` | Difference of two imprecise lag coefficients of flow. |
| `paper1_2cohort_wall_HL_inv_deta6` | That difference to the power -6. Computed and not used. |
