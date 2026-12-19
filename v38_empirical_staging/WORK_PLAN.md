# Work plan: precise volatility null, survivorship-free panel, 40-page main text

Date: 18 Dec 2026. Status: proposal. Nothing below has been bought, registered or run beyond the feasibility test in Section 1.

## 1. What the feasibility test found (run today)

Script: `scripts/power_test/rv_efficiency_test.py`; output: `results/power_test_rv.json`.

- **Free intraday history does not reach 2012–2013.** Yahoo Finance serves 5-minute bars for the last 60 days only, and hourly bars for the last 730 days. There is no free 5-minute or hourly data for the FTT windows.
- **Noise comparison** on the last 60 days of 5-minute bars (28 Sep – 18 Dec 2026; 134 of the 135 universe firms; 6,969 firm-days; median 102 bars per day). Residual spread after firm and day fixed effects, on a common volatility scale:

  | Measure | Residual SD relative to open-to-close |
  |---|---:|
  | Open-to-close \|log(C/O)\| (current) | 1.00 |
  | Garman–Klass (current) | 0.47 |
  | 5-minute realized volatility | 0.39 |

- **Validation check failed, so the naive projection is too optimistic.** The same ratio predicts Garman–Klass should have 0.47× the open-to-close standard error. In the actual 2012–13 stacked regressions it has 0.75×. The two-way clustered SE is driven largely by common day- and firm-level shocks, which better measurement does not remove.
- **Projected stacked SE with 5-minute realized volatility:**
  - naive (noise ratio only): **≈ 2.2 bps**;
  - calibrated to the observed Garman–Klass gain: **≈ 3.5 bps**.

  Against 4.43 bps today, realized volatility alone is unlikely to reach 1–1.5 bps.
- **Minimum detectable effect** (80% power, 5% two-sided ≈ 2.8 × SE): today about 12 bps; with 5-minute realized volatility about 6–10 bps.
- **Caveat:** 2026 market conditions differ from 2012–13, and 60 days is short. These are projections, not results.

- **Same test at other dates** (`scripts/power_test/rv_efficiency_other_dates.py`, `results/power_test_rv_other_dates.json`):

  | Data and dates | Firm-days | GK/OC | RV/OC | Projected stacked SE with RV (naive / calibrated) |
  |---|---:|---:|---:|---|
  | 5-minute, 28 Sep – 6 Nov 2026 | 3,486 | 0.462 | 0.354 | 1.96 / 3.17 bps |
  | 5-minute, 9 Nov – 18 Dec 2026 | 3,483 | 0.462 | 0.427 | 2.37 / 3.82 bps |
  | Hourly, 2024 | 31,302 | 0.509 | 0.538 | 2.98 / 4.37 bps |
  | Hourly, 2025 | 34,743 | 0.506 | 0.550 | 3.06 / 4.50 bps |
  | Hourly, 2026 | 34,000 | 0.478 | 0.525 | 2.92 / 4.55 bps |

  The 5-minute result holds in both halves of the window. Hourly realized volatility is *noisier* than Garman–Klass in every year, so hourly bars would not improve on the current daily range estimator; only 5-minute (or finer) data help.

**Implication.** Reaching an SE of about 1.5 bps also needs more independent variation: more firms (the full official lists, including delisted names), longer windows, or both. As a rough guide, the effective number of clusters must grow by a factor of (3.5/1.5)² ≈ 5 if realized volatility gives the calibrated gain.

## 2. Workstream A: intraday data for 2012–2013 (needs your decision; likely paid)

| Step | Task | Notes |
|---|---|---|
| A1 | Choose a source | Euronext historical tick/intraday data (Paris), Borsa Italiana / LSEG historical data (Milan), LSEG (Refinitiv) Tick History, or Bloomberg. Check first whether your library or WRDS gives access to any of these. All are typically licensed; I have not checked prices. |
| A2 | Specify the extract | Trades (and ideally best quotes) for all names on the official 2012 French list and the Italian taxed and exempt lists, plus the DE/NL controls; Feb 2012 – Sep 2013; regular session only. |
| A3 | Write a pre-analysis plan **before** receiving data | Fix the outcomes (5-minute RV, realized spread, quoted spread, turnover), windows, controls, estimator and inference. Only then can the paper truthfully say "pre-registered". Registration only with your explicit approval. |
| A4 | Build measures | 5-minute RV with a microstructure-noise check (compare 1, 5 and 10-minute RV); quoted and effective spreads if quotes are available. |
| A5 | Re-estimate Runs 1–3 | Same code path (`common_did.py`), adding the RV outcome; report every outcome, including nulls. |

Related literature to compare against: Colliard and Hoffmann (2017, *Journal of Finance*) studied the French FTT with exchange data. Their sample and measures should be checked before buying anything, since overlapping work changes what is new here.

## 3. Workstream B: survivorship-free panel

- **Lists are in hand.** The official 2012 French list (109 firms) and the MEF 2013 Italian exempt list (~200 issuers) are saved with their sources (`data/COVERAGE_AUDIT.md`).
- **Gap.** Delisted or merged firms (for example Peugeot, Lafarge, Technip, Essilor, Alcatel-Lucent, Rallye, Pirelli, Recordati 2012 history) have no Yahoo data. They need a licensed source (same vendors as A1), which usually carries delisted histories.
- **Cheap interim step (no purchase):** add every remaining name on both official lists that Yahoo still carries, and report how many remain missing. This enlarges the panel now but does not remove survivorship bias.

## 4. Workstream C: things possible now with free daily data (no purchase)

Each is a **new specification** and would be reported as exploratory, not pre-registered:
- **C1** Parkinson and Rogers–Satchell range estimators alongside Garman–Klass.
- **C2** Wild cluster bootstrap p-values (the French domestic control group has only 7 firms, so asymptotic clustered SEs are fragile).
- **C3** Longer pre/post windows (±12 months) and the C-interim enlarged panel from Section 3.
- **C4** Equivalence test (TOST) on volatility. It states directly which declines the data rule out at the current precision.

## 5. Workstream D: main text from 64 to about 40 pages

Current layout: body pp. 1–46, Appendix A (proofs) pp. 47–60, references pp. 61–64.

| Step | Change | Approx. pages saved |
|---|---|---:|
| D1 | Move Appendix A (self-contained proofs) to the Online Supplement; keep short proof sketches in the text | ~13 |
| D2 | Condense Section 6.3–6.4 (dormancy-proof fees, audits, benchmark: pp. 32–39) to statements and one figure | ~4 |
| D3 | Condense Sections 3.3 and 5.2 (dealer equilibrium; uniform cuts and rates: pp. 12–16, 20–23) | ~3 |
| D4 | Merge Sections 7.1–7.3 into one short magnitudes subsection; keep 7.4 | ~2 |
| D5 | Shorten 8.2 (open agenda) and the literature review; trim the introduction | ~2 |
| | **Total** | **~24 → about 40 pages** |

Each move changes cross-references between the main text and the supplement. After the trim, rebuild both, check 0 undefined references, and renew all-author approval, because the text changes.

## 6. Decisions needed from you

1. **Data source and budget for Workstreams A–B,** or a decision to stay with free daily data (Workstream C only).
2. **Whether to write and register a pre-analysis plan** before any new data arrive (A3).
3. **Whether to run Workstream C now** as exploratory analysis.
4. **Whether to start the page trim (D1–D5),** and in what order.
