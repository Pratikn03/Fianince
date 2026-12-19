# Pre-analysis plan: can public daily prices detect a composition change that order records reveal?

Status: approved and run on 18 Dec 2026 with the settings of Sections 8–9, which were fixed before training; not filed with an external registry. Results: `IDEA_A_RESULTS.md`. The plan was written after the Tick Size Pilot difference-in-differences results were known (Section 1 cites them).

## 1. Question

The paper's central claim is that public prices certify only what is invariant across observationally equivalent populations, while composition (who trades, and where) is visible only in order-level records. The SEC/FINRA Tick Size Pilot randomized ~2,400 small-cap stocks into a control group and three test groups. **G2 and G3 face the same $0.05 quote and trade increments; G3 alone adds the trade-at rule**, which moves executions from off-exchange venues to exchanges (our DiD: G3 off-exchange executed shares −0.38 log points at turn-on, +0.39 at turn-off; G2 ≈ +0.06). The two groups therefore share the same public price grid but differ in order-flow composition.

**Test:** train classifiers to tell G3 from G2 stocks in the post-implementation period, (P) using only features computable from public daily price and volume data, and (O) using order-level market-quality records (FINRA/CHX Appendix B.I). The paper's claim predicts that (O) separates the groups well while (P) does no better than chance or only weakly.

Why not control vs. test groups: the tick change alters the public price grid itself (prices cluster on nickels), so public data would separate them for a mechanical reason unrelated to the paper's claim.

## 2. Data

- **Labels:** FINRA's historical Test_Group labels (end-October 2016 assignment), G2 vs G3 only. ~399 and ~395 stocks.
- **Order-level features (O):** the existing stock-day panel from Appendix B.I (`data/tick_size_pilot/panel/`): quoted spread, effective spread, realized spread (field-name reading), depth at receipt, executed shares and orders received at FINRA/CHX venues; aggregated to stock level over the window (mean and standard deviation of each, logs where defined).
- **Public features (P):** daily OHLCV for the same stocks over the same window: return volatility, Garman–Klass and Parkinson range volatility, Corwin–Schultz spread, log dollar volume, Amihud illiquidity, first-order return autocorrelation, share of closes on a $0.05 grid (expected equal across G2 and G3 by design; included as a check).
- **Data gap to resolve before approval:** free daily data (Yahoo) lacks many delisted small caps, which would make (P) survivorship-biased relative to (O). Options: (i) a licensed survivorship-free daily source (e.g. CRSP via WRDS), or (ii) restrict both (P) and (O) to stocks with complete public data and report attrition. **Your choice.**

## 3. Windows

- **Primary:** post period 1 Nov 2016 – 30 Apr 2017 (October phase-in dropped).
- **Placebo:** pre-pilot period 1 Apr – 30 Sep 2016, same features and procedure; both (P) and (O) should be near chance, since assignment was random.
- **Reversal:** post-pilot 1 Oct 2018 – 31 Mar 2019 (trade-at removed); (O) separation should fall back toward chance.

## 4. Procedure (fixed in advance)

1. **Split by stock**, not by day: stratified random split 60% train / 20% validation / 20% test, fixed seed recorded in this file before any data are touched.
2. **Two model families, fixed in advance:** L2-penalized logistic regression on standardized features; gradient-boosted trees with hyperparameters chosen only by 5-fold cross-validation inside the training set (grid fixed in advance: depth {2,3}, learning rate {0.05, 0.1}, 200 trees).
3. Each feature set (P, O, and P∪O) is fitted with each model; the validation set chooses between the two model families per feature set; the test set is used once.
4. **Primary outcome:** test-set AUROC of the selected model for (O) minus (P), with a 2,000-draw stock-level bootstrap 95% interval.
5. **Secondary outcomes:** AUROC of P∪O vs O (do public features add anything?); placebo and reversal AUROCs; permutation test (1,000 label shuffles within the training set) for each primary AUROC.

## 5. Pre-specified hypotheses and how results will be reported

- **H-A1:** AUROC(O) > AUROC(P) in the post period (one-sided, 5%).
- **H-A2:** AUROC(P) is not distinguishable from 0.5 at 5%. A rejection would be reported as evidence *against* the paper's claim in this setting.
- **H-A3:** placebo AUROCs for both sets are within their permutation 95% bands.
- All outcomes are reported whatever their sign, including any result that contradicts the paper. No other model, feature or window is substituted after seeing results; any extra analysis is labelled post hoc.

## 6. Limits

- Order-level features cover FINRA-reported venues and CHX only, not exchanges.
- The trade-at rule moves volume to exchanges, so (O) partly measures the rule's direct footprint at the reporting venues; this is a composition change, which is what the claim concerns, but it is a specific one.
- G2 vs G3 is one comparison of one composition change; it does not test dormant adaptive strategies directly.

## 7. Resources

About 1–2 hours of compute on this Mac once public daily data are chosen; no new FINRA downloads (the B.I panel already exists).

## 8. Approval and settings fixed before any data were touched (18 Dec 2026)

- **Approval:** the authors instructed "follow idea A plan, run and test" on 18 Dec 2026. This plan is run as written above with the settings below. It has not been filed with any external registry.
- **Data choice:** option (ii) of Section 2, free Yahoo Finance daily OHLCV (no licensed survivorship-free source available here). Both feature sets use the same stocks: those with complete data in both sources. Attrition is reported by group.
- **Random seed:** 20261218 (stock-level stratified split; bootstrap; permutations).
- **Ticker-validity rule (added before data were touched):** Yahoo's current symbols can belong to a different company than the 2016 pilot stock. A stock is kept only if, in each window used, the Spearman correlation between Yahoo daily volume and FINRA/CHX executed shares is at least 0.20 over at least 60 common trading days. Symbols with a "." are queried with "-" (Yahoo convention).
- **Minimum coverage:** at least 60 trading days of data in each source within the window.
- **Features exactly as in Section 2** (stock-level mean and standard deviation of each order-level outcome; public features as listed). Missing feature values are imputed with the training-set median.
- **Software:** scikit-learn LogisticRegression (L2, C=1.0, max_iter=5000) and GradientBoostingClassifier (200 trees; depth and learning rate by 5-fold CV inside the training set over the grid in Section 4).

## 9. Amendments approved by the authors before training (18 Dec 2026)

A first run was started and stopped before any result was produced or viewed; no outcome informed these amendments.

1. **Matched sample and balance test.** All feature sets (below) use the identical matched sample of stocks that survive every data rule in both sources. Attrition is reported by group and reason. A balance test checks that survival does not differ between G2 and G3: Fisher's exact test (two-sided) on kept vs. dropped by group, in each window, plus the same test for each attrition reason.
2. **Public NBBO robustness arm.** A third public feature set, **P+NBBO**, adds to P the NBBO quoted spread and same-side NBBO depth recorded at order receipt in Appendix B.I (stock-level mean and standard deviation of quoted spread, log quoted spread, and log depth). The NBBO is public information, but these values are sampled at the arrival times of orders routed to FINRA-reported venues and CHX, not from a continuous consolidated-quote series (which is not freely available); this is a limitation of the arm.
   Feature sets: **P** (public daily OHLCV), **P+NBBO**, **O** (all Appendix B.I order-level features, as in Section 2), plus the secondary sets **O_exec** (O without the NBBO features) and **P∪O**.
   Comparisons (2,000-draw stock-level bootstrap on the common test set): AUROC(O) − AUROC(P) (primary, H-A1), AUROC(P+NBBO) − AUROC(P), and AUROC(O) − AUROC(P+NBBO).
