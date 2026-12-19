# Idea A results: can public daily prices tell G3 from G2? (run 18 Dec 2026)

Pre-analysis plan: `PAP_idea_A_certifiability_classifier.md` (Sections 1–9; settings fixed before training; not filed with an external registry). Script: `scripts/tick_size_pilot/idea_a_classifier.py`. Full output: `results/idea_a_classifier.json`, `results/IDEA_A_SUMMARY.txt`. Runtime 13.8 minutes.

## Sample and balance (identical matched sample for every feature set)

| Window | Assigned G2 / G3 | Kept G2 / G3 | Survival G2 / G3 | Fisher p (survival) | Main reason for loss |
|---|---|---|---|---|---|
| Primary, Nov 2016–Apr 2017 | 399 / 395 | 167 / 186 | 41.9% / 47.1% | 0.153 | No Yahoo data: 231 / 207 |
| Placebo, Apr–Sep 2016 | 399 / 395 | 166 / 183 | 41.6% / 46.3% | 0.198 | No Yahoo data: 231 / 207 |
| Reversal, Oct 2018–Mar 2019 | 346 / 337 | 166 / 185 | 48.0% / 54.9% | 0.078 | No Yahoo data: 179 / 149 |

Survival does not differ significantly between G2 and G3 at 5% in any window; it is slightly higher for G3 everywhere, and the reversal window is borderline (p = 0.078). More than half the stocks are lost because free Yahoo data lack many delisted small caps. The ticker-validity rule removed 0–3 stocks per group.

## Primary window (test set: 71 stocks)

| Feature set | Selected model | Test AUROC | Permutation p | Null 95% band |
|---|---|---|---|---|
| P: public daily OHLCV | logistic | 0.400 | 0.854 | [0.323, 0.675] |
| P+NBBO: plus NBBO spread and depth at order receipt | boosting | 0.483 | 0.605 | [0.367, 0.641] |
| O: all FINRA/CHX order-level features | boosting | **0.935** | 0.001 | [0.324, 0.669] |
| O_exec: O without NBBO features | boosting | 0.969 | 0.001 | [0.317, 0.672] |
| P∪O | logistic | 0.960 | 0.001 | [0.234, 0.758] |

| Comparison | Estimate | Bootstrap 95% CI | One-sided p |
|---|---|---|---|
| AUROC(O) − AUROC(P) (primary, H-A1) | +0.535 | [+0.392, +0.674] | < 0.001 |
| AUROC(P+NBBO) − AUROC(P) | +0.083 | [−0.091, +0.250] | 0.177 |
| AUROC(O) − AUROC(P+NBBO) | +0.452 | [+0.312, +0.593] | < 0.001 |

## Hypotheses

- **H-A1 (order records beat public prices): supported.** O separates G3 from G2 almost perfectly (0.935); public daily data do not (0.400); the gap is +0.535, CI [+0.392, +0.674].
- **H-A2 (public prices at chance): supported.** P's AUROC is inside its permutation band (p = 0.854). Adding NBBO spread and depth does not help significantly (0.483, p = 0.605).
- **H-A3 (placebo at chance): holds for the pre-specified primary sets P, P+NBBO, O and P∪O, but fails for the secondary set O_exec.** In the pre-pilot window O_exec reaches AUROC 0.644, above its permutation band (p = 0.017); O is 0.600 (p = 0.084), inside its band. Because assignment was random, this pre-period separation is either chance across the 15 window-by-set tests, or a sign that the matched surviving sample is not perfectly balanced. It should be reported, not explained away.
- **Reversal: consistent with the trade-at mechanism.** After the pilot ended, no feature set separates the groups (O 0.483, p = 0.604; P 0.389).

## Reading

In a randomized setting where G2 and G3 share the same public price grid but differ in order routing, order-level records identify the group almost perfectly, and public daily prices, with or without NBBO spread and depth, do not. The separation appears only while the trade-at rule is in force. This is consistent with the paper's claim that public prices do not certify order-flow composition that order records reveal.

## Limits

- **Specific change:** one composition change (the trade-at rule), not dormant adaptive strategies.
- **Small test set:** 71 stocks, so the AUROCs are noisy; the bootstrap intervals reflect this.
- **Attrition:** survivorship in free data removes more than half the stocks, slightly unevenly (not significant at 5%).
- **Venue coverage:** order-level features cover FINRA-reported venues and CHX only. Trade-at moves G3 volume off these venues, so O partly measures the rule's direct footprint there.
- **NBBO arm:** NBBO values are sampled at order arrival at those venues, not from a continuous consolidated quote.
- **Placebo failure:** the O_exec placebo failure above.
