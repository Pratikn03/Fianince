# Polymarket fee change of 20 November 2026: result
EXPLORATORY, frozen unregistered plan. **Verdict by the frozen criteria: UNINFORMATIVE.**

## Primary estimate
Change in participation of low-margin wallets (average log odds of continuing and of entering) per 0.01 cut of the taker coefficient, real pair less the mean of 10 placebo pairs. Predicted sign: positive.

| | |
|---|---|
| Estimate | +0.0394 |
| Standard error | 0.0346 (placebo spread, t with 4 degrees of freedom) |
| 95% interval | [-0.0568, +0.1356] |
| p | 0.319 (rank against placebos 0.27) |
| Raw slope; placebo mean | +0.0028; -0.0366 |
| N | 2,138 wallets in the real pair (1,045 low-margin, 765 other, 328 unclassified; 36 dropped at the download cap), 10 categories, 10 placebo pairs of about 2,300 wallets |
| Minimum detectable effect | 0.129, computed before the event data |
| Pre-trend check | passed: linear trend of placebo slopes p = 0.83 |
| Placebo contrast (geopolitics less sports, no change in either) | -0.007, SE 0.371, p = 0.99 |

Two points matter. The raw slope is almost zero; the positive estimate comes from the negative average slope of the placebo pairs. And without Sports, the main zero-change category (weight 0.33), the estimate is +0.008 (p = 0.85).
The interval contains zero and the detectable effect exceeds the 0.05 bound for a NULL, hence UNINFORMATIVE. The plan had said that a NULL could not be reached.

## Secondary (no correction for multiple tests; none changes the verdict)
| Estimate | Value | SE | 95% interval | p |
|---|---|---|---|---|
| Continuation only | +0.025 | 0.031 | [-0.061, 0.112] | 0.46 |
| Entry only | +0.053 | 0.053 | [-0.093, 0.200] | 0.37 |
| All wallets | +0.015 | 0.031 | [-0.070, 0.100] | 0.65 |
| Other classified wallets | -0.027 | 0.026 | [-0.099, 0.046] | 0.36 |
| Low-margin less other wallets | +0.066 | 0.022 | [0.005, 0.128] | 0.040 (rank 0.09) |
| Low-margin wallets with no taker rebate before or after | +0.056 | 0.039 | [-0.051, 0.164] | 0.22 |
| Cut categories less zero-change (log odds) | +0.353 | 0.175 | [-0.133, 0.839] | 0.11 |
| Raised categories less zero-change (log odds; predicted negative) | +0.296 | 0.238 | [-0.366, 0.958] | 0.28, WRONG SIGN |
| Other crypto less BTC 5/15-minute (predicted positive) | -0.059 | 0.254 | [-0.764, 0.647] | 0.83, wrong sign |
| Dollars traded by the sampled wallets (log change) | -0.047 | 0.055 | [-0.201, 0.107] | 0.44, wrong sign |
| Spread proxy, cents per 0.01 | -0.037 | 0.380 | [-1.092, 1.019] | 0.93 |
| October holiday, fees removed (predicted positive) | -0.044 | 0.039 | [-0.152, 0.064] | 0.32, wrong sign |
| October holiday, fees restored (predicted positive) | -0.008 | 0.039 | [-0.116, 0.100] | 0.85, wrong sign |

Leaving out one category at a time gives estimates from +0.008 (Sports) to +0.061 (Finance); no interval excludes zero.
The low-margin less other contrast is the only one of 24 secondary estimates with p < 0.05, about what chance gives. Its rank p-value is 0.09, the lowest possible with 10 placebos, and unit profit is measured with reliability 0.09-0.27. It is not evidence for the theory.

## Fee verified
Coefficients read on chain for 49 trades of 23-29 November equal the new table in all nine categories with a usable trade (Geopolitics had none). Pre-event reads agree with the old table (Tech had none).
An October 2026 fee holiday, absent from the changelog, was found and confirmed on chain: coefficient 0 in weather, culture, economics, mentions, finance and tech, unchanged in crypto and sports.

## What was seen beforehand
As in PLAN.md: the scout had read about 45 receipts for the fee paid, including December ones, and market counts for a few days. All design work used pre-event data. Daily market volumes seen in that metadata showed weather volume of about 2 million dollars a day both in and out of the October holiday, an outcome of that secondary test. The scout's other accidental glimpses concern other tests.

## Limits
- Low power: 10 categories, 5 non-overlapping placebo pairs; most noise is shocks to categories.
- The rise is only 0.01, so the opposite-sign arm is close to untested, and its point estimate has the wrong sign.
- Ordinary cost sensitivity predicts every sign here. A supporting result could not have identified the theory. Netting is not observed.
- Taker and maker rebates changed at the same minute. The taker part cannot affect wallets without a rebate, whose estimate is similar. The maker part cut maker income most where fees fell, which works against the prediction; the spread proxy is too noisy to show it. The estimate is for the whole package.
- The "before" window starts a week after the October holiday and four days after the US election. Mentions markets are partly political. Thanksgiving is in the after window only.
- Ten days after the change; slower entry is missed. The window was cut at 30 November because new markets moved to other contracts on 1 December.
- Wallets are not persons. Wallets above 10,000 taker trades in the first window are dropped, so the largest automated traders are missing.
- About 0.1% of trades in the two pairs checked were in markets the endpoint no longer describes; they are ignored.

## Supplement paragraph
\emph{A second change (exploratory, frozen plan).} On 20 November 2026 the venue cut its taker-fee coefficient in crypto, weather, culture, economics and mentions markets, raised it in finance and technology, and left it unchanged in sports and geopolitics. Theory predicts more participation by low-margin wallets where the fee falls. Per $0.01$ cut, their log odds of trading in a category rose by $0.039$ relative to ten earlier placebo dates ($95\%$ interval $[-0.057,0.136]$, $p=0.32$; $2{,}138$ wallets). The test is \emph{uninformative}: only effects above $0.129$ were detectable. Categories with higher fees did not lose participation ($+0.30$, $[-0.37,0.96]$). A fee holiday in October 2026 also shows no detectable response. Rebates changed simultaneously, and ordinary cost sensitivity predicts the same signs.

## Table row
Polymarket, 20 Nov.\ 2026: taker fee cut in some categories, raised in others & Participation of low-margin wallets rises with the cut ($+$) & $+0.039$ per $0.01$ of coefficient (s.e.\ $0.035$; $[-0.057,0.136]$; $p=0.32$) & Uninformative \\
