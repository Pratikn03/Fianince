# Paper 1 theorem dependency and scope map

This map concerns the published claims, not merely the presence of a Lean declaration with a similar name. `PROVED` below refers to the current 91-row prose-to-formal ledger; it does not assert empirical validity, exact prose/formal identity, or independent review.

## Main dependency chain

| Result | Economic role | Principal inputs | Current scope and unresolved boundary |
|---|---|---|---|
| Theorem 4.1, kernel sufficiency | Equal kernels preserve public price/flow paths and payoff-defined equilibrium objects under fixed causal rules. | Causal pricing, insider, signal, and feedback rules; fixed population rules. | Finite-population formal statements; random fundamentals and some exogenous-signal arguments remain on paper. Not a result for endogenous rule switching or holdings-targeting algorithms. |
| Theorem 4.2, noiseless identification | Noiseless reset responses identify the merged measure when primitives are known. | Known `(a, κ)`, zero initial state, noiseless probe response. | Idealized identification benchmark, not a feasible supervisory probe or a noisy-sample rate. |
| Theorem 5.1, dealer equilibrium | Competitive CARA inventory dealers produce equilibrium characterized by `(κ, D, V)`. | Fixed dealer horizon, exogenous risk tolerance, dealer knowledge of `S_M`, principal-branch convention. | No dynamic-stability claim for every root and no endogenous long-run dealer-entry claim. |
| Theorem 5.3, equilibrium reduced form | The identification barrier survives endogenous dealer repricing. | Theorem 5.1 and kernel sufficient statistics. | Formal/prose scope differences are listed in the claims tables; equilibrium existence is not branch selection from data. |
| Theorem 6.1, composition cost | Distinguishing close `K`-group compositions requires order `(Δη)^-(4K-2)` observations. | Positive weights, known primitives, compact hard-pair classes, fixed accuracy/confidence. | Local close-component lower bound. It is not a claim that every fixed-accuracy policy question is hard. |
| Theorem 6.2, passive upper bound | One pricing-error record learns the aggregate budget near-parametrically and composition at the matching rate up to logs. | Stationary Gaussian record, stability margin, memory/weight bounds, long autoregression and uniform Prony step. | Pricing error against a measured fundamental is required for the direct interpretation; a filtered price proxy is not equivalent. |
| Theorem 7.1, supervisory separation | Uniform cuts need the aggregate at fixed impact; targeted restrictions need composition. | Theorems 6.1–6.2, fixed impact/persistence, operational class definition. | Actual implementation additionally requires lawful account linkage and enforcement; class-specific impacts and relabeling can defeat tags. |
| Theorem 7.3, equilibrium cut | Post-cut effects are branch-dependent; prices-indistinguishable populations end close under additional regularity; a truncation estimator has a spacing-free rate. | Dealer primitives, principal root, Stieltjes transform, slope/root hypotheses. | Part (iii) is conditional: no analytic pair satisfying every hypothesis is supplied. It does not solve general global pooling sharpness. Part (iv) has a one-group formal non-vacuity example. |
| Theorem 7.4, exact local rate | Equilibrium-cut learning has local exponent `h(Dθ)/2` up to logarithms and works from pricing errors or raw returns. | Theorem 7.3 regularity, truncation pilot, minimax polynomial approximation, unrestricted and potentially growing group count. | Local shrinking-neighborhood result; not a fixed-`K` lower bound or a nonatomic-base-population lower bound. Part (iii) uses the two-stage estimator, not the retained earlier one-stage declarations. |
| Theorem 7.5, pilots | Post-restriction records can identify intervention effects without the ex ante composition penalty when retained rules stay fixed. | Fixed retained rules, pre/post records, equilibrium regularity for part (iv). | A pilot is not an ex ante certificate or a randomized welfare evaluation. No analytic before/after pair is supplied for the stronger moment-correction display in part (iv). |
| Proposition 7.6, report value | A verified report is an additional experiment with nonnegative Bayes value when the price record is retained. | Bayesian decision problem, fee/action comparison, retained initial information. | Nonnegative gross information value is not positive net value after fees, implementability, equilibrium response, or welfare improvement. |

## Cross-cutting open items

1. **General global pooling sharpness:** open. The special `K=D=2` calculation and the local Theorem 7.4 bound do not close the general problem.
2. **Frequent batch auctions (`T7.2`):** explicit `OPEN` conjecture; surrounding clock and sniping results must not be counted as a proof of the conjecture.
3. **Forecast benchmark (`T8.2`):** `PARTIAL`; Ing and Wei's cited proposition is applied on paper and is not itself formalized.
4. **Non-finite populations:** paper proofs remain necessary where the ledger explicitly restricts formal results to finite populations.
5. **Numerical illustrations:** simulations and ball-arithmetic certificates support particular computations; they are not substitutes for general proofs or empirical identification.

## Verification interpretation

The ledger has 91 rows: 88 `PROVED`, one `MODEL`, one `OPEN`, and one `PARTIAL`. These categories summarize clause-level mappings to formal declarations. The separate statement-metadata file has a different scope and must not be compared as though it were a count of numbered paper results. No fresh Lean build is claimed by this map.
