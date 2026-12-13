# Revision 87: correspondence note

Information value and policy selection: Main Proposition 7.6 (`n:fee`), Technical Appendix Corollary T1.2
(`n:decisionloss`), and the derivations of Online Supplement Section `app:revisiondecision` for Main Section 7.7
(12 December 2026). Namespace `Paper1Revision87`, four files:

* `PublicationRevision87a.lean`: Proposition 7.6 (i), (ii), (iii), (v); Corollary T1.2.
* `PublicationRevision87b.lean`: posterior, purchase after the prices are read, Proposition 7.6 (iv).
* `PublicationRevision87c.lean`: Gaussian records.
* `PublicationRevision87d.lean`: the other derivations of the supplement section, and the test cases.

Every declaration compiles with warnings as errors. `PublicationRevision87Axioms.lean` prints the axioms of all theorems:
each uses only `propext`, `Classical.choice` and `Quot.sound`, or a part of them. The files were written with an AI tool;
this note compares them with the printed text and is not independent review.

## Reading the statements

* Markets are `0` and `1`, actions `throttle` and `halt`. `l i a` is the loss of action `a` in market `i`;
  `gap0 l = b₀`, `gap1 l = b₁`.
* A record is a pair of probability laws `P 0`, `P 1` on one measurable space. `HasDensities lam f P` says that `P i` has the
  measurable nonnegative density `f i` with respect to `lam`; `lam` is any measure. Every pair of laws has such densities
  (`hasDensities_sum`).
* A rule is a Markov kernel from records to actions. This is the printed "randomized rules included".
* `expectedLoss q l P κ` is the expected loss at prior probability `q` of market 1; the printed statements have `q = 1/2`.
  `bestLoss q l P` is the infimum over rules, and it is attained (`bestLoss_mem`). `excess l` is the loss in excess of the
  better action in the same market.
* `lawRisk b₀ b₁ P` is the printed `R(E)`.
* Prices and report are the coordinates of a record on `X × V`, with an arbitrary joint law `Q i` in market `i`.
  `priceLaw Q` and `reportLaw Q` are the two marginals, so `R(E_P) = lawRisk .. (priceLaw Q)`,
  `R(E_P, E_V) = lawRisk .. Q`, `R(E_V) = lawRisk .. (reportLaw Q)`.

## Main Proposition 7.6

| Printed clause | Lean name | Hypotheses that differ from the text | What stays on paper |
|---|---|---|---|
| (i) `R(E)` is the least expected excess loss over the better action in each market, randomized rules included | `main_7_6_i` | none. Also proved: exactly which rules attain it (any action where `b₀ f₀ = b₁ f₁`), and independence of the dominating measure | none |
| (ii) the report is worth `R(E_P) - R(E_P, E_V)`, whatever the dependence | `main_7_6_ii`, first conjunct | none. The worth is the fall in least expected loss, with the losses `l` themselves and not only the excess losses | none |
| (ii) `0 ≤ R(E_P) - R(E_P, E_V) ≤ R(E_P) ≤ b/2` | `main_7_6_ii`, second conjunct | none; Revision 81 needed densities relative to a product measure, this does not | none |
| (ii) buying lowers expected loss exactly when `ψ` is below the value | `main_7_6_ii`, third and fourth conjuncts | none; `ψ` may be any real number. At equality the loss is unchanged | none |
| (ii) it does so whenever `ψ + Rbar < (b/2)(1 - TV)`, for example `Rbar = R(E_V)` | `main_7_6_ii`, fifth and sixth conjuncts; `overlap_eq` | none. `TV` is the supremum over events, so `∫ min (f₀, f₁) = 1 - TV` and `TV` is half the `L¹` distance | none |
| (ii) no fee of `b/2` or more is worth paying | `main_7_6_ii`, last conjunct | none; buying does not lower expected loss. At a fee of exactly `b/2` it can leave it unchanged (`test_fee`) | none |
| (iii) replacing the prices changes the risk by `R(E_P) - R(E_V)`, which can be negative | `main_7_6_iii` | none. The example has value `-b/2` for the given losses | none |
| (iv) `p`, `p'`, `r`, `g ≥ 0`; `E[p' \| E_P] = p` | `main_7_6_iv`, first and second conjuncts; `posterior_eq_ratio`, `posterior_tower` | none. `p` and `p'` are conditional expectations under the joint law of market, prices and report; they equal the density ratio whatever value is used where the averaged density is zero | none |
| (iv) the report is then worth `g` | `main_7_6_iv`, third and fourth conjuncts | none. `r(p)` and `E[r(p') \| E_P]` are the least conditional expected excess losses given the prices, over rules that read the prices and rules that read both | none |
| (iv) averaging `g` gives the value in (ii) | `main_7_6_iv`, fifth conjunct | none | none |
| (iv) it is bought when `g > ψ`, and the expected gain is `E max (g - ψ, 0)` | `main_7_6_iv`, sixth and seventh conjuncts | none. The gain is the fall in expected loss, fee included, for the best measurable purchase and action rules, randomized purchases included | none |
| (iv) at least that of committing in advance | `main_7_6_iv`, last conjunct | none. Committing in advance is the better of buying and not buying | none |
| (v) if exactly one gap is positive, one action is at least as good in both markets and every record is worth zero | `main_7_6_v`; `waiting_common` for purchases after the prices (`ψ ≥ 0`) | none | none |
| agreement of (iv) with the weighted densities of Revision 81 | `reportValue_weighted`, `waiting_gain_eq_weighted` | the joint records have densities relative to a product of s-finite measures | none |

## Technical Appendix, Corollary T1.2

| Printed clause | Lean name | Hypotheses that differ from the text | What stays on paper |
|---|---|---|---|
| losses `b` for a breach in economy 0, `c` for an unnecessary cut in economy 1 | `targetLoss`, `targetLoss_values`, `expectedLoss_target` | the pair enters through the four budgets after each action: the halt breaches in economy 0, the other three meet the ceiling | that the pair of Main Proposition `n:target` has such budgets is that proposition. `printed_pair` and `T1_2_hypotheses_met` show it for the two-class pair of the supplement |
| the chain `R ≥ (min(b,c)/2)(1 - TV) ≥ (min(b,c)/2)[1 - √(KL/2)]₊` | `appendix_T1_2`, first conjunct | none; `KL` may be infinite, and the last term is then zero | none |
| record length `T ≥ 2(1 - 2ε)²/(C Δη^(4K-2))` | `appendix_T1_2`, second conjunct | `KL ≤ C T Δη^(4K-2)` is a premise, as printed; `C > 0` and `Δη > 0`; `T` is a real number | none for the corollary. That price records satisfy the premise is Main Theorem `n:cost` |
| the likelihood-ratio rule from `N` Gaussian measurements | `appendix_T1_2`, third conjunct | none; `N = 0` is allowed. The `N` vectors are listed as `N m` independent coordinates of variance `τ²` | none |
| proof: both errors are `Φ(-√N ‖d‖/(2τ))` | `tagged_errors` | `N ≥ 1` | none |

The exact Bayes risk quoted in the proof, half the integral of `min (b p₀, c p₁)`, is `main_7_6_i`.

## Online Supplement, Section `app:revisiondecision`

| Printed clause | Lean name | Hypotheses that differ from the text | What stays on paper |
|---|---|---|---|
| the moments of `M₀`, `M₁` agree through order two | `two_class_moments` | none; also the third-order difference `(2/9) W Δ³` | none |
| budgets about `0.5007`, `0.5006`; after the halt `0.3945`, `0.3455`; ceiling `0.375` missed and met; a common cut to `1/3` meets it in both | `printed_pair` | none; the four rounded budgets hold within `0.00005` | the rounded budget `0.3669` after the common cut is only compared with the ceiling |
| limits of the budgets, the fixed ceiling between them, the margin stays positive | `two_class_limits` | `κ, W > 0`, `r < 1` | none |
| the public response difference starts at order `Δ³` | `response_difference`, `two_class_response` | the response is defined by its recursion (`IsResponse`); dates zero to three agree and date four differs by `(2/9) κ W Δ³` | the order of the later dates |
| `R = (1/2){b₀ Φ(-t) + b₁ Φ(t - d)}` with `t = d/2 + log(b₀/b₁)/d`; `min(b₀,b₁)/2` at `d = 0` | `gaussian_record_risk`, `gaussianReal_risk` | common positive definite covariance; `d² = (m₁ - m₀)ᵀ S⁻¹ (m₁ - m₀)` | none |
| `d² = d_P² + d_V²`; with correlation `c`, `d² = d_P² + (d_V - c d_P)²/(1 - c²)`; `d_V = c d_P` adds nothing | `two_scores_risk` | `\|c\| < 1`; stated for two unit-variance scores | that vector records with these scores reduce to the pair when their errors are correlated |
| state recursion with `F` and `G` | `state_recursion` | none | none |
| both transitions are stable | `transition_stable`: `F^h → 0` | nonnegative `a`, `κ`, positive weights, memories in `[0,1)`, budget below one (shown for the pair in `printed_pair`) | none |
| `P = F P Fᵀ + G Gᵀ`, `E s_{t+h} s_tᵀ = F^h P` | `stationary_covariance` | square-integrable states; news with unit second moment, uncorrelated with the current and earlier states; second moments that do not depend on the date | that the six covariances of the exhibit, report noise included, are built from these entries; the Fourier check |
| `KL = (1/2) ∑ {λ_j - log(1 + λ_j)}`, and the lower bound on the price-only risk | `gaussian_price_risk_ge` | positive definite covariances | the number `3.1595e-7` |
| `log B` formula and `R(E_P, E_V) ≤ (1/2) √(b₀ b₁) B` from a few variables | `gaussian_affinity`, `log_gaussian_affinity`, `risk_le_gaussian_affinity` | positive definite covariances; the few variables are a measurable function of the record | all numbers |
| two reports without prices are worth nothing; `f₁/f₀` is largest at the origin, where it is `(det C₀/det C₁)^(1/2)` | `reports_alone_worthless` | `C₀ - C₁` positive semidefinite and `b₁ (det C₀/det C₁)^(1/2) ≤ b₀` are hypotheses | that the covariances of the exhibit satisfy both |
| wrong label with probability `e`: four square roots | `wrong_label_risk` | none | all numbers |
| prior probability `q` | `prior_risk_bounds`, `bestLoss_excess_prior` | none | all numbers |
| a delay costs what waiting costs and nothing in information | none | | all of it |

Main Section 7.7, paragraph "When reports are worth nothing": `records_worth_nothing` and `small_penalty_example` (the value
`0.0025`). The numbers of the two other paragraphs and of the tables are not certified here.

## Test cases

`test_one_action` (TH87-1), `test_reversed` (TH87-2), `duplicate_report`, `test_empty_report`, `lawRisk_revealing`
(TH87-3), `test_fee` (TH87-4), `test_degenerate_prior`, `posterior_eq_ratio`, `mixDensity_ne_zero_ae` (TH87-5). TH87-6 to
TH87-8 need numerical bounds and are left for the certification of numbers. For TH87-9 only the formula in the correlation
is proved (`two_scores_risk`).

## Remarks on the printed text

No clause of the two statements was found to be false. Two readings that the text leaves open: "No fee of `b/2` or more is
worth paying" holds as "buying does not lower expected loss"; at a fee of exactly `b/2` a report that shows the market leaves
expected loss unchanged when the prices say nothing. And "every record is worth zero" in (v) covers both contracts of (ii)
and (iv), the second for `ψ ≥ 0`.
