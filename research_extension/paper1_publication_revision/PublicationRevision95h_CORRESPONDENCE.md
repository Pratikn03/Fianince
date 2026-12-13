# Revision 95H: correspondence note

The sampling rates of Online Supplement Proposition S20.1(i)-(ii) (`thm:instruments`) and Theorem S22.3(i) (`n:instruments`), and the split of
S20.1(ii) with the printed old scale (13 December 2026). Files `PublicationRevision95h1` to `PublicationRevision95h13`; namespace
`Paper1Revision95H`. Every declaration compiles with `-DwarningAsError=true`; the axioms are listed by `PublicationRevision95hAxioms.lean`.
The files were written with an AI tool; this note compares them with the printed text and is not independent review.

How "error `O_P(rate)`" is stated: there is one measurable estimator; for every `δ > 0` there is a constant `C`; for every sample size and every
economy of the class the probability that the error exceeds `C rate` is at most `δ`. `C` is chosen before the sample sizes, the
noise level, the population and the reference law. This is stronger than a statement for each economy separately.

What is estimated: `deskReduction`, the fall of the feedback budget `κ ∑ w_i/(1-r_i) (1 - q¹_i/q⁰_i)` at fixed persistence and impact. `q⁰, q¹`
are the desk's optimal scales (`deskScale_opt`), computed from the actual variances of the desk's signal and of its revisions over
the cycle in the process at hand.

| Printed clause | Lean declaration | Differences |
|---|---|---|
| S20.1(i), square-summable series | `supp_S20_1_i_series` | reference covariances `<= Γ ρ^k` and covariance matrices at least `f₀` (spectrum bounded away from zero) |
| S20.1(i), passive record, `n^{-1/2}` | `supp_S20_1_i_passive` | `a` known as printed; the estimator does not use `κ` |
| S20.1(i), response records and reference sample, `n^{-1/2} + σ N^{-1/2}` | `supp_S20_1_i_records` | `a` and `κ` known; depth `<= const (1 + log(√N/σ))`; the two samples need not be independent |
| S20.1(ii), split | `supp_S20_1_ii_split` | old scale `β V/(b V + ν D_1)` as printed; the second term contributes `(1 - A_h)(S - a)` |
| S20.1(ii), rates | `supp_S20_1_ii_passive`, `supp_S20_1_ii_records` | as in (i) |
| S20.1(ii), negative net reduction | `supp_S20_1_ii_negative`, `supp_S20_1_ii_example` | white-noise reference prices, `ρ = 1`; the example gives `1 - q¹/q⁰ = -49/2091` |
| S20.1(iii)-(iv), S22.3(ii)-(iii), estimating | `test_of_estimator` | an estimator within half the gap gives a test; the lower bounds for tests are in Revision 95D |
| S22.3(i), rate | `supp_S22_3_i` | none; innovation variance in a fixed interval, as in S20.1 |

**A case of the printed setting that is not covered.** S20.1 also mentions memories in `[r_min, r̄]` "when `(a, κ)` are estimated jointly". Both printed
experiments fix this: `κ` is known in the first and `a` in the second. If `a` is unknown in the first experiment, the taps give only
`κ ∑ w_i r_i^m` for `m >= 1`, and `no_series_without_constant` shows that the incidence of a charge `ν > 0` is not a square-summable series in
these powers on any interval `[r_min, r̄]`. So the criterion of Proposition S10.2 for a parametric rate fails there. The authors should
delete the phrase or state what is meant.

Changes of method against the printed proof: the passive estimator is least squares on `l` own lags with `l^10 <= n`, multiplied by the
incidence coefficients computed from the sample covariances; the printed proof uses the logarithm of the spectrum at logarithmic depth. The
rate has no logarithm because only one linear functional of the fitted coefficients is needed and its score has a bounded variance
(`score_second_moment`).

What stays on paper: the case above; nothing else of the clauses in the table.

## After a check of the statements (13 December 2026)

- The passive rates are proved as printed. The open point concerns the response records only: the text gives that experiment "with known kappa"
  and does not say whether the persistence is known.
- The records theorems take the budget bound `S <= Sbar < 1`, which the text prints for the passive record.
- The two conditions on the reference law (geometric decay of the covariances, a spectrum bounded below) are printed in the proof section, not in
  the statement.
- `no_series_without_constant` shows that the square-summable series behind the rate does not exist without the first tap. It does not show
  that no estimator reaches the rate.
