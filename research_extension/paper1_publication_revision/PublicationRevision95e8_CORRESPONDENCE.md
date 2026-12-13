# Revision 95e8: correspondence note

One sentence of Technical Appendix Proposition T3.2(i) (`prop:strategic`): "the estimated sum has sampling error" (12 December
2026). File `PublicationRevision95e8.lean`, namespace `Paper1Revision95E`, 33 theorems (`PublicationRevision95e8Axioms.lean`).
It replaces the reading in the note of Revision 95e, which rested on `appendix_T3_2_i_sum_not_exact` and assumed that the
estimates are independent and that one of them is not constant. The file was written with an AI tool; this note is not
independent review.

| Printed model (Proposition S5.2 and T3.2(i)) | Hypothesis of `appendix_T3_2_i_sampling_error_printed` |
|---|---|
| the price of the closed loop, driven by i.i.d. centered innovations of variance in `(0, inf)` | `Paper1Revision85.StationaryLoop`: the price and signal recursions, square integrable, bounded second moments; innovations independent, centered, positive variance. Equal laws are not needed |
| causal solution | price and signals at `t` are almost surely measurable functions of the innovations up to `t` (`Causal`) |
| flow `q_i y_i` of group `i`, split with shares `alpha_m` | the same; shares sum to one |
| reporting errors i.i.d., centered, variance `sigma_f^2`, independent of the whole innovation sequence, independent across accounts | the same with a positive variance for each account and date; equal laws are not needed |
| record of length `T` | `T >= 2`; for `T <= 1` the estimator is undefined for every report |

Conclusion: it is not the case that almost surely all sub-account estimates `ivWeight` are defined and their sum equals `w`.

- The text says "finite variance `sigma_f^2`". Positive variance is needed: without reporting errors the sum is exact.
- "Defined" is part of the conclusion because errors with finitely many values can make the sample determinant zero with
  positive probability. With normal errors the estimates are almost surely defined wherever the path is relevant, and the
  sum is not almost surely equal to `w` (`appendix_T3_2_i_sampling_error_gaussian`).
- The condition on the path in the general theorems is `priceGram x T != 0`: the pairs `(x_t, x_{t+1})`, `t < T`, are not all
  parallel. It involves prices only, follows from `dbar x u T != 0` (`gram_of_dbar`), and cannot be dropped: otherwise the
  estimator is undefined for every report (`ivDet_of_gram_zero`). `gram_relevant` derives from the price innovation that it
  holds with positive probability for every `T >= 2`, so the printed form has no such condition.
- `appendix_T3_2_i_sampling_error_of_path` is the conditioning step alone, with non-constancy given the path as a
  hypothesis; `appendix_T3_2_i_sampling_error` and `_model` are general forms without the price recursion.
- The size of the error is bounded by `appendix_T3_2_i_sum_error` (Revision 95e7). No central limit theorem is used.
