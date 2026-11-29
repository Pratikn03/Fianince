# Paper 1 S18 verification

The revision is based on repository commit `54607663f72e45a7f81e33a1ee22703072926a5d`. Local Lean checks used Lean 4.34.1 (`5045d00`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| Check | Result |
| --- | --- |
| Core Lean package and its axiom audit | `lake build` completed successfully (17 jobs) and `lake env lean AxiomAudit.lean` exited successfully in `lean_proofs`. |
| Frozen thesis release | The verifier passed the 214 frozen artifacts, pinned formal source hashes, and the 281-page thesis PDF. |
| Stationary-price coefficient budget | `Paper1Revision14.stationary_price_log_first_moment` proves summability and the bound for the absolute first moment of the log coefficients defined by the convolution expansion. It lives in `PublicationRevision21.lean` and imports the pinned `PublicationRevision14.lean`. |
| Scalar modulus optimization | `Paper1RawPrice.modulus_tradeoff` proves the bound in Lemma A with an explicit constant. |
| Numerical testing constant | `Paper1RawPrice.bretagnolle_huber_one_twelfth` gives the threshold used after the testing inequality in Theorem 7.4(ii). |
| Targeted axiom checks | The first-moment theorem, scalar optimization, testing constant, finite autocovariance inversion, and existing incidence error assembly use only `propext`, `Classical.choice`, and `Quot.sound`. |
| Revised manuscript build | The repository LaTeX build completed for the JEDC main, online supplement, technical appendix, Lean companion, anonymous submission, and combined SSRN version. |
| Manuscript regressions | `test_jedc_audit_runner.py` passed all 72 checks. |
| Elliptic formula | Numerical comparison against all 16 stored harmonic-series values gave maximum absolute error `1.11e-15`. |

The checks of the scalar inequalities concern their stated real-variable formulas. The identification of the convolution coefficients with the log spectrum, the construction of the statistical estimator and its numerical quadrature from observations, and the statistical experiment and separation argument in the minimax lower bound still have paper-proof steps. The full manuscript package is covered by the repository CI run attached to the draft pull request.
