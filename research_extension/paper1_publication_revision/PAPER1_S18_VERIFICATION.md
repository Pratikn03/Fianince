# Paper 1 S18 verification

The supplied SSRN copy matches the PDF at main commit `54607663f72e45a7f81e33a1ee22703072926a5d` byte for byte (SHA-256 `173657b915d634fb5dd0571f242a933397e8e4489e4bb893e048060ddd4cb6cc`). This revision starts from draft PR #8 at `d8daf5acf672991311b350b1ab42830edfc41796`. It uses Lean 4.34.1 (`5045d00`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Theorems 7.3 and 7.4

The learning results use a pre-cut dealer root at least `mu` above the larger of the memory cutoff and dealer branch threshold. The lower-bound construction adds atoms up to the cutoff and transports their positive weights at the same pre-cut root. The estimator searches a known admissible interval and chooses the price autocovariance cutoff above the fitted autoregression order. Section S18 gives the finite truncation remainder, the sample covariance and Yule–Walker perturbation bounds, the Gaussian Toeplitz divergence calculation, and the testing reduction.

| Lean check | Scope |
| --- | --- |
| `geometric_acov_truncation` and `geometric_acov_inversion` | Finite truncation error and the convergent infinite inversion under geometric decay of autocovariances. |
| `joukowski_slit_distance` | The quadratic lower bound on the distance to each image point of the unit circle in Lemma B. The conformal change of variables and contour integration are in the written proof. |
| `post_cut_root_error` | Root error given a fitted root, residual error and a positive derivative margin. The sampling event and construction of the fitted root are in the written proof. |
| `modulus_tradeoff` and `bretagnolle_huber_one_twelfth` | The real-variable inequalities in Lemma A and the testing constant in Theorem 7.4(ii). |
| `stationary_price_log_first_moment` | The coefficient budget for the convolution expansion in `PublicationRevision21.lean`, which imports the pinned `PublicationRevision14.lean`. |

The four new lemmas depend only on `propext`, `Classical.choice`, and `Quot.sound`. The same audit found all 234 names cited in the main text, Online Supplement, and full claims register. The conformal approximation, probability and equilibrium perturbation arguments that jointly establish the statistical minimax rate are written proofs. The exact-rate theorem has no end-to-end Lean proof.

## Reproduction checks

- The core Lean package built in 17 jobs. The core axiom audit passed for all 439 checked theorems.
- The frozen thesis release passed verification of the 281-page PDF, 214 experiment artifacts, formal sources and documentation.
- The elliptic formula for harmonic measure agreed with all 16 stored harmonic-series values to a maximum absolute error of `1.22e-15`. The published return simulations are the existing replication results.
- The JEDC main text, Online Supplement, Technical Appendix, Lean companion, and anonymous version compiled cleanly. All 72 JEDC manuscript regression checks passed. The Lean companion prints 89 statements from the full claims register.
- The 126-page SSRN PDF was inspected in print rendering. All 222 internal links between the main text and supplement resolved, including the links between Theorem 7.4 and Section S18. SSRN SHA-256 is `3e699043d2e2fe27c389772332d709f9bb5439b17992ce7400ab619a83cb5e81`.
