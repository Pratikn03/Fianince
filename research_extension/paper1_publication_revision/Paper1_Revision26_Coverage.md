# Paper 1 Revision 26 verification

| Topic | Lean result | Work remaining in Lean |
| --- | --- | --- |
| Stationary Whittle limit | The original multivariate laws give the exact finite-record trace and log-determinant formula. Given the three Toeplitz limits, Lean derives the normalized stationary KL limit. | Prove the mixed finite-section trace identities and operator estimates for the actual Fourier symbols, then formalize the matrix polynomial passage to inverse and log determinant. |
| Price-based estimator | The stable transfer gives the pricing-error spectral interval. An integrated spectral bound controls finite covariance energies. Entry errors control both the covariance matrix operator norm and the right-hand-side vector norm. Lean derives the finite Yule–Walker coefficient error. | Construct the stationary return covariance in Lean, verify the lag concentration constants and truncated covariance inversion on that law, and formalize the final budget estimator with fallback. |
| Theorem 7.4 approximation | The normalized Cauchy quotient satisfies a pointwise approximation inequality given a numerator bound and positive evaluation and distance margins. | Construct and extend the annulus map of the slit disk, prove its contour geometry, and complete the Hardy norm and approximation balance. |
| Monitoring | Fermat's theorem gives the interior response equation for a power applied to an arbitrary positive shift. A limiting first-order equation implies the scaled spacing limit. | Show every model optimizer is eventually interior and feed the uniform Gaussian derivative limits into the full sequence of optimizer rates. |

Revision 26 compiles with Lean 4.34.1. Each of the 13 public theorems in its new module was audited and depends only on the standard axioms. The Gaussian whitening and arbitrary finite-record KL results from Revision 25 remain applicable here.

The manuscript now requires a uniform high-stakes margin for the supervisor's commitment result, states the Gaussian fundamental-increment assumption for the price-only sampling argument, and limits its simultaneous-game conclusion to the absence of pure equilibria. The Technical Appendix gives the written derivation of the stationary likelihood limit.

Run the Lean job's consolidated revision block to compile Revisions 23–26 and their dependencies. The numerical regression entry point is `python ceiling_suite/p1_theory/test_four_proof_gaps.py -v`.
