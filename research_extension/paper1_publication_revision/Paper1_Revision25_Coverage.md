# Paper 1 Revision 25 verification

This revision formalizes additional steps from the written proof supplement. The table specifies where the formal statements start and where the manuscript still uses written arguments.

| Remaining step from Revision 24 | Verified in Revision 25 | Remaining correspondence |
| --- | --- | --- |
| Continuous-symbol Toeplitz passage | Uniform trigonometric approximation on the circle transfers a finite-mode limit to a continuous symbol when the trace and integral error maps have common norm control. A matrix theorem bounds the normalized trace by its Euclidean operator norm. | Instantiate the norm estimates and finite-mode trace expansion on the manuscript's Toeplitz sections, and connect the trace limit to matrix inverse and log-determinant terms. |
| Concentration for the observable estimator | The observed lag product average equals a symmetric matrix quadratic form. The trace center equals the population lag covariance. A finite Gaussian vector splits the signed quadratic form into independent Gaussian squares, and the actual lag estimator has the optimized two-sided tail bound given the whitened spectral bounds. The finite-lag union bound permits dependent lag errors. | Derive the whitened spectral bounds from the stationary price model in Lean and connect the simultaneous event to the full executable Yule–Walker and budget estimator. |
| Annulus and Cauchy construction | The outer circular Cauchy integral gives a holomorphic function on the disk. The normalized quotient extends across its removable pole. A separate theorem deforms a circular annulus integral and bounds it on the inner circle. | Construct the slit-domain uniformization and its boundary extension. Transport and bound the manuscript's slit contours and derive the Hardy-norm and approximation estimates together. |
| Whitened covariance laws | Positive-definite covariance pairs admit an invertible simultaneous whitening. The transformed laws equal independent normal coordinate products. Revision 25 derives the exact KL formula on the original covariance laws, using Revision 24's finite-product formula. | The remaining record-specific work here concerns identification of the covariance sequences and their asymptotic spectral limits. |
| Gaussian power expansions | The one- and two-sided power premiums equal the corresponding standard-normal CDF increments. The one-sided zero-shift derivative, the two-sided quadratic expansion, and uniform small-shift derivative limits over bounded cutoffs are checked. | Connect these lemmas to the full optimization limits and asymptotic root rates in the manuscript. |

The Gaussian lag theorem works with positive semidefinite covariance matrices. The likelihood-ratio formula requires positive definite covariance matrices.

Compilation with Lean 4.34.1 and warnings treated as errors passed for 32 new declarations. Every declaration was audited for dependencies and used only the standard axioms. All six numerical regression checks passed.

## Reproduction

Run from the root of the Lean package with its pinned toolchain and Mathlib manifest.

```sh
lake build CurrentProofs.ProductInformation
lake env bash -e <<'LEAN_CHECK'
proof_build=$(mktemp -d)
trap 'rm -rf "$proof_build"' EXIT
src=../paper1_publication_revision
lean -DwarningAsError=true --root="$src" -o "$proof_build/PublicationRevision24.olean" "$src/PublicationRevision24.lean"
export LEAN_PATH="$proof_build:$LEAN_PATH"
lean -DwarningAsError=true --root="$src" "$src/PublicationRevision25.lean"
LEAN_CHECK
```

The six numerical regression checks are in `ceiling_suite/p1_theory/test_four_proof_gaps.py`. The theorem declarations and the numerical regressions address different questions. A successful test run checks the implementations on its configured examples.
