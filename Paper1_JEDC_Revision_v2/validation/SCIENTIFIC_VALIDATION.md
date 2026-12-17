# Limited separate scientific validation

Baseline `dd6ce54a347fef6eb273f4e891352928515e1f7b`. Sources: [main theorem](https://github.com/Pratikn03/Fianince/blob/dd6ce54a347fef6eb273f4e891352928515e1f7b/ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex), [supplement S17](https://github.com/Pratikn03/Fianince/blob/dd6ce54a347fef6eb273f4e891352928515e1f7b/ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.tex), [formal correspondence](https://github.com/Pratikn03/Fianince/blob/dd6ce54a347fef6eb273f4e891352928515e1f7b/research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit_CORRESPONDENCE.md).

## Scope
The review distinguishes algebraic identities, numerical reproduction, proof validity, economic relevance, empirical identification, and originality. A separate AI-generated calculation is not independent human peer review. This package independently implements a small set of mathematical checks from the printed formulas, not a full re-execution of the repository. See `independent_checks.py` and its saved receipt. The previous conversational review's numeric claims are superseded by this executable receipt.

## Findings
- The elliptic harmonic-measure formula is evaluated by direct quadrature after removing the endpoint singularities. Compare to the three stored values at b=0.7; this tests evaluation, not the conformal derivation or the minimax proof.
- Solve the printed equilibrium residual from rounded example parameters. Compare the direct effective-budget expression with the equilibrium identity; differences from full precision repository parameters are expected.
- Verify the return-covariance inversion by telescoping and on an AR(1) covariance sequence. This does not prove the uniform concentration bounds or validate the latent fundamental independence assumption.
- Theorem 7.4(ii): preserve the same primitive weight band as the upper bound. The existing correspondence note flags the gap. Proposed two-moment repair is in `THEOREM_74_REPAIR.md`. The script tests one finite signed measure algebra example, not the entire lower-bound theorem.
- Theorem 7.4(iii): Lean's nonconstructively selected coefficient table/grid estimator is not the paper's two-stage estimator. Locate an operational sharp-rate implementation or construct one; do not confuse modulus SOCP or truncation fitting with a complete estimator. Audit the upper bound independently.
- Remaining scope differences: nonfinite populations, duality, non-real Lemma B, Brownian equivalence, stationary Gaussian bridge, positivity and TV, class membership, S9.5 real/integer scope. Some are conventional proofs or quoted classical results, not necessarily false or necessary to formalize.
- Empirical causal validation remains unresolved. Preserve the registered outcomes and locked prospective studies. Do not claim that a successful result is needed for acceptance or that a negative outcome invalidates all theory.

## Referee assessment
Major revision is a provisional editorial judgment, not an official referee report. The manuscript is a serious theory-first candidate but no full proof, novelty, or external replication certification is claimed. Human reviewer should receive exact commit, theorem statements, complete proofs, separate implementation and raw-data access conditions. Request written objections and author responses, not just agreement.
