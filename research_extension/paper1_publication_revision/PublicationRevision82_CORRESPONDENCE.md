# Revision 82: correspondence note

The law of the records from the equilibrium equations (12 December 2026). Namespace `Paper1Revision82`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision82Axioms.lean`, 27 theorems). The file was written with
an AI tool; this note compares it with the printed text and is not independent review.

## What it closes

Before this file every Lean statement about a passive record of the equilibrium started from the stationary Gaussian law of
that record, and the step from the recursion to the law was proved on paper.

## Statements

| Lean declaration | What it proves | Printed counterpart | What stays on paper |
|---|---|---|---|
| `EqPath`, `StationaryPath` (definitions) | inventory `H_t = a H_{t-1} - Σ u_{i,t} - ξ_t`, price `D x_t = -κ H_t + Σ β_i r_i u_{i,t}` with `β_i = κ/(D - r_i)`, flows `u_{i,t+1} = r_i u_{i,t} + w_i x_t`, at every date of the two-sided time line | Theorem 5.1; the same system from a starting date is `Paper1Revision55c.IsEqPath` | that the equilibrium of Theorem 5.1 is this system (proved in the core project) |
| `EqPath.reduced` | `x_{t+1} = (a/D) x_t + (κ/D) ξ_{t+1} + ((D-a)/D) Σ β_i u_{i,t+1}` | Theorem 5.3(i) | none |
| `EqPath.eq_filter`, `StationaryPath.eq_filter` | every solution with bounded second moments is `x_t = Σ_j ψ_j (κ/D) ξ_{t-j}` | "the stationary equilibrium" | that a stationary solution has bounded second moments (its second moment is constant when finite) |
| `eqPath_exists`, `stationaryPath_exists` | such a solution exists | implicit in the text | none |
| `StationaryPath.error_record_law` | the law of `n` consecutive pricing errors | Sections S16 and S17, "stationary Gaussian law" | none for finitely many groups |
| `StationaryPath.price_record_law` | the law of `n` consecutive returns when news about the fundamental is i.i.d. Gaussian and independent of the flow shocks | Theorem 7.4(i), (iii) | none for finitely many groups |
| `StationaryPath.record_pair_law` | the record and an observation independent of the flow shocks have a product law | Theorem 7.4(ii), prices | none for finitely many groups |
| `stableTaps_of_class` | the class bounds give nonnegative autoregressive coefficients with sum at most `1 - m` and a summable impulse response | Section S16 | none |

Hypotheses: finitely many groups, memory rates in `[0, b]` with `b < 1`, `D` a root above every memory rate, effective budget at
most `1 - m`. "Second moments stay bounded" is weaker than stationarity.
