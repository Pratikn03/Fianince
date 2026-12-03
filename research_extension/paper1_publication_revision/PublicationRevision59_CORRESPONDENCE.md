# PublicationRevision59.lean: correspondence note

Subject: the Schur-stability clause of main text Theorem 5.1 (`n:thm_inventory`), parts (i) and (iv). Namespace
`Paper1Revision59`.

## Paper statements (quoted)

Main text, Theorem 5.1(i) (`Paper1_JEDC_main.tex`):

> The pricing law $x_t = -\kappa H_t + \kappa \sum_{i=1}^K \frac{u_{i,t+1}}{D - r_i}$, $D \neq 0$, $D \neq r_i$, is an
> equilibrium if and only if the induced state dynamics are Schur stable and $(\kappa, D, V)$ solve
> $D = 1 - \kappa S_M(D)$, $\kappa(D - \bar{a}) = A V D$, $V = \sigma_F^2 + \kappa^2 \sigma_\xi^2 / D^2$.

The proof of part (iv) ends: "Stability holds by continuity of eigenvalues from $M = 0$."

The inventory economy (Section 5): $u_{i,t+1} = r_i u_{i,t} + w_i x_t$, $Y_t = \sum_i u_{i,t} + \xi_t$,
$H_t = \bar{a} H_{t-1} - Y_t$, $S_M(D) = \sum_i w_i / (D - r_i)$.

## Lean statements (verbatim)

```lean
noncomputable def inventoryTransC {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) :
    Option (Fin K) → ℂ

theorem price_consistent {K : ℕ} (κ D : ℝ) (w r u : Fin K → ℝ) (H' : ℝ) (hD0 : D ≠ 0)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    (-κ * H' + κ * ∑ i, r i * u i / (D - r i)) / D
      = -κ * H' + κ * ∑ i, (r i * u i + w i * ((-κ * H' + κ * ∑ i, r i * u i / (D - r i)) / D)) / (D - r i)

theorem inventory_schur_stable_of_abs {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D) (hab1 : ab < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hDr : ∀ i, D ≠ r i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i))
    (hc : κ * ∑ i, |w i / (D - r i)| / (1 - r i) < 1) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1

theorem inventory_equilibrium_schur_stable {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1

theorem inventory_equilibrium_schur_stable_of_system {K : ℕ} (κ D ab A V : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hA : 0 < A) (hV : 0 < V) (hD0 : 0 < D) (hab0 : 0 ≤ ab)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) (hfoc : κ * (D - ab) = A * V * D) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1

theorem inventory_schur_stable_example :
    ∀ ζ : ℂ, (∃ z : Option (Fin 1) → ℂ, z ≠ 0 ∧
      inventoryTransC 1 (1 / 2) (1 / 4) (fun _ => (1 / 4 : ℝ)) (fun _ => (0 : ℝ)) z = ζ • z) → ‖ζ‖ < 1
```

The body of `inventoryTransC` is in the source file: with `H' = ab * z none - ∑ i, z (some i)` and
`X = (-κ * H' + κ * ∑ i, r i * z (some i) / (D - r i)) / D`, it returns `H'` at `none` and
`r j * z (some j) + w j * X` at `some j`.

## Correspondence

| Paper | Lean |
|---|---|
| the state: dealer inventory $H_t$ and next-period feedback trades $u_{i,t+1}$ | a vector indexed by `Option (Fin K)`: `none` is inventory, `some i` is group `i`'s next trade |
| $H_{t+1} = \bar{a} H_t - \sum_i u_{i,t+1}$ (shocks set to zero) | the `none` component of `inventoryTransC`, with `ab` for $\bar a$ |
| $u_{i,t+2} = r_i u_{i,t+1} + w_i x_{t+1}$ | the `some j` component |
| the price $x_{t+1}$ from the pricing law at date $t+1$ | `X`. The pricing law contains $u_{i,t+2}$ and hence $x_{t+1}$ itself; `price_consistent` proves that `X` solves it when $D = 1 - \kappa S_M(D)$ |
| the induced state dynamics are Schur stable | every eigenvalue `ζ` of the transition on complex vectors has `‖ζ‖ < 1` |
| $D = 1 - \kappa S_M(D)$ | `hD` |
| $\kappa(D - \bar a) = A V D$ with $A, V > 0$ | `hfoc`, `hA`, `hV`; it gives `ab < D` |

## What the file establishes

* **Positive populations, rates below $D$** (`inventory_equilibrium_schur_stable`, `..._of_system`): every solution of
  the first two equations of the system has Schur-stable dynamics. In this case the stability clause of part (i)
  follows from the system and need not be assumed.
* **Weights of any sign** (`inventory_schur_stable_of_abs`): the dynamics are Schur stable when
  $\kappa \sum_i |w_i / (D - r_i)| / (1 - r_i) < 1$, a bound on the total variation of the merged measure.

## Proof

For an eigenvalue of modulus at least one, the group equations give each trade as a multiple of the price, the
inventory equation gives inventory as a multiple of the price, and substituting both into the pricing law forces a
complex identity whose two sides differ in modulus under the stated bound. For positive weights the bound is
`CurrentMM.p1_eq_stability_K`.

## Hypotheses

Parameter ranges of the model (`0 < κ`, `0 ≤ ā < D`, rates in `[0, 1)`, `D ≠ r_i`) and the equilibrium equation.
`inventory_schur_stable_example` shows them satisfiable ($\kappa = 1$, $D = 1/2$, $\bar a = 1/4$, one group with
weight $1/4$ and rate $0$).

## What is not formalized

* In part (iv), stability for signed weights that are small only in the norm of that part,
  $\epsilon = \sup_{|D - 1| \le \delta}(|S_M(D)| + |S_M'(D)|)$, which does not bound the total variation. The paper's
  argument there (continuity of eigenvalues from $M = 0$) stays on paper.
* The equivalence "is an equilibrium if and only if" of part (i) is covered by the project's first-order-condition
  results (`p1_inventory_necessity` and the sufficiency receipts listed in the Technical Appendix), not by this file.
  This file covers the stability clause.

## Axioms

`PublicationRevision59Axioms.lean`: all 5 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
