# PublicationRevision61.lean: correspondence note

Subject: stability in main text Theorem 5.1(iv) (`n:thm_inventory`) for weights of both signs. Namespace
`Paper1Revision61`. The file imports `PublicationRevision59`.

## Paper statement (quoted)

Main text, Theorem 5.1(iv) (`Paper1_JEDC_main.tex`):

> Let $\Lambda_0 > 0$, fix $\delta > 0$ with $\max_i r_i < 1 - \delta$, and suppose
> $\epsilon = \sup_{|D - 1| \le \delta}(|S_M(D)| + |S_M'(D)|)$ is small. Then there exists a unique equilibrium near
> $(\kappa_-, 1)$ [...]

By part (i) an equilibrium has Schur-stable state dynamics. The proof of part (iv) ends: "Stability holds by
continuity of eigenvalues from $M = 0$."

## Lean statements (verbatim)

```lean
noncomputable def SM {K : ℕ} (w r : Fin K → ℝ) (D : ℝ) : ℝ := ∑ i, w i / (D - r i)

noncomputable def numer {K : ℕ} (w r : Fin K → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * ∏ j ∈ univ.erase i, (X - C (r j))

theorem numer_degree_lt {K : ℕ} (w r : Fin K → ℝ) : (numer w r).degree < (K : WithBot ℕ)

theorem numer_eval {K : ℕ} (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, x ≠ r i) :
    (numer w r).eval x = (∏ i, (x - r i)) * SM w r x

theorem numer_eval_rate {K : ℕ} (w r : Fin K → ℝ) (i : Fin K) :
    (numer w r).eval (r i) = w i * ∏ j ∈ univ.erase i, (r i - r j)

theorem weights_zero_of_SM_zero {K : ℕ} (w r d : Fin K → ℝ) (hr : Function.Injective r)
    (hd : Function.Injective d) (hdr : ∀ j i, d j ≠ r i) (h : ∀ j, SM w r (d j) = 0) : w = 0

theorem weights_bounded_by_SM {K : ℕ} (r : Fin K → ℝ) (δ : ℝ) (hδ : 0 < δ) (hr : Function.Injective r)
    (hr1 : ∀ i, r i < 1 - δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin K → ℝ) (ε : ℝ),
      (∀ D ∈ Set.Icc (1 : ℝ) (1 + δ), |SM w r D| ≤ ε) → ∑ i, |w i| ≤ C * ε

theorem inventory_schur_stable_small_signed {K : ℕ} (r : Fin K → ℝ) (δ κmax : ℝ) (hδ : 0 < δ) (hκmax : 0 < κmax)
    (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1 - δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (w : Fin K → ℝ) (κ D ab : ℝ), 0 < κ → κ ≤ κmax → |D - 1| ≤ δ / 2 → 0 ≤ ab → ab < D →
      ab < 1 → D = 1 - κ * ∑ i, w i / (D - r i) →
      (∀ D' ∈ Set.Icc (1 - δ) (1 + δ), |SM w r D'| ≤ ε₀) →
      ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ Paper1Revision59.inventoryTransC κ D ab w r z = ζ • z) →
        ‖ζ‖ < 1
```

`inventory_schur_stable_small_signed_example` instantiates the last theorem at rates $0$ and $1/4$, $\delta = 1/2$,
$\kappa_{\max} = 1$.

## Correspondence

| Paper | Lean |
|---|---|
| $S_M(D) = \sum_i w_i / (D - r_i)$ | `SM w r D` |
| $\max_i r_i < 1 - \delta$ | `hr1 : ∀ i, r i < 1 - δ` |
| $\epsilon = \sup_{\lvert D - 1\rvert \le \delta}(\lvert S_M(D)\rvert + \lvert S_M'(D)\rvert)$ is small | `∀ D' ∈ Set.Icc (1 - δ) (1 + δ), \|SM w r D'\| ≤ ε₀`. The Lean hypothesis is weaker: it bounds $S_M$ only, not $S_M'$ |
| an equilibrium near $(\kappa_-, 1)$ | a solution of `D = 1 - κ * ∑ i, w i / (D - r i)` with `\|D - 1\| ≤ δ / 2` and `0 < κ ≤ κmax` |
| Schur-stable state dynamics | every eigenvalue of `Paper1Revision59.inventoryTransC` has modulus below one |
| weights of any sign | no sign condition on `w` |

## What the file establishes

For fixed distinct rates in $[0, 1 - \delta)$ and a bound $\kappa_{\max}$ on impact there is a threshold
$\epsilon_0 > 0$ such that every solution of $D = 1 - \kappa S_M(D)$ within $\delta/2$ of $1$, for weights of any sign
with $|S_M| \le \epsilon_0$ on $[1 - \delta, 1 + \delta]$, has Schur-stable state dynamics. With Revision 59 (positive
weights, rates below $D$) this covers the stability claim of part (iv).

## Proof

The numerator of $S_M$ over the common denominator is a polynomial of degree below $K$. If $S_M$ vanishes at $K$
distinct points that are not rates, the polynomial is zero, and its value at $r_i$, which is $w_i \prod_{j \ne
i}(r_i - r_j)$, gives $w_i = 0$. So the linear map from weights to the values of $S_M$ at $K$ points of $[1, 1 +
\delta]$ is injective, and an injective linear map on a finite-dimensional space is bounded below
(`LinearMap.exists_antilipschitzWith`): $\sum_i |w_i| \le C\epsilon$. With $D - r_i > \delta/2$ and $1 - r_i >
\delta$ this gives $\kappa \sum_i |w_i/(D - r_i)|/(1 - r_i) \le 1/2$ for $\epsilon \le \delta^2/(4\kappa_{\max}C)$,
and `Paper1Revision59.inventory_schur_stable_of_abs` applies. No eigenvalue-continuity argument is used.

## Hypotheses and scope

* **Distinct rates** (`Function.Injective r`). Groups with equal rates are merged first; merging changes neither $S_M$
  nor the price process (Theorem 5.1(iii)).
* **The threshold depends on the rates.** `ε₀` is chosen after `r`, `δ` and `κmax`. For weights of both signs this is
  necessary: the constant `C` grows as rates approach each other. The paper's "is small" does not say what the
  threshold depends on; the claims register records that for signed weights it depends on the rates.
* **A bound on impact** (`κ ≤ κmax`): the equilibrium of part (iv) lies near $\kappa_-$, so any $\kappa_{\max} >
  \kappa_-$ serves.
* `0 ≤ ā < D`, `ā < 1`, rates nonnegative: parameter ranges of the model.

The example shows the hypotheses satisfiable.

## What is not formalized

Nothing of the stability claim of Theorem 5.1(iv). Existence and uniqueness of the equilibrium near $(\kappa_-, 1)$
and the expansion are in the project (`p1_inventory_small_feedback_uniform`), not in this file.

## Axioms

`PublicationRevision61Axioms.lean`: all 7 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
