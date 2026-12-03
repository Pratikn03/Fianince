# PublicationRevision67.lean: correspondence note

Subject: Online Supplement, Theorem S8.1(iii) (`thm:fragility`), finite inventory variance. Namespace
`Paper1Revision67`. The file imports `PublicationRevision66` and four Mathlib modules.

## Paper statement (quoted)

Online Supplement, Theorem S8.1(iii), as revised on 3 December 2026 (`lean_1203c.py`):

> At $\lambda=\lambda_{\mathrm{crit}}$ [...] conditional variance $V(\lambda_{\mathrm{crit}})<2\sigma_F^2<\infty$,
> the effective closed-loop budget $S^*(\lambda_{\mathrm{crit}})<1$, and $\mathrm{Var}(H_t)<\infty$ remain strictly
> finite, while the sensitivities $d\kappa/d\lambda$ and $dV/d\lambda$ diverge as
> $(\lambda_{\mathrm{crit}}-\lambda)^{-1/2}\to+\infty$ as $\lambda\uparrow\lambda_{\mathrm{crit}}$, and so does
> $|d\mathrm{Var}(H_t)/d\lambda|$ if $d\mathrm{Var}(H_t)/dD$ exists near $D_{\mathrm{crit}}$ and is continuous and
> nonzero there.

Before the revision the statement said that $d\mathrm{Var}(H_t)/d\lambda$ diverges, with no condition, and the proof
gave no argument that the derivative of $\mathrm{Var}(H_t)$ in $D$ is nonzero at the fold. The registers listed
"$\mathrm{Var}(H_t)$ and its derivative" as proved on paper only. The conditional statement is proved in
Revision 66 (`fold_sensitivity_of_deriv_ne_zero`); this file proves $\mathrm{Var}(H_t)<\infty$.

## Lean statements (verbatim)

```lean
theorem powers_decay_of_eigenvalues_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E)
    (hT : ∀ ζ : ℂ, (∃ z : E, z ≠ 0 ∧ T z = ζ • z) → ‖ζ‖ < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ b : E, ‖(⇑T)^[n] b‖ ≤ q ^ n * ‖b‖

noncomputable def inventoryLin {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) :
    (Option (Fin K) → ℂ) →ₗ[ℂ] (Option (Fin K) → ℂ) where
  toFun := inventoryTransC κ D ab w r
  -- map_add', map_smul': proved in the file

noncomputable def shockVec {K : ℕ} (κ D : ℝ) (w : Fin K → ℝ) : Option (Fin K) → ℂ :=
  fun i => i.elim (-1) (fun j => (w j : ℂ) * ((κ : ℂ) / (D : ℂ)))

noncomputable def inventoryStepShock {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) (ξ : ℂ) :
    Option (Fin K) → ℂ :=
  fun i => i.elim ((ab : ℂ) * z none - ∑ j, z (some j) - ξ)
    (fun j => (r j : ℂ) * z (some j) + (w j : ℂ) *
      ((-(κ : ℂ) * ((ab : ℂ) * z none - ∑ k, z (some k) - ξ)
        + (κ : ℂ) * ∑ k, (r k : ℂ) * z (some k) / ((D : ℂ) - (r k : ℂ))) / (D : ℂ)))

theorem inventoryStepShock_eq {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) (ξ : ℂ) :
    inventoryStepShock κ D ab w r z ξ = inventoryTransC κ D ab w r z + ξ • shockVec κ D w

theorem impulse_representation {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) (b : E) (ξ : ℕ → ℂ)
    (s : ℕ → E) (h0 : s 0 = 0) (hs : ∀ t, s (t + 1) = T (s t) + ξ (t + 1) • b) :
    ∀ t, s t = ∑ n ∈ Finset.range t, ξ (t - n) • (⇑T)^[n] b

theorem impulse_summable_of_schur {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hstab : ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1)
    (b : Option (Fin K) → ℂ) (i : Option (Fin K)) :
    Summable (fun n : ℕ => ‖((inventoryTransC κ D ab w r)^[n] b) i‖ ^ 2)

noncomputable def inventoryVariance {K : ℕ} (κ D ab sXi : ℝ) (w r : Fin K → ℝ) : ℝ :=
  sXi ^ 2 * ∑' n : ℕ, ‖((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) none‖ ^ 2

theorem inventory_variance_finite_of_equilibrium {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    Summable (fun n : ℕ => ‖((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) none‖ ^ 2)

theorem thm_S8_1_variance_finite_at_fold {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Set.Ioo Dstar 1) :
    Summable (fun n : ℕ => ‖((inventoryTransC (p1_kappaMinus A sF sXi abar Dc) Dc abar
      (fun i => fragPsi A sF sXi abar w r Dc * w i) r)^[n]
      (shockVec (p1_kappaMinus A sF sXi abar Dc) Dc (fun i => fragPsi A sF sXi abar w r Dc * w i))) none‖ ^ 2)

theorem thm_S8_1_variance_finite_below {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Set.Ioo Dstar 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < fragPsi A sF sXi abar w r Dc) :
    ∃ D ∈ Set.Ioc Dc 1, D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
      Summable (fun n : ℕ => ‖((inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar
        (fun i => lam * w i) r)^[n]
        (shockVec (p1_kappaMinus A sF sXi abar D) D (fun i => lam * w i))) none‖ ^ 2)
```

`inventoryTransC` and `inventory_equilibrium_schur_stable` are those of Revision 59; `fragPsi`, `fragG` and
`equilibrium_exists_below` those of Revision 66.

## Correspondence

| Paper | Lean |
|---|---|
| the state $(H_t,u_{\cdot,t+1})$ and its transition without shocks | `inventoryTransC κ D ab w r` (Revision 59) |
| the transition with a noise trade $\xi_{t+1}$: $H_{t+1}=\bar aH_t-\sum_iu_{i,t+1}-\xi_{t+1}$ | `inventoryStepShock`; it equals the shock-free transition plus `ξ • shockVec κ D w` (`inventoryStepShock_eq`) |
| the response of inventory $n$ dates after a unit noise trade | `h_n = ((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) none` |
| $\mathrm{Var}(H_t)$ for uncorrelated noise trades of variance $\sigma_\xi^2$ | `inventoryVariance κ D ab sXi w r = sXi ^ 2 * ∑' n, ‖h_n‖ ^ 2` |
| $\mathrm{Var}(H_t)<\infty$ | `Summable fun n => ‖h_n‖ ^ 2` |
| at $\lambda=\lambda_{\mathrm{crit}}$ | `κ = p1_kappaMinus A sF sXi abar Dc`, weights `fragPsi A sF sXi abar w r Dc * w i` |

## What is established

* `powers_decay_of_eigenvalues_lt_one`: a linear map of a finite-dimensional complex normed space whose eigenvalues
  all have modulus below one satisfies $\|T^nb\|\le q^n\|b\|$ for some $q<1$ and all large $n$.
* `impulse_representation`: a path that starts at rest and moves by $s_{t+1}=Ts_t+\xi_{t+1}b$ is
  $\sum_{n<t}\xi_{t-n}T^nb$, so inventory is $\sum_{n<t}\xi_{t-n}h_n$.
* `impulse_summable_of_schur`: under Schur stability every coordinate of every impulse response is square summable.
* `inventory_variance_finite_of_equilibrium`: at every solution of $D=1-\kappa S_M(D)$ with positive weights and
  rates below $D$, $\sum_nh_n^2<\infty$.
* `thm_S8_1_variance_finite_at_fold`: this holds at $(D_{\mathrm{crit}},\lambda_{\mathrm{crit}})$.
* `thm_S8_1_variance_finite_below`: and at an equilibrium on the principal branch for every
  $0\le\lambda<\lambda_{\mathrm{crit}}$.

## Proof

In finite dimension the spectrum of a linear map is its set of eigenvalues, so the spectral radius is below one, and
Gelfand's formula gives $\|T^n\|\le q^n$ for large $n$. Schur stability is Revision 59. At the fold,
$F_-(D_{\mathrm{crit}};\lambda_{\mathrm{crit}})=0$ is the first equation of the system for the weights
$\lambda_{\mathrm{crit}}w_i$.

## Hypotheses and scope

The Lean statement is the square summability of the impulse response of inventory. That $\mathrm{Var}(H_t)$ equals
$\sigma_\xi^2\sum_nh_n^2$ for uncorrelated noise trades is the definition `inventoryVariance`; no probability
space is built. The registers list this as a Lean hypothesis.

## What is not formalized

That $d\mathrm{Var}(H_t)/dD$ exists near the fold and is continuous and nonzero there. It is a
hypothesis of the revised statement, not a claim.

## Axioms

`PublicationRevision67Axioms.lean` prints the axioms of all 7 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
