import PublicationRevision66
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Paper 1, revision 67: Theorem S8.1(iii) (`thm:fragility`), the inventory variance is finite

Online Supplement, Theorem `thm:fragility`(iii): at `λ = λ_crit`, "`Var(H_t) < ∞` remain[s] strictly finite".

The state of the inventory economy is `(H_t, u_{·,t+1})` (Revision 59). With a noise-trade shock `ξ_{t+1}` it moves by
`inventoryStepShock`, which is the shock-free transition plus `ξ_{t+1}` times the fixed vector `shockVec`
(`inventoryStepShock_eq`). So from rest the state is `∑_{n<t} ξ_{t-n} Tⁿ b` (`impulse_representation`), and inventory
is `∑_{n<t} ξ_{t-n} h_n` with impulse response `h_n = (Tⁿ b)_H`. For uncorrelated shocks of variance `σ_ξ²` the
stationary variance of inventory is `σ_ξ² ∑_n h_n²` (`inventoryVariance`); it is finite exactly when `h` is square
summable.

* `powers_decay_of_eigenvalues_lt_one`: a linear map of a finite-dimensional complex normed space whose eigenvalues
  all lie in the open unit disk has `‖Tⁿ b‖ ≤ qⁿ ‖b‖` for some `q < 1` and all large `n` (the spectrum is the set of
  eigenvalues; Gelfand's formula).
* `impulse_summable_of_schur`: under Schur stability every coordinate of every impulse response is square summable.
* `inventory_variance_finite_of_equilibrium`: at every solution of `D = 1 - κ S_M(D)` with positive weights and
  rates below `D`, `∑_n h_n² < ∞`.
* `thm_S8_1_variance_finite_at_fold`: this holds at `(D_crit, λ_crit)`.
* `thm_S8_1_variance_finite_below`: and at an equilibrium on the principal branch for every `0 ≤ λ < λ_crit`.
-/

namespace Paper1Revision67

open Filter Topology Finset CurrentMM Paper1Revision55a Paper1Revision59 Paper1Revision66
open scoped NNReal ENNReal

/-- **Geometric decay from the eigenvalues.** -/
theorem powers_decay_of_eigenvalues_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E)
    (hT : ∀ ζ : ℂ, (∃ z : E, z ≠ 0 ∧ T z = ζ • z) → ‖ζ‖ < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ b : E, ‖(⇑T)^[n] b‖ ≤ q ^ n * ‖b‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  set TL : E →L[ℂ] E := LinearMap.toContinuousLinearMap T with hTL
  have hcoe : ∀ b, TL b = T b := fun b => rfl
  have hspec : ∀ ζ ∈ spectrum ℂ TL, ‖ζ‖₊ < (1 : ℝ≥0) := by
    intro ζ hζ
    rw [ContinuousLinearMap.spectrum_eq] at hζ
    have hev : Module.End.HasEigenvalue (TL : E →ₗ[ℂ] E) ζ :=
      Module.End.hasEigenvalue_iff_mem_spectrum.mpr hζ
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hTv : T v = ζ • v := hv.apply_eq_smul
    have := hT ζ ⟨v, hv.2, hTv⟩
    exact_mod_cast this
  have hρ : spectralRadius ℂ TL < ((1 : ℝ≥0) : ℝ≥0∞) := spectrum.spectralRadius_lt_of_forall_lt TL hspec
  obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
  have hq2' : q < 1 := by exact_mod_cast hq2
  have hev := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius TL).eventually (gt_mem_nhds hq1)
  have hit : ∀ (m : ℕ) (b : E), (TL ^ m) b = (⇑T)^[m] b := by
    intro m
    induction m with
    | zero => intro b; simp
    | succ m ih =>
      intro b
      rw [pow_succ]
      show (TL ^ m) (TL b) = _
      rw [ih, Function.iterate_succ_apply, hcoe]
  refine ⟨q, q.2, by exact_mod_cast hq2', ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 b
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : ((‖TL ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) ^ (n : ℝ) < (q : ℝ≥0∞) ^ (n : ℝ) :=
    ENNReal.rpow_lt_rpow hn hnpos
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hnpos.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
    ← ENNReal.coe_pow, ENNReal.coe_lt_coe] at h1
  have h2 : ‖TL ^ n‖ ≤ (q : ℝ) ^ n := by exact_mod_cast h1.le
  rw [← hit]
  exact ((TL ^ n).le_opNorm b).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))

/-- The shock-free transition of Revision 59 as a linear map. -/
noncomputable def inventoryLin {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) :
    (Option (Fin K) → ℂ) →ₗ[ℂ] (Option (Fin K) → ℂ) where
  toFun := inventoryTransC κ D ab w r
  map_add' := by
    intro z z'
    funext i
    cases i with
    | none =>
      simp only [inventoryTransC, Option.elim_none, Pi.add_apply, Finset.sum_add_distrib]
      ring
    | some j =>
      simp only [inventoryTransC, Option.elim_some, Pi.add_apply, Finset.sum_add_distrib, mul_add, add_div]
      ring
  map_smul' := by
    intro c z
    funext i
    have h1 : ∑ j, c * z (some j) = c * ∑ j, z (some j) := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ k, (r k : ℂ) * (c * z (some k)) / ((D : ℂ) - (r k : ℂ)) =
        c * ∑ k, (r k : ℂ) * z (some k) / ((D : ℂ) - (r k : ℂ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    cases i with
    | none =>
      simp only [inventoryTransC, Option.elim_none, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h1]
      ring
    | some j =>
      simp only [inventoryTransC, Option.elim_some, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h1, h2]
      ring

/-- The load of a unit noise-trade shock on the state: inventory falls by one, the price rises by `κ/D`, and group
`j`'s next trade rises by `w_j κ/D`. -/
noncomputable def shockVec {K : ℕ} (κ D : ℝ) (w : Fin K → ℝ) : Option (Fin K) → ℂ :=
  fun i => i.elim (-1) (fun j => (w j : ℂ) * ((κ : ℂ) / (D : ℂ)))

/-- The transition with a noise-trade shock `ξ`: `H' = ā H - ∑ u - ξ`, and the price and the groups' trades respond
to `H'` as in Revision 59. -/
noncomputable def inventoryStepShock {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) (ξ : ℂ) :
    Option (Fin K) → ℂ :=
  fun i => i.elim ((ab : ℂ) * z none - ∑ j, z (some j) - ξ)
    (fun j => (r j : ℂ) * z (some j) + (w j : ℂ) *
      ((-(κ : ℂ) * ((ab : ℂ) * z none - ∑ k, z (some k) - ξ)
        + (κ : ℂ) * ∑ k, (r k : ℂ) * z (some k) / ((D : ℂ) - (r k : ℂ))) / (D : ℂ)))

/-- **The shock enters additively through `shockVec`.** -/
theorem inventoryStepShock_eq {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) (ξ : ℂ) :
    inventoryStepShock κ D ab w r z ξ = inventoryTransC κ D ab w r z + ξ • shockVec κ D w := by
  funext i
  cases i with
  | none =>
    simp only [inventoryStepShock, inventoryTransC, shockVec, Option.elim_none, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  | some j =>
    simp only [inventoryStepShock, inventoryTransC, shockVec, Option.elim_some, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- **Impulse representation.** A path that starts at rest and moves by `s_{t+1} = T s_t + ξ_{t+1} b` is
`s_t = ∑_{n<t} ξ_{t-n} Tⁿ b`. -/
theorem impulse_representation {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) (b : E) (ξ : ℕ → ℂ)
    (s : ℕ → E) (h0 : s 0 = 0) (hs : ∀ t, s (t + 1) = T (s t) + ξ (t + 1) • b) :
    ∀ t, s t = ∑ n ∈ Finset.range t, ξ (t - n) • (⇑T)^[n] b := by
  intro t
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hs, ih, map_sum, Finset.sum_range_succ']
    simp only [map_smul, Function.iterate_succ_apply', Nat.add_sub_add_right, Nat.sub_zero,
      Function.iterate_zero, id_eq]

/-- **Square-summable impulse responses under Schur stability.** -/
theorem impulse_summable_of_schur {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hstab : ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1)
    (b : Option (Fin K) → ℂ) (i : Option (Fin K)) :
    Summable (fun n : ℕ => ‖((inventoryTransC κ D ab w r)^[n] b) i‖ ^ 2) := by
  obtain ⟨q, hq0, hq1, hev⟩ := powers_decay_of_eigenvalues_lt_one (inventoryLin κ D ab w r)
    (fun ζ ⟨z, hz, h⟩ => hstab ζ ⟨z, hz, h⟩)
  have hgeo : Summable (fun n : ℕ => (q ^ 2) ^ n * ‖b‖ ^ 2) :=
    (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_right _
  refine hgeo.of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with n hn
  have h1 : ‖((inventoryTransC κ D ab w r)^[n] b) i‖ ≤ q ^ n * ‖b‖ :=
    (norm_le_pi_norm ((inventoryTransC κ D ab w r)^[n] b) i).trans (hn b)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖((inventoryTransC κ D ab w r)^[n] b) i‖ ^ 2 ≤ (q ^ n * ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (q ^ 2) ^ n * ‖b‖ ^ 2 := by ring

/-- The stationary variance of inventory for uncorrelated noise trades of variance `σ_ξ²`: `σ_ξ² ∑_n h_n²`, with
`h_n` the response of inventory `n` dates after a unit shock. -/
noncomputable def inventoryVariance {K : ℕ} (κ D ab sXi : ℝ) (w r : Fin K → ℝ) : ℝ :=
  sXi ^ 2 * ∑' n : ℕ, ‖((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) none‖ ^ 2

/-- **Finite inventory variance at every equilibrium with positive weights and rates below `D`.** -/
theorem inventory_variance_finite_of_equilibrium {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    Summable (fun n : ℕ => ‖((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) none‖ ^ 2) :=
  impulse_summable_of_schur κ D ab w r
    (inventory_equilibrium_schur_stable κ D ab w r hκ hab0 habD hr0 hrD hw hD) _ _

/-- **Theorem S8.1(iii): the inventory variance is finite at the threshold.** At `(D_crit, λ_crit)`, with
`κ = κ_-(D_crit)` and weights `λ_crit w_i`, the impulse response of inventory is square summable. -/
theorem thm_S8_1_variance_finite_at_fold {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Set.Ioo Dstar 1) :
    Summable (fun n : ℕ => ‖((inventoryTransC (p1_kappaMinus A sF sXi abar Dc) Dc abar
      (fun i => fragPsi A sF sXi abar w r Dc * w i) r)^[n]
      (shockVec (p1_kappaMinus A sF sXi abar Dc) Dc (fun i => fragPsi A sF sXi abar w r Dc * w i))) none‖ ^ 2) := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hDr : ∀ i, r i < Dc := fun i => lt_of_le_of_lt (hDstar2 i) hDc.1
  have hDmin : abar + 2 * A * sF * sXi ≤ Dc := by linarith [hDc.1]
  have hl := (lambda_crit_bounds hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc).1
  have hg := fragG_pos_of_le hK A sF sXi abar w r Dc hA hsF hsXi hab0 hw hDr hDmin
  have hκ := kappaMinus_pos_of_le A sF sXi abar Dc hA hsF hsXi hab0 hDmin
  have hsum : ∑ i, fragPsi A sF sXi abar w r Dc * w i / (Dc - r i) =
      fragPsi A sF sXi abar w r Dc * ∑ i, w i / (Dc - r i) := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  have heq : Dc = 1 - p1_kappaMinus A sF sXi abar Dc *
      ∑ i, fragPsi A sF sXi abar w r Dc * w i / (Dc - r i) := by
    rw [hsum]
    have h1 : fragPsi A sF sXi abar w r Dc * fragG A sF sXi abar w r Dc = 1 - Dc := by
      unfold fragPsi; exact div_mul_cancel₀ _ hg.ne'
    have h2 : p1_kappaMinus A sF sXi abar Dc * (fragPsi A sF sXi abar w r Dc * ∑ i, w i / (Dc - r i)) =
        fragPsi A sF sXi abar w r Dc * fragG A sF sXi abar w r Dc := by
      unfold fragG; ring
    linarith
  exact inventory_variance_finite_of_equilibrium _ Dc abar _ r hκ hab0 (by linarith) hr0 hDr
    (fun i => mul_pos hl (hw i)) heq

/-- **Finite inventory variance below the threshold.** For `0 ≤ λ < λ_crit` the equilibrium of
`equilibrium_exists_below` has a square-summable inventory impulse response. -/
theorem thm_S8_1_variance_finite_below {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Set.Ioo Dstar 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < fragPsi A sF sXi abar w r Dc) :
    ∃ D ∈ Set.Ioc Dc 1, D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
      Summable (fun n : ℕ => ‖((inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar
        (fun i => lam * w i) r)^[n]
        (shockVec (p1_kappaMinus A sF sXi abar D) D (fun i => lam * w i))) none‖ ^ 2) := by
  obtain ⟨D, hD, hF, -, -, -, hstab⟩ := equilibrium_exists_below hK A sF sXi abar Dstar Dc w r hA hsF hsXi
    hab0 hw hr0 hDstar1 hDstar2 hDc lam hlam0 hlam
  exact ⟨D, hD, hF, impulse_summable_of_schur _ D abar _ r hstab _ _⟩

end Paper1Revision67
