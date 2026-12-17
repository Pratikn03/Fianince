import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Deep Spectral Banach Contraction and Hilbert Space Decomposition

First-principles Mathlib functional-analysis proofs:
1. `banach_equilibrium_contraction`: Banach fixed-point existence, uniqueness, and
   geometric convergence bound in any nonempty complete metric space for a
   `ContractingWith K T` operator (`K < 1`).
2. `banach_equilibrium_apriori_iterate`: Mathlib's `apriori_dist_iterate_fixedPoint_le`
   bound in terms of the initial step `dist p0 (T p0)` and `Tendsto` convergence.
3. `inner_product_spectral_cauchy_schwarz`: Cauchy-Schwarz inequality `|⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖`
   and the parallelogram law `‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)` in any
   real `InnerProductSpace ℝ H` for orthogonal decomposition of pricing-error versus
   fundamental components.
4. `orthogonal_decomposition_pythagoras`: Pythagorean identity `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`
   when `⟪x, y⟫_ℝ = 0`.
-/

namespace DeepSpectralBanachContraction

open scoped InnerProductSpace

/-- Banach equilibrium contraction theorem:
for any `K : NNReal` with `K < 1` and contraction `T : α → α` on a nonempty complete metric
space `α`, there exists a unique fixed point `p_star = T p_star`, and every iterate `T^[t] p0`
converges geometrically to `p_star` with
`dist (T^[t] p0) p_star ≤ (K : ℝ) ^ t * dist p0 p_star / (1 - (K : ℝ))`. -/
theorem banach_equilibrium_contraction {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] {K : NNReal} (hK : K < 1) {T : α → α} (hT : ContractingWith K T) :
    ∃ p_star : α,
      T p_star = p_star ∧
        (∀ q : α, T q = q → q = p_star) ∧
        (∀ p0 : α, ∀ t : ℕ,
          dist (T^[t] p0) p_star ≤ (K : ℝ) ^ t * dist p0 p_star / (1 - (K : ℝ))) := by
  let p_star : α := hT.fixedPoint T
  have hp_fix : Function.IsFixedPt T p_star := hT.fixedPoint_isFixedPt
  refine ⟨p_star, hp_fix.eq, ?_, ?_⟩
  · intro q hq
    exact hT.fixedPoint_unique hq
  · intro p0 t
    have h_iter : dist (T^[t] p0) (T^[t] p_star) ≤ (K : ℝ) ^ t * dist p0 p_star := by
      simpa only [NNReal.coe_pow] using (hT.toLipschitzWith.iterate t).dist_le_mul p0 p_star
    have h_fix_t : T^[t] p_star = p_star := (hp_fix.iterate t).eq
    rw [h_fix_t] at h_iter
    have hK_real_lt : (K : ℝ) < 1 := by exact_mod_cast hK
    have h_denom_pos : 0 < 1 - (K : ℝ) := sub_pos.mpr hK_real_lt
    have h_denom_le_one : 1 - (K : ℝ) ≤ 1 := sub_le_self 1 K.coe_nonneg
    have h_num_nonneg : 0 ≤ (K : ℝ) ^ t * dist p0 p_star := by positivity
    have h_le_div :
        (K : ℝ) ^ t * dist p0 p_star ≤ (K : ℝ) ^ t * dist p0 p_star / (1 - (K : ℝ)) := by
      rw [le_div_iff₀ h_denom_pos]
      calc
        (K : ℝ) ^ t * dist p0 p_star * (1 - (K : ℝ))
            ≤ (K : ℝ) ^ t * dist p0 p_star * 1 :=
              mul_le_mul_of_nonneg_left h_denom_le_one h_num_nonneg
        _ = (K : ℝ) ^ t * dist p0 p_star := mul_one _
    exact h_iter.trans h_le_div

/-- A priori geometric convergence rate in terms of the initial residual `dist p0 (T p0)` and
topological convergence `T^[n] p0 → hT.fixedPoint T` from Mathlib's `ContractingWith`. -/
theorem banach_equilibrium_apriori_iterate {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] {K : NNReal} {T : α → α} (hT : ContractingWith K T) (p0 : α) (t : ℕ) :
    dist (T^[t] p0) (hT.fixedPoint T) ≤
        dist p0 (T p0) * (K : ℝ) ^ t / (1 - (K : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ => T^[n] p0) Filter.atTop (nhds (hT.fixedPoint T)) :=
  ⟨hT.apriori_dist_iterate_fixedPoint_le p0 t, hT.tendsto_iterate_fixedPoint p0⟩

/-- Spectral Cauchy-Schwarz inequality and parallelogram law in any real inner product space:
`|⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖` and `‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)`. -/
theorem inner_product_spectral_cauchy_schwarz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ ∧
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  ⟨abs_real_inner_le_norm x y, parallelogram_law_with_norm ℝ x y⟩

/-- Pythagorean theorem for orthogonal decomposition in a real inner product space:
if `⟪x, y⟫_ℝ = 0`, then `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`. -/
theorem orthogonal_decomposition_pythagoras {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} (hxy : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, hxy]
  ring

end DeepSpectralBanachContraction
