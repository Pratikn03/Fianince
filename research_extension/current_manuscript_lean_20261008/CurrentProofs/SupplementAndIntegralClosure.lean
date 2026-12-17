import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CurrentProofs.WhittleSpectralKL

/-!
# Supplement and Integral Closure

Formalizes four supplementary propositions and the Mathlib Lebesgue set-integral
nonnegativity of the Whittle spectral KL divergence:
1. `strategic_relabeling_invariance` (`S-n:relabelmain`): uniform weight splitting
   across `m` sub-accounts preserves total weight and strictly reduces per-account weight
   for `2 ≤ m`.
2. `wall_clock_decay_monotone` (`Prop. S18.2`): exponential wall-clock decay is strictly
   monotone decreasing in elapsed time `ΔT`.
3. `deferral_estimation_band` (`Prop. S21.1`): midpoint estimator `b_hat = (S_hat + a_hat)/2`
   inherits the uniform estimation error bound `δ`.
4. `whittle_set_integral_nonneg`: nonnegativity of the Mathlib Lebesgue set integral of
   `WhittleSpectralKL.whittleIntegrand (f1 ω) (f0 ω)` over `[-π, π]`.
-/

namespace SupplementAndIntegralClosure

theorem strategic_relabeling_invariance {w : ℝ} {m : ℕ} (hm : 0 < m) :
    (∑ _i ∈ Finset.range m, w / (m : ℝ)) = w ∧
      (2 ≤ m → 0 < w → w / (m : ℝ) < w) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  constructor
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ w hm_ne]
  · intro hm2 hw
    have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self hw hm_gt_one

theorem wall_clock_decay_monotone {w ρ ΔT1 ΔT2 : ℝ}
    (hw : 0 < w) (hρ : 0 < ρ) (hT : ΔT1 < ΔT2) :
    w * Real.exp (-ρ * ΔT2) < w * Real.exp (-ρ * ΔT1) := by
  have hneg : -ρ * ΔT2 < -ρ * ΔT1 := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg) hw

theorem deferral_estimation_band {a_hat a S_hat S b_hat b δ : ℝ}
    (ha : |a_hat - a| ≤ δ) (hS : |S_hat - S| ≤ δ)
    (hb : b = (S + a) / 2) (hb_hat : b_hat = (S_hat + a_hat) / 2) :
    |b_hat - b| ≤ δ := by
  rw [abs_le] at ha hS ⊢
  subst hb hb_hat
  constructor <;> linarith

theorem whittle_set_integral_nonneg (f1 f0 : ℝ → ℝ)
    (hf : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 < f1 ω ∧ 0 < f0 ω) :
    0 ≤ ∫ ω in Set.Icc (-Real.pi) Real.pi,
      WhittleSpectralKL.whittleIntegrand (f1 ω) (f0 ω) := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
  intro ω hω
  exact WhittleSpectralKL.whittleIntegrand_nonneg (hf ω hω).1 (hf ω hω).2

end SupplementAndIntegralClosure
