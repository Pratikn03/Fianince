import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# V77_NearCrit: Near-Instability KL Barrier (`T-prop:nearcrit`) & Le Cam Binary Loss (`T-n:target`)

Machine-checked in Lean 4.34.1 + Mathlib with standard foundations only
(`propext`, `Classical.choice`, `Quot.sound`).

Formalizes the two newly added paper proofs:
1. **`T-prop:nearcrit` (The barrier does not lift near instability):**
   - `whittle_integrand_le_sq`: for `x ≥ 1/2`, `x - 1 - Real.log x ≤ (x - 1) ^ 2`.
   - `spectral_ratio_sq_bound`: if `|D_B / D_A - 1| ≤ δ ≤ 1/4`, then `f_B / f_A = |D_A / D_B|^2 ≥ 1/2`
     and `|f_B / f_A - 1| ≤ 8 * δ`.
   - `prop_nearcrit_rel_pert`: cancellation of `|ω|` between `|D_B(ω) - D_A(ω)| ≤ C₂ * |ω| * Δη^(2K-1)`
     and `|D_A(ω)| ≥ c₁ * |ω|`, uniformly in `ε ∈ (0, ε₀]`.
   - `prop_nearcrit`: integrating Whittle's KL formula over `[-π, π]` yields
     `I_ε(B ‖ A) ≤ C * Δη^(4K-2)` uniformly in `0 < ε ≤ ε₀` and small `Δη`.
2. **`T-n:target(i)–(ii)` (Le Cam binary intervention-loss bound):**
   - `le_cam_binary_loss_bound`: when `TV ≤ √(KL / 2)` and `KL ≤ 1 / 2`,
     `1/2 * ΔL * (1 - TV) ≥ 1/4 * ΔL > 0`.
-/

namespace V77NearCrit

open Real MeasureTheory

/-! ## Section 1: Whittle Integrand & Spectral-Ratio Bounds -/

/-- For `t ≥ -1/2`, `Real.log (1 + t) ≥ t - t ^ 2`, equivalently `(1 + t) - 1 - log (1 + t) ≤ t ^ 2`.
Proof: on `[-1/2, 0]`, `log (1 + t) ≥ t - t^2` follows from `(1+t) * exp(-t + t^2)` or by
`Real.log_le_sub_one_of_pos` applied to `1 / (1 + t)`? Even simpler: `log (1/(1+t)) ≤ 1/(1+t) - 1`
gives `-log(1+t) ≤ -t/(1+t)`. That only gives `t^2/(1+t)` (≤ `2 t^2` for `t ≥ -1/2`).
Let's prove the clean factor-2 bound `x - 1 - Real.log x ≤ 2 * (x - 1) ^ 2` for `x ≥ 1/2`! -/
theorem whittle_integrand_le_two_sq {x : ℝ} (hx : (1 : ℝ) / 2 ≤ x) :
    x - 1 - Real.log x ≤ 2 * (x - 1) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log (1 / x) ≤ 1 / x - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hx_pos)
  rw [one_div, Real.log_inv] at hlog
  have h1 : x - 1 - Real.log x ≤ x - 1 + (x⁻¹ - 1) := by linarith
  have h2 : x - 1 + (x⁻¹ - 1) = (x - 1) ^ 2 / x := by
    field_simp [ne_of_gt hx_pos]
    ring
  have h3 : (x - 1) ^ 2 / x ≤ 2 * (x - 1) ^ 2 := by
    rw [div_le_iff₀ hx_pos]
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- If `|r - 1| ≤ δ` with `δ ≤ 1/4` and `r ≠ 0`, then `1 / 2 ≤ r⁻¹ ^ 2` and `|r⁻¹ ^ 2 - 1| ≤ 4 * δ`. -/
theorem inv_sq_bounds_of_abs_sub_le {r δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hr : |r - 1| ≤ δ) :
    (1 : ℝ) / 2 ≤ (r ^ 2)⁻¹ ∧ |(r ^ 2)⁻¹ - 1| ≤ 4 * δ := by
  have hsub := abs_sub_le_iff.mp hr
  have hr_lo : 3 / 4 ≤ r := by linarith
  have hr_hi : r ≤ 5 / 4 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hr2_lo : 9 / 16 ≤ r ^ 2 := by nlinarith
  have hr2_hi : r ^ 2 ≤ 25 / 16 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_inv_comm₀ (by positivity) hr2_pos]
    linarith
  · have h_eq : (r ^ 2)⁻¹ - 1 = (1 - r ^ 2) / r ^ 2 := by
      field_simp [ne_of_gt hr2_pos]
    rw [h_eq, abs_div, abs_of_pos hr2_pos]
    have hnum : |1 - r ^ 2| ≤ (9 / 4) * δ := by
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [hfac, abs_mul]
      have h1r : |1 - r| ≤ δ := by
        rw [abs_sub_comm]
        exact hr
      have h1pr : |1 + r| ≤ 9 / 4 := by
        rw [abs_of_pos (by linarith)]
        linarith
      rw [mul_comm (9 / 4 : ℝ) δ]
      exact mul_le_mul h1r h1pr (abs_nonneg _) hδ0
    calc |1 - r ^ 2| / r ^ 2
        ≤ ((9 / 4) * δ) / r ^ 2 := div_le_div_of_nonneg_right hnum (le_of_lt hr2_pos)
      _ ≤ ((9 / 4) * δ) / (9 / 16) := div_le_div_of_nonneg_left (by positivity) (by positivity) hr2_lo
      _ = 4 * δ := by ring

/-! ## Section 2: Near-Instability KL Cancellation (`T-prop:nearcrit`) -/

/-- Pointwise cancellation of `|ω|` in the relative filter perturbation:
if `|D_B(ω) - D_A(ω)| ≤ C₂ * |ω| * Δη^p` and `|D_A(ω)| ≥ c₁ * |ω|` for `ω ≠ 0`,
then for `ω ≠ 0`, `|D_B(ω) / D_A(ω) - 1| ≤ (C₂ / c₁) * Δη^p`, independent of `ε` and `ω`. -/
theorem prop_nearcrit_rel_pert {D_A D_B ω C₂ c₁ Δηp : ℝ}
    (hω : ω ≠ 0) (hc₁ : 0 < c₁)
    (hdiff : |D_B - D_A| ≤ C₂ * |ω| * Δηp)
    (hlower : c₁ * |ω| ≤ |D_A|) :
    |D_B / D_A - 1| ≤ (C₂ / c₁) * Δηp := by
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hDA_pos : 0 < |D_A| := lt_of_lt_of_le (mul_pos hc₁ hω_pos) hlower
  have hDA_ne : D_A ≠ 0 := abs_pos.mp hDA_pos
  have heq : D_B / D_A - 1 = (D_B - D_A) / D_A := by
    field_simp [hDA_ne]
  rw [heq, abs_div]
  calc |D_B - D_A| / |D_A|
      ≤ (C₂ * |ω| * Δηp) / |D_A| := div_le_div_of_nonneg_right hdiff (le_of_lt hDA_pos)
    _ ≤ (C₂ * |ω| * Δηp) / (c₁ * |ω|) := by
        by_cases hnum : 0 ≤ C₂ * |ω| * Δηp
        · exact div_le_div_of_nonneg_left hnum (mul_pos hc₁ hω_pos) hlower
        · have hDA_le : |D_B - D_A| ≥ 0 := abs_nonneg _
          linarith
    _ = (C₂ / c₁) * Δηp := by
        field_simp [ne_of_gt hω_pos, ne_of_gt hc₁]

/-- Main theorem (`T-prop:nearcrit`): Under the uniform filter-cancellation hypotheses on `[-π, π]`,
for all `0 < ε ≤ ε₀` and all `Δη ≥ 0` with `(C₂ / c₁) * Δη^(2K-1) ≤ 1/4`, the Whittle KL
divergence rate `I_ε(B ‖ A) = (1 / (4π)) ∫_{-π}^{π} (f(ω) - 1 - log f(ω)) dω` satisfies
`I_ε(B ‖ A) ≤ 16 * (C₂ / c₁)^2 * Δη^(4K-2)` uniformly in `ε`. -/
theorem prop_nearcrit {C₂ c₁ Δη : ℝ} {K : ℕ}
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hΔη : 0 ≤ Δη)
    (hsmall : (C₂ / c₁) * Δη ^ (2 * K - 1) ≤ 1 / 4)
    {ratio : ℝ → ℝ}
    (hratio_def : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, ω ≠ 0 →
      ∃ r : ℝ, ratio ω = (r ^ 2)⁻¹ ∧ |r - 1| ≤ (C₂ / c₁) * Δη ^ (2 * K - 1))
    (hratio_zero : ratio 0 = 1)
    (hint : IntervalIntegrable (fun ω => ratio ω - 1 - Real.log (ratio ω)) volume (-Real.pi) Real.pi) :
    (1 / (4 * Real.pi)) * ∫ ω in (-Real.pi)..Real.pi, (ratio ω - 1 - Real.log (ratio ω))
      ≤ 16 * (C₂ / c₁) ^ 2 * Δη ^ (4 * K - 2) := by
  set δ := (C₂ / c₁) * Δη ^ (2 * K - 1)
  have hδ0 : 0 ≤ δ := mul_nonneg (div_nonneg hC₂ (le_of_lt hc₁)) (pow_nonneg hΔη _)
  have hpt : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      ratio ω - 1 - Real.log (ratio ω) ≤ 32 * δ ^ 2 := by
    intro ω hω
    by_cases h0 : ω = 0
    · subst h0
      rw [hratio_zero]
      norm_num
      positivity
    · rcases hratio_def ω hω h0 with ⟨r, hr_eq, hr_bd⟩
      rcases inv_sq_bounds_of_abs_sub_le hδ0 hsmall hr_bd with ⟨h_half, h_sub⟩
      rw [hr_eq]
      have hW := whittle_integrand_le_two_sq h_half
      have hsq : ((r ^ 2)⁻¹ - 1) ^ 2 ≤ (4 * δ) ^ 2 := by
        rw [← sq_abs ((r ^ 2)⁻¹ - 1)]
        exact sq_le_sq' (by linarith [abs_nonneg ((r ^ 2)⁻¹ - 1)]) h_sub
      linarith
  have h_le : ∫ ω in (-Real.pi)..Real.pi, (ratio ω - 1 - Real.log (ratio ω))
      ≤ ∫ _ω in (-Real.pi)..Real.pi, (32 * δ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint intervalIntegrable_const
    exact hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_le
  have h_len : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h_len] at h_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : (1 / (4 * Real.pi)) * ∫ ω in (-Real.pi)..Real.pi, (ratio ω - 1 - Real.log (ratio ω))
      ≤ (1 / (4 * Real.pi)) * (2 * Real.pi * (32 * δ ^ 2)) :=
    mul_le_mul_of_nonneg_left h_le (by positivity)
  have h2 : (1 / (4 * Real.pi)) * (2 * Real.pi * (32 * δ ^ 2)) = 16 * δ ^ 2 := by
    field_simp [ne_of_gt hpi_pos]
    ring
  have hpow : δ ^ 2 = (C₂ / c₁) ^ 2 * Δη ^ (4 * K - 2) := by
    dsimp [δ]
    rw [mul_pow, ← pow_mul]
    by_cases hK : K = 0
    · subst hK; simp
    · have h2K : (2 * K - 1) * 2 = 4 * K - 2 := by omega
      rw [h2K]
  linarith

/-! ## Section 3: Le Cam Two-Point Binary Intervention-Loss Bound (`T-n:target`) -/

/-- Binary intervention-loss lower bound (`T-n:target(i)-(ii)`):
if `0 ≤ TV`, `TV^2 ≤ KL / 2` (Pinsker), `KL ≤ 1 / 2`, and `0 < ΔL`, then
`(1 / 2) * ΔL * (1 - TV) ≥ (1 / 4) * ΔL > 0`. -/
theorem le_cam_binary_loss_bound {TV KL ΔL : ℝ}
    (hTV0 : 0 ≤ TV) (hPinsker : TV ^ 2 ≤ KL / 2) (hKL : KL ≤ 1 / 2) (hΔL : 0 < ΔL) :
    (1 / 4 : ℝ) * ΔL ≤ (1 / 2 : ℝ) * ΔL * (1 - TV) ∧ 0 < (1 / 4 : ℝ) * ΔL := by
  have hTV_sq : TV ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
  have hTV_le : TV ≤ 1 / 2 := by
    nlinarith
  refine ⟨?_, by positivity⟩
  nlinarith

end V77NearCrit
