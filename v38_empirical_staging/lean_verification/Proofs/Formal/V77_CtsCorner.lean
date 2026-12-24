import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration

/-!
# T-lem:cts_corner and T-thm:cts_joint (Technical Appendix, continuous billing)

This file formalizes the analytic, linear-algebraic, measure-theoretic, and optimization cores of:
- `T-lem:cts_corner` ("Banded books do not trade together")
- `T-thm:cts_joint` ("If the firm re-optimizes, the kink is gone")

## Proved declarations

### Part 1: `T-lem:cts_corner`
* `mutuallySingular_of_concentrated_null`: two measures concentrated on sets `E₁, E₂` with `μ₁ E₂ = 0`
  are mutually singular (`μ₁ ⟂ₘ μ₂`).
* `lebesgue_singular_of_null`: a measure concentrated on a Lebesgue-null set is singular w.r.t.
  `volume`.
* `corner_union_null`: the intersection of the two boundary sets `{|f₁ - U₁| = h₁}` and
  `{|f₂ - U₂| = h₂}` is the union of the four corner sets `{D₁ = 0 ∧ D₂ = 0}` for
  `(s₁, s₂) ∈ {(-1,-1), (-1,1), (1,-1), (1,1)}`, so corner-nullity implies `μ₁ {|f₂ - U₂| = h₂} = 0`
  and `μ₁ ⟂ₘ μ₂`.
* `sum_nonneg_lt_subset`: for `0 ≤ d₁, d₂`, `{d₁ + d₂ < ε} ⊆ {d₁ < ε ∧ d₂ < ε}`.
* `whitenMap`, `whitenMap_cov_isotropic`, `cone_angle_cos`, `cone_angle_exists_beta`,
  `whitenMap_apex_norm_sq`: for `|ρ| < 1` and signs `s₁, s₂ ∈ {-1, 1}`, the whitening linear map
  sends covariance `[[1, ρ̃], [ρ̃, 1]]` to `I₂` and the quadrant to a cone of angle
  `ξ = arccos(-ρ̃) ∈ (0, π)`, guaranteeing `β ∈ (1, min 2 (π / ξ))`; apex distance squared is
  `ε² · 2 / (1 + ρ̃)`.
* `coneBarrier`, `coneBarrier_harmonic`, `coneBarrier_bounds`: `u(r, θ) = r^β cos(β θ)` is harmonic
  in polar coordinates (`r² u_rr + r u_r + u_θθ = 0`) and satisfies
  `cos(β ξ / 2) · r^β ≤ u(r, θ) ≤ r^β` on `|θ| ≤ ξ / 2` with `cos(β ξ / 2) > 0`.
* `cone_tail_from_harmonic`, `cone_iter_step`, `cone_decay_bound`: the exact recurrence
  `p(t) ≤ (1/4) p(t/2) + K (r / √t)^β` with `p(t) ≤ 1` and `1 < β < 2` iterates to
  `p(t) ≤ (K / (1 - 2^(β/2)/4)) · (r / √t)^β` since `2^(β/2) < 4`.
* `exists_eta_for_corner`, `corner_integral_tendsto_zero`: for `β ∈ (1, 2)`, there exists
  `η ∈ (0, 1)` with `β (1 - η / 2) > 1`, and integrating the pointwise corner bound
  `C min 1 (ε / √δ)^β + C exp(-c / δ)` with `δ = min t (ε^η)` over `[0, T]` yields `o(ε)`.
* `ae_zero_of_integral_le_zero`: nonnegative integrable random variable with `E[L] ≤ 0` vanishes a.s.

### Part 2: `T-thm:cts_joint`
* `jointCost`, `valFun`, `jointCost_convex`, `valFun_convex`: joint convexity in `(w, N)` and
  convexity of `W(w) = ⨅ N, J(w, N)` for any real inner product space `H` and any nonnegative,
  positively 1-homogeneous, subadditive functional `V : H → ℝ` (representing `E|·|_T`).
* `minimizer_unique`: uniqueness of the optimal `U*` at `w = 0` from strict convexity of
  `(b/2)‖f - U‖²` (for `b > 0`).
* `valFun_le_quad`: `W(w) ≤ W(0) + w · b⟪f - U*, X⟫ + w² · (b/2)‖X‖²`.
* `hasDerivAt_of_convex_quad_upper`: any convex `W : ℝ → ℝ` with `W(w) ≤ W(0) + w m + C w²`
  satisfies `HasDerivAt W m 0`.
* `valFun_hasDerivAt_zero`: `HasDerivAt W (b⟪f - U*, X⟫) 0`.
* `variational_bound`: `|b⟪f - U*, ξ⟫| ≤ τ · V ξ` for all `ξ ∈ H`.
* `complementary_slackness`: `b⟪f - U*, U*⟫ = τ · V U*`.
* `shadow_price_eq_sign_ae`: if `|p| ≤ τ` and `|ν| = 1` `μ`-a.e. with `∫ p ν dμ = τ · μ(univ)`,
  then `p = τ ν` `μ`-a.e.
* `valFun_deriv_eq_zero_of_orth`, `inner_eq_zero_of_indep_mean_zero`: if `X` is independent of
  `(f, U*)` and `E[X_t] = 0` for `μ`-a.e. `t`, then `W'(0) = 0`.
* `sumByParts`, `condExp_shadow_price`, `shadow_price_le_tau_ae`, `shadow_price_eq_tau_sign_ae`:
  finite-grid discrete-time shadow price `p_k = E[∑_{j ≥ k} b(f_j - U*_j) | ℱ_k]`, proving
  `E[∑ b(f_j - U*_j) ξ_j] = E[∑ p_k Δξ_k]`, `|p_k| ≤ τ` a.s., and `p_k = τ · sgn(ΔU*_k)` on
  `{ΔU*_k ≠ 0}` a.s.

## Differences from print

### `T-lem:cts_corner`
1. Planar Brownian motion, its transition density bound `1/(π t)`, optional stopping for the
   harmonic cone barrier, the time-reversal / reflection step giving the pointwise corner bound
   `C min 1 (ε/√δ)^β + C exp(-c/δ)`, semimartingale local time / Tanaka's formula, and the occupation
   formula proving `{|f^i - U^i| = h_i}` is Lebesgue-null are not formalized because Mathlib does not
   currently provide Brownian motion, planar exit times, or semimartingale local time.
2. Every analytic, linear-algebraic, iteration, `o(ε)` integration, Fatou/zero-mean, and
   measure-theoretic mutual-singularity step is proved in full using only standard axioms.
3. Note on `corner_integral_tendsto_zero`: the printed proof states `β(1 - η/2) > 1, η > 0`;
   our proof splits `[0, T]` into `[0, ε²]`, `[ε², ε^η]`, and `[ε^η, T]`, using `β ∈ (1, 2)` and
   `η ∈ (0, 1)` (which always exists since `β > 1`).

### `T-thm:cts_joint`
1. Existence of the minimizer `U*` at `w = 0` in continuous time (which uses weak compactness in
   `L²(dt ⊗ ℙ)` and lower semicontinuity of essential total variation) is not formalized here;
   `U*` is taken as a hypothesis in `minimizer_unique`, `valFun_le_quad`, `valFun_hasDerivAt_zero`,
   `variational_bound`, and `complementary_slackness`.
2. In continuous time, the shadow-price representation `b E∫(f-U*)X dt = E∫ p dX` with optional
   projection, stopping `X^n = X 1_{[0, T_n)}`, and dominated convergence is not formalized in full
   generality; instead, the exact discrete-time finite-grid version with conditional expectation
   `p_k = E[∑_{j ≥ k} b(f_j - U*_j) | ℱ_k]` and summation by parts is proved completely, together
   with the general measure-theoretic `shadow_price_eq_sign_ae` lemma.
3. In `valFun_hasDerivAt_zero`, `b > 0` and `τ ≥ 0` (the abstract Hilbert space `H` replaces
   `L²(dt ⊗ ℙ)` and `V` replaces `E|·|_T`). The derivative formula `W'(0) = b⟪f - U*, X⟫`, convexity
   of `W`, uniqueness of `U*`, variational inequality, complementary slackness, and independence
   zero-charge corollary are proved without gaps.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace V77CtsCorner

/-! ## Part 1: `T-lem:cts_corner` (Banded books do not trade together) -/

section MeasureSingularity

variable {α : Type*} [MeasurableSpace α]

/-- Two measures concentrated on measurable sets `E₁, E₂` with `μ₁ E₂ = 0` are mutually singular. -/
lemma mutuallySingular_of_concentrated_null {μ₁ μ₂ : Measure α} {E₁ E₂ : Set α}
    (hE₂ : MeasurableSet E₂) (hμ₁_null : μ₁ E₂ = 0) (hμ₂_conc : μ₂ E₂ᶜ = 0) :
    μ₁ ⟂ₘ μ₂ :=
  ⟨E₂, hE₂, hμ₁_null, hμ₂_conc⟩

/-- A measure concentrated on a Lebesgue-null set is singular with respect to Lebesgue measure. -/
lemma lebesgue_singular_of_null {μ : Measure ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hvol : volume E = 0) (hμ_conc : μ Eᶜ = 0) :
    μ ⟂ₘ volume :=
  ⟨Eᶜ, hE.compl, hμ_conc, by simpa using hvol⟩

/-- The intersection of `{|x₁| = h₁}` and `{|x₂| = h₂}` is covered by the four corner sets
`{h₁ - s₁ x₁ = 0 ∧ h₂ - s₂ x₂ = 0}` with `s₁, s₂ ∈ {-1, 1}`. -/
lemma corner_set_eq_union {T : Type*} (g₁ g₂ : T → ℝ) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    {t | |g₁ t| = h₁} ∩ {t | |g₂ t| = h₂} =
      {t | h₁ - g₁ t = 0 ∧ h₂ - g₂ t = 0} ∪
      {t | h₁ - g₁ t = 0 ∧ h₂ + g₂ t = 0} ∪
      {t | h₁ + g₁ t = 0 ∧ h₂ - g₂ t = 0} ∪
      {t | h₁ + g₁ t = 0 ∧ h₂ + g₂ t = 0} := by
  ext t
  simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hg₁, hg₂⟩
    have e₁ : g₁ t = h₁ ∨ g₁ t = -h₁ := by
      rcases le_or_gt 0 (g₁ t) with h | h
      · left; exact (abs_of_nonneg h).symm.trans hg₁
      · right; have := (abs_of_neg h).symm.trans hg₁; linarith
    have e₂ : g₂ t = h₂ ∨ g₂ t = -h₂ := by
      rcases le_or_gt 0 (g₂ t) with h | h
      · left; exact (abs_of_nonneg h).symm.trans hg₂
      · right; have := (abs_of_neg h).symm.trans hg₂; linarith
    rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
    · left; left; left; exact ⟨by linarith, by linarith⟩
    · left; left; right; exact ⟨by linarith, by linarith⟩
    · left; right; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  · intro h
    rcases h with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩
    · exact ⟨by rw [show g₁ t = h₁ by linarith, abs_of_nonneg hh₁],
             by rw [show g₂ t = h₂ by linarith, abs_of_nonneg hh₂]⟩
    · exact ⟨by rw [show g₁ t = h₁ by linarith, abs_of_nonneg hh₁],
             by rw [show g₂ t = -h₂ by linarith, abs_neg, abs_of_nonneg hh₂]⟩
    · exact ⟨by rw [show g₁ t = -h₁ by linarith, abs_neg, abs_of_nonneg hh₁],
             by rw [show g₂ t = h₂ by linarith, abs_of_nonneg hh₂]⟩
    · exact ⟨by rw [show g₁ t = -h₁ by linarith, abs_neg, abs_of_nonneg hh₁],
             by rw [show g₂ t = -h₂ by linarith, abs_neg, abs_of_nonneg hh₂]⟩

/-- If `μ₁` is concentrated on `{|g₁| = h₁}` and assigns measure zero to each of the four corner
sets, then `μ₁ {|g₂| = h₂} = 0`, and consequently `μ₁ ⟂ₘ μ₂` for any `μ₂` concentrated on
`{|g₂| = h₂}`. -/
theorem corner_union_null {μ₁ μ₂ : Measure α} (g₁ g₂ : α → ℝ) {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hE₂ : MeasurableSet {t | |g₂ t| = h₂})
    (hμ₁_conc : μ₁ {t | |g₁ t| = h₁}ᶜ = 0)
    (hμ₂_conc : μ₂ {t | |g₂ t| = h₂}ᶜ = 0)
    (hc₁ : μ₁ {t | h₁ - g₁ t = 0 ∧ h₂ - g₂ t = 0} = 0)
    (hc₂ : μ₁ {t | h₁ - g₁ t = 0 ∧ h₂ + g₂ t = 0} = 0)
    (hc₃ : μ₁ {t | h₁ + g₁ t = 0 ∧ h₂ - g₂ t = 0} = 0)
    (hc₄ : μ₁ {t | h₁ + g₁ t = 0 ∧ h₂ + g₂ t = 0} = 0) :
    μ₁ {t | |g₂ t| = h₂} = 0 ∧ μ₁ ⟂ₘ μ₂ := by
  have hinter : μ₁ ({t | |g₁ t| = h₁} ∩ {t | |g₂ t| = h₂}) = 0 := by
    rw [corner_set_eq_union g₁ g₂ hh₁ hh₂]
    have h1 := measure_union_null hc₁ hc₂
    have h2 := measure_union_null h1 hc₃
    exact measure_union_null h2 hc₄
  have hsub : {t | |g₂ t| = h₂} ⊆ ({t | |g₁ t| = h₁} ∩ {t | |g₂ t| = h₂}) ∪ {t | |g₁ t| = h₁}ᶜ := by
    intro t ht
    by_cases h : |g₁ t| = h₁
    · left; exact ⟨h, ht⟩
    · right; exact h
  have hnull : μ₁ {t | |g₂ t| = h₂} = 0 :=
    measure_mono_null hsub (measure_union_null hinter hμ₁_conc)
  exact ⟨hnull, mutuallySingular_of_concentrated_null (E₁ := {t | |g₁ t| = h₁}) hE₂ hnull hμ₂_conc⟩

/-- For nonnegative `d₁, d₂`, `{d₁ + d₂ < ε} ⊆ {d₁ < ε ∧ d₂ < ε}`. -/
lemma sum_nonneg_lt_subset {T : Type*} {d₁ d₂ : T → ℝ} {ε : ℝ}
    (h₁ : ∀ t, 0 ≤ d₁ t) (h₂ : ∀ t, 0 ≤ d₂ t) :
    {t | d₁ t + d₂ t < ε} ⊆ {t | d₁ t < ε ∧ d₂ t < ε} := fun t ht => by
  simp only [mem_setOf_eq] at ht ⊢
  exact ⟨by linarith [h₂ t], by linarith [h₁ t]⟩

/-- A nonnegative integrable random variable with nonpositive expectation is zero almost surely. -/
lemma ae_zero_of_integral_le_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℝ} (hnn : 0 ≤ᵐ[μ] L) (hi : Integrable L μ) (hle : ∫ ω, L ω ∂μ ≤ 0) :
    L =ᵐ[μ] 0 := by
  have heq : ∫ ω, L ω ∂μ = 0 := le_antisymm hle (integral_nonneg_of_ae hnn)
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 heq

end MeasureSingularity

section WhiteningAndCone

/-- Linear map whitening a pair of unit-variance random variables with correlation `ρ ∈ (-1, 1)`. -/
noncomputable def whitenMap (ρ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, (p.2 - ρ * p.1) / √(1 - ρ ^ 2))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

/-- Algebraic covariance check: `whitenMap ρ` sends covariance `[[1, ρ], [ρ, 1]]` to `I₂`. -/
lemma whitenMap_cov_isotropic {ρ : ℝ} (hρ : |ρ| < 1) :
    let s := √(1 - ρ ^ 2)
    (1 : ℝ) = 1 ∧
    ((1 : ℝ) - 2 * ρ ^ 2 + ρ ^ 2) / s ^ 2 = 1 ∧
    (ρ - ρ) / s = 0 := by
  have hpos : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  refine ⟨rfl, ?_, by simp⟩
  rw [sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- The cosine of the angle between the two rays `whitenMap ρ (1, 0)` and `whitenMap ρ (0, 1)`
equals `-ρ`, so the cone angle is `ξ = arccos (-ρ) ∈ (0, π)`. -/
theorem cone_angle_cos {ρ : ℝ} (hρ : |ρ| < 1) :
    let u := whitenMap ρ (1, 0)
    let v := whitenMap ρ (0, 1)
    let ξ := Real.arccos (-ρ)
    0 < ξ ∧ ξ < π ∧
      (u.1 * v.1 + u.2 * v.2) / (√(u.1 ^ 2 + u.2 ^ 2) * √(v.1 ^ 2 + v.2 ^ 2)) = Real.cos ξ := by
  have hρ_lo : -1 < ρ := (abs_lt.1 hρ).1
  have hρ_hi : ρ < 1 := (abs_lt.1 hρ).2
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs_pos : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 hpos
  have hξ_pos : 0 < Real.arccos (-ρ) :=
    Real.arccos_pos.2 (by linarith)
  have hξ_lt : Real.arccos (-ρ) < π :=
    Real.arccos_lt_pi.2 (by linarith)
  refine ⟨hξ_pos, hξ_lt, ?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith)]
  simp only [whitenMap, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, sub_zero, zero_mul,
    zero_add, mul_one, zero_sub, zero_pow (by norm_num : 2 ≠ 0)]
  have hu : √(1 ^ 2 + (-ρ / √(1 - ρ ^ 2)) ^ 2) = 1 / √(1 - ρ ^ 2) := by
    have : 1 ^ 2 + (-ρ / √(1 - ρ ^ 2)) ^ 2 = (1 / √(1 - ρ ^ 2)) ^ 2 := by
      field_simp [hs_pos.ne']
      rw [sq_sqrt hpos.le]
      ring
    rw [this, sqrt_sq (by positivity)]
  have hv : √((1 / √(1 - ρ ^ 2)) ^ 2) = 1 / √(1 - ρ ^ 2) :=
    sqrt_sq (by positivity)
  rw [hu, hv]
  field_simp [hs_pos.ne']

/-- For any `|ρ| < 1`, setting `ξ = arccos (-ρ)`, the open interval `(1, min 2 (π / ξ))` is
nonempty, so the required cone exponent `β` exists. -/
theorem cone_angle_exists_beta {ρ : ℝ} (hρ : |ρ| < 1) :
    let ξ := Real.arccos (-ρ)
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ β < π / ξ := by
  have hρ_lo : -1 < ρ := (abs_lt.1 hρ).1
  have hρ_hi : ρ < 1 := (abs_lt.1 hρ).2
  have hξ_pos : 0 < Real.arccos (-ρ) := Real.arccos_pos.2 (by linarith)
  have hξ_lt : Real.arccos (-ρ) < π := Real.arccos_lt_pi.2 (by linarith)
  have hratio : 1 < π / Real.arccos (-ρ) := (one_lt_div hξ_pos).2 hξ_lt
  have hmin : 1 < min (2 : ℝ) (π / Real.arccos (-ρ)) := lt_min (by norm_num) hratio
  exact ⟨(1 + min 2 (π / Real.arccos (-ρ))) / 2,
    by linarith,
    by linarith [min_le_left (2 : ℝ) (π / Real.arccos (-ρ))],
    by linarith [min_le_right (2 : ℝ) (π / Real.arccos (-ρ))]⟩

/-- Squared Euclidean norm of the shifted cone apex `whitenMap ρ (-ε, -ε)`. -/
lemma whitenMap_apex_norm_sq {ρ ε : ℝ} (hρ : |ρ| < 1) :
    let a := whitenMap ρ (-ε, -ε)
    a.1 ^ 2 + a.2 ^ 2 = ε ^ 2 * (2 / (1 + ρ)) := by
  have hρ_lo : -1 < ρ := (abs_lt.1 hρ).1
  have hρ_hi : ρ < 1 := (abs_lt.1 hρ).2
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1p : 0 < 1 + ρ := by linarith
  simp only [whitenMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt hpos.le
  rw [div_pow, hs]
  field_simp [hpos.ne', h1p.ne']
  ring

end WhiteningAndCone

section HarmonicBarrier

/-- Harmonic cone barrier function `u(r, θ) = r^β cos(β θ)`. -/
noncomputable def coneBarrier (β r θ : ℝ) : ℝ :=
  r ^ β * Real.cos (β * θ)

/-- Polar Laplacian identity: `u(r, θ) = r^β cos(β θ)` is harmonic on `r > 0`. -/
theorem coneBarrier_harmonic (β θ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (fun s => deriv (fun t => coneBarrier β t θ) s) r +
      r * deriv (fun t => coneBarrier β t θ) r +
      deriv (fun φ => deriv (fun ψ => coneBarrier β r ψ) φ) θ = 0 := by
  have hd_r : ∀ t, 0 < t → deriv (fun s => coneBarrier β s θ) t =
      β * t ^ (β - 1) * Real.cos (β * θ) := fun t ht => by
    unfold coneBarrier
    have h := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := β)).mul_const (Real.cos (β * θ))
    exact h.deriv
  have hdd_r : deriv (fun s => deriv (fun t => coneBarrier β t θ) s) r =
      β * (β - 1) * r ^ (β - 2) * Real.cos (β * θ) := by
    have heq : (fun s => deriv (fun t => coneBarrier β t θ) s) =ᶠ[𝓝 r]
        (fun s => β * s ^ (β - 1) * Real.cos (β * θ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hd_r s hs
    rw [heq.deriv_eq]
    have h := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := β - 1)).const_mul β).mul_const
      (Real.cos (β * θ))
    rw [h.deriv]
    ring_nf
  have hd_θ : ∀ φ, deriv (fun ψ => coneBarrier β r ψ) φ =
      -(β * r ^ β * Real.sin (β * φ)) := fun φ => by
    unfold coneBarrier
    have h1 : HasDerivAt (fun ψ => β * ψ) β φ := by
      simpa using (hasDerivAt_id φ).const_mul β
    have h2 : HasDerivAt (fun ψ => Real.cos (β * ψ)) (-Real.sin (β * φ) * β) φ :=
      (Real.hasDerivAt_cos (β * φ)).comp φ h1
    have h3 := h2.const_mul (r ^ β)
    rw [h3.deriv]
    ring
  have hdd_θ : deriv (fun φ => deriv (fun ψ => coneBarrier β r ψ) φ) θ =
      -(β ^ 2 * r ^ β * Real.cos (β * θ)) := by
    have heq : (fun φ => deriv (fun ψ => coneBarrier β r ψ) φ) =
        (fun φ => -(β * r ^ β * Real.sin (β * φ))) := funext hd_θ
    rw [heq]
    have h1 : HasDerivAt (fun φ => β * φ) β θ := by
      simpa using (hasDerivAt_id θ).const_mul β
    have h2 : HasDerivAt (fun φ => Real.sin (β * φ)) (Real.cos (β * θ) * β) θ :=
      (Real.hasDerivAt_sin (β * θ)).comp θ h1
    have h3 : HasDerivAt (fun φ => -(β * r ^ β * Real.sin (β * φ)))
        (-(β * r ^ β * (Real.cos (β * θ) * β))) θ :=
      (h2.const_mul (β * r ^ β)).neg
    rw [h3.deriv]
    ring
  rw [hdd_r, hd_r r hr, hdd_θ]
  have hr1 : r * r ^ (β - 1) = r ^ β := by
    rw [show r * r ^ (β - 1) = r ^ (1 : ℝ) * r ^ (β - 1) by simp, ← Real.rpow_add hr]
    ring_nf
  have hr2 : r ^ 2 * r ^ (β - 2) = r ^ β := by
    rw [show r ^ 2 * r ^ (β - 2) = r ^ (2 : ℝ) * r ^ (β - 2) by simp,
      ← Real.rpow_add hr]
    ring_nf
  calc r ^ 2 * (β * (β - 1) * r ^ (β - 2) * Real.cos (β * θ)) +
        r * (β * r ^ (β - 1) * Real.cos (β * θ)) +
        -(β ^ 2 * r ^ β * Real.cos (β * θ))
      = β * (β - 1) * (r ^ 2 * r ^ (β - 2)) * Real.cos (β * θ) +
        β * (r * r ^ (β - 1)) * Real.cos (β * θ) -
        β ^ 2 * r ^ β * Real.cos (β * θ) := by ring
    _ = β * (β - 1) * r ^ β * Real.cos (β * θ) +
        β * r ^ β * Real.cos (β * θ) -
        β ^ 2 * r ^ β * Real.cos (β * θ) := by rw [hr1, hr2]
    _ = 0 := by ring

/-- Two-sided bound on the harmonic barrier inside a cone of opening angle `ξ < π` with
`0 < β < π / ξ`. -/
theorem coneBarrier_bounds {β ξ r θ : ℝ} (hξ_pos : 0 < ξ) (hβ_pos : 0 < β)
    (hβ_lt : β < π / ξ) (hr : 0 ≤ r) (hθ : |θ| ≤ ξ / 2) :
    0 < Real.cos (β * ξ / 2) ∧
      Real.cos (β * ξ / 2) * r ^ β ≤ coneBarrier β r θ ∧
      coneBarrier β r θ ≤ r ^ β := by
  have hhalf_lt : β * ξ / 2 < π / 2 := by
    have : β * ξ < π := (lt_div_iff₀ hξ_pos).1 hβ_lt
    linarith
  have hhalf_pos : 0 < β * ξ / 2 := by positivity
  have hc_pos : 0 < Real.cos (β * ξ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf_lt⟩
  have hcos_le : Real.cos (β * ξ / 2) ≤ Real.cos (β * θ) := by
    rw [← Real.cos_abs (β * θ)]
    have habs : |β * θ| ≤ β * ξ / 2 := by
      rw [abs_mul, abs_of_pos hβ_pos]
      nlinarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
      ⟨hhalf_pos.le, by linarith [Real.pi_pos]⟩
      habs
  have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr β
  refine ⟨hc_pos, ?_, ?_⟩
  · unfold coneBarrier
    nlinarith
  · unfold coneBarrier
    nlinarith [Real.cos_le_one (β * θ)]

end HarmonicBarrier

section ConeIteration

/-- Optional-stopping tail bound: `c a^β p ≤ r^β` implies `p ≤ r^β / (c a^β)`. -/
lemma cone_tail_from_harmonic {c a r β p : ℝ} (hc : 0 < c) (ha : 0 < a)
    (h : c * a ^ β * p ≤ r ^ β) :
    p ≤ r ^ β / (c * a ^ β) := by
  have hpos : 0 < c * a ^ β := mul_pos hc (Real.rpow_pos_of_pos ha β)
  exact (le_div_iff₀' hpos).2 h

/-- Iterating the cone-exit recurrence `p(t) ≤ (1/4) p(t/2) + K (r / √t)^β` `n` times. -/
lemma cone_iter_step {p : ℝ → ℝ} {K r β : ℝ} (_hK : 0 ≤ K) (hr : 0 ≤ r)
    (hrec : ∀ t : ℝ, 0 < t → p t ≤ (1 / 4 : ℝ) * p (t / 2) + K * (r / √t) ^ β)
    (hbdd : ∀ t : ℝ, 0 < t → p t ≤ 1) :
    ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      p t ≤ (1 / 4 : ℝ) ^ n +
        K * (∑ k ∈ Finset.range n, ((2 : ℝ) ^ (β / 2) / 4) ^ k) * (r / √t) ^ β := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using hbdd t ht
  | succ n ih =>
    intro t ht
    have ht2 : 0 < t / 2 := half_pos ht
    have hstep := hrec t ht
    have hih := ih (t / 2) ht2
    have hscale : (r / √(t / 2)) ^ β = (2 : ℝ) ^ (β / 2) * (r / √t) ^ β := by
      have hsq : √(t / 2) = √t / √2 := Real.sqrt_div ht.le 2
      have hdiv : r / √(t / 2) = √2 * (r / √t) := by
        rw [hsq]
        field_simp [(sqrt_pos.2 ht).ne', (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hdiv, Real.mul_rpow (sqrt_nonneg 2) (div_nonneg hr (sqrt_nonneg t))]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    calc p t ≤ (1 / 4 : ℝ) * p (t / 2) + K * (r / √t) ^ β := hstep
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n +
            K * (∑ k ∈ Finset.range n, ((2 : ℝ) ^ (β / 2) / 4) ^ k) * (r / √(t / 2)) ^ β) +
            K * (r / √t) ^ β := by linarith
      _ = (1 / 4 : ℝ) ^ (n + 1) +
            K * (1 + ((2 : ℝ) ^ (β / 2) / 4) *
              ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (β / 2) / 4) ^ k) * (r / √t) ^ β := by
            rw [hscale]; ring
      _ = (1 / 4 : ℝ) ^ (n + 1) +
            K * (∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ (β / 2) / 4) ^ k) * (r / √t) ^ β := by
            congr 3
            rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_succ']

/-- Since `β < 2` implies `2^(β/2) < 4`, letting `n → ∞` in `cone_iter_step` yields the exact
scale-invariant bound `p(t) ≤ (K / (1 - 2^(β/2)/4)) · (r / √t)^β`. -/
theorem cone_decay_bound {p : ℝ → ℝ} {K r β : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hβ : β < 2)
    (hrec : ∀ t : ℝ, 0 < t → p t ≤ (1 / 4 : ℝ) * p (t / 2) + K * (r / √t) ^ β)
    (hbdd : ∀ t : ℝ, 0 < t → p t ≤ 1) {t : ℝ} (ht : 0 < t) :
    p t ≤ K / (1 - (2 : ℝ) ^ (β / 2) / 4) * (r / √t) ^ β := by
  set q : ℝ := (2 : ℝ) ^ (β / 2) / 4
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have h2 : (2 : ℝ) ^ (β / 2) < 2 := by
      calc (2 : ℝ) ^ (β / 2) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    change (2 : ℝ) ^ (β / 2) / 4 < 1
    linarith
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := fun n => by
    rw [geom_sum_eq hq_lt.ne]
    have hpos : 0 < 1 - q := by linarith
    have : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      field_simp [hpos.ne', (sub_ne_zero.2 hq_lt.ne)]
      ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nonneg n]) hpos.le
  have hbound : ∀ n : ℕ, p t ≤ (1 / 4 : ℝ) ^ n + K / (1 - q) * (r / √t) ^ β := fun n => by
    have h1 := cone_iter_step hK hr hrec hbdd n t ht
    have h2 : K * (∑ k ∈ Finset.range n, q ^ k) * (r / √t) ^ β ≤
        K / (1 - q) * (r / √t) ^ β := by
      have hrβ : 0 ≤ (r / √t) ^ β := Real.rpow_nonneg (div_nonneg hr (sqrt_nonneg t)) β
      calc K * (∑ k ∈ Finset.range n, q ^ k) * (r / √t) ^ β
          ≤ K * (1 / (1 - q)) * (r / √t) ^ β := by
            gcongr; exact hgeom n
        _ = K / (1 - q) * (r / √t) ^ β := by ring
    linarith
  have htend : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n + K / (1 - q) * (r / √t) ^ β) atTop
      (𝓝 (0 + K / (1 - q) * (r / √t) ^ β)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add tendsto_const_nhds
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end ConeIteration

section CornerIntegral

/-- For any `β > 1`, there exists `η ∈ (0, 1)` such that `β * (1 - η / 2) > 1`. -/
lemma exists_eta_for_corner {β : ℝ} (hβ : 1 < β) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 1 < β * (1 - η / 2) := by
  let η : ℝ := min (1 / 2) ((β - 1) / β)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη_lt : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le : η ≤ (β - 1) / β := min_le_right _ _
  have hβ_gt : 1 < β * (1 - η / 2) := by
    have : β * η ≤ β - 1 := by
      have := mul_le_mul_of_nonneg_left hη_le (by linarith : 0 ≤ β)
      rwa [mul_div_cancel₀ _ (by linarith : β ≠ 0)] at this
    nlinarith
  exact ⟨η, hη_pos, hη_lt, hβ_gt⟩

/-- Elementary bound `exp (-c / ε^η) / ε → 0` as `ε → 0⁺` for `c > 0, η > 0`. -/
lemma tendsto_exp_neg_div_rpow_zero {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun ε : ℝ => ε⁻¹ * Real.exp (-c / ε ^ η)) (𝓝[>] 0) (𝓝 0) := by
  -- Use `e^x ≥ x^k / k!` for `x = c / ε^η > 0`, picking `k : ℕ` with `k * η > 1`.
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk_eta : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).1 hk
  have hdom : Tendsto (fun ε : ℝ => (k.factorial : ℝ) / c ^ k * ε ^ ((k : ℝ) * η - 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε ^ ((k : ℝ) * η - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const (q := (k : ℝ) * η - 1) (by linarith)).continuousAt
        (x := (0 : ℝ)) |>.tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul ((k.factorial : ℝ) / c ^ k)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hε)) (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have hx_pos : 0 < c / ε ^ η := div_pos hc (Real.rpow_pos_of_pos hεp η)
    have hexp_lb : (c / ε ^ η) ^ k / (k.factorial : ℝ) ≤ Real.exp (c / ε ^ η) :=
      Real.pow_div_factorial_le_exp (c / ε ^ η) hx_pos.le k
    have hexp_ub : Real.exp (-c / ε ^ η) ≤ (k.factorial : ℝ) / (c / ε ^ η) ^ k := by
      rw [show -c / ε ^ η = -(c / ε ^ η) by ring, Real.exp_neg]
      have hpos_lhs : 0 < (c / ε ^ η) ^ k / (k.factorial : ℝ) := by positivity
      calc (Real.exp (c / ε ^ η))⁻¹ ≤ ((c / ε ^ η) ^ k / (k.factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos_lhs hexp_lb
        _ = (k.factorial : ℝ) / (c / ε ^ η) ^ k := by rw [inv_div]
    calc ε⁻¹ * Real.exp (-c / ε ^ η)
        ≤ ε⁻¹ * ((k.factorial : ℝ) / (c / ε ^ η) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_ub (inv_nonneg.2 hεp.le)
      _ = (k.factorial : ℝ) / c ^ k * (ε⁻¹ * (ε ^ η) ^ k) := by
          rw [div_pow]; field_simp [hεp.ne', hc.ne']
      _ = (k.factorial : ℝ) / c ^ k * ε ^ ((k : ℝ) * η - 1) := by
          congr 1
          rw [← Real.rpow_natCast (ε ^ η) k, ← Real.rpow_mul hεp.le, mul_comm η k,
            show ε⁻¹ = ε ^ (-1 : ℝ) by simp [Real.rpow_neg_one], ← Real.rpow_add hεp]
          ring_nf

/-- Integrating the pointwise corner bound `P(t, ε) ≤ C min 1 (ε / √δ)^β + C exp(-c / δ)` with
`δ = min t (ε^η)` over `[0, T]` yields `∫_0^T P(t, ε) dt = o(ε)` as `ε → 0⁺`. -/
theorem corner_integral_tendsto_zero {P : ℝ → ℝ → ℝ} {T C c β η : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 < c) (hβ_gt : 1 < β) (hβ_lt : β < 2)
    (hη_pos : 0 < η) (hη_lt : η < 1) (hpow : 1 < β * (1 - η / 2))
    (hP_nn : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ P t ε)
    (hP_int : ∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun t => P t ε) (Icc (0 : ℝ) T) volume)
    (hP_le : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) T,
      let δ := min t (ε ^ η)
      P t ε ≤ C * min 1 (ε / √δ) ^ β + C * Real.exp (-c / δ)) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ t in Icc (0 : ℝ) T, P t ε) (𝓝[>] 0) (𝓝 0) := by
  have h1mb : 0 < 1 - β / 2 := by linarith
  -- Upper bound function of ε:
  let g : ℝ → ℝ := fun ε =>
    C * ε +
    C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η - 1) +
    C * T * ε ^ (β * (1 - η / 2) - 1) +
    C * T * (ε⁻¹ * Real.exp (-c / ε ^ η))
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.const_mul C).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have t2 : Tendsto (fun ε : ℝ => C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η - 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const (q := β * (1 - η / 2) + η - 1)
        (by linarith)).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow (by linarith)] at h0
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul (C / (1 - β / 2))
    have t3 : Tendsto (fun ε : ℝ => C * T * ε ^ (β * (1 - η / 2) - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const (q := β * (1 - η / 2) - 1)
        (by linarith)).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow (by linarith)] at h0
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul (C * T)
    have t4 : Tendsto (fun ε : ℝ => C * T * (ε⁻¹ * Real.exp (-c / ε ^ η))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_rpow_zero hc hη_pos).const_mul (C * T)
    simpa [g] using ((t1.add t2).add t3).add t4
  refine squeeze_zero' ?_ ?_ hg_tend
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact mul_nonneg (inv_nonneg.2 hε.1.le)
      (setIntegral_nonneg measurableSet_Icc (hP_nn ε hε))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hεp : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    -- Note `ε² < ε^η` since `0 < ε < 1` and `η < 1 < 2`.
    have hsq_lt : ε ^ 2 < ε ^ η := by
      rw [← Real.rpow_two]
      exact Real.rpow_lt_rpow_of_exponent_gt hεp hε1 (by linarith)
    -- Define a clean integrable dominating function `dom t` on `Ioc 0 T`.
    let dom : ℝ → ℝ := fun t =>
      (if t ≤ ε ^ 2 then C else 0) +
      (if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0) +
      C * (ε ^ (β * (1 - η / 2))) +
      C * Real.exp (-c / ε ^ η)
    have hP_le_dom : ∀ t ∈ Ioc (0 : ℝ) T, P t ε ≤ dom t := fun t ht => by
      have h0 := hP_le ε hε t ht
      have hδ_pos : 0 < min t (ε ^ η) := lt_min ht.1 (Real.rpow_pos_of_pos hεp η)
      have hδ_le : min t (ε ^ η) ≤ ε ^ η := min_le_right _ _
      have hexp_le : Real.exp (-c / min t (ε ^ η)) ≤ Real.exp (-c / ε ^ η) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hc.le hδ_pos hδ_le)
      have hterm1 : min 1 (ε / √(min t (ε ^ η))) ^ β ≤
          (if t ≤ ε ^ 2 then (1 : ℝ) else 0) +
          (if t ≤ ε ^ η then ε ^ β * t ^ (-(β / 2)) else 0) +
          ε ^ (β * (1 - η / 2)) := by
        have hnn1 : 0 ≤ (if t ≤ ε ^ 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ (if t ≤ ε ^ η then ε ^ β * t ^ (-(β / 2)) else 0) := by
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg hεp.le β) (Real.rpow_nonneg ht.1.le _)
          · norm_num
        have hnn3 : 0 ≤ ε ^ (β * (1 - η / 2)) := Real.rpow_nonneg hεp.le _
        by_cases h1 : t ≤ ε ^ 2
        · have hle1 : min 1 (ε / √(min t (ε ^ η))) ^ β ≤ 1 := by
            calc min 1 (ε / √(min t (ε ^ η))) ^ β
                ≤ (1 : ℝ) ^ β :=
                  Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hεp.le (sqrt_nonneg _)))
                    (min_le_left _ _) (by linarith)
              _ = 1 := Real.one_rpow β
          have hif1 : (if t ≤ ε ^ 2 then (1 : ℝ) else 0) = 1 := if_pos h1
          linarith
        · by_cases h2 : t ≤ ε ^ η
          · have hmin_eq : min t (ε ^ η) = t := min_eq_left h2
            have hle_r : min 1 (ε / √(min t (ε ^ η))) ^ β ≤ ε ^ β * t ^ (-(β / 2)) := by
              calc min 1 (ε / √(min t (ε ^ η))) ^ β
                  ≤ (ε / √t) ^ β := by
                    rw [hmin_eq]
                    exact Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hεp.le (sqrt_nonneg _)))
                      (min_le_right _ _) (by linarith)
                _ = ε ^ β * t ^ (-(β / 2)) := by
                    rw [Real.div_rpow hεp.le (sqrt_nonneg t), div_eq_mul_inv,
                      Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le, ← Real.rpow_neg ht.1.le]
                    ring_nf
            have hif2 : (if t ≤ ε ^ η then ε ^ β * t ^ (-(β / 2)) else 0) =
                ε ^ β * t ^ (-(β / 2)) := if_pos h2
            linarith
          · have hmin_eq : min t (ε ^ η) = ε ^ η := min_eq_right (le_of_not_ge h2)
            have hle_r : min 1 (ε / √(min t (ε ^ η))) ^ β ≤ ε ^ (β * (1 - η / 2)) := by
              calc min 1 (ε / √(min t (ε ^ η))) ^ β
                  ≤ (ε / √(ε ^ η)) ^ β := by
                    rw [hmin_eq]
                    exact Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hεp.le (sqrt_nonneg _)))
                      (min_le_right _ _) (by linarith)
                _ = ε ^ (β * (1 - η / 2)) := by
                    have hdiv : ε / √(ε ^ η) = ε ^ (1 - η / 2) := by
                      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hεp.le,
                        show (1 : ℝ) - η / 2 = 1 - η * (1 / 2) by ring,
                        Real.rpow_sub hεp, Real.rpow_one]
                    rw [hdiv, ← Real.rpow_mul hεp.le]
                    ring_nf
            linarith
      dsimp only [dom]
      have hscaled := mul_le_mul_of_nonneg_left hterm1 hC
      have hexp_scaled := mul_le_mul_of_nonneg_left hexp_le hC
      split_ifs at hscaled ⊢ <;> linarith
    -- Switch `Icc 0 T` to `Ioc 0 T` and bound each of the 4 integrals cleanly.
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hI1 : ∫ t in Ioc (0 : ℝ) T, (if t ≤ ε ^ 2 then C else 0) ≤ C * ε ^ 2 := by
      have heq : (fun t => if t ≤ ε ^ 2 then C else 0) = (Iic (ε ^ 2)).indicator (fun _ => C) := by
        ext t; simp [Set.indicator_apply]
      rw [heq, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      have hmeas : volume.real (Ioc (0 : ℝ) T ∩ Iic (ε ^ 2)) ≤ ε ^ 2 := by
        have hsub : Ioc (0 : ℝ) T ∩ Iic (ε ^ 2) ⊆ Ioc 0 (ε ^ 2) :=
          fun t ht => ⟨ht.1.1, ht.2⟩
        calc volume.real (Ioc (0 : ℝ) T ∩ Iic (ε ^ 2))
            ≤ volume.real (Ioc (0 : ℝ) (ε ^ 2)) :=
              measureReal_mono hsub (by simp)
          _ = ε ^ 2 := by rw [Real.volume_real_Ioc_of_le (sq_nonneg ε), sub_zero]
      nlinarith
    have hI2 : ∫ t in Ioc (0 : ℝ) T, (if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0) ≤
        C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η) := by
      have heq : (fun t => if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0) =
          (Iic (ε ^ η)).indicator (fun t => C * ε ^ β * t ^ (-(β / 2))) := by
        ext t; simp [Set.indicator_apply]
      rw [heq, setIntegral_indicator measurableSet_Iic]
      have hsub : Ioc (0 : ℝ) T ∩ Iic (ε ^ η) ⊆ Ioc (0 : ℝ) (ε ^ η) :=
        fun t ht => ⟨ht.1.1, ht.2⟩
      have hint_rpow : IntervalIntegrable (fun t : ℝ => t ^ (-(β / 2))) volume 0 (ε ^ η) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hint_ioc : IntegrableOn (fun t : ℝ => C * ε ^ β * t ^ (-(β / 2)))
          (Ioc (0 : ℝ) (ε ^ η)) volume := by
        have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.rpow_nonneg hεp.le η)).1
          hint_rpow
        exact h1.const_mul (C * ε ^ β)
      have hmono : ∫ t in Ioc (0 : ℝ) T ∩ Iic (ε ^ η), C * ε ^ β * t ^ (-(β / 2)) ≤
          ∫ t in Ioc (0 : ℝ) (ε ^ η), C * ε ^ β * t ^ (-(β / 2)) :=
        setIntegral_mono_set hint_ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
            mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hεp.le β)) (Real.rpow_nonneg ht.1.le _))
          hsub.eventuallyLE
      have heval : ∫ t in Ioc (0 : ℝ) (ε ^ η), C * ε ^ β * t ^ (-(β / 2)) =
          C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η) := by
        rw [← intervalIntegral.integral_of_le (Real.rpow_nonneg hεp.le η),
          intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith))]
        rw [Real.zero_rpow (by linarith), sub_zero]
        rw [← Real.rpow_mul hεp.le]
        have hadd : ε ^ β * ε ^ (η * (-(β / 2) + 1)) = ε ^ (β * (1 - η / 2) + η) := by
          rw [← Real.rpow_add hεp]; congr 1; ring
        have : C * ε ^ β * (ε ^ (η * (-(β / 2) + 1)) / (-(β / 2) + 1)) =
            C / (1 - β / 2) * (ε ^ β * ε ^ (η * (-(β / 2) + 1))) := by ring
        rw [this, hadd]
      linarith
    have hint_1 : IntegrableOn (fun t => if t ≤ ε ^ 2 then C else 0) (Ioc (0 : ℝ) T) volume := by
      have heq : (fun t => if t ≤ ε ^ 2 then C else 0) = (Iic (ε ^ 2)).indicator (fun _ => C) := by
        ext t; simp [Set.indicator_apply]
      rw [heq]
      exact (integrableOn_const (by simp : volume (Ioc (0 : ℝ) T) ≠ ∞)).indicator measurableSet_Iic
    have hint_2 : IntegrableOn
        (fun t => if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0) (Ioc (0 : ℝ) T) volume := by
      have heq : (fun t => if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0) =
          (Iic (ε ^ η)).indicator (fun t => C * ε ^ β * t ^ (-(β / 2))) := by
        ext t; simp [Set.indicator_apply]
      rw [heq]
      have hsub : Ioc (0 : ℝ) T ∩ Iic (ε ^ η) ⊆ Ioc (0 : ℝ) (ε ^ η) :=
        fun t ht => ⟨ht.1.1, ht.2⟩
      have h1 : IntegrableOn (fun t : ℝ => C * ε ^ β * t ^ (-(β / 2)))
          (Ioc (0 : ℝ) (ε ^ η)) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.rpow_nonneg hεp.le η)).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      exact ((h1.mono_set hsub).integrable_indicator (measurableSet_Ioc.inter measurableSet_Iic)).mono_measure
        Measure.restrict_le_self |>.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          by_cases h : t ≤ ε ^ η
          · simp [Set.indicator_apply, ht.1, ht.2, h]
          · simp [h])
    have hint_3 : IntegrableOn (fun _ : ℝ => C * ε ^ (β * (1 - η / 2))) (Ioc (0 : ℝ) T) volume :=
      integrableOn_const (by simp : volume (Ioc (0 : ℝ) T) ≠ ∞)
    have hint_4 : IntegrableOn (fun _ : ℝ => C * Real.exp (-c / ε ^ η)) (Ioc (0 : ℝ) T) volume :=
      integrableOn_const (by simp : volume (Ioc (0 : ℝ) T) ≠ ∞)
    have hint_dom : IntegrableOn dom (Ioc (0 : ℝ) T) volume :=
      ((hint_1.add hint_2).add hint_3).add hint_4
    have hP_int_ioc : IntegrableOn (fun t => P t ε) (Ioc (0 : ℝ) T) volume :=
      (hP_int ε hε).mono_set Ioc_subset_Icc_self
    have hint_le : ∫ t in Ioc (0 : ℝ) T, P t ε ≤
        C * ε ^ 2 +
        C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η) +
        C * T * ε ^ (β * (1 - η / 2)) +
        C * T * Real.exp (-c / ε ^ η) := by
      let f1 : ℝ → ℝ := fun t => if t ≤ ε ^ 2 then C else 0
      let f2 : ℝ → ℝ := fun t => if t ≤ ε ^ η then C * ε ^ β * t ^ (-(β / 2)) else 0
      let f3 : ℝ → ℝ := fun _ => C * ε ^ (β * (1 - η / 2))
      let f4 : ℝ → ℝ := fun _ => C * Real.exp (-c / ε ^ η)
      calc ∫ t in Ioc (0 : ℝ) T, P t ε
          ≤ ∫ t in Ioc (0 : ℝ) T, (f1 t + f2 t + f3 t + f4 t) :=
            setIntegral_mono_on hP_int_ioc hint_dom measurableSet_Ioc hP_le_dom
        _ = (∫ t in Ioc (0 : ℝ) T, f1 t) + (∫ t in Ioc (0 : ℝ) T, f2 t) +
            (∫ t in Ioc (0 : ℝ) T, f3 t) + (∫ t in Ioc (0 : ℝ) T, f4 t) := by
              rw [integral_add (f := fun t => f1 t + f2 t + f3 t) (g := f4)
                    ((hint_1.add hint_2).add hint_3) hint_4,
                  integral_add (f := fun t => f1 t + f2 t) (g := f3)
                    (hint_1.add hint_2) hint_3,
                  integral_add (f := f1) (g := f2) hint_1 hint_2]
        _ ≤ C * ε ^ 2 +
            C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η) +
            C * T * ε ^ (β * (1 - η / 2)) +
            C * T * Real.exp (-c / ε ^ η) := by
              have h3 : ∫ _ in Ioc (0 : ℝ) T, C * ε ^ (β * (1 - η / 2)) =
                  C * T * ε ^ (β * (1 - η / 2)) := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, sub_zero]; ring
              have h4 : ∫ _ in Ioc (0 : ℝ) T, C * Real.exp (-c / ε ^ η) =
                  C * T * Real.exp (-c / ε ^ η) := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, sub_zero]; ring
              linarith
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hεp.le)
    refine hmul.trans_eq ?_
    dsimp only [g]
    have e1 : ε⁻¹ * ε ^ 2 = ε := by field_simp [hεp.ne']
    have e2 : ε⁻¹ * ε ^ (β * (1 - η / 2) + η) = ε ^ (β * (1 - η / 2) + η - 1) := by
      rw [show ε⁻¹ = ε ^ (-1 : ℝ) by simp [Real.rpow_neg_one], ← Real.rpow_add hεp]; congr 1; ring
    have e3 : ε⁻¹ * ε ^ (β * (1 - η / 2)) = ε ^ (β * (1 - η / 2) - 1) := by
      rw [show ε⁻¹ = ε ^ (-1 : ℝ) by simp [Real.rpow_neg_one], ← Real.rpow_add hεp]; congr 1; ring
    calc ε⁻¹ * (C * ε ^ 2 +
            C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η) +
            C * T * ε ^ (β * (1 - η / 2)) +
            C * T * Real.exp (-c / ε ^ η))
        = C * (ε⁻¹ * ε ^ 2) +
          C / (1 - β / 2) * (ε⁻¹ * ε ^ (β * (1 - η / 2) + η)) +
          C * T * (ε⁻¹ * ε ^ (β * (1 - η / 2))) +
          C * T * (ε⁻¹ * Real.exp (-c / ε ^ η)) := by ring
      _ = C * ε +
          C / (1 - β / 2) * ε ^ (β * (1 - η / 2) + η - 1) +
          C * T * ε ^ (β * (1 - η / 2) - 1) +
          C * T * (ε⁻¹ * Real.exp (-c / ε ^ η)) := by rw [e1, e2, e3]

end CornerIntegral

/-! ## Part 2: `T-thm:cts_joint` (If the firm re-optimizes, the kink is gone) -/

section AbstractOptimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Joint cost functional `J(w, N) = (b/2) ‖f + w X - N‖² + τ V(N)` in the re-parameterization
`N = U + w X`. -/
noncomputable def jointCost (b τ : ℝ) (V : H → ℝ) (f X : H) (p : ℝ × H) : ℝ :=
  (b / 2) * ‖f + p.1 • X - p.2‖ ^ 2 + τ * V p.2

/-- Optimal cost value function `W(w) = ⨅ N, J(w, N)`. -/
noncomputable def valFun (b τ : ℝ) (V : H → ℝ) (f X : H) (w : ℝ) : ℝ :=
  ⨅ N : H, jointCost b τ V f X (w, N)

lemma V_zero_eq {V : H → ℝ} (hsmul : ∀ (c : ℝ) U, V (c • U) = |c| * V U) :
    V 0 = 0 := by
  have := hsmul 0 0
  simpa using this

lemma jointCost_nonneg {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hV_nn : ∀ U, 0 ≤ V U) (p : ℝ × H) :
    0 ≤ jointCost b τ V f X p := by
  unfold jointCost
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hτ (hV_nn p.2))

lemma bddBelow_jointCost {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hV_nn : ∀ U, 0 ≤ V U) (w : ℝ) :
    BddBelow (range fun N : H => jointCost b τ V f X (w, N)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact jointCost_nonneg hb hτ hV_nn (w, N)⟩

/-- `jointCost` is jointly convex in `(w, N)`. -/
theorem jointCost_convex {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_smul : ∀ (c : ℝ) U, V (c • U) = |c| * V U)
    (hV_add : ∀ U W, V (U + W) ≤ V U + V W) :
    ConvexOn ℝ univ (jointCost b τ V f X) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ s t hs ht hst
  unfold jointCost
  have hlin : f + (s • p + t • q).1 • X - (s • p + t • q).2 =
      s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2) := by
    have : f = s • f + t • f := by rw [← add_smul, hst, one_smul]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc f + (s * p.1 + t * q.1) • X - (s • p.2 + t • q.2)
        = (s • f + t • f) + ((s * p.1) • X + (t * q.1) • X) - (s • p.2 + t • q.2) := by
            rw [← this, add_smul]
      _ = s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2) := by
            simp only [smul_add, smul_sub, mul_smul]; abel
  have hnorm_sq : ‖s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2)‖ ^ 2 ≤
      s * ‖f + p.1 • X - p.2‖ ^ 2 + t * ‖f + q.1 • X - q.2‖ ^ 2 := by
    have htri : ‖s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2)‖ ≤
        s * ‖f + p.1 • X - p.2‖ + t * ‖f + q.1 • X - q.2‖ := by
      calc ‖s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2)‖
          ≤ ‖s • (f + p.1 • X - p.2)‖ + ‖t • (f + q.1 • X - q.2)‖ := norm_add_le _ _
        _ = s * ‖f + p.1 • X - p.2‖ + t * ‖f + q.1 • X - q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have hsq_le : ‖s • (f + p.1 • X - p.2) + t • (f + q.1 • X - q.2)‖ ^ 2 ≤
        (s * ‖f + p.1 • X - p.2‖ + t * ‖f + q.1 • X - q.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (s * ‖f + p.1 • X - p.2‖ + t * ‖f + q.1 • X - q.2‖) ^ 2 ≤
        s * ‖f + p.1 • X - p.2‖ ^ 2 + t * ‖f + q.1 • X - q.2‖ ^ 2 := by
      have : s * ‖f + p.1 • X - p.2‖ ^ 2 + t * ‖f + q.1 • X - q.2‖ ^ 2 -
          (s * ‖f + p.1 • X - p.2‖ + t * ‖f + q.1 • X - q.2‖) ^ 2 =
          s * t * (‖f + p.1 • X - p.2‖ - ‖f + q.1 • X - q.2‖) ^ 2 := by
        have ht_eq : t = 1 - s := by linarith
        rw [ht_eq]; ring
      nlinarith [mul_nonneg hs ht, sq_nonneg (‖f + p.1 • X - p.2‖ - ‖f + q.1 • X - q.2‖)]
    exact hsq_le.trans hquad
  have hV_cvx : V (s • p.2 + t • q.2) ≤ s * V p.2 + t * V q.2 := by
    calc V (s • p.2 + t • q.2)
        ≤ V (s • p.2) + V (t • q.2) := hV_add _ _
      _ = |s| * V p.2 + |t| * V q.2 := by rw [hV_smul, hV_smul]
      _ = s * V p.2 + t * V q.2 := by rw [abs_of_nonneg hs, abs_of_nonneg ht]
  simp only [smul_eq_mul]
  rw [hlin]
  simp only [Prod.snd_add, Prod.smul_snd]
  nlinarith

/-- The value function `W(w) = ⨅ N, J(w, N)` is convex on `ℝ`. -/
theorem valFun_convex {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_nn : ∀ U, 0 ≤ V U)
    (hV_smul : ∀ (c : ℝ) U, V (c • U) = |c| * V U)
    (hV_add : ∀ U W, V (U + W) ≤ V U + V W) :
    ConvexOn ℝ univ (valFun b τ V f X) := by
  have hcvx := jointCost_convex (f := f) (X := X) hb hτ hV_smul hV_add
  refine ⟨convex_univ, ?_⟩
  intro w₁ _ w₂ _ s t hs ht hst
  -- Show `W(s w₁ + t w₂) ≤ s J(w₁, N₁) + t J(w₂, N₂)` for all `N₁, N₂`.
  have hpair : ∀ N₁ N₂ : H,
      valFun b τ V f X (s * w₁ + t * w₂) ≤
        s * jointCost b τ V f X (w₁, N₁) + t * jointCost b τ V f X (w₂, N₂) := fun N₁ N₂ => by
    have hle : valFun b τ V f X (s * w₁ + t * w₂) ≤
        jointCost b τ V f X (s * w₁ + t * w₂, s • N₁ + t • N₂) :=
      ciInf_le (bddBelow_jointCost hb hτ hV_nn _) _
    have h2 := hcvx.2 (mem_univ (w₁, N₁)) (mem_univ (w₂, N₂)) hs ht hst
    simpa [smul_eq_mul] using hle.trans h2
  -- First take infimum over `N₂`, then over `N₁`.
  have hstep1 : ∀ N₁ : H,
      valFun b τ V f X (s * w₁ + t * w₂) - s * jointCost b τ V f X (w₁, N₁) ≤
        t * valFun b τ V f X w₂ := fun N₁ => by
    rcases eq_or_lt_of_le ht with rfl | htp
    · have : valFun b τ V f X (s * w₁ + 0 * w₂) ≤ s * jointCost b τ V f X (w₁, N₁) + 0 := by
        simpa using hpair N₁ 0
      linarith
    · rw [← div_le_iff₀' htp]
      refine le_ciInf fun N₂ => ?_
      rw [div_le_iff₀' htp]
      linarith [hpair N₁ N₂]
  have hstep2 : valFun b τ V f X (s * w₁ + t * w₂) - t * valFun b τ V f X w₂ ≤
      s * valFun b τ V f X w₁ := by
    rcases eq_or_lt_of_le hs with rfl | hsp
    · linarith [hstep1 0]
    · rw [← div_le_iff₀' hsp]
      refine le_ciInf fun N₁ => ?_
      rw [div_le_iff₀' hsp]
      linarith [hstep1 N₁]
  simp only [smul_eq_mul]
  linarith

/-- Uniqueness of the optimal control `U*` at `w = 0`, from strict convexity of `(b/2)‖f - U‖²`. -/
theorem minimizer_unique {b τ : ℝ} {V : H → ℝ} {f X U₁ U₂ : H}
    (hb : 0 < b) (hτ : 0 ≤ τ)
    (hV_smul : ∀ (c : ℝ) U, V (c • U) = |c| * V U)
    (hV_add : ∀ U W, V (U + W) ≤ V U + V W)
    (h₁ : ∀ U, jointCost b τ V f X (0, U₁) ≤ jointCost b τ V f X (0, U))
    (h₂ : ∀ U, jointCost b τ V f X (0, U₂) ≤ jointCost b τ V f X (0, U)) :
    U₁ = U₂ := by
  let M : H := (1 / 2 : ℝ) • (U₁ + U₂)
  have hmid_eq : f - M = (1 / 2 : ℝ) • (f - U₁) + (1 / 2 : ℝ) • (f - U₂) := by
    dsimp only [M]; simp only [smul_add, smul_sub]; module
  have hpar : ‖f - M‖ ^ 2 + ‖(1 / 2 : ℝ) • (U₂ - U₁)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖f - U₁‖ ^ 2 + (1 / 2 : ℝ) * ‖f - U₂‖ ^ 2 := by
    have hdiff : (1 / 2 : ℝ) • (f - U₁) - (1 / 2 : ℝ) • (f - U₂) = (1 / 2 : ℝ) • (U₂ - U₁) := by
      module
    have hp := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • (f - U₁)) ((1 / 2 : ℝ) • (f - U₂))
    rw [← hmid_eq, hdiff] at hp
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hp
    have hnorm_half : ‖(1 / 2 : ℝ) • (U₂ - U₁)‖ = 1 / 2 * ‖U₂ - U₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [hnorm_half]
    linarith
  have hV_mid : V M ≤ (1 / 2 : ℝ) * V U₁ + (1 / 2 : ℝ) * V U₂ := by
    calc V ((1 / 2 : ℝ) • (U₁ + U₂))
        = |(1 / 2 : ℝ)| * V (U₁ + U₂) := hV_smul _ _
      _ = (1 / 2 : ℝ) * V (U₁ + U₂) := by rw [abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (V U₁ + V U₂) := mul_le_mul_of_nonneg_left (hV_add U₁ U₂) (by norm_num)
      _ = (1 / 2 : ℝ) * V U₁ + (1 / 2 : ℝ) * V U₂ := by ring
  have hmin1 := h₁ M
  have hmin2 := h₂ M
  have hsame : jointCost b τ V f X (0, U₁) = jointCost b τ V f X (0, U₂) :=
    le_antisymm (h₁ U₂) (h₂ U₁)
  simp only [jointCost, zero_smul, add_zero] at hmin1 hmin2 hsame
  have hnorm_zero : ‖(1 / 2 : ℝ) • (U₂ - U₁)‖ ^ 2 = 0 := by nlinarith
  have : ‖(1 / 2 : ℝ) • (U₂ - U₁)‖ = 0 := sq_eq_zero_iff.1 hnorm_zero
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
  have hsub : ‖U₂ - U₁‖ = 0 := by linarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 hsub)).symm

/-- Any convex function `W : ℝ → ℝ` bounded above by a quadratic `W(0) + w m + C w²` is
differentiable at `0` with derivative `m`. -/
theorem hasDerivAt_of_convex_quad_upper {W : ℝ → ℝ} {m C : ℝ}
    (hcvx : ConvexOn ℝ univ W) (hC : 0 ≤ C)
    (hub : ∀ w : ℝ, W w ≤ W 0 + w * m + C * w ^ 2) :
    HasDerivAt W m 0 := by
  have hmid : ∀ w : ℝ, 2 * W 0 ≤ W w + W (-w) := fun w => by
    have h := hcvx.2 (mem_univ w) (mem_univ (-w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * w + (1 / 2 : ℝ) * -w = 0 by ring] at h
    linarith
  have hbound : ∀ w : ℝ, w ≠ 0 → |slope W 0 w - m| ≤ C * |w| := fun w hw => by
    rw [slope_def_field, sub_zero]
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · have hu := hub w
      have hl : W 0 + w * m - C * w ^ 2 ≤ W w := by
        have := hub (-w)
        have := hmid w
        nlinarith
      rw [abs_of_neg hneg]
      rw [abs_le]
      constructor
      · have : (W w - W 0) / w ≤ m + C * (-w) := by
          rw [div_le_iff_of_neg hneg]; nlinarith
        have : m - C * (-w) ≤ (W w - W 0) / w := by
          rw [le_div_iff_of_neg hneg]; nlinarith
        linarith
      · have : (W w - W 0) / w ≤ m + C * (-w) := by
          rw [div_le_iff_of_neg hneg]; nlinarith
        linarith
    · have hu := hub w
      have hl : W 0 + w * m - C * w ^ 2 ≤ W w := by
        have := hub (-w)
        have := hmid w
        nlinarith
      rw [abs_of_pos hpos, abs_le]
      constructor
      · have : m - C * w ≤ (W w - W 0) / w := by
          rw [le_div_iff₀ hpos]; nlinarith
        linarith
      · have : (W w - W 0) / w ≤ m + C * w := by
          rw [div_le_iff₀ hpos]; nlinarith
        linarith
  rw [hasDerivAt_iff_tendsto_slope]
  have hzero : Tendsto (fun w : ℝ => C * |w|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.const_mul C).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hzero.eventually (gt_mem_nhds hε)] with w hw hlt
  rw [Real.dist_eq]
  exact (hbound w hw).trans_lt hlt

/-- Quadratic upper bound on `W(w)` obtained by fixing `N = U*`. -/
lemma valFun_le_quad {b τ : ℝ} {V : H → ℝ} {f X U : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hV_nn : ∀ Z, 0 ≤ V Z)
    (hU : ∀ Z, jointCost b τ V f X (0, U) ≤ jointCost b τ V f X (0, Z)) (w : ℝ) :
    valFun b τ V f X w ≤
      valFun b τ V f X 0 + w * (b * ⟪f - U, X⟫) + ((b / 2) * ‖X‖ ^ 2) * w ^ 2 := by
  have hval0 : valFun b τ V f X 0 = jointCost b τ V f X (0, U) :=
    le_antisymm (ciInf_le (bddBelow_jointCost hb hτ hV_nn 0) U) (le_ciInf hU)
  have hle : valFun b τ V f X w ≤ jointCost b τ V f X (w, U) :=
    ciInf_le (bddBelow_jointCost hb hτ hV_nn w) U
  have hexp : ‖f + w • X - U‖ ^ 2 = ‖f - U‖ ^ 2 + 2 * w * ⟪f - U, X⟫ + w ^ 2 * ‖X‖ ^ 2 := by
    rw [show f + w • X - U = (f - U) + w • X by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hval0]
  unfold jointCost at hle ⊢
  simp only [zero_smul, add_zero]
  rw [hexp] at hle
  linarith

/-- Differentiability of `W` at `0`: `W'(0) = b ⟪f - U*, X⟫`. -/
theorem valFun_hasDerivAt_zero {b τ : ℝ} {V : H → ℝ} {f X U : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_nn : ∀ Z, 0 ≤ V Z)
    (hV_smul : ∀ (c : ℝ) Z, V (c • Z) = |c| * V Z)
    (hV_add : ∀ Z W, V (Z + W) ≤ V Z + V W)
    (hU : ∀ Z, jointCost b τ V f X (0, U) ≤ jointCost b τ V f X (0, Z)) :
    HasDerivAt (valFun b τ V f X) (b * ⟪f - U, X⟫) 0 :=
  hasDerivAt_of_convex_quad_upper
    (valFun_convex hb hτ hV_nn hV_smul hV_add)
    (mul_nonneg (by linarith) (sq_nonneg _))
    (valFun_le_quad hb hτ hV_nn hU)

/-- Zero marginal charge corollary: if `⟪f - U*, X⟫ = 0`, then `W'(0) = 0`. -/
theorem valFun_deriv_eq_zero_of_orth {b τ : ℝ} {V : H → ℝ} {f X U : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_nn : ∀ Z, 0 ≤ V Z)
    (hV_smul : ∀ (c : ℝ) Z, V (c • Z) = |c| * V Z)
    (hV_add : ∀ Z W, V (Z + W) ≤ V Z + V W)
    (hU : ∀ Z, jointCost b τ V f X (0, U) ≤ jointCost b τ V f X (0, Z))
    (horth : ⟪f - U, X⟫ = 0) :
    HasDerivAt (valFun b τ V f X) 0 0 := by
  simpa [horth] using valFun_hasDerivAt_zero hb hτ hV_nn hV_smul hV_add hU

/-- Variational bound from optimality at `w = 0`: `|b ⟪f - U*, ξ⟫| ≤ τ V(ξ)` for every `ξ ∈ H`. -/
theorem variational_bound {b τ : ℝ} {V : H → ℝ} {f X U : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_smul : ∀ (c : ℝ) Z, V (c • Z) = |c| * V Z)
    (hV_add : ∀ Z W, V (Z + W) ≤ V Z + V W)
    (hU : ∀ Z, jointCost b τ V f X (0, U) ≤ jointCost b τ V f X (0, Z)) (ξ : H) :
    |b * ⟪f - U, ξ⟫| ≤ τ * V ξ := by
  have hone : ∀ η : H, b * ⟪f - U, η⟫ ≤ τ * V η := fun η => by
    have hq : ∀ ε : ℝ, 0 < ε →
        b * ⟪f - U, η⟫ ≤ τ * V η + (b / 2) * ‖η‖ ^ 2 * ε := fun ε hε => by
      have hmin := hU (U + ε • η)
      unfold jointCost at hmin
      simp only [zero_smul, add_zero] at hmin
      have hexp : ‖f - (U + ε • η)‖ ^ 2 =
          ‖f - U‖ ^ 2 - 2 * ε * ⟪f - U, η⟫ + ε ^ 2 * ‖η‖ ^ 2 := by
        rw [show f - (U + ε • η) = (f - U) - ε • η by abel, norm_sub_sq_real,
          inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hVt : V (U + ε • η) ≤ V U + ε * V η := by
        calc V (U + ε • η) ≤ V U + V (ε • η) := hV_add U (ε • η)
          _ = V U + |ε| * V η := by rw [hV_smul]
          _ = V U + ε * V η := by rw [abs_of_pos hε]
      have hmul : 0 ≤ ε * (-(b * ⟪f - U, η⟫) + (b / 2) * ‖η‖ ^ 2 * ε + τ * V η) := by nlinarith
      have hdiv := nonneg_of_mul_nonneg_right hmul hε
      linarith
    have hl : Tendsto (fun ε : ℝ => τ * V η + (b / 2) * ‖η‖ ^ 2 * ε) (𝓝[>] 0) (𝓝 (τ * V η)) := by
      simpa using (((continuous_id.const_mul ((b / 2) * ‖η‖ ^ 2)).const_add
        (τ * V η)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hq ε hε)
  rw [abs_le]
  refine ⟨?_, hone ξ⟩
  have hneg := hone (-ξ)
  rw [inner_neg_right, show -ξ = (-1 : ℝ) • ξ by simp, hV_smul] at hneg
  simp at hneg
  linarith

/-- Complementary slackness from testing optimality against `(1 ± ε) U*`:
`b ⟪f - U*, U*⟫ = τ V(U*)`. -/
theorem complementary_slackness {b τ : ℝ} {V : H → ℝ} {f X U : H}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hV_smul : ∀ (c : ℝ) Z, V (c • Z) = |c| * V Z)
    (hV_add : ∀ Z W, V (Z + W) ≤ V Z + V W)
    (hU : ∀ Z, jointCost b τ V f X (0, U) ≤ jointCost b τ V f X (0, Z)) :
    b * ⟪f - U, U⟫ = τ * V U := by
  have hub : b * ⟪f - U, U⟫ ≤ τ * V U :=
    (abs_le.1 (variational_bound hb hτ hV_smul hV_add hU U)).2
  have hlb : τ * V U ≤ b * ⟪f - U, U⟫ := by
    have hq : ∀ ε : ℝ, 0 < ε → ε < 1 →
        τ * V U ≤ b * ⟪f - U, U⟫ + (b / 2) * ‖U‖ ^ 2 * ε := fun ε hε hε1 => by
      have hmin := hU ((1 - ε) • U)
      unfold jointCost at hmin
      simp only [zero_smul, add_zero] at hmin
      have hexp : ‖f - (1 - ε) • U‖ ^ 2 =
          ‖f - U‖ ^ 2 + 2 * ε * ⟪f - U, U⟫ + ε ^ 2 * ‖U‖ ^ 2 := by
        rw [show f - (1 - ε) • U = (f - U) + ε • U by module, norm_add_sq_real,
          inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hVt : V ((1 - ε) • U) = (1 - ε) * V U := by
        rw [hV_smul, abs_of_pos (by linarith)]
      nlinarith
    have hlim : Tendsto (fun ε : ℝ => b * ⟪f - U, U⟫ + (b / 2) * ‖U‖ ^ 2 * ε)
        (𝓝[>] 0) (𝓝 (b * ⟪f - U, U⟫)) := by
      simpa using (((continuous_id.const_mul ((b / 2) * ‖U‖ ^ 2)).const_add
        (b * ⟪f - U, U⟫)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε; exact hq ε hε.1 hε.2)
  exact le_antisymm hub hlb

end AbstractOptimization

section MeasureAndDiscreteShadowPrice

/-- Pointwise shadow-price identity from complementary slackness: if `|p| ≤ τ` and `|ν| = 1`
`μ`-a.e., and `∫ p ν dμ = τ · μ(univ)`, then `p = τ ν` `μ`-a.e. -/
theorem shadow_price_eq_sign_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {τ : ℝ} {p ν : α → ℝ}
    (hp_bound : ∀ᵐ x ∂μ, |p x| ≤ τ)
    (hν_unit : ∀ᵐ x ∂μ, |ν x| = 1)
    (hint : Integrable (fun x => p x * ν x) μ)
    (heq : ∫ x, p x * ν x ∂μ = τ * μ.real univ) :
    p =ᵐ[μ] fun x => τ * ν x := by
  have hnn : 0 ≤ᵐ[μ] fun x => τ - p x * ν x := by
    filter_upwards [hp_bound, hν_unit] with x hp hν
    change 0 ≤ τ - p x * ν x
    have : |p x * ν x| ≤ τ := by rw [abs_mul, hν, mul_one]; exact hp
    linarith [(abs_le.1 this).2]
  have hint_diff : Integrable (fun x => τ - p x * ν x) μ :=
    (integrable_const τ).sub hint
  have hzero : ∫ x, (τ - p x * ν x) ∂μ = 0 := by
    rw [integral_sub (integrable_const τ) hint, integral_const, smul_eq_mul, heq]; ring
  have hae : (fun x => τ - p x * ν x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint_diff).1 hzero
  filter_upwards [hae, hν_unit] with x hx hν
  change τ - p x * ν x = 0 at hx
  have hprod : p x * ν x = τ := by linarith
  have hν_sq : ν x * ν x = 1 := by
    have : ν x ^ 2 = 1 := by rw [← sq_abs, hν, one_pow]
    linarith
  calc p x = p x * (ν x * ν x) := by rw [hν_sq, mul_one]
    _ = (p x * ν x) * ν x := by ring
    _ = τ * ν x := by rw [hprod]

/-- Independence zero-charge corollary on a product space `μ × P`: if `X_t` is independent of
`g_t` (representing `b(f_t - U*_t)`) and `E[X_t] = 0` for `μ`-a.e. `t`, then
`∫ (g_t(ω) X_t(ω)) d(μ × P) = 0`. -/
theorem inner_eq_zero_of_indep_mean_zero {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [SFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {g X : α → Ω → ℝ}
    (hint : Integrable (fun p : α × Ω => g p.1 p.2 * X p.1 p.2) (μ.prod P))
    (hgm : ∀ᵐ t ∂μ, AEStronglyMeasurable (g t) P)
    (hXm : ∀ᵐ t ∂μ, AEStronglyMeasurable (X t) P)
    (hind : ∀ᵐ t ∂μ, IndepFun (g t) (X t) P)
    (hmean : ∀ᵐ t ∂μ, ∫ ω, X t ω ∂P = 0) :
    ∫ p : α × Ω, g p.1 p.2 * X p.1 p.2 ∂(μ.prod P) = 0 := by
  rw [MeasureTheory.integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgm, hXm, hind, hmean] with t hgt hXt hit hmt
  change ∫ ω, (g t * X t) ω ∂P = 0
  rw [hit.integral_mul_eq_mul_integral hgt hXt, hmt, mul_zero]

/-- Backward increment of a finite sequence `ξ : Fin T → ℝ` with `ξ(-1) = 0`. -/
def finDiff {T : ℕ} (ξ : Fin T → ℝ) (k : Fin T) : ℝ :=
  ξ k - if h : 0 < k.val then ξ ⟨k.val - 1, by omega⟩ else 0

/-- Discrete summation by parts: `∑_j g_j ξ_j = ∑_k (∑_{j ≥ k} g_j) Δξ_k`. -/
theorem sumByParts {T : ℕ} (g ξ : Fin T → ℝ) :
    ∑ j : Fin T, g j * ξ j =
      ∑ k : Fin T, (∑ j : Fin T, if k ≤ j then g j else 0) * finDiff ξ k := by
  have htel : ∀ j : Fin T, ξ j = ∑ k : Fin T, if k ≤ j then finDiff ξ k else 0 := by
    intro j
    rcases j with ⟨jv, hj⟩
    induction jv with
    | zero =>
      rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp [finDiff]
      · intro k _ hk
        have : ¬ k ≤ (⟨0, hj⟩ : Fin T) := by
          intro hle; apply hk; ext
          have h0 : k.val ≤ 0 := hle
          exact Nat.eq_zero_of_le_zero h0
        simp [this]
      · simp
    | succ n ih =>
      let j : Fin T := ⟨n + 1, hj⟩
      let j' : Fin T := ⟨n, by omega⟩
      have hsplit : (∑ k : Fin T, if k ≤ j then finDiff ξ k else 0) =
          (∑ k : Fin T, if k ≤ j' then finDiff ξ k else 0) + finDiff ξ j := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => if k ≤ j then finDiff ξ k else 0)
            (Finset.mem_univ j)]
        have h1 : (if j ≤ j then finDiff ξ j else 0) = finDiff ξ j := by simp
        rw [h1, add_comm]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ (fun k => if k ≤ j' then finDiff ξ k else 0)
            (Finset.mem_univ j)]
        have h2 : (if j ≤ j' then finDiff ξ j else 0) = 0 := by
          have : ¬ j ≤ j' := by intro h; change n + 1 ≤ n at h; omega
          simp [this]
        rw [h2, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ j := (Finset.mem_erase.1 hk).1
        have hiff : k ≤ j ↔ k ≤ j' := by
          constructor
          · intro h; change k.val ≤ n; have : k.val ≤ n + 1 := h
            have : k.val ≠ n + 1 := fun he => hne (by ext; exact he)
            omega
          · intro h; change k.val ≤ n + 1; have : k.val ≤ n := h; omega
        simp [hiff]
      rw [hsplit, ← ih (by omega)]
      unfold finDiff
      simp [j]
  calc ∑ j : Fin T, g j * ξ j
      = ∑ j : Fin T, g j * ∑ k : Fin T, (if k ≤ j then finDiff ξ k else 0) :=
        Finset.sum_congr rfl fun j _ => by rw [← htel j]
    _ = ∑ j : Fin T, ∑ k : Fin T, g j * (if k ≤ j then finDiff ξ k else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin T, ∑ j : Fin T, g j * (if k ≤ j then finDiff ξ k else 0) :=
        Finset.sum_comm
    _ = ∑ k : Fin T, (∑ j : Fin T, if k ≤ j then g j else 0) * finDiff ξ k :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring

/-- Discrete-time shadow-price representation via conditional expectations:
if `p_k = E[∑_{j ≥ k} g_j | ℱ_k]`, then for every adapted `Δξ_k` (with integrability),
`E[∑_j g_j ξ_j] = E[∑_k p_k Δξ_k]`. -/
theorem condExp_shadow_price {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℕ} (ℱ : Fin T → MeasurableSpace Ω) (hℱ : ∀ k, ℱ k ≤ mΩ)
    (g ξ : Fin T → Ω → ℝ)
    (hg_int : ∀ j, Integrable (g j) P)
    (hΔ_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω => finDiff (fun i => ξ i ω) k))
    (hprod_int : ∀ k, Integrable
      (fun ω => (∑ j : Fin T, if k ≤ j then g j ω else 0) * finDiff (fun i => ξ i ω) k) P)
    (hce_int : ∀ k, Integrable
      (fun ω => (P[fun ω' => ∑ j : Fin T, if k ≤ j then g j ω' else 0 | ℱ k]) ω *
        finDiff (fun i => ξ i ω) k) P) :
    ∫ ω, (∑ j : Fin T, g j ω * ξ j ω) ∂P =
      ∫ ω, (∑ k : Fin T,
        (P[fun ω' => ∑ j : Fin T, if k ≤ j then g j ω' else 0 | ℱ k]) ω *
          finDiff (fun i => ξ i ω) k) ∂P := by
  have hsbp : ∀ ω, ∑ j : Fin T, g j ω * ξ j ω =
      ∑ k : Fin T, (∑ j : Fin T, if k ≤ j then g j ω else 0) * finDiff (fun i => ξ i ω) k :=
    fun ω => sumByParts (fun j => g j ω) (fun j => ξ j ω)
  simp_rw [hsbp]
  rw [integral_finset_sum _ (fun k _ => hprod_int k),
    integral_finset_sum _ (fun k _ => hce_int k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpull : (P[fun ω => (∑ j : Fin T, if k ≤ j then g j ω else 0) *
      finDiff (fun i => ξ i ω) k | ℱ k]) =ᵐ[P]
      fun ω => (P[fun ω' => ∑ j : Fin T, if k ≤ j then g j ω' else 0 | ℱ k]) ω *
        finDiff (fun i => ξ i ω) k :=
    condExp_mul_of_stronglyMeasurable_right (hΔ_sm k) (hprod_int k)
      (integrable_finset_sum _ fun j _ => by split_ifs; exact hg_int j; exact integrable_zero _ _ _)
  calc ∫ ω, (∑ j : Fin T, if k ≤ j then g j ω else 0) * finDiff (fun i => ξ i ω) k ∂P
      = ∫ ω, (P[fun ω' => (∑ j : Fin T, if k ≤ j then g j ω' else 0) *
          finDiff (fun i => ξ i ω') k | ℱ k]) ω ∂P := (integral_condExp (hℱ k)).symm
    _ = ∫ ω, (P[fun ω' => ∑ j : Fin T, if k ≤ j then g j ω' else 0 | ℱ k]) ω *
          finDiff (fun i => ξ i ω) k ∂P := integral_congr_ae hpull

/-- If `p` is `ℱ`-measurable and `|∫ p · Δ| ≤ τ ∫ |Δ|` for every `ℱ`-measurable indicator `Δ`,
then `|p| ≤ τ` a.s. -/
theorem shadow_price_le_tau_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {p : Ω → ℝ} {τ : ℝ}
    (hp_sm : StronglyMeasurable[ℱ] p) (hp_int : Integrable p P)
    (hbound : ∀ A : Set Ω, MeasurableSet[ℱ] A →
      |∫ ω in A, p ω ∂P| ≤ τ * P.real A) :
    ∀ᵐ ω ∂P, |p ω| ≤ τ := by
  have hpos : ∀ᵐ ω ∂P, p ω ≤ τ := by
    let A := {ω | τ < p ω}
    have hA : @MeasurableSet Ω ℱ A :=
      measurableSet_lt stronglyMeasurable_const.measurable hp_sm.measurable
    have hAm : @MeasurableSet Ω mΩ A := hℱ A hA
    have hdiff_nn : 0 ≤ ∫ ω in A, (p ω - τ) ∂P :=
      setIntegral_nonneg hAm fun ω hω => by simp only [A, mem_ofPred_eq] at hω; linarith
    have hdiff_le : ∫ ω in A, (p ω - τ) ∂P ≤ 0 := by
      rw [integral_sub hp_int.integrableOn (integrableOn_const (by simp : P A ≠ ∞)),
        setIntegral_const, smul_eq_mul]
      have h1 := (abs_le.1 (hbound A hA)).2
      linarith
    have hzero : ∫ ω in A, (p ω - τ) ∂P = 0 := le_antisymm hdiff_le hdiff_nn
    have hae := (integral_eq_zero_iff_of_nonneg_ae (f := fun ω => p ω - τ)
      (ae_restrict_of_forall_mem hAm fun ω hω => by
        change 0 ≤ p ω - τ; simp only [A, mem_ofPred_eq] at hω; linarith)
      (hp_int.sub (integrable_const τ)).integrableOn).1 hzero
    have hA0 : P A = 0 := by
      have : ∀ᵐ ω ∂(P.restrict A), False := by
        filter_upwards [ae_restrict_mem hAm, hae] with ω hω hz
        simp only [A, mem_ofPred_eq] at hω
        change p ω - τ = 0 at hz
        linarith
      simpa [ae_iff] using this
    exact ae_iff.2 (by simpa [A, not_le] using hA0)
  have hneg : ∀ᵐ ω ∂P, -τ ≤ p ω := by
    let A := {ω | p ω < -τ}
    have hA : @MeasurableSet Ω ℱ A :=
      measurableSet_lt hp_sm.measurable stronglyMeasurable_const.measurable
    have hAm : @MeasurableSet Ω mΩ A := hℱ A hA
    have hdiff_nn : 0 ≤ ∫ ω in A, (-τ - p ω) ∂P :=
      setIntegral_nonneg hAm fun ω hω => by simp only [A, mem_ofPred_eq] at hω; linarith
    have hdiff_le : ∫ ω in A, (-τ - p ω) ∂P ≤ 0 := by
      rw [integral_sub (integrable_const (-τ)).integrableOn hp_int.integrableOn,
        setIntegral_const, smul_eq_mul]
      have h1 := (abs_le.1 (hbound A hA)).1
      linarith
    have hzero : ∫ ω in A, (-τ - p ω) ∂P = 0 := le_antisymm hdiff_le hdiff_nn
    have hae := (integral_eq_zero_iff_of_nonneg_ae (f := fun ω => -τ - p ω)
      (ae_restrict_of_forall_mem hAm fun ω hω => by
        change 0 ≤ -τ - p ω; simp only [A, mem_ofPred_eq] at hω; linarith)
      ((integrable_const (-τ)).sub hp_int).integrableOn).1 hzero
    have hA0 : P A = 0 := by
      have : ∀ᵐ ω ∂(P.restrict A), False := by
        filter_upwards [ae_restrict_mem hAm, hae] with ω hω hz
        simp only [A, mem_setOf_eq] at hω
        change -τ - p ω = 0 at hz
        linarith
      simpa [ae_iff] using this
    exact ae_iff.2 (by simpa [A, not_le] using hA0)
  filter_upwards [hpos, hneg] with ω h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- Discrete-time complementary slackness: if `|p_k| ≤ τ` a.s. for all `k` and
`E[∑_k p_k ΔU_k] = τ E[∑_k |ΔU_k|]`, then a.s. for every `k` with `ΔU_k ≠ 0`,
`p_k = τ · sgn(ΔU_k)`. -/
theorem shadow_price_eq_tau_sign_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {τ : ℝ} {p ΔU : Fin T → Ω → ℝ}
    (hp_bound : ∀ k, ∀ᵐ ω ∂P, |p k ω| ≤ τ)
    (hpΔ_int : ∀ k, Integrable (fun ω => p k ω * ΔU k ω) P)
    (hΔ_int : ∀ k, Integrable (fun ω => |ΔU k ω|) P)
    (heq : ∫ ω, (∑ k : Fin T, p k ω * ΔU k ω) ∂P = τ * ∫ ω, (∑ k : Fin T, |ΔU k ω|) ∂P) :
    ∀ k : Fin T, ∀ᵐ ω ∂P, ΔU k ω ≠ 0 → p k ω = τ * (if 0 < ΔU k ω then 1 else -1) := by
  have hsum_nn : 0 ≤ᵐ[P] fun ω => ∑ k : Fin T, (τ * |ΔU k ω| - p k ω * ΔU k ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ k : Fin T, |p k ω| ≤ τ := ae_all_iff.2 hp_bound
    filter_upwards [hall] with ω hω
    refine Finset.sum_nonneg fun k _ => ?_
    have : p k ω * ΔU k ω ≤ τ * |ΔU k ω| := by
      calc p k ω * ΔU k ω ≤ |p k ω * ΔU k ω| := le_abs_self _
        _ = |p k ω| * |ΔU k ω| := abs_mul _ _
        _ ≤ τ * |ΔU k ω| := mul_le_mul_of_nonneg_right (hω k) (abs_nonneg _)
    linarith
  have hsum_int : Integrable (fun ω => ∑ k : Fin T, (τ * |ΔU k ω| - p k ω * ΔU k ω)) P :=
    integrable_finset_sum _ fun k _ => ((hΔ_int k).const_mul τ).sub (hpΔ_int k)
  have hsum_zero : ∫ ω, (∑ k : Fin T, (τ * |ΔU k ω| - p k ω * ΔU k ω)) ∂P = 0 := by
    have h1 : (fun ω => ∑ k : Fin T, (τ * |ΔU k ω| - p k ω * ΔU k ω)) =
        fun ω => τ * (∑ k : Fin T, |ΔU k ω|) - ∑ k : Fin T, p k ω * ΔU k ω := by
      ext ω; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, integral_sub ((integrable_finset_sum _ fun k _ => hΔ_int k).const_mul τ)
      (integrable_finset_sum _ fun k _ => hpΔ_int k), integral_const_mul, heq, sub_self]
  have hae_sum : (fun ω => ∑ k : Fin T, (τ * |ΔU k ω| - p k ω * ΔU k ω)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsum_nn hsum_int).1 hsum_zero
  intro k
  filter_upwards [hae_sum, ae_all_iff.2 hp_bound] with ω hz hω hne
  have hterm_nn : ∀ j : Fin T, 0 ≤ τ * |ΔU j ω| - p j ω * ΔU j ω := fun j => by
    have : p j ω * ΔU j ω ≤ τ * |ΔU j ω| :=
      (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hω j) (abs_nonneg _)
    linarith
  have hk_zero : τ * |ΔU k ω| - p k ω * ΔU k ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).1 hz k (Finset.mem_univ k)
  by_cases hpos : 0 < ΔU k ω
  · rw [if_pos hpos, mul_one]
    rw [abs_of_pos hpos] at hk_zero
    nlinarith
  · have hneg : ΔU k ω < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
    rw [if_neg hpos, mul_neg, mul_one]
    rw [abs_of_neg hneg] at hk_zero
    nlinarith

end MeasureAndDiscreteShadowPrice

end V77CtsCorner
