import PublicationRevision54a

/-!
# Revision 54b: the Neyman–Pearson lemma, and the most powerful Gaussian test

Paper 1, online supplement, proof of Proposition `prop:endogenous_supervisor`(i): "In the
known-direction shift experiment, the Neyman–Pearson test rejects above `z_α = Φ⁻¹(1 - α)`,
giving `V_A(δ) = k(δ₀ - δ)² + L Φ(√(2cNδⁿ) - z_α)`."  The claims register lists the
Neyman–Pearson lemma as "on paper only".  This file proves it.

* `neyman_pearson`: for probability measures `P₀ = p₀ μ`, `P₁ = p₁ μ` (densities with respect to
  any measure `μ`) and `k ≥ 0`, the test `φ* = 1{p₁ > k p₀}` satisfies `E_{P₁} φ ≤ E_{P₁} φ*`
  for every measurable `φ : Ω → [0, 1]` with `E_{P₀} φ ≤ E_{P₀} φ*`.
* `oneSided_most_powerful`: in the Gaussian location experiment along the known direction
  (`N(0,1)` against `N(t,1)`, `t > 0`), every level-`α` test has power at most
  `Φ(t - z_α)`, the power of the one-sided test of Revision 54a, which has level `α`.
* `mpPower_eq`: the most powerful level-`α` power at divergence `J`, defined as the supremum of
  the powers of all level-`α` tests against `N(√(2J), 1)`, equals `P_d(J) = Φ(√(2J) - z_α)`.
  This is the identification the paper's proof of S11.2(i) uses.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Paper1Revision54

open Paper1Revision42

section NeymanPearson

variable {Ω : Type*}

/-- The Neyman–Pearson test `φ* = 1{p₁ > k p₀}`. -/
noncomputable def npTest (p0 p1 : Ω → ℝ) (k : ℝ) : Ω → ℝ :=
  Set.indicator {x | k * p0 x < p1 x} (fun _ => 1)

/-- The pointwise inequality `(φ* - φ)(p₁ - k p₀) ≥ 0`. -/
theorem npTest_pointwise (p0 p1 : Ω → ℝ) (k : ℝ) {φ : Ω → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) (x : Ω) : 0 ≤ (npTest p0 p1 k x - φ x) * (p1 x - k * p0 x) := by
  unfold npTest Set.indicator
  split_ifs with h
  · have h' : k * p0 x < p1 x := h
    exact mul_nonneg (by linarith [hφ1 x]) (by linarith)
  · have h' : ¬ k * p0 x < p1 x := h
    have h'' : p1 x ≤ k * p0 x := not_lt.mp h'
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hφ0 x]) (by linarith)

theorem npTest_bound (p0 p1 : Ω → ℝ) (k : ℝ) (x : Ω) : |npTest p0 p1 k x| ≤ 1 := by
  unfold npTest Set.indicator
  split_ifs <;> norm_num

variable [MeasurableSpace Ω]

theorem measurable_npTest {p0 p1 : Ω → ℝ} (hp0 : Measurable p0) (hp1 : Measurable p1) (k : ℝ) :
    Measurable (npTest p0 p1 k) :=
  measurable_const.indicator (measurableSet_lt (measurable_const.mul hp0) hp1)

/-- Integrals against a density: `∫ g d(p μ) = ∫ p g dμ`. -/
theorem integral_withDensity_ofReal {μ : Measure Ω} {p : Ω → ℝ} (hpm : Measurable p)
    (hp : ∀ x, 0 ≤ p x) (g : Ω → ℝ) :
    ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (p x)) = ∫ x, p x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]

theorem integrable_density_mul {μ : Measure Ω} {p : Ω → ℝ} (hpm : Measurable p)
    (hp : ∀ x, 0 ≤ p x) [IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p x))]
    {g : Ω → ℝ} (hgm : Measurable g) (hg : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => p x * g x) μ := by
  have hint : Integrable g (μ.withDensity fun x => ENNReal.ofReal (p x)) :=
    (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg x)
  have h := (integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hint
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hp x), smul_eq_mul]

/-- **The Neyman–Pearson lemma.** Let `P₀ = p₀ μ` and `P₁ = p₁ μ` be finite measures with
nonnegative measurable densities with respect to a measure `μ`, and `k ≥ 0`.  Every measurable
test `φ : Ω → [0, 1]` whose size under `P₀` is at most that of `φ* = 1{p₁ > k p₀}` has power under
`P₁` at most that of `φ*`. -/
theorem neyman_pearson (μ : Measure Ω) {p0 p1 : Ω → ℝ} (hp0m : Measurable p0)
    (hp1m : Measurable p1) (hp0 : ∀ x, 0 ≤ p0 x) (hp1 : ∀ x, 0 ≤ p1 x) (P0 P1 : Measure Ω)
    [IsFiniteMeasure P0] [IsFiniteMeasure P1]
    (hP0 : P0 = μ.withDensity fun x => ENNReal.ofReal (p0 x))
    (hP1 : P1 = μ.withDensity fun x => ENNReal.ofReal (p1 x)) {k : ℝ} (hk : 0 ≤ k)
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hlevel : ∫ x, φ x ∂P0 ≤ ∫ x, npTest p0 p1 k x ∂P0) :
    ∫ x, φ x ∂P1 ≤ ∫ x, npTest p0 p1 k x ∂P1 := by
  subst hP0 hP1
  set ψ := npTest p0 p1 k with hψ
  have hψm : Measurable ψ := measurable_npTest hp0m hp1m k
  have hψb : ∀ x, |ψ x| ≤ 1 := npTest_bound p0 p1 k
  have hφb : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [hφ0 x], hφ1 x⟩
  have I1ψ := integrable_density_mul (μ := μ) hp1m hp1 hψm hψb
  have I1φ := integrable_density_mul (μ := μ) hp1m hp1 hφm hφb
  have I0ψ := integrable_density_mul (μ := μ) hp0m hp0 hψm hψb
  have I0φ := integrable_density_mul (μ := μ) hp0m hp0 hφm hφb
  rw [integral_withDensity_ofReal hp0m hp0, integral_withDensity_ofReal hp0m hp0] at hlevel
  rw [integral_withDensity_ofReal hp1m hp1, integral_withDensity_ofReal hp1m hp1]
  have hnn : 0 ≤ ∫ x, (ψ x - φ x) * (p1 x - k * p0 x) ∂μ :=
    integral_nonneg fun x => npTest_pointwise p0 p1 k hφ0 hφ1 x
  have I1 : Integrable (fun x => p1 x * ψ x - p1 x * φ x) μ := I1ψ.sub I1φ
  have I0k : Integrable (fun x => k * (p0 x * ψ x - p0 x * φ x)) μ := (I0ψ.sub I0φ).const_mul k
  have hfun : (fun x => (ψ x - φ x) * (p1 x - k * p0 x)) =
      fun x => (p1 x * ψ x - p1 x * φ x) - k * (p0 x * ψ x - p0 x * φ x) := by
    funext x; ring
  have key : ∫ x, (ψ x - φ x) * (p1 x - k * p0 x) ∂μ =
      (∫ x, p1 x * ψ x ∂μ - ∫ x, p1 x * φ x ∂μ) -
        k * (∫ x, p0 x * ψ x ∂μ - ∫ x, p0 x * φ x ∂μ) := by
    rw [hfun, integral_sub I1 I0k, integral_sub I1ψ I1φ, integral_const_mul,
      integral_sub I0ψ I0φ]
  have hk2 : 0 ≤ k * (∫ x, p0 x * ψ x ∂μ - ∫ x, p0 x * φ x ∂μ) := mul_nonneg hk (by linarith)
  linarith

end NeymanPearson

/-! ## The Gaussian location experiment along the known direction -/

/-- The Gaussian likelihood ratio: `p_t(x) = p_0(x) e^{t x - t²/2}`. -/
theorem gaussianPDFReal_shift (t x : ℝ) :
    gaussianPDFReal t 1 x = gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, show -x ^ 2 / 2 + (t * x - t ^ 2 / 2) = -(x - t) ^ 2 / 2 by ring]

/-- For `t > 0` the Neyman–Pearson region `{p_t > k p_0}` with `k = e^{t z - t²/2}` is
`{x > z}`. -/
theorem gaussian_np_region {t : ℝ} (ht : 0 < t) (z : ℝ) :
    {x : ℝ | Real.exp (t * z - t ^ 2 / 2) * gaussianPDFReal 0 1 x < gaussianPDFReal t 1 x} =
      Ioi z := by
  ext x
  simp only [mem_Ioi]
  show Real.exp (t * z - t ^ 2 / 2) * gaussianPDFReal 0 1 x < gaussianPDFReal t 1 x ↔ z < x
  rw [gaussianPDFReal_shift t x]
  have hp := gaussianPDFReal_pos 0 1 x one_ne_zero
  constructor
  · intro h
    have h1 : Real.exp (t * z - t ^ 2 / 2) < Real.exp (t * x - t ^ 2 / 2) := by
      rw [mul_comm] at h
      exact lt_of_mul_lt_mul_left h hp.le
    have h2 := Real.exp_lt_exp.mp h1
    nlinarith
  · intro h
    have h1 : Real.exp (t * z - t ^ 2 / 2) < Real.exp (t * x - t ^ 2 / 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left h1 hp

theorem gaussianReal_eq_withDensity (m : ℝ) :
    gaussianReal m 1 = volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal m 1 x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  rfl

/-- The one-sided test `1{x > z_α}` as a `[0,1]`-valued test. -/
noncomputable def oneSidedTest (α : ℝ) : ℝ → ℝ := (Ioi (zq α)).indicator fun _ => 1

theorem measurable_oneSidedTest (α : ℝ) : Measurable (oneSidedTest α) :=
  measurable_const.indicator measurableSet_Ioi

theorem oneSidedTest_mem (α x : ℝ) : 0 ≤ oneSidedTest α x ∧ oneSidedTest α x ≤ 1 := by
  unfold oneSidedTest Set.indicator
  split_ifs <;> norm_num

theorem integral_oneSidedTest (α t : ℝ) :
    ∫ x, oneSidedTest α x ∂(gaussianReal t 1) = P1 α t := by
  rw [oneSidedTest, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
    oneSided_power]

/-- The one-sided test is the Neyman–Pearson test of `N(0,1)` against `N(t,1)`, `t > 0`. -/
theorem oneSidedTest_eq_npTest {t : ℝ} (ht : 0 < t) (α : ℝ) :
    npTest (gaussianPDFReal 0 1) (gaussianPDFReal t 1) (Real.exp (t * zq α - t ^ 2 / 2)) =
      oneSidedTest α := by
  unfold npTest oneSidedTest
  rw [gaussian_np_region ht]

/-- **The one-sided test is most powerful** (Neyman–Pearson) in the Gaussian location experiment
along the known direction: against `N(t,1)` with `t > 0`, every measurable test
`φ : ℝ → [0,1]` of level `α` under `N(0,1)` has power at most `Φ(t - z_α)`. -/
theorem oneSided_most_powerful {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 < t) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hlevel : ∫ x, φ x ∂(gaussianReal 0 1) ≤ α) :
    ∫ x, φ x ∂(gaussianReal t 1) ≤ P1 α t := by
  have h := neyman_pearson volume (measurable_gaussianPDFReal 0 1) (measurable_gaussianPDFReal t 1)
    (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg t 1) (gaussianReal 0 1)
    (gaussianReal t 1) (gaussianReal_eq_withDensity 0) (gaussianReal_eq_withDensity t)
    (Real.exp_pos (t * zq α - t ^ 2 / 2)).le hφm hφ0 hφ1 (by
      rw [oneSidedTest_eq_npTest ht, integral_oneSidedTest]
      have : P1 α 0 = α := by
        simp only [P1, zero_sub]; exact Phi_neg_zq h0 h1
      rw [this]; exact hlevel)
  rw [oneSidedTest_eq_npTest ht, integral_oneSidedTest] at h
  exact h

/-- The powers against `N(t, 1)` of all measurable level-`α` tests `φ : ℝ → [0, 1]`. -/
def levelPowers (α t : ℝ) : Set ℝ :=
  {p | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    ∫ x, φ x ∂(gaussianReal 0 1) ≤ α ∧ p = ∫ x, φ x ∂(gaussianReal t 1)}

/-- **The maximal power at level `α` is `Φ(t - z_α)`, attained by the one-sided test**, for
every alternative with nonnegative projection `t ≥ 0`. -/
theorem isGreatest_levelPowers {α t : ℝ} (h0 : 0 < α) (h1 : α < 1) (ht : 0 ≤ t) :
    IsGreatest (levelPowers α t) (P1 α t) := by
  refine ⟨⟨oneSidedTest α, measurable_oneSidedTest α, oneSidedTest_mem α, ?_,
    (integral_oneSidedTest α t).symm⟩, ?_⟩
  · rw [integral_oneSidedTest]
    simp only [P1, zero_sub]
    exact (Phi_neg_zq h0 h1).le
  · rintro p ⟨φ, hφm, hφ, hlev, rfl⟩
    rcases ht.eq_or_lt with h | h
    · subst h
      have : P1 α 0 = α := by simp only [P1, zero_sub]; exact Phi_neg_zq h0 h1
      rw [this]; exact hlev
    · exact oneSided_most_powerful h0 h1 h hφm (fun x => (hφ x).1) (fun x => (hφ x).2) hlev

/-- The most powerful level-`α` power against the alternative at divergence `J`
(`t = √(2J)`): the supremum of the powers of all level-`α` tests. -/
noncomputable def mpPower (α J : ℝ) : ℝ := sSup (levelPowers α (Real.sqrt (2 * J)))

/-- **The Neyman–Pearson identification used in the proof of S11.2(i):** the most powerful
level-`α` power at divergence `J` is `P_d(J) = Φ(√(2J) - z_α)`. -/
theorem mpPower_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) : mpPower α J = Pd1 α J :=
  (isGreatest_levelPowers h0 h1 (Real.sqrt_nonneg _)).csSup_eq

/-- `mpPower` as a function of `J` is `Pd1`. -/
theorem mpPower_eq_fun {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : mpPower α = Pd1 α :=
  funext (mpPower_eq h0 h1)

end Paper1Revision54
