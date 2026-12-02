import PublicationRevision42a
import PublicationRevision49b
import CurrentProofs.Paper1Pinsker
import CurrentProofs.GaussianInformation

/-!
# Revision 54a: the testing inputs of Theorem `n:paradox` (S9.4) and Theorem `n:crowding`

Paper 1, online supplement, Theorem `n:paradox`, the paragraph "The Gaussian test" of its proof,
and the claims register (`tab:claims`), which says that in the Lean versions of S9.4 / 7.7
"Pinsker's inequality, unbiasedness and the power envelope enter as hypotheses".  This file
proves those inputs.

* (a) `pinsker_envelope`: every level-`α` test (a measurable rejection region `A` with
  `P₀(A) ≤ α`) has `P₁(A) - α ≤ √(KL(P₁ ‖ P₀)/2)` (from `CurrentMM.p1_set_pinsker`).
* (b) The one-sided Gaussian test along a known normal direction: the projection is `N(0,1)`
  under the null and `N(t,1)` under the alternative (`projection_law`, for the observation
  `Y = m + Z`, `Z` standard Gaussian on a finite-dimensional inner product space, `m` in the
  null subspace `H` or not); rejecting when it exceeds `z_α = Φ⁻¹(1-α)` has exact size `α`
  (`oneSided_size`, `projection_oneSided_size`) and power `Φ(t - z_α)` (`oneSided_power`), and
  `KL(N(t,1) ‖ N(0,1)) = t²/2 = J` (`gaussian_kl`).  The power as a function of `J`,
  `P_d(J) = Φ(√(2J) - z_α)` (`Pd1`), is continuous, `P_d(0) = α`, `P_d ≥ α` (unbiasedness),
  monotone, satisfies Pinsker (`oneSided_pinsker`) and the power envelope
  `P_d(J) - α ≥ β min{√J, √J̄}` with `β = √2 φ(z_α)`, `J̄ = z_α²/2` (`oneSided_power_envelope`).
  The power is convex in `t` on `[0, z_α]` (`oneSided_power_convex`).
* (c) The two-sided test (`|projection| > z_{α/2}`), with power
  `Φ(√(2J) - z_{α/2}) + Φ(-√(2J) - z_{α/2})` (`Pd2`): exact size `α`, unbiasedness, Pinsker, and
  the linear envelope `P_d(J) - α ≥ β₂ min{J, J̄₂}` with `β₂ = 2wφ(w)/(1 + 2w²)`,
  `J̄₂ = w²/2`, `w = z_{α/2}` (`twoSided_power_envelope`).

`Phi`, `stdPDF`, `zq`, `P1`, `P2`, `T2` are the definitions of `PublicationRevision42a` /
`PublicationRevision42` (`Phi = cdf (gaussianReal 0 1)`, `stdPDF = gaussianPDFReal 0 1`).
-/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Paper1Revision54

open Paper1Revision42

/-! ## (a) The Pinsker envelope -/

/-- **(a) Pinsker envelope.** A level-`α` test (rejection region `A`, `P₀(A) ≤ α`) has power at
most `α + √(J/2)` whenever `KL(P₁ ‖ P₀) ≤ J`. -/
theorem pinsker_envelope {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] {A : Set Ω} (hA : MeasurableSet A)
    {α J : ℝ} (hlevel : P0.real A ≤ α) (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) :
    P1.real A - α ≤ Real.sqrt (J / 2) := by
  have h := (CurrentMM.p1_set_pinsker P1 P0 hA).trans hKL
  by_cases hJ : 0 ≤ J
  · rw [ENNReal.ofReal_le_ofReal_iff hJ] at h
    have h2 : |P1.real A - P0.real A| ≤ Real.sqrt (J / 2) := Real.abs_le_sqrt (by nlinarith)
    have h3 := le_abs_self (P1.real A - P0.real A)
    linarith
  · push Not at hJ
    rw [ENNReal.ofReal_of_nonpos hJ.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    have hsq : P1.real A - P0.real A = 0 := by nlinarith [sq_nonneg (P1.real A - P0.real A)]
    have := Real.sqrt_nonneg (J / 2)
    linarith

/-! ## Laws of half-lines under `N(m, 1)` -/

/-- `P(X ≤ x) = Φ(x - m)` for `X ~ N(m, 1)`. -/
theorem gaussianReal_real_Iic (m x : ℝ) : (gaussianReal m 1).real (Iic x) = Phi (x - m) := by
  have hmap : (gaussianReal 0 1).map (· + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun y : ℝ => y + m) ⁻¹' Iic x = Iic (x - m) := by
    ext y; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
  rw [hpre, Phi, cdf_eq_real]

/-- `P(X > x) = Φ(m - x)` for `X ~ N(m, 1)`. -/
theorem gaussianReal_real_Ioi (m x : ℝ) : (gaussianReal m 1).real (Ioi x) = Phi (m - x) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, gaussianReal_real_Iic, probReal_univ,
    show m - x = -(x - m) by ring, Phi_neg]

/-- `P(X < x) = Φ(x - m)` for `X ~ N(m, 1)`. -/
theorem gaussianReal_real_Iio (m x : ℝ) : (gaussianReal m 1).real (Iio x) = Phi (x - m) := by
  have hmap : (gaussianReal m 1).map (fun y => -y) = gaussianReal (-m) 1 := gaussianReal_map_neg
  have hpre : (fun y : ℝ => -y) ⁻¹' Ioi (-x) = Iio x := by
    ext y; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have h := map_measureReal_apply (μ := gaussianReal m 1) (f := fun y : ℝ => -y)
    (by fun_prop) (measurableSet_Ioi (a := -x))
  rw [hmap, hpre, gaussianReal_real_Ioi] at h
  rw [← h]; ring_nf

/-! ## (b) The one-sided Gaussian test -/

/-- The power of the one-sided test as a function of the divergence `J`:
`P_d(J) = Φ(√(2J) - z_α)` (`= P1 α (√(2J))` of Revision 42). -/
noncomputable def Pd1 (α J : ℝ) : ℝ := P1 α (Real.sqrt (2 * J))

theorem Pd1_eq (α J : ℝ) : Pd1 α J = Phi (Real.sqrt (2 * J) - zq α) := rfl

/-- **Exact size.** Under the null the projection is `N(0,1)` and the test rejects with
probability exactly `α`. -/
theorem oneSided_size {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (gaussianReal 0 1).real (Ioi (zq α)) = α := by
  rw [gaussianReal_real_Ioi, zero_sub, Phi_neg_zq h0 h1]

/-- **Power.** Under `N(t, 1)` the one-sided test rejects with probability `Φ(t - z_α)`. -/
theorem oneSided_power (α t : ℝ) :
    (gaussianReal t 1).real (Ioi (zq α)) = P1 α t := by
  rw [gaussianReal_real_Ioi]; rfl

/-- `KL(N(√(2J), 1) ‖ N(0, 1)) = J`, i.e. `J = t²/2`. -/
theorem gaussian_kl (J : ℝ) (hJ : 0 ≤ J) :
    klDiv (gaussianReal (Real.sqrt (2 * J)) 1) (gaussianReal 0 1) = ENNReal.ofReal J := by
  rw [CurrentMM.gaussian_equal_variance_kl _ _ 1 one_ne_zero, sub_zero,
    Real.sq_sqrt (by linarith)]
  congr 1
  push_cast
  ring

theorem continuous_Pd1 (α : ℝ) : Continuous (Pd1 α) := by
  unfold Pd1 P1
  have := continuous_Phi
  fun_prop

theorem Pd1_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Pd1 α 0 = α := by
  rw [Pd1_eq, mul_zero, Real.sqrt_zero, zero_sub, Phi_neg_zq h0 h1]

theorem Pd1_mono (α : ℝ) : Monotone (Pd1 α) := by
  intro J J' hJ
  rw [Pd1_eq, Pd1_eq]
  apply Phi_strictMono.monotone
  have := Real.sqrt_le_sqrt (show 2 * J ≤ 2 * J' by linarith)
  linarith

/-- **Unbiasedness.** `P_d(J) ≥ α` for every `J`. -/
theorem Pd1_ge {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) : α ≤ Pd1 α J := by
  have hl := Phi_neg_zq h0 h1
  have hm : Phi (-zq α) ≤ Phi (Real.sqrt (2 * J) - zq α) :=
    Phi_strictMono.monotone (by linarith [Real.sqrt_nonneg (2 * J)])
  rw [Pd1_eq]
  linarith

theorem Pd1_le_one (α J : ℝ) : Pd1 α J ≤ 1 := Phi_le_one _

/-- The tangent bound: `Φ(t - z) - Φ(-z) ≥ φ(z) t` for `0 ≤ t ≤ z`. -/
theorem oneSided_tangent {z t : ℝ} (hz : 0 < z) (ht0 : 0 ≤ t) (htz : t ≤ z) :
    stdPDF z * t ≤ Phi (t - z) - Phi (-z) := by
  have h := Paper1Revision49.Phi_sub_ge (a := -z) (b := t - z) (m := stdPDF z) (by linarith) (fun x hx => by
    apply stdPDF_le_of_abs_le
    rw [abs_of_pos hz, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  rw [show t - z - -z = t by ring] at h
  exact h

/-- **The power envelope** (paper: `β = √2 φ(z_α)`, `J̄ = z_α²/2`):
`P_d(J) - α ≥ β min{√J, √J̄}` for every `J`, when `0 < α < 1/2`. -/
theorem oneSided_power_envelope {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (J : ℝ) :
    Real.sqrt 2 * stdPDF (zq α) * min (Real.sqrt J) (Real.sqrt (zq α ^ 2 / 2)) ≤ Pd1 α J - α := by
  set z := zq α with hzdef
  have hz : 0 < z := zq_pos h0 h1
  have hlev : Phi (-z) = α := Phi_neg_zq h0 (by linarith)
  have hβ : 0 ≤ Real.sqrt 2 * stdPDF z := by have := stdPDF_pos z; positivity
  have hs2 : Real.sqrt (2 * J) = Real.sqrt 2 * Real.sqrt J := Real.sqrt_mul (by norm_num) J
  have hbar : Real.sqrt 2 * Real.sqrt (z ^ 2 / 2) = z := by
    rw [← Real.sqrt_mul (by norm_num), show 2 * (z ^ 2 / 2) = z ^ 2 by ring,
      Real.sqrt_sq hz.le]
  rw [Pd1_eq, ← hzdef]
  rcases le_total (Real.sqrt (2 * J)) z with hle | hge
  · have h := oneSided_tangent hz (Real.sqrt_nonneg _) hle
    have hm := mul_le_mul_of_nonneg_left (min_le_left (Real.sqrt J) (Real.sqrt (z ^ 2 / 2))) hβ
    have e1 : Real.sqrt 2 * stdPDF z * Real.sqrt J = stdPDF z * Real.sqrt (2 * J) := by
      rw [hs2]; ring
    linarith
  · have h := oneSided_tangent hz hz.le le_rfl
    have hmono : Phi (z - z) ≤ Phi (Real.sqrt (2 * J) - z) :=
      Phi_strictMono.monotone (by linarith)
    have hm := mul_le_mul_of_nonneg_left (min_le_right (Real.sqrt J) (Real.sqrt (z ^ 2 / 2))) hβ
    have e : Real.sqrt 2 * stdPDF z * Real.sqrt (z ^ 2 / 2) = stdPDF z * z := by
      calc Real.sqrt 2 * stdPDF z * Real.sqrt (z ^ 2 / 2)
          = stdPDF z * (Real.sqrt 2 * Real.sqrt (z ^ 2 / 2)) := by ring
        _ = stdPDF z * z := by rw [hbar]
    rw [sub_self] at h hmono
    linarith

/-! ## (c) The two-sided test -/

/-- The power of the two-sided test (`|projection| > z_{α/2}`) as a function of `J`. -/
noncomputable def Pd2 (α J : ℝ) : ℝ := P2 α (Real.sqrt (2 * J))

theorem Pd2_eq (α J : ℝ) :
    Pd2 α J = Phi (Real.sqrt (2 * J) - zq (α / 2)) + Phi (-Real.sqrt (2 * J) - zq (α / 2)) := rfl

theorem twoSided_reject_eq {w : ℝ} (hw : 0 ≤ w) : {x : ℝ | w < |x|} = Ioi w ∪ Iio (-w) := by
  ext x
  simp only [mem_union, mem_Ioi, mem_Iio]
  show w < |x| ↔ w < x ∨ x < -w
  constructor
  · intro h
    rcases le_total 0 x with hx | hx
    · left; rw [abs_of_nonneg hx] at h; exact h
    · right; rw [abs_of_nonpos hx] at h; linarith
  · rintro (h | h)
    · rw [abs_of_pos (by linarith)]; exact h
    · rw [abs_of_neg (by linarith)]; linarith

theorem measurableSet_twoSided (w : ℝ) : MeasurableSet {x : ℝ | w < |x|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- Under `N(t, 1)` the two-sided test with critical value `w ≥ 0` rejects with probability
`Φ(t - w) + Φ(-t - w)`. -/
theorem twoSided_reject_prob {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    (gaussianReal t 1).real {x : ℝ | w < |x|} = T2 w t := by
  rw [twoSided_reject_eq hw, measureReal_union (Set.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [mem_Ioi, mem_Iio] at hx1 hx2; linarith) measurableSet_Iio,
    gaussianReal_real_Ioi, gaussianReal_real_Iio, T2]
  ring_nf

/-- **Exact size of the two-sided test.** -/
theorem twoSided_size {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (gaussianReal 0 1).real {x : ℝ | zq (α / 2) < |x|} = α := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  rw [twoSided_reject_prob hz.le]
  exact twoSided_level h0 h1

/-- **Power of the two-sided test.** -/
theorem twoSided_power {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) :
    (gaussianReal t 1).real {x : ℝ | zq (α / 2) < |x|} = P2 α t := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  rw [twoSided_reject_prob hz.le]; rfl

theorem continuous_Pd2 (α : ℝ) : Continuous (Pd2 α) := by
  unfold Pd2 P2
  exact (continuous_T2 _).comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))

theorem Pd2_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Pd2 α 0 = α := by
  rw [Pd2, mul_zero, Real.sqrt_zero]; exact twoSided_level h0 h1

theorem Pd2_mono {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Monotone (Pd2 α) := by
  intro J J' hJ
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  exact (T2_strictMonoOn hz).monotoneOn (mem_Ici.mpr (Real.sqrt_nonneg _))
    (mem_Ici.mpr (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt (by linarith))

/-- **Unbiasedness of the two-sided test.** -/
theorem Pd2_ge {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) : α ≤ Pd2 α J := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  have h := (T2_strictMonoOn hz).monotoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (Real.sqrt_nonneg (2 * J))) (Real.sqrt_nonneg (2 * J))
  rw [Pd2, P2]
  have hl := twoSided_level h0 h1
  rw [P2] at hl
  linarith

/-- `φ(u - w) - φ(u + w) ≥ (2wφ(w)/(1 + 2w²)) u` for `0 ≤ u ≤ w`. -/
theorem twoSided_deriv_lower {w u : ℝ} (hw : 0 < w) (hu0 : 0 ≤ u) (huw : u ≤ w) :
    2 * w * stdPDF w / (1 + 2 * w ^ 2) * u ≤ stdPDF (u - w) - stdPDF (u + w) := by
  have hE : stdPDF (u + w) = stdPDF (u - w) * Real.exp (-(2 * u * w)) := by
    rw [stdPDF_eq, stdPDF_eq, div_mul_eq_mul_div, ← Real.exp_add,
      show -(u - w) ^ 2 / 2 + -(2 * u * w) = -(u + w) ^ 2 / 2 by ring]
  have hprod : Real.exp (-(2 * u * w)) * Real.exp (2 * u * w) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 := Real.add_one_le_exp (2 * u * w)
  have hEpos : 0 < Real.exp (-(2 * u * w)) := Real.exp_pos _
  have huw0 : 0 ≤ u * w := mul_nonneg hu0 hw.le
  have hexp : Real.exp (-(2 * u * w)) * (2 * u * w + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hEpos.le
    linarith
  have hE1 : Real.exp (-(2 * u * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hφ : stdPDF w ≤ stdPDF (u - w) := stdPDF_le_of_abs_le (by
    rw [abs_of_pos hw, abs_le]; constructor <;> linarith)
  have hden : 0 < 1 + 2 * w ^ 2 := by positivity
  have h1E : 2 * u * w / (1 + 2 * w ^ 2) ≤ 1 - Real.exp (-(2 * u * w)) := by
    rw [div_le_iff₀ hden]
    have ha : 2 * u * w ≤ (1 - Real.exp (-(2 * u * w))) * (1 + 2 * u * w) := by nlinarith
    have hb : (1 - Real.exp (-(2 * u * w))) * (1 + 2 * u * w) ≤
        (1 - Real.exp (-(2 * u * w))) * (1 + 2 * w ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    linarith
  rw [hE]
  have e : stdPDF (u - w) - stdPDF (u - w) * Real.exp (-(2 * u * w)) =
      stdPDF (u - w) * (1 - Real.exp (-(2 * u * w))) := by ring
  rw [e]
  have h0 : 0 ≤ 2 * u * w / (1 + 2 * w ^ 2) := by positivity
  calc 2 * w * stdPDF w / (1 + 2 * w ^ 2) * u = stdPDF w * (2 * u * w / (1 + 2 * w ^ 2)) := by
        ring
    _ ≤ stdPDF (u - w) * (1 - Real.exp (-(2 * u * w))) :=
        mul_le_mul hφ h1E h0 (stdPDF_pos _).le

/-- The two-sided power rises at least quadratically in `s = √(2J)` on `[0, w]`. -/
theorem T2_quadratic_lower {w s : ℝ} (hw : 0 < w) (hs0 : 0 ≤ s) (hsw : s ≤ w) :
    2 * w * stdPDF w / (1 + 2 * w ^ 2) * (s ^ 2 / 2) ≤ T2 w s - T2 w 0 := by
  set C := 2 * w * stdPDF w / (1 + 2 * w ^ 2) with hC
  set h : ℝ → ℝ := fun x => T2 w x - C * (x ^ 2 / 2) with hh
  have hderiv : ∀ x, HasDerivAt h (stdPDF (x - w) - stdPDF (x + w) - C * x) x := by
    intro x
    have h1 := T2_hasDerivAt w x
    have h2 : HasDerivAt (fun x : ℝ => C * (x ^ 2 / 2)) (C * x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).const_mul C
      convert this using 1; push_cast; ring
    exact h1.sub h2
  have hcont : ContinuousOn h (Icc 0 w) :=
    ((continuous_T2 w).sub (continuous_const.mul ((continuous_pow 2).div_const 2))).continuousOn
  have hmono : MonotoneOn h (Icc 0 w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w) hcont
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have := twoSided_deriv_lower hw hx.1.le hx.2.le
      linarith
  have := hmono (left_mem_Icc.mpr hw.le) ⟨hs0, hsw⟩ hs0
  simp only [hh] at this
  linarith

/-- The slope `β₂ = 2wφ(w)/(1 + 2w²)`, `w = z_{α/2}`, of the two-sided linear envelope. -/
noncomputable def beta2 (α : ℝ) : ℝ :=
  2 * zq (α / 2) * stdPDF (zq (α / 2)) / (1 + 2 * zq (α / 2) ^ 2)

/-- The threshold `J̄₂ = w²/2`, `w = z_{α/2}`. -/
noncomputable def Jbar2 (α : ℝ) : ℝ := zq (α / 2) ^ 2 / 2

theorem beta2_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < beta2 α := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  have := stdPDF_pos (zq (α / 2))
  unfold beta2; positivity

theorem Jbar2_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < Jbar2 α := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  unfold Jbar2; positivity

/-- **The linear envelope of the two-sided test:** `P_d(J) - α ≥ β₂ min{J, J̄₂}`. -/
theorem twoSided_power_envelope {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {J : ℝ} (hJ : 0 ≤ J) :
    beta2 α * min J (Jbar2 α) ≤ Pd2 α J - α := by
  set w := zq (α / 2) with hw
  have hz : 0 < w := zq_pos (by linarith) (by linarith)
  have hβ : 0 ≤ beta2 α := (beta2_pos h0 h1).le
  have hl : T2 w 0 = α := twoSided_level h0 h1
  have hsq : Real.sqrt (2 * J) ^ 2 = 2 * J := Real.sq_sqrt (by linarith)
  rw [Pd2, P2, ← hw]
  rcases le_total (Real.sqrt (2 * J)) w with hle | hge
  · have h := T2_quadratic_lower hz (Real.sqrt_nonneg _) hle
    rw [hsq] at h
    have hm := mul_le_mul_of_nonneg_left (min_le_left J (Jbar2 α)) hβ
    have e : beta2 α * J = 2 * w * stdPDF w / (1 + 2 * w ^ 2) * (2 * J / 2) := by
      rw [beta2, ← hw]; ring
    linarith
  · have h := T2_quadratic_lower hz hz.le le_rfl
    have hmono : T2 w w ≤ T2 w (Real.sqrt (2 * J)) :=
      (T2_strictMonoOn hz).monotoneOn (mem_Ici.mpr hz.le) (mem_Ici.mpr (Real.sqrt_nonneg _)) hge
    have hm := mul_le_mul_of_nonneg_left (min_le_right J (Jbar2 α)) hβ
    have e : beta2 α * Jbar2 α = 2 * w * stdPDF w / (1 + 2 * w ^ 2) * (w ^ 2 / 2) := by
      rw [beta2, Jbar2, ← hw]
    linarith

/-! ## Pinsker for the Gaussian tests -/

/-- **Pinsker for the one-sided Gaussian test:** `P_d(J) - α ≤ √(J/2)` for every `J`, from
`pinsker_envelope`, the exact size and `KL = J`. -/
theorem oneSided_pinsker {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) :
    Pd1 α J - α ≤ Real.sqrt (J / 2) := by
  rcases le_total 0 J with hJ | hJ
  · have h := pinsker_envelope (gaussianReal 0 1) (gaussianReal (Real.sqrt (2 * J)) 1)
      (measurableSet_Ioi (a := zq α)) (oneSided_size h0 h1).le (gaussian_kl J hJ).le
    rw [oneSided_power] at h
    exact h
  · have : Real.sqrt (2 * J) = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
    rw [Pd1, this]
    have h := Pd1_zero h0 h1
    rw [Pd1, mul_zero, Real.sqrt_zero] at h
    rw [h, sub_self]
    exact Real.sqrt_nonneg _


/-- **Pinsker for the two-sided Gaussian test.** -/
theorem twoSided_pinsker {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (J : ℝ) :
    Pd2 α J - α ≤ Real.sqrt (J / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos (by linarith) (by linarith)
  rcases le_total 0 J with hJ | hJ
  · have h := pinsker_envelope (gaussianReal 0 1) (gaussianReal (Real.sqrt (2 * J)) 1)
      (measurableSet_twoSided _) (twoSided_size h0 h1).le
      (gaussian_kl J hJ).le
    rw [twoSided_power h0 h1] at h
    exact h
  · have : Real.sqrt (2 * J) = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
    rw [Pd2, this]
    have h := Pd2_zero h0 h1
    rw [Pd2, mul_zero, Real.sqrt_zero] at h
    rw [h, sub_self]
    exact Real.sqrt_nonneg _

/-- **Every level-`α` test of the Gaussian shift experiment** has power at most
`α + √(J/2)`. -/
theorem gaussian_level_test_envelope {A : Set ℝ} (hA : MeasurableSet A) {α J : ℝ} (hJ : 0 ≤ J)
    (hlevel : (gaussianReal 0 1).real A ≤ α) :
    (gaussianReal (Real.sqrt (2 * J)) 1).real A - α ≤ Real.sqrt (J / 2) :=
  pinsker_envelope _ _ hA hlevel (gaussian_kl J hJ).le

/-- The paper's convexity claim: `t ↦ Φ(t - z)` is convex on `[0, z]`. -/
theorem oneSided_power_convex (z : ℝ) :
    ConvexOn ℝ (Icc 0 z) (fun t => Phi (t - z)) := by
  have hd : ∀ t, HasDerivAt (fun t => Phi (t - z)) (stdPDF (t - z)) t := fun t => by
    have h := (Phi_hasDerivAt (t - z)).comp t ((hasDerivAt_id' t).sub_const z)
    rw [mul_one] at h
    exact h
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 z)
  · exact (continuous_Phi.comp (continuous_id.sub continuous_const)).continuousOn
  · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    apply stdPDF_le_of_abs_le
    rw [abs_of_nonpos (show y - z ≤ 0 by linarith [hy.2]),
      abs_of_nonpos (show x - z ≤ 0 by linarith [hx.2])]
    linarith

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law `N(m, I)` of the observation `Y = m + Z`, `Z` standard Gaussian on `E`. -/
noncomputable def shiftedGaussian (m : E) : Measure E := (stdGaussian E).map (· + m)

instance (m : E) : IsProbabilityMeasure (shiftedGaussian m) := by
  unfold shiftedGaussian; infer_instance

/-- The projection `⟪u, Y⟫` along a unit vector `u` has law `N(⟪u, m⟫, 1)`. -/
theorem projection_law (m u : E) (hu : ‖u‖ = 1) :
    (shiftedGaussian m).map (fun y => inner ℝ u y) = gaussianReal (inner ℝ u m) 1 := by
  unfold shiftedGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun y => inner ℝ u y) ∘ (· + m) = (· + inner ℝ u m) ∘ (innerSL ℝ u) := by
    funext z; simp [inner_add_right]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu,
    gaussianReal_map_add_const]
  simp

theorem projection_reject_prob (m u : E) (hu : ‖u‖ = 1) (S : Set ℝ) (hS : MeasurableSet S) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ S} = (gaussianReal (inner ℝ u m) 1).real S := by
  rw [← projection_law m u hu, map_measureReal_apply (by fun_prop) hS]
  rfl

/-- **Exact size at every point of the null subspace `H`** (`u ∈ Hᗮ` a unit normal). -/
theorem projection_oneSided_size (H : Submodule ℝ E) {u : E} (hu : ‖u‖ = 1) (huH : u ∈ Hᗮ)
    {m : E} (hm : m ∈ H) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ Ioi (zq α)} = α := by
  rw [projection_reject_prob m u hu _ measurableSet_Ioi,
    Submodule.inner_left_of_mem_orthogonal hm huH, oneSided_size h0 h1]

/-- Power of the projection test at a mean with projection `⟪u, m⟫ = t`: `Φ(t - z_α)`. -/
theorem projection_oneSided_power {u m : E} (hu : ‖u‖ = 1) (α : ℝ) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ Ioi (zq α)} = P1 α (inner ℝ u m) := by
  rw [projection_reject_prob m u hu _ measurableSet_Ioi, oneSided_power]

/-- **Exact size of the two-sided projection test at every null point.** -/
theorem projection_twoSided_size (H : Submodule ℝ E) {u : E} (hu : ‖u‖ = 1) (huH : u ∈ Hᗮ)
    {m : E} (hm : m ∈ H) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ {x : ℝ | zq (α / 2) < |x|}} = α := by
  rw [projection_reject_prob m u hu _ (measurableSet_twoSided _),
    Submodule.inner_left_of_mem_orthogonal hm huH, twoSided_size h0 h1]

/-- Power of the two-sided projection test. -/
theorem projection_twoSided_power {u m : E} (hu : ‖u‖ = 1) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (shiftedGaussian m).real {y | inner ℝ u y ∈ {x : ℝ | zq (α / 2) < |x|}} =
      P2 α (inner ℝ u m) := by
  rw [projection_reject_prob m u hu _ (measurableSet_twoSided _),
    twoSided_power h0 h1]

end Projection


/-! ## Summary: item 1 -/

/-- **Item 1(b), collected.** For `0 < α < 1/2` the one-sided Gaussian test has exact size `α`,
power `P_d(J)` at divergence `J = KL = t²/2`, and `P_d` is continuous, equals `α` at `0`, is
unbiased and monotone, satisfies Pinsker, and satisfies the power envelope with
`β = √2 φ(z_α)` and `J̄ = z_α²/2`. -/
theorem item1_oneSided {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    (gaussianReal 0 1).real (Ioi (zq α)) = α ∧
    (∀ J, 0 ≤ J → (gaussianReal (Real.sqrt (2 * J)) 1).real (Ioi (zq α)) = Pd1 α J ∧
      klDiv (gaussianReal (Real.sqrt (2 * J)) 1) (gaussianReal 0 1) = ENNReal.ofReal J) ∧
    Continuous (Pd1 α) ∧ Pd1 α 0 = α ∧ (∀ J, α ≤ Pd1 α J) ∧ Monotone (Pd1 α) ∧
    (∀ J, Pd1 α J - α ≤ Real.sqrt (J / 2)) ∧
    (∀ J, Real.sqrt 2 * stdPDF (zq α) * min (Real.sqrt J) (Real.sqrt (zq α ^ 2 / 2)) ≤
      Pd1 α J - α) :=
  ⟨oneSided_size h0 (by linarith), fun J hJ => ⟨oneSided_power α _, gaussian_kl J hJ⟩,
    continuous_Pd1 α, Pd1_zero h0 (by linarith), Pd1_ge h0 (by linarith), Pd1_mono α,
    oneSided_pinsker h0 (by linarith), oneSided_power_envelope h0 h1⟩

/-- **Item 1(c), collected.** For `0 < α < 1` the two-sided Gaussian test has exact size `α`,
power `P_d(J)`, and `P_d` is continuous, equals `α` at `0`, is unbiased and monotone, satisfies
Pinsker and the linear envelope `P_d(J) - α ≥ β₂ min{J, J̄₂}` with `β₂, J̄₂ > 0`. -/
theorem item1_twoSided {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (gaussianReal 0 1).real {x : ℝ | zq (α / 2) < |x|} = α ∧
    (∀ J, (gaussianReal (Real.sqrt (2 * J)) 1).real {x : ℝ | zq (α / 2) < |x|} = Pd2 α J) ∧
    Continuous (Pd2 α) ∧ Pd2 α 0 = α ∧ (∀ J, α ≤ Pd2 α J) ∧ Monotone (Pd2 α) ∧
    (∀ J, Pd2 α J - α ≤ Real.sqrt (J / 2)) ∧
    0 < beta2 α ∧ 0 < Jbar2 α ∧ (∀ J, 0 ≤ J → beta2 α * min J (Jbar2 α) ≤ Pd2 α J - α) :=
  ⟨twoSided_size h0 h1, fun _ => twoSided_power h0 h1 _, continuous_Pd2 α, Pd2_zero h0 h1,
    Pd2_ge h0 h1, Pd2_mono h0 h1, twoSided_pinsker h0 h1, beta2_pos h0 h1, Jbar2_pos h0 h1,
    fun _ hJ => twoSided_power_envelope h0 h1 hJ⟩

end Paper1Revision54
