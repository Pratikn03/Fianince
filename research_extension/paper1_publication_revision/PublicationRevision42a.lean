import Mathlib

/-!
# Revision 42a: the standard normal law, its distribution function and quantiles

Infrastructure for the Gaussian power functions of Proposition `prop:endogenous_supervisor`
(Paper 1, online supplement, Section `app:paradox`).  Mathlib has the Gaussian measure
`gaussianReal` and its density `gaussianPDFReal` but no named normal CDF or quantile; both are
built here from the actual measure `gaussianReal 0 1`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace Paper1Revision42

/-- The standard normal density `φ`. -/
noncomputable def stdPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal distribution function `Φ`, the CDF of the actual measure `N(0,1)`. -/
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem stdPDF_eq (x : ℝ) : stdPDF x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  simp [stdPDF, gaussianPDFReal_def]
  ring

theorem stdPDF_pos (x : ℝ) : 0 < stdPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem stdPDF_neg (x : ℝ) : stdPDF (-x) = stdPDF x := by
  rw [stdPDF_eq, stdPDF_eq, neg_sq]

theorem continuous_stdPDF : Continuous stdPDF := by
  have : stdPDF = fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := funext stdPDF_eq
  rw [this]
  fun_prop

theorem integrable_stdPDF : Integrable stdPDF := integrable_gaussianPDFReal 0 1

theorem integral_stdPDF : ∫ x, stdPDF x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem one_le_sqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

theorem stdPDF_le_one (x : ℝ) : stdPDF x ≤ 1 := by
  rw [stdPDF_eq, div_le_one (by positivity)]
  have : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  linarith [one_le_sqrt_two_pi]

/-- `φ` decreases in `|x|`. -/
theorem stdPDF_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : stdPDF y ≤ stdPDF x := by
  rw [stdPDF_eq, stdPDF_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr h
  linarith

/-- `φ` decreases strictly in `|x|`. -/
theorem stdPDF_lt_of_abs_lt {x y : ℝ} (h : |x| < |y|) : stdPDF y < stdPDF x := by
  rw [stdPDF_eq, stdPDF_eq]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply Real.exp_lt_exp.mpr
  have : x ^ 2 < y ^ 2 := sq_lt_sq.mpr h
  linarith

theorem stdPDF_hasDerivAt (x : ℝ) : HasDerivAt stdPDF (-x * stdPDF x) x := by
  have hf : stdPDF = fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := funext stdPDF_eq
  rw [hf]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    push_cast
    ring
  have h2 := (h1.exp).div_const (Real.sqrt (2 * Real.pi))
  convert h2 using 1
  ring

/-- Derivative of `φ'`, i.e. `φ''(x) = (x² - 1) φ(x)`. -/
theorem stdPDF_deriv_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y => -y * stdPDF y) ((x ^ 2 - 1) * stdPDF x) x := by
  have h := ((hasDerivAt_id' x).neg).mul (stdPDF_hasDerivAt x)
  convert h using 1
  simp only [Pi.neg_apply]
  ring

theorem abs_le_exp_half_sq (x : ℝ) : |x| ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := Real.add_one_le_exp (x ^ 2 / 2)
  have h2 : |x| ≤ x ^ 2 / 2 + 1 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
  linarith

theorem abs_sq_sub_one_le_exp (x : ℝ) : |x ^ 2 - 1| ≤ Real.exp (x ^ 2 / 2) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg (x ^ 2 - 2)]

theorem abs_mul_stdPDF_le_one (x : ℝ) : |-x * stdPDF x| ≤ 1 := by
  rw [stdPDF_eq, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < Real.sqrt (2 * Real.pi))]
  have he : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hb : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (abs_le_exp_half_sq x) (Real.exp_pos (-x ^ 2 / 2)).le
    nlinarith [abs_nonneg x]
  rw [mul_div_assoc', div_le_one (by positivity)]
  linarith [one_le_sqrt_two_pi]

theorem abs_second_stdPDF_le_one (x : ℝ) : |(x ^ 2 - 1) * stdPDF x| ≤ 1 := by
  rw [stdPDF_eq, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < Real.sqrt (2 * Real.pi))]
  have he : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hb : |x ^ 2 - 1| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (abs_sq_sub_one_le_exp x) (Real.exp_pos (-x ^ 2 / 2)).le
    nlinarith [abs_nonneg (x ^ 2 - 1)]
  rw [mul_div_assoc', div_le_one (by positivity)]
  linarith [one_le_sqrt_two_pi]

/-- A derivative bound gives a global Lipschitz bound. -/
theorem abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C) (x y : ℝ) :
    |f y - f x| ≤ C * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := univ)
    (x := x) (y := y) (C := C) (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hb z)
    convex_univ (mem_univ x) (mem_univ y)
  simpa [Real.norm_eq_abs] using this

theorem stdPDF_lipschitz (x y : ℝ) : |stdPDF y - stdPDF x| ≤ |y - x| := by
  simpa using abs_sub_le_of_deriv_bound stdPDF_hasDerivAt abs_mul_stdPDF_le_one x y

theorem stdPDF_deriv_lipschitz (x y : ℝ) :
    |(-y * stdPDF y) - (-x * stdPDF x)| ≤ |y - x| := by
  simpa using abs_sub_le_of_deriv_bound stdPDF_deriv_hasDerivAt abs_second_stdPDF_le_one x y

/-! ## The distribution function -/

theorem Phi_eq_integral (x : ℝ) : Phi x = ∫ t in Iic x, stdPDF t := by
  rw [Phi, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun t _ => (stdPDF_pos t).le

theorem Phi_sub (a b : ℝ) : Phi b - Phi a = ∫ t in a..b, stdPDF t := by
  rw [Phi_eq_integral, Phi_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_stdPDF.integrableOn
    integrable_stdPDF.integrableOn

theorem Phi_hasDerivAt (x : ℝ) : HasDerivAt Phi (stdPDF x) x := by
  have hfun : Phi = fun u => Phi 0 + ∫ t in (0 : ℝ)..u, stdPDF t := by
    funext u
    rw [← Phi_sub 0 u]
    ring
  rw [hfun]
  exact ((continuous_stdPDF.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (Phi_hasDerivAt x).continuousAt

theorem Phi_strictMono : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by rw [(Phi_hasDerivAt x).deriv]; exact stdPDF_pos x

theorem Phi_nonneg (x : ℝ) : 0 ≤ Phi x := cdf_nonneg _ x

theorem Phi_le_one (x : ℝ) : Phi x ≤ 1 := cdf_le_one _ x

theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _

theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have hsym : (∫ t in Iic (-x), stdPDF t) = ∫ t in Ioi x, stdPDF t := by
    have h := integral_comp_neg_Ioi x stdPDF
    simp_rw [stdPDF_neg] at h
    exact h.symm
  have htot := intervalIntegral.integral_Iic_add_Ioi (b := x) (μ := volume)
    integrable_stdPDF.integrableOn integrable_stdPDF.integrableOn
  rw [integral_stdPDF] at htot
  rw [Phi_eq_integral, Phi_eq_integral, hsym]
  linarith

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this
  linarith

/-- `Φ` is `1`-Lipschitz. -/
theorem Phi_lipschitz (x y : ℝ) : |Phi y - Phi x| ≤ |y - x| := by
  have h := abs_sub_le_of_deriv_bound Phi_hasDerivAt
    (fun z => by rw [abs_of_pos (stdPDF_pos z)]; exact stdPDF_le_one z) x y
  simpa using h

/-! ## Quantiles -/

theorem exists_Phi_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ x, Phi x = p := by
  obtain ⟨a, ha⟩ := (tendsto_Phi_atBot.eventually (gt_mem_nhds hp0)).exists
  obtain ⟨b, hb⟩ := (tendsto_Phi_atTop.eventually (lt_mem_nhds hp1)).exists
  exact intermediate_value_univ a b continuous_Phi ⟨ha.le, hb.le⟩

/-- The upper-`α` normal quantile `z_α = Φ⁻¹(1 - α)`. -/
noncomputable def zq (α : ℝ) : ℝ :=
  Classical.epsilon fun x => Phi x = 1 - α

theorem Phi_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Phi (zq α) = 1 - α := by
  have h : ∃ x, Phi x = 1 - α := exists_Phi_eq (by linarith) (by linarith)
  exact Classical.epsilon_spec h

/-- `Φ(-z_α) = α`. -/
theorem Phi_neg_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Phi (-zq α) = α := by
  rw [Phi_neg, Phi_zq h0 h1]; ring

theorem zq_antitone {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) : zq β ≤ zq α := by
  apply Phi_strictMono.le_iff_le.mp
  rw [Phi_zq (by linarith) hβ, Phi_zq hα (by linarith)]
  linarith

theorem zq_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) : 0 < zq α := by
  apply Phi_strictMono.lt_iff_lt.mp
  rw [Phi_zq h0 (by linarith), Phi_zero]
  linarith

end Paper1Revision42
