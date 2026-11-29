import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Paper 1 finite-record and policy proof steps

The covariance bound takes the Wick covariance identity as input. The probability
assembly takes moment bounds as input. Neither theorem assumes a coefficient-error
or joint failure-probability bound. The Gaussian process and stationary Whittle
limit are separate obligations.
-/

open scoped BigOperators ENNReal ProbabilityTheory RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Paper1Revision23

/-- Each shifted lag occurs at most once in a row of a finite Toeplitz array. -/
theorem toeplitz_row_sq_le_tsum (T : ℕ) (γ : ℤ → ℝ)
    (hs : Summable fun k : ℤ => (γ k) ^ 2) (s a : ℤ) :
    ∑ t : Fin T, (γ ((t.val : ℤ) - s + a)) ^ 2 ≤ ∑' k : ℤ, (γ k) ^ 2 := by
  let lag : Fin T → ℤ := fun t => (t.val : ℤ) - s + a
  have hlag : Function.Injective lag := by
    intro x y h
    apply Fin.ext
    change (x.val : ℤ) - s + a = (y.val : ℤ) - s + a at h
    omega
  calc
    _ = ∑ k ∈ Finset.univ.image lag, (γ k) ^ 2 := by
      rw [Finset.sum_image (fun i _ j _ hij => hlag hij)]
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => sq_nonneg _)

/-- A product of shifted covariance rows is bounded by the squared covariance sum. -/
theorem toeplitz_cross_row_le (T : ℕ) (γ : ℤ → ℝ)
    (hs : Summable fun k : ℤ => (γ k) ^ 2) (s a b : ℤ) :
    ∑ t : Fin T, γ ((t.val : ℤ) - s + a) * γ ((t.val : ℤ) - s + b) ≤
      ∑' k : ℤ, (γ k) ^ 2 := by
  have ha := toeplitz_row_sq_le_tsum T γ hs s a
  have hb := toeplitz_row_sq_le_tsum T γ hs s b
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T)))
    (fun (t : Fin T) _ => show
      2 * (γ ((t.val : ℤ) - s + a) * γ ((t.val : ℤ) - s + b)) ≤
        (γ ((t.val : ℤ) - s + a)) ^ 2 + (γ ((t.val : ℤ) - s + b)) ^ 2 by
      nlinarith [sq_nonneg (γ ((t.val : ℤ) - s + a) - γ ((t.val : ℤ) - s + b))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- The variance estimate in 6.2(a) after substituting the two Wick pairings. -/
theorem sample_covariance_variance_le (T : ℕ) (hT : 0 < T) (γ : ℤ → ℝ)
    (hs : Summable fun k : ℤ => (γ k) ^ 2) (a b c d : ℤ) (v : ℝ)
    (wick :
      v = (∑ s : Fin T, ∑ t : Fin T,
        (γ ((t.val : ℤ) - s.val + a) * γ ((t.val : ℤ) - s.val + b) +
         γ ((t.val : ℤ) - s.val + c) * γ ((t.val : ℤ) - s.val + d))) / (T : ℝ) ^ 2) :
    v ≤ 2 * (∑' k : ℤ, (γ k) ^ 2) / T := by
  let B := ∑' k : ℤ, (γ k) ^ 2
  have h : (∑ s : Fin T, ∑ t : Fin T,
        (γ ((t.val : ℤ) - s.val + a) * γ ((t.val : ℤ) - s.val + b) +
         γ ((t.val : ℤ) - s.val + c) * γ ((t.val : ℤ) - s.val + d))) ≤
      (T : ℝ) * (2 * B) := by
    calc
      _ ≤ ∑ _ : Fin T, 2 * B := Finset.sum_le_sum fun s _ => by
        rw [Finset.sum_add_distrib]
        change _ ≤ 2 * B
        linarith [toeplitz_cross_row_le T γ hs s.val a b,
          toeplitz_cross_row_le T γ hs s.val c d]
      _ = _ := by simp
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [wick]
  calc
    _ ≤ ((T : ℝ) * (2 * B)) / (T : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by change _ = 2 * B / _; field_simp

/-- Bound a bad event for a nonnegative statistic using its first moment. -/
theorem bad_event_le_mean_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → ℝ) (hZ : Integrable Z μ)
    (hn : ∀ x, 0 ≤ Z x) {c : ℝ} (hc : 0 < c) :
    μ {x | c ≤ Z x} ≤ ENNReal.ofReal ((∫ x, Z x ∂μ) / c) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hn) hZ c
  have h' : (μ {x | c ≤ Z x}).toReal ≤ (∫ x, Z x ∂μ) / c := by
    apply (le_div_iff₀ hc).2
    simpa only [measureReal_def, mul_comm] using h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal h'

/-- Aggregate entrywise second moments into the expected squared Frobenius error. -/
theorem frobenius_error_mean_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (entry : I → I → Ω → ℝ) (v : ℝ)
    (hInt : ∀ i j, Integrable (fun x => (entry i j x) ^ 2) μ)
    (hVar : ∀ i j, (∫ x, (entry i j x) ^ 2 ∂μ) ≤ v) :
    (∫ x, ∑ i, ∑ j, (entry i j x) ^ 2 ∂μ) ≤ (Fintype.card I : ℝ) ^ 2 * v := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, v := Finset.sum_le_sum fun i _ => by
      rw [integral_finsetSum _ (fun j _ => hInt i j)]
      exact Finset.sum_le_sum fun j _ => hVar i j
    _ = _ := by simp [pow_two, mul_assoc]

/-- Plug the passive-regression moment bound into the exact Gram threshold in 6.2. -/
theorem gram_bad_event_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → ℝ)
    (hG : Integrable G μ) (hGn : ∀ x, 0 ≤ G x)
    (L m T β σsq : ℝ) (hm : 0 < m) (hT : 0 < T) (hβ : 0 < β) (hσ : 0 < σsq)
    (hMean : (∫ x, G x ∂μ) ≤ (2 * L ^ 2 * σsq ^ 2) / (m ^ 4 * T))
    (hSample : 128 * L ^ 2 / (m ^ 4 * β) ≤ T) :
    μ {x | (σsq / 8) ^ 2 ≤ G x} ≤ ENNReal.ofReal β := by
  have hdenom : 0 < m ^ 4 * T := by positivity
  have hthreshold : 0 < (σsq / 8) ^ 2 := by positivity
  refine (bad_event_le_mean_div μ G hG hGn hthreshold).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ hthreshold).2
  refine hMean.trans ((div_le_iff₀ hdenom).2 ?_)
  have hsize := (div_le_iff₀ (show 0 < m ^ 4 * β by positivity)).1 hSample
  have hscaled := mul_le_mul_of_nonneg_right hsize (sq_nonneg (σsq / 8))
  nlinarith only [hscaled]

/-- Part 6.2's three bad events, with two second-moment bounds and one first-moment bound. -/
theorem passive_three_event_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G U R : Ω → ℝ) (hG : Integrable G μ)
    (hU : Integrable U μ) (hR : Integrable R μ)
    (hGn : ∀ x, 0 ≤ G x) (hUn : ∀ x, 0 ≤ U x) (hRn : ∀ x, 0 ≤ R x)
    (g u r β : ℝ) (hg : 0 < g) (hu : 0 < u) (hr : 0 < r) (hβ : 0 ≤ β)
    (hGm : (∫ x, G x ∂μ) ≤ β * g)
    (hUm : (∫ x, U x ∂μ) ≤ β * u)
    (hRm : (∫ x, R x ∂μ) ≤ β * r) :
    μ {x | g ≤ G x ∨ u ≤ U x ∨ r ≤ R x} ≤ ENNReal.ofReal (3 * β) := by
  have h1 := (bad_event_le_mean_div μ G hG hGn hg).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hg).mpr hGm))
  have h2 := (bad_event_le_mean_div μ U hU hUn hu).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hu).mpr hUm))
  have h3 := (bad_event_le_mean_div μ R hR hRn hr).trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr).mpr hRm))
  change μ ({x | g ≤ G x} ∪ ({x | u ≤ U x} ∪ {x | r ≤ R x})) ≤ _
  calc
    _ ≤ μ {x | g ≤ G x} + μ ({x | u ≤ U x} ∪ {x | r ≤ R x}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal β + (ENNReal.ofReal β + ENNReal.ofReal β) :=
      add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2 h3))
    _ = _ := by rw [← ENNReal.ofReal_add hβ hβ, ← ENNReal.ofReal_add hβ (by positivity)]; congr 1; ring


/-- The deterministic normal-equation step of 6.2, with a perturbed Gram form. -/
theorem normal_equation_error_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e b h U R : E) (m r : ℝ) (hmr : r < m)
    (hm : m * ‖e‖ ^ 2 ≤ ⟪b, e⟫) (hh : ‖h‖ ≤ r * ‖e‖)
    (heq : b + h = U + R) : ‖e‖ ≤ (‖U‖ + ‖R‖) / (m - r) := by
  have hd := sub_pos.mpr hmr
  by_cases hz : e = 0
  · subst e
    simp only [norm_zero]
    positivity
  have hn := norm_pos_iff.mpr hz
  have hl : -(r * ‖e‖ ^ 2) ≤ ⟪h, e⟫ := by
    have h₁ := abs_real_inner_le_norm h e
    have h₂ := mul_le_mul_of_nonneg_right hh hn.le
    nlinarith [neg_abs_le ⟪h, e⟫]
  have hc : (m - r) * ‖e‖ ^ 2 ≤ ⟪U + R, e⟫ := by
    rw [← heq, inner_add_left]
    nlinarith
  have hmajor := (real_inner_le_norm (U + R) e).trans
    (mul_le_mul_of_nonneg_right (norm_add_le U R) hn.le)
  apply (le_div_iff₀ hd).2
  apply le_of_mul_le_mul_right _ hn
  nlinarith [hc.trans hmajor]

/-- The coefficient-error radius in 6.2 on the event controlling Gram, score and tail. -/
theorem passive_coefficient_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e b h U R : E) (σsq m T β L ρ : ℝ) (hσ : 0 < σsq) (hm : 0 < m)
    (hT : 0 < T) (hβ : 0 < β)
    (hGram : (σsq / 4) * ‖e‖ ^ 2 ≤ ⟪b, e⟫)
    (hPerturbation : ‖h‖ ≤ (σsq / 8) * ‖e‖)
    (hScore : ‖U‖ ≤ σsq * (Real.sqrt L / (m * Real.sqrt (T * β))))
    (hTail : ‖R‖ ≤ σsq * (Real.sqrt L * ρ / (m ^ 2 * β)))
    (heq : b + h = U + R) :
    ‖e‖ ≤ 8 * Real.sqrt L * (1 / (m * Real.sqrt (T * β)) + ρ / (m ^ 2 * β)) := by
  have hgap : σsq / 8 < σsq / 4 := by linarith
  have hsum := add_le_add hScore hTail
  have hbase := normal_equation_error_le e b h U R _ _ hgap hGram hPerturbation heq
  refine hbase.trans ((div_le_div_of_nonneg_right hsum (sub_nonneg.mpr hgap.le)).trans_eq ?_)
  have hdenom : 0 < m * Real.sqrt (T * β) := by positivity
  have htailDenom : 0 < m ^ 2 * β := by positivity
  field_simp
  ring

/-- A radius smaller than half the separation converts estimation to a two-point test. -/
theorem two_point_estimation_reduction {E : Type*} [PseudoMetricSpace E]
    (θ₀ θ₁ estimate : E) (r : ℝ) (hsep : 2 * r < dist θ₀ θ₁) :
    (dist estimate θ₀ ≤ r → dist estimate θ₀ < dist estimate θ₁) ∧
    (dist estimate θ₁ ≤ r → dist estimate θ₁ < dist estimate θ₀) := by
  have htriangle : dist θ₀ θ₁ ≤ dist estimate θ₀ + dist estimate θ₁ := by
    rw [dist_comm estimate θ₀]
    exact dist_triangle θ₀ estimate θ₁
  constructor <;> intro hr <;> linarith

/-- The two-sample probability step of 7.5 allows dependence between both records. -/
theorem pilot_joint_failure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (before pilot : Set Ω) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hb : μ before ≤ ENNReal.ofReal α) (hp : μ pilot ≤ ENNReal.ofReal β) :
    μ (before ∪ pilot) ≤ ENNReal.ofReal (α + β) := by
  rw [ENNReal.ofReal_add hα hβ]
  exact (measure_union_le _ _).trans (add_le_add hb hp)

/-- The scalar Gaussian covariance-KL comparison used in 7.4(ii).
A spectral floor on the relative covariance eigenvalues bounds the total remainder. -/
theorem gaussian_covariance_log_remainder_le (δ : ℝ) (hδ : 0 < δ)
    {ι : Type*} [Fintype ι] (eigenvalue : ι → ℝ) (heigenvalue : ∀ i, δ ≤ eigenvalue i) :
    ∑ i, (eigenvalue i - 1 - Real.log (eigenvalue i)) ≤ (∑ i, (eigenvalue i - 1) ^ 2) / δ := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := hδ.trans_le (heigenvalue i)
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  calc
    _ ≤ (eigenvalue i - 1) ^ 2 / eigenvalue i := by
      rw [le_div_iff₀ hx]
      have hi : (eigenvalue i)⁻¹ * eigenvalue i = 1 := inv_mul_cancel₀ (ne_of_gt hx)
      nlinarith [mul_le_mul_of_nonneg_right h hx.le]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hδ (heigenvalue i)

/-- Lipschitz control of division on a positive denominator margin (7.3(iv)). -/
theorem stable_ratio_error (x y a b m : ℝ) (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) :
    |x / a - y / b| ≤ |x - y| / m + |y| * |b - a| / m ^ 2 := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have hd : m ^ 2 ≤ a * b := by simpa [pow_two] using mul_le_mul ha hb hm.le ha'.le
  have hrew : x / a - y / b = (x - y) / a + y * (b - a) / (a * b) := by
    field_simp
    ring
  rw [hrew]
  calc
    _ ≤ |(x - y) / a| + |y * (b - a) / (a * b)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos ha', abs_of_pos (mul_pos ha' hb')]
      exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hm ha)
        (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (sq_pos_of_pos hm) hd)

/-- The simultaneous best-response contradiction in 7.7(iii). Both players'
deviations are derived from explicit payoff comparisons. -/
theorem monitoring_no_pure_equilibrium {Monitor Trader : Type*}
    (super trader : Monitor → Trader → ℝ) (off on : Monitor) (far : Trader)
    (htrader : ∀ d, d ≠ far → trader off d < trader off far)
    (hoff : super off far < super on far)
    (hon : ∀ a d, a ≠ off → (∀ e, trader a e ≤ trader a d) → super a d < super off d) :
    ¬ ∃ a d, (∀ b, super b d ≤ super a d) ∧ (∀ e, trader a e ≤ trader a d) := by
  rintro ⟨a, d, hs, ht⟩
  by_cases ha : a = off
  · subst a
    have hd : d = far := by
      by_contra hne
      exact (not_lt_of_ge (ht far)) (htrader d hne)
    subst d
    exact (not_lt_of_ge (hs on)) hoff
  · exact (not_lt_of_ge (hs off)) (hon a d ha ht)

end Paper1Revision23
