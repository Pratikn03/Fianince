import PublicationRevision95h12
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Paper 1, Revision 95H, part 13: why the persistence must be known

The conditions of Proposition S20.1 also mention memories in `[r_min, r̄]` with `r_min > 0` "when `(a, κ)` are
estimated jointly". When `a` is unknown, the first coefficient `a + κ ∑ w_i` does not give `κ ∑ w_i`, so only the
coefficients `κ ∑ w_i r_i^m` with `m ≥ 1` are available, and the criterion of Proposition S10.2 asks for a
square-summable series without a constant term.

* `no_series_without_constant`: the incidence of a charge `ν > 0` has no such series on any interval `[r_min, r̄]`.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology

namespace Paper1Revision95H

/-- A power series with bounded coefficients that vanishes on an interval inside `(0, 1)` has constant term zero. -/
theorem constant_term_zero {d : ℕ → ℝ} {K p q : ℝ} (hd : ∀ m, |d m| ≤ K) (h0 : 0 < p) (hpq : p < q) (hq : q < 1)
    (hz : ∀ r ∈ Icc p q, ∑' m, d m*r^m = 0) : d 0 = 0 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hd 0)
  set s := (1+q)/2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hqs : q < s := by rw [hs]; linarith
  let F : ℂ → ℂ := fun z => ∑' m, (d m:ℂ)*z^m
  have hF : DifferentiableOn ℂ F (Metric.ball 0 s) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun m => K*s^m)
      ((summable_geometric_of_lt_one hs0.le hs1).mul_left K) (fun m => by fun_prop) Metric.isOpen_ball fun m z hz => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact mul_le_mul (hd m) (pow_le_pow_left₀ (norm_nonneg _) hz.le m) (by positivity) hK
  have hreal (r : ℝ) (hr : r ∈ Icc p q) : F r = 0 := by
    have h1 : F r = ((∑' m, d m*r^m : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun m => by push_cast; rfl
    rw [h1, hz r hr]; simp
  have hp : (p:ℂ) ∈ Metric.ball (0:ℂ) s := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg h0.le]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (p:ℂ), F z = 0 := by
    have hlim : Tendsto (fun n : ℕ => ((p+(q-p)*(1/((n:ℝ)+1)) : ℝ):ℂ)) atTop (𝓝[≠] (p:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h3 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (q-p)).const_add p
        rw [mul_zero, add_zero] at h3
        exact (Complex.continuous_ofReal.tendsto p).comp h3
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        have : 0 < (q-p)*(1/((n:ℝ)+1)) := mul_pos (by linarith) (by positivity)
        intro h'; linarith
    refine hlim.frequently (Eventually.frequently (Eventually.of_forall fun n => hreal _ ⟨?_, ?_⟩))
    · have : 0 ≤ (q-p)*(1/((n:ℝ)+1)) := mul_nonneg (by linarith) (by positivity)
      linarith
    · have h3 : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have : (q-p)*(1/((n:ℝ)+1)) ≤ (q-p)*1 := mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
  have hzero := (hF.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℂ) s).isPreconnected hp hfreq
  have h1 : F 0 = 0 := hzero (Metric.mem_ball_self hs0)
  have h2 : F 0 = (d 0:ℂ) := by
    simp only [F]
    rw [tsum_eq_single 0 fun m hm => by rw [zero_pow hm, mul_zero]]
    simp
  rw [h2] at h1
  exact_mod_cast h1

/-- **No series without a constant term.** For a charge `0 < ν ≤ ν̄` and reference prices of the class, the incidence
`(1 - q¹/q⁰)/(1 - r)` of the charge does not agree on any interval `[r_min, r̄]`, `0 < r_min < r̄ < 1`, with a power
series whose coefficients are square-summable and whose constant term is zero. -/
theorem no_series_without_constant {Γ ρ f₀ b : ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) :
    ∃ νbar > 0, ∀ ν : ℝ, 0 < ν → ν ≤ νbar → ∀ γ, RefLaw Γ ρ f₀ γ → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (x : ℤ → Ω → ℝ) (y : ℝ → ℤ → Ω → ℝ) (β pers p q : ℝ), IsRef P x γ → β ≠ 0 → 0 < p → p <
          q → q < 1 →
      (∀ r ∈ Icc p q, IsSignal P x r (y r)) → ¬ ∃ c : ℕ → ℝ, c 0 = 0 ∧ (Summable fun m => (c m)^2) ∧
        ∀ r ∈ Icc p q, HasSum (fun m => c m*r^m) ((1-scaleRatio P β b pers 0 ν 1 (y r))/(1-r)) := by
  obtain ⟨μ₀, hμ₀, L, hL, Cc, hCc, hinc⟩ := incidence_l1 hΓ hρ0 hρ1 hf hb 1
  refine ⟨μ₀, hμ₀, fun ν hν hν1 γ hγ => ?_⟩
  obtain ⟨hD, -, hnum⟩ := hinc γ hγ (ν/(1:ℕ)) (by positivity) (by simpa using hν1)
  set cc := fitted (1*ν/(1:ℕ)) (-(1*0)) b (ν/(1:ℕ)) 1 γ with hcc
  have hcS : AbsSum cc := absSum_of_pn (hnum _ _)
  intro Ω _ P _ x y β pers p q hx hβ hp hpq hq hy
  rintro ⟨c, hc0, hc2, hc⟩
  -- both series have bounded coefficients
  obtain ⟨K, hK⟩ : ∃ K, ∀ m, |coeff m cc-c m| ≤ K := by
    refine ⟨(∑' m, |coeff m cc|)+(1+∑' m, (c m)^2), fun m => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
    · exact hcS.le_tsum m fun _ _ => abs_nonneg _
    · have h1 := hc2.le_tsum m fun _ _ => sq_nonneg _
      have h2 : |c m| ≤ 1+(c m)^2 := by rw [← sq_abs (c m)]; nlinarith [sq_nonneg (|c m|-1), abs_nonneg (c m)]
      linarith
  have hzero := constant_term_zero (d := fun m => coeff m cc-c m) hK hp hpq hq fun r hr => by
    have hr0 : 0 ≤ r := hp.le.trans hr.1
    have hr1 : r < 1 := hr.2.trans_lt hq
    have h1 := desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := 0) (ν := ν) hΓ hρ0 hρ1 hf hγ hx (hy r hr) one_pos
        hβ hb
      le_rfl hν.le hr0 hr1
    simp only [avgPersist_one, sub_self, zero_div, zero_add] at h1
    have h2 := (hcS.summable hr0 hr1.le).of_norm.hasSum
    have h3 := hc r hr
    rw [h1 hD hcS] at h3
    have h4 := h2.sub h3
    have e : (fun m => coeff m cc*r^m-c m*r^m) = fun m => (coeff m cc-c m)*r^m := by funext m; ring
    rw [e] at h4
    rw [h4.tsum_eq]; exact sub_self _
  simp only [hc0, sub_zero] at hzero
  -- the constant term of the incidence is positive
  have hB : 0 < γ 0-γ 1 := by
    have h1 := hγ.floor 2 fun m => if m = 0 then 1 else -1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    have l00 : lagDist 0 0 = 0 := rfl
    have l01 : lagDist 0 1 = 1 := rfl
    have l10 : lagDist 1 0 = 1 := rfl
    have l11 : lagDist 1 1 = 0 := rfl
    rw [l00, l01, l10, l11] at h1
    norm_num at h1
    linarith
  have hprod : cc*den b (ν/(1:ℕ)) 1 γ = num (1*ν/(1:ℕ)) (-(1*0)) 1 γ := by
    rw [hcc]; unfold fitted; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  have h5 := congrArg constantCoeff hprod
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, hzero, zero_mul] at h5
  have h6 : constantCoeff (num (1*ν/(1:ℕ)) (-(1*0)) 1 γ) = ν*(2*(γ 0-γ 1)) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold num serC
    simp [coeff_C_mul, lagDist]
  rw [h6] at h5
  have : 0 < ν*(2*(γ 0-γ 1)) := by positivity
  linarith

end Paper1Revision95H
