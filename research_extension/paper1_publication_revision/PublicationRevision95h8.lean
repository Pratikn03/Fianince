import PublicationRevision95h7

/-!
# Paper 1, Revision 95H, part 8: the rate from one passive record, under the law of the record

* `loop_class`: uniform bounds for the closed loops of the class: margins, decay of the impulse response and of the
  covariances, covariance matrices bounded below.
* `passiveEstimate`: the estimator: least squares of `x_t - a x_{t-1}` on `sieve n` own lags, multiplied by the
  incidence series of the sample covariances, and clipped.
* `passive_law_rate`: for every `δ` there is one constant `C` such that the error exceeds `C/√n` with probability at
  most `δ`, for every `n ≥ 1` and every economy of the class.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision40 Paper1Revision40a Paper1Revision40b Paper1Revision40c Paper1Revision30 Paper1Revision31
    Paper1Revision33
  Paper1Revision41 Paper1Revision86

/-- The class of closed loops: nonnegative persistence and weights, impact `κ > 0`, memories in `[0, r̄]`, budget at
most `S̄`. -/
structure LoopClass {ι : Type*} (Sb rb : ℝ) (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) : Prop where
  a0 : 0 ≤ a
  κ0 : 0 < κ
  w0 : ∀ i ∈ s, 0 ≤ w i
  mem : ∀ i ∈ s, r i ∈ Icc 0 rb
  budget : a+κ*∑ i ∈ s, w i/(1-r i) ≤ Sb

/-- The coefficients that the incidence series multiplies: `θ_m = κ ∑ w_i r_i^m`. -/
noncomputable def loopTheta {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (κ : ℝ) (m : ℕ) : ℝ := κ*kernelTap s w r m

section Class

variable {ι : Type*} {Sb rb : ℝ} {s : Finset ι} {w r : ι → ℝ} {a κ : ℝ}

theorem LoopClass.weight_bound (h : LoopClass Sb rb s w r a κ) (hrb1 : rb < 1) :
    0 ≤ ∑ i ∈ s, w i ∧ a+κ*∑ i ∈ s, w i ≤ Sb := by
  have h1 : ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i/(1-r i) := Finset.sum_le_sum fun i hi => by
    have hr := h.mem i hi
    rw [le_div_iff₀ (by linarith [hr.2])]
    nlinarith [h.w0 i hi, hr.1, mul_nonneg (h.w0 i hi) hr.1]
  exact ⟨Finset.sum_nonneg h.w0, by linarith [h.budget, mul_le_mul_of_nonneg_left h1 h.κ0.le]⟩

theorem LoopClass.theta_bound (h : LoopClass Sb rb s w r a κ) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1) (m : ℕ) :
    0 ≤ loopTheta s w r κ m ∧ loopTheta s w r κ m ≤ Sb*rb^m := by
  obtain ⟨h3, h2⟩ := h.weight_bound hrb1
  refine ⟨mul_nonneg h.κ0.le (Finset.sum_nonneg fun i hi => mul_nonneg (h.w0 i hi) (pow_nonneg (h.mem i hi).1 m)), ?_⟩
  have h4 := kernel_tap_le s w r rb (∑ i ∈ s, w i) hrb0 h.w0 h.mem le_rfl m
  calc loopTheta s w r κ m ≤ κ*((∑ i ∈ s, w i)*rb^m) := mul_le_mul_of_nonneg_left h4 h.κ0.le
    _ = κ*(∑ i ∈ s, w i)*rb^m := by ring
    _ ≤ Sb*rb^m := mul_le_mul_of_nonneg_right (by linarith [h.a0]) (pow_nonneg hrb0 m)

theorem passiveAR_eq (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (j : ℕ) :
    passiveAR s w r a κ j = (if j = 0 then a else 0)+loopTheta s w r κ j := rfl

/-- **Uniform bounds for the class.** -/
theorem loop_class (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1) : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ), LoopClass Sb rb s w r a κ →
      (Summable fun j => ‖passiveAR s w r a κ j‖) ∧ (∑' j, ‖passiveAR s w r a κ j‖) ≤ 1-(1-Sb) ∧
      (∀ j, |response s w r a κ j| ≤ ρ^j) ∧
      ∀ l, 0 < l → (∑' j, ‖passiveAR s w r a κ (l+j)‖) ≤ Sb*rb^l/(1-rb) := by
  obtain ⟨ρ, hρ, hweighted⟩ := uniform_weighted_ar_budget Sb rb (1-Sb) hSb0 hrb0 hrb1 (by linarith)
  refine ⟨ρ, hrb0.trans_lt hρ.1, hρ.2, fun s w r a κ h => ?_⟩
  have hsum := passive_ar_hasSum s w r a κ fun i hi =>
    ⟨⟨(h.mem i hi).1, (h.mem i hi).2.trans hrb1.le⟩, (h.mem i hi).2.trans_lt hrb1⟩
  have hnn (j : ℕ) : ‖passiveAR s w r a κ j‖ = passiveAR s w r a κ j :=
    Real.norm_of_nonneg (passive_ar_nonneg s w r a κ h.a0 h.κ0.le h.w0 (fun i hi => (h.mem i hi).1) j)
  have h1 : Summable (fun j => ‖passiveAR s w r a κ j‖) := by simp_rw [hnn]; exact hsum.summable
  have h2 : (∑' j, ‖passiveAR s w r a κ j‖) ≤ 1-(1-Sb) := by
    simp_rw [hnn]; rw [hsum.tsum_eq, sub_sub_cancel]; exact h.budget
  have hgeo (j : ℕ) : |passiveAR s w r a κ j| ≤ Sb*rb^j := by
    rw [← Real.norm_eq_abs, hnn, passiveAR_eq]
    split_ifs with h0
    · subst h0
      have := (h.weight_bound hrb1).2
      simpa [loopTheta, kernelTap] using this
    · rw [zero_add]; exact (h.theta_bound hrb0 hrb1 j).2
  refine ⟨h1, h2, ?_, fun l _ => ?_⟩
  · exact causal_inverse_geometric_envelope _ _ ρ (hrb0.trans_lt hρ.1) response_zero response_step
      (hweighted _ (by simpa only [Real.norm_eq_abs] using h1) (by simpa only [Real.norm_eq_abs] using h2) hgeo)
  · have hle (j : ℕ) : ‖passiveAR s w r a κ (l+j)‖ ≤ Sb*rb^l*rb^j := by
      rw [Real.norm_eq_abs]; refine (hgeo _).trans (le_of_eq ?_); rw [pow_add]; ring
    have hg : Summable (fun j : ℕ => Sb*rb^l*rb^j) := (summable_geometric_of_lt_one hrb0 hrb1).mul_left _
    refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg).tsum_le_tsum hle hg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hrb0 hrb1]; rfl

/-- The covariances of the closed loops are a class of reference laws. -/
theorem loop_ref {ρ v₀ v₁ σ : ℝ} (hSb1 : Sb < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv₀ : 0 < v₀) (hσ0 : v₀ ≤ σ)
    (hσ1 : σ ≤ v₁)
    (h1 : Summable fun j => ‖passiveAR s w r a κ j‖) (h2 : (∑' j, ‖passiveAR s w r a κ j‖) ≤ 1-(1-Sb))
    (h3 : ∀ j, |response s w r a κ j| ≤ ρ^j) :
    RefLaw (v₁/(1-ρ^2)) ρ (v₀/4) fun k => innovationCovariance (response s w r a κ) σ k := by
  have hσ : 0 < σ := hv₀.trans_le hσ0
  have hρ2 : 0 < 1-ρ^2 := by nlinarith
  have hψs : Summable (fun j => ‖response s w r a κ j‖) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h3 j)
  refine ⟨fun k => ?_, fun M y => ?_⟩
  · refine (innovation_covariance_geometric_decay _ σ ρ hσ.le hρ0.le hρ1 h3 k).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hσ1 hρ2.le) (pow_nonneg hρ0.le k)
  · obtain ⟨-, -, -, -, -, -, hG⟩ := causal_error_section_margins _ _ 0 M (1-Sb) σ (by linarith) hσ h1 hψs h2
      response_zero
      response_step
    have h4 := hG (WithLp.toLp 2 fun i : Fin M => y i)
    have e1 : ‖(WithLp.toLp 2 fun i : Fin M => y i : EuclideanSpace ℝ (Fin M))‖^2 = ∑ m ∈ Finset.range M, (y m)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Fin.sum_univ_eq_sum_range (fun m => (y m)^2) M
    have e2 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram M fun k : ℕ => innovationCovariance (response s w r a κ) σ k)
        (WithLp.toLp 2 fun i : Fin M => y i), (WithLp.toLp 2 fun i : Fin M => y i : EuclideanSpace ℝ (Fin M))⟫_ℝ =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          innovationCovariance (response s w r a κ) σ (lagDist i j : ℕ)*(y i*y j) := by
      rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range M,
        innovationCovariance (response s w r a κ) σ (lagDist i j : ℕ)*(y i*y j)) M]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun j => innovationCovariance (response s w r a κ) σ
          (lagDist i j : ℕ)*(y i*y j)) M]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, lagGram]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show max i.val j.val-min i.val j.val = lagDist i j by unfold lagDist; omega]; ring
    rw [e1, e2] at h4
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h4

/-- The reduction as a series in the coefficients `θ_m`. -/
theorem reduction_series (h : LoopClass Sb rb s w r a κ) (hrb1 : rb < 1) {c : ℝ⟦X⟧} (hc : AbsSum c) :
    κ*∑ i ∈ s, w i*ev (r i) c = ∑' m, coeff m c*loopTheta s w r κ m := by
  have hs (i : ι) (hi : i ∈ s) : HasSum (fun m => κ*(w i*(coeff m c*r i^m))) (κ*(w i*ev (r i) c)) :=
    (((hc.summable (h.mem i hi).1 ((h.mem i hi).2.trans hrb1.le)).of_norm.hasSum).mul_left (w i)).mul_left κ
  have h1 := hasSum_sum hs
  rw [Finset.mul_sum, ← h1.tsum_eq]
  refine tsum_congr fun m => ?_
  unfold loopTheta kernelTap
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Class

section Estimator

/-- Values outside `[-B, B]` are replaced by the nearer end. -/
noncomputable def clip (B x : ℝ) : ℝ := max (-B) (min B x)

theorem clip_error {B x t : ℝ} (ht : |t| ≤ B) : |clip B x-t| ≤ |x-t| ∧ |clip B x-t| ≤ 2*B := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hB : 0 ≤ B := (abs_nonneg t).trans ht
  unfold clip
  rcases le_total x B with h | h
  · rw [min_eq_right h]
    rcases le_total (-B) x with h' | h'
    · rw [max_eq_right h']
      exact ⟨le_rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_left h']
      refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h, max_eq_right (by linarith)]
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Fitted incidence coefficients times least-squares coefficients. -/
noncomputable def passiveRaw (α α' b μ : ℝ) (h : ℕ) (a : ℝ) (n l : ℕ) (hl : 0 < l) (y : Fin n → ℝ) : ℝ :=
  ∑ m : Fin l, coeff m.val (fitted α α' b μ h (sampleCov n l y))*passiveThetaFit n l hl a y m

/-- **The estimator.** It uses the record, the persistence `a` and the desk's parameters; it does not use the impact
`κ`. -/
noncomputable def passiveEstimate (B α α' b μ : ℝ) (h : ℕ) (a : ℝ) (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if hl : 0 < sieve n then clip B (passiveRaw α α' b μ h a n (sieve n) hl y) else 0

theorem passiveEstimate_measurable (B α α' b μ : ℝ) (h : ℕ) (a : ℝ) (n : ℕ) :
    Measurable (passiveEstimate B α α' b μ h a n) := by
  by_cases hl : 0 < sieve n
  · have e : passiveEstimate B α α' b μ h a n = fun y => clip B (passiveRaw α α' b μ h a n (sieve n) hl y) := by
      funext y; unfold passiveEstimate; rw [dite_eq_left hl]
    rw [e]
    unfold clip passiveRaw
    refine measurable_const.max (measurable_const.min (Finset.measurable_fun_sum _ fun m _ => ?_))
    exact (fitted_measurable (fun k => sampleCov_measurable n (sieve n) k) α α' b μ h m).mul
      (thetaFit_measurable n (sieve n) hl a m)
  · have e : passiveEstimate B α α' b μ h a n = fun _ => 0 := by
      funext y; unfold passiveEstimate; rw [dite_eq_right hl]
    rw [e]; exact measurable_const

theorem norm_le_abs_sum {l : ℕ} (v : EuclideanSpace ℝ (Fin l)) : ‖v‖ ≤ ∑ i, |v i| := by
  have h0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_sq_le_sq ?_ h0
  rw [EuclideanSpace.real_norm_sq_eq, pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))
    (abs_nonneg _)
where
  le_of_sq_le_sq {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := (abs_le_of_sq_le_sq h hy |> fun h => (abs_le.mp h).2)

/-- **The rate from one passive record**, for the law of the record. -/
theorem passive_law_rate {Sb rb v₀ v₁ b : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v₁) (hb : 0 < b) (h : ℕ) : ∃ μ₀ > 0, ∀ α α' : ℝ, ∃ B > 0, ∀ δ > 0, ∃ C > 0, ∀ μ, 0 ≤ μ → μ ≤ μ₀ →
    ∀ n : ℕ,
      1 ≤ n → ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ σ : ℝ), LoopClass Sb rb s w r a κ → v₀ ≤ σ → σ ≤ v₁ →
      let c := fitted α α' b μ h fun k => innovationCovariance (response s w r a κ) σ k
      AbsSum c ∧ constantCoeff (den b μ h fun k => innovationCovariance (response s w r a κ) σ k) ≠ 0 ∧
      (recordLaw n (response s w r a κ) σ).real
        {y | ¬ |passiveEstimate B α α' b μ h a n y-κ*∑ i ∈ s, w i*ev (r i) c| ≤ C*(Real.sqrt n)⁻¹} ≤ δ := by
  obtain ⟨ρ, hρ0, hρ1, hclass⟩ := loop_class hSb0 hSb1 hrb0 hrb1
  have hm : 0 < 1-Sb := by linarith
  have hv₁ : 0 < v₁ := hv₀.trans_le hv
  have hρ2 : 0 < 1-ρ^2 := by nlinarith
  obtain ⟨μ₀, hμ₀, hfit⟩ := fitted_error (show 0 < v₁/(1-ρ^2) by positivity) hρ0 hρ1 (show 0 < v₀/4 by positivity) hb h
  refine ⟨μ₀, hμ₀, fun α α' => ?_⟩
  obtain ⟨A, hA, hfit⟩ := hfit α α' rb hrb0 hrb1
  refine ⟨A*Sb+1, by positivity, fun δ hδ => ?_⟩
  set B := A*Sb+1 with hB
  set β := δ/5 with hβd
  have hβ : 0 < β := by positivity
  set K := v₁/(1-Sb)^2 with hKd
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C₁, hC₁, n₀, hn₀, hnum⟩ := passive_numbers (A := A) (m := 1-Sb) (β := β) (Sb := Sb) (rb := rb) (K := K)
    (Γ := v₁/(1-ρ^2)) (ρ := ρ) hA.le hm hβ hSb0 hrb0 hrb1 hK0 (by positivity) hρ0.le hρ1
  refine ⟨C₁+2*B*Real.sqrt n₀, by positivity, fun μ hμ0 hμ1 n hn ι s w r a κ σ hL hσ0 hσ1 => ?_⟩
  obtain ⟨hφ, hbud, hψ, htail⟩ := hclass s w r a κ hL
  have href := loop_ref hSb1 hρ0 hρ1 hv₀ hσ0 hσ1 hφ hbud hψ
  obtain ⟨hD, hcA, hprob⟩ := hfit μ hμ0 hμ1 _ href
  intro c
  have hcS : AbsSum c := absSum_of_pn hcA
  refine ⟨hcS, hD, ?_⟩
  have hσ : 0 < σ := hv₀.trans_le hσ0
  set ψ := response s w r a κ with hψd
  set θ := loopTheta s w r κ with hθd
  have hθ (m : ℕ) : |θ m| ≤ Sb*rb^m := by
    rw [abs_of_nonneg (hL.theta_bound hrb0 hrb1 m).1]; exact (hL.theta_bound hrb0 hrb1 m).2
  rw [reduction_series hL hrb1 hcS]
  set t := ∑' m, coeff m c*θ m with ht
  have htB : |t| ≤ B := by
    have h1 := assembly (c := c) (c' := 0) (θ := θ) (θ' := θ) (Θ := 0) (M := 0) hcA hSb0 hrb0 hrb1.le hθ (by simp)
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg, abs_zero, pow_zero, mul_one, zero_add, pn,
        mul_zero,
      add_zero] at h1
    exact h1.trans (by rw [hB]; linarith)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  by_cases hnn : n₀ ≤ n
  swap
  · -- few observations: the clipped error is bounded
    have hempty : {y : EuclideanSpace ℝ (Fin n) | ¬ |passiveEstimate B α α' b μ h a n y-t| ≤
        (C₁+2*B*Real.sqrt n₀)*(Real.sqrt n)⁻¹} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_empty_iff_false, iff_false]
      have h2 : |passiveEstimate B α α' b μ h a n y-t| ≤ 2*B := by
        unfold passiveEstimate
        split_ifs
        · exact (clip_error htB).2
        · rw [zero_sub, abs_neg]; linarith [abs_nonneg t]
      refine h2.trans ?_
      have h3 : Real.sqrt n ≤ Real.sqrt n₀ := Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp hnn).le)
      rw [← div_eq_mul_inv, le_div_iff₀ hsn]
      have hB0 : 0 < B := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*B)]
    rw [hempty, measureReal_empty]; exact hδ.le
  have hn2 : 2 ≤ n := hn₀.trans hnn
  obtain ⟨hl1, hln, -, -, -⟩ := sieve_facts hn2
  set l := sieve n with hl
  have hl0 : 0 < l := hl1
  obtain ⟨hT, hsmall, htotal⟩ := hnum n hnn (∑' j, ‖passiveAR s w r a κ (l+j)‖) (tsum_nonneg fun _ => norm_nonneg _)
    (htail l hl0)
  -- the two events
  have hψs : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hψ j)
  obtain ⟨hPD, hKn, -, -, -, heven, -⟩ := causal_error_section_margins _ ψ n l (1-Sb) σ hm hσ hφ hψs hbud response_zero
    response_step
  have hKn' := hKn.trans (div_le_div_of_nonneg_right hσ1 (by positivity : 0 ≤ (1-Sb)^2))
  let cv : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun m => coeff m.val c
  have hcv : ‖cv‖ ≤ A := by
    refine (norm_le_abs_sum cv).trans ?_
    have h1 := hcA l
    unfold pn at h1
    simp only [one_pow, mul_one] at h1
    rw [← Fin.sum_univ_eq_sum_range (fun m => |coeff m (fitted α α' b μ h _)|) l] at h1
    exact h1
  have p1 := fit_events n l hl0 hln (passiveAR s w r a κ) ψ ρ (1-Sb) σ β A hρ0.le hρ1 hm hσ hβ hφ hbud hψ response_zero
    response_step hT cv hcv
  have hrr := record_ref hln heven hK0 hPD.posSemidef hKn' (show 0 ≤ v₁/(1-ρ^2) by positivity) hρ0.le hρ1.le href.decay
  have p2 := hprob (recordLaw n ψ σ) (fun y => sampleCov n l y) _ β l hl0 (fun k => (hrr k).1) (fun k => (hrr k).2) hβ
      hsmall
  refine real_mono_imp ((union_two p1 p2).trans_eq (by rw [hβd]; ring)) fun y hy => ?_
  obtain ⟨⟨y1, y2, y3⟩, y4, y5⟩ := hy
  -- the estimate
  have e0 : passiveEstimate B α α' b μ h a n y = clip B (passiveRaw α α' b μ h a n l hl0 y) := by
    unfold passiveEstimate; rw [dite_eq_left hl0]
  rw [e0]
  refine (clip_error htB).1.trans ?_
  let θ' : ℕ → ℝ := fun m => if hm : m < l then passiveThetaFit n l hl0 a y ⟨m, hm⟩ else 0
  have hdiff (m : Fin l) : θ' m-θ m = (olsFit n l y-WithLp.toLp 2 (fun j : Fin l => passiveAR s w r a κ j.val)) m := by
    simp only [θ', m.isLt, dite_true, Fin.eta]
    rw [passive_theta_fit_eq n l hl0 a y y1]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, passiveAR_eq]
    by_cases hm0 : m.val = 0
    · rw [ite_eq_left hm0, ite_eq_left (Fin.ext hm0)]; ring
    · rw [ite_eq_right hm0, ite_eq_right fun h => hm0 (congrArg Fin.val h)]; ring
  set E := fitRadius (1-Sb) β (∑' j, ‖passiveAR s w r a κ (l+j)‖) (n-l) l with hE
  have hΘ (m : ℕ) (hm : m < l) : |θ' m-θ m| ≤ E := by
    have h1 := hdiff ⟨m, hm⟩
    simp only at h1
    rw [h1, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans y2
  have hraw : passiveRaw α α' b μ h a n l hl0 y =
      ∑ m ∈ Finset.range l, coeff m (fitted α α' b μ h (sampleCov n l y))*θ' m := by
    unfold passiveRaw
    rw [← Fin.sum_univ_eq_sum_range (fun m => coeff m (fitted α α' b μ h (sampleCov n l y))*θ' m) l]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [θ', m.isLt, dite_true, Fin.eta]
  have hinner : ∑ m ∈ Finset.range l, coeff m c*(θ' m-θ m) =
      ⟪cv, olsFit n l y-WithLp.toLp 2 (fun j : Fin l => passiveAR s w r a κ j.val)⟫_ℝ := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => coeff m c*(θ' m-θ m)) l, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hdiff m]
    simp only [RCLike.inner_apply, conj_trivial, cv]; ring
  rw [hraw]
  have h1 := assembly (c := c) (c' := fitted α α' b μ h (sampleCov n l y)) (θ := θ) (θ' := θ') (Θ := E) (M := l) hcA
      hSb0
    hrb0 hrb1.le hθ hΘ
  rw [hinner] at h1
  have hE0 : 0 ≤ E := (norm_nonneg _).trans y2
  refine h1.trans (le_trans (add_le_add (add_le_add (add_le_add y3 (mul_le_mul_of_nonneg_left y4 hSb0))
    (mul_le_mul_of_nonneg_right y5 hE0)) le_rfl) (htotal.trans ?_))
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hsn.le)
  have hB0 : 0 < B := by positivity
  linarith [mul_nonneg hB0.le (Real.sqrt_nonneg n₀)]

end Estimator

end Paper1Revision95H
