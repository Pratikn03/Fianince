import PublicationRevision42a
import PublicationRevision39f
import PublicationRevision95a4

/-!
# Paper 1, Revision 95a13: the sharp two-point bound, Lemma T1.5 and Proposition T1.6

* `gaussian_two_point`: two Gaussian mean vectors with common covariance `v I` cannot be told apart with both errors at
  most `1/4` unless their distance is at least `2 Φ⁻¹(3/4) √v`.
* `appendix_T1_5_ii`, `appendix_T1_5_iii`: the family of quasi-orthogonal rules (part (i) is in Revision 95a8).
* `appendix_T1_6`: Proposition T1.6 for every pair of rules with the properties of Lemma T1.5(iii), and
  `appendix_T1_6_pair`: such a pair exists in the family.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision42 CurrentMM

section TwoPoint

/-- The law of a linear functional of independent Gaussian coordinates. -/
theorem linear_law {n : ℕ} (c μ : Fin n → ℝ) (v : ℝ≥0) :
    (Measure.pi fun i => gaussianReal (μ i) v).map (fun y => ∑ i, c i*y i) =
      gaussianReal (∑ i, c i*μ i) (∑ i, (Real.toNNReal (c i^2))*v) := by
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) => c i*y i) (Measure.pi fun i => gaussianReal (μ i) v) :=
    iIndepFun_pi (X := fun i (z : ℝ) => c i*z) fun i => by fun_prop
  have hone (i : Fin n) : (Measure.pi fun i => gaussianReal (μ i) v).map (fun y => c i*y i) =
      gaussianReal (c i*μ i) (Real.toNNReal (c i^2)*v) := by
    have h1 : (Measure.pi fun i => gaussianReal (μ i) v).map (fun y => y i) = gaussianReal (μ i) v :=
      (measurePreserving_eval (fun i => gaussianReal (μ i) v) i).map_eq
    have h2 := gaussianReal_map_const_mul (μ := μ i) (v := v) (c i)
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
    refine h2.trans ?_
    congr 2
    exact (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
  have key : ∀ s : Finset (Fin n), (Measure.pi fun i => gaussianReal (μ i) v).map (fun y => ∑ i ∈ s, c i*y i) =
      gaussianReal (∑ i ∈ s, c i*μ i) (∑ i ∈ s, (Real.toNNReal (c i^2))*v) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Measure.map_const]
    | insert i s hi ih =>
      have hi2 : IndepFun (fun y : Fin n → ℝ => ∑ j ∈ s, c j*y j) (fun y => c i*y i)
          (Measure.pi fun i => gaussianReal (μ i) v) := by
        have h := hind.indepFun_finsetSum_of_notMem (fun i => by fun_prop) hi
        convert h using 1
        funext y; simp
      have h := gaussianReal_add_gaussianReal_of_indepFun hi2
        ⟨(by fun_prop : Measurable _).aemeasurable, ih⟩
        ⟨(by fun_prop : Measurable _).aemeasurable, hone i⟩
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (c i*μ i), add_comm (Real.toNNReal (c i^2)*v)]
      rw [← h]; congr 1; funext y; simp [Finset.sum_insert hi, add_comm]
  exact key Finset.univ

/-- A normal distribution function through the standard one. -/
theorem gaussian_Iic (m : ℝ) (w : ℝ≥0) (hw : w ≠ 0) (x : ℝ) : (gaussianReal m w).real (Iic x) = Phi ((x-m)/Real.sqrt w)
    := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by positivity)
  have h1 : (gaussianReal 0 1).map (fun z => Real.sqrt w*z+m) = gaussianReal m w := by
    have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt w)
    have h3 := gaussianReal_map_add_const (μ := Real.sqrt w*0) (v := (NNReal.mk (Real.sqrt w^2) (sq_nonneg _))*1) m
    rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)] at h3
    have e1 : (NNReal.mk (Real.sqrt w^2) (sq_nonneg _))*1 = w := by
      apply NNReal.coe_injective; simp
    rw [mul_zero, zero_add, e1] at h3
    exact h3
  rw [← h1, map_measureReal_apply (by fun_prop) measurableSet_Iic, Phi, cdf_eq_real]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hs]; constructor <;> intro h <;> linarith

/-- **The sharp two-point bound.** `zq (1/4) = Φ⁻¹(3/4)`. -/
theorem gaussian_two_point {n : ℕ} (μ₀ μ₁ : Fin n → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (h0 : (Measure.pi fun i => gaussianReal (μ₀ i) v).real A ≤ 1/4)
    (h1 : (Measure.pi fun i => gaussianReal (μ₁ i) v).real Aᶜ ≤ 1/4) :
    2*zq (1/4)*Real.sqrt v ≤ Real.sqrt (∑ i, (μ₁ i-μ₀ i)^2) := by
  have hvp : (0:ℝ) < v := by positivity
  set P₀ := Measure.pi fun i => gaussianReal (μ₀ i) v with hP₀
  set P₁ := Measure.pi fun i => gaussianReal (μ₁ i) v with hP₁
  set D := ∑ i, (μ₁ i-μ₀ i)^2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hD0.eq_or_lt with hz | hDp
  · exfalso
    have he : μ₀ = μ₁ := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ₁ i-μ₀ i)).mp hz.symm i (Finset.mem_univ i)
      nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
    have h2 : P₀ = P₁ := by rw [hP₀, hP₁, he]
    rw [h2] at h0
    have h3 := measureReal_add_measureReal_compl (μ := P₁) hA
    rw [probReal_univ] at h3; linarith
  let p : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun μ y => ∏ i, gaussianPDF (μ i) v (y i)
  have hpm (μ : Fin n → ℝ) : Measurable (p μ) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
  have hdens (μ : Fin n → ℝ) : Measure.pi (fun i => gaussianReal (μ i) v) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity (p μ) := by
    have e : (fun i => gaussianReal (μ i) v) = fun i => (volume : Measure ℝ).withDensity (gaussianPDF (μ i) v) :=
      funext fun i => gaussianReal_of_var_ne_zero _ hv
    have : ∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (μ i) v)) := fun i => by
      rw [← gaussianReal_of_var_ne_zero _ hv]; infer_instance
    rw [e]
    exact Paper1Revision39.pi_withDensity_fin n (fun _ => volume) (fun i => gaussianPDF (μ i) v)
      fun i => measurable_gaussianPDF _ _
  let L : (Fin n → ℝ) → ℝ := fun y => ∑ i, (μ₁ i-μ₀ i)*y i
  set t := ∑ i, (μ₁ i^2-μ₀ i^2)/2 with ht
  set B : Set (Fin n → ℝ) := {y | t < L y} with hB
  have hLm : Measurable L := by simp only [L]; fun_prop
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hLm
  have hpR (μ y : Fin n → ℝ) : p μ y =
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹^n*Real.exp (-(∑ i, (y i-μ i)^2)/(2*v))) := by
    simp only [p, gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
    congr 1
    simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hcmp (y : Fin n → ℝ) : ∑ i, (y i-μ₀ i)^2-∑ i, (y i-μ₁ i)^2 = 2*(L y-t) := by
    simp only [L, ht]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hC : (0:ℝ) < (Real.sqrt (2*Real.pi*v))⁻¹^n := by
    have := Real.sqrt_pos.mpr (show 0 < 2*Real.pi*v by positivity); positivity
  have hle (y : Fin n → ℝ) (h : y ∈ B) : p μ₀ y ≤ p μ₁ y := by
    rw [hpR, hpR]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 := hcmp y; have h3 : t < L y := h; linarith
  have hge (y : Fin n → ℝ) (h : y ∉ B) : p μ₁ y ≤ p μ₀ y := by
    rw [hpR, hpR]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 := hcmp y; have h3 : ¬ t < L y := h; linarith
  -- the likelihood-ratio region minimizes the sum of the errors
  have hsum (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) : P₀ E+P₁ Eᶜ =
      ∫⁻ y, (E.indicator (p μ₀) y+Eᶜ.indicator (p μ₁) y) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    rw [hP₀, hP₁, hdens, hdens, withDensity_apply _ hE, withDensity_apply _ hE.compl,
      lintegral_add_left ((hpm μ₀).indicator hE), lintegral_indicator hE, lintegral_indicator hE.compl]
  have hmin : P₀ B+P₁ Bᶜ ≤ P₀ A+P₁ Aᶜ := by
    rw [hsum B hBm, hsum A hA]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ B <;> by_cases ha : y ∈ A <;> simp [hy, ha] <;> [exact hle y hy; exact hge y hy]
  have hminR : P₀.real B+P₁.real Bᶜ ≤ 1/2 := by
    have h2 := ENNReal.toReal_mono (by finiteness) hmin
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
    simp only [← measureReal_def] at h2; linarith
  -- the two errors of the likelihood-ratio test
  set w : ℝ≥0 := ∑ i, Real.toNNReal ((μ₁ i-μ₀ i)^2)*v with hw
  have hwv : (w:ℝ) = D*v := by
    rw [hw, NNReal.coe_sum, hD, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, NNReal.coe_zero] at hwv; exact absurd hwv.symm (by positivity)
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by rw [hwv]; positivity)
  have l₀ : P₀.map L = gaussianReal (∑ i, (μ₁ i-μ₀ i)*μ₀ i) w := linear_law _ μ₀ v
  have l₁ : P₁.map L = gaussianReal (∑ i, (μ₁ i-μ₀ i)*μ₁ i) w := linear_law _ μ₁ v
  have m₀ : t-∑ i, (μ₁ i-μ₀ i)*μ₀ i = D/2 := by
    rw [ht, hD, ← Finset.sum_sub_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have m₁ : t-∑ i, (μ₁ i-μ₀ i)*μ₁ i = -(D/2) := by
    rw [ht, hD, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hBc : Bᶜ = L ⁻¹' Iic t := by ext y; simp [hB]
  have q₁ : P₁.real Bᶜ = Phi (-(D/2/Real.sqrt w)) := by
    rw [hBc, ← map_measureReal_apply hLm measurableSet_Iic, l₁, gaussian_Iic _ _ hw0, m₁, neg_div]
  have q₀ : P₀.real B = Phi (-(D/2/Real.sqrt w)) := by
    have h2 := measureReal_add_measureReal_compl (μ := P₀) hBm
    have h3 : P₀.real Bᶜ = Phi (D/2/Real.sqrt w) := by
      rw [hBc, ← map_measureReal_apply hLm measurableSet_Iic, l₀, gaussian_Iic _ _ hw0, m₀]
    rw [probReal_univ, h3] at h2
    rw [Phi_neg]; linarith
  rw [q₀, q₁] at hminR
  have h4 : Phi (-(D/2/Real.sqrt w)) ≤ Phi (-zq (1/4)) := by
    rw [Phi_neg_zq (by norm_num) (by norm_num)]; linarith
  have h5 : zq (1/4) ≤ D/2/Real.sqrt w := by have := Phi_strictMono.le_iff_le.mp h4; linarith
  have h6 : D/2/Real.sqrt w = Real.sqrt D/(2*Real.sqrt v) := by
    rw [hwv, Real.sqrt_mul hD0]
    have h7 := Real.mul_self_sqrt hD0
    have h8 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDp
    have h9 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvp
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; nlinarith
  rw [h6, le_div_iff₀ (by have := Real.sqrt_pos.mpr hvp; positivity)] at h5
  linarith

/-- The same for `N` reset records of depth `T`. -/
theorem reset_two_point (N T : ℕ) (υ υ' : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (A : Set (Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} → ℝ)) (hA : MeasurableSet A) (h0 : (resetRecord N T υ v).real A ≤ 1/4)
    (h1 : (resetRecord N T υ' v).real Aᶜ ≤ 1/4) :
    2*zq (1/4)*Real.sqrt v ≤ Real.sqrt (N*∑ t ∈ Finset.range T, (υ t-υ' t)^2) := by
  let e : Fin (N*T) → Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} := fun i =>
    ((finProdFinEquiv.symm i).1, ⟨((finProdFinEquiv.symm i).2 : ℕ), by exact_mod_cast (finProdFinEquiv.symm i).2.2⟩)
  let back : Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} → Fin (N*T) := fun p =>
    finProdFinEquiv (p.1, ⟨p.2.1, by exact_mod_cast p.2.2⟩)
  have hback : ∀ p, e (back p) = p := fun p => by simp only [e, back, Equiv.symm_apply_apply]
  have he : Function.Injective e := fun i j h => by
    simp only [e, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact finProdFinEquiv.symm.injective (Prod.ext h.1 (Fin.ext h.2))
  have hem : Measurable fun (y : Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} → ℝ) i => y (e i) := by fun_prop
  have hbm : Measurable fun (z : Fin (N*T) → ℝ) p => z (back p) := by fun_prop
  have hlaw (u : ℕ → ℝ) : (resetRecord N T u v).map (fun y i => y (e i)) =
      Measure.pi fun i : Fin (N*T) => gaussianReal (p1RepeatedMean N T u i) v := by
    unfold resetRecord
    rw [infinitePi_reindex e he, Measure.infinitePi_eq_pi]; rfl
  have hset : A = (fun (y : Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} → ℝ) i => y (e i)) ⁻¹' ((fun z p => z (back p)) ⁻¹' A) :=
      by
    ext y; simp only [Set.mem_preimage, hback]
  have hAm := hbm hA
  have g0 : (Measure.pi fun i : Fin (N*T) => gaussianReal (p1RepeatedMean N T υ i) v).real ((fun z p => z (back p))
      ⁻¹' A) ≤
      1/4 := by rw [← hlaw, map_measureReal_apply hem hAm, ← hset]; exact h0
  have g1 : (Measure.pi fun i : Fin (N*T) => gaussianReal (p1RepeatedMean N T υ' i) v).real
      ((fun z p => z (back p)) ⁻¹' A)ᶜ ≤ 1/4 := by
    rw [← hlaw, map_measureReal_apply hem hAm.compl, Set.preimage_compl, ← hset]; exact h1
  refine (gaussian_two_point _ _ v hv _ hAm g0 g1).trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  have e1 : ∑ i : Fin (N*T), (p1RepeatedMean N T υ' i-p1RepeatedMean N T υ i)^2 =
      ∑ q : Fin N × Fin T, (υ' q.2-υ q.2)^2 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun q _ => by simp [p1RepeatedMean]
  rw [e1, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun t => (υ' t-υ t)^2) T]
  congr 1; exact Finset.sum_congr rfl fun t _ => by ring

end TwoPoint

end Paper1Revision95A
