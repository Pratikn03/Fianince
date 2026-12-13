import PublicationRevision88b
import PublicationRevision90g
import PublicationRevision95a11
import PublicationRevision95a14

/-!
# Paper 1, Revision 95a18: complete responses in T1.6(iii), constants of S4.4, tests with values in `[0, 1]`

* `gaussian_error_sum`, `reset_error_sum_full`: the sum of the two error probabilities of any test of two Gaussian mean
  vectors is at least `2Φ(-‖·‖/(2σ))`, for finite records and for `N` complete responses. `appendix_T1_6_full`: the two
  inequalities of Proposition T1.6(iii) for complete responses, with the full `ℓ²` norm.
* `PassiveUniform`, `supp_S4_4_i_uniform`, `supp_S4_4_ii_free`, `supp_S4_4_iii_uniform`: Theorem S4.4 with constants
  that do not depend on `(a, κ)`: `c κ² e² ≤ I ≤ C e²`, `KL ≤ C n e²` and `n ≥ e⁻²/(2C)`. `supp_S4_4_no_free_lower`: a
  lower bound on `I` whose constant does not depend on `κ` is false.
* `main_6_1_i_randomized`, `main_6_1_ii_randomized` and the last clause of `PassiveUniform`: tests with values in `[0,
  1]`.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision39 Paper1Revision40 Paper1Revision41 Paper1Revision42
    Paper1Revision45
  Paper1Revision47 Paper1Revision82 Paper1Revision84 Paper1Revision85 Paper1Revision86 CurrentMM

section ErrorSum

/-- **The sum of the two errors** of any test of two Gaussian mean vectors with common covariance `v I`. -/
theorem gaussian_error_sum {n : ℕ} (μ₀ μ₁ : Fin n → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) :
    2*Phi (-(Real.sqrt (∑ i, (μ₁ i-μ₀ i)^2)/(2*Real.sqrt v))) ≤
      (Measure.pi fun i => gaussianReal (μ₀ i) v).real A+(Measure.pi fun i => gaussianReal (μ₁ i) v).real Aᶜ := by
  have hvp : (0:ℝ) < v := by positivity
  set P₀ := Measure.pi fun i => gaussianReal (μ₀ i) v with hP₀
  set P₁ := Measure.pi fun i => gaussianReal (μ₁ i) v with hP₁
  set D := ∑ i, (μ₁ i-μ₀ i)^2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hD0.eq_or_lt with hz | hDp
  · have he : μ₀ = μ₁ := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ₁ i-μ₀ i)).mp hz.symm i (Finset.mem_univ i)
      nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
    have h2 : P₀ = P₁ := by rw [hP₀, hP₁, he]
    have h3 := measureReal_add_measureReal_compl (μ := P₁) hA
    rw [probReal_univ] at h3
    rw [h2, h3, ← hz, Real.sqrt_zero, zero_div, neg_zero, Phi_zero]; norm_num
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
  have hminR : P₀.real B+P₁.real Bᶜ ≤ P₀.real A+P₁.real Aᶜ := by
    have h2 := ENNReal.toReal_mono (by finiteness) hmin
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
    simpa only [← measureReal_def] using h2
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
  have h6 : D/2/Real.sqrt w = Real.sqrt D/(2*Real.sqrt v) := by
    rw [hwv, Real.sqrt_mul hD0]
    have h7 := Real.mul_self_sqrt hD0
    have h8 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDp
    have h9 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvp
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; nlinarith
  rw [h6] at hminR; linarith

/-- **The sum of the two errors for `N` complete impulse responses**: `D` bounds the squared `ℓ²` distance of the
responses. -/
theorem reset_error_sum_full (N : ℕ) (υ υ' : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (D : ℝ)
    (hD : ∀ n, ∑ t ∈ Finset.range n, (υ t-υ' t)^2 ≤ D) (A : Set (Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → ℝ))
    (hA : MeasurableSet A) :
    2*Phi (-(Real.sqrt (N*D)/(2*Real.sqrt v))) ≤ (resetRecord N ⊤ υ v).real A+(resetRecord N ⊤ υ' v).real Aᶜ := by
  have hvpos : 0 < (v:ℝ) := by positivity
  let g : Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → Fin N × ℕ := fun p => (p.1, p.2)
  have hg : Function.Injective g := fun p q h => by
    simp only [g, Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)
  let Q : (ℕ → ℝ) → Measure (Fin N × ℕ → ℝ) := fun u => Measure.infinitePi fun p => gaussianReal (u p.2) v
  have hQ (u : ℕ → ℝ) : (Q u).map (fun y k => y (g k)) = resetRecord N ⊤ u v := infinitePi_reindex g hg _
  have hgm : Measurable fun (y : Fin N × ℕ → ℝ) k => y (g k) := by fun_prop
  -- cylinders
  have hcyl : ∀ B ∈ measurableCylinders (fun _ : Fin N × ℕ => ℝ),
      2*Phi (-(Real.sqrt (N*D)/(2*Real.sqrt v))) ≤ (Q υ).real B+(Q υ').real Bᶜ := by
    intro B hB
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hB
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p ∈ I, p.2 < n := ⟨I.sup (fun p => p.2)+1, fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin N × ℕ => p.2) hp)⟩
    let f : Fin (N*n) → Fin N × ℕ := fun i => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ))
    have hf : Function.Injective f := fun i j h => by
      simp only [f, Prod.mk.injEq] at h
      exact finProdFinEquiv.symm.injective (Prod.ext h.1 (Fin.ext h.2))
    have hfm : Measurable fun (y : Fin N × ℕ → ℝ) k => y (f k) := by fun_prop
    have hlaw (u : ℕ → ℝ) : (Q u).map (fun y k => y (f k)) =
        Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n u i) v := by
      rw [infinitePi_reindex f hf, Measure.infinitePi_eq_pi]; rfl
    let back : (Fin (N*n) → ℝ) → (∀ _ : I, ℝ) := fun z p =>
      z (finProdFinEquiv (p.1.1, ⟨p.1.2, hn p.1 p.2⟩))
    have hback : Measurable back := by fun_prop
    have hset : cylinder I S = (fun (y : Fin N × ℕ → ℝ) k => y (f k)) ⁻¹' (back ⁻¹' S) := by
      ext y
      simp only [cylinder, Set.mem_preimage]
      have : I.restrict y = back (fun k => y (f k)) := by
        funext p
        simp only [back, f, Equiv.symm_apply_apply, Finset.restrict]
      rw [this]
    have hSm : MeasurableSet (back ⁻¹' S) := hback hS
    have e1 : (Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n υ i) v).real (back ⁻¹' S) =
        (Q υ).real (cylinder I S) := by rw [← hlaw, map_measureReal_apply hfm hSm, ← hset]
    have e2 : (Measure.pi fun i : Fin (N*n) => gaussianReal (p1RepeatedMean N n υ' i) v).real (back ⁻¹' S)ᶜ =
        (Q υ').real (cylinder I S)ᶜ := by rw [← hlaw, map_measureReal_apply hfm hSm.compl, Set.preimage_compl, ← hset]
    have h3 := gaussian_error_sum (p1RepeatedMean N n υ) (p1RepeatedMean N n υ') v hv _ hSm
    rw [e1, e2] at h3
    refine le_trans ?_ h3
    have h4 : ∑ i : Fin (N*n), (p1RepeatedMean N n υ' i-p1RepeatedMean N n υ i)^2 ≤ N*D := by
      have e3 : ∑ i : Fin (N*n), (p1RepeatedMean N n υ' i-p1RepeatedMean N n υ i)^2 =
          ∑ q : Fin N × Fin n, (υ' q.2-υ q.2)^2 := by
        rw [← Equiv.sum_comp finProdFinEquiv]
        exact Finset.sum_congr rfl fun q _ => by simp [p1RepeatedMean]
      rw [e3, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun t => (υ' t-υ t)^2) n]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hD n)) (Nat.cast_nonneg N)
      exact Finset.sum_congr rfl fun t _ => by ring
    refine mul_le_mul_of_nonneg_left (Phi_strictMono.monotone (neg_le_neg ?_)) (by norm_num)
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h4) (by positivity)
  -- general sets
  set B : Set (Fin N × ℕ → ℝ) := (fun y k => y (g k)) ⁻¹' A with hBdef
  have hB : MeasurableSet B := hgm hA
  have b1 : (resetRecord N ⊤ υ v).real A = (Q υ).real B := by rw [hBdef, ← map_measureReal_apply hgm hA, hQ]
  have b2 : (resetRecord N ⊤ υ' v).real Aᶜ = (Q υ').real Bᶜ := by
    rw [hBdef, ← Set.preimage_compl, ← map_measureReal_apply hgm hA.compl, hQ]
  rw [b1, b2]
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  obtain ⟨ε, hε, hεε⟩ : ∃ ε > 0, 2*ε = ε₀ := ⟨ε₀/2, by positivity, by ring⟩
  have hring : IsSetRing (measurableCylinders (fun _ : Fin N × ℕ => ℝ)) :=
    ⟨empty_mem_measurableCylinders _, fun _ _ => union_mem_measurableCylinders,
      fun _ _ => sdiff_mem_measurableCylinders⟩
  obtain ⟨C, hC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q υ+Q υ') hring
    ⟨{univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hB (ε := ENNReal.ofReal ε) (by simpa using hε)
  have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  rw [Measure.add_apply] at hlt
  have d1 : (Q υ).real (symmDiff C B) ≤ ε := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hε.le (le_self_add.trans hlt.le)
  have d2 : (Q υ').real (symmDiff C B) ≤ ε := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hε.le (le_add_self.trans hlt.le)
  have c1 : (Q υ).real C ≤ (Q υ).real B+ε := by
    refine (measureReal_mono (s₂ := B ∪ symmDiff C B) fun y hy => ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl d1))
    by_cases h : y ∈ B
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hy, h⟩)
  have c2 : (Q υ').real Cᶜ ≤ (Q υ').real Bᶜ+ε := by
    refine (measureReal_mono (s₂ := Bᶜ ∪ symmDiff C B) fun y hy => ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl d2))
    by_cases h : y ∈ B
    · exact Or.inr (Or.inr ⟨h, hy⟩)
    · exact Or.inl h
  linarith [hcyl C hC]

/-- **The sharp two-point bound for complete responses**, for every test with values in `[0, 1]`; `zq (1/4) = Φ⁻¹(3/4)`.
-/
theorem reset_two_point_full (N : ℕ) (υ υ' : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (D : ℝ)
    (hD : ∀ n, ∑ t ∈ Finset.range n, (υ t-υ' t)^2 ≤ D) (φ : (Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → ℝ) → ℝ) (hφ : Measurable φ)
    (h01 : ∀ y, φ y ∈ Icc (0:ℝ) 1) (h0 : ∫ y, φ y ∂(resetRecord N ⊤ υ v) ≤ 1/4)
    (h1 : ∫ y, (1-φ y) ∂(resetRecord N ⊤ υ' v) ≤ 1/4) : 2*zq (1/4)*Real.sqrt v ≤ Real.sqrt (N*D) := by
  obtain ⟨S, hS, hsum⟩ := Paper1Revision90.threshold_set (resetRecord N ⊤ υ v) (resetRecord N ⊤ υ' v) φ hφ h01
  have h2 := reset_error_sum_full N υ υ' v hv D hD S hS
  have h4 : Phi (-(Real.sqrt (N*D)/(2*Real.sqrt v))) ≤ Phi (-zq (1/4)) := by
    rw [Phi_neg_zq (by norm_num) (by norm_num)]; linarith
  have h5 : zq (1/4) ≤ Real.sqrt (N*D)/(2*Real.sqrt v) := by have := Phi_strictMono.le_iff_le.mp h4; linarith
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ (by positivity)] at h5; linarith

/-- A rejection region is a test with values in `[0, 1]`. -/
theorem indicator_test {X : Type*} [MeasurableSpace X] (P P' : Measure X) [IsProbabilityMeasure P'] {A : Set X}
    (hA : MeasurableSet A) : (∀ y, A.indicator (fun _ => (1:ℝ)) y ∈ Icc (0:ℝ) 1) ∧
      ∫ y, A.indicator (fun _ => (1:ℝ)) y ∂P = P.real A ∧
      ∫ y, (1-A.indicator (fun _ => (1:ℝ)) y) ∂P' = P'.real Aᶜ := by
  refine ⟨fun y => ?_, ?_, ?_⟩
  · by_cases h : y ∈ A <;> simp [h]
  · exact integral_indicator_one hA
  · have e : (fun y => 1-A.indicator (fun _ => (1:ℝ)) y) = Aᶜ.indicator 1 := by
      funext y; by_cases h : y ∈ A <;> simp [h]
    rw [e, integral_indicator_one hA.compl]

end ErrorSum

section TargetFull

variable {K : ℕ}

/-- **Proposition T1.6(iii) for complete responses** (`T = ∞`), under the hypotheses of `appendix_T1_6`. The squared
response difference is summable, its `ℓ²` norm is between `κ² W |g| Δ^{2K-1}` and `C Δ^{2K-1}`; for small spacing every
ceiling of a nonempty interval separates the halts; and a decision rule from `N` complete responses with both errors at
most `1/4`, randomized or not, needs `N ≥ (2 Φ⁻¹(3/4) σ/‖h¹ - h²‖₂)² ≥ c σ² Δ^{-(4K-2)}`. -/
theorem appendix_T1_6_full (hK : 2 ≤ K) {s₁ ω₁ s₂ ω₂ : Fin K → ℝ} (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂)
    (hmom : ∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j)
    (hg : ∑ i, ω₁ i*s₁ i^(2*K-1) ≠ ∑ i, ω₂ i*s₂ i^(2*K-1)) (hv : largest hK ω₁ < largest hK ω₂) (a κ W rc : ℝ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) → a+κ*(W/(1-rc-Δ)) < 1 →
      let q₁ := fun i => W*ω₁ i/(1-rc-Δ*s₁ i)
      let q₂ := fun i => W*ω₂ i/(1-rc-Δ*s₂ i)
      let S₁ := a+κ*∑ i, q₁ i
      let S₂ := a+κ*∑ i, q₂ i
      let h₁ := resetResponse a κ (fun i => W*ω₁ i) fun i => rc+Δ*s₁ i
      let h₂ := resetResponse a κ (fun i => W*ω₂ i) fun i => rc+Δ*s₂ i
      let dist := Real.sqrt (∑' t, (h₁ t-h₂ t)^2)
      (Summable (fun t => (h₁ t-h₂ t)^2) ∧ dist ≤ C*Δ^(2*K-1) ∧
        κ^2*W*|∑ i, ω₁ i*s₁ i^(2*K-1)-∑ i, ω₂ i*s₂ i^(2*K-1)| *Δ^(2*K-1) ≤ dist) ∧
      (Δ < δ → S₂-κ*largest hK q₂ < S₁-κ*largest hK q₁ ∧
        ∀ sbar, S₂-κ*largest hK q₂ ≤ sbar → sbar < S₁-κ*largest hK q₁ →
          (S₂-κ*largest hK q₂ ≤ sbar ∧ ¬ S₁-κ*largest hK q₁ ≤ sbar)) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 →
        (∀ φ : (Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(resetRecord N ⊤ h₁ v) ≤ 1/4 → ∫ y, (1-φ y) ∂(resetRecord N ⊤ h₂ v) ≤ 1/4 →
          (2*zq (1/4)*Real.sqrt v/dist)^2 ≤ N ∧ c*v*(Δ^(4*K-2))⁻¹ ≤ (2*zq (1/4)*Real.sqrt v/dist)^2) ∧
        ∀ A : Set (Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → ℝ), MeasurableSet A →
          (resetRecord N ⊤ h₁ v).real A ≤ 1/4 → (resetRecord N ⊤ h₂ v).real Aᶜ ≤ 1/4 →
          (2*zq (1/4)*Real.sqrt v/dist)^2 ≤ N ∧ c*v*(Δ^(4*K-2))⁻¹ ≤ (2*zq (1/4)*Real.sqrt v/dist)^2 := by
  obtain ⟨_, _, C, hC, δ, hδ, hmain⟩ := appendix_T1_6 hK h₁ h₂ hmom hg hv a κ W rc ha hκ hW hrc
  have hz : 0 < zq (1/4) := zq_pos (by norm_num) (by norm_num)
  refine ⟨(2*zq (1/4)/C)^2, by positivity, C, hC, δ, hδ, fun Δ hΔ hlt hS => ?_⟩
  obtain ⟨⟨hup, hlow⟩, -, hhalt⟩ := hmain Δ hΔ hlt hS
  intro q₁ q₂ S₁ S₂ r₁ r₂ dist
  have hDJ : 0 < Δ^(2*K-1) := pow_pos hΔ _
  have hpart (n : ℕ) : ∑ t ∈ Finset.range n, (r₁ t-r₂ t)^2 ≤ (C*Δ^(2*K-1))^2 :=
    (Real.sqrt_le_left (by positivity)).mp (hup n)
  have hsum : Summable fun t => (r₁ t-r₂ t)^2 := summable_of_sum_range_le (fun _ => sq_nonneg _) hpart
  have hle (n : ℕ) : ∑ t ∈ Finset.range n, (r₁ t-r₂ t)^2 ≤ ∑' t, (r₁ t-r₂ t)^2 :=
    hsum.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hdU : dist ≤ C*Δ^(2*K-1) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hpart⟩
  have hdL : κ^2*W*|∑ i, ω₁ i*s₁ i^(2*K-1)-∑ i, ω₂ i*s₂ i^(2*K-1)| *Δ^(2*K-1) ≤ dist :=
    (hlow (2*K+1) le_rfl).trans (Real.sqrt_le_sqrt (hle _))
  have hg0 : 0 < |∑ i, ω₁ i*s₁ i^(2*K-1)-∑ i, ω₂ i*s₂ i^(2*K-1)| := abs_pos.mpr (sub_ne_zero.mpr hg)
  have hd0 : 0 < dist := lt_of_lt_of_le (by positivity) hdL
  have key (N : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (φ : (Fin N × {t : ℕ // (t:ℕ∞) < ⊤} → ℝ) → ℝ) (hφ : Measurable φ)
      (h01 : ∀ y, φ y ∈ Icc (0:ℝ) 1) (e0 : ∫ y, φ y ∂(resetRecord N ⊤ r₁ v) ≤ 1/4)
      (e1 : ∫ y, (1-φ y) ∂(resetRecord N ⊤ r₂ v) ≤ 1/4) :
      (2*zq (1/4)*Real.sqrt v/dist)^2 ≤ N ∧ (2*zq (1/4)/C)^2*v*(Δ^(4*K-2))⁻¹ ≤ (2*zq (1/4)*Real.sqrt v/dist)^2 := by
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by positivity)
    constructor
    · have h6 := reset_two_point_full N r₁ r₂ v hv _ hle φ hφ h01 e0 e1
      rw [Real.sqrt_mul (Nat.cast_nonneg N)] at h6
      have h7 : 2*zq (1/4)*Real.sqrt v/dist ≤ Real.sqrt N := (div_le_iff₀ hd0).mpr h6
      calc _ ≤ Real.sqrt N^2 := pow_le_pow_left₀ (by positivity) h7 2
        _ = N := Real.sq_sqrt (Nat.cast_nonneg N)
    · have h8 : 2*zq (1/4)*Real.sqrt v/(C*Δ^(2*K-1)) ≤ 2*zq (1/4)*Real.sqrt v/dist :=
        div_le_div_of_nonneg_left (by positivity) hd0 hdU
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h8 2)
      have e2 : Δ^(4*K-2) = (Δ^(2*K-1))^2 := by rw [← pow_mul]; congr 1; omega
      rw [e2, div_pow, div_pow, mul_pow (2*zq (1/4)), Real.sq_sqrt (NNReal.coe_nonneg v), mul_pow C]
      field_simp
  refine ⟨⟨hsum, hdU, hdL⟩, fun h => ⟨(hhalt h).1, fun sbar h1 h2 => ((hhalt h).2 sbar h1 h2).1⟩, fun N v hv =>
    ⟨key N v hv, fun A hA e0 e1 => ?_⟩⟩
  obtain ⟨t1, t2, t3⟩ := indicator_test (resetRecord N ⊤ r₁ v) (resetRecord N ⊤ r₂ v) hA
  exact key N v hv _ (measurable_const.indicator hA) t1 (t2.trans_le e0) (t3.trans_le e1)

end TargetFull

section Uniform

variable {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'} {w r : ι → ℝ} {w' r' : ι' → ℝ} {a κ b b' m : ℝ}

/-- The conclusions of Theorem S4.4 about one pair of economies, with the dependence on `κ` written out: the divergence
rate lies between `c κ² e²` (for `e ≤ δ`) and `C e²`; `n` observations have divergence at most `C n e²`; and a test with
values in `[0, 1]` (a rejection region is the test `1_A`) and both errors at most `1/4` has `n ≥ e⁻²/(2C)`. -/
def PassiveUniform (s : Finset ι) (w r : ι → ℝ) (s' : Finset ι') (w' r' : ι' → ℝ) (a κ c C δ e : ℝ) : Prop :=
  ∀ (σ : ℝ≥0), 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ) (o o' : ℤ),
    PassiveEconomy P s w r a κ σ x → PassiveEconomy P' s' w' r' a κ σ x' →
    (∃ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal/(n:ℝ)) atTop
      (𝓝 I) ∧ I ≤ C*e^2 ∧ (e ≤ δ → c*κ^2*e^2 ≤ I)) ∧
    (∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤ ENNReal.ofReal (C*n*e^2)) ∧
    ∀ (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ), Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(P.map (errorRecord x n o)) ≤ 1/4 → ∫ y, (1-φ y) ∂(P'.map (errorRecord x' n o')) ≤ 1/4 →
      1/(2*C)*(e^2)⁻¹ ≤ n

/-- A test with values in `[0, 1]` of two records gives a rejection region whose errors have a sum at most `1/2`. -/
theorem record_region {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {E : Type*} [MeasurableSpace E] {f : Ω → E} {f' : Ω' → E}
    (hf : AEMeasurable f P) (hf' : AEMeasurable f' P') (φ : E → ℝ) (hφ : Measurable φ) (h01 : ∀ y, φ y ∈ Icc (0:ℝ) 1)
    (h0 : ∫ y, φ y ∂(P.map f) ≤ 1/4) (h1 : ∫ y, (1-φ y) ∂(P'.map f') ≤ 1/4) :
    ∃ A, MeasurableSet A ∧ P.real {ω | f ω ∈ A}+P'.real {ω | f' ω ∉ A} ≤ 1/2 := by
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have : IsProbabilityMeasure (P'.map f') := (Measure.isProbabilityMeasure_map_iff hf').2 inferInstance
  obtain ⟨S, hS, hsum⟩ := Paper1Revision90.threshold_set (P.map f) (P'.map f') φ hφ h01
  refine ⟨S, hS, ?_⟩
  have e1 : (P.map f).real S = P.real {ω | f ω ∈ S} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hf hS]; rfl
  have e2 : (P'.map f').real Sᶜ = P'.real {ω | f' ω ∉ S} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hf' hS.compl]; rfl
  rw [← e1, ← e2]; linarith

/-- Constants free of `(a, κ)` from a bound `G` for `κ E`. -/
theorem gap_uniform (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hb : b < 1) (hb' : b' < 1) (hc : InClass s w r a κ b m)
    (hc' : InClass s' w' r' a κ b' m) (J : ℕ) (hz : ∀ j < J, kernelTap s w r j = kernelTap s' w' r' j) {E g e G δ : ℝ}
    (hE : 0 < E) (he : 0 < e) (hL : ∀ N, ∑ j ∈ Finset.range N, |kernelTap s w r j-kernelTap s' w' r' j| ≤ E*e)
    (hlead : |kernelTap s w r J-kernelTap s' w' r' J| = g*e) (hG : κ*E ≤ G) (hδ : 2*κ*E^2*δ ≤ m^2*g) :
    PassiveUniform.{u, v} s w r s' w' r' a κ (m^2/64*g^2) (512/m^10*G^2) δ e := by
  intro σ hσ Ω Ω' _ _ P P' _ _ x x' o o' hx hx'
  obtain ⟨g1, g2, g3, g4⟩ := pair_rate ha hκ hm hb hb' hc hc' (σ := σ) (by exact_mod_cast hσ) J hz _ hL
  have e1 (n : ℕ) := economy_law hx hσ ha hκ.le hm hb hc n o
  have e2 (n : ℕ) := economy_law hx' hσ ha hκ.le hm hb' hc' n o'
  have hκE : 0 < κ*E := by positivity
  have hG0 : 0 < G := hκE.trans_le hG
  have hsq : (κ*(E*e))^2 ≤ G^2*e^2 := by
    rw [← mul_assoc, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκE.le hG 2) (sq_nonneg e)
  simp_rw [← e1, ← e2] at g1
  refine ⟨⟨_, g1, g2.trans ?_, fun hs => ?_⟩, fun n => ?_, fun n φ hφ h01 h0 h1 => ?_⟩
  · calc 512/m^10*(κ*(E*e))^2 ≤ 512/m^10*(G^2*e^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  · rw [hlead] at g3
    have h1 : (κ*(kernelTap s w r J-kernelTap s' w' r' J))^2 = (κ*(g*e))^2 := by
      rw [mul_pow, ← sq_abs (kernelTap s w r J-kernelTap s' w' r' J), hlead, ← mul_pow]
    rw [h1] at g3
    refine le_trans (le_of_eq (by ring)) (g3 ?_)
    calc (κ*(E*e))^2 = κ/2*e*(2*κ*E^2*e) := by ring
      _ ≤ κ/2*e*(m^2*g) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hδ) (by positivity)
      _ = _ := by ring
  · rw [e1, e2]
    refine (g4 n).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 512/m^10*n*(κ*(E*e))^2 ≤ 512/m^10*n*(G^2*e^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  · obtain ⟨A, hA, hsum⟩ := record_region P P' (economy_aemeasurable hx n o) (economy_aemeasurable hx' n o')
      φ hφ h01 h0 h1
    have h3 := pair_test ha hκ hm hb hb' hc hc' hσ _ hL P P' hx hx' o o' n _ _ (by linarith) A hA le_rfl le_rfl
    have h4 : (1:ℝ)/2 ≤ 512/m^10*G^2*e^2*n := by
      have h5 : (1/2:ℝ)^2 ≤ (1-P.real {ω | errorRecord x n o ω ∈ A}-P'.real {ω | errorRecord x' n o' ω ∉ A})^2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have h6 : 512/m^10*n*(κ*(E*e))^2 ≤ 512/m^10*n*(G^2*e^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h7 : 512/m^10*G^2*e^2*n = 512/m^10*n*(G^2*e^2) := by ring
      rw [h7]; linarith
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]; linarith

end Uniform

section PartOne

/-- The pair of part (i): budgets, kernel gap and its first value, for every `(a, κ)`. -/
theorem pair_i_facts {q ηmin ηbar δ : ℝ} (hq : 0 < q) (hη : 0 < ηmin) (hδ : 0 < δ) (hlo : ηmin ≤ ηbar-δ)
    (hhi : ηbar+δ ≤ 1) :
    let q₁ : Fin 2 → ℝ := fun _ => q/2
    let η₁ : Fin 2 → ℝ := ![ηbar-δ, ηbar+δ]
    let q₀ : Fin 1 → ℝ := fun _ => q
    let η₀ : Fin 1 → ℝ := fun _ => ηbar
    let k₁ := kernelTap Finset.univ (fun i => q₁ i*η₁ i) fun i => 1-η₁ i
    let k₀ := kernelTap Finset.univ (fun i => q₀ i*η₀ i) fun i => 1-η₀ i
    ((∀ j < 2, ∑ i, q₁ i*η₁ i^j = ∑ i, q₀ i*η₀ i^j) ∧ ∑ i, q₁ i*η₁ i^2-∑ i, q₀ i*η₀ i^2 = q*δ^2) ∧
    (∀ a κ m : ℝ, a+κ*q ≤ 1-m → InClass Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) a κ (1-ηmin) m ∧
      InClass Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) a κ (1-ηmin) m) ∧
    (∀ j < 1, k₁ j = k₀ j) ∧ (∀ N, ∑ j ∈ Finset.range N, |k₁ j-k₀ j| ≤ 4*q/ηmin^3*δ^2) ∧ |k₁ 1-k₀ 1| = q*δ^2 := by
  intro q₁ η₁ q₀ η₀ k₁ k₀
  have hη₁ : ∀ i, ηmin ≤ η₁ i ∧ η₁ i ≤ 1 := fun i => by fin_cases i <;> simp [η₁] <;> constructor <;> linarith
  set r := 1-ηbar with hr
  let D : ℕ → ℝ := fun j => ∑ i : Fin 2, q₁ i*(1-η₁ i)^j-∑ i : Fin 1, q₀ i*(1-η₀ i)^j
  have hDsum (N : ℕ) : ∑ j ∈ Finset.range N, |D j| ≤ 2*q*δ^2/ηmin^3 := by
    have h := p1_matched_kernel_gap_l1 (fun _ : Fin 2 => q/2) ![1, -1] (fun _ : Fin 1 => q) (fun _ => 0) r δ q 2 hδ.le
      (by rw [abs_of_nonneg (by linarith)]; linarith) (fun _ => by positivity) (fun _ => hq.le)
          (by rw [Fin.sum_univ_two]; linarith) (by simp)
      (fun i => by fin_cases i <;> simp) (fun _ => by simp) (fun j hj => by
        rw [Fin.sum_univ_two, Fin.sum_univ_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        interval_cases j <;> ring) N
    rw [abs_of_nonneg (by linarith : 0 ≤ r)] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.trans ?_)
    · simp only [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2
      · congr 2 <;> rw [hr] <;> ring_nf
      · rw [hr]; ring_nf
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hη.le (by linarith) _)
  have hk (j : ℕ) : kernelTap Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) j-
      kernelTap Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) j = D j-D (j+1) := by
    have e1 := activity_tap q₁ (fun i => 1-η₁ i) j
    have e2 := activity_tap q₀ (fun i => 1-η₀ i) j
    simp only [sub_sub_cancel] at e1 e2
    rw [e1, e2]; simp only [D]; ring
  have hD0 : D 0 = 0 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]
  have hD1 : D 1 = 0 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]; ring
  have hD2 : D 2 = q*δ^2 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]; ring
  refine ⟨⟨fun j hj => ?_, ?_⟩, fun a κ m hS => ?_, fun j hj => ?_, fun N => ?_, ?_⟩
  · interval_cases j <;> simp only [q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
      ring
  · simp only [q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hcl₁ : InClass Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) a κ (1-ηmin) m := by
      have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := q₁) (r := fun i => 1-η₁ i)
        (fun _ => by simp only [q₁]; positivity) (fun i => ⟨by linarith [(hη₁ i).2], by linarith [(hη₁ i).1]⟩)
            (by linarith)
        (by rw [show ∑ i, q₁ i = q by simp only [q₁, Fin.sum_univ_two]; ring]; exact hS)
      simpa only [sub_sub_cancel] using this
    have hcl₀ : InClass Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) a κ (1-ηmin) m := by
      have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := q₀) (r := fun i => 1-η₀ i)
        (fun _ => hq.le) (fun i => ⟨by simp only [η₀]; linarith, by simp only [η₀]; linarith⟩) (by linarith)
        (by simpa [q₀] using hS)
      simpa only [sub_sub_cancel] using this
    exact ⟨hcl₁, hcl₀⟩
  · obtain rfl : j = 0 := by omega
    exact sub_eq_zero.mp (by rw [hk, hD0, hD1, sub_zero])
  · simp only [k₁, k₀, hk]
    refine (diff_gap hDsum N).trans (le_of_eq ?_); ring
  · rw [hk, hD1, hD2, zero_sub, abs_neg, abs_of_pos (by positivity)]

/-- **Theorem S4.4(i) with constants free of `(a, κ)`.** They depend on the activity `q`, the margin `m` and the
smallest rate; the lower constant is multiplied by `κ²`, which cannot be avoided (`supp_S4_4_no_free_lower`). -/
theorem supp_S4_4_i_uniform (q m ηmin : ℝ) (hq : 0 < q) (hm : 0 < m) (hη : 0 < ηmin) :
    ∃ c > 0, ∃ C > 0, ∃ δ₀ > 0, ∀ a κ : ℝ, 0 ≤ a → 0 < κ → a+κ*q ≤ 1-m → ∀ ηbar δ : ℝ, 0 < δ → ηmin ≤ ηbar-δ →
      ηbar+δ ≤ 1 →
      let q₁ : Fin 2 → ℝ := fun _ => q/2
      let η₁ : Fin 2 → ℝ := ![ηbar-δ, ηbar+δ]
      let q₀ : Fin 1 → ℝ := fun _ => q
      let η₀ : Fin 1 → ℝ := fun _ => ηbar
      PassiveUniform.{u, v} Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) Finset.univ (fun i => q₀ i*η₀ i)
        (fun i => 1-η₀ i) a κ c C δ₀ (δ^2) := by
  refine ⟨m^2/64*q^2, by positivity, 512/m^10*(4/ηmin^3)^2, by positivity, m^2*ηmin^6/32, by positivity, ?_⟩
  intro a κ ha hκ hS ηbar δ hδ hlo hhi q₁ η₁ q₀ η₀
  obtain ⟨-, hc, hz, hL, hl⟩ := pair_i_facts hq hη hδ hlo hhi
  obtain ⟨hc₁, hc₀⟩ := hc a κ m hS
  have hκq : κ*q ≤ 1 := by linarith
  refine gap_uniform ha hκ hm (by linarith) (by linarith) hc₁ hc₀ 1 hz (by positivity) (by positivity) hL hl ?_ ?_
  · calc κ*(4*q/ηmin^3) = 4/ηmin^3*(κ*q) := by ring
      _ ≤ 4/ηmin^3*1 := mul_le_mul_of_nonneg_left hκq (by positivity)
      _ = _ := mul_one _
  · calc 2*κ*(4*q/ηmin^3)^2*(m^2*ηmin^6/32) = m^2*q*(κ*q) := by field_simp; ring
      _ ≤ m^2*q*1 := mul_le_mul_of_nonneg_left hκq (by positivity)
      _ = _ := mul_one _

/-- **No lower constant free of `κ`.** Fix the persistence, the activity, the margin and the smallest rate. There are no
`c > 0` and `δ₀ > 0` such that for every `κ > 0` within the budget and every pair of part (i) with `δ² ≤ δ₀` the
divergence rate is at least `c δ⁴`. So the constants of the lower bounds on `I` in Theorem S4.4 depend on `κ`. -/
theorem supp_S4_4_no_free_lower (a q m ηmin : ℝ) (ha : 0 ≤ a) (hq : 0 < q) (hm : 0 < m) (ham : a < 1-m) (hη : 0 < ηmin)
    (hη1 : ηmin < 1) :
    ¬ ∃ c > 0, ∃ δ₀ > 0, ∀ κ : ℝ, 0 < κ → a+κ*q ≤ 1-m → ∀ ηbar δ : ℝ, 0 < δ → δ^2 ≤ δ₀ → ηmin ≤ ηbar-δ → ηbar+δ ≤ 1 →
      let q₁ : Fin 2 → ℝ := fun _ => q/2
      let η₁ : Fin 2 → ℝ := ![ηbar-δ, ηbar+δ]
      let q₀ : Fin 1 → ℝ := fun _ => q
      let η₀ : Fin 1 → ℝ := fun _ => ηbar
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P]
        [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ),
        PassiveEconomy P Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) a κ 1 x →
        PassiveEconomy P' Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) a κ 1 x' →
        ∀ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n 0)) (P'.map (errorRecord x' n 0))).toReal/(n:ℝ)) atTop
          (𝓝 I) → c*(δ^2)^2 ≤ I := by
  rintro ⟨c, hc, δ₀, hδ₀, h⟩
  set M := 512/m^10*(4*q/ηmin^3)^2 with hM
  have hMp : 0 < M := by positivity
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ > 0, κ ≤ 1 ∧ a+κ*q ≤ 1-m ∧ M*κ < c := by
    refine ⟨min 1 (min ((1-m-a)/q) (c/(2*M))), by have : 0 < 1-m-a := by linarith
                                                  positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 := (min_le_right 1 _).trans (min_le_left ((1-m-a)/q) (c/(2*M)))
      rw [le_div_iff₀ hq] at h1; linarith
    · have h1 := (min_le_right 1 _).trans (min_le_right ((1-m-a)/q) (c/(2*M)))
      rw [le_div_iff₀ (by positivity)] at h1; linarith
  set δ := min ((1-ηmin)/2) δ₀ with hδd
  have hδ : 0 < δ := lt_min (by linarith) hδ₀
  have hδ1 : δ ≤ (1-ηmin)/2 := min_le_left _ _
  have hδ2 : δ^2 ≤ δ₀ := by
    have h1 : δ ≤ δ₀ := min_le_right _ _
    nlinarith
  have hlo : ηmin ≤ (1+ηmin)/2-δ := by linarith
  have hhi : (1+ηmin)/2+δ ≤ 1 := by linarith
  obtain ⟨-, hcl, hz, hL, -⟩ := pair_i_facts hq hη hδ hlo hhi
  obtain ⟨hc₁, hc₀⟩ := hcl a κ m hκ2
  obtain ⟨Ω, _, P, _, ξ, hξ⟩ := Paper1Revision88.gaussianShocks_exist 1
  obtain ⟨x, hx⟩ := economy_exists hξ ha hκ.le hm (by linarith) hc₁
  obtain ⟨x', hx'⟩ := economy_exists hξ ha hκ.le hm (by linarith) hc₀
  obtain ⟨g1, g2, -, -⟩ := pair_rate ha hκ hm (by linarith) (by linarith) hc₁ hc₀ (σ := (1:ℝ≥0)) (by norm_num) 1 hz _ hL
  have e1 (n : ℕ) := economy_law hx one_pos ha hκ.le hm (by linarith) hc₁ n 0
  have e2 (n : ℕ) := economy_law hx' one_pos ha hκ.le hm (by linarith) hc₀ n 0
  simp_rw [← e1, ← e2] at g1
  have h2 := (h κ hκ hκ2 ((1+ηmin)/2) δ hδ hδ2 hlo hhi Ω Ω P P x x' hx hx' _ g1).trans g2
  have h3 : 512/m^10*(κ*(4*q/ηmin^3*δ^2))^2 = M*κ*κ*(δ^2)^2 := by rw [hM]; ring
  rw [h3] at h2
  have h4 : M*κ*κ ≤ M*κ*1 := mul_le_mul_of_nonneg_left hκ1 (by positivity)
  have h5 : 0 < (δ^2)^2 := by positivity
  nlinarith

end PartOne

section PartTwo

/-- The pair of part (ii), for both readings of its weights and every `(a, κ)`. -/
theorem pair_ii_facts {q ηmin τ ηbar Δ : ℝ} (hq : 0 < q) (hη : 0 < ηmin) (hτ : 0 < τ) (hτq : τ < q/2) (hΔ : 0 < Δ)
    (hlo : ηmin ≤ ηbar-shareP q τ*Δ) (hhi : ηbar+shareP q τ*Δ ≤ 1) :
    let w₀ : Fin 2 → ℝ := ![q*shareM q τ, q*shareP q τ]
    let η₀ : Fin 2 → ℝ := ![ηbar-shareP q τ*Δ, ηbar+shareM q τ*Δ]
    let w₁ : Fin 2 → ℝ := ![q*shareP q τ, q*shareM q τ]
    let η₁ : Fin 2 → ℝ := ![ηbar-shareM q τ*Δ, ηbar+shareP q τ*Δ]
    let e := τ*(4*shareM q τ*shareP q τ)*Δ^3
    let k₁ := kernelTap Finset.univ w₁ fun i => 1-η₁ i
    let k₀ := kernelTap Finset.univ w₀ fun i => 1-η₀ i
    let K₁ := kernelTap Finset.univ (fun i => w₁ i*η₁ i) fun i => 1-η₁ i
    let K₀ := kernelTap Finset.univ (fun i => w₀ i*η₀ i) fun i => 1-η₀ i
    0 < e ∧ q ≤ ∑ i, w₁ i/η₁ i ∧
    (∀ a κ m : ℝ, a+κ*∑ i, w₁ i/η₁ i ≤ 1-m → a+κ*∑ i, w₀ i/η₀ i ≤ 1-m →
      InClass Finset.univ w₁ (fun i => 1-η₁ i) a κ (1-ηmin) m ∧ InClass Finset.univ w₀ (fun i => 1-η₀ i) a κ (1-ηmin) m)
          ∧
    (∀ a κ m : ℝ, a+κ*q ≤ 1-m → InClass Finset.univ (fun i => w₁ i*η₁ i) (fun i => 1-η₁ i) a κ (1-ηmin) m ∧
      InClass Finset.univ (fun i => w₀ i*η₀ i) (fun i => 1-η₀ i) a κ (1-ηmin) m) ∧
    ((∀ j < 3, k₁ j = k₀ j) ∧ (∀ N, ∑ j ∈ Finset.range N, |k₁ j-k₀ j| ≤ 4/ηmin^4*e) ∧ |k₁ 3-k₀ 3| = 1*e) ∧
    (∀ j < 2, K₁ j = K₀ j) ∧ (∀ N, ∑ j ∈ Finset.range N, |K₁ j-K₀ j| ≤ 4/ηmin^4*e) ∧ |K₁ 2-K₀ 2| = 1*e := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := shares hq hτ hτq
  set pm := shareM q τ
  set pp := shareP q τ
  have hpp : 0 < pp := p1.trans_le p2
  intro w₀ η₀ w₁ η₁ e k₁ k₀ K₁ K₀
  have he : 0 < e := by positivity
  set r := 1-ηbar with hr
  have hr0 : 0 ≤ r := by have : 0 < pp*Δ := by positivity
                         linarith
  have hmΔ : pm*Δ ≤ pp*Δ := mul_le_mul_of_nonneg_right p2 hΔ.le
  have hpmΔ : 0 < pm*Δ := by positivity
  have hη₀ : ∀ i, ηmin ≤ η₀ i ∧ η₀ i ≤ 1 := fun i => by fin_cases i <;> simp [η₀] <;> constructor <;> linarith
  have hη₁ : ∀ i, ηmin ≤ η₁ i ∧ η₁ i ≤ 1 := fun i => by fin_cases i <;> simp [η₁] <;> constructor <;> linarith
  have hw₀ : ∀ i, 0 ≤ w₀ i := fun i => by fin_cases i <;> simp [w₀] <;> positivity
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i => by fin_cases i <;> simp [w₁] <;> positivity
  let D : ℕ → ℝ := fun j => ∑ i : Fin 2, w₁ i*(1-η₁ i)^j-∑ i : Fin 2, w₀ i*(1-η₀ i)^j
  have hDe (j : ℕ) : D j = (q*pp*(r+pm*Δ)^j+q*pm*(r-pp*Δ)^j)-(q*pm*(r+pp*Δ)^j+q*pp*(r-pm*Δ)^j) := by
    simp only [D, w₁, η₁, w₀, η₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hr]; ring_nf
  have hDb (j : ℕ) : |D j| ≤ if 3 ≤ j then 2*(2*q*pm*pp*(pp-pm))*Δ^3*pp*((j.choose 3:ℝ)*(r+pp*Δ)^(j-3)) else 0 := by
    rw [hDe]; exact tau_gap_bound q pm pp r Δ hq.le p1.le p2 hr0 hΔ.le j
  have hR0 : 0 < r+pp*Δ := by have : 0 < pp*Δ := by positivity
                              linarith
  have hR1 : r+pp*Δ ≤ 1-ηmin := by linarith
  have hDsum (N : ℕ) : ∑ j ∈ Finset.range N, |D j| ≤ 2/ηmin^4*e := by
    have hg := p1_choose_geom_sum_le (r+pp*Δ) hR0.le (by linarith) 3 N
    calc ∑ j ∈ Finset.range N, |D j| ≤
        ∑ j ∈ Finset.range N, 2*e*pp/(r+pp*Δ)^3*((j.choose 3:ℝ)*(r+pp*Δ)^j) := by
          refine Finset.sum_le_sum fun j _ => (hDb j).trans ?_
          split_ifs with hj
          · obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
            rw [p5, show n+3-3 = n by omega, pow_add (r+pp*Δ) n 3]
            apply le_of_eq; simp only [e]; field_simp
          · positivity
      _ ≤ 2*e*pp/(r+pp*Δ)^3*((r+pp*Δ)^3/(1-(r+pp*Δ))^(3+1)) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2*e*pp/(1-(r+pp*Δ))^4 := by field_simp
      _ ≤ 2*e*1/ηmin^4 := by
          have h5 : ηmin ≤ 1-(r+pp*Δ) := by linarith
          gcongr
      _ = _ := by ring
  have hDz (j : ℕ) (hj : j < 3) : D j = 0 := by
    have := hDb j; rw [ite_eq_right (by omega)] at this; exact abs_nonpos_iff.mp this
  have hD3 : D 3 = -e := by
    have e1 : D 3 = -(2*q*pm*pp*(pp-pm)*(pm+pp))*Δ^3 := by rw [hDe]; ring
    rw [e1, p4, mul_one, p5]; simp only [e]; ring
  have hq2 : q*pp+q*pm = q := by rw [← mul_add, add_comm, p4, mul_one]
  have hk (j : ℕ) : kernelTap Finset.univ (fun i => w₁ i*η₁ i) (fun i => 1-η₁ i) j-
      kernelTap Finset.univ (fun i => w₀ i*η₀ i) (fun i => 1-η₀ i) j = D j-D (j+1) := by
    have e1 := activity_tap w₁ (fun i => 1-η₁ i) j
    have e2 := activity_tap w₀ (fun i => 1-η₀ i) j
    simp only [sub_sub_cancel] at e1 e2
    rw [e1, e2]; simp only [D]; ring
  have hsum₁ : ∑ i, w₁ i = q := by simpa [w₁, Fin.sum_univ_two] using hq2
  refine ⟨he, ?_, fun a κ m hS₁ hS₀ => ?_, fun a κ m hS => ?_, ⟨fun j hj => sub_eq_zero.mp (hDz j hj), fun N => ?_, ?_⟩,
    fun j hj => sub_eq_zero.mp (by rw [hk, hDz j (by omega), hDz (j+1) (by omega), sub_zero]), fun N => ?_, ?_⟩
  · rw [← hsum₁]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ (hη.trans_le (hη₁ i).1)]
    exact mul_le_of_le_one_right (hw₁ i) (hη₁ i).2
  · have hcl {w η : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hη' : ∀ i, ηmin ≤ η i ∧ η i ≤ 1) (hS : a+κ*∑ i, w i/η i ≤ 1-m) :
        InClass Finset.univ w (fun i => 1-η i) a κ (1-ηmin) m :=
      ⟨fun i _ => hw i, fun i _ => ⟨by linarith [(hη' i).2], by linarith [(hη' i).1]⟩, by simpa only [sub_sub_cancel]
          using hS⟩
    exact ⟨hcl hw₁ hη₁ hS₁, hcl hw₀ hη₀ hS₀⟩
  · have hsum₀ : ∑ i, w₀ i = q := by simpa [w₀, Fin.sum_univ_two, add_comm] using hq2
    have hcl {w η : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hη' : ∀ i, ηmin ≤ η i ∧ η i ≤ 1) (hs : ∑ i, w i = q) :
        InClass Finset.univ (fun i => w i*η i) (fun i => 1-η i) a κ (1-ηmin) m := by
      have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := w) (r := fun i => 1-η i) hw
        (fun i => ⟨by linarith [(hη' i).2], by linarith [(hη' i).1]⟩) (by linarith) (by rw [hs]; exact hS)
      simpa only [sub_sub_cancel] using this
    exact ⟨hcl hw₁ hη₁ hsum₁, hcl hw₀ hη₀ hsum₀⟩
  · refine (hDsum N).trans (mul_le_mul_of_nonneg_right ?_ he.le)
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · change |D 3| = _; rw [hD3, abs_neg, abs_of_pos he, one_mul]
  · simp only [K₁, K₀, hk]
    exact (diff_gap hDsum N).trans (le_of_eq (by ring))
  · rw [hk, hDz 2 (by norm_num), hD3, zero_sub, neg_neg, abs_of_pos he, one_mul]

/-- **Theorem S4.4(ii) with constants free of `(a, κ)` and of `τ`**, for both readings of the weights. They depend on
the total weight `q`, the margin `m` and the smallest rate; the lower constant is multiplied by `κ²`. The gap is `e = τ
(4p₋p₊) Δ³`; `e² ≤ τ² Δ⁶` (`supp_S4_4_ii_uniform`), so tests need `n ≥ τ⁻² Δ⁻⁶/(2C)`. -/
theorem supp_S4_4_ii_free (q m ηmin : ℝ) (hq : 0 < q) (hm : 0 < m) (hη : 0 < ηmin) :
    ∃ c > 0, ∃ C > 0, ∃ δ₀ > 0, ∀ a κ : ℝ, 0 ≤ a → 0 < κ → ∀ τ ηbar Δ : ℝ, 0 < τ → τ < q/2 → 0 < Δ →
      ηmin ≤ ηbar-shareP q τ*Δ → ηbar+shareP q τ*Δ ≤ 1 →
      let w₀ : Fin 2 → ℝ := ![q*shareM q τ, q*shareP q τ]
      let η₀ : Fin 2 → ℝ := ![ηbar-shareP q τ*Δ, ηbar+shareM q τ*Δ]
      let w₁ : Fin 2 → ℝ := ![q*shareP q τ, q*shareM q τ]
      let η₁ : Fin 2 → ℝ := ![ηbar-shareM q τ*Δ, ηbar+shareP q τ*Δ]
      let e := τ*(4*shareM q τ*shareP q τ)*Δ^3
      (a+κ*∑ i, w₁ i/η₁ i ≤ 1-m → a+κ*∑ i, w₀ i/η₀ i ≤ 1-m →
        PassiveUniform.{u, v} Finset.univ w₁ (fun i => 1-η₁ i) Finset.univ w₀ (fun i => 1-η₀ i) a κ c C δ₀ e) ∧
      (a+κ*q ≤ 1-m → PassiveUniform.{u, v} Finset.univ (fun i => w₁ i*η₁ i) (fun i => 1-η₁ i) Finset.univ
        (fun i => w₀ i*η₀ i) (fun i => 1-η₀ i) a κ c C δ₀ e) := by
  refine ⟨m^2/64*1^2, by positivity, 512/m^10*(4/(ηmin^4*q))^2, by positivity, m^2*q*ηmin^8/32, by positivity, ?_⟩
  intro a κ ha hκ τ ηbar Δ hτ hτq hΔ hlo hhi w₀ η₀ w₁ η₁ e
  obtain ⟨he, hqw, hcm, hca, ⟨z1, L1, l1⟩, z2, L2, l2⟩ := pair_ii_facts hq hη hτ hτq hΔ hlo hhi
  have b1 (h : κ*q ≤ 1) : κ*(4/ηmin^4) ≤ 4/(ηmin^4*q) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc κ*4*(ηmin^4*q) = 4*ηmin^4*(κ*q) := by ring
      _ ≤ 4*ηmin^4*1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := mul_one _
  have b2 (h : κ*q ≤ 1) : 2*κ*(4/ηmin^4)^2*(m^2*q*ηmin^8/32) ≤ m^2*1 := by
    calc 2*κ*(4/ηmin^4)^2*(m^2*q*ηmin^8/32) = m^2*(κ*q) := by field_simp; ring
      _ ≤ m^2*1 := mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨fun hS₁ hS₀ => ?_, fun hS => ?_⟩
  · have h : κ*q ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hqw hκ.le]
    obtain ⟨c1, c0⟩ := hcm a κ m hS₁ hS₀
    exact gap_uniform ha hκ hm (by linarith) (by linarith) c1 c0 3 z1 (by positivity) he L1 l1 (b1 h) (b2 h)
  · have h : κ*q ≤ 1 := by linarith
    obtain ⟨c1, c0⟩ := hca a κ m hS
    exact gap_uniform ha hκ hm (by linarith) (by linarith) c1 c0 2 z2 (by positivity) he L2 l2 (b1 h) (b2 h)

end PartTwo

section PartThree

/-- **Theorem S4.4(iii) with constants free of `(a, κ)` and of the center.** They depend on `K`, the total weight `W`,
the margin `m` and a lower bound `ηmin` for the adaptation rates; the lower constant is multiplied by `κ²`. Both
directions of the divergence. -/
theorem supp_S4_4_iii_uniform {K : ℕ} (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG)
    (hR : RadauRule K sR ωR) (W m ηmin : ℝ) (hW : 0 < W) (hm : 0 < m) (hη : 0 < ηmin) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ a κ rc Δ : ℝ, 0 ≤ a → 0 < κ → 0 < Δ → 0 < rc-Δ → rc+Δ ≤ 1-ηmin →
      a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      PassiveUniform.{u, v} Finset.univ (fun i => W*ωG i) (fun i => rc+Δ*sG i) Finset.univ (fun i => W*ωR i)
        (fun i => rc+Δ*sR i) a κ c C δ (Δ^(2*K-1)) ∧
      PassiveUniform.{v, u} Finset.univ (fun i => W*ωR i) (fun i => rc+Δ*sR i) Finset.univ (fun i => W*ωG i)
        (fun i => rc+Δ*sG i) a κ c C δ (Δ^(2*K-1)) := by
  have hK1 : 1 ≤ K := by omega
  have hg := momentGap_pos hK1
  have hmom := rules_match hK1 hG hR
  have hgap := (appendix_T2_1_gap hK1 hG hR).2
  set H := ηmin^(2*K-1+1) with hH
  have hHp : 0 < H := by positivity
  refine ⟨m^2/64*(W*momentGap K)^2, by positivity, 512/m^10*(2/H)^2, by positivity, m^2*momentGap K*H^2/8,
      by positivity, ?_⟩
  intro a κ rc Δ ha hκ hΔ hlo hhi hS
  have h0 : Δ ≤ rc := by linarith
  have h1 : rc+Δ < 1 := by linarith
  have uG := hG.unit hK
  have uR := hR.unit hK
  have hcG := window_class (a := a) (m := m) hκ hW hΔ h0 h1 hS uG
  have hcR := window_class (a := a) (m := m) hκ hW hΔ h0 h1 hS uR
  have hκW : κ*W ≤ 1 := by linarith [window_margin ha hm h1 hS]
  have hL (N : ℕ) := (window_gap hW hΔ h0 h1 uG uR (2*K-1) hmom N).trans (show _ ≤ 2*W/H*Δ^(2*K-1) by
    have h2 : 1/(1-(rc+Δ))^(2*K-1+1) ≤ 1/H :=
      one_div_le_one_div_of_le hHp (pow_le_pow_left₀ hη.le (by linarith) _)
    calc _ ≤ 2*W*Δ^(2*K-1)*(1/H) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring)
  have hlead := window_lead (W := W) (rc := rc) (Δ := Δ) (2*K-1) hmom
  rw [hgap] at hlead
  have hpos : 0 < W*momentGap K*Δ^(2*K-1) := by positivity
  have b1 : κ*(2*W/H) ≤ 2/H := by
    calc κ*(2*W/H) = 2/H*(κ*W) := by ring
      _ ≤ 2/H*1 := mul_le_mul_of_nonneg_left hκW (by positivity)
      _ = _ := mul_one _
  have b2 : 2*κ*(2*W/H)^2*(m^2*momentGap K*H^2/8) ≤ m^2*(W*momentGap K) := by
    calc 2*κ*(2*W/H)^2*(m^2*momentGap K*H^2/8) = m^2*(W*momentGap K)*(κ*W) := by field_simp; ring
      _ ≤ m^2*(W*momentGap K)*1 := mul_le_mul_of_nonneg_left hκW (by positivity)
      _ = _ := mul_one _
  constructor
  · exact gap_uniform ha hκ hm h1 h1 hcG hcR (2*K-1) (window_low (2*K-1) hmom) (by positivity) (pow_pos hΔ _) hL
      (by rw [hlead, abs_of_pos hpos]) b1 b2
  · exact gap_uniform ha hκ hm h1 h1 hcR hcG (2*K-1) (fun j hj => (window_low (2*K-1) hmom j hj).symm) (by positivity)
      (pow_pos hΔ _) (fun N => by simpa only [abs_sub_comm] using hL N) (by rw [abs_sub_comm, hlead, abs_of_pos hpos])
          b1 b2

end PartThree

section Randomized

variable {K : ℕ}

/-- **Theorem 6.1(i) for tests with values in `[0, 1]`.** -/
theorem main_6_1_i_randomized (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc m : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) :
    ∃ c > 0, ∀ Δ : ℝ, 0 < Δ → 0 < rc-Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      ∀ (σ : ℝ≥0), 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
        (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ)
            (o o' : ℤ),
        PassiveEconomy P Finset.univ (fun i => W*ωG i) (fun i => rc+Δ*sG i) a κ σ x →
        PassiveEconomy P' Finset.univ (fun i => W*ωR i) (fun i => rc+Δ*sR i) a κ σ x' →
        ∀ (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ), Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(P.map (errorRecord x n o)) ≤ 1/4 → ∫ y, (1-φ y) ∂(P'.map (errorRecord x' n o')) ≤ 1/4 →
          c*(Δ^(4*K-2))⁻¹ ≤ n := by
  have hκW : 0 < κ*W := mul_pos hκ hW
  obtain ⟨c, hc, C, hC, δ, hδ, h⟩ := supp_S4_4_iii_uniform.{u, v} hK hG hR W m (κ*W) hW hm hκW
  refine ⟨1/(2*C), by positivity, fun Δ hΔ hlo h1 hS σ hσ _ _ _ _ P P' _ _ x x' o o' hx hx' n φ hφ h01 e0 e1 => ?_⟩
  have h2 := (h a κ rc Δ ha hκ hΔ hlo (by linarith [window_margin ha hm h1 hS]) hS).1 σ hσ P P' x x' o o' hx hx'
  have e2 : Δ^(4*K-2) = (Δ^(2*K-1))^2 := by rw [← pow_mul]; congr 1; omega
  rw [e2]; exact h2.2.2 n φ hφ h01 e0 e1

/-- **Theorem 6.1(ii) for tests with values in `[0, 1]`**, for reset records of any depth, `T = ∞` included. -/
theorem main_6_1_ii_randomized (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc m : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) :
    ∃ c > 0, ∀ Δ : ℝ, 0 < Δ → 0 < rc-Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → ℝ, Measurable φ →
        (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(resetRecord N T (resetResponse a κ (fun i => W*ωG i) fun i => rc+Δ*sG i) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(resetRecord N T (resetResponse a κ (fun i => W*ωR i) fun i => rc+Δ*sR i) v) ≤ 1/4 →
        c*v*(Δ^(4*K-2))⁻¹ ≤ N := by
  have hCp := respConst_pos hκ hW hm (2*K-1)
  refine ⟨1/respConst κ W m (2*K-1)^2, by positivity, fun Δ hΔ hlo h1 hS N T v hv φ hφ h01 e0 e1 => ?_⟩
  have h0 : Δ ≤ rc := by linarith
  obtain ⟨-, -, -, -, h⟩ := window_reset_budget (hG.unit hK) (hR.unit hK) (2*K-1) (rules_match (by omega) hG hR)
      ha hκ hW hm
    hΔ h0 h1 (window_margin ha hm h1 hS) (window_class hκ hW hΔ h0 h1 hS (hG.unit hK)).2.2
    (window_class hκ hW hΔ h0 h1 hS (hR.unit hK)).2.2
  obtain ⟨S, hS', hsum⟩ := Paper1Revision90.threshold_set (resetRecord N T (resetResponse a κ (fun i => W*ωG i) fun i =>
    rc+Δ*sG i) v) (resetRecord N T (resetResponse a κ (fun i => W*ωR i) fun i => rc+Δ*sR i) v) φ hφ h01
  refine le_trans ?_ (h N T v hv _ _ (by linarith) S hS' le_rfl le_rfl)
  have e2 : 2*(2*K-1) = 4*K-2 := by omega
  rw [e2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (NNReal.coe_nonneg v)) (by positivity)
  nlinarith

end Randomized

end Paper1Revision95A
