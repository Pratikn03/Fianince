import PublicationRevision52a
import CurrentProofs.Paper1GaussianHCR

/-!
# Paper 1, revision 52b: Proposition T1.1 (`n:interv`) and Corollary T1.2 (`n:decisionloss`) without hypotheses

Technical Appendix, Proposition `n:interv` (iii): if the observation laws of two populations lie within total
variation `δ`, any rule that takes the action with probability `p` where it is safe takes it with probability at
least `p - δ` where it is not safe. `Paper1Revision8.interv_tv` took `|p_safe - p_unsafe| ≤ δ` as a hypothesis; here it
is proved for every randomized observation-based rule (a measurable map into `[0, 1]`), from the definition of total
variation (`interv_rule_tv`). Part (ii) is `interv_rule_same`.

Corollary `n:decisionloss`: every (randomized) decision rule has average loss
`R ≥ min(b, c)/2 · (1 - TV(P₀, P₁)) ≥ min(b, c)/2 · [1 - √(KL(P₀ ‖ P₁)/2)]₊` (`decision_loss_chain`, with the
divergence in `[0, ∞]`); under `KL ≤ C T Δ^(4K-2)`, `R ≤ ε min(b, c)` (`ε < 1/2`) forces
`T ≥ 2(1 - 2ε)²/(C Δ^(4K-2))` (`decision_record_length_kl`); and under `N` independent Gaussian class-tagged
measurements with covariance `τ² I` and mean separation `d ≠ 0`, the likelihood-ratio rule has
`R_tag ≤ ½ max(b, c) exp(-N ‖d‖²/(8 τ²))` (`decision_tag_loss_lr`). Pinsker's inequality and the Gaussian tail are
proved in `PublicationRevision52a`; nothing is assumed.

Tagged measurements are represented coordinatewise: `N` vectors in `ℝ^m` with covariance `τ² I` are `N m`
independent real coordinates with variance `τ²` (`gaussianRecordLaw`, mean `tagMean`). The likelihood-ratio rule is
defined from the project's likelihood ratio `CurrentMM.recordLR`, which is `dP₁/dP₀`
(`CurrentMM.p1_record_withDensity`, restated as `recordLR_is_likelihood_ratio`).
-/

namespace Paper1Revision52

open MeasureTheory ProbabilityTheory InformationTheory Real Set CurrentMM
open scoped ENNReal NNReal

/-! ### Proposition `n:interv` -/

section Interv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition `n:interv` (iii).** If `TV(P_safe, P_unsafe) ≤ δ`, every randomized rule `act : Ω → [0, 1]`
(probability of taking the action) satisfies `∫ act dP_unsafe ≥ ∫ act dP_safe - δ`. -/
theorem interv_rule_tv (Psafe Punsafe : Measure Ω) [IsProbabilityMeasure Psafe] [IsProbabilityMeasure Punsafe]
    {δ : ℝ} (hδ : tvDist Psafe Punsafe ≤ δ) (act : Ω → ℝ) (hm : Measurable act) (h0 : ∀ x, 0 ≤ act x)
    (h1 : ∀ x, act x ≤ 1) :
    ∫ x, act x ∂Psafe - δ ≤ ∫ x, act x ∂Punsafe := by
  have h := abs_integral_sub_le_tvDist Psafe Punsafe act hm h0 h1
  have := le_abs_self (∫ x, act x ∂Psafe - ∫ x, act x ∂Punsafe)
  linarith

/-- **Proposition `n:interv` (ii).** If the observation law depends on the population only through its flow map and two
populations share the flow map, every observation-based rule acts with identical probability in both, and the two
laws are at total variation zero. -/
theorem interv_rule_same {Pop Flow : Type*} (F : Pop → Flow) (law : Flow → Measure Ω) (act : Ω → ℝ) (A B : Pop)
    (h : F A = F B) :
    ∫ x, act x ∂(law (F A)) = ∫ x, act x ∂(law (F B)) ∧ tvDist (law (F A)) (law (F B)) = 0 := by
  rw [h]
  exact ⟨rfl, tvDist_self _⟩

end Interv

/-! ### Corollary `n:decisionloss` -/

section DecisionLoss

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Average loss under equal priors of a randomized rule `φ : Ω → [0, 1]`, the probability of halting the largest
class given the record: in economy 0 halting breaches `s̄` (loss `b`); in economy 1 the uniform cut, taken when the
rule does not halt, is an unnecessary restriction (loss `c`). -/
noncomputable def decisionLoss (b c : ℝ) (P0 P1 : Measure Ω) (φ : Ω → ℝ) : ℝ :=
  (b * ∫ x, φ x ∂P0 + c * (1 - ∫ x, φ x ∂P1)) / 2

/-- `[1 - √(KL/2)]₊` for a divergence in `[0, ∞]`; it is `0` when the divergence is infinite. -/
noncomputable def pinskerOverlap (kl : ℝ≥0∞) : ℝ :=
  if kl = ⊤ then 0 else max 0 (1 - Real.sqrt (kl.toReal / 2))

theorem integral_unit_le_one (P : Measure Ω) [IsProbabilityMeasure P] (φ : Ω → ℝ) (hm : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) : ∫ x, φ x ∂P ≤ 1 := by
  have h := integral_mono (integrable_of_unit_interval P φ hm h0 h1) (integrable_const (1 : ℝ)) h1
  simpa using h

theorem decisionLoss_nonneg (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    0 ≤ decisionLoss b c P0 P1 φ := by
  have hp0 : 0 ≤ ∫ x, φ x ∂P0 := integral_nonneg h0
  have hp1 := integral_unit_le_one P1 φ hm h0 h1
  unfold decisionLoss
  have : 0 ≤ b * ∫ x, φ x ∂P0 := mul_nonneg hb.le hp0
  have : 0 ≤ c * (1 - ∫ x, φ x ∂P1) := mul_nonneg hc.le (by linarith)
  linarith

/-- **Two-point loss bound.** Every randomized rule has `R ≥ min(b, c)/2 · (1 - TV(P₀, P₁))`. -/
theorem decision_loss_ge_tv (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    min b c / 2 * (1 - tvDist P0 P1) ≤ decisionLoss b c P0 P1 φ := by
  have hp0 : 0 ≤ ∫ x, φ x ∂P0 := integral_nonneg h0
  have hp1 := integral_unit_le_one P1 φ hm h0 h1
  have htv : ∫ x, φ x ∂P1 - ∫ x, φ x ∂P0 ≤ tvDist P0 P1 := by
    have h := abs_integral_sub_le_tvDist P0 P1 φ hm h0 h1
    have := neg_abs_le (∫ x, φ x ∂P0 - ∫ x, φ x ∂P1)
    linarith
  unfold decisionLoss
  set p0 := ∫ x, φ x ∂P0
  set p1 := ∫ x, φ x ∂P1
  have hm1 : min b c ≤ b := min_le_left b c
  have hm2 : min b c ≤ c := min_le_right b c
  have hm0 : 0 ≤ min b c := le_min hb.le hc.le
  have e1 : min b c * p0 ≤ b * p0 := mul_le_mul_of_nonneg_right hm1 hp0
  have e2 : min b c * (1 - p1) ≤ c * (1 - p1) := mul_le_mul_of_nonneg_right hm2 (by linarith)
  have e3 : min b c * (1 - tvDist P0 P1) ≤ min b c * (p0 + (1 - p1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  nlinarith

/-- The Pinsker step of the chain: with `KL(P₀ ‖ P₁) ≤ κ`,
`min(b, c)/2 · [1 - √(κ/2)]₊ ≤ min(b, c)/2 · (1 - TV(P₀, P₁))`. -/
theorem tv_lower_ge_pinsker_lower (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] {κ : ℝ} (hκ : klDiv P0 P1 ≤ ENNReal.ofReal κ) :
    min b c / 2 * max 0 (1 - Real.sqrt (κ / 2)) ≤ min b c / 2 * (1 - tvDist P0 P1) := by
  have hm0 : 0 ≤ min b c / 2 := by have := le_min hb.le hc.le; linarith
  apply mul_le_mul_of_nonneg_left _ hm0
  apply max_le
  · linarith [tvDist_le_one P0 P1]
  · linarith [tvDist_le_sqrt_of_klDiv_le P0 P1 hκ]

/-- **Corollary `n:decisionloss`, first display.** For every randomized decision rule,
`R ≥ min(b, c)/2 · (1 - TV(P₀, P₁)) ≥ min(b, c)/2 · [1 - √(KL(P₀ ‖ P₁)/2)]₊`, the divergence taken in `[0, ∞]`
(`[·]₊ = 0` when it is infinite). -/
theorem decision_loss_chain (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    min b c / 2 * (1 - tvDist P0 P1) ≤ decisionLoss b c P0 P1 φ ∧
      min b c / 2 * pinskerOverlap (klDiv P0 P1) ≤ min b c / 2 * (1 - tvDist P0 P1) := by
  refine ⟨decision_loss_ge_tv b c hb hc P0 P1 φ hm h0 h1, ?_⟩
  unfold pinskerOverlap
  split_ifs with htop
  · have hm0 : 0 ≤ min b c / 2 := by have := le_min hb.le hc.le; linarith
    rw [mul_zero]
    exact mul_nonneg hm0 (by linarith [tvDist_le_one P0 P1])
  · exact tv_lower_ge_pinsker_lower b c hb hc P0 P1 (ENNReal.ofReal_toReal htop).ge

/-- The bound with a real divergence budget: `KL(P₀ ‖ P₁) ≤ κ` gives `R ≥ min(b, c)/2 · [1 - √(κ/2)]₊`. -/
theorem decision_loss_ge_kl (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    {κ : ℝ} (hκ : klDiv P0 P1 ≤ ENNReal.ofReal κ) :
    min b c / 2 * max 0 (1 - Real.sqrt (κ / 2)) ≤ decisionLoss b c P0 P1 φ :=
  (tv_lower_ge_pinsker_lower b c hb hc P0 P1 hκ).trans (decision_loss_ge_tv b c hb hc P0 P1 φ hm h0 h1)

/-- **Corollary `n:decisionloss`, record length.** If the record laws satisfy `KL(P₀ ‖ P₁) ≤ C T Δ^(4K-2)` with
`C Δ^(4K-2) > 0`, any randomized rule achieving `R ≤ ε min(b, c)` with `ε < 1/2` forces
`T ≥ 2(1 - 2ε)²/(C Δ^(4K-2))`. -/
theorem decision_record_length_kl (b c ε C T Δ : ℝ) (K : ℕ) (hb : 0 < b) (hc : 0 < c) (hε : ε < 1 / 2)
    (hCD : 0 < C * Δ ^ (4 * K - 2)) (P0 P1 : Measure Ω) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hkl : klDiv P0 P1 ≤ ENNReal.ofReal (C * T * Δ ^ (4 * K - 2)))
    (φ : Ω → ℝ) (hm : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hR : decisionLoss b c P0 P1 φ ≤ ε * min b c) :
    2 * (1 - 2 * ε) ^ 2 / (C * Δ ^ (4 * K - 2)) ≤ T := by
  have hlow := decision_loss_ge_tv b c hb hc P0 P1 φ hm h0 h1
  have htv := tvDist_le_sqrt_of_klDiv_le P0 P1 hkl
  have hmin : 0 < min b c := lt_min hb hc
  have h1' : 1 - 2 * ε ≤ tvDist P0 P1 := by
    have : min b c / 2 * (1 - tvDist P0 P1) ≤ ε * min b c := hlow.trans hR
    nlinarith
  have h0' : 0 < 1 - 2 * ε := by linarith
  have hs : 1 - 2 * ε ≤ Real.sqrt (C * T * Δ ^ (4 * K - 2) / 2) := h1'.trans htv
  have hpos : 0 < C * T * Δ ^ (4 * K - 2) / 2 := by
    by_contra hneg
    rw [Real.sqrt_eq_zero'.mpr (not_lt.mp hneg)] at hs
    linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ C * T * Δ ^ (4 * K - 2) / 2 := by
    calc (1 - 2 * ε) ^ 2 ≤ Real.sqrt (C * T * Δ ^ (4 * K - 2) / 2) ^ 2 := pow_le_pow_left₀ h0'.le hs 2
      _ = C * T * Δ ^ (4 * K - 2) / 2 := Real.sq_sqrt hpos.le
  rw [div_le_iff₀ hCD]
  nlinarith

end DecisionLoss

/-! ### Class-tagged measurements and the likelihood-ratio rule -/

section Tag

/-- Mean vector of the record of `N` independent class-tagged measurements in `ℝ^m` with mean `μ`, listed
coordinatewise: coordinate `i ↔ (n, t) = finProdFinEquiv.symm i` has mean `μ t` (as in `CurrentMM.p1RepeatedMean`). -/
noncomputable def tagMean (N m : ℕ) (μ : Fin m → ℝ) : Fin (N * m) → ℝ := fun i => μ (finProdFinEquiv.symm i).2

/-- `recordLR` (the likelihood ratio `dP₁/dP₀` of two Gaussian records with common variance) in closed form:
`exp((∑ dᵢ xᵢ - ∑ dᵢ (m₀ᵢ + m₁ᵢ)/2)/v)` with `d = m₁ - m₀`. -/
theorem recordLR_eq_exp (v : ℝ≥0) : (n : ℕ) → (m0 m1 : Fin n → ℝ) → (x : ObservationRecord n) →
    recordLR n m0 m1 v x = Real.exp ((recordLinear n (fun i => m1 i - m0 i) x -
      ∑ i, (m1 i - m0 i) * ((m0 i + m1 i) / 2)) / v)
  | 0, m0, m1, x => by simp [recordLR, recordLinear]
  | n + 1, m0, m1, x => by
      show gaussLR (m0 0) (m1 0) v x.1 * recordLR n (fun i => m0 i.succ) (fun i => m1 i.succ) v x.2 = _
      rw [recordLR_eq_exp v n, gaussLR, ← Real.exp_add]
      congr 1
      simp only [recordLinear, Fin.sum_univ_succ]
      ring

/-- `recordLR` is the likelihood ratio: `P₁ = P₀.withDensity (recordLR)` (`CurrentMM.p1_record_withDensity`). -/
theorem recordLR_is_likelihood_ratio (v : ℝ≥0) (hv : v ≠ 0) (n : ℕ) (m0 m1 : Fin n → ℝ) :
    gaussianRecordLaw n m1 v =
      (gaussianRecordLaw n m0 v).withDensity fun x => ENNReal.ofReal (recordLR n m0 m1 v x) :=
  p1_record_withDensity v hv n m0 m1

/-- **The likelihood-ratio rule:** halt the largest class (the right action in economy 1) exactly when the
likelihood ratio `dP₁/dP₀` of the record exceeds one; otherwise apply the uniform cut. -/
noncomputable def lrRule (n : ℕ) (m0 m1 : Fin n → ℝ) (v : ℝ≥0) : ObservationRecord n → ℝ :=
  {x | 1 < recordLR n m0 m1 v x}.indicator 1

theorem measurableSet_lrHalt (n : ℕ) (m0 m1 : Fin n → ℝ) (v : ℝ≥0) :
    MeasurableSet {x : ObservationRecord n | 1 < recordLR n m0 m1 v x} :=
  measurableSet_lt measurable_const (p1_recordLR_measurable n m0 m1 v)

/-- **Corollary `n:decisionloss`, tagged measurements.** Under `N ≥ 1` independent Gaussian class-tagged
measurements in `ℝ^m` with covariance `τ² I` and means `μ₀ ≠ μ₁` (separation `d = μ₁ - μ₀ ≠ 0`), the
likelihood-ratio rule has average loss `R_tag ≤ ½ max(b, c) exp(-N ‖d‖²/(8 τ²))`, `‖d‖² = ∑ₜ (μ₁ₜ - μ₀ₜ)²`. -/
theorem decision_tag_loss_lr (b c : ℝ) (hb : 0 < b) (N m : ℕ) (hN : 0 < N)
    (μ0 μ1 : Fin m → ℝ) (hd : μ0 ≠ μ1) (τ2 : ℝ≥0) (hτ : τ2 ≠ 0) :
    decisionLoss b c (gaussianRecordLaw (N * m) (tagMean N m μ0) τ2)
        (gaussianRecordLaw (N * m) (tagMean N m μ1) τ2)
        (lrRule (N * m) (tagMean N m μ0) (tagMean N m μ1) τ2) ≤
      max b c / 2 * Real.exp (-((N : ℝ) * ∑ t, (μ1 t - μ0 t) ^ 2) / (8 * τ2)) := by
  set n := N * m with hn
  set m0 := tagMean N m μ0 with hm0
  set m1 := tagMean N m μ1 with hm1
  set P0 := gaussianRecordLaw n m0 τ2 with hP0
  set P1 := gaussianRecordLaw n m1 τ2 with hP1
  set a : Fin n → ℝ := fun i => m1 i - m0 i with ha
  set D := ∑ t, (μ1 t - μ0 t) ^ 2 with hD
  set A := ∑ i, a i ^ 2 with hA
  have hAD : A = N * D := sum_finProdFinEquiv_snd N m (fun t => (μ1 t - μ0 t) ^ 2)
  have hτpos : (0 : ℝ) < τ2 := by positivity
  have hDpos : 0 < D := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hd
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨t, Finset.mem_univ _, ?_⟩
    have : μ1 t - μ0 t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hApos : 0 < A := by rw [hAD]; positivity
  have hVpos : 0 < (τ2 : ℝ) * A := mul_pos hτpos hApos
  set s := A / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set B := ∑ i, a i * ((m0 i + m1 i) / 2) with hB
  set M0 := ∑ i, a i * m0 i with hM0
  set M1 := ∑ i, a i * m1 i with hM1
  have hB0 : B = M0 + s := by
    simp only [hB, hM0, hs, hA, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ha]
    ring
  have hB1 : B = M1 - s := by
    simp only [hB, hM1, hs, hA, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ha]
    ring
  -- the halting event is `{B < ∑ aᵢ xᵢ}`
  have hE : {x : ObservationRecord n | 1 < recordLR n m0 m1 τ2 x} = {x | B < recordLinear n a x} := by
    ext x
    show 1 < recordLR n m0 m1 τ2 x ↔ B < recordLinear n a x
    rw [recordLR_eq_exp τ2 n m0 m1 x, Real.one_lt_exp_iff,
      div_pos_iff_of_pos_right hτpos, sub_pos]
  have hEm := measurableSet_lrHalt n m0 m1 τ2
  -- error under economy 0
  have herr0 : P0.real {x | 1 < recordLR n m0 m1 τ2 x} ≤ Real.exp (-s ^ 2 / (2 * ((τ2 : ℝ) * A))) / 2 := by
    rw [hE]
    refine (measureReal_mono (fun x hx => ?_)).trans (recordLinear_upper_tail τ2 m0 a hVpos hs0)
    have hx' : B < recordLinear n a x := hx
    show M0 + s ≤ recordLinear n a x
    linarith
  -- error under economy 1
  have herr1 : P1.real {x | 1 < recordLR n m0 m1 τ2 x}ᶜ ≤ Real.exp (-s ^ 2 / (2 * ((τ2 : ℝ) * A))) / 2 := by
    rw [hE]
    refine (measureReal_mono (fun x hx => ?_)).trans (recordLinear_lower_tail τ2 m1 a hVpos hs0)
    have hx' : ¬ B < recordLinear n a x := hx
    show recordLinear n a x ≤ M1 - s
    linarith [not_lt.mp hx']
  have hexp : -s ^ 2 / (2 * ((τ2 : ℝ) * A)) = -((N : ℝ) * D) / (8 * τ2) := by
    rw [hs, ← hAD]
    field_simp
    ring
  rw [hexp] at herr0 herr1
  -- the loss
  have hL : decisionLoss b c P0 P1 (lrRule n m0 m1 τ2) =
      (b * P0.real {x | 1 < recordLR n m0 m1 τ2 x} + c * P1.real {x | 1 < recordLR n m0 m1 τ2 x}ᶜ) / 2 := by
    unfold decisionLoss lrRule
    rw [integral_indicator_one hEm, integral_indicator_one hEm, measureReal_compl hEm, probReal_univ]
  rw [hL]
  set e := Real.exp (-((N : ℝ) * D) / (8 * τ2))
  have he0 : 0 ≤ P0.real {x | 1 < recordLR n m0 m1 τ2 x} := measureReal_nonneg
  have he1 : 0 ≤ P1.real {x | 1 < recordLR n m0 m1 τ2 x}ᶜ := measureReal_nonneg
  have hb' : b ≤ max b c := le_max_left b c
  have hc' : c ≤ max b c := le_max_right b c
  have hM : 0 ≤ max b c := le_trans hb.le hb'
  have i1 := mul_le_mul_of_nonneg_right hb' he0
  have i2 := mul_le_mul_of_nonneg_right hc' he1
  have i3 := mul_le_mul_of_nonneg_left herr0 hM
  have i4 := mul_le_mul_of_nonneg_left herr1 hM
  nlinarith

/-- **Corollary `n:decisionloss`, tagged measurements, in the paper's notation.** For means
`μ₀ ≠ μ₁ ∈ ℝ^m` (Euclidean), the likelihood-ratio rule from `N ≥ 1` measurements with covariance `τ² I` has
`R_tag ≤ ½ max(b, c) exp(-N ‖μ₁ - μ₀‖²/(8 τ²))`. -/
theorem decision_tag_loss_lr_norm (b c : ℝ) (hb : 0 < b) (N m : ℕ) (hN : 0 < N)
    (μ0 μ1 : EuclideanSpace ℝ (Fin m)) (hd : μ0 ≠ μ1) (τ2 : ℝ≥0) (hτ : τ2 ≠ 0) :
    decisionLoss b c (gaussianRecordLaw (N * m) (tagMean N m fun t => μ0 t) τ2)
        (gaussianRecordLaw (N * m) (tagMean N m fun t => μ1 t) τ2)
        (lrRule (N * m) (tagMean N m fun t => μ0 t) (tagMean N m fun t => μ1 t) τ2) ≤
      max b c / 2 * Real.exp (-((N : ℝ) * ‖μ1 - μ0‖ ^ 2) / (8 * τ2)) := by
  have hd' : (fun t => μ0 t) ≠ (fun t => μ1 t) := by
    intro h
    apply hd
    ext t
    exact congrFun h t
  have hnorm : ‖μ1 - μ0‖ ^ 2 = ∑ t, (μ1 t - μ0 t) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  exact decision_tag_loss_lr b c hb N m hN (fun t => μ0 t) (fun t => μ1 t) hd' τ2 hτ

end Tag

end Paper1Revision52
