import PublicationRevision87a

/-!
# Paper 1, Revision 87b: main Proposition 7.6 (iv), buying after the prices are read

The market and the record are drawn together: `jointLaw q Q` is the law of `(i, z)` when market 1 has prior
probability `q` and the record `z = (x, v)` has law `Q i` in market `i`. The posterior given a statistic of the record
is the conditional expectation of the indicator of market 1.

* Part 1: the posterior is the density ratio `q f₁ / ((1 - q) f₀ + q f₁)`, whatever value is used where the
  denominator vanishes (`posterior_eq_ratio`, `mixDensity_ne_zero_ae`); tower property (`posterior_tower`).
* Part 2: `r(p) = min ((1 - p) b₀) (p b₁)` of the posterior is the least conditional expected excess loss, and its
  average is the risk of (i) (`integral_condRisk`).
* Part 3: purchase and action rules that see the prices first (`waitingLoss`), and the best one (`waiting_isLeast`).
* Part 4: agreement with the weighted-density form of Revision 81 (`reportValue_weighted`,
  `waiting_gain_eq_weighted`).
* Part 5: `main_7_6_iv`.
-/

namespace Paper1Revision87

open MeasureTheory ProbabilityTheory Set Filter Paper1Revision81 Paper1Revision52
open scoped ENNReal

/-! ## Part 1: the joint law of market and record, and the posterior -/

section Posterior

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Joint law of the market and the record: market 1 has probability `q`, and the record has law `Q i` in market `i`. -/
noncomputable def jointLaw (q : ℝ) (Q : Fin 2 → Measure Ω) : Measure (Fin 2 × Ω) :=
  ENNReal.ofReal (1 - q) • (Q 0).map (Prod.mk 0) + ENNReal.ofReal q • (Q 1).map (Prod.mk 1)

/-- Information in the statistic `T` of the record. -/
@[instance_reducible] def info (T : Ω → E) : MeasurableSpace (Fin 2 × Ω) :=
  MeasurableSpace.comap (fun w => T w.2) inferInstance

/-- Indicator of market 1. -/
def inMarket1 (w : Fin 2 × Ω) : ℝ := if w.1 = 1 then 1 else 0

/-- Probability of market 1 given the statistic `T` of the record, as a conditional expectation. -/
noncomputable def posterior (q : ℝ) (Q : Fin 2 → Measure Ω) (T : Ω → E) : Fin 2 × Ω → ℝ :=
  (jointLaw q Q)[inMarket1 | info T]

theorem info_le {T : Ω → E} (hT : Measurable T) : info T ≤ inferInstanceAs (MeasurableSpace (Fin 2 × Ω)) :=
  (hT.comp measurable_snd).comap_le

theorem measurable_inMarket1 : Measurable (inMarket1 : Fin 2 × Ω → ℝ) :=
  Measurable.ite (measurable_fst (MeasurableSet.singleton 1)) measurable_const measurable_const

omit [MeasurableSpace Ω] in
theorem inMarket1_mem (w : Fin 2 × Ω) : inMarket1 w ∈ Icc (0 : ℝ) 1 := by
  unfold inMarket1
  split_ifs <;> norm_num

theorem isProbabilityMeasure_jointLaw {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (Q : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (Q i)] : IsProbabilityMeasure (jointLaw q Q) := by
  refine ⟨?_⟩
  have h0 := prob_map (μ := Q 0) (T := Prod.mk (0 : Fin 2)) measurable_prodMk_left
  have h1 := prob_map (μ := Q 1) (T := Prod.mk (1 : Fin 2)) measurable_prodMk_left
  unfold jointLaw
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hq.2) hq.1]
  simp

/-- A measurable function bounded by a constant is integrable for the joint law and for each record law. -/
theorem integrable_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F : α → ℝ} {C : ℝ}
    (hF : Measurable F) (hC : ∀ x, |F x| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)

theorem integral_jointLaw {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (Q : Fin 2 → Measure Ω) {F : Fin 2 × Ω → ℝ}
    (hF : Measurable F) (h0 : Integrable (fun x => F (0, x)) (Q 0)) (h1 : Integrable (fun x => F (1, x)) (Q 1)) :
    ∫ w, F w ∂jointLaw q Q = (1 - q) * ∫ x, F (0, x) ∂Q 0 + q * ∫ x, F (1, x) ∂Q 1 := by
  have m0 : Measurable (Prod.mk (0 : Fin 2) : Ω → Fin 2 × Ω) := measurable_prodMk_left
  have m1 : Measurable (Prod.mk (1 : Fin 2) : Ω → Fin 2 × Ω) := measurable_prodMk_left
  have i0 : Integrable F ((Q 0).map (Prod.mk 0)) :=
    (integrable_map_measure hF.aestronglyMeasurable m0.aemeasurable).2 h0
  have i1 : Integrable F ((Q 1).map (Prod.mk 1)) :=
    (integrable_map_measure hF.aestronglyMeasurable m1.aemeasurable).2 h1
  unfold jointLaw
  rw [integral_add_measure (i0.smul_measure ENNReal.ofReal_ne_top) (i1.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_map m0.aemeasurable hF.aestronglyMeasurable,
    integral_map m1.aemeasurable hF.aestronglyMeasurable, ENNReal.toReal_ofReal (sub_nonneg.2 hq.2),
    ENNReal.toReal_ofReal hq.1]
  rfl

/-- Density of the record law averaged over the prior. -/
def mixDensity (q : ℝ) (f : Fin 2 → E → ℝ) (y : E) : ℝ := (1 - q) * f 0 y + q * f 1 y

open Classical in
/-- Posterior probability of market 1 as a density ratio. Where the averaged density vanishes it has the arbitrary
value `c y`. -/
noncomputable def posteriorRatio (q : ℝ) (f : Fin 2 → E → ℝ) (c : E → ℝ) (y : E) : ℝ :=
  if mixDensity q f y = 0 then c y else q * f 1 y / mixDensity q f y

variable {lam : Measure E} {f : Fin 2 → E → ℝ} {Q : Fin 2 → Measure Ω} {T : Ω → E}

/-- Averages of a bounded function of `T`, over all markets and over market 1 only. -/
theorem integral_statistic [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T)
    (h : HasDensities lam f fun i => (Q i).map T) {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    ∫ w, φ (T w.2) ∂jointLaw q Q = ∫ y, φ y * mixDensity q f y ∂lam ∧
      ∫ w, φ (T w.2) * inMarket1 w ∂jointLaw q Q = ∫ y, φ y * (q * f 1 y) ∂lam := by
  have : ∀ i, IsProbabilityMeasure ((Q i).map T) := fun i => prob_map hT
  have e : ∀ i, ∫ x, φ (T x) ∂Q i = ∫ y, f i y * φ y ∂lam := fun i => by
    rw [← h.integral_eq i φ, integral_map hT.aemeasurable hφ.aestronglyMeasurable]
  have ib : ∀ i, Integrable (fun x => φ (T x)) (Q i) := fun i => integrable_bdd (hφ.comp hT) fun x => hC _
  have id : ∀ i, Integrable (fun y => f i y * φ y) lam := fun i =>
    (h.integrable i).mul_bdd (c := C) hφ.aestronglyMeasurable (ae_of_all _ hC)
  constructor
  · rw [integral_jointLaw hq Q (F := fun w => φ (T w.2)) (by fun_prop) (ib 0) (ib 1)]
    simp only
    rw [e 0, e 1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((id 0).const_mul _) ((id 1).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [mixDensity]
    ring
  · rw [integral_jointLaw hq Q (F := fun w => φ (T w.2) * inMarket1 w)
      ((hφ.comp (hT.comp measurable_snd)).mul measurable_inMarket1) (by simp [inMarket1])
      (by simpa [inMarket1] using ib 1)]
    simp only [inMarket1, zero_ne_one, ite_false, mul_zero, integral_zero, ite_true, mul_one, zero_add]
    rw [e 1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring

theorem measurable_mixDensity (h0 : Measurable (f 0)) (h1 : Measurable (f 1)) (q : ℝ) :
    Measurable (mixDensity q f) := by
  unfold mixDensity
  fun_prop

omit [MeasurableSpace E] in
theorem mixDensity_split {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {y : E} (h0 : 0 ≤ f 0 y) (h1 : 0 ≤ f 1 y)
    (hm : mixDensity q f y = 0) : (1 - q) * f 0 y = 0 ∧ q * f 1 y = 0 := by
  have a := mul_nonneg (sub_nonneg.2 hq.2) h0
  have b := mul_nonneg hq.1 h1
  unfold mixDensity at hm
  constructor <;> linarith

/-- The averaged density vanishes with probability zero, so the arbitrary value of the posterior there has no effect. -/
theorem mixDensity_ne_zero_ae [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T)
    (h : HasDensities lam f fun i => (Q i).map T) : ∀ᵐ w ∂jointLaw q Q, mixDensity q f (T w.2) ≠ 0 := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hmm := measurable_mixDensity (h 0).1 (h 1).1 q
  have hs : MeasurableSet {y | mixDensity q f y = 0} := hmm (MeasurableSet.singleton 0)
  have k := (integral_statistic hq hT h (φ := {y | mixDensity q f y = 0}.indicator 1) (measurable_one.indicator hs)
    (C := 1) fun y => by by_cases hy : y ∈ {y | mixDensity q f y = 0} <;> simp [hy]).1
  have e1 : ∀ y, {y | mixDensity q f y = 0}.indicator (1 : E → ℝ) y * mixDensity q f y = 0 := by
    intro y
    by_cases hy : y ∈ {y | mixDensity q f y = 0}
    · have hy' : mixDensity q f y = 0 := hy
      rw [hy', mul_zero]
    · rw [indicator_of_notMem hy, zero_mul]
  simp_rw [e1, integral_zero] at k
  have hs' : MeasurableSet {w : Fin 2 × Ω | mixDensity q f (T w.2) = 0} := (hT.comp measurable_snd) hs
  have e2 : (fun w : Fin 2 × Ω => {y | mixDensity q f y = 0}.indicator (1 : E → ℝ) (T w.2)) =
      {w : Fin 2 × Ω | mixDensity q f (T w.2) = 0}.indicator 1 := rfl
  rw [e2, integral_indicator_one hs', measureReal_eq_zero_iff] at k
  rw [ae_iff]
  simpa using k

omit [MeasurableSpace E] in
theorem posteriorRatio_mul {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (c : E → ℝ) {y : E} (h0 : 0 ≤ f 0 y) (h1 : 0 ≤ f 1 y) :
    posteriorRatio q f c y * mixDensity q f y = q * f 1 y ∧
      (1 - posteriorRatio q f c y) * mixDensity q f y = (1 - q) * f 0 y := by
  unfold posteriorRatio
  split_ifs with hm
  · obtain ⟨a, b⟩ := mixDensity_split hq h0 h1 hm
    rw [hm, a, b]
    simp
  · refine ⟨div_mul_cancel₀ _ hm, ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ hm]
    unfold mixDensity
    ring

omit [MeasurableSpace E] in
theorem posteriorRatio_mem {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {c : E → ℝ} (hc : ∀ y, c y ∈ Icc (0 : ℝ) 1) {y : E}
    (h0 : 0 ≤ f 0 y) (h1 : 0 ≤ f 1 y) : posteriorRatio q f c y ∈ Icc (0 : ℝ) 1 := by
  have a := mul_nonneg (sub_nonneg.2 hq.2) h0
  have b := mul_nonneg hq.1 h1
  unfold posteriorRatio
  split_ifs with hm
  · exact hc y
  · have hp : 0 < mixDensity q f y := lt_of_le_of_ne (add_nonneg a b) (Ne.symm hm)
    exact ⟨div_nonneg b hp.le, (div_le_one hp).2 (by unfold mixDensity; linarith)⟩

/-- **The posterior is the density ratio.** The probability of market 1 given the statistic `T` is
`q f₁ / ((1 - q) f₀ + q f₁)` at `T`, whatever values `c` are used where the denominator vanishes. -/
theorem posterior_eq_ratio [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T)
    (h : HasDensities lam f fun i => (Q i).map T) (c : E → ℝ) :
    posterior q Q T =ᵐ[jointLaw q Q] fun w => posteriorRatio q f c (T w.2) := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hmm := measurable_mixDensity (h 0).1 (h 1).1 q
  have hne := mixDensity_ne_zero_ae hq hT h
  have h1m := (h 1).1
  have hr : Measurable (posteriorRatio q f 0) :=
    Measurable.ite (hmm (MeasurableSet.singleton 0)) measurable_const ((h1m.const_mul q).div hmm)
  have hr01 : ∀ y, posteriorRatio q f 0 y ∈ Icc (0 : ℝ) 1 := fun y =>
    posteriorRatio_mem hq (by simp) ((h 0).2.1 y) ((h 1).2.1 y)
  have hcomp : Measurable[info T] fun w : Fin 2 × Ω => posteriorRatio q f 0 (T w.2) :=
    hr.comp (comap_measurable fun w : Fin 2 × Ω => T w.2)
  have key : (fun w : Fin 2 × Ω => posteriorRatio q f 0 (T w.2)) =ᵐ[jointLaw q Q] posterior q Q T := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (info_le hT)
      (integrable_bdd measurable_inMarket1 (C := 1) fun w => ?_) (fun s _ _ => ?_) (fun s hs _ => ?_)
      hcomp.stronglyMeasurable.aestronglyMeasurable
    · rw [abs_of_nonneg (inMarket1_mem w).1]
      exact (inMarket1_mem w).2
    · refine (integrable_bdd (C := 1) (hr.comp (hT.comp measurable_snd)) fun w => ?_).integrableOn
      have := hr01 (T w.2)
      exact abs_le.2 ⟨by simpa using this.1.trans' (by norm_num), this.2⟩
    · obtain ⟨B, hB, rfl⟩ := hs
      have hB' : MeasurableSet ((fun w : Fin 2 × Ω => T w.2) ⁻¹' B) := (hT.comp measurable_snd) hB
      rw [← integral_indicator hB', ← integral_indicator hB']
      have b1 : ∀ y, |B.indicator (1 : E → ℝ) y| ≤ 1 := fun y => by by_cases hy : y ∈ B <;> simp [hy]
      have e1 : (((fun w : Fin 2 × Ω => T w.2) ⁻¹' B).indicator fun w => posteriorRatio q f 0 (T w.2)) =
          fun w => (fun y => B.indicator (1 : E → ℝ) y * posteriorRatio q f 0 y) (T w.2) := by
        funext w
        by_cases hw : T w.2 ∈ B
        · rw [indicator_of_mem (show w ∈ (fun w : Fin 2 × Ω => T w.2) ⁻¹' B from hw)]
          simp [hw]
        · rw [indicator_of_notMem (show w ∉ (fun w : Fin 2 × Ω => T w.2) ⁻¹' B from hw)]
          simp [hw]
      have e2 : (((fun w : Fin 2 × Ω => T w.2) ⁻¹' B).indicator inMarket1) =
          fun w => B.indicator (1 : E → ℝ) (T w.2) * inMarket1 w := by
        funext w
        by_cases hw : T w.2 ∈ B
        · rw [indicator_of_mem (show w ∈ (fun w : Fin 2 × Ω => T w.2) ⁻¹' B from hw)]
          simp [hw]
        · rw [indicator_of_notMem (show w ∉ (fun w : Fin 2 × Ω => T w.2) ⁻¹' B from hw)]
          simp [hw]
      rw [e1, e2, (integral_statistic hq hT h (measurable_one.indicator hB) b1).2,
        (integral_statistic hq hT h (φ := fun y => B.indicator (1 : E → ℝ) y * posteriorRatio q f 0 y)
          ((measurable_one.indicator hB).mul hr) (C := 1) fun y => ?_).1]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [mul_assoc, (posteriorRatio_mul hq 0 ((h 0).2.1 y) ((h 1).2.1 y)).1]
      · rw [abs_mul, abs_of_nonneg (hr01 y).1]
        exact (mul_le_mul_of_nonneg_right (b1 y) (hr01 y).1).trans (by rw [one_mul]; exact (hr01 y).2)
  refine key.symm.trans ?_
  filter_upwards [hne] with w hw
  simp [posteriorRatio, hw]

/-- The posterior lies in `[0, 1]` almost surely. -/
theorem posterior_mem [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T) :
    ∀ᵐ w ∂jointLaw q Q, posterior q Q T w ∈ Icc (0 : ℝ) 1 := by
  have : ∀ i, IsProbabilityMeasure ((Q i).map T) := fun i => prob_map hT
  have h := hasDensities_sum fun i => (Q i).map T
  filter_upwards [posterior_eq_ratio hq hT h 0] with w hw
  rw [hw]
  exact posteriorRatio_mem hq (by simp) ((h 0).2.1 _) ((h 1).2.1 _)

/-- **Tower property.** The posterior given a finer record averages to the posterior given the coarser one. -/
theorem posterior_tower {E' : Type*} [MeasurableSpace E'] [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T) {S : E → E'} (hS : Measurable S) :
    (jointLaw q Q)[posterior q Q T | info (S ∘ T)] =ᵐ[jointLaw q Q] posterior q Q (S ∘ T) := by
  have := isProbabilityMeasure_jointLaw hq Q
  refine condExp_condExp_of_le ?_ (info_le hT)
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨S ⁻¹' B, hS hB, rfl⟩

end Posterior

/-! ## Part 2: conditional risk -/

section ConditionalRisk

/-- `r(p) = min ((1 - p) b₀) (p b₁)`. -/
noncomputable def condRisk (b0 b1 p : ℝ) : ℝ := min ((1 - p) * b0) (p * b1)

theorem measurable_condRisk (b0 b1 : ℝ) : Measurable (condRisk b0 b1) := by
  unfold condRisk
  fun_prop

theorem condRisk_bound {b0 b1 p : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ condRisk b0 b1 p ∧ condRisk b0 b1 p ≤ b0 :=
  ⟨le_min (mul_nonneg (sub_nonneg.2 hp.2) h0) (mul_nonneg hp.1 h1),
    (min_le_left _ _).trans (mul_le_of_le_one_left h0 (by linarith [hp.1]))⟩

/-- `r(p)` is the least excess loss, at probability `p` of market 1, over the halting probabilities `δ ∈ [0, 1]`. -/
theorem condRisk_isLeast (b0 b1 p : ℝ) :
    IsLeast {L | ∃ δ ∈ Icc (0 : ℝ) 1, L = (1 - p) * b0 * δ + p * b1 * (1 - δ)} (condRisk b0 b1 p) := by
  constructor
  · rcases le_total ((1 - p) * b0) (p * b1) with h | h
    · exact ⟨1, by norm_num, by rw [condRisk, min_eq_left h]; ring⟩
    · exact ⟨0, by norm_num, by rw [condRisk, min_eq_right h]; ring⟩
  · rintro L ⟨δ, hδ, rfl⟩
    have a := mul_le_mul_of_nonneg_right (min_le_left ((1 - p) * b0) (p * b1)) hδ.1
    have b := mul_le_mul_of_nonneg_right (min_le_right ((1 - p) * b0) (p * b1)) (sub_nonneg.2 hδ.2)
    unfold condRisk
    linarith

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {Q : Fin 2 → Measure Ω} {T : Ω → E}

theorem integrable_condRisk [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b0 b1 : ℝ) :
    Integrable (fun w => condRisk b0 b1 (posterior q Q T w)) (jointLaw q Q) := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hi : Integrable (posterior q Q T) (jointLaw q Q) := integrable_condExp
  exact (((integrable_const 1).sub hi).mul_const b0).inf (hi.mul_const b1)

/-- **Agreement with the risk of (i).** Averaging `r` of the posterior over the records gives the risk of the statistic
`T`, with the gaps weighted by twice the prior probabilities (by one at equal priors). -/
theorem integral_condRisk [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hT : Measurable T)
    {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) :
    ∫ w, condRisk b0 b1 (posterior q Q T w) ∂jointLaw q Q =
      lawRisk (2 * (1 - q) * b0) (2 * q * b1) (fun i => (Q i).map T) := by
  have : ∀ i, IsProbabilityMeasure ((Q i).map T) := fun i => prob_map hT
  have h := hasDensities_sum fun i => (Q i).map T
  set lam := (Q 0).map T + (Q 1).map T
  set f : Fin 2 → E → ℝ := ![rdens ((Q 0).map T) lam, rdens ((Q 1).map T) lam]
  have hmm := measurable_mixDensity (h 0).1 (h 1).1 q
  have h1m := (h 1).1
  have hr : Measurable (posteriorRatio q f 0) :=
    Measurable.ite (hmm (MeasurableSet.singleton 0)) measurable_const ((h1m.const_mul q).div hmm)
  have hr01 : ∀ y, posteriorRatio q f 0 y ∈ Icc (0 : ℝ) 1 := fun y =>
    posteriorRatio_mem hq (by simp) ((h 0).2.1 y) ((h 1).2.1 y)
  have e : ∫ w, condRisk b0 b1 (posterior q Q T w) ∂jointLaw q Q =
      ∫ w, condRisk b0 b1 (posteriorRatio q f 0 (T w.2)) ∂jointLaw q Q := by
    refine integral_congr_ae ?_
    filter_upwards [posterior_eq_ratio hq hT h 0] with w hw
    rw [hw]
  rw [e, (integral_statistic hq hT h (φ := fun y => condRisk b0 b1 (posteriorRatio q f 0 y))
    ((measurable_condRisk b0 b1).comp hr) (C := b0) fun y => ?_).1]
  · unfold lawRisk recordRisk
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have nn : 0 ≤ mixDensity q f y := add_nonneg (mul_nonneg (sub_nonneg.2 hq.2) ((h 0).2.1 y))
      (mul_nonneg hq.1 ((h 1).2.1 y))
    obtain ⟨a, b⟩ := posteriorRatio_mul hq 0 ((h 0).2.1 y) ((h 1).2.1 y)
    simp only [condRisk]
    rw [min_mul_of_nonneg _ _ nn, mul_right_comm, b,
      mul_right_comm (posteriorRatio q f 0 y) b1, a,
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    · show (1 - q) * f 0 y * b0 = 1 / 2 * (2 * (1 - q) * b0 * f 0 y)
      ring
    · show q * f 1 y * b1 = 1 / 2 * (2 * q * b1 * f 1 y)
      ring
  · have k := condRisk_bound h0 h1 (hr01 y)
    rw [abs_of_nonneg k.1]
    exact k.2

/-- Excess loss in market `w.1` of a rule that reads the statistic `T` of the record `w.2`. -/
noncomputable def excessAt (l : Fin 2 → Action → ℝ) (T : Ω → E) (κ : Kernel E Action) (w : Fin 2 × Ω) : ℝ :=
  ∫ a, excess l w.1 a ∂κ (T w.2)

omit [MeasurableSpace Ω] in
theorem excessAt_eq {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (T : Ω → E) (κ : Kernel E Action)
    [IsMarkovKernel κ] (w : Fin 2 × Ω) :
    excessAt l T κ w = gap0 l * haltProb κ (T w.2) +
      (gap1 l * (1 - haltProb κ (T w.2)) - gap0 l * haltProb κ (T w.2)) * inMarket1 w := by
  obtain ⟨a, b, c, d⟩ := excess_values h0 h1
  obtain ⟨i, x⟩ := w
  unfold excessAt
  rw [integral_action]
  fin_cases i
  · simp only [Fin.zero_eta, inMarket1, a, b, zero_ne_one, ite_false]
    ring
  · simp only [Fin.mk_one, inMarket1, c, d, ite_true]
    ring

theorem measurable_excessAt {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (hT : Measurable T)
    (κ : Kernel E Action) [IsMarkovKernel κ] : Measurable (excessAt l T κ) := by
  rw [funext (excessAt_eq h0 h1 T κ)]
  have a : Measurable fun w : Fin 2 × Ω => haltProb κ (T w.2) :=
    (measurable_haltProb κ).comp (hT.comp measurable_snd)
  have b := measurable_inMarket1 (Ω := Ω)
  fun_prop

omit [MeasurableSpace Ω] in
theorem excessAt_bound {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (T : Ω → E) (κ : Kernel E Action)
    [IsMarkovKernel κ] (w : Fin 2 × Ω) : |excessAt l T κ w| ≤ gap0 l + gap1 l := by
  rw [excessAt_eq h0 h1]
  have hp := haltProb_mem κ (T w.2)
  have a := mul_nonneg h0 hp.1
  have b := mul_le_of_le_one_right h0 hp.2
  have c := mul_nonneg h1 hp.1
  have d := mul_le_of_le_one_right h1 hp.2
  unfold inMarket1
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem integrable_excessAt [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (hT : Measurable T)
    (κ : Kernel E Action) [IsMarkovKernel κ] : Integrable (excessAt l T κ) (jointLaw q Q) := by
  have := isProbabilityMeasure_jointLaw hq Q
  exact integrable_bdd (measurable_excessAt h0 h1 hT κ) (excessAt_bound h0 h1 T κ)

/-- Conditional expected excess loss of a rule that reads `T`, given `T`. -/
theorem condExp_excessAt [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (hT : Measurable T)
    (κ : Kernel E Action) [IsMarkovKernel κ] :
    (jointLaw q Q)[excessAt l T κ | info T] =ᵐ[jointLaw q Q] fun w =>
      (1 - posterior q Q T w) * gap0 l * haltProb κ (T w.2) +
        posterior q Q T w * gap1 l * (1 - haltProb κ (T w.2)) := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hD : Measurable[info T] fun w : Fin 2 × Ω => haltProb κ (T w.2) :=
    (measurable_haltProb κ).comp (comap_measurable fun w : Fin 2 × Ω => T w.2)
  have hD01 := fun w : Fin 2 × Ω => haltProb_mem κ (T w.2)
  set A : Fin 2 × Ω → ℝ := fun w => gap0 l * haltProb κ (T w.2) with hA
  set B : Fin 2 × Ω → ℝ := fun w => gap1 l * (1 - haltProb κ (T w.2)) - gap0 l * haltProb κ (T w.2) with hB
  have mA : Measurable[info T] A := hD.const_mul _
  have mB : Measurable[info T] B := ((measurable_const.sub hD).const_mul _).sub (hD.const_mul _)
  have e : excessAt l T κ = A + B * inMarket1 := funext (excessAt_eq h0 h1 T κ)
  have iθ : Integrable (inMarket1 : Fin 2 × Ω → ℝ) (jointLaw q Q) := integrable_bdd measurable_inMarket1 (C := 1)
    fun w => by rw [abs_of_nonneg (inMarket1_mem w).1]; exact (inMarket1_mem w).2
  have iA : Integrable A (jointLaw q Q) := integrable_bdd (mA.mono (info_le hT) le_rfl) (C := gap0 l) fun w => by
    rw [abs_of_nonneg (mul_nonneg h0 (hD01 w).1)]
    exact mul_le_of_le_one_right h0 (hD01 w).2
  have iB : Integrable (B * inMarket1) (jointLaw q Q) := by
    have := (integrable_excessAt hq h0 h1 hT κ).sub iA (μ := jointLaw q Q)
    rwa [e, add_sub_cancel_left] at this
  have k1 := condExp_add iA iB (info T)
  have k2 := condExp_mul_of_stronglyMeasurable_left mB.stronglyMeasurable iB iθ
  have k3 := condExp_of_stronglyMeasurable (info_le hT) mA.stronglyMeasurable iA
  rw [e]
  filter_upwards [k1, k2] with w w1 w2
  rw [w1, Pi.add_apply, w2, k3, Pi.mul_apply, hA, hB]
  simp only
  show _ + _ * posterior q Q T w = _
  ring

/-- Every rule that reads `T` has conditional expected excess loss at least `r` of the posterior. -/
theorem condRisk_le_condExp [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (hT : Measurable T)
    (κ : Kernel E Action) [IsMarkovKernel κ] :
    (fun w => condRisk (gap0 l) (gap1 l) (posterior q Q T w)) ≤ᵐ[jointLaw q Q]
      (jointLaw q Q)[excessAt l T κ | info T] := by
  filter_upwards [condExp_excessAt hq h0 h1 hT κ] with w hw
  rw [hw]
  exact (condRisk_isLeast (gap0 l) (gap1 l) (posterior q Q T w)).2 ⟨_, haltProb_mem κ _, rfl⟩

/-- A measurable rule attains `r` of the posterior at almost every record. -/
theorem condRisk_attained [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (hT : Measurable T) :
    ∃ κ : Kernel E Action, IsMarkovKernel κ ∧
      (jointLaw q Q)[excessAt l T κ | info T] =ᵐ[jointLaw q Q]
        fun w => condRisk (gap0 l) (gap1 l) (posterior q Q T w) := by
  obtain ⟨p, hp, e⟩ := (stronglyMeasurable_condExp (μ := jointLaw q Q) (m := info T)
    (f := inMarket1)).exists_eq_measurable_comp
  have hpm := hp.measurable
  set s : Set E := {y | (1 - p y) * gap0 l ≤ p y * gap1 l} with hs
  have ms : MeasurableSet s := measurableSet_le (by fun_prop) (by fun_prop)
  have hδ : Measurable (s.indicator (1 : E → ℝ)) := measurable_one.indicator ms
  have h01 : ∀ y, s.indicator (1 : E → ℝ) y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  have hM := isMarkov_ruleOf hδ h01
  refine ⟨ruleOf _ hδ, hM, ?_⟩
  filter_upwards [condExp_excessAt hq h0 h1 hT (ruleOf _ hδ)] with w hw
  have ew : posterior q Q T w = p (T w.2) := congrFun e w
  rw [hw, haltProb_ruleOf hδ h01, ew]
  by_cases hy : T w.2 ∈ s
  · have hy' : (1 - p (T w.2)) * gap0 l ≤ p (T w.2) * gap1 l := hy
    rw [indicator_of_mem hy, condRisk, min_eq_left hy']
    simp
  · have hy' : ¬ (1 - p (T w.2)) * gap0 l ≤ p (T w.2) * gap1 l := hy
    rw [indicator_of_notMem hy, condRisk, min_eq_right (not_le.1 hy').le]
    simp

end ConditionalRisk

/-! ## Part 3: buying after the prices are read -/

section Waiting

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- Expected loss, fee included, of a supervisor that reads the prices `x`, buys the report with probability `β x` at
the fee `ψ`, and then acts by `κ0` on the prices alone or by `κ1` on prices and report. -/
noncomputable def waitingLoss (q : ℝ) (l : Fin 2 → Action → ℝ) (ψ : ℝ) (Q : Fin 2 → Measure (X × V)) (β : X → ℝ)
    (κ0 : Kernel X Action) (κ1 : Kernel (X × V) Action) : ℝ :=
  (1 - q) * ∫ z, ((1 - β z.1) * ∫ a, l 0 a ∂κ0 z.1 + β z.1 * (ψ + ∫ a, l 0 a ∂κ1 z)) ∂Q 0 +
    q * ∫ z, ((1 - β z.1) * ∫ a, l 1 a ∂κ0 z.1 + β z.1 * (ψ + ∫ a, l 1 a ∂κ1 z)) ∂Q 1

/-- The expected losses that measurable purchase and action rules attain. -/
def waitingAttainable (q : ℝ) (l : Fin 2 → Action → ℝ) (ψ : ℝ) (Q : Fin 2 → Measure (X × V)) : Set ℝ :=
  {L | ∃ (β : X → ℝ) (κ0 : Kernel X Action) (κ1 : Kernel (X × V) Action), Measurable β ∧ (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
    IsMarkovKernel κ0 ∧ IsMarkovKernel κ1 ∧ L = waitingLoss q l ψ Q β κ0 κ1}

/-- Value of the report at the observed prices, `g = r(p) - E[r(p') | prices]`, where `p` is the probability of market 1
given the prices and `p'` the one given prices and report. -/
noncomputable def reportValue (q : ℝ) (l : Fin 2 → Action → ℝ) (Q : Fin 2 → Measure (X × V)) (w : Fin 2 × (X × V)) :
    ℝ :=
  condRisk (gap0 l) (gap1 l) (posterior q Q Prod.fst w) -
    ((jointLaw q Q)[fun w => condRisk (gap0 l) (gap1 l) (posterior q Q id w) | info Prod.fst]) w

variable {Q : Fin 2 → Measure (X × V)}

theorem info_fst_le : info (Prod.fst : X × V → X) ≤ info (id : X × V → X × V) := by
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩

/-- The value of the report at the observed prices is nonnegative. -/
theorem reportValue_nonneg [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (l : Fin 2 → Action → ℝ) : 0 ≤ᵐ[jointLaw q Q] reportValue q l Q := by
  have := isProbabilityMeasure_jointLaw hq Q
  set μ := jointLaw q Q
  have ip : Integrable (posterior q Q id) μ := integrable_condExp
  have ir := integrable_condRisk (Q := Q) (T := id) hq (gap0 l) (gap1 l)
  have tower : μ[posterior q Q id | info Prod.fst] =ᵐ[μ] posterior q Q Prod.fst :=
    posterior_tower (S := Prod.fst) (T := id) hq measurable_id measurable_fst
  have i0 : Integrable (fun w => gap0 l - gap0 l * posterior q Q id w) μ := (integrable_const _).sub (ip.const_mul _)
  have m0 := condExp_mono (m := info Prod.fst) ir i0 (ae_of_all _ fun w =>
    (min_le_left _ _).trans (by simp only; linarith))
  have m1 := condExp_mono (m := info Prod.fst) ir (ip.const_mul (gap1 l)) (ae_of_all _ fun w =>
    (min_le_right _ _).trans (by simp only; linarith))
  have c1 : μ[fun w => gap1 l * posterior q Q id w | info Prod.fst] =ᵐ[μ]
      gap1 l • μ[posterior q Q id | info Prod.fst] := condExp_smul (gap1 l) (posterior q Q id) (info Prod.fst)
  have c0 : μ[fun w => gap0 l * posterior q Q id w | info Prod.fst] =ᵐ[μ]
      gap0 l • μ[posterior q Q id | info Prod.fst] := condExp_smul (gap0 l) (posterior q Q id) (info Prod.fst)
  have c2 : μ[fun w => gap0 l - gap0 l * posterior q Q id w | info Prod.fst] =ᵐ[μ]
      μ[fun _ => gap0 l | info Prod.fst] - μ[fun w => gap0 l * posterior q Q id w | info Prod.fst] :=
    condExp_sub (integrable_const _) (ip.const_mul _) (info Prod.fst)
  rw [condExp_const (info_le measurable_fst)] at c2
  filter_upwards [m0, m1, c0, c1, c2, tower] with w h0 h1 e0 e1 e2 e3
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e3] at e0 e1 e2
  rw [e2, e0] at h0
  rw [e1] at h1
  refine sub_nonneg.2 (le_min ?_ ?_) <;> linarith

theorem integrable_reportValue [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (l : Fin 2 → Action → ℝ) : Integrable (reportValue q l Q) (jointLaw q Q) :=
  (integrable_condRisk hq _ _).sub integrable_condExp

/-- The value at the observed prices averages to the reduction in risk of the record. -/
theorem integral_reportValue [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    ∫ w, reportValue q l Q w ∂jointLaw q Q =
      lawRisk (2 * (1 - q) * gap0 l) (2 * q * gap1 l) (priceLaw Q) -
        lawRisk (2 * (1 - q) * gap0 l) (2 * q * gap1 l) Q := by
  have := isProbabilityMeasure_jointLaw hq Q
  have a := integral_condRisk (Q := Q) hq measurable_fst h0 h1
  have b := integral_condRisk (Q := Q) hq measurable_id h0 h1
  simp only [Measure.map_id] at b
  unfold reportValue
  rw [integral_sub (integrable_condRisk hq _ _) integrable_condExp, integral_condExp (info_le measurable_fst), a, b]
  rfl

/-- Multiplying by a bounded function of the prices and averaging is the same before and after conditioning. -/
theorem integral_mul_condExp [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {φ : X → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) {F : Fin 2 × (X × V) → ℝ}
    (hF : Integrable F (jointLaw q Q)) :
    Integrable (fun w => φ w.2.1 * F w) (jointLaw q Q) ∧
    Integrable (fun w => φ w.2.1 * ((jointLaw q Q)[F | info Prod.fst]) w) (jointLaw q Q) ∧
    ∫ w, φ w.2.1 * F w ∂jointLaw q Q = ∫ w, φ w.2.1 * ((jointLaw q Q)[F | info Prod.fst]) w ∂jointLaw q Q := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hm : Measurable[info Prod.fst] fun w : Fin 2 × (X × V) => φ w.2.1 :=
    hφ.comp (comap_measurable fun w : Fin 2 × (X × V) => w.2.1)
  have ha : AEStronglyMeasurable (fun w : Fin 2 × (X × V) => φ w.2.1) (jointLaw q Q) :=
    (hφ.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
  have i1 : Integrable (fun w => φ w.2.1 * F w) (jointLaw q Q) := hF.bdd_mul ha (ae_of_all _ fun w => hC _)
  refine ⟨i1, integrable_condExp.bdd_mul ha (ae_of_all _ fun w => hC _), ?_⟩
  rw [← integral_condExp (info_le measurable_fst)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable i1 hF)

/-- Expected loss of a waiting rule: a constant, plus an average of conditional expected excess losses. -/
theorem waitingLoss_eq [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (ψ : ℝ) {β : X → ℝ} (hβ : Measurable β)
    (h01 : ∀ x, β x ∈ Icc (0 : ℝ) 1) (κ0 : Kernel X Action) [IsMarkovKernel κ0] (κ1 : Kernel (X × V) Action)
    [IsMarkovKernel κ1] :
    waitingLoss q l ψ Q β κ0 κ1 = (1 - q) * lowestLoss l 0 + q * lowestLoss l 1 +
      ∫ w, ((1 - β w.2.1) * ((jointLaw q Q)[excessAt l Prod.fst κ0 | info Prod.fst]) w +
        β w.2.1 * (ψ + ((jointLaw q Q)[excessAt l id κ1 | info Prod.fst]) w)) ∂jointLaw q Q := by
  have := isProbabilityMeasure_jointLaw hq Q
  have m0 := measurable_excessAt h0 h1 measurable_fst κ0 (T := (Prod.fst : X × V → X))
  have m1 := measurable_excessAt h0 h1 measurable_id κ1 (T := (id : X × V → X × V))
  have i0 := integrable_excessAt (Q := Q) hq h0 h1 measurable_fst κ0
  have i1 := integrable_excessAt (Q := Q) hq h0 h1 measurable_id κ1
  have b1 : ∀ x, |β x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  have b0 : ∀ x, |1 - β x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (sub_nonneg.2 (h01 x).2)]; linarith [(h01 x).1]
  have hβ' : Measurable fun x => 1 - β x := measurable_const.sub hβ
  obtain ⟨a1, a2, a3⟩ := integral_mul_condExp hq hβ' b0 i0
  obtain ⟨c1, c2, c3⟩ := integral_mul_condExp hq hβ b1 i1
  have ib : Integrable (fun w : Fin 2 × (X × V) => β w.2.1 * ψ) (jointLaw q Q) :=
    (integrable_bdd (hβ.comp (measurable_fst.comp measurable_snd)) (C := 1) fun w => b1 _).mul_const ψ
  -- average of the unconditional excess losses
  have e1 : ∫ w, ((1 - β w.2.1) * ((jointLaw q Q)[excessAt l Prod.fst κ0 | info Prod.fst]) w +
        β w.2.1 * (ψ + ((jointLaw q Q)[excessAt l id κ1 | info Prod.fst]) w)) ∂jointLaw q Q =
      ∫ w, ((1 - β w.2.1) * excessAt l Prod.fst κ0 w + β w.2.1 * (ψ + excessAt l id κ1 w)) ∂jointLaw q Q := by
    have s2 : Integrable (fun w => β w.2.1 * ψ +
      β w.2.1 * ((jointLaw q Q)[excessAt l id κ1 | info Prod.fst]) w) (jointLaw q Q) := ib.add c2
    have s1 : Integrable (fun w => β w.2.1 * ψ + β w.2.1 * excessAt l id κ1 w) (jointLaw q Q) := ib.add c1
    simp_rw [mul_add]
    rw [integral_add a2 s2, integral_add ib c2, integral_add a1 s1, integral_add ib c1, a3, c3]
  have hmβ : Measurable fun w : Fin 2 × (X × V) => β w.2.1 := hβ.comp (measurable_fst.comp measurable_snd)
  have mF : Measurable fun w : Fin 2 × (X × V) =>
      (1 - β w.2.1) * excessAt l Prod.fst κ0 w + β w.2.1 * (ψ + excessAt l id κ1 w) :=
    ((measurable_const.sub hmβ).mul m0).add (hmβ.mul (measurable_const.add m1))
  have hC : ∀ w : Fin 2 × (X × V),
      |(1 - β w.2.1) * excessAt l Prod.fst κ0 w + β w.2.1 * (ψ + excessAt l id κ1 w)| ≤
        (gap0 l + gap1 l) + (|ψ| + (gap0 l + gap1 l)) := by
    intro w
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b0 _)).trans (excessAt_bound h0 h1 _ κ0 w)
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (b1 _)).trans ((abs_add_le _ _).trans ?_)
      exact add_le_add le_rfl (excessAt_bound h0 h1 _ κ1 w)
  have iF : ∀ i, Integrable (fun z : X × V =>
      (1 - β z.1) * excessAt l Prod.fst κ0 (i, z) + β z.1 * (ψ + excessAt l id κ1 (i, z))) (Q i) := fun i =>
    integrable_bdd (mF.comp measurable_prodMk_left) fun z => hC (i, z)
  have key : ∀ i, ∫ z, ((1 - β z.1) * ∫ a, l i a ∂κ0 z.1 + β z.1 * (ψ + ∫ a, l i a ∂κ1 z)) ∂Q i =
      lowestLoss l i +
        ∫ z, ((1 - β z.1) * excessAt l Prod.fst κ0 (i, z) + β z.1 * (ψ + excessAt l id κ1 (i, z))) ∂Q i := by
    intro i
    have e : ∀ z : X × V, (1 - β z.1) * ∫ a, l i a ∂κ0 z.1 + β z.1 * (ψ + ∫ a, l i a ∂κ1 z) =
        lowestLoss l i + ((1 - β z.1) * excessAt l Prod.fst κ0 (i, z) + β z.1 * (ψ + excessAt l id κ1 (i, z))) := by
      intro z
      unfold excessAt
      simp only [id]
      rw [integral_action κ0 (l i), integral_action κ1 (l i), integral_action κ0 (excess l i),
        integral_action κ1 (excess l i)]
      unfold excess
      ring
    simp_rw [e]
    rw [integral_add (integrable_const _) (iF i)]
    simp
  rw [e1, integral_jointLaw hq Q mF (iF 0) (iF 1)]
  unfold waitingLoss
  rw [key 0, key 1]
  ring

/-- **Best rule when the purchase may wait.** The least expected loss, fee included, is the one with the prices alone
minus the average of `max (g - ψ) 0`. It is attained by buying exactly where `g > ψ`. -/
theorem waiting_isLeast [∀ i, IsProbabilityMeasure (Q i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (ψ : ℝ) :
    (∃ gx : X → ℝ, Measurable gx ∧ reportValue q l Q = (fun w => gx w.2.1) ∧
      ∃ (κ0 : Kernel X Action) (κ1 : Kernel (X × V) Action), IsMarkovKernel κ0 ∧ IsMarkovKernel κ1 ∧
        waitingLoss q l ψ Q ({x | ψ < gx x}.indicator 1) κ0 κ1 =
          bestLoss q l (priceLaw Q) - ∫ w, max (reportValue q l Q w - ψ) 0 ∂jointLaw q Q) ∧
    IsLeast (waitingAttainable q l ψ Q)
      (bestLoss q l (priceLaw Q) - ∫ w, max (reportValue q l Q w - ψ) 0 ∂jointLaw q Q) := by
  have := isProbabilityMeasure_jointLaw hq Q
  set μ := jointLaw q Q with hμ
  set r : Fin 2 × (X × V) → ℝ := fun w => condRisk (gap0 l) (gap1 l) (posterior q Q Prod.fst w) with hr
  set r' : Fin 2 × (X × V) → ℝ := fun w => condRisk (gap0 l) (gap1 l) (posterior q Q id w) with hr'
  have ir : Integrable r μ := integrable_condRisk hq _ _
  have ir' : Integrable r' μ := integrable_condRisk hq _ _
  have ig : Integrable (reportValue q l Q) μ := integrable_reportValue hq l
  have im : Integrable (fun w => max (reportValue q l Q w - ψ) 0) μ := (ig.sub (integrable_const ψ)).pos_part
  have hbest : bestLoss q l (priceLaw Q) = (1 - q) * lowestLoss l 0 + q * lowestLoss l 1 + ∫ w, r w ∂μ := by
    rw [bestLoss_eq_excess, bestLoss_excess_prior (priceLaw Q) hq h0 h1]
    congr 1
    exact (integral_condRisk (Q := Q) hq measurable_fst h0 h1).symm
  -- a version of the value that is a function of the prices
  have gm : StronglyMeasurable[info Prod.fst] (reportValue q l Q) := by
    have a : StronglyMeasurable[info Prod.fst] (posterior q Q (Prod.fst : X × V → X)) := stronglyMeasurable_condExp
    exact (((measurable_condRisk _ _).comp a.measurable).sub
      (stronglyMeasurable_condExp (μ := μ) (f := r')).measurable).stronglyMeasurable
  obtain ⟨gx, hgx, egx⟩ := gm.exists_eq_measurable_comp
  have egx' : ∀ w, reportValue q l Q w = gx w.2.1 := fun w => congrFun egx w
  have hs : MeasurableSet {x | ψ < gx x} := measurableSet_lt measurable_const hgx.measurable
  -- conditional losses of optimal rules
  obtain ⟨κ0, hκ0, eκ0⟩ := condRisk_attained (Q := Q) hq h0 h1 measurable_fst
  obtain ⟨κ1, hκ1, eκ1⟩ := condRisk_attained (Q := Q) hq h0 h1 measurable_id
  have tower : ∀ κ : Kernel (X × V) Action, IsMarkovKernel κ →
      μ[μ[excessAt l id κ | info id] | info Prod.fst] =ᵐ[μ] μ[excessAt l id κ | info Prod.fst] := fun κ _ =>
    condExp_condExp_of_le info_fst_le (info_le measurable_id)
  have eκ1' : μ[excessAt l id κ1 | info Prod.fst] =ᵐ[μ] μ[r' | info Prod.fst] :=
    (tower κ1 hκ1).symm.trans (condExp_congr_ae eκ1)
  have hind : ∀ x, ({x | ψ < gx x}.indicator (1 : X → ℝ)) x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ {x | ψ < gx x} <;> simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true] <;>
      norm_num
  have hatt : waitingLoss q l ψ Q ({x | ψ < gx x}.indicator 1) κ0 κ1 =
      bestLoss q l (priceLaw Q) - ∫ w, max (reportValue q l Q w - ψ) 0 ∂μ := by
    rw [waitingLoss_eq hq h0 h1 ψ (measurable_one.indicator hs) hind κ0 κ1, hbest, add_sub_assoc, ← integral_sub ir im]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [eκ0, eκ1'] with w w0 w1
    have eg : (μ[r' | info Prod.fst]) w = r w - gx w.2.1 := by
      have := egx' w
      unfold reportValue at this
      linarith
    rw [w0, w1, eg, egx' w]
    by_cases hx : ψ < gx w.2.1
    · rw [indicator_of_mem (show w.2.1 ∈ {x | ψ < gx x} from hx), max_eq_left (by linarith)]
      simp only [Pi.one_apply]
      ring
    · rw [indicator_of_notMem (show w.2.1 ∉ {x | ψ < gx x} from hx), max_eq_right (by linarith [not_lt.1 hx])]
      ring
  refine ⟨⟨gx, hgx.measurable, egx, κ0, κ1, hκ0, hκ1, hatt⟩, ?_, ?_⟩
  · exact ⟨_, κ0, κ1, measurable_one.indicator hs, hind, hκ0, hκ1, hatt.symm⟩
  · rintro L ⟨β, k0, k1, hβ, h01, hk0, hk1, rfl⟩
    rw [waitingLoss_eq hq h0 h1 ψ hβ h01 k0 k1, hbest, add_sub_assoc, ← integral_sub ir im]
    refine add_le_add le_rfl ?_
    have b1 : ∀ x, |β x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
    have b0 : ∀ x, |1 - β x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (sub_nonneg.2 (h01 x).2)]; linarith [(h01 x).1]
    have a2 := (integral_mul_condExp hq (measurable_const.sub hβ) b0
      (integrable_excessAt (Q := Q) hq h0 h1 measurable_fst k0)).2.1
    have c2 := (integral_mul_condExp hq hβ b1 (integrable_excessAt (Q := Q) hq h0 h1 measurable_id k1)).2.1
    have ib : Integrable (fun w : Fin 2 × (X × V) => β w.2.1 * ψ) μ :=
      (integrable_bdd (hβ.comp (measurable_fst.comp measurable_snd)) (C := 1) fun w => b1 _).mul_const ψ
    have iR : Integrable (fun w => (1 - β w.2.1) * (μ[excessAt l Prod.fst k0 | info Prod.fst]) w +
        β w.2.1 * (ψ + (μ[excessAt l id k1 | info Prod.fst]) w)) μ := by
      simp_rw [mul_add]
      exact a2.add (ib.add c2)
    refine integral_mono_ae (ir.sub im) iR ?_
    have l0 := condRisk_le_condExp (Q := Q) hq h0 h1 measurable_fst k0
    have l1 : μ[r' | info Prod.fst] ≤ᵐ[μ] μ[excessAt l id k1 | info Prod.fst] :=
      (condExp_mono ir' integrable_condExp (condRisk_le_condExp (Q := Q) hq h0 h1 measurable_id k1)).trans
        (tower k1 hk1).le
    filter_upwards [l0, l1] with w w0 w1
    have eg : (μ[r' | info Prod.fst]) w = r w - reportValue q l Q w := by
      unfold reportValue
      ring
    rw [eg] at w1
    have t0 := mul_le_mul_of_nonneg_left w0 (sub_nonneg.2 (h01 w.2.1).2)
    have t1 := mul_le_mul_of_nonneg_left w1 (h01 w.2.1).1
    have t2 := mul_le_mul_of_nonneg_left (le_max_left (reportValue q l Q w - ψ) 0) (h01 w.2.1).1
    have t3 := mul_le_mul_of_nonneg_right (h01 w.2.1).2 (le_max_right (reportValue q l Q w - ψ) 0)
    simp only [hr] at t0 w0 ⊢
    nlinarith

end Waiting

/-! ## Part 4: agreement with the weighted-density form of Revision 81 -/

section Agreement

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ν : Measure V}
  {f : Fin 2 → X × V → ℝ} {Q : Fin 2 → Measure (X × V)}

/-- The marginal densities are densities of the price laws. -/
theorem hasDensities_marginal [SFinite μ] [SFinite ν] [∀ i, IsProbabilityMeasure (Q i)]
    (h : HasDensities (μ.prod ν) f Q) : HasDensities μ (fun i => marginalFst ν (f i)) (priceLaw Q) := by
  intro i
  refine ⟨(h i).1.stronglyMeasurable.integral_prod_right'.measurable, fun x => integral_nonneg fun v => (h i).2.1 _, ?_⟩
  ext s hs
  rw [priceLaw, Measure.map_apply measurable_fst hs, withDensity_apply _ hs]
  conv_lhs => rw [(h i).2.2]
  rw [withDensity_apply _ (measurable_fst hs), show (Prod.fst ⁻¹' s : Set (X × V)) = s ×ˢ univ by ext; simp,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ (h i).1.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(h.integrable i).prod_right_ae] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun v => (h i).2.1 _)).symm

theorem condRisk_ratio_mul {E : Type*} {f : Fin 2 → E → ℝ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b0 b1 : ℝ) (c : E → ℝ)
    {y : E} (h0 : 0 ≤ f 0 y) (h1 : 0 ≤ f 1 y) :
    condRisk b0 b1 (posteriorRatio q f c y) * mixDensity q f y = min ((1 - q) * b0 * f 0 y) (q * b1 * f 1 y) := by
  have nn : 0 ≤ mixDensity q f y := add_nonneg (mul_nonneg (sub_nonneg.2 hq.2) h0) (mul_nonneg hq.1 h1)
  obtain ⟨a, b⟩ := posteriorRatio_mul hq c h0 h1
  rw [condRisk, min_mul_of_nonneg _ _ nn, mul_right_comm, b, mul_right_comm (posteriorRatio q f c y) b1, a]
  congr 1 <;> ring

theorem measurable_posteriorRatio {E : Type*} [MeasurableSpace E] {f : Fin 2 → E → ℝ} (h0 : Measurable (f 0))
    (h1 : Measurable (f 1)) (q : ℝ) : Measurable (posteriorRatio q f 0) :=
  Measurable.ite (measurable_mixDensity h0 h1 q (MeasurableSet.singleton 0)) measurable_const
    ((h1.const_mul q).div (measurable_mixDensity h0 h1 q))

/-- **The posterior and the weighted-density forms agree.** When the joint records have densities with respect to a
product of s-finite measures, the value of the report at the prices `x` times the averaged price density is the
`conditionalValue` of Revision 81 with gaps `(1 - q) b₀` and `q b₁`, and the two expressions for the expected gain from
waiting are equal. -/
theorem reportValue_weighted [SFinite μ] [SFinite ν] [∀ i, IsProbabilityMeasure (Q i)]
    (h : HasDensities (μ.prod ν) f Q) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l)
    (h1 : 0 ≤ gap1 l) :
    (∃ gx : X → ℝ, Measurable gx ∧ reportValue q l Q =ᵐ[jointLaw q Q] (fun w => gx w.2.1) ∧
      ∀ᵐ x ∂μ, gx x * mixDensity q (fun i => marginalFst ν (f i)) x =
        conditionalValue ν ((1 - q) * gap0 l) (q * gap1 l) (f 0) (f 1) x) ∧
    ∀ ψ : ℝ, ∫ w, max (reportValue q l Q w - ψ) 0 ∂jointLaw q Q =
      ∫ x, max (conditionalValue ν ((1 - q) * gap0 l) (q * gap1 l) (f 0) (f 1) x -
        ψ * mixDensity q (fun i => marginalFst ν (f i)) x) 0 ∂μ := by
  have := isProbabilityMeasure_jointLaw hq Q
  have hP := hasDensities_marginal h
  have hQ : HasDensities (μ.prod ν) f fun i => (Q i).map id := by simpa [Measure.map_id] using h
  set fP : Fin 2 → X → ℝ := fun i => marginalFst ν (f i) with hfP
  set b0 := gap0 l
  set b1 := gap1 l
  set r' : Fin 2 × (X × V) → ℝ := fun w => condRisk b0 b1 (posterior q Q id w) with hr'
  have ir' : Integrable r' (jointLaw q Q) := integrable_condRisk hq _ _
  have nnP : ∀ x, 0 ≤ mixDensity q fP x := fun x =>
    add_nonneg (mul_nonneg (sub_nonneg.2 hq.2) ((hP 0).2.1 x)) (mul_nonneg hq.1 ((hP 1).2.1 x))
  -- a bounded version of the conditional risk as a function of the prices
  obtain ⟨k, hk, ek⟩ := (stronglyMeasurable_condExp (μ := jointLaw q Q) (m := info Prod.fst)
    (f := r')).exists_eq_measurable_comp
  set k' : X → ℝ := fun x => max 0 (min (k x) b0) with hk'
  have mk' : Measurable k' := measurable_const.max (hk.measurable.min measurable_const)
  have bk' : ∀ x, 0 ≤ k' x ∧ k' x ≤ b0 := fun x => ⟨le_max_left _ _, max_le h0 (min_le_right _ _)⟩
  have hr'b : ∀ᵐ w ∂jointLaw q Q, 0 ≤ r' w ∧ r' w ≤ b0 := by
    filter_upwards [posterior_mem (Q := Q) hq measurable_id] with w hw
    exact condRisk_bound h0 h1 hw
  have ekk : (jointLaw q Q)[r' | info Prod.fst] =ᵐ[jointLaw q Q] fun w => k' w.2.1 := by
    have a := condExp_mono (m := info Prod.fst) (integrable_const 0) ir' (hr'b.mono fun w hw => hw.1)
    have b := condExp_mono (m := info Prod.fst) ir' (integrable_const b0) (hr'b.mono fun w hw => hw.2)
    rw [condExp_const (info_le measurable_fst)] at a b
    filter_upwards [a, b] with w a b
    have e : ((jointLaw q Q)[r' | info Prod.fst]) w = k w.2.1 := congrFun ek w
    rw [e] at a b ⊢
    rw [hk']
    simp only
    rw [min_eq_left b, max_eq_right a]
  -- its product with the averaged density is the integral of the smaller weighted density
  set S : X → ℝ := fun x => ∫ v, min ((1 - q) * b0 * f 0 (x, v)) (q * b1 * f 1 (x, v)) ∂ν with hS
  have im := integrable_min_terms ((1 - q) * b0) (q * b1) (h.integrable 0) (h.integrable 1)
  have iS : Integrable S μ := im.integral_prod_left
  have imP : Integrable (mixDensity q fP) μ := ((hP.integrable 0).const_mul _).add ((hP.integrable 1).const_mul _)
  have bkabs : ∀ x, |k' x| ≤ b0 := fun x => by rw [abs_of_nonneg (bk' x).1]; exact (bk' x).2
  have ikm : Integrable (fun x => k' x * mixDensity q fP x) μ :=
    imP.bdd_mul mk'.aestronglyMeasurable (ae_of_all _ bkabs)
  have key : (fun x => k' x * mixDensity q fP x) =ᵐ[μ] S := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ikm iS fun B hB _ => ?_
    have hφ : Measurable (B.indicator (1 : X → ℝ)) := measurable_one.indicator hB
    have b1' : ∀ x, |B.indicator (1 : X → ℝ) x| ≤ 1 := fun x => by by_cases hx : x ∈ B <;> simp [hx]
    have ind : ∀ F : X → ℝ, ∫ x in B, F x ∂μ = ∫ x, B.indicator (1 : X → ℝ) x * F x ∂μ := by
      intro F
      rw [← integral_indicator hB]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ B <;> simp [hx]
    have s1 : ∫ w, B.indicator (1 : X → ℝ) w.2.1 * r' w ∂jointLaw q Q =
        ∫ w, (fun x => B.indicator (1 : X → ℝ) x * k' x) w.2.1 ∂jointLaw q Q := by
      rw [(integral_mul_condExp hq hφ b1' ir').2.2]
      refine integral_congr_ae ?_
      filter_upwards [ekk] with w hw
      rw [hw]
    have s2 := (integral_statistic hq measurable_fst hP (φ := fun x => B.indicator (1 : X → ℝ) x * k' x)
      (hφ.mul mk') (C := b0) fun x => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (b1' x)).trans (bkabs x)).1
    have mr := measurable_posteriorRatio (h 0).1 (h 1).1 q
    have rb : ∀ z, posteriorRatio q f 0 z ∈ Icc (0 : ℝ) 1 := fun z =>
      posteriorRatio_mem hq (by simp) ((h 0).2.1 z) ((h 1).2.1 z)
    have s3 := (integral_statistic hq measurable_id hQ
      (φ := fun z => B.indicator (1 : X → ℝ) z.1 * condRisk b0 b1 (posteriorRatio q f 0 z))
      ((hφ.comp measurable_fst).mul ((measurable_condRisk b0 b1).comp mr)) (C := b0) fun z => by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (b1' z.1)).trans ?_
        rw [abs_of_nonneg (condRisk_bound h0 h1 (rb z)).1]
        exact (condRisk_bound h0 h1 (rb z)).2).1
    have s4 : ∫ w, B.indicator (1 : X → ℝ) w.2.1 * r' w ∂jointLaw q Q =
        ∫ w, (fun z : X × V => B.indicator (1 : X → ℝ) z.1 * condRisk b0 b1 (posteriorRatio q f 0 z)) (id w.2)
          ∂jointLaw q Q := by
      refine integral_congr_ae ?_
      filter_upwards [posterior_eq_ratio hq measurable_id hQ 0] with w hw
      simp only [hr', id]
      rw [hw]
      rfl
    have s5 : ∫ z, B.indicator (1 : X → ℝ) z.1 * condRisk b0 b1 (posteriorRatio q f 0 z) * mixDensity q f z
        ∂μ.prod ν = ∫ x, B.indicator (1 : X → ℝ) x * S x ∂μ := by
      have e : (fun z : X × V => B.indicator (1 : X → ℝ) z.1 * condRisk b0 b1 (posteriorRatio q f 0 z) *
          mixDensity q f z) = fun z => B.indicator (1 : X → ℝ) z.1 *
            min ((1 - q) * b0 * f 0 z) (q * b1 * f 1 z) := by
        funext z
        rw [mul_assoc, condRisk_ratio_mul hq b0 b1 0 ((h 0).2.1 z) ((h 1).2.1 z)]
      have i5 : Integrable (fun z : X × V => B.indicator (1 : X → ℝ) z.1 *
          min ((1 - q) * b0 * f 0 z) (q * b1 * f 1 z)) (μ.prod ν) :=
        im.bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => b1' z.1)
      rw [e, integral_prod _ i5]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hS]
      rw [integral_const_mul]
    rw [ind, ind]
    calc ∫ x, B.indicator (1 : X → ℝ) x * (k' x * mixDensity q fP x) ∂μ
        = ∫ x, B.indicator (1 : X → ℝ) x * k' x * mixDensity q fP x ∂μ := by simp_rw [mul_assoc]
      _ = ∫ x, B.indicator (1 : X → ℝ) x * S x ∂μ := by rw [← s5, ← s3, ← s4, s1, s2]
  -- the value as a function of the prices
  have mrP := measurable_posteriorRatio (hP 0).1 (hP 1).1 q
  have rbP : ∀ x, posteriorRatio q fP 0 x ∈ Icc (0 : ℝ) 1 := fun x =>
    posteriorRatio_mem hq (by simp) ((hP 0).2.1 x) ((hP 1).2.1 x)
  set gx : X → ℝ := fun x => condRisk b0 b1 (posteriorRatio q fP 0 x) - k' x with hgx
  have mgx : Measurable gx := ((measurable_condRisk b0 b1).comp mrP).sub mk'
  have egx : reportValue q l Q =ᵐ[jointLaw q Q] fun w => gx w.2.1 := by
    filter_upwards [ekk, posterior_eq_ratio hq measurable_fst hP 0] with w w1 w2
    show condRisk b0 b1 (posterior q Q Prod.fst w) - ((jointLaw q Q)[r' | info Prod.fst]) w = _
    rw [w1, w2]
  have hval : ∀ᵐ x ∂μ, gx x * mixDensity q fP x = conditionalValue ν ((1 - q) * b0) (q * b1) (f 0) (f 1) x := by
    filter_upwards [key] with x hx
    rw [hgx]
    simp only
    rw [sub_mul, hx, condRisk_ratio_mul hq b0 b1 0 ((hP 0).2.1 x) ((hP 1).2.1 x)]
    rfl
  refine ⟨⟨gx, mgx, egx, hval⟩, fun ψ => ?_⟩
  have bg : ∀ x, |max (gx x - ψ) 0| ≤ b0 + b0 + |ψ| := by
    intro x
    obtain ⟨a, b⟩ := condRisk_bound h0 h1 (rbP x)
    obtain ⟨c, d⟩ := bk' x
    have e1 := neg_abs_le ψ
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    simp only [hgx]
    linarith
  calc ∫ w, max (reportValue q l Q w - ψ) 0 ∂jointLaw q Q
      = ∫ w, (fun x => max (gx x - ψ) 0) w.2.1 ∂jointLaw q Q := by
        refine integral_congr_ae ?_
        filter_upwards [egx] with w hw
        rw [hw]
    _ = ∫ x, max (gx x - ψ) 0 * mixDensity q fP x ∂μ :=
        (integral_statistic hq measurable_fst hP (φ := fun x => max (gx x - ψ) 0)
          ((mgx.sub measurable_const).max measurable_const) bg).1
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hval] with x hx
        rw [max_mul_of_nonneg _ _ (nnP x), sub_mul, hx, zero_mul]

/-- The same at equal priors, with the left side of `Paper1Revision81.conditional_purchase_record` on the right. -/
theorem waiting_gain_eq_weighted [SFinite μ] [SFinite ν] [∀ i, IsProbabilityMeasure (Q i)]
    (h : HasDensities (μ.prod ν) f Q) {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (ψ : ℝ) :
    ∫ w, max (reportValue (1 / 2) l Q w - ψ) 0 ∂jointLaw (1 / 2) Q =
      ∫ x, max (1 / 2 * conditionalValue ν (gap0 l) (gap1 l) (f 0) (f 1) x -
        ψ * (1 / 2 * (marginalFst ν (f 0) x + marginalFst ν (f 1) x))) 0 ∂μ := by
  rw [(reportValue_weighted h (by norm_num) h0 h1).2 ψ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 2
  · unfold conditionalValue
    rw [mul_sub, ← integral_const_mul, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    · congr 1 <;> ring
    · refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1 <;> ring
  · unfold mixDensity
    ring

end Agreement

/-! ## Part 5: main Proposition 7.6 (iv) -/

section PartIV

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- **Main Proposition 7.6 (iv): buying after reading the prices.** Markets have equal prior probability and `Q i` is
an arbitrary joint law of prices and report in market `i`. `p` and `p'` are the conditional probabilities of market 1
given the prices, and given prices and report; `r(p) = min ((1 - p) b₀) (p b₁)`; `g = r(p) - E[r(p') | prices]`. In
order: `E[p' | prices] = p`; `g ≥ 0`; `r(p)` and `E[r(p') | prices]` are the least conditional expected excess losses,
given the prices, of a rule that reads the prices and of one that reads both records, so `g` is what the report is
worth at those prices; `g` averages to the value in (ii); the best rule that may wait buys where `g > ψ` (`g` is a
function `gx` of the prices), and its expected loss, fee included, is below the loss with prices alone by `E max (g -
ψ) 0`; that gain is at least the gain from committing in advance, when the supervisor takes the better of buying and
not buying. -/
theorem main_7_6_iv (l : Fin 2 → Action → ℝ) (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) (Q : Fin 2 → Measure (X × V))
    [∀ i, IsProbabilityMeasure (Q i)] (ψ : ℝ) :
    let Λ := jointLaw (1 / 2) Q
    let p := posterior (1 / 2) Q (Prod.fst : X × V → X)
    let p' := posterior (1 / 2) Q (id : X × V → X × V)
    let r := condRisk (gap0 l) (gap1 l)
    let g := fun w => r (p w) - (Λ[fun w => r (p' w) | info Prod.fst]) w
    let gain := ∫ w, max (g w - ψ) 0 ∂Λ
    Λ[p' | info Prod.fst] =ᵐ[Λ] p ∧
    0 ≤ᵐ[Λ] g ∧
    ((∀ κ : Kernel X Action, IsMarkovKernel κ →
        (fun w => r (p w)) ≤ᵐ[Λ] Λ[excessAt l Prod.fst κ | info Prod.fst]) ∧
      ∃ κ : Kernel X Action, IsMarkovKernel κ ∧
        Λ[excessAt l Prod.fst κ | info Prod.fst] =ᵐ[Λ] fun w => r (p w)) ∧
    ((∀ κ : Kernel (X × V) Action, IsMarkovKernel κ →
        Λ[fun w => r (p' w) | info Prod.fst] ≤ᵐ[Λ] Λ[excessAt l id κ | info Prod.fst]) ∧
      ∃ κ : Kernel (X × V) Action, IsMarkovKernel κ ∧
        Λ[excessAt l id κ | info Prod.fst] =ᵐ[Λ] Λ[fun w => r (p' w) | info Prod.fst]) ∧
    ∫ w, g w ∂Λ = lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) Q ∧
    (∃ gx : X → ℝ, Measurable gx ∧ g = (fun w => gx w.2.1) ∧
      ∃ (κ0 : Kernel X Action) (κ1 : Kernel (X × V) Action), IsMarkovKernel κ0 ∧ IsMarkovKernel κ1 ∧
        waitingLoss (1 / 2) l ψ Q ({x | ψ < gx x}.indicator 1) κ0 κ1 = bestLoss (1 / 2) l (priceLaw Q) - gain) ∧
    IsLeast (waitingAttainable (1 / 2) l ψ Q) (bestLoss (1 / 2) l (priceLaw Q) - gain) ∧
    bestLoss (1 / 2) l (priceLaw Q) -
      min (bestLoss (1 / 2) l (priceLaw Q)) (bestLoss (1 / 2) l Q + ψ) ≤ gain := by
  intro Λ p p' r g gain
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hΛ : IsProbabilityMeasure Λ := isProbabilityMeasure_jointLaw hq Q
  have ir' : Integrable (fun w => r (p' w)) Λ := integrable_condRisk hq _ _
  have tower : ∀ κ : Kernel (X × V) Action, IsMarkovKernel κ →
      Λ[Λ[excessAt l id κ | info id] | info Prod.fst] =ᵐ[Λ] Λ[excessAt l id κ | info Prod.fst] := fun κ _ =>
    condExp_condExp_of_le info_fst_le (info_le measurable_id)
  have hint : ∫ w, g w ∂Λ = lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) Q := by
    have := integral_reportValue (Q := Q) hq hb0.le hb1.le
    norm_num at this
    norm_num [Λ, g, p, p', r]
    exact this
  obtain ⟨w1, w2⟩ := waiting_isLeast (Q := Q) hq hb0.le hb1.le ψ
  refine ⟨posterior_tower (S := Prod.fst) (T := id) hq measurable_id measurable_fst, reportValue_nonneg hq l,
    ⟨fun κ _ => condRisk_le_condExp hq hb0.le hb1.le measurable_fst κ,
      condRisk_attained hq hb0.le hb1.le measurable_fst⟩, ⟨fun κ hκ => ?_, ?_⟩, hint, w1, w2, ?_⟩
  · exact (condExp_mono ir' integrable_condExp (condRisk_le_condExp hq hb0.le hb1.le measurable_id κ)).trans
      (tower κ hκ).le
  · obtain ⟨κ, hκ, e⟩ := condRisk_attained (Q := Q) hq hb0.le hb1.le measurable_id
    exact ⟨κ, hκ, (tower κ hκ).symm.trans (condExp_congr_ae e)⟩
  · have ig : Integrable g Λ := integrable_reportValue hq l
    have k := conditional_purchase_ge ψ ig
    rw [hint] at k
    rw [bestLoss_half (priceLaw Q) hb0.le hb1.le, bestLoss_half Q hb0.le hb1.le]
    refine le_trans ?_ k
    rcases le_total ((lowestLoss l 0 + lowestLoss l 1) / 2 + lawRisk (gap0 l) (gap1 l) (priceLaw Q))
      ((lowestLoss l 0 + lowestLoss l 1) / 2 + lawRisk (gap0 l) (gap1 l) Q + ψ) with hle | hle
    · rw [min_eq_left hle, sub_self]
      exact le_max_right _ _
    · rw [min_eq_right hle]
      exact le_trans (by linarith) (le_max_left _ _)

end PartIV

end Paper1Revision87
