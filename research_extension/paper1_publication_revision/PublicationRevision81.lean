import Mathlib

/-!
# Paper 1, Revision 81: value of a joint record, principal root, and screening steps

Two markets have equal prior probability. A record has densities `f0`, `f1` in the two markets with respect to a common
measure. Taking the second action in market 0 costs `b0`, taking the first action in market 1 costs `b1`. The risk of
the record is `R = (1/2) ∫ min (b0 f0) (b1 f1)` (`recordRisk`), and a randomized rule `δ : Ω → [0, 1]`, the probability
of the second action given the record, has expected excess loss `(1/2) ∫ (b0 f0 δ + b1 f1 (1 - δ))` (`ruleLoss`).

* Part 1: a price record `p` and a verified record `v` observed together have risk at most that of either record alone,
  and the reduction lies between `0` and `R(P) ≤ min (b0, b1) / 2`.
* Part 2: `recordRisk` is the least expected excess loss over measurable randomized rules, and it is attained.
* Part 3: the value of buying `v` after seeing `p` is nonnegative and averages to the reduction in risk; a fee decision
  made after seeing `p` is worth at least the same decision made before.
* Part 4: the risk is bounded by the Hellinger affinity of the two densities.
* Part 5: a common best action gives risk zero for every record; comparison of penalties within one market.
* Part 6: a strictly convex equilibrium function that vanishes at `D` has no zero above `D` when its slope there is
  nonnegative and has one when the slope is negative.
* Part 7: the slope at the root is increasing in the persistence `a` and in the dealer ratio `ρ`.
* Part 8: error of an estimated class contribution `κ w / (1 - r)`.
* Part 9: the sign of the budget margin after a cut, from a rectangle for `(S, a)`.

The measures are s-finite (every sigma-finite measure is). Hypotheses that a proof does not use are left out, so several
statements are more general than the paper's.
-/

namespace Paper1Revision81

open MeasureTheory Set Filter

/-! ## Definitions -/

section Definitions

variable {Ω P V : Type*} [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace V]

/-- Risk of a record with densities `f0`, `f1` with respect to `μ`: `(1/2) ∫ min (b0 f0) (b1 f1) dμ`. -/
noncomputable def recordRisk (μ : Measure Ω) (b0 b1 : ℝ) (f0 f1 : Ω → ℝ) : ℝ :=
  1 / 2 * ∫ x, min (b0 * f0 x) (b1 * f1 x) ∂μ

/-- Expected excess loss of the randomized rule `δ` under equal priors. -/
noncomputable def ruleLoss (μ : Measure Ω) (b0 b1 : ℝ) (f0 f1 δ : Ω → ℝ) : ℝ :=
  1 / 2 * ∫ x, (b0 * f0 x * δ x + b1 * f1 x * (1 - δ x)) ∂μ

open Classical in
/-- The rule that picks the smaller of the two terms `b0 f0` and `b1 f1` at every record. -/
noncomputable def bayesRule (b0 b1 : ℝ) (f0 f1 : Ω → ℝ) : Ω → ℝ :=
  fun x => if b0 * f0 x ≤ b1 * f1 x then 1 else 0

/-- Density of the first coordinate. -/
noncomputable def marginalFst (ν : Measure V) (f : P × V → ℝ) : P → ℝ := fun p => ∫ v, f (p, v) ∂ν

/-- Density of the second coordinate. -/
noncomputable def marginalSnd (μ : Measure P) (f : P × V → ℝ) : V → ℝ := fun v => ∫ p, f (p, v) ∂μ

/-- Value of the second record at the observed `p`, not divided by the density of `p`. -/
noncomputable def conditionalValue (ν : Measure V) (b0 b1 : ℝ) (f0 f1 : P × V → ℝ) (p : P) : ℝ :=
  min (b0 * marginalFst ν f0 p) (b1 * marginalFst ν f1 p) - ∫ v, min (b0 * f0 (p, v)) (b1 * f1 (p, v)) ∂ν

end Definitions

/-! ## Part 1: risk of a joint record -/

section JointRisk

/-- `min (b0 f0) (b1 f1)` is integrable when `f0` and `f1` are. -/
theorem integrable_min_terms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f0 f1 : Ω → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) :
    Integrable (fun x => min (b0 * f0 x) (b1 * f1 x)) μ :=
  (h0.const_mul b0).inf (h1.const_mul b1)

/-- The integral of the minimum is at most the minimum of the integrals. -/
theorem integral_min_le_min_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f0 f1 : Ω → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) :
    ∫ x, min (b0 * f0 x) (b1 * f1 x) ∂μ ≤ min (b0 * ∫ x, f0 x ∂μ) (b1 * ∫ x, f1 x ∂μ) := by
  have hm := integrable_min_terms b0 b1 h0 h1
  refine le_min ?_ ?_
  · rw [← integral_const_mul]
    exact integral_mono hm (h0.const_mul b0) fun x => min_le_left _ _
  · rw [← integral_const_mul]
    exact integral_mono hm (h1.const_mul b1) fun x => min_le_right _ _

/-- The risk of a record is nonnegative when the costs and the densities are. -/
theorem record_risk_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b0 b1 : ℝ} {f0 f1 : Ω → ℝ}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) : 0 ≤ recordRisk μ b0 b1 f0 f1 := by
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [hf0, hf1] with x h0 h1
  exact le_min (mul_nonneg hb0 h0) (mul_nonneg hb1 h1)

/-- When the two densities integrate to one, the risk of a record is at most `min (b0, b1) / 2`, the expected excess
loss of the better constant action. -/
theorem record_risk_le_half_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f0 f1 : Ω → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) (hi0 : ∫ x, f0 x ∂μ = 1) (hi1 : ∫ x, f1 x ∂μ = 1) :
    recordRisk μ b0 b1 f0 f1 ≤ min b0 b1 / 2 := by
  have h := integral_min_le_min_integral b0 b1 h0 h1
  rw [hi0, hi1, mul_one, mul_one] at h
  unfold recordRisk
  linarith

variable {P V : Type*} [MeasurableSpace P] [MeasurableSpace V] {μ : Measure P} {ν : Measure V}

/-- **Joint risk, first record.** Observing `(p, v)` has risk at most that of observing `p`:
`R(P, V) ≤ R(P)`. -/
theorem joint_risk_le_first [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν)) :
    recordRisk (μ.prod ν) b0 b1 f0 f1 ≤ recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) := by
  have hm := integrable_min_terms b0 b1 h0 h1
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [integral_prod _ hm]
  refine integral_mono_ae hm.integral_prod_left
    (integrable_min_terms b0 b1 h0.integral_prod_left h1.integral_prod_left) ?_
  filter_upwards [h0.prod_right_ae, h1.prod_right_ae] with p hp0 hp1
  exact integral_min_le_min_integral b0 b1 hp0 hp1

/-- Exchanging the order of the two coordinates does not change the risk. -/
theorem record_risk_swap [SFinite μ] [SFinite ν] (b0 b1 : ℝ) (f0 f1 : P × V → ℝ) :
    recordRisk (ν.prod μ) b0 b1 (f0 ∘ Prod.swap) (f1 ∘ Prod.swap) = recordRisk (μ.prod ν) b0 b1 f0 f1 := by
  unfold recordRisk
  rw [← integral_prod_swap (μ := μ) (ν := ν) fun x => min (b0 * f0 x) (b1 * f1 x)]
  rfl

/-- **Joint risk, second record.** Observing `(p, v)` has risk at most that of observing `v`:
`R(P, V) ≤ R(V)`. -/
theorem joint_risk_le_second [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν)) :
    recordRisk (μ.prod ν) b0 b1 f0 f1 ≤ recordRisk ν b0 b1 (marginalSnd μ f0) (marginalSnd μ f1) := by
  have h := joint_risk_le_first b0 b1 h0.swap h1.swap
  rw [record_risk_swap b0 b1 f0 f1] at h
  exact h

/-- **Value of the second record given the first.** For nonnegative densities of `(p, v)` that integrate to one,
`0 ≤ R(P) - R(P, V) ≤ R(P) ≤ min (b0, b1) / 2`. -/
theorem joint_value_bounds_first [SFinite μ] [SFinite ν] {b0 b1 : ℝ} {f0 f1 : P × V → ℝ}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hf0 : 0 ≤ᵐ[μ.prod ν] f0) (hf1 : 0 ≤ᵐ[μ.prod ν] f1)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν))
    (hi0 : ∫ x, f0 x ∂(μ.prod ν) = 1) (hi1 : ∫ x, f1 x ∂(μ.prod ν) = 1) :
    0 ≤ recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 ∧
    recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 ≤
      recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) ∧
    recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) ≤ min b0 b1 / 2 := by
  refine ⟨sub_nonneg.2 (joint_risk_le_first b0 b1 h0 h1), sub_le_self _ (record_risk_nonneg hb0 hb1 hf0 hf1),
    record_risk_le_half_min b0 b1 h0.integral_prod_left h1.integral_prod_left ?_ ?_⟩
  · exact (integral_prod f0 h0).symm.trans hi0
  · exact (integral_prod f1 h1).symm.trans hi1

/-- **Value of the first record given the second.** Under the same hypotheses,
`0 ≤ R(V) - R(P, V) ≤ R(V) ≤ min (b0, b1) / 2`. -/
theorem joint_value_bounds_second [SFinite μ] [SFinite ν] {b0 b1 : ℝ} {f0 f1 : P × V → ℝ}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hf0 : 0 ≤ᵐ[μ.prod ν] f0) (hf1 : 0 ≤ᵐ[μ.prod ν] f1)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν))
    (hi0 : ∫ x, f0 x ∂(μ.prod ν) = 1) (hi1 : ∫ x, f1 x ∂(μ.prod ν) = 1) :
    0 ≤ recordRisk ν b0 b1 (marginalSnd μ f0) (marginalSnd μ f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 ∧
    recordRisk ν b0 b1 (marginalSnd μ f0) (marginalSnd μ f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 ≤
      recordRisk ν b0 b1 (marginalSnd μ f0) (marginalSnd μ f1) ∧
    recordRisk ν b0 b1 (marginalSnd μ f0) (marginalSnd μ f1) ≤ min b0 b1 / 2 := by
  refine ⟨sub_nonneg.2 (joint_risk_le_second b0 b1 h0 h1), sub_le_self _ (record_risk_nonneg hb0 hb1 hf0 hf1),
    record_risk_le_half_min b0 b1 h0.integral_prod_right h1.integral_prod_right ?_ ?_⟩
  · exact (integral_prod_symm f0 h0).symm.trans hi0
  · exact (integral_prod_symm f1 h1).symm.trans hi1

end JointRisk

/-! ## Part 2: the risk is the least expected excess loss -/

section Attainment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The loss integrand of a measurable rule with values in `[0, 1]` is integrable. -/
theorem integrable_rule_terms {f0 f1 δ : Ω → ℝ} (b0 b1 : ℝ) (h0 : Integrable f0 μ) (h1 : Integrable f1 μ)
    (hδ : Measurable δ) (hδ01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => b0 * f0 x * δ x + b1 * f1 x * (1 - δ x)) μ := by
  refine ((h0.const_mul b0).mul_bdd (c := 1) hδ.aestronglyMeasurable ?_).add
    ((h1.const_mul b1).mul_bdd (c := 1) (measurable_const.sub hδ).aestronglyMeasurable ?_)
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hδ01 x).1, (hδ01 x).2]
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hδ01 x).1, (hδ01 x).2]

/-- **Lower bound for every rule.** Every measurable randomized rule with values in `[0, 1]` has expected excess loss at
least `R`. -/
theorem record_risk_le_rule_loss {f0 f1 δ : Ω → ℝ} (b0 b1 : ℝ) (h0 : Integrable f0 μ) (h1 : Integrable f1 μ)
    (hδ : Measurable δ) (hδ01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) :
    recordRisk μ b0 b1 f0 f1 ≤ ruleLoss μ b0 b1 f0 f1 δ := by
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_min_terms b0 b1 h0 h1)
    (integrable_rule_terms b0 b1 h0 h1 hδ hδ01) fun x => ?_) (by norm_num)
  have e0 := mul_le_mul_of_nonneg_right (min_le_left (b0 * f0 x) (b1 * f1 x)) (hδ01 x).1
  have e1 := mul_le_mul_of_nonneg_right (min_le_right (b0 * f0 x) (b1 * f1 x)) (sub_nonneg.2 (hδ01 x).2)
  change min (b0 * f0 x) (b1 * f1 x) ≤ b0 * f0 x * δ x + b1 * f1 x * (1 - δ x)
  linarith

/-- **Attainment.** The rule that picks the smaller term has expected excess loss exactly `R`. -/
theorem bayes_rule_attains_risk (μ : Measure Ω) (b0 b1 : ℝ) (f0 f1 : Ω → ℝ) :
    ruleLoss μ b0 b1 f0 f1 (bayesRule b0 b1 f0 f1) = recordRisk μ b0 b1 f0 f1 := by
  unfold ruleLoss recordRisk
  congr 2
  funext x
  unfold bayesRule
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (not_le.1 h).le]; ring

/-- The rule that picks the smaller term is measurable when the densities are. -/
theorem measurable_bayes_rule {f0 f1 : Ω → ℝ} (b0 b1 : ℝ) (hm0 : Measurable f0) (hm1 : Measurable f1) :
    Measurable (bayesRule b0 b1 f0 f1) := by
  classical
  unfold bayesRule
  exact Measurable.ite (measurableSet_le (hm0.const_mul b0) (hm1.const_mul b1)) measurable_const measurable_const

/-- **The risk is the least expected excess loss.** For measurable integrable densities, `R` is the minimum of the
expected excess loss over all measurable randomized rules with values in `[0, 1]`. -/
theorem risk_is_least_loss {f0 f1 : Ω → ℝ} (b0 b1 : ℝ) (hm0 : Measurable f0) (hm1 : Measurable f1)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) :
    IsLeast {L | ∃ δ : Ω → ℝ, Measurable δ ∧ (∀ x, δ x ∈ Icc (0 : ℝ) 1) ∧ L = ruleLoss μ b0 b1 f0 f1 δ}
      (recordRisk μ b0 b1 f0 f1) := by
  refine ⟨⟨bayesRule b0 b1 f0 f1, measurable_bayes_rule b0 b1 hm0 hm1, fun x => ?_,
    (bayes_rule_attains_risk μ b0 b1 f0 f1).symm⟩, ?_⟩
  · unfold bayesRule
    split_ifs <;> simp
  · rintro L ⟨δ, hδ, hδ01, rfl⟩
    exact record_risk_le_rule_loss b0 b1 h0 h1 hδ hδ01

/-- **Loss in terms of the two laws.** With `P0 = f0 dμ` and `P1 = f1 dμ` and `f1` integrating to one, the loss is
`(b0 E_{P0} δ + b1 (1 - E_{P1} δ)) / 2`, the form used in `Paper1Revision52.decisionLoss`. -/
theorem rule_loss_eq_law_loss {f0 f1 δ : Ω → ℝ} (b0 b1 : ℝ) (hm0 : Measurable f0) (hm1 : Measurable f1)
    (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) (hi1 : ∫ x, f1 x ∂μ = 1)
    (hδ : Measurable δ) (hδ01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) :
    ruleLoss μ b0 b1 f0 f1 δ =
      (b0 * ∫ x, δ x ∂(μ.withDensity fun x => ENNReal.ofReal (f0 x)) +
        b1 * (1 - ∫ x, δ x ∂(μ.withDensity fun x => ENNReal.ofReal (f1 x)))) / 2 := by
  have hbd : ∀ᵐ x ∂μ, ‖δ x‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hδ01 x).1, (hδ01 x).2]
  have law : ∀ f : Ω → ℝ, Measurable f → 0 ≤ᵐ[μ] f →
      ∫ x, δ x ∂(μ.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * δ x ∂μ := by
    intro f hm hf
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  have i0 : Integrable (fun x => f0 x * δ x) μ := h0.mul_bdd (c := 1) hδ.aestronglyMeasurable hbd
  have i1 : Integrable (fun x => f1 x * δ x) μ := h1.mul_bdd (c := 1) hδ.aestronglyMeasurable hbd
  rw [law f0 hm0 hf0, law f1 hm1 hf1]
  have i2 : Integrable (fun x => f1 x - f1 x * δ x) μ := h1.sub i1
  have e : (fun x => b0 * f0 x * δ x + b1 * f1 x * (1 - δ x)) =
      fun x => b0 * (f0 x * δ x) + b1 * (f1 x - f1 x * δ x) := by
    funext x; ring
  unfold ruleLoss
  rw [e, integral_add (i0.const_mul b0) (i2.const_mul b1), integral_const_mul, integral_const_mul,
    integral_sub h1 i1, hi1]
  ring

end Attainment

/-! ## Part 3: buying the second record after seeing the first -/

section ConditionalPurchase

variable {P V : Type*} [MeasurableSpace P] [MeasurableSpace V] {μ : Measure P} {ν : Measure V}

omit [MeasurableSpace P] in
/-- At every `p` whose two sections are integrable, the value of the second record is nonnegative. -/
theorem conditional_value_nonneg {f0 f1 : P × V → ℝ} (b0 b1 : ℝ) {p : P}
    (h0 : Integrable (fun v => f0 (p, v)) ν) (h1 : Integrable (fun v => f1 (p, v)) ν) :
    0 ≤ conditionalValue ν b0 b1 f0 f1 p :=
  sub_nonneg.2 (integral_min_le_min_integral b0 b1 h0 h1)

/-- The value of the second record is nonnegative at almost every `p`. -/
theorem conditional_value_nonneg_ae [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν)) :
    0 ≤ᵐ[μ] conditionalValue ν b0 b1 f0 f1 := by
  filter_upwards [h0.prod_right_ae, h1.prod_right_ae] with p hp0 hp1
  exact conditional_value_nonneg b0 b1 hp0 hp1

/-- The conditional value is an integrable function of `p`. -/
theorem integrable_conditional_value [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν)) :
    Integrable (conditionalValue ν b0 b1 f0 f1) μ :=
  (integrable_min_terms b0 b1 h0.integral_prod_left h1.integral_prod_left).sub
    (integrable_min_terms b0 b1 h0 h1).integral_prod_left

/-- Half the integral of the conditional value is the reduction in risk `R(P) - R(P, V)`. -/
theorem integral_conditional_value [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν)) :
    1 / 2 * ∫ p, conditionalValue ν b0 b1 f0 f1 p ∂μ =
      recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 := by
  have hm := integrable_min_terms b0 b1 h0 h1
  have e : ∫ p, conditionalValue ν b0 b1 f0 f1 p ∂μ =
      ∫ p, min (b0 * marginalFst ν f0 p) (b1 * marginalFst ν f1 p) ∂μ -
        ∫ p, ∫ v, min (b0 * f0 (p, v)) (b1 * f1 (p, v)) ∂ν ∂μ :=
    integral_sub (integrable_min_terms b0 b1 h0.integral_prod_left h1.integral_prod_left) hm.integral_prod_left
  unfold recordRisk
  rw [e, integral_prod _ hm]
  ring

/-- For integrable `h` and `m` on any measure space and a real fee `ψ`,
`∫ max (h - ψ m) 0 ≥ max (∫ h - ψ ∫ m) 0`. -/
theorem integral_pos_part_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h m : Ω → ℝ} (ψ : ℝ)
    (hh : Integrable h μ) (hm : Integrable m μ) :
    max (∫ x, h x ∂μ - ψ * ∫ x, m x ∂μ) 0 ≤ ∫ x, max (h x - ψ * m x) 0 ∂μ := by
  have hi : Integrable (fun x => h x - ψ * m x) μ := hh.sub (hm.const_mul ψ)
  refine max_le ?_ (integral_nonneg fun x => le_max_right _ _)
  rw [← integral_const_mul, ← integral_sub hh (hm.const_mul ψ)]
  exact integral_mono hi hi.pos_part fun x => le_max_left _ _

/-- **Conditional purchase, abstract form.** On a probability space, for an integrable value `g` and a fee `ψ`, deciding
after seeing the state is worth at least deciding before: `E[max (g - ψ) 0] ≥ max (E g - ψ) 0`. -/
theorem conditional_purchase_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (ψ : ℝ) (hg : Integrable g μ) : max (∫ x, g x ∂μ - ψ) 0 ≤ ∫ x, max (g x - ψ) 0 ∂μ := by
  simpa using integral_pos_part_ge ψ hg (integrable_const (1 : ℝ))

/-- **Conditional purchase of the second record.** With densities of `(p, v)` that integrate to one and the prior
density `m(p) = (f0(p) + f1(p)) / 2` of the first record, buying at the fee `ψ` exactly where `ψ m` is below half the
conditional value gives a gain of at least `max (R(P) - R(P, V) - ψ) 0`, the gain of the best decision made before
seeing `p`. -/
theorem conditional_purchase_record [SFinite μ] [SFinite ν] {f0 f1 : P × V → ℝ} (b0 b1 ψ : ℝ)
    (h0 : Integrable f0 (μ.prod ν)) (h1 : Integrable f1 (μ.prod ν))
    (hi0 : ∫ x, f0 x ∂(μ.prod ν) = 1) (hi1 : ∫ x, f1 x ∂(μ.prod ν) = 1) :
    max (recordRisk μ b0 b1 (marginalFst ν f0) (marginalFst ν f1) - recordRisk (μ.prod ν) b0 b1 f0 f1 - ψ) 0 ≤
      ∫ p, max (1 / 2 * conditionalValue ν b0 b1 f0 f1 p -
        ψ * (1 / 2 * (marginalFst ν f0 p + marginalFst ν f1 p))) 0 ∂μ := by
  have j0 : Integrable (marginalFst ν f0) μ := h0.integral_prod_left
  have j1 : Integrable (marginalFst ν f1) μ := h1.integral_prod_left
  have e0 : ∫ p, marginalFst ν f0 p ∂μ = 1 := (integral_prod f0 h0).symm.trans hi0
  have e1 : ∫ p, marginalFst ν f1 p ∂μ = 1 := (integral_prod f1 h1).symm.trans hi1
  have h := integral_pos_part_ge ψ ((integrable_conditional_value b0 b1 h0 h1).const_mul (1 / 2))
    ((j0.add j1).const_mul (1 / 2))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_conditional_value b0 b1 h0 h1, integral_const_mul, integral_add j0 j1, e0, e1] at h
  norm_num at h ⊢
  exact h

end ConditionalPurchase

/-! ## Part 4: affinity bound -/

section Affinity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The geometric mean of two nonnegative integrable densities is integrable. -/
theorem integrable_sqrt_density {f0 f1 : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) : Integrable (fun x => Real.sqrt (f0 x * f1 x)) μ := by
  refine (h0.add h1).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable (h0.aestronglyMeasurable.mul h1.aestronglyMeasurable)) ?_
  filter_upwards [hf0, hf1] with x a0 a1
  simp only [Pi.zero_apply] at a0 a1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg a0 a1, ?_⟩
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg a0 a1, sq_nonneg (f0 x), sq_nonneg (f1 x)]

/-- **Affinity bound.** `∫ min (b0 f0) (b1 f1) ≤ √(b0 b1) ∫ √(f0 f1)` for nonnegative costs and nonnegative integrable
densities. -/
theorem integral_min_le_affinity {b0 b1 : ℝ} {f0 f1 : Ω → ℝ} (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) :
    ∫ x, min (b0 * f0 x) (b1 * f1 x) ∂μ ≤ Real.sqrt (b0 * b1) * ∫ x, Real.sqrt (f0 x * f1 x) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_min_terms b0 b1 h0 h1)
    ((integrable_sqrt_density hf0 hf1 h0 h1).const_mul _) ?_
  filter_upwards [hf0, hf1] with x a0 a1
  have c0 : 0 ≤ b0 * f0 x := mul_nonneg hb0 a0
  have c1 : 0 ≤ b1 * f1 x := mul_nonneg hb1 a1
  rw [← Real.sqrt_mul (mul_nonneg hb0 hb1)]
  refine Real.le_sqrt_of_sq_le ?_
  calc min (b0 * f0 x) (b1 * f1 x) ^ 2
      = min (b0 * f0 x) (b1 * f1 x) * min (b0 * f0 x) (b1 * f1 x) := sq _
    _ ≤ (b0 * f0 x) * (b1 * f1 x) := mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min c0 c1) c0
    _ = b0 * b1 * (f0 x * f1 x) := by ring

/-- The affinity bound for the risk: `R ≤ (1/2) √(b0 b1) ∫ √(f0 f1)`. -/
theorem record_risk_le_affinity {b0 b1 : ℝ} {f0 f1 : Ω → ℝ} (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) :
    recordRisk μ b0 b1 f0 f1 ≤ 1 / 2 * (Real.sqrt (b0 * b1) * ∫ x, Real.sqrt (f0 x * f1 x) ∂μ) :=
  mul_le_mul_of_nonneg_left (integral_min_le_affinity hb0 hb1 hf0 hf1 h0 h1) (by norm_num)

end Affinity

/-! ## Part 5: common best action and penalty comparison -/

section CommonAction

/-- **Zero regret.** If one of the two costs is zero, the risk is zero for every record with nonnegative densities. -/
theorem risk_zero_of_dominance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b0 b1 : ℝ} {f0 f1 : Ω → ℝ}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) (h : b0 = 0 ∨ b1 = 0) :
    recordRisk μ b0 b1 f0 f1 = 0 := by
  have e : ∫ x, min (b0 * f0 x) (b1 * f1 x) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf0, hf1] with x a0 a1
    rcases h with rfl | rfl
    · simpa using mul_nonneg hb1 a1
    · simpa using mul_nonneg hb0 a0
  unfold recordRisk
  rw [e, mul_zero]

/-- **Common best action.** Let `U0, U1` and `H0, H1` be the losses of the two actions in markets 0 and 1. If one action
is at least as good in both markets, the record with regrets `max (H0 - U0) 0` and `max (U1 - H1) 0` has risk zero. -/
theorem risk_zero_of_common_action {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U0 U1 H0 H1 : ℝ} {f0 f1 : Ω → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f0) (hf1 : 0 ≤ᵐ[μ] f1) (h : (U0 ≤ H0 ∧ U1 ≤ H1) ∨ (H0 ≤ U0 ∧ H1 ≤ U1)) :
    recordRisk μ (max (H0 - U0) 0) (max (U1 - H1) 0) f0 f1 = 0 := by
  refine risk_zero_of_dominance (le_max_right _ _) (le_max_right _ _) hf0 hf1 ?_
  rcases h with h | h
  · exact Or.inr (max_eq_right (sub_nonpos.2 h.2))
  · exact Or.inl (max_eq_right (sub_nonpos.2 h.1))

open Classical in
/-- Loss of an action with opportunity cost `c` that leaves the budget `S`: the cost plus the penalty `π` if `S` is
above the ceiling `sbar`. -/
noncomputable def actionLoss (c π S sbar : ℝ) : ℝ := c + if sbar < S then π else 0

/-- **Penalty comparison, breaching halt.** If the throttle complies, the halt breaches the ceiling and the penalty is at
least `max 0 (cU - cH)`, the throttle's loss is at most the halt's. -/
theorem throttle_loss_le_breaching_halt {cU cH π SU SH sbar : ℝ} (hU : SU ≤ sbar) (hH : sbar < SH)
    (hπ : max 0 (cU - cH) ≤ π) : actionLoss cU π SU sbar ≤ actionLoss cH π SH sbar := by
  unfold actionLoss
  simp only [not_lt.2 hU, hH, ite_true, ite_false]
  linarith [le_max_right 0 (cU - cH)]

/-- **Penalty comparison, complying halt.** If both actions comply and `cU ≤ cH`, the throttle's loss is at most the
halt's, whatever the penalty. -/
theorem throttle_loss_le_complying_halt {cU cH π SU SH sbar : ℝ} (hU : SU ≤ sbar) (hH : SH ≤ sbar) (hc : cU ≤ cH) :
    actionLoss cU π SU sbar ≤ actionLoss cH π SH sbar := by
  unfold actionLoss
  simp only [not_lt.2 hU, not_lt.2 hH, ite_false]
  linarith

end CommonAction

/-! ## Part 6: the principal root of a strictly convex function -/

section PrincipalRoot

/-- **Nonnegative slope.** If `F` is strictly convex on `[D, 1]`, vanishes at `D` and has a nonnegative right derivative
there, then `F > 0` on `(D, 1]`. -/
theorem convex_pos_of_slope_nonneg {F : ℝ → ℝ} {D m : ℝ} (hF : StrictConvexOn ℝ (Icc D 1) F) (hD : F D = 0)
    (hd : HasDerivWithinAt F m (Ici D) D) (hm : 0 ≤ m) : ∀ z ∈ Ioc D 1, 0 < F z := by
  intro z hz
  have hs : m < slope F D z := hF.lt_slope_of_hasDerivWithinAt_Ioi ⟨le_rfl, hz.1.le.trans hz.2⟩ ⟨hz.1.le, hz.2⟩ hz.1
    (hd.mono Ioi_subset_Ici_self)
  rw [slope_def_field, hD, sub_zero] at hs
  have := (lt_div_iff₀ (sub_pos.2 hz.1)).1 (lt_of_le_of_lt hm hs)
  simpa using this

/-- **Negative slope.** If `F` is continuous on `[D, 1]`, vanishes at `D`, has a negative right derivative there and is
positive at `1`, then `F` has a zero strictly between `D` and `1`. Convexity is not needed. -/
theorem root_of_slope_neg {F : ℝ → ℝ} {D m : ℝ} (hD1 : D < 1) (hD : F D = 0)
    (hd : HasDerivWithinAt F m (Ici D) D) (hm : m < 0) (hc : ContinuousOn F (Icc D 1)) (h1 : 0 < F 1) :
    ∃ z ∈ Ioo D 1, F z = 0 := by
  have ht : Tendsto (slope F D) (nhdsWithin D (Ioi D)) (nhds m) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hd.mono Ioi_subset_Ici_self)
  obtain ⟨x, hx, hxI⟩ := ((ht.eventually (eventually_lt_nhds hm)).and (Ioo_mem_nhdsGT hD1)).exists
  have hxneg : F x < 0 := by
    rw [slope_def_field, hD, sub_zero] at hx
    simpa using (div_lt_iff₀ (sub_pos.2 hxI.1)).1 hx
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hxI.2.le (hc.mono (Icc_subset_Icc_left hxI.1.le)) ⟨hxneg, h1⟩
  exact ⟨z, ⟨hxI.1.trans hz.1, hz.2⟩, hz0⟩

/-- **Principal root criterion.** For `F` strictly convex and continuous on `[D, 1]` with `F D = 0 < F 1` and right
derivative `m` at `D`, the root `D` is the largest zero of `F` in `[D, 1]` if and only if `m ≥ 0`. -/
theorem principal_root_iff {F : ℝ → ℝ} {D m : ℝ} (hD1 : D < 1) (hF : StrictConvexOn ℝ (Icc D 1) F) (hD : F D = 0)
    (hd : HasDerivWithinAt F m (Ici D) D) (hc : ContinuousOn F (Icc D 1)) (h1 : 0 < F 1) :
    IsGreatest {z | z ∈ Icc D 1 ∧ F z = 0} D ↔ 0 ≤ m := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨z, hz, hz0⟩ := root_of_slope_neg hD1 hD hd (not_le.1 hm) hc h1
    exact absurd (h.2 ⟨⟨hz.1.le, hz.2.le⟩, hz0⟩) (not_le.2 hz.1)
  · intro hm
    refine ⟨⟨⟨le_rfl, hD1.le⟩, hD⟩, fun z hz => ?_⟩
    by_contra hlt
    exact absurd hz.2 (convex_pos_of_slope_nonneg hF hD hd hm z ⟨not_le.1 hlt, hz.1.2⟩).ne'

end PrincipalRoot

/-! ## Part 7: monotonicity of the slope -/

section SlopeMonotone

/-- The slope `1 - (1 - d - a)(1 + ρ²) / (d (ρ² - 1)) - (1/d) Σ c_i r_i / (d + a - r_i)` of the equilibrium function at
the root `d`, for persistence `a`, dealer ratio `ρ` and finitely many groups. -/
noncomputable def rootSlope {ι : Type*} (s : Finset ι) (c r : ι → ℝ) (d a ρ : ℝ) : ℝ :=
  1 - (1 - d - a) * (1 + ρ ^ 2) / (d * (ρ ^ 2 - 1)) - 1 / d * ∑ i ∈ s, c i * r i / (d + a - r i)

/-- **Slope monotonicity.** For `d > 0`, nonnegative `c_i` and `r_i`, `r_i < d + a`, `1 < ρ ≤ ρ'`, `a ≤ a'` and
`d + a' ≤ 1`, the slope at `(a', ρ')` is at least the slope at `(a, ρ)`. -/
theorem root_slope_mono {ι : Type*} {s : Finset ι} {c r : ι → ℝ} {d a a' ρ ρ' : ℝ} (hd : 0 < d)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, 0 ≤ r i) (hda : ∀ i ∈ s, r i < d + a) (hρ : 1 < ρ) (ha : a ≤ a')
    (ha' : d + a' ≤ 1) (hρρ : ρ ≤ ρ') : rootSlope s c r d a ρ ≤ rootSlope s c r d a' ρ' := by
  have q : 0 < ρ ^ 2 - 1 := by nlinarith
  have qq : ρ ^ 2 ≤ ρ' ^ 2 := by nlinarith
  have q' : 0 < ρ' ^ 2 - 1 := by linarith
  have hratio : (1 + ρ' ^ 2) / (d * (ρ' ^ 2 - 1)) ≤ (1 + ρ ^ 2) / (d * (ρ ^ 2 - 1)) := by
    rw [div_le_div_iff₀ (mul_pos hd q') (mul_pos hd q)]
    nlinarith [mul_nonneg hd.le (sub_nonneg.2 qq)]
  have h1 : (1 - d - a') * (1 + ρ' ^ 2) / (d * (ρ' ^ 2 - 1)) ≤ (1 - d - a) * (1 + ρ ^ 2) / (d * (ρ ^ 2 - 1)) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul (by linarith) hratio (div_nonneg (by positivity) (mul_pos hd q').le) (by linarith)
  have h2 : ∑ i ∈ s, c i * r i / (d + a' - r i) ≤ ∑ i ∈ s, c i * r i / (d + a - r i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have := hda i hi
    exact div_le_div_of_nonneg_left (mul_nonneg (hc i hi) (hr i hi)) (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hd).le
  unfold rootSlope
  linarith

/-- A nonnegative slope at `(a, ρ)` stays nonnegative at every larger persistence and dealer ratio. -/
theorem root_slope_nonneg_upward {ι : Type*} {s : Finset ι} {c r : ι → ℝ} {d a a' ρ ρ' : ℝ} (hd : 0 < d)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, 0 ≤ r i) (hda : ∀ i ∈ s, r i < d + a) (hρ : 1 < ρ) (ha : a ≤ a')
    (ha' : d + a' ≤ 1) (hρρ : ρ ≤ ρ') (h : 0 ≤ rootSlope s c r d a ρ) : 0 ≤ rootSlope s c r d a' ρ' :=
  h.trans (root_slope_mono hd hc hr hda hρ ha ha' hρρ)

end SlopeMonotone

/-! ## Part 8: error of an estimated contribution -/

section ContributionError

/-- **Contribution error.** For `κ ≥ 0`, `0 ≤ w' ≤ W` and `r, r' ≤ rmax < 1`,
`|κ w / (1 - r) - κ w' / (1 - r')| ≤ κ |w - w'| / (1 - rmax) + κ W |r - r'| / (1 - rmax)²`. -/
theorem contribution_error_le {κ w w' W r r' rmax : ℝ} (hκ : 0 ≤ κ) (hw' : 0 ≤ w') (hW : w' ≤ W) (hr : r ≤ rmax)
    (hr' : r' ≤ rmax) (hmax : rmax < 1) :
    |κ * w / (1 - r) - κ * w' / (1 - r')| ≤
      κ * |w - w'| / (1 - rmax) + κ * W * |r - r'| / (1 - rmax) ^ 2 := by
  have p : 0 < 1 - rmax := by linarith
  have p1 : 0 < 1 - r := by linarith
  have p2 : 0 < 1 - r' := by linarith
  have e : κ * w / (1 - r) - κ * w' / (1 - r') =
      κ * (w - w') / (1 - r) + κ * w' * (r - r') / ((1 - r) * (1 - r')) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_nonneg hκ, abs_of_pos p1]
    exact div_le_div_of_nonneg_left (by positivity) p (by linarith)
  · rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hκ hw'), abs_of_pos (mul_pos p1 p2), sq]
    exact div_le_div₀ (mul_nonneg (mul_nonneg hκ (hw'.trans hW)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hκ) (abs_nonneg _)) (mul_pos p p)
      (mul_le_mul (by linarith) (by linarith) p.le p1.le)

end ContributionError

/-! ## Part 9: cutoff screen -/

section CutoffScreen

/-- **Cutoff screen.** Let `S ∈ [SL, SU]`, `a ∈ [aL, aU]` and `0 ≤ θ ≤ 1`. If the upper end `θ SU + (1 - θ) aU` is at
most the ceiling, so is the budget `θ S + (1 - θ) a`; if the lower end `θ SL + (1 - θ) aL` is above the ceiling, so is the
budget. -/
theorem cutoff_screen {S SL SU a aL aU θ sbar : ℝ} (hS : S ∈ Icc SL SU) (ha : a ∈ Icc aL aU)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (θ * SU + (1 - θ) * aU ≤ sbar → θ * S + (1 - θ) * a ≤ sbar) ∧
    (sbar < θ * SL + (1 - θ) * aL → sbar < θ * S + (1 - θ) * a) := by
  have h0 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have u1 := mul_le_mul_of_nonneg_left hS.2 hθ.1
  have u2 := mul_le_mul_of_nonneg_left ha.2 h0
  have l1 := mul_le_mul_of_nonneg_left hS.1 hθ.1
  have l2 := mul_le_mul_of_nonneg_left ha.1 h0
  constructor <;> intro h <;> linarith

end CutoffScreen

end Paper1Revision81
