import PublicationRevision81
import PublicationRevision52b

/-!
# Paper 1, Revision 87a: main Proposition 7.6 (i), (ii), (iii), (v) and Corollary T1.2

Two markets `0`, `1` and two actions, a common throttle and the halt of one designated class. `l i a` is the loss of
the action `a` in market `i`; `gap0 l = ℓ₀(halt) - ℓ₀(throttle)` and `gap1 l = ℓ₁(throttle) - ℓ₁(halt)` are the
paper's `b₀, b₁`. A record is a pair of probability laws `P 0, P 1`, one for each market, on one measurable space. A
rule is a Markov kernel from records to actions, so it may randomize. `expectedLoss q l P κ` is its expected loss when
market 1 has prior probability `q`, `bestLoss q l P` the least one over all rules (it is attained, `bestLoss_mem`),
and `excess l` the loss table after subtracting the smaller loss in each market.

* Part 1: the least expected loss through densities; the risk `lawRisk b₀ b₁ P = (1/2) ∫ min (b₀ f₀) (b₁ f₁)` does not
  depend on the dominating measure (`lawRisk_eq`); all optimal rules, ties included (`optimal_iff`).
* Part 2: `main_7_6_i`, `main_7_6_ii`, `main_7_6_iii`, `main_7_6_v`. Prices and report are the two coordinates of a
  record on a product space with an arbitrary joint law in each market; no independence and no product density is
  assumed.
* Part 3: `appendix_T1_2`.

Part (iv) is in `PublicationRevision87b`, Gaussian records are in `PublicationRevision87c`, and the two-class
construction, the state equations and exact test cases are in `PublicationRevision87d`.
-/

namespace Paper1Revision87

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52
open scoped ENNReal

/-! ## Part 1: actions, rules and expected losses -/

/-- The two actions: a common throttle and the halt of one designated class. -/
inductive Action
  | throttle
  | halt
  deriving DecidableEq

instance : Fintype Action := ⟨{Action.throttle, Action.halt}, fun a => by cases a <;> simp⟩

instance : MeasurableSpace Action := ⊤

instance : DiscreteMeasurableSpace Action := ⟨fun _ => trivial⟩

/-- `b₀ = ℓ₀(halt) - ℓ₀(throttle)`. -/
def gap0 (l : Fin 2 → Action → ℝ) : ℝ := l 0 .halt - l 0 .throttle

/-- `b₁ = ℓ₁(throttle) - ℓ₁(halt)`. -/
def gap1 (l : Fin 2 → Action → ℝ) : ℝ := l 1 .throttle - l 1 .halt

/-- The smaller of the two losses in market `i`. -/
noncomputable def lowestLoss (l : Fin 2 → Action → ℝ) (i : Fin 2) : ℝ := min (l i .throttle) (l i .halt)

/-- Loss in excess of the better action in the same market. -/
noncomputable def excess (l : Fin 2 → Action → ℝ) (i : Fin 2) (a : Action) : ℝ := l i a - lowestLoss l i

section Rules

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected loss of the randomized rule `κ` (a Markov kernel from records to actions) when market 1 has prior
probability `q` and the record has law `P i` in market `i`. -/
noncomputable def expectedLoss (q : ℝ) (l : Fin 2 → Action → ℝ) (P : Fin 2 → Measure Ω) (κ : Kernel Ω Action) : ℝ :=
  (1 - q) * ∫ x, ∫ a, l 0 a ∂κ x ∂P 0 + q * ∫ x, ∫ a, l 1 a ∂κ x ∂P 1

/-- The expected losses that measurable randomized rules attain. -/
def attainable (q : ℝ) (l : Fin 2 → Action → ℝ) (P : Fin 2 → Measure Ω) : Set ℝ :=
  {L | ∃ κ : Kernel Ω Action, IsMarkovKernel κ ∧ L = expectedLoss q l P κ}

/-- The least expected loss with the record `P` (the infimum over measurable randomized rules). -/
noncomputable def bestLoss (q : ℝ) (l : Fin 2 → Action → ℝ) (P : Fin 2 → Measure Ω) : ℝ := sInf (attainable q l P)

/-- `f 0`, `f 1` are densities of the two laws with respect to `lam`. -/
def HasDensities (lam : Measure Ω) (f : Fin 2 → Ω → ℝ) (P : Fin 2 → Measure Ω) : Prop :=
  ∀ i, Measurable (f i) ∧ (∀ x, 0 ≤ f i x) ∧ P i = lam.withDensity fun x => ENNReal.ofReal (f i x)

/-- `R(E) = (1/2) ∫ min (b₀ f₀) (b₁ f₁)` for the two laws of a record, with densities taken relative to their sum. By
`lawRisk_eq` every other dominating measure gives the same number. -/
noncomputable def lawRisk (b0 b1 : ℝ) (P : Fin 2 → Measure Ω) : ℝ :=
  recordRisk (P 0 + P 1) b0 b1 (rdens (P 0) (P 0 + P 1)) (rdens (P 1) (P 0 + P 1))

/-- Probability with which the rule halts. -/
noncomputable def haltProb (κ : Kernel Ω Action) (x : Ω) : ℝ := (κ x).real {Action.halt}

theorem measurable_haltProb (κ : Kernel Ω Action) : Measurable (haltProb κ) :=
  (κ.measurable_coe (MeasurableSet.singleton _)).ennreal_toReal

theorem haltProb_mem (κ : Kernel Ω Action) [IsMarkovKernel κ] (x : Ω) : haltProb κ x ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The average of a loss under the rule at one record. -/
theorem integral_action (κ : Kernel Ω Action) [IsMarkovKernel κ] (g : Action → ℝ) (x : Ω) :
    ∫ a, g a ∂κ x = g .halt * haltProb κ x + g .throttle * (1 - haltProb κ x) := by
  have hc : (κ x).real {Action.throttle} = 1 - haltProb κ x := by
    have h := probReal_compl_eq_one_sub (μ := κ x) (MeasurableSet.singleton Action.halt)
    rw [show ({Action.halt}ᶜ : Set Action) = {Action.throttle} by ext a; cases a <;> simp] at h
    exact h
  rw [integral_fintype .of_finite, show (Finset.univ : Finset Action) = {Action.throttle, Action.halt} from rfl,
    Finset.sum_pair (by simp), hc]
  simp only [smul_eq_mul]
  unfold haltProb
  ring

/-- The rule that halts with probability `δ x` at the record `x`. -/
noncomputable def ruleOf (δ : Ω → ℝ) (hδ : Measurable δ) : Kernel Ω Action where
  toFun x := ENNReal.ofReal (δ x) • Measure.dirac Action.halt + ENNReal.ofReal (1 - δ x) • Measure.dirac Action.throttle
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hδ.ennreal_ofReal.mul_const _).add ((measurable_const.sub hδ).ennreal_ofReal.mul_const _)

theorem isMarkov_ruleOf {δ : Ω → ℝ} (hδ : Measurable δ) (h01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) :
    IsMarkovKernel (ruleOf δ hδ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  show (ENNReal.ofReal (δ x) • Measure.dirac Action.halt +
    ENNReal.ofReal (1 - δ x) • Measure.dirac Action.throttle) univ = 1
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (h01 x).1 (sub_nonneg.2 (h01 x).2)]
  simp

theorem haltProb_ruleOf {δ : Ω → ℝ} (hδ : Measurable δ) (h01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) (x : Ω) :
    haltProb (ruleOf δ hδ) x = δ x := by
  show (ENNReal.ofReal (δ x) • Measure.dirac Action.halt +
    ENNReal.ofReal (1 - δ x) • Measure.dirac Action.throttle).real {Action.halt} = δ x
  simp [Measure.real, ENNReal.toReal_ofReal (h01 x).1]

/-! ### Densities -/

variable {lam : Measure Ω} {f : Fin 2 → Ω → ℝ} {P : Fin 2 → Measure Ω}

/-- Every pair of probability laws has densities with respect to their sum. -/
theorem hasDensities_sum (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    HasDensities (P 0 + P 1) ![rdens (P 0) (P 0 + P 1), rdens (P 1) (P 0 + P 1)] P := by
  have key : ∀ R : Measure Ω, IsProbabilityMeasure R → R ≪ P 0 + P 1 →
      R = (P 0 + P 1).withDensity fun x => ENNReal.ofReal (rdens R (P 0 + P 1) x) := by
    intro R hR hac
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq R (P 0 + P 1) hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top R (P 0 + P 1)] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  intro i
  fin_cases i
  · exact ⟨measurable_rdens _ _, rdens_nonneg _ _, key _ inferInstance (absolutelyContinuous_add_left' _ _)⟩
  · exact ⟨measurable_rdens _ _, rdens_nonneg _ _, key _ inferInstance (absolutelyContinuous_add_right' _ _)⟩

theorem HasDensities.integral_eq (h : HasDensities lam f P) (i : Fin 2) (φ : Ω → ℝ) :
    ∫ x, φ x ∂P i = ∫ x, f i x * φ x ∂lam := by
  rw [(h i).2.2, integral_withDensity_eq_integral_toReal_smul (h i).1.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal ((h i).2.1 x)]

theorem HasDensities.integrable [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (i : Fin 2) :
    Integrable (f i) lam := by
  refine ⟨(h i).1.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (h i).2.1)]
  have e : ∫⁻ x, ENNReal.ofReal (f i x) ∂lam = P i univ := by
    rw [(h i).2.2, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [e, measure_univ]
  exact ENNReal.one_lt_top

theorem HasDensities.integral_one [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (i : Fin 2) :
    ∫ x, f i x ∂lam = 1 := by
  have := h.integral_eq i fun _ => (1 : ℝ)
  simpa using this.symm

/-- Weighted density of the action `a`: `2 ((1 - q) ℓ₀(a) f₀ + q ℓ₁(a) f₁)`; the factor 2 matches `ruleLoss`. -/
def actionTerm (q : ℝ) (l : Fin 2 → Action → ℝ) (f : Fin 2 → Ω → ℝ) (a : Action) (x : Ω) : ℝ :=
  2 * ((1 - q) * l 0 a * f 0 x + q * l 1 a * f 1 x)

theorem measurable_actionTerm (h : HasDensities lam f P) (q : ℝ) (l : Fin 2 → Action → ℝ) (a : Action) :
    Measurable (actionTerm q l f a) := by
  have h0 := (h 0).1
  have h1 := (h 1).1
  unfold actionTerm
  fun_prop

theorem integrable_actionTerm [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (q : ℝ)
    (l : Fin 2 → Action → ℝ) (a : Action) : Integrable (actionTerm q l f a) lam :=
  (((h.integrable 0).const_mul _).add ((h.integrable 1).const_mul _)).const_mul 2

/-- The expected loss of a rule through densities. -/
theorem expectedLoss_eq_ruleLoss [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (q : ℝ)
    (l : Fin 2 → Action → ℝ) (κ : Kernel Ω Action) [IsMarkovKernel κ] :
    expectedLoss q l P κ = ruleLoss lam 1 1 (actionTerm q l f .halt) (actionTerm q l f .throttle) (haltProb κ) := by
  have hm := measurable_haltProb κ
  have hi : ∀ i, Integrable (fun x => f i x * ∫ a, l i a ∂κ x) lam := by
    intro i
    simp_rw [integral_action κ (l i)]
    have h1 := integrable_rule_terms (l i .halt) (l i .throttle) (h.integrable i) (h.integrable i) hm
      (haltProb_mem κ)
    refine h1.congr (ae_of_all _ fun x => ?_)
    ring
  unfold expectedLoss ruleLoss
  rw [h.integral_eq 0, h.integral_eq 1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [integral_action κ]
  unfold actionTerm
  ring

/-- **General form of (i).** For every loss table, prior and record, the least expected loss over randomized rules is
attained and equals the integral of the smaller weighted density. -/
theorem least_expectedLoss [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (q : ℝ)
    (l : Fin 2 → Action → ℝ) :
    IsLeast (attainable q l P)
      (recordRisk lam 1 1 (actionTerm q l f .halt) (actionTerm q l f .throttle)) := by
  have key := risk_is_least_loss (μ := lam) 1 1 (measurable_actionTerm h q l .halt)
    (measurable_actionTerm h q l .throttle) (integrable_actionTerm h q l .halt) (integrable_actionTerm h q l .throttle)
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, h01, e⟩ := key.1
    have := isMarkov_ruleOf hδ h01
    refine ⟨ruleOf δ hδ, inferInstance, ?_⟩
    rw [expectedLoss_eq_ruleLoss h, e]
    congr 1
    funext x
    exact (haltProb_ruleOf hδ h01 x).symm
  · rintro L ⟨κ, hκ, rfl⟩
    rw [expectedLoss_eq_ruleLoss h]
    exact key.2 ⟨haltProb κ, measurable_haltProb κ, haltProb_mem κ, rfl⟩

theorem bestLoss_mem (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (q : ℝ) (l : Fin 2 → Action → ℝ) :
    IsLeast (attainable q l P) (bestLoss q l P) := by
  have h := least_expectedLoss (hasDensities_sum P) q l
  unfold bestLoss
  rw [h.csInf_eq]
  exact h

theorem bestLoss_le (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (q : ℝ) (l : Fin 2 → Action → ℝ)
    (κ : Kernel Ω Action) [IsMarkovKernel κ] : bestLoss q l P ≤ expectedLoss q l P κ :=
  (bestLoss_mem P q l).2 ⟨κ, inferInstance, rfl⟩

/-! ### Positive gaps -/

/-- Subtracting the smaller loss in each market shifts every expected loss by the same constant. -/
theorem expectedLoss_eq_excess [∀ i, IsProbabilityMeasure (P i)] (q : ℝ) (l : Fin 2 → Action → ℝ)
    (κ : Kernel Ω Action) [IsMarkovKernel κ] :
    expectedLoss q l P κ = (1 - q) * lowestLoss l 0 + q * lowestLoss l 1 + expectedLoss q (excess l) P κ := by
  have key : ∀ i, ∫ x, ∫ a, l i a ∂κ x ∂P i = lowestLoss l i + ∫ x, ∫ a, excess l i a ∂κ x ∂P i := by
    intro i
    have e : ∀ x, ∫ a, l i a ∂κ x = lowestLoss l i + ∫ a, excess l i a ∂κ x := by
      intro x
      rw [integral_action κ (l i), integral_action κ (excess l i)]
      unfold excess
      ring
    simp_rw [e]
    rw [integral_add (integrable_const _)]
    · simp
    · simp_rw [integral_action κ (excess l i)]
      have h1 := integrable_rule_terms (μ := P i) (excess l i .halt) (excess l i .throttle) (integrable_const 1)
        (integrable_const 1) (measurable_haltProb κ) (haltProb_mem κ)
      simpa using h1
  unfold expectedLoss
  rw [key 0, key 1]
  ring

theorem bestLoss_eq_excess (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (q : ℝ)
    (l : Fin 2 → Action → ℝ) :
    bestLoss q l P = (1 - q) * lowestLoss l 0 + q * lowestLoss l 1 + bestLoss q (excess l) P := by
  obtain ⟨κ, hκ, e⟩ := (bestLoss_mem P q l).1
  obtain ⟨κ', hκ', e'⟩ := (bestLoss_mem P q (excess l)).1
  have h1 := bestLoss_le P q (excess l) κ
  have h2 := bestLoss_le P q l κ'
  rw [expectedLoss_eq_excess] at e h2
  linarith

theorem excess_values {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    excess l 0 .halt = gap0 l ∧ excess l 0 .throttle = 0 ∧ excess l 1 .halt = 0 ∧ excess l 1 .throttle = gap1 l := by
  unfold gap0 at h0
  unfold gap1 at h1
  unfold excess lowestLoss gap0 gap1
  rw [min_eq_left (by linarith : l 0 .throttle ≤ l 0 .halt), min_eq_right (by linarith : l 1 .halt ≤ l 1 .throttle)]
  simp

/-- With positive gaps the weighted densities of the excess losses are those of the paper, so the least expected excess
loss is `∫ min ((1 - q) b₀ f₀) (q b₁ f₁)`, for any dominating measure. -/
theorem least_excess_prior [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) (q : ℝ)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    IsLeast (attainable q (excess l) P) (recordRisk lam (2 * (1 - q) * gap0 l) (2 * q * gap1 l) (f 0) (f 1)) := by
  obtain ⟨a, b, c, d⟩ := excess_values h0 h1
  have key := least_expectedLoss h q (excess l)
  have e : recordRisk lam 1 1 (actionTerm q (excess l) f .halt) (actionTerm q (excess l) f .throttle) =
      recordRisk lam (2 * (1 - q) * gap0 l) (2 * q * gap1 l) (f 0) (f 1) := by
    unfold recordRisk actionTerm
    rw [a, b, c, d]
    congr 2
    funext x
    congr 1 <;> ring
  rwa [e] at key

/-- The risk does not depend on the dominating measure or on the version of the densities. -/
theorem lawRisk_eq [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) {b0 b1 : ℝ} (hb0 : 0 ≤ b0)
    (hb1 : 0 ≤ b1) : lawRisk b0 b1 P = recordRisk lam b0 b1 (f 0) (f 1) := by
  let l : Fin 2 → Action → ℝ := ![fun a => if a = .halt then b0 else 0, fun a => if a = .halt then 0 else b1]
  have e0 : gap0 l = b0 := by simp [gap0, l]
  have e1 : gap1 l = b1 := by simp [gap1, l]
  have k1 := least_excess_prior h (1 / 2) (l := l) (by rw [e0]; exact hb0) (by rw [e1]; exact hb1)
  have k2 := least_excess_prior (hasDensities_sum P) (1 / 2) (l := l) (by rw [e0]; exact hb0) (by rw [e1]; exact hb1)
  have := k2.unique k1
  norm_num [e0, e1] at this
  exact this

/-- Least expected excess loss at prior `q`, for positive gaps. -/
theorem bestLoss_excess_prior (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    bestLoss q (excess l) P = lawRisk (2 * (1 - q) * gap0 l) (2 * q * gap1 l) P := by
  rw [lawRisk_eq (hasDensities_sum P) (mul_nonneg (by linarith [hq.2]) h0) (mul_nonneg (by linarith [hq.1]) h1)]
  exact (least_excess_prior (hasDensities_sum P) q h0 h1).csInf_eq

theorem bestLoss_excess_half (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    bestLoss (1 / 2) (excess l) P = lawRisk (gap0 l) (gap1 l) P := by
  rw [bestLoss_excess_prior P (by norm_num) h0 h1]
  norm_num

/-- **All optimal rules.** With positive gaps, a randomized rule attains the risk if and only if, almost everywhere for
the dominating measure, it halts where `b₀ f₀ < b₁ f₁` and throttles where `b₁ f₁ < b₀ f₀`. At ties it may do
anything. -/
theorem optimal_iff {lam : Measure Ω} {f0 f1 δ : Ω → ℝ} (b0 b1 : ℝ) (h0 : Integrable f0 lam) (h1 : Integrable f1 lam)
    (hδ : Measurable δ) (h01 : ∀ x, δ x ∈ Icc (0 : ℝ) 1) :
    ruleLoss lam b0 b1 f0 f1 δ = recordRisk lam b0 b1 f0 f1 ↔
      ∀ᵐ x ∂lam, (b0 * f0 x < b1 * f1 x → δ x = 1) ∧ (b1 * f1 x < b0 * f0 x → δ x = 0) := by
  have i1 := integrable_rule_terms b0 b1 h0 h1 hδ h01
  have i2 := integrable_min_terms b0 b1 h0 h1
  have nn : ∀ x, 0 ≤ b0 * f0 x * δ x + b1 * f1 x * (1 - δ x) - min (b0 * f0 x) (b1 * f1 x) := by
    intro x
    have e0 := mul_le_mul_of_nonneg_right (min_le_left (b0 * f0 x) (b1 * f1 x)) (h01 x).1
    have e1 := mul_le_mul_of_nonneg_right (min_le_right (b0 * f0 x) (b1 * f1 x)) (sub_nonneg.2 (h01 x).2)
    linarith
  have e : ruleLoss lam b0 b1 f0 f1 δ = recordRisk lam b0 b1 f0 f1 ↔
      ∫ x, (b0 * f0 x * δ x + b1 * f1 x * (1 - δ x) - min (b0 * f0 x) (b1 * f1 x)) ∂lam = 0 := by
    rw [integral_sub i1 i2]
    unfold ruleLoss recordRisk
    constructor <;> intro h <;> linarith
  rw [e, integral_eq_zero_iff_of_nonneg nn (i1.sub i2)]
  refine Filter.eventually_congr (ae_of_all _ fun x => ?_)
  simp only [Pi.zero_apply]
  rcases lt_trichotomy (b0 * f0 x) (b1 * f1 x) with h | h | h
  · rw [min_eq_left h.le]
    constructor
    · intro hx
      refine ⟨fun _ => ?_, fun h' => absurd h' h.not_gt⟩
      have : (b1 * f1 x - b0 * f0 x) * (1 - δ x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2 <;> linarith
    · intro hx
      rw [hx.1 h]; ring
  · rw [h, min_self]
    constructor
    · intro _
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · intro _; ring
  · rw [min_eq_right h.le]
    constructor
    · intro hx
      refine ⟨fun h' => absurd h' h.not_gt, fun _ => ?_⟩
      have : (b0 * f0 x - b1 * f1 x) * δ x = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2 <;> linarith
    · intro hx
      rw [hx.2 h]; ring

end Rules

/-! ## Part 2: main Proposition 7.6 (i), (ii), (iii) and (v) -/

section Records

variable {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {f : Fin 2 → Ω → ℝ} {P : Fin 2 → Measure Ω}

theorem excessLoss_half [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) (κ : Kernel Ω Action) [IsMarkovKernel κ] :
    expectedLoss (1 / 2) (excess l) P κ = ruleLoss lam (gap0 l) (gap1 l) (f 0) (f 1) (haltProb κ) := by
  obtain ⟨a, b, c, d⟩ := excess_values h0 h1
  rw [expectedLoss_eq_ruleLoss h]
  unfold ruleLoss actionTerm
  rw [a, b, c, d]
  congr 2
  funext x
  ring

/-- **Main Proposition 7.6 (i).** Let `b₀ = ℓ₀(halt) - ℓ₀(throttle) > 0` and `b₁ = ℓ₁(throttle) - ℓ₁(halt) > 0`, and
let a record have densities `f₀, f₁` relative to a measure `lam`. Then `R(E) = (1/2) ∫ min (b₀ f₀) (b₁ f₁) dlam` is
the least expected excess loss over the better action in each market, over all measurable randomized rules, at equal
priors. A rule attains it exactly when it halts where `b₀ f₀ < b₁ f₁` and throttles where `b₁ f₁ < b₀ f₀` (almost
everywhere), and the number does not depend on `lam`. -/
theorem main_7_6_i (l : Fin 2 → Action → ℝ) (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) (lam : Measure Ω)
    (f : Fin 2 → Ω → ℝ) (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) :
    IsLeast {L | ∃ κ : Kernel Ω Action, IsMarkovKernel κ ∧ L = expectedLoss (1 / 2) (excess l) P κ}
        (1 / 2 * ∫ x, min (gap0 l * f 0 x) (gap1 l * f 1 x) ∂lam) ∧
      (∀ κ : Kernel Ω Action, IsMarkovKernel κ →
        (expectedLoss (1 / 2) (excess l) P κ = 1 / 2 * ∫ x, min (gap0 l * f 0 x) (gap1 l * f 1 x) ∂lam ↔
          ∀ᵐ x ∂lam, (gap0 l * f 0 x < gap1 l * f 1 x → haltProb κ x = 1) ∧
            (gap1 l * f 1 x < gap0 l * f 0 x → haltProb κ x = 0))) ∧
      lawRisk (gap0 l) (gap1 l) P = 1 / 2 * ∫ x, min (gap0 l * f 0 x) (gap1 l * f 1 x) ∂lam := by
  refine ⟨?_, fun κ hκ => ?_, lawRisk_eq h hb0.le hb1.le⟩
  · have k := least_excess_prior h (1 / 2) hb0.le hb1.le
    norm_num at k
    exact k
  · rw [excessLoss_half h hb0.le hb1.le]
    exact optimal_iff _ _ (h.integrable 0) (h.integrable 1) (measurable_haltProb κ) (haltProb_mem κ)

/-! ### Coarser records -/

theorem prob_map {E : Type*} [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E}
    (hT : Measurable T) : IsProbabilityMeasure (μ.map T) :=
  (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance

/-- A rule that reads only `T x` is a rule on the full record. -/
theorem expectedLoss_map {E : Type*} [MeasurableSpace E] {T : Ω → E} (hT : Measurable T) (q : ℝ)
    (l : Fin 2 → Action → ℝ) (κ : Kernel E Action) [IsMarkovKernel κ] :
    expectedLoss q l (fun i => (P i).map T) κ = expectedLoss q l P (κ.comap T hT) := by
  have key : ∀ i, ∫ y, ∫ a, l i a ∂κ y ∂(P i).map T = ∫ x, ∫ a, l i a ∂κ (T x) ∂P i := by
    intro i
    refine integral_map hT.aemeasurable ?_
    simp_rw [integral_action κ (l i)]
    have := measurable_haltProb κ
    exact Measurable.aestronglyMeasurable (by fun_prop)
  unfold expectedLoss
  rw [key 0, key 1]
  rfl

/-- **Ignoring information is feasible.** A function of the record has least expected loss at least that of the
record. No assumption relates the discarded part to the retained one. -/
theorem bestLoss_map_ge {E : Type*} [MeasurableSpace E] {T : Ω → E} (hT : Measurable T) (q : ℝ)
    (l : Fin 2 → Action → ℝ) (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    bestLoss q l P ≤ bestLoss q l (fun i => (P i).map T) := by
  have : ∀ i, IsProbabilityMeasure ((P i).map T) := fun i => prob_map hT
  obtain ⟨κ, hκ, e⟩ := (bestLoss_mem (fun i => (P i).map T) q l).1
  rw [e, expectedLoss_map hT]
  exact bestLoss_le P q l _

/-- A loss table with the two given gaps. -/
def gapTable (b0 b1 : ℝ) : Fin 2 → Action → ℝ :=
  ![fun a => if a = .halt then b0 else 0, fun a => if a = .halt then 0 else b1]

theorem gap0_gapTable (b0 b1 : ℝ) : gap0 (gapTable b0 b1) = b0 := by simp [gap0, gapTable]

theorem gap1_gapTable (b0 b1 : ℝ) : gap1 (gapTable b0 b1) = b1 := by simp [gap1, gapTable]

/-- The risk as the least expected loss of the table `gapTable b0 b1`, whose lowest losses are zero. -/
theorem bestLoss_gapTable (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] {b0 b1 : ℝ} (h0 : 0 ≤ b0)
    (h1 : 0 ≤ b1) : bestLoss (1 / 2) (excess (gapTable b0 b1)) P = lawRisk b0 b1 P := by
  have h := bestLoss_excess_half P (l := gapTable b0 b1) (by rwa [gap0_gapTable]) (by rwa [gap1_gapTable])
  rwa [gap0_gapTable, gap1_gapTable] at h

/-- The risk of a function of the record is at least the risk of the record. -/
theorem lawRisk_map_ge {E : Type*} [MeasurableSpace E] {T : Ω → E} (hT : Measurable T) {b0 b1 : ℝ} (h0 : 0 ≤ b0)
    (h1 : 0 ≤ b1) (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    lawRisk b0 b1 P ≤ lawRisk b0 b1 (fun i => (P i).map T) := by
  have : ∀ i, IsProbabilityMeasure ((P i).map T) := fun i => prob_map hT
  rw [← bestLoss_gapTable P h0 h1, ← bestLoss_gapTable (fun i => (P i).map T) h0 h1]
  exact bestLoss_map_ge hT _ _ P

theorem lawRisk_nonneg {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (P : Fin 2 → Measure Ω) : 0 ≤ lawRisk b0 b1 P :=
  record_risk_nonneg h0 h1 (ae_of_all _ (rdens_nonneg _ _)) (ae_of_all _ (rdens_nonneg _ _))

theorem lawRisk_le_half_min (b0 b1 : ℝ) (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    lawRisk b0 b1 P ≤ min b0 b1 / 2 :=
  record_risk_le_half_min b0 b1 (integrable_rdens _ _) (integrable_rdens _ _)
    (integral_rdens_eq_one _ _ (absolutelyContinuous_add_left' _ _))
    (integral_rdens_eq_one _ _ (absolutelyContinuous_add_right' _ _))

/-- **Total variation floor.** `R(E) ≥ (1/2) min (b₀, b₁) (1 - TV)`, with `TV = sup_A |P₀(A) - P₁(A)|`, for which
`∫ min (f₀, f₁) = 1 - TV`. -/
theorem lawRisk_ge_tv {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (P : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] : 1 / 2 * min b0 b1 * (1 - tvDist (P 0) (P 1)) ≤ lawRisk b0 b1 P := by
  rw [← integral_min_rdens (P 0) (P 1) (P 0 + P 1) (absolutelyContinuous_add_left' _ _)
    (absolutelyContinuous_add_right' _ _)]
  unfold lawRisk recordRisk
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← integral_const_mul]
  refine integral_mono (((integrable_rdens _ _).inf (integrable_rdens _ _)).const_mul _)
    (integrable_min_terms b0 b1 (integrable_rdens _ _) (integrable_rdens _ _)) fun x => ?_
  have hm : 0 ≤ min b0 b1 := le_min h0 h1
  have n0 := rdens_nonneg (P 0) (P 0 + P 1) x
  have n1 := rdens_nonneg (P 1) (P 0 + P 1) x
  refine le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0)
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hm).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n1)

/-- **Normalization of total variation.** For densities relative to any dominating measure, `∫ min (f₀, f₁) = 1 - TV`
and `(1/2) ∫ |f₀ - f₁| = TV`, where `TV = sup_A |P₀(A) - P₁(A)|`. -/
theorem overlap_eq [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) :
    ∫ x, min (f 0 x) (f 1 x) ∂lam = 1 - tvDist (P 0) (P 1) ∧
      1 / 2 * ∫ x, |f 0 x - f 1 x| ∂lam = tvDist (P 0) (P 1) := by
  have e0 := lawRisk_eq h (zero_le_one' ℝ) (zero_le_one' ℝ)
  have e1 : lawRisk 1 1 P = 1 / 2 * (1 - tvDist (P 0) (P 1)) := by
    rw [← integral_min_rdens (P 0) (P 1) (P 0 + P 1) (absolutelyContinuous_add_left' _ _)
      (absolutelyContinuous_add_right' _ _)]
    simp [lawRisk, recordRisk]
  have e2 : ∫ x, min (f 0 x) (f 1 x) ∂lam = 1 - tvDist (P 0) (P 1) := by
    rw [e1] at e0
    simp only [recordRisk, one_mul] at e0
    linarith
  refine ⟨e2, ?_⟩
  have e3 : ∀ x, |f 0 x - f 1 x| = f 0 x + f 1 x - 2 * min (f 0 x) (f 1 x) := by
    intro x
    rcases le_total (f 0 x) (f 1 x) with hx | hx
    · rw [abs_of_nonpos (by linarith), min_eq_left hx]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hx]; ring
  have im : Integrable (fun x => min (f 0 x) (f 1 x)) lam := (h.integrable 0).inf (h.integrable 1)
  have ia : Integrable (fun x => f 0 x + f 1 x) lam := (h.integrable 0).add (h.integrable 1)
  simp_rw [e3]
  rw [integral_sub ia (im.const_mul 2), integral_add (h.integrable 0) (h.integrable 1), integral_const_mul, e2,
    h.integral_one 0, h.integral_one 1]
  ring

theorem bestLoss_half (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    bestLoss (1 / 2) l P = (lowestLoss l 0 + lowestLoss l 1) / 2 + lawRisk (gap0 l) (gap1 l) P := by
  rw [bestLoss_eq_excess, bestLoss_excess_half P h0 h1]
  ring

end Records

section Contracts

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- Laws of the price record `x` when `Q i` is the law of `(x, v)` in market `i`. -/
noncomputable def priceLaw (Q : Fin 2 → Measure (X × V)) (i : Fin 2) : Measure X := (Q i).map Prod.fst

/-- Laws of the verified report `v`. -/
noncomputable def reportLaw (Q : Fin 2 → Measure (X × V)) (i : Fin 2) : Measure V := (Q i).map Prod.snd

instance (Q : Fin 2 → Measure (X × V)) [∀ i, IsProbabilityMeasure (Q i)] (i : Fin 2) :
    IsProbabilityMeasure (priceLaw Q i) := prob_map measurable_fst

instance (Q : Fin 2 → Measure (X × V)) [∀ i, IsProbabilityMeasure (Q i)] (i : Fin 2) :
    IsProbabilityMeasure (reportLaw Q i) := prob_map measurable_snd

/-- **Main Proposition 7.6 (ii): the price record is kept.** `Q i` is an arbitrary joint law of the price record and
the report in market `i`; nothing is assumed about their dependence. In order: the reduction in least expected loss is
`R(E_P) - R(E_P, E_V)`; the chain of inequalities; buying at the fee `ψ` lowers expected loss exactly when `ψ` is
below the value, and leaves it unchanged exactly when `ψ` equals the value; `R(E_V)` is an upper bound on the joint
risk; the sufficient condition with any upper bound `Rbar`; a fee of at least `min (b₀, b₁) / 2` never lowers expected
loss. -/
theorem main_7_6_ii (l : Fin 2 → Action → ℝ) (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) (Q : Fin 2 → Measure (X × V))
    [∀ i, IsProbabilityMeasure (Q i)] :
    let R0 := lawRisk (gap0 l) (gap1 l) (priceLaw Q)
    let R1 := lawRisk (gap0 l) (gap1 l) Q
    let b := min (gap0 l) (gap1 l)
    bestLoss (1 / 2) l (priceLaw Q) - bestLoss (1 / 2) l Q = R0 - R1 ∧
    (0 ≤ R0 - R1 ∧ R0 - R1 ≤ R0 ∧ R0 ≤ 1 / 2 * b) ∧
    (∀ ψ : ℝ, bestLoss (1 / 2) l Q + ψ < bestLoss (1 / 2) l (priceLaw Q) ↔ ψ < R0 - R1) ∧
    (∀ ψ : ℝ, bestLoss (1 / 2) l Q + ψ = bestLoss (1 / 2) l (priceLaw Q) ↔ ψ = R0 - R1) ∧
    R1 ≤ lawRisk (gap0 l) (gap1 l) (reportLaw Q) ∧
    (∀ ψ Rbar : ℝ, R1 ≤ Rbar → ψ + Rbar < 1 / 2 * b * (1 - tvDist (priceLaw Q 0) (priceLaw Q 1)) →
      bestLoss (1 / 2) l Q + ψ < bestLoss (1 / 2) l (priceLaw Q)) ∧
    (∀ ψ : ℝ, 1 / 2 * b ≤ ψ → ¬ bestLoss (1 / 2) l Q + ψ < bestLoss (1 / 2) l (priceLaw Q)) := by
  intro R0 R1 b
  have e0 : bestLoss (1 / 2) l (priceLaw Q) = (lowestLoss l 0 + lowestLoss l 1) / 2 + R0 :=
    bestLoss_half _ hb0.le hb1.le
  have e1 : bestLoss (1 / 2) l Q = (lowestLoss l 0 + lowestLoss l 1) / 2 + R1 := bestLoss_half _ hb0.le hb1.le
  have h1 : R1 ≤ R0 := lawRisk_map_ge measurable_fst hb0.le hb1.le Q
  have h2 : R1 ≤ lawRisk (gap0 l) (gap1 l) (reportLaw Q) := lawRisk_map_ge measurable_snd hb0.le hb1.le Q
  have h3 : 0 ≤ R1 := lawRisk_nonneg hb0.le hb1.le Q
  have h4 : R0 ≤ b / 2 := lawRisk_le_half_min _ _ _
  have h5 : 1 / 2 * b * (1 - tvDist (priceLaw Q 0) (priceLaw Q 1)) ≤ R0 := lawRisk_ge_tv hb0.le hb1.le _
  rw [e0, e1]
  refine ⟨by ring, ⟨by linarith, by linarith, by linarith⟩, fun ψ => ?_, fun ψ => ?_, h2, fun ψ Rbar hR hψ => ?_,
    fun ψ hψ => ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · linarith
  · rw [not_lt]
    linarith

/-- If the report replaces the prices, least expected loss changes by `R(E_P) - R(E_V)`, so the exchange lowers expected
loss exactly when the fee is below that number. -/
theorem replacement_change (l : Fin 2 → Action → ℝ) (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) (Q : Fin 2 → Measure (X × V))
    [∀ i, IsProbabilityMeasure (Q i)] :
    bestLoss (1 / 2) l (priceLaw Q) - bestLoss (1 / 2) l (reportLaw Q) =
        lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) ∧
      ∀ ψ : ℝ, bestLoss (1 / 2) l (reportLaw Q) + ψ < bestLoss (1 / 2) l (priceLaw Q) ↔
        ψ < lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) := by
  rw [bestLoss_half (priceLaw Q) hb0.le hb1.le, bestLoss_half (reportLaw Q) hb0.le hb1.le]
  refine ⟨by ring, fun ψ => ?_⟩
  constructor <;> intro h <;> linarith

end Contracts

/-! ### Extreme records -/

section Extremes

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A record with the same law in both markets has risk `min (b₀, b₁) / 2`. -/
theorem lawRisk_same {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (P : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (h : P 0 = P 1) : lawRisk b0 b1 P = min b0 b1 / 2 := by
  refine le_antisymm (lawRisk_le_half_min b0 b1 P) ?_
  have := lawRisk_ge_tv h0 h1 P
  rw [h, tvDist_self] at this
  linarith

/-- A record that shows the market, through an event of probability zero in market 0 and one in market 1, has risk
zero. -/
theorem lawRisk_revealing {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (P : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] {A : Set Ω} (hA : MeasurableSet A) (e0 : P 0 A = 0) (e1 : P 1 A = 1) :
    lawRisk b0 b1 P = 0 := by
  refine le_antisymm ?_ (lawRisk_nonneg h0 h1 P)
  have hδ : Measurable (A.indicator (1 : Ω → ℝ)) := measurable_one.indicator hA
  have h01 : ∀ x, A.indicator (1 : Ω → ℝ) x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨indicator_nonneg (fun _ _ => zero_le_one) x, indicator_le_self' (fun _ _ => zero_le_one) x⟩
  have := isMarkov_ruleOf hδ h01
  have k := bestLoss_le P (1 / 2) (excess (gapTable b0 b1)) (ruleOf _ hδ)
  rw [bestLoss_gapTable P h0 h1] at k
  refine k.trans (le_of_eq ?_)
  obtain ⟨a, b, c, d⟩ := excess_values (l := gapTable b0 b1) (by rwa [gap0_gapTable]) (by rwa [gap1_gapTable])
  have i1 : ∫ x, A.indicator (1 : Ω → ℝ) x ∂P 0 = 0 := by
    rw [integral_indicator_one hA, Measure.real, e0, ENNReal.toReal_zero]
  have i2 : ∫ x, (1 - A.indicator (1 : Ω → ℝ) x) ∂P 1 = 0 := by
    rw [integral_sub (integrable_const _) ((integrable_const 1).indicator hA), integral_indicator_one hA]
    simp [Measure.real, e1]
  unfold expectedLoss
  simp_rw [integral_action, haltProb_ruleOf hδ h01, a, b, c, d, zero_mul, zero_add, add_zero, integral_const_mul,
    i1, i2]
  ring

/-- A report that is a function of the prices adds nothing. -/
theorem duplicate_report {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1)
    (P : Fin 2 → Measure X) [∀ i, IsProbabilityMeasure (P i)] {T : X → V} (hT : Measurable T) :
    lawRisk b0 b1 (fun i => (P i).map fun x => (x, T x)) = lawRisk b0 b1 P := by
  have hm : Measurable fun x => (x, T x) := measurable_id.prodMk hT
  have : ∀ i, IsProbabilityMeasure ((P i).map fun x => (x, T x)) :=
    fun i => prob_map hm
  refine le_antisymm ?_ (lawRisk_map_ge hm h0 h1 P)
  have k := lawRisk_map_ge (T := Prod.fst) measurable_fst h0 h1 fun i => (P i).map fun x => (x, T x)
  have e : (fun i => ((P i).map fun x => (x, T x)).map Prod.fst) = P := by
    funext i
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  rwa [e] at k

/-- **The exchange in (iii) can lose.** For every pair of positive gaps there are records for which giving up the prices
raises the least expected loss, by the largest possible amount `min (b₀, b₁) / 2`. -/
theorem replacement_can_lose (l : Fin 2 → Action → ℝ) (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) :
    ∃ Q : Fin 2 → Measure (Fin 2 × Unit), (∀ i, IsProbabilityMeasure (Q i)) ∧
      lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) =
        -(min (gap0 l) (gap1 l) / 2) ∧
      lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) < 0 := by
  have hQ : ∀ i : Fin 2, IsProbabilityMeasure (Measure.dirac ((i, ()) : Fin 2 × Unit)) := fun i => inferInstance
  refine ⟨fun i => Measure.dirac (i, ()), hQ, ?_⟩
  have e0 : lawRisk (gap0 l) (gap1 l) (priceLaw fun i : Fin 2 => Measure.dirac ((i, ()) : Fin 2 × Unit)) = 0 := by
    refine lawRisk_revealing hb0.le hb1.le _ (A := {1}) (MeasurableSet.singleton _) ?_ ?_
    · rw [priceLaw, Measure.map_dirac' measurable_fst]; simp
    · rw [priceLaw, Measure.map_dirac' measurable_fst]; simp
  have e1 : lawRisk (gap0 l) (gap1 l) (reportLaw fun i : Fin 2 => Measure.dirac ((i, ()) : Fin 2 × Unit)) =
      min (gap0 l) (gap1 l) / 2 := by
    refine lawRisk_same hb0.le hb1.le _ ?_
    rw [reportLaw, reportLaw, Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  have hm : 0 < min (gap0 l) (gap1 l) := lt_min hb0 hb1
  rw [e0, e1]
  constructor <;> linarith

/-- **Main Proposition 7.6 (iii): the price record is given up.** If the report replaces the prices, least expected loss
changes by `R(E_P) - R(E_V)`, and the exchange lowers expected loss exactly when the fee is below that number. The
number can be negative: for the given losses there are joint laws of prices and report at which it equals
`-min (b₀, b₁) / 2`. -/
theorem main_7_6_iii {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (l : Fin 2 → Action → ℝ)
    (hb0 : 0 < gap0 l) (hb1 : 0 < gap1 l) :
    (∀ Q : Fin 2 → Measure (X × V), (∀ i, IsProbabilityMeasure (Q i)) →
      bestLoss (1 / 2) l (priceLaw Q) - bestLoss (1 / 2) l (reportLaw Q) =
          lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) ∧
        ∀ ψ : ℝ, bestLoss (1 / 2) l (reportLaw Q) + ψ < bestLoss (1 / 2) l (priceLaw Q) ↔
          ψ < lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q)) ∧
    ∃ Q : Fin 2 → Measure (Fin 2 × Unit), (∀ i, IsProbabilityMeasure (Q i)) ∧
      lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) =
        -(min (gap0 l) (gap1 l) / 2) ∧
      lawRisk (gap0 l) (gap1 l) (priceLaw Q) - lawRisk (gap0 l) (gap1 l) (reportLaw Q) < 0 :=
  ⟨fun Q _ => replacement_change l hb0 hb1 Q, replacement_can_lose l hb0 hb1⟩

end Extremes

/-! ### One action at least as good in both markets -/

section Common

variable {Ω : Type*} [MeasurableSpace Ω]

theorem excess_nonneg (l : Fin 2 → Action → ℝ) (i : Fin 2) (a : Action) : 0 ≤ excess l i a := by
  unfold excess lowestLoss
  cases a
  · exact sub_nonneg.2 (min_le_left _ _)
  · exact sub_nonneg.2 (min_le_right _ _)

theorem expectedLoss_excess_nonneg {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (l : Fin 2 → Action → ℝ) (P : Fin 2 → Measure Ω)
    (κ : Kernel Ω Action) : 0 ≤ expectedLoss q (excess l) P κ :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hq.2) (integral_nonneg fun _ => integral_nonneg fun _ => excess_nonneg l _ _))
    (mul_nonneg hq.1 (integral_nonneg fun _ => integral_nonneg fun _ => excess_nonneg l _ _))

/-- If the action `a` is at least as good in both markets, the constant rule has no excess loss and every record has
least expected excess loss zero, at every prior. -/
theorem bestLoss_common {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {l : Fin 2 → Action → ℝ} {a : Action}
    (ha : ∀ i a', l i a ≤ l i a') (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    expectedLoss q (excess l) P (Kernel.const Ω (Measure.dirac a)) = 0 ∧ bestLoss q (excess l) P = 0 := by
  have e : ∀ i, excess l i a = 0 := by
    intro i
    refine le_antisymm (sub_nonpos.2 (le_min (ha i _) (ha i _))) (excess_nonneg l i a)
  have k : expectedLoss q (excess l) P (Kernel.const Ω (Measure.dirac a)) = 0 := by
    unfold expectedLoss
    simp [e]
  refine ⟨k, le_antisymm ?_ ?_⟩
  · rw [← k]
    exact bestLoss_le P q _ _
  · obtain ⟨κ, _, h⟩ := (bestLoss_mem P q (excess l)).1
    rw [h]
    exact expectedLoss_excess_nonneg hq l P κ

/-- **Main Proposition 7.6 (v): no value.** If exactly one of `b₀ > 0` and `b₁ > 0` fails, one action is at least as
good in both markets. The constant rule that takes it has no excess loss, so every record leaves the least expected
loss where it is without a record (the smaller of the two average losses), and adding a report to any price record
changes nothing. The formula of (i) is not used. -/
theorem main_7_6_v {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (l : Fin 2 → Action → ℝ)
    (h : Xor (0 < gap0 l) (0 < gap1 l)) :
    (∃ a, ∀ i a', l i a ≤ l i a') ∧
    (∀ (P : Fin 2 → Measure Ω), (∀ i, IsProbabilityMeasure (P i)) →
      bestLoss (1 / 2) (excess l) P = 0 ∧
      bestLoss (1 / 2) l P = min ((l 0 .throttle + l 1 .throttle) / 2) ((l 0 .halt + l 1 .halt) / 2)) ∧
    (∀ (Q : Fin 2 → Measure (X × V)), (∀ i, IsProbabilityMeasure (Q i)) →
      bestLoss (1 / 2) l (priceLaw Q) - bestLoss (1 / 2) l Q = 0) := by
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hd : ∃ a, ∀ i a', l i a ≤ l i a' := by
    unfold gap0 gap1 at h
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine ⟨.throttle, fun i a' => ?_⟩
      fin_cases i <;> cases a' <;> simp <;> linarith
    · refine ⟨.halt, fun i a' => ?_⟩
      fin_cases i <;> cases a' <;> simp <;> linarith
  obtain ⟨a, ha⟩ := hd
  refine ⟨⟨a, ha⟩, fun P hP => ⟨(bestLoss_common hq ha P).2, ?_⟩, fun Q hQ => ?_⟩
  · rw [bestLoss_eq_excess, (bestLoss_common hq ha P).2]
    have h0 := ha 0
    have h1 := ha 1
    unfold lowestLoss
    cases a
    · rw [min_eq_left (h0 .halt), min_eq_left (h1 .halt), min_eq_left (by linarith [h0 .halt, h1 .halt])]
      ring
    · rw [min_eq_right (h0 .throttle), min_eq_right (h1 .throttle),
        min_eq_right (by linarith [h0 .throttle, h1 .throttle])]
      ring
  · rw [bestLoss_eq_excess, bestLoss_eq_excess Q, (bestLoss_common hq ha (priceLaw Q)).2, (bestLoss_common hq ha Q).2]
    ring

/-- **Reverse orientation.** If the halt is at least as good in market 0 and the throttle in market 1, the least
expected excess loss is the risk with the two gaps of opposite sign. -/
theorem bestLoss_reversed (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] {l : Fin 2 → Action → ℝ}
    (h0 : gap0 l ≤ 0) (h1 : gap1 l ≤ 0) :
    bestLoss (1 / 2) (excess l) P = lawRisk (-gap0 l) (-gap1 l) P := by
  have e : excess l 0 .halt = 0 ∧ excess l 0 .throttle = -gap0 l ∧ excess l 1 .halt = -gap1 l ∧
      excess l 1 .throttle = 0 := by
    unfold gap0 at h0
    unfold gap1 at h1
    unfold excess lowestLoss gap0 gap1
    rw [min_eq_right (by linarith : l 0 .halt ≤ l 0 .throttle), min_eq_left (by linarith : l 1 .throttle ≤ l 1 .halt)]
    simp
  obtain ⟨a, b, c, d⟩ := e
  unfold bestLoss
  rw [(least_expectedLoss (hasDensities_sum P) (1 / 2) (excess l)).csInf_eq]
  unfold lawRisk recordRisk actionTerm
  rw [a, b, c, d]
  congr 2
  funext x
  rw [min_comm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> ring

end Common

/-! ## Part 3: Technical Appendix, Corollary T1.2 -/

section DecisionLoss

/-- Losses in the hard pair, read from the budgets that the two actions leave: `b` if the budget stays above the ceiling
`sbar`, and `c` for a uniform cut in an economy where the halt of the largest class would have met the ceiling. -/
noncomputable def targetLoss (b c sbar : ℝ) (budget : Fin 2 → Action → ℝ) (i : Fin 2) (a : Action) : ℝ :=
  open Classical in
  (if sbar < budget i a then b else 0) + (if a = .throttle ∧ budget i .halt ≤ sbar then c else 0)

/-- In economy 0 the halt breaches and the cut complies; in economy 1 both comply. The loss table is then
`(0, b)` and `(c, 0)` for (cut, halt). -/
theorem targetLoss_values {b c sbar : ℝ} {budget : Fin 2 → Action → ℝ} (h0 : sbar < budget 0 .halt)
    (u0 : budget 0 .throttle ≤ sbar) (h1 : budget 1 .halt ≤ sbar) (u1 : budget 1 .throttle ≤ sbar) :
    targetLoss b c sbar budget 0 .throttle = 0 ∧ targetLoss b c sbar budget 0 .halt = b ∧
      targetLoss b c sbar budget 1 .throttle = c ∧ targetLoss b c sbar budget 1 .halt = 0 := by
  simp [targetLoss, h0, u0.not_gt, h1.not_gt, u1.not_gt, h1]

/-- The average loss of a rule in the hard pair is `(b P₀(halt) + c P₁(no halt)) / 2`. -/
theorem expectedLoss_target {Ω : Type*} [MeasurableSpace Ω] {b c sbar : ℝ} {budget : Fin 2 → Action → ℝ}
    (h0 : sbar < budget 0 .halt) (u0 : budget 0 .throttle ≤ sbar) (h1 : budget 1 .halt ≤ sbar)
    (u1 : budget 1 .throttle ≤ sbar) (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (κ : Kernel Ω Action)
    [IsMarkovKernel κ] :
    expectedLoss (1 / 2) (targetLoss b c sbar budget) P κ = decisionLoss b c (P 0) (P 1) (haltProb κ) := by
  obtain ⟨e1, e2, e3, e4⟩ := targetLoss_values (b := b) (c := c) h0 u0 h1 u1
  have hi := integrable_of_unit_interval (P 1) (haltProb κ) (measurable_haltProb κ) (fun x => (haltProb_mem κ x).1)
    fun x => (haltProb_mem κ x).2
  unfold expectedLoss decisionLoss
  simp_rw [integral_action, e1, e2, e3, e4, zero_mul, zero_add, add_zero, integral_const_mul]
  rw [integral_sub (integrable_const _) hi]
  simp
  ring

/-- The likelihood-ratio rule on a Gaussian record, as a rule: halt exactly when `dP₁/dP₀ > 1`. -/
noncomputable def lrKernel (n : ℕ) (m0 m1 : Fin n → ℝ) (v : NNReal) : Kernel (CurrentMM.ObservationRecord n) Action :=
  ruleOf (lrRule n m0 m1 v) (measurable_one.indicator (measurableSet_lrHalt n m0 m1 v))

theorem lrRule_mem (n : ℕ) (m0 m1 : Fin n → ℝ) (v : NNReal) (x : CurrentMM.ObservationRecord n) :
    lrRule n m0 m1 v x ∈ Icc (0 : ℝ) 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) x, indicator_le_self' (fun _ _ => zero_le_one) x⟩

instance (n : ℕ) (m0 m1 : Fin n → ℝ) (v : NNReal) : IsMarkovKernel (lrKernel n m0 m1 v) :=
  isMarkov_ruleOf _ (lrRule_mem n m0 m1 v)

/-- With no measurement the likelihood-ratio rule always applies the cut and loses `c / 2`. -/
theorem lr_loss_empty (b c : ℝ) (v : NNReal) : ∀ (n : ℕ), n = 0 → ∀ (m0 m1 : Fin n → ℝ),
    decisionLoss b c (CurrentMM.gaussianRecordLaw n m0 v) (CurrentMM.gaussianRecordLaw n m1 v) (lrRule n m0 m1 v) =
      c / 2 := by
  rintro _ rfl m0 m1
  have e : lrRule 0 m0 m1 v = fun _ => (0 : ℝ) := by
    funext x
    have : x ∉ {x : CurrentMM.ObservationRecord 0 | 1 < CurrentMM.recordLR 0 m0 m1 v x} := by
      simp [CurrentMM.recordLR]
    exact indicator_of_notMem this _
  rw [e]
  simp [decisionLoss]

/-- **Technical Appendix, Corollary T1.2.** `budget i a` is the budget left in economy `i` by the halt of the largest
class or by the uniform cut; in economy 0 the halt breaches `sbar` and the cut meets it, in economy 1 both meet it.
The loss is `b` for a breach and `c` for a uniform cut where the halt would have sufficed (`targetLoss`), priors are
equal, and rules are measurable and may randomize. (1) The two-point bound and its divergence form, for all
observation laws. (2) The record length, under the premise of the corollary that the two laws of the price record
satisfy `KL ≤ C T Δη^(4K-2)`. (3) The loss of the likelihood-ratio rule from `N` independent Gaussian measurements
with covariance `τ² I` and means `μ0 ≠ μ1`. -/
theorem appendix_T1_2 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {sbar : ℝ} {budget : Fin 2 → Action → ℝ}
    (h0 : sbar < budget 0 .halt) (u0 : budget 0 .throttle ≤ sbar) (h1 : budget 1 .halt ≤ sbar)
    (u1 : budget 1 .throttle ≤ sbar) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
        (κ : Kernel Ω Action) [IsMarkovKernel κ],
      min b c / 2 * (1 - tvDist (P 0) (P 1)) ≤ expectedLoss (1 / 2) (targetLoss b c sbar budget) P κ ∧
      min b c / 2 * pinskerOverlap (InformationTheory.klDiv (P 0) (P 1)) ≤
        min b c / 2 * (1 - tvDist (P 0) (P 1))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
        (κ : Kernel Ω Action) [IsMarkovKernel κ] (C T Δη ε : ℝ) (K : ℕ), 0 < C → 0 < Δη → ε < 1 / 2 →
      InformationTheory.klDiv (P 0) (P 1) ≤ ENNReal.ofReal (C * T * Δη ^ (4 * K - 2)) →
      expectedLoss (1 / 2) (targetLoss b c sbar budget) P κ ≤ ε * min b c →
      2 * (1 - 2 * ε) ^ 2 / (C * Δη ^ (4 * K - 2)) ≤ T) ∧
    (∀ (N m : ℕ) (μ0 μ1 : EuclideanSpace ℝ (Fin m)) (τ : ℝ), μ0 ≠ μ1 → 0 < τ →
      expectedLoss (1 / 2) (targetLoss b c sbar budget)
          ![CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ0 t) (Real.toNNReal (τ ^ 2)),
            CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ1 t) (Real.toNNReal (τ ^ 2))]
          (lrKernel (N * m) (tagMean N m fun t => μ0 t) (tagMean N m fun t => μ1 t) (Real.toNNReal (τ ^ 2))) ≤
        1 / 2 * max b c * Real.exp (-((N : ℝ) * ‖μ1 - μ0‖ ^ 2 / (8 * τ ^ 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ κ _
    rw [expectedLoss_target h0 u0 h1 u1]
    exact decision_loss_chain b c hb hc (P 0) (P 1) (haltProb κ) (measurable_haltProb κ)
      (fun x => (haltProb_mem κ x).1) fun x => (haltProb_mem κ x).2
  · intro Ω _ P _ κ _ C T Δη ε K hC hΔ hε hkl hR
    rw [expectedLoss_target h0 u0 h1 u1] at hR
    exact decision_record_length_kl b c ε C T Δη K hb hc hε (mul_pos hC (pow_pos hΔ _)) (P 0) (P 1) hkl
      (haltProb κ) (measurable_haltProb κ) (fun x => (haltProb_mem κ x).1) (fun x => (haltProb_mem κ x).2) hR
  · intro N m μ0 μ1 τ hμ hτ
    have hτ2 : 0 < τ ^ 2 := by positivity
    have hv : Real.toNNReal (τ ^ 2) ≠ 0 := (Real.toNNReal_pos.2 hτ2).ne'
    set v := Real.toNNReal (τ ^ 2) with hvdef
    have hcoe : (v : ℝ) = τ ^ 2 := Real.coe_toNNReal _ hτ2.le
    set P : Fin 2 → Measure (CurrentMM.ObservationRecord (N * m)) :=
      ![CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ0 t) v,
        CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ1 t) v] with hP
    have : ∀ i, IsProbabilityMeasure (P i) := by
      intro i
      fin_cases i
      · exact inferInstanceAs (IsProbabilityMeasure (CurrentMM.gaussianRecordLaw (N * m) _ v))
      · exact inferInstanceAs (IsProbabilityMeasure (CurrentMM.gaussianRecordLaw (N * m) _ v))
    rw [expectedLoss_target h0 u0 h1 u1]
    have e : haltProb (lrKernel (N * m) (tagMean N m fun t => μ0 t) (tagMean N m fun t => μ1 t) v) =
        lrRule (N * m) (tagMean N m fun t => μ0 t) (tagMean N m fun t => μ1 t) v :=
      funext fun x => haltProb_ruleOf _ (lrRule_mem _ _ _ _) x
    rw [e]
    show decisionLoss b c (CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ0 t) v)
      (CurrentMM.gaussianRecordLaw (N * m) (tagMean N m fun t => μ1 t) v) _ ≤ _
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [lr_loss_empty b c v (0 * m) (Nat.zero_mul m)]
      simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
      linarith [le_max_right b c]
    · have k := decision_tag_loss_lr_norm b c hb N m hN μ0 μ1 hμ v hv
      refine k.trans (le_of_eq ?_)
      rw [hcoe]
      ring_nf

end DecisionLoss

end Paper1Revision87
