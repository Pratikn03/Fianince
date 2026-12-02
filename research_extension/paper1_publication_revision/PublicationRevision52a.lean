import CurrentProofs.Paper1Pinsker
import CurrentProofs.GaussianRecords
import Mathlib.Probability.Moments.Basic

/-!
# Paper 1, revision 52a: total variation, Pinsker's inequality, Gaussian tails, Gaussian linear statistics

The claims register of Paper 1 lists standard probability inputs that earlier Lean statements took as hypotheses
(`Paper1Revision8.interv_tv`, `decision_loss_tv`, `decision_loss_kl`, `decision_tag_loss`;
`Paper1Revision19.voi_le_tv_mul_gain` for finite records; `Paper1Revision8.sep_ratio`). This file proves them.

* `tvDist P Q = sup_A |P(A) - Q(A)|` over measurable `A` (real valued); `tvDist_nonneg`, `tvDist_le_one`,
  `tvDist_comm`, `abs_sub_le_tvDist`.
* `abs_integral_sub_le_tvDist`: `|∫ φ dP - ∫ φ dQ| ≤ TV(P, Q)` for every measurable `φ : α → [0, 1]`
  (randomized tests and rules).
* Scheffé: with any finite `μ` dominating `P` and `Q` and real densities `p, q`, `TV = P(p > q) - Q(p > q)`
  (`tvDist_eq_upSet`) and `∫ min(p, q) dμ = 1 - TV` (`integral_min_rdens`).
* Pinsker: `2 TV² ≤ KL(P ‖ Q)` in `[0, ∞]` (`pinsker_tvDist`, also when `KL = ∞`), hence
  `TV ≤ √(κ/2)` whenever `KL ≤ κ` (`tvDist_le_sqrt_of_klDiv_le`) and `TV ≤ √(KL/2)` when `KL < ∞`
  (`tvDist_le_sqrt_klDiv`). The event form is `CurrentMM.p1_set_pinsker`.
* Gaussian tails: `P(Z ≥ t) ≤ exp(-t²/2)` for `Z ~ N(0, 1)`, `t ≥ 0`, by Chernoff with the Gaussian moment
  generating function (`gaussian_tail_chernoff`), and the sharper `P(Z ≥ t) ≤ exp(-t²/2)/2`
  (`gaussian_tail_sharp`; general mean and variance: `gaussian_upper_tail`, `gaussian_lower_tail`,
  `gaussian_two_sided_tail`).
* Linear statistics of the Gaussian observation record `gaussianRecordLaw` (independent coordinates `N(mᵢ, v)`):
  `∑ aᵢ xᵢ ~ N(∑ aᵢ mᵢ, v ∑ aᵢ²)` (`map_recordLinear`) and its tails.

Everything is proved; no statement takes a probabilistic input as a hypothesis.
-/

namespace Paper1Revision52

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### Total variation distance -/

section TV

variable {α : Type*} [MeasurableSpace α]

/-- **Total variation distance** `TV(P, Q) = sup_A |P(A) - Q(A)|` over measurable sets `A` (real valued). -/
noncomputable def tvDist (P Q : Measure α) : ℝ :=
  ⨆ A : {A : Set α // MeasurableSet A}, |P.real A - Q.real A|

theorem abs_measureReal_sub_le_one (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set α) : |P.real A - Q.real A| ≤ 1 := by
  have h1 : P.real A ≤ 1 := measureReal_le_one
  have h2 : Q.real A ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real A := measureReal_nonneg
  have h4 : 0 ≤ Q.real A := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

theorem tvDist_bddAbove (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun A : {A : Set α // MeasurableSet A} => |P.real A - Q.real A|) :=
  ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_measureReal_sub_le_one P Q A⟩

theorem abs_sub_le_tvDist (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set α} (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvDist P Q :=
  le_ciSup (tvDist_bddAbove P Q) (⟨A, hA⟩ : {A : Set α // MeasurableSet A})

theorem tvDist_nonneg (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ tvDist P Q :=
  (abs_nonneg _).trans (abs_sub_le_tvDist P Q MeasurableSet.empty)

theorem tvDist_le_of_forall (P Q : Measure α) {δ : ℝ}
    (h : ∀ A, MeasurableSet A → |P.real A - Q.real A| ≤ δ) : tvDist P Q ≤ δ := by
  have : Nonempty {A : Set α // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun A => h A.1 A.2

theorem tvDist_le_one (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 1 :=
  tvDist_le_of_forall P Q fun A _ => abs_measureReal_sub_le_one P Q A

theorem tvDist_comm (P Q : Measure α) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  funext A
  exact abs_sub_comm _ _

theorem tvDist_self (P : Measure α) : tvDist P P = 0 := by
  unfold tvDist
  simp

end TV

/-! ### Densities with respect to a dominating measure (Scheffé) -/

section Scheffe

variable {α : Type*} [MeasurableSpace α]

/-- Real-valued density `dP/dμ`. -/
noncomputable def rdens (P μ : Measure α) (x : α) : ℝ := (P.rnDeriv μ x).toReal

theorem measurable_rdens (P μ : Measure α) : Measurable (rdens P μ) :=
  (Measure.measurable_rnDeriv P μ).ennreal_toReal

theorem rdens_nonneg (P μ : Measure α) (x : α) : 0 ≤ rdens P μ x := ENNReal.toReal_nonneg

theorem integrable_rdens (P μ : Measure α) [IsFiniteMeasure P] : Integrable (rdens P μ) μ :=
  Measure.integrable_toReal_rnDeriv

/-- The Scheffé set `{dQ/dμ < dP/dμ}`. -/
def upSet (P Q μ : Measure α) : Set α := {x | rdens Q μ x < rdens P μ x}

theorem measurableSet_upSet (P Q μ : Measure α) : MeasurableSet (upSet P Q μ) :=
  measurableSet_lt (measurable_rdens Q μ) (measurable_rdens P μ)

theorem integrable_of_unit_interval (P : Measure α) [IsFiniteMeasure P] (φ : α → ℝ) (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) : Integrable φ P :=
  (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

/-- **Key inequality.** For every measurable `φ` with values in `[0, 1]`,
`∫ φ dP - ∫ φ dQ ≤ P(A) - Q(A)` with `A = {dQ/dμ < dP/dμ}`. -/
theorem integral_sub_le_upSet (P Q μ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) (φ : α → ℝ) (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    ∫ x, φ x ∂P - ∫ x, φ x ∂Q ≤ P.real (upSet P Q μ) - Q.real (upSet P Q μ) := by
  have hA := measurableSet_upSet P Q μ
  have hφP := integrable_of_unit_interval P φ hφ h0 h1
  have hφQ := integrable_of_unit_interval Q φ hφ h0 h1
  have e1 : ∫ x, φ x ∂P = ∫ x, rdens P μ x * φ x ∂μ := (integral_toReal_rnDeriv_mul hP).symm
  have e2 : ∫ x, φ x ∂Q = ∫ x, rdens Q μ x * φ x ∂μ := (integral_toReal_rnDeriv_mul hQ).symm
  have e3 : P.real (upSet P Q μ) = ∫ x in upSet P Q μ, rdens P μ x ∂μ :=
    (Measure.setIntegral_toReal_rnDeriv hP _).symm
  have e4 : Q.real (upSet P Q μ) = ∫ x in upSet P Q μ, rdens Q μ x ∂μ :=
    (Measure.setIntegral_toReal_rnDeriv hQ _).symm
  have hpφ : Integrable (fun x => rdens P μ x * φ x) μ := (integrable_toReal_rnDeriv_mul_iff hP).mpr hφP
  have hqφ : Integrable (fun x => rdens Q μ x * φ x) μ := (integrable_toReal_rnDeriv_mul_iff hQ).mpr hφQ
  have hp := integrable_rdens P μ
  have hq := integrable_rdens Q μ
  rw [e1, e2, e3, e4, ← integral_sub hpφ hqφ, ← integral_sub hp.integrableOn hq.integrableOn,
    ← integral_indicator hA]
  refine integral_mono (hpφ.sub hqφ) ((hp.sub hq).indicator hA) fun x => ?_
  by_cases hx : x ∈ upSet P Q μ
  · rw [indicator_of_mem hx]
    have hlt : rdens Q μ x < rdens P μ x := hx
    have := h1 x
    show rdens P μ x * φ x - rdens Q μ x * φ x ≤ rdens P μ x - rdens Q μ x
    nlinarith
  · rw [indicator_of_notMem hx]
    have hle : rdens P μ x ≤ rdens Q μ x := not_lt.mp hx
    have := h0 x
    show rdens P μ x * φ x - rdens Q μ x * φ x ≤ 0
    nlinarith

/-- **Scheffé's identity.** `TV(P, Q) = P(A) - Q(A)` for `A = {dQ/dμ < dP/dμ}` and any finite `μ` dominating both. -/
theorem tvDist_eq_upSet (P Q μ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    tvDist P Q = P.real (upSet P Q μ) - Q.real (upSet P Q μ) := by
  apply le_antisymm
  · refine tvDist_le_of_forall P Q fun B hB => ?_
    have key : ∀ C : Set α, MeasurableSet C →
        P.real C - Q.real C ≤ P.real (upSet P Q μ) - Q.real (upSet P Q μ) := by
      intro C hC
      have h := integral_sub_le_upSet P Q μ hP hQ (C.indicator (1 : α → ℝ))
        (measurable_const.indicator hC)
        (fun x => by by_cases hx : x ∈ C <;> simp [hx])
        (fun x => by by_cases hx : x ∈ C <;> simp [hx])
      rwa [integral_indicator_one hC, integral_indicator_one hC] at h
    have hB1 := key B hB
    have hB2 := key Bᶜ hB.compl
    rw [measureReal_compl hB, measureReal_compl hB] at hB2
    simp only [probReal_univ] at hB2
    rw [abs_le]
    constructor <;> linarith
  · exact (le_abs_self _).trans (abs_sub_le_tvDist P Q (measurableSet_upSet P Q μ))

theorem absolutelyContinuous_add_left' (P Q : Measure α) : P ≪ P + Q :=
  Measure.AbsolutelyContinuous.rfl.add_right Q

theorem absolutelyContinuous_add_right' (P Q : Measure α) : Q ≪ P + Q :=
  Measure.AbsolutelyContinuous.rfl.add_right' P

/-- **Test functions.** For every measurable `φ : α → [0, 1]` (a randomized test),
`|∫ φ dP - ∫ φ dQ| ≤ TV(P, Q)`. -/
theorem abs_integral_sub_le_tvDist (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : α → ℝ) (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    |∫ x, φ x ∂P - ∫ x, φ x ∂Q| ≤ tvDist P Q := by
  have hP := absolutelyContinuous_add_left' P Q
  have hQ := absolutelyContinuous_add_right' P Q
  have htv := tvDist_eq_upSet P Q (P + Q) hP hQ
  have hup := integral_sub_le_upSet P Q (P + Q) hP hQ φ hφ h0 h1
  have hlo := integral_sub_le_upSet P Q (P + Q) hP hQ (fun x => 1 - φ x) (measurable_const.sub hφ)
    (fun x => by linarith [h1 x]) (fun x => by linarith [h0 x])
  have hφP := integrable_of_unit_interval P φ hφ h0 h1
  have hφQ := integrable_of_unit_interval Q φ hφ h0 h1
  rw [integral_sub (integrable_const 1) hφP, integral_sub (integrable_const 1) hφQ, integral_const,
    integral_const] at hlo
  simp only [probReal_univ, smul_eq_mul, mul_one] at hlo
  rw [abs_le]
  constructor <;> linarith

/-- **Overlap identity.** `∫ min(dP/dμ, dQ/dμ) dμ = 1 - TV(P, Q)`. -/
theorem integral_min_rdens (P Q μ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    ∫ x, min (rdens P μ x) (rdens Q μ x) ∂μ = 1 - tvDist P Q := by
  have hA := measurableSet_upSet P Q μ
  have hp := integrable_rdens P μ
  have hq := integrable_rdens Q μ
  have e : (fun x => min (rdens P μ x) (rdens Q μ x)) =
      fun x => rdens P μ x - (upSet P Q μ).indicator (rdens P μ - rdens Q μ) x := by
    funext x
    by_cases hx : x ∈ upSet P Q μ
    · rw [indicator_of_mem hx]
      have hlt : rdens Q μ x < rdens P μ x := hx
      rw [min_eq_right hlt.le, Pi.sub_apply]
      ring
    · rw [indicator_of_notMem hx]
      have hle : rdens P μ x ≤ rdens Q μ x := not_lt.mp hx
      rw [min_eq_left hle]
      ring
  have i1 : ∫ x, rdens P μ x ∂μ = 1 := by
    rw [show (∫ x, rdens P μ x ∂μ) = ∫ x, (P.rnDeriv μ x).toReal ∂μ from rfl,
      Measure.integral_toReal_rnDeriv hP, probReal_univ]
  have i2 : ∫ x in upSet P Q μ, rdens P μ x ∂μ = P.real (upSet P Q μ) :=
    Measure.setIntegral_toReal_rnDeriv hP _
  have i3 : ∫ x in upSet P Q μ, rdens Q μ x ∂μ = Q.real (upSet P Q μ) :=
    Measure.setIntegral_toReal_rnDeriv hQ _
  have i4 : ∫ x, (upSet P Q μ).indicator (rdens P μ - rdens Q μ) x ∂μ =
      P.real (upSet P Q μ) - Q.real (upSet P Q μ) := by
    rw [integral_indicator hA, ← i2, ← i3, ← integral_sub hp.integrableOn hq.integrableOn]
    rfl
  have i5 : ∫ x, (rdens P μ x - (upSet P Q μ).indicator (rdens P μ - rdens Q μ) x) ∂μ =
      ∫ x, rdens P μ x ∂μ - ∫ x, (upSet P Q μ).indicator (rdens P μ - rdens Q μ) x ∂μ :=
    integral_sub hp ((hp.sub hq).indicator hA)
  rw [e, i5, i1, i4, tvDist_eq_upSet P Q μ hP hQ]

theorem integral_rdens_eq_one (P μ : Measure α) [IsProbabilityMeasure P] [IsFiniteMeasure μ] (hP : P ≪ μ) :
    ∫ x, rdens P μ x ∂μ = 1 := by
  rw [show (∫ x, rdens P μ x ∂μ) = ∫ x, (P.rnDeriv μ x).toReal ∂μ from rfl,
    Measure.integral_toReal_rnDeriv hP, probReal_univ]

/-- **Pinsker's inequality for total variation**, `2 TV(P, Q)² ≤ KL(P ‖ Q)` (in `[0, ∞]`; trivially true when the
divergence is infinite). -/
theorem pinsker_tvDist (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * tvDist P Q ^ 2) ≤ klDiv P Q := by
  rw [tvDist_eq_upSet P Q (P + Q) (absolutelyContinuous_add_left' P Q) (absolutelyContinuous_add_right' P Q)]
  exact CurrentMM.p1_set_pinsker P Q (measurableSet_upSet P Q (P + Q))

/-- Pinsker with a real divergence budget: `KL(P ‖ Q) ≤ κ` gives `TV(P, Q) ≤ √(κ/2)`. -/
theorem tvDist_le_sqrt_of_klDiv_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ : ℝ} (h : klDiv P Q ≤ ENNReal.ofReal κ) : tvDist P Q ≤ Real.sqrt (κ / 2) := by
  have h2 := (pinsker_tvDist P Q).trans h
  have htv := tvDist_nonneg P Q
  rcases (ENNReal.ofReal_le_ofReal_iff'.mp h2) with h3 | h3
  · rw [← abs_of_nonneg htv]
    exact Real.abs_le_sqrt (by linarith)
  · have h4 : tvDist P Q = 0 := by nlinarith [sq_nonneg (tvDist P Q)]
    rw [h4]
    exact Real.sqrt_nonneg _

/-- **Pinsker**, `TV(P, Q) ≤ √(KL(P ‖ Q)/2)` when the divergence is finite. -/
theorem tvDist_le_sqrt_klDiv (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q ≠ ⊤) : tvDist P Q ≤ Real.sqrt ((klDiv P Q).toReal / 2) :=
  tvDist_le_sqrt_of_klDiv_le P Q (ENNReal.ofReal_toReal h).ge

end Scheffe

/-! ### Gaussian tails -/

section GaussianTail

/-- **Gaussian tail (Chernoff).** For `Z ~ N(0, 1)` and `t ≥ 0`, `P(Z ≥ t) ≤ exp(-t²/2)`. -/
theorem gaussian_tail_chernoff (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (t := t) t ht
    (integrable_exp_mul_gaussianReal t)
  rw [mgf_fun_id_gaussianReal] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Reflection symmetry of `N(m, v)` about its mean. -/
theorem gaussianReal_map_reflect (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun x => 2 * m - x) = gaussianReal m v := by
  rw [gaussianReal_map_const_sub]
  congr 1
  ring

/-- Half the mass of `N(m, v)` lies above its mean. -/
theorem gaussianReal_Ici_mean (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : (gaussianReal m v).real (Ici m) = 1 / 2 := by
  set G := gaussianReal m v with hG
  have hsymm : G.real (Iic m) = G.real (Ici m) := by
    have h := map_measureReal_apply (μ := G) (f := fun x => 2 * m - x) (by fun_prop) (measurableSet_Ici (a := m))
    rw [hG, gaussianReal_map_reflect] at h
    rw [h]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro hx <;> linarith
  have hsing : G.real {m} = 0 := by
    rw [measureReal_def, gaussianReal_absolutelyContinuous m hv (Real.volume_singleton)]
    rfl
  have hunion := measureReal_union_add_inter (μ := G) (s := Ici m) (t := Iic m) measurableSet_Iic
  rw [Ici_inter_Iic, Icc_self, hsing, add_zero, hsymm,
    show Ici m ∪ Iic m = univ from by rw [union_comm]; exact Iic_union_Ici, probReal_univ] at hunion
  linarith

/-- Pointwise comparison of Gaussian densities: above `m + s` (`s ≥ 0`), the `N(m, v)` density is at most
`exp(-s²/(2v))` times the `N(m + s, v)` density. -/
theorem gaussianPDFReal_le_shift (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s x : ℝ} (hs : 0 ≤ s) (hx : m + s ≤ x) :
    gaussianPDFReal m v x ≤ Real.exp (-s ^ 2 / (2 * v)) * gaussianPDFReal (m + s) v x := by
  have hv' : (0 : ℝ) < v := by positivity
  have key : -(x - m) ^ 2 / (2 * v) ≤ -s ^ 2 / (2 * v) + -(x - (m + s)) ^ 2 / (2 * v) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hx)]
  simp only [gaussianPDFReal]
  calc (√(2 * π * v))⁻¹ * rexp (-(x - m) ^ 2 / (2 * v))
      ≤ (√(2 * π * v))⁻¹ * rexp (-s ^ 2 / (2 * v) + -(x - (m + s)) ^ 2 / (2 * v)) := by gcongr
    _ = rexp (-s ^ 2 / (2 * v)) * ((√(2 * π * v))⁻¹ * rexp (-(x - (m + s)) ^ 2 / (2 * v))) := by
        rw [Real.exp_add]; ring

/-- **Sharp Gaussian upper tail.** For `X ~ N(m, v)`, `v ≠ 0`, `s ≥ 0`: `P(X ≥ m + s) ≤ exp(-s²/(2v))/2`. -/
theorem gaussian_upper_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | m + s ≤ x} ≤ Real.exp (-s ^ 2 / (2 * v)) / 2 := by
  have hset : {x : ℝ | m + s ≤ x} = Ici (m + s) := rfl
  have hle : gaussianReal m v (Ici (m + s)) ≤
      ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) * gaussianReal (m + s) v (Ici (m + s)) := by
    rw [gaussianReal_apply m hv, gaussianReal_apply (m + s) hv,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ici fun x hx => ?_
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_shift m hv hs hx)
  have hhalf := gaussianReal_Ici_mean (m + s) hv
  have hreal := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  simp only [← measureReal_def] at hreal
  rw [hhalf] at hreal
  rw [hset]
  linarith

/-- **Sharp Gaussian lower tail.** For `X ~ N(m, v)`, `v ≠ 0`, `s ≥ 0`: `P(X ≤ m - s) ≤ exp(-s²/(2v))/2`. -/
theorem gaussian_lower_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | x ≤ m - s} ≤ Real.exp (-s ^ 2 / (2 * v)) / 2 := by
  have h := map_measureReal_apply (μ := gaussianReal m v) (f := fun x => 2 * m - x) (by fun_prop)
    (measurableSet_Ici (a := m + s))
  rw [gaussianReal_map_reflect] at h
  have hpre : (fun x => 2 * m - x) ⁻¹' Ici (m + s) = {x | x ≤ m - s} := by
    ext x
    show m + s ≤ 2 * m - x ↔ x ≤ m - s
    constructor <;> intro hx <;> linarith
  rw [hpre] at h
  rw [← h]
  exact gaussian_upper_tail m hv hs

/-- **Two-sided sharp Gaussian tail.** `P(|X - m| ≥ s) ≤ exp(-s²/(2v))`. -/
theorem gaussian_two_sided_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | s ≤ |x - m|} ≤ Real.exp (-s ^ 2 / (2 * v)) := by
  have hsub : {x : ℝ | s ≤ |x - m|} ⊆ {x | m + s ≤ x} ∪ {x | x ≤ m - s} := by
    intro x hx
    have hx' : s ≤ |x - m| := hx
    rcases le_abs.mp hx' with h | h
    · left; show m + s ≤ x; linarith
    · right; show x ≤ m - s; linarith
  calc (gaussianReal m v).real {x | s ≤ |x - m|}
      ≤ (gaussianReal m v).real ({x | m + s ≤ x} ∪ {x | x ≤ m - s}) := measureReal_mono hsub
    _ ≤ (gaussianReal m v).real {x | m + s ≤ x} + (gaussianReal m v).real {x | x ≤ m - s} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-s ^ 2 / (2 * v)) / 2 + Real.exp (-s ^ 2 / (2 * v)) / 2 :=
        add_le_add (gaussian_upper_tail m hv hs) (gaussian_lower_tail m hv hs)
    _ = Real.exp (-s ^ 2 / (2 * v)) := by ring

/-- **Sharp standard Gaussian tail.** For `Z ~ N(0, 1)` and `t ≥ 0`, `P(Z ≥ t) ≤ exp(-t²/2)/2`. -/
theorem gaussian_tail_sharp (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) / 2 := by
  have h := gaussian_upper_tail 0 one_ne_zero ht
  simp only [zero_add, NNReal.coe_one, mul_one] at h
  exact h

end GaussianTail

/-! ### Linear statistics of the Gaussian observation record -/

section RecordLinear

open CurrentMM

/-- The linear statistic `x ↦ ∑ᵢ aᵢ xᵢ` of an observation record (`ObservationRecord`, `gaussianRecordLaw`). -/
noncomputable def recordLinear : (T : ℕ) → (Fin T → ℝ) → ObservationRecord T → ℝ
  | 0, _ => fun _ => 0
  | T + 1, a => fun x => a 0 * x.1 + recordLinear T (fun i => a i.succ) x.2

theorem measurable_recordLinear : (T : ℕ) → (a : Fin T → ℝ) → Measurable (recordLinear T a)
  | 0, _ => measurable_const
  | T + 1, a => (measurable_fst.const_mul (a 0)).add ((measurable_recordLinear T _).comp measurable_snd)

/-- **Linear images of the Gaussian record.** Under independent coordinates `xᵢ ~ N(mᵢ, v)`,
`∑ᵢ aᵢ xᵢ ~ N(∑ᵢ aᵢ mᵢ, v ∑ᵢ aᵢ²)`. -/
theorem map_recordLinear (v : ℝ≥0) : (T : ℕ) → (mean a : Fin T → ℝ) →
    (gaussianRecordLaw T mean v).map (recordLinear T a) =
      gaussianReal (∑ i, a i * mean i) (Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2))
  | 0, mean, a => by
      rw [show gaussianRecordLaw 0 mean v = Measure.dirac () from rfl,
        Measure.map_dirac' (measurable_recordLinear 0 a)]
      simp [recordLinear]
  | T + 1, mean, a => by
      have hlaw : gaussianRecordLaw (T + 1) mean v =
          (gaussianReal (mean 0) v).prod (gaussianRecordLaw T (fun i => mean i.succ) v) := rfl
      have hfun : recordLinear (T + 1) a =
          (fun z : ℝ × ℝ => z.1 + z.2) ∘
            Prod.map (fun y : ℝ => a 0 * y) (recordLinear T (fun i => a i.succ)) := rfl
      have hconv : ∀ μ ν : Measure ℝ, (μ.prod ν).map (fun z : ℝ × ℝ => z.1 + z.2) = μ ∗ ν :=
        fun _ _ => rfl
      have hm1 : Measurable fun y : ℝ => a 0 * y := by fun_prop
      have hm2 := measurable_recordLinear T (fun i => a i.succ)
      rw [hlaw, hfun, ← Measure.map_map (by fun_prop) (hm1.prodMap hm2),
        ← Measure.map_prod_map _ _ hm1 hm2,
        gaussianReal_map_const_mul, map_recordLinear v T (fun i => mean i.succ) (fun i => a i.succ),
        hconv, gaussianReal_conv_gaussianReal]
      congr 1
      · rw [Fin.sum_univ_succ]
      · ext
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), Fin.sum_univ_succ]
        ring

/-- Probabilities of events defined by a linear statistic of the Gaussian record. -/
theorem recordLinear_measureReal (v : ℝ≥0) {T : ℕ} (mean a : Fin T → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (gaussianRecordLaw T mean v).real (recordLinear T a ⁻¹' S) =
      (gaussianReal (∑ i, a i * mean i) (Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2))).real S := by
  rw [← map_recordLinear v T mean a, map_measureReal_apply (measurable_recordLinear T a) hS]

/-- **Two-sided tail of a linear statistic of the Gaussian record.**
`P(|∑ aᵢ xᵢ - ∑ aᵢ mᵢ| ≥ s) ≤ exp(-s²/(2 v ∑ aᵢ²))` when `v ∑ aᵢ² > 0` and `s ≥ 0`. -/
theorem recordLinear_two_sided_tail (v : ℝ≥0) {T : ℕ} (mean a : Fin T → ℝ) (hpos : 0 < (v : ℝ) * ∑ i, a i ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (gaussianRecordLaw T mean v).real {x | s ≤ |recordLinear T a x - ∑ i, a i * mean i|} ≤
      Real.exp (-s ^ 2 / (2 * ((v : ℝ) * ∑ i, a i ^ 2))) := by
  have hS : MeasurableSet {y : ℝ | s ≤ |y - ∑ i, a i * mean i|} :=
    measurableSet_le measurable_const (by fun_prop)
  have h := recordLinear_measureReal v mean a hS
  have hne : Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hpos
  have htail := gaussian_two_sided_tail (∑ i, a i * mean i) hne hs
  rw [Real.coe_toNNReal _ hpos.le] at htail
  rw [show {x | s ≤ |recordLinear T a x - ∑ i, a i * mean i|} =
    recordLinear T a ⁻¹' {y : ℝ | s ≤ |y - ∑ i, a i * mean i|} from rfl, h]
  exact htail

/-- **Upper tail of a linear statistic of the Gaussian record.** -/
theorem recordLinear_upper_tail (v : ℝ≥0) {T : ℕ} (mean a : Fin T → ℝ) (hpos : 0 < (v : ℝ) * ∑ i, a i ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (gaussianRecordLaw T mean v).real {x | (∑ i, a i * mean i) + s ≤ recordLinear T a x} ≤
      Real.exp (-s ^ 2 / (2 * ((v : ℝ) * ∑ i, a i ^ 2))) / 2 := by
  have hS : MeasurableSet {y : ℝ | (∑ i, a i * mean i) + s ≤ y} := measurableSet_Ici
  have h := recordLinear_measureReal v mean a hS
  have hne : Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hpos
  have htail := gaussian_upper_tail (∑ i, a i * mean i) hne hs
  rw [Real.coe_toNNReal _ hpos.le] at htail
  rw [show {x | (∑ i, a i * mean i) + s ≤ recordLinear T a x} =
    recordLinear T a ⁻¹' {y : ℝ | (∑ i, a i * mean i) + s ≤ y} from rfl, h]
  exact htail

/-- **Lower tail of a linear statistic of the Gaussian record.** -/
theorem recordLinear_lower_tail (v : ℝ≥0) {T : ℕ} (mean a : Fin T → ℝ) (hpos : 0 < (v : ℝ) * ∑ i, a i ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (gaussianRecordLaw T mean v).real {x | recordLinear T a x ≤ (∑ i, a i * mean i) - s} ≤
      Real.exp (-s ^ 2 / (2 * ((v : ℝ) * ∑ i, a i ^ 2))) / 2 := by
  have hS : MeasurableSet {y : ℝ | y ≤ (∑ i, a i * mean i) - s} := measurableSet_Iic
  have h := recordLinear_measureReal v mean a hS
  have hne : Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hpos
  have htail := gaussian_lower_tail (∑ i, a i * mean i) hne hs
  rw [Real.coe_toNNReal _ hpos.le] at htail
  rw [show {x | recordLinear T a x ≤ (∑ i, a i * mean i) - s} =
    recordLinear T a ⁻¹' {y : ℝ | y ≤ (∑ i, a i * mean i) - s} from rfl, h]
  exact htail

/-- Sums over a record of `N` repeated experiments of `m` coordinates each (flattened by `finProdFinEquiv`, as in
`CurrentMM.p1RepeatedMean`): a function of the within-experiment coordinate is summed `N` times. -/
theorem sum_finProdFinEquiv_snd (N m : ℕ) (f : Fin m → ℝ) :
    ∑ i : Fin (N * m), f (finProdFinEquiv.symm i).2 = N * ∑ t, f t := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p : Fin N × Fin m => f p.2)
    (fun i => f (finProdFinEquiv.symm i).2) (fun p => by simp), Fintype.sum_prod_type]
  simp

end RecordLinear

end Paper1Revision52
