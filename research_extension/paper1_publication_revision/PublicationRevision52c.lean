import PublicationRevision52a

/-!
# Paper 1, revision 52c: Theorem S9.5 (`n:recordvalue`) (i) for arbitrary record spaces

Online Supplement, Theorem `n:recordvalue` (i): every policy chosen from a record whose laws in the two states are
`P₀` and `P₁` gains at most `TV(P₀, P₁) V* ≤ V* √(KL(P₁ ‖ P₀)/2)` over `W∅`, where
`W∅ = max_θ ½{W(θ, 0) + W(θ, 1)}` and `V* = ½{max_θ W(θ, 0) + max_θ W(θ, 1)} - W∅`, `Θ` compact, `W` continuous in
`θ`. `Paper1Revision19.voi_le_tv_mul_gain` proved the inequality for finite records only; the integral form was on
paper. Here the record space is an arbitrary measurable space and the policy an arbitrary measurable map.

Proof: with `μ = P₀ + P₁` and densities `p₀, p₁`, pointwise
`W(θ, 0) p₀ + W(θ, 1) p₁ ≤ 2 min(p₀, p₁) W∅ + (p₀ - min) M₀ + (p₁ - min) M₁` (`Mᵢ = max_θ W(θ, i)`), and
`∫ min(p₀, p₁) dμ = 1 - TV` (`integral_min_rdens`, revision 52a). Pinsker is `tvDist_le_sqrt_of_klDiv_le`.

* `record_gain_le_tv`: the inequality for any record-measurable welfare pair `(u₀, u₁)` bounded by `M₀, M₁` with
  `(u₀ + u₁)/2 ≤ W∅` pointwise (this covers randomized policies too).
* `record_value_le_tv`, `record_value_le_kl`, `record_value_le_sqrt_kl`: Theorem `n:recordvalue` (i).
-/

namespace Paper1Revision52

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

section RecordValue

variable {X : Type*} [MeasurableSpace X]

/-- **Value of a record, integral form.** For record laws `P₀, P₁` and integrable record-measurable welfare
`u₀, u₁` (welfare of the chosen policy in states 0 and 1) with `u₀ ≤ M₀`, `u₁ ≤ M₁` and `(u₀ + u₁)/2 ≤ W∅`
pointwise, the expected welfare under equal priors is at most `W∅ + TV(P₀, P₁)((M₀ + M₁)/2 - W∅)`. -/
theorem record_gain_le_tv (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (u0 u1 : X → ℝ) (iu0 : Integrable u0 P0) (iu1 : Integrable u1 P1) (Wn M0 M1 : ℝ)
    (h0 : ∀ x, u0 x ≤ M0) (h1 : ∀ x, u1 x ≤ M1) (hn : ∀ x, (u0 x + u1 x) / 2 ≤ Wn) :
    (∫ x, u0 x ∂P0 + ∫ x, u1 x ∂P1) / 2 ≤ Wn + tvDist P0 P1 * ((M0 + M1) / 2 - Wn) := by
  set μ := P0 + P1 with hμ
  have hP0 : P0 ≪ μ := absolutelyContinuous_add_left' P0 P1
  have hP1 : P1 ≪ μ := absolutelyContinuous_add_right' P0 P1
  set p := rdens P0 μ with hpdef
  set q := rdens P1 μ with hqdef
  have hp : Integrable (fun x => p x) μ := integrable_rdens P0 μ
  have hq : Integrable (fun x => q x) μ := integrable_rdens P1 μ
  have hr : Integrable (fun x => min (p x) (q x)) μ :=
    hp.mono' ((measurable_rdens P0 μ).min (measurable_rdens P1 μ)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (rdens_nonneg _ _ x) (rdens_nonneg _ _ x))]
        exact min_le_left _ _)
  have e0 : ∫ x, u0 x ∂P0 = ∫ x, p x * u0 x ∂μ := (integral_toReal_rnDeriv_mul hP0).symm
  have e1 : ∫ x, u1 x ∂P1 = ∫ x, q x * u1 x ∂μ := (integral_toReal_rnDeriv_mul hP1).symm
  have hpu : Integrable (fun x => p x * u0 x) μ := (integrable_toReal_rnDeriv_mul_iff hP0).mpr iu0
  have hqu : Integrable (fun x => q x * u1 x) μ := (integrable_toReal_rnDeriv_mul_iff hP1).mpr iu1
  have hA : Integrable (fun x => min (p x) (q x) * (2 * Wn)) μ := hr.mul_const _
  have hpr : Integrable (fun x => p x - min (p x) (q x)) μ := hp.sub hr
  have hqr : Integrable (fun x => q x - min (p x) (q x)) μ := hq.sub hr
  have hB : Integrable (fun x => (p x - min (p x) (q x)) * M0) μ := hpr.mul_const _
  have hC : Integrable (fun x => (q x - min (p x) (q x)) * M1) μ := hqr.mul_const _
  have hAB : Integrable (fun x => min (p x) (q x) * (2 * Wn) + (p x - min (p x) (q x)) * M0) μ := hA.add hB
  have hbound : ∀ x, p x * u0 x + q x * u1 x ≤
      min (p x) (q x) * (2 * Wn) + (p x - min (p x) (q x)) * M0 + (q x - min (p x) (q x)) * M1 := by
    intro x
    have hr0 : 0 ≤ min (p x) (q x) := le_min (rdens_nonneg _ _ x) (rdens_nonneg _ _ x)
    have hp0 : 0 ≤ p x - min (p x) (q x) := sub_nonneg.mpr (min_le_left _ _)
    have hq0 : 0 ≤ q x - min (p x) (q x) := sub_nonneg.mpr (min_le_right _ _)
    have k1 := mul_le_mul_of_nonneg_left (show u0 x + u1 x ≤ 2 * Wn by linarith [hn x]) hr0
    have k2 := mul_le_mul_of_nonneg_left (h0 x) hp0
    have k3 := mul_le_mul_of_nonneg_left (h1 x) hq0
    nlinarith
  have hmono : ∫ x, (p x * u0 x + q x * u1 x) ∂μ ≤ ∫ x, (min (p x) (q x) * (2 * Wn) +
      (p x - min (p x) (q x)) * M0 + (q x - min (p x) (q x)) * M1) ∂μ :=
    integral_mono (hpu.add hqu) (hAB.add hC) hbound
  have L : ∫ x, (p x * u0 x + q x * u1 x) ∂μ = ∫ x, p x * u0 x ∂μ + ∫ x, q x * u1 x ∂μ :=
    integral_add hpu hqu
  have R : ∫ x, (min (p x) (q x) * (2 * Wn) + (p x - min (p x) (q x)) * M0 +
      (q x - min (p x) (q x)) * M1) ∂μ =
      (∫ x, min (p x) (q x) ∂μ) * (2 * Wn) + ((∫ x, p x ∂μ) - ∫ x, min (p x) (q x) ∂μ) * M0 +
        ((∫ x, q x ∂μ) - ∫ x, min (p x) (q x) ∂μ) * M1 := by
    rw [integral_add hAB hC, integral_add hA hB, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_sub hp hr, integral_sub hq hr]
  have hmin : ∫ x, min (p x) (q x) ∂μ = 1 - tvDist P0 P1 := integral_min_rdens P0 P1 μ hP0 hP1
  have hp1 : ∫ x, p x ∂μ = 1 := integral_rdens_eq_one P0 μ hP0
  have hq1 : ∫ x, q x ∂μ = 1 := integral_rdens_eq_one P1 μ hP1
  rw [L, R, hmin, hp1, hq1] at hmono
  rw [e0, e1]
  nlinarith

variable {Θ : Type*} [TopologicalSpace Θ]

/-- Best welfare without information, `W∅ = max_θ ½{W(θ, 0) + W(θ, 1)}`. -/
noncomputable def welfareNoInfo (W0 W1 : Θ → ℝ) : ℝ := ⨆ θ, (W0 θ + W1 θ) / 2

/-- Value of knowing the state, `V* = ½{max_θ W(θ, 0) + max_θ W(θ, 1)} - W∅`. -/
noncomputable def valueOfState (W0 W1 : Θ → ℝ) : ℝ :=
  ((⨆ θ, W0 θ) + (⨆ θ, W1 θ)) / 2 - welfareNoInfo W0 W1

/-- On a compact nonempty policy set a continuous welfare attains its supremum: the `max` of the paper. -/
theorem exists_eq_iSup_of_compact [CompactSpace Θ] [Nonempty Θ] (f : Θ → ℝ) (hf : Continuous f) :
    ∃ θ, f θ = ⨆ θ, f θ := by
  obtain ⟨θ, hθ⟩ := (isCompact_range hf).sSup_mem (range_nonempty f)
  exact ⟨θ, hθ⟩

theorem le_iSup_of_compact [CompactSpace Θ] (f : Θ → ℝ) (hf : Continuous f) (θ : Θ) : f θ ≤ ⨆ θ, f θ :=
  le_ciSup (isCompact_range hf).bddAbove θ

/-- `V* ≥ 0`. -/
theorem valueOfState_nonneg [CompactSpace Θ] [Nonempty Θ] (W0 W1 : Θ → ℝ) (hW0 : Continuous W0)
    (hW1 : Continuous W1) : 0 ≤ valueOfState W0 W1 := by
  unfold valueOfState welfareNoInfo
  have : (⨆ θ, (W0 θ + W1 θ) / 2) ≤ ((⨆ θ, W0 θ) + (⨆ θ, W1 θ)) / 2 :=
    ciSup_le fun θ => by
      have := le_iSup_of_compact W0 hW0 θ
      have := le_iSup_of_compact W1 hW1 θ
      linarith
  linarith

theorem integrable_welfare [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (P : Measure X) [IsProbabilityMeasure P] (W : Θ → ℝ) (hW : Continuous W) (pol : X → Θ)
    (hpol : Measurable pol) : Integrable (fun x => W (pol x)) P := by
  obtain ⟨C, hC⟩ := (isCompact_range hW).isBounded.exists_norm_le
  exact (integrable_const C).mono' (hW.measurable.comp hpol).aestronglyMeasurable
    (ae_of_all _ fun x => hC _ (mem_range_self _))

/-- **Theorem `n:recordvalue` (i), total-variation form.** `Θ` compact, `W(·, 0)`, `W(·, 1)` continuous, record laws
`P₀, P₁` on an arbitrary measurable space, `pol` any measurable policy rule. The gain of the policy over `W∅`, under
equal priors, is at most `TV(P₀, P₁) V*`. -/
theorem record_value_le_tv [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
      tvDist P0 P1 * valueOfState W0 W1 := by
  have h := record_gain_le_tv P0 P1 (fun x => W0 (pol x)) (fun x => W1 (pol x))
    (integrable_welfare P0 W0 hW0 pol hpol) (integrable_welfare P1 W1 hW1 pol hpol)
    (welfareNoInfo W0 W1) (⨆ θ, W0 θ) (⨆ θ, W1 θ)
    (fun x => le_iSup_of_compact W0 hW0 (pol x)) (fun x => le_iSup_of_compact W1 hW1 (pol x))
    (fun x => le_iSup_of_compact (fun θ => (W0 θ + W1 θ) / 2) (hW0.add hW1 |>.div_const 2) (pol x))
  unfold valueOfState
  linarith

/-- **Theorem `n:recordvalue` (i), divergence form with a budget.** If `KL(P₁ ‖ P₀) ≤ κ`, the gain is at most
`TV(P₀, P₁) V* ≤ V* √(κ/2)`. -/
theorem record_value_le_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol)
    {κ : ℝ} (hκ : klDiv P1 P0 ≤ ENNReal.ofReal κ) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
        tvDist P0 P1 * valueOfState W0 W1 ∧
      tvDist P0 P1 * valueOfState W0 W1 ≤ valueOfState W0 W1 * Real.sqrt (κ / 2) := by
  refine ⟨record_value_le_tv W0 W1 hW0 hW1 P0 P1 pol hpol, ?_⟩
  have htv : tvDist P0 P1 ≤ Real.sqrt (κ / 2) := by
    rw [tvDist_comm]
    exact tvDist_le_sqrt_of_klDiv_le P1 P0 hκ
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left htv (valueOfState_nonneg W0 W1 hW0 hW1)

/-- **Theorem `n:recordvalue` (i)** with the divergence itself (finite): the gain is at most
`TV(P₀, P₁) V* ≤ V* √(KL(P₁ ‖ P₀)/2)`. -/
theorem record_value_le_sqrt_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ) (hpol : Measurable pol)
    (hfin : klDiv P1 P0 ≠ ⊤) :
    (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1 ≤
        tvDist P0 P1 * valueOfState W0 W1 ∧
      tvDist P0 P1 * valueOfState W0 W1 ≤
        valueOfState W0 W1 * Real.sqrt ((klDiv P1 P0).toReal / 2) :=
  record_value_le_kl W0 W1 hW0 hW1 P0 P1 pol hpol (ENNReal.ofReal_toReal hfin).ge

end RecordValue

end Paper1Revision52
