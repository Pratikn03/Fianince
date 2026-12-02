import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import CurrentProofs.GaussianInformation

/-!
# Paper 1, revision 53a: the Kullback--Leibler chain rule for a sequential record with additive news

Item 1 of round 53. Everything here is proved from Mathlib's measure theory; no probability step enters as a
hypothesis.

* `klDiv_compProd_right_eq_lintegral`: the **integral form of the conditional divergence**,
  `KL(μ ⊗ₘ κ ‖ μ ⊗ₘ η) = ∫⁻ x, KL(κ x ‖ η x) ∂μ`, for Markov kernels into a countably generated space (or from a
  countable space). Mathlib states the chain rule only with the conditional term written as
  `KL(μ ⊗ₘ κ ‖ μ ⊗ₘ η)` (`klDiv_compProd_eq_add`) and lists the integral form as a TODO; the proof below uses the
  jointly measurable kernel density `Kernel.rnDeriv` and, when absolute continuity fails, the measurable set where
  the kernel's singular part is nonzero. It is an equality in `ℝ≥0∞` with no integrability assumption.
* `Hist I X t`: records of length `t` (initial information in `I`, then `t` steps in `X`), built as iterated
  products; `recLaw μ0 κ t` is the law of the record built from the initial law `μ0` and step kernels `κ s`
  (iterated composition-products `⊗ₘ`). `klDiv_recLaw` is the chain rule over the whole record.
* `locKernel ν m`: the one-step law `m(h) + ε`, `ε ∼ ν`. `locDiv ν u = KL(ν(· - u) ‖ ν)` is the location divergence,
  and `klDiv_shift` is translation invariance.
* `newsLaw μ0 ν m t`: the law of the record of the predictable model `x_{t+1} = m_t(h_t) + ε_{t+1}`.
  **`klDiv_newsLaw`** (item 1): `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[D(m_t - m'_t)]`;
  `klDiv_newsLaw_gaussian`: with `N(0, σ²)` news, `D(u) = u²/(2σ²)`; `klDiv_newsLaw_gaussian_real` is the real form
  under integrability of the squared mean gaps.
* `recLaw_map_trunc`, `lintegral_trunc`, `integral_trunc`: `P_t` is the marginal law of the first `t` steps under
  `P_T`, so `E_{P_t}[g]` is the expectation `E_{P_T}[g(h_t)]` of a function of the history `h_t`.
* `lintegral_sq_affine_news`, `gaussian_news_moments`, `newsLaw_forecast_error`: second moments of news, and the
  excess mean squared error of forecasting `x_{t+1}` with an alternative predictable mean.
-/

namespace Paper1Revision53a

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

noncomputable section

section CondKL

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Integral form of the conditional divergence.** For Markov kernels `κ, η` into a countably generated space,
`KL(μ ⊗ₘ κ ‖ μ ⊗ₘ η) = ∫⁻ x, KL(κ x ‖ η x) ∂μ` in `ℝ≥0∞`, with no integrability or absolute-continuity assumption. -/
theorem klDiv_compProd_right_eq_lintegral (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · have hae : ∀ᵐ x ∂μ, κ x ≪ η x := Measure.absolutelyContinuous_compProd_right_iff.mp hac
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hmeas : Measurable fun p : α × β =>
        ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) :=
      ENNReal.measurable_ofReal.comp
        (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal)
    calc ∫⁻ p, ENNReal.ofReal (klFun ((∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)) p).toReal) ∂(μ ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
          rw [hp]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂(η x) ∂μ :=
          Measure.lintegral_compProd hmeas
      _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          rw [klDiv_eq_lintegral_klFun_of_ac hx]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
          rw [hy]
  · rw [klDiv_of_not_ac hac]
    have hnot : ¬ ∀ᵐ x ∂μ, κ x ≪ η x := fun h =>
      hac (Measure.absolutelyContinuous_compProd_right_iff.mpr h)
    set S : Set α := {x | (κ.singularPart η x) Set.univ ≠ 0} with hS
    have hSmeas : MeasurableSet S :=
      (Kernel.measurable_coe _ MeasurableSet.univ) (measurableSet_singleton 0).compl
    have hSeq : ∀ x, x ∈ S ↔ ¬ κ x ≪ η x := by
      intro x
      simp only [S, Set.mem_ofPred_eq, Ne, Measure.measure_univ_eq_zero]
      rw [Kernel.singularPart_eq_zero_iff_absolutelyContinuous]
    have hSpos : μ S ≠ 0 := by
      intro h0
      apply hnot
      rw [ae_iff]
      have hset : {x | ¬ κ x ≪ η x} = S := by
        ext x
        exact (hSeq x).symm
      rw [hset]
      exact h0
    symm
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∫⁻ x, S.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator_const hSmeas, ENNReal.top_mul hSpos]
      _ ≤ ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx, klDiv_of_not_ac ((hSeq x).mp hx)]
          · rw [Set.indicator_of_notMem hx]
            exact zero_le

/-- **Chain rule, integral form.** `KL(μ ⊗ₘ κ ‖ ν ⊗ₘ η) = KL(μ ‖ ν) + ∫⁻ x, KL(κ x ‖ η x) ∂μ`. -/
theorem klDiv_compProd_eq_add_lintegral (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]

end CondKL

/-- Records: initial information in `I`, then `t` steps with values in `X` (`Hist I X (t+1) = Hist I X t × X`). -/
@[reducible] def Hist (I X : Type) : ℕ → Type
  | 0 => I
  | t + 1 => Hist I X t × X

/-- The product σ-algebra on records. -/
@[reducible] def histMeasurableSpace (I X : Type) [MeasurableSpace I] [MeasurableSpace X] :
    (t : ℕ) → MeasurableSpace (Hist I X t)
  | 0 => ‹MeasurableSpace I›
  | t + 1 =>
      letI := histMeasurableSpace I X t
      inferInstanceAs (MeasurableSpace (Hist I X t × X))

instance instMeasurableSpaceHist (I X : Type) [MeasurableSpace I] [MeasurableSpace X] (t : ℕ) :
    MeasurableSpace (Hist I X t) :=
  histMeasurableSpace I X t

variable {I X : Type} [MeasurableSpace I] [MeasurableSpace X]

/-- The law of the record built from the initial law `μ0` and the step kernels `κ t` (iterated
composition-products). -/
def recLaw (μ0 : Measure I) (κ : (t : ℕ) → Kernel (Hist I X t) X) : (t : ℕ) → Measure (Hist I X t)
  | 0 => μ0
  | t + 1 => recLaw μ0 κ t ⊗ₘ κ t

theorem recLaw_zero (μ0 : Measure I) (κ : (t : ℕ) → Kernel (Hist I X t) X) :
    recLaw μ0 κ 0 = μ0 := rfl

theorem recLaw_succ (μ0 : Measure I) (κ : (t : ℕ) → Kernel (Hist I X t) X) (t : ℕ) :
    recLaw μ0 κ (t + 1) = recLaw μ0 κ t ⊗ₘ κ t := rfl

instance recLaw_isProbabilityMeasure (μ0 : Measure I) [IsProbabilityMeasure μ0]
    (κ : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)] (t : ℕ) :
    IsProbabilityMeasure (recLaw μ0 κ t) := by
  induction t with
  | zero => exact ‹IsProbabilityMeasure μ0›
  | succ t ih =>
      have := ih
      rw [recLaw_succ]
      infer_instance

/-- **Chain rule over a record.** `KL(P_T ‖ P'_T) = KL(μ0 ‖ ν0) + ∑_{t<T} E_{P_t} KL(κ_t(h_t) ‖ η_t(h_t))`. -/
theorem klDiv_recLaw [MeasurableSpace.CountablyGenerated X] (μ0 ν0 : Measure I)
    [IsProbabilityMeasure μ0] [IsProbabilityMeasure ν0]
    (κ η : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)]
    [∀ t, IsMarkovKernel (η t)] (T : ℕ) :
    klDiv (recLaw μ0 κ T) (recLaw ν0 η T) =
      klDiv μ0 ν0 + ∑ t ∈ Finset.range T, ∫⁻ h, klDiv (κ t h) (η t h) ∂(recLaw μ0 κ t) := by
  induction T with
  | zero => simp [recLaw_zero]
  | succ T ih =>
      rw [recLaw_succ, recLaw_succ, klDiv_compProd_eq_add_lintegral, ih, Finset.sum_range_succ,
        add_assoc]

/-! ## Location kernels -/

/-- The location kernel `h ↦ law of m h + ε`, `ε ∼ ν`. -/
def locKernel {α : Type*} [MeasurableSpace α] (ν : Measure ℝ) [SFinite ν] (m : α → ℝ)
    (hm : Measurable m) : Kernel α ℝ where
  toFun a := ν.map (fun e => m a + e)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have hS : MeasurableSet {p : α × ℝ | m p.1 + p.2 ∈ s} :=
      ((hm.comp measurable_fst).add measurable_snd) hs
    have hfun : (fun a => (ν.map (fun e => m a + e)) s) =
        fun a => ν (Prod.mk a ⁻¹' {p : α × ℝ | m p.1 + p.2 ∈ s}) := by
      funext a
      rw [Measure.map_apply (measurable_const_add (m a)) hs]
      rfl
    rw [hfun]
    exact measurable_measure_prodMk_left hS

theorem locKernel_apply {α : Type*} [MeasurableSpace α] (ν : Measure ℝ) [SFinite ν] (m : α → ℝ)
    (hm : Measurable m) (a : α) : locKernel ν m hm a = ν.map (fun e => m a + e) := rfl

instance locKernel_isMarkovKernel {α : Type*} [MeasurableSpace α] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m : α → ℝ) (hm : Measurable m) : IsMarkovKernel (locKernel ν m hm) :=
  ⟨fun a => by
    rw [locKernel_apply]
    infer_instance⟩

/-- The location divergence `D(u) = KL(ν(· - u) ‖ ν)`. -/
def locDiv (ν : Measure ℝ) (u : ℝ) : ℝ≥0∞ := klDiv (ν.map (fun e => u + e)) ν

/-- The divergence is invariant under a measurable bijection. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν e.measurable)
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [e.map_symm_map, e.map_symm_map] at h

/-- **Translation invariance.** `KL(ν(· - a) ‖ ν(· - b)) = D(a - b)`. -/
theorem klDiv_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ) :
    klDiv (ν.map (fun e => a + e)) (ν.map (fun e => b + e)) = locDiv ν (a - b) := by
  rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.addLeft (-b))]
  unfold locDiv
  rw [Measure.map_map (MeasurableEquiv.addLeft (-b)).measurable (measurable_const_add a),
    Measure.map_map (MeasurableEquiv.addLeft (-b)).measurable (measurable_const_add b)]
  have h1 : (⇑(MeasurableEquiv.addLeft (-b)) ∘ fun e => a + e) = fun e => (a - b) + e := by
    funext e
    simp only [MeasurableEquiv.coe_addLeft, Function.comp_apply]
    ring
  have h2 : (⇑(MeasurableEquiv.addLeft (-b)) ∘ fun e => b + e) = id := by
    funext e
    simp only [MeasurableEquiv.coe_addLeft, Function.comp_apply, id]
    ring
  rw [h1, h2, Measure.map_id]

/-- One-step divergence of two location kernels with the same news law. -/
theorem klDiv_locKernel {α : Type*} [MeasurableSpace α] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m m' : α → ℝ) (hm : Measurable m) (hm' : Measurable m') (a : α) :
    klDiv (locKernel ν m hm a) (locKernel ν m' hm' a) = locDiv ν (m a - m' a) := by
  rw [locKernel_apply, locKernel_apply, klDiv_shift]

/-- Gaussian news: `D(u) = u² / (2 σ²)`. -/
theorem locDiv_gaussian (v : ℝ≥0) (hv : v ≠ 0) (u : ℝ) :
    locDiv (gaussianReal 0 v) u = ENNReal.ofReal (u ^ 2 / (2 * (v : ℝ))) := by
  unfold locDiv
  rw [gaussianReal_map_const_add, zero_add, CurrentMM.gaussian_equal_variance_kl u 0 v hv,
    sub_zero]

/-! ## The additive-news record -/

/-- Law of the record `x_{t+1} = m_t(h_t) + ε_{t+1}`, `ε` i.i.d. `ν`, from initial law `μ0`. -/
def newsLaw (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) : (t : ℕ) → Measure (Hist I ℝ t) :=
  recLaw μ0 (fun t => locKernel ν (m t) (hm t))

instance newsLaw_isProbabilityMeasure (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) (t : ℕ) :
    IsProbabilityMeasure (newsLaw μ0 ν m hm t) := by
  unfold newsLaw
  infer_instance

/-- One more step of the record is a composition-product with the location kernel. -/
theorem newsLaw_succ (μ0 : Measure I) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) (t : ℕ) :
    newsLaw μ0 ν m hm (t + 1) = newsLaw μ0 ν m hm t ⊗ₘ locKernel ν (m t) (hm t) := rfl

/-- **Item 1: chain rule for a sequential record with additive news.** -/
/-- **Item 1: chain rule for a sequential record with additive news.** For two predictable models
`x_{t+1} = m_t(h_t) + ε_{t+1}` and `x_{t+1} = m'_t(h_t) + ε_{t+1}` with the same news law `ν` and the same initial
law, `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[D(m_t - m'_t)]`, `D(u) = KL(ν(· - u) ‖ ν)`. Equality in `ℝ≥0∞`. -/
theorem klDiv_newsLaw (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ) :
    klDiv (newsLaw μ0 ν m hm T) (newsLaw μ0 ν m' hm' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, locDiv ν (m t h - m' t h) ∂(newsLaw μ0 ν m hm t) := by
  unfold newsLaw
  rw [klDiv_recLaw, klDiv_self, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine lintegral_congr fun h => ?_
  exact klDiv_locKernel ν (m t) (m' t) (hm t) (hm' t) h

/-- **Item 1, Gaussian news.** -/
/-- **Item 1, Gaussian news.** With `ε ∼ N(0, σ²)`, `KL(P_T ‖ P'_T) = ∑_{t<T} E_{P_t}[(m_t - m'_t)²/(2σ²)]`. -/
theorem klDiv_newsLaw_gaussian (μ0 : Measure I) [IsProbabilityMeasure μ0] (v : ℝ≥0) (hv : v ≠ 0)
    (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ) :
    klDiv (newsLaw μ0 (gaussianReal 0 v) m hm T) (newsLaw μ0 (gaussianReal 0 v) m' hm' T) =
      ∑ t ∈ Finset.range T, ∫⁻ h, ENNReal.ofReal ((m t h - m' t h) ^ 2 / (2 * (v : ℝ)))
        ∂(newsLaw μ0 (gaussianReal 0 v) m hm t) := by
  rw [klDiv_newsLaw]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine lintegral_congr fun h => ?_
  exact locDiv_gaussian v hv _

/-- **Item 1, Gaussian news, real form.** -/
/-- **Item 1, Gaussian news, real form**, when each squared mean gap is integrable. -/
theorem klDiv_newsLaw_gaussian_real (μ0 : Measure I) [IsProbabilityMeasure μ0] (v : ℝ≥0)
    (hv : v ≠ 0) (m m' : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ)
    (hint : ∀ t < T, Integrable (fun h => (m t h - m' t h) ^ 2) (newsLaw μ0 (gaussianReal 0 v) m hm t)) :
    klDiv (newsLaw μ0 (gaussianReal 0 v) m hm T) (newsLaw μ0 (gaussianReal 0 v) m' hm' T) =
      ENNReal.ofReal (∑ t ∈ Finset.range T,
        ∫ h, (m t h - m' t h) ^ 2 / (2 * (v : ℝ)) ∂(newsLaw μ0 (gaussianReal 0 v) m hm t)) := by
  rw [klDiv_newsLaw_gaussian μ0 v hv, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (hint t (Finset.mem_range.mp ht)).div_const _
    · exact ae_of_all _ fun h => by positivity
  · intro t _
    exact integral_nonneg fun h => by positivity

/-! ## Marginals: the law of the first `t` steps of the record -/

/-- The prefix map `h_{t+k} ↦ h_t` (drop the last `k` steps). -/
def trunc (t : ℕ) : (k : ℕ) → Hist I X (t + k) → Hist I X t
  | 0 => fun h => h
  | k + 1 => fun h => trunc t k h.1

/-- The prefix map is measurable. -/
theorem measurable_trunc (t : ℕ) : ∀ k, Measurable (trunc (I := I) (X := X) t k)
  | 0 => measurable_id
  | k + 1 => (measurable_trunc t k).comp measurable_fst

/-- The first `t` steps of the record built from the same kernels have law `P_t`. -/
theorem recLaw_map_trunc (μ0 : Measure I) [IsProbabilityMeasure μ0]
    (κ : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)] (t : ℕ) :
    ∀ k, (recLaw μ0 κ (t + k)).map (trunc t k) = recLaw μ0 κ t
  | 0 => Measure.map_id
  | k + 1 => by
      have h1 : (trunc t (k + 1) : Hist I X (t + k) × X → Hist I X t) = trunc t k ∘ Prod.fst := rfl
      have h2 : (recLaw μ0 κ (t + k) ⊗ₘ κ (t + k)).map Prod.fst = recLaw μ0 κ (t + k) :=
        Measure.fst_compProd _ _
      change (recLaw μ0 κ (t + k) ⊗ₘ κ (t + k)).map (trunc t (k + 1)) = recLaw μ0 κ t
      rw [h1, ← Measure.map_map (measurable_trunc t k) measurable_fst, h2, recLaw_map_trunc μ0 κ t k]

/-- Expectations of functions of the history `h_t` under the law of the longer record. -/
theorem lintegral_trunc (μ0 : Measure I) [IsProbabilityMeasure μ0]
    (κ : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)] (t k : ℕ)
    (g : Hist I X t → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ h, g (trunc t k h) ∂(recLaw μ0 κ (t + k)) = ∫⁻ h, g h ∂(recLaw μ0 κ t) := by
  rw [← lintegral_map hg (measurable_trunc t k), recLaw_map_trunc]

/-- Real form of `lintegral_trunc`. -/
theorem integral_trunc (μ0 : Measure I) [IsProbabilityMeasure μ0]
    (κ : (t : ℕ) → Kernel (Hist I X t) X) [∀ t, IsMarkovKernel (κ t)] (t k : ℕ)
    (g : Hist I X t → ℝ) (hg : Measurable g) :
    ∫ h, g (trunc t k h) ∂(recLaw μ0 κ (t + k)) = ∫ h, g h ∂(recLaw μ0 κ t) := by
  rw [← integral_map (measurable_trunc t k).aemeasurable hg.aestronglyMeasurable,
    recLaw_map_trunc]

/-! ## Second moments of news -/

/-- A finite second moment gives a finite first moment. -/
theorem integrable_id_of_integrable_sq (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) : Integrable (fun e : ℝ => e) ν := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' measurable_id'.aestronglyMeasurable
    (ae_of_all _ fun e => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|e| - 1 / 2), sq_abs e, abs_nonneg e]

/-- `E (A + B ε)² = A² + B² σ²` for news with mean zero and variance `σ²`. -/
theorem lintegral_sq_affine_news (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ)
    (hint : Integrable (fun e : ℝ => e ^ 2) ν) (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2)
    (A B : ℝ) :
    ∫⁻ e, ENNReal.ofReal ((A + B * e) ^ 2) ∂ν = ENNReal.ofReal (A ^ 2 + B ^ 2 * σ2) := by
  have hint1 := integrable_id_of_integrable_sq ν hint
  have hexp : (fun e : ℝ => (A + B * e) ^ 2) =
      fun e => (A ^ 2 + (2 * A * B) * e) + B ^ 2 * e ^ 2 := by
    funext e
    ring
  have hi1 : Integrable (fun e : ℝ => A ^ 2 + (2 * A * B) * e) ν :=
    (integrable_const _).add (hint1.const_mul _)
  have hi2 : Integrable (fun e : ℝ => B ^ 2 * e ^ 2) ν := hint.const_mul _
  have hintf : Integrable (fun e : ℝ => (A + B * e) ^ 2) ν := by
    rw [hexp]
    exact hi1.add hi2
  rw [← ofReal_integral_eq_lintegral_ofReal hintf (ae_of_all _ fun e => sq_nonneg _)]
  congr 1
  rw [hexp, integral_add hi1 hi2, integral_add (integrable_const _) (hint1.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, h1, h2]
  simp

/-- Gaussian news `N(0, v)` has mean zero and second moment `v`. -/
theorem gaussian_news_moments (v : ℝ≥0) :
    Integrable (fun e : ℝ => e ^ 2) (gaussianReal 0 v) ∧ ∫ e, e ∂(gaussianReal 0 v) = 0 ∧
      ∫ e, e ^ 2 ∂(gaussianReal 0 v) = v := by
  have hL2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  refine ⟨hL2.integrable_sq, integral_id_gaussianReal, ?_⟩
  have h := variance_eq_sub hL2
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith

/-- **Excess squared forecast error (any news with mean zero and variance `σ²`).** Forecasting
`x_{t+1}` by an alternative predictable mean `m'` instead of the true conditional mean `m` raises the
mean squared error from `σ²` to `σ² + E (m - m')²`. -/
theorem newsLaw_forecast_error (μ0 : Measure I) [IsProbabilityMeasure μ0] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (σ2 : ℝ) (hint : Integrable (fun e : ℝ => e ^ 2) ν)
    (h1 : ∫ e, e ∂ν = 0) (h2 : ∫ e, e ^ 2 ∂ν = σ2) (hσ : 0 ≤ σ2)
    (m : (t : ℕ) → Hist I ℝ t → ℝ) (hm : ∀ t, Measurable (m t)) (t : ℕ)
    (m' : Hist I ℝ t → ℝ) (hm' : Measurable m') :
    ∫⁻ p, ENNReal.ofReal ((p.2 - m' p.1) ^ 2) ∂(newsLaw μ0 ν m hm (t + 1)) =
      ENNReal.ofReal σ2 + ∫⁻ h, ENNReal.ofReal ((m t h - m' h) ^ 2) ∂(newsLaw μ0 ν m hm t) := by
  rw [newsLaw_succ, Measure.lintegral_compProd (by fun_prop)]
  have hinner : ∀ h : Hist I ℝ t, ∫⁻ x, ENNReal.ofReal ((x - m' h) ^ 2) ∂(locKernel ν (m t) (hm t) h)
      = ENNReal.ofReal ((m t h - m' h) ^ 2) + ENNReal.ofReal σ2 := by
    intro h
    rw [locKernel_apply, lintegral_map (by fun_prop) (measurable_const_add _)]
    have he : ∀ e : ℝ, ENNReal.ofReal ((m t h + e - m' h) ^ 2) =
        ENNReal.ofReal ((m t h - m' h + 1 * e) ^ 2) := fun e => by ring_nf
    simp_rw [he]
    rw [lintegral_sq_affine_news ν σ2 hint h1 h2, one_pow, one_mul,
      ENNReal.ofReal_add (sq_nonneg _) hσ]
  simp_rw [hinner]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, add_comm]

end

end Paper1Revision53a
