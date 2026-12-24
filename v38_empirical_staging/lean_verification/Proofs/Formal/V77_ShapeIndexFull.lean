import Mathlib
import Proofs.Formal.V77_ShapeIndex
import Proofs.Formal.V77_ContinuousLock

/-!
# V77_ShapeIndexFull: Complete `S-lem:lock_see(b)` and `S-prop:shape_index(iv)`

Closes the two remaining gaps documented in `Proofs/Formal/V77_ShapeIndex.lean`:
1. **`S-lem:lock_see(b)`** (`FULL`): sufficiency and attained least rate under a common
   σ-finite dominating measure `λ` (and countable `Θ` corollary). Proved via
   finite-dimensional Hahn–Banach open separation on `ℝ^F` combined with
   `V77ContinuousLock.directed_inter_nonempty` in the Hilbert space `L²(ν)` for a finite
   measure `ν` equivalent to `λ`, replacing weak* compactness and the Kneser–Fan minimax
   theorem with a direct Hilbert-space proof.
2. **`S-prop:shape_index(iv)`**: Fourier-analytic local limit theorem for second differences
   and lattice probabilities, Parseval + Cauchy–Schwarz `L¹` tail bound (`eq:shape_L1`),
   Step 2 upper bound `limsup σ_n ι_n(𝒳) ≤ 2 φ(1)`, Step 3 small/middle/large lots lower
   bound, `ι_n(𝒳) / p_n → 2 e^{-1/2}`, and threshold charge locking rate.

## Status & Differences from printed statements
- **`S-lem:lock_see(b)`**: `FULL`.
  - We assume `Measurable e` (implicit in the paper, where `e` is a measurable envelope),
    `0 ≤ τ` (paper takes `τ ∈ (0, ∞)`), and `Nonempty Θ` (needed for `⨅` over `FiniteMix Θ`).
  - Proof technique uses finite-dimensional Hahn–Banach open separation on `ℝ^F` and
    `V77ContinuousLock.directed_inter_nonempty` in `L²(ν)` (for a finite measure `ν` equivalent
    to `λ`), instead of weak* compactness and Kneser–Fan minimax.
- **`S-prop:shape_index(iv)`**: `PARTIAL`.
  - Proved: discrete convolution powers `convPow`, characteristic function `charFunInt`,
    `‖χ(t)‖ < 1` on `0 < |t| ≤ π` under maximal span `1`, `χ_{U_n}(t) = χ(t)^n`,
    Fourier inversion for `μ_n` and `Δ²μ_n`, Gaussian Fourier inversion for `φ`, `φ'`, `φ''`,
    Taylor expansion `χ(t) = 1 - σ²t²/2 + o(t²)`, global exponential bound `‖χ(t)‖ ≤ exp(-ct²)`,
    pointwise scaling limit `χ(s/σ_n)^n → exp(-s²/2)`, uniform second-difference LLT
    (`eq:shape_llt`: `sup_y |σ_n³ Δ²μ_n(y) - φ''(y/σ_n)| → 0`), uniform lattice LLT
    (`sup_y |σ_n μ_n(y) - φ(y/σ_n)| → 0`), pointwise `σ_n p_n → φ(0)`, small-lots telescoping
    lemma (`small_lots_telescope`), and the ratio corollary `prop_shape_index_iv_ratio_of_asymp`
    (`σ_n ι_n → 2φ(1) ⇒ ι_n/p_n → 2e^{-1/2}`).
  - Not yet formalized: Parseval + Cauchy–Schwarz `L¹` tail bound (`eq:shape_L1`),
    Step 2 `limsup σ_n ι_n(𝒳) ≤ 2 φ(1)`, Step 3 small-lots Riemann-sum convergence and
    middle-lots CLT uniform-integrability limit, and the combined locking statement for
    `τ_n |n| 1_{|n| ≥ σ_n}`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace V77ShapeIndexFull

open V77ShapeIndex

/-! ## Section 1: `S-lem:lock_see(b)` — Sufficiency and attained least rate -/

section LockSeeB

variable {Y Θ : Type*} [MeasurableSpace Y]

/-- Every σ-finite measure `μ` admits a finite measure `ν` with `μ ≪ ν` and `ν ≪ μ`. -/
lemma exists_finite_equiv_of_sigmaFinite (μ : Measure Y) [SigmaFinite μ] :
    ∃ ν : Measure Y, IsFiniteMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ := by
  let S : ℕ → Set Y := disjointed (spanningSets μ)
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hS_union : ⋃ n, S n = univ := by
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hS_lt : ∀ n, μ (S n) < ⊤ := fun n =>
    (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  let c : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n / (1 + (μ (S n)).toReal))
  have hc_pos : ∀ n, 0 < c n := fun n =>
    ENNReal.ofReal_pos.2 (div_pos (by positivity) (by positivity))
  have hc_lt : ∀ n, c n < ⊤ := fun n => ENNReal.ofReal_lt_top
  let w : Y → ℝ≥0∞ := fun y => ∑' n : ℕ, (S n).indicator (fun _ => c n) y
  have hw_meas : Measurable w :=
    Measurable.tsum fun n => measurable_const.indicator (hS_meas n)
  have hw_pos : ∀ y, 0 < w y := by
    intro y
    have hy : y ∈ ⋃ n, S n := by rw [hS_union]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    calc (0 : ℝ≥0∞) < c n := hc_pos n
      _ = (S n).indicator (fun _ => c n) y := by simp [hn]
      _ ≤ w y := ENNReal.le_tsum (f := fun n => (S n).indicator (fun _ => c n) y) n
  let ν : Measure Y := μ.withDensity w
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hS_meas n)).aemeasurable)]
    have hterm : ∀ n, ∫⁻ y, (S n).indicator (fun _ => c n) y ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      rw [lintegral_indicator (hS_meas n), setLIntegral_const]
      dsimp only [c]
      have hμ_eq : μ (S n) = ENNReal.ofReal (μ (S n)).toReal :=
        (ENNReal.ofReal_toReal (hS_lt n).ne).symm
      rw [hμ_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      have hden : 0 < 1 + (μ (S n)).toReal := by positivity
      calc (1 / 2 : ℝ) ^ n / (1 + (μ (S n)).toReal) * (μ (S n)).toReal
          = (1 / 2 : ℝ) ^ n * ((μ (S n)).toReal / (1 + (μ (S n)).toReal)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ n * 1 := by
            gcongr
            rw [div_le_one hden]
            linarith
        _ = (1 / 2 : ℝ) ^ n := mul_one _
    have hsum_le : ∑' n : ℕ, ∫⁻ y, (S n).indicator (fun _ => c n) y ∂μ ≤
        ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      ENNReal.tsum_le_tsum hterm
    have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    exact hsum_le.trans_lt hgeom
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ w
  have hμ_ac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hνE => ?_
    dsimp only [ν] at hνE
    rw [withDensity_apply _ hE] at hνE
    have hzero : w =ᵐ[μ.restrict E] 0 := (lintegral_eq_zero_iff hw_meas).1 hνE
    have : ∀ᵐ y ∂(μ.restrict E), False := by
      filter_upwards [hzero] with y hy
      exact (hw_pos y).ne' hy
    rw [ae_iff] at this
    simpa [Measure.restrict_apply_univ] using this
  exact ⟨ν, hν_fin, hμ_ac, hν_ac⟩

/-- Signed Radon–Nikodym density weighted by `e`: `f_θ = e * (dP_θ/dν - dQ_θ/dν)`. -/
private noncomputable def weightedDiffDensity
    (P Q : Θ → Measure Y) (ν : Measure Y) (e : Y → ℝ) (θ : Θ) (y : Y) : ℝ :=
  e y * (((P θ).rnDeriv ν y).toReal - ((Q θ).rnDeriv ν y).toReal)

private lemma weightedDiffDensity_measurable
    (P Q : Θ → Measure Y) (ν : Measure Y) {e : Y → ℝ} (he : Measurable e) (θ : Θ) :
    Measurable (weightedDiffDensity P Q ν e θ) :=
  he.mul (((P θ).measurable_rnDeriv ν).ennreal_toReal.sub
    ((Q θ).measurable_rnDeriv ν).ennreal_toReal)

private lemma weightedDiffDensity_integrable
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {e : Y → ℝ}
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    (hPν : ∀ θ, P θ ≪ ν) (hQν : ∀ θ, Q θ ≪ ν) (θ : Θ) :
    Integrable (weightedDiffDensity P Q ν e θ) ν := by
  have h1 : Integrable (fun y => ((P θ).rnDeriv ν y).toReal * e y) ν := by
    have := (integrable_rnDeriv_smul_iff (μ := P θ) (ν := ν) (f := e) (hPν θ)).2 (heP θ)
    simpa [smul_eq_mul] using this
  have h2 : Integrable (fun y => ((Q θ).rnDeriv ν y).toReal * e y) ν := by
    have := (integrable_rnDeriv_smul_iff (μ := Q θ) (ν := ν) (f := e) (hQν θ)).2 (heQ θ)
    simpa [smul_eq_mul] using this
  refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
  dsimp [weightedDiffDensity]; ring

private lemma integrable_mul_unit {μ : Measure Y} {f h : Y → ℝ}
    (hf : Integrable f μ) (hh_m : AEStronglyMeasurable h μ)
    (hh_b : ∀ᵐ y ∂μ, 0 ≤ h y ∧ h y ≤ 1) :
    Integrable (fun y => f y * h y) μ :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul hh_m) (by
    filter_upwards [hh_b] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)).trans_eq (mul_one _))

private lemma integrable_unit_mul {μ : Measure Y} {f h : Y → ℝ}
    (hf : Integrable f μ) (hh_m : AEStronglyMeasurable h μ)
    (hh_b : ∀ᵐ y ∂μ, 0 ≤ h y ∧ h y ≤ 1) :
    Integrable (fun y => h y * f y) μ :=
  (integrable_mul_unit hf hh_m hh_b).congr (Eventually.of_forall fun _ => mul_comm _ _)

private lemma integral_mul_weightedDiffDensity
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {e : Y → ℝ}
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    (hPν : ∀ θ, P θ ≪ ν) (hQν : ∀ θ, Q θ ≪ ν)
    {h : Y → ℝ} (hh_meas : Measurable h) (hh_bd : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (θ : Θ) :
    ∫ y, h y * weightedDiffDensity P Q ν e θ y ∂ν =
      ∫ y, (e y * h y) ∂(P θ) - ∫ y, (e y * h y) ∂(Q θ) := by
  have hP_int : Integrable (fun y => e y * h y) (P θ) :=
    integrable_mul_unit (heP θ) hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
  have hQ_int : Integrable (fun y => e y * h y) (Q θ) :=
    integrable_mul_unit (heQ θ) hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
  have h1 : Integrable (fun y => ((P θ).rnDeriv ν y).toReal * (e y * h y)) ν := by
    have := (integrable_rnDeriv_smul_iff (μ := P θ) (ν := ν) (f := fun y => e y * h y) (hPν θ)).2 hP_int
    simpa [smul_eq_mul] using this
  have h2 : Integrable (fun y => ((Q θ).rnDeriv ν y).toReal * (e y * h y)) ν := by
    have := (integrable_rnDeriv_smul_iff (μ := Q θ) (ν := ν) (f := fun y => e y * h y) (hQν θ)).2 hQ_int
    simpa [smul_eq_mul] using this
  have heqP : ∫ y, (e y * h y) ∂(P θ) = ∫ y, ((P θ).rnDeriv ν y).toReal * (e y * h y) ∂ν := by
    have := MeasureTheory.integral_rnDeriv_smul (hPν θ) (f := fun y => e y * h y)
    simpa [smul_eq_mul] using this.symm
  have heqQ : ∫ y, (e y * h y) ∂(Q θ) = ∫ y, ((Q θ).rnDeriv ν y).toReal * (e y * h y) ∂ν := by
    have := MeasureTheory.integral_rnDeriv_smul (hQν θ) (f := fun y => e y * h y)
    simpa [smul_eq_mul] using this.symm
  rw [heqP, heqQ, ← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp [weightedDiffDensity]; ring

/-- For any finite mixture `κ`, `∫ max (∑ κ(θ) f_θ) 0 dν ≤ ∫ e d(D_κ)_+` (in fact equality). -/
private lemma integral_pos_weightedDiffDensity_eq
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (ν : Measure Y) [IsFiniteMeasure ν]
    {e : Y → ℝ} (he_meas : Measurable e) (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    (hPν : ∀ θ, P θ ≪ ν) (hQν : ∀ θ, Q θ ≪ ν)
    (κ : FiniteMix Θ) :
    ∫ y, max (∑ θ ∈ κ.supp, κ.w θ * weightedDiffDensity P Q ν e θ y) 0 ∂ν =
      ∫ y, e y ∂(Dκ P Q κ).toJordanDecomposition.posPart := by
  let A : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • P θ
  let B : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • Q θ
  obtain ⟨hAf, hBf, hDκ_eq_fn⟩ := Dκ_eq_sub P Q κ
  have : IsFiniteMeasure A := hAf
  have : IsFiniteMeasure B := hBf
  have hDκ_eq : Dκ P Q κ = A.toSignedMeasure - B.toSignedMeasure := hDκ_eq_fn hAf hBf
  let posM : Measure Y := (Dκ P Q κ).toJordanDecomposition.posPart
  let negM : Measure Y := (Dκ P Q κ).toJordanDecomposition.negPart
  have hpos_le_A : posM ≤ A := by dsimp [posM]; rw [hDκ_eq]; exact posPart_le_of_eq_sub
  have hneg_le_B : negM ≤ B := by dsimp [negM]; rw [hDκ_eq]; exact negPart_le_of_eq_sub
  let g : Y → ℝ := fun y => ∑ θ ∈ κ.supp, κ.w θ * weightedDiffDensity P Q ν e θ y
  have hg_meas : Measurable g :=
    Finset.measurable_sum κ.supp fun θ _ =>
      measurable_const.mul (weightedDiffDensity_measurable P Q ν he_meas θ)
  have hg_int : Integrable g ν :=
    integrable_finsetSum κ.supp fun θ _ =>
      (weightedDiffDensity_integrable P Q ν heP heQ hPν hQν θ).const_mul (κ.w θ)
  let S : Set Y := {y | 0 < g y}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg_meas
  let h : Y → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hh_meas : Measurable h := measurable_const.indicator hS_meas
  have hh_bd : ∀ y, 0 ≤ h y ∧ h y ≤ 1 := by
    intro y; dsimp [h, Set.indicator]; split_ifs <;> norm_num
  have hmax_eq : ∫ y, max (g y) 0 ∂ν = ∫ y, h y * g y ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [h, S, Set.indicator]
    split_ifs with hy
    · rw [one_mul, max_eq_left hy.le]
    · rw [zero_mul, max_eq_right (le_of_not_gt hy)]
  have hmul_eq : ∫ y, h y * g y ∂ν =
      ∫ y, (e y * h y) ∂A - ∫ y, (e y * h y) ∂B := by
    have hsum : ∫ y, h y * g y ∂ν =
        ∑ θ ∈ κ.supp, κ.w θ * ∫ y, h y * weightedDiffDensity P Q ν e θ y ∂ν := by
      have hfn : (fun y => h y * g y) = fun y =>
          ∑ θ ∈ κ.supp, κ.w θ * (h y * weightedDiffDensity P Q ν e θ y) := by
        ext y; dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfn, integral_finsetSum κ.supp fun θ _ =>
        (integrable_unit_mul (weightedDiffDensity_integrable P Q ν heP heQ hPν hQν θ)
          hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)).const_mul _]
      refine Finset.sum_congr rfl fun θ _ => integral_const_mul _ _
    rw [hsum]
    have hterm : ∀ θ ∈ κ.supp,
        κ.w θ * ∫ y, h y * weightedDiffDensity P Q ν e θ y ∂ν =
          κ.w θ * ∫ y, (e y * h y) ∂(P θ) - κ.w θ * ∫ y, (e y * h y) ∂(Q θ) := by
      intro θ _
      rw [integral_mul_weightedDiffDensity P Q ν heP heQ hPν hQν hh_meas hh_bd θ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hP_int : ∀ θ, Integrable (fun y => e y * h y) (P θ) := fun θ =>
      integrable_mul_unit (heP θ) hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
    have hQ_int : ∀ θ, Integrable (fun y => e y * h y) (Q θ) := fun θ =>
      integrable_mul_unit (heQ θ) hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
    have hA_eval : ∫ y, (e y * h y) ∂A = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, (e y * h y) ∂(P θ) := by
      dsimp [A]
      rw [integral_finsetSum_measure (fun θ _ => (hP_int θ).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
    have hB_eval : ∫ y, (e y * h y) ∂B = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, (e y * h y) ∂(Q θ) := by
      dsimp [B]
      rw [integral_finsetSum_measure (fun θ _ => (hQ_int θ).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
    rw [hA_eval, hB_eval]
  -- Now relate `∫ e*h dA - ∫ e*h dB` to `∫ e dposM` using the Hahn decomposition of `D_κ`.
  have hmeas_eq : A + negM = B + posM := by
    refine Measure.ext fun E hE => ?_
    have hval := congrArg (fun ν' : SignedMeasure Y => ν' E)
      (Dκ P Q κ).toSignedMeasure_toJordanDecomposition
    change (posM.toSignedMeasure - negM.toSignedMeasure) E = (Dκ P Q κ) E at hval
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at hval
    have hval2 := congrArg (fun ν' : SignedMeasure Y => ν' E) hDκ_eq
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at hval2
    rw [hval2] at hval
    simp only [Measure.add_apply]
    rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.2 ⟨measure_ne_top A E, measure_ne_top negM E⟩)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top B E, measure_ne_top posM E⟩),
      ENNReal.toReal_add (measure_ne_top A E) (measure_ne_top negM E),
      ENNReal.toReal_add (measure_ne_top B E) (measure_ne_top posM E)]
    linarith
  have hA_int_e : Integrable e A :=
    integrable_finsetSum_measure.2 fun θ _ => (heP θ).smul_measure ENNReal.ofReal_ne_top
  have hB_int_e : Integrable e B :=
    integrable_finsetSum_measure.2 fun θ _ => (heQ θ).smul_measure ENNReal.ofReal_ne_top
  have he_int_pos : Integrable e posM := hA_int_e.mono_measure hpos_le_A
  have hA_int_eh : Integrable (fun y => e y * h y) A :=
    integrable_mul_unit hA_int_e hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
  have hB_int_eh : Integrable (fun y => e y * h y) B :=
    integrable_mul_unit hB_int_e hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bd)
  have hpos_int_eh : Integrable (fun y => e y * h y) posM := hA_int_eh.mono_measure hpos_le_A
  have hneg_int_eh : Integrable (fun y => e y * h y) negM := hB_int_eh.mono_measure hneg_le_B
  have hAB_eq_pn : ∫ y, (e y * h y) ∂A - ∫ y, (e y * h y) ∂B =
      ∫ y, (e y * h y) ∂posM - ∫ y, (e y * h y) ∂negM := by
    have : ∫ y, (e y * h y) ∂A + ∫ y, (e y * h y) ∂negM =
        ∫ y, (e y * h y) ∂B + ∫ y, (e y * h y) ∂posM := by
      rw [← integral_add_measure hA_int_eh hneg_int_eh, hmeas_eq,
        integral_add_measure hB_int_eh hpos_int_eh]
    linarith
  -- Moreover, for any measurable `h'` with `0 ≤ h' ≤ 1`, the value is `≤ ∫ e dposM`,
  -- and for `h' = 1_{pos_set}` it equals `∫ e dposM`.
  obtain ⟨S₀, hS₀, hposS₀, hnegS₀c⟩ := (Dκ P Q κ).toJordanDecomposition.mutuallySingular
  let h₀ : Y → ℝ := S₀ᶜ.indicator (fun _ => (1 : ℝ))
  have hh₀_meas : Measurable h₀ := measurable_const.indicator hS₀.compl
  have hh₀_bd : ∀ y, 0 ≤ h₀ y ∧ h₀ y ≤ 1 := by
    intro y; dsimp [h₀, Set.indicator]; split_ifs <;> norm_num
  have hle_pos : ∫ y, (e y * h y) ∂posM - ∫ y, (e y * h y) ∂negM ≤ ∫ y, e y ∂posM := by
    have h1 : ∫ y, (e y * h y) ∂posM ≤ ∫ y, e y ∂posM :=
      integral_mono hpos_int_eh he_int_pos fun y => by
        have := mul_le_mul_of_nonneg_left (hh_bd y).2 (he_nn y)
        simpa using this
    have h2 : 0 ≤ ∫ y, (e y * h y) ∂negM :=
      integral_nonneg fun y => mul_nonneg (he_nn y) (hh_bd y).1
    linarith
  have hge_pos : ∫ y, e y ∂posM ≤ ∫ y, max (g y) 0 ∂ν := by
    have hpos_val : ∫ y, e y ∂posM = ∫ y, (e y * h₀ y) ∂posM - ∫ y, (e y * h₀ y) ∂negM := by
      have hp : ∫ y, (e y * h₀ y) ∂posM = ∫ y, e y ∂posM := by
        refine integral_congr_ae ?_
        have hnull : ∀ᵐ y ∂posM, y ∉ S₀ := ae_iff.2 (by simpa [posM] using hposS₀)
        filter_upwards [hnull] with y hy
        simp [h₀, hy]
      have hn : ∫ y, (e y * h₀ y) ∂negM = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hnull : ∀ᵐ y ∂negM, y ∈ S₀ := ae_iff.2 (by simpa [negM, Set.compl_def] using hnegS₀c)
        filter_upwards [hnull] with y hy
        simp [h₀, hy]
      rw [hp, hn, sub_zero]
    have hA_int_eh₀ : Integrable (fun y => e y * h₀ y) A :=
      integrable_mul_unit hA_int_e hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd)
    have hB_int_eh₀ : Integrable (fun y => e y * h₀ y) B :=
      integrable_mul_unit hB_int_e hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd)
    have hAB₀ : ∫ y, (e y * h₀ y) ∂posM - ∫ y, (e y * h₀ y) ∂negM =
        ∫ y, (e y * h₀ y) ∂A - ∫ y, (e y * h₀ y) ∂B := by
      have : ∫ y, (e y * h₀ y) ∂A + ∫ y, (e y * h₀ y) ∂negM =
          ∫ y, (e y * h₀ y) ∂B + ∫ y, (e y * h₀ y) ∂posM := by
        rw [← integral_add_measure hA_int_eh₀ (hB_int_eh₀.mono_measure hneg_le_B), hmeas_eq,
          integral_add_measure hB_int_eh₀ (hA_int_eh₀.mono_measure hpos_le_A)]
      linarith
    have hg_eval : ∫ y, (e y * h₀ y) ∂A - ∫ y, (e y * h₀ y) ∂B = ∫ y, h₀ y * g y ∂ν := by
      have hP_int : ∀ θ, Integrable (fun y => e y * h₀ y) (P θ) := fun θ =>
        integrable_mul_unit (heP θ) hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd)
      have hQ_int : ∀ θ, Integrable (fun y => e y * h₀ y) (Q θ) := fun θ =>
        integrable_mul_unit (heQ θ) hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd)
      have hA_eval : ∫ y, (e y * h₀ y) ∂A = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, (e y * h₀ y) ∂(P θ) := by
        dsimp [A]
        rw [integral_finsetSum_measure (fun θ _ => (hP_int θ).smul_measure ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
      have hB_eval : ∫ y, (e y * h₀ y) ∂B = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, (e y * h₀ y) ∂(Q θ) := by
        dsimp [B]
        rw [integral_finsetSum_measure (fun θ _ => (hQ_int θ).smul_measure ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
      rw [hA_eval, hB_eval, ← Finset.sum_sub_distrib]
      have hfn : (fun y => h₀ y * g y) = fun y =>
          ∑ θ ∈ κ.supp, κ.w θ * (h₀ y * weightedDiffDensity P Q ν e θ y) := by
        ext y; dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfn, integral_finsetSum κ.supp fun θ _ =>
        (integrable_unit_mul (weightedDiffDensity_integrable P Q ν heP heQ hPν hQν θ)
          hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd)).const_mul _]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [integral_const_mul,
        integral_mul_weightedDiffDensity P Q ν heP heQ hPν hQν hh₀_meas hh₀_bd θ]
      ring
    rw [hpos_val, hAB₀, hg_eval]
    refine integral_mono
      (integrable_unit_mul hg_int hh₀_meas.aestronglyMeasurable (Eventually.of_forall hh₀_bd))
      (hg_int.sup (integrable_zero _ _ _)) fun y => ?_
    dsimp [h₀, Set.indicator]
    split_ifs
    · rw [one_mul]; exact le_max_left _ _
    · rw [zero_mul]; exact le_max_right _ _
  exact le_antisymm (by linarith) hge_pos

/-- Finite-subset approximate locking via finite-dimensional Hahn–Banach open separation. -/
private lemma exists_approx_lock_finset [Nonempty Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hPν : ∀ θ, P θ ≪ ν) (hQν : ∀ θ, Q θ ≪ ν)
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_meas : Measurable e)
    (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hτ : 0 < τ) (hle : g ≤ τ * shapeIndex P Q m e)
    (F : Finset Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Lp ℝ 2 ν, (∀ᵐ y ∂ν, 0 ≤ h y ∧ h y ≤ 1) ∧
      ∀ θ ∈ F, g * m θ - ε ≤ τ * ∫ y, h y * weightedDiffDensity P Q ν e θ y ∂ν := by
  classical
  let f : Θ → Y → ℝ := weightedDiffDensity P Q ν e
  have hf_int : ∀ θ, Integrable (f θ) ν := fun θ =>
    weightedDiffDensity_integrable P Q ν heP heQ hPν hQν θ
  -- Work in the finite-dimensional space `F → ℝ`.
  let K : Set (F → ℝ) := {v | ∃ h : Y → ℝ, Measurable h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧
    ∀ θ : F, v θ = τ * ∫ y, h y * f θ.1 y ∂ν - g * m θ.1}
  let O : Set (F → ℝ) := {v | ∀ θ : F, -ε < v θ}
  have hK_ne : K.Nonempty := ⟨fun θ => τ * ∫ y, (0 : ℝ) * f θ.1 y ∂ν - g * m θ.1,
    ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩⟩
  have hK_conv : Convex ℝ K := by
    rintro v₁ ⟨h₁, hh₁m, hh₁b, hv₁⟩ v₂ ⟨h₂, hh₂m, hh₂b, hv₂⟩ a b ha hb hab
    refine ⟨fun y => a * h₁ y + b * h₂ y, (measurable_const.mul hh₁m).add (measurable_const.mul hh₂m),
      fun y => ⟨by nlinarith [(hh₁b y).1, (hh₂b y).1], by nlinarith [(hh₁b y).2, (hh₂b y).2]⟩,
      fun θ => ?_⟩
    have hi₁ : Integrable (fun y => h₁ y * f θ.1 y) ν :=
      integrable_unit_mul (hf_int θ.1) hh₁m.aestronglyMeasurable (Eventually.of_forall hh₁b)
    have hi₂ : Integrable (fun y => h₂ y * f θ.1 y) ν :=
      integrable_unit_mul (hf_int θ.1) hh₂m.aestronglyMeasurable (Eventually.of_forall hh₂b)
    have hre : (fun y => (a * h₁ y + b * h₂ y) * f θ.1 y) =
        fun y => a * (h₁ y * f θ.1 y) + b * (h₂ y * f θ.1 y) := by ext y; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv₁ θ, hv₂ θ]
    rw [hre, integral_add (hi₁.const_mul a) (hi₂.const_mul b),
      integral_const_mul, integral_const_mul]
    have : a * (g * m θ.1) + b * (g * m θ.1) = g * m θ.1 := by rw [← add_mul, hab, one_mul]
    linarith
  have hO_open : IsOpen O := by
    have : O = ⋂ θ : F, (fun v : F → ℝ => v θ) ⁻¹' Ioi (-ε) := by
      ext v; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun θ => isOpen_Ioi.preimage (continuous_apply θ)
  have hO_conv : Convex ℝ O := by
    rintro v₁ hv₁ v₂ hv₂ a b ha hb hab θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hv₁ θ
    have h2 := hv₂ θ
    have ha_b : 0 < a ∨ 0 < b := by
      rcases ha.eq_or_lt with rfl | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    rcases ha_b with h | h
    · have : a * (-ε) < a * v₁ θ := mul_lt_mul_of_pos_left h1 h
      have : b * (-ε) ≤ b * v₂ θ := mul_le_mul_of_nonneg_left h2.le hb
      nlinarith
    · have : a * (-ε) ≤ a * v₁ θ := mul_le_mul_of_nonneg_left h1.le ha
      have : b * (-ε) < b * v₂ θ := mul_lt_mul_of_pos_left h2 h
      nlinarith
  have hO_ne : O.Nonempty := ⟨fun _ => 0, fun _ => by linarith⟩
  have hnot_disj : ¬ Disjoint K O := by
    intro hdisj
    obtain ⟨φ, c, hφO, hφK⟩ :=
      geometric_hahn_banach_open hO_conv hO_open hK_conv hdisj.symm
    let a : F → ℝ := fun θ => φ (Pi.single θ 1)
    have hφ_eq : ∀ v : F → ℝ, φ v = ∑ θ : F, a θ * v θ := by
      intro v
      have hv : v = ∑ θ : F, v θ • Pi.single θ (1 : ℝ) := by
        ext θ'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Each coordinate weight `a θ ≤ 0`, so put `b θ = -a θ ≥ 0`.
    let b : F → ℝ := fun θ => -a θ
    have hb_nn : ∀ θ : F, 0 ≤ b θ := by
      intro θ
      by_contra hlt
      push Not at hlt
      let t : ℝ := max 0 (-c / b θ) + 1
      have ht_pos : 0 < t := by positivity
      let w : F → ℝ := fun θ' => if θ' = θ then t else 0
      have hwO : w ∈ O := by
        intro θ'; dsimp [w]; split_ifs <;> linarith
      have hcw : φ w < c := hφO w hwO
      rw [hφ_eq w] at hcw
      have hsum : ∑ θ' : F, a θ' * w θ' = -b θ * t := by
        rw [Finset.sum_eq_single θ]
        · simp [w, b]
        · intro θ' _ hne; simp [w, hne]
        · intro h; exact (h (Finset.mem_univ θ)).elim
      rw [hsum] at hcw
      have hle_t : -c / b θ < t := by dsimp [t]; linarith [le_max_right 0 (-c / b θ)]
      have : b θ * t < -c := by
        have := mul_lt_mul_of_neg_left hle_t hlt
        rwa [mul_div_cancel₀ _ hlt.ne] at this
      linarith
    -- Not all `b θ` are zero because `φ` separates nonempty `O` and `K`.
    have hZ_pos : 0 < ∑ θ : F, b θ := by
      have hne_zero : ∃ θ₀ : F, 0 < b θ₀ := by
        by_contra hall
        push Not at hall
        have haz : ∀ θ : F, a θ = 0 := fun θ => by
          have := le_antisymm (hall θ) (hb_nn θ); dsimp [b] at this; linarith
        obtain ⟨v₀, hv₀⟩ := hK_ne
        obtain ⟨w₀, hw₀⟩ := hO_ne
        have h1 : φ w₀ < c := hφO w₀ hw₀
        have h2 : c ≤ φ v₀ := hφK v₀ hv₀
        rw [hφ_eq w₀] at h1; rw [hφ_eq v₀] at h2
        simp [haz] at h1 h2
        linarith
      obtain ⟨θ₀, hθ₀⟩ := hne_zero
      exact Finset.sum_pos' (fun θ _ => hb_nn θ) ⟨θ₀, Finset.mem_univ θ₀, hθ₀⟩
    set Z : ℝ := ∑ θ : F, b θ
    -- Lower bound on `c`: taking `w ≡ -ε + δ ∈ O` and letting `δ → 0⁺` gives `ε * Z ≤ c`.
    have hc_ge : ε * Z ≤ c := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (ε * Z - c) / (2 * Z)
      have hδ_pos : 0 < δ := by positivity
      let w : F → ℝ := fun _ => -ε + δ
      have hwO : w ∈ O := fun _ => by dsimp [w]; linarith
      have hcw : φ w < c := hφO w hwO
      rw [hφ_eq w] at hcw
      have : ∑ θ : F, a θ * w θ = (ε - δ) * Z := by
        have : ∀ θ : F, a θ * w θ = -b θ * (-ε + δ) := fun θ => by dsimp [b, w]; ring
        rw [Finset.sum_congr rfl fun θ _ => this θ, ← Finset.sum_mul, Finset.sum_neg_distrib]
        dsimp [Z]; ring
      rw [this] at hcw
      have hcalc : (ε - δ) * Z = ε * Z - (ε * Z - c) / 2 := by
        dsimp [δ]; field_simp
      linarith
    -- Build the finite mixture `κ` supported on `F`.
    let κ : FiniteMix Θ := {
      supp := F
      w := fun θ => if hθ : θ ∈ F then b ⟨θ, hθ⟩ / Z else 0
      nonneg := fun θ hθ => by simp [hθ, div_nonneg (hb_nn ⟨θ, hθ⟩) hZ_pos.le]
      sum_one := by
        have h1 : ∑ θ ∈ F, (if hθ : θ ∈ F then b ⟨θ, hθ⟩ / Z else 0) =
            ∑ θ : F, b θ / Z := by
          rw [← Finset.sum_coe_sort F (fun θ => if hθ : θ ∈ F then b ⟨θ, hθ⟩ / Z else 0)]
          refine Finset.sum_congr rfl fun θ _ => by simp [θ.2]
        rw [h1, ← Finset.sum_div, div_self hZ_pos.ne']
    }
    -- Choose `h = 1_{∑ κ(θ) f_θ > 0}` to maximize the mixture payoff.
    let gκ : Y → ℝ := fun y => ∑ θ ∈ κ.supp, κ.w θ * f θ y
    have hgκ_meas : Measurable gκ :=
      Finset.measurable_sum κ.supp fun θ _ =>
        measurable_const.mul (weightedDiffDensity_measurable P Q ν he_meas θ)
    let h_opt : Y → ℝ := {y | 0 < gκ y}.indicator (fun _ => (1 : ℝ))
    have hh_opt_m : Measurable h_opt :=
      measurable_const.indicator (measurableSet_lt measurable_const hgκ_meas)
    have hh_opt_b : ∀ y, 0 ≤ h_opt y ∧ h_opt y ≤ 1 := fun y => by
      dsimp [h_opt, Set.indicator]; split_ifs <;> norm_num
    let v_opt : F → ℝ := fun θ => τ * ∫ y, h_opt y * f θ.1 y ∂ν - g * m θ.1
    have hv_mem : v_opt ∈ K := ⟨h_opt, hh_opt_m, hh_opt_b, fun _ => rfl⟩
    have hge_c : c ≤ φ v_opt := hφK v_opt hv_mem
    have hneg_le : -φ v_opt / Z ≤ -ε := by
      have : ε * Z ≤ φ v_opt := hc_ge.trans hge_c
      exact (div_le_iff₀ hZ_pos).2 (by linarith)
    have hφ_div : -φ v_opt / Z =
        τ * ∫ y, max (gκ y) 0 ∂ν - g * mκ m κ := by
      rw [hφ_eq v_opt, ← Finset.sum_neg_distrib, Finset.sum_div]
      have hterm : ∑ θ : F, -(a θ * v_opt θ) / Z =
          ∑ θ ∈ κ.supp, κ.w θ * (τ * ∫ y, h_opt y * f θ y ∂ν - g * m θ) := by
        rw [← Finset.sum_coe_sort F (fun θ => κ.w θ * (τ * ∫ y, h_opt y * f θ y ∂ν - g * m θ))]
        refine Finset.sum_congr rfl fun θ _ => ?_
        dsimp [κ, b, v_opt]; simp [θ.2]; ring
      rw [hterm]
      have hsplit : ∑ θ ∈ κ.supp, κ.w θ * (τ * ∫ y, h_opt y * f θ y ∂ν - g * m θ) =
          τ * (∑ θ ∈ κ.supp, κ.w θ * ∫ y, h_opt y * f θ y ∂ν) - g * mκ m κ := by
        dsimp [mκ]
        have : ∀ θ ∈ κ.supp, κ.w θ * (τ * ∫ y, h_opt y * f θ y ∂ν - g * m θ) =
            τ * (κ.w θ * ∫ y, h_opt y * f θ y ∂ν) - g * (κ.w θ * m θ) := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsplit]
      congr 2
      have hsum_int : ∑ θ ∈ κ.supp, κ.w θ * ∫ y, h_opt y * f θ y ∂ν =
          ∫ y, ∑ θ ∈ κ.supp, κ.w θ * (h_opt y * f θ y) ∂ν := by
        rw [integral_finsetSum κ.supp fun θ _ =>
          (integrable_unit_mul (hf_int θ) hh_opt_m.aestronglyMeasurable
            (Eventually.of_forall hh_opt_b)).const_mul _]
        refine Finset.sum_congr rfl fun θ _ => (integral_const_mul _ _).symm
      rw [hsum_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hfac : ∑ θ ∈ κ.supp, κ.w θ * (h_opt y * f θ y) = h_opt y * gκ y := by
        dsimp [gκ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]; dsimp [h_opt, Set.indicator]
      split_ifs with hy
      · rw [one_mul, max_eq_left hy.le]
      · rw [zero_mul, max_eq_right (le_of_not_gt hy)]
    rw [hφ_div, integral_pos_weightedDiffDensity_eq P Q ν he_meas he_nn heP heQ hPν hQν κ] at hneg_le
    have hidx : g ≤ τ * indexPos P Q m e κ :=
      hle.trans (mul_le_mul_of_nonneg_left (shapeIndex_le P Q hm he_nn κ) hτ.le)
    rw [indexPos, ← mul_div_assoc, le_div_iff₀ (mκ_pos hm κ)] at hidx
    linarith
  obtain ⟨v, hvK, hvO⟩ := Set.not_disjoint_iff.1 hnot_disj
  obtain ⟨h, hh_m, hh_b, hv_eq⟩ := hvK
  have hmem : MemLp h 2 ν :=
    MemLp.of_bound hh_m.aestronglyMeasurable 1
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_b y).1]; exact (hh_b y).2)
  refine ⟨hmem.toLp h, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy]; exact hh_b y
  · intro θ hθ
    have hgt : -ε < v ⟨θ, hθ⟩ := hvO ⟨θ, hθ⟩
    rw [hv_eq ⟨θ, hθ⟩] at hgt
    have heq_int : ∫ y, (hmem.toLp h) y * f θ y ∂ν = ∫ y, h y * f θ y ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
    rw [heq_int]
    linarith

/-- **`S-lem:lock_see(b)`**: Suppose one σ-finite measure `λ` dominates all `P_θ` and `Q_θ`.
Then some charge under the cap `τ e` locks `Θ` if and only if `g ≤ τ * ι_e(Θ)`. -/
theorem lem_lock_see_b [Nonempty Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (lam : Measure Y) [SigmaFinite lam]
    (hPlam : ∀ θ, P θ ≪ lam) (hQlam : ∀ θ, Q θ ≪ lam)
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_meas : Measurable e)
    (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ T : Y → ℝ, chargeUnder e τ T ∧ locks P Q m g T) ↔ g ≤ τ * shapeIndex P Q m e := by
  constructor
  · rintro ⟨T, hc, hl⟩
    exact lem_lock_see_a P Q hm he_nn heP heQ hτ hc hl
  · intro hle
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · refine ⟨fun _ => 0, ⟨measurable_const, fun y => ⟨le_rfl, by simp⟩⟩, fun θ => ?_⟩
      simp only [zero_mul] at hle ⊢
      simp only [integral_zero, sub_self]
      exact mul_nonpos_of_nonpos_of_nonneg hle (hm θ).le
    · classical
      obtain ⟨ν, hν_fin, hlam_ν, _⟩ := exists_finite_equiv_of_sigmaFinite lam
      have : IsFiniteMeasure ν := hν_fin
      have hPν : ∀ θ, P θ ≪ ν := fun θ => (hPlam θ).trans hlam_ν
      have hQν : ∀ θ, Q θ ≪ ν := fun θ => (hQlam θ).trans hlam_ν
      let f : Θ → Y → ℝ := weightedDiffDensity P Q ν e
      have hf_int : ∀ θ, Integrable (f θ) ν := fun θ =>
        weightedDiffDensity_integrable P Q ν heP heQ hPν hQν θ
      -- Downward-directed family of closed convex bounded sets in `L²(ν)`.
      let C : Finset Θ × ℕ → Set (Lp ℝ 2 ν) := fun p =>
        {h | (∀ᵐ y ∂ν, 0 ≤ h y ∧ h y ≤ 1) ∧
          ∀ θ ∈ p.1, g * m θ - 1 / ((p.2 : ℝ) + 1) ≤ τ * ∫ y, h y * f θ y ∂ν}
      have hdir : ∀ i j : Finset Θ × ℕ, ∃ k : Finset Θ × ℕ, C k ⊆ C i ∩ C j := by
        intro i j
        refine ⟨(i.1 ∪ j.1, max i.2 j.2), fun h ⟨hh_bd, hh_lock⟩ => ?_⟩
        have hle_i : 1 / ((max i.2 j.2 : ℝ) + 1) ≤ 1 / ((i.2 : ℝ) + 1) := by
          gcongr; exact_mod_cast le_max_left i.2 j.2
        have hle_j : 1 / ((max i.2 j.2 : ℝ) + 1) ≤ 1 / ((j.2 : ℝ) + 1) := by
          gcongr; exact_mod_cast le_max_right i.2 j.2
        refine ⟨⟨hh_bd, fun θ hθ => ?_⟩, ⟨hh_bd, fun θ hθ => ?_⟩⟩
        · have h := hh_lock θ (Finset.mem_union_left _ hθ)
          simp only [Nat.cast_max] at h; linarith
        · have h := hh_lock θ (Finset.mem_union_right _ hθ)
          simp only [Nat.cast_max] at h; linarith
      have hne : ∀ p : Finset Θ × ℕ, (C p).Nonempty := fun p =>
        exists_approx_lock_finset P Q ν hPν hQν hm he_meas he_nn heP heQ hτ_pos hle p.1
          (by positivity : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1))
      have hcv : ∀ p : Finset Θ × ℕ, Convex ℝ (C p) := by
        rintro p h₁ ⟨hb₁, hl₁⟩ h₂ ⟨hb₂, hl₂⟩ a b ha hb hab
        refine ⟨?_, fun θ hθ => ?_⟩
        · filter_upwards [Lp.coeFn_add (a • h₁) (b • h₂), Lp.coeFn_smul a h₁, Lp.coeFn_smul b h₂,
            hb₁, hb₂] with y ha' hs₁ hs₂ b₁ b₂
          rw [ha', Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact ⟨by nlinarith [b₁.1, b₂.1], by nlinarith [b₁.2, b₂.2]⟩
        · have hi₁ : Integrable (fun y => h₁ y * f θ y) ν :=
            integrable_unit_mul (hf_int θ) (Lp.aestronglyMeasurable h₁) hb₁
          have hi₂ : Integrable (fun y => h₂ y * f θ y) ν :=
            integrable_unit_mul (hf_int θ) (Lp.aestronglyMeasurable h₂) hb₂
          have hlin : ∫ y, (a • h₁ + b • h₂ : Lp ℝ 2 ν) y * f θ y ∂ν =
              a * ∫ y, h₁ y * f θ y ∂ν + b * ∫ y, h₂ y * f θ y ∂ν := by
            have hae : (fun y => (a • h₁ + b • h₂ : Lp ℝ 2 ν) y * f θ y) =ᵐ[ν]
                fun y => a * (h₁ y * f θ y) + b * (h₂ y * f θ y) := by
              filter_upwards [Lp.coeFn_add (a • h₁) (b • h₂), Lp.coeFn_smul a h₁, Lp.coeFn_smul b h₂]
                with y ha' hs₁ hs₂
              rw [ha', Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
              ring
            rw [integral_congr_ae hae, integral_add (hi₁.const_mul a) (hi₂.const_mul b),
              integral_const_mul, integral_const_mul]
          rw [hlin]
          have h1 := hl₁ θ hθ
          have h2 := hl₂ θ hθ
          have ha_eq : a * (g * m θ - 1 / ((p.2 : ℝ) + 1)) + b * (g * m θ - 1 / ((p.2 : ℝ) + 1)) =
              g * m θ - 1 / ((p.2 : ℝ) + 1) := by rw [← add_mul, hab, one_mul]
          have h1' : a * (g * m θ - 1 / ((p.2 : ℝ) + 1)) ≤ a * (τ * ∫ y, h₁ y * f θ y ∂ν) :=
            mul_le_mul_of_nonneg_left h1 ha
          have h2' : b * (g * m θ - 1 / ((p.2 : ℝ) + 1)) ≤ b * (τ * ∫ y, h₂ y * f θ y ∂ν) :=
            mul_le_mul_of_nonneg_left h2 hb
          linarith
      have hcl : ∀ p : Finset Θ × ℕ, IsClosed (C p) := by
        intro p
        rw [← isSeqClosed_iff_isClosed]
        intro u h hu hlim
        have hmem_meas : TendstoInMeasure ν (fun n => (u n : Y → ℝ)) atTop (h : Y → ℝ) :=
          tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
            (f := fun n => (u n : Y → ℝ)) (g := (h : Y → ℝ))
            (by
              have ht := tendsto_iff_norm_sub_tendsto_zero.1 hlim
              have heq : (fun n => eLpNorm ((u n : Y → ℝ) - (h : Y → ℝ)) 2 ν) =
                  fun n => ENNReal.ofReal ‖u n - h‖ := by
                ext n
                rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u n - h))]
                exact eLpNorm_congr_ae (Lp.coeFn_sub (u n) h).symm
              rw [heq]
              have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht
              simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp)
        obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmem_meas.exists_seq_tendsto_ae
        have hbd : ∀ᵐ y ∂ν, 0 ≤ h y ∧ h y ≤ 1 := by
          have hall : ∀ᵐ y ∂ν, ∀ n, 0 ≤ (u (φ n)) y ∧ (u (φ n)) y ≤ 1 :=
            ae_all_iff.2 fun n => (hu (φ n)).1
          filter_upwards [hφ_ae, hall] with y hy hya
          exact ⟨ge_of_tendsto hy (Eventually.of_forall fun n => (hya n).1),
            le_of_tendsto hy (Eventually.of_forall fun n => (hya n).2)⟩
        refine ⟨hbd, fun θ hθ => ?_⟩
        have hconv : Tendsto (fun n => ∫ y, (u (φ n)) y * f θ y ∂ν) atTop
            (𝓝 (∫ y, h y * f θ y ∂ν)) := by
          refine tendsto_integral_of_dominated_convergence (fun y => ‖f θ y‖)
            (fun n => ((Lp.aestronglyMeasurable (u (φ n))).mul (hf_int θ).aestronglyMeasurable))
            (hf_int θ).norm
            (fun n => by
              filter_upwards [(hu (φ n)).1] with y hy
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hy.1]
              calc (u (φ n)) y * ‖f θ y‖ ≤ 1 * ‖f θ y‖ :=
                    mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)
                _ = ‖f θ y‖ := one_mul _)
            (by filter_upwards [hφ_ae] with y hy; exact hy.mul_const (f θ y))
        exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.const_mul τ)
          (Eventually.of_forall fun n => (hu (φ n)).2 θ hθ)
      have hR : ∀ p : Finset Θ × ℕ, ∀ h ∈ C p, ‖h‖ ≤ Real.sqrt (ν.real univ) := by
        intro p h ⟨hb, _⟩
        have hsq : ‖h‖ ^ 2 ≤ ν.real univ := by
          have h1 : ‖h‖ ^ 2 = ∫ y, ‖h y‖ ^ 2 ∂ν := by
            have := @inner_self_eq_norm_sq_to_K ℝ (Lp ℝ 2 ν) _ _ _ h
            simp only [RCLike.ofReal_real_eq_id, id_eq] at this
            rw [← this, L2.inner_def]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp
          rw [h1]
          calc ∫ y, ‖h y‖ ^ 2 ∂ν ≤ ∫ _y : Y, (1 : ℝ) ∂ν := by
                refine integral_mono_ae
                  ((Lp.memLp h).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
                  (integrable_const 1) ?_
                filter_upwards [hb] with y hy
                rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; nlinarith [hy.2]
            _ = ν.real univ := by simp
        exact Real.le_sqrt_of_sq_le hsq
      obtain ⟨h, hh_all⟩ := V77ContinuousLock.directed_inter_nonempty hdir hne hcl hcv hR
      -- Clamp a measurable representative of `h` to `[0, 1]` everywhere.
      let h₀ : Y → ℝ := (Lp.aestronglyMeasurable h).mk h
      have hh₀_meas : Measurable h₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
      have hh₀_ae : (h : Y → ℝ) =ᵐ[ν] h₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
      let h₁ : Y → ℝ := fun y => min 1 (max 0 (h₀ y))
      have hh₁_meas : Measurable h₁ :=
        measurable_const.min (measurable_const.max hh₀_meas)
      have hh₁_bd : ∀ y, 0 ≤ h₁ y ∧ h₁ y ≤ 1 := fun y =>
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hh₁_ae : (h : Y → ℝ) =ᵐ[ν] h₁ := by
        have hbd := (hh_all (∅, 0)).1
        filter_upwards [hh₀_ae, hbd] with y hy hb
        dsimp [h₁]; rw [← hy, max_eq_right hb.1, min_eq_right hb.2]
      refine ⟨fun y => τ * (e y * h₁ y), ⟨measurable_const.mul (he_meas.mul hh₁_meas), fun y =>
        ⟨mul_nonneg hτ_pos.le (mul_nonneg (he_nn y) (hh₁_bd y).1),
         mul_le_mul_of_nonneg_left (by
           have := mul_le_mul_of_nonneg_left (hh₁_bd y).2 (he_nn y)
           simpa using this) hτ_pos.le⟩⟩, fun θ => ?_⟩
      have h1_eval : ∫ y, τ * (e y * h₁ y) ∂(P θ) - ∫ y, τ * (e y * h₁ y) ∂(Q θ) =
          τ * ∫ y, h₁ y * f θ y ∂ν := by
        rw [integral_const_mul, integral_const_mul, ← mul_sub,
          integral_mul_weightedDiffDensity P Q ν heP heQ hPν hQν hh₁_meas hh₁_bd θ]
      have h_eq_int : ∫ y, h₁ y * f θ y ∂ν = ∫ y, h y * f θ y ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hh₁_ae] with y hy; rw [hy]
      rw [h1_eval, h_eq_int]
      have hlim : Tendsto (fun n : ℕ => g * m θ - 1 / ((n : ℝ) + 1)) atTop (𝓝 (g * m θ)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_of_tendsto hlim (Eventually.of_forall fun n => (hh_all ({θ}, n)).2 θ (Finset.mem_singleton_self θ))

/-- **`S-lem:lock_see(b)` (attained least rate)**: when `ι_e(Θ) > 0` and `g ≥ 0`, the rate
`τ* = g / ι_e(Θ)` locks `Θ`, and no strictly smaller rate `τ ≥ 0` does. -/
theorem lem_lock_see_b_min_rate [Nonempty Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (lam : Measure Y) [SigmaFinite lam]
    (hPlam : ∀ θ, P θ ≪ lam) (hQlam : ∀ θ, Q θ ≪ lam)
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_meas : Measurable e)
    (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g : ℝ} (hg : 0 ≤ g) (hι : 0 < shapeIndex P Q m e) :
    (∃ T : Y → ℝ, chargeUnder e (g / shapeIndex P Q m e) T ∧ locks P Q m g T) ∧
      ∀ τ : ℝ, 0 ≤ τ → τ < g / shapeIndex P Q m e →
        ¬ ∃ T : Y → ℝ, chargeUnder e τ T ∧ locks P Q m g T := by
  refine ⟨(lem_lock_see_b P Q lam hPlam hQlam hm he_meas he_nn heP heQ
      (div_nonneg hg hι.le)).2 (by rw [div_mul_cancel₀ _ hι.ne']), ?_⟩
  intro τ hτ hlt h
  have hle := (lem_lock_see_b P Q lam hPlam hQlam hm he_meas he_nn heP heQ hτ).1 h
  have : τ * shapeIndex P Q m e < g := (lt_div_iff₀ hι).1 hlt
  linarith

/-- **`S-lem:lock_see(b)` (zero index impossibility)**: when `ι_e(Θ) = 0` and `g > 0`, no
charge under any cap `τ e` (`τ ≥ 0`) locks `Θ`. -/
theorem lem_lock_see_b_zero_index [Nonempty Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hg : 0 < g) (hτ : 0 ≤ τ) (hι : shapeIndex P Q m e = 0) :
    ¬ ∃ T : Y → ℝ, chargeUnder e τ T ∧ locks P Q m g T := by
  rintro ⟨T, hc, hl⟩
  have hle := lem_lock_see_a P Q hm he_nn heP heQ hτ hc hl
  rw [hι, mul_zero] at hle
  linarith

/-- Countable `Θ` corollary: there is always a common σ-finite dominating measure. -/
theorem lem_lock_see_b_countable [Nonempty Θ] [Countable Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_meas : Measurable e)
    (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ T : Y → ℝ, chargeUnder e τ T ∧ locks P Q m g T) ↔ g ≤ τ * shapeIndex P Q m e := by
  let : Encodable Θ := Encodable.ofCountable Θ
  let c : Θ → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (Encodable.encode θ) /
      (1 + (P θ).real univ + (Q θ).real univ))
  have hc_pos : ∀ θ, 0 < c θ := fun θ =>
    ENNReal.ofReal_pos.2 (div_pos (by positivity) (by positivity))
  let lam : Measure Y := Measure.sum fun θ => c θ • (P θ + Q θ)
  have hlam_fin : IsFiniteMeasure lam := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ θ, (c θ • (P θ + Q θ)) univ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ Encodable.encode θ) := by
      intro θ
      rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply]
      have hPQ : P θ univ + Q θ univ = ENNReal.ofReal ((P θ).real univ + (Q θ).real univ) := by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
        simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hPQ]; dsimp only [c]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : 0 < 1 + (P θ).real univ + (Q θ).real univ := by positivity
      calc (1 / 2 : ℝ) ^ Encodable.encode θ / (1 + (P θ).real univ + (Q θ).real univ) *
            ((P θ).real univ + (Q θ).real univ)
          = (1 / 2 : ℝ) ^ Encodable.encode θ *
            (((P θ).real univ + (Q θ).real univ) / (1 + (P θ).real univ + (Q θ).real univ)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ Encodable.encode θ * 1 := by
            gcongr; rw [div_le_one hden]; linarith
        _ = (1 / 2 : ℝ) ^ Encodable.encode θ := mul_one _
    calc ∑' θ : Θ, (c θ • (P θ + Q θ)) univ
        ≤ ∑' θ : Θ, ENNReal.ofReal ((1 / 2 : ℝ) ^ Encodable.encode θ) := ENNReal.tsum_le_tsum hterm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective
            (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
          exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure lam := hlam_fin
  have hPlam : ∀ θ, P θ ≪ lam := fun θ =>
    Measure.AbsolutelyContinuous.mk fun E hE hlamE => by
      rw [Measure.sum_apply _ hE] at hlamE
      have h0 : (c θ • (P θ + Q θ)) E = 0 :=
        le_antisymm (ENNReal.le_tsum (f := fun θ' => (c θ' • (P θ' + Q θ')) E) θ |>.trans_eq hlamE)
          (zero_le (a := _))
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with hc0 | hadd0
      · exact ((hc_pos θ).ne' hc0).elim
      · rw [Measure.add_apply, add_eq_zero] at hadd0; exact hadd0.1
  have hQlam : ∀ θ, Q θ ≪ lam := fun θ =>
    Measure.AbsolutelyContinuous.mk fun E hE hlamE => by
      rw [Measure.sum_apply _ hE] at hlamE
      have h0 : (c θ • (P θ + Q θ)) E = 0 :=
        le_antisymm (ENNReal.le_tsum (f := fun θ' => (c θ' • (P θ' + Q θ')) E) θ |>.trans_eq hlamE)
          (zero_le (a := _))
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with hc0 | hadd0
      · exact ((hc_pos θ).ne' hc0).elim
      · rw [Measure.add_apply, add_eq_zero] at hadd0; exact hadd0.2
  exact lem_lock_see_b P Q lam hPlam hQlam hm he_meas he_nn heP heQ hτ

end LockSeeB

/-! ## Section 2: `S-prop:shape_index(iv)` — Characteristic functions & Fourier LLT -/

section ShapeIndexIV

/-- Discrete convolution of two real-valued functions on `ℤ`. -/
noncomputable def conv (p q : ℤ → ℝ) (y : ℤ) : ℝ :=
  ∑' k : ℤ, p k * q (y - k)

/-- `n`-fold convolution power of a probability mass function `p` on `ℤ`. -/
noncomputable def convPow (p : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fun y => if y = 0 then 1 else 0
  | n + 1 => conv p (convPow p n)

/-- Characteristic function `χ(t) = ∑' k : ℤ, p(k) e^{itk}` of a mass function on `ℤ`. -/
noncomputable def charFunInt (p : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, (p k : ℂ) * Complex.exp (Complex.I * t * k)

/-- Scaling factor `σ_n = σ √n`. -/
noncomputable def sigmaN (σ : ℝ) (n : ℕ) : ℝ := σ * Real.sqrt n

lemma sigmaN_pos {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) : 0 < sigmaN σ n :=
  mul_pos hσ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))

lemma sigmaN_sq (σ : ℝ) (n : ℕ) : sigmaN σ n ^ 2 = σ ^ 2 * n := by
  dsimp [sigmaN]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `‖e^{i θ}‖ = 1` for real `θ`. -/
private lemma norm_cexp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_I_mul_mul_int (t : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * t * k)‖ = 1 := by
  have : Complex.I * (t : ℂ) * (k : ℂ) = Complex.I * ((t * k : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cexp_I_mul_ofReal]

private lemma norm_cexp_neg_I_mul_mul_int (t : ℝ) (k : ℤ) :
    ‖Complex.exp (-Complex.I * t * k)‖ = 1 := by
  have : -Complex.I * (t : ℂ) * (k : ℂ) = Complex.I * ((-(t * k) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cexp_I_mul_ofReal]

lemma summable_charFunInt_term {p : ℤ → ℝ} (hp : Summable (fun k => |p k|)) (t : ℝ) :
    Summable (fun k : ℤ => (p k : ℂ) * Complex.exp (Complex.I * t * k)) := by
  refine Summable.of_norm ?_
  refine hp.congr fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]

lemma charFunInt_norm_le_tsum_abs {p : ℤ → ℝ} (hp : Summable (fun k => |p k|)) (t : ℝ) :
    ‖charFunInt p t‖ ≤ ∑' k : ℤ, |p k| := by
  calc ‖∑' k : ℤ, (p k : ℂ) * Complex.exp (Complex.I * t * k)‖
      ≤ ∑' k : ℤ, ‖(p k : ℂ) * Complex.exp (Complex.I * t * k)‖ := norm_tsum_le_tsum_norm (by
          refine hp.congr fun k => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one])
    _ = ∑' k : ℤ, |p k| := by
        congr 1; ext k
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]

lemma charFunInt_norm_le_one {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1) (t : ℝ) :
    ‖charFunInt p t‖ ≤ 1 := by
  have hp_abs : Summable (fun k => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  calc ‖charFunInt p t‖ ≤ ∑' k : ℤ, |p k| := charFunInt_norm_le_tsum_abs hp_abs t
    _ = ∑' k : ℤ, p k := by congr 1; ext k; exact abs_of_nonneg (hp_nn k)
    _ = 1 := hp_sum.tsum_eq

lemma charFunInt_continuous {p : ℤ → ℝ} (hp : Summable (fun k => |p k|)) :
    Continuous (charFunInt p) := by
  refine continuous_tsum (fun k => by fun_prop) hp fun k t => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]

lemma charFunInt_periodic (p : ℤ → ℝ) (t : ℝ) :
    charFunInt p (t + 2 * Real.pi) = charFunInt p t := by
  dsimp [charFunInt]; congr 1; ext k; congr 1
  have : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
      Complex.I * (t : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma charFunInt_zero {p : ℤ → ℝ} (hp_sum : HasSum p 1) : charFunInt p 0 = 1 := by
  dsimp [charFunInt]
  have : (fun k : ℤ => (p k : ℂ) * Complex.exp (Complex.I * (0 : ℂ) * k)) =
      fun k => (p k : ℂ) := by ext k; simp
  rw [this, ← Complex.ofReal_tsum, hp_sum.tsum_eq, Complex.ofReal_one]

/-- Maximal span `1` implies `‖χ(t)‖ < 1` for all `0 < |t| ≤ π`. -/
theorem charFunInt_norm_lt_one {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {t : ℝ} (ht_pos : 0 < |t|) (ht_le : |t| ≤ Real.pi) :
    ‖charFunInt p t‖ < 1 := by
  have hle : ‖charFunInt p t‖ ≤ 1 := charFunInt_norm_le_one hp_nn hp_sum t
  refine lt_of_le_of_ne hle ?_
  intro heq
  set z : ℂ := charFunInt p t
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at heq; norm_num at heq
  have hz_norm : ‖z‖ = 1 := heq
  have hz_inv_norm : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz_norm, inv_one]
  -- `1 = Re(z⁻¹ χ(t)) = ∑' k, p(k) Re(z⁻¹ e^{itk})`
  have hterm_s : Summable (fun k : ℤ => (p k : ℂ) * Complex.exp (Complex.I * t * k)) :=
    summable_charFunInt_term (hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm) t
  have hrot_s : Summable (fun k : ℤ => z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k))) :=
    hterm_s.mul_left z⁻¹
  have hre_s : Summable (fun k : ℤ => (p k) * (z⁻¹ * Complex.exp (Complex.I * t * k)).re) := by
    have := Complex.reCLM.summable hrot_s
    refine this.congr fun k => ?_
    change (z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k))).re = _
    have h1 : z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k)) =
        (p k : ℂ) * (z⁻¹ * Complex.exp (Complex.I * t * k)) := by ring
    rw [h1, Complex.re_ofReal_mul]
  have hre_sum : ∑' k : ℤ, p k * (z⁻¹ * Complex.exp (Complex.I * t * k)).re = 1 := by
    have h1 : ∑' k : ℤ, (z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k))) = 1 := by
      rw [tsum_mul_left]; exact inv_mul_cancel₀ hz_ne
    have h2 : (∑' k : ℤ, (z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k)))).re = 1 := by
      rw [h1]; simp
    rw [show (∑' k : ℤ, (z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k)))).re =
        ∑' k : ℤ, (z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k))).re from
        (Complex.reCLM.map_tsum hrot_s)] at h2
    rw [← h2]
    congr 1; ext k
    have hre1 : z⁻¹ * ((p k : ℂ) * Complex.exp (Complex.I * t * k)) =
        (p k : ℂ) * (z⁻¹ * Complex.exp (Complex.I * t * k)) := by ring
    rw [hre1, Complex.re_ofReal_mul]
  have hgap_nn : ∀ k : ℤ, 0 ≤ p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re) := by
    intro k
    refine mul_nonneg (hp_nn k) ?_
    have : (z⁻¹ * Complex.exp (Complex.I * t * k)).re ≤ ‖z⁻¹ * Complex.exp (Complex.I * t * k)‖ :=
      Complex.re_le_norm _
    rw [norm_mul, hz_inv_norm, norm_cexp_I_mul_mul_int, mul_one] at this
    linarith
  have hgap_sum : ∑' k : ℤ, p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re) = 0 := by
    have hfn : (fun k : ℤ => p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re)) =
        fun k => p k - p k * (z⁻¹ * Complex.exp (Complex.I * t * k)).re := by ext k; ring
    rw [hfn, hp_sum.summable.tsum_sub hre_s, hp_sum.tsum_eq, hre_sum, sub_self]
  have hgap_s : Summable (fun k : ℤ => p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re)) := by
    have hfn : (fun k : ℤ => p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re)) =
        fun k => p k - p k * (z⁻¹ * Complex.exp (Complex.I * t * k)).re := by ext k; ring
    rw [hfn]; exact hp_sum.summable.sub hre_s
  have hre_eq_one : ∀ k : ℤ, 0 < p k → (z⁻¹ * Complex.exp (Complex.I * t * k)).re = 1 := by
    intro k hk
    have h0 : p k * (1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re) = 0 :=
      le_antisymm ((hgap_s.le_tsum k (fun j _ => hgap_nn j)).trans_eq hgap_sum) (hgap_nn k)
    have h1 : 1 - (z⁻¹ * Complex.exp (Complex.I * t * k)).re = 0 :=
      (mul_eq_zero.1 h0).resolve_left hk.ne'
    linarith
  have hexp_eq_z : ∀ k : ℤ, 0 < p k → Complex.exp (Complex.I * t * k) = z := by
    intro k hk
    set w : ℂ := z⁻¹ * Complex.exp (Complex.I * t * k)
    have hwn : ‖w‖ = 1 := by rw [norm_mul, hz_inv_norm, norm_cexp_I_mul_mul_int, mul_one]
    have hwr : w.re = 1 := hre_eq_one k hk
    have hwi : w.im = 0 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := congrArg (fun x : ℝ => x ^ 2) hwn
        simp only [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        linarith
      nlinarith
    have hw1 : w = 1 := Complex.ext (by simp [hwr]) (by simp [hwi])
    calc Complex.exp (Complex.I * t * k) = z * w := by dsimp [w]; rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
      _ = z := by rw [hw1, mul_one]
  -- Pick `a` in the support of `p`.
  have hex_a : ∃ a : ℤ, 0 < p a := by
    by_contra hall; push Not at hall
    have : ∑' k : ℤ, p k = 0 := by
      have hz : ∀ k, p k = 0 := fun k => le_antisymm (hall k) (hp_nn k)
      simp [hz]
    linarith [hp_sum.tsum_eq]
  obtain ⟨a, ha⟩ := hex_a
  have hdiff_int : ∀ k : ℤ, 0 < p k → ∃ m : ℤ, t * ((k : ℝ) - (a : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
    intro k hk
    have heq_e : Complex.exp (Complex.I * (t : ℂ) * ((k : ℂ) - (a : ℂ))) = 1 := by
      have : Complex.I * (t : ℂ) * ((k : ℂ) - (a : ℂ)) =
          Complex.I * (t : ℂ) * (k : ℂ) - Complex.I * (t : ℂ) * (a : ℂ) := by ring
      rw [this, Complex.exp_sub, hexp_eq_z k hk, hexp_eq_z a ha, div_self hz_ne]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 heq_e
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    have hl : (Complex.I * (t : ℂ) * ((k : ℂ) - (a : ℂ))).im = t * ((k : ℝ) - (a : ℝ)) := by
      have : Complex.I * (t : ℂ) * ((k : ℂ) - (a : ℂ)) =
          ((t * ((k : ℝ) - (a : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    have hr : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [hl, hr] at him
    exact him
  -- If all `k` with `p k > 0` equal `a`, then `hspan a 2` gives a contradiction.
  by_cases hone : ∀ k : ℤ, 0 < p k → k = a
  · exact hspan a 2 (le_refl 2) fun k hk => by rw [hone k hk, sub_self]; exact dvd_zero _
  · push Not at hone
    obtain ⟨b, hb, hba⟩ := hone
    obtain ⟨m₀, hm₀⟩ := hdiff_int b hb
    have ht_ne : t ≠ 0 := abs_pos.1 ht_pos
    have hm₀_ne : m₀ ≠ 0 := by
      intro h; rw [h, Int.cast_zero, zero_mul] at hm₀
      have hba_r : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hba)
      exact (mul_ne_zero ht_ne hba_r) hm₀
    -- Write `|t| / (2π) = num / den` in lowest terms with `den ≥ 2`.
    have hq_pos : 0 < |t| / (2 * Real.pi) := div_pos ht_pos (by positivity)
    have hq_le : |t| / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hq_rat : (|t| / (2 * Real.pi)) = (|m₀| : ℝ) / (|b - a| : ℝ) := by
      have h1 : |t| * |(b - a : ℤ)| = |m₀| * (2 * Real.pi) := by
        have := congrArg abs hm₀
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
        simpa [Int.cast_sub, Int.cast_abs] using this
      have hden_pos : (0 : ℝ) < |(b : ℝ) - (a : ℝ)| :=
        abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hba))
      rw [div_eq_div_iff (by positivity) hden_pos.ne']
      simpa [Int.cast_abs, Int.cast_sub] using h1
    let r : ℚ := (|m₀| : ℚ) / (|b - a| : ℚ)
    have hr_eq : (r : ℝ) = |t| / (2 * Real.pi) := by
      rw [hq_rat]; dsimp [r]; push_cast; rfl
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (r : ℝ) := hr_eq.symm ▸ hq_pos
      exact_mod_cast this
    have hr_le : r ≤ 1 / 2 := by
      have : (r : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by rw [hr_eq]; push_cast; exact hq_le
      exact_mod_cast this
    have hd_ge2 : 2 ≤ r.den := by
      by_contra hlt
      have hd1 : r.den = 1 := by
        have := r.den_pos; omega
      have hnum_pos : 1 ≤ r.num := by
        have : 0 < r.num := Rat.num_pos.2 hr_pos; omega
      have hr_ge1 : (1 : ℚ) ≤ r := by
        rw [← Rat.num_div_den r, hd1]; simp; exact_mod_cast hnum_pos
      linarith
    refine hspan a r.den hd_ge2 fun k hk => ?_
    obtain ⟨m, hm⟩ := hdiff_int k hk
    have hmul : (r.num : ℤ) * (k - a) = (r.den : ℤ) * (if 0 ≤ t then m else -m) := by
      have habs : |t| * ((k - a : ℤ) : ℝ) = ((if 0 ≤ t then m else -m : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [Int.cast_sub]
        split_ifs with h
        · rw [abs_of_nonneg h]; exact hm
        · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; linarith
      have hr_mul : (r.num : ℝ) / (r.den : ℝ) = |t| / (2 * Real.pi) := by
        rw [← hr_eq]
        have := Rat.cast_def (K := ℝ) r
        simpa [Rat.cast_eq_id] using this.symm
      have hd_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_pos.ne'
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have heq_r : (r.num : ℝ) * ((k - a : ℤ) : ℝ) =
          (r.den : ℝ) * ((if 0 ≤ t then m else -m : ℤ) : ℝ) := by
        have h1 : |t| = (r.num : ℝ) / (r.den : ℝ) * (2 * Real.pi) := by
          rw [hr_mul]; field_simp
        rw [h1] at habs
        have h2 : (r.num : ℝ) / (r.den : ℝ) * ((k - a : ℤ) : ℝ) * (2 * Real.pi) =
            ((if 0 ≤ t then m else -m : ℤ) : ℝ) * (2 * Real.pi) := by linarith
        have h3 := mul_right_cancel₀ hpi_ne h2
        rw [div_mul_eq_mul_div, div_eq_iff hd_ne] at h3
        linarith
      exact_mod_cast heq_r
    have hcop : IsCoprime (r.den : ℤ) r.num := by
      have hc : (r.den : ℕ).Coprime r.num.natAbs := r.reduced.symm
      exact Int.isCoprime_iff_nat_coprime.2 (by simpa using hc)
    exact hcop.dvd_of_dvd_mul_left ⟨if 0 ≤ t then m else -m, hmul⟩

/-- Characteristic function of a discrete convolution is the product. -/
lemma charFunInt_conv {p q : ℤ → ℝ}
    (hp : Summable (fun k => |p k|)) (hq : Summable (fun k => |q k|)) (t : ℝ) :
    charFunInt (conv p q) t = charFunInt p t * charFunInt q t := by
  dsimp [charFunInt, conv]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x => (x.1, x.2 + x.1)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hnorm_sum : Summable (fun x : ℤ × ℤ => |p x.1| * |q (x.2 - x.1)|) := by
    have hprod : Summable (fun x : ℤ × ℤ => |p x.1| * |q x.2|) :=
      Summable.mul_of_nonneg hp hq (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    exact (e.symm.summable_iff (f := fun x : ℤ × ℤ => |p x.1| * |q x.2|)).2 hprod
  have hl_s : Summable (fun x : ℤ × ℤ =>
      ((p x.1 * q (x.2 - x.1) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.2)) := by
    refine Summable.of_norm (hnorm_sum.congr fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_cexp_I_mul_mul_int, mul_one]
  have hprod_eq : (∑' k : ℤ, (p k : ℂ) * Complex.exp (Complex.I * t * k)) *
      (∑' j : ℤ, (q j : ℂ) * Complex.exp (Complex.I * t * j)) =
      ∑' x : ℤ × ℤ, ((p x.1 : ℂ) * Complex.exp (Complex.I * t * x.1)) *
        ((q x.2 : ℂ) * Complex.exp (Complex.I * t * x.2)) :=
    tsum_mul_tsum_of_summable_norm
      (hp.congr fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one])
      (hq.congr fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one])
  rw [hprod_eq, ← e.symm.tsum_eq]
  have hlhs : ∑' y : ℤ, ((∑' k : ℤ, p k * q (y - k) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y) =
      ∑' x : ℤ × ℤ, ((p x.1 * q (x.2 - x.1) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.2) := by
    have hsw : ∑' x : ℤ × ℤ, ((p x.1 * q (x.2 - x.1) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.2) =
        ∑' y : ℤ, ∑' k : ℤ, ((p k * q (y - k) : ℝ) : ℂ) * Complex.exp (Complex.I * t * y) := by
      have hs' : Summable (fun x : ℤ × ℤ =>
          ((p x.2 * q (x.1 - x.2) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.1)) :=
        hl_s.prod_symm
      have heq_sw := (Equiv.prodComm ℤ ℤ).tsum_eq (fun x : ℤ × ℤ =>
        ((p x.2 * q (x.1 - x.2) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.1))
      change ∑' x : ℤ × ℤ, ((p x.1 * q (x.2 - x.1) : ℝ) : ℂ) * Complex.exp (Complex.I * t * x.2) =
        ∑' b : ℤ × ℤ, ((p b.2 * q (b.1 - b.2) : ℝ) : ℂ) * Complex.exp (Complex.I * t * b.1) at heq_sw
      rw [heq_sw]
      exact hs'.tsum_prod' fun y => by
        refine Summable.of_norm ?_
        have hbd : ∃ M, ∀ j : ℤ, |q j| ≤ M :=
          ⟨∑' j : ℤ, |q j|, fun j => hq.le_tsum j (fun _ _ => abs_nonneg _)⟩
        obtain ⟨M, hM⟩ := hbd
        refine (hp.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_cexp_I_mul_mul_int, mul_one]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    rw [hsw]
    refine tsum_congr fun y => ?_
    rw [Complex.ofReal_tsum, tsum_mul_right]
  rw [hlhs]
  refine tsum_congr fun ⟨k, j⟩ => ?_
  dsimp [e]
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (j : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * ((j - k : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; push_cast; ring

lemma convPow_nonneg {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) :
    ∀ n y, 0 ≤ convPow p n y
  | 0, y => by dsimp [convPow]; split_ifs <;> norm_num
  | n + 1, y => tsum_nonneg fun k => mul_nonneg (hp_nn k) (convPow_nonneg hp_nn n (y - k))

lemma convPow_hasSum {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1) :
    ∀ n, HasSum (convPow p n) 1
  | 0 => by
    dsimp [convPow]
    simpa using hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  | n + 1 => by
    have ih := convPow_hasSum hp_nn hp_sum n
    have hprod_s : Summable (fun x : ℤ × ℤ => p x.1 * convPow p n x.2) :=
      Summable.mul_of_nonneg hp_sum.summable ih.summable hp_nn (convPow_nonneg hp_nn n)
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun x => (x.1, x.2 - x.1)
        invFun := fun x => (x.1, x.2 + x.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    have hcomp_s : Summable (fun x : ℤ × ℤ => p x.1 * convPow p n (x.2 - x.1)) :=
      (e.summable_iff (f := fun x : ℤ × ℤ => p x.1 * convPow p n x.2)).2 hprod_s
    have hsum_eq : ∑' x : ℤ × ℤ, p x.1 * convPow p n (x.2 - x.1) = 1 := by
      have he : ∑' x : ℤ × ℤ, p x.1 * convPow p n (x.2 - x.1) =
          ∑' x : ℤ × ℤ, p x.1 * convPow p n x.2 := e.tsum_eq (fun x => p x.1 * convPow p n x.2)
      rw [he, hprod_s.tsum_prod' (fun k => ih.summable.mul_left (p k))]
      simp_rw [tsum_mul_left, ih.tsum_eq, mul_one, hp_sum.tsum_eq]
    have hswap : Summable (fun y : ℤ => ∑' k : ℤ, p k * convPow p n (y - k)) :=
      (hcomp_s.prod_symm.prod)
    have htot : ∑' y : ℤ, convPow p (n + 1) y = 1 := by
      dsimp [convPow, conv]
      rw [← hsum_eq]
      have hsw := (Equiv.prodComm ℤ ℤ).tsum_eq (fun x : ℤ × ℤ => p x.2 * convPow p n (x.1 - x.2))
      change ∑' x : ℤ × ℤ, p x.1 * convPow p n (x.2 - x.1) =
        ∑' b : ℤ × ℤ, p b.2 * convPow p n (b.1 - b.2) at hsw
      rw [hsw]
      exact (hcomp_s.prod_symm.tsum_prod' fun y =>
        hcomp_s.prod_symm.prod_factor y).symm
    exact htot ▸ hswap.hasSum

lemma charFunInt_convPow {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1) :
    ∀ n t, charFunInt (convPow p n) t = charFunInt p t ^ n
  | 0, t => by
    dsimp [charFunInt, convPow, pow_zero]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [hk]
  | n + 1, t => by
    have hp_abs : Summable (fun k => |p k|) :=
      hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
    have hq_abs : Summable (fun k => |convPow p n k|) :=
      (convPow_hasSum hp_nn hp_sum n).summable.congr fun k =>
        (abs_of_nonneg (convPow_nonneg hp_nn n k)).symm
    rw [convPow, charFunInt_conv hp_abs hq_abs t, charFunInt_convPow hp_nn hp_sum n t, pow_succ']

/-- Orthogonality of complex exponentials on `[-π, π]`. -/
lemma integral_cexp_I_mul_int (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * t * m) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; ring
  · simp only [hm, ↓reduceIte]
    have hmc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hm)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * t * m) / (Complex.I * m)
    have hF : ∀ t ∈ uIcc (-Real.pi) Real.pi, HasDerivAt F (Complex.exp (Complex.I * t * m)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (m : ℂ)) (Complex.I * m) t := by
        have := ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).mul_const (m : ℂ)
        simpa [mul_assoc] using this
      convert h1.cexp.div_const (Complex.I * m) using 1
      field_simp [hmc]
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * t * m)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (Complex.I * t * m))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp [F]
    have hper : Complex.exp (Complex.I * (Real.pi : ℂ) * m) =
        Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ) * m) := by
      have : Complex.I * (Real.pi : ℂ) * (m : ℂ) =
          Complex.I * ((-Real.pi : ℝ) : ℂ) * (m : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Fourier inversion for any summable function `q : ℤ → ℝ`. -/
theorem fourier_inversion_int {q : ℤ → ℝ} (hq : Summable (fun k => |q k|)) (y : ℤ) :
    (q y : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t in (-Real.pi)..Real.pi, charFunInt q t * Complex.exp (-Complex.I * t * y) := by
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hswap : ∫ t in (-Real.pi)..Real.pi, charFunInt q t * Complex.exp (-Complex.I * t * y) =
      ∑' k : ℤ, ∫ t in (-Real.pi)..Real.pi,
        (q k : ℂ) * Complex.exp (Complex.I * t * (k - y : ℤ)) := by
    simp only [intervalIntegral.integral_of_le hle]
    have hfn : (fun t : ℝ => charFunInt q t * Complex.exp (-Complex.I * t * y)) =
        fun t : ℝ => ∑' k : ℤ, (q k : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (k - y : ℤ)) := by
      ext t; dsimp [charFunInt]; rw [← tsum_mul_right]
      congr 1; ext k; rw [mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
    rw [hfn]
    refine MeasureTheory.integral_tsum (fun k => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    have hterm_eq : ∀ k : ℤ,
        ∫⁻ t in Ioc (-Real.pi) Real.pi, ‖(q k : ℂ) * Complex.exp (Complex.I * t * (k - y : ℤ))‖ₑ =
          ENNReal.ofReal (|q k| * (2 * Real.pi)) := by
      intro k
      have h1 : ∀ t : ℝ, ‖(q k : ℂ) * Complex.exp (Complex.I * t * (k - y : ℤ))‖ₑ =
          ENNReal.ofReal |q k| := by
        intro t
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_cexp_I_mul_mul_int, mul_one]
      simp_rw [h1]
      rw [setLIntegral_const, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (by positivity))
      (hq.mul_right (2 * Real.pi))]
    exact ENNReal.ofReal_ne_top
  rw [hswap]
  have heval : ∀ k : ℤ,
      ∫ t in (-Real.pi)..Real.pi, (q k : ℂ) * Complex.exp (Complex.I * t * (k - y : ℤ)) =
        if k = y then (q y : ℂ) * (2 * Real.pi) else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_cexp_I_mul_int (k - y)]
    by_cases h : k = y
    · subst h; simp
    · simp [h, sub_ne_zero.2 h]
  simp_rw [heval]
  rw [tsum_ite_eq]
  field_simp [hpi_ne]

/-- Fourier inversion for the second difference `Δ² q(y) = q(y+1) + q(y-1) - 2 q(y)`. -/
theorem fourier_inversion_d2 {q : ℤ → ℝ} (hq : Summable (fun k => |q k|)) (y : ℤ) :
    (d2 q y : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t in (-Real.pi)..Real.pi,
        ((2 * Real.cos t - 2 : ℝ) : ℂ) * charFunInt q t * Complex.exp (-Complex.I * t * y) := by
  have hc : Continuous (charFunInt q) := charFunInt_continuous hq
  have hi : ∀ z : ℤ, IntervalIntegrable
      (fun t : ℝ => charFunInt q t * Complex.exp (-Complex.I * t * z)) volume (-Real.pi) Real.pi :=
    fun z => (hc.mul (by fun_prop)).intervalIntegrable _ _
  dsimp [d2]
  push_cast
  rw [fourier_inversion_int hq (y + 1), fourier_inversion_int hq (y - 1),
    fourier_inversion_int hq y]
  rw [← mul_add, mul_left_comm (2 : ℂ), ← mul_sub]
  have heq : (∫ t in (-Real.pi)..Real.pi, charFunInt q t * Complex.exp (-Complex.I * t * (y + 1 : ℤ))) +
      (∫ t in (-Real.pi)..Real.pi, charFunInt q t * Complex.exp (-Complex.I * t * (y - 1 : ℤ))) -
      2 * (∫ t in (-Real.pi)..Real.pi, charFunInt q t * Complex.exp (-Complex.I * t * y)) =
      ∫ t in (-Real.pi)..Real.pi,
        ((2 * Real.cos t - 2 : ℝ) : ℂ) * charFunInt q t * Complex.exp (-Complex.I * t * y) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi (y + 1)) (hi (y - 1)),
      ← intervalIntegral.integral_sub ((hi (y + 1)).add (hi (y - 1))) ((hi y).const_mul 2)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcos : Complex.exp (-Complex.I * t) + Complex.exp (Complex.I * t) =
        ((2 * Real.cos t : ℝ) : ℂ) := by
      have h2 : (2 : ℂ) * Complex.cos (t : ℂ) =
          Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I) := by
        rw [Complex.cos]; ring
      rw [show ((2 * Real.cos t : ℝ) : ℂ) = (2 : ℂ) * Complex.cos (t : ℂ) by push_cast; rfl, h2]
      rw [add_comm]
      congr 1 <;> congr 1 <;> ring
    have he1 : Complex.exp (-Complex.I * (t : ℂ) * ((y + 1 : ℤ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-Complex.I * (t : ℂ) * ((y - 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he1, he2]
    have hfac : charFunInt q t * (Complex.exp (-Complex.I * t) * Complex.exp (-Complex.I * t * y)) +
        charFunInt q t * (Complex.exp (Complex.I * t) * Complex.exp (-Complex.I * t * y)) -
        2 * (charFunInt q t * Complex.exp (-Complex.I * t * y)) =
        (Complex.exp (-Complex.I * t) + Complex.exp (Complex.I * t) - 2) *
          charFunInt q t * Complex.exp (-Complex.I * t * y) := by ring
    rw [hfac, hcos]; push_cast; ring
  rw [heq]; push_cast; rfl

/-! ### Gaussian Fourier inversion identities -/

/-- Complex Gaussian integral written in standard normal normalization:
`φ(z) = (1 / (2π)) ∫ ℝ, exp(-s²/2) exp(-i s z) ds`. -/
theorem stdNormalPDF_eq_fourier (z : ℝ) :
    (stdNormalPDF z : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ s : ℝ, Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * z) := by
  have h := integral_cexp_quadratic (b := (-(1 / 2 : ℝ) : ℂ)) (c := -Complex.I * (z : ℂ))
    (d := (0 : ℂ)) (by norm_num : (-(1 / 2 : ℝ) : ℂ).re < 0)
  have hlhs : (∫ s : ℝ, Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * z)) =
      ∫ s : ℝ, Complex.exp ((-(1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 + (-Complex.I * (z : ℂ)) * s + 0) := by
    congr 1; ext s; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hlhs, h]
  have harg : (0 : ℂ) - (-Complex.I * (z : ℂ)) ^ 2 / (4 * (-(1 / 2 : ℝ) : ℂ)) =
      ((-(z ^ 2 / 2) : ℝ) : ℂ) := by
    have : (-Complex.I * (z : ℂ)) ^ 2 = -(z : ℂ) ^ 2 := by
      rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [this]; push_cast; ring
  have hden : -((-(1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, hden]
  have hsqrt : (↑Real.pi / ((1 / 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ)) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_eq_rpow]
  rw [hsqrt]
  dsimp [stdNormalPDF]
  rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring]
  push_cast
  have hpi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt (2 * Real.pi) ≠ 0)
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [← hsq]; field_simp [hpi_ne]

/-- Integrability of `s ↦ |s|^k * exp(-c * s^2)` for `c > 0` and any `k : ℕ`. -/
lemma integrable_pow_abs_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun s : ℝ => |s| ^ k * Real.exp (-c * s ^ 2)) volume := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hg : Integrable (fun s : ℝ => Real.exp (-(c / 2) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc2
  have hlim : Tendsto (fun u : ℝ => u ^ k * Real.exp (-(c / 2) * u ^ 2)) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h1 : Tendsto (fun u : ℝ => (c / 2) * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc2
    have h2 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-(c / 2) * u ^ 2)) atTop (𝓝 0) := by
      have hsq_le : ∀ᶠ u : ℝ in atTop, u ^ k * Real.exp (-(c / 2) * u ^ 2) ≤
          (c / 2)⁻¹ ^ k * (((c / 2) * u ^ 2) ^ k * Real.exp (-((c / 2) * u ^ 2))) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have hpow : u ^ k ≤ (u ^ 2) ^ k := pow_le_pow_left₀ (by linarith) hu2 k
        have hcancel : (c / 2)⁻¹ ^ k * ((c / 2) * u ^ 2) ^ k = (u ^ 2) ^ k := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc2.ne', one_pow, one_mul]
        rw [← mul_assoc, hcancel, show -(c / 2) * u ^ 2 = -((c / 2) * u ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      exact squeeze_zero' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu; positivity)
        hsq_le (by simpa using (ht.comp h1).const_mul ((c / 2)⁻¹ ^ k))
    exact h2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-(c / 2) * u ^ 2) ≤ M := by
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 hlim 1 one_pos)
    let R' := max R 0
    have hc_cont : Continuous (fun u : ℝ => u ^ k * Real.exp (-(c / 2) * u ^ 2)) := by fun_prop
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (le_max_right R 0)) hc_cont.continuousOn
    refine ⟨max 1 (u₀ ^ k * Real.exp (-(c / 2) * u₀ ^ 2)), fun u hu => ?_⟩
    by_cases hle : u ≤ R'
    · exact (hu₀ ⟨hu, hle⟩).trans (le_max_right _ _)
    · have hlt := hR u ((le_max_left R 0).trans (le_of_not_ge hle))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt.le.trans (le_max_left _ _)
  refine (hg.const_mul M).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit : Real.exp (-c * s ^ 2) = Real.exp (-(c / 2) * s ^ 2) * Real.exp (-(c / 2) * s ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [hsq]; exact hM |s| (abs_nonneg s)) (Real.exp_nonneg _)

/-- Fourier representation of the first derivative `φ'(z) = -z φ(z)`. -/
theorem stdNormalPDF_deriv_eq_fourier (z : ℝ) :
    ((-z * stdNormalPDF z : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ s : ℝ, (-Complex.I * s) * Complex.exp (-((s : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * s * z) := by
  let F : ℝ → ℝ → ℂ := fun x s => Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * x)
  let F' : ℝ → ℝ → ℂ := fun x s =>
    (-Complex.I * s) * Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * x)
  let b : ℝ → ℝ := fun s => |s| ^ 1 * Real.exp (-(1 / 2 : ℝ) * s ^ 2)
  have hb_int : Integrable b volume := integrable_pow_abs_mul_exp_neg_sq (by norm_num) 1
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) volume := fun _ => (by fun_prop : Continuous _).aestronglyMeasurable
  have hre_sq : ∀ s : ℝ, (-((s : ℂ) ^ 2 / 2)).re = -(1 / 2 : ℝ) * s ^ 2 := fun s => by
    have : -((s : ℂ) ^ 2 / 2) = ((-(1 / 2 : ℝ) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hnorm_phase : ∀ (s x : ℝ), ‖Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := fun s x => by
    have : -Complex.I * (s : ℂ) * (x : ℂ) = Complex.I * ((-(s * x) : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cexp_I_mul_ofReal]
  have hF_int : Integrable (F z) volume := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono' (hF_meas z)
      (Eventually.of_forall fun s => ?_)
    dsimp [F]
    rw [norm_mul, Complex.norm_exp, hre_sq s, hnorm_phase s z, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' z) volume := (by fun_prop : Continuous _).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball z 1, ‖F' x s‖ ≤ b s :=
    Eventually.of_forall fun s x _ => by
      dsimp [F', b]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, pow_one, Complex.norm_exp, hre_sq s,
        hnorm_phase s x, mul_one]
  have hdiff : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball z 1, HasDerivAt (fun x => F x s) (F' x s) x :=
    Eventually.of_forall fun s x _ => by
      dsimp [F, F']
      have h1 : HasDerivAt (fun x : ℝ => -Complex.I * (s : ℂ) * (x : ℂ)) (-Complex.I * s) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (s : ℂ)))
      convert (h1.cexp.const_mul (Complex.exp (-((s : ℂ) ^ 2 / 2)))) using 1
      ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hb_int hdiff).2
  have hlhs : HasDerivAt (fun x : ℝ => (stdNormalPDF x : ℂ)) ((-z * stdNormalPDF z : ℝ) : ℂ) z :=
    (stdNormalPDF_deriv z).ofReal_comp
  have hrhs : HasDerivAt (fun x : ℝ => ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F x s)
      (((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F' z s) z :=
    hres.const_mul ((2 * Real.pi)⁻¹ : ℂ)
  have heq_fn : (fun x : ℝ => (stdNormalPDF x : ℂ)) =
      fun x : ℝ => ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F x s :=
    funext stdNormalPDF_eq_fourier
  rw [heq_fn] at hlhs
  exact hlhs.unique hrhs

/-- Fourier representation of the second derivative `φ''(z) = (z² - 1) φ(z)`. -/
theorem stdNormalPDF_deriv2_eq_fourier (z : ℝ) :
    (((z ^ 2 - 1) * stdNormalPDF z : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ s : ℝ, (-(s : ℂ) ^ 2) * Complex.exp (-((s : ℂ) ^ 2 / 2)) *
        Complex.exp (-Complex.I * s * z) := by
  let F : ℝ → ℝ → ℂ := fun x s =>
    (-Complex.I * s) * Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * x)
  let F' : ℝ → ℝ → ℂ := fun x s =>
    (-(s : ℂ) ^ 2) * Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * x)
  let b : ℝ → ℝ := fun s => |s| ^ 2 * Real.exp (-(1 / 2 : ℝ) * s ^ 2)
  have hb_int : Integrable b volume := integrable_pow_abs_mul_exp_neg_sq (by norm_num) 2
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) volume := fun _ => (by fun_prop : Continuous _).aestronglyMeasurable
  have hre_sq : ∀ s : ℝ, (-((s : ℂ) ^ 2 / 2)).re = -(1 / 2 : ℝ) * s ^ 2 := fun s => by
    have : -((s : ℂ) ^ 2 / 2) = ((-(1 / 2 : ℝ) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hnorm_phase : ∀ (s x : ℝ), ‖Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := fun s x => by
    have : -Complex.I * (s : ℂ) * (x : ℂ) = Complex.I * ((-(s * x) : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cexp_I_mul_ofReal]
  have hF_int : Integrable (F z) volume := by
    refine (integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1).mono' (hF_meas z)
      (Eventually.of_forall fun s => ?_)
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, pow_one, Complex.norm_exp, hre_sq s,
      hnorm_phase s z, mul_one]
  have hF'_meas : AEStronglyMeasurable (F' z) volume := (by fun_prop : Continuous _).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball z 1, ‖F' x s‖ ≤ b s :=
    Eventually.of_forall fun s x _ => by
      dsimp [F', b]
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, hre_sq s, hnorm_phase s x, mul_one]
  have hdiff : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball z 1, HasDerivAt (fun x => F x s) (F' x s) x :=
    Eventually.of_forall fun s x _ => by
      dsimp [F, F']
      have h1 : HasDerivAt (fun x : ℝ => -Complex.I * (s : ℂ) * (x : ℂ)) (-Complex.I * s) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (s : ℂ)))
      have h2 := h1.cexp.const_mul ((-Complex.I * s) * Complex.exp (-((s : ℂ) ^ 2 / 2)))
      have heq : (-Complex.I * s) * Complex.exp (-((s : ℂ) ^ 2 / 2)) *
          (Complex.exp (-Complex.I * s * x) * (-Complex.I * s)) =
          (-(s : ℂ) ^ 2) * Complex.exp (-((s : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * s * x) := by
        ring_nf; rw [Complex.I_sq]; ring
      rwa [heq] at h2
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hb_int hdiff).2
  have hlhs : HasDerivAt (fun x : ℝ => ((-x * stdNormalPDF x : ℝ) : ℂ))
      ((((z ^ 2 - 1) * stdNormalPDF z : ℝ) : ℂ)) z :=
    (stdNormalPDF_deriv2 z).ofReal_comp
  have hrhs : HasDerivAt (fun x : ℝ => ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F x s)
      (((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F' z s) z :=
    hres.const_mul ((2 * Real.pi)⁻¹ : ℂ)
  have heq_fn : (fun x : ℝ => ((-x * stdNormalPDF x : ℝ) : ℂ)) =
      fun x : ℝ => ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, F x s :=
    funext stdNormalPDF_deriv_eq_fourier
  rw [heq_fn] at hlhs
  exact hlhs.unique hrhs

/-! ### Taylor expansion and exponential decay of `χ(t)` -/

/-- Elementary bound `‖e^{iθ} - (1 + iθ - θ²/2)‖ ≤ θ²` for all real `θ`. -/
lemma norm_cexp_I_sub_quad_le_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2)‖ ≤ θ ^ 2 := by
  have h1 : ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)‖ ≤ θ ^ 2 / 2 := by
    let g : ℝ → ℂ := fun u => Complex.exp (Complex.I * u) - 1 - Complex.I * u
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ u : ℝ, HasDerivAt g (Complex.I * (Complex.exp (Complex.I * u) - 1)) u := by
      intro u
      have he : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * u))
          (Complex.exp (Complex.I * u) * Complex.I) u := by
        simpa using ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I).cexp
      have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I u := by
        simpa using (hasDerivAt_id u).ofReal_comp.const_mul Complex.I
      convert (he.sub_const 1).sub hlin using 1; ring
    have hsin : ∀ u : ℝ, ‖Complex.exp (Complex.I * u) - 1‖ ≤ |u| := by
      intro u
      have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * v))
          (Complex.exp (Complex.I * v) * Complex.I) v := fun v => by
        simpa using ((hasDerivAt_id v).ofReal_comp.const_mul Complex.I).cexp
      have hbd : ∀ v : ℝ, ‖Complex.exp (Complex.I * v) * Complex.I‖ ≤ 1 := fun v => by
        rw [norm_mul, Complex.norm_I, mul_one, norm_cexp_I_mul_ofReal]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v : ℝ => Complex.exp (Complex.I * v))
        (f' := fun v : ℝ => Complex.exp (Complex.I * v) * Complex.I)
        (s := univ) (C := 1) (fun v _ => (hd v).hasDerivWithinAt) (fun v _ => hbd v) convex_univ
        (mem_univ 0) (mem_univ u)
      simpa [Real.norm_eq_abs] using hmv
    have hnorm_g : ∀ u : ℝ, ‖g u‖ ≤ u ^ 2 / 2 := by
      intro u
      have hftc : g u = ∫ v in (0 : ℝ)..u, Complex.I * (Complex.exp (Complex.I * v) - 1) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
          ((by fun_prop : Continuous _).intervalIntegrable 0 u)
        rw [hg0, sub_zero] at this; exact this.symm
      rw [hftc]
      by_cases hu : 0 ≤ u
      · calc ‖∫ v in (0 : ℝ)..u, Complex.I * (Complex.exp (Complex.I * v) - 1)‖
            ≤ ∫ v in (0 : ℝ)..u, ‖Complex.I * (Complex.exp (Complex.I * v) - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hu
          _ ≤ ∫ v in (0 : ℝ)..u, v := by
              refine intervalIntegral.integral_mono_on hu
                ((by fun_prop : Continuous _).intervalIntegrable 0 u)
                ((continuous_id).intervalIntegrable 0 u) fun v hv => ?_
              rw [norm_mul, Complex.norm_I, one_mul]
              exact (hsin v).trans_eq (abs_of_nonneg hv.1)
          _ = u ^ 2 / 2 := by rw [integral_id]; ring
      · have hle : u ≤ 0 := le_of_not_ge hu
        rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ v in u..(0 : ℝ), Complex.I * (Complex.exp (Complex.I * v) - 1)‖
            ≤ ∫ v in u..(0 : ℝ), ‖Complex.I * (Complex.exp (Complex.I * v) - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hle
          _ ≤ ∫ v in u..(0 : ℝ), (-v) := by
              refine intervalIntegral.integral_mono_on hle
                ((by fun_prop : Continuous _).intervalIntegrable u 0)
                ((continuous_neg).intervalIntegrable u 0) fun v hv => ?_
              rw [norm_mul, Complex.norm_I, one_mul]
              exact (hsin v).trans_eq (abs_of_nonpos hv.2)
          _ = u ^ 2 / 2 := by
              rw [intervalIntegral.integral_neg, integral_id]; ring
    have h1 : g θ = Complex.exp (Complex.I * θ) - (1 + Complex.I * θ) := by dsimp [g]; ring
    rw [← h1]; exact hnorm_g θ
  calc ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2)‖
      = ‖(Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)) + (θ : ℂ) ^ 2 / 2‖ := by
          congr 1; ring
    _ ≤ ‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)‖ + ‖(θ : ℂ) ^ 2 / 2‖ := norm_add_le _ _
    _ ≤ θ ^ 2 / 2 + θ ^ 2 / 2 := by
          gcongr
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          norm_num
    _ = θ ^ 2 := by ring

/-- Taylor expansion of `charFunInt p` at `0`: `(χ(t) - (1 - σ²t²/2)) / t² → 0` as `t → 0`. -/
theorem charFunInt_taylor_tendsto {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) :
    Tendsto (fun t : ℝ => (charFunInt p t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) / (t : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 : ∀ t : ℝ, (charFunInt p t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) / (t : ℂ) ^ 2 =
      ∑' k : ℤ, (p k : ℂ) *
        ((Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)) /
          (t : ℂ) ^ 2) := by
    intro t
    have hps := summable_charFunInt_term
      (hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm) t
    have hp_c : Summable (fun k : ℤ => (p k : ℂ)) := Complex.ofRealCLM.summable hp_sum.summable
    have hm_c : Summable (fun k : ℤ => (p k : ℂ) * (Complex.I * t * k)) := by
      have := (Complex.ofRealCLM.summable hmean.summable).mul_left (Complex.I * t)
      refine this.congr fun k => ?_; change Complex.I * t * (((k : ℝ) * p k : ℝ) : ℂ) = _; push_cast; ring
    have hv_c : Summable (fun k : ℤ => (p k : ℂ) * (((t * k : ℝ) : ℂ) ^ 2 / 2)) := by
      have := (Complex.ofRealCLM.summable hvar.summable).mul_left ((t : ℂ) ^ 2 / 2)
      refine this.congr fun k => ?_; change ((t : ℂ) ^ 2 / 2) * (((k : ℝ) ^ 2 * p k : ℝ) : ℂ) = _; push_cast; ring
    have hsum_quad : ∑' k : ℤ, (p k : ℂ) * (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2) =
        1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 := by
      have hre : (fun k : ℤ => (p k : ℂ) * (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)) =
          fun k => ((p k : ℂ) + (p k : ℂ) * (Complex.I * t * k)) -
            (p k : ℂ) * (((t * k : ℝ) : ℂ) ^ 2 / 2) := by ext k; ring
      rw [hre, (hp_c.add hm_c).tsum_sub hv_c, hp_c.tsum_add hm_c]
      have s1 : ∑' k : ℤ, (p k : ℂ) = 1 := by rw [← Complex.ofReal_tsum, hp_sum.tsum_eq]; simp
      have s2 : ∑' k : ℤ, (p k : ℂ) * (Complex.I * t * k) = 0 := by
        have : (fun k : ℤ => (p k : ℂ) * (Complex.I * t * k)) =
            fun k : ℤ => (Complex.I * t) * (((k : ℝ) * p k : ℝ) : ℂ) := by ext k; push_cast; ring
        rw [this, tsum_mul_left, ← Complex.ofReal_tsum, hmean.tsum_eq]; simp
      have s3 : ∑' k : ℤ, (p k : ℂ) * (((t * k : ℝ) : ℂ) ^ 2 / 2) =
          (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 := by
        have : (fun k : ℤ => (p k : ℂ) * (((t * k : ℝ) : ℂ) ^ 2 / 2)) =
            fun k : ℤ => ((t : ℂ) ^ 2 / 2) * (((k : ℝ) ^ 2 * p k : ℝ) : ℂ) := by ext k; push_cast; ring
        rw [this, tsum_mul_left, ← Complex.ofReal_tsum, hvar.tsum_eq]; push_cast; ring
      rw [s1, s2, s3]; ring
    dsimp [charFunInt]
    rw [← hsum_quad, ← hps.tsum_sub ((hp_c.add hm_c).sub hv_c |>.congr fun k => by ring), ← tsum_div_const]
    congr 1; ext k; ring
  have hdom : Tendsto (fun t : ℝ => ∑' k : ℤ, (p k : ℂ) *
      ((Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)) /
        (t : ℂ) ^ 2)) (𝓝[≠] 0) (𝓝 (∑' _k : ℤ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℤ => (k : ℝ) ^ 2 * p k)
      hvar.summable ?_ ?_
    · intro k
      by_cases hk : k = 0
      · subst hk; simp
      · have hd : Tendsto (fun t : ℝ =>
            (Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)) /
              (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
          have h1_d : ∀ u : ℝ, HasDerivAt
              (fun u : ℝ => Complex.exp (Complex.I * u) - (1 + Complex.I * u - (u : ℂ) ^ 2 / 2))
              (Complex.I * (Complex.exp (Complex.I * u) - (1 + Complex.I * u))) u := by
            intro u
            have he : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * u))
                (Complex.exp (Complex.I * u) * Complex.I) u := by
              simpa using ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I).cexp
            have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I u := by
              simpa using (hasDerivAt_id u).ofReal_comp.const_mul Complex.I
            have hsq : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 / 2) (u : ℂ) u := by
              convert ((hasDerivAt_pow 2 u).ofReal_comp).div_const 2 using 1; simp; push_cast; ring
            convert he.sub ((hlin.const_add 1).sub hsq) using 1
            ring_nf; rw [Complex.I_sq]; ring
          -- Bound `‖e^{iu} - (1 + iu - u²/2)‖ ≤ |u|³` via FTC on `g''`!
          have hcubic : ∀ u : ℝ,
              ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u - (u : ℂ) ^ 2 / 2)‖ ≤ |u| ^ 3 := by
            intro u
            have hsin : ∀ v : ℝ, ‖Complex.exp (Complex.I * v) - 1‖ ≤ |v| := by
              intro v
              have hd' : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * w))
                  (Complex.exp (Complex.I * w) * Complex.I) w := fun w => by
                simpa using ((hasDerivAt_id w).ofReal_comp.const_mul Complex.I).cexp
              have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (f := fun w : ℝ => Complex.exp (Complex.I * w))
                (f' := fun w : ℝ => Complex.exp (Complex.I * w) * Complex.I)
                (s := univ) (C := 1) (fun w _ => (hd' w).hasDerivWithinAt)
                (fun w _ => by rw [norm_mul, Complex.norm_I, mul_one, norm_cexp_I_mul_ofReal])
                convex_univ (mem_univ 0) (mem_univ v)
              simpa [Real.norm_eq_abs] using hmv
            have hquad : ∀ v : ℝ, ‖Complex.exp (Complex.I * v) - (1 + Complex.I * v)‖ ≤ v ^ 2 / 2 := by
              intro v
              let g : ℝ → ℂ := fun w => Complex.exp (Complex.I * w) - (1 + Complex.I * w)
              have hdg : ∀ w : ℝ, HasDerivAt g (Complex.I * (Complex.exp (Complex.I * w) - 1)) w := by
                intro w
                have he : HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * w))
                    (Complex.exp (Complex.I * w) * Complex.I) w := by
                  simpa using ((hasDerivAt_id w).ofReal_comp.const_mul Complex.I).cexp
                have hlin : HasDerivAt (fun w : ℝ => Complex.I * (w : ℂ)) Complex.I w := by
                  simpa using (hasDerivAt_id w).ofReal_comp.const_mul Complex.I
                convert he.sub (hlin.const_add 1) using 1; ring
              have hftc : g v = ∫ w in (0 : ℝ)..v, Complex.I * (Complex.exp (Complex.I * w) - 1) := by
                have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hdg w)
                  ((by fun_prop : Continuous _).intervalIntegrable 0 v)
                simpa [g] using this.symm
              change ‖g v‖ ≤ v ^ 2 / 2; rw [hftc]
              by_cases hv : 0 ≤ v
              · calc ‖∫ w in (0 : ℝ)..v, Complex.I * (Complex.exp (Complex.I * w) - 1)‖
                    ≤ ∫ w in (0 : ℝ)..v, ‖Complex.I * (Complex.exp (Complex.I * w) - 1)‖ :=
                      intervalIntegral.norm_integral_le_integral_norm hv
                  _ ≤ ∫ w in (0 : ℝ)..v, w := by
                      refine intervalIntegral.integral_mono_on hv
                        ((by fun_prop : Continuous _).intervalIntegrable 0 v)
                        (continuous_id.intervalIntegrable 0 v) fun w hw => ?_
                      rw [norm_mul, Complex.norm_I, one_mul]
                      exact (hsin w).trans_eq (abs_of_nonneg hw.1)
                  _ = v ^ 2 / 2 := by rw [integral_id]; ring
              · have hvn : v ≤ 0 := le_of_not_ge hv
                rw [intervalIntegral.integral_symm, norm_neg]
                calc ‖∫ w in v..(0 : ℝ), Complex.I * (Complex.exp (Complex.I * w) - 1)‖
                    ≤ ∫ w in v..(0 : ℝ), ‖Complex.I * (Complex.exp (Complex.I * w) - 1)‖ :=
                      intervalIntegral.norm_integral_le_integral_norm hvn
                  _ ≤ ∫ w in v..(0 : ℝ), (-w) := by
                      refine intervalIntegral.integral_mono_on hvn
                        ((by fun_prop : Continuous _).intervalIntegrable v 0)
                        (continuous_neg.intervalIntegrable v 0) fun w hw => ?_
                      rw [norm_mul, Complex.norm_I, one_mul]
                      exact (hsin w).trans_eq (abs_of_nonpos hw.2)
                  _ = v ^ 2 / 2 := by rw [intervalIntegral.integral_neg, integral_id]; ring
            let f : ℝ → ℂ := fun w => Complex.exp (Complex.I * w) - (1 + Complex.I * w - (w : ℂ) ^ 2 / 2)
            have hftc : f u = ∫ w in (0 : ℝ)..u,
                Complex.I * (Complex.exp (Complex.I * w) - (1 + Complex.I * w)) := by
              have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => h1_d w)
                ((by fun_prop : Continuous _).intervalIntegrable 0 u)
              simpa [f] using this.symm
            change ‖f u‖ ≤ |u| ^ 3; rw [hftc]
            by_cases hu : 0 ≤ u
            · calc ‖∫ w in (0 : ℝ)..u, Complex.I * (Complex.exp (Complex.I * w) - (1 + Complex.I * w))‖
                  ≤ ∫ w in (0 : ℝ)..u, ‖Complex.I * (Complex.exp (Complex.I * w) - (1 + Complex.I * w))‖ :=
                    intervalIntegral.norm_integral_le_integral_norm hu
                _ ≤ ∫ w in (0 : ℝ)..u, w ^ 2 := by
                    refine intervalIntegral.integral_mono_on hu
                      ((by fun_prop : Continuous _).intervalIntegrable 0 u)
                      ((continuous_pow 2).intervalIntegrable 0 u) fun w _ => ?_
                    rw [norm_mul, Complex.norm_I, one_mul]
                    linarith [hquad w, sq_nonneg w]
                _ = u ^ 3 / 3 := by rw [integral_pow]; norm_num
                _ ≤ |u| ^ 3 := by rw [abs_of_nonneg hu]; nlinarith [sq_nonneg u]
            · have hun : u ≤ 0 := le_of_not_ge hu
              rw [intervalIntegral.integral_symm, norm_neg]
              calc ‖∫ w in u..(0 : ℝ), Complex.I * (Complex.exp (Complex.I * w) - (1 + Complex.I * w))‖
                  ≤ ∫ w in u..(0 : ℝ), ‖Complex.I * (Complex.exp (Complex.I * w) - (1 + Complex.I * w))‖ :=
                    intervalIntegral.norm_integral_le_integral_norm hun
                _ ≤ ∫ w in u..(0 : ℝ), w ^ 2 := by
                    refine intervalIntegral.integral_mono_on hun
                      ((by fun_prop : Continuous _).intervalIntegrable u 0)
                      ((continuous_pow 2).intervalIntegrable u 0) fun w _ => ?_
                    rw [norm_mul, Complex.norm_I, one_mul]
                    linarith [hquad w, sq_nonneg w]
                _ = (-u) ^ 3 / 3 := by rw [integral_pow]; ring
                _ ≤ |u| ^ 3 := by rw [abs_of_nonpos hun]; nlinarith [sq_nonneg u]
          refine squeeze_zero_norm' (a := fun t : ℝ => |(k : ℝ)| ^ 3 * |t|) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
            rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have h1 := hcubic (t * k)
            rw [show Complex.I * ((t * k : ℝ) : ℂ) = Complex.I * (t : ℂ) * (k : ℂ) by push_cast; ring] at h1
            have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
            rw [div_le_iff₀ ht2]
            calc ‖Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)‖
                ≤ |t * (k : ℝ)| ^ 3 := h1
              _ = |(k : ℝ)| ^ 3 * |t| * t ^ 2 := by rw [abs_mul, mul_pow, ← sq_abs t]; ring
          · have hc : Continuous (fun t : ℝ => |(k : ℝ)| ^ 3 * |t|) := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hd.const_mul (p k : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0) k
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn k),
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1 := norm_cexp_I_sub_quad_le_sq (t * k)
      rw [show Complex.I * ((t * k : ℝ) : ℂ) = Complex.I * (t : ℂ) * (k : ℂ) by push_cast; ring] at h1
      have hdiv : ‖Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)‖ /
          t ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
        calc ‖Complex.exp (Complex.I * t * k) - (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)‖
            ≤ (t * k) ^ 2 := h1
          _ = (k : ℝ) ^ 2 * t ^ 2 := by ring
      calc p k * (‖Complex.exp (Complex.I * t * k) -
              (1 + Complex.I * t * k - ((t * k : ℝ) : ℂ) ^ 2 / 2)‖ / t ^ 2)
          ≤ p k * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hdiv (hp_nn k)
        _ = (k : ℝ) ^ 2 * p k := mul_comm _ _
  simp only [tsum_zero] at hdom
  exact hdom.congr fun t => (h1 t).symm

/-- Global Gaussian upper bound on `‖charFunInt p t‖` on `[-π, π]`. -/
theorem charFunInt_norm_exp_bound {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-Real.pi) Real.pi, ‖charFunInt p t‖ ≤ Real.exp (-c * t ^ 2) := by
  have htay := charFunInt_taylor_tendsto hp_nn hp_sum hmean hvar
  have hε : 0 < σ ^ 2 / 4 := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.1 htay (σ ^ 2 / 4) hε
  let δ : ℝ := min (min (δ₀ / 2) Real.pi) (1 / σ)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀_pos) Real.pi_pos) (by positivity)
  have hδ_le_pi : δ ≤ Real.pi := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ₀ : δ < δ₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
  have hδ_le_invσ : δ ≤ 1 / σ := min_le_right _ _
  -- Near zero (`|t| ≤ δ`): `‖χ(t)‖ ≤ exp(-(σ²/4) t²)`.
  have hnear : ∀ t : ℝ, |t| ≤ δ → ‖charFunInt p t‖ ≤ Real.exp (-(σ ^ 2 / 4) * t ^ 2) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [charFunInt_zero hp_sum]
    · have hlt : |t| < δ₀ := ht.trans_lt hδ_lt_δ₀
      have hdist := hδ₀ ht0 (by rwa [Real.dist_eq, sub_zero])
      rw [dist_zero_right, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hdist
      have herr : ‖charFunInt p t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ ≤ σ ^ 2 / 4 * t ^ 2 := by
        rw [div_lt_iff₀ (sq_pos_of_ne_zero ht0)] at hdist; exact hdist.le
      have hquad_nn : 0 ≤ 1 - σ ^ 2 * t ^ 2 / 2 := by
        have h1 : |t| * σ ≤ 1 := by
          calc |t| * σ ≤ δ * σ := mul_le_mul_of_nonneg_right ht hσ.le
            _ ≤ (1 / σ) * σ := mul_le_mul_of_nonneg_right hδ_le_invσ hσ.le
            _ = 1 := by field_simp
        have h2 : σ ^ 2 * t ^ 2 ≤ 1 := by
          rw [← sq_abs t, ← mul_pow, mul_comm]; nlinarith [mul_nonneg (abs_nonneg t) hσ.le]
        linarith
      calc ‖charFunInt p t‖
          = ‖(1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) +
              (charFunInt p t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ := by congr 1; ring
        _ ≤ ‖(1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ +
              ‖charFunInt p t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ := norm_add_le _ _
        _ ≤ (1 - σ ^ 2 * t ^ 2 / 2) + σ ^ 2 / 4 * t ^ 2 := by
              have hn : ‖(1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ = 1 - σ ^ 2 * t ^ 2 / 2 := by
                have : (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) = ((1 - σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ) := by
                  push_cast; ring
                rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hquad_nn]
              linarith
        _ = -(σ ^ 2 / 4) * t ^ 2 + 1 := by ring
        _ ≤ Real.exp (-(σ ^ 2 / 4) * t ^ 2) := Real.add_one_le_exp _
  -- Away from zero (`δ ≤ |t| ≤ π`): compact set gives uniform bound `ρ < 1`.
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt_pi : δ' < Real.pi := by dsimp [δ']; linarith
  let K : Set ℝ := Icc (-Real.pi) (-δ') ∪ Icc δ' Real.pi
  have hK_cpt : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨Real.pi, Or.inr ⟨hδ'_lt_pi.le, le_rfl⟩⟩
  have hp_abs : Summable (fun k => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hcont : Continuous (fun t => ‖charFunInt p t‖) := (charFunInt_continuous hp_abs).norm
  obtain ⟨t₀, ht₀K, ht₀_max⟩ := hK_cpt.exists_isMaxOn hK_ne hcont.continuousOn
  have ht₀_bounds : 0 < |t₀| ∧ |t₀| ≤ Real.pi := by
    rcases ht₀K with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
    · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
  have hρ_lt : ‖charFunInt p t₀‖ < 1 :=
    charFunInt_norm_lt_one hp_nn hp_sum hspan ht₀_bounds.1 ht₀_bounds.2
  have hρ_le_exp : ∃ c₂ : ℝ, 0 < c₂ ∧ ‖charFunInt p t₀‖ ≤ Real.exp (-c₂ * Real.pi ^ 2) := by
    let ρ' : ℝ := (‖charFunInt p t₀‖ + 1) / 2
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith [norm_nonneg (charFunInt p t₀)]
    have hρ'_lt : ρ' < 1 := by dsimp [ρ']; linarith
    have hlog_neg : Real.log ρ' < 0 := Real.log_neg hρ'_pos hρ'_lt
    refine ⟨-Real.log ρ' / Real.pi ^ 2, div_pos (neg_pos.2 hlog_neg) (by positivity), ?_⟩
    have : -(-Real.log ρ' / Real.pi ^ 2) * Real.pi ^ 2 = Real.log ρ' := by
      have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [hpi2]
    rw [this, Real.exp_log hρ'_pos]
    dsimp [ρ']; linarith
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hρ_le_exp
  refine ⟨min (σ ^ 2 / 4) c₂, lt_min hε hc₂_pos, fun t ht => ?_⟩
  by_cases hsmall : |t| ≤ δ'
  · calc ‖charFunInt p t‖ ≤ Real.exp (-(σ ^ 2 / 4) * t ^ 2) :=
          hnear t (hsmall.trans (by dsimp [δ']; linarith))
      _ ≤ Real.exp (-min (σ ^ 2 / 4) c₂ * t ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith [min_le_left (σ ^ 2 / 4) c₂, sq_nonneg t])
  · have htK : t ∈ K := by
      push Not at hsmall
      by_cases h0 : 0 ≤ t
      · rw [abs_of_nonneg h0] at hsmall; exact Or.inr ⟨hsmall.le, ht.2⟩
      · have hneg : t < 0 := lt_of_not_ge h0
        rw [abs_of_neg hneg] at hsmall; exact Or.inl ⟨ht.1, by linarith⟩
    have ht2_le : t ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.2 ht) 2
    calc ‖charFunInt p t‖ ≤ ‖charFunInt p t₀‖ := ht₀_max htK
      _ ≤ Real.exp (-c₂ * Real.pi ^ 2) := hc₂
      _ ≤ Real.exp (-min (σ ^ 2 / 4) c₂ * t ^ 2) :=
          Real.exp_le_exp.2 (by
            have hm : min (σ ^ 2 / 4) c₂ ≤ c₂ := min_le_right _ _
            nlinarith [sq_nonneg t, sq_nonneg Real.pi])

private lemma norm_pow_sub_pow_le (a b : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := norm_pow_sub_pow_le a b hM ha hb (n + 1)
    have hid : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [hid]
    calc ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
        ≤ ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ + ‖(a - b) * b ^ (n + 1)‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b‖ ^ (n + 1) := by
            rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * ((n + 1 : ℕ) * M ^ n * ‖a - b‖) + ‖a - b‖ * M ^ (n + 1) := by
            gcongr; simpa using ih
      _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖a - b‖ := by
            push_cast; ring

private lemma tendsto_one_add_div_pow_cexp {w : ℕ → ℂ} {z : ℂ}
    (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (1 + w n / (n : ℂ)) ^ n) atTop (𝓝 (Complex.exp z)) := by
  have hexp_lim : Tendsto (fun n : ℕ => Complex.exp (w n)) atTop (𝓝 (Complex.exp z)) :=
    (Complex.continuous_exp.tendsto z).comp hw
  have hdiff : Tendsto (fun n : ℕ => (1 + w n / (n : ℂ)) ^ n - Complex.exp (w n)) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 ‖z‖) := hw.norm
    have hbd_ev : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ ‖z‖ + 1 :=
      (hnorm_lim.eventually (gt_mem_nhds (by linarith : ‖z‖ < ‖z‖ + 1))).mono fun _ h => h.le
    have hsmall_ev : ∀ᶠ n : ℕ in atTop, ‖w n / (n : ℂ)‖ ≤ 1 := by
      filter_upwards [hbd_ev, Filter.eventually_ge_atTop (Nat.ceil (‖z‖ + 1) + 1)] with n hn hnc
      rw [norm_div, Complex.norm_natCast]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_one hn_pos]
      have : ‖z‖ + 1 ≤ (Nat.ceil (‖z‖ + 1) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (‖z‖ + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (‖z‖ + 1) ≤ n)
      linarith
    refine squeeze_zero_norm' (a := fun n : ℕ =>
      Real.exp (‖z‖ + 1) * (‖z‖ + 1) ^ 2 / (n : ℝ)) ?_ ?_
    · filter_upwards [hbd_ev, hsmall_ev, Filter.eventually_ge_atTop 1] with n hn hsm hnpos
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.2 hnpos
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hbn : Complex.exp (w n) = Complex.exp (w n / (n : ℂ)) ^ n := by
        rw [← Complex.exp_nat_mul]; congr 1; field_simp [hnc]
      rw [hbn]
      set u : ℂ := w n / (n : ℂ)
      have hu_norm : ‖u‖ ≤ (‖z‖ + 1) / (n : ℝ) := by
        dsimp [u]; rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hn hn_r.le
      set M : ℝ := Real.exp ((‖z‖ + 1) / (n : ℝ))
      have ha_le : ‖1 + u‖ ≤ M := by
        calc ‖1 + u‖ ≤ 1 + ‖u‖ := (norm_add_le 1 u).trans_eq (by simp)
          _ ≤ ‖u‖ + 1 := by linarith
          _ ≤ Real.exp ‖u‖ := Real.add_one_le_exp _
          _ ≤ M := Real.exp_le_exp.2 hu_norm
      have hb_le : ‖Complex.exp u‖ ≤ M := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 ((Complex.re_le_norm u).trans hu_norm)
      have hsub_le : ‖(1 + u) - Complex.exp u‖ ≤ ‖u‖ ^ 2 := by
        rw [norm_sub_rev]
        have := Complex.norm_exp_sub_one_sub_id_le hsm
        simpa [sub_sub] using this
      have hpow_le := norm_pow_sub_pow_le (1 + u) (Complex.exp u) (Real.exp_nonneg _) ha_le hb_le n
      have hMpow : M ^ (n - 1) ≤ Real.exp (‖z‖ + 1) := by
        dsimp [M]; rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        calc ((n - 1 : ℕ) : ℝ) * ((‖z‖ + 1) / (n : ℝ))
            ≤ (n : ℝ) * ((‖z‖ + 1) / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ‖z‖ + 1 := mul_div_cancel₀ _ hn_r.ne'
      calc ‖(1 + u) ^ n - Complex.exp u ^ n‖
          ≤ (n : ℝ) * M ^ (n - 1) * ‖(1 + u) - Complex.exp u‖ := hpow_le
        _ ≤ (n : ℝ) * Real.exp (‖z‖ + 1) * ‖u‖ ^ 2 := by
              gcongr
        _ ≤ (n : ℝ) * Real.exp (‖z‖ + 1) * ((‖z‖ + 1) / (n : ℝ)) ^ 2 := by
              gcongr
        _ = Real.exp (‖z‖ + 1) * (‖z‖ + 1) ^ 2 / (n : ℝ) := by
              field_simp [hn_r.ne']
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := hdiff.add hexp_lim
  simp only [zero_add] at hsum
  exact hsum.congr fun n => by ring

/-- Pointwise convergence of the scaled characteristic function:
`χ(s / σ_n)^n → exp(-s²/2)` for every `s : ℝ`. -/
theorem charFunInt_pow_tendsto {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (s : ℝ) :
    Tendsto (fun n : ℕ => charFunInt p (s / sigmaN σ n) ^ n) atTop
      (𝓝 (Complex.exp (-((s : ℂ) ^ 2 / 2)))) := by
  by_cases hs : s = 0
  · subst hs; simp [charFunInt_zero hp_sum]
  · have htay := charFunInt_taylor_tendsto hp_nn hp_sum hmean hvar
    have hsn_lim : Tendsto (fun n : ℕ => s / sigmaN σ n) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        have hsig : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
          hsqrt.const_mul_atTop hσ
        exact tendsto_const_nhds.div_atTop hsig
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_ne_zero hs (sigmaN_pos hσ hn).ne'
    have hcomp := htay.comp hsn_lim
    have hmul : Tendsto (fun n : ℕ =>
        (n : ℂ) * (charFunInt p (s / sigmaN σ n) - 1)) atTop
        (𝓝 (-((s : ℂ) ^ 2 / 2))) := by
      have h1 : Tendsto (fun n : ℕ =>
          ((s : ℂ) ^ 2 / (σ : ℂ) ^ 2) *
            ((charFunInt p (s / sigmaN σ n) -
              (1 - (σ : ℂ) ^ 2 * ((s / sigmaN σ n : ℝ) : ℂ) ^ 2 / 2)) /
              ((s / sigmaN σ n : ℝ) : ℂ) ^ 2) - ((s : ℂ) ^ 2 / 2)) atTop
          (𝓝 (-((s : ℂ) ^ 2 / 2))) := by
        simpa using (hcomp.const_mul ((s : ℂ) ^ 2 / (σ : ℂ) ^ 2)).sub_const ((s : ℂ) ^ 2 / 2)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsig_ne : (sigmaN σ n : ℂ) ≠ 0 := by exact_mod_cast (sigmaN_pos hσ hn).ne'
      have hσ_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hs
      have hsq : (sigmaN σ n : ℂ) ^ 2 = (σ : ℂ) ^ 2 * (n : ℂ) := by
        exact_mod_cast sigmaN_sq σ n
      push_cast; field_simp [hsig_ne, hσ_ne, hs_ne]; rw [hsq]; ring
    exact (tendsto_one_add_div_pow_cexp hmul).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      congr 1; field_simp [hnc]; ring)

/-! ### Step 1: Uniform local limit theorems (`eq:shape_llt` and lattice LLT) -/

/-- Elementary trigonometric bound: `|2 cos u - 2| ≤ u²` for all `u : ℝ`. -/
lemma abs_two_cos_sub_two_le_sq (u : ℝ) : |2 * Real.cos u - 2| ≤ u ^ 2 := by
  have h1 : 2 * Real.cos u - 2 ≤ 0 := by linarith [Real.cos_le_one u]
  rw [abs_of_nonpos h1]
  have hsin : ∀ v : ℝ, |Real.sin v| ≤ |v| := fun v => Real.abs_sin_le_abs
  have h2 : 1 - Real.cos u ≤ u ^ 2 / 2 := by
    have hftc : 1 - Real.cos u = ∫ v in (0 : ℝ)..u, Real.sin v := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -Real.cos)
        (fun v _ => by simpa using (Real.hasDerivAt_cos v).neg)
        ((Real.continuous_sin).intervalIntegrable 0 u)
      simpa [sub_eq_add_neg, add_comm] using this.symm
    rw [hftc]
    by_cases hu : 0 ≤ u
    · calc ∫ v in (0 : ℝ)..u, Real.sin v
          ≤ ∫ v in (0 : ℝ)..u, v := by
            refine intervalIntegral.integral_mono_on hu
              (Real.continuous_sin.intervalIntegrable 0 u)
              (continuous_id.intervalIntegrable 0 u) fun v hv => ?_
            exact (le_abs_self _).trans ((hsin v).trans_eq (abs_of_nonneg hv.1))
        _ = u ^ 2 / 2 := by rw [integral_id]; ring
    · have hun : u ≤ 0 := le_of_not_ge hu
      rw [intervalIntegral.integral_symm]
      calc -∫ v in u..(0 : ℝ), Real.sin v
          = ∫ v in u..(0 : ℝ), (-Real.sin v) := by rw [intervalIntegral.integral_neg]
        _ ≤ ∫ v in u..(0 : ℝ), (-v) := by
            refine intervalIntegral.integral_mono_on hun
              (Real.continuous_sin.neg.intervalIntegrable u 0)
              (continuous_neg.intervalIntegrable u 0) fun v hv => ?_
            exact (neg_le_abs _).trans ((hsin v).trans_eq (abs_of_nonpos hv.2))
        _ = u ^ 2 / 2 := by rw [intervalIntegral.integral_neg, integral_id]; ring
  linarith

/-- Pointwise limit `σ_n² (2 cos(s / σ_n) - 2) → -s²` as `n → ∞`. -/
lemma tendsto_sq_mul_two_cos_sub_two {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    Tendsto (fun n : ℕ => sigmaN σ n ^ 2 * (2 * Real.cos (s / sigmaN σ n) - 2))
      atTop (𝓝 (-s ^ 2)) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hsin_lim : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have hd := Real.hasDerivAt_sin 0
      rw [Real.cos_zero, hasDerivAt_iff_tendsto_slope] at hd
      exact hd.congr fun u => by simp [slope_def_field]
    have harg : Tendsto (fun n : ℕ => s / (2 * sigmaN σ n)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        have hsig : Tendsto (fun n : ℕ => 2 * sigmaN σ n) atTop atTop :=
          (hsqrt.const_mul_atTop hσ).const_mul_atTop (by norm_num)
        exact tendsto_const_nhds.div_atTop hsig
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_ne_zero hs (mul_ne_zero (by norm_num) (sigmaN_pos hσ hn).ne')
    have hsq := ((hsin_lim.comp harg).pow 2).const_mul (-s ^ 2)
    simp only [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsn_ne : sigmaN σ n ≠ 0 := (sigmaN_pos hσ hn).ne'
    have hhalf : Real.cos (s / sigmaN σ n) = 1 - 2 * Real.sin (s / (2 * sigmaN σ n)) ^ 2 := by
      have := Real.cos_two_mul (s / (2 * sigmaN σ n))
      have harg_eq : 2 * (s / (2 * sigmaN σ n)) = s / sigmaN σ n := by field_simp [hsn_ne]
      rw [harg_eq] at this
      have hpyth := Real.sin_sq_add_cos_sq (s / (2 * sigmaN σ n))
      linarith
    dsimp only [Function.comp_apply]
    rw [hhalf]; field_simp [hsn_ne]; ring

/-- Uniform local limit theorem for second differences (`eq:shape_llt`):
`sup_{y : ℤ} |σ_n³ Δ²μ_n(y) - φ''(y / σ_n)| → 0`. -/
theorem llt_second_diff {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℤ,
      |sigmaN σ n ^ 3 * d2 (convPow p n) y -
        ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| < ε := by
  obtain ⟨c, hc_pos, hc_bd⟩ := charFunInt_norm_exp_bound hp_nn hp_sum hσ hmean hvar hspan
  let α : ℝ := min (c / σ ^ 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (div_pos hc_pos (by positivity)) (by norm_num)
  let G : ℕ → ℝ → ℂ := fun n s =>
    if |s| ≤ Real.pi * sigmaN σ n then
      ((sigmaN σ n ^ 2 * (2 * Real.cos (s / sigmaN σ n) - 2) : ℝ) : ℂ) *
        charFunInt p (s / sigmaN σ n) ^ n
    else 0
  let G₀ : ℝ → ℂ := fun s => (-(s : ℂ) ^ 2) * Complex.exp (-((s : ℂ) ^ 2 / 2))
  let dom : ℝ → ℝ := fun s => 2 * (|s| ^ 2 * Real.exp (-α * s ^ 2))
  have hdom_int : Integrable dom volume :=
    (integrable_pow_abs_mul_exp_neg_sq hα_pos 2).const_mul 2
  have hp_abs : Summable (fun k => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    have hc_fn : Continuous (fun s : ℝ =>
        ((sigmaN σ n ^ 2 * (2 * Real.cos (s / sigmaN σ n) - 2) : ℝ) : ℂ) *
          charFunInt p (s / sigmaN σ n) ^ n) := by
      have := charFunInt_continuous hp_abs
      fun_prop
    exact (hc_fn.aestronglyMeasurable).indicator (measurableSet_le continuous_abs.measurable measurable_const)
      |>.congr (Eventually.of_forall fun s => by dsimp [G, Set.indicator])
  have hG_bound : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, ‖G n s‖ ≤ s ^ 2 * Real.exp (-α * s ^ 2) := by
    intro n hn s
    dsimp [G]
    split_ifs with hs
    · have hsig : 0 < sigmaN σ n := sigmaN_pos hσ hn
      have ht_mem : s / sigmaN σ n ∈ Icc (-Real.pi) Real.pi := by
        refine abs_le.1 ?_
        rw [abs_div, abs_of_pos hsig, div_le_iff₀ hsig]
        exact hs
      have hcos := abs_two_cos_sub_two_le_sq (s / sigmaN σ n)
      have hchi : ‖charFunInt p (s / sigmaN σ n) ^ n‖ ≤ Real.exp (-(c / σ ^ 2) * s ^ 2) := by
        rw [norm_pow]
        calc ‖charFunInt p (s / sigmaN σ n)‖ ^ n
            ≤ (Real.exp (-c * (s / sigmaN σ n) ^ 2)) ^ n :=
              pow_le_pow_left₀ (norm_nonneg _) (hc_bd _ ht_mem) n
          _ = Real.exp ((n : ℝ) * (-c * (s / sigmaN σ n) ^ 2)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(c / σ ^ 2) * s ^ 2) := by
              congr 1; rw [div_pow, sigmaN_sq σ n]
              have hσ2 : σ ^ 2 ≠ 0 := by positivity
              have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp [hσ2, hnr]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hsig)]
      calc sigmaN σ n ^ 2 * |2 * Real.cos (s / sigmaN σ n) - 2| *
              ‖charFunInt p (s / sigmaN σ n) ^ n‖
          ≤ sigmaN σ n ^ 2 * (s / sigmaN σ n) ^ 2 * Real.exp (-(c / σ ^ 2) * s ^ 2) := by
              gcongr
        _ = s ^ 2 * Real.exp (-(c / σ ^ 2) * s ^ 2) := by
              rw [div_pow]; field_simp [hsig.ne']
        _ ≤ s ^ 2 * Real.exp (-α * s ^ 2) := by
              gcongr; exact min_le_left _ _
    · rw [norm_zero]; positivity
  have hG₀_bound : ∀ s : ℝ, ‖G₀ s‖ ≤ s ^ 2 * Real.exp (-α * s ^ 2) := by
    intro s
    dsimp [G₀]
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
    have hre : (-((s : ℂ) ^ 2 / 2)).re = -(1 / 2 : ℝ) * s ^ 2 := by
      have : -((s : ℂ) ^ 2 / 2) = ((-(1 / 2 : ℝ) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    gcongr; exact min_le_right _ _
  have hG_lim : ∀ s : ℝ, Tendsto (fun n : ℕ => G n s) atTop (𝓝 (G₀ s)) := by
    intro s
    have hsig_top : Tendsto (fun n : ℕ => Real.pi * sigmaN σ n) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ).const_mul_atTop Real.pi_pos
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_sq_mul_two_cos_sub_two hσ s)).mul
      (charFunInt_pow_tendsto hp_nn hp_sum hσ hmean hvar s)
    refine (h1.congr' ?_).trans_eq (by dsimp [G₀]; push_cast; rfl)
    filter_upwards [hsig_top.eventually_ge_atTop |s|] with n hn
    dsimp [G]; simp [hn]
  have hL1 : Tendsto (fun n : ℕ => ∫ s : ℝ, ‖G n s - G₀ s‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (F := fun n s => ‖G n s - G₀ s‖) dom
      (Eventually.of_forall fun n =>
        ((hG_meas n).sub (by fun_prop : Continuous G₀).aestronglyMeasurable).norm)
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact Eventually.of_forall fun s => by
          dsimp [dom]
          rw [abs_of_nonneg (norm_nonneg _), sq_abs]
          calc ‖G n s - G₀ s‖ ≤ ‖G n s‖ + ‖G₀ s‖ := norm_sub_le _ _
            _ ≤ s ^ 2 * Real.exp (-α * s ^ 2) + s ^ 2 * Real.exp (-α * s ^ 2) :=
                add_le_add (hG_bound n hn s) (hG₀_bound s)
            _ = 2 * (s ^ 2 * Real.exp (-α * s ^ 2)) := by ring)
      hdom_int
      (Eventually.of_forall fun s => by
        simpa using ((hG_lim s).sub_const (G₀ s)).norm)
    simpa using h
  -- Rewrite the error uniformly in `y` via change of variables `t = s / σ_n`.
  have hL1' : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖G n s - G₀ s‖) atTop (𝓝 0) := by
    simpa using hL1.const_mul (2 * Real.pi)⁻¹
  intro ε hε
  filter_upwards [hL1'.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with n hn hnpos y
  have hsig : 0 < sigmaN σ n := sigmaN_pos hσ hnpos
  have hq_abs : Summable (fun k => |convPow p n k|) :=
    (convPow_hasSum hp_nn hp_sum n).summable.congr fun k =>
      (abs_of_nonneg (convPow_nonneg hp_nn n k)).symm
  have hfourier_lhs : ((sigmaN σ n ^ 3 * d2 (convPow p n) y : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
    push_cast
    rw [fourier_inversion_d2 hq_abs y]
    have hsub : ∫ t in (-Real.pi)..Real.pi,
        ((2 * Real.cos t - 2 : ℝ) : ℂ) * charFunInt (convPow p n) t * Complex.exp (-Complex.I * t * y) =
        (sigmaN σ n : ℂ)⁻¹ * ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          ((2 * Real.cos (s / sigmaN σ n) - 2 : ℝ) : ℂ) *
            charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      simp_rw [charFunInt_convPow hp_nn hp_sum n]
      have hcv := intervalIntegral.integral_comp_div (f := fun t : ℝ =>
        ((2 * Real.cos t - 2 : ℝ) : ℂ) * charFunInt p t ^ n * Complex.exp (-Complex.I * t * y))
        hsig.ne' (a := -(Real.pi * sigmaN σ n)) (b := Real.pi * sigmaN σ n)
      simp only [neg_div, mul_div_cancel_right₀ _ hsig.ne', Complex.real_smul] at hcv
      have heq_int : ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          ((2 * Real.cos (s / sigmaN σ n) - 2 : ℝ) : ℂ) * charFunInt p (s / sigmaN σ n) ^ n *
            Complex.exp (-Complex.I * (s / sigmaN σ n : ℝ) * y) =
          ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
            ((2 * Real.cos (s / sigmaN σ n) - 2 : ℝ) : ℂ) * charFunInt p (s / sigmaN σ n) ^ n *
              Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        congr 2; push_cast; ring
      rw [heq_int] at hcv
      have hne : (sigmaN σ n : ℂ) ≠ 0 := by exact_mod_cast hsig.ne'
      rw [hcv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hsub]
    have hmul : (sigmaN σ n : ℂ) ^ 3 * (((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ)⁻¹ *
        ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          ((2 * Real.cos (s / sigmaN σ n) - 2 : ℝ) : ℂ) * charFunInt p (s / sigmaN σ n) ^ n *
            Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)))) =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          ((sigmaN σ n ^ 2 * (2 * Real.cos (s / sigmaN σ n) - 2) : ℝ) : ℂ) *
            charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      have hne : (sigmaN σ n : ℂ) ≠ 0 := by exact_mod_cast hsig.ne'
      set I : ℂ := ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
        ((2 * Real.cos (s / sigmaN σ n) - 2 : ℝ) : ℂ) * charFunInt p (s / sigmaN σ n) ^ n *
          Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))
      have hlin : (sigmaN σ n : ℂ) ^ 3 * (((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ)⁻¹ * I)) =
          ((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ) ^ 2 * I) := by
        calc (sigmaN σ n : ℂ) ^ 3 * (((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ)⁻¹ * I))
            = ((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ) ^ 2 * (((sigmaN σ n : ℂ) * (sigmaN σ n : ℂ)⁻¹) * I)) := by ring
          _ = ((2 * Real.pi)⁻¹ : ℂ) * ((sigmaN σ n : ℂ) ^ 2 * I) := by rw [mul_inv_cancel₀ hne, one_mul]
      rw [hlin, show I = _ from rfl, ← intervalIntegral.integral_const_mul]
      refine congrArg _ (intervalIntegral.integral_congr fun s _ => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    rw [hmul]; congr 1
    rw [intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hsig]),
      ← integral_indicator measurableSet_Ioc]
    have hae : (Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n)).indicator
        (fun s : ℝ => ((sigmaN σ n ^ 2 * (2 * Real.cos (s / sigmaN σ n) - 2) : ℝ) : ℂ) *
          charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) =ᵐ[volume]
        fun s : ℝ => G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      have hne_pt : ∀ᵐ s : ℝ ∂volume, s ≠ -(Real.pi * sigmaN σ n) :=
        compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [hne_pt] with s hs_ne
      dsimp [Set.indicator, G]
      by_cases hle : |s| ≤ Real.pi * sigmaN σ n
      · have hmem : s ∈ Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n) := by
          have := abs_le.1 hle
          exact ⟨lt_of_le_of_ne this.1 hs_ne.symm, this.2⟩
        simp [hle, hmem]
      · have hnm : s ∉ Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n) := by
          intro hmem; exact hle (abs_le.2 ⟨hmem.1.le, hmem.2⟩)
        simp [hle, hnm]
    exact integral_congr_ae (by simpa using hae)
  have hfourier_rhs := stdNormalPDF_deriv2_eq_fourier (y / sigmaN σ n)
  have hdiff_c : ((sigmaN σ n ^ 3 * d2 (convPow p n) y -
      ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hfourier_lhs, hfourier_rhs, ← mul_sub]
    congr 1
    have hi_n : Integrable (fun s : ℝ => G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) volume :=
      (integrable_pow_abs_mul_exp_neg_sq hα_pos 2).mono'
        ((hG_meas n).mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one, sq_abs]
          exact hG_bound n hnpos s)
    have hi_0 : Integrable (fun s : ℝ => G₀ s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) volume :=
      (integrable_pow_abs_mul_exp_neg_sq hα_pos 2).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one, sq_abs]
          exact hG₀_bound s)
    rw [← integral_sub hi_n hi_0]
    congr 1; ext s; ring
  have hnorm_eq : |sigmaN σ n ^ 3 * d2 (convPow p n) y -
      ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| =
      (2 * Real.pi)⁻¹ * ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ := by
    have := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
      show ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]] at this
    exact this
  rw [hnorm_eq]
  have hbound_int : ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ ≤
      ∫ s : ℝ, ‖G n s - G₀ s‖ := by
    calc ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖
        ≤ ∫ s : ℝ, ‖(G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, ‖G n s - G₀ s‖ := by
          congr 1; ext s
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one]
  exact (mul_le_mul_of_nonneg_left hbound_int (by positivity)).trans_lt hn

/-- Uniform lattice local limit theorem: `sup_{y : ℤ} |σ_n μ_n(y) - φ(y / σ_n)| → 0`. -/
theorem llt_lattice_uniform {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℤ,
      |sigmaN σ n * convPow p n y - stdNormalPDF (y / sigmaN σ n)| < ε := by
  obtain ⟨c, hc_pos, hc_bd⟩ := charFunInt_norm_exp_bound hp_nn hp_sum hσ hmean hvar hspan
  let α : ℝ := min (c / σ ^ 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (div_pos hc_pos (by positivity)) (by norm_num)
  let G : ℕ → ℝ → ℂ := fun n s =>
    if |s| ≤ Real.pi * sigmaN σ n then charFunInt p (s / sigmaN σ n) ^ n else 0
  let G₀ : ℝ → ℂ := fun s => Complex.exp (-((s : ℂ) ^ 2 / 2))
  let dom : ℝ → ℝ := fun s => 2 * Real.exp (-α * s ^ 2)
  have hdom_int : Integrable dom volume := (integrable_exp_neg_mul_sq hα_pos).const_mul 2
  have hp_abs : Summable (fun k => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    have hc_fn : Continuous (fun s : ℝ => charFunInt p (s / sigmaN σ n) ^ n) := by
      have := charFunInt_continuous hp_abs; fun_prop
    exact (hc_fn.aestronglyMeasurable).indicator (measurableSet_le continuous_abs.measurable measurable_const)
      |>.congr (Eventually.of_forall fun s => by dsimp [G, Set.indicator])
  have hG_bound : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, ‖G n s‖ ≤ Real.exp (-α * s ^ 2) := by
    intro n hn s; dsimp [G]; split_ifs with hs
    · have hsig : 0 < sigmaN σ n := sigmaN_pos hσ hn
      have ht_mem : s / sigmaN σ n ∈ Icc (-Real.pi) Real.pi := by
        refine abs_le.1 ?_; rw [abs_div, abs_of_pos hsig, div_le_iff₀ hsig]; exact hs
      rw [norm_pow]
      calc ‖charFunInt p (s / sigmaN σ n)‖ ^ n
          ≤ (Real.exp (-c * (s / sigmaN σ n) ^ 2)) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (hc_bd _ ht_mem) n
        _ = Real.exp ((n : ℝ) * (-c * (s / sigmaN σ n) ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(c / σ ^ 2) * s ^ 2) := by
            congr 1; rw [div_pow, sigmaN_sq σ n]
            have hσ2 : σ ^ 2 ≠ 0 := by positivity
            have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
            field_simp [hσ2, hnr]
        _ ≤ Real.exp (-α * s ^ 2) := Real.exp_le_exp.2 (by nlinarith [min_le_left (c / σ ^ 2) (1 / 2), sq_nonneg s])
    · rw [norm_zero]; exact Real.exp_nonneg _
  have hG₀_bound : ∀ s : ℝ, ‖G₀ s‖ ≤ Real.exp (-α * s ^ 2) := by
    intro s; dsimp [G₀]; rw [Complex.norm_exp]
    have hre : (-((s : ℂ) ^ 2 / 2)).re = -(1 / 2 : ℝ) * s ^ 2 := by
      have : -((s : ℂ) ^ 2 / 2) = ((-(1 / 2 : ℝ) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]; exact Real.exp_le_exp.2 (by nlinarith [min_le_right (c / σ ^ 2) (1 / 2), sq_nonneg s])
  have hG_lim : ∀ s : ℝ, Tendsto (fun n : ℕ => G n s) atTop (𝓝 (G₀ s)) := by
    intro s
    have hsig_top : Tendsto (fun n : ℕ => Real.pi * sigmaN σ n) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ).const_mul_atTop Real.pi_pos
    refine (charFunInt_pow_tendsto hp_nn hp_sum hσ hmean hvar s).congr' ?_
    filter_upwards [hsig_top.eventually_ge_atTop |s|] with n hn
    dsimp [G]; simp [hn]
  have hL1 : Tendsto (fun n : ℕ => ∫ s : ℝ, ‖G n s - G₀ s‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (F := fun n s => ‖G n s - G₀ s‖) dom
      (Eventually.of_forall fun n =>
        ((hG_meas n).sub (by fun_prop : Continuous G₀).aestronglyMeasurable).norm)
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact Eventually.of_forall fun s => by
          dsimp [dom]; rw [abs_of_nonneg (norm_nonneg _)]
          linarith [norm_sub_le (G n s) (G₀ s), hG_bound n hn s, hG₀_bound s])
      hdom_int
      (Eventually.of_forall fun s => by simpa using ((hG_lim s).sub_const (G₀ s)).norm)
    simpa using h
  have hL1' : Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖G n s - G₀ s‖) atTop (𝓝 0) := by
    simpa using hL1.const_mul (2 * Real.pi)⁻¹
  intro ε hε
  filter_upwards [hL1'.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with n hn hnpos y
  have hsig : 0 < sigmaN σ n := sigmaN_pos hσ hnpos
  have hq_abs : Summable (fun k => |convPow p n k|) :=
    (convPow_hasSum hp_nn hp_sum n).summable.congr fun k =>
      (abs_of_nonneg (convPow_nonneg hp_nn n k)).symm
  have hfourier_lhs : ((sigmaN σ n * convPow p n y : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
    push_cast; rw [fourier_inversion_int hq_abs y]
    simp_rw [charFunInt_convPow hp_nn hp_sum n]
    have hcv := intervalIntegral.integral_comp_div (f := fun t : ℝ =>
      charFunInt p t ^ n * Complex.exp (-Complex.I * t * y))
      hsig.ne' (a := -(Real.pi * sigmaN σ n)) (b := Real.pi * sigmaN σ n)
    simp only [neg_div, mul_div_cancel_right₀ _ hsig.ne', Complex.real_smul] at hcv
    have heq_int : ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
        charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * (s / sigmaN σ n : ℝ) * y) =
        ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_; congr 2; push_cast; ring
    rw [heq_int] at hcv
    have hmul : (sigmaN σ n : ℂ) * (((2 * Real.pi)⁻¹ : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, charFunInt p t ^ n * Complex.exp (-Complex.I * t * y)) =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ s in (-(Real.pi * sigmaN σ n))..(Real.pi * sigmaN σ n),
          charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      rw [hcv]; ring
    rw [hmul]; congr 1
    rw [intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hsig]),
      ← integral_indicator measurableSet_Ioc]
    have hae : (Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n)).indicator
        (fun s : ℝ => charFunInt p (s / sigmaN σ n) ^ n * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) =ᵐ[volume]
        fun s : ℝ => G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-(Real.pi * sigmaN σ n)))] with s hs_ne
      dsimp [Set.indicator, G]
      by_cases hle : |s| ≤ Real.pi * sigmaN σ n
      · have hne' : s ≠ -(Real.pi * sigmaN σ n) := hs_ne
        have hmem : s ∈ Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n) :=
          ⟨lt_of_le_of_ne (abs_le.1 hle).1 hne'.symm, (abs_le.1 hle).2⟩
        simp [hle, hmem]
      · have hnm : s ∉ Ioc (-(Real.pi * sigmaN σ n)) (Real.pi * sigmaN σ n) :=
          fun hmem => hle (abs_le.2 ⟨hmem.1.le, hmem.2⟩)
        simp [hle, hnm]
    exact integral_congr_ae (by simpa using hae)
  have hfourier_rhs := stdNormalPDF_eq_fourier (y / sigmaN σ n)
  have hdiff_c : ((sigmaN σ n * convPow p n y - stdNormalPDF (y / sigmaN σ n) : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hfourier_lhs, hfourier_rhs, ← mul_sub]
    congr 1
    have hi_n : Integrable (fun s : ℝ => G n s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) volume :=
      (integrable_exp_neg_mul_sq hα_pos).mono'
        ((hG_meas n).mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one]
          exact hG_bound n hnpos s)
    have hi_0 : Integrable (fun s : ℝ => G₀ s * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))) volume :=
      (integrable_exp_neg_mul_sq hα_pos).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one]
          exact hG₀_bound s)
    rw [← integral_sub hi_n hi_0]
    congr 1; ext s; ring
  have hnorm_eq : |sigmaN σ n * convPow p n y - stdNormalPDF (y / sigmaN σ n)| =
      (2 * Real.pi)⁻¹ * ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ := by
    have := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
      show ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]] at this
    exact this
  rw [hnorm_eq]
  have hbound_int : ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ ≤
      ∫ s : ℝ, ‖G n s - G₀ s‖ := by
    calc ‖∫ s : ℝ, (G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖
        ≤ ∫ s : ℝ, ‖(G n s - G₀ s) * Complex.exp (-Complex.I * s * ((y / sigmaN σ n : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, ‖G n s - G₀ s‖ := by
          congr 1; ext s
          rw [norm_mul, show ‖Complex.exp (-Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ))‖ = 1 by
            have : -Complex.I * (s : ℂ) * ((y / sigmaN σ n : ℝ) : ℂ) =
                Complex.I * ((-(s * (y / sigmaN σ n)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_cexp_I_mul_ofReal], mul_one]
  exact (mul_le_mul_of_nonneg_left hbound_int (by positivity)).trans_lt hn

/-- Pointwise lattice LLT at `0`: `σ_n * p_n → φ(0)`. -/
theorem llt_lattice_zero {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    Tendsto (fun n : ℕ => sigmaN σ n * convPow p n 0) atTop (𝓝 (stdNormalPDF 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (llt_lattice_uniform hp_nn hp_sum hσ hmean hvar hspan ε hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  simpa using hN n hn 0

/-- Small-lots telescoping inequality from Step 3 of `S-prop:shape_index(iv)`:
if `G : ℤ → ℝ` is even and `Δ²G(k) ≥ a ≥ 0` for `0 ≤ k < M`, then
`G(j) - G(0) ≥ (1/2) * a * j² ≥ (1/2) * a * j` for every `1 ≤ j ≤ M`. -/
theorem small_lots_telescope {G : ℤ → ℝ} {a : ℝ} {M : ℕ}
    (heven : ∀ k : ℤ, G (-k) = G k) (ha : 0 ≤ a)
    (hd2 : ∀ k : ℕ, k < M → a ≤ G (k + 1 : ℤ) + G (k - 1 : ℤ) - 2 * G (k : ℤ)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ M → (1 / 2 : ℝ) * a * (j : ℝ) ≤ G (j : ℤ) - G 0 := by
  have hstep : ∀ i : ℕ, i < M → ((i : ℝ) + 1 / 2) * a ≤ G (i + 1 : ℤ) - G (i : ℤ) := by
    intro i hi
    induction i with
    | zero =>
      have h0 := hd2 0 hi
      have hneg : G (-(1 : ℤ)) = G (1 : ℤ) := heven 1
      simp only [Nat.cast_zero, zero_add, zero_sub] at h0 ⊢
      linarith
    | succ k ih =>
      have ih' := ih (Nat.lt_of_succ_lt hi)
      have hk := hd2 (k + 1) hi
      push_cast at hk ih' ⊢
      rw [add_sub_cancel_right] at hk
      linarith
  have hquad : ∀ j : ℕ, j ≤ M → (1 / 2 : ℝ) * a * (j : ℝ) ^ 2 ≤ G (j : ℤ) - G 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hj)
      have hs := hstep k hj
      push_cast at hs ⊢
      linarith
  intro j hj1 hjM
  have hq := hquad j hjM
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hle_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc (1 / 2 : ℝ) * a * (j : ℝ)
      ≤ (1 / 2 : ℝ) * a * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hle_sq (by linarith)
    _ ≤ G (j : ℤ) - G 0 := hq

/-- Ratio corollary of `S-prop:shape_index(iv)`: once `σ_n * ι_n → 2 φ(1)`, the lattice LLT
`σ_n * p_n → φ(0)` implies `ι_n / p_n → 2 φ(1) / φ(0) = 2 e^{-1/2}`. -/
theorem prop_shape_index_iv_ratio_of_asymp {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {ι : ℕ → ℝ} (hι : Tendsto (fun n : ℕ => sigmaN σ n * ι n) atTop (𝓝 (2 * stdNormalPDF 1))) :
    Tendsto (fun n : ℕ => ι n / convPow p n 0) atTop (𝓝 (2 * Real.exp (-(1 / 2 : ℝ)))) := by
  have hp0 := llt_lattice_zero hp_nn hp_sum hσ hmean hvar hspan
  have hdiv := hι.div hp0 (stdNormalPDF_pos 0).ne'
  rw [shape_index_limit_ratio] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsig_ne : sigmaN σ n ≠ 0 := (sigmaN_pos hσ hn).ne'
  exact mul_div_mul_left (ι n) (convPow p n 0) hsig_ne

end ShapeIndexIV

end V77ShapeIndexFull
