import Mathlib
import Proofs.Formal.V77_PriceLaws

/-!
# Main Proposition `n:target`: the printed test counts `2.03 × 10⁶` and `2.88 × 10⁶`, from first principles

The illustration (Supplement, "idealized-test DGP" of Main Figure `fig:intervention`): `K = 2`, `a = 0.30`,
`κW = 0.10`, `r_c = 0.50`, `Δη = 0.05`, `σ = 0.02`, a unit reset shock and `L = 30` recorded lags. Economy `M₁` is the
Gauss pair (weights `1/2, 1/2` at `r_c ± Δη/√3`), economy `M₂` the Gauss–Radau pair (weights `1/4, 3/4` at
`r_c - Δη`, `r_c + Δη/3`).

* `neyman_pearson_sum`: for two product-Gaussian records with a common variance, no test has a smaller sum of the two
  error probabilities than the likelihood-ratio test, whose two errors both equal `Φ(-δ/2)`.
* `tests_iff`: with `N` independent records, a test with both errors at most `α` exists **if and only if**
  `N ≥ (2 z σ)²/‖h(M₁) - h(M₂)‖²`, where `Φ(z) = 1 - α`. This is the paper's formula, for every test.
* `quantile95`, `quantile975`: `1.6443 < z_{0.95} < 1.6481` and `1.9592 < z_{0.975} < 1.9624`, proved from the series of
  the exponential and Mathlib's bounds on `π`.
* `gap_bounds`: the exact 30-lag response gap `‖h(M₁) - h(M₂)‖²`, computed in rational arithmetic by the kernel.
* `count_95`: with both errors at most `5%`, `2 025 000` records never suffice and `2 035 000` do: `2.03 × 10⁶`.
* `count_975`: with both errors at most `2.5%`, `2 875 000` records never suffice and `2 885 000` do: `2.88 × 10⁶`.
* `printed_formula`: the printed `z = 1.645` and `z = 1.96` give `2.0272 × 10⁶` and `2.8779 × 10⁶`.
* `halt_other`: halting the other group of `M₁` leaves `0.406`.
The budgets, halts and the uniform cut are in `MF_Gaps.two_market_example`.
-/

namespace V77Target

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### The standard normal distribution function -/

/-- Standard normal distribution function. -/
noncomputable def Phi (z : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic z)

lemma Phi_strictMono : StrictMono Phi := by
  intro x y hxy
  unfold Phi
  have hd : Set.Iic y = Set.Iic x ∪ Set.Ioc x y := (Set.Iic_union_Ioc_eq_Iic hxy.le).symm
  rw [hd, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have h1 : (gaussianReal 0 1) (Set.Ioc x y) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this; linarith
  have : 0 < (gaussianReal 0 1).real (Set.Ioc x y) := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  linarith

/-- `s²` as a variance. -/
noncomputable def vsq (s : ℝ) : ℝ≥0 := (s ^ 2).toNNReal

@[simp] lemma coe_vsq (s : ℝ) : (vsq s : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)

lemma vsq_ne_zero {s : ℝ} (hs : s ≠ 0) : vsq s ≠ 0 := by
  intro h; have := congrArg NNReal.toReal h; rw [coe_vsq] at this; exact hs (by simpa using this)

lemma vsq_one : vsq 1 = 1 := by ext; simp

lemma gauss_singleton (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) : gaussianReal μ v {x} = 0 :=
  gaussianReal_absolutelyContinuous μ hv (by simp)

/-- `P(X ≥ τ) = Φ((μ - τ)/s)` for `X ~ N(μ, s²)`. -/
lemma gauss_Ici (μ τ : ℝ) {s : ℝ} (hs : 0 < s) :
    (gaussianReal μ (vsq s)).real (Set.Ici τ) = Phi ((μ - τ) / s) := by
  have h : gaussianReal μ (vsq s) = (gaussianReal 0 1).map (fun x => μ - s * x) := by
    have e : (fun x : ℝ => μ - s * x) = (fun x => μ + x) ∘ fun x => (-s) * x := by funext x; simp; ring
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp
  rw [h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  unfold Phi; congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- `P(X < τ) = Φ((τ - μ)/s)`. -/
lemma gauss_Iio (μ τ : ℝ) {s : ℝ} (hs : 0 < s) :
    (gaussianReal μ (vsq s)).real (Set.Iio τ) = Phi ((τ - μ) / s) := by
  have h : gaussianReal μ (vsq s) = (gaussianReal 0 1).map (fun x => μ + s * x) := by
    have e : (fun x : ℝ => μ + s * x) = (fun x => μ + x) ∘ fun x => s * x := by funext x; simp
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp
  rw [h, map_measureReal_apply (by fun_prop) measurableSet_Iio]
  have e : (fun x => μ + s * x) ⁻¹' Set.Iio τ = Set.Iio ((τ - μ) / s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [e]; unfold Phi
  rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton _), measureReal_def (s := {_}),
    gauss_singleton _ one_ne_zero]; simp

lemma Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  have h1 := gauss_Ici 0 z one_pos
  have h2 := gauss_Iio 0 z one_pos
  have h3 : (gaussianReal 0 (vsq 1)).real (Set.Ici z) =
      1 - (gaussianReal 0 (vsq 1)).real (Set.Iio z) := by
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  rw [h1, h2] at h3; simpa using h3

lemma Phi_zero : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith

/-! ### The likelihood-ratio test for product-Gaussian records -/

variable {ι : Type*} [Fintype ι]

/-- Independent Gaussian coordinates with means `m` and common variance `v`. -/
noncomputable def rec (m : ι → ℝ) (v : ℝ≥0) : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (m i) v

instance (m : ι → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (rec m v) := by unfold rec; infer_instance

/-- Law of a linear statistic. -/
lemma rec_linear (m c : ι → ℝ) (v : ℝ≥0) :
    (rec m v).map (fun x => ∑ i, c i * x i) = gaussianReal (∑ i, c i * m i) (∑ i, vsq (c i) * v) := by
  classical
  have hind : iIndepFun (fun i (x : ι → ℝ) => c i * x i) (rec m v) :=
    iIndepFun_pi (X := fun i (y : ℝ) => c i * y) fun i => by fun_prop
  have hl : ∀ i, (rec m v).map (fun x => c i * x i) = gaussianReal (c i * m i) (vsq (c i) * v) := by
    intro i
    have e : (fun x : ι → ℝ => c i * x i) = (fun y => c i * y) ∘ fun x => x i := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have : (rec m v).map (fun x => x i) = gaussianReal (m i) v := (measurePreserving_eval _ i).map_eq
    rw [this, gaussianReal_map_const_mul]
    congr 1; ext; simp
  have key : ∀ s : Finset ι, (rec m v).map (fun x => ∑ i ∈ s, c i * x i) =
      gaussianReal (∑ i ∈ s, c i * m i) (∑ i ∈ s, vsq (c i) * v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [gaussianReal_zero_var, Measure.map_const]
    | insert i s hi ih =>
      have hI : IndepFun (fun x : ι → ℝ => c i * x i) (fun x => ∑ j ∈ s, c j * x j) (rec m v) := by
        have := (hind.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hi).symm
        convert this using 1
        funext x; simp
      have hm1 : Measurable fun x : ι → ℝ => c i * x i := measurable_const.mul (measurable_pi_apply i)
      have hm2 : Measurable fun x : ι → ℝ => ∑ j ∈ s, c j * x j :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
      have hX : HasLaw (fun x : ι → ℝ => c i * x i) _ (rec m v) := ⟨hm1.aemeasurable, hl i⟩
      have hY : HasLaw (fun x : ι → ℝ => ∑ j ∈ s, c j * x j) _ (rec m v) := ⟨hm2.aemeasurable, ih⟩
      have := gaussianReal_add_gaussianReal_of_indepFun hI hX hY
      simp only [sum_insert hi]
      exact this
  exact key univ

/-- One-coordinate likelihood ratio. -/
lemma gauss_ratio (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m₁ v = (gaussianReal m₀ v).withDensity
      fun x => ENNReal.ofReal (Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2) / v)) := by
  rw [gaussianReal_of_var_ne_zero m₁ hv, gaussianReal_of_var_ne_zero m₀ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1; funext x
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1; unfold gaussianPDFReal
  rw [mul_assoc (√(2 * Real.pi * v))⁻¹, ← Real.exp_add]; congr 2; field_simp; ring

/-- Joint likelihood ratio. -/
lemma rec_ratio (m₀ m₁ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    rec m₁ v = (rec m₀ v).withDensity
      fun x => ENNReal.ofReal (Real.exp (∑ i, (m₁ i - m₀ i) * (x i - (m₀ i + m₁ i) / 2) / v)) := by
  classical
  set f : ι → ℝ → ℝ≥0∞ := fun i y => ENNReal.ofReal (Real.exp ((m₁ i - m₀ i) * (y - (m₀ i + m₁ i) / 2) / v))
  have hf : ∀ i, Measurable (f i) := fun i => by fun_prop
  have e : (fun x : ι → ℝ => ENNReal.ofReal (Real.exp (∑ i, (m₁ i - m₀ i) * (x i - (m₀ i + m₁ i) / 2) / v))) =
      fun x => ∏ i, f i (x i) := by
    funext x; rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  rw [e]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e2 : (Set.univ.pi s).indicator (fun x : ι → ℝ => ∏ i, f i (x i)) = fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [e2]
  have hg : ∀ i, Measurable ((s i).indicator (f i)) := fun i => (hf i).indicator (hs i)
  have hind : iIndepFun (fun i (x : ι → ℝ) => (s i).indicator (f i) (x i)) (rec m₀ v) :=
    iIndepFun_pi (X := fun i => (s i).indicator (f i)) fun i => (hg i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hind fun i => (hg i).comp (measurable_pi_apply i)]
  refine prod_congr rfl fun i _ => ?_
  have hmp : MeasurePreserving (fun x : ι → ℝ => x i) (rec m₀ v) (gaussianReal (m₀ i) v) := measurePreserving_eval _ i
  rw [hmp.lintegral_comp (hg i), lintegral_indicator (hs i), gauss_ratio (m₀ i) (m₁ i) hv, withDensity_apply _ (hs i)]

/-- Squared distance of two mean vectors. -/
def gap (m₀ m₁ : ι → ℝ) : ℝ := ∑ i, (m₁ i - m₀ i) ^ 2

/-- Acceptance region of the likelihood-ratio test that decides for `m₁`. -/
def lrt (m₀ m₁ : ι → ℝ) : Set (ι → ℝ) := {x | ∑ i, (m₁ i - m₀ i) * ((m₀ i + m₁ i) / 2) ≤ ∑ i, (m₁ i - m₀ i) * x i}

omit [Fintype ι] in
lemma lrt_measurable [Fintype ι] (m₀ m₁ : ι → ℝ) : MeasurableSet (lrt m₀ m₁) :=
  measurableSet_le measurable_const (by fun_prop)

/-- Both errors of the likelihood-ratio test equal `Φ(-δ/2)`, `δ = ‖m₁ - m₀‖/σ`. -/
lemma lrt_errors (m₀ m₁ : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hg : 0 < gap m₀ m₁) :
    (rec m₀ (vsq σ)).real (lrt m₀ m₁) = Phi (-(√(gap m₀ m₁) / σ / 2)) ∧
    (rec m₁ (vsq σ)).real (lrt m₀ m₁)ᶜ = Phi (-(√(gap m₀ m₁) / σ / 2)) := by
  set c : ι → ℝ := fun i => m₁ i - m₀ i
  set τ := ∑ i, c i * ((m₀ i + m₁ i) / 2)
  set d := √(gap m₀ m₁) with hd
  have hdpos : 0 < d := Real.sqrt_pos.2 hg
  have hd2 : d ^ 2 = gap m₀ m₁ := Real.sq_sqrt hg.le
  have hvar : (∑ i, vsq (c i) * (vsq σ) : ℝ≥0) = (vsq (d * σ)) := by
    ext; push_cast; simp only [coe_vsq]; rw [← sum_mul, mul_pow, hd2]; rfl
  have hpos : 0 < d * σ := mul_pos hdpos hσ
  have hlin : ∀ m : ι → ℝ, (rec m (vsq σ)).map (fun x => ∑ i, c i * x i) =
      gaussianReal (∑ i, c i * m i) (vsq (d * σ)) := fun m => by rw [rec_linear, hvar]
  have h0 : ∑ i, c i * m₀ i - τ = -(d ^ 2 / 2) := by
    rw [hd2]; unfold gap; rw [← sum_sub_distrib, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp only [c]; ring
  have h1 : τ - ∑ i, c i * m₁ i = -(d ^ 2 / 2) := by
    rw [hd2]; unfold gap; rw [← sum_sub_distrib, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp only [c]; ring
  constructor
  · have : lrt m₀ m₁ = (fun x => ∑ i, c i * x i) ⁻¹' Set.Ici τ := rfl
    rw [this, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, hlin, gauss_Ici _ _ hpos, h0]
    congr 1; field_simp
  · have : (lrt m₀ m₁)ᶜ = (fun x => ∑ i, c i * x i) ⁻¹' Set.Iio τ := by
      ext x; simp only [lrt, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage, Set.mem_Iio]; rfl
    rw [this, ← map_measureReal_apply (by fun_prop) measurableSet_Iio, hlin, gauss_Iio _ _ hpos, h1]
    congr 1; field_simp

/-- **Neyman–Pearson.** Every test has sum of errors at least that of the likelihood-ratio test, `2Φ(-δ/2)`. -/
theorem neyman_pearson_sum (m₀ m₁ : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hg : 0 < gap m₀ m₁) {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) :
    2 * Phi (-(√(gap m₀ m₁) / σ / 2)) ≤
      (rec m₀ (vsq σ)).real E + (rec m₁ (vsq σ)).real Eᶜ := by
  set v : ℝ≥0 := (vsq σ) with hvdef
  have hv : v ≠ 0 := vsq_ne_zero hσ.ne'
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  obtain ⟨e0, e1⟩ := lrt_errors m₀ m₁ hσ hg
  set A := lrt m₀ m₁
  have hA : MeasurableSet A := lrt_measurable m₀ m₁
  set P := rec m₀ v
  set L : (ι → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (Real.exp (∑ i, (m₁ i - m₀ i) * (x i - (m₀ i + m₁ i) / 2) / v)) with hL
  have hLm : Measurable L := by fun_prop
  have hP1 : ∀ F, MeasurableSet F → rec m₁ v F = ∫⁻ x in F, L x ∂P := fun F hF => by
    rw [rec_ratio m₀ m₁ hv, withDensity_apply _ hF]
  have hmem : ∀ x, x ∈ A ↔ 1 ≤ L x := by
    intro x
    rw [hL]; simp only [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    rw [← sum_div, le_div_iff₀ hv0, zero_mul]
    simp only [mul_sub, sum_sub_distrib, sub_nonneg]; rfl
  have hsplit : ∀ F, MeasurableSet F → P F + rec m₁ v Fᶜ = ∫⁻ x in F, 1 ∂P + ∫⁻ x in Fᶜ, L x ∂P := fun F hF => by
    rw [hP1 _ hF.compl]; simp
  have hmin : ∀ F, MeasurableSet F → ∫⁻ x, min 1 (L x) ∂P ≤ P F + rec m₁ v Fᶜ := fun F hF => by
    rw [hsplit F hF, ← lintegral_add_compl _ hF]
    exact add_le_add (lintegral_mono fun _ => min_le_left _ _) (lintegral_mono fun _ => min_le_right _ _)
  have heq : P A + rec m₁ v Aᶜ = ∫⁻ x, min 1 (L x) ∂P := by
    rw [hsplit A hA, ← lintegral_add_compl (fun x => min 1 (L x)) hA]
    congr 1
    · exact setLIntegral_congr_fun hA fun x hx => (min_eq_left ((hmem x).1 hx)).symm
    · refine setLIntegral_congr_fun hA.compl fun x hx => (min_eq_right ?_).symm
      exact (not_le.1 fun h => hx ((hmem x).2 h)).le
  have hfin := ENNReal.toReal_mono (by finiteness) (heq.trans_le (hmin E hE))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at hfin
  change P.real A + (rec m₁ v).real Aᶜ ≤ P.real E + (rec m₁ v).real Eᶜ at hfin
  rw [e0, e1] at hfin; linarith

/-- `N` independent records of the response `h` at lags `0, …, L-1`, with noise standard deviation `σ`. -/
noncomputable def resetLaw (N L : ℕ) (h : ℕ → ℝ) (σ : ℝ) : Measure (Fin N × Fin L → ℝ) :=
  rec (fun p => h p.2) (vsq σ)

instance (N L : ℕ) (h : ℕ → ℝ) (σ : ℝ) : IsProbabilityMeasure (resetLaw N L h σ) := by unfold resetLaw; infer_instance

lemma gap_reset (N L : ℕ) (h₀ h₁ : ℕ → ℝ) :
    gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) = N * ∑ t ∈ range L, (h₁ t - h₀ t) ^ 2 := by
  unfold gap; rw [Fintype.sum_prod_type]; simp [Finset.sum_range]

/-- **The paper's sample-size formula, exactly.** With `Φ(z) = 1 - α`, `z > 0`, there is a test of `h₀` against `h₁`
from `N` reset records with both error probabilities at most `α` if and only if `N ≥ (2 z σ)²/‖h₁ - h₀‖²`. -/
theorem tests_iff {N L : ℕ} {h₀ h₁ : ℕ → ℝ} {σ z α : ℝ} (hσ : 0 < σ) (hz : 0 < z) (hα : Phi z = 1 - α)
    (hD : 0 < ∑ t ∈ range L, (h₁ t - h₀ t) ^ 2) :
    (∃ E, MeasurableSet E ∧ (resetLaw N L h₀ σ).real E ≤ α ∧ (resetLaw N L h₁ σ).real Eᶜ ≤ α) ↔
      (2 * z * σ) ^ 2 / ∑ t ∈ range L, (h₁ t - h₀ t) ^ 2 ≤ N := by
  set D := ∑ t ∈ range L, (h₁ t - h₀ t) ^ 2
  have hα' : α = Phi (-z) := by rw [Phi_neg]; linarith
  have hzhalf : Phi (-z) < 1 / 2 := by rw [← Phi_zero]; exact Phi_strictMono (by linarith)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · constructor
    · rintro ⟨E, hE, h1, h2⟩
      have e : resetLaw 0 L h₀ σ = resetLaw 0 L h₁ σ := by
        unfold resetLaw; congr 1; funext p; exact p.1.elim0
      rw [e] at h1
      have := probReal_add_probReal_compl (μ := resetLaw 0 L h₁ σ) hE
      linarith
    · intro h
      have : 0 < (2 * z * σ) ^ 2 / D := by positivity
      simp at h; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hgpos : 0 < gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) := by rw [gap_reset]; positivity
  have hiff : (2 * z * σ) ^ 2 / D ≤ N ↔
      z ≤ √(gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2)) / σ / 2 := by
    rw [gap_reset, div_le_iff₀ hD, div_div, le_div_iff₀ (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    rw [show z * (σ * 2) = 2 * z * σ by ring]
  rw [hiff]
  constructor
  · rintro ⟨E, hE, h1, h2⟩
    have := neyman_pearson_sum (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) hσ hgpos hE
    have h3 : Phi (-(√(gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2)) / σ / 2)) ≤ Phi (-z) := by
      rw [← hα']; unfold resetLaw at h1 h2; linarith
    have := Phi_strictMono.le_iff_le.1 h3
    linarith
  · intro h
    obtain ⟨e0, e1⟩ := lrt_errors (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) hσ hgpos
    have h3 : Phi (-(√(gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2)) / σ / 2)) ≤ α := by
      rw [hα']; exact Phi_strictMono.monotone (by linarith)
    exact ⟨_, lrt_measurable _ _, by unfold resetLaw; rw [e0]; exact h3, by unfold resetLaw; rw [e1]; exact h3⟩

/-! ### Numerical bounds on normal quantiles -/

/-- Partial sums of `e^{-u}`. -/
noncomputable def S (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range n, (-u) ^ k / k.factorial

lemma S_deriv (n : ℕ) (u : ℝ) : HasDerivAt (S (n + 1)) (-S n u) u := by
  have h : ∀ k ∈ range (n + 1), HasDerivAt (fun u : ℝ => (-u) ^ k / k.factorial)
      ((k * (-u) ^ (k - 1) * -1) / k.factorial) u := fun k _ =>
    (((hasDerivAt_id u).neg.pow k).div_const _).congr_deriv (by simp)
  have := HasDerivAt.fun_sum h
  refine this.congr_deriv ?_
  rw [sum_range_succ']; unfold S; rw [← sum_neg_distrib]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]; push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The partial sums alternate around `e^{-u}` for `u ≥ 0`. -/
lemma S_alt (n : ℕ) : ∀ u : ℝ, 0 ≤ u → 0 ≤ (-1) ^ n * (Real.exp (-u) - S n u) := by
  induction n with
  | zero => intro u _; simp [S, (Real.exp_pos _).le]
  | succ n ih =>
    have hd : ∀ u : ℝ, HasDerivAt (fun u => (-1) ^ (n + 1) * (Real.exp (-u) - S (n + 1) u))
        ((-1) ^ n * (Real.exp (-u) - S n u)) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u :=
        ((hasDerivAt_id u).neg.exp).congr_deriv (by simp)
      exact ((h1.sub (S_deriv n u)).const_mul ((-1) ^ (n + 1))).congr_deriv (by rw [pow_succ]; ring)
    have hm : MonotoneOn (fun u => (-1) ^ (n + 1) * (Real.exp (-u) - S (n + 1) u)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [interior_Ici] at hu; rw [(hd u).deriv]; exact ih u (le_of_lt hu)
    intro u hu
    have := hm (Set.self_mem_Ici) hu hu
    simpa [S, sum_range_succ'] using this

/-- `∫₀^z S_n(x²/2) dx`. -/
noncomputable def J (n : ℕ) (z : ℝ) : ℝ := ∑ k ∈ range n, (-1) ^ k * z ^ (2 * k + 1) / (2 ^ k * k.factorial * (2 * k + 1))

lemma J_eq (n : ℕ) (z : ℝ) : ∫ x in (0 : ℝ)..z, S n (x ^ 2 / 2) = J n z := by
  unfold S J
  rw [intervalIntegral.integral_finsetSum fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ x : ℝ, (-(x ^ 2 / 2)) ^ k / k.factorial = ((-1) ^ k / (2 ^ k * k.factorial)) * x ^ (2 * k) := fun x => by
    rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul]; field_simp
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; simp; field_simp

lemma Phi_eq_integral {z : ℝ} (hz : 0 ≤ z) :
    Phi z = 1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2 / 2)) := by
  have hd : Phi z = Phi 0 + (gaussianReal 0 1).real (Set.Ioc 0 z) := by
    unfold Phi
    rw [← measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Set.Iic_union_Ioc_eq_Iic hz]
  rw [hd, Phi_zero]; congr 1
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _), ← intervalIntegral.integral_of_le hz,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]

lemma integral_bounds {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    J (2 * n) z ≤ ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2 / 2)) ∧
    ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2 / 2)) ≤ J (2 * n + 1) z := by
  have hcS : ∀ n, Continuous fun x : ℝ => S n (x ^ 2 / 2) := fun n => by unfold S; fun_prop
  constructor
  · rw [← J_eq]
    refine intervalIntegral.integral_mono_on hz ((hcS _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
    have := S_alt (2 * n) (x ^ 2 / 2) (by positivity)
    rw [pow_mul] at this; simp at this; linarith
  · rw [← J_eq]
    refine intervalIntegral.integral_mono_on hz (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hcS _).intervalIntegrable _ _) fun x _ => ?_
    have := S_alt (2 * n + 1) (x ^ 2 / 2) (by positivity)
    rw [pow_succ, pow_mul] at this; simp at this; linarith

lemma sqrt_two_pi : 2.506628 < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2.506629 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num; linarith), (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)⟩

lemma Phi_lt {z q : ℝ} (hz : 0 ≤ z) (n : ℕ) (hJ : J (2 * n + 1) z < (q - 1 / 2) * 2.506628) (hq : 1 / 2 ≤ q) :
    Phi z < q := by
  have h1 := (integral_bounds hz n).2
  have h2 := sqrt_two_pi.1
  have hs : 0 < √(2 * Real.pi) := by linarith
  rw [Phi_eq_integral hz, ← lt_sub_iff_add_lt', inv_mul_lt_iff₀ hs]
  nlinarith

lemma lt_Phi {z q : ℝ} (hz : 0 ≤ z) (n : ℕ) (hJ : (q - 1 / 2) * 2.506629 < J (2 * n) z) (hq : 1 / 2 ≤ q) :
    q < Phi z := by
  have h1 := (integral_bounds hz n).1
  have h2 := sqrt_two_pi
  have hs : 0 < √(2 * Real.pi) := by linarith
  rw [Phi_eq_integral hz, ← sub_lt_iff_lt_add', lt_inv_mul_iff₀ hs]
  nlinarith

lemma Phi_95 : Phi 1.6443 < 0.95 ∧ 0.95 < Phi 1.6481 := by
  constructor
  · refine Phi_lt (by norm_num) 6 ?_ (by norm_num)
    norm_num [J, sum_range_succ, Nat.factorial]
  · refine lt_Phi (by norm_num) 6 ?_ (by norm_num)
    norm_num [J, sum_range_succ, Nat.factorial]

lemma Phi_975 : Phi 1.9592 < 0.975 ∧ 0.975 < Phi 1.9624 := by
  constructor
  · refine Phi_lt (by norm_num) 8 ?_ (by norm_num)
    norm_num [J, sum_range_succ, Nat.factorial]
  · refine lt_Phi (by norm_num) 8 ?_ (by norm_num)
    norm_num [J, sum_range_succ, Nat.factorial]

/-- `1.6443 < z_{0.95} < 1.6481` (printed `1.645`). -/
theorem quantile95 {z : ℝ} (h : Phi z = 0.95) : 1.6443 < z ∧ z < 1.6481 :=
  ⟨Phi_strictMono.lt_iff_lt.1 (h ▸ Phi_95.1), Phi_strictMono.lt_iff_lt.1 (h ▸ Phi_95.2)⟩

/-- `1.9592 < z_{0.975} < 1.9624` (printed `1.96`). -/
theorem quantile975 {z : ℝ} (h : Phi z = 0.975) : 1.9592 < z ∧ z < 1.9624 :=
  ⟨Phi_strictMono.lt_iff_lt.1 (h ▸ Phi_975.1), Phi_strictMono.lt_iff_lt.1 (h ▸ Phi_975.2)⟩

/-- Every level in `(1/2, Φ(b))` has a quantile. -/
lemma exists_quantile {q b : ℝ} (hb : 0 ≤ b) (h1 : 1 / 2 ≤ q) (h2 : q ≤ Phi b) : ∃ z, Phi z = q := by
  have hc : ContinuousOn Phi (Set.Icc 0 b) := by
    have hcont : Continuous fun z : ℝ => 1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2 / 2)) :=
      continuous_const.add (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) 0))
    exact hcont.continuousOn.congr fun z hz => Phi_eq_integral hz.1
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc hb hc ⟨by rw [Phi_zero]; exact h1, h2⟩
  exact ⟨z, hz⟩

/-! ### The two economies and their 30-lag responses -/

open V77Price

/-- `M₁`: weights `1/2, 1/2` at `r_c ± Δη/√3`; `κW = 0.10` is split as `κ = 1/2`, `W = 1/5`. -/
noncomputable def M₁ : ℝ →₀ ℝ := ofGroups ![1 / 10, 1 / 10] ![1 / 2 - 1 / 20 / √3, 1 / 2 + 1 / 20 / √3]
/-- `M₂`: weights `1/4, 3/4` at `r_c - Δη`, `r_c + Δη/3`. -/
noncomputable def M₂ : ℝ →₀ ℝ := ofGroups ![1 / 20, 3 / 20] ![9 / 20, 31 / 60]

/-- Response at lag `t` to a unit reset shock, `a = 0.30`, `κ = 1/2`. -/
noncomputable def h₁ : ℕ → ℝ := resp (coef (3 / 10) (1 / 2) M₁)
noncomputable def h₂ : ℕ → ℝ := resp (coef (3 / 10) (1 / 2) M₂)

/-- `(κ k_m, κ k_{m+1})` for `M₁`, in rational arithmetic. -/
def q₁ : ℕ → ℚ × ℚ
  | 0 => (1 / 10, 1 / 20)
  | m + 1 => let p := q₁ m; (p.2, p.2 - 299 / 1200 * p.1)
/-- `κ k_m` for `M₂`, in rational arithmetic. -/
def q₂ (m : ℕ) : ℚ := 1 / 40 * (9 / 20) ^ m + 3 / 40 * (31 / 60) ^ m

def dot (c : ℕ → ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | k, x :: xs => c k * x + dot c (k + 1) xs

/-- `[h_t, …, h_0]` in rational arithmetic. -/
def respQ (c : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | t + 1 => let l := respQ c t; dot c 0 l :: l

def addA (k : ℕ → ℚ) (j : ℕ) : ℚ := (if j = 0 then 3 / 10 else 0) + k j

def sqDist : List ℚ → List ℚ → ℚ
  | x :: xs, y :: ys => (y - x) ^ 2 + sqDist xs ys
  | _, _ => 0

/-- The exact squared 30-lag response gap. -/
def gapQ : ℚ := sqDist (respQ (addA fun m => (q₁ m).1) 29) (respQ (addA q₂) 29)

lemma dot_eq (c : ℕ → ℚ) (f : ℕ → ℚ) (n k : ℕ) :
    dot c k ((List.range n).map f) = ∑ j ∈ range n, c (k + j) * f j := by
  induction n generalizing k f with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, dot, sum_range_succ', ih]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun j _ => by simp only [Function.comp]; congr 2; ring

lemma respQ_eq (c : ℕ → ℚ) (t : ℕ) :
    ∃ f : ℕ → ℚ, (∀ s ≤ t, (f s : ℝ) = resp (fun j => (c j : ℝ)) s) ∧
      respQ c t = (List.range (t + 1)).map fun j => f (t - j) := by
  induction t with
  | zero => exact ⟨fun _ => 1, fun s hs => by rw [Nat.le_zero.1 hs, resp_zero]; simp, by simp [respQ]⟩
  | succ t ih =>
    obtain ⟨f, hf, hl⟩ := ih
    have hval : dot c 0 (respQ c t) = ∑ j ∈ range (t + 1), c j * f (t - j) := by rw [hl, dot_eq]; simp
    refine ⟨fun s => if s ≤ t then f s else dot c 0 (respQ c t), fun s hs => ?_, ?_⟩
    · by_cases h : s ≤ t
      · simp only [h, ite_true]; exact hf s h
      · obtain rfl : s = t + 1 := by omega
        simp only [h, ite_false]
        rw [hval, resp_succ]; push_cast
        exact sum_congr rfl fun j _ => by rw [hf _ (Nat.sub_le _ _)]
    · rw [respQ, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.sub_zero, show ¬ t + 1 ≤ t by omega, ite_false]
      congr 1; rw [hl]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp]
      rw [ite_eq_left (by omega)]; congr 1; omega

lemma sqDist_eq (f g : ℕ → ℚ) (n : ℕ) :
    sqDist ((List.range n).map f) ((List.range n).map g) = ∑ j ∈ range n, (g j - f j) ^ 2 := by
  induction n generalizing f g with
  | zero => simp [sqDist]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, sqDist, sum_range_succ', ih,
      add_comm]; rfl

lemma coef₁ (m : ℕ) : 1 / 2 * kern M₁ m = ((q₁ m).1 : ℝ) := by
  have key : ∀ m, 1 / 2 * kern M₁ m = ((q₁ m).1 : ℝ) ∧ 1 / 2 * kern M₁ (m + 1) = ((q₁ m).2 : ℝ) := by
    intro m
    induction m with
    | zero => simp only [M₁, kern_ofGroups, Fin.sum_univ_two, q₁]; norm_num; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      simp only [q₁]; push_cast; rw [← ih.1, ← ih.2]
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h0 : √3 ≠ 0 := by positivity
      have hs : (1 / 20 / √3) ^ 2 = 1 / 1200 := by rw [div_pow, h3]; norm_num
      simp only [M₁, kern_ofGroups, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      set e := 1 / 20 / √3
      have e1 : (1 / 2 - e) ^ 2 = (1 / 2 - e) - 299 / 1200 := by linear_combination hs
      have e2 : (1 / 2 + e) ^ 2 = (1 / 2 + e) - 299 / 1200 := by linear_combination hs
      rw [pow_add _ m 1, pow_add _ m 1, show m + 1 + 1 = m + 2 by ring, pow_add _ m 2, pow_add _ m 2, e1, e2]; ring
  exact (key m).1

lemma coef₂ (m : ℕ) : 1 / 2 * kern M₂ m = (q₂ m : ℝ) := by
  simp only [M₂, kern_ofGroups, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, q₂]
  push_cast; ring

lemma gapQ_eq : ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 = (gapQ : ℝ) := by
  have c1 : coef (3 / 10) (1 / 2) M₁ = fun j => ((addA (fun m => (q₁ m).1) j : ℚ) : ℝ) := by
    funext j; unfold coef addA; rw [coef₁]; push_cast; split_ifs <;> simp
  have c2 : coef (3 / 10) (1 / 2) M₂ = fun j => ((addA q₂ j : ℚ) : ℝ) := by
    funext j; unfold coef addA; rw [coef₂]; push_cast; split_ifs <;> simp
  obtain ⟨f, hf, hfl⟩ := respQ_eq (addA fun m => (q₁ m).1) 29
  obtain ⟨g, hg, hgl⟩ := respQ_eq (addA q₂) 29
  unfold gapQ h₁ h₂
  rw [hfl, hgl, sqDist_eq, c1, c2]; push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [show 30 - 1 - j = 29 - j by omega, hf _ (by omega), hg _ (by omega)]

/-- **The response gap, by exact rational arithmetic.** -/
theorem gap_bounds : (2.13578e-9 : ℝ) < ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 ∧
    ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 < 2.13579e-9 := by
  have h : (2.13578e-9 : ℚ) < gapQ ∧ gapQ < 2.13579e-9 := by decide +kernel
  rw [gapQ_eq]
  constructor
  · have := (Rat.cast_lt (K := ℝ)).2 h.1; refine lt_of_eq_of_lt ?_ this; norm_num
  · have := (Rat.cast_lt (K := ℝ)).2 h.2; refine lt_of_lt_of_eq this ?_; norm_num

/-- A test of `M₁` against `M₂` from `N` independent 30-lag unit-shock records, `σ = 0.02`, with both errors `≤ α`. -/
def Separable (N : ℕ) (α : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (resetLaw N 30 h₁ 0.02).real E ≤ α ∧ (resetLaw N 30 h₂ 0.02).real Eᶜ ≤ α

/-- **`2.03 × 10⁶`.** With both errors at most `5%`: no test from fewer than `2 025 000` records, and a test from any
`N ≥ 2 035 000` records. -/
theorem count_95 (N : ℕ) : (Separable N 0.05 → 2025000 < N) ∧ (2035000 ≤ N → Separable N 0.05) := by
  obtain ⟨z, hz⟩ := exists_quantile (q := 0.95) (b := 1.6481) (by norm_num) (by norm_num) Phi_95.2.le
  obtain ⟨h1, h2⟩ := quantile95 hz
  obtain ⟨d1, d2⟩ := gap_bounds
  have hD : 0 < ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 := lt_trans (by norm_num) d1
  have hiff := tests_iff (N := N) (L := 30) (h₀ := h₁) (h₁ := h₂) (σ := 0.02) (z := z) (α := 0.05) (by norm_num)
    (by linarith) (by rw [hz]; norm_num) hD
  unfold Separable; rw [hiff]
  constructor
  · intro h
    have : (2025000 : ℝ) < (2 * z * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 := by
      rw [lt_div_iff₀ hD]; nlinarith
    exact_mod_cast this.trans_le h
  · intro h
    have hN : (2035000 : ℝ) ≤ N := by exact_mod_cast h
    refine le_trans ?_ hN
    rw [div_le_iff₀ hD]; nlinarith

/-- **`2.88 × 10⁶`.** With both errors at most `2.5%` (critical value `z_{0.975}` for both): no test from fewer than
`2 875 000` records, and a test from any `N ≥ 2 885 000` records. -/
theorem count_975 (N : ℕ) : (Separable N 0.025 → 2875000 < N) ∧ (2885000 ≤ N → Separable N 0.025) := by
  obtain ⟨z, hz⟩ := exists_quantile (q := 0.975) (b := 1.9624) (by norm_num) (by norm_num) Phi_975.2.le
  obtain ⟨h1, h2⟩ := quantile975 hz
  obtain ⟨d1, d2⟩ := gap_bounds
  have hD : 0 < ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 := lt_trans (by norm_num) d1
  have hiff := tests_iff (N := N) (L := 30) (h₀ := h₁) (h₁ := h₂) (σ := 0.02) (z := z) (α := 0.025) (by norm_num)
    (by linarith) (by rw [hz]; norm_num) hD
  unfold Separable; rw [hiff]
  constructor
  · intro h
    have : (2875000 : ℝ) < (2 * z * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 := by
      rw [lt_div_iff₀ hD]; nlinarith
    exact_mod_cast this.trans_le h
  · intro h
    have hN : (2885000 : ℝ) ≤ N := by exact_mod_cast h
    refine le_trans ?_ hN
    rw [div_le_iff₀ hD]; nlinarith

/-- The printed critical values `1.645` and `1.96` in the printed formula. -/
theorem printed_formula :
    (2027100 : ℝ) < (2 * 1.645 * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 ∧
    (2 * 1.645 * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 < 2027200 ∧
    (2877800 : ℝ) < (2 * 1.96 * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 ∧
    (2 * 1.96 * 0.02) ^ 2 / ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 < 2878000 := by
  obtain ⟨d1, d2⟩ := gap_bounds
  have hD : 0 < ∑ t ∈ range 30, (h₂ t - h₁ t) ^ 2 := lt_trans (by norm_num) d1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hD]; norm_num at *; nlinarith
  · rw [div_lt_iff₀ hD]; norm_num at *; nlinarith
  · rw [lt_div_iff₀ hD]; norm_num at *; nlinarith
  · rw [div_lt_iff₀ hD]; norm_num at *; nlinarith

/-- Halting the other group of `M₁`, the one with the lower memory, leaves
`a + κ w/(1 - r_c - Δη/√3) ∈ (0.4055, 0.4065)`, printed `0.406`, also above the ceiling `0.375`. -/
theorem halt_other :
    let R := budget (3 / 10) (1 / 2) (ofGroups ![0, 1 / 10] ![1 / 2 - 1 / 20 / √3, 1 / 2 + 1 / 20 / √3])
    0.4055 < R ∧ R < 0.4065 ∧ 0.375 < R := by
  intro R
  have hR : R = 3 / 10 + 1 / 2 * (1 / 10 / (1 / 2 - 1 / 20 / √3)) := by
    simp only [R, budget_ofGroups, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h3 : (1.732 : ℝ) < √3 ∧ √3 < 1.7321 :=
    ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have hu1 : 1 / 20 / √3 < 0.02887 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hu2 : 0.02886 < 1 / 20 / √3 := by rw [lt_div_iff₀ (by linarith)]; linarith
  set e := 1 / 20 / √3
  have hp : 0 < 1 / 2 - e := by linarith
  have h1 : 0.2122 < 1 / 10 / (1 / 2 - e) := by rw [lt_div_iff₀ hp]; linarith
  have h2 : 1 / 10 / (1 / 2 - e) < 0.2125 := by rw [div_lt_iff₀ hp]; linarith
  rw [hR]; refine ⟨?_, ?_, ?_⟩ <;> linarith

end V77Target
