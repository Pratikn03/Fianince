import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue
import CurrentProofs.Paper1GeneralMemoryUpper
import CurrentProofs.Paper1GeneralMemoryRate
import CurrentProofs.Paper1EquilibriumCut

/-!
# Paper 1, Revision 101 (Workstream L3): Nonatomic / General Radon Measures, $C^\infty$ Mollifiers, and Carathéodory Reduction

This file generalizes Paper 1's global equilibrium and identification theory from discrete `Fin K`
populations to arbitrary compactly supported positive Borel/Radon measures on `[0, rbar]` (`0 ≤ rbar < 1`),
constructs explicit $C^\infty$ bump-function mollifications and smooth compactly supported
moment-annihilating perturbations (`ContDiffBump`), and formalizes Carathéodory's exact finite-atom
reduction matching moments and Stieltjes evaluations simultaneously:

* **Part 1 — General Positive Radon/Borel Measures on `[0, rbar]` & Equilibrium Cut Functional:**
  `measureStieltjes`, `measureMoment`, `kappaLow`, `measurePostCutF`, `measureEqEffectiveBudget`,
  exact finite-atomic bridges (`measureStieltjes_fin_dirac`, `measureMoment_fin_dirac`,
  `measurePostCutF_fin_dirac`), analytic regularity on `(rbar, ∞)` (`measureStieltjes_lipschitzOn`,
  `measureStieltjes_continuousOn`, `measureStieltjes_hasDerivAt`), Neumann telescoping identity &
  tail bound (`measureStieltjes_neumann_expansion`, `measureStieltjes_neumann_tail_bound`),
  geometric and Jackson Stieltjes moment comparison (`measureStieltjes_moment_comparison_geom`,
  `measureStieltjes_jackson_comparison`), and general-measure Regime 3 root localization &
  post-cut effective budget sensitivity (`measure_global_root_localization`,
  `measure_eqEffectiveBudget_sensitivity`, `measure_global_equilibrium_budget_bound`,
  `measure_global_equilibrium_budget_from_moments`).

* **Part 2 — $C^\infty$ Bump-Function Mollifiers (`ContDiffBump`) & Smooth Moment-Matched Perturbations:**
  Uniform $C^\infty$ convolution mollification of Lipschitz test functions (`mollifierKernel`, `mollify`,
  `mollify_uniform_approx`, `lipschitzOnWith_exists_smooth_mollification`), and explicit $C^\infty$
  moment-annihilating perturbations (`smoothMomPerturb2`, `smoothMomPerturb3`) generating smooth
  positive Radon measures (`smoothDensityMeasure`) matching moments through degree `1` or `2` with
  strictly nonzero Stieltjes, equilibrium-cut, and effective-budget shifts.

* **Part 3 — Carathéodory Finite-Atom Reduction:**
  Compactness of convex hulls of compact subsets of `Fin d → ℝ` (`isCompact_convexHull_of_isCompact`),
  expectation membership via Hahn-Banach separation (`integral_mem_convexHull_of_isProbabilityMeasure`),
  general functional reduction (`caratheodory_functional_atom_reduction`), and exact
  `(M_T + 4)`-atom Stieltjes & moment reduction (`caratheodory_stieltjes_moment_reduction`).
-/

namespace Paper1Revision101

noncomputable section

open MeasureTheory Finset Set Filter Topology
open scoped ContDiff

/-! ## Part 1: Positive Radon/Borel Measures on `[0, rbar]` & Equilibrium Cut Functional -/

section GeneralMeasureEquilibrium

/-- Stieltjes transform `S_μ(z) = ∫ (z - r)⁻¹ dμ(r)` of a positive measure on `ℝ`. -/
def measureStieltjes (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ r, 1 / (z - r) ∂μ

/-- `m`-th power moment `∫ r^m dμ(r)` of a positive measure on `ℝ`. -/
def measureMoment (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ∫ r, r ^ m ∂μ

/-- Low-impact dealer root `κ_-(D) = D ((D - ā) - √((D - ā)² - (2 A σ_F σ_ξ)²)) / (2 A σ_ξ²)`. -/
def kappaLow (a_bar A sF sX D : ℝ) : ℝ :=
  D * ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) / (2 * A * sX ^ 2)

/-- Post-cut equilibrium function `F_μ(D; θ) = D - 1 + θ κ_-(D) S_μ(D)` for a general measure `μ`. -/
def measurePostCutF (a_bar A sF sX θ : ℝ) (μ : Measure ℝ) (D : ℝ) : ℝ :=
  D - 1 + θ * kappaLow a_bar A sF sX D * measureStieltjes μ D

/-- Effective post-cut budget `S*_θ = 1 - (1 - ā / D) S_μ(1) / S_μ(D)`. -/
def measureEqEffectiveBudget (a_bar D SM1 SMD : ℝ) : ℝ :=
  1 - (1 - a_bar / D) * (SM1 / SMD)

theorem kappaLow_eq_p1KappaMinus (a_bar A sF sX D : ℝ) :
    kappaLow a_bar A sF sX D = CurrentMM.p1KappaMinus a_bar A (sF ^ 2) (sX ^ 2) D := by
  unfold kappaLow CurrentMM.p1KappaMinus
  have h1 : 4 * A ^ 2 * sF ^ 2 * sX ^ 2 = (2 * A * sF * sX) ^ 2 := by ring
  rw [h1]

theorem kappaLow_eq_rat (a_bar A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hD : a_bar + 2 * A * sF * sX ≤ D) :
    kappaLow a_bar A sF sX D =
      2 * A * sF ^ 2 * D / ((D - a_bar) + Real.sqrt ((D - a_bar) ^ 2 - (2 * A * sF * sX) ^ 2)) := by
  have ht : 0 < 2 * A * sF * sX := by positivity
  set y := D - a_bar
  have hy : 2 * A * sF * sX ≤ y := by dsimp [y]; linarith
  have hdisc : 0 ≤ y ^ 2 - (2 * A * sF * sX) ^ 2 := by nlinarith only [ht, hy]
  set s := Real.sqrt (y ^ 2 - (2 * A * sF * sX) ^ 2)
  have hsq : s ^ 2 = y ^ 2 - (2 * A * sF * sX) ^ 2 := Real.sq_sqrt hdisc
  have hden : 0 < y + s := add_pos_of_pos_of_nonneg (ht.trans_le hy) (Real.sqrt_nonneg _)
  unfold kappaLow
  change D * (y - s) / (2 * A * sX ^ 2) = 2 * A * sF ^ 2 * D / (y + s)
  have hdiff : (y - s) * (y + s) = (2 * A * sF * sX) ^ 2 := by nlinarith only [hsq]
  rw [div_eq_div_iff (by positivity) hden.ne']
  linear_combination D * hdiff

theorem kappaLow_pos_and_le (a_bar A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (ha : 0 ≤ a_bar) (hD_lo : a_bar + 2 * A * sF * sX < D) (hD_hi : D ≤ 1) :
    0 < kappaLow a_bar A sF sX D ∧ kappaLow a_bar A sF sX D ≤ 1 / (2 * A * sX ^ 2) := by
  rw [kappaLow_eq_p1KappaMinus]
  have hDa : a_bar < D := by
    have : 0 < 2 * A * sF * sX := by positivity
    linarith
  have hDpos : 0 < D := ha.trans_lt hDa
  refine ⟨CurrentMM.p1_kappaMinus_pos a_bar A (sF ^ 2) (sX ^ 2) D hA (sq_pos_of_pos hsF)
    (sq_pos_of_pos hsX) hDpos hDa, ?_⟩
  have hle := CurrentMM.p1_kappaMinus_le a_bar A (sF ^ 2) (sX ^ 2) D hA (sq_pos_of_pos hsX) hDpos.le
  refine hle.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hDm : D - a_bar ≤ 1 := by linarith
  nlinarith

theorem kappaLow_continuous (a_bar A sF sX : ℝ) :
    Continuous fun D => kappaLow a_bar A sF sX D := by
  simp_rw [kappaLow_eq_p1KappaMinus]
  exact CurrentMM.p1_kappaMinus_continuous a_bar A (sF ^ 2) (sX ^ 2)

/-- Discrete `Fin K` atomic measure built from nonnegative weights `w` and nodes `r`. -/
def finAtomicMeasure {K : ℕ} (w r : Fin K → ℝ) : Measure ℝ :=
  ∑ i : Fin K, ENNReal.ofReal (w i) • Measure.dirac (r i)

theorem isFiniteMeasure_finAtomicMeasure {K : ℕ} (w r : Fin K → ℝ) :
    IsFiniteMeasure (finAtomicMeasure w r) := by
  refine ⟨?_⟩
  unfold finAtomicMeasure
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top

theorem finAtomicMeasure_real_univ {K : ℕ} (w r : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (finAtomicMeasure w r).real Set.univ = ∑ i, w i := by
  unfold finAtomicMeasure
  simp only [Measure.real, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (hw i)

theorem finAtomicMeasure_compl_eq_zero {K : ℕ} (w r : Fin K → ℝ) (rbar : ℝ)
    (hr : ∀ i, r i ∈ Set.Icc 0 rbar) :
    finAtomicMeasure w r (Set.Icc 0 rbar)ᶜ = 0 := by
  unfold finAtomicMeasure
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem (by simp [hr i]),
    mul_zero]

theorem integral_finAtomicMeasure {K : ℕ} (w r : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (g : ℝ → ℝ) :
    ∫ x, g x ∂(finAtomicMeasure w r) = ∑ i, w i * g (r i) := by
  unfold finAtomicMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · intro i _
    have hsm : Integrable g (Measure.dirac (r i)) := integrable_dirac (by simp)
    exact hsm.smul_measure ENNReal.ofReal_ne_top

theorem measureStieltjes_fin_dirac {K : ℕ} (w r : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (z : ℝ) :
    measureStieltjes (finAtomicMeasure w r) z = CurrentMM.p1SM Finset.univ w r z := by
  unfold measureStieltjes CurrentMM.p1SM
  rw [integral_finAtomicMeasure w r hw]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem measureMoment_fin_dirac {K : ℕ} (w r : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    measureMoment (finAtomicMeasure w r) m = ∑ i, w i * r i ^ m := by
  unfold measureMoment
  exact integral_finAtomicMeasure w r hw (fun x => x ^ m)

theorem measurePostCutF_fin_dirac {K : ℕ} (a_bar A sF sX θ : ℝ) (w r : Fin K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : ℝ) :
    measurePostCutF a_bar A sF sX θ (finAtomicMeasure w r) D =
      CurrentMM.p1Fcut Finset.univ w r a_bar A (sF ^ 2) (sX ^ 2) θ D := by
  unfold measurePostCutF CurrentMM.p1Fcut
  rw [kappaLow_eq_p1KappaMinus, measureStieltjes_fin_dirac w r hw D]

/-- On `[0, rbar]` with `z > rbar`, `(z - r)⁻¹` is continuous and positive, hence `μ`-integrable. -/
theorem measureStieltjes_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    Integrable (fun r => 1 / (z - r)) μ := by
  refine CurrentMM.p1_integrable_of_supp μ rbar hμ _ ?_
  refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
  intro r hr
  have : r ≤ rbar := hr.2
  linarith

theorem measureStieltjes_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    0 ≤ measureStieltjes μ z := by
  unfold measureStieltjes
  refine integral_nonneg_of_ae ?_
  filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
  have : 0 < z - r := by linarith [hr.2]
  positivity

theorem measureStieltjes_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (h0 : 0 ≤ rbar) (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    μ.real Set.univ / z ≤ measureStieltjes μ z ∧
      measureStieltjes μ z ≤ μ.real Set.univ / (z - rbar) := by
  have hzpos : 0 < z := lt_of_le_of_lt h0 hz
  have hzrbar : 0 < z - rbar := sub_pos.mpr hz
  have hint := measureStieltjes_integrable μ rbar z hz hμ
  unfold measureStieltjes
  constructor
  · have hmono : ∫ _r : ℝ, (1 / z) ∂μ ≤ ∫ r, 1 / (z - r) ∂μ := by
      refine integral_mono_ae (integrable_const _) hint ?_
      filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
      have hzr : 0 < z - r := by linarith [hr.2]
      exact div_le_div_of_nonneg_left zero_le_one hzr (by linarith [hr.1])
    have hconst : ∫ _r : ℝ, (1 / z) ∂μ = μ.real Set.univ / z := by
      rw [integral_const, smul_eq_mul, div_eq_mul_inv]
      ring
    linarith [hmono, hconst]
  · have hmono : ∫ r, 1 / (z - r) ∂μ ≤ ∫ _r : ℝ, (1 / (z - rbar)) ∂μ := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
      exact div_le_div_of_nonneg_left zero_le_one hzrbar (by linarith [hr.2])
    have hconst : ∫ _r : ℝ, (1 / (z - rbar)) ∂μ = μ.real Set.univ / (z - rbar) := by
      rw [integral_const, smul_eq_mul, div_eq_mul_inv]
      ring
    linarith [hmono, hconst]

theorem measureStieltjes_pos (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (h0 : 0 ≤ rbar) (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) (hW : 0 < μ.real Set.univ) :
    0 < measureStieltjes μ z := by
  have hzpos : 0 < z := lt_of_le_of_lt h0 hz
  exact lt_of_lt_of_le (div_pos hW hzpos) (measureStieltjes_bounds μ rbar z h0 hz hμ).1

theorem measureStieltjes_antitoneOn (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar : ℝ)
    (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    AntitoneOn (measureStieltjes μ) (Set.Ioi rbar) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold measureStieltjes
  refine integral_mono_ae (measureStieltjes_integrable μ rbar y hy hμ)
    (measureStieltjes_integrable μ rbar x hx hμ) ?_
  filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
  have hxr : 0 < x - r := by linarith [hr.2]
  exact div_le_div_of_nonneg_left zero_le_one hxr (by linarith)

theorem measureStieltjes_strictAntiOn (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar : ℝ)
    (h0 : 0 ≤ rbar) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) (hW : 0 < μ.real Set.univ) :
    StrictAntiOn (measureStieltjes μ) (Set.Ioi rbar) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have hx0 : 0 < x := lt_of_le_of_lt h0 hx
  have hy0 : 0 < y := lt_of_le_of_lt h0 hy
  have hsub : 0 < ∫ r, (1 / (x - r) - 1 / (y - r)) ∂μ := by
    have hix := measureStieltjes_integrable μ rbar x hx hμ
    have hiy := measureStieltjes_integrable μ rbar y hy hμ
    have hlow : ∀ᵐ r ∂μ, (y - x) / (y * x) ≤ 1 / (x - r) - 1 / (y - r) := by
      filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
      have hxr : 0 < x - r := by linarith [hr.2]
      have hyr : 0 < y - r := by linarith [hr.2]
      have hid : 1 / (x - r) - 1 / (y - r) = (y - x) / ((y - r) * (x - r)) := by
        field_simp; ring
      rw [hid]
      refine div_le_div_of_nonneg_left (sub_pos.mpr hxy).le (by positivity) ?_
      have hxle : x - r ≤ x := by linarith [hr.1]
      have hyle : y - r ≤ y := by linarith [hr.1]
      exact mul_le_mul hyle hxle hxr.le hy0.le
    have hconst : ∫ _r : ℝ, (y - x) / (y * x) ∂μ = μ.real Set.univ * ((y - x) / (y * x)) := by
      rw [integral_const, smul_eq_mul]
    have hmono : μ.real Set.univ * ((y - x) / (y * x)) ≤ ∫ r, (1 / (x - r) - 1 / (y - r)) ∂μ := by
      have hle := integral_mono_ae (integrable_const ((y - x) / (y * x))) (hix.sub hiy) hlow
      rwa [hconst] at hle
    have hpos : 0 < μ.real Set.univ * ((y - x) / (y * x)) := by positivity
    linarith
  have hix := measureStieltjes_integrable μ rbar x hx hμ
  have hiy := measureStieltjes_integrable μ rbar y hy hμ
  unfold measureStieltjes
  rw [integral_sub hix hiy] at hsub
  linarith

theorem measureStieltjes_lipschitzOn (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar d0 : ℝ)
    (hd0 : rbar < d0) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    ∀ x ∈ Set.Ici d0, ∀ y ∈ Set.Ici d0,
      |measureStieltjes μ x - measureStieltjes μ y| ≤
        (μ.real Set.univ / (d0 - rbar) ^ 2) * |x - y| := by
  intro x hx y hy
  simp only [Set.mem_Ici] at hx hy
  have hdr : 0 < d0 - rbar := sub_pos.mpr hd0
  have hix := measureStieltjes_integrable μ rbar x (lt_of_lt_of_le hd0 hx) hμ
  have hiy := measureStieltjes_integrable μ rbar y (lt_of_lt_of_le hd0 hy) hμ
  unfold measureStieltjes
  rw [← integral_sub hix hiy]
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun r => 1 / (x - r) - 1 / (y - r)) (C := |x - y| / (d0 - rbar) ^ 2) ?_
  · simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq ?_
    ring
  · filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
    rw [Real.norm_eq_abs]
    have hxr : d0 - rbar ≤ x - r := by linarith [hr.2]
    have hyr : d0 - rbar ≤ y - r := by linarith [hr.2]
    have hxr0 : 0 < x - r := lt_of_lt_of_le hdr hxr
    have hyr0 : 0 < y - r := lt_of_lt_of_le hdr hyr
    have hid : 1 / (x - r) - 1 / (y - r) = (y - x) / ((x - r) * (y - r)) := by
      field_simp; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hxr0 hyr0), abs_sub_comm y x]
    have hprod : (d0 - rbar) ^ 2 ≤ (x - r) * (y - r) := by nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod

theorem measureStieltjes_continuousOn (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar : ℝ)
    (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    ContinuousOn (measureStieltjes μ) (Set.Ioi rbar) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro z hz
  simp only [Set.mem_Ioi] at hz
  set d0 := (rbar + z) / 2
  have hd0 : rbar < d0 := by dsimp [d0]; linarith
  have hz_mem : z ∈ Set.Ioi d0 := by simp only [Set.mem_Ioi]; dsimp [d0]; linarith
  have hcont_ici : ContinuousOn (measureStieltjes μ) (Set.Ici d0) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set L := μ.real Set.univ / (d0 - rbar) ^ 2
    have hL0 : 0 ≤ L := by positivity
    refine ⟨ε / (L + 1), by positivity, fun y hy hdist => ?_⟩
    have hbound := measureStieltjes_lipschitzOn μ rbar d0 hd0 hμ y hy x hx
    rw [Real.dist_eq] at hdist ⊢
    calc |measureStieltjes μ y - measureStieltjes μ x|
        ≤ L * |y - x| := hbound
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp
  exact (hcont_ici.mono Set.Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds hz_mem)

theorem measureStieltjes_hasDerivAt (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar D : ℝ)
    (hD : rbar < D) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    HasDerivAt (measureStieltjes μ) (- ∫ r, 1 / (D - r) ^ 2 ∂μ) D := by
  set ε := (D - rbar) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℝ → ℝ → ℝ := fun x r => 1 / (x - r)
  let F' : ℝ → ℝ → ℝ := fun x r => -(1 / (x - r) ^ 2)
  have hF_meas : ∀ᶠ x in 𝓝 D, AEStronglyMeasurable (F x) μ := by
    refine Eventually.of_forall fun x => ?_
    exact (measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hF_int : Integrable (F D) μ := measureStieltjes_integrable μ rbar D hD hμ
  have hF'_meas : AEStronglyMeasurable (F' D) μ :=
    (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2)).neg.aestronglyMeasurable
  have hbound : ∀ᵐ r ∂μ, ∀ x ∈ Metric.ball D ε, ‖F' x r‖ ≤ 1 / ε ^ 2 := by
    filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxlo : D - ε < x := by linarith [(abs_lt.mp hx).1]
    have hxr : ε < x - r := by dsimp [ε] at hxlo ⊢; linarith [hr.2]
    simp only [F', Real.norm_eq_abs, abs_neg, abs_div, abs_one, abs_pow,
      abs_of_pos (lt_trans hε hxr)]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hε) (by nlinarith [hε, hxr])
  have hdiff : ∀ᵐ r ∂μ, ∀ x ∈ Metric.ball D ε, HasDerivAt (fun t => F t r) (F' x r) x := by
    filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxlo : D - ε < x := by linarith [(abs_lt.mp hx).1]
    have hxr : 0 < x - r := by dsimp [ε] at hxlo; linarith [hr.2]
    have hinv := ((hasDerivAt_id x).sub_const r).inv hxr.ne'
    refine hinv.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · refine Eventually.of_forall fun t => ?_; simp [F]
    · simp only [F', id]; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds D hε) hF_meas hF_int hF'_meas hbound (integrable_const _) hdiff
  have hneg : ∫ r, F' D r ∂μ = - ∫ r, 1 / (D - r) ^ 2 ∂μ := by
    simp only [F', integral_neg]
  rw [hneg] at hres
  exact hres.2

/-- Pointwise geometric/Neumann telescoping identity for `(z - r)⁻¹`. -/
theorem neumann_inv_sub_eq (L : ℕ) (z r : ℝ) (hz : z ≠ 0) (hzr : z - r ≠ 0) :
    1 / (z - r) =
      (∑ m ∈ Finset.range L, r ^ m / z ^ (m + 1)) + r ^ L / (z ^ L * (z - r)) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [ih, Finset.sum_range_succ]
    have hstep : r ^ L / (z ^ L * (z - r)) =
        r ^ L / z ^ (L + 1) + r ^ (L + 1) / (z ^ (L + 1) * (z - r)) := by
      have hzL : z ^ L ≠ 0 := pow_ne_zero L hz
      have hzL1 : z ^ (L + 1) ≠ 0 := pow_ne_zero (L + 1) hz
      field_simp
      ring
    linarith

/-- **Neumann expansion of the Stieltjes transform** for any finite measure `μ` supported on `[0, rbar]`
and any `z > rbar`. -/
theorem measureStieltjes_neumann_expansion (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (L : ℕ) (h0 : 0 ≤ rbar) (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    measureStieltjes μ z =
      (∑ m ∈ Finset.range L, measureMoment μ m / z ^ (m + 1)) +
        ∫ r, r ^ L / (z ^ L * (z - r)) ∂μ := by
  have hzpos : 0 < z := lt_of_le_of_lt h0 hz
  have hz_ne : z ≠ 0 := hzpos.ne'
  have hint_mom : ∀ m ∈ Finset.range L, Integrable (fun r : ℝ => r ^ m / z ^ (m + 1)) μ := by
    intro m _
    exact (CurrentMM.p1_integrable_of_supp μ rbar hμ _
      ((continuous_pow m).continuousOn)).div_const _
  have hint_tail : Integrable (fun r : ℝ => r ^ L / (z ^ L * (z - r))) μ := by
    refine CurrentMM.p1_integrable_of_supp μ rbar hμ _ ?_
    refine ContinuousOn.div (continuous_pow L).continuousOn
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro r hr
    have hzr : 0 < z - r := by linarith [hr.2]
    positivity
  have hsum_int : Integrable (fun r : ℝ => ∑ m ∈ Finset.range L, r ^ m / z ^ (m + 1)) μ :=
    integrable_finsetSum _ hint_mom
  have hae : (fun r => 1 / (z - r)) =ᵐ[μ]
      (fun r => (∑ m ∈ Finset.range L, r ^ m / z ^ (m + 1)) + r ^ L / (z ^ L * (z - r))) := by
    filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
    have hzr : z - r ≠ 0 := by linarith [hr.2]
    exact neumann_inv_sub_eq L z r hz_ne hzr
  unfold measureStieltjes
  rw [integral_congr_ae hae, integral_add hsum_int hint_tail, integral_finsetSum _ hint_mom]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold measureMoment
  rw [integral_div]

/-- **Explicit Neumann tail bound** for any finite measure `μ` supported on `[0, rbar]` and `z > rbar`. -/
theorem measureStieltjes_neumann_tail_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar z : ℝ)
    (L : ℕ) (h0 : 0 ≤ rbar) (hz : rbar < z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) :
    |∫ r, r ^ L / (z ^ L * (z - r)) ∂μ| ≤ μ.real Set.univ * (rbar / z) ^ L / (z - rbar) := by
  have hzpos : 0 < z := lt_of_le_of_lt h0 hz
  have hzrbar : 0 < z - rbar := sub_pos.mpr hz
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun r => r ^ L / (z ^ L * (z - r))) (C := (rbar / z) ^ L / (z - rbar)) ?_
  · simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq ?_
    ring
  · filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
    have hr0 : 0 ≤ r := hr.1
    have hzr : 0 < z - r := by linarith [hr.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnum : r ^ L ≤ rbar ^ L := pow_le_pow_left₀ hr0 hr.2 L
    have hden : z ^ L * (z - rbar) ≤ z ^ L * (z - r) :=
      mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
    calc r ^ L / (z ^ L * (z - r))
        ≤ rbar ^ L / (z ^ L * (z - rbar)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (rbar / z) ^ L / (z - rbar) := by rw [div_pow, div_div]

/-- **Geometric Stieltjes moment comparison** between two arbitrary finite measures `μ, ν` supported
on `[0, rbar]` at any `z ≥ rbar + δ` (`δ > 0`). -/
theorem measureStieltjes_moment_comparison_geom (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (rbar z δ δ_mom : ℝ) (L : ℕ) (h0 : 0 ≤ rbar) (hδ : 0 < δ)
    (hz : rbar + δ ≤ z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) (hν : ν (Set.Icc 0 rbar)ᶜ = 0)
    (hmom : ∀ m < L, |measureMoment μ m - measureMoment ν m| ≤ δ_mom) :
    |measureStieltjes μ z - measureStieltjes ν z| ≤
      δ_mom * (∑ m ∈ Finset.range L, 1 / z ^ (m + 1)) +
        (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / (z - rbar) := by
  have hzrbar : rbar < z := by linarith
  have hzpos : 0 < z := lt_of_le_of_lt h0 hzrbar
  rw [measureStieltjes_neumann_expansion μ rbar z L h0 hzrbar hμ,
    measureStieltjes_neumann_expansion ν rbar z L h0 hzrbar hν]
  set Sμ := ∑ m ∈ Finset.range L, measureMoment μ m / z ^ (m + 1)
  set Sν := ∑ m ∈ Finset.range L, measureMoment ν m / z ^ (m + 1)
  set Tμ := ∫ r, r ^ L / (z ^ L * (z - r)) ∂μ
  set Tν := ∫ r, r ^ L / (z ^ L * (z - r)) ∂ν
  have hsplit : (Sμ + Tμ) - (Sν + Tν) = (Sμ - Sν) + (Tμ - Tν) := by ring
  rw [hsplit]
  have hS : |Sμ - Sν| ≤ δ_mom * (∑ m ∈ Finset.range L, 1 / z ^ (m + 1)) := by
    dsimp [Sμ, Sν]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hzpos (m + 1)), mul_one_div]
    exact div_le_div_of_nonneg_right (hmom m (Finset.mem_range.mp hm)) (by positivity)
  have hT : |Tμ - Tν| ≤ (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / (z - rbar) := by
    have hTμ := measureStieltjes_neumann_tail_bound μ rbar z L h0 hzrbar hμ
    have hTν := measureStieltjes_neumann_tail_bound ν rbar z L h0 hzrbar hν
    calc |Tμ - Tν| ≤ |Tμ| + |Tν| := abs_sub Tμ Tν
      _ ≤ μ.real Set.univ * (rbar / z) ^ L / (z - rbar) +
            ν.real Set.univ * (rbar / z) ^ L / (z - rbar) := add_le_add hTμ hTν
      _ = (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / (z - rbar) := by ring
  exact (abs_add_le _ _).trans (add_le_add hS hT)

/-- Explicit closed-form corollary of `measureStieltjes_moment_comparison_geom` replacing
`z - rbar` by `δ` and bounding the polynomial weight sum by `L / (min z 1)^L`. -/
theorem measureStieltjes_moment_comparison_geom_explicit (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (rbar z δ δ_mom : ℝ) (L : ℕ) (h0 : 0 ≤ rbar) (hδ : 0 < δ)
    (hz : rbar + δ ≤ z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) (hν : ν (Set.Icc 0 rbar)ᶜ = 0)
    (hδm : 0 ≤ δ_mom) (hmom : ∀ m < L, |measureMoment μ m - measureMoment ν m| ≤ δ_mom) :
    |measureStieltjes μ z - measureStieltjes ν z| ≤
      δ_mom * ((L : ℝ) / (min z 1) ^ L) +
        (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / δ := by
  have hzrbar : rbar < z := by linarith
  have hzpos : 0 < z := lt_of_le_of_lt h0 hzrbar
  have hm_min : 0 < min z 1 := lt_min hzpos zero_lt_one
  have hm_le1 : min z 1 ≤ 1 := min_le_right _ _
  have hm_lez : min z 1 ≤ z := min_le_left _ _
  have hsum_le : ∑ m ∈ Finset.range L, 1 / z ^ (m + 1) ≤ (L : ℝ) / (min z 1) ^ L := by
    have hterm : ∀ m ∈ Finset.range L, 1 / z ^ (m + 1) ≤ 1 / (min z 1) ^ L := by
      intro m hm
      have hm_lt : m + 1 ≤ L := Finset.mem_range.mp hm
      have hpow1 : (min z 1) ^ L ≤ (min z 1) ^ (m + 1) :=
        pow_le_pow_of_le_one hm_min.le hm_le1 hm_lt
      have hpow2 : (min z 1) ^ (m + 1) ≤ z ^ (m + 1) :=
        pow_le_pow_left₀ hm_min.le hm_lez (m + 1)
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hm_min L) (hpow1.trans hpow2)
    calc ∑ m ∈ Finset.range L, 1 / z ^ (m + 1)
        ≤ ∑ _m ∈ Finset.range L, 1 / (min z 1) ^ L := Finset.sum_le_sum hterm
      _ = (L : ℝ) / (min z 1) ^ L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have htail_le : (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / (z - rbar) ≤
      (μ.real Set.univ + ν.real Set.univ) * (rbar / z) ^ L / δ := by
    refine div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
  have hbase := measureStieltjes_moment_comparison_geom μ ν rbar z δ δ_mom L h0 hδ hz hμ hν hmom
  have h1 : δ_mom * (∑ m ∈ Finset.range L, 1 / z ^ (m + 1)) ≤ δ_mom * ((L : ℝ) / (min z 1) ^ L) :=
    mul_le_mul_of_nonneg_left hsum_le hδm
  linarith

/-- **Jackson moment comparison for the Stieltjes transform** via `CurrentMM.p1_gm_moment_comparison`. -/
theorem measureStieltjes_jackson_comparison (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (rbar z δ δ_mom : ℝ) (L : ℕ) (hrbar : 0 < rbar) (hδ : 0 < δ)
    (hz : rbar + δ ≤ z) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0) (hν : ν (Set.Icc 0 rbar)ᶜ = 0)
    (hmom : ∀ m < L + 1, |measureMoment ν m - measureMoment μ m| ≤ δ_mom) :
    |measureStieltjes ν z - measureStieltjes μ z| ≤
      (1 / δ ^ 2) * (rbar * Real.pi / (2 * (L + 2)) * (ν.real Set.univ + μ.real Set.univ) +
        rbar * (L + 1) * ((2 / rbar + 1) * (1 + Real.sqrt 2)) ^ L * δ_mom) + δ_mom / z := by
  have hzpos : 0 < z := by linarith
  have hzrbar : rbar < z := by linarith
  let f : ℝ → ℝ := fun r => δ ^ 2 * (1 / (z - r) - 1 / z)
  have hf0 : f 0 = 0 := by simp [f]
  have hfLip : LipschitzOnWith 1 f (Set.Icc 0 rbar) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hzx : δ ≤ z - x := by linarith [hx.2]
    have hzy : δ ≤ z - y := by linarith [hy.2]
    have hzx0 : 0 < z - x := lt_of_lt_of_le hδ hzx
    have hzy0 : 0 < z - y := lt_of_lt_of_le hδ hzy
    have hid : f x - f y = δ ^ 2 * (x - y) / ((z - x) * (z - y)) := by
      dsimp [f]; field_simp; ring
    rw [hid, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hδ), abs_of_pos (mul_pos hzx0 hzy0)]
    have hden : δ ^ 2 ≤ (z - x) * (z - y) := by nlinarith
    calc δ ^ 2 * |x - y| / ((z - x) * (z - y))
        ≤ δ ^ 2 * |x - y| / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ) hden
      _ = |x - y| := by field_simp
  have hcmp := CurrentMM.p1_gm_moment_comparison rbar hrbar L μ ν hμ hν δ_mom hmom f hfLip hf0
  have hint_diff : ∀ (m : Measure ℝ) [IsFiniteMeasure m], m (Set.Icc 0 rbar)ᶜ = 0 →
      ∫ r, f r ∂m = δ ^ 2 * (measureStieltjes m z - m.real Set.univ / z) := by
    intro m _ hm
    have h1 := measureStieltjes_integrable m rbar z hzrbar hm
    have h2 : Integrable (fun _r : ℝ => 1 / z) m := integrable_const _
    simp only [f, integral_const_mul, integral_sub h1 h2, integral_const, smul_eq_mul]
    unfold measureStieltjes
    ring_nf
  rw [hint_diff ν hν, hint_diff μ hμ, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hδ)] at hcmp
  have hdiv : |measureStieltjes ν z - ν.real Set.univ / z - (measureStieltjes μ z - μ.real Set.univ / z)| ≤
      (1 / δ ^ 2) * (rbar * Real.pi / (2 * (L + 2)) * (ν.real Set.univ + μ.real Set.univ) +
        rbar * (L + 1) * ((2 / rbar + 1) * (1 + Real.sqrt 2)) ^ L * δ_mom) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hδ)]
    exact hcmp
  have h0m : |ν.real Set.univ - μ.real Set.univ| ≤ δ_mom := by
    have h0 := hmom 0 (Nat.zero_lt_succ L)
    simpa [measureMoment] using h0
  have hmass_div : |ν.real Set.univ / z - μ.real Set.univ / z| ≤ δ_mom / z := by
    rw [← sub_div, abs_div, abs_of_pos hzpos]
    exact div_le_div_of_nonneg_right h0m hzpos.le
  have htri : measureStieltjes ν z - measureStieltjes μ z =
      (measureStieltjes ν z - ν.real Set.univ / z - (measureStieltjes μ z - μ.real Set.univ / z)) +
        (ν.real Set.univ / z - μ.real Set.univ / z) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (add_le_add hdiv hmass_div)

/-- **General-measure Stage-1 equilibrium root localization (Regime 3).**
Extends `global_two_stage_root_localization` directly from `Fin K` sums to arbitrary finite
measures `M, Mhat` supported on `[0, rbar]`. -/
theorem measure_global_root_localization
    (M Mhat : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure Mhat]
    {rbar a_bar A sF sX θ D_th δ1 ν ε_S : ℝ}
    (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (ha : 0 ≤ a_bar) (hθ : 0 ≤ θ) (hδ1 : 0 < δ1) (hν : 0 < ν) (hεS : 0 ≤ ε_S)
    (hrbar_lt : rbar < D_th - δ1) (ha_lt : a_bar + 2 * A * sF * sX < D_th - δ1)
    (hM : M (Set.Icc 0 rbar)ᶜ = 0) (hMhat : Mhat (Set.Icc 0 rbar)ᶜ = 0)
    (hS_err : ∀ z ∈ Set.Icc (D_th - δ1) 1, |measureStieltjes Mhat z - measureStieltjes M z| ≤ ε_S)
    (hroot : measurePostCutF a_bar A sF sX θ M D_th = 0)
    (hdiff : ∀ z ∈ Set.Ioo (D_th - δ1) 1, DifferentiableAt ℝ (measurePostCutF a_bar A sF sX θ M) z)
    (hslope : ∀ z ∈ Set.Ioo (D_th - δ1) 1, ν ≤ deriv (measurePostCutF a_bar A sF sX θ M) z)
    (hsmall : 2 * (θ / (2 * A * sX ^ 2) * ε_S) / ν ≤ δ1)
    (hDth_hi : D_th + 2 * (θ / (2 * A * sX ^ 2) * ε_S) / ν ≤ 1) :
    let e1 := θ / (2 * A * sX ^ 2) * ε_S
    (∃ D_hat ∈ Set.Icc (D_th - 2 * e1 / ν) (D_th + 2 * e1 / ν),
      measurePostCutF a_bar A sF sX θ Mhat D_hat = 0) ∧
    (∀ D_hat ∈ Set.Icc (D_th - δ1) 1,
      measurePostCutF a_bar A sF sX θ Mhat D_hat = 0 → |D_hat - D_th| ≤ 2 * e1 / ν) := by
  intro e1
  set F := measurePostCutF a_bar A sF sX θ M
  set Fhat := measurePostCutF a_bar A sF sX θ Mhat
  have he1 : 0 ≤ e1 := by dsimp [e1]; positivity
  have hDth_le : D_th ≤ 1 := by
    have : 0 ≤ 2 * e1 / ν := by positivity
    linarith
  have hDth_mem : D_th ∈ Set.Icc (D_th - δ1) 1 := ⟨by linarith, hDth_le⟩
  have hcont_fn : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Set.Icc 0 rbar)ᶜ = 0 →
      ContinuousOn (measurePostCutF a_bar A sF sX θ μ) (Set.Icc (D_th - δ1) 1) := by
    intro μ _ hμ
    have hsub : Set.Icc (D_th - δ1) 1 ⊆ Set.Ioi rbar := fun z hz => lt_of_lt_of_le hrbar_lt hz.1
    refine (continuousOn_id.sub continuousOn_const).add ?_
    refine (continuousOn_const.mul (kappaLow_continuous a_bar A sF sX).continuousOn).mul ?_
    exact (measureStieltjes_continuousOn μ rbar hμ).mono hsub
  have hF_cont := hcont_fn M hM
  have hFhat_cont := hcont_fn Mhat hMhat
  have hFhat_err : ∀ z ∈ Set.Icc (D_th - δ1) 1, |Fhat z - F z| ≤ e1 := by
    intro z hz
    have hkappa_le := (kappaLow_pos_and_le a_bar A sF sX z hA hsF hsX ha
      (lt_of_lt_of_le ha_lt hz.1) hz.2).2
    have hkappa_nn := (kappaLow_pos_and_le a_bar A sF sX z hA hsF hsX ha
      (lt_of_lt_of_le ha_lt hz.1) hz.2).1.le
    have hid : Fhat z - F z =
        θ * kappaLow a_bar A sF sX z * (measureStieltjes Mhat z - measureStieltjes M z) := by
      dsimp [F, Fhat, measurePostCutF]; ring
    rw [hid, abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hkappa_nn]
    calc θ * kappaLow a_bar A sF sX z * |measureStieltjes Mhat z - measureStieltjes M z|
        ≤ θ * (1 / (2 * A * sX ^ 2)) * ε_S :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkappa_le hθ) (hS_err z hz)
            (abs_nonneg _) (by positivity)
      _ = e1 := by dsimp [e1]; ring
  have hsec (x y : ℝ) (hx : x ∈ Set.Icc (D_th - δ1) 1) (hy : y ∈ Set.Icc (D_th - δ1) 1)
      (hyx : y ≤ x) : ν * (x - y) ≤ F x - F y := by
    rcases hyx.eq_or_lt with rfl | hlt
    · simp
    have hcont_on : ContinuousOn F (Set.Icc y x) := hF_cont.mono (Set.Icc_subset_Icc hy.1 hx.2)
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt hcont_on fun z hz =>
      (hdiff z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩).hasDerivAt
    have hc_mem : c ∈ Set.Ioo (D_th - δ1) 1 := ⟨hy.1.trans_lt hc.1, hc.2.trans_le hx.2⟩
    have hderiv_ge : ν ≤ deriv F c := hslope c hc_mem
    rw [hce, le_div_iff₀ (sub_pos.mpr hlt)] at hderiv_ge
    linarith
  have hloc : ∀ D_hat ∈ Set.Icc (D_th - δ1) 1, Fhat D_hat = 0 → |D_hat - D_th| ≤ 2 * e1 / ν := by
    intro D_hat hD_hat hD_hat_root
    have hgap : |F D_hat - F D_th| ≤ e1 := by
      rw [hroot, sub_zero]
      have h1 := abs_le.mp (hFhat_err D_hat hD_hat)
      rw [hD_hat_root, zero_sub] at h1
      exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
    rcases le_total D_th D_hat with hle | hle
    · have hs := hsec D_hat D_th hD_hat hDth_mem hle
      rw [hroot, sub_zero] at hs
      have hFpos : 0 ≤ F D_hat := by linarith [mul_nonneg hν.le (sub_nonneg.mpr hle)]
      have hle_e1 : ν * (D_hat - D_th) ≤ e1 := hs.trans (by
        rwa [hroot, sub_zero, abs_of_nonneg hFpos] at hgap)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), le_div_iff₀ hν]
      linarith
    · have hs := hsec D_th D_hat hDth_mem hD_hat hle
      rw [hroot, zero_sub] at hs
      have hFneg : F D_hat ≤ 0 := by linarith [mul_nonneg hν.le (sub_nonneg.mpr hle)]
      have hle_e1 : ν * (D_th - D_hat) ≤ e1 := hs.trans (by
        rw [hroot, sub_zero, abs_of_nonpos hFneg] at hgap; exact hgap)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, le_div_iff₀ hν]
      linarith
  refine ⟨?_, hloc⟩
  have hsmall' : 2 * e1 / ν ≤ δ1 := hsmall
  have hDth_hi' : D_th + 2 * e1 / ν ≤ 1 := hDth_hi
  have hrad : 0 ≤ 2 * e1 / ν := by positivity
  set lo := D_th - 2 * e1 / ν
  set hi := D_th + 2 * e1 / ν
  have hlo_mem : lo ∈ Set.Icc (D_th - δ1) 1 := ⟨by dsimp [lo]; linarith, by dsimp [lo]; linarith⟩
  have hhi_mem : hi ∈ Set.Icc (D_th - δ1) 1 := ⟨by dsimp [hi]; linarith, hDth_hi'⟩
  have hlo_le_hi : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hmul : ν * (2 * e1 / ν) = 2 * e1 := by field_simp
  have hFlo : Fhat lo ≤ 0 := by
    have hs := hsec D_th lo hDth_mem hlo_mem (by dsimp [lo]; linarith)
    rw [hroot, zero_sub, show D_th - lo = 2 * e1 / ν by dsimp [lo]; ring, hmul] at hs
    have h1 := (abs_le.mp (hFhat_err lo hlo_mem)).2
    linarith
  have hFhi : 0 ≤ Fhat hi := by
    have hs := hsec hi D_th hhi_mem hDth_mem (by dsimp [hi]; linarith)
    rw [hroot, sub_zero, show hi - D_th = 2 * e1 / ν by dsimp [hi]; ring, hmul] at hs
    have h1 := (abs_le.mp (hFhat_err hi hhi_mem)).1
    linarith
  have hcont_sub : ContinuousOn Fhat (Set.Icc lo hi) :=
    hFhat_cont.mono (Set.Icc_subset_Icc hlo_mem.1 hhi_mem.2)
  obtain ⟨D_hat, hD_hat_mem, hD_hat_eq⟩ := intermediate_value_Icc hlo_le_hi hcont_sub ⟨hFlo, hFhi⟩
  exact ⟨D_hat, hD_hat_mem, hD_hat_eq⟩

/-- **Stage-2 global post-cut effective budget sensitivity** for general measures. -/
theorem measure_eqEffectiveBudget_sensitivity
    {a_bar D_hat D_th S1_hat S1_true SD_hat SD_true d0 s0 : ℝ}
    (ha : 0 ≤ a_bar) (hd0 : 0 < d0) (hs0 : 0 < s0)
    (hDth_lo : d0 ≤ D_th) (hDhat_lo : d0 ≤ D_hat) (ha_le : a_bar ≤ D_hat)
    (hS1_nonneg : 0 ≤ S1_true) (hS1_le : S1_true ≤ SD_true)
    (hSD_lo : s0 ≤ SD_true) (hSDhat_lo : s0 ≤ SD_hat) :
    |measureEqEffectiveBudget a_bar D_hat S1_hat SD_hat -
        measureEqEffectiveBudget a_bar D_th S1_true SD_true| ≤
      (a_bar / d0 ^ 2) * |D_hat - D_th| + (|S1_hat - S1_true| + |SD_hat - SD_true|) / s0 := by
  have hDth_pos : 0 < D_th := hd0.trans_le hDth_lo
  have hDhat_pos : 0 < D_hat := hd0.trans_le hDhat_lo
  have hSD_pos : 0 < SD_true := hs0.trans_le hSD_lo
  have hSDhat_pos : 0 < SD_hat := hs0.trans_le hSDhat_lo
  have hA_bound : |1 - a_bar / D_hat| ≤ 1 := by
    have h1 : 0 ≤ 1 - a_bar / D_hat := by rw [sub_nonneg, div_le_one hDhat_pos]; exact ha_le
    have h2 : 1 - a_bar / D_hat ≤ 1 := by linarith [div_nonneg ha hDhat_pos.le]
    rw [abs_of_nonneg h1]; exact h2
  have hB_bound : |S1_true / SD_true| ≤ 1 := by
    have h1 : 0 ≤ S1_true / SD_true := div_nonneg hS1_nonneg hSD_pos.le
    have h2 : S1_true / SD_true ≤ 1 := (div_le_one hSD_pos).mpr hS1_le
    rw [abs_of_nonneg h1]; exact h2
  have hAdiff : |(1 - a_bar / D_hat) - (1 - a_bar / D_th)| ≤ (a_bar / d0 ^ 2) * |D_hat - D_th| := by
    have heq : (1 - a_bar / D_hat) - (1 - a_bar / D_th) =
        a_bar * (D_hat - D_th) / (D_hat * D_th) := by
      field_simp; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos (mul_pos hDhat_pos hDth_pos)]
    have hdd : d0 ^ 2 ≤ D_hat * D_th := by nlinarith only [hd0, hDth_lo, hDhat_lo]
    rw [div_eq_mul_inv, mul_assoc, mul_comm (|D_hat - D_th|), ← mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hdd) ha
  have hBdiff : |S1_hat / SD_hat - S1_true / SD_true| ≤
      (|S1_hat - S1_true| + |SD_hat - SD_true|) / s0 := by
    have heq : S1_hat / SD_hat - S1_true / SD_true =
        ((S1_hat - S1_true) + (S1_true / SD_true) * (SD_true - SD_hat)) / SD_hat := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos hSDhat_pos]
    have hnum : |(S1_hat - S1_true) + (S1_true / SD_true) * (SD_true - SD_hat)| ≤
        |S1_hat - S1_true| + |SD_hat - SD_true| := by
      calc |(S1_hat - S1_true) + (S1_true / SD_true) * (SD_true - SD_hat)|
          ≤ |S1_hat - S1_true| + |(S1_true / SD_true) * (SD_true - SD_hat)| := abs_add_le _ _
        _ = |S1_hat - S1_true| + |S1_true / SD_true| * |SD_true - SD_hat| := by rw [abs_mul]
        _ ≤ |S1_hat - S1_true| + 1 * |SD_true - SD_hat| :=
            add_le_add_right (mul_le_mul_of_nonneg_right hB_bound (abs_nonneg _)) _
        _ = |S1_hat - S1_true| + |SD_hat - SD_true| := by rw [one_mul, abs_sub_comm SD_true SD_hat]
    exact div_le_div₀ (by positivity) hnum hs0 hSDhat_lo
  have hsplit : measureEqEffectiveBudget a_bar D_hat S1_hat SD_hat -
      measureEqEffectiveBudget a_bar D_th S1_true SD_true =
      -((1 - a_bar / D_hat) * (S1_hat / SD_hat - S1_true / SD_true) +
        ((1 - a_bar / D_hat) - (1 - a_bar / D_th)) * (S1_true / SD_true)) := by
    unfold measureEqEffectiveBudget; ring
  rw [hsplit, abs_neg]
  calc |(1 - a_bar / D_hat) * (S1_hat / SD_hat - S1_true / SD_true) +
          ((1 - a_bar / D_hat) - (1 - a_bar / D_th)) * (S1_true / SD_true)|
      ≤ |(1 - a_bar / D_hat) * (S1_hat / SD_hat - S1_true / SD_true)| +
          |((1 - a_bar / D_hat) - (1 - a_bar / D_th)) * (S1_true / SD_true)| := abs_add_le _ _
    _ = |1 - a_bar / D_hat| * |S1_hat / SD_hat - S1_true / SD_true| +
          |(1 - a_bar / D_hat) - (1 - a_bar / D_th)| * |S1_true / SD_true| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * ((|S1_hat - S1_true| + |SD_hat - SD_true|) / s0) +
          ((a_bar / d0 ^ 2) * |D_hat - D_th|) * 1 :=
        add_le_add
          (mul_le_mul hA_bound hBdiff (abs_nonneg _) zero_le_one)
          (mul_le_mul hAdiff hB_bound (abs_nonneg _) (by positivity))
    _ = (a_bar / d0 ^ 2) * |D_hat - D_th| + (|S1_hat - S1_true| + |SD_hat - SD_true|) / s0 := by
        ring

/-- **End-to-end general-measure Regime 3 equilibrium budget bound.**
Combines root displacement `|D_hat - D_th| ≤ r_err`, Stieltjes uniform error `ε_S`, and Stieltjes
Lipschitz regularity on `[d0, 1]` for arbitrary compactly supported positive Borel/Radon measures
`M, Mhat` on `[0, rbar]`. -/
theorem measure_global_equilibrium_budget_bound
    (M Mhat : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure Mhat]
    {rbar a_bar d0 s0 D_th D_hat r_err ε_S : ℝ}
    (hrbar0 : 0 ≤ rbar) (hrbar1 : rbar < 1) (ha : 0 ≤ a_bar)
    (hd0_rbar : rbar < d0) (hd0_pos : 0 < d0) (hs0 : 0 < s0)
    (hDth_lo : d0 ≤ D_th) (hDth_hi : D_th ≤ 1)
    (hDhat_lo : d0 ≤ D_hat) (ha_le : a_bar ≤ D_hat)
    (hM : M (Set.Icc 0 rbar)ᶜ = 0)
    (hSD_lo : s0 ≤ measureStieltjes M D_th)
    (hSDhat_lo : s0 ≤ measureStieltjes Mhat D_hat)
    (hD_err : |D_hat - D_th| ≤ r_err)
    (hS1_err : |measureStieltjes Mhat 1 - measureStieltjes M 1| ≤ ε_S)
    (hSD_err : |measureStieltjes Mhat D_hat - measureStieltjes M D_hat| ≤ ε_S) :
    |measureEqEffectiveBudget a_bar D_hat (measureStieltjes Mhat 1) (measureStieltjes Mhat D_hat) -
        measureEqEffectiveBudget a_bar D_th (measureStieltjes M 1) (measureStieltjes M D_th)| ≤
      (a_bar / d0 ^ 2 + M.real Set.univ / ((d0 - rbar) ^ 2 * s0)) * r_err + 2 * ε_S / s0 := by
  have _ := hrbar0
  have hS1_nn : 0 ≤ measureStieltjes M 1 :=
    measureStieltjes_nonneg M rbar 1 hrbar1 hM
  have hS1_le : measureStieltjes M 1 ≤ measureStieltjes M D_th :=
    measureStieltjes_antitoneOn M rbar hM (lt_of_lt_of_le hd0_rbar hDth_lo) hrbar1 hDth_hi
  have hsens := measure_eqEffectiveBudget_sensitivity (S1_hat := measureStieltjes Mhat 1)
    ha hd0_pos hs0 hDth_lo hDhat_lo ha_le hS1_nn hS1_le hSD_lo hSDhat_lo
  have hLip := measureStieltjes_lipschitzOn M rbar d0 hd0_rbar hM D_hat hDhat_lo D_th hDth_lo
  have hSD_tot : |measureStieltjes Mhat D_hat - measureStieltjes M D_th| ≤
      ε_S + (M.real Set.univ / (d0 - rbar) ^ 2) * |D_hat - D_th| := by
    have hsplit : measureStieltjes Mhat D_hat - measureStieltjes M D_th =
        (measureStieltjes Mhat D_hat - measureStieltjes M D_hat) +
          (measureStieltjes M D_hat - measureStieltjes M D_th) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hSD_err hLip)
  have hnum_err : |measureStieltjes Mhat 1 - measureStieltjes M 1| +
      |measureStieltjes Mhat D_hat - measureStieltjes M D_th| ≤
      2 * ε_S + (M.real Set.univ / (d0 - rbar) ^ 2) * r_err := by
    have : (M.real Set.univ / (d0 - rbar) ^ 2) * |D_hat - D_th| ≤
        (M.real Set.univ / (d0 - rbar) ^ 2) * r_err :=
      mul_le_mul_of_nonneg_left hD_err (by positivity)
    linarith
  have hdiv_err : (|measureStieltjes Mhat 1 - measureStieltjes M 1| +
      |measureStieltjes Mhat D_hat - measureStieltjes M D_th|) / s0 ≤
      (2 * ε_S + (M.real Set.univ / (d0 - rbar) ^ 2) * r_err) / s0 :=
    div_le_div_of_nonneg_right hnum_err hs0.le
  have hD_err' : (a_bar / d0 ^ 2) * |D_hat - D_th| ≤ (a_bar / d0 ^ 2) * r_err :=
    mul_le_mul_of_nonneg_left hD_err (by positivity)
  calc |measureEqEffectiveBudget a_bar D_hat (measureStieltjes Mhat 1) (measureStieltjes Mhat D_hat) -
          measureEqEffectiveBudget a_bar D_th (measureStieltjes M 1) (measureStieltjes M D_th)|
      ≤ (a_bar / d0 ^ 2) * |D_hat - D_th| +
          (|measureStieltjes Mhat 1 - measureStieltjes M 1| +
            |measureStieltjes Mhat D_hat - measureStieltjes M D_th|) / s0 := hsens
    _ ≤ (a_bar / d0 ^ 2) * r_err +
          (2 * ε_S + (M.real Set.univ / (d0 - rbar) ^ 2) * r_err) / s0 := add_le_add hD_err' hdiv_err
    _ = (a_bar / d0 ^ 2 + M.real Set.univ / ((d0 - rbar) ^ 2 * s0)) * r_err + 2 * ε_S / s0 := by
        have h1 : d0 - rbar ≠ 0 := (sub_pos.mpr hd0_rbar).ne'
        have h2 : s0 ≠ 0 := hs0.ne'
        field_simp
        ring

/-- **Moment-driven Regime 3 global equilibrium budget bound for general measures.**
Combines `measureStieltjes_moment_comparison_geom_explicit`, `measure_global_root_localization`,
and `measure_global_equilibrium_budget_bound`: any finite measure `Mhat` on `[0, rbar]` matching the
first `L` moments of `M` within `δ_mom` achieves `O(δ_mom + (rbar / d0)^L)` error in both the
equilibrium cut root `D_hat` and the post-cut effective budget `measureEqEffectiveBudget`. -/
theorem measure_global_equilibrium_budget_from_moments
    (M Mhat : Measure ℝ) [IsFiniteMeasure M] [IsFiniteMeasure Mhat]
    {rbar a_bar A sF sX θ d0 s0 D_th δ1 ν δ_mom : ℝ} {L : ℕ}
    (hrbar0 : 0 ≤ rbar) (hrbar1 : rbar < 1) (ha : 0 ≤ a_bar)
    (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 ≤ θ)
    (hd0_rbar : rbar < d0) (hd0_pos : 0 < d0) (hs0 : 0 < s0)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hδm : 0 ≤ δ_mom)
    (hd0_le : d0 ≤ D_th - δ1) (ha_lt : a_bar + 2 * A * sF * sX < D_th - δ1)
    (hM : M (Set.Icc 0 rbar)ᶜ = 0) (hMhat : Mhat (Set.Icc 0 rbar)ᶜ = 0)
    (hmom : ∀ m < L, |measureMoment Mhat m - measureMoment M m| ≤ δ_mom)
    (hroot : measurePostCutF a_bar A sF sX θ M D_th = 0)
    (hdiff : ∀ z ∈ Set.Ioo (D_th - δ1) 1, DifferentiableAt ℝ (measurePostCutF a_bar A sF sX θ M) z)
    (hslope : ∀ z ∈ Set.Ioo (D_th - δ1) 1, ν ≤ deriv (measurePostCutF a_bar A sF sX θ M) z)
    (hSD_lo : s0 ≤ measureStieltjes M D_th)
    (hSDhat_lo : ∀ D_hat ∈ Set.Icc (D_th - δ1) 1, s0 ≤ measureStieltjes Mhat D_hat)
    (hsmall : let ε_S := δ_mom * ((L : ℝ) / (min d0 1) ^ L) +
                (Mhat.real Set.univ + M.real Set.univ) * (rbar / d0) ^ L / (d0 - rbar)
              2 * (θ / (2 * A * sX ^ 2) * ε_S) / ν ≤ δ1)
    (hDth_hi : let ε_S := δ_mom * ((L : ℝ) / (min d0 1) ^ L) +
                (Mhat.real Set.univ + M.real Set.univ) * (rbar / d0) ^ L / (d0 - rbar)
              D_th + 2 * (θ / (2 * A * sX ^ 2) * ε_S) / ν ≤ 1) :
    let ε_S := δ_mom * ((L : ℝ) / (min d0 1) ^ L) +
      (Mhat.real Set.univ + M.real Set.univ) * (rbar / d0) ^ L / (d0 - rbar)
    let r_err := 2 * (θ / (2 * A * sX ^ 2) * ε_S) / ν
    ∃ D_hat ∈ Set.Icc (D_th - r_err) (D_th + r_err),
      measurePostCutF a_bar A sF sX θ Mhat D_hat = 0 ∧
      |measureEqEffectiveBudget a_bar D_hat (measureStieltjes Mhat 1) (measureStieltjes Mhat D_hat) -
        measureEqEffectiveBudget a_bar D_th (measureStieltjes M 1) (measureStieltjes M D_th)| ≤
        (a_bar / d0 ^ 2 + M.real Set.univ / ((d0 - rbar) ^ 2 * s0)) * r_err + 2 * ε_S / s0 := by
  intro ε_S r_err
  have hδd : 0 < d0 - rbar := sub_pos.mpr hd0_rbar
  have hεS : 0 ≤ ε_S := by
    dsimp [ε_S]
    have : 0 < min d0 1 := lt_min hd0_pos zero_lt_one
    positivity
  have hS_unif : ∀ z ∈ Set.Icc d0 1, |measureStieltjes Mhat z - measureStieltjes M z| ≤ ε_S := by
    intro z hz
    have h1 := measureStieltjes_moment_comparison_geom_explicit Mhat M rbar z (d0 - rbar) δ_mom L
      hrbar0 hδd (by linarith [hz.1]) hMhat hM hδm hmom
    refine h1.trans ?_
    have hz_pos : 0 < z := lt_of_lt_of_le hd0_pos hz.1
    have hmin_pos : 0 < min d0 1 := lt_min hd0_pos zero_lt_one
    have hmin_le : min d0 1 ≤ min z 1 := le_min (le_trans (min_le_left _ _) hz.1) (min_le_right _ _)
    have hpow_min : (min d0 1) ^ L ≤ (min z 1) ^ L := pow_le_pow_left₀ hmin_pos.le hmin_le L
    have hpow_z : (rbar / z) ^ L ≤ (rbar / d0) ^ L := by
      refine pow_le_pow_left₀ (div_nonneg hrbar0 hz_pos.le) ?_ L
      exact div_le_div_of_nonneg_left hrbar0 hd0_pos hz.1
    have hterm1 : δ_mom * ((L : ℝ) / (min z 1) ^ L) ≤ δ_mom * ((L : ℝ) / (min d0 1) ^ L) := by
      refine mul_le_mul_of_nonneg_left ?_ hδm
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg L) (pow_pos hmin_pos L) hpow_min
    have hterm2 : (Mhat.real Set.univ + M.real Set.univ) * (rbar / z) ^ L / (d0 - rbar) ≤
        (Mhat.real Set.univ + M.real Set.univ) * (rbar / d0) ^ L / (d0 - rbar) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_z (by positivity)) hδd.le
    dsimp [ε_S]; linarith
  have hS_sub : ∀ z ∈ Set.Icc (D_th - δ1) 1,
      |measureStieltjes Mhat z - measureStieltjes M z| ≤ ε_S := fun z hz =>
    hS_unif z ⟨hd0_le.trans hz.1, hz.2⟩
  have hloc := measure_global_root_localization M Mhat hA hsF hsX ha hθ hδ1 hν hεS
    (lt_of_lt_of_le hd0_rbar hd0_le) (by linarith) hM hMhat hS_sub hroot hdiff hslope hsmall hDth_hi
  obtain ⟨D_hat, hD_hat_mem, hD_hat_root⟩ := hloc.1
  have hD_err : |D_hat - D_th| ≤ r_err := by
    rw [abs_le]
    constructor <;> linarith [hD_hat_mem.1, hD_hat_mem.2]
  have hr_nn : 0 ≤ r_err := by dsimp [r_err]; positivity
  have hD_hat_Icc : D_hat ∈ Set.Icc (D_th - δ1) 1 := by
    constructor
    · linarith [hD_hat_mem.1, hsmall]
    · linarith [hD_hat_mem.2, hDth_hi]
  have hD_hat_d0 : d0 ≤ D_hat := hd0_le.trans hD_hat_Icc.1
  have hD_hat_hi : D_hat ≤ 1 := hD_hat_Icc.2
  have ha_le : a_bar ≤ D_hat := by
    have : 0 < 2 * A * sF * sX := by positivity
    linarith [ha_lt, hD_hat_Icc.1]
  have h1_mem : (1 : ℝ) ∈ Set.Icc d0 1 := ⟨hd0_le.trans (by linarith [hDth_hi, hr_nn]), le_rfl⟩
  have hD_th_hi : D_th ≤ 1 := by linarith [hDth_hi, hr_nn]
  refine ⟨D_hat, hD_hat_mem, hD_hat_root, ?_⟩
  exact measure_global_equilibrium_budget_bound M Mhat hrbar0 hrbar1 ha hd0_rbar hd0_pos hs0
    (hd0_le.trans (by linarith)) hD_th_hi hD_hat_d0 ha_le hM hSD_lo (hSDhat_lo D_hat hD_hat_Icc)
    hD_err (hS_unif 1 h1_mem) (hS_unif D_hat ⟨hD_hat_d0, hD_hat_hi⟩)

end GeneralMeasureEquilibrium

/-! ## Part 2: `C^∞` Bump-Function Mollifiers & Smooth Moment-Matched Perturbations -/

section BumpMollifiers

open scoped Convolution

/-- Explicit `ContDiffBump` centered at `0` with inner radius `δ/2` and outer radius `δ`. -/
def bumpKernel (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

/-- Normalized nonnegative `C^∞` bump kernel `φ_δ` on `ℝ` with `support ⊆ ball 0 δ` and `∫ φ_δ = 1`. -/
def mollifierKernel (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (bumpKernel δ hδ).normed volume

/-- Smooth convolution mollification `φ_δ ⋆ f` of a function `f : ℝ → ℝ`. -/
def mollify (δ : ℝ) (hδ : 0 < δ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (mollifierKernel δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- Constant-outside-`[0, rbar]` Lipschitz-preserving extension of `f` to `ℝ`. -/
def clampOnIcc (rbar : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (min (max r 0) rbar)

theorem mollifierKernel_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (mollifierKernel δ hδ) :=
  (bumpKernel δ hδ).contDiff_normed

theorem mollifierKernel_nonneg (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ mollifierKernel δ hδ x :=
  (bumpKernel δ hδ).nonneg_normed x

theorem mollifierKernel_support_eq (δ : ℝ) (hδ : 0 < δ) :
    Function.support (mollifierKernel δ hδ) = Metric.ball (0 : ℝ) δ :=
  (bumpKernel δ hδ).support_normed_eq

theorem mollifierKernel_support_subset (δ : ℝ) (hδ : 0 < δ) :
    Function.support (mollifierKernel δ hδ) ⊆ Metric.ball (0 : ℝ) δ :=
  (mollifierKernel_support_eq δ hδ).subset

theorem mollifierKernel_integral (δ : ℝ) (hδ : 0 < δ) :
    ∫ x, mollifierKernel δ hδ x = 1 :=
  (bumpKernel δ hδ).integral_normed

theorem mollifierKernel_hasCompactSupport (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (mollifierKernel δ hδ) :=
  (bumpKernel δ hδ).hasCompactSupport_normed

theorem mollifierKernel_le_bound (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    mollifierKernel δ hδ x ≤ 1 / volume.real (Metric.closedBall (0 : ℝ) (δ / 2)) :=
  (bumpKernel δ hδ).normed_le_div_measure_closedBall_rIn volume x

theorem mollifierKernel_pos_of_mem_ball (δ : ℝ) (hδ : 0 < δ) {x : ℝ}
    (hx : x ∈ Metric.ball (0 : ℝ) δ) : 0 < mollifierKernel δ hδ x := by
  have hne : mollifierKernel δ hδ x ≠ 0 := by
    rw [← Function.mem_support, mollifierKernel_support_eq]
    exact hx
  exact (mollifierKernel_nonneg δ hδ x).lt_of_ne' hne

/-- **(2a) Smoothness of convolution mollification** for any locally integrable function `f`. -/
theorem mollify_contDiff (δ : ℝ) (hδ : 0 < δ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify δ hδ f) :=
  (mollifierKernel_hasCompactSupport δ hδ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierKernel_contDiff δ hδ) hf

/-- **(2a) Uniform sup-norm convergence of `φ_δ ⋆ f`** on `[0, rbar]` for functions Lipschitz on
`[-δ, rbar + δ]`. -/
theorem mollify_uniform_approx (rbar δ : ℝ) (hδ : 0 < δ)
    {f : ℝ → ℝ} {L : NNReal} (hf_loc : LocallyIntegrable f volume)
    (hf_lip : LipschitzOnWith L f (Set.Icc (-δ) (rbar + δ))) :
    ContDiff ℝ ∞ (mollify δ hδ f) ∧
      ∀ r ∈ Set.Icc 0 rbar, |mollify δ hδ f r - f r| ≤ (L : ℝ) * δ := by
  refine ⟨mollify_contDiff δ hδ hf_loc, fun r hr => ?_⟩
  rw [← Real.dist_eq]
  refine (bumpKernel δ hδ).dist_normed_convolution_le (μ := volume) hf_loc.aestronglyMeasurable ?_
  intro x hx
  change x ∈ Metric.ball r δ at hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hx_mem : x ∈ Set.Icc (-δ) (rbar + δ) := by
    constructor
    · linarith [(abs_lt.mp hx).1, hr.1]
    · linarith [(abs_lt.mp hx).2, hr.2]
  have hr_mem : r ∈ Set.Icc (-δ) (rbar + δ) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hdist := hf_lip.dist_le_mul x hx_mem r hr_mem
  have hle : (L : ℝ) * dist x r ≤ (L : ℝ) * δ := by
    rw [Real.dist_eq]
    exact mul_le_mul_of_nonneg_left hx.le L.coe_nonneg
  exact hdist.trans hle

private theorem abs_clamp_sub_le (rbar x y : ℝ) (hrbar : 0 ≤ rbar) :
    |min (max x 0) rbar - min (max y 0) rbar| ≤ |x - y| := by
  have hmax : |max x 0 - max y 0| ≤ |x - y| := by
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy]
  have hmin : ∀ a b : ℝ, |min a rbar - min b rbar| ≤ |a - b| := by
    intro a b
    rcases le_total a rbar with ha | ha <;> rcases le_total b rbar with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right ha, min_eq_right hb]
  have _ := hrbar
  exact (hmin (max x 0) (max y 0)).trans hmax

/-- **(2a) Smooth uniform mollification of any `L`-Lipschitz function on `[0, rbar]`**:
extending by clamping outside `[0, rbar]` and convolving with `mollifierKernel δ hδ` yields a `C^∞`
function within `L * δ` uniformly on `[0, rbar]`. -/
theorem lipschitzOnWith_exists_smooth_mollification (rbar δ : ℝ) (hrbar : 0 ≤ rbar) (hδ : 0 < δ)
    {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzOnWith L f (Set.Icc 0 rbar)) :
    let f_δ := mollify δ hδ (clampOnIcc rbar f)
    ContDiff ℝ ∞ f_δ ∧ ∀ r ∈ Set.Icc 0 rbar, |f_δ r - f r| ≤ (L : ℝ) * δ := by
  intro f_δ
  have hclamp_mem : ∀ r : ℝ, min (max r 0) rbar ∈ Set.Icc 0 rbar := fun r =>
    ⟨le_min (le_max_right r 0) hrbar, min_le_right _ _⟩
  have hclamp_lip : LipschitzWith L (clampOnIcc rbar f) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [clampOnIcc]
    have h1 := hf.dist_le_mul _ (hclamp_mem x) _ (hclamp_mem y)
    rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le rbar x y hrbar) L.coe_nonneg)
  have hloc : LocallyIntegrable (clampOnIcc rbar f) volume := hclamp_lip.continuous.locallyIntegrable
  have happrox := mollify_uniform_approx rbar δ hδ hloc hclamp_lip.lipschitzOnWith
  refine ⟨happrox.1, fun r hr => ?_⟩
  have heq : clampOnIcc rbar f r = f r := by
    dsimp [clampOnIcc]
    rw [max_eq_left hr.1, min_eq_left hr.2]
  simpa [heq] using happrox.2 r hr

/-- Integrating the smooth mollification against any finite measure `μ` supported on `[0, rbar]`
incurs error at most `μ.real Set.univ * L * δ`. -/
theorem mollify_measure_integral_approx (μ : Measure ℝ) [IsFiniteMeasure μ]
    (rbar δ : ℝ) (hrbar : 0 ≤ rbar) (hδ : 0 < δ) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0)
    {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzOnWith L f (Set.Icc 0 rbar)) :
    let f_δ := mollify δ hδ (clampOnIcc rbar f)
    |∫ r, f_δ r ∂μ - ∫ r, f r ∂μ| ≤ μ.real Set.univ * ((L : ℝ) * δ) := by
  intro f_δ
  obtain ⟨hfδ_sm, hunif⟩ := lipschitzOnWith_exists_smooth_mollification rbar δ hrbar hδ hf
  have hIf : Integrable f μ := CurrentMM.p1_integrable_of_supp μ rbar hμ f hf.continuousOn
  have hIfδ : Integrable f_δ μ :=
    CurrentMM.p1_integrable_of_supp μ rbar hμ f_δ hfδ_sm.continuous.continuousOn
  rw [← integral_sub hIfδ hIf]
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (f := fun r => f_δ r - f r)
    (C := (L : ℝ) * δ) ?_
  · simpa [Real.norm_eq_abs, mul_comm] using hnorm
  · filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
    rw [Real.norm_eq_abs]
    exact hunif r hr

/-! ### Part 2b: Explicit `C^∞` Compactly Supported Moment-Annihilating Perturbations -/

/-- Second-difference `C^∞` compactly supported perturbation on `(a, b)`:
`η₂(r) = ψ(r - (c - h)) - 2 ψ(r - c) + ψ(r - (c + h))` with `c = (a + b)/2`, `h = (b - a)/4`,
and `ψ = mollifierKernel ((b - a)/8)`. Annihilates moments `k_0 = k_1 = 0` while keeping
`∫ (D - r)⁻¹ η₂(r) dr > 0` for all `D > b`. -/
def smoothMomPerturb2 (a b : ℝ) (hab : a < b) (r : ℝ) : ℝ :=
  let c := (a + b) / 2
  let h := (b - a) / 4
  let R := (b - a) / 8
  let ψ := mollifierKernel R (by change 0 < (b - a) / 8; linarith)
  ψ (r - (c - h)) - 2 * ψ (r - c) + ψ (r - (c + h))

/-- Third-difference `C^∞` compactly supported perturbation on `(a, b)`:
`η₃(r) = ψ(r - (c + 3h)) - 3 ψ(r - (c + h)) + 3 ψ(r - (c - h)) - ψ(r - (c - 3h))` with
`c = (a + b)/2`, `h = (b - a)/8`, and `ψ = mollifierKernel ((b - a)/16)`.
Annihilates moments `k_0 = k_1 = k_2 = 0` while keeping `∫ (D - r)⁻¹ η₃(r) dr > 0` for `D > b`. -/
def smoothMomPerturb3 (a b : ℝ) (hab : a < b) (r : ℝ) : ℝ :=
  let c := (a + b) / 2
  let h := (b - a) / 8
  let R := (b - a) / 16
  let ψ := mollifierKernel R (by change 0 < (b - a) / 16; linarith)
  ψ (r - (c + 3 * h)) - 3 * ψ (r - (c + h)) + 3 * ψ (r - (c - h)) - ψ (r - (c - 3 * h))

/-- Positive Borel/Radon measure induced by a nonnegative density `ρ : ℝ → ℝ` with respect to
Lebesgue measure. -/
def smoothDensityMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (ρ r))

private theorem continuous_mul_shifted_bump {a b y R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall y R ⊆ Set.Ioo a b) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) :
    Continuous fun r => G r * mollifierKernel R hR (r - y) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r ∈ Set.Ioo a b
  · have hG_at : ContinuousAt G r :=
      (hG.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hψ_at : ContinuousAt (fun t => mollifierKernel R hR (t - y)) r :=
      (mollifierKernel_contDiff R hR).continuous.continuousAt.comp
        (continuous_id.sub continuous_const).continuousAt
    exact hG_at.mul hψ_at
  · have hr_out : r ∈ (Metric.closedBall y R)ᶜ := fun hmem => hr (hsub hmem)
    have hnb : (Metric.closedBall y R)ᶜ ∈ 𝓝 r :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hr_out
    refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
      (Filter.eventually_of_mem hnb fun t ht => ?_)
    have hnotin : t - y ∉ Metric.ball (0 : ℝ) R := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le] at ht
      exact ht.le
    have hψ0 : mollifierKernel R hR (t - y) = 0 := by
      rw [← Function.notMem_support, mollifierKernel_support_eq]
      exact hnotin
    simp [hψ0]

private theorem integrable_mul_shifted_bump {a b y R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall y R ⊆ Set.Ioo a b) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) :
    Integrable (fun r => G r * mollifierKernel R hR (r - y)) volume := by
  refine (continuous_mul_shifted_bump hR hsub hG).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
  intro r hr
  rw [Function.mem_support] at hr
  have hψne : mollifierKernel R hR (r - y) ≠ 0 := fun h0 => hr (by simp [h0])
  have hmem : r - y ∈ Metric.ball (0 : ℝ) R := by
    rw [← mollifierKernel_support_eq R hR]; exact Function.mem_support.mpr hψne
  have hclosed : r ∈ Metric.closedBall y R := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.le
  exact Set.Ioo_subset_Icc_self (hsub hclosed)

private theorem integrable_shifted_mul_bump {a b y R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall y R ⊆ Set.Ioo a b) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) :
    Integrable (fun u => G (u + y) * mollifierKernel R hR u) volume := by
  have hcont : Continuous fun u => G (u + y) * mollifierKernel R hR u := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u + y ∈ Set.Ioo a b
    · have hadd : ContinuousAt (fun t => t + y) u := (continuous_id.add continuous_const).continuousAt
      have hG_at : ContinuousAt (G ∘ fun t => t + y) u :=
        ContinuousAt.comp ((hG.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hu)) hadd
      exact hG_at.mul (mollifierKernel_contDiff R hR).continuous.continuousAt
    · have hu_out : u ∈ (Metric.closedBall (0 : ℝ) R)ᶜ := fun hmem => by
        apply hu
        apply hsub
        rw [Metric.mem_closedBall, Real.dist_eq] at hmem ⊢
        simpa [add_sub_cancel_right] using hmem
      have hnb : (Metric.closedBall (0 : ℝ) R)ᶜ ∈ 𝓝 u :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu_out
      refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
        (Filter.eventually_of_mem hnb fun t ht => ?_)
      have hnotin : t ∉ Metric.ball (0 : ℝ) R := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
        exact ht.le
      have hψ0 : mollifierKernel R hR t = 0 := by
        rw [← Function.notMem_support, mollifierKernel_support_eq]; exact hnotin
      simp [hψ0]
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
  intro u hu
  rw [Function.mem_support] at hu
  have hψne : mollifierKernel R hR u ≠ 0 := fun h0 => hu (by simp [h0])
  have hmem : u ∈ Metric.ball (0 : ℝ) R := by
    rw [← mollifierKernel_support_eq R hR]; exact Function.mem_support.mpr hψne
  exact Metric.ball_subset_closedBall hmem

theorem smoothMomPerturb2_contDiff (a b : ℝ) (hab : a < b) :
    ContDiff ℝ ∞ (smoothMomPerturb2 a b hab) := by
  unfold smoothMomPerturb2
  set c := (a + b) / 2
  set h := (b - a) / 4
  set R := (b - a) / 8
  have hR : 0 < R := by change 0 < (b - a) / 8; linarith
  have hψ := mollifierKernel_contDiff R hR
  exact ((hψ.comp (contDiff_id.sub contDiff_const)).sub
    ((hψ.comp (contDiff_id.sub contDiff_const)).const_smul (2 : ℝ))).add
    (hψ.comp (contDiff_id.sub contDiff_const))

theorem smoothMomPerturb2_support_subset (a b : ℝ) (hab : a < b) :
    Function.support (smoothMomPerturb2 a b hab) ⊆ Set.Ioo a b := by
  intro r hr
  unfold smoothMomPerturb2 at hr
  set c := (a + b) / 2
  set h := (b - a) / 4
  set R := (b - a) / 8
  have hR : 0 < R := by change 0 < (b - a) / 8; linarith
  have hz : ∀ y ∈ ({c - h, c, c + h} : Set ℝ), r ∉ Set.Ioo a b →
      mollifierKernel R hR (r - y) = 0 := by
    intro y hy hnot
    rw [← Function.notMem_support, mollifierKernel_support_eq R hR, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, not_lt]
    have hyb : a + R ≤ y ∧ y ≤ b - R := by
      rcases hy with rfl | rfl | rfl <;> constructor <;> dsimp [c, h, R] <;> linarith
    rcases not_and_or.mp hnot with hla | hlb
    · have : r ≤ a := le_of_not_gt hla
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : b ≤ r := le_of_not_gt hlb
      rw [abs_of_nonneg (by linarith)]
      linarith
  by_contra hnot
  have h1 := hz (c - h) (by simp) hnot
  have h2 := hz c (by simp) hnot
  have h3 := hz (c + h) (by simp) hnot
  rw [Function.mem_support] at hr
  dsimp only [c, h, R] at h1 h2 h3 hr
  rw [h1, h2, h3] at hr
  norm_num at hr

theorem smoothMomPerturb2_hasCompactSupport (a b : ℝ) (hab : a < b) :
    HasCompactSupport (smoothMomPerturb2 a b hab) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    ((smoothMomPerturb2_support_subset a b hab).trans Set.Ioo_subset_Icc_self)

theorem smoothMomPerturb2_bounded (a b : ℝ) (hab : a < b) :
    ∃ B > 0, ∀ r : ℝ, |smoothMomPerturb2 a b hab r| ≤ B := by
  set R := (b - a) / 8
  have hR : 0 < R := by change 0 < (b - a) / 8; linarith
  set M := 1 / volume.real (Metric.closedBall (0 : ℝ) (R / 2))
  have hM : 0 < M := by
    dsimp [M]
    have hvol : 0 < volume.real (Metric.closedBall (0 : ℝ) (R / 2)) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
        measure_closedBall_lt_top.ne
    positivity
  refine ⟨4 * M, by positivity, fun r => ?_⟩
  unfold smoothMomPerturb2
  set c := (a + b) / 2
  set h := (b - a) / 4
  have hbd : ∀ u, |mollifierKernel R hR u| ≤ M := fun u => by
    rw [abs_of_nonneg (mollifierKernel_nonneg R hR u)]
    exact mollifierKernel_le_bound R hR u
  calc |mollifierKernel R hR (r - (c - h)) - 2 * mollifierKernel R hR (r - c) +
          mollifierKernel R hR (r - (c + h))|
      ≤ |mollifierKernel R hR (r - (c - h)) - 2 * mollifierKernel R hR (r - c)| +
          |mollifierKernel R hR (r - (c + h))| := abs_add_le _ _
    _ ≤ (|mollifierKernel R hR (r - (c - h))| + 2 * |mollifierKernel R hR (r - c)|) +
          |mollifierKernel R hR (r - (c + h))| := by
        gcongr
        calc |mollifierKernel R hR (r - (c - h)) - 2 * mollifierKernel R hR (r - c)|
            ≤ |mollifierKernel R hR (r - (c - h))| + |2 * mollifierKernel R hR (r - c)| :=
              abs_sub _ _
          _ = |mollifierKernel R hR (r - (c - h))| + 2 * |mollifierKernel R hR (r - c)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (M + 2 * M) + M := by gcongr <;> exact hbd _
    _ = 4 * M := by ring

theorem integral_mul_smoothMomPerturb2 (a b : ℝ) (hab : a < b) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) :
    let c := (a + b) / 2
    let h := (b - a) / 4
    let R := (b - a) / 8
    ∫ r, G r * smoothMomPerturb2 a b hab r =
      ∫ u, (G (u + (c - h)) - 2 * G (u + c) + G (u + (c + h))) *
        mollifierKernel R (by change 0 < (b - a) / 8; linarith) u := by
  intro c h R
  have hR : 0 < R := by change 0 < (b - a) / 8; linarith
  have hsub1 : Metric.closedBall (c - h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub2 : Metric.closedBall c R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub3 : Metric.closedBall (c + h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hi1 := integrable_mul_shifted_bump hR hsub1 hG
  have hi2 := integrable_mul_shifted_bump hR hsub2 hG
  have hi3 := integrable_mul_shifted_bump hR hsub3 hG
  have hsplit : ∀ r, G r * smoothMomPerturb2 a b hab r =
      G r * mollifierKernel R hR (r - (c - h)) -
        2 * (G r * mollifierKernel R hR (r - c)) +
        G r * mollifierKernel R hR (r - (c + h)) := by
    intro r; unfold smoothMomPerturb2; ring
  simp_rw [hsplit]
  have hint_lhs : ∫ r, (G r * mollifierKernel R hR (r - (c - h)) -
      2 * (G r * mollifierKernel R hR (r - c)) +
      G r * mollifierKernel R hR (r - (c + h))) =
      (∫ r, G r * mollifierKernel R hR (r - (c - h))) -
        2 * (∫ r, G r * mollifierKernel R hR (r - c)) +
        (∫ r, G r * mollifierKernel R hR (r - (c + h))) := by
    have h_a := integral_add (hi1.sub (hi2.const_mul 2)) hi3
    have h_b := integral_sub hi1 (hi2.const_mul 2)
    have h_c := integral_const_mul (μ := volume) (2 : ℝ) (fun r => G r * mollifierKernel R hR (r - c))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_a h_b
    rw [h_a, h_b, h_c]
  have ht1 : ∫ r, G r * mollifierKernel R hR (r - (c - h)) =
      ∫ u, G (u + (c - h)) * mollifierKernel R hR u := by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun r => G r * mollifierKernel R hR (r - (c - h))) (c - h)).symm
  have ht2 : ∫ r, G r * mollifierKernel R hR (r - c) =
      ∫ u, G (u + c) * mollifierKernel R hR u := by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun r => G r * mollifierKernel R hR (r - c)) c).symm
  have ht3 : ∫ r, G r * mollifierKernel R hR (r - (c + h)) =
      ∫ u, G (u + (c + h)) * mollifierKernel R hR u := by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun r => G r * mollifierKernel R hR (r - (c + h))) (c + h)).symm
  have hs1 := integrable_shifted_mul_bump hR hsub1 hG
  have hs2 := integrable_shifted_mul_bump hR hsub2 hG
  have hs3 := integrable_shifted_mul_bump hR hsub3 hG
  have hint_rhs : ∫ u, (G (u + (c - h)) - 2 * G (u + c) + G (u + (c + h))) *
      mollifierKernel R hR u =
      (∫ u, G (u + (c - h)) * mollifierKernel R hR u) -
        2 * (∫ u, G (u + c) * mollifierKernel R hR u) +
        (∫ u, G (u + (c + h)) * mollifierKernel R hR u) := by
    have hcongr : ∫ u, (G (u + (c - h)) - 2 * G (u + c) + G (u + (c + h))) *
        mollifierKernel R hR u =
        ∫ u, (G (u + (c - h)) * mollifierKernel R hR u -
          2 * (G (u + c) * mollifierKernel R hR u) +
          G (u + (c + h)) * mollifierKernel R hR u) :=
      integral_congr_ae (Eventually.of_forall fun u => by ring)
    have h_a := integral_add (hs1.sub (hs2.const_mul 2)) hs3
    have h_b := integral_sub hs1 (hs2.const_mul 2)
    have h_c := integral_const_mul (μ := volume) (2 : ℝ) (fun u => G (u + c) * mollifierKernel R hR u)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_a h_b
    rw [hcongr, h_a, h_b, h_c]
  rw [hint_lhs, hint_rhs, ht1, ht2, ht3]

theorem smoothMomPerturb2_moments (a b : ℝ) (hab : a < b) :
    (∫ r, smoothMomPerturb2 a b hab r = 0) ∧
    (∫ r, r * smoothMomPerturb2 a b hab r = 0) ∧
    (∫ r, r ^ 2 * smoothMomPerturb2 a b hab r = (b - a) ^ 2 / 8) := by
  have h0 : ∫ r, smoothMomPerturb2 a b hab r = 0 := by
    have h := integral_mul_smoothMomPerturb2 a b hab (G := fun _ => (1 : ℝ)) continuousOn_const
    simp only [one_mul] at h
    rw [h]
    have hz : ∀ u, ((1 : ℝ) - 2 * 1 + 1) *
        mollifierKernel ((b - a) / 8) (by linarith) u = 0 :=
      fun u => by ring
    simp_rw [hz]
    simp
  have h1 : ∫ r, r * smoothMomPerturb2 a b hab r = 0 := by
    have h := integral_mul_smoothMomPerturb2 a b hab (G := fun r => r) continuousOn_id
    rw [h]
    have hz : ∀ u, ((u + ((a + b) / 2 - (b - a) / 4)) - 2 * (u + (a + b) / 2) +
        (u + ((a + b) / 2 + (b - a) / 4))) * mollifierKernel ((b - a) / 8) (by linarith) u = 0 :=
      fun u => by ring
    simp [hz]
  have h2 : ∫ r, r ^ 2 * smoothMomPerturb2 a b hab r = (b - a) ^ 2 / 8 := by
    have h := integral_mul_smoothMomPerturb2 a b hab (G := fun r => r ^ 2)
      (continuous_pow 2).continuousOn
    rw [h]
    have heq : ∀ u, ((u + ((a + b) / 2 - (b - a) / 4)) ^ 2 - 2 * (u + (a + b) / 2) ^ 2 +
        (u + ((a + b) / 2 + (b - a) / 4)) ^ 2) * mollifierKernel ((b - a) / 8) (by linarith) u =
        ((b - a) ^ 2 / 8) * mollifierKernel ((b - a) / 8) (by linarith) u :=
      fun u => by ring
    simp_rw [heq, integral_const_mul, mollifierKernel_integral, mul_one]
  exact ⟨h0, h1, h2⟩

theorem smoothMomPerturb2_stieltjes_bounds (a b D : ℝ) (hab : a < b) (hD : b < D) :
    2 * ((b - a) / 4) ^ 2 / (D - a) ^ 3 ≤
      ∫ r, (1 / (D - r)) * smoothMomPerturb2 a b hab r ∧
    ∫ r, (1 / (D - r)) * smoothMomPerturb2 a b hab r ≤
      2 * ((b - a) / 4) ^ 2 / (D - b) ^ 3 := by
  have hGc : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro r hr; linarith [hr.2]
  rw [integral_mul_smoothMomPerturb2 a b hab hGc]
  set c := (a + b) / 2
  set h := (b - a) / 4
  set R := (b - a) / 8
  have hR : 0 < R := by dsimp [R]; linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hDa : 0 < D - a := by linarith
  have hDb : 0 < D - b := by linarith
  let F : ℝ → ℝ := fun u =>
    (1 / (D - (u + (c - h))) - 2 * (1 / (D - (u + c))) + 1 / (D - (u + (c + h)))) *
      mollifierKernel R hR u
  have hpt : ∀ u : ℝ,
      (2 * h ^ 2 / (D - a) ^ 3) * mollifierKernel R hR u ≤ F u ∧
      F u ≤ (2 * h ^ 2 / (D - b) ^ 3) * mollifierKernel R hR u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : ℝ) R
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v := D - (u + c)
      have hv1 : D - b < v - h := by dsimp [v]; linarith
      have hv3 : v + h < D - a := by dsimp [v]; linarith
      have hv1_pos : 0 < v - h := lt_trans hDb hv1
      have hv2_pos : 0 < v := by linarith
      have hv3_pos : 0 < v + h := by linarith
      have hid : 1 / (D - (u + (c - h))) - 2 * (1 / (D - (u + c))) + 1 / (D - (u + (c + h))) =
          2 * h ^ 2 / ((v + h) * v * (v - h)) := by
        have e1 : D - (u + (c - h)) = v + h := by dsimp [v]; ring
        have e2 : D - (u + c) = v := rfl
        have e3 : D - (u + (c + h)) = v - h := by dsimp [v]; ring
        rw [e1, e2, e3]
        field_simp
        ring
      have hden_lo : (D - b) ^ 3 ≤ (v + h) * v * (v - h) := by
        have h12 : (D - b) ^ 2 ≤ (v + h) * v := by nlinarith
        calc (D - b) ^ 3 = (D - b) ^ 2 * (D - b) := by ring
          _ ≤ ((v + h) * v) * (v - h) :=
              mul_le_mul h12 hv1.le (by positivity) (by positivity)
          _ = (v + h) * v * (v - h) := by ring
      have hden_hi : (v + h) * v * (v - h) ≤ (D - a) ^ 3 := by
        have h12 : (v + h) * v ≤ (D - a) ^ 2 := by nlinarith
        calc (v + h) * v * (v - h) = ((v + h) * v) * (v - h) := by ring
          _ ≤ (D - a) ^ 2 * (D - a) :=
              mul_le_mul h12 (by linarith) (by positivity) (by positivity)
          _ = (D - a) ^ 3 := by ring
      have hψ := mollifierKernel_nonneg R hR u
      dsimp [F]
      rw [hid]
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ hψ
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_hi
      · refine mul_le_mul_of_nonneg_right ?_ hψ
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
    · have hψ0 : mollifierKernel R hR u = 0 := by
        rw [← Function.notMem_support, mollifierKernel_support_eq]
        exact hu
      simp [F, hψ0]
  have hsub1 : Metric.closedBall (c - h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub2 : Metric.closedBall c R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub3 : Metric.closedBall (c + h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hIF : Integrable F volume := by
    have hs1 := integrable_shifted_mul_bump hR hsub1 hGc
    have hs2 := integrable_shifted_mul_bump hR hsub2 hGc
    have hs3 := integrable_shifted_mul_bump hR hsub3 hGc
    have heq : F = fun u => (1 / (D - (u + (c - h))) * mollifierKernel R hR u -
        2 * (1 / (D - (u + c)) * mollifierKernel R hR u)) +
        1 / (D - (u + (c + h))) * mollifierKernel R hR u := by
      ext u; dsimp [F]; ring
    rw [heq]
    exact (hs1.sub (hs2.const_mul 2)).add hs3
  have hIψ : Integrable (mollifierKernel R hR) volume :=
    (mollifierKernel_contDiff R hR).continuous.integrable_of_hasCompactSupport
      (mollifierKernel_hasCompactSupport R hR)
  have hlo := integral_mono (hIψ.const_mul (2 * h ^ 2 / (D - a) ^ 3)) hIF (fun u => (hpt u).1)
  have hhi := integral_mono hIF (hIψ.const_mul (2 * h ^ 2 / (D - b) ^ 3)) (fun u => (hpt u).2)
  rw [integral_const_mul, mollifierKernel_integral, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem smoothMomPerturb2_stieltjes_pos (a b D : ℝ) (hab : a < b) (hD : b < D) :
    0 < ∫ r, (1 / (D - r)) * smoothMomPerturb2 a b hab r := by
  have h1 := (smoothMomPerturb2_stieltjes_bounds a b D hab hD).1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hDa : 0 < D - a := by linarith
  have hpos : 0 < 2 * ((b - a) / 4) ^ 2 / (D - a) ^ 3 := by positivity
  exact lt_of_lt_of_le hpos h1

theorem smoothMomPerturb2_stieltjes_strictAnti (a b D₁ D₂ : ℝ) (hab : a < b) (hD₁ : b < D₁)
    (hD : D₁ < D₂) :
    ∫ r, (1 / (D₂ - r)) * smoothMomPerturb2 a b hab r <
      ∫ r, (1 / (D₁ - r)) * smoothMomPerturb2 a b hab r := by
  have hD₂ : b < D₂ := hD₁.trans hD
  have hGc1 : ContinuousOn (fun r => 1 / (D₁ - r)) (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun r hr => by linarith [hr.2]
  have hGc2 : ContinuousOn (fun r => 1 / (D₂ - r)) (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun r hr => by linarith [hr.2]
  rw [integral_mul_smoothMomPerturb2 a b hab hGc1, integral_mul_smoothMomPerturb2 a b hab hGc2]
  set c := (a + b) / 2
  set h := (b - a) / 4
  set R := (b - a) / 8
  have hR : 0 < R := by dsimp [R]; linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hD₁b : 0 < D₁ - b := by linarith
  have hD₂a : 0 < D₂ - a := by linarith
  let g : ℝ → ℝ → ℝ := fun D u =>
    (1 / (D - (u + (c - h))) - 2 * (1 / (D - (u + c))) + 1 / (D - (u + (c + h)))) *
      mollifierKernel R hR u
  have hsub1 : Metric.closedBall (c - h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub2 : Metric.closedBall c R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hsub3 : Metric.closedBall (c + h) R ⊆ Set.Ioo a b := fun r hr => by
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hint_g : ∀ D, b < D → ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) →
      Integrable (g D) volume := by
    intro D _ hGc
    have hs1 := integrable_shifted_mul_bump hR hsub1 hGc
    have hs2 := integrable_shifted_mul_bump hR hsub2 hGc
    have hs3 := integrable_shifted_mul_bump hR hsub3 hGc
    have heq : g D = fun u => (1 / (D - (u + (c - h))) * mollifierKernel R hR u -
        2 * (1 / (D - (u + c)) * mollifierKernel R hR u)) +
        1 / (D - (u + (c + h))) * mollifierKernel R hR u := by
      ext u; dsimp [g]; ring
    rw [heq]
    exact (hs1.sub (hs2.const_mul 2)).add hs3
  have hI1 := hint_g D₁ hD₁ hGc1
  have hI2 := hint_g D₂ hD₂ hGc2
  have hdiff_int : Integrable (fun u => g D₁ u - g D₂ u) volume := hI1.sub hI2
  have hdiff_nn : ∀ u, 0 ≤ g D₁ u - g D₂ u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : ℝ) R
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v1 := D₁ - (u + c)
      set v2 := D₂ - (u + c)
      have hv1_lo : 0 < v1 - h := by dsimp [v1]; linarith
      have hv1_0 : 0 < v1 := by linarith
      have hv1_hi : 0 < v1 + h := by linarith
      have hv2_lo : 0 < v2 - h := by dsimp [v2]; linarith
      have hv2_0 : 0 < v2 := by linarith
      have hv2_hi : 0 < v2 + h := by linarith
      have hv_lt : v1 < v2 := by dsimp [v1, v2]; linarith
      have hid1 : 1 / (D₁ - (u + (c - h))) - 2 * (1 / (D₁ - (u + c))) + 1 / (D₁ - (u + (c + h))) =
          2 * h ^ 2 / ((v1 + h) * v1 * (v1 - h)) := by
        have e1 : D₁ - (u + (c - h)) = v1 + h := by dsimp [v1]; ring
        have e2 : D₁ - (u + c) = v1 := rfl
        have e3 : D₁ - (u + (c + h)) = v1 - h := by dsimp [v1]; ring
        rw [e1, e2, e3]; field_simp [hv1_hi.ne', hv1_0.ne', hv1_lo.ne']; ring
      have hid2 : 1 / (D₂ - (u + (c - h))) - 2 * (1 / (D₂ - (u + c))) + 1 / (D₂ - (u + (c + h))) =
          2 * h ^ 2 / ((v2 + h) * v2 * (v2 - h)) := by
        have e1 : D₂ - (u + (c - h)) = v2 + h := by dsimp [v2]; ring
        have e2 : D₂ - (u + c) = v2 := rfl
        have e3 : D₂ - (u + (c + h)) = v2 - h := by dsimp [v2]; ring
        rw [e1, e2, e3]; field_simp [hv2_hi.ne', hv2_0.ne', hv2_lo.ne']; ring
      have hprod_lt : (v1 + h) * v1 * (v1 - h) < (v2 + h) * v2 * (v2 - h) := by
        have h12 : (v1 + h) * v1 < (v2 + h) * v2 := by nlinarith
        calc (v1 + h) * v1 * (v1 - h) < ((v2 + h) * v2) * (v1 - h) :=
              mul_lt_mul_of_pos_right h12 hv1_lo
          _ < ((v2 + h) * v2) * (v2 - h) :=
              mul_lt_mul_of_pos_left (by linarith) (mul_pos hv2_hi hv2_0)
      have hden1_pos : 0 < (v1 + h) * v1 * (v1 - h) := mul_pos (mul_pos hv1_hi hv1_0) hv1_lo
      have hval_lt : 2 * h ^ 2 / ((v2 + h) * v2 * (v2 - h)) ≤
          2 * h ^ 2 / ((v1 + h) * v1 * (v1 - h)) :=
        div_le_div_of_nonneg_left (by positivity) hden1_pos hprod_lt.le
      dsimp [g]
      rw [hid1, hid2, ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr hval_lt) (mollifierKernel_nonneg R hR u)
    · have hψ0 : mollifierKernel R hR u = 0 := by
        rw [← Function.notMem_support, mollifierKernel_support_eq]; exact hu
      simp [g, hψ0]
  have hpos_int : 0 < ∫ u, (g D₁ u - g D₂ u) := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int]
    have hball_sub : Metric.ball (0 : ℝ) R ⊆ Function.support (fun u => g D₁ u - g D₂ u) := by
      intro u hu
      rw [Function.mem_support]
      have hψp : 0 < mollifierKernel R hR u := mollifierKernel_pos_of_mem_ball R hR hu
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v1 := D₁ - (u + c)
      set v2 := D₂ - (u + c)
      have hv1_lo : 0 < v1 - h := by dsimp [v1]; linarith
      have hv1_0 : 0 < v1 := by linarith
      have hv1_hi : 0 < v1 + h := by linarith
      have hv2_lo : 0 < v2 - h := by dsimp [v2]; linarith
      have hv2_0 : 0 < v2 := by linarith
      have hv2_hi : 0 < v2 + h := by linarith
      have hv_lt : v1 < v2 := by dsimp [v1, v2]; linarith
      have hid1 : 1 / (D₁ - (u + (c - h))) - 2 * (1 / (D₁ - (u + c))) + 1 / (D₁ - (u + (c + h))) =
          2 * h ^ 2 / ((v1 + h) * v1 * (v1 - h)) := by
        have e1 : D₁ - (u + (c - h)) = v1 + h := by dsimp [v1]; ring
        have e2 : D₁ - (u + c) = v1 := rfl
        have e3 : D₁ - (u + (c + h)) = v1 - h := by dsimp [v1]; ring
        rw [e1, e2, e3]; field_simp [hv1_hi.ne', hv1_0.ne', hv1_lo.ne']; ring
      have hid2 : 1 / (D₂ - (u + (c - h))) - 2 * (1 / (D₂ - (u + c))) + 1 / (D₂ - (u + (c + h))) =
          2 * h ^ 2 / ((v2 + h) * v2 * (v2 - h)) := by
        have e1 : D₂ - (u + (c - h)) = v2 + h := by dsimp [v2]; ring
        have e2 : D₂ - (u + c) = v2 := rfl
        have e3 : D₂ - (u + (c + h)) = v2 - h := by dsimp [v2]; ring
        rw [e1, e2, e3]; field_simp [hv2_hi.ne', hv2_0.ne', hv2_lo.ne']; ring
      have hprod_lt : (v1 + h) * v1 * (v1 - h) < (v2 + h) * v2 * (v2 - h) := by
        have h12 : (v1 + h) * v1 < (v2 + h) * v2 := by nlinarith
        calc (v1 + h) * v1 * (v1 - h) < ((v2 + h) * v2) * (v1 - h) :=
              mul_lt_mul_of_pos_right h12 hv1_lo
          _ < ((v2 + h) * v2) * (v2 - h) :=
              mul_lt_mul_of_pos_left (by linarith) (mul_pos hv2_hi hv2_0)
      have hden1_pos : 0 < (v1 + h) * v1 * (v1 - h) := mul_pos (mul_pos hv1_hi hv1_0) hv1_lo
      have hval_lt : 2 * h ^ 2 / ((v2 + h) * v2 * (v2 - h)) <
          2 * h ^ 2 / ((v1 + h) * v1 * (v1 - h)) :=
        div_lt_div_of_pos_left (by positivity) hden1_pos hprod_lt
      dsimp [g]
      rw [hid1, hid2, ← sub_mul]
      exact (mul_pos (sub_pos.mpr hval_lt) hψp).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℝ) hR) (measure_mono hball_sub)
  rw [integral_sub hI1 hI2] at hpos_int
  linarith

theorem smoothMomPerturb3_contDiff (a b : ℝ) (hab : a < b) :
    ContDiff ℝ ∞ (smoothMomPerturb3 a b hab) := by
  unfold smoothMomPerturb3
  set R := (b - a) / 16
  have hR : 0 < R := by change 0 < (b - a) / 16; linarith
  have hψ := mollifierKernel_contDiff R hR
  exact (((hψ.comp (contDiff_id.sub contDiff_const)).sub
    ((hψ.comp (contDiff_id.sub contDiff_const)).const_smul (3 : ℝ))).add
    ((hψ.comp (contDiff_id.sub contDiff_const)).const_smul (3 : ℝ))).sub
    (hψ.comp (contDiff_id.sub contDiff_const))

theorem smoothMomPerturb3_support_subset (a b : ℝ) (hab : a < b) :
    Function.support (smoothMomPerturb3 a b hab) ⊆ Set.Ioo a b := by
  intro r hr
  unfold smoothMomPerturb3 at hr
  set c := (a + b) / 2
  set h := (b - a) / 8
  set R := (b - a) / 16
  have hR : 0 < R := by change 0 < (b - a) / 16; linarith
  have hz : ∀ y ∈ ({c + 3 * h, c + h, c - h, c - 3 * h} : Set ℝ), r ∉ Set.Ioo a b →
      mollifierKernel R hR (r - y) = 0 := by
    intro y hy hnot
    rw [← Function.notMem_support, mollifierKernel_support_eq R hR, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, not_lt]
    have hyb : a + R ≤ y ∧ y ≤ b - R := by
      rcases hy with rfl | rfl | rfl | rfl <;> constructor <;> dsimp [c, h, R] <;> linarith
    rcases not_and_or.mp hnot with hla | hlb
    · have : r ≤ a := le_of_not_gt hla
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : b ≤ r := le_of_not_gt hlb
      rw [abs_of_nonneg (by linarith)]
      linarith
  by_contra hnot
  have h1 := hz (c + 3 * h) (by simp) hnot
  have h2 := hz (c + h) (by simp) hnot
  have h3 := hz (c - h) (by simp) hnot
  have h4 := hz (c - 3 * h) (by simp) hnot
  rw [Function.mem_support] at hr
  dsimp only [c, h, R] at h1 h2 h3 h4 hr
  rw [h1, h2, h3, h4] at hr
  norm_num at hr

theorem smoothMomPerturb3_hasCompactSupport (a b : ℝ) (hab : a < b) :
    HasCompactSupport (smoothMomPerturb3 a b hab) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    ((smoothMomPerturb3_support_subset a b hab).trans Set.Ioo_subset_Icc_self)

theorem smoothMomPerturb3_bounded (a b : ℝ) (hab : a < b) :
    ∃ B > 0, ∀ r : ℝ, |smoothMomPerturb3 a b hab r| ≤ B := by
  set R := (b - a) / 16
  have hR : 0 < R := by change 0 < (b - a) / 16; linarith
  set M := 1 / volume.real (Metric.closedBall (0 : ℝ) (R / 2))
  have hM : 0 < M := by
    dsimp [M]
    have hvol : 0 < volume.real (Metric.closedBall (0 : ℝ) (R / 2)) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
        measure_closedBall_lt_top.ne
    positivity
  refine ⟨8 * M, by positivity, fun r => ?_⟩
  unfold smoothMomPerturb3
  set c := (a + b) / 2
  set h := (b - a) / 8
  have hbd : ∀ u, |mollifierKernel R hR u| ≤ M := fun u => by
    rw [abs_of_nonneg (mollifierKernel_nonneg R hR u)]
    exact mollifierKernel_le_bound R hR u
  set t1 := mollifierKernel R hR (r - (c + 3 * h))
  set t2 := mollifierKernel R hR (r - (c + h))
  set t3 := mollifierKernel R hR (r - (c - h))
  set t4 := mollifierKernel R hR (r - (c - 3 * h))
  calc |t1 - 3 * t2 + 3 * t3 - t4|
      ≤ |t1 - 3 * t2 + 3 * t3| + |t4| := abs_sub _ _
    _ ≤ (|t1 - 3 * t2| + |3 * t3|) + |t4| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|t1| + |3 * t2|) + |3 * t3|) + |t4| := by gcongr; exact abs_sub _ _
    _ = ((|t1| + 3 * |t2|) + 3 * |t3|) + |t4| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ ((M + 3 * M) + 3 * M) + M := by gcongr <;> exact hbd _
    _ = 8 * M := by ring

theorem integral_mul_smoothMomPerturb3 (a b : ℝ) (hab : a < b) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) :
    let c := (a + b) / 2
    let h := (b - a) / 8
    let R := (b - a) / 16
    ∫ r, G r * smoothMomPerturb3 a b hab r =
      ∫ u, (G (u + (c + 3 * h)) - 3 * G (u + (c + h)) +
        3 * G (u + (c - h)) - G (u + (c - 3 * h))) *
        mollifierKernel R (by change 0 < (b - a) / 16; linarith) u := by
  intro c h R
  have hR : 0 < R := by change 0 < (b - a) / 16; linarith
  have hsub : ∀ y ∈ ({c + 3 * h, c + h, c - h, c - 3 * h} : Set ℝ),
      Metric.closedBall y R ⊆ Set.Ioo a b := by
    intro y hy r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    rcases hy with rfl | rfl | rfl | rfl <;>
      constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hi1 := integrable_mul_shifted_bump hR (hsub (c + 3 * h) (by simp)) hG
  have hi2 := integrable_mul_shifted_bump hR (hsub (c + h) (by simp)) hG
  have hi3 := integrable_mul_shifted_bump hR (hsub (c - h) (by simp)) hG
  have hi4 := integrable_mul_shifted_bump hR (hsub (c - 3 * h) (by simp)) hG
  have hsplit : ∀ r, G r * smoothMomPerturb3 a b hab r =
      G r * mollifierKernel R hR (r - (c + 3 * h)) -
        3 * (G r * mollifierKernel R hR (r - (c + h))) +
        3 * (G r * mollifierKernel R hR (r - (c - h))) -
        G r * mollifierKernel R hR (r - (c - 3 * h)) := by
    intro r; unfold smoothMomPerturb3; ring
  simp_rw [hsplit]
  have hint_lhs : ∫ r, (G r * mollifierKernel R hR (r - (c + 3 * h)) -
      3 * (G r * mollifierKernel R hR (r - (c + h))) +
      3 * (G r * mollifierKernel R hR (r - (c - h))) -
      G r * mollifierKernel R hR (r - (c - 3 * h))) =
      (∫ r, G r * mollifierKernel R hR (r - (c + 3 * h))) -
        3 * (∫ r, G r * mollifierKernel R hR (r - (c + h))) +
        3 * (∫ r, G r * mollifierKernel R hR (r - (c - h))) -
        (∫ r, G r * mollifierKernel R hR (r - (c - 3 * h))) := by
    have h_a := integral_sub ((hi1.sub (hi2.const_mul 3)).add (hi3.const_mul 3)) hi4
    have h_b := integral_add (hi1.sub (hi2.const_mul 3)) (hi3.const_mul 3)
    have h_c := integral_sub hi1 (hi2.const_mul 3)
    have h_d := integral_const_mul (μ := volume) (3 : ℝ) (fun r => G r * mollifierKernel R hR (r - (c + h)))
    have h_e := integral_const_mul (μ := volume) (3 : ℝ) (fun r => G r * mollifierKernel R hR (r - (c - h)))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_a h_b h_c
    rw [h_a, h_b, h_c, h_d, h_e]
  have htrans : ∀ y : ℝ, ∫ r, G r * mollifierKernel R hR (r - y) =
      ∫ u, G (u + y) * mollifierKernel R hR u := fun y => by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun r => G r * mollifierKernel R hR (r - y)) y).symm
  have hs1 := integrable_shifted_mul_bump hR (hsub (c + 3 * h) (by simp)) hG
  have hs2 := integrable_shifted_mul_bump hR (hsub (c + h) (by simp)) hG
  have hs3 := integrable_shifted_mul_bump hR (hsub (c - h) (by simp)) hG
  have hs4 := integrable_shifted_mul_bump hR (hsub (c - 3 * h) (by simp)) hG
  have hint_rhs : ∫ u, (G (u + (c + 3 * h)) - 3 * G (u + (c + h)) +
      3 * G (u + (c - h)) - G (u + (c - 3 * h))) * mollifierKernel R hR u =
      (∫ u, G (u + (c + 3 * h)) * mollifierKernel R hR u) -
        3 * (∫ u, G (u + (c + h)) * mollifierKernel R hR u) +
        3 * (∫ u, G (u + (c - h)) * mollifierKernel R hR u) -
        (∫ u, G (u + (c - 3 * h)) * mollifierKernel R hR u) := by
    have hcongr : ∫ u, (G (u + (c + 3 * h)) - 3 * G (u + (c + h)) +
        3 * G (u + (c - h)) - G (u + (c - 3 * h))) * mollifierKernel R hR u =
        ∫ u, (G (u + (c + 3 * h)) * mollifierKernel R hR u -
          3 * (G (u + (c + h)) * mollifierKernel R hR u) +
          3 * (G (u + (c - h)) * mollifierKernel R hR u) -
          G (u + (c - 3 * h)) * mollifierKernel R hR u) :=
      integral_congr_ae (Eventually.of_forall fun u => by ring)
    have h_a := integral_sub ((hs1.sub (hs2.const_mul 3)).add (hs3.const_mul 3)) hs4
    have h_b := integral_add (hs1.sub (hs2.const_mul 3)) (hs3.const_mul 3)
    have h_c := integral_sub hs1 (hs2.const_mul 3)
    have h_d := integral_const_mul (μ := volume) (3 : ℝ) (fun u => G (u + (c + h)) * mollifierKernel R hR u)
    have h_e := integral_const_mul (μ := volume) (3 : ℝ) (fun u => G (u + (c - h)) * mollifierKernel R hR u)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_a h_b h_c
    rw [hcongr, h_a, h_b, h_c, h_d, h_e]
  rw [hint_lhs, hint_rhs, htrans (c + 3 * h), htrans (c + h), htrans (c - h), htrans (c - 3 * h)]

theorem smoothMomPerturb3_moments (a b : ℝ) (hab : a < b) :
    (∫ r, smoothMomPerturb3 a b hab r = 0) ∧
    (∫ r, r * smoothMomPerturb3 a b hab r = 0) ∧
    (∫ r, r ^ 2 * smoothMomPerturb3 a b hab r = 0) ∧
    (∫ r, r ^ 3 * smoothMomPerturb3 a b hab r = 48 * ((b - a) / 8) ^ 3) := by
  have h0 : ∫ r, smoothMomPerturb3 a b hab r = 0 := by
    have h := integral_mul_smoothMomPerturb3 a b hab (G := fun _ => (1 : ℝ)) continuousOn_const
    simp only [one_mul] at h
    rw [h]
    have hz : ∀ u, ((1 : ℝ) - 3 * 1 + 3 * 1 - 1) *
        mollifierKernel ((b - a) / 16) (by linarith) u = 0 :=
      fun u => by ring
    simp_rw [hz]
    simp
  have h1 : ∫ r, r * smoothMomPerturb3 a b hab r = 0 := by
    have h := integral_mul_smoothMomPerturb3 a b hab (G := fun r => r) continuousOn_id
    rw [h]
    have hz : ∀ u, ((u + ((a + b) / 2 + 3 * ((b - a) / 8))) - 3 * (u + ((a + b) / 2 + (b - a) / 8)) +
        3 * (u + ((a + b) / 2 - (b - a) / 8)) - (u + ((a + b) / 2 - 3 * ((b - a) / 8)))) *
        mollifierKernel ((b - a) / 16) (by linarith) u = 0 :=
      fun u => by ring
    simp_rw [hz]
    simp
  have h2 : ∫ r, r ^ 2 * smoothMomPerturb3 a b hab r = 0 := by
    have h := integral_mul_smoothMomPerturb3 a b hab (G := fun r => r ^ 2)
      (continuous_pow 2).continuousOn
    rw [h]
    have hz : ∀ u, ((u + ((a + b) / 2 + 3 * ((b - a) / 8))) ^ 2 -
        3 * (u + ((a + b) / 2 + (b - a) / 8)) ^ 2 +
        3 * (u + ((a + b) / 2 - (b - a) / 8)) ^ 2 -
        (u + ((a + b) / 2 - 3 * ((b - a) / 8))) ^ 2) *
        mollifierKernel ((b - a) / 16) (by linarith) u = 0 :=
      fun u => by ring
    simp_rw [hz]
    simp
  have h3 : ∫ r, r ^ 3 * smoothMomPerturb3 a b hab r = 48 * ((b - a) / 8) ^ 3 := by
    have h := integral_mul_smoothMomPerturb3 a b hab (G := fun r => r ^ 3)
      (continuous_pow 3).continuousOn
    rw [h]
    have heq : ∀ u, ((u + ((a + b) / 2 + 3 * ((b - a) / 8))) ^ 3 -
        3 * (u + ((a + b) / 2 + (b - a) / 8)) ^ 3 +
        3 * (u + ((a + b) / 2 - (b - a) / 8)) ^ 3 -
        (u + ((a + b) / 2 - 3 * ((b - a) / 8))) ^ 3) *
        mollifierKernel ((b - a) / 16) (by linarith) u =
        (48 * ((b - a) / 8) ^ 3) *
          mollifierKernel ((b - a) / 16) (by linarith) u :=
      fun u => by ring
    simp_rw [heq, integral_const_mul, mollifierKernel_integral, mul_one]
  exact ⟨h0, h1, h2, h3⟩

theorem smoothMomPerturb3_stieltjes_bounds (a b D : ℝ) (hab : a < b) (hD : b < D) :
    48 * ((b - a) / 8) ^ 3 / (D - a) ^ 4 ≤
      ∫ r, (1 / (D - r)) * smoothMomPerturb3 a b hab r ∧
    ∫ r, (1 / (D - r)) * smoothMomPerturb3 a b hab r ≤
      48 * ((b - a) / 8) ^ 3 / (D - b) ^ 4 := by
  have hGc : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro r hr; linarith [hr.2]
  rw [integral_mul_smoothMomPerturb3 a b hab hGc]
  set c := (a + b) / 2
  set h := (b - a) / 8
  set R := (b - a) / 16
  have hR : 0 < R := by dsimp [R]; linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hDa : 0 < D - a := by linarith
  have hDb : 0 < D - b := by linarith
  let F : ℝ → ℝ := fun u =>
    (1 / (D - (u + (c + 3 * h))) - 3 * (1 / (D - (u + (c + h)))) +
      3 * (1 / (D - (u + (c - h)))) - 1 / (D - (u + (c - 3 * h)))) *
      mollifierKernel R hR u
  have hpt : ∀ u : ℝ,
      (48 * h ^ 3 / (D - a) ^ 4) * mollifierKernel R hR u ≤ F u ∧
      F u ≤ (48 * h ^ 3 / (D - b) ^ 4) * mollifierKernel R hR u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : ℝ) R
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - 3 * h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + 3 * h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v := D - (u + c)
      have hv1 : D - b < v - 3 * h := by dsimp [v]; linarith
      have hv4 : v + 3 * h < D - a := by dsimp [v]; linarith
      have hv1_pos : 0 < v - 3 * h := lt_trans hDb hv1
      have hv2_pos : 0 < v - h := by linarith
      have hv3_pos : 0 < v + h := by linarith
      have hv4_pos : 0 < v + 3 * h := by linarith
      have hid : 1 / (D - (u + (c + 3 * h))) - 3 * (1 / (D - (u + (c + h)))) +
          3 * (1 / (D - (u + (c - h)))) - 1 / (D - (u + (c - 3 * h))) =
          48 * h ^ 3 / ((v + 3 * h) * (v + h) * (v - h) * (v - 3 * h)) := by
        have e1 : D - (u + (c + 3 * h)) = v - 3 * h := by dsimp [v]; ring
        have e2 : D - (u + (c + h)) = v - h := by dsimp [v]; ring
        have e3 : D - (u + (c - h)) = v + h := by dsimp [v]; ring
        have e4 : D - (u + (c - 3 * h)) = v + 3 * h := by dsimp [v]; ring
        rw [e1, e2, e3, e4]
        field_simp
        ring
      have hden_lo : (D - b) ^ 4 ≤ (v + 3 * h) * (v + h) * (v - h) * (v - 3 * h) := by
        have h12 : (D - b) ^ 2 ≤ (v + 3 * h) * (v + h) := by nlinarith
        have h34 : (D - b) ^ 2 ≤ (v - h) * (v - 3 * h) := by nlinarith
        calc (D - b) ^ 4 = (D - b) ^ 2 * (D - b) ^ 2 := by ring
          _ ≤ ((v + 3 * h) * (v + h)) * ((v - h) * (v - 3 * h)) :=
              mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = (v + 3 * h) * (v + h) * (v - h) * (v - 3 * h) := by ring
      have hden_hi : (v + 3 * h) * (v + h) * (v - h) * (v - 3 * h) ≤ (D - a) ^ 4 := by
        have h12 : (v + 3 * h) * (v + h) ≤ (D - a) ^ 2 := by nlinarith
        have h34 : (v - h) * (v - 3 * h) ≤ (D - a) ^ 2 := by nlinarith
        calc (v + 3 * h) * (v + h) * (v - h) * (v - 3 * h)
            = ((v + 3 * h) * (v + h)) * ((v - h) * (v - 3 * h)) := by ring
          _ ≤ (D - a) ^ 2 * (D - a) ^ 2 := mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = (D - a) ^ 4 := by ring
      have hψ := mollifierKernel_nonneg R hR u
      dsimp [F]
      rw [hid]
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ hψ
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_hi
      · refine mul_le_mul_of_nonneg_right ?_ hψ
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
    · have hψ0 : mollifierKernel R hR u = 0 := by
        rw [← Function.notMem_support, mollifierKernel_support_eq]; exact hu
      simp [F, hψ0]
  have hsub : ∀ y ∈ ({c + 3 * h, c + h, c - h, c - 3 * h} : Set ℝ),
      Metric.closedBall y R ⊆ Set.Ioo a b := by
    intro y hy r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    rcases hy with rfl | rfl | rfl | rfl <;>
      constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hIF : Integrable F volume := by
    have hs1 := integrable_shifted_mul_bump hR (hsub (c + 3 * h) (by simp)) hGc
    have hs2 := integrable_shifted_mul_bump hR (hsub (c + h) (by simp)) hGc
    have hs3 := integrable_shifted_mul_bump hR (hsub (c - h) (by simp)) hGc
    have hs4 := integrable_shifted_mul_bump hR (hsub (c - 3 * h) (by simp)) hGc
    have heq : F = fun u => (1 / (D - (u + (c + 3 * h))) * mollifierKernel R hR u -
        3 * (1 / (D - (u + (c + h))) * mollifierKernel R hR u) +
        3 * (1 / (D - (u + (c - h))) * mollifierKernel R hR u)) -
        1 / (D - (u + (c - 3 * h))) * mollifierKernel R hR u := by
      ext u; dsimp [F]; ring
    rw [heq]
    exact ((hs1.sub (hs2.const_mul 3)).add (hs3.const_mul 3)).sub hs4
  have hIψ : Integrable (mollifierKernel R hR) volume :=
    (mollifierKernel_contDiff R hR).continuous.integrable_of_hasCompactSupport
      (mollifierKernel_hasCompactSupport R hR)
  have hlo := integral_mono (hIψ.const_mul (48 * h ^ 3 / (D - a) ^ 4)) hIF (fun u => (hpt u).1)
  have hhi := integral_mono hIF (hIψ.const_mul (48 * h ^ 3 / (D - b) ^ 4)) (fun u => (hpt u).2)
  rw [integral_const_mul, mollifierKernel_integral, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem smoothMomPerturb3_stieltjes_pos (a b D : ℝ) (hab : a < b) (hD : b < D) :
    0 < ∫ r, (1 / (D - r)) * smoothMomPerturb3 a b hab r := by
  have h1 := (smoothMomPerturb3_stieltjes_bounds a b D hab hD).1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hDa : 0 < D - a := by linarith
  have hpos : 0 < 48 * ((b - a) / 8) ^ 3 / (D - a) ^ 4 := by positivity
  exact lt_of_lt_of_le hpos h1

theorem smoothMomPerturb3_stieltjes_strictAnti (a b D₁ D₂ : ℝ) (hab : a < b) (hD₁ : b < D₁)
    (hD : D₁ < D₂) :
    ∫ r, (1 / (D₂ - r)) * smoothMomPerturb3 a b hab r <
      ∫ r, (1 / (D₁ - r)) * smoothMomPerturb3 a b hab r := by
  have hD₂ : b < D₂ := hD₁.trans hD
  have hGc1 : ContinuousOn (fun r => 1 / (D₁ - r)) (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun r hr => by linarith [hr.2]
  have hGc2 : ContinuousOn (fun r => 1 / (D₂ - r)) (Set.Icc a b) :=
    ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
      fun r hr => by linarith [hr.2]
  rw [integral_mul_smoothMomPerturb3 a b hab hGc1, integral_mul_smoothMomPerturb3 a b hab hGc2]
  set c := (a + b) / 2
  set h := (b - a) / 8
  set R := (b - a) / 16
  have hR : 0 < R := by dsimp [R]; linarith
  have hh : 0 < h := by dsimp [h]; linarith
  let g : ℝ → ℝ → ℝ := fun D u =>
    (1 / (D - (u + (c + 3 * h))) - 3 * (1 / (D - (u + (c + h)))) +
      3 * (1 / (D - (u + (c - h)))) - 1 / (D - (u + (c - 3 * h)))) *
      mollifierKernel R hR u
  have hsub : ∀ y ∈ ({c + 3 * h, c + h, c - h, c - 3 * h} : Set ℝ),
      Metric.closedBall y R ⊆ Set.Ioo a b := by
    intro y hy r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    rcases hy with rfl | rfl | rfl | rfl <;>
      constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hint_g : ∀ D, b < D → ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) →
      Integrable (g D) volume := by
    intro D _ hGc
    have hs1 := integrable_shifted_mul_bump hR (hsub (c + 3 * h) (by simp)) hGc
    have hs2 := integrable_shifted_mul_bump hR (hsub (c + h) (by simp)) hGc
    have hs3 := integrable_shifted_mul_bump hR (hsub (c - h) (by simp)) hGc
    have hs4 := integrable_shifted_mul_bump hR (hsub (c - 3 * h) (by simp)) hGc
    have heq : g D = fun u => (1 / (D - (u + (c + 3 * h))) * mollifierKernel R hR u -
        3 * (1 / (D - (u + (c + h))) * mollifierKernel R hR u) +
        3 * (1 / (D - (u + (c - h))) * mollifierKernel R hR u)) -
        1 / (D - (u + (c - 3 * h))) * mollifierKernel R hR u := by
      ext u; dsimp [g]; ring
    rw [heq]
    exact ((hs1.sub (hs2.const_mul 3)).add (hs3.const_mul 3)).sub hs4
  have hI1 := hint_g D₁ hD₁ hGc1
  have hI2 := hint_g D₂ hD₂ hGc2
  have hdiff_int : Integrable (fun u => g D₁ u - g D₂ u) volume := hI1.sub hI2
  have hdiff_nn : ∀ u, 0 ≤ g D₁ u - g D₂ u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : ℝ) R
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - 3 * h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + 3 * h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v1 := D₁ - (u + c)
      set v2 := D₂ - (u + c)
      have hv1_lo : 0 < v1 - 3 * h := by dsimp [v1]; linarith
      have hv1_m : 0 < v1 - h := by linarith
      have hv1_p : 0 < v1 + h := by linarith
      have hv1_hi : 0 < v1 + 3 * h := by linarith
      have hv2_lo : 0 < v2 - 3 * h := by dsimp [v2]; linarith
      have hv2_m : 0 < v2 - h := by linarith
      have hv2_p : 0 < v2 + h := by linarith
      have hv2_hi : 0 < v2 + 3 * h := by linarith
      have hv_lt : v1 < v2 := by dsimp [v1, v2]; linarith
      have hid1 : 1 / (D₁ - (u + (c + 3 * h))) - 3 * (1 / (D₁ - (u + (c + h)))) +
          3 * (1 / (D₁ - (u + (c - h)))) - 1 / (D₁ - (u + (c - 3 * h))) =
          48 * h ^ 3 / ((v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)) := by
        have e1 : D₁ - (u + (c + 3 * h)) = v1 - 3 * h := by dsimp [v1]; ring
        have e2 : D₁ - (u + (c + h)) = v1 - h := by dsimp [v1]; ring
        have e3 : D₁ - (u + (c - h)) = v1 + h := by dsimp [v1]; ring
        have e4 : D₁ - (u + (c - 3 * h)) = v1 + 3 * h := by dsimp [v1]; ring
        rw [e1, e2, e3, e4]; field_simp [hv1_lo.ne', hv1_m.ne', hv1_p.ne', hv1_hi.ne']; ring
      have hid2 : 1 / (D₂ - (u + (c + 3 * h))) - 3 * (1 / (D₂ - (u + (c + h)))) +
          3 * (1 / (D₂ - (u + (c - h)))) - 1 / (D₂ - (u + (c - 3 * h))) =
          48 * h ^ 3 / ((v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h)) := by
        have e1 : D₂ - (u + (c + 3 * h)) = v2 - 3 * h := by dsimp [v2]; ring
        have e2 : D₂ - (u + (c + h)) = v2 - h := by dsimp [v2]; ring
        have e3 : D₂ - (u + (c - h)) = v2 + h := by dsimp [v2]; ring
        have e4 : D₂ - (u + (c - 3 * h)) = v2 + 3 * h := by dsimp [v2]; ring
        rw [e1, e2, e3, e4]; field_simp [hv2_lo.ne', hv2_m.ne', hv2_p.ne', hv2_hi.ne']; ring
      have h12 : (v1 + 3 * h) * (v1 + h) < (v2 + 3 * h) * (v2 + h) := by nlinarith
      have h34 : (v1 - h) * (v1 - 3 * h) < (v2 - h) * (v2 - 3 * h) := by nlinarith
      have hprod_lt : (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) <
          (v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h) := by
        calc (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)
            = ((v1 + 3 * h) * (v1 + h)) * ((v1 - h) * (v1 - 3 * h)) := by ring
          _ < ((v2 + 3 * h) * (v2 + h)) * ((v2 - h) * (v2 - 3 * h)) :=
              mul_lt_mul'' h12 h34 (mul_pos hv1_hi hv1_p).le (mul_pos hv1_m hv1_lo).le
          _ = (v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h) := by ring
      have hden1_pos : 0 < (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) := by
        have ha1 : 0 < (v1 + 3 * h) * (v1 + h) := mul_pos hv1_hi hv1_p
        have ha2 : 0 < (v1 - h) * (v1 - 3 * h) := mul_pos hv1_m hv1_lo
        calc 0 < ((v1 + 3 * h) * (v1 + h)) * ((v1 - h) * (v1 - 3 * h)) := mul_pos ha1 ha2
          _ = (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) := by ring
      have hval_lt : 48 * h ^ 3 / ((v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h)) ≤
          48 * h ^ 3 / ((v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)) :=
        div_le_div_of_nonneg_left (by positivity) hden1_pos hprod_lt.le
      dsimp [g]
      rw [hid1, hid2, ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr hval_lt) (mollifierKernel_nonneg R hR u)
    · have hψ0 : mollifierKernel R hR u = 0 := by
        rw [← Function.notMem_support, mollifierKernel_support_eq]; exact hu
      simp [g, hψ0]
  have hpos_int : 0 < ∫ u, (g D₁ u - g D₂ u) := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int]
    have hball_sub : Metric.ball (0 : ℝ) R ⊆ Function.support (fun u => g D₁ u - g D₂ u) := by
      intro u hu
      rw [Function.mem_support]
      have hψp : 0 < mollifierKernel R hR u := mollifierKernel_pos_of_mem_ball R hR hu
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu1 : a < u + (c - 3 * h) := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).1]
      have hu2 : u + (c + 3 * h) < b := by dsimp [c, h, R] at *; linarith [(abs_lt.mp hu).2]
      set v1 := D₁ - (u + c)
      set v2 := D₂ - (u + c)
      have hv1_lo : 0 < v1 - 3 * h := by dsimp [v1]; linarith
      have hv1_m : 0 < v1 - h := by linarith
      have hv1_p : 0 < v1 + h := by linarith
      have hv1_hi : 0 < v1 + 3 * h := by linarith
      have hv2_lo : 0 < v2 - 3 * h := by dsimp [v2]; linarith
      have hv2_m : 0 < v2 - h := by linarith
      have hv2_p : 0 < v2 + h := by linarith
      have hv2_hi : 0 < v2 + 3 * h := by linarith
      have hv_lt : v1 < v2 := by dsimp [v1, v2]; linarith
      have hid1 : 1 / (D₁ - (u + (c + 3 * h))) - 3 * (1 / (D₁ - (u + (c + h)))) +
          3 * (1 / (D₁ - (u + (c - h)))) - 1 / (D₁ - (u + (c - 3 * h))) =
          48 * h ^ 3 / ((v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)) := by
        have e1 : D₁ - (u + (c + 3 * h)) = v1 - 3 * h := by dsimp [v1]; ring
        have e2 : D₁ - (u + (c + h)) = v1 - h := by dsimp [v1]; ring
        have e3 : D₁ - (u + (c - h)) = v1 + h := by dsimp [v1]; ring
        have e4 : D₁ - (u + (c - 3 * h)) = v1 + 3 * h := by dsimp [v1]; ring
        rw [e1, e2, e3, e4]; field_simp [hv1_lo.ne', hv1_m.ne', hv1_p.ne', hv1_hi.ne']; ring
      have hid2 : 1 / (D₂ - (u + (c + 3 * h))) - 3 * (1 / (D₂ - (u + (c + h)))) +
          3 * (1 / (D₂ - (u + (c - h)))) - 1 / (D₂ - (u + (c - 3 * h))) =
          48 * h ^ 3 / ((v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h)) := by
        have e1 : D₂ - (u + (c + 3 * h)) = v2 - 3 * h := by dsimp [v2]; ring
        have e2 : D₂ - (u + (c + h)) = v2 - h := by dsimp [v2]; ring
        have e3 : D₂ - (u + (c - h)) = v2 + h := by dsimp [v2]; ring
        have e4 : D₂ - (u + (c - 3 * h)) = v2 + 3 * h := by dsimp [v2]; ring
        rw [e1, e2, e3, e4]; field_simp [hv2_lo.ne', hv2_m.ne', hv2_p.ne', hv2_hi.ne']; ring
      have h12 : (v1 + 3 * h) * (v1 + h) < (v2 + 3 * h) * (v2 + h) := by nlinarith
      have h34 : (v1 - h) * (v1 - 3 * h) < (v2 - h) * (v2 - 3 * h) := by nlinarith
      have hprod_lt : (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) <
          (v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h) := by
        calc (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)
            = ((v1 + 3 * h) * (v1 + h)) * ((v1 - h) * (v1 - 3 * h)) := by ring
          _ < ((v2 + 3 * h) * (v2 + h)) * ((v2 - h) * (v2 - 3 * h)) :=
              mul_lt_mul'' h12 h34 (mul_pos hv1_hi hv1_p).le (mul_pos hv1_m hv1_lo).le
          _ = (v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h) := by ring
      have hden1_pos : 0 < (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) := by
        have ha1 : 0 < (v1 + 3 * h) * (v1 + h) := mul_pos hv1_hi hv1_p
        have ha2 : 0 < (v1 - h) * (v1 - 3 * h) := mul_pos hv1_m hv1_lo
        calc 0 < ((v1 + 3 * h) * (v1 + h)) * ((v1 - h) * (v1 - 3 * h)) := mul_pos ha1 ha2
          _ = (v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h) := by ring
      have hval_lt : 48 * h ^ 3 / ((v2 + 3 * h) * (v2 + h) * (v2 - h) * (v2 - 3 * h)) <
          48 * h ^ 3 / ((v1 + 3 * h) * (v1 + h) * (v1 - h) * (v1 - 3 * h)) :=
        div_lt_div_of_pos_left (by positivity) hden1_pos hprod_lt
      dsimp [g]
      rw [hid1, hid2, ← sub_mul]
      exact (mul_pos (sub_pos.mpr hval_lt) hψp).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℝ) hR) (measure_mono hball_sub)
  rw [integral_sub hI1 hI2] at hpos_int
  linarith

theorem smoothDensityMeasure_isFiniteMeasure {ρ : ℝ → ℝ} (hcont : Continuous ρ)
    (hnn : ∀ r, 0 ≤ ρ r) (rbar : ℝ) (hsupp : Function.support ρ ⊆ Set.Icc 0 rbar) :
    IsFiniteMeasure (smoothDensityMeasure ρ) := by
  have hcomp : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hint : Integrable ρ volume := hcont.integrable_of_hasCompactSupport hcomp
  refine isFiniteMeasure_withDensity ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact ENNReal.ofReal_ne_top

theorem smoothDensityMeasure_compl_eq_zero {ρ : ℝ → ℝ} (rbar : ℝ)
    (hsupp : Function.support ρ ⊆ Set.Icc 0 rbar) :
    smoothDensityMeasure ρ (Set.Icc 0 rbar)ᶜ = 0 := by
  unfold smoothDensityMeasure
  rw [withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ r ∈ (Set.Icc 0 rbar)ᶜ, ENNReal.ofReal (ρ r) = 0 := fun r hr => by
    have hr0 : ρ r = 0 := Function.notMem_support.mp fun hm => hr (hsupp hm)
    simp [hr0]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero]
  simp

theorem integral_smoothDensityMeasure {ρ : ℝ → ℝ} (hcont : Continuous ρ) (hnn : ∀ r, 0 ≤ ρ r)
    (g : ℝ → ℝ) :
    ∫ r, g r ∂(smoothDensityMeasure ρ) = ∫ r, ρ r * g r := by
  unfold smoothDensityMeasure
  have hm : Measurable (fun r => ENNReal.ofReal (ρ r)) := ENNReal.measurable_ofReal.comp hcont.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnn r), smul_eq_mul]

theorem smoothDensityMeasure_real_univ_pos {ρ : ℝ → ℝ} (hcont : Continuous ρ) (hnn : ∀ r, 0 ≤ ρ r)
    (rbar : ℝ) (hsupp : Function.support ρ ⊆ Set.Icc 0 rbar) {r₀ : ℝ} (hr₀ : 0 < ρ r₀) :
    0 < (smoothDensityMeasure ρ).real Set.univ := by
  have : IsFiniteMeasure (smoothDensityMeasure ρ) :=
    smoothDensityMeasure_isFiniteMeasure hcont hnn rbar hsupp
  have hcomp : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hint : Integrable ρ volume := hcont.integrable_of_hasCompactSupport hcomp
  have huniv : (smoothDensityMeasure ρ).real Set.univ = ∫ r, ρ r := by
    have := integral_smoothDensityMeasure hcont hnn (fun _ => (1 : ℝ))
    simpa [integral_const, smul_eq_mul] using this
  rw [huniv, integral_pos_iff_support_of_nonneg hnn hint]
  have hopen : IsOpen (Function.support ρ) := hcont.isOpen_support
  exact hopen.measure_pos volume ⟨r₀, Function.mem_support.mpr hr₀.ne'⟩

/-- Smooth additive perturbation `ρ_ε = ρ₀ + ε η₂` preserves `C^∞`, positivity, and support in
`[0, rbar]`, matches moments `k_0, k_1` of `ρ₀` **exactly**, and strictly increases `measureStieltjes`
for every `D > rbar`. -/
theorem smooth_additive_perturbation2_moment_matched
    {ρ₀ : ℝ → ℝ} {a b rbar ρ_min ε : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb_rbar : b ≤ rbar)
    (hρ_sm : ContDiff ℝ ∞ ρ₀) (hρ_nn : ∀ r, 0 ≤ ρ₀ r)
    (hρ_supp : Function.support ρ₀ ⊆ Set.Icc 0 rbar)
    (hρ_min_pos : 0 < ρ_min) (hρ_lb : ∀ r ∈ Set.Ioo a b, ρ_min ≤ ρ₀ r)
    {B : ℝ} (hB_pos : 0 < B) (hB : ∀ r, |smoothMomPerturb2 a b hab r| ≤ B)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ρ_min / B) :
    let ρ_ε : ℝ → ℝ := fun r => ρ₀ r + ε * smoothMomPerturb2 a b hab r
    let M₀ := smoothDensityMeasure ρ₀
    let M_ε := smoothDensityMeasure ρ_ε
    ContDiff ℝ ∞ ρ_ε ∧ (∀ r, 0 ≤ ρ_ε r) ∧
      Function.support ρ_ε ⊆ Set.Icc 0 rbar ∧
      IsFiniteMeasure M₀ ∧ IsFiniteMeasure M_ε ∧
      M₀ (Set.Icc 0 rbar)ᶜ = 0 ∧ M_ε (Set.Icc 0 rbar)ᶜ = 0 ∧
      measureMoment M_ε 0 = measureMoment M₀ 0 ∧
      measureMoment M_ε 1 = measureMoment M₀ 1 ∧
      (∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_ε D) := by
  intro ρ_ε M₀ M_ε
  have hη_sm := smoothMomPerturb2_contDiff a b hab
  have hη_supp := smoothMomPerturb2_support_subset a b hab
  have hρε_sm : ContDiff ℝ ∞ ρ_ε := hρ_sm.add (hη_sm.const_smul ε)
  have hρε_nn : ∀ r, 0 ≤ ρ_ε r := fun r => by
    by_cases hr : r ∈ Set.Ioo a b
    · have h1 := hρ_lb r hr
      have h2 : |ε * smoothMomPerturb2 a b hab r| ≤ ρ_min := by
        rw [abs_mul, abs_of_pos hε_pos]
        calc ε * |smoothMomPerturb2 a b hab r| ≤ (ρ_min / B) * B :=
              mul_le_mul hε_le (hB r) (abs_nonneg _) (by positivity)
          _ = ρ_min := by field_simp
      linarith [(abs_le.mp h2).1]
    · have h0 : smoothMomPerturb2 a b hab r = 0 :=
        Function.notMem_support.mp fun hm => hr (hη_supp hm)
      simp [ρ_ε, h0, hρ_nn r]
  have hρε_supp : Function.support ρ_ε ⊆ Set.Icc 0 rbar := fun r hr => by
    rw [Function.mem_support] at hr
    by_cases h0 : r ∈ Function.support ρ₀
    · exact hρ_supp h0
    · have hρ0 : ρ₀ r = 0 := Function.notMem_support.mp h0
      have hηne : smoothMomPerturb2 a b hab r ≠ 0 := fun h0' => hr (by simp [ρ_ε, hρ0, h0'])
      have hmem := hη_supp (Function.mem_support.mpr hηne)
      exact ⟨ha0.trans hmem.1.le, hmem.2.le.trans hb_rbar⟩
  have hI0 := smoothDensityMeasure_isFiniteMeasure hρ_sm.continuous hρ_nn rbar hρ_supp
  have hIε := smoothDensityMeasure_isFiniteMeasure hρε_sm.continuous hρε_nn rbar hρε_supp
  have hC0 := smoothDensityMeasure_compl_eq_zero rbar hρ_supp
  have hCε := smoothDensityMeasure_compl_eq_zero rbar hρε_supp
  have hη_int : Integrable (smoothMomPerturb2 a b hab) volume :=
    hη_sm.continuous.integrable_of_hasCompactSupport (smoothMomPerturb2_hasCompactSupport a b hab)
  have hρ₀_int : Integrable ρ₀ volume :=
    hρ_sm.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp)
  have hlin_int : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 rbar) →
      Integrable (fun r => ρ₀ r * g r) volume →
      Integrable (fun r => g r * smoothMomPerturb2 a b hab r) volume →
      ∫ r, g r ∂M_ε = ∫ r, g r ∂M₀ + ε * ∫ r, g r * smoothMomPerturb2 a b hab r := by
    intro g _ hg0 hgη
    change ∫ r, g r ∂smoothDensityMeasure ρ_ε =
      ∫ r, g r ∂smoothDensityMeasure ρ₀ + ε * ∫ r, g r * smoothMomPerturb2 a b hab r
    rw [integral_smoothDensityMeasure hρε_sm.continuous hρε_nn g,
      integral_smoothDensityMeasure hρ_sm.continuous hρ_nn g]
    have hsplit : (fun r => ρ_ε r * g r) =
        fun r => ρ₀ r * g r + ε * (g r * smoothMomPerturb2 a b hab r) := by
      ext r; dsimp [ρ_ε]; ring
    rw [hsplit, integral_add hg0 (hgη.const_mul ε), integral_const_mul]
  have hm0 : measureMoment M_ε 0 = measureMoment M₀ 0 := by
    unfold measureMoment
    have h := hlin_int (fun r => r ^ 0) continuousOn_const (by simpa using hρ₀_int)
      (by simpa using hη_int)
    simp only [pow_zero, one_mul] at h ⊢
    rw [h, (smoothMomPerturb2_moments a b hab).1, mul_zero, add_zero]
  have hm1 : measureMoment M_ε 1 = measureMoment M₀ 1 := by
    unfold measureMoment
    have hG0 : Integrable (fun r => ρ₀ r * r ^ 1) volume :=
      (hρ_sm.continuous.mul (continuous_pow 1)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right)
    have hGη : Integrable (fun r => r ^ 1 * smoothMomPerturb2 a b hab r) volume :=
      ((continuous_pow 1).mul hη_sm.continuous).integrable_of_hasCompactSupport
        ((smoothMomPerturb2_hasCompactSupport a b hab).mul_left)
    have h := hlin_int (fun r => r ^ 1) (continuous_pow 1).continuousOn hG0 hGη
    simp only [pow_one] at h ⊢
    rw [h, (smoothMomPerturb2_moments a b hab).2.1, mul_zero, add_zero]
  have hst : ∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_ε D := by
    intro D hD
    have hDc : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc 0 rbar) :=
      ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
        fun r hr => by linarith [hr.2]
    have hDc_ab : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) :=
      hDc.mono (Set.Icc_subset_Icc ha0 hb_rbar)
    have hG0 : Integrable (fun r => ρ₀ r * (1 / (D - r))) volume := by
      have hcont : Continuous fun r => ρ₀ r * (1 / (D - r)) := by
        rw [continuous_iff_continuousAt]
        intro r
        by_cases hr : r < D
        · exact hρ_sm.continuous.continuousAt.mul
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hr).ne')
        · have hr' : D ≤ r := not_lt.mp hr
          have hnb : Set.Ioi rbar ∈ 𝓝 r := isOpen_Ioi.mem_nhds (show rbar < r by linarith)
          refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
            (Filter.eventually_of_mem hnb fun t ht => ?_)
          have ht0 : ρ₀ t = 0 := Function.notMem_support.mp fun hm =>
            by have := (hρ_supp hm).2; exact not_lt_of_ge this ht
          simp [ht0]
      refine hcont.integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right
    have hGη : Integrable (fun r => (1 / (D - r)) * smoothMomPerturb2 a b hab r) volume := by
      unfold smoothMomPerturb2
      set c := (a + b) / 2
      set h := (b - a) / 4
      set R := (b - a) / 8
      have hR : 0 < R := by change 0 < (b - a) / 8; linarith
      have hsub1 : Metric.closedBall (c - h) R ⊆ Set.Ioo a b := fun r hr => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hr
        constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
      have hsub2 : Metric.closedBall c R ⊆ Set.Ioo a b := fun r hr => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hr
        constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
      have hsub3 : Metric.closedBall (c + h) R ⊆ Set.Ioo a b := fun r hr => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hr
        constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
      have hi1 := integrable_mul_shifted_bump hR hsub1 hDc_ab
      have hi2 := integrable_mul_shifted_bump hR hsub2 hDc_ab
      have hi3 := integrable_mul_shifted_bump hR hsub3 hDc_ab
      have heq : (fun r => (1 / (D - r)) * (mollifierKernel R hR (r - (c - h)) -
          2 * mollifierKernel R hR (r - c) + mollifierKernel R hR (r - (c + h)))) =
          fun r => (1 / (D - r) * mollifierKernel R hR (r - (c - h)) -
            2 * (1 / (D - r) * mollifierKernel R hR (r - c))) +
            1 / (D - r) * mollifierKernel R hR (r - (c + h)) := by
        ext r; ring
      rw [heq]
      exact (hi1.sub (hi2.const_mul 2)).add hi3
    have hS := hlin_int (fun r => 1 / (D - r)) hDc hG0 hGη
    unfold measureStieltjes
    rw [hS]
    have hpos := smoothMomPerturb2_stieltjes_pos a b D hab (lt_of_le_of_lt hb_rbar hD)
    linarith [mul_pos hε_pos hpos]
  exact ⟨hρε_sm, hρε_nn, hρε_supp, hI0, hIε, hC0, hCε, hm0, hm1, hst⟩

/-- Smooth additive perturbation `ρ_ε = ρ₀ + ε η₃` preserves `C^∞`, positivity, and support in
`[0, rbar]`, matches moments `k_0, k_1, k_2` of `ρ₀` **exactly**, and strictly increases
`measureStieltjes` for every `D > rbar`. -/
theorem smooth_additive_perturbation3_moment_matched
    {ρ₀ : ℝ → ℝ} {a b rbar ρ_min ε : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb_rbar : b ≤ rbar)
    (hρ_sm : ContDiff ℝ ∞ ρ₀) (hρ_nn : ∀ r, 0 ≤ ρ₀ r)
    (hρ_supp : Function.support ρ₀ ⊆ Set.Icc 0 rbar)
    (hρ_min_pos : 0 < ρ_min) (hρ_lb : ∀ r ∈ Set.Ioo a b, ρ_min ≤ ρ₀ r)
    {B : ℝ} (hB_pos : 0 < B) (hB : ∀ r, |smoothMomPerturb3 a b hab r| ≤ B)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ρ_min / B) :
    let ρ_ε : ℝ → ℝ := fun r => ρ₀ r + ε * smoothMomPerturb3 a b hab r
    let M₀ := smoothDensityMeasure ρ₀
    let M_ε := smoothDensityMeasure ρ_ε
    ContDiff ℝ ∞ ρ_ε ∧ (∀ r, 0 ≤ ρ_ε r) ∧
      Function.support ρ_ε ⊆ Set.Icc 0 rbar ∧
      IsFiniteMeasure M₀ ∧ IsFiniteMeasure M_ε ∧
      M₀ (Set.Icc 0 rbar)ᶜ = 0 ∧ M_ε (Set.Icc 0 rbar)ᶜ = 0 ∧
      measureMoment M_ε 0 = measureMoment M₀ 0 ∧
      measureMoment M_ε 1 = measureMoment M₀ 1 ∧
      measureMoment M_ε 2 = measureMoment M₀ 2 ∧
      (∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_ε D) := by
  intro ρ_ε M₀ M_ε
  have hη_sm := smoothMomPerturb3_contDiff a b hab
  have hη_supp := smoothMomPerturb3_support_subset a b hab
  have hρε_sm : ContDiff ℝ ∞ ρ_ε := hρ_sm.add (hη_sm.const_smul ε)
  have hρε_nn : ∀ r, 0 ≤ ρ_ε r := fun r => by
    by_cases hr : r ∈ Set.Ioo a b
    · have h1 := hρ_lb r hr
      have h2 : |ε * smoothMomPerturb3 a b hab r| ≤ ρ_min := by
        rw [abs_mul, abs_of_pos hε_pos]
        calc ε * |smoothMomPerturb3 a b hab r| ≤ (ρ_min / B) * B :=
              mul_le_mul hε_le (hB r) (abs_nonneg _) (by positivity)
          _ = ρ_min := by field_simp
      linarith [(abs_le.mp h2).1]
    · have h0 : smoothMomPerturb3 a b hab r = 0 :=
        Function.notMem_support.mp fun hm => hr (hη_supp hm)
      simp [ρ_ε, h0, hρ_nn r]
  have hρε_supp : Function.support ρ_ε ⊆ Set.Icc 0 rbar := fun r hr => by
    rw [Function.mem_support] at hr
    by_cases h0 : r ∈ Function.support ρ₀
    · exact hρ_supp h0
    · have hρ0 : ρ₀ r = 0 := Function.notMem_support.mp h0
      have hηne : smoothMomPerturb3 a b hab r ≠ 0 := fun h0' => hr (by simp [ρ_ε, hρ0, h0'])
      have hmem := hη_supp (Function.mem_support.mpr hηne)
      exact ⟨ha0.trans hmem.1.le, hmem.2.le.trans hb_rbar⟩
  have hI0 := smoothDensityMeasure_isFiniteMeasure hρ_sm.continuous hρ_nn rbar hρ_supp
  have hIε := smoothDensityMeasure_isFiniteMeasure hρε_sm.continuous hρε_nn rbar hρε_supp
  have hC0 := smoothDensityMeasure_compl_eq_zero rbar hρ_supp
  have hCε := smoothDensityMeasure_compl_eq_zero rbar hρε_supp
  have hη_int : Integrable (smoothMomPerturb3 a b hab) volume :=
    hη_sm.continuous.integrable_of_hasCompactSupport (smoothMomPerturb3_hasCompactSupport a b hab)
  have hρ₀_int : Integrable ρ₀ volume :=
    hρ_sm.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp)
  have hlin_int : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 rbar) →
      Integrable (fun r => ρ₀ r * g r) volume →
      Integrable (fun r => g r * smoothMomPerturb3 a b hab r) volume →
      ∫ r, g r ∂M_ε = ∫ r, g r ∂M₀ + ε * ∫ r, g r * smoothMomPerturb3 a b hab r := by
    intro g _ hg0 hgη
    change ∫ r, g r ∂smoothDensityMeasure ρ_ε =
      ∫ r, g r ∂smoothDensityMeasure ρ₀ + ε * ∫ r, g r * smoothMomPerturb3 a b hab r
    rw [integral_smoothDensityMeasure hρε_sm.continuous hρε_nn g,
      integral_smoothDensityMeasure hρ_sm.continuous hρ_nn g]
    have hsplit : (fun r => ρ_ε r * g r) =
        fun r => ρ₀ r * g r + ε * (g r * smoothMomPerturb3 a b hab r) := by
      ext r; dsimp [ρ_ε]; ring
    rw [hsplit, integral_add hg0 (hgη.const_mul ε), integral_const_mul]
  have hm0 : measureMoment M_ε 0 = measureMoment M₀ 0 := by
    unfold measureMoment
    have h := hlin_int (fun r => r ^ 0) continuousOn_const (by simpa using hρ₀_int)
      (by simpa using hη_int)
    simp only [pow_zero, one_mul] at h ⊢
    rw [h, (smoothMomPerturb3_moments a b hab).1, mul_zero, add_zero]
  have hm1 : measureMoment M_ε 1 = measureMoment M₀ 1 := by
    unfold measureMoment
    have hG0 : Integrable (fun r => ρ₀ r * r ^ 1) volume :=
      (hρ_sm.continuous.mul (continuous_pow 1)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right)
    have hGη : Integrable (fun r => r ^ 1 * smoothMomPerturb3 a b hab r) volume :=
      ((continuous_pow 1).mul hη_sm.continuous).integrable_of_hasCompactSupport
        ((smoothMomPerturb3_hasCompactSupport a b hab).mul_left)
    have h := hlin_int (fun r => r ^ 1) (continuous_pow 1).continuousOn hG0 hGη
    simp only [pow_one] at h ⊢
    rw [h, (smoothMomPerturb3_moments a b hab).2.1, mul_zero, add_zero]
  have hm2 : measureMoment M_ε 2 = measureMoment M₀ 2 := by
    unfold measureMoment
    have hG0 : Integrable (fun r => ρ₀ r * r ^ 2) volume :=
      (hρ_sm.continuous.mul (continuous_pow 2)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right)
    have hGη : Integrable (fun r => r ^ 2 * smoothMomPerturb3 a b hab r) volume :=
      ((continuous_pow 2).mul hη_sm.continuous).integrable_of_hasCompactSupport
        ((smoothMomPerturb3_hasCompactSupport a b hab).mul_left)
    have h := hlin_int (fun r => r ^ 2) (continuous_pow 2).continuousOn hG0 hGη
    rw [h, (smoothMomPerturb3_moments a b hab).2.2.1, mul_zero, add_zero]
  have hst : ∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_ε D := by
    intro D hD
    have hDc : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc 0 rbar) :=
      ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
        fun r hr => by linarith [hr.2]
    have hDc_ab : ContinuousOn (fun r => 1 / (D - r)) (Set.Icc a b) :=
      hDc.mono (Set.Icc_subset_Icc ha0 hb_rbar)
    have hG0 : Integrable (fun r => ρ₀ r * (1 / (D - r))) volume := by
      have hcont : Continuous fun r => ρ₀ r * (1 / (D - r)) := by
        rw [continuous_iff_continuousAt]
        intro r
        by_cases hr : r < D
        · exact hρ_sm.continuous.continuousAt.mul
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hr).ne')
        · have hr' : D ≤ r := not_lt.mp hr
          have hnb : Set.Ioi rbar ∈ 𝓝 r := isOpen_Ioi.mem_nhds (show rbar < r by linarith)
          refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
            (Filter.eventually_of_mem hnb fun t ht => ?_)
          have ht0 : ρ₀ t = 0 := Function.notMem_support.mp fun hm =>
            by have := (hρ_supp hm).2; exact not_lt_of_ge this ht
          simp [ht0]
      refine hcont.integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right
    have hGη : Integrable (fun r => (1 / (D - r)) * smoothMomPerturb3 a b hab r) volume := by
      unfold smoothMomPerturb3
      set c := (a + b) / 2
      set h := (b - a) / 8
      set R := (b - a) / 16
      have hR : 0 < R := by change 0 < (b - a) / 16; linarith
      have hsub : ∀ y ∈ ({c + 3 * h, c + h, c - h, c - 3 * h} : Set ℝ),
          Metric.closedBall y R ⊆ Set.Ioo a b := by
        intro y hy r hr
        rw [Metric.mem_closedBall, Real.dist_eq] at hr
        rcases hy with rfl | rfl | rfl | rfl <;>
          constructor <;> dsimp [c, h, R] at * <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
      have hi1 := integrable_mul_shifted_bump hR (hsub (c + 3 * h) (by simp)) hDc_ab
      have hi2 := integrable_mul_shifted_bump hR (hsub (c + h) (by simp)) hDc_ab
      have hi3 := integrable_mul_shifted_bump hR (hsub (c - h) (by simp)) hDc_ab
      have hi4 := integrable_mul_shifted_bump hR (hsub (c - 3 * h) (by simp)) hDc_ab
      have heq : (fun r => (1 / (D - r)) * (mollifierKernel R hR (r - (c + 3 * h)) -
          3 * mollifierKernel R hR (r - (c + h)) + 3 * mollifierKernel R hR (r - (c - h)) -
          mollifierKernel R hR (r - (c - 3 * h)))) =
          fun r => (1 / (D - r) * mollifierKernel R hR (r - (c + 3 * h)) -
            3 * (1 / (D - r) * mollifierKernel R hR (r - (c + h))) +
            3 * (1 / (D - r) * mollifierKernel R hR (r - (c - h)))) -
            1 / (D - r) * mollifierKernel R hR (r - (c - 3 * h)) := by
        ext r; ring
      rw [heq]
      exact ((hi1.sub (hi2.const_mul 3)).add (hi3.const_mul 3)).sub hi4
    have hS := hlin_int (fun r => 1 / (D - r)) hDc hG0 hGη
    unfold measureStieltjes
    rw [hS]
    have hpos := smoothMomPerturb3_stieltjes_pos a b D hab (lt_of_le_of_lt hb_rbar hD)
    linarith [mul_pos hε_pos hpos]
  exact ⟨hρε_sm, hρε_nn, hρε_supp, hI0, hIε, hC0, hCε, hm0, hm1, hm2, hst⟩

/-- Explicit flat-top `C^∞` positive bump baseline density on `(0, rbar)` equal to `1` on `[a, b]`,
allowing multiplicative perturbations `ρ_base * (1 + ε * η)` to preserve exact low-order moments. -/
def flatTopBaselineDensity (a b rbar : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < rbar) : ℝ → ℝ :=
  let c := (a + b) / 2
  let rIn := (b - a) / 2
  let rOut := min c (rbar - c)
  (⟨rIn, rOut, by change 0 < (b - a) / 2; linarith, by
    change (b - a) / 2 < min ((a + b) / 2) (rbar - (a + b) / 2)
    exact lt_min (by linarith) (by linarith)⟩ : ContDiffBump c)

/-- **Multiplicative smooth moment-matched perturbation** `ρ_base * (1 + ε * η)`:
for `0 < a < b < rbar`, multiplying the smooth baseline `flatTopBaselineDensity` by
`1 + ε * smoothMomPerturb2` (and analogously `smoothMomPerturb3`) produces a `C^∞` positive
Radon measure matching moments `0, 1` (resp. `0, 1, 2`) with strictly shifted Stieltjes transform. -/
theorem smooth_multiplicative_bump_perturbation
    {a b rbar : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < rbar) :
    let ρ₀ := flatTopBaselineDensity a b rbar ha hab hb
    let M₀ := smoothDensityMeasure ρ₀
    ∃ ε_max > 0, ∀ ε, 0 < ε → ε ≤ ε_max →
      let ρ_ε : ℝ → ℝ := fun r => ρ₀ r * (1 + ε * smoothMomPerturb2 a b hab r)
      let M_ε := smoothDensityMeasure ρ_ε
      ContDiff ℝ ∞ ρ_ε ∧ (∀ r, 0 ≤ ρ_ε r) ∧ Function.support ρ_ε ⊆ Set.Icc 0 rbar ∧
        IsFiniteMeasure M₀ ∧ IsFiniteMeasure M_ε ∧
        measureMoment M_ε 0 = measureMoment M₀ 0 ∧
        measureMoment M_ε 1 = measureMoment M₀ 1 ∧
        (∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_ε D) := by
  intro ρ₀ M₀
  obtain ⟨B, hB_pos, hB⟩ := smoothMomPerturb2_bounded a b hab
  refine ⟨1 / B, by positivity, fun ε hε_pos hε_le => ?_⟩
  intro ρ_ε M_ε
  set c := (a + b) / 2
  set rIn := (b - a) / 2
  set rOut := min c (rbar - c)
  let φ : ContDiffBump c := ⟨rIn, rOut, by change 0 < (b - a) / 2; linarith, by
    change (b - a) / 2 < min ((a + b) / 2) (rbar - (a + b) / 2)
    exact lt_min (by linarith) (by linarith)⟩
  have hρ₀_eq : ρ₀ = φ := rfl
  have hρ₀_sm : ContDiff ℝ ∞ ρ₀ := by rw [hρ₀_eq]; exact φ.contDiff
  have hρ₀_nn : ∀ r, 0 ≤ ρ₀ r := fun r => by rw [hρ₀_eq]; exact φ.nonneg
  have hρ₀_one : ∀ r ∈ Set.Icc a b, ρ₀ r = 1 := fun r hr => by
    rw [hρ₀_eq]
    refine φ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hrin_eq : φ.rIn = (b - a) / 2 := rfl
    rw [hrin_eq]
    constructor <;> dsimp [c] <;> linarith [hr.1, hr.2]
  have hρ₀_supp : Function.support ρ₀ ⊆ Set.Icc 0 rbar := fun r hr => by
    rw [hρ₀_eq, φ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hr1 : c - rOut < r := by linarith [hr.1]
    have hr2 : r < c + rOut := by linarith [hr.2]
    have hro1 : rOut ≤ c := min_le_left _ _
    have hro2 : rOut ≤ rbar - c := min_le_right _ _
    constructor <;> linarith
  have hmul_eq : ρ_ε = fun r => ρ₀ r + ε * smoothMomPerturb2 a b hab r := by
    ext r
    dsimp [ρ_ε]
    by_cases hr : r ∈ Set.Icc a b
    · rw [hρ₀_one r hr, one_mul]
    · have hr_not_ioo : r ∉ Set.Ioo a b := fun h => hr (Set.Ioo_subset_Icc_self h)
      have h0 : smoothMomPerturb2 a b hab r = 0 :=
        Function.notMem_support.mp fun hm => hr_not_ioo (smoothMomPerturb2_support_subset a b hab hm)
      rw [h0, mul_zero, add_zero, add_zero, mul_one]
  have hadd := smooth_additive_perturbation2_moment_matched ha.le hab hb.le hρ₀_sm hρ₀_nn hρ₀_supp
    zero_lt_one (fun r hr => (hρ₀_one r (Set.Ioo_subset_Icc_self hr)).ge) hB_pos hB hε_pos hε_le
  rw [← hmul_eq] at hadd
  exact ⟨hadd.1, hadd.2.1, hadd.2.2.1, hadd.2.2.2.1, hadd.2.2.2.2.1, hadd.2.2.2.2.2.2.2.1,
    hadd.2.2.2.2.2.2.2.2.1, hadd.2.2.2.2.2.2.2.2.2⟩

/-- **Smooth moment-matched perturbation strictly shifts both equilibrium cut `D_θ` and effective
post-cut budget `S*_θ`** for ANY smooth baseline density `ρ₀` strictly positive on `(0, rbar)`. -/
theorem smooth_perturbation_shifts_eq_cut_and_budget
    {rbar a_bar A sF sX θ D₀ d_lo : ℝ} {ρ₀ : ℝ → ℝ}
    (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (ha : 0 ≤ a_bar) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 < θ)
    (hD₀_lo : max rbar (a_bar + 2 * A * sF * sX) < D₀) (hD₀_hi : D₀ < 1)
    (hdlo_lo : max rbar (a_bar + 2 * A * sF * sX) < d_lo) (hdlo_hi : d_lo < D₀)
    (hρ_sm : ContDiff ℝ ∞ ρ₀) (hρ_nn : ∀ r, 0 ≤ ρ₀ r)
    (hρ_supp : Function.support ρ₀ ⊆ Set.Icc 0 rbar)
    (hρ_pos : ∀ r ∈ Set.Ioo 0 rbar, 0 < ρ₀ r)
    (hroot : measurePostCutF a_bar A sF sX θ (smoothDensityMeasure ρ₀) D₀ = 0)
    (hdlo_neg : measurePostCutF a_bar A sF sX θ (smoothDensityMeasure ρ₀) d_lo < 0) :
    let M₀ := smoothDensityMeasure ρ₀
    ∃ ρ_pert : ℝ → ℝ,
      ContDiff ℝ ∞ ρ_pert ∧ (∀ r, 0 ≤ ρ_pert r) ∧
        Function.support ρ_pert ⊆ Set.Icc 0 rbar ∧
        let M_pert := smoothDensityMeasure ρ_pert
        IsFiniteMeasure M_pert ∧ M_pert (Set.Icc 0 rbar)ᶜ = 0 ∧
        measureMoment M_pert 0 = measureMoment M₀ 0 ∧
        measureMoment M_pert 1 = measureMoment M₀ 1 ∧
        (∀ D, rbar < D → measureStieltjes M₀ D < measureStieltjes M_pert D) ∧
        0 < measurePostCutF a_bar A sF sX θ M_pert D₀ ∧
        ∃ D_pert ∈ Set.Ioo d_lo D₀,
          measurePostCutF a_bar A sF sX θ M_pert D_pert = 0 ∧
          measureEqEffectiveBudget a_bar D₀ (measureStieltjes M₀ 1) (measureStieltjes M₀ D₀) <
            measureEqEffectiveBudget a_bar D_pert
              (measureStieltjes M_pert 1) (measureStieltjes M_pert D_pert) := by
  intro M₀
  have hM₀_fin := smoothDensityMeasure_isFiniteMeasure hρ_sm.continuous hρ_nn rbar hρ_supp
  have hM₀_supp := smoothDensityMeasure_compl_eq_zero rbar hρ_supp
  have hM₀_pos : 0 < M₀.real Set.univ :=
    smoothDensityMeasure_real_univ_pos hρ_sm.continuous hρ_nn rbar hρ_supp
      (hρ_pos (rbar / 2) ⟨by linarith, by linarith⟩)
  have hrbar_D₀ : rbar < D₀ := (le_max_left _ _).trans_lt hD₀_lo
  have h1r : 0 < 1 - rbar := sub_pos.mpr hrbar1
  have hq_pos : 0 < (D₀ - rbar) / (1 - rbar) := div_pos (sub_pos.mpr hrbar_D₀) h1r
  have hq_lt1 : (D₀ - rbar) / (1 - rbar) < 1 := by rw [div_lt_one h1r]; linarith
  set q := (D₀ - rbar) / (1 - rbar)
  have hq_def : q = (D₀ - rbar) / (1 - rbar) := rfl
  have hgap_pos : 0 < q * (1 - rbar) ^ 3 - (D₀ - rbar) ^ 3 := by
    have heq : q * (1 - rbar) ^ 3 - (D₀ - rbar) ^ 3 =
        (D₀ - rbar) * ((1 - rbar) ^ 2 - (D₀ - rbar) ^ 2) := by
      rw [hq_def]; field_simp
    rw [heq]
    have h2 : (D₀ - rbar) ^ 2 < (1 - rbar) ^ 2 := by nlinarith
    exact mul_pos (sub_pos.mpr hrbar_D₀) (sub_pos.mpr h2)
  clear_value q
  set δ := min (rbar / 2) (min (1 / 2) ((q * (1 - rbar) ^ 3 - (D₀ - rbar) ^ 3) / 14))
  have hδ_pos : 0 < δ := by
    dsimp [δ]; exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ_rbar : δ ≤ rbar / 2 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_gap : δ ≤ (q * (1 - rbar) ^ 3 - (D₀ - rbar) ^ 3) / 14 :=
    (min_le_right _ _).trans (min_le_right _ _)
  clear_value δ
  set a := rbar - δ
  set b := rbar - δ / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_rbar : b < rbar := by dsimp [b]; linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcube_lt : ((D₀ - a) / (1 - rbar)) ^ 3 < q := by
    rw [div_pow, div_lt_iff₀ (pow_pos h1r 3)]
    have hDa : D₀ - a = (D₀ - rbar) + δ := by dsimp [a]; ring
    have hDr_le1 : D₀ - rbar ≤ 1 := by linarith
    have hDr_nn : 0 ≤ D₀ - rbar := by linarith
    have hpoly : ((D₀ - rbar) + δ) ^ 3 - (D₀ - rbar) ^ 3 ≤ 7 * δ := by
      have hid : ((D₀ - rbar) + δ) ^ 3 - (D₀ - rbar) ^ 3 =
          δ * (3 * (D₀ - rbar) ^ 2 + 3 * (D₀ - rbar) * δ + δ ^ 2) := by ring
      rw [hid]
      have hfac : 3 * (D₀ - rbar) ^ 2 + 3 * (D₀ - rbar) * δ + δ ^ 2 ≤ 7 := by nlinarith
      nlinarith
    rw [hDa]
    linarith
  clear_value a b
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo 0 rbar := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨r_min, hr_min_mem, hr_min_isMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab.le⟩⟩ hρ_sm.continuous.continuousOn
  set ρ_min := ρ₀ r_min
  have hρ_min_pos : 0 < ρ_min := hρ_pos r_min (hIcc_sub hr_min_mem)
  have hρ_lb : ∀ r ∈ Set.Ioo a b, ρ_min ≤ ρ₀ r := fun r hr =>
    isMinOn_iff.mp hr_min_isMin r (Set.Ioo_subset_Icc_self hr)
  clear_value ρ_min
  obtain ⟨B, hB_pos, hB⟩ := smoothMomPerturb2_bounded a b hab
  have hrbar_dlo : rbar < d_lo := (le_max_left _ _).trans_lt hdlo_lo
  have ha_dlo : a_bar + 2 * A * sF * sX < d_lo := (le_max_right _ _).trans_lt hdlo_lo
  have hkdlo_pos : 0 < kappaLow a_bar A sF sX d_lo :=
    (kappaLow_pos_and_le a_bar A sF sX d_lo hA hsF hsX ha ha_dlo (by linarith)).1
  have hΔdlo_pos : 0 < ∫ r, (1 / (d_lo - r)) * smoothMomPerturb2 a b hab r :=
    smoothMomPerturb2_stieltjes_pos a b d_lo hab (hb_rbar.trans hrbar_dlo)
  set Δdlo := ∫ r, (1 / (d_lo - r)) * smoothMomPerturb2 a b hab r
  have hΔdlo_def : Δdlo = ∫ r, (1 / (d_lo - r)) * smoothMomPerturb2 a b hab r := rfl
  set F₀_dlo := measurePostCutF a_bar A sF sX θ M₀ d_lo
  have hF₀_dlo_def : F₀_dlo = measurePostCutF a_bar A sF sX θ M₀ d_lo := rfl
  clear_value Δdlo F₀_dlo
  have hε_neg_den : 0 < 2 * θ * kappaLow a_bar A sF sX d_lo * Δdlo := by positivity
  set ε := min (ρ_min / B) ((-F₀_dlo) / (2 * θ * kappaLow a_bar A sF sX d_lo * Δdlo))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min (by positivity) (div_pos (by linarith only [hdlo_neg]) hε_neg_den)
  have hε_le1 : ε ≤ ρ_min / B := min_le_left _ _
  have hε_le2 : ε ≤ (-F₀_dlo) / (2 * θ * kappaLow a_bar A sF sX d_lo * Δdlo) := min_le_right _ _
  clear_value ε
  have hadd := smooth_additive_perturbation2_moment_matched ha0.le hab hb_rbar.le hρ_sm hρ_nn hρ_supp
    hρ_min_pos hρ_lb hB_pos hB hε_pos hε_le1
  rcases hadd with ⟨hρε_sm, hρε_nn, hρε_supp, _, hIε, _, hCε, hm0, hm1, hst⟩
  let ρ_pert : ℝ → ℝ := fun r => ρ₀ r + ε * smoothMomPerturb2 a b hab r
  let M_pert := smoothDensityMeasure ρ_pert
  have ha_D₀ : a_bar + 2 * A * sF * sX < D₀ := (le_max_right _ _).trans_lt hD₀_lo
  have hkD₀_pos : 0 < kappaLow a_bar A sF sX D₀ :=
    (kappaLow_pos_and_le a_bar A sF sX D₀ hA hsF hsX ha ha_D₀ hD₀_hi.le).1
  have hF_D₀_pos : 0 < measurePostCutF a_bar A sF sX θ M_pert D₀ := by
    have hS : measureStieltjes M₀ D₀ < measureStieltjes M_pert D₀ := hst D₀ hrbar_D₀
    have hr0 : measurePostCutF a_bar A sF sX θ M₀ D₀ = 0 := hroot
    have hθk : 0 < θ * kappaLow a_bar A sF sX D₀ := mul_pos hθ hkD₀_pos
    unfold measurePostCutF at hr0 ⊢
    nlinarith only [hr0, hS, hθk]
  have hMpert_eq : ∀ z, rbar < z →
      measureStieltjes M_pert z =
        measureStieltjes M₀ z + ε * ∫ r, (1 / (z - r)) * smoothMomPerturb2 a b hab r := by
    intro z hz
    have hG0 : Integrable (fun r => ρ₀ r * (1 / (z - r))) volume := by
      have hcont : Continuous fun r => ρ₀ r * (1 / (z - r)) := by
        rw [continuous_iff_continuousAt]; intro r
        by_cases hr : r < z
        · exact hρ_sm.continuous.continuousAt.mul
            (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hr).ne')
        · have hr' : z ≤ r := not_lt.mp hr
          have hnb : Set.Ioi rbar ∈ 𝓝 r :=
            isOpen_Ioi.mem_nhds (show rbar < r by linarith only [hz, hr'])
          refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
            (Filter.eventually_of_mem hnb fun t ht => ?_)
          have ht0 : ρ₀ t = 0 := Function.notMem_support.mp fun hm =>
            by have := (hρ_supp hm).2; exact not_lt_of_ge this ht
          simp [ht0]
      exact hcont.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp).mul_right)
    have hGη : Integrable (fun r => (1 / (z - r)) * smoothMomPerturb2 a b hab r) volume := by
      have hcont : Continuous fun r => (1 / (z - r)) * smoothMomPerturb2 a b hab r := by
        rw [continuous_iff_continuousAt]; intro r
        by_cases hr : r < z
        · exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
            (sub_pos.mpr hr).ne').mul (smoothMomPerturb2_contDiff a b hab).continuous.continuousAt
        · have hr' : z ≤ r := not_lt.mp hr
          have hnb : Set.Ioi rbar ∈ 𝓝 r :=
            isOpen_Ioi.mem_nhds (show rbar < r by linarith only [hz, hr'])
          refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
            (Filter.eventually_of_mem hnb fun t ht => ?_)
          have ht0 : smoothMomPerturb2 a b hab t = 0 := Function.notMem_support.mp fun hm => by
            have h1 := (smoothMomPerturb2_support_subset a b hab hm).2
            have h2 : rbar < t := ht
            linarith only [h1, hb_rbar, h2]
          simp [ht0]
      exact hcont.integrable_of_hasCompactSupport
        ((smoothMomPerturb2_hasCompactSupport a b hab).mul_left)
    change measureStieltjes (smoothDensityMeasure ρ_pert) z =
      measureStieltjes (smoothDensityMeasure ρ₀) z +
        ε * ∫ r, (1 / (z - r)) * smoothMomPerturb2 a b hab r
    unfold measureStieltjes
    rw [integral_smoothDensityMeasure hρε_sm.continuous hρε_nn,
      integral_smoothDensityMeasure hρ_sm.continuous hρ_nn]
    have hsplit : (fun r => ρ_pert r * (1 / (z - r))) =
        fun r => ρ₀ r * (1 / (z - r)) + ε * ((1 / (z - r)) * smoothMomPerturb2 a b hab r) := by
      ext r; dsimp [ρ_pert]; ring
    rw [hsplit, integral_add hG0 (hGη.const_mul ε), integral_const_mul]
  have hS_dlo_eq : measureStieltjes M_pert d_lo = measureStieltjes M₀ d_lo + ε * Δdlo := by
    rw [hΔdlo_def]
    exact hMpert_eq d_lo hrbar_dlo
  have hF_dlo_neg : measurePostCutF a_bar A sF sX θ M_pert d_lo < 0 := by
    have hbound : ε * (θ * kappaLow a_bar A sF sX d_lo * Δdlo) ≤ (-F₀_dlo) / 2 := by
      calc ε * (θ * kappaLow a_bar A sF sX d_lo * Δdlo)
          ≤ ((-F₀_dlo) / (2 * θ * kappaLow a_bar A sF sX d_lo * Δdlo)) *
              (θ * kappaLow a_bar A sF sX d_lo * Δdlo) :=
            mul_le_mul_of_nonneg_right hε_le2 (by positivity)
        _ = (-F₀_dlo) / 2 := by field_simp
    have hid : measurePostCutF a_bar A sF sX θ M_pert d_lo =
        F₀_dlo + ε * (θ * kappaLow a_bar A sF sX d_lo * Δdlo) := by
      rw [hF₀_dlo_def]
      unfold measurePostCutF
      rw [hS_dlo_eq]
      ring
    rw [hid]
    linarith only [hbound, hdlo_neg]
  have hF_cont : ContinuousOn (measurePostCutF a_bar A sF sX θ M_pert) (Set.Icc d_lo D₀) := by
    have hsub : Set.Icc d_lo D₀ ⊆ Set.Ioi rbar := fun z hz => lt_of_lt_of_le hrbar_dlo hz.1
    refine (continuousOn_id.sub continuousOn_const).add ?_
    refine (continuousOn_const.mul (kappaLow_continuous a_bar A sF sX).continuousOn).mul ?_
    exact (measureStieltjes_continuousOn M_pert rbar hCε).mono hsub
  obtain ⟨D_pert, hD_pert_mem, hD_pert_root⟩ :=
    intermediate_value_Icc hdlo_hi.le hF_cont ⟨hF_dlo_neg.le, hF_D₀_pos.le⟩
  have hD_pert_Ioo : D_pert ∈ Set.Ioo d_lo D₀ := by
    refine ⟨lt_of_le_of_ne hD_pert_mem.1 ?_, lt_of_le_of_ne hD_pert_mem.2 ?_⟩
    · intro heq; rw [← heq] at hD_pert_root; linarith only [hD_pert_root, hF_dlo_neg]
    · intro heq; rw [heq] at hD_pert_root; linarith only [hD_pert_root, hF_D₀_pos]
  set Δ1 := ∫ r, (1 / (1 - r)) * smoothMomPerturb2 a b hab r
  have hΔ1_def : Δ1 = ∫ r, (1 / (1 - r)) * smoothMomPerturb2 a b hab r := rfl
  set ΔD₀ := ∫ r, (1 / (D₀ - r)) * smoothMomPerturb2 a b hab r
  have hΔD₀_def : ΔD₀ = ∫ r, (1 / (D₀ - r)) * smoothMomPerturb2 a b hab r := rfl
  have hΔ1_pos : 0 < Δ1 := smoothMomPerturb2_stieltjes_pos a b 1 hab (hb_rbar.trans hrbar1)
  have hΔD₀_pos : 0 < ΔD₀ := smoothMomPerturb2_stieltjes_pos a b D₀ hab (hb_rbar.trans hrbar_D₀)
  have hΔ_ratio : Δ1 / ΔD₀ < q := by
    have h1_ub : Δ1 ≤ 2 * ((b - a) / 4) ^ 2 / (1 - b) ^ 3 := by
      rw [hΔ1_def]
      exact (smoothMomPerturb2_stieltjes_bounds a b 1 hab (hb_rbar.trans hrbar1)).2
    have hD_lb : 2 * ((b - a) / 4) ^ 2 / (D₀ - a) ^ 3 ≤ ΔD₀ := by
      rw [hΔD₀_def]
      exact (smoothMomPerturb2_stieltjes_bounds a b D₀ hab (hb_rbar.trans hrbar_D₀)).1
    have h1b_pos : 0 < 1 - b := by linarith only [hb_rbar, hrbar1]
    have hDa_pos : 0 < D₀ - a := by linarith only [hab, hb_rbar, hrbar_D₀]
    have hnum_pos : 0 < 2 * ((b - a) / 4) ^ 2 := by positivity
    have hdiv : Δ1 / ΔD₀ ≤ (2 * ((b - a) / 4) ^ 2 / (1 - b) ^ 3) /
        (2 * ((b - a) / 4) ^ 2 / (D₀ - a) ^ 3) :=
      div_le_div₀ (by positivity) h1_ub (by positivity) hD_lb
    have heq : (2 * ((b - a) / 4) ^ 2 / (1 - b) ^ 3) / (2 * ((b - a) / 4) ^ 2 / (D₀ - a) ^ 3) =
        ((D₀ - a) / (1 - b)) ^ 3 := by
      field_simp [hba.ne', h1b_pos.ne', hDa_pos.ne']
    have h1b_le : ((D₀ - a) / (1 - b)) ^ 3 ≤ ((D₀ - a) / (1 - rbar)) ^ 3 := by
      have : (D₀ - a) / (1 - b) ≤ (D₀ - a) / (1 - rbar) :=
        div_le_div_of_nonneg_left hDa_pos.le h1r (by linarith only [hb_rbar])
      exact pow_le_pow_left₀ (div_nonneg hDa_pos.le h1b_pos.le) this 3
    calc Δ1 / ΔD₀
        ≤ (2 * ((b - a) / 4) ^ 2 / (1 - b) ^ 3) / (2 * ((b - a) / 4) ^ 2 / (D₀ - a) ^ 3) := hdiv
      _ = ((D₀ - a) / (1 - b)) ^ 3 := heq
      _ ≤ ((D₀ - a) / (1 - rbar)) ^ 3 := h1b_le
      _ < q := hcube_lt
  have hS0_ratio : q ≤ measureStieltjes M₀ 1 / measureStieltjes M₀ D₀ := by
    have hS0D_pos : 0 < measureStieltjes M₀ D₀ :=
      measureStieltjes_pos M₀ rbar D₀ hrbar0.le hrbar_D₀ hM₀_supp hM₀_pos
    rw [le_div_iff₀ hS0D_pos]
    have hI1 := measureStieltjes_integrable M₀ rbar 1 hrbar1 hM₀_supp
    have hID := measureStieltjes_integrable M₀ rbar D₀ hrbar_D₀ hM₀_supp
    have hpt : ∀ᵐ r ∂M₀, q * (1 / (D₀ - r)) ≤ 1 / (1 - r) := by
      filter_upwards [CurrentMM.p1_ae_mem_Icc M₀ rbar hM₀_supp] with r hr
      have h1r' : 0 < 1 - r := by linarith only [hr.2, hrbar1]
      have hDr' : 0 < D₀ - r := by linarith only [hr.2, hrbar_D₀]
      rw [hq_def, mul_one_div, div_div, div_le_div_iff₀ (mul_pos h1r hDr') h1r']
      have hle : (D₀ - rbar) * (1 - r) ≤ (1 - rbar) * (D₀ - r) := by
        have hdiff : (1 - rbar) * (D₀ - r) - (D₀ - rbar) * (1 - r) = (1 - D₀) * (rbar - r) := by
          ring
        nlinarith only [hdiff, hD₀_hi, hr.2]
      linarith only [hle]
    have hmono := integral_mono_ae (hID.const_mul q) hI1 hpt
    rwa [integral_const_mul] at hmono
  have hratio_lt : Δ1 / ΔD₀ < measureStieltjes M₀ 1 / measureStieltjes M₀ D₀ :=
    lt_of_lt_of_le hΔ_ratio hS0_ratio
  have hS0_D_pos : 0 < measureStieltjes M₀ D₀ :=
    measureStieltjes_pos M₀ rbar D₀ hrbar0.le hrbar_D₀ hM₀_supp hM₀_pos
  have hS1_eq : measureStieltjes M_pert 1 = measureStieltjes M₀ 1 + ε * Δ1 := by
    rw [hΔ1_def]; exact hMpert_eq 1 hrbar1
  have hSD0_eq : measureStieltjes M_pert D₀ = measureStieltjes M₀ D₀ + ε * ΔD₀ := by
    rw [hΔD₀_def]; exact hMpert_eq D₀ hrbar_D₀
  clear_value Δ1 ΔD₀
  have hSD_mono : measureStieltjes M_pert D₀ < measureStieltjes M_pert D_pert := by
    have hrbar_Dp : rbar < D_pert := lt_trans hrbar_dlo hD_pert_Ioo.1
    have hMpert_pos : 0 < M_pert.real Set.univ := by
      have h0_eq : ∀ μ : Measure ℝ, measureMoment μ 0 = μ.real Set.univ := fun μ => by
        simp only [measureMoment, pow_zero, integral_const, smul_eq_mul, mul_one]
      have hm0' : measureMoment M_pert 0 = measureMoment M₀ 0 := hm0
      rw [h0_eq, h0_eq] at hm0'
      linarith only [hM₀_pos, hm0']
    exact measureStieltjes_strictAntiOn M_pert rbar hrbar0.le hCε hMpert_pos
      hrbar_Dp hrbar_D₀ hD_pert_Ioo.2
  have hS_ratio_lt : measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert <
      measureStieltjes M₀ 1 / measureStieltjes M₀ D₀ := by
    have hS1_p_pos : 0 < measureStieltjes M_pert 1 := by
      have hS0_1_pos : 0 < measureStieltjes M₀ 1 :=
        measureStieltjes_pos M₀ rbar 1 hrbar0.le hrbar1 hM₀_supp hM₀_pos
      have hp : 0 < ε * Δ1 := mul_pos hε_pos hΔ1_pos
      linarith only [hS1_eq, hS0_1_pos, hp]
    have hSD0_p_pos : 0 < measureStieltjes M_pert D₀ := by
      have hp : 0 < ε * ΔD₀ := mul_pos hε_pos hΔD₀_pos
      linarith only [hSD0_eq, hS0_D_pos, hp]
    have hstep1 : measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert <
        measureStieltjes M_pert 1 / measureStieltjes M_pert D₀ :=
      div_lt_div_of_pos_left hS1_p_pos hSD0_p_pos hSD_mono
    have hstep2 : measureStieltjes M_pert 1 / measureStieltjes M_pert D₀ <
        measureStieltjes M₀ 1 / measureStieltjes M₀ D₀ := by
      rw [div_lt_div_iff₀ hSD0_p_pos hS0_D_pos, hS1_eq, hSD0_eq]
      rw [div_lt_div_iff₀ hΔD₀_pos hS0_D_pos] at hratio_lt
      nlinarith only [hratio_lt, hε_pos]
    exact lt_trans hstep1 hstep2
  have hDp_pos : 0 < D_pert := lt_trans (lt_trans hrbar0 hrbar_dlo) hD_pert_Ioo.1
  have ha_Dp : a_bar < D_pert := by
    have h2pos : 0 < 2 * A * sF * sX := by positivity
    have h1 : d_lo < D_pert := hD_pert_Ioo.1
    linarith only [ha_dlo, h1, h2pos]
  have ha_fac_le : 1 - a_bar / D_pert ≤ 1 - a_bar / D₀ := by
    have hdiv_le : a_bar / D₀ ≤ a_bar / D_pert :=
      div_le_div_of_nonneg_left ha hDp_pos hD_pert_Ioo.2.le
    linarith only [hdiv_le]
  have hS_ratio_p_nn : 0 ≤ measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert := by
    have h1 := measureStieltjes_nonneg M_pert rbar 1 hrbar1 hCε
    have h2 := measureStieltjes_nonneg M_pert rbar D_pert (lt_trans hrbar_dlo hD_pert_Ioo.1) hCε
    exact div_nonneg h1 h2
  have hbudget_lt : measureEqEffectiveBudget a_bar D₀ (measureStieltjes M₀ 1) (measureStieltjes M₀ D₀) <
      measureEqEffectiveBudget a_bar D_pert
        (measureStieltjes M_pert 1) (measureStieltjes M_pert D_pert) := by
    unfold measureEqEffectiveBudget
    have hprod1 : (1 - a_bar / D_pert) *
        (measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert) ≤
        (1 - a_bar / D₀) * (measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert) :=
      mul_le_mul_of_nonneg_right ha_fac_le hS_ratio_p_nn
    have h0_fac : 0 < 1 - a_bar / D₀ := by
      have : a_bar < D₀ := ha_Dp.trans hD_pert_Ioo.2
      rw [sub_pos, div_lt_one (lt_trans hrbar0 hrbar_D₀)]; exact this
    have hprod2 : (1 - a_bar / D₀) * (measureStieltjes M_pert 1 / measureStieltjes M_pert D_pert) <
        (1 - a_bar / D₀) * (measureStieltjes M₀ 1 / measureStieltjes M₀ D₀) :=
      mul_lt_mul_of_pos_left hS_ratio_lt h0_fac
    linarith only [hprod1, hprod2]
  refine ⟨ρ_pert, hρε_sm, hρε_nn, hρε_supp, hIε, hCε, hm0, hm1, hst, hF_D₀_pos,
    D_pert, hD_pert_Ioo, hD_pert_root, hbudget_lt⟩

end BumpMollifiers

/-! ## Part 3: Carathéodory Finite-Atom Reduction -/

section CaratheodoryReduction

/-- In `Fin d → ℝ`, the convex hull of any compact set `S` is compact (and hence closed). -/
theorem isCompact_convexHull_of_isCompact (d : ℕ) {S : Set (Fin d → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [convexHull_empty]
  let Δ : Set (Fin (d + 1) → ℝ) :=
    (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩ {w | ∑ k, w k = 1}
  have hΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  have hSpi : IsCompact (Set.univ.pi fun _ : Fin (d + 1) => S) :=
    isCompact_univ_pi fun _ => hS
  let P : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → (Fin d → ℝ))) :=
    Δ ×ˢ (Set.univ.pi fun _ : Fin (d + 1) => S)
  have hP : IsCompact P := hΔ.prod hSpi
  let G : (Fin (d + 1) → ℝ) × (Fin (d + 1) → (Fin d → ℝ)) → (Fin d → ℝ) :=
    fun p => ∑ k : Fin (d + 1), p.1 k • p.2 k
  have hG : Continuous G :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
  have heq : convexHull ℝ S = G '' P := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz, hind, hw_pos, hw_sum, hcomb⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d + 1 := by
        have h1 := hind.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        rw [Module.finrank_fin_fun] at h2
        omega
      set m := Fintype.card ι
      let e : ι ≃ Fin m := Fintype.equivFinOfCardEq rfl
      let w' : Fin (d + 1) → ℝ := fun k => if hk : k.1 < m then w (e.symm ⟨k.1, hk⟩) else 0
      let z' : Fin (d + 1) → (Fin d → ℝ) :=
        fun k => if hk : k.1 < m then z (e.symm ⟨k.1, hk⟩) else y₀
      let f : ι → Fin (d + 1) := fun i => Fin.castLE hcard (e i)
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ h
        apply e.injective
        ext
        have := congr_arg Fin.val h
        simpa [f] using this
      have hfilt : Finset.univ.filter (fun k : Fin (d + 1) => k.1 < m) = Finset.univ.image f := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hk
          refine ⟨e.symm ⟨k.1, hk⟩, ?_⟩
          ext
          simp
        · rintro ⟨i, rfl⟩
          exact (e i).isLt
      have hw'_nn : ∀ k, 0 ≤ w' k := fun k => by
        dsimp [w']
        split_ifs with hk
        · exact (hw_pos _).le
        · exact le_rfl
      have hw'_sum : ∑ k : Fin (d + 1), w' k = 1 := by
        have h1 : ∑ k : Fin (d + 1), w' k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k.1 < m), w' k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [w']
          split_ifs <;> rfl
        rw [h1, hfilt, Finset.sum_image (fun i₁ _ i₂ _ h => hf_inj h)]
        have hpt : ∀ i, w' (f i) = w i := fun i => by
          dsimp [w', f]
          split_ifs with hlt
          · rw [e.symm_apply_apply]
          · exact absurd (e i).isLt hlt
        simp_rw [hpt]
        exact hw_sum
      have hw'_mem : w' ∈ Δ := by
        refine ⟨fun k _ => ⟨hw'_nn k, ?_⟩, hw'_sum⟩
        calc w' k ≤ ∑ j : Fin (d + 1), w' j :=
              Finset.single_le_sum (fun j _ => hw'_nn j) (Finset.mem_univ k)
          _ = 1 := hw'_sum
      have hz'_mem : z' ∈ Set.univ.pi fun _ : Fin (d + 1) => S := fun k _ => by
        dsimp [z']
        split_ifs with hk
        · exact hz (Set.mem_range_self _)
        · exact hy₀
      have hG_eq : G (w', z') = x := by
        dsimp [G]
        have h1 : ∑ k : Fin (d + 1), w' k • z' k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => k.1 < m), w' k • z' k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [w']
          split_ifs <;> simp
        rw [h1, hfilt, Finset.sum_image (fun i₁ _ i₂ _ h => hf_inj h)]
        have hpt : ∀ i, w' (f i) • z' (f i) = w i • z i := fun i => by
          dsimp [w', z', f]
          split_ifs with hlt
          · rw [e.symm_apply_apply]
          · exact absurd (e i).isLt hlt
        simp_rw [hpt]
        exact hcomb
      exact ⟨(w', z'), ⟨hw'_mem, hz'_mem⟩, hG_eq⟩
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw_mem, hw_sum⟩, hz_mem⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun k _ => (hw_mem k trivial).1) hw_sum
        (fun k _ => subset_convexHull ℝ S (hz_mem k trivial))
  rw [heq]
  exact hP.image hG

/-- **Borel expectation membership via Hahn-Banach separation**:
for ANY Borel probability measure `μ` supported on `[0, rbar]` and ANY continuous map
`Φ : ℝ → Fin d → ℝ` on `[0, rbar]`, `(∫ r, Φ r ∂μ) ∈ convexHull ℝ (Φ '' Set.Icc 0 rbar)`. -/
theorem integral_mem_convexHull_of_isProbabilityMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (rbar : ℝ) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0)
    (d : ℕ) (Φ : ℝ → Fin d → ℝ) (hΦ : ContinuousOn Φ (Set.Icc 0 rbar)) :
    (∫ r, Φ r ∂μ) ∈ convexHull ℝ (Φ '' Set.Icc 0 rbar) := by
  let K : Set (Fin d → ℝ) := convexHull ℝ (Φ '' Set.Icc 0 rbar)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsCompact K :=
    isCompact_convexHull_of_isCompact d (isCompact_Icc.image_of_continuousOn hΦ)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hΦ_int : Integrable Φ μ := by
    have h := hΦ.integrableOn_compact isCompact_Icc (μ := μ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (CurrentMM.p1_ae_mem_Icc μ rbar hμ)] at h
  by_contra hnot
  obtain ⟨L, c, hKc, hLv⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
  have hL_eq : L (∫ r, Φ r ∂μ) = ∫ r, L (Φ r) ∂μ := (L.integral_comp_comm hΦ_int).symm
  have hae : ∀ᵐ r ∂μ, L (Φ r) ≤ c := by
    filter_upwards [CurrentMM.p1_ae_mem_Icc μ rbar hμ] with r hr
    exact (hKc _ (subset_convexHull ℝ _ (Set.mem_image_of_mem Φ hr))).le
  have hmono : ∫ r, L (Φ r) ∂μ ≤ ∫ _r : ℝ, c ∂μ :=
    integral_mono_ae (L.integrable_comp hΦ_int) (integrable_const c) hae
  have hconst : ∫ _r : ℝ, c ∂μ = c := by simp [integral_const, smul_eq_mul]
  rw [hconst, ← hL_eq] at hmono
  linarith

/-- **General Carathéodory finite-atom reduction**:
any finite Borel/Radon measure `μ` supported on `[0, rbar]` and any continuous `Φ : ℝ → Fin d → ℝ`
on `[0, rbar]` possess an atomic measure `μ_atom` supported on at most `d + 1` points in `[0, rbar]`
with strictly positive weights summing to `μ.real Set.univ` and matching all `d` coordinate
integrals `∫ r, Φ r j ∂μ_atom = ∫ r, Φ r j ∂μ` **exactly**. -/
theorem caratheodory_functional_atom_reduction
    (μ : Measure ℝ) [IsFiniteMeasure μ] (rbar : ℝ) (hμ : μ (Set.Icc 0 rbar)ᶜ = 0)
    (d : ℕ) (Φ : ℝ → Fin d → ℝ) (hΦ : ContinuousOn Φ (Set.Icc 0 rbar)) :
    ∃ (m : ℕ) (_hm : m ≤ d + 1) (r_atom w_atom : Fin m → ℝ),
      (∀ k, r_atom k ∈ Set.Icc 0 rbar) ∧
      (∀ k, 0 < w_atom k) ∧
      ∑ k, w_atom k = μ.real Set.univ ∧
      let μ_atom := finAtomicMeasure w_atom r_atom
      IsFiniteMeasure μ_atom ∧ μ_atom (Set.Icc 0 rbar)ᶜ = 0 ∧
        μ_atom.real Set.univ = μ.real Set.univ ∧
        (∀ j : Fin d, ∫ r, Φ r j ∂μ_atom = ∫ r, Φ r j ∂μ) := by
  set W := μ.real Set.univ
  have hW_nn : 0 ≤ W := measureReal_nonneg
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff]
      exact hW0.symm
    refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
      by simp [← hW0], ?_⟩
    dsimp only
    have hatom0 : finAtomicMeasure (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 = 0 := by
      simp [finAtomicMeasure]
    refine ⟨isFiniteMeasure_finAtomicMeasure _ _, by simp [hatom0], by simp [hatom0, ← hW0],
      fun j => by simp [hatom0, hμ0]⟩
  · let μ₁ : Measure ℝ := ENNReal.ofReal (W⁻¹) • μ
    have hμ₁_prob : IsProbabilityMeasure μ₁ := by
      refine ⟨?_⟩
      dsimp [μ₁]
      have hμu : μ Set.univ = ENNReal.ofReal W := (ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)).symm
      rw [hμu, ← ENNReal.ofReal_mul (inv_nonneg.mpr hW_pos.le), inv_mul_cancel₀ hW_pos.ne',
        ENNReal.ofReal_one]
    have hμ₁_supp : μ₁ (Set.Icc 0 rbar)ᶜ = 0 := by
      dsimp [μ₁]
      rw [hμ, mul_zero]
    have hmem := integral_mem_convexHull_of_isProbabilityMeasure μ₁ rbar hμ₁_supp d Φ hΦ
    obtain ⟨ι, hfin, z, p, hz, hind, hp_pos, hp_sum, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hmem
    have hcard : Fintype.card ι ≤ d + 1 := by
      have h1 := hind.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      rw [Module.finrank_fin_fun] at h2
      omega
    set m := Fintype.card ι
    let e : ι ≃ Fin m := Fintype.equivFinOfCardEq rfl
    have hex : ∀ k : Fin m, ∃ r ∈ Set.Icc 0 rbar, Φ r = z (e.symm k) := fun k =>
      hz (Set.mem_range_self _)
    let r_atom : Fin m → ℝ := fun k => Classical.choose (hex k)
    have hr_atom_mem : ∀ k, r_atom k ∈ Set.Icc 0 rbar := fun k =>
      (Classical.choose_spec (hex k)).1
    have hr_atom_eq : ∀ k, Φ (r_atom k) = z (e.symm k) := fun k =>
      (Classical.choose_spec (hex k)).2
    let w_atom : Fin m → ℝ := fun k => W * p (e.symm k)
    have hw_atom_pos : ∀ k, 0 < w_atom k := fun k => mul_pos hW_pos (hp_pos (e.symm k))
    have hw_atom_sum : ∑ k : Fin m, w_atom k = W := by
      dsimp [w_atom]
      rw [← Finset.mul_sum, e.symm.sum_comp p, hp_sum, mul_one]
    have hΦ_int : Integrable Φ μ := by
      have h := hΦ.integrableOn_compact isCompact_Icc (μ := μ)
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (CurrentMM.p1_ae_mem_Icc μ rbar hμ)] at h
    have hμ₁_int : ∫ r, Φ r ∂μ₁ = W⁻¹ • ∫ r, Φ r ∂μ := by
      dsimp [μ₁]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hW_pos.le)]
    have hsum_vec : ∑ k : Fin m, w_atom k • Φ (r_atom k) = ∫ r, Φ r ∂μ := by
      have hp_vec : ∑ k : Fin m, p (e.symm k) • Φ (r_atom k) = W⁻¹ • ∫ r, Φ r ∂μ := by
        simp_rw [hr_atom_eq]
        rw [e.symm.sum_comp (fun i => p i • z i), hcomb, hμ₁_int]
      calc ∑ k : Fin m, w_atom k • Φ (r_atom k)
          = ∑ k : Fin m, W • (p (e.symm k) • Φ (r_atom k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [w_atom]; rw [smul_smul]
        _ = W • ∑ k : Fin m, p (e.symm k) • Φ (r_atom k) := by rw [← Finset.smul_sum]
        _ = W • (W⁻¹ • ∫ r, Φ r ∂μ) := by rw [hp_vec]
        _ = ∫ r, Φ r ∂μ := by rw [smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul]
    refine ⟨m, hcard, r_atom, w_atom, hr_atom_mem, hw_atom_pos, hw_atom_sum, ?_⟩
    dsimp only
    refine ⟨isFiniteMeasure_finAtomicMeasure _ _,
      finAtomicMeasure_compl_eq_zero w_atom r_atom rbar hr_atom_mem, ?_, fun j => ?_⟩
    · rw [finAtomicMeasure_real_univ w_atom r_atom (fun k => (hw_atom_pos k).le), hw_atom_sum]
    · rw [integral_finAtomicMeasure w_atom r_atom (fun k => (hw_atom_pos k).le)]
      have hcoord := congr_fun hsum_vec j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).integral_comp_comm
        hΦ_int
      change ∫ r, Φ r j ∂μ = (∫ r, Φ r ∂μ) j at hproj
      rw [hproj, ← hcoord]

/-- **Carathéodory `(M_T + 4)`-atom Stieltjes and moment reduction**:
any finite positive Borel/Radon measure `M` supported on `[0, rbar]` (`0 ≤ rbar < 1`) possesses an
atomic measure `M_atom` supported on at most `M_T + 4` points in `[0, rbar]` preserving total mass,
all `M_T` power moments `(0 ≤ p < M_T)`, `measureStieltjes M D_0`, `measureStieltjes M D_θ`,
`measureStieltjes M 1`, the post-cut equilibrium functional `measurePostCutF`, and the exact
effective budget `measureEqEffectiveBudget` simultaneously. -/
theorem caratheodory_stieltjes_moment_reduction
    (M : Measure ℝ) [IsFiniteMeasure M] {rbar D_0 D_θ : ℝ} (M_T : ℕ)
    (hrbar0 : 0 ≤ rbar) (hrbar1 : rbar < 1) (hD0 : rbar < D_0) (hDθ : rbar < D_θ)
    (hM : M (Set.Icc 0 rbar)ᶜ = 0) :
    ∃ (m : ℕ) (_hm : m ≤ M_T + 4) (r_atom w_atom : Fin m → ℝ),
      (∀ k, r_atom k ∈ Set.Icc 0 rbar) ∧
      (∀ k, 0 < w_atom k) ∧
      ∑ k, w_atom k = M.real Set.univ ∧
      let M_atom := finAtomicMeasure w_atom r_atom
      IsFiniteMeasure M_atom ∧ M_atom (Set.Icc 0 rbar)ᶜ = 0 ∧
        M_atom.real Set.univ = M.real Set.univ ∧
        (∀ p < M_T, measureMoment M_atom p = measureMoment M p) ∧
        measureStieltjes M_atom D_0 = measureStieltjes M D_0 ∧
        measureStieltjes M_atom D_θ = measureStieltjes M D_θ ∧
        measureStieltjes M_atom 1 = measureStieltjes M 1 ∧
        (∀ a_bar A sF sX θ,
          measurePostCutF a_bar A sF sX θ M_atom D_θ = measurePostCutF a_bar A sF sX θ M D_θ) ∧
        (∀ a_bar,
          measureEqEffectiveBudget a_bar D_θ (measureStieltjes M_atom 1) (measureStieltjes M_atom D_θ) =
            measureEqEffectiveBudget a_bar D_θ (measureStieltjes M 1) (measureStieltjes M D_θ)) := by
  have _ := hrbar0
  let Φ : ℝ → Fin (M_T + 3) → ℝ := fun r j =>
    if j.1 < M_T then r ^ j.1
    else if j.1 = M_T then 1 / (D_0 - r)
    else if j.1 = M_T + 1 then 1 / (D_θ - r)
    else 1 / (1 - r)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 rbar) := by
    rw [continuousOn_pi]
    intro j
    dsimp [Φ]
    split_ifs with h1 h2 h3
    · exact (continuous_pow j.1).continuousOn
    · exact ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
        fun r hr => by linarith [hr.2]
    · exact ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
        fun r hr => by linarith [hr.2]
    · exact ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
        fun r hr => by linarith [hr.2]
  obtain ⟨m, hm_le, r_atom, w_atom, hr_mem, hw_pos, hw_sum, hI_atom, hC_atom, hmass, hmatch⟩ :=
    caratheodory_functional_atom_reduction M rbar hM (M_T + 3) Φ hΦ_cont
  refine ⟨m, hm_le, r_atom, w_atom, hr_mem, hw_pos, hw_sum, ?_⟩
  dsimp only
  have hm_p : ∀ p < M_T, measureMoment (finAtomicMeasure w_atom r_atom) p = measureMoment M p := by
    intro p hp
    have hj := hmatch ⟨p, by omega⟩
    have hfun : (fun r => Φ r ⟨p, by omega⟩) = fun r => r ^ p := by
      ext r; simp [Φ, hp]
    simpa [measureMoment, hfun] using hj
  have hSD0 : measureStieltjes (finAtomicMeasure w_atom r_atom) D_0 = measureStieltjes M D_0 := by
    have hj := hmatch ⟨M_T, by omega⟩
    have hfun : (fun r => Φ r ⟨M_T, by omega⟩) = fun r => 1 / (D_0 - r) := by
      ext r; simp [Φ]
    simpa [measureStieltjes, hfun] using hj
  have hSDθ : measureStieltjes (finAtomicMeasure w_atom r_atom) D_θ = measureStieltjes M D_θ := by
    have hj := hmatch ⟨M_T + 1, by omega⟩
    have hfun : (fun r => Φ r ⟨M_T + 1, by omega⟩) = fun r => 1 / (D_θ - r) := by
      ext r
      have hn1 : ¬ M_T + 1 < M_T := by omega
      simp [Φ, hn1]
    simpa [measureStieltjes, hfun] using hj
  have hS1 : measureStieltjes (finAtomicMeasure w_atom r_atom) 1 = measureStieltjes M 1 := by
    have hj := hmatch ⟨M_T + 2, by omega⟩
    have hfun : (fun r => Φ r ⟨M_T + 2, by omega⟩) = fun r => 1 / (1 - r) := by
      ext r
      have hn1 : ¬ M_T + 2 < M_T := by omega
      simp [Φ, hn1]
    simpa [measureStieltjes, hfun] using hj
  refine ⟨hI_atom, hC_atom, hmass, hm_p, hSD0, hSDθ, hS1, ?_, ?_⟩
  · intro a_bar A sF sX θ
    unfold measurePostCutF
    rw [hSDθ]
  · intro a_bar
    unfold measureEqEffectiveBudget
    rw [hS1, hSDθ]

end CaratheodoryReduction

end
end Paper1Revision101
