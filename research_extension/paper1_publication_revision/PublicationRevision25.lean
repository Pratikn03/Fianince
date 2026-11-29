import PublicationRevision24
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.CDF
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Matrix ContDiff InnerProductSpace MatrixOrder ContinuousMap
open scoped BigOperators NNReal ENNReal Topology ProbabilityTheory Interval

namespace Paper1Revision25

/-- The continuity passage in the Toeplitz argument. Both approximation errors are
uniformly controlled, so the limits at the approximating symbols determine the limit. -/
theorem normalized_trace_limit_of_uniform_approximation
    (trace : ℕ → ℝ) (spectralIntegral : ℝ)
    (happrox : ∀ ε > 0, ∃ traceApprox : ℕ → ℝ, ∃ integralApprox : ℝ,
      Tendsto traceApprox atTop (𝓝 integralApprox) ∧
      (∀ n, |trace n - traceApprox n| ≤ ε) ∧
      |integralApprox - spectralIntegral| ≤ ε) :
    Tendsto trace atTop (𝓝 spectralIntegral) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨nearby, target, hlim, htrace, htarget⟩ := happrox (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity)] with n hn
  have h₁ : dist (trace n) (nearby n) ≤ ε / 4 := by simpa [Real.dist_eq] using htrace n
  have h₂ : dist target spectralIntegral ≤ ε / 4 := by simpa [Real.dist_eq] using htarget
  have h := (dist_triangle (trace n) (nearby n) spectralIntegral).trans
    (add_le_add le_rfl (dist_triangle (nearby n) target spectralIntegral))
  linarith

/-- A centered multivariate Gaussian with diagonal covariance is exactly the
product of its scalar Gaussian coordinates, including zero variances. -/
theorem diagonal_covariance_coordinate_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ≥0) (hpos : (Matrix.diagonal fun i => (v i : ℝ)).PosSemidef) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal fun i => (v i : ℝ)) =
      (Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian hpos, charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Matrix.mulVec_diagonal, dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Given a Gaussian output and its computed diagonal covariance, the observation
law itself is the independent product. No product-law hypothesis is required. -/
theorem gaussian_law_eq_independent_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsGaussian P] (v : ι → ℝ≥0)
    (hmean : (∫ x, x ∂P) = 0)
    (hcov : ∀ x y, covarianceBilin P x y =
      x ⬝ᵥ (Matrix.diagonal fun i => (v i : ℝ)) *ᵥ y)
    (hpos : (Matrix.diagonal fun i => (v i : ℝ)).PosSemidef) :
    P = (Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2) := by
  rw [← diagonal_covariance_coordinate_law v hpos]
  apply IsGaussian.ext
  · simpa using hmean
  · ext x y
    rw [hcov, covarianceBilin_multivariateGaussian hpos]

/-- The normalized analytic quotient has a removable singularity at its evaluation point. -/
theorem conformal_quotient_extension (D : Set ℂ) (hD : IsOpen D) (U : ℂ → ℂ)
    (hU : DifferentiableOn ℂ U D) (z : ℂ) (hz : z ∈ D) (hne : U z ≠ 0) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p D ∧
      ∀ w ∈ D, w ≠ z → p w = (1 - U w / U z) / (z - w) := by
  refine ⟨fun w => dslope U z w / U z, ?_, ?_⟩
  · exact ((Complex.differentiableOn_dslope (hD.mem_nhds hz)).2 hU).div_const _
  · intro w _ hw
    change dslope U z w / U z = (1 - U w / U z) / (z - w)
    rw [dslope_of_ne U hw]
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr hw.symm
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw
    field_simp
    ring

private noncomputable def standardDensity (x : ℝ) := gaussianPDFReal 0 1 x

private theorem standardDensity_formula (x : ℝ) :
    standardDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [standardDensity, gaussianPDFReal]

private theorem standardDensity_even (x : ℝ) : standardDensity (-x) = standardDensity x := by
  simp [standardDensity_formula]

private theorem standardDensity_derivative (x : ℝ) :
    HasDerivAt standardDensity (-x * standardDensity x) x := by
  have he : standardDensity = fun y => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-y ^ 2 / 2) := funext standardDensity_formula
  have hd : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-(2 * x) / 2) x := by
    simpa using (((hasDerivAt_id x).pow 2).neg.div_const 2)
  rw [he]
  convert hd.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring

private theorem standardDensity_continuous : Continuous standardDensity :=
  continuous_iff_continuousAt.2 fun x => (standardDensity_derivative x).continuousAt

/-- Antiderivative of the actual standard Gaussian density, normalized at zero. -/
noncomputable def normalPrimitive (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, standardDensity t

private theorem normalPrimitive_derivative (x : ℝ) :
    HasDerivAt normalPrimitive (standardDensity x) x := by
  have h : Continuous standardDensity := standardDensity_continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- Gaussian power premium for the one-sided normal test at cutoff z. -/
noncomputable def oneSidedPremium (z s : ℝ) : ℝ :=
  normalPrimitive (s - z) - normalPrimitive (-z)

/-- Gaussian power premium for the two-sided normal test at cutoff z. -/
noncomputable def twoSidedPremium (z s : ℝ) : ℝ :=
  oneSidedPremium z s + oneSidedPremium z (-s)

private theorem oneSidedPremium_derivative (z s : ℝ) :
    HasDerivAt (oneSidedPremium z) (standardDensity (s - z)) s := by
  have h := (normalPrimitive_derivative (s - z)).comp s ((hasDerivAt_id s).sub_const z)
  change HasDerivAt (fun x => normalPrimitive (x - z) - normalPrimitive (-z)) _ s
  simpa only [Function.comp_def, id_eq, mul_one] using h.sub_const (normalPrimitive (-z))

/-- The one-sided Gaussian shift has first-order coefficient equal to its cutoff density. -/
theorem one_sided_gaussian_power_derivative (z : ℝ) :
    HasDerivAt (oneSidedPremium z) (gaussianPDFReal 0 1 z) 0 := by
  have h := oneSidedPremium_derivative z 0
  rw [zero_sub, standardDensity_even] at h
  exact h

private theorem twoSidedPremium_derivative (z s : ℝ) :
    HasDerivAt (twoSidedPremium z) (standardDensity (s - z) - standardDensity (-s - z)) s := by
  have h : HasDerivAt (fun x => oneSidedPremium z (-x)) (-standardDensity (-s - z)) s := by
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, mul_neg, mul_one] using
      ((oneSidedPremium_derivative z (-s)).comp s (hasDerivAt_id s).neg)
  change HasDerivAt (oneSidedPremium z + fun x => oneSidedPremium z (-x)) _ s
  exact (oneSidedPremium_derivative z s).add h

private theorem twoSidedPremium_deriv_derivative (z s : ℝ) :
    HasDerivAt (deriv (twoSidedPremium z))
      (-(s - z) * standardDensity (s - z) - (-(-s - z) * standardDensity (-s - z)) * (-1)) s := by
  have h₁ := (standardDensity_derivative (s - z)).comp s ((hasDerivAt_id s).sub_const z)
  have h₂ := (standardDensity_derivative (-s - z)).comp s ((hasDerivAt_id s).neg.sub_const z)
  have he : deriv (twoSidedPremium z) = fun x =>
      standardDensity (x - z) - standardDensity (-x - z) :=
    funext fun x => (twoSidedPremium_derivative z x).deriv
  rw [he]
  change HasDerivAt ((fun x => standardDensity (x - z)) -
    fun x => standardDensity (-x - z)) _ s
  simpa only [Function.comp_def, id_eq, mul_one, Pi.neg_apply] using h₁.sub h₂

/-- At zero the two-sided power has no linear term and has curvature twice
the cutoff times its Gaussian density. -/
theorem two_sided_gaussian_power_derivatives (z : ℝ) :
    deriv (twoSidedPremium z) 0 = 0 ∧
      HasDerivAt (deriv (twoSidedPremium z)) (2 * z * gaussianPDFReal 0 1 z) 0 := by
  constructor
  · simpa using (twoSidedPremium_derivative z 0).deriv
  · convert twoSidedPremium_deriv_derivative z 0 using 1
    simp only [zero_sub, neg_zero, neg_neg, standardDensity_even]
    change 2 * z * standardDensity z = _
    ring

/-- Exact second-order expansion of the two-sided Gaussian power premium. -/
theorem two_sided_gaussian_power_expansion (z : ℝ) :
    (fun s => twoSidedPremium z s - z * gaussianPDFReal 0 1 z * s ^ 2)
      =o[𝓝 (0 : ℝ)] (fun s => s ^ 2) := by
  have hdiff : Differentiable ℝ (twoSidedPremium z) := fun x =>
    (twoSidedPremium_derivative z x).differentiableAt
  have hdiff' : Differentiable ℝ (deriv (twoSidedPremium z)) := fun x =>
    (twoSidedPremium_deriv_derivative z x).differentiableAt
  have hcont : Continuous (deriv (deriv (twoSidedPremium z))) := by
    have he : deriv (deriv (twoSidedPremium z)) = fun s =>
      -(s - z) * standardDensity (s - z) - (-(-s - z) * standardDensity (-s - z)) * (-1) :=
      funext fun s => (twoSidedPremium_deriv_derivative z s).deriv
    rw [he]
    have h := standardDensity_continuous
    fun_prop
  have hC : ContDiff ℝ 2 (twoSidedPremium z) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, contDiff_one_iff_deriv.mpr ⟨hdiff', hcont⟩⟩
  have hT := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hC
  have hpoly (s : ℝ) : taylorWithinEval (twoSidedPremium z) 2 Set.univ 0 s =
      z * gaussianPDFReal 0 1 z * s ^ 2 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, smul_eq_mul,
      (two_sided_gaussian_power_derivatives z).1, mul_zero, add_zero]
    have h₂ : iteratedDeriv 2 (twoSidedPremium z) 0 = 2 * z * gaussianPDFReal 0 1 z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (two_sided_gaussian_power_derivatives z).2.deriv
    rw [h₂]
    simp [twoSidedPremium, oneSidedPremium]
    ring
  simpa only [hpoly, sub_zero] using hT

/-- The outer circular Cauchy projection is analytic and gives the holomorphic
quotient whenever its value at the evaluation point is nonzero. -/
theorem cauchy_projection_quotient (f : ℂ → ℂ) (c : ℂ) (R : ℝ≥0)
    (hf : CircleIntegrable f c R) (hR : 0 < R) (z : ℂ) (hz : z ∈ Metric.ball c (R : ℝ))
    (hnz : ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ u in C(c, R), (u - z)⁻¹ • f u) ≠ 0) :
    let U := fun w : ℂ => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ u in C(c, R), (u - w)⁻¹ • f u
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (Metric.ball c (R : ℝ)) ∧
      ∀ w ∈ Metric.ball c (R : ℝ), w ≠ z → p w = (1 - U w / U z) / (z - w) := by
  dsimp only
  have h := hasFPowerSeriesOn_cauchy_integral hf hR
  apply conformal_quotient_extension _ Metric.isOpen_ball _ _ z hz hnz
  simpa only [Metric.eball_coe] using h.differentiableOn

/-- The Lebesgue integral used to define the power difference equals the actual
standard-normal CDF difference, with the orientation handled explicitly. -/
theorem normal_cdf_difference (a b : ℝ) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
      normalPrimitive b - normalPrimitive a := by
  have hordered (x y : ℝ) (hxy : x ≤ y) :
      cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x =
        normalPrimitive y - normalPrimitive x := by
    have h₁ := (cdf (gaussianReal 0 1)).measure_Ioc x y
    rw [measure_cdf, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)] at h₁
    have hnn : 0 ≤ cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x :=
      sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono hxy)
    have hpos : 0 ≤ ∫ x in Ioc x y, gaussianPDFReal 0 1 x :=
      integral_nonneg (gaussianPDFReal_nonneg 0 1)
    have h₂ := (ENNReal.ofReal_eq_ofReal_iff hpos hnn).1 h₁
    rw [← intervalIntegral.integral_of_le hxy] at h₂
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (standardDensity_continuous.intervalIntegrable (μ := volume) 0 x)
      (standardDensity_continuous.intervalIntegrable x y)
    change normalPrimitive x + (∫ t in x..y, gaussianPDFReal 0 1 t) = normalPrimitive y at hsum
    linarith
  rcases le_total a b with hab | hba
  · exact hordered a b hab
  · linarith [hordered b a hba]

/-- Independent normal coordinates satisfy the signed quadratic-form CGF bound
with their actual laws and no assumed moment-generating function. -/
theorem independent_normal_quadratic_cgf {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : I → Ω → ℝ)
    (hZ : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (s : Finset I) (eig : I → ℝ) (t : ℝ)
    (ht : ∀ i ∈ s, |2 * (t * eig i)| ≤ 1 / 2) :
    let X := fun i outcome => eig i * ((Z i outcome) ^ 2 - 1)
    let Q := ∑ i ∈ s, X i
    Integrable (fun outcome => Real.exp (t * Q outcome)) P ∧
      cgf Q P t ≤ 4 * t ^ 2 * ∑ i ∈ s, (eig i) ^ 2 := by
  let X := fun i outcome => eig i * ((Z i outcome) ^ 2 - 1)
  have hmX : ∀ i, Measurable (X i) := fun i => by dsimp [X]; fun_prop
  have hind : iIndepFun X P := hZ.comp (fun i x => eig i * (x ^ 2 - 1)) (by fun_prop)
  have hmoment (i : I) (hi : i ∈ s) :
      mgf (X i) P t = Real.exp (-(t * eig i)) / Real.sqrt (1 - 2 * (t * eig i)) := by
    have hu : t * eig i < 1 / 2 := by linarith [(abs_le.mp (ht i hi)).2]
    have hfun : (fun outcome => Real.exp (t * X i outcome)) =
        (fun x => Real.exp ((t * eig i) * (x ^ 2 - 1))) ∘ Z i := by
      ext outcome
      simp only [X, Function.comp_apply, mul_assoc]
    unfold mgf
    rw [hfun]
    change (∫ outcome, Real.exp ((t * eig i) * ((Z i outcome) ^ 2 - 1)) ∂P) = _
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp ((t * eig i) * (x ^ 2 - 1)))
        (P.map (Z i)) := by fun_prop
    rw [← integral_map (hm i).aemeasurable hmeas, hlaw i]
    exact Paper1Revision24.gaussian_centered_square_mgf _ hu
  have hint (i : I) (hi : i ∈ s) :
      Integrable (fun outcome => Real.exp (t * X i outcome)) P := by
    by_contra hn
    have hzero : mgf (X i) P t = 0 := integral_undef hn
    rw [hmoment i hi] at hzero
    have hpos : 0 < 1 - 2 * (t * eig i) := by linarith [(abs_le.mp (ht i hi)).2]
    exact (div_pos (Real.exp_pos _) (Real.sqrt_pos_of_pos hpos)).ne' hzero
  refine ⟨hind.integrable_exp_mul_sum hmX hint, ?_⟩
  change cgf (∑ i ∈ s, X i) P t ≤ _
  rw [hind.cgf_sum hmX hint, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold cgf
  have hpos : 0 < 1 - 2 * (t * eig i) := by linarith [(abs_le.mp (ht i hi)).2]
  rw [hmoment i hi, Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos_of_pos hpos).ne',
    Real.log_exp, Real.log_sqrt hpos.le]
  have hr := Paper1Revision24.gaussian_quadratic_mgf_remainder _ (ht i hi)
  nlinarith only [hr]

/-- Two-sided Chernoff bound for the actual quadratic statistic in diagonal
Gaussian coordinates. The tilt can be chosen separately for each sample lag. -/
theorem independent_normal_quadratic_tail {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : I → Ω → ℝ)
    (hZ : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (s : Finset I) (eig : I → ℝ) (t e : ℝ) (ht : 0 ≤ t)
    (hsize : ∀ i ∈ s, |2 * (t * eig i)| ≤ 1 / 2) :
    P.real {outcome | e ≤ |∑ i ∈ s, eig i * ((Z i outcome) ^ 2 - 1)|} ≤
      2 * Real.exp (-t * e + 4 * t ^ 2 * ∑ i ∈ s, (eig i) ^ 2) := by
  let Q : Ω → ℝ := ∑ i ∈ s, fun outcome => eig i * ((Z i outcome) ^ 2 - 1)
  have hplus := independent_normal_quadratic_cgf P Z hZ hm hlaw s eig t hsize
  have hminus := independent_normal_quadratic_cgf P Z hZ hm hlaw s eig (-t) (fun i hi => by
    simpa [neg_mul, mul_neg] using hsize i hi)
  have hu := (measure_ge_le_exp_cgf (X := Q) e ht hplus.1).trans
    (Real.exp_le_exp.mpr (add_le_add le_rfl hplus.2))
  have hmc := hminus.2
  simp only [neg_sq] at hmc
  have hl : P.real {outcome | Q outcome ≤ -e} ≤
      Real.exp (-t * e + 4 * t ^ 2 * ∑ i ∈ s, (eig i) ^ 2) :=
    (measure_le_le_exp_cgf (X := Q) (-e) (neg_nonpos.mpr ht) hminus.1).trans
      (Real.exp_le_exp.mpr (by linarith only [hmc]))
  have heq : {outcome | e ≤ |Q outcome|} = {outcome | e ≤ Q outcome} ∪ {outcome | Q outcome ≤ -e} := by
    ext outcome
    simp only [mem_ofPred_eq, mem_union, le_abs]
    constructor <;> intro h <;> rcases h with h | h <;> first | exact Or.inl h | exact Or.inr (by linarith)
  simpa only [Q, Finset.sum_apply] using
    (calc
      P.real {outcome | e ≤ |Q outcome|} ≤ _ := by rw [heq]; exact measureReal_union_le _ _
      _ ≤ _ := add_le_add hu hl
      _ = _ := by ring)

/-- Equivalence between vector coordinates and the finite recursive product used in Revision 24. -/
def vectorRecordEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ Paper1Revision24.GaussianCoordinates n :=
  match n with
  | 0 => MeasurableEquiv.ofUniqueOfUnique (Fin 0 → ℝ) Unit
  | n + 1 => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (vectorRecordEquiv n))

theorem vector_gaussian_law_to_recursive (n : ℕ) (v : ℕ → ℝ≥0) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).map (vectorRecordEquiv n) =
      Paper1Revision24.diagonalGaussianLaw n v := by
  induction n generalizing v with
  | zero =>
      rw [Measure.pi_of_empty _ (fun i => Fin.elim0 i)]
      rw [Measure.map_dirac' (vectorRecordEquiv 0).measurable]
      have he : vectorRecordEquiv 0 (fun i => Fin.elim0 i) = () := by change (_ : Unit) = (); exact Subsingleton.elim _ _
      rw [he]
      rfl
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let g := (MeasurableEquiv.refl ℝ).prodCongr (vectorRecordEquiv n)
      change (Measure.pi (fun i : Fin (n + 1) => gaussianReal 0 (v i))).map
        (g ∘ e) = _
      rw [← Measure.map_map g.measurable e.measurable,
        (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => gaussianReal 0 (v i)) 0).map_eq]
      change ((gaussianReal 0 (v 0)).prod
        (Measure.pi (fun i : Fin n => gaussianReal 0 (v ((0 : Fin (n + 1)).succAbove i))))).map
        (Prod.map id (vectorRecordEquiv n)) = _
      rw [← Measure.map_prod_map _ _ measurable_id (vectorRecordEquiv n).measurable, Measure.map_id]
      have hv : (fun i : Fin n => gaussianReal 0 (v ((0 : Fin (n + 1)).succAbove i))) =
          (fun i : Fin n => gaussianReal 0 (v (i.val + 1))) := by
        ext i : 1
        rw [Fin.succAbove_zero]
        rfl
      rw [hv, ih (fun i => v (i + 1))]
      rfl

/-- The actual centered diagonal covariance law has an exact finite-dimensional KL formula. -/
theorem multivariate_diagonal_record_kl (n : ℕ) (v w : ℕ → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hvpos : (Matrix.diagonal fun i : Fin n => (v i : ℝ)).PosSemidef)
    (hwpos : (Matrix.diagonal fun i : Fin n => (w i : ℝ)).PosSemidef) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.diagonal fun i : Fin n => (v i : ℝ)))
      (multivariateGaussian 0 (Matrix.diagonal fun i : Fin n => (w i : ℝ))) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (((v i : ℝ) / w i - 1 -
        Real.log ((v i : ℝ) / w i)) / 2) := by
  rw [diagonal_covariance_coordinate_law (fun i : Fin n => v i) hvpos,
    diagonal_covariance_coordinate_law (fun i : Fin n => w i) hwpos]
  change klDiv ((Measure.pi _).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
    ((Measure.pi _).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) = _
  rw [Paper1Revision24.kl_invariant_of_measurable_equiv]
  rw [← Paper1Revision24.kl_invariant_of_measurable_equiv (vectorRecordEquiv n)]
  rw [vector_gaussian_law_to_recursive n v, vector_gaussian_law_to_recursive n w]
  exact Paper1Revision24.diagonal_gaussian_record_kl n v w hv hw

/-- The optimized tail threshold for one observable covariance lag after diagonalization. -/
theorem gaussian_covariance_lag_tail {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : I → Ω → ℝ)
    (hZ : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    (hlaw : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (s : Finset I) (eig : I → ℝ) (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (h₂ : ∑ i ∈ s, (eig i) ^ 2 ≤ a ^ 2)
    (hmax : ∀ i ∈ s, |eig i| ≤ b) :
    P.real {outcome | 4 * a * Real.sqrt x + 4 * b * x ≤
      |∑ i ∈ s, eig i * ((Z i outcome) ^ 2 - 1)|} ≤ 2 * Real.exp (-x) := by
  let t := min (Real.sqrt x / (2 * a)) (1 / (4 * b))
  have hs := Real.sq_sqrt hx.le
  have ht : 0 ≤ t := le_min (by positivity) (by positivity)
  have hta : t * (2 * a) ≤ Real.sqrt x :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have htb : t * (4 * b) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsize (i : I) (hi : i ∈ s) : |2 * (t * eig i)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg ht]
    have hb' := mul_le_mul_of_nonneg_left (hmax i hi) ht
    linarith only [htb, hb']
  refine (independent_normal_quadratic_tail P Z hZ hm hlaw s eig t _ ht hsize).trans ?_
  gcongr
  have hvar := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * t ^ 2 by positivity)
  have hsq := mul_le_mul_of_nonneg_left hta (show 0 ≤ 2 * t * a by positivity)
  have hcontrol : 4 * t ^ 2 * (∑ i ∈ s, (eig i) ^ 2) ≤ 2 * t * a * Real.sqrt x := by
    nlinarith only [hvar, hsq]
  have hprod : 0 ≤ 2 * t * a * Real.sqrt x := by positivity
  have hbonus : 0 ≤ t * (4 * b * x) := by positivity
  rcases min_choice (Real.sqrt x / (2 * a)) (1 / (4 * b)) with hleft | hright
  · have he : t * (2 * a) = Real.sqrt x :=
      (eq_div_iff (by positivity : (2 * a) ≠ 0)).mp hleft
    have hmain := congrArg (fun y : ℝ => y * Real.sqrt x) he
    nlinarith only [hcontrol, hmain, hs, hbonus]
  · have he : t * (4 * b) = 1 :=
      (eq_div_iff (by positivity : (4 * b) ≠ 0)).mp hright
    have hmain := congrArg (fun y : ℝ => y * x) he
    nlinarith only [hcontrol, hmain, hprod]

/-- Simultaneous covariance control uses a union bound even on overlapping lags. -/
theorem finite_lag_failure_probability {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset I)
    (error : I → Ω → ℝ) (threshold : I → ℝ) (bound : ℝ)
    (h : ∀ i ∈ s, P.real {x | threshold i ≤ |error i x|} ≤ bound) :
    P.real (⋃ i ∈ s, {x | threshold i ≤ |error i x|}) ≤ s.card * bound := by
  calc
    _ ≤ ∑ i ∈ s, P.real {x | threshold i ≤ |error i x|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, bound := Finset.sum_le_sum h
    _ = _ := by simp

/-- After transporting to the uniformizing annulus, deform to the inner
circle and bound the actual integral there. -/
theorem circular_annulus_contour_bound (f : ℂ → ℂ) (c : ℂ) (r R M : ℝ)
    (hr : 0 < r) (hR : r ≤ R)
    (hc : ContinuousOn f (Metric.closedBall c R \ Metric.ball c r))
    (hd : ∀ z ∈ Metric.ball c R \ Metric.closedBall c r, DifferentiableAt ℂ f z)
    (hM : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) :
    ‖∮ z in C(c, R), f z‖ ≤ 2 * Real.pi * r * M := by
  have h := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hR
    (s := ∅) Set.countable_empty hc (fun z hz => hd z hz.1)
  rw [h]
  exact circleIntegral.norm_integral_le_of_norm_le_const hr.le hM

/-- Operator-norm perturbations control normalized traces uniformly in record length. -/
theorem normalized_matrix_trace_bound (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace / (n : ℝ)| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hdiag (i : Fin n) : |A i i| ≤ ‖L‖ := by
    let e := EuclideanSpace.basisFun (Fin n) ℝ i
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
    have hI : ⟪e, L e⟫_ℝ = A i i := by
      simp [e, L, Matrix.inner_toEuclideanCLM]
    rw [← hI, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm e (L e)).trans (by simpa only [he, one_mul, mul_one] using L.le_opNorm e)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn']
  apply (div_le_iff₀ hn').2
  unfold Matrix.trace
  calc
    |∑ i, A i i| ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖L‖ := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = _ := by simp [L, mul_comm]

/-- A linear image of an actual centered multivariate Gaussian has the
covariance matrix obtained by congruence. -/
theorem centered_gaussian_linear_covariance_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * S * star A) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hpos : (A * S * star A).PosSemidef := by
    simpa only [← Matrix.star_eq_conjTranspose, star_star] using hS.conjTranspose_mul_mul_same (star A)
  change P.map L = _
  apply IsGaussian.ext
  · change (∫ x, x ∂P.map L) =
      (∫ x, x ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) (A * S * star A))
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
    simp
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hpos]
    change covarianceBilin (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
      (L.adjoint x) (L.adjoint y) = _
    rw [covarianceBilin_multivariateGaussian hS, ← Matrix.inner_toEuclideanCLM,
      L.adjoint_inner_left, ← Matrix.inner_toEuclideanCLM]
    congr 1
    rw [map_mul, map_mul, map_star]
    rfl

/-- A deterministic covariance congruence identifies the actual whitened
law with independent normal coordinates. -/
theorem centered_gaussian_linear_covariance_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (v : ι → ℝ≥0)
    (hD : A * S * star A = Matrix.diagonal (fun i => (v i : ℝ)))
    (hv : (Matrix.diagonal fun i => (v i : ℝ)).PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      (Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2) := by
  rw [centered_gaussian_linear_covariance_map S A hS, hD, diagonal_covariance_coordinate_law v hv]

/-- The one-sided premium is the increment of the actual standard-normal CDF. -/
theorem one_sided_premium_eq_cdf (z s : ℝ) :
    oneSidedPremium z s = cdf (gaussianReal 0 1) (s - z) - cdf (gaussianReal 0 1) (-z) :=
  (normal_cdf_difference (-z) (s - z)).symm

/-- The two-sided premium adds the two actual standard-normal CDF increments. -/
theorem two_sided_premium_eq_cdf (z s : ℝ) :
    twoSidedPremium z s =
      (cdf (gaussianReal 0 1) (s - z) - cdf (gaussianReal 0 1) (-z)) +
      (cdf (gaussianReal 0 1) (-s - z) - cdf (gaussianReal 0 1) (-z)) := by
  rw [twoSidedPremium, one_sided_premium_eq_cdf, one_sided_premium_eq_cdf]

/-- Uniform cutoff control for the one- and two-sided power derivatives.
The two-sided expression is divided by twice the nonzero Gaussian shift. -/
theorem uniform_gaussian_power_derivatives (B : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ z s : ℝ, |z| ≤ B → 0 < s → s < δ →
      |deriv (oneSidedPremium z) s - gaussianPDFReal 0 1 z| < ε ∧
      |deriv (twoSidedPremium z) s / (2 * s) - z * gaussianPDFReal 0 1 z| < ε := by
  let K := Icc (-B - 1) (B + 1)
  have hk : IsCompact K := isCompact_Icc
  have hc : Continuous (deriv standardDensity) := by
    have h : deriv standardDensity = fun x => -x * standardDensity x :=
      funext fun x => (standardDensity_derivative x).deriv
    rw [h]
    exact continuous_id.neg.mul standardDensity_continuous
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    Metric.uniformContinuousOn_iff.1 (hk.uniformContinuousOn_of_continuous
      standardDensity_continuous.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hclose₂⟩ :=
    Metric.uniformContinuousOn_iff.1 (hk.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  let δ := min 1 (min δ₁ δ₂)
  refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ hδ₂), ?_⟩
  intro z s hz hs hsd
  have hz' := abs_le.mp hz
  have hs₁ : s < 1 := hsd.trans_le (min_le_left _ _)
  have hsδ₁ : s < δ₁ := hsd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsδ₂ : s < δ₂ := hsd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbase : -z ∈ K := ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  have hup : s - z ∈ K := ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  constructor
  · rw [(oneSidedPremium_derivative z s).deriv]
    have h := hclose₁ (s - z) hup (-z) hbase (by
      rw [Real.dist_eq]
      have he : s - z - -z = s := by ring
      rw [he, abs_of_pos hs]
      exact hsδ₁)
    rwa [Real.dist_eq, standardDensity_even] at h
  · obtain ⟨u, hu, hmean⟩ := exists_deriv_eq_slope standardDensity
      (show -s - z < s - z by linarith) standardDensity_continuous.continuousOn
      (fun x _ => (standardDensity_derivative x).differentiableAt.differentiableWithinAt)
    have huK : u ∈ K := ⟨by linarith [hu.1, hz'.2], by linarith [hu.2, hz'.1]⟩
    have hdist : dist u (-z) < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb : deriv standardDensity (-z) = z * gaussianPDFReal 0 1 z := by
      rw [(standardDensity_derivative (-z)).deriv, neg_neg, standardDensity_even]
      rfl
    have hden : s - z - (-s - z) = 2 * s := by ring
    rw [hden] at hmean
    rw [(twoSidedPremium_derivative z s).deriv, ← hmean, ← hb]
    simpa only [Real.dist_eq] using hclose₂ u huK (-z) hbase hdist

/-- Simultaneous whitening exists for every pair of positive definite real
covariances. The positive variances are those of the whitened numerator. -/
theorem simultaneous_covariance_whitening {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) (hS : S.PosDef) (hT : T.PosDef) :
    ∃ A : Matrix ι ι ℝ, ∃ v : ι → ℝ≥0, IsUnit A ∧
      (∀ i, v i ≠ 0) ∧ A * S * star A = 1 ∧
      A * T * star A = Matrix.diagonal (fun i => (v i : ℝ)) := by
  let C := CFC.sqrt S
  have hC : C * C = S := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hCs : star C = C := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
  have hu : IsUnit C := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).1
    (by rw [pow_two, hC]; exact hS.isUnit)
  let B : Matrix ι ι ℝ := ↑(hu.unit⁻¹)
  have hB : IsUnit B := (hu.unit⁻¹).isUnit
  have hBC : B * C = 1 := by
    rw [← hu.unit_spec]
    exact hu.unit.inv_mul
  have hCB : C * star B = 1 := by
    rw [← hCs, ← star_mul, hBC, star_one]
  have hBS : B * S * star B = 1 := by
    rw [← hC, ← mul_assoc, hBC, one_mul, hCB]
  let K := B * T * star B
  have hK : K.PosDef := by
    simpa only [← Matrix.star_eq_conjTranspose, star_star] using hT.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hB.star)
  let U := hK.1.eigenvectorUnitary
  let A : Matrix ι ι ℝ := star (U : Matrix ι ι ℝ) * B
  let v (i : ι) : ℝ≥0 := ⟨hK.1.eigenvalues i, (hK.eigenvalues_pos i).le⟩
  have hD : star (U : Matrix ι ι ℝ) * K * (U : Matrix ι ι ℝ) =
      Matrix.diagonal (fun i => (v i : ℝ)) := by
    exact hK.1.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨A, v, ((Unitary.isUnit_coe (U := U)).star.mul hB), ?_, ?_, ?_⟩
  · intro i
    have h := hK.eigenvalues_pos i
    exact (show 0 < v i from h).ne'
  · calc
      A * S * star A = star (U : Matrix ι ι ℝ) * (B * S * star B) * (U : Matrix ι ι ℝ) := by
        simp only [A, star_mul, star_star, mul_assoc]
      _ = 1 := by rw [hBS, mul_one, Unitary.coe_star_mul_self]
  · calc
      A * T * star A = star (U : Matrix ι ι ℝ) * K * (U : Matrix ι ι ℝ) := by
        simp only [A, K, star_mul, star_star, mul_assoc]
      _ = _ := hD

/-- The matrix whitening map takes the two actual multivariate laws to
independent standard and scaled normal coordinates. -/
theorem whitened_gaussian_coordinate_laws {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι ℝ) (hS : S.PosDef) (hT : T.PosDef) :
    ∃ A : Matrix ι ι ℝ, ∃ v : ι → ℝ≥0, IsUnit A ∧
      (∀ i, v i ≠ 0) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
        (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) T).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
        (Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2) := by
  obtain ⟨A, v, hu, hv, hbase, hdiag⟩ := simultaneous_covariance_whitening S T hS hT
  have hp := hT.posSemidef.conjTranspose_mul_mul_same (star A)
  rw [← Matrix.star_eq_conjTranspose, star_star, hdiag] at hp
  refine ⟨A, v, hu, hv, ?_, centered_gaussian_linear_covariance_law T A hT.posSemidef v hdiag hp⟩
  have hOne : Matrix.diagonal (fun _ : ι => ((1 : ℝ≥0) : ℝ)) = 1 := by simp
  exact centered_gaussian_linear_covariance_law S A hS.posSemidef (fun _ => 1)
    (hbase.trans hOne.symm) (by rw [hOne]; exact Matrix.PosSemidef.one)

/-- A unit matrix acts by a measurable equivalence on Euclidean coordinates. -/
noncomputable def matrixUnitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Matrix ι ι ℝ)ˣ) : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι where
  toFun := Matrix.toEuclideanCLM (𝕜 := ℝ) (A : Matrix ι ι ℝ)
  invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) (↑A⁻¹ : Matrix ι ι ℝ)
  left_inv x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (↑A⁻¹ : Matrix ι ι ℝ) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A : Matrix ι ι ℝ)) x = x
    rw [← map_mul, Units.inv_mul, map_one]
    rfl
  right_inv x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (A : Matrix ι ι ℝ) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (↑A⁻¹ : Matrix ι ι ℝ)) x = x
    rw [← map_mul, Units.mul_inv, map_one]
    rfl
  measurable_toFun := ContinuousLinearMap.measurable _
  measurable_invFun := ContinuousLinearMap.measurable _

/-- The original two positive-definite Gaussian records have the exact likelihood formula
given by the positive generalized variances produced by simultaneous whitening. -/
theorem positive_definite_gaussian_record_kl (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) :
    ∃ v : Fin n → ℝ≥0, (∀ i, v i ≠ 0) ∧
      (∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A ∧ A * S * star A = 1 ∧
        A * T * star A = Matrix.diagonal (fun i => (v i : ℝ))) ∧
      klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
        (multivariateGaussian 0 S) =
        ∑ i, ENNReal.ofReal (((v i : ℝ) - 1 - Real.log (v i)) / 2) := by
  obtain ⟨A, v, hA, hv, hbase, hdiag⟩ := simultaneous_covariance_whitening S T hS hT
  refine ⟨v, hv, ⟨A, hA, hbase, hdiag⟩, ?_⟩
  let v' (i : ℕ) : ℝ≥0 := if h : i < n then v ⟨i, h⟩ else 1
  have hv' (i : ℕ) : v' i ≠ 0 := by
    simp only [v']
    split
    · exact hv _
    · norm_num
  have hco (i : Fin n) : v' i = v i := by simp [v', i.isLt]
  have hpos := hT.posSemidef.conjTranspose_mul_mul_same (star A)
  rw [← Matrix.star_eq_conjTranspose, star_star, hdiag] at hpos
  let e := matrixUnitEquiv hA.unit
  rw [← Paper1Revision24.kl_invariant_of_measurable_equiv e]
  have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hA.unit : Matrix (Fin n) (Fin n) ℝ) : _ → _) = _
    rw [hA.unit_spec]
  rw [he, centered_gaussian_linear_covariance_map T A hT.posSemidef,
    centered_gaussian_linear_covariance_map S A hS.posSemidef, hbase, hdiag]
  have hf : (Matrix.diagonal (fun _ : Fin n => ((1 : ℝ≥0) : ℝ))) = 1 := by simp
  have hdiag' : (Matrix.diagonal fun i : Fin n => (v' i : ℝ)) =
      Matrix.diagonal (fun i => (v i : ℝ)) := by simp only [hco]
  rw [← hf, ← hdiag', multivariate_diagonal_record_kl n v' (fun _ => 1) hv'
    (by intro i; norm_num) (hdiag'.symm ▸ hpos) (hf.symm ▸ Matrix.PosSemidef.one)]
  simp only [NNReal.coe_one, div_one]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [hco]

/-- Uniform Fourier approximation on the circle lifts the finite-mode trace
limit to any continuous symbol once the two error maps are uniformly stable. -/
theorem continuous_circle_trace_limit {period : ℝ} [Fact (0 < period)]
    (trace : ℕ → C(AddCircle period, ℂ) → ℝ)
    (spectralIntegral : C(AddCircle period, ℂ) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (htrace : ∀ n f g, |trace n f - trace n g| ≤ K * ‖f - g‖)
    (hintegral : ∀ f g, |spectralIntegral f - spectralIntegral g| ≤ K * ‖f - g‖)
    (htrig : ∀ f ∈ Submodule.span ℂ (Set.range (@fourier period)),
      Tendsto (fun n => trace n f) atTop (𝓝 (spectralIntegral f)))
    (f : C(AddCircle period, ℂ)) :
    Tendsto (fun n => trace n f) atTop (𝓝 (spectralIntegral f)) := by
  apply normalized_trace_limit_of_uniform_approximation
  intro ε hε
  let modes := Submodule.span ℂ (Set.range (@fourier period))
  have hdense : f ∈ closure (modes : Set C(AddCircle period, ℂ)) := by
    change f ∈ (modes.topologicalClosure : Set C(AddCircle period, ℂ))
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hdist⟩ := (Metric.mem_closure_iff.1 hdense) (ε / (K + 1)) (by positivity)
  have hdist' : ‖f - g‖ ≤ ε / (K + 1) := by
    simpa only [dist_eq_norm, dist_comm f g] using hdist.le
  have hbound : K * ‖f - g‖ ≤ ε := by
    have hpos : 0 < K + 1 := by linarith
    have ha := (le_div_iff₀ hpos).1 hdist'
    nlinarith only [ha, norm_nonneg (f - g)]
  exact ⟨fun n => trace n g, spectralIntegral g, htrig g hg,
    fun n => (htrace n f g).trans hbound, by rw [abs_sub_comm]; exact (hintegral f g).trans hbound⟩

/-- A quadratic form of the actual Gaussian sample has the law of a weighted
sum of independent squares. The covariance may be singular and the weights signed. -/
theorem gaussian_quadratic_diagonal_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) :
    ∃ hW : (CFC.sqrt S * A * CFC.sqrt S).IsHermitian,
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
        (fun y : EuclideanSpace ℝ ι => y ⬝ᵥ A *ᵥ y)) =
        (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
          (fun z : ι → ℝ => ∑ i, hW.eigenvalues i * (z i) ^ 2) := by
  let C := CFC.sqrt S
  have hC : C * C = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hCs : star C = C := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
  have hAs : star A = A := hA
  let W := C * A * C
  have hW : W.IsHermitian := by
    change star (C * A * C) = C * A * C
    rw [star_mul, star_mul, hCs, hAs, mul_assoc]
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  let B := C * U
  have hWW : star U * W * U = Matrix.diagonal hW.eigenvalues :=
    hW.conjStarAlgAut_star_eigenvectorUnitary
  have hBS : B * 1 * star B = S := by
    simp only [B, mul_one, star_mul, hCs]
    calc
      _ = C * (U * star U) * C := by simp only [mul_assoc]
      _ = S := by
        change C * ((hW.eigenvectorUnitary : Matrix ι ι ℝ) *
          star (hW.eigenvectorUnitary : Matrix ι ι ℝ)) * C = S
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one, hC]
  have hBA : star B * A * B = Matrix.diagonal hW.eigenvalues := by
    rw [← hWW]
    simp only [B, W, star_mul, hCs, mul_assoc]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map L =
      multivariateGaussian 0 S := by
    change (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) B) = _
    rw [← multivariateGaussian_zero_one, centered_gaussian_linear_covariance_map _ B
      Matrix.PosSemidef.one, hBS]
  have hpoint (z : EuclideanSpace ℝ ι) :
      (L z) ⬝ᵥ A *ᵥ (L z) = ∑ i, hW.eigenvalues i * (z i) ^ 2 := by
    rw [← Matrix.inner_toEuclideanCLM, ← L.adjoint_inner_right]
    have hclm : L.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A (L z)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (star B * A * B) z := by
      rw [map_mul, map_mul, map_star]
      rfl
    rw [hclm, hBA, Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    change z i * (hW.eigenvalues i * z i) = _
    ring
  refine ⟨hW, ?_⟩
  rw [← hmap, ← map_pi_eq_stdGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact hpoint (WithLp.toLp 2 z)

/-- The actual finite Gaussian quadratic form concentrates about its
covariance trace, using spectral bounds for the whitened quadratic matrix. -/
theorem actual_gaussian_quadratic_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian)
    (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (h₂ : ∀ hW : (CFC.sqrt S * A * CFC.sqrt S).IsHermitian, ∑ i, (hW.eigenvalues i) ^ 2 ≤ a ^ 2)
    (hmax : ∀ (hW : (CFC.sqrt S * A * CFC.sqrt S).IsHermitian) i, |hW.eigenvalues i| ≤ b) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {y : EuclideanSpace ℝ ι | 4 * a * Real.sqrt x + 4 * b * x ≤
        |(y ⬝ᵥ A *ᵥ y) - (S * A).trace|} ≤ 2 * Real.exp (-x) := by
  obtain ⟨hW, hlaw⟩ := gaussian_quadratic_diagonal_law S A hS hA
  let C := CFC.sqrt S
  have hC : C * C = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hcenter : (S * A).trace = ∑ i, hW.eigenvalues i := by
    calc
      (S * A).trace = (C * A * C).trace := by
        rw [Matrix.trace_mul_comm (C * A) C, ← Matrix.mul_assoc, hC]
      _ = _ := hW.trace_eq_sum_eigenvalues
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let q (y : EuclideanSpace ℝ ι) : ℝ := y ⬝ᵥ A *ᵥ y
  let r (z : ι → ℝ) := ∑ i, hW.eigenvalues i * (z i) ^ 2
  let E := {v : ℝ | 4 * a * Real.sqrt x + 4 * b * x ≤ |v - (S * A).trace|}
  have hq : Measurable q := by unfold q dotProduct Matrix.mulVec; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hE : MeasurableSet E := by unfold E; exact measurableSet_le measurable_const (by fun_prop)
  change μ.real (q ⁻¹' E) ≤ _
  rw [← map_measureReal_apply hq hE, hlaw,
    map_measureReal_apply hr hE]
  have hpre : r ⁻¹' E = {z : ι → ℝ | 4 * a * Real.sqrt x + 4 * b * x ≤
      |∑ i, hW.eigenvalues i * ((z i) ^ 2 - 1)|} := by
    ext z
    change (4 * a * Real.sqrt x + 4 * b * x ≤ |r z - (S * A).trace|) ↔ _
    rw [hcenter, show r z - (∑ i, hW.eigenvalues i) =
      ∑ i, hW.eigenvalues i * ((z i) ^ 2 - 1) by
        unfold r
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring]
    rfl
  rw [hpre]
  exact gaussian_covariance_lag_tail ν (fun i z => z i)
    (iIndepFun_pi (X := fun _ => id) (by fun_prop))
    (fun _ => by fun_prop)
    (fun i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq)
    Finset.univ hW.eigenvalues a b x ha hb hx (h₂ hW) (fun i _ => hmax hW i)

def lagStart {n h : ℕ} (i : Fin (n - h)) : Fin n := ⟨i, by omega⟩

def lagEnd {n h : ℕ} (i : Fin (n - h)) : Fin n := ⟨i.val + h, by omega⟩

/-- Symmetric matrix for the actual sample average of lagged products. -/
noncomputable def sampleLagMatrix (n h : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin (n - h),
    (Matrix.single (lagStart i) (lagEnd i) (1 / (2 * ((n - h : ℕ) : ℝ))) +
      Matrix.single (lagEnd i) (lagStart i) (1 / (2 * ((n - h : ℕ) : ℝ))))

theorem sample_lag_matrix_hermitian (n h : ℕ) : (sampleLagMatrix n h).IsHermitian := by
  change star (sampleLagMatrix n h) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold sampleLagMatrix
  simp only [Matrix.transpose_sum, Matrix.transpose_add, Matrix.transpose_single]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

/-- The observed lagged product estimator is the quadratic form of the lag matrix. -/
theorem sample_lag_matrix_evaluation (n h : ℕ) (hh : h < n) (y : Fin n → ℝ) :
    y ⬝ᵥ sampleLagMatrix n h *ᵥ y =
      (∑ i : Fin (n - h), y (lagStart i) * y (lagEnd i)) / ((n - h : ℕ) : ℝ) := by
  unfold sampleLagMatrix
  rw [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.single_mulVec_eq, dotProduct_smul,
    dotProduct_single_one, smul_eq_mul]
  have hn : 0 < ((n - h : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hh
  field_simp
  ring

/-- The covariance trace used in the Gaussian tail equals the population
covariance for a stationary lag. -/
theorem sample_lag_covariance_trace (n h : ℕ) (hh : h < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : ℝ)
    (hd : ∀ i : Fin (n - h), S (lagStart i) (lagEnd i) = d ∧ S (lagEnd i) (lagStart i) = d) :
    (S * sampleLagMatrix n h).trace = d := by
  unfold sampleLagMatrix
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp_rw [mul_add, Matrix.trace_add, Matrix.trace_mul_single]
  have hn : 0 < ((n - h : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hh
  simp only [(hd _).1, (hd _).2, op_smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Concentration for the actual observed return-covariance estimator under
the Gaussian record model, with the whitened spectral bounds made explicit. -/
theorem observed_gaussian_lag_covariance_tail (n h : ℕ) (hh : h < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (d a b x : ℝ)
    (hd : ∀ i : Fin (n - h), S (lagStart i) (lagEnd i) = d ∧ S (lagEnd i) (lagStart i) = d)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (h₂ : ∀ H : (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian,
      ∑ i, (H.eigenvalues i) ^ 2 ≤ a ^ 2)
    (hmax : ∀ (H : (CFC.sqrt S * sampleLagMatrix n h * CFC.sqrt S).IsHermitian) i,
      |H.eigenvalues i| ≤ b) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
      {y : EuclideanSpace ℝ (Fin n) | 4 * a * Real.sqrt x + 4 * b * x ≤
        |(∑ i : Fin (n - h), y (lagStart i) * y (lagEnd i)) /
          ((n - h : ℕ) : ℝ) - d|} ≤ 2 * Real.exp (-x) := by
  have ht := actual_gaussian_quadratic_tail S (sampleLagMatrix n h) hS
    (sample_lag_matrix_hermitian n h) a b x ha hb hx h₂ hmax
  simpa only [sample_lag_matrix_evaluation n h hh, sample_lag_covariance_trace n h hh S d hd]
    using ht

end Paper1Revision25
