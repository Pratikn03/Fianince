import PublicationRevision41k

/-!
# Paper 1: exponential concentration of Gaussian quadratic forms (replacing Chebyshev in Theorem 6.2)

Revision 40 bounds the least-squares fluctuations of one passive record by Chebyshev's inequality, which gives the
confidence factor `β^{-1}` in the record length of Theorems 6.2 and 7.1(ii). The paper (after Theorem 6.2): "Gaussian
concentration for quadratic forms (Hanson–Wright) would replace it by a power of `log(1/β)`." This file proves the
concentration inequality that is needed, from scratch:

* `chi_integral`: `E exp(c(Z² − 1)) = e^{-c}/√(1 − 2c)` for `Z ~ N(0, 1)`, `c < 1/2` (the chi-square MGF);
* `chiFactor_le`: `e^{-c}/√(1 − 2c) ≤ e^{4c²}` for `|c| ≤ 1/4`;
* `weighted_chi_upper_tail`: Chernoff for `Σ λ_i (Z_i² − 1)` with independent standard normal `Z_i`:
  `P(Σ λ_i(Z_i² − 1) ≥ u) ≤ exp(−t u + 4t² Σ λ_i²)` whenever `|t λ_i| ≤ 1/4`;
* `gaussian_quadratic_tail`: for `y ~ N(0, S)`, `‖S‖ ≤ K`, symmetric `A` and any `F > 0` with `K² ‖A‖_F² ≤ F²`,
  `P(|yᵀAy − tr(SA)| ≥ F(1 + 4ℓ)) ≤ 2e^{-ℓ}` for every `ℓ`.

The last bound is a sub-exponential (Bernstein-type) tail at the Frobenius scale; it is weaker than Hanson–Wright
(which separates the Frobenius and operator scales) but suffices for a polylogarithmic confidence factor.
The diagonalisation `yᵀAy ∼ Σ λ_i Z_i²` is `Paper1Revision25.gaussian_quadratic_diagonal_law`, and
`Σ λ_i² ≤ ‖S‖² ‖A‖_F²` is `Paper1Revision40a.whitened_energy_le`.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal Matrix MatrixOrder

namespace Paper1Revision48

/-- The chi-square factor `E exp(c(Z² − 1)) = e^{-c}/√(1 − 2c)`. -/
noncomputable def chiFactor (c : ℝ) : ℝ := Real.exp (-c) / Real.sqrt (1 - 2 * c)

theorem chiFactor_nonneg (c : ℝ) : 0 ≤ chiFactor c :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem chi_integrand_eq (c x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (c * (x ^ 2 - 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c) * Real.exp (-(1 / 2 - c) * x ^ 2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem chi_integrable (c : ℝ) (hc : c < 1 / 2) :
    Integrable (fun x => Real.exp (c * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have e : (fun x => (gaussianPDF 0 1 x).toReal • Real.exp (c * (x ^ 2 - 1))) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c) * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x; rw [toReal_gaussianPDF, smul_eq_mul, chi_integrand_eq]
  rw [e]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- **The chi-square moment generating function.** -/
theorem chi_integral (c : ℝ) (hc : c < 1 / 2) :
    ∫ x, Real.exp (c * (x ^ 2 - 1)) ∂(gaussianReal 0 1) = chiFactor c := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, chi_integrand_eq]
  rw [integral_const_mul, integral_gaussian]
  unfold chiFactor
  have h1 : 0 < 1 / 2 - c := by linarith
  have h2 : 0 < 1 - 2 * c := by linarith
  have hs : Real.sqrt (Real.pi / (1 / 2 - c)) = Real.sqrt (2 * Real.pi) / Real.sqrt (1 - 2 * c) := by
    rw [show Real.pi / (1 / 2 - c) = (2 * Real.pi) / (1 - 2 * c) by field_simp]
    exact Real.sqrt_div (by positivity) _
  rw [hs]
  have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < Real.sqrt (1 - 2 * c) := Real.sqrt_pos.2 h2
  field_simp

/-- **The chi-square factor is sub-Gaussian near zero**: `e^{-c}/√(1 − 2c) ≤ e^{4c²}` for `|c| ≤ 1/4`. -/
theorem chiFactor_le (c : ℝ) (hc : |c| ≤ 1 / 4) : chiFactor c ≤ Real.exp (4 * c ^ 2) := by
  have hc' := abs_le.1 hc
  have h2 : 0 < 1 - 2 * c := by linarith
  have h2c : |2 * c| ≤ 1 / 2 := by rw [abs_mul, abs_two]; linarith
  have hx : |2 * c| < 1 := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlog
  have hden : 1 / 2 ≤ 1 - |2 * c| := by linarith
  have hrhs : |2 * c| ^ (1 + 1) / (1 - |2 * c|) ≤ 8 * c ^ 2 := by
    have e : |2 * c| ^ (1 + 1) = 4 * c ^ 2 := by rw [show (1 + 1 : ℕ) = 2 from rfl, sq_abs]; ring
    rw [e]
    calc 4 * c ^ 2 / (1 - |2 * c|) ≤ 4 * c ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 8 * c ^ 2 := by ring
  have hlow : -2 * c - 8 * c ^ 2 ≤ Real.log (1 - 2 * c) := by
    have := (abs_le.1 (hlog.trans hrhs)).1
    linarith
  unfold chiFactor
  have hsq : Real.sqrt (1 - 2 * c) = Real.exp (Real.log (1 - 2 * c) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2]; ring_nf
  rw [hsq, ← Real.exp_sub, Real.exp_le_exp]
  linarith

/-- **Chernoff bound for a weighted centred chi-square sum.** -/
theorem weighted_chi_upper_tail {ι : Type*} [Fintype ι] (lam : ι → ℝ) (t u : ℝ) (ht : 0 ≤ t)
    (hlam : ∀ i, |t * lam i| ≤ 1 / 4) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real {z | u ≤ ∑ i, lam i * ((z i) ^ 2 - 1)} ≤
      Real.exp (-t * u + 4 * t ^ 2 * ∑ i, lam i ^ 2) := by
  set ν := Measure.pi (fun _ : ι => gaussianReal 0 1) with hν
  set X := fun z : ι → ℝ => ∑ i, lam i * ((z i) ^ 2 - 1) with hX
  have hc : ∀ i, t * lam i < 1 / 2 := fun i => by have := (abs_le.1 (hlam i)).2; linarith
  have hprod : (fun z => Real.exp (t * X z)) =
      fun z : ι → ℝ => ∏ i, (fun (i : ι) (x : ℝ) => Real.exp (t * lam i * (x ^ 2 - 1))) i (z i) := by
    funext z
    simp only [hX]
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun i _ => by ring_nf
  have hint : Integrable (fun z => Real.exp (t * X z)) ν := by
    rw [hprod]
    exact Integrable.fintype_prod (f := fun (i : ι) (x : ℝ) => Real.exp (t * lam i * (x ^ 2 - 1)))
      (fun i => chi_integrable _ (hc i))
  have hmgf : mgf X ν t = ∏ i, chiFactor (t * lam i) := by
    unfold mgf
    rw [hprod, integral_fintype_prod_eq_prod (f := fun (i : ι) (x : ℝ) => Real.exp (t * lam i * (x ^ 2 - 1)))]
    exact prod_congr rfl fun i _ => chi_integral _ (hc i)
  have hch := measure_ge_le_exp_mul_mgf (μ := ν) (X := X) u ht hint
  rw [hmgf] at hch
  refine hch.trans ?_
  have hb : ∏ i, chiFactor (t * lam i) ≤ ∏ i, Real.exp (4 * (t * lam i) ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ => chiFactor_nonneg _) (fun i _ => chiFactor_le _ (hlam i))
  rw [← Real.exp_sum] at hb
  calc Real.exp (-t * u) * ∏ i, chiFactor (t * lam i)
      ≤ Real.exp (-t * u) * Real.exp (∑ i, 4 * (t * lam i) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (-t * u + 4 * t ^ 2 * ∑ i, lam i ^ 2) := by
        rw [← Real.exp_add, mul_sum]
        congr 1
        congr 1
        exact sum_congr rfl fun i _ => by ring

section Quadratic

open scoped Matrix.Norms.L2Operator

/-- **Exponential tail of a centred Gaussian quadratic form.** For `y ~ N(0, S)` with `‖S‖ ≤ K`, a symmetric `A`
and any `F > 0` with `K² ‖A‖_F² ≤ F²`, for every real `ℓ` (only `ℓ ≥ 0` is informative)
`P(|yᵀAy − tr(SA)| ≥ F(1 + 4ℓ)) ≤ 2 e^{-ℓ}`. -/
theorem gaussian_quadratic_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) (K F ℓ : ℝ) (hK : ‖S‖ ≤ K)
    (hF : 0 < F) (hKF : K ^ 2 * Paper1Revision40a.frobSq A ≤ F ^ 2) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {y | F * (1 + 4 * ℓ) ≤ |y ⬝ᵥ A *ᵥ y - (S * A).trace|} ≤ 2 * Real.exp (-ℓ) := by
  obtain ⟨hW, hlaw⟩ := Paper1Revision25.gaussian_quadratic_diagonal_law S A hS hA
  set lam := hW.eigenvalues with hlamdef
  have hE : ∑ i, lam i ^ 2 ≤ F ^ 2 := (Paper1Revision40a.whitened_energy_le S A hS K hK hW).trans hKF
  set C := CFC.sqrt S with hCdef
  have hC : C * C = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hcenter : (S * A).trace = ∑ i, lam i := by
    calc (S * A).trace = (C * A * C).trace := by
          rw [Matrix.trace_mul_comm (C * A) C, ← Matrix.mul_assoc, hC]
      _ = _ := hW.trace_eq_sum_eigenvalues
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  set ν := Measure.pi (fun _ : ι => gaussianReal 0 1) with hν
  set q : EuclideanSpace ℝ ι → ℝ := fun y => y ⬝ᵥ A *ᵥ y with hqdef
  set r : (ι → ℝ) → ℝ := fun z => ∑ i, lam i * (z i) ^ 2 with hrdef
  have hq : Measurable q := by rw [hqdef]; unfold dotProduct Matrix.mulVec; fun_prop
  have hr : Measurable r := by rw [hrdef]; fun_prop
  set B : Set ℝ := {v | F * (1 + 4 * ℓ) ≤ |v - (S * A).trace|} with hBdef
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have hlaw' : μ.map q = ν.map r := hlaw
  have hstep : μ.real {y | F * (1 + 4 * ℓ) ≤ |y ⬝ᵥ A *ᵥ y - (S * A).trace|} = ν.real (r ⁻¹' B) := by
    have e1 : {y : EuclideanSpace ℝ ι | F * (1 + 4 * ℓ) ≤ |y ⬝ᵥ A *ᵥ y - (S * A).trace|} = q ⁻¹' B := rfl
    rw [e1, measureReal_def, measureReal_def, ← Measure.map_apply hq hB, hlaw', Measure.map_apply hr hB]
  rw [hstep]
  -- the eigenvalues are at most `F` in absolute value
  have hlamF : ∀ i, |lam i| ≤ F := by
    intro i
    have h1 : lam i ^ 2 ≤ ∑ j, lam j ^ 2 := single_le_sum (fun j _ => sq_nonneg (lam j)) (mem_univ i)
    exact abs_le_of_sq_le_sq' (h1.trans hE) hF.le |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
  set t : ℝ := 1 / (4 * F) with htdef
  have ht : 0 ≤ t := by positivity
  have htlam : ∀ i, |t * lam i| ≤ 1 / 4 := by
    intro i
    rw [abs_mul, abs_of_nonneg ht, htdef]
    calc 1 / (4 * F) * |lam i| ≤ 1 / (4 * F) * F := mul_le_mul_of_nonneg_left (hlamF i) (by positivity)
      _ = 1 / 4 := by field_simp
  have htlam' : ∀ i, |t * (-lam i)| ≤ 1 / 4 := by
    intro i; rw [mul_neg, abs_neg]; exact htlam i
  set u := F * (1 + 4 * ℓ) with hudef
  have hexp : Real.exp (-t * u + 4 * t ^ 2 * ∑ i, lam i ^ 2) ≤ Real.exp (-ℓ) := by
    apply Real.exp_le_exp.2
    have h1 : 4 * t ^ 2 * ∑ i, lam i ^ 2 ≤ 4 * t ^ 2 * F ^ 2 := mul_le_mul_of_nonneg_left hE (by positivity)
    have h2 : 4 * t ^ 2 * F ^ 2 = 1 / 4 := by rw [htdef]; field_simp
    have h3 : -t * u = -(1 / 4) - ℓ := by rw [htdef, hudef]; field_simp; ring
    linarith
  have hexp' : Real.exp (-t * u + 4 * t ^ 2 * ∑ i, (-lam i) ^ 2) ≤ Real.exp (-ℓ) := by
    simpa only [neg_sq] using hexp
  have hup := weighted_chi_upper_tail lam t u ht htlam
  have hdown := weighted_chi_upper_tail (fun i => -lam i) t u ht htlam'
  have hsub : r ⁻¹' B ⊆ {z | u ≤ ∑ i, lam i * ((z i) ^ 2 - 1)} ∪
      {z | u ≤ ∑ i, (fun i => -lam i) i * ((z i) ^ 2 - 1)} := by
    intro z hz
    simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq] at hz
    have hX : r z - (S * A).trace = ∑ i, lam i * ((z i) ^ 2 - 1) := by
      rw [hcenter, hrdef, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hX' : -(r z - (S * A).trace) = ∑ i, (fun i => -lam i) i * ((z i) ^ 2 - 1) := by
      rw [hX, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rcases le_total 0 (r z - (S * A).trace) with h | h
    · left
      simp only [Set.mem_ofPred_eq]
      rw [← hX]; rw [abs_of_nonneg h] at hz; exact hz
    · right
      simp only [Set.mem_ofPred_eq]
      rw [← hX']; rw [abs_of_nonpos h] at hz; exact hz
  calc ν.real (r ⁻¹' B) ≤ ν.real ({z | u ≤ ∑ i, lam i * ((z i) ^ 2 - 1)} ∪
        {z | u ≤ ∑ i, (fun i => -lam i) i * ((z i) ^ 2 - 1)}) := measureReal_mono hsub
    _ ≤ ν.real {z | u ≤ ∑ i, lam i * ((z i) ^ 2 - 1)} +
        ν.real {z | u ≤ ∑ i, (fun i => -lam i) i * ((z i) ^ 2 - 1)} := measureReal_union_le _ _
    _ ≤ Real.exp (-ℓ) + Real.exp (-ℓ) := add_le_add (hup.trans hexp) (hdown.trans hexp')
    _ = 2 * Real.exp (-ℓ) := by ring

end Quadratic

end Paper1Revision48
