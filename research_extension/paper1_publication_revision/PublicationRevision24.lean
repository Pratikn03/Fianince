import CurrentProofs.ProductInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace Paper1Revision24

/-- Relative entropy of two actual centered Gaussian probability measures. -/
theorem centered_gaussian_variance_kl (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    klDiv (gaussianReal 0 v) (gaussianReal 0 w) =
      ENNReal.ofReal (((v : ℝ) / w - 1 - Real.log ((v : ℝ) / w)) / 2) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hwR : 0 < (w : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hw
  let c : ℝ := (Real.log (w : ℝ) - Real.log (v : ℝ)) / 2
  let d : ℝ := (1 / (w : ℝ) - 1 / (v : ℝ)) / 2
  have hdensity (x : ℝ) :
      Real.log (gaussianPDFReal 0 v x / gaussianPDFReal 0 w x) = c + d * x ^ 2 := by
    have hpv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
    have hpw : 0 < 2 * Real.pi * (w : ℝ) := by positivity
    have hcv : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
    have hcw : (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ ≠ 0 := by positivity
    rw [Real.log_div (gaussianPDFReal_pos 0 v x hv).ne'
      (gaussianPDFReal_pos 0 w x hw).ne']
    unfold gaussianPDFReal
    rw [Real.log_mul hcv (Real.exp_ne_zero _), Real.log_mul hcw (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
      Real.log_sqrt hpv.le, Real.log_sqrt hpw.le,
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hvR.ne',
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hwR.ne']
    dsimp only [c, d]
    field_simp
    ring
  have hvAc := gaussianReal_absolutelyContinuous 0 hv
  have hwAc := gaussianReal_absolutelyContinuous 0 hw
  have hac := hvAc.trans (gaussianReal_absolutelyContinuous' 0 hw)
  have hllr : llr (gaussianReal 0 v) (gaussianReal 0 w) =ᵐ[gaussianReal 0 v]
      fun x => c + d * x ^ 2 := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div hvAc hwAc),
      hvAc.ae_le (rnDeriv_gaussianReal 0 v), hvAc.ae_le (rnDeriv_gaussianReal 0 w)]
      with x hx hxv hxw
    unfold llr
    rw [hx, hxv, hxw, ENNReal.toReal_div]
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    exact hdensity x
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hvint : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  have hi := (integrable_const c).add (hsq.const_mul d)
  rw [klDiv_of_ac_of_integrable hac (hi.congr hllr.symm), integral_congr_ae hllr]
  rw [integral_add (integrable_const _) (hsq.const_mul _), integral_const,
    integral_const_mul, hvint]
  simp only [probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]
  congr 1
  dsimp only [c, d]
  rw [Real.log_div hvR.ne' hwR.ne']
  field_simp
  ring

/-- A finite weighted covariance inversion error with a deterministic truncation remainder. -/
theorem weighted_record_error {I : Type*} (s : Finset I) (w truth estimate : I → ℝ)
    (residual e b : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i ∈ s, |estimate i - truth i| ≤ e) (hb : |residual| ≤ b) :
    |(∑ i ∈ s, w i * (estimate i - truth i)) + residual| ≤ (∑ i ∈ s, w i) * e + b := by
  calc
    _ ≤ |∑ i ∈ s, w i * (estimate i - truth i)| + |residual| := abs_add_le _ _
    _ ≤ (∑ i ∈ s, |w i * (estimate i - truth i)|) + b :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) hb
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)

/-- Comparison with zero spacing controls every minimizing trader's power premium. -/
theorem best_response_detection_premium (L k d₀ d α : ℝ) (power : ℝ → ℝ)
    (hL : 0 < L) (hk : 0 ≤ k) (h0 : power 0 = α)
    (hbest : L * power d + k * (d₀ - d) ^ 2 ≤ L * power 0 + k * (d₀ - 0) ^ 2) :
    power d - α ≤ 2 * k * d₀ * d / L := by
  apply (le_div_iff₀ hL).2
  rw [h0, sub_zero] at hbest
  nlinarith [mul_nonneg hk (sq_nonneg d)]

/-- A uniform high-stakes slack excludes all responses beyond a given spacing threshold. -/
theorem best_response_spacing_lt (L k d₀ d α ε η : ℝ) (power : ℝ → ℝ)
    (hk : 0 ≤ k) (h0 : power 0 = α)
    (hslack : k * d₀ ^ 2 < L * (1 - η - α))
    (hfar : ε ≤ d → L * (1 - η) ≤ L * power d)
    (hbest : L * power d + k * (d₀ - d) ^ 2 ≤ L * power 0 + k * (d₀ - 0) ^ 2) :
    d < ε := by
  by_contra! h
  rw [h0, sub_zero] at hbest
  linarith [hfar h, mul_nonneg hk (sq_nonneg (d₀ - d))]

/-- Positive monitoring loses after the payoff premium falls strictly below its cost. -/
theorem negative_monitoring_payoff (V cmin C H e : ℝ) (hV : 0 ≤ V)
    (hC : cmin ≤ C) (hH : H ≤ e) (hs : V * e < cmin) :
    V * H - C < 0 := by
  have hp := mul_le_mul_of_nonneg_left hH hV
  linarith

/-- The nonzero Cauchy normalization used in the conformal approximant. -/
theorem conformal_normalization_bound (numerator value main error : ℂ) (M t : ℝ)
    (ht : 0 < t) (hm : ‖main‖ = t) (he : ‖error‖ ≤ t / 2)
    (hv : value = main - error) (hn : ‖numerator‖ ≤ M) :
    value ≠ 0 ∧ ‖numerator / value‖ ≤ 2 * M / t := by
  have hvlow : t / 2 ≤ ‖value‖ := by
    have h := norm_sub_norm_le main error
    rw [hm, ← hv] at h
    linarith
  have hvpos : 0 < ‖value‖ := lt_of_lt_of_le (by positivity) hvlow
  refine ⟨norm_pos_iff.mp hvpos, ?_⟩
  rw [norm_div]
  calc
    _ ≤ ‖numerator‖ / (t / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hvlow
    _ ≤ M / (t / 2) := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- The lag-window factor in normalized Toeplitz traces has a controlled edge error. -/
theorem toeplitz_window_weight_error (n k : ℕ) (hn : 0 < n) :
    |((n - k : ℕ) : ℝ) / (n : ℝ) - 1| ≤ (k : ℝ) / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hk : k ≤ n
  · rw [Nat.cast_sub hk]
    have h : ((n : ℝ) - k) / n - 1 = -(k / (n : ℝ)) := by
      field_simp
      ring
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
  · have hkn : n ≤ k := by omega
    simp only [Nat.sub_eq_zero_of_le hkn, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one]
    apply (le_div_iff₀ hn').2
    rw [one_mul]
    exact_mod_cast hkn

/-- Number of pairs on a nonnegative offset diagonal of the finite section. -/
theorem toeplitz_offset_count (n k : ℕ) :
    ((Finset.range n).filter fun i => i + k < n).card = n - k := by
  have h : (Finset.range n).filter (fun i => i + k < n) = Finset.range (n - k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Finite-band normalized traces converge once the diagonal counts are inserted. -/
theorem toeplitz_finite_band_error (n m : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    |(∑ k ∈ Finset.range m, (((n - k : ℕ) : ℝ) / (n : ℝ)) * a k) -
        ∑ k ∈ Finset.range m, a k| ≤ (∑ k ∈ Finset.range m, (k : ℝ) * |a k|) / n := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  calc
    _ ≤ ∑ k ∈ Finset.range m, |(((n - k : ℕ) : ℝ) / (n : ℝ)) * a k - a k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      have h : (((n - k : ℕ) : ℝ) / (n : ℝ)) * a k - a k =
          ((((n - k : ℕ) : ℝ) / (n : ℝ)) - 1) * a k := by ring
      rw [h, abs_mul, mul_comm (k : ℝ), mul_div_assoc]
      calc
        _ ≤ ((k : ℝ) / (n : ℝ)) * |a k| :=
          mul_le_mul_of_nonneg_right (toeplitz_window_weight_error n k hn) (abs_nonneg _)
        _ = _ := by ring

/-- The log remainder controlling a signed Gaussian quadratic form's MGF. -/
theorem gaussian_quadratic_mgf_remainder (u : ℝ) (hu : |u| ≤ 1 / 2) :
    -u - Real.log (1 - u) ≤ 2 * u ^ 2 := by
  have hlu := (abs_le.mp hu).1
  have hru := (abs_le.mp hu).2
  have ht : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog ht.le
  have hcancel : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ ht.ne'
  rw [sub_mul, hcancel] at hmul
  have hmargin := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by linarith) (sq_nonneg u)
  have hbound : -u - Real.log (1 - u) ≤ u ^ 2 / (1 - u) := by
    apply (le_div_iff₀ ht).2
    nlinarith only [hmul]
  exact hbound.trans ((div_le_iff₀ ht).2 (by nlinarith only [hmargin]))

/-- Exponential moment of the centered square of an actual standard normal. -/
theorem gaussian_centered_square_mgf (s : ℝ) (hs : s < 1 / 2) :
    (∫ x : ℝ, Real.exp (s * (x ^ 2 - 1)) ∂gaussianReal 0 1) =
      Real.exp (-s) / Real.sqrt (1 - 2 * s) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hp : 0 < 1 / 2 - s := by linarith
  have hz : 0 < 1 - 2 * s := by linarith
  have heq (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (s * (x ^ 2 - 1)) =
      (Real.exp (-s) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(1 / 2 - s) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    have h : -x ^ 2 / 2 + s * (x ^ 2 - 1) = -s + -(1 / 2 - s) * x ^ 2 := by ring
    rw [h, Real.exp_add]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussian]
  have hfun : Real.pi / (1 / 2 - s) = (2 * Real.pi) / (1 - 2 * s) := by
    field_simp
  rw [hfun, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
  have hpπ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hpz : Real.sqrt (1 - 2 * s) ≠ 0 := by positivity
  field_simp

/-- The payoff conclusion holds for every positive monitoring level on a common tail. -/
theorem uniform_monitoring_eventually_negative {A : Type*}
    (V cmin K ε : ℝ) (cost : A → ℝ) (spacing : ℕ → A → ℝ)
    (premium : ℕ → A → ℝ) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hsmall : V * (K * ε) < cmin)
    (hcost : ∀ a, cmin ≤ cost a)
    (hpremium : ∀ n a, premium n a ≤ K * spacing n a)
    (hspacing : ∀ᶠ n in atTop, ∀ a, spacing n a ≤ ε) :
    ∀ᶠ n in atTop, ∀ a, V * premium n a - cost a < 0 := by
  filter_upwards [hspacing] with n h a
  exact negative_monitoring_payoff V cmin (cost a) (premium n a) (K * ε) hV (hcost a)
    ((hpremium n a).trans (mul_le_mul_of_nonneg_left (h a) hK)) hsmall

/-- Exact count of admissible starting indices for a path with attained extrema. -/
theorem toeplitz_path_count {I : Type*} (offset : I → ℤ) (lo hi n : ℤ)
    (hlo : ∃ i, offset i = lo) (hhi : ∃ i, offset i = hi)
    (hbound : ∀ i, lo ≤ offset i ∧ offset i ≤ hi) :
    (Finset.Ico (-lo) (n - hi)).card = (n - (hi - lo)).toNat ∧
      ∀ u : ℤ, u ∈ Finset.Ico (-lo) (n - hi) ↔ ∀ i, 0 ≤ u + offset i ∧ u + offset i < n := by
  constructor
  · rw [Int.card_Ico]
    congr 1
    ring
  · intro u
    simp only [Finset.mem_Ico]
    constructor
    · intro h i
      have hi' := hbound i
      omega
    · intro h
      obtain ⟨i, hi⟩ := hlo
      obtain ⟨j, hj⟩ := hhi
      have hleft := (h i).1
      have hright := (h j).2
      omega

/-- Saturation of power beyond each fixed distance forces uniform crowding. -/
theorem uniform_spacing_eventually_lt {A : Type*}
    (L k d₀ ε η : ℝ) (level : A → ℝ) (spacing : ℕ → A → ℝ)
    (power : ℕ → A → ℝ → ℝ) (hk : 0 ≤ k)
    (hbase : ∀ n a, power n a 0 = level a)
    (hslack : ∀ a, k * d₀ ^ 2 < L * (1 - η - level a))
    (hfar : ∀ᶠ n in atTop, ∀ a d, ε ≤ d → L * (1 - η) ≤ L * power n a d)
    (hbest : ∀ n a,
      L * power n a (spacing n a) + k * (d₀ - spacing n a) ^ 2 ≤
        L * power n a 0 + k * (d₀ - 0) ^ 2) :
    ∀ᶠ n in atTop, ∀ a, spacing n a < ε := by
  filter_upwards [hfar] with n h a
  exact best_response_spacing_lt L k d₀ (spacing n a) (level a) ε η (power n a) hk
    (hbase n a) (hslack a) (h a (spacing n a)) (hbest n a)

/-- Coordinate changes with measurable inverses preserve the actual KL of two laws. -/
theorem kl_invariant_of_measurable_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map e) (Q.map e) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q e.measurable) ?_
  have h := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  have hinv (R : Measure X) : (R.map e).map e.symm = R := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    have he : (e.symm : Y → X) ∘ (e : X → Y) = id := funext e.symm_apply_apply
    rw [he, Measure.map_id]
  simpa only [hinv] using h

/-- An independent common fundamental followed by observation cannot increase KL. -/
theorem common_fundamental_observation_kl_le
    {X F Y : Type*} [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace Y]
    (P Q : Measure X) (R : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (h : klDiv P Q ≠ ∞)
    (observe : X × F → Y) (ho : Measurable observe) :
    klDiv ((P.prod R).map observe) ((Q.prod R).map observe) ≤ klDiv P Q := by
  have hPQ := klDiv_ne_top_iff.mp h
  have hRR := klDiv_ne_top_iff.mp (show klDiv R R ≠ ∞ by simp)
  have heq := CurrentMM.actual_product_kl_additive P Q R R hPQ.1 hRR.1 hPQ.2 hRR.2
  simpa only [heq, klDiv_self, add_zero] using klDiv_map_le (P.prod R) (Q.prod R) ho

/-- Coordinates of a finite Gaussian record in diagonalized form. -/
def GaussianCoordinates : ℕ → Type
  | 0 => Unit
  | n + 1 => ℝ × GaussianCoordinates n

instance gaussianCoordinatesMeasurable (n : ℕ) : MeasurableSpace (GaussianCoordinates n) :=
  match n with
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 =>
      letI := gaussianCoordinatesMeasurable n
      inferInstanceAs (MeasurableSpace (ℝ × GaussianCoordinates n))

noncomputable def diagonalGaussianLaw (n : ℕ) (v : ℕ → ℝ≥0) :
    Measure (GaussianCoordinates n) :=
  match n with
  | 0 => Measure.dirac ()
  | n + 1 => (gaussianReal 0 (v 0)).prod (diagonalGaussianLaw n fun i => v (i + 1))

instance diagonalGaussianLawProbability (n : ℕ) (v : ℕ → ℝ≥0) :
    IsProbabilityMeasure (diagonalGaussianLaw n v) := by
  induction n generalizing v with
  | zero =>
      change IsProbabilityMeasure (Measure.dirac ())
      infer_instance
  | succ n ih =>
      let _ := ih (fun i => v (i + 1))
      change IsProbabilityMeasure ((gaussianReal 0 (v 0)).prod
        (diagonalGaussianLaw n fun i => v (i + 1)))
      infer_instance

/-- Exact KL for arbitrary-length finite independent Gaussian coordinates. -/
theorem diagonal_gaussian_record_kl (n : ℕ) (v w : ℕ → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    klDiv (diagonalGaussianLaw n v) (diagonalGaussianLaw n w) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (((v i : ℝ) / w i - 1 -
        Real.log ((v i : ℝ) / w i)) / 2) := by
  induction n generalizing v w with
  | zero =>
      change klDiv (diagonalGaussianLaw 0 v) (diagonalGaussianLaw 0 v) = _
      rw [klDiv_self]
      simp
  | succ n ih =>
      let v' := fun i => v (i + 1)
      let w' := fun i => w (i + 1)
      have hhead := centered_gaussian_variance_kl (v 0) (w 0) (hv 0) (hw 0)
      have htail := ih v' w' (fun i => hv (i + 1)) (fun i => hw (i + 1))
      have hhead' := klDiv_ne_top_iff.mp (show klDiv (gaussianReal 0 (v 0))
          (gaussianReal 0 (w 0)) ≠ ∞ by rw [hhead]; exact ENNReal.ofReal_ne_top)
      have htail' := klDiv_ne_top_iff.mp (show klDiv (diagonalGaussianLaw n v')
          (diagonalGaussianLaw n w') ≠ ∞ by
        rw [htail]
        exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
      change klDiv ((gaussianReal 0 (v 0)).prod (diagonalGaussianLaw n v'))
        ((gaussianReal 0 (w 0)).prod (diagonalGaussianLaw n w')) = _
      rw [CurrentMM.actual_product_kl_additive _ _ _ _ hhead'.1 htail'.1 hhead'.2 htail'.2,
        hhead, htail, Finset.sum_range_succ']
      simp only [v', w']
      ac_rfl

/-- Convert the exact finite-record divergent sum to a real squared-eigenvalue bound. -/
theorem diagonal_gaussian_record_kl_le {n : ℕ} (v : ℕ → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hclose : ∀ i ∈ Finset.range n, |(v i : ℝ) - 1| ≤ 1 / 2) :
    klDiv (diagonalGaussianLaw n v) (diagonalGaussianLaw n fun _ => 1) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, ((v i : ℝ) - 1) ^ 2) := by
  rw [diagonal_gaussian_record_kl n v (fun _ => 1) hv (by intro i; norm_num)]
  simp only [NNReal.coe_one, div_one]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ((v i : ℝ) - 1))]
  apply Finset.sum_le_sum
  intro i hi
  apply ENNReal.ofReal_le_ofReal
  have h := gaussian_quadratic_mgf_remainder (1 - (v i : ℝ))
    (by simpa only [abs_sub_comm] using hclose i hi)
  have hcore : 1 - (1 - (v i : ℝ)) = (v i : ℝ) := by ring
  rw [hcore] at h
  nlinarith only [h]

/-- Normalized traces of any fixed finite list of closed paths converge. -/
theorem toeplitz_closed_path_trace_limit {I : Type*} (paths : Finset I)
    (width : I → ℕ) (coefficient : I → ℝ) :
    Tendsto (fun n : ℕ => ∑ i ∈ paths, ((n - width i : ℕ) : ℝ) / (n : ℝ) * coefficient i)
      atTop (𝓝 (∑ i ∈ paths, coefficient i)) := by
  let C := ∑ i ∈ paths, (width i : ℝ) * |coefficient i|
  have hc : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop C
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(tendsto_order.1 hc).2 ε hε, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn
  dsimp only [C]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_one_mul, abs_mul, mul_comm (width i : ℝ), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (toeplitz_window_weight_error n (width i) hn')
    (abs_nonneg _)).trans_eq (by ring)

/-- Transfer the finite-coordinate identity back to the original observation space. -/
theorem kl_of_diagonalized_records {X : Type*} [MeasurableSpace X] {n : ℕ}
    (whiten : X ≃ᵐ GaussianCoordinates n) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (v : ℕ → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (hP : P.map whiten = diagonalGaussianLaw n v)
    (hQ : Q.map whiten = diagonalGaussianLaw n fun _ => 1) :
    klDiv P Q = ∑ i ∈ Finset.range n,
      ENNReal.ofReal (((v i : ℝ) - 1 - Real.log (v i)) / 2) := by
  rw [← kl_invariant_of_measurable_equiv whiten P Q, hP, hQ,
    diagonal_gaussian_record_kl n v (fun _ => 1) hv (by intro i; norm_num)]
  simp

end Paper1Revision24
