import Proofs.Formal.V77_KyleLocal
import Proofs.Formal.V77_KyleBayes

/-!
# V77_KyleNoBlowup: Energy bound and uniform local no-blow-up for any `N ≥ 1`

Formalizes `lem:ky_energy` and `thm:kyle_bound` from the Technical Appendix
(`Paper1_Elevated_Adaptive_AI_Technical_Appendix_Blind.tex`, lines 3426–3470):

1. Conditional Gaussian-Bayes law `condLaw Q y` (`μ_y`), marginal density `B Q y`,
   differentiation of conditional expectations `hasDerivAt_condExp`, exact derivative
   `kpd Q y = cov2 (condLaw Q y) id Q`, and Stein identity `Pbd (kp Q) q = ∫ u, kpd Q (q + u) ∂gam`.
2. `lem:ky_energy` (`truncation_energy_le`, `stein_bound_Pbd`, `lem_ky_energy_base`,
   `lem_ky_energy_solution`):
   - Truncation `k_a(q) = tr a q = max (-a) (min a q)`, symmetrization bound via
     `V77KyleLocal.cov_truncation_le`, Stein bound `E[Pbd(Q)] ≤ 1`, and monotone/Fatou limit
     as `a → ∞` giving `0 ≤ E[Q(V)(V - p̄(Q(V)))] ≤ 1` without prior integrability of `Q`.
   - For any odd nondecreasing solution at fee `z ≥ 0`: `p̄(Q(v)) ≤ v` a.e. on `v > 0`
     and `E[Q(V)^2 p̄'(Q(V))] ≤ N`.
3. `thm:kyle_bound` (`sum_cellBeta_le`, `eq_ky_mass`, `one_cell_step`, `claim_of_good`,
   `thm_kyle_bound_general`, `thm_kyle_bound`):
   - Cell geometry `cellSet Q b j`, `cellBeta Q i`, `∑ β_i ≤ 20`, Gaussian tail bound
     `∫ |v| dμ_y ≤ √(2 (-log B(y))) + 1`, Mills' ratio on `[-T, s]`.
   - One-cell step (`eq:ky_alt`), Conclusion (the Claim `p̄'(q) ≥ i^{-1/2} h_i` on good cells),
     and combination with `V77KyleLocal.no_blowup_of_claim` to obtain `Q v₀ ≤ C(N, v₀)`
     uniformly in `z ≥ 0` and every odd nondecreasing solution `Q` (and more generally
     every odd nondecreasing `Q` with `p̄(Q(v)) ≤ v` a.e. on `v > 0` and `E[Q^2 p̄'(Q)] ≤ N`).
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open V77KyleU (gam lw lw_pos lw_le lw_meas EG Pb Pbd Pb_cont Pbd_cont hasDerivAt_Pb
  Dn Nm kp Dn_int Dn_pos kp_meas kp_EG kp_center kp_strictMono kp_sq_int
  rho integral_VY integrable_VY orth bayes_two fatou_real tr tr_meas tr_mono tr_abs tr_abs'
  tr_neg tr_EG integral_id_gam integral_sq_gam ae_ne_gam memLp_two)
open V77KyleLocal (phi phi_deriv integral_gam cov2 cov2_integrable cov2_eq cov_truncation_le
  pair_bound psi_slope Good cellLen no_blowup_of_claim)

namespace V77KyleNoBlowup

/-! ## Section 1: Conditional law `μ_y`, density `B(y)`, derivative `p'(y)`, and Stein identity -/

/-- Unnormalized Gaussian kernel weight `exp(-(y - q)^2 / 2)`. -/
def gker (q y : ℝ) : ℝ := exp (-(y - q) ^ 2 / 2)

lemma gker_pos (q y : ℝ) : 0 < gker q y := exp_pos _
lemma gker_le_one (q y : ℝ) : gker q y ≤ 1 := by
  unfold gker; rw [exp_le_one_iff]; nlinarith [sq_nonneg (y - q)]

lemma gker_eq_exp_mul_lw (q y : ℝ) : gker q y = exp (-y ^ 2 / 2) * lw q y := by
  unfold gker lw; rw [← exp_add]; congr 1; ring

lemma abs_mul_exp_neg_sq_div_two_le (u : ℝ) : |u| * exp (-u ^ 2 / 2) ≤ 1 := by
  have h1 : |u| ≤ exp (u ^ 2 / 2) := by
    have hsq : |u| ≤ 1 + u ^ 2 / 2 := by
      have : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at this; linarith
    exact hsq.trans (by linarith [add_one_le_exp (u ^ 2 / 2)])
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-u ^ 2 / 2)).le
  rw [← exp_add] at h2
  have h0 : u ^ 2 / 2 + -u ^ 2 / 2 = 0 := by ring
  rw [h0, exp_zero] at h2
  exact h2

lemma sq_mul_exp_neg_sq_div_two_le (u : ℝ) : u ^ 2 * exp (-u ^ 2 / 2) ≤ 2 := by
  have h1 : u ^ 2 / 2 ≤ exp (u ^ 2 / 2) := by linarith [add_one_le_exp (u ^ 2 / 2)]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-u ^ 2 / 2)).le
  rw [← exp_add] at h2
  have h0 : u ^ 2 / 2 + -u ^ 2 / 2 = 0 := by ring
  rw [h0, exp_zero] at h2
  linarith

/-- Marginal normalization `B(y) = ∫ exp(-(y - Q(v))^2 / 2) dγ(v) = ∫ φ(v) exp(-(y - Q(v))^2 / 2) dv`. -/
def B (Q : ℝ → ℝ) (y : ℝ) : ℝ := ∫ v, gker (Q v) y ∂gam

lemma B_eq_exp_mul_Dn (Q : ℝ → ℝ) (y : ℝ) : B Q y = exp (-y ^ 2 / 2) * Dn Q y := by
  unfold B Dn
  simp_rw [gker_eq_exp_mul_lw]
  rw [integral_const_mul]

lemma gker_integrable {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    Integrable (fun v => gker (Q v) y) gam :=
  (integrable_const (1 : ℝ)).mono' (by unfold gker; fun_prop)
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (gker_pos _ _).le]; exact gker_le_one _ _)

lemma B_pos {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) : 0 < B Q y := by
  rw [B_eq_exp_mul_Dn]
  exact mul_pos (exp_pos _) (Dn_pos hQ y)

lemma B_le_one {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) : B Q y ≤ 1 := by
  unfold B
  calc ∫ v, gker (Q v) y ∂gam ≤ ∫ _v, (1 : ℝ) ∂gam :=
        integral_mono (gker_integrable hQ y) (integrable_const 1) (fun v => gker_le_one _ _)
    _ = 1 := by simp

/-- Weighted integral `H Q f y = ∫ f(v) exp(-(y - Q(v))^2 / 2) dγ(v)`. -/
def H (Q f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ v, f v * gker (Q v) y ∂gam

lemma H_one (Q : ℝ → ℝ) (y : ℝ) : H Q (fun _ => 1) y = B Q y := by
  unfold H B; simp

lemma H_integrable {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    Integrable (fun v => f v * gker (Q v) y) gam := by
  have hm := hf.1
  refine hf.integrable.norm.mono' (by unfold gker; fun_prop) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (gker_pos _ _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (gker_le_one _ _)

lemma H_deriv_integrable {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    Integrable (fun v => f v * (Q v - y) * gker (Q v) y) gam := by
  have hm := hf.1
  refine hf.integrable.norm.mono' (by unfold gker; fun_prop) (Eventually.of_forall fun v => ?_)
  rw [mul_assoc, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (gker_pos _ _).le]
  have h1 : |Q v - y| * gker (Q v) y ≤ 1 := by
    have he : gker (Q v) y = exp (-(Q v - y) ^ 2 / 2) := by unfold gker; congr 1; ring
    rw [he]; exact abs_mul_exp_neg_sq_div_two_le (Q v - y)
  exact mul_le_of_le_one_right (abs_nonneg _) h1

lemma hasDerivAt_H {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    HasDerivAt (H Q f) (∫ v, f v * (Q v - y) * gker (Q v) y ∂gam) y := by
  have hm := hf.1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gam) (s := Metric.ball y 1)
    (F := fun s v => f v * gker (Q v) s) (F' := fun s v => f v * (Q v - s) * gker (Q v) s)
    (bound := fun v => ‖f v‖)
    (Metric.ball_mem_nhds y one_pos) ?_ (H_integrable hQ hf y) ?_ ?_ hf.integrable.norm ?_).2
  · exact Eventually.of_forall fun s => (by unfold gker; fun_prop : Measurable _).aestronglyMeasurable
  · exact (by unfold gker; fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun v s _ => ?_
    rw [mul_assoc, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (gker_pos _ _).le]
    have h1 : |Q v - s| * gker (Q v) s ≤ 1 := by
      have he : gker (Q v) s = exp (-(Q v - s) ^ 2 / 2) := by unfold gker; congr 1; ring
      rw [he]; exact abs_mul_exp_neg_sq_div_two_le (Q v - s)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · refine Eventually.of_forall fun v s _ => ?_
    have h0 : HasDerivAt (fun t => -(t - Q v) ^ 2 / 2) (Q v - s) s := by
      have ha : HasDerivAt (fun t => t - Q v) 1 s := (hasDerivAt_id s).sub_const _
      have hb := ((ha.pow 2).neg).div_const 2
      exact hb.congr_deriv (by ring)
    have h1 := (h0.exp).const_mul (f v)
    exact h1.congr_deriv (by unfold gker; ring)

lemma B_continuous {Q : ℝ → ℝ} (hQ : Measurable Q) : Continuous (B Q) := by
  rw [show B Q = H Q (fun _ => 1) from funext fun y => (H_one Q y).symm]
  exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_H hQ (EG.const 1) y).continuousAt

/-- Conditional law `μ_y` of `V` given `Q(V) + U = y`. -/
def condLaw (Q : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  gam.withDensity fun v => ENNReal.ofReal (gker (Q v) y / B Q y)

lemma condLaw_density_meas {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    Measurable fun v => ENNReal.ofReal (gker (Q v) y / B Q y) := by
  unfold gker; fun_prop

lemma condLaw_isProb {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    IsProbabilityMeasure (condLaw Q y) := by
  constructor
  unfold condLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun v => gker (Q v) y / B Q y) gam :=
    (gker_integrable hQ y).div_const _
  have hnn : 0 ≤ᵐ[gam] fun v => gker (Q v) y / B Q y :=
    Eventually.of_forall fun v => div_nonneg (gker_pos _ _).le (B_pos hQ y).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  change ENNReal.ofReal (B Q y / B Q y) = 1
  rw [div_self (B_pos hQ y).ne', ENNReal.ofReal_one]

lemma condLaw_singleton_zero {Q : ℝ → ℝ} (y a : ℝ) :
    condLaw Q y {a} = 0 := by
  unfold condLaw
  rw [withDensity_apply _ (measurableSet_singleton a)]
  have h0 : gam {a} = 0 := by simpa [ae_iff] using ae_ne_gam a
  rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]

lemma integral_condLaw {Q f : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    ∫ v, f v ∂(condLaw Q y) = (∫ v, f v * gker (Q v) y ∂gam) / B Q y := by
  unfold condLaw
  rw [integral_withDensity_eq_integral_toReal_smul (condLaw_density_meas hQ y) (by simp)]
  have hnn : ∀ v, 0 ≤ gker (Q v) y / B Q y := fun v => div_nonneg (gker_pos _ _).le (B_pos hQ y).le
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  rw [← integral_div]
  congr 1; ext v; ring

lemma condLaw_real_apply {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (condLaw Q y).real S = (∫ v in S, gker (Q v) y ∂gam) / B Q y := by
  have := condLaw_isProb hQ y
  have h1 : (condLaw Q y).real S = ∫ v, S.indicator (fun _ => (1 : ℝ)) v ∂(condLaw Q y) := by
    rw [integral_indicator_const _ hS]; simp
  rw [h1, integral_condLaw hQ y]
  congr 1
  rw [← integral_indicator hS]
  congr 1; ext v
  by_cases hv : v ∈ S <;> simp [hv]

lemma kp_eq_integral_condLaw {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    kp Q y = ∫ v, v ∂(condLaw Q y) := by
  rw [integral_condLaw hQ y, B_eq_exp_mul_Dn]
  unfold kp Nm
  simp_rw [gker_eq_exp_mul_lw]
  have e : (fun v => v * (exp (-y ^ 2 / 2) * lw (Q v) y)) = fun v => exp (-y ^ 2 / 2) * (v * lw (Q v) y) := by
    ext v; ring
  rw [e, integral_const_mul, mul_div_mul_left _ _ (exp_pos _).ne']

lemma integrable_condLaw_iff {Q f : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    Integrable f (condLaw Q y) ↔ Integrable (fun v => f v * gker (Q v) y) gam := by
  unfold condLaw
  rw [integrable_withDensity_iff_integrable_smul' (condLaw_density_meas hQ y) (by simp)]
  have hnn : ∀ v, 0 ≤ gker (Q v) y / B Q y := fun v => div_nonneg (gker_pos _ _).le (B_pos hQ y).le
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  have heq : (fun v => gker (Q v) y / B Q y * f v) = fun v => (B Q y)⁻¹ * (f v * gker (Q v) y) := by
    ext v; ring
  rw [heq, integrable_const_mul_iff (isUnit_iff_ne_zero.2 (inv_ne_zero (B_pos hQ y).ne'))]

lemma memLp_of_EG_condLaw {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    MemLp f 2 (condLaw Q y) := by
  refine (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 ?_
  rw [integrable_condLaw_iff hQ y]
  simpa [pow_two] using H_integrable hQ (hf.mul hf) y

lemma memLp_id_condLaw {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    MemLp (fun v : ℝ => v) 2 (condLaw Q y) :=
  memLp_of_EG_condLaw hQ EG.id y

lemma memLp_Q_condLaw {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    MemLp Q 2 (condLaw Q y) := by
  refine (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).2 ?_
  rw [integrable_condLaw_iff hQ y]
  have hbd : ∀ v, ‖Q v ^ 2 * gker (Q v) y‖ ≤ 2 * y ^ 2 + 4 := by
    intro v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gker_pos _ _).le)]
    have hq : Q v ^ 2 ≤ 2 * y ^ 2 + 2 * (y - Q v) ^ 2 := by nlinarith [sq_nonneg (Q v - 2 * y)]
    calc Q v ^ 2 * gker (Q v) y
        ≤ (2 * y ^ 2 + 2 * (y - Q v) ^ 2) * gker (Q v) y :=
          mul_le_mul_of_nonneg_right hq (gker_pos _ _).le
      _ = 2 * y ^ 2 * gker (Q v) y + 2 * ((y - Q v) ^ 2 * exp (-(y - Q v) ^ 2 / 2)) := by
          unfold gker; ring
      _ ≤ 2 * y ^ 2 * 1 + 2 * 2 := by
          gcongr
          · exact gker_le_one _ _
          · exact sq_mul_exp_neg_sq_div_two_le (y - Q v)
      _ = 2 * y ^ 2 + 4 := by ring
  exact (integrable_const (2 * y ^ 2 + 4)).mono' (by unfold gker; fun_prop) (Eventually.of_forall hbd)

/-- Derivative of any conditional expectation `y ↦ E[f(V) | Y = y]` is `Cov_y(f(V), Q(V))`. -/
theorem hasDerivAt_condExp {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    HasDerivAt (fun s => ∫ v, f v ∂(condLaw Q s)) (cov2 (condLaw Q y) f Q) y := by
  have := condLaw_isProb hQ y
  have heq : (fun s => ∫ v, f v ∂(condLaw Q s)) = fun s => H Q f s / B Q s :=
    funext fun s => integral_condLaw hQ s
  rw [heq]
  have h1 := hasDerivAt_H hQ hf y
  have h2 : HasDerivAt (B Q) (∫ v, (1 : ℝ) * (Q v - y) * gker (Q v) y ∂gam) y := by
    rw [show B Q = H Q (fun _ => 1) from funext fun s => (H_one Q s).symm]
    exact hasDerivAt_H hQ (EG.const 1) y
  have hq := h1.div h2 (B_pos hQ y).ne'
  refine hq.congr_deriv ?_
  rw [cov2_eq (memLp_of_EG_condLaw hQ hf y) (memLp_Q_condLaw hQ y)]
  have hB : B Q y ≠ 0 := (B_pos hQ y).ne'
  have i1 : Integrable (fun v => f v * Q v * gker (Q v) y) gam := by
    have hm := (memLp_of_EG_condLaw hQ hf y).integrable_mul (memLp_Q_condLaw hQ y)
    exact (integrable_condLaw_iff hQ y).1 hm
  have i2 : Integrable (fun v => y * (f v * gker (Q v) y)) gam := (H_integrable hQ hf y).const_mul y
  have i3 : Integrable (fun v => Q v * gker (Q v) y) gam := by
    have hm := (memLp_Q_condLaw hQ y).integrable (by norm_num)
    exact (integrable_condLaw_iff hQ y).1 hm
  have i4 : Integrable (fun v => y * gker (Q v) y) gam := (gker_integrable hQ y).const_mul y
  have e1 : ∫ v, f v * (Q v - y) * gker (Q v) y ∂gam =
      (∫ v, f v * Q v * gker (Q v) y ∂gam) - y * H Q f y := by
    have : (fun v => f v * (Q v - y) * gker (Q v) y) =
        fun v => f v * Q v * gker (Q v) y - y * (f v * gker (Q v) y) := by ext v; ring
    rw [this, integral_sub i1 i2, integral_const_mul]; rfl
  have e2 : ∫ v, (1 : ℝ) * (Q v - y) * gker (Q v) y ∂gam =
      (∫ v, Q v * gker (Q v) y ∂gam) - y * B Q y := by
    have : (fun v => (1 : ℝ) * (Q v - y) * gker (Q v) y) =
        fun v => Q v * gker (Q v) y - y * gker (Q v) y := by ext v; ring
    rw [this, integral_sub i3 i4, integral_const_mul]; rfl
  rw [e1, e2, integral_condLaw hQ y, integral_condLaw hQ y, integral_condLaw hQ y]
  unfold H
  field_simp [hB]
  ring

/-- Derivative of the Bayes price `p'(y) = Cov(V, Q(V) | Y = y)`. -/
def kpd (Q : ℝ → ℝ) (y : ℝ) : ℝ := cov2 (condLaw Q y) (fun v => v) Q

lemma hasDerivAt_kp {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    HasDerivAt (kp Q) (kpd Q y) y := by
  rw [show kp Q = fun s => ∫ v, v ∂(condLaw Q s) from funext (kp_eq_integral_condLaw hQ)]
  exact hasDerivAt_condExp hQ EG.id y

lemma kpd_nonneg {Q : ℝ → ℝ} (hQ : Monotone Q) (y : ℝ) : 0 ≤ kpd Q y := by
  unfold kpd cov2
  refine mul_nonneg (by norm_num) (integral_nonneg fun p => ?_)
  simp only [Pi.zero_apply]
  rcases le_total p.1 p.2 with h | h
  · have := hQ h; nlinarith
  · have := hQ h; nlinarith

lemma H_deriv_continuous {Q f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) :
    Continuous fun y => ∫ v, f v * (Q v - y) * gker (Q v) y ∂gam := by
  have hm := hf.1
  refine continuous_of_dominated (bound := fun v => ‖f v‖) ?_ ?_ hf.integrable.norm ?_
  · intro y; exact (by unfold gker; fun_prop : Measurable _).aestronglyMeasurable
  · intro y
    refine Eventually.of_forall fun v => ?_
    rw [mul_assoc, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (gker_pos _ _).le]
    have h1 : |Q v - y| * gker (Q v) y ≤ 1 := by
      have he : gker (Q v) y = exp (-(Q v - y) ^ 2 / 2) := by unfold gker; congr 1; ring
      rw [he]; exact abs_mul_exp_neg_sq_div_two_le (Q v - y)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · refine Eventually.of_forall fun v => ?_
    unfold gker; fun_prop

lemma kpd_continuous {Q : ℝ → ℝ} (hQ : Measurable Q) : Continuous (kpd Q) := by
  have hform : ∀ y, kpd Q y =
      ((∫ v, v * (Q v - y) * gker (Q v) y ∂gam) * B Q y -
        H Q (fun v => v) y * (∫ v, (1 : ℝ) * (Q v - y) * gker (Q v) y ∂gam)) / B Q y ^ 2 := by
    intro y
    have h1 := hasDerivAt_kp hQ y
    have heq : kp Q = fun s => H Q (fun v => v) s / B Q s := funext fun s => by
      rw [kp_eq_integral_condLaw hQ s, integral_condLaw hQ s]; rfl
    have h2 : HasDerivAt (kp Q)
        (((∫ v, v * (Q v - y) * gker (Q v) y ∂gam) * B Q y -
          H Q (fun v => v) y * (∫ v, (1 : ℝ) * (Q v - y) * gker (Q v) y ∂gam)) / B Q y ^ 2) y := by
      rw [heq]
      refine (hasDerivAt_H hQ EG.id y).div ?_ (B_pos hQ y).ne'
      rw [show B Q = H Q (fun _ => 1) from funext fun s => (H_one Q s).symm]
      exact hasDerivAt_H hQ (EG.const 1) y
    exact h1.unique h2
  rw [show kpd Q = _ from funext hform]
  have c1 := H_deriv_continuous hQ EG.id
  have c2 := B_continuous hQ
  have c3 : Continuous (H Q (fun v => v)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_H hQ EG.id y).continuousAt
  have c4 := H_deriv_continuous hQ (EG.const 1)
  refine ((c1.mul c2).sub (c3.mul c4)).div (c2.pow 2) fun y => pow_ne_zero 2 (B_pos hQ y).ne'

/-- Monotonicity of tail probability `y ↦ μ_y(V > c)` for monotone `Q`. -/
lemma condLaw_Ioi_mono {Q : ℝ → ℝ} (hQ : Monotone Q) (c : ℝ) :
    Monotone fun y => (condLaw Q y).real (Ioi c) := by
  have hf : EG ((Ioi c).indicator (fun _ => (1 : ℝ))) :=
    ⟨measurable_const.indicator measurableSet_Ioi, 1, 0, zero_le_one, le_rfl, fun v => by
      by_cases hv : v ∈ Ioi c <;> simp [hv]⟩
  have heq : (fun y => (condLaw Q y).real (Ioi c)) =
      fun y => ∫ v, (Ioi c).indicator (fun _ => (1 : ℝ)) v ∂(condLaw Q y) := by
    ext y; have := condLaw_isProb hQ.measurable y
    rw [integral_indicator_const _ measurableSet_Ioi]; simp
  rw [heq]
  refine monotone_of_deriv_nonneg ?_ ?_
  · exact fun y => (hasDerivAt_condExp hQ.measurable hf y).differentiableAt
  · intro y
    rw [(hasDerivAt_condExp hQ.measurable hf y).deriv]
    unfold cov2
    refine mul_nonneg (by norm_num) (integral_nonneg fun p => ?_)
    have hm : Monotone ((Ioi c).indicator (fun _ => (1 : ℝ))) := by
      intro a b hab
      by_cases ha : c < a
      · have hb : c < b := lt_of_lt_of_le ha hab
        simp [ha, hb]
      · by_cases hb : c < b <;> simp [ha, hb]
    simp only [Pi.zero_apply]
    rcases le_total p.1 p.2 with h | h
    · have := hm h; have := hQ h; nlinarith
    · have := hm h; have := hQ h; nlinarith

/-- **Stein identity for `p̄'`**: for any monotone `Q`, `p'(q + ·)` is `γ`-integrable
    and `p̄'(q) = E[p'(q + U)]`. -/
theorem Pbd_eq_integral_kpd {Q : ℝ → ℝ} (hQ : Monotone Q) (q : ℝ) :
    Integrable (fun u => kpd Q (q + u)) gam ∧ Pbd (kp Q) q = ∫ u, kpd Q (q + u) ∂gam := by
  have hQm := hQ.measurable
  have hE : EG (kp Q) := kp_EG hQm
  obtain ⟨_, C, c, hC, hc, hbd⟩ := kp_EG hQm
  have hcont : Continuous (fun u => kpd Q (q + u) * phi u) :=
    ((kpd_continuous hQm).comp (continuous_const.add continuous_id)).mul
      (by unfold phi; fun_prop)
  have hnn : ∀ u, 0 ≤ kpd Q (q + u) * phi u := fun u =>
    mul_nonneg (kpd_nonneg hQ _) (by unfold phi; positivity)
  have hu_int : Integrable (fun u => u * kp Q (q + u) * phi u) volume := by
    have h1 : Integrable (fun u => u * kp Q (q + u)) gam := (EG.id.mul (hE.shift q)).integrable
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun u => ?_)
    simp [toReal_gaussianPDF, gaussianPDFReal, phi]
  have hibp : ∀ R : ℝ, ∫ u in (-R)..R, kpd Q (q + u) * phi u =
      kp Q (q + R) * phi R - kp Q (q + (-R)) * phi (-R) +
        ∫ u in (-R)..R, u * kp Q (q + u) * phi u := by
    intro R
    have hd : ∀ u ∈ Set.uIcc (-R) R, HasDerivAt (fun t => kp Q (q + t) * phi t)
        (kpd Q (q + u) * phi u + kp Q (q + u) * (-u * phi u)) u := fun u _ => by
      have h1 : HasDerivAt (fun t => kp Q (q + t)) (kpd Q (q + u)) u := by
        have hcomp : (fun t => kp Q (q + t)) = kp Q ∘ (fun t => q + t) := rfl
        rw [hcomp]
        simpa using (hasDerivAt_kp hQm (q + u)).comp u ((hasDerivAt_id u).const_add q)
      exact h1.mul (phi_deriv u)
    have hi1 : IntervalIntegrable (fun u => kpd Q (q + u) * phi u) volume (-R) R :=
      hcont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u => kp Q (q + u) * (-u * phi u)) volume (-R) R :=
      (hu_int.neg.congr (ae_of_all _ fun u => by simp only [Pi.neg_apply]; ring)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hneg : ∫ u in (-R)..R, kp Q (q + u) * (-u * phi u) =
        -(∫ u in (-R)..R, u * kp Q (q + u) * phi u) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext u; ring
    linarith
  have hbd_tendsto : ∀ s : ℝ → ℝ, (∀ R, |s R| ≤ |q| + |R|) →
      Tendsto (fun R : ℝ => kp Q (s R) * phi R) atTop (𝓝 0) := by
    intro s hs
    have h0 : Tendsto (fun R : ℝ => (√(2 * Real.pi))⁻¹ * C * exp (c * |q|) * exp (c * R - R ^ 2 / 2))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ => -(c * R - R ^ 2 / 2)) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun M => ⟨max (2 * c + 2) (2 * M + 1), fun R hR => ?_⟩
        have h1 : 2 * c + 2 ≤ R := (le_max_left _ _).trans hR
        have h2 : 2 * M + 1 ≤ R := (le_max_right _ _).trans hR
        nlinarith
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp
      have h3 : Tendsto (fun R : ℝ => exp (c * R - R ^ 2 / 2)) atTop (𝓝 0) :=
        h2.congr fun R => by simp
      simpa using h3.const_mul ((√(2 * Real.pi))⁻¹ * C * exp (c * |q|))
    refine squeeze_zero_norm' (a := fun R => (√(2 * Real.pi))⁻¹ * C * exp (c * |q|) * exp (c * R - R ^ 2 / 2))
      ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by unfold phi; positivity : 0 < phi R)]
    have h1 : |kp Q (s R)| ≤ C * exp (c * (|q| + R)) := by
      calc |kp Q (s R)| ≤ C * exp (c * |s R|) := hbd (s R)
        _ ≤ C * exp (c * (|q| + R)) := by
          gcongr; simpa [abs_of_nonneg hR] using hs R
    unfold phi
    calc |kp Q (s R)| * ((√(2 * Real.pi))⁻¹ * exp (-R ^ 2 / 2))
        ≤ (C * exp (c * (|q| + R))) * ((√(2 * Real.pi))⁻¹ * exp (-R ^ 2 / 2)) := by
          gcongr
      _ = (√(2 * Real.pi))⁻¹ * C * exp (c * |q|) * (exp (c * R) * exp (-R ^ 2 / 2)) := by
          rw [mul_add, exp_add]; ring
      _ = (√(2 * Real.pi))⁻¹ * C * exp (c * |q|) * exp (c * R - R ^ 2 / 2) := by
          rw [← exp_add]; congr 2; ring
  have ht1 : Tendsto (fun R : ℝ => kp Q (q + R) * phi R) atTop (𝓝 0) :=
    hbd_tendsto (fun R => q + R) (fun R => abs_add_le q R)
  have ht2 : Tendsto (fun R : ℝ => kp Q (q + (-R)) * phi (-R)) atTop (𝓝 0) := by
    have hphi : ∀ R, phi (-R) = phi R := fun R => by unfold phi; simp
    simp_rw [hphi]
    exact hbd_tendsto (fun R => q + (-R)) (fun R => by simpa [abs_neg] using abs_add_le q (-R))
  have ht3 : Tendsto (fun R : ℝ => ∫ u in (-R)..R, u * kp Q (q + u) * phi u) atTop
      (𝓝 (∫ u, u * kp Q (q + u) * phi u)) :=
    intervalIntegral_tendsto_integral hu_int tendsto_neg_atTop_atBot tendsto_id
  have ht_main : Tendsto (fun R : ℝ => ∫ u in (-R)..R, kpd Q (q + u) * phi u) atTop
      (𝓝 (∫ u, u * kp Q (q + u) * phi u)) := by
    simp_rw [hibp]
    simpa using (ht1.sub ht2).add ht3
  have hint_vol : Integrable (fun u => kpd Q (q + u) * phi u) volume := by
    refine integrable_of_intervalIntegral_norm_tendsto (μ := volume)
      (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ))
      (I := ∫ u, u * kp Q (q + u) * phi u)
      (fun n => hcont.integrableOn_Ioc)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop ?_
    have heq : ∀ n : ℕ, ∫ u in (-(n : ℝ))..(n : ℝ), ‖kpd Q (q + u) * phi u‖ =
        ∫ u in (-(n : ℝ))..(n : ℝ), kpd Q (q + u) * phi u := fun n => by
      congr 1; ext u; exact Real.norm_of_nonneg (hnn u)
    simp_rw [heq]
    exact ht_main.comp tendsto_natCast_atTop_atTop
  have heq_int : ∫ u, kpd Q (q + u) * phi u = ∫ u, u * kp Q (q + u) * phi u :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral hint_vol tendsto_neg_atTop_atBot tendsto_id) ht_main
  have hint_gam : Integrable (fun u => kpd Q (q + u)) gam := by
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine hint_vol.congr (ae_of_all _ fun u => ?_)
    simp [toReal_gaussianPDF, gaussianPDFReal, phi]
  refine ⟨hint_gam, ?_⟩
  unfold Pbd
  rw [integral_gam, integral_gam]
  exact heq_int.symm

lemma Pbd_nonneg {Q : ℝ → ℝ} (hQ : Monotone Q) (q : ℝ) : 0 ≤ Pbd (kp Q) q := by
  rw [(Pbd_eq_integral_kpd hQ q).2]
  exact integral_nonneg fun u => kpd_nonneg hQ _

lemma Pb_mono {Q : ℝ → ℝ} (hQ : Monotone Q) : Monotone (Pb (kp Q)) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · exact fun t => (hasDerivAt_Pb (kp_EG hQ.measurable) t).differentiableAt
  · intro t; rw [(hasDerivAt_Pb (kp_EG hQ.measurable) t).deriv]; exact Pbd_nonneg hQ t

/-! ### Oddness and evenness symmetries -/

lemma gam_map_neg : gam.map (fun v : ℝ => -v) = gam := by
  rw [gaussianReal_map_neg, neg_zero]

lemma integral_gam_neg (f : ℝ → ℝ) : ∫ v, f (-v) ∂gam = ∫ v, f v ∂gam := by
  have h := MeasureTheory.integral_map_equiv (MeasurableEquiv.neg ℝ) f (μ := gam)
  change ∫ v, f v ∂(gam.map fun v : ℝ => -v) = ∫ v, f (-v) ∂gam at h
  rw [gam_map_neg] at h
  exact h.symm

lemma kp_odd {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (y : ℝ) : kp Q (-y) = -kp Q y := by
  unfold kp Nm Dn
  have hlw : ∀ v, lw (Q (-v)) (-y) = lw (Q v) y := fun v => by
    rw [hodd v]; unfold lw; congr 1; ring
  have hD : ∫ v, lw (Q v) (-y) ∂gam = ∫ v, lw (Q v) y ∂gam := by
    rw [← integral_gam_neg (fun v => lw (Q v) (-y))]
    simp_rw [hlw]
  have hN : ∫ v, v * lw (Q v) (-y) ∂gam = -(∫ v, v * lw (Q v) y ∂gam) := by
    rw [← integral_gam_neg (fun v => v * lw (Q v) (-y))]
    simp_rw [hlw]
    rw [← integral_neg]; congr 1; ext v; ring
  rw [hD, hN, neg_div]

lemma Pb_odd {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (q : ℝ) : Pb (kp Q) (-q) = -Pb (kp Q) q := by
  unfold Pb
  rw [← integral_gam_neg (fun u => kp Q (-q + u))]
  have e : ∀ u, kp Q (-q + -u) = -kp Q (q + u) := fun u => by
    rw [show -q + -u = -(q + u) by ring, kp_odd hodd]
  simp_rw [e]
  rw [integral_neg]

lemma Pbd_even {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (q : ℝ) : Pbd (kp Q) (-q) = Pbd (kp Q) q := by
  unfold Pbd
  rw [← integral_gam_neg (fun u => u * kp Q (-q + u))]
  have e : ∀ u, -u * kp Q (-q + -u) = u * kp Q (q + u) := fun u => by
    rw [show -q + -u = -(q + u) by ring, kp_odd hodd]; ring
  simp_rw [e]

lemma Q_zero_of_odd {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) : Q 0 = 0 := by
  have := hodd 0; rw [neg_zero] at this; linarith

/-! ## Section 2: `lem:ky_energy` (Energy bound without integrability) -/

/-- **Stein bound** `E[p̄'(Q(V))] ≤ 1` (in fact `≤ 1/2`), with integrability. -/
theorem stein_bound_Pbd {Q : ℝ → ℝ} (hQ : Measurable Q) :
    Integrable (fun v => Pbd (kp Q) (Q v)) gam ∧ ∫ v, Pbd (kp Q) (Q v) ∂gam ≤ 1 := by
  obtain ⟨hP2, hA2, hB2⟩ := bayes_two hQ
  have hE := kp_EG hQ
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQ
  have hAm : Measurable fun v => Pbd (kp Q) (Q v) := (Pbd_cont hE).measurable.comp hQ
  have hAi : Integrable (fun v => Pbd (kp Q) (Q v)) gam := (memLp_two hAm hA2).integrable (by norm_num)
  refine ⟨hAi, ?_⟩
  have hPi : Integrable (fun v => Pb (kp Q) (Q v)) gam := (memLp_two hPm hP2).integrable (by norm_num)
  have hv2 : Integrable (fun v : ℝ => v ^ 2 / 4) gam := by
    have : Integrable (fun v : ℝ => v ^ 2) gam := by simpa [pow_two] using (EG.id.mul EG.id).integrable
    exact this.div_const 4
  have hprod : Integrable (fun v => Pb (kp Q) (Q v) * (v - Pb (kp Q) (Q v))) gam := by
    have hL1 : MemLp (fun v : ℝ => v) 2 gam := memLp_two measurable_id (by simpa [pow_two] using (EG.id.mul EG.id).integrable)
    have hL2 : MemLp (fun v => Pb (kp Q) (Q v)) 2 gam := memLp_two hPm hP2
    exact hL2.integrable_mul (hL1.sub hL2)
  have hquad : ∫ v, Pb (kp Q) (Q v) * (v - Pb (kp Q) (Q v)) ∂gam ≤ 1 / 4 := by
    have h1 := integral_mono hprod hv2 fun v => by nlinarith [sq_nonneg (Pb (kp Q) (Q v) - v / 2)]
    rw [integral_div, integral_sq_gam] at h1
    exact h1
  have hA2_le : ∫ v, Pbd (kp Q) (Q v) ^ 2 ∂gam ≤ 1 / 4 := hB2.trans hquad
  have hcs : ∫ v, Pbd (kp Q) (Q v) ∂gam ≤ ∫ v, (Pbd (kp Q) (Q v) ^ 2 + 1 / 4) ∂gam :=
    integral_mono hAi (hA2.add (integrable_const _)) fun v => by nlinarith [sq_nonneg (Pbd (kp Q) (Q v) - 1 / 2)]
  rw [integral_add hA2 (integrable_const _), integral_const] at hcs
  simp at hcs
  linarith

/-- Truncation `k_a(q) = max (-a) (min a q)` is 1-Lipschitz on `a ≤ b`. -/
lemma tr_lipschitz (K a b : ℝ) (hab : a ≤ b) : tr K b - tr K a ≤ b - a := by
  have := V77KyleU.id_sub_tr_mono (K := K) hab
  dsimp only at this
  linarith

/-- **Truncated energy bound** (`lem:ky_energy`, symmetrization step):
    For every monotone `Q` and `a ≥ 0`, `E[k_a(Q)(V - p̄(Q))] ≤ E[p̄'(Q)]`. -/
theorem truncation_energy_le {Q : ℝ → ℝ} (hQ : Monotone Q) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun v => tr a (Q v) * (v - Pb (kp Q) (Q v))) gam ∧
    ∫ v, tr a (Q v) * (v - Pb (kp Q) (Q v)) ∂gam ≤ ∫ v, Pbd (kp Q) (Q v) ∂gam := by
  have hQm := hQ.measurable
  have hE := kp_EG hQm
  obtain ⟨hP2, hA2, _⟩ := bayes_two hQm
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQm
  have hPi : Integrable (fun v => Pb (kp Q) (Q v)) gam := (memLp_two hPm hP2).integrable (by norm_num)
  have hu : Integrable (fun v => v - Pb (kp Q) (Q v)) gam := EG.id.integrable.sub hPi
  have htrm : Measurable fun v => tr a (Q v) := (tr_meas a).comp hQm
  have hint_lhs : Integrable (fun v => tr a (Q v) * (v - Pb (kp Q) (Q v))) gam :=
    hu.bdd_mul (c := a) htrm.aestronglyMeasurable (Eventually.of_forall fun v => tr_abs ha (Q v))
  refine ⟨hint_lhs, ?_⟩
  -- Rewrite LHS as a `rho`-integral over `(V, U)` and change variables to `(V, Y)`
  have hk := kp_meas hQm
  have L1 : Integrable (fun x : ℝ × ℝ => x.1) rho := EG.id.integrable.comp_fst gam
  have L2 : Integrable (fun x : ℝ × ℝ => kp Q (Q x.1 + x.2)) rho :=
    (memLp_two (hk.comp ((hQm.comp measurable_fst).add measurable_snd)) (kp_sq_int hQm)).integrable (by norm_num)
  have hint_rho : Integrable (fun x : ℝ × ℝ => tr a (Q x.1) * (x.1 - kp Q (Q x.1 + x.2))) rho :=
    (L1.sub L2).bdd_mul (c := a) (htrm.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun x => tr_abs ha (Q x.1))
  have hlhs_eq : ∫ v, tr a (Q v) * (v - Pb (kp Q) (Q v)) ∂gam =
      ∫ x : ℝ × ℝ, tr a (Q x.1) * (x.1 - kp Q (Q x.1 + x.2)) ∂rho := by
    rw [integral_prod _ hint_rho]
    congr 1; ext v
    have hi : Integrable (fun u => kp Q (Q v + u)) gam := (hE.shift (Q v)).integrable
    have e : (fun u => tr a (Q v) * (v - kp Q (Q v + u))) =
        fun u => tr a (Q v) * v - tr a (Q v) * kp Q (Q v + u) := by ext u; ring
    rw [e, integral_sub (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change tr a (Q v) * (v - Pb (kp Q) (Q v)) = tr a (Q v) * v - tr a (Q v) * Pb (kp Q) (Q v)
    ring
  have hF_meas : Measurable fun x : ℝ × ℝ => tr a (Q x.1) * (x.1 - kp Q x.2) :=
    (htrm.comp measurable_fst).mul (measurable_fst.sub (hk.comp measurable_snd))
  have hint_vy := (integrable_VY hQm hF_meas).1 hint_rho
  have hslice : ∀ y, ∫ v, lw (Q v) y * (tr a (Q v) * (v - kp Q y)) ∂gam =
      Dn Q y * cov2 (condLaw Q y) (fun v => tr a (Q v)) (fun v => v) := by
    intro y
    have := condLaw_isProb hQm y
    have htr_lp : MemLp (fun v => tr a (Q v)) 2 (condLaw Q y) :=
      MemLp.of_bound htrm.aestronglyMeasurable a (Eventually.of_forall fun v => tr_abs ha (Q v))
    rw [cov2_eq htr_lp (memLp_id_condLaw hQm y), ← kp_eq_integral_condLaw hQm y]
    have h1 : ∫ v, tr a (Q v) * (v - kp Q y) ∂(condLaw Q y) =
        (∫ v, tr a (Q v) * v ∂(condLaw Q y)) - (∫ v, tr a (Q v) ∂(condLaw Q y)) * kp Q y := by
      have i1 : Integrable (fun v => tr a (Q v) * v) (condLaw Q y) :=
        htr_lp.integrable_mul (memLp_id_condLaw hQm y)
      have i2 : Integrable (fun v => tr a (Q v) * kp Q y) (condLaw Q y) :=
        (htr_lp.integrable (by norm_num)).mul_const (kp Q y)
      have e : (fun v => tr a (Q v) * (v - kp Q y)) = fun v => tr a (Q v) * v - tr a (Q v) * kp Q y := by
        ext v; ring
      rw [e, integral_sub i1 i2, integral_mul_const]
    rw [← h1, integral_condLaw hQm y, B_eq_exp_mul_Dn]
    simp_rw [gker_eq_exp_mul_lw]
    have e2 : (fun v => tr a (Q v) * (v - kp Q y) * (exp (-y ^ 2 / 2) * lw (Q v) y)) =
        fun v => exp (-y ^ 2 / 2) * (lw (Q v) y * (tr a (Q v) * (v - kp Q y))) := by ext v; ring
    rw [e2, integral_const_mul, mul_div_mul_left _ _ (exp_pos _).ne',
      mul_div_cancel₀ _ (Dn_pos hQm y).ne']
  have hlhs_y : ∫ v, tr a (Q v) * (v - Pb (kp Q) (Q v)) ∂gam =
      ∫ y, Dn Q y * cov2 (condLaw Q y) (fun v => tr a (Q v)) (fun v => v) ∂gam := by
    rw [hlhs_eq, integral_VY hQm hF_meas, integral_prod_symm _ hint_vy]
    congr 1; ext y; exact hslice y
  -- Symmetrization bound `cov2 (condLaw Q y) (tr a ∘ Q) id ≤ kpd Q y`
  have hcov_le : ∀ y, Dn Q y * cov2 (condLaw Q y) (fun v => tr a (Q v)) (fun v => v) ≤
      Dn Q y * kpd Q y := by
    intro y
    have := condLaw_isProb hQm y
    have htr_lp : MemLp (fun v => tr a (Q v)) 2 (condLaw Q y) :=
      MemLp.of_bound htrm.aestronglyMeasurable a (Eventually.of_forall fun v => tr_abs ha (Q v))
    have h1 := cov_truncation_le (μ := condLaw Q y) hQ (tr_lipschitz a)
      (memLp_Q_condLaw hQm y) htr_lp (memLp_id_condLaw hQm y)
    have hsym : cov2 (condLaw Q y) Q (fun v => v) = kpd Q y := by
      unfold kpd cov2; congr 1; congr 1; ext p; ring
    rw [hsym] at h1
    exact mul_le_mul_of_nonneg_left h1 (Dn_pos hQm y).le
  -- Now relate `∫ y, Dn Q y * kpd Q y ∂gam` to `∫ v, Pbd (kp Q) (Q v) ∂gam`
  have hkpd_int_rho : Integrable (fun x : ℝ × ℝ => kpd Q (Q x.1 + x.2)) rho := by
    have hAi := (stein_bound_Pbd hQm).1
    have hmeas : AEStronglyMeasurable (fun x : ℝ × ℝ => kpd Q (Q x.1 + x.2)) rho :=
      ((kpd_continuous hQm).measurable.comp ((hQm.comp measurable_fst).add measurable_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun v => (Pbd_eq_integral_kpd hQ (Q v)).1, ?_⟩
    refine hAi.congr (Eventually.of_forall fun v => ?_)
    have hnn : ∀ u, ‖kpd Q (Q v + u)‖ = kpd Q (Q v + u) := fun u =>
      Real.norm_of_nonneg (kpd_nonneg hQ _)
    simp_rw [hnn]
    exact (Pbd_eq_integral_kpd hQ (Q v)).2
  have hkpd_vy := (integrable_VY hQm (F := fun x : ℝ × ℝ => kpd Q x.2)
    ((kpd_continuous hQm).measurable.comp measurable_snd)).1 hkpd_int_rho
  have hrhs_y : ∫ v, Pbd (kp Q) (Q v) ∂gam = ∫ y, Dn Q y * kpd Q y ∂gam := by
    have h1 : ∫ v, Pbd (kp Q) (Q v) ∂gam = ∫ x : ℝ × ℝ, kpd Q (Q x.1 + x.2) ∂rho := by
      rw [integral_prod _ hkpd_int_rho]
      congr 1; ext v; exact (Pbd_eq_integral_kpd hQ (Q v)).2
    rw [h1, integral_VY hQm (F := fun x : ℝ × ℝ => kpd Q x.2)
      ((kpd_continuous hQm).measurable.comp measurable_snd), integral_prod_symm _ hkpd_vy]
    congr 1; ext y; dsimp only
    rw [integral_mul_const]; rfl
  have hint_lhs_y : Integrable (fun y => Dn Q y * cov2 (condLaw Q y) (fun v => tr a (Q v)) (fun v => v)) gam := by
    refine hint_vy.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only; exact hslice y
  have hint_rhs_y : Integrable (fun y => Dn Q y * kpd Q y) gam := by
    refine hkpd_vy.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    dsimp only; rw [integral_mul_const]; rfl
  rw [hlhs_y, hrhs_y]
  exact integral_mono hint_lhs_y hint_rhs_y hcov_le

/-- **`lem:ky_energy` (first part)**: If `Q` is odd and nondecreasing and `p̄(Q(v)) ≤ v` for a.e. `v > 0`,
    then `Q(V)(V - p̄(Q(V)))` is integrable and `0 ≤ E[Q(V)(V - p̄(Q(V)))] ≤ 1`. -/
theorem lem_ky_energy_base {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    (hle : ∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v) :
    Integrable (fun v => Q v * (v - Pb (kp Q) (Q v))) gam ∧
    0 ≤ ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam ∧
    ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam ≤ 1 := by
  have hQm := hQ.measurable
  have hE := kp_EG hQm
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQm
  have hQ0 : Q 0 = 0 := Q_zero_of_odd hodd
  have hle_neg : ∀ᵐ v ∂gam, v < 0 → v ≤ Pb (kp Q) (Q v) := by
    have hsym : ∀ᵐ v ∂(gam.map fun x : ℝ => -x), 0 < v → Pb (kp Q) (Q v) ≤ v := by
      rwa [gam_map_neg]
    have hpull := ae_of_ae_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) gam) hsym
    filter_upwards [hpull] with v hv hvneg
    have h1 := hv (neg_pos.2 hvneg)
    rw [hodd v, Pb_odd hodd] at h1
    linarith
  have hnn : ∀ᵐ v ∂gam, 0 ≤ Q v * (v - Pb (kp Q) (Q v)) := by
    filter_upwards [hle, hle_neg] with v hpos hneg
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hQv : Q v ≤ 0 := by rw [← hQ0]; exact hQ hv.le
      exact mul_nonneg_of_nonpos_of_nonpos hQv (by linarith [hneg hv])
    · simp [hQ0]
    · have hQv : 0 ≤ Q v := by rw [← hQ0]; exact hQ hv.le
      exact mul_nonneg hQv (by linarith [hpos hv])
  have htr_nn : ∀ n : ℕ, 0 ≤ᵐ[gam] fun v => tr n (Q v) * (v - Pb (kp Q) (Q v)) := by
    intro n
    filter_upwards [hle, hle_neg] with v hpos hneg
    simp only [Pi.zero_apply]
    have htr0 : tr (n : ℝ) 0 = 0 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      unfold tr; rw [min_eq_right hn0, max_eq_right (by linarith)]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hQv : Q v ≤ 0 := by rw [← hQ0]; exact hQ hv.le
      have htv : tr (n : ℝ) (Q v) ≤ 0 := by rw [← htr0]; exact tr_mono n hQv
      exact mul_nonneg_of_nonpos_of_nonpos htv (by linarith [hneg hv])
    · simp [hQ0, htr0]
    · have hQv : 0 ≤ Q v := by rw [← hQ0]; exact hQ hv.le
      have htv : 0 ≤ tr (n : ℝ) (Q v) := by rw [← htr0]; exact tr_mono n hQv
      exact mul_nonneg htv (by linarith [hpos hv])
  have hbd : ∀ n : ℕ, ∫ v, tr n (Q v) * (v - Pb (kp Q) (Q v)) ∂gam ≤ 1 := fun n =>
    (truncation_energy_le hQ (Nat.cast_nonneg n)).2.trans (stein_bound_Pbd hQm).2
  have hlim : ∀ᵐ v ∂gam, Tendsto (fun n : ℕ => tr n (Q v) * (v - Pb (kp Q) (Q v))) atTop
      (𝓝 (Q v * (v - Pb (kp Q) (Q v)))) := by
    refine Eventually.of_forall fun v => ?_
    refine Tendsto.mul_const _ ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_ge |Q v|
    filter_upwards [eventually_ge_atTop n0] with n hn
    have h1 : |Q v| ≤ (n : ℝ) := hn0.trans (by exact_mod_cast hn)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    unfold tr; rw [min_eq_right h3, max_eq_right h2]
  obtain ⟨hint, hle1⟩ := fatou_real
    (fun n => (truncation_energy_le hQ (Nat.cast_nonneg n)).1)
    htr_nn hbd (hQm.mul (measurable_id.sub hPm)).aestronglyMeasurable hlim
  exact ⟨hint, integral_nonneg_of_ae hnn, hle1⟩

/-- Odd nondecreasing solution of the Kyle equilibrium FOC `eq:ky_foc` at fee `z ≥ 0`. -/
def IsKyleSolution (N z : ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ v, Q (-v) = -Q v) ∧
  Monotone Q ∧
  (∀ᵐ v ∂gam, 0 < v →
    (0 < z ∧ v ≤ z → Q v = 0) ∧
    (z < v → Pb (kp Q) (Q v) + (1 / N) * Q v * Pbd (kp Q) (Q v) = v - z))

/-- **`lem:ky_energy` (second part)**: Every odd nondecreasing solution at fee `z ≥ 0`
    satisfies `p̄(Q(v)) ≤ v` a.e. on `v > 0`, `0 ≤ E[Q(V)(V - p̄(Q(V)))] ≤ 1`,
    and `E[Q(V)^2 p̄'(Q(V))] ≤ N`. -/
theorem lem_ky_energy_solution {N z : ℝ} (hN : 1 ≤ N) (hz : 0 ≤ z) {Q : ℝ → ℝ}
    (hsol : IsKyleSolution N z Q) :
    (∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v) ∧
    Integrable (fun v => Q v * (v - Pb (kp Q) (Q v))) gam ∧
    0 ≤ ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam ∧
    ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam ≤ 1 ∧
    Integrable (fun v => Q v ^ 2 * Pbd (kp Q) (Q v)) gam ∧
    ∫ v, Q v ^ 2 * Pbd (kp Q) (Q v) ∂gam ≤ N := by
  obtain ⟨hodd, hQ, hfoc⟩ := hsol
  have hNpos : 0 < N := by linarith
  have hQm := hQ.measurable
  have hQ0 : Q 0 = 0 := Q_zero_of_odd hodd
  have hPb0 : Pb (kp Q) 0 = 0 := by have := Pb_odd hodd 0; rw [neg_zero] at this; linarith
  have hle : ∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v := by
    filter_upwards [hfoc] with v hv hvpos
    rcases le_or_gt v z with hvz | hvz
    · have hzpos : 0 < z := lt_of_lt_of_le hvpos hvz
      rw [(hv hvpos).1 ⟨hzpos, hvz⟩, hPb0]; exact hvpos.le
    · have h1 := (hv hvpos).2 hvz
      have hQv : 0 ≤ Q v := by rw [← hQ0]; exact hQ hvpos.le
      have hPbd : 0 ≤ Pbd (kp Q) (Q v) := Pbd_nonneg hQ (Q v)
      have hterm : 0 ≤ (1 / N) * Q v * Pbd (kp Q) (Q v) := by positivity
      linarith
  obtain ⟨hint_E, hE0, hE1⟩ := lem_ky_energy_base hodd hQ hle
  -- Pointwise inequality `0 ≤ Q v ^ 2 * Pbd (kp Q) (Q v) ≤ N * (Q v * (v - Pb (kp Q) (Q v)))` a.e.
  have hpt_pos : ∀ᵐ v ∂gam, 0 < v →
      Q v ^ 2 * Pbd (kp Q) (Q v) ≤ N * (Q v * (v - Pb (kp Q) (Q v))) := by
    filter_upwards [hfoc] with v hv hvpos
    rcases le_or_gt v z with hvz | hvz
    · have hzpos : 0 < z := lt_of_lt_of_le hvpos hvz
      rw [(hv hvpos).1 ⟨hzpos, hvz⟩]; simp
    · have h1 := (hv hvpos).2 hvz
      have hQv : 0 ≤ Q v := by rw [← hQ0]; exact hQ hvpos.le
      have h2 : (1 / N) * Q v ^ 2 * Pbd (kp Q) (Q v) = Q v * (v - z - Pb (kp Q) (Q v)) := by
        linear_combination Q v * h1
      have h3 : Q v * (v - z - Pb (kp Q) (Q v)) ≤ Q v * (v - Pb (kp Q) (Q v)) := by
        nlinarith [mul_nonneg hz hQv]
      have h4 : (1 / N) * Q v ^ 2 * Pbd (kp Q) (Q v) ≤ Q v * (v - Pb (kp Q) (Q v)) := h2.le.trans h3
      have h5 := mul_le_mul_of_nonneg_left h4 hNpos.le
      have h6 : N * ((1 / N) * Q v ^ 2 * Pbd (kp Q) (Q v)) = Q v ^ 2 * Pbd (kp Q) (Q v) := by
        field_simp [hNpos.ne']
      linarith
  have hpt_neg : ∀ᵐ v ∂gam, v < 0 →
      Q v ^ 2 * Pbd (kp Q) (Q v) ≤ N * (Q v * (v - Pb (kp Q) (Q v))) := by
    have hsym : ∀ᵐ v ∂(gam.map fun x : ℝ => -x), 0 < v →
        Q v ^ 2 * Pbd (kp Q) (Q v) ≤ N * (Q v * (v - Pb (kp Q) (Q v))) := by
      rwa [gam_map_neg]
    have hpull := ae_of_ae_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) gam) hsym
    filter_upwards [hpull] with v hv hvneg
    have h1 := hv (neg_pos.2 hvneg)
    rw [hodd v, Pbd_even hodd, Pb_odd hodd] at h1
    have e1 : (-Q v) ^ 2 = Q v ^ 2 := neg_sq _
    have e2 : (-Q v) * (-v - -Pb (kp Q) (Q v)) = Q v * (v - Pb (kp Q) (Q v)) := by ring
    rw [e1, e2] at h1
    exact h1
  have hpt : ∀ᵐ v ∂gam, Q v ^ 2 * Pbd (kp Q) (Q v) ≤ N * (Q v * (v - Pb (kp Q) (Q v))) := by
    filter_upwards [hpt_pos, hpt_neg] with v hp hn
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · exact hn hv
    · simp [hQ0]
    · exact hp hv
  have hAm : Measurable fun v => Pbd (kp Q) (Q v) := (Pbd_cont (kp_EG hQm)).measurable.comp hQm
  have hint_Q2 : Integrable (fun v => Q v ^ 2 * Pbd (kp Q) (Q v)) gam := by
    refine (hint_E.const_mul N).mono' ((hQm.pow_const 2).mul hAm).aestronglyMeasurable ?_
    filter_upwards [hpt] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Pbd_nonneg hQ _))]
    exact hv
  have hQ2_le : ∫ v, Q v ^ 2 * Pbd (kp Q) (Q v) ∂gam ≤ N := by
    calc ∫ v, Q v ^ 2 * Pbd (kp Q) (Q v) ∂gam
        ≤ ∫ v, N * (Q v * (v - Pb (kp Q) (Q v))) ∂gam := integral_mono_ae hint_Q2 (hint_E.const_mul N) hpt
      _ = N * ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam := integral_const_mul _ _
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left hE1 hNpos.le
      _ = N := mul_one N
  exact ⟨hle, hint_E, hE0, hE1, hint_Q2, hQ2_le⟩

/-! ## Section 3: Cells, `β_i` summability, Gaussian tails, and Mills' ratio -/

/-- The `j`-th cell `J_j = {v ∈ [0, b] : j ≤ Q(v) < j + 1}`. -/
def cellSet (Q : ℝ → ℝ) (b : ℝ) (j : ℕ) : Set ℝ :=
  Icc 0 b ∩ Q ⁻¹' Ico (j : ℝ) (j + 1)

lemma cellSet_meas {Q : ℝ → ℝ} (hQ : Monotone Q) (b : ℝ) (j : ℕ) :
    MeasurableSet (cellSet Q b j) :=
  measurableSet_Icc.inter (hQ.measurable measurableSet_Ico)

lemma cellLen_eq_cellSet (Q : ℝ → ℝ) (b : ℝ) (j : ℕ) :
    cellLen Q b j = volume.real (cellSet Q b j) := rfl

/-- Window supremum `β_i = sup_{y ∈ [i - 2, i + 3]} B(y)`. -/
def cellBeta (Q : ℝ → ℝ) (i : ℕ) : ℝ :=
  sSup (B Q '' Icc ((i : ℝ) - 2) ((i : ℝ) + 3))

lemma B_le_cellBeta {Q : ℝ → ℝ} (hQ : Measurable Q) (i : ℕ) {y : ℝ}
    (hy : y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3)) : B Q y ≤ cellBeta Q i := by
  unfold cellBeta
  have hne : (Icc ((i : ℝ) - 2) ((i : ℝ) + 3)).Nonempty := ⟨i, by linarith, by linarith⟩
  have hbd : BddAbove (B Q '' Icc ((i : ℝ) - 2) ((i : ℝ) + 3)) :=
    (isCompact_Icc.image (B_continuous hQ)).bddAbove
  exact le_csSup hbd ⟨y, hy, rfl⟩

lemma cellBeta_nonneg {Q : ℝ → ℝ} (hQ : Measurable Q) (i : ℕ) : 0 ≤ cellBeta Q i :=
  (B_pos hQ (i : ℝ)).le.trans (B_le_cellBeta hQ i ⟨by linarith, by linarith⟩)

/-- Explicit pointwise window majorant `K(i, q) = exp(-max(|q - i| - 3, 0)^2 / 2)`. -/
def winMaj (i : ℕ) (q : ℝ) : ℝ :=
  exp (-(max (|q - (i : ℝ)| - 3) 0) ^ 2 / 2)

lemma gker_le_winMaj (i : ℕ) (q : ℝ) {y : ℝ} (hy : y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3)) :
    gker q y ≤ winMaj i q := by
  unfold gker winMaj
  rw [exp_le_exp]
  have hyi : |y - (i : ℝ)| ≤ 3 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 : |q - (i : ℝ)| - 3 ≤ |y - q| := by
    have htri : |q - (i : ℝ)| ≤ |q - y| + |y - (i : ℝ)| := by
      have : q - (i : ℝ) = (q - y) + (y - (i : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm q y] at htri
    linarith
  have h2 : max (|q - (i : ℝ)| - 3) 0 ≤ |y - q| := max_le h1 (abs_nonneg _)
  have h3 : (max (|q - (i : ℝ)| - 3) 0) ^ 2 ≤ (y - q) ^ 2 := by
    rw [← sq_abs (y - q)]
    exact pow_le_pow_left₀ (le_max_right _ _) h2 2
  linarith

lemma sum_winMaj_le (q : ℝ) (I : Finset ℕ) : ∑ i ∈ I, winMaj i q ≤ 20 := by
  set n : ℤ := ⌊q⌋ with hn
  have hnq1 : (n : ℝ) ≤ q := Int.floor_le q
  have hnq2 : q < (n : ℝ) + 1 := Int.lt_floor_add_one q
  -- Split `I` into `|(i : ℤ) - n| ≤ 4` (at most 9 elements) and `|(i : ℤ) - n| ≥ 5`.
  classical
  set I_near := I.filter fun i : ℕ => |(i : ℤ) - n| ≤ 4
  set I_far := I.filter fun i : ℕ => ¬ (|(i : ℤ) - n| ≤ 4)
  have hsplit : ∑ i ∈ I, winMaj i q = (∑ i ∈ I_near, winMaj i q) + ∑ i ∈ I_far, winMaj i q :=
    (Finset.sum_filter_add_sum_filter_not I (fun i : ℕ => |(i : ℤ) - n| ≤ 4) (fun i => winMaj i q)).symm
  rw [hsplit]
  have hnear_card : I_near.card ≤ 9 := by
    have hsub : I_near.image (fun i : ℕ => (i : ℤ)) ⊆ Finset.Icc (n - 4) (n + 4) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      have h1 := (Finset.mem_filter.1 hi).2
      rw [Finset.mem_Icc]
      exact ⟨by linarith [abs_le.1 h1], by linarith [abs_le.1 h1]⟩
    have hinj : Set.InjOn (fun i : ℕ => (i : ℤ)) (I_near : Set ℕ) := fun _ _ _ _ h => Int.ofNat.inj h
    have hc1 : I_near.card = (I_near.image (fun i : ℕ => (i : ℤ))).card := (Finset.card_image_of_injOn hinj).symm
    rw [hc1]
    calc (I_near.image (fun i : ℕ => (i : ℤ))).card
        ≤ (Finset.Icc (n - 4) (n + 4)).card := Finset.card_le_card hsub
      _ = 9 := by rw [Int.card_Icc]; omega
  have hnear_sum : ∑ i ∈ I_near, winMaj i q ≤ 9 := by
    calc ∑ i ∈ I_near, winMaj i q
        ≤ ∑ _i ∈ I_near, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          unfold winMaj; rw [exp_le_one_iff]; nlinarith [sq_nonneg (max (|q - (i : ℝ)| - 3) 0)]
      _ = (I_near.card : ℝ) := by simp
      _ ≤ 9 := by exact_mod_cast hnear_card
  -- For far elements, `d = Int.natAbs ((i : ℤ) - n) ≥ 5`, and `winMaj i q ≤ (exp (-1/2))^(d - 4)`.
  have hfar_term : ∀ i ∈ I_far, winMaj i q ≤ (exp (-(1 / 2 : ℝ))) ^ (Int.natAbs ((i : ℤ) - n) - 4) := by
    intro i hi
    have hgt : 4 < |(i : ℤ) - n| := not_le.1 (Finset.mem_filter.1 hi).2
    set d : ℕ := Int.natAbs ((i : ℤ) - n) with hd
    have hd5 : 5 ≤ d := by
      have h1 : (d : ℤ) = |(i : ℤ) - n| := Int.natCast_natAbs _
      omega
    have hq_dist : (d : ℝ) - 1 ≤ |q - (i : ℝ)| := by
      have hd_eq : (d : ℝ) = |(i : ℝ) - (n : ℝ)| := by
        have h0 : (d : ℤ) = |(i : ℤ) - n| := Int.natCast_natAbs ((i : ℤ) - n)
        have h1 : ((d : ℤ) : ℝ) = (|(i : ℤ) - n| : ℝ) := by exact_mod_cast h0
        simpa [Int.cast_abs, Int.cast_sub] using h1
      have htri : |(i : ℝ) - (n : ℝ)| ≤ |(i : ℝ) - q| + |q - (n : ℝ)| := by
        have : (i : ℝ) - (n : ℝ) = ((i : ℝ) - q) + (q - (n : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      have hqn : |q - (n : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_sub_comm (i : ℝ) q] at htri
      linarith
    have hm1 : (1 : ℝ) ≤ (d - 4 : ℕ) := by
      have : 1 ≤ d - 4 := by omega
      exact_mod_cast this
    have hm_le : ((d - 4 : ℕ) : ℝ) ≤ max (|q - (i : ℝ)| - 3) 0 := by
      have hcast : ((d - 4 : ℕ) : ℝ) = (d : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]
      exact le_max_of_le_left (by linarith)
    have hsq : ((d - 4 : ℕ) : ℝ) ≤ (max (|q - (i : ℝ)| - 3) 0) ^ 2 := by
      calc ((d - 4 : ℕ) : ℝ) ≤ ((d - 4 : ℕ) : ℝ) ^ 2 := by nlinarith
        _ ≤ (max (|q - (i : ℝ)| - 3) 0) ^ 2 := pow_le_pow_left₀ (by positivity) hm_le 2
    unfold winMaj
    rw [← exp_nat_mul, exp_le_exp]
    linarith
  -- Group `I_far` by `m = d - 4`: at most 2 elements of `I_far` map to each `m ≥ 1`.
  have hfar_sum : ∑ i ∈ I_far, winMaj i q ≤ 11 := by
    set r : ℝ := exp (-(1 / 2 : ℝ))
    have hr0 : 0 ≤ r := (exp_pos _).le
    have hr_lt : r < 1 := by unfold r; rw [exp_lt_one_iff]; norm_num
    have hr_le : r ≤ 2 / 3 := by
      have h1 : (3 / 2 : ℝ) ≤ exp (1 / 2 : ℝ) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
      have h2 : exp (-(1 / 2 : ℝ)) = (exp (1 / 2 : ℝ))⁻¹ := exp_neg _
      rw [show r = exp (-(1 / 2 : ℝ)) from rfl, h2]
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith
    set M := I_far.sup (fun i => Int.natAbs ((i : ℤ) - n) - 4) + 1
    have hbound : ∑ i ∈ I_far, winMaj i q ≤
        ∑ i ∈ I_far, r ^ (Int.natAbs ((i : ℤ) - n) - 4) := Finset.sum_le_sum hfar_term
    -- Split `I_far` into `(i : ℤ) ≥ n` and `(i : ℤ) < n`, on each of which `i ↦ d - 4` is injective!
    set I_pos := I_far.filter fun i : ℕ => n ≤ (i : ℤ)
    set I_neg := I_far.filter fun i : ℕ => ¬ (n ≤ (i : ℤ))
    have hsp2 : ∑ i ∈ I_far, r ^ (Int.natAbs ((i : ℤ) - n) - 4) =
        (∑ i ∈ I_pos, r ^ (Int.natAbs ((i : ℤ) - n) - 4)) +
        (∑ i ∈ I_neg, r ^ (Int.natAbs ((i : ℤ) - n) - 4)) :=
      (Finset.sum_filter_add_sum_filter_not I_far (fun i : ℕ => n ≤ (i : ℤ)) _).symm
    have hgeom : ∀ (S : Finset ℕ), (∀ i ∈ S, 5 ≤ Int.natAbs ((i : ℤ) - n)) →
        Set.InjOn (fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4) (S : Set ℕ) →
        ∑ i ∈ S, r ^ (Int.natAbs ((i : ℤ) - n) - 4) ≤ 3 := by
      intro S hS5 hinj
      rw [← Finset.sum_image (f := fun m : ℕ => r ^ m) (g := fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4)
        (fun a ha b hb h => hinj ha hb h)]
      set K := (S.image fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4).sup id + 1
      have hsub : S.image (fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4) ⊆ Finset.range K := by
        intro m hm; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
      calc ∑ m ∈ S.image (fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4), r ^ m
          ≤ ∑ m ∈ Finset.range K, r ^ m := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr0 _)
        _ = (1 - r ^ K) / (1 - r) := by
            rw [geom_sum_eq hr_lt.ne K]
            have hne1 : r - 1 ≠ 0 := sub_ne_zero.2 hr_lt.ne
            have hne2 : 1 - r ≠ 0 := sub_ne_zero.2 hr_lt.ne'
            field_simp [hne1, hne2]; ring
        _ ≤ 1 / (1 - r) := by
          gcongr; linarith [pow_nonneg hr0 K]
        _ ≤ 1 / (1 - 2 / 3) := by gcongr
        _ = 3 := by norm_num
    have hp_5 : ∀ i ∈ I_pos, 5 ≤ Int.natAbs ((i : ℤ) - n) := by
      intro i hi
      have hgt : 4 < |(i : ℤ) - n| := not_le.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
      have hcast : ((Int.natAbs ((i : ℤ) - n) : ℕ) : ℤ) = |(i : ℤ) - n| := Int.natCast_natAbs _
      omega
    have hn_5 : ∀ i ∈ I_neg, 5 ≤ Int.natAbs ((i : ℤ) - n) := by
      intro i hi
      have hgt : 4 < |(i : ℤ) - n| := not_le.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
      have hcast : ((Int.natAbs ((i : ℤ) - n) : ℕ) : ℤ) = |(i : ℤ) - n| := Int.natCast_natAbs _
      omega
    have hp_inj : Set.InjOn (fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4) (I_pos : Set ℕ) := by
      intro a ha b hb hab
      have ha1 : n ≤ (a : ℤ) := (Finset.mem_filter.1 ha).2
      have hb1 : n ≤ (b : ℤ) := (Finset.mem_filter.1 hb).2
      have ha5 := hp_5 a ha
      have hb5 := hp_5 b hb
      have hca : ((Int.natAbs ((a : ℤ) - n) : ℕ) : ℤ) = (a : ℤ) - n := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      have hcb : ((Int.natAbs ((b : ℤ) - n) : ℕ) : ℤ) = (b : ℤ) - n := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      dsimp only at hab
      omega
    have hn_inj : Set.InjOn (fun i : ℕ => Int.natAbs ((i : ℤ) - n) - 4) (I_neg : Set ℕ) := by
      intro a ha b hb hab
      have ha1 : (a : ℤ) < n := not_le.1 (Finset.mem_filter.1 ha).2
      have hb1 : (b : ℤ) < n := not_le.1 (Finset.mem_filter.1 hb).2
      have ha5 := hn_5 a ha
      have hb5 := hn_5 b hb
      have hca : ((Int.natAbs ((a : ℤ) - n) : ℕ) : ℤ) = n - (a : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
      have hcb : ((Int.natAbs ((b : ℤ) - n) : ℕ) : ℤ) = n - (b : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
      dsimp only at hab
      omega
    have h1 := hgeom I_pos hp_5 hp_inj
    have h2 := hgeom I_neg hn_5 hn_inj
    linarith
  linarith

/-- Uniform summability of window suprema: `∑_{i ∈ I} β_i ≤ 20` for every measurable `Q` and `I`. -/
theorem sum_cellBeta_le {Q : ℝ → ℝ} (hQ : Measurable Q) (I : Finset ℕ) :
    ∑ i ∈ I, cellBeta Q i ≤ 20 := by
  have hwin_int : ∀ i : ℕ, Integrable (fun v => winMaj i (Q v)) gam := fun i =>
    (integrable_const (1 : ℝ)).mono' (by unfold winMaj; fun_prop)
      (Eventually.of_forall fun v => by
        unfold winMaj
        rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
        nlinarith [sq_nonneg (max (|Q v - (i : ℝ)| - 3) 0)])
  have hbeta_le : ∀ i : ℕ, cellBeta Q i ≤ ∫ v, winMaj i (Q v) ∂gam := by
    intro i
    unfold cellBeta
    have hne : (B Q '' Icc ((i : ℝ) - 2) ((i : ℝ) + 3)).Nonempty :=
      ⟨B Q i, i, ⟨by linarith, by linarith⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact integral_mono (gker_integrable hQ y) (hwin_int i) (fun v => gker_le_winMaj i (Q v) hy)
  calc ∑ i ∈ I, cellBeta Q i
      ≤ ∑ i ∈ I, ∫ v, winMaj i (Q v) ∂gam := Finset.sum_le_sum fun i _ => hbeta_le i
    _ = ∫ v, (∑ i ∈ I, winMaj i (Q v)) ∂gam := (integral_finsetSum I fun i _ => hwin_int i).symm
    _ ≤ ∫ _v, (20 : ℝ) ∂gam := integral_mono (integrable_finsetSum I fun i _ => hwin_int i)
        (integrable_const 20) (fun v => sum_winMaj_le (Q v) I)
    _ = 20 := by simp

/-! ### Cell start points `v_j` and right-limit values `q_j` -/

/-- Left endpoint `v_j = inf {v : Q(v) ≥ j}`. -/
def cellStart (Q : ℝ → ℝ) (j : ℕ) : ℝ := sInf {v : ℝ | (j : ℝ) ≤ Q v}

lemma cellSet_nonempty_of_pos {Q : ℝ → ℝ} {b : ℝ} {j : ℕ} (h : 0 < cellLen Q b j) :
    (cellSet Q b j).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [cellLen_eq_cellSet, hemp, measureReal_empty] at h
  exact lt_irrefl 0 h

lemma cellStart_bddBelow {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {j : ℕ} (hj : 1 ≤ j) : BddBelow {v : ℝ | (j : ℝ) ≤ Q v} := by
  refine ⟨0, fun v hv => ?_⟩
  have hQ0 : Q 0 = 0 := Q_zero_of_odd hodd
  by_contra hlt
  have h1 : Q v ≤ 0 := by rw [← hQ0]; exact hQ (le_of_lt (not_le.1 hlt))
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hv' : (j : ℝ) ≤ Q v := hv
  linarith

lemma cellStart_nonneg' {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {j : ℕ} (hj : 1 ≤ j) (hne : {v : ℝ | (j : ℝ) ≤ Q v}.Nonempty) :
    0 ≤ cellStart Q j := by
  refine le_csInf hne fun v hv => ?_
  have hQ0 : Q 0 = 0 := Q_zero_of_odd hodd
  by_contra hlt
  have h1 : Q v ≤ 0 := by rw [← hQ0]; exact hQ (le_of_lt (not_le.1 hlt))
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hv' : (j : ℝ) ≤ Q v := hv
  linarith

lemma lt_cellStart_imp_Q_lt {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : v < cellStart Q j) : Q v < (j : ℝ) := by
  by_contra hge
  push Not at hge
  have h1 : cellStart Q j ≤ v := csInf_le (cellStart_bddBelow hodd hQ hj) hge
  linarith

lemma gt_cellStart_imp_Q_ge {Q : ℝ → ℝ} (hQ : Monotone Q)
    {j : ℕ} (hne : {v : ℝ | (j : ℝ) ≤ Q v}.Nonempty) {v : ℝ} (hv : cellStart Q j < v) :
    (j : ℝ) ≤ Q v := by
  obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt hne hv
  exact le_trans hw (hQ hwv.le)

lemma cellStart_mono {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hnek : {v : ℝ | (k : ℝ) ≤ Q v}.Nonempty) :
    cellStart Q j ≤ cellStart Q k := by
  refine le_csInf hnek fun v hv => csInf_le (cellStart_bddBelow hodd hQ hj) ?_
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  exact hjk'.trans hv

lemma cellSet_subset_Icc_len {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {b : ℝ} {j : ℕ} (hj : 1 ≤ j) (hpos : 0 < cellLen Q b j) :
    Ioo (cellStart Q j) (cellStart Q j + cellLen Q b j) ⊆ cellSet Q b j ∧
    cellSet Q b j ⊆ Icc (cellStart Q j) (cellStart Q j + cellLen Q b j) ∧
    cellStart Q j + cellLen Q b j ≤ b := by
  have hne := cellSet_nonempty_of_pos hpos
  have hne_ge : {v : ℝ | (j : ℝ) ≤ Q v}.Nonempty := let ⟨w, hw⟩ := hne; ⟨w, hw.2.1⟩
  have hbd_top : BddAbove (cellSet Q b j) := ⟨b, fun v hv => hv.1.2⟩
  set s := sSup (cellSet Q b j) with hs
  have hv_le : ∀ v ∈ cellSet Q b j, cellStart Q j ≤ v := fun v hv =>
    csInf_le (cellStart_bddBelow hodd hQ hj) hv.2.1
  have hv_le_s : ∀ v ∈ cellSet Q b j, v ≤ s := fun v hv => le_csSup hbd_top hv
  have hsub_Icc : cellSet Q b j ⊆ Icc (cellStart Q j) s := fun v hv => ⟨hv_le v hv, hv_le_s v hv⟩
  have hsub_Ioo : Ioo (cellStart Q j) s ⊆ cellSet Q b j := by
    intro v hv
    have hv0 : 0 ≤ v := (cellStart_nonneg' hodd hQ hj hne_ge).trans hv.1.le
    obtain ⟨u, hu, hvu⟩ := exists_lt_of_lt_csSup hne hv.2
    have hvb : v ≤ b := hvu.le.trans hu.1.2
    have hQlo : (j : ℝ) ≤ Q v := gt_cellStart_imp_Q_ge hQ hne_ge hv.1
    have hQhi : Q v < (j : ℝ) + 1 := (hQ hvu.le).trans_lt hu.2.2
    exact ⟨⟨hv0, hvb⟩, hQlo, hQhi⟩
  have hle_vs : cellStart Q j ≤ s := by
    obtain ⟨w, hw⟩ := hne; exact (hv_le w hw).trans (hv_le_s w hw)
  have hs_le_b : s ≤ b := csSup_le hne fun v hv => hv.1.2
  have hvol_eq : cellLen Q b j = s - cellStart Q j := by
    have h1 : volume.real (Ioo (cellStart Q j) s) ≤ cellLen Q b j :=
      measureReal_mono hsub_Ioo (measure_ne_top_of_subset (fun _ h => h.1) (by simp : volume (Icc 0 b) ≠ ⊤))
    have h2 : cellLen Q b j ≤ volume.real (Icc (cellStart Q j) s) :=
      measureReal_mono hsub_Icc (by simp)
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hle_vs)] at h1
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.2 hle_vs)] at h2
    linarith
  have hs_eq : s = cellStart Q j + cellLen Q b j := by linarith
  rw [← hs_eq]
  exact ⟨hsub_Ioo, hsub_Icc, hs_le_b⟩

lemma cellStart_sub_eq_cellLen_pred {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {b : ℝ} {j : ℕ} (hj : 2 ≤ j) (hpos : 0 < cellLen Q b j) :
    cellStart Q j - cellStart Q (j - 1) = cellLen Q b (j - 1) := by
  have hj1 : 1 ≤ j := by omega
  have hj1' : 1 ≤ j - 1 := by omega
  have hne := cellSet_nonempty_of_pos hpos
  have hne_j : {v : ℝ | (j : ℝ) ≤ Q v}.Nonempty := let ⟨w, hw⟩ := hne; ⟨w, hw.2.1⟩
  have hne_jm1 : {v : ℝ | ((j - 1 : ℕ) : ℝ) ≤ Q v}.Nonempty := by
    obtain ⟨w, hw⟩ := hne_j
    refine ⟨w, show ((j - 1 : ℕ) : ℝ) ≤ Q w from le_trans (by exact_mod_cast Nat.sub_le j 1) hw⟩
  have hle : cellStart Q (j - 1) ≤ cellStart Q j := cellStart_mono hodd hQ hj1' (by omega) hne_j
  have hv_le_b : cellStart Q j ≤ b := by
    obtain ⟨w, hw⟩ := hne
    exact (csInf_le (cellStart_bddBelow hodd hQ hj1) hw.2.1).trans hw.1.2
  have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub1 : Ioo (cellStart Q (j - 1)) (cellStart Q j) ⊆ cellSet Q b (j - 1) := by
    intro v hv
    have hv0 : 0 ≤ v := (cellStart_nonneg' hodd hQ hj1' hne_jm1).trans hv.1.le
    have hvb : v ≤ b := hv.2.le.trans hv_le_b
    have hQlo : ((j - 1 : ℕ) : ℝ) ≤ Q v := gt_cellStart_imp_Q_ge hQ hne_jm1 hv.1
    have hQhi : Q v < ((j - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; exact lt_cellStart_imp_Q_lt hodd hQ hj1 hv.2
    exact ⟨⟨hv0, hvb⟩, hQlo, hQhi⟩
  have hsub2 : cellSet Q b (j - 1) ⊆ Icc (cellStart Q (j - 1)) (cellStart Q j) := by
    intro v hv
    refine ⟨csInf_le (cellStart_bddBelow hodd hQ hj1') hv.2.1, ?_⟩
    refine le_csInf hne_j fun u hu => ?_
    have hlt : Q v < Q u := by
      have hv2 := hv.2.2
      rw [hcast] at hv2
      exact hv2.trans_le hu
    by_contra hcon
    have := hQ (le_of_lt (not_le.1 hcon))
    linarith
  have h1 : volume.real (Ioo (cellStart Q (j - 1)) (cellStart Q j)) ≤ cellLen Q b (j - 1) :=
    measureReal_mono hsub1 (measure_ne_top_of_subset (fun _ h => h.1) (by simp : volume (Icc 0 b) ≠ ⊤))
  have h2 : cellLen Q b (j - 1) ≤ volume.real (Icc (cellStart Q (j - 1)) (cellStart Q j)) :=
    measureReal_mono hsub2 (by simp)
  rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hle)] at h1
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.2 hle)] at h2
  linarith

/-- Right-limit order `q_j = inf {Q(v) : v ∈ (v_j, v_j + h_j)}` at the start of cell `j`. -/
def cellQ (Q : ℝ → ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  sInf (Q '' Ioo (cellStart Q j) (cellStart Q j + cellLen Q b j))

lemma cellQ_mem_and_Pb_le {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    (hle : ∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v)
    {b : ℝ} {j : ℕ} (hj : 1 ≤ j) (hpos : 0 < cellLen Q b j) :
    (j : ℝ) ≤ cellQ Q b j ∧ cellQ Q b j < (j : ℝ) + 1 ∧ Pb (kp Q) (cellQ Q b j) ≤ cellStart Q j := by
  obtain ⟨hIoo, _, _⟩ := cellSet_subset_Icc_len hodd hQ hj hpos
  set v0 := cellStart Q j
  set h := cellLen Q b j
  have hne : (Ioo v0 (v0 + h)).Nonempty := ⟨v0 + h / 2, by linarith, by linarith⟩
  have hbd : BddBelow (Q '' Ioo v0 (v0 + h)) := by
    refine ⟨(j : ℝ), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hIoo hw).2.1
  have hlo : (j : ℝ) ≤ cellQ Q b j := by
    refine le_csInf (hne.image Q) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hIoo hw).2.1
  have hhi : cellQ Q b j < (j : ℝ) + 1 := by
    obtain ⟨w, hw⟩ := hne
    exact (csInf_le hbd ⟨w, hw, rfl⟩).trans_lt (hIoo hw).2.2
  have hPb : Pb (kp Q) (cellQ Q b j) ≤ v0 := by
    by_contra hgt
    push Not at hgt
    set ε := min (h / 2) ((Pb (kp Q) (cellQ Q b j) - v0) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hvol_pos : 0 < volume (Ioo v0 (v0 + ε)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hgam_pos : 0 < gam (Ioo v0 (v0 + ε)) := by
      by_contra h0
      have hgam0 : gam (Ioo v0 (v0 + ε)) = 0 := le_antisymm (not_lt.1 h0) bot_le
      have hvol0 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hgam0
      exact hvol_pos.ne' hvol0
    have hgood_ae : ∀ᵐ v ∂(gam.restrict (Ioo v0 (v0 + ε))), 0 < v → Pb (kp Q) (Q v) ≤ v :=
      ae_restrict_of_ae hle
    have hne_good : ∃ w ∈ Ioo v0 (v0 + ε), 0 < w → Pb (kp Q) (Q w) ≤ w := by
      by_contra hall
      push Not at hall
      have hnull : gam (Ioo v0 (v0 + ε)) = 0 := by
        have h1 : ∀ᵐ v ∂(gam.restrict (Ioo v0 (v0 + ε))), False := by
          filter_upwards [hgood_ae, ae_restrict_mem measurableSet_Ioo] with v hv1 hv2
          obtain ⟨hw0, hwgt⟩ := hall v hv2
          exact not_le.2 hwgt (hv1 hw0)
        simpa [Measure.restrict_apply_univ] using (ae_iff.1 h1)
      exact hgam_pos.ne' hnull
    obtain ⟨w, hw, hwf⟩ := hne_good
    have hv0_nn : 0 ≤ v0 := cellStart_nonneg' hodd hQ hj ⟨w, (hIoo ⟨hw.1, hw.2.trans_le (by linarith [min_le_left (h / 2) ((Pb (kp Q) (cellQ Q b j) - v0) / 2)])⟩).2.1⟩
    have hw_pos : 0 < w := lt_of_le_of_lt hv0_nn hw.1
    have hw_in : w ∈ Ioo v0 (v0 + h) := ⟨hw.1, hw.2.trans_le (by linarith [min_le_left (h / 2) ((Pb (kp Q) (cellQ Q b j) - v0) / 2)])⟩
    have hq_le : cellQ Q b j ≤ Q w := csInf_le hbd ⟨w, hw_in, rfl⟩
    have h1 : Pb (kp Q) (cellQ Q b j) ≤ Pb (kp Q) (Q w) := Pb_mono hQ hq_le
    have h2 : Pb (kp Q) (Q w) ≤ w := hwf hw_pos
    have h3 : w < v0 + (Pb (kp Q) (cellQ Q b j) - v0) / 2 :=
      hw.2.trans_le (by linarith [min_le_right (h / 2) ((Pb (kp Q) (cellQ Q b j) - v0) / 2)])
    linarith
  exact ⟨hlo, hhi, hPb⟩

/-! ### Gaussian tail integral, conditional moment bound, Mills' ratio, and `psi_bound_Ioi` -/

lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

lemma phi_even (x : ℝ) : phi (-x) = phi x := by unfold phi; simp

lemma phi_tendsto_atTop : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have h2 : Tendsto (fun x : ℝ => exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun x => by
      dsimp only [Function.comp_apply]; congr 1; ring
  have h3 := h2.const_mul (√(2 * Real.pi))⁻¹
  rw [mul_zero] at h3
  exact h3

lemma phi_tendsto_atBot : Tendsto phi atBot (𝓝 0) := by
  have h := phi_tendsto_atTop.comp tendsto_neg_atBot_atTop
  exact h.congr fun x => phi_even x

/-- Exact Gaussian tail first moment: `∫_{|v| > R} |v| dγ = 2 φ(R) ≤ exp(-R^2 / 2)`. -/
lemma integral_abs_tail_gam_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ v in {v : ℝ | R < |v|}, |v| ∂gam ≤ exp (-R ^ 2 / 2) := by
  have hS : MeasurableSet {v : ℝ | R < |v|} := measurableSet_lt measurable_const measurable_id.abs
  have hdecomp : {v : ℝ | R < |v|} = Ioi R ∪ Iio (-R) := by
    ext v; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi R) (Iio (-R)) := Set.disjoint_left.2 fun v h1 h2 => by linarith [mem_Ioi.1 h1, mem_Iio.1 h2]
  have hint_abs : Integrable (fun v : ℝ => |v| * phi v) volume := by
    have h1 : Integrable (fun v : ℝ => |v|) gam := EG.id.integrable.abs
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun v => ?_)
    simp [toReal_gaussianPDF, gaussianPDFReal, phi]
  have hgam_eq : ∫ v in {v : ℝ | R < |v|}, |v| ∂gam = ∫ v in {v : ℝ | R < |v|}, |v| * phi v := by
    rw [← integral_indicator hS, integral_gam, ← integral_indicator hS]
    congr 1; ext v; by_cases hv : v ∈ {v : ℝ | R < |v|} <;> simp [hv]
  rw [hgam_eq, hdecomp, setIntegral_union hdisj measurableSet_Iio hint_abs.integrableOn hint_abs.integrableOn]
  have hpos_int : ∫ v in Ioi R, |v| * phi v = phi R := by
    have hcongr : ∫ v in Ioi R, |v| * phi v = ∫ v in Ioi R, v * phi v :=
      setIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [abs_of_pos (lt_of_le_of_lt hR hv)]
    rw [hcongr]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := R) (f := fun v => -phi v) (f' := fun v => v * phi v)
      (m := 0) (fun v _ => (phi_deriv v).neg.congr_deriv (by ring))
      (by
        refine hint_abs.integrableOn.congr_fun (fun v hv => ?_) measurableSet_Ioi
        dsimp only; rw [abs_of_pos (lt_of_le_of_lt hR hv)])
      (by simpa using phi_tendsto_atTop.neg)
    linarith
  have hneg_int : ∫ v in Iio (-R), |v| * phi v = phi R := by
    rw [← integral_Iic_eq_integral_Iio]
    have hcongr : ∫ v in Iic (-R), |v| * phi v = ∫ v in Iic (-R), (-v) * phi v :=
      setIntegral_congr_fun measurableSet_Iic fun v hv => by rw [abs_of_nonpos (le_trans hv (by linarith))]
    rw [hcongr]
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := -R) (f := phi) (f' := fun v => (-v) * phi v)
      (m := 0) (fun v _ => (phi_deriv v).congr_deriv (by ring))
      (by
        refine hint_abs.integrableOn.congr_fun (fun v hv => ?_) measurableSet_Iic
        dsimp only; rw [abs_of_nonpos (le_trans hv (by linarith))])
      phi_tendsto_atBot
    rw [phi_even] at hftc
    linarith
  rw [hpos_int, hneg_int]
  unfold phi
  have hpi : 2 ≤ √(2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hcoef : 2 * (√(2 * Real.pi))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc (√(2 * Real.pi))⁻¹ * exp (-R ^ 2 / 2) + (√(2 * Real.pi))⁻¹ * exp (-R ^ 2 / 2)
      = (2 * (√(2 * Real.pi))⁻¹) * exp (-R ^ 2 / 2) := by ring
    _ ≤ 1 * exp (-R ^ 2 / 2) := mul_le_mul_of_nonneg_right hcoef (exp_pos _).le
    _ = exp (-R ^ 2 / 2) := one_mul _

lemma gam_real_tail_le {R : ℝ} (hR : 1 ≤ R) :
    gam.real {v : ℝ | R < |v|} ≤ exp (-R ^ 2 / 2) := by
  have hS : MeasurableSet {v : ℝ | R < |v|} := measurableSet_lt measurable_const measurable_id.abs
  have h1 : gam.real {v : ℝ | R < |v|} = ∫ _v in {v : ℝ | R < |v|}, (1 : ℝ) ∂gam := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1]
  have h2 : ∫ _v in {v : ℝ | R < |v|}, (1 : ℝ) ∂gam ≤ ∫ v in {v : ℝ | R < |v|}, |v| ∂gam := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) EG.id.integrable.abs.integrableOn hS fun v hv => ?_
    exact le_trans hR (le_of_lt hv)
  exact h2.trans (integral_abs_tail_gam_le (by linarith))

/-- Universal conditional first-moment bound: `∫ |v| dμ_y ≤ √(2 (-log B(y))) + 1`. -/
lemma condLaw_abs_moment_le {Q : ℝ → ℝ} (hQ : Measurable Q) (y : ℝ) :
    ∫ v, |v| ∂(condLaw Q y) ≤ √(2 * (-log (B Q y))) + 1 := by
  have := condLaw_isProb hQ y
  have hBpos : 0 < B Q y := B_pos hQ y
  have hBle1 : B Q y ≤ 1 := B_le_one hQ y
  have hlog_nn : 0 ≤ -log (B Q y) := neg_nonneg.2 (Real.log_nonpos hBpos.le hBle1)
  set R := √(2 * (-log (B Q y))) with hRdef
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * (-log (B Q y)) := Real.sq_sqrt (by positivity)
  have hexpR : exp (-R ^ 2 / 2) = B Q y := by
    rw [hR_sq, show -(2 * -log (B Q y)) / 2 = log (B Q y) by ring, exp_log hBpos]
  set S : Set ℝ := {v : ℝ | R < |v|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.abs
  have hpt : ∀ v : ℝ, |v| ≤ R + S.indicator (fun v => |v|) v := by
    intro v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]; linarith
    · rw [indicator_of_notMem hv, add_zero]; exact not_lt.1 hv
  have hint_lhs : Integrable (fun v : ℝ => |v|) (condLaw Q y) :=
    ((memLp_id_condLaw hQ y).integrable (by norm_num)).abs
  have hint_ind : Integrable (S.indicator fun v : ℝ => |v|) (condLaw Q y) :=
    hint_lhs.indicator hS
  have h1 : ∫ v, |v| ∂(condLaw Q y) ≤ R + ∫ v, S.indicator (fun v => |v|) v ∂(condLaw Q y) := by
    have hsum_int : Integrable (fun v => R + S.indicator (fun v => |v|) v) (condLaw Q y) :=
      (integrable_const R).add hint_ind
    have h := integral_mono hint_lhs hsum_int hpt
    rw [integral_add (integrable_const R) hint_ind, integral_const] at h
    simpa using h
  have h2 : ∫ v, S.indicator (fun v => |v|) v ∂(condLaw Q y) ≤ 1 := by
    rw [integral_condLaw hQ y, div_le_one hBpos]
    have h3 : ∫ v, S.indicator (fun v => |v|) v * gker (Q v) y ∂gam ≤
        ∫ v in S, |v| ∂gam := by
      rw [← integral_indicator hS]
      refine integral_mono ((integrable_condLaw_iff hQ y).1 hint_ind) (EG.id.integrable.abs.indicator hS) fun v => ?_
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv]
        exact mul_le_of_le_one_right (abs_nonneg _) (gker_le_one _ _)
      · simp [indicator_of_notMem hv]
    exact h3.trans ((integral_abs_tail_gam_le hR_nn).trans hexpR.le)
  linarith

/-- Elementary Mills' ratio on `[-T, s]` for `s ≤ -1`: `∫_{-T}^s φ(u) du ≤ φ(s)`. -/
lemma mills_ratio_Icc {T s : ℝ} (hTs : -T ≤ s) (hs : s ≤ -1) :
    ∫ u in (-T)..s, phi u ≤ phi s := by
  have hcont : Continuous phi := by unfold phi; fun_prop
  have hcont' : Continuous (fun u => -u * phi u) := continuous_id.neg.mul hcont
  have h1 : ∫ u in (-T)..s, phi u ≤ ∫ u in (-T)..s, (-u * phi u) := by
    refine intervalIntegral.integral_mono_on hTs (hcont.intervalIntegrable _ _)
      (hcont'.intervalIntegrable _ _) fun u hu => ?_
    have hu1 : 1 ≤ -u := by linarith [hu.2]
    nlinarith [phi_pos u]
  have hftc : ∫ u in (-T)..s, (-u * phi u) = phi s - phi (-T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => phi_deriv u) (hcont'.intervalIntegrable _ _)
  linarith [phi_pos (-T)]

/-- Open-tail variant of `V77KyleLocal.psi_bound`: if `Q` jumps by `≥ 1` from `{v < a}` to `{v > c}` (`a ≤ c`),
    then `μ(V > c) * E[(a - V)_+] ≤ Cov_μ(V, Q)`. -/
theorem psi_bound_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : ℝ → ℝ} (hQ : Monotone Q)
    (h2 : MemLp Q 2 μ) (hid : MemLp (fun x : ℝ => x) 2 μ) {a c : ℝ}
    (hac : a ≤ c) (h : ∀ x y, c < x → y < a → 1 ≤ Q x - Q y) :
    μ.real (Ioi c) * ∫ y, max (a - y) 0 ∂μ ≤ cov2 μ (fun x => x) Q := by
  have hint := cov2_integrable hid h2
  have hi : Integrable (fun x : ℝ => x) μ := hid.integrable (by norm_num)
  have hpsi : Integrable (fun y : ℝ => max (a - y) 0) μ := ((integrable_const a).sub hi).pos_part
  have hI : Integrable ((Ioi c).indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator measurableSet_Ioi
  have e0 : ∫ x, (Ioi c).indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real (Ioi c) := by
    rw [integral_indicator_const _ measurableSet_Ioi]; simp
  have a1 : Integrable (fun p : ℝ × ℝ => (Ioi c).indicator (fun _ => (1 : ℝ)) p.1 * max (a - p.2) 0) (μ.prod μ) :=
    hI.mul_prod hpsi
  have a2 : Integrable (fun p : ℝ × ℝ => max (a - p.1) 0 * (Ioi c).indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) :=
    hpsi.mul_prod hI
  have half : ∀ x y : ℝ, (Ioi c).indicator (fun _ => (1 : ℝ)) x * max (a - y) 0 ≤ max ((x - y) * (Q x - Q y)) 0 := by
    intro x y
    by_cases hx : x ∈ Ioi c
    · rw [indicator_of_mem hx, one_mul]
      rcases lt_or_ge y a with hy | hy
      · have h3 := h x y hx hy
        have hx' : c < x := hx
        rw [max_eq_left (by linarith)]
        refine le_max_of_le_left ?_
        nlinarith
      · rw [max_eq_right (by linarith)]; exact le_max_right _ _
    · rw [indicator_of_notMem hx, zero_mul]; exact le_max_right _ _
  have key : ∀ p : ℝ × ℝ, (Ioi c).indicator (fun _ => (1 : ℝ)) p.1 * max (a - p.2) 0
      + max (a - p.1) 0 * (Ioi c).indicator (fun _ => (1 : ℝ)) p.2 ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
    intro p
    have hnn : 0 ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
      rcases le_total p.1 p.2 with h | h
      · have := hQ h; nlinarith
      · have := hQ h; nlinarith
    rcases lt_or_ge c p.1 with hx | hx
    · have z1 : max (a - p.1) 0 = 0 := max_eq_right (by linarith)
      have := half p.1 p.2
      rw [z1, zero_mul, add_zero]; rwa [max_eq_left hnn] at this
    · have z1 : (Ioi c).indicator (fun _ => (1 : ℝ)) p.1 = 0 := indicator_of_notMem (by simpa using hx) _
      have := half p.2 p.1
      rw [z1, zero_mul, zero_add, mul_comm]
      have e : (p.2 - p.1) * (Q p.2 - Q p.1) = (p.1 - p.2) * (Q p.1 - Q p.2) := by ring
      rwa [e, max_eq_left hnn] at this
  have h3 := integral_mono (a1.add a2) hint key
  rw [integral_add' a1 a2, integral_prod_mul ((Ioi c).indicator fun _ => (1 : ℝ)) (fun y : ℝ => max (a - y) 0),
    integral_prod_mul (fun y : ℝ => max (a - y) 0) ((Ioi c).indicator fun _ => (1 : ℝ)), e0] at h3
  unfold cov2; nlinarith

/-! ## Section 4: `eq:ky_mass`, One-cell step (`eq:ky_alt`), and the Claim -/

/-- **`eq:ky_mass`**: For `j ∈ {i - 2, i - 1, i}` and `y ∈ W_i = [i - 2, i + 3]`,
    `μ_y(J_j) ≥ (φ(b) e^{-25/2}) h_j / β_i`. -/
lemma eq_ky_mass {Q : ℝ → ℝ} (hQ : Monotone Q) {b : ℝ} {i j : ℕ}
    (hji1 : i - 2 ≤ j) (hji2 : j ≤ i) (hi2 : 2 ≤ i)
    {y : ℝ} (hy : y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3)) :
    (phi b * exp (-25 / 2)) * cellLen Q b j / cellBeta Q i ≤ (condLaw Q y).real (cellSet Q b j) := by
  have hQm := hQ.measurable
  rw [condLaw_real_apply hQm y (cellSet_meas hQ b j)]
  have hBpos : 0 < B Q y := B_pos hQm y
  have hBle : B Q y ≤ cellBeta Q i := B_le_cellBeta hQm i hy
  have hbetapos : 0 < cellBeta Q i := lt_of_lt_of_le hBpos hBle
  have hnum : phi b * exp (-25 / 2) * cellLen Q b j ≤ ∫ v in cellSet Q b j, gker (Q v) y ∂gam := by
    have hgam_set : ∫ v in cellSet Q b j, gker (Q v) y ∂gam =
        ∫ v in cellSet Q b j, gker (Q v) y * phi v := by
      rw [← integral_indicator (cellSet_meas hQ b j), integral_gam,
        ← integral_indicator (cellSet_meas hQ b j)]
      congr 1; ext v; by_cases hv : v ∈ cellSet Q b j <;> simp [hv]
    rw [hgam_set]
    have hfin : volume (cellSet Q b j) ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ h => h.1) (by simp : volume (Icc 0 b) ≠ ⊤)
    have hconst : phi b * exp (-25 / 2) * cellLen Q b j =
        ∫ _v in cellSet Q b j, (phi b * exp (-25 / 2)) := by
      rw [setIntegral_const, smul_eq_mul, cellLen_eq_cellSet]; ring
    rw [hconst]
    have hint_rhs : IntegrableOn (fun v => gker (Q v) y * phi v) (cellSet Q b j) volume := by
      have h1 : Integrable (fun v => gker (Q v) y * phi v) volume := by
        have hg := gker_integrable hQm y
        rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
        refine hg.congr (ae_of_all _ fun v => ?_)
        simp [toReal_gaussianPDF, gaussianPDFReal, phi]
      exact h1.integrableOn
    refine setIntegral_mono_on (integrableOn_const hfin) hint_rhs (cellSet_meas hQ b j) fun v hv => ?_
    have hphi_le : phi b ≤ phi v := by
      unfold phi
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have := pow_le_pow_left₀ hv.1.1 hv.1.2 2; linarith
    have hj_lo : (i : ℝ) - 2 ≤ (j : ℝ) := by
      have : ((i - 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hji1
      rw [Nat.cast_sub hi2] at this; push_cast at this; linarith
    have hj_hi : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji2
    have hdiff : |y - Q v| ≤ 5 := abs_le.2 ⟨by linarith [hy.1, hv.2.2], by linarith [hy.2, hv.2.1]⟩
    have hg_le : exp (-25 / 2) ≤ gker (Q v) y := by
      unfold gker; rw [exp_le_exp]
      have hsq : (y - Q v) ^ 2 ≤ 25 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y - Q v)]
      linarith
    have := mul_le_mul hg_le hphi_le (phi_pos b).le (gker_pos _ _).le
    linarith
  calc (phi b * exp (-25 / 2)) * cellLen Q b j / cellBeta Q i
      ≤ (∫ v in cellSet Q b j, gker (Q v) y ∂gam) / cellBeta Q i := by gcongr
    _ ≤ (∫ v in cellSet Q b j, gker (Q v) y ∂gam) / B Q y := by
        gcongr
        exact setIntegral_nonneg (cellSet_meas hQ b j) fun v _ => (gker_pos _ _).le

/-- Fubini triangle bound with Mills' ratio:
    for continuous `f ≥ 0` and `-T ≤ -1`,
    `∫_{[-T, -1]} φ(u) (∫_u^{-1} f(s) ds) du ≤ ∫_{[-T, -1]} f(s) φ(s) ds`. -/
lemma fubini_mills_triangle {T : ℝ} (_hT : 1 ≤ T) {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ s, 0 ≤ f s) :
    ∫ u in Icc (-T) (-1), phi u * (∫ s in u..(-1), f s) ≤
      ∫ s in Icc (-T) (-1), f s * phi s := by
  set S := Icc (-T) (-1)
  have hS : MeasurableSet S := measurableSet_Icc
  set μ : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure μ := ⟨by simp [μ, S]⟩
  have hF_meas : Measurable fun p : ℝ × ℝ => if p.1 ≤ p.2 then phi p.1 * f p.2 else 0 := by
    have hphi : Continuous phi := by unfold phi; fun_prop
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hphi.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)) measurable_const
  have hF_int : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then phi p.1 * f p.2 else 0) (μ.prod μ) := by
    have hphi : Continuous phi := by unfold phi; fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => phi p.1 * f p.2) ((hphi.comp continuous_fst).mul (hf.comp continuous_snd)).continuousOn
    refine (integrable_const (max C 0)).mono' hF_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ S ×ˢ S := by
      have h1 : ∀ᵐ x ∂μ, x ∈ S := ae_restrict_mem hS
      have h2 : (μ.prod μ) ((S ×ˢ S)ᶜ) = 0 := by
        have hsub : (S ×ˢ S)ᶜ ⊆ (Sᶜ ×ˢ univ) ∪ (univ ×ˢ Sᶜ) := by
          intro p hp; simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ, true_and, and_true] at hp ⊢; exact hp
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod]; simp [μ, hS]
        · rw [Measure.prod_prod]; simp [μ, hS]
      exact ae_iff.2 h2
    filter_upwards [hmem] with p hp
    by_cases hle : p.1 ≤ p.2
    · rw [ite_eq_left hle]; exact (hC p hp).trans (le_max_left _ _)
    · rw [ite_eq_right hle, norm_zero]; exact le_max_right _ _
  have hL : ∫ u in S, phi u * (∫ s in u..(-1), f s) =
      ∫ u, ∫ s, (if u ≤ s then phi u * f s else 0) ∂μ ∂μ := by
    change ∫ u, phi u * (∫ s in u..(-1), f s) ∂μ = _
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hS] with u hu
    rw [intervalIntegral.integral_of_le hu.2, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    have hset : S ∩ Ici u = Icc u (-1) := by
      ext s; simp only [S, mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hu.1.trans h.1, h.2⟩, h.1⟩⟩
    have h2 : ∫ s in Icc u (-1), phi u * f s = ∫ s, (Ici u).indicator (fun s => phi u * f s) s ∂μ := by
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, inter_comm, hset]
    rw [h2]
    congr 1
  rw [hL, integral_integral_swap hF_int]
  have hR_eq : ∀ s ∈ S, ∫ u, (if u ≤ s then phi u * f s else 0) ∂μ = f s * (∫ u in (-T)..s, phi u) := by
    intro s hs
    have hset : S ∩ Iic s = Icc (-T) s := by
      ext u; simp only [S, mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    have h1 : (fun u => if u ≤ s then phi u * f s else 0) = (Iic s).indicator (fun u => phi u * f s) := by
      ext u; by_cases h : u ≤ s <;> simp [h]
    rw [h1, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_mul_const, mul_comm]
  have hphi_c : Continuous phi := by unfold phi; fun_prop
  have hint_R : Integrable (fun s => f s * phi s) μ := (hf.mul hphi_c).integrableOn_Icc
  have hint_L : Integrable (fun s => ∫ u, (if u ≤ s then phi u * f s else 0) ∂μ) μ :=
    hF_int.integral_prod_right
  refine integral_mono_ae hint_L hint_R ?_
  filter_upwards [ae_restrict_mem hS] with s hs
  rw [hR_eq s hs]
  exact mul_le_mul_of_nonneg_left (mills_ratio_Icc hs.1 hs.2) (hnn s)

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma gam_real_Icc_m1_1 : 2 * phi 1 ≤ gam.real (Icc (-1 : ℝ) 1) := by
  have h1 : gam.real (Icc (-1 : ℝ) 1) = ∫ u in Icc (-1 : ℝ) 1, phi u := by
    have h := setIntegral_const (μ := gam) (s := Icc (-1 : ℝ) 1) (1 : ℝ)
    rw [smul_eq_mul, mul_one] at h
    rw [← h, ← integral_indicator measurableSet_Icc, integral_gam, ← integral_indicator measurableSet_Icc]
    congr 1; ext u; by_cases hu : u ∈ Icc (-1 : ℝ) 1 <;> simp [hu]
  rw [h1]
  have hconst : 2 * phi 1 = ∫ _u in Icc (-1 : ℝ) 1, phi 1 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
  rw [hconst]
  refine setIntegral_mono_on (integrableOn_const (by simp))
    (by unfold phi; fun_prop : Continuous phi).integrableOn_Icc measurableSet_Icc fun u hu => ?_
  unfold phi; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  linarith

/-- Pointwise lower bound on `R_j(y) = ∫ (v - v_j)_+ dμ_y` when `y ∈ [j - 1, j + 2]`
    and `μ_y(J_j) ≥ ϑ`. -/
lemma one_cell_R_pt_lb {Q : ℝ → ℝ} (hodd : ∀ v, Q (-v) = -Q v) (hQ : Monotone Q)
    {b : ℝ} {j : ℕ} (hj : 1 ≤ j) (hhj_pos : 0 < cellLen Q b j)
    {y ϑ : ℝ} (hy : y ∈ Icc ((j : ℝ) - 1) ((j : ℝ) + 2))
    (hmy : ϑ ≤ (condLaw Q y).real (cellSet Q b j)) :
    (1 / (4 * exp (b ^ 2 / 2 + 9 / 2))) * ϑ * cellLen Q b j ≤
      ∫ v, max (v - cellStart Q j) 0 ∂(condLaw Q y) := by
  have hQm := hQ.measurable
  set v_j := cellStart Q j
  set h_j := cellLen Q b j
  set K_dens : ℝ := exp (b ^ 2 / 2 + 9 / 2)
  set α : ℝ := 1 / (2 * K_dens)
  have hα_pos : 0 < α := by positivity
  obtain ⟨_, hIcc, _⟩ := cellSet_subset_Icc_len hodd hQ hj hhj_pos
  set S' := cellSet Q b j ∩ Iio (v_j + α * h_j)
  set S := cellSet Q b j ∩ Ici (v_j + α * h_j)
  have hS'_m : MeasurableSet S' := (cellSet_meas hQ b j).inter measurableSet_Iio
  have hS_m : MeasurableSet S := (cellSet_meas hQ b j).inter measurableSet_Ici
  have hBpos := B_pos hQm y
  have hK_eq : phi 0 = K_dens * (phi b * exp (-9 / 2)) := by
    unfold phi K_dens
    rw [show exp (b ^ 2 / 2 + 9 / 2) * ((√(2 * Real.pi))⁻¹ * exp (-b ^ 2 / 2) * exp (-9 / 2)) =
        (√(2 * Real.pi))⁻¹ * (exp (b ^ 2 / 2 + 9 / 2) * exp (-b ^ 2 / 2) * exp (-9 / 2)) by ring,
      ← exp_add, ← exp_add]
    congr 2; ring
  have hint_vol : Integrable (fun v => gker (Q v) y * phi v) volume := by
    have hg := gker_integrable hQm y
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    exact hg.congr (ae_of_all _ fun v => by simp [toReal_gaussianPDF, gaussianPDFReal, phi])
  -- Upper bound on `μ_y(S')`
  have hS'_le : (condLaw Q y).real S' ≤ (phi 0 / B Q y) * (α * h_j) := by
    rw [condLaw_real_apply hQm y hS'_m]
    have hgam_s : ∫ v in S', gker (Q v) y ∂gam = ∫ v in S', gker (Q v) y * phi v := by
      rw [← integral_indicator hS'_m, integral_gam, ← integral_indicator hS'_m]
      congr 1; ext v; by_cases hv : v ∈ S' <;> simp [hv]
    rw [hgam_s]
    have hfin : volume S' ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ h => h.1.1) (by simp : volume (Icc 0 b) ≠ ⊤)
    have hvol_le : volume.real S' ≤ α * h_j := by
      have hsub : S' ⊆ Icc v_j (v_j + α * h_j) := fun v hv => ⟨(hIcc hv.1).1, le_of_lt hv.2⟩
      have h1 := measureReal_mono hsub (by simp : volume (Icc v_j (v_j + α * h_j)) ≠ ⊤)
      have hnn : 0 ≤ v_j + α * h_j - v_j := by nlinarith
      rw [Real.volume_real_Icc, max_eq_left hnn] at h1
      linarith
    have hnum_le : ∫ v in S', gker (Q v) y * phi v ≤ phi 0 * volume.real S' := by
      have hconst : phi 0 * volume.real S' = ∫ _v in S', phi 0 := by
        rw [setIntegral_const, smul_eq_mul]; ring
      rw [hconst]
      refine setIntegral_mono_on hint_vol.integrableOn (integrableOn_const hfin) hS'_m fun v _ => ?_
      have hphi_le : phi v ≤ phi 0 := by
        unfold phi; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg v]
      calc gker (Q v) y * phi v ≤ 1 * phi 0 := mul_le_mul (gker_le_one _ _) hphi_le (phi_pos v).le zero_le_one
        _ = phi 0 := one_mul _
    calc (∫ v in S', gker (Q v) y * phi v) / B Q y
        ≤ (phi 0 * volume.real S') / B Q y := by gcongr
      _ ≤ (phi 0 * (α * h_j)) / B Q y := by gcongr; exact (phi_pos 0).le
      _ = (phi 0 / B Q y) * (α * h_j) := by ring
  -- Lower bound on `μ_y(J_j)`
  have hJ_ge : (phi b * exp (-9 / 2) / B Q y) * h_j ≤ (condLaw Q y).real (cellSet Q b j) := by
    rw [condLaw_real_apply hQm y (cellSet_meas hQ b j)]
    have hgam_s : ∫ v in cellSet Q b j, gker (Q v) y ∂gam =
        ∫ v in cellSet Q b j, gker (Q v) y * phi v := by
      rw [← integral_indicator (cellSet_meas hQ b j), integral_gam,
        ← integral_indicator (cellSet_meas hQ b j)]
      congr 1; ext v; by_cases hv : v ∈ cellSet Q b j <;> simp [hv]
    rw [hgam_s]
    have hfin : volume (cellSet Q b j) ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ h => h.1) (by simp : volume (Icc 0 b) ≠ ⊤)
    have hnum_ge : phi b * exp (-9 / 2) * h_j ≤ ∫ v in cellSet Q b j, gker (Q v) y * phi v := by
      have hconst : phi b * exp (-9 / 2) * h_j = ∫ _v in cellSet Q b j, (phi b * exp (-9 / 2)) := by
        rw [setIntegral_const, smul_eq_mul]; change _ = cellLen Q b j * _; ring
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const hfin) hint_vol.integrableOn (cellSet_meas hQ b j) fun v hv => ?_
      have hphi_le : phi b ≤ phi v := by
        unfold phi; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        have := pow_le_pow_left₀ hv.1.1 hv.1.2 2; linarith
      have hdiff : |y - Q v| ≤ 3 := abs_le.2 ⟨by linarith [hy.1, hv.2.2], by linarith [hy.2, hv.2.1]⟩
      have hg_le : exp (-9 / 2) ≤ gker (Q v) y := by
        unfold gker; rw [exp_le_exp]
        have hsq : (y - Q v) ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg (y - Q v)]
        linarith
      have := mul_le_mul hg_le hphi_le (phi_pos b).le (gker_pos _ _).le
      linarith
    calc (phi b * exp (-9 / 2) / B Q y) * h_j = (phi b * exp (-9 / 2) * h_j) / B Q y := by ring
      _ ≤ (∫ v in cellSet Q b j, gker (Q v) y * phi v) / B Q y := by gcongr
  have hcoef : (phi 0 / B Q y) * (α * h_j) = (1 / 2) * ((phi b * exp (-9 / 2) / B Q y) * h_j) := by
    rw [hK_eq]; unfold α K_dens
    field_simp [(exp_pos _).ne', hBpos.ne']
  have := condLaw_isProb hQm y
  have hS_ge : ϑ / 2 ≤ (condLaw Q y).real S := by
    have hunion : cellSet Q b j = S' ∪ S := by
      ext v; simp only [S', S, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
      constructor
      · intro hv; rcases lt_or_ge v (v_j + α * h_j) with h | h
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, h⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint S' S := Set.disjoint_left.2 fun v h1 h2 => not_lt.2 (mem_Ici.1 h2.2) (mem_Iio.1 h1.2)
    have hadd : (condLaw Q y).real (cellSet Q b j) = (condLaw Q y).real S' + (condLaw Q y).real S := by
      rw [hunion, measureReal_union hdisj hS_m]
    linarith
  have hR_set : ∫ v in S, max (v - v_j) 0 ∂(condLaw Q y) ≤ ∫ v, max (v - v_j) 0 ∂(condLaw Q y) :=
    setIntegral_le_integral
      (((memLp_id_condLaw hQm y).integrable (by norm_num) |>.sub (integrable_const v_j)).pos_part)
      (Eventually.of_forall fun v => le_max_right _ _)
  have hS_lb : (α * h_j) * (condLaw Q y).real S ≤ ∫ v in S, max (v - v_j) 0 ∂(condLaw Q y) := by
    have hconst : (α * h_j) * (condLaw Q y).real S = ∫ _v in S, (α * h_j) ∂(condLaw Q y) := by
      rw [setIntegral_const, smul_eq_mul]; ring
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (((memLp_id_condLaw hQm y).integrable (by norm_num) |>.sub (integrable_const v_j)).pos_part).integrableOn
      hS_m fun v hv => by
        have hv2 : v_j + α * h_j ≤ v := hv.2
        exact le_max_of_le_left (by linarith)
  have hα_half : 1 / (4 * K_dens) * ϑ * h_j = (α * h_j) * (ϑ / 2) := by unfold α; ring
  have hstep1 : (α * h_j) * (ϑ / 2) ≤ (α * h_j) * (condLaw Q y).real S :=
    mul_le_mul_of_nonneg_left hS_ge (mul_nonneg hα_pos.le hhj_pos.le)
  calc 1 / (4 * K_dens) * ϑ * h_j = (α * h_j) * (ϑ / 2) := hα_half
    _ ≤ (α * h_j) * (condLaw Q y).real S := hstep1
    _ ≤ ∫ v in S, max (v - v_j) 0 ∂(condLaw Q y) := hS_lb
    _ ≤ ∫ v, max (v - v_j) 0 ∂(condLaw Q y) := hR_set

/-- Core `ψ`-to-`I` bound of the one-cell step:
    if `μ_y(V > v_j) ≥ ϑ` for all `y ≥ q_j - 1`, `v_{j-1} ≤ v_j`, `Q(x) - Q(v) ≥ 1` for `x > v_j` and
    `v < v_{j-1}`, `0 < ϑ ≤ 1`, and `1 ≤ T`, then
    `∫_{[-T, T]} ψ(q_j + u) φ(u) du ≤ (2 / φ(1) + 2) * (I / ϑ)`
    where `I = ∫_{[-T, T]} kpd Q (q_j + u) φ(u) du`. -/
lemma one_cell_psi_to_I {Q : ℝ → ℝ} (hQ : Monotone Q)
    {v_jm1 v_j q_j T ϑ : ℝ} (hv_le : v_jm1 ≤ v_j) (hT1 : 1 ≤ T) (hϑ_pos : 0 < ϑ) (hϑ_hi : ϑ ≤ 1)
    (hgap : ∀ x v, v_j < x → v < v_jm1 → 1 ≤ Q x - Q v)
    (htail_ge : ∀ u : ℝ, -1 ≤ u → ϑ ≤ (condLaw Q (q_j + u)).real (Ioi v_j)) :
    ∫ u in Icc (-T) T, (∫ v, max (v_jm1 - v) 0 ∂(condLaw Q (q_j + u))) * phi u ≤
      (2 / phi 1 + 2) * ((∫ u in Icc (-T) T, kpd Q (q_j + u) * phi u) / ϑ) := by
  have hQm := hQ.measurable
  set ψ : ℝ → ℝ := fun y => ∫ v, max (v_jm1 - v) 0 ∂(condLaw Q y)
  set I_int : ℝ := ∫ u in Icc (-T) T, kpd Q (q_j + u) * phi u
  have hI_nn : 0 ≤ I_int := setIntegral_nonneg measurableSet_Icc fun u _ =>
    mul_nonneg (kpd_nonneg hQ _) (phi_pos u).le
  have hkpd_c : Continuous fun u => kpd Q (q_j + u) :=
    (kpd_continuous hQm).comp (continuous_const.add continuous_id)
  have hphi_c : Continuous phi := by unfold phi; fun_prop
  have hψ_eg : EG (fun v => max (v_jm1 - v) 0) :=
    ⟨by fun_prop, |v_jm1| + 1, 1, by positivity, zero_le_one, fun v => by
      rw [abs_of_nonneg (le_max_right _ _), one_mul]
      have h1 : |v| ≤ exp |v| := by linarith [add_one_le_exp |v|]
      have h2 : 1 ≤ exp |v| := one_le_exp (abs_nonneg v)
      exact max_le (by nlinarith [le_abs_self v_jm1, neg_abs_le v, abs_nonneg v_jm1]) (by positivity)⟩
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_condExp hQm hψ_eg y).continuousAt
  -- Fact 1: `ψ(y) * μ_y(V > v_j) ≤ kpd Q y`
  have hfact1 : ∀ y, (condLaw Q y).real (Ioi v_j) * ψ y ≤ kpd Q y := by
    intro y
    have := condLaw_isProb hQm y
    exact psi_bound_Ioi (μ := condLaw Q y) hQ (memLp_Q_condLaw hQm y) (memLp_id_condLaw hQm y) hv_le hgap
  have hψ_ge_m1 : ∀ u : ℝ, -1 ≤ u → ψ (q_j + u) ≤ kpd Q (q_j + u) / ϑ := by
    intro u hu
    rw [le_div_iff₀ hϑ_pos, mul_comm]
    calc ϑ * ψ (q_j + u) ≤ (condLaw Q (q_j + u)).real (Ioi v_j) * ψ (q_j + u) :=
          mul_le_mul_of_nonneg_right (htail_ge u hu) (integral_nonneg fun _ => le_max_right _ _)
      _ ≤ kpd Q (q_j + u) := hfact1 (q_j + u)
  -- Fact 3: `ψ(a) ≤ ψ(b) + ∫_a^b kpd Q s ds` for `a ≤ b`
  have hψ_step : ∀ a1 b1 : ℝ, a1 ≤ b1 → ψ a1 ≤ ψ b1 + ∫ s in a1..b1, kpd Q s := by
    intro a1 b1 hab
    have hderiv_nn : ∀ s, 0 ≤ deriv ψ s + kpd Q s := by
      intro s
      have := condLaw_isProb hQm s
      rw [(hasDerivAt_condExp hQm hψ_eg s).deriv]
      exact psi_slope (μ := condLaw Q s) hQ (memLp_Q_condLaw hQm s) (memLp_id_condLaw hQm s) v_jm1
    have hhd : ∀ s ∈ Set.uIcc a1 b1, HasDerivAt ψ (deriv ψ s) s := fun s _ =>
      (hasDerivAt_condExp hQm hψ_eg s).differentiableAt.hasDerivAt
    have hψd_cont : Continuous (deriv ψ) := by
      have hform : ∀ s, deriv ψ s =
          ((∫ v, max (v_jm1 - v) 0 * (Q v - s) * gker (Q v) s ∂gam) * B Q s -
            H Q (fun v => max (v_jm1 - v) 0) s * (∫ v, (1 : ℝ) * (Q v - s) * gker (Q v) s ∂gam)) / B Q s ^ 2 := by
        intro s
        have h1 := hasDerivAt_condExp hQm hψ_eg s
        have heq : ψ = fun t => H Q (fun v => max (v_jm1 - v) 0) t / B Q t := funext fun t => by
          unfold ψ; rw [integral_condLaw hQm t]; rfl
        have h2 : HasDerivAt ψ
            (((∫ v, max (v_jm1 - v) 0 * (Q v - s) * gker (Q v) s ∂gam) * B Q s -
              H Q (fun v => max (v_jm1 - v) 0) s * (∫ v, (1 : ℝ) * (Q v - s) * gker (Q v) s ∂gam)) / B Q s ^ 2) s := by
          rw [heq]
          refine (hasDerivAt_H hQm hψ_eg s).div ?_ (B_pos hQm s).ne'
          rw [show B Q = H Q (fun _ => 1) from funext fun t => (H_one Q t).symm]
          exact hasDerivAt_H hQm (EG.const 1) s
        rw [h1.deriv]; exact h1.unique h2
      rw [show deriv ψ = _ from funext hform]
      have c1 := H_deriv_continuous hQm hψ_eg
      have c2 := B_continuous hQm
      have c3 : Continuous (H Q (fun v => max (v_jm1 - v) 0)) :=
        continuous_iff_continuousAt.2 fun s => (hasDerivAt_H hQm hψ_eg s).continuousAt
      have c4 := H_deriv_continuous hQm (EG.const 1)
      exact ((c1.mul c2).sub (c3.mul c4)).div (c2.pow 2) fun s => pow_ne_zero 2 (B_pos hQm s).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hψd_cont.intervalIntegrable a1 b1)
    have hint_ge : 0 ≤ ∫ s in a1..b1, (deriv ψ s + kpd Q s) :=
      intervalIntegral.integral_nonneg hab fun s _ => hderiv_nn s
    rw [intervalIntegral.integral_add (hψd_cont.intervalIntegrable a1 b1)
      ((kpd_continuous hQm).intervalIntegrable a1 b1), hftc] at hint_ge
    linarith
  -- Right half `[-1, T]`
  have hright : ∫ u in Icc (-1) T, ψ (q_j + u) * phi u ≤ I_int / ϑ := by
    have h1 : ∫ u in Icc (-1) T, ψ (q_j + u) * phi u ≤
        ∫ u in Icc (-1) T, (kpd Q (q_j + u) / ϑ) * phi u := by
      refine setIntegral_mono_on
        ((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).integrableOn_Icc
        ((hkpd_c.div_const ϑ).mul hphi_c).integrableOn_Icc measurableSet_Icc fun u hu =>
          mul_le_mul_of_nonneg_right (hψ_ge_m1 u hu.1) (phi_pos u).le
    have h2 : ∫ u in Icc (-1) T, (kpd Q (q_j + u) / ϑ) * phi u =
        (∫ u in Icc (-1) T, kpd Q (q_j + u) * phi u) / ϑ := by
      rw [← integral_div]; congr 1; ext u; ring
    have h3 : ∫ u in Icc (-1) T, kpd Q (q_j + u) * phi u ≤ I_int :=
      setIntegral_mono_set (hkpd_c.mul hphi_c).integrableOn_Icc
        (ae_of_all _ fun u => mul_nonneg (kpd_nonneg hQ _) (phi_pos u).le)
        (Icc_subset_Icc (by linarith) le_rfl).eventuallyLE
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 hϑ_pos.le)
  -- Bound on `ψ(q_j - 1)` by averaging over `u ∈ [-1, 0]`
  have hψ_m1_le : ψ (q_j - 1) ≤ (2 / phi 1) * (I_int / ϑ) := by
    have hphi_m10 : phi 1 ≤ ∫ u in Icc (-1 : ℝ) 0, phi u := by
      have hconst : phi 1 = ∫ _u in Icc (-1 : ℝ) 0, phi 1 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) hphi_c.integrableOn_Icc measurableSet_Icc fun u hu => ?_
      unfold phi; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      linarith
    have hint_m10 : ∫ s in (-1 : ℝ)..0, kpd Q (q_j + s) ≤ I_int / phi 1 := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
        le_div_iff₀ (phi_pos 1), ← integral_mul_const]
      have h1 : ∫ s in Icc (-1 : ℝ) 0, kpd Q (q_j + s) * phi 1 ≤
          ∫ s in Icc (-1 : ℝ) 0, kpd Q (q_j + s) * phi s := by
        refine setIntegral_mono_on (hkpd_c.mul_const _).integrableOn_Icc (hkpd_c.mul hphi_c).integrableOn_Icc
          measurableSet_Icc fun s hs => mul_le_mul_of_nonneg_left ?_ (kpd_nonneg hQ _)
        unfold phi; refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        linarith
      exact h1.trans (setIntegral_mono_set (hkpd_c.mul hphi_c).integrableOn_Icc
        (ae_of_all _ fun s => mul_nonneg (kpd_nonneg hQ _) (phi_pos s).le)
        (Icc_subset_Icc (by linarith) (by linarith)).eventuallyLE)
    have hpt_avg : ∀ u ∈ Icc (-1 : ℝ) 0,
        ψ (q_j - 1) * phi u ≤ ψ (q_j + u) * phi u + (I_int / phi 1) * phi u := by
      intro u hu
      have h1 := hψ_step (q_j - 1) (q_j + u) (by linarith [hu.1])
      have hshift : ∫ s in (q_j - 1)..(q_j + u), kpd Q s = ∫ s in (-1 : ℝ)..u, kpd Q (q_j + s) := by
        have := intervalIntegral.integral_comp_add_left (f := kpd Q) q_j (a := -1) (b := u)
        rw [show q_j + -1 = q_j - 1 by ring] at this
        exact this.symm
      rw [hshift] at h1
      have h2 : ∫ s in (-1 : ℝ)..u, kpd Q (q_j + s) ≤ ∫ s in (-1 : ℝ)..0, kpd Q (q_j + s) := by
        rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set hkpd_c.integrableOn_Ioc (ae_of_all _ fun s => kpd_nonneg hQ _)
          (Ioc_subset_Ioc_right hu.2).eventuallyLE
      have h3 : ψ (q_j - 1) ≤ ψ (q_j + u) + I_int / phi 1 := by linarith
      have := mul_le_mul_of_nonneg_right h3 (phi_pos u).le
      linarith
    have hiA : IntegrableOn (fun u => ψ (q_j + u) * phi u) (Icc (-1 : ℝ) 0) volume :=
      ((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).integrableOn_Icc
    have hiB : IntegrableOn (fun u => (I_int / phi 1) * phi u) (Icc (-1 : ℝ) 0) volume :=
      (hphi_c.const_mul (I_int / phi 1)).integrableOn_Icc
    have hiAB : IntegrableOn (fun u => ψ (q_j + u) * phi u + (I_int / phi 1) * phi u) (Icc (-1 : ℝ) 0) volume :=
      hiA.add hiB
    have havg := setIntegral_mono_on (μ := volume) (hphi_c.const_mul (ψ (q_j - 1))).integrableOn_Icc
      hiAB measurableSet_Icc hpt_avg
    rw [integral_const_mul, integral_add hiA hiB, integral_const_mul] at havg
    have hψ_m10 : ∫ u in Icc (-1 : ℝ) 0, ψ (q_j + u) * phi u ≤ I_int / ϑ := by
      refine le_trans ?_ hright
      exact setIntegral_mono_set ((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).integrableOn_Icc
        (ae_of_all _ fun u => mul_nonneg (integral_nonneg fun _ => le_max_right _ _) (phi_pos u).le)
        (Icc_subset_Icc le_rfl (by linarith)).eventuallyLE
    set c1 := ∫ u in Icc (-1 : ℝ) 0, phi u
    have hc1_pos : 0 < c1 := lt_of_lt_of_le (phi_pos 1) hphi_m10
    have hdiv : ψ (q_j - 1) ≤ (I_int / ϑ) / c1 + I_int / phi 1 := by
      have h1 : ψ (q_j - 1) * c1 ≤ I_int / ϑ + (I_int / phi 1) * c1 := by linarith
      rw [← mul_le_mul_iff_right₀ hc1_pos]
      have h2 : ((I_int / ϑ) / c1 + I_int / phi 1) * c1 = I_int / ϑ + (I_int / phi 1) * c1 := by
        field_simp [hc1_pos.ne']
      linarith
    have h1 : (I_int / ϑ) / c1 ≤ (I_int / ϑ) / phi 1 :=
      div_le_div_of_nonneg_left (div_nonneg hI_nn hϑ_pos.le) (phi_pos 1) hphi_m10
    have h2 : I_int / phi 1 ≤ (I_int / ϑ) / phi 1 := by
      have : I_int ≤ I_int / ϑ := by
        rw [le_div_iff₀ hϑ_pos]; exact mul_le_of_le_one_right hI_nn hϑ_hi
      exact div_le_div_of_nonneg_right this (phi_pos 1).le
    linarith [show (2 / phi 1) * (I_int / ϑ) = (I_int / ϑ) / phi 1 + (I_int / ϑ) / phi 1 by ring]
  -- Left half `[-T, -1]`
  have hleft : ∫ u in Icc (-T) (-1), ψ (q_j + u) * phi u ≤ (2 / phi 1) * (I_int / ϑ) + I_int := by
    have hpt_L : ∀ u ∈ Icc (-T) (-1),
        ψ (q_j + u) * phi u ≤ ψ (q_j - 1) * phi u + phi u * ∫ s in u..(-1), kpd Q (q_j + s) := by
      intro u hu
      have h1 := hψ_step (q_j + u) (q_j - 1) (by linarith [hu.2])
      have hshift : ∫ s in (q_j + u)..(q_j - 1), kpd Q s = ∫ s in u..(-1), kpd Q (q_j + s) := by
        have := intervalIntegral.integral_comp_add_left (f := kpd Q) q_j (a := u) (b := -1)
        rw [show q_j + -1 = q_j - 1 by ring] at this
        exact this.symm
      rw [hshift] at h1
      have := mul_le_mul_of_nonneg_right h1 (phi_pos u).le
      linarith
    have hcont_int : Continuous fun u => ∫ s in u..(-1), kpd Q (q_j + s) := by
      have h := intervalIntegral.continuous_primitive (μ := volume) (f := fun s => kpd Q (q_j + s))
        (fun a b => hkpd_c.intervalIntegrable a b) (-1)
      have heq : (fun u => ∫ s in u..(-1), kpd Q (q_j + s)) = fun u => -(∫ s in (-1)..u, kpd Q (q_j + s)) := by
        ext u; rw [intervalIntegral.integral_symm]
      rw [heq]; exact h.neg
    have hiL0 : IntegrableOn (fun u => ψ (q_j + u) * phi u) (Icc (-T) (-1)) volume :=
      ((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).integrableOn_Icc
    have hiL1 : IntegrableOn (fun u => ψ (q_j - 1) * phi u) (Icc (-T) (-1)) volume :=
      (hphi_c.const_mul (ψ (q_j - 1))).integrableOn_Icc
    have hiL2 : IntegrableOn (fun u => phi u * ∫ s in u..(-1), kpd Q (q_j + s)) (Icc (-T) (-1)) volume :=
      (hphi_c.mul hcont_int).integrableOn_Icc
    have hiL12 : IntegrableOn (fun u => ψ (q_j - 1) * phi u + phi u * ∫ s in u..(-1), kpd Q (q_j + s))
        (Icc (-T) (-1)) volume := hiL1.add hiL2
    have h1 := setIntegral_mono_on (μ := volume) hiL0 hiL12 measurableSet_Icc hpt_L
    rw [integral_add hiL1 hiL2, integral_const_mul] at h1
    have hphi_le1 : ∫ u in Icc (-T) (-1), phi u ≤ 1 := by
      have hgam_eq : ∫ u in Icc (-T) (-1), phi u = gam.real (Icc (-T) (-1)) := by
        have h := setIntegral_const (μ := gam) (s := Icc (-T) (-1)) (1 : ℝ)
        rw [smul_eq_mul, mul_one] at h
        rw [← h, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, integral_gam]
        congr 1; ext u; by_cases hu : u ∈ Icc (-T) (-1) <;> simp [hu]
      rw [hgam_eq]
      calc gam.real (Icc (-T) (-1)) ≤ gam.real univ := measureReal_mono (subset_univ _) (by simp)
        _ = 1 := by simp
    have htri := fubini_mills_triangle hT1 hkpd_c (fun s => kpd_nonneg hQ _)
    have htri2 : ∫ s in Icc (-T) (-1), kpd Q (q_j + s) * phi s ≤ I_int :=
      setIntegral_mono_set (hkpd_c.mul hphi_c).integrableOn_Icc
        (ae_of_all _ fun s => mul_nonneg (kpd_nonneg hQ _) (phi_pos s).le)
        (Icc_subset_Icc le_rfl (by linarith)).eventuallyLE
    have hψm1_nn : 0 ≤ ψ (q_j - 1) := integral_nonneg fun _ => le_max_right _ _
    have hterm1 : ψ (q_j - 1) * ∫ u in Icc (-T) (-1), phi u ≤ (2 / phi 1) * (I_int / ϑ) := by
      calc ψ (q_j - 1) * ∫ u in Icc (-T) (-1), phi u
          ≤ ψ (q_j - 1) * 1 := mul_le_mul_of_nonneg_left hphi_le1 hψm1_nn
        _ = ψ (q_j - 1) := mul_one _
        _ ≤ (2 / phi 1) * (I_int / ϑ) := hψ_m1_le
    linarith
  have hsplit_ψ : ∫ u in Icc (-T) T, ψ (q_j + u) * phi u =
      (∫ u in Icc (-T) (-1), ψ (q_j + u) * phi u) + ∫ u in Icc (-1) T, ψ (q_j + u) * phi u := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ -1),
      ← intervalIntegral.integral_of_le (by linarith : -1 ≤ T)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).intervalIntegrable _ _)
      (((hψ_cont.comp (continuous_const.add continuous_id)).mul hphi_c).intervalIntegrable _ _)).symm
  have hI_le : I_int ≤ I_int / ϑ := by
    rw [le_div_iff₀ hϑ_pos]; exact mul_le_of_le_one_right hI_nn hϑ_hi
  linarith

/-- Lower bound on `B(q_j + u)` from the single cell `J_j`. -/
lemma one_cell_B_lb {Q : ℝ → ℝ} (hQ : Monotone Q) {b q_j : ℝ} {j : ℕ}
    (hq_lo : (j : ℝ) ≤ q_j) (hq_hi : q_j < (j : ℝ) + 1) (u : ℝ) :
    phi b * cellLen Q b j * exp (-(|u| + 1) ^ 2 / 2) ≤ B Q (q_j + u) := by
  have hQm := hQ.measurable
  have hgam_ge : ∫ v in cellSet Q b j, gker (Q v) (q_j + u) ∂gam ≤ B Q (q_j + u) :=
    setIntegral_le_integral (gker_integrable hQm _) (Eventually.of_forall fun v => (gker_pos _ _).le)
  refine le_trans ?_ hgam_ge
  have hgam_set : ∫ v in cellSet Q b j, gker (Q v) (q_j + u) ∂gam =
      ∫ v in cellSet Q b j, gker (Q v) (q_j + u) * phi v := by
    rw [← integral_indicator (cellSet_meas hQ b j), integral_gam,
      ← integral_indicator (cellSet_meas hQ b j)]
    congr 1; ext v; by_cases hv : v ∈ cellSet Q b j <;> simp [hv]
  rw [hgam_set]
  have hfin : volume (cellSet Q b j) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) (by simp : volume (Icc 0 b) ≠ ⊤)
  have hconst : phi b * cellLen Q b j * exp (-(|u| + 1) ^ 2 / 2) =
      ∫ _v in cellSet Q b j, (phi b * exp (-(|u| + 1) ^ 2 / 2)) := by
    rw [setIntegral_const, smul_eq_mul, cellLen_eq_cellSet]; ring
  rw [hconst]
  have hint_rhs : IntegrableOn (fun v => gker (Q v) (q_j + u) * phi v) (cellSet Q b j) volume := by
    have hg := gker_integrable hQm (q_j + u)
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    exact (hg.congr (ae_of_all _ fun v => by simp [toReal_gaussianPDF, gaussianPDFReal, phi])).integrableOn
  refine setIntegral_mono_on (integrableOn_const hfin) hint_rhs (cellSet_meas hQ b j) fun v hv => ?_
  have hphi_le : phi b ≤ phi v := by
    unfold phi
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ hv.1.1 hv.1.2 2; linarith
  have hdiff : |q_j + u - Q v| ≤ |u| + 1 := by
    have h1 : |q_j - Q v| ≤ 1 := abs_le.2 ⟨by linarith [hq_lo, hv.2.2], by linarith [hq_hi, hv.2.1]⟩
    have h2 : q_j + u - Q v = u + (q_j - Q v) := by ring
    rw [h2]; exact (abs_add_le _ _).trans (by linarith)
  have hg_le : exp (-(|u| + 1) ^ 2 / 2) ≤ gker (Q v) (q_j + u) := by
    unfold gker; rw [exp_le_exp]
    have hsq : (q_j + u - Q v) ^ 2 ≤ (|u| + 1) ^ 2 := by
      rw [← sq_abs (q_j + u - Q v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    linarith
  have := mul_le_mul hg_le hphi_le (phi_pos b).le (gker_pos _ _).le
  linarith

/-- Shifting `I = ∫_{[-T, T]} kpd Q (q_j + u) φ(u) du` to `p̄'(q)` when `|q_j - q| ≤ 2`. -/
lemma one_cell_shift_I {Q : ℝ → ℝ} (hQ : Monotone Q) {q_j q T : ℝ} (hdiff_q : |q_j - q| ≤ 2) :
    exp (-2 * T - 2) * (∫ u in Icc (-T) T, kpd Q (q_j + u) * phi u) ≤ Pbd (kp Q) q := by
  have hQm := hQ.measurable
  have hkpd_c : Continuous fun u => kpd Q (q_j + u) :=
    (kpd_continuous hQm).comp (continuous_const.add continuous_id)
  have hphi_c : Continuous phi := by unfold phi; fun_prop
  have hPbd_eq : Pbd (kp Q) q = ∫ u, kpd Q (q_j + u) * phi (q_j - q + u) := by
    rw [(Pbd_eq_integral_kpd hQ q).2, integral_gam]
    have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun y => kpd Q (q + y) * phi y) (q_j - q)
    rw [← htr]
    congr 1; ext u
    have e : q + (u + (q_j - q)) = q_j + u := by ring
    have e2 : u + (q_j - q) = q_j - q + u := by ring
    rw [e, e2]
  have hint_shift : Integrable (fun u => kpd Q (q_j + u) * phi (q_j - q + u)) volume := by
    have h0 : Integrable (fun y => kpd Q (q + y) * phi y) volume := by
      have hg := (Pbd_eq_integral_kpd hQ q).1
      rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
      exact hg.congr (ae_of_all _ fun y => by simp [toReal_gaussianPDF, gaussianPDFReal, phi])
    have htr := h0.comp_add_right (q_j - q)
    refine htr.congr (ae_of_all _ fun u => ?_)
    have e : q + (u + (q_j - q)) = q_j + u := by ring
    have e2 : u + (q_j - q) = q_j - q + u := by ring
    dsimp only [Function.comp_apply]
    rw [e, e2]
  rw [hPbd_eq]
  have h1 := setIntegral_le_integral (s := Icc (-T) T) hint_shift
    (Eventually.of_forall fun u => mul_nonneg (kpd_nonneg hQ _) (phi_pos _).le)
  refine le_trans ?_ h1
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hkpd_c.mul hphi_c).const_mul _).integrableOn_Icc
    hint_shift.integrableOn measurableSet_Icc fun u hu => ?_
  have hphi_ratio : exp (-2 * T - 2) * phi u ≤ phi (q_j - q + u) := by
    unfold phi
    rw [show exp (-2 * T - 2) * ((√(2 * Real.pi))⁻¹ * exp (-u ^ 2 / 2)) =
        (√(2 * Real.pi))⁻¹ * (exp (-2 * T - 2) * exp (-u ^ 2 / 2)) by ring, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    set d := q_j - q
    have hd2 : d ^ 2 ≤ 4 := by
      rw [← sq_abs]
      calc |d| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hdiff_q 2
        _ = 4 := by norm_num
    have hdu : |d * u| ≤ 2 * T := by
      rw [abs_mul]
      have huT : |u| ≤ T := abs_le.2 ⟨hu.1, hu.2⟩
      exact mul_le_mul hdiff_q huT (abs_nonneg u) (by norm_num)
    have hdu1 : d * u ≤ 2 * T := (le_abs_self _).trans hdu
    have hexp_eq : -(d + u) ^ 2 / 2 = -u ^ 2 / 2 - d * u - d ^ 2 / 2 := by ring
    linarith
  have := mul_le_mul_of_nonneg_left hphi_ratio (kpd_nonneg hQ (q_j + u))
  linarith

/-- Upper bound on `L_j(q_j + u) = ∫ (v_j - v)_+ dμ_{q_j + u}` from the cell-length lower bound `h_j ≥ i⁻³`. -/
lemma one_cell_Lj_ub {Q : ℝ → ℝ} (hQ : Monotone Q) {b v_j q_j : ℝ} {i j : ℕ}
    (_hb : 1 ≤ b) (hv_nn : 0 ≤ v_j) (hv_le_b : v_j ≤ b) (hi_pos : (0 : ℝ) < (i : ℝ)) (hlogi : 0 ≤ log (i : ℝ))
    (hhj : (i : ℝ) ^ (-3 : ℝ) ≤ cellLen Q b j)
    (hq_lo : (j : ℝ) ≤ q_j) (hq_hi : q_j < (j : ℝ) + 1) (u : ℝ) :
    ∫ v, max (v_j - v) 0 ∂(condLaw Q (q_j + u)) ≤
      (b + 5 + √(2 * (-log (phi b)))) - 1 + √(6 * log (i : ℝ)) + |u| := by
  have hQm := hQ.measurable
  have hhj_pos : 0 < cellLen Q b j := lt_of_lt_of_le (by positivity) hhj
  have hphib_lt1 : phi b < 1 := by
    unfold phi
    have h1 : exp (-b ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have h2 : (√(2 * Real.pi))⁻¹ < 1 := by
      rw [inv_lt_one₀ (by positivity), Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    nlinarith [exp_pos (-b ^ 2 / 2)]
  have := condLaw_isProb hQm (q_j + u)
  have h1 : ∫ v, max (v_j - v) 0 ∂(condLaw Q (q_j + u)) ≤ v_j + ∫ v, |v| ∂(condLaw Q (q_j + u)) := by
    have hpt : ∀ v, max (v_j - v) 0 ≤ v_j + |v| := fun v =>
      max_le (by linarith [neg_abs_le v]) (by linarith [abs_nonneg v])
    have hi1 : Integrable (fun v => max (v_j - v) 0) (condLaw Q (q_j + u)) :=
      ((integrable_const v_j).sub ((memLp_id_condLaw hQm _).integrable (by norm_num))).pos_part
    have hi2 : Integrable (fun v => v_j + |v|) (condLaw Q (q_j + u)) :=
      (integrable_const v_j).add ((memLp_id_condLaw hQm _).integrable (by norm_num)).abs
    have h := integral_mono hi1 hi2 hpt
    rw [integral_add (integrable_const v_j) ((memLp_id_condLaw hQm _).integrable (by norm_num)).abs,
      integral_const] at h
    simpa using h
  have h2 := condLaw_abs_moment_le hQm (q_j + u)
  have hlog_ub : -log (B Q (q_j + u)) ≤ -log (phi b) + 3 * log (i : ℝ) + (|u| + 1) ^ 2 / 2 := by
    have hlb_pos : 0 < phi b * cellLen Q b j * exp (-(|u| + 1) ^ 2 / 2) := by positivity [phi_pos b]
    have hlog1 := Real.log_le_log hlb_pos (one_cell_B_lb hQ hq_lo hq_hi u)
    rw [Real.log_mul (by positivity [phi_pos b]) (exp_pos _).ne',
      Real.log_mul (phi_pos b).ne' hhj_pos.ne', Real.log_exp] at hlog1
    have hlogh : -log (cellLen Q b j) ≤ 3 * log (i : ℝ) := by
      have h := Real.log_le_log (by positivity) hhj
      rw [Real.log_rpow hi_pos] at h; linarith
    linarith
  have hsqrt_le : √(2 * (-log (B Q (q_j + u)))) ≤
      √(2 * (-log (phi b))) + √(6 * log (i : ℝ)) + (|u| + 1) := by
    have ha1 : 0 ≤ 2 * (-log (phi b)) := by
      have := Real.log_neg (phi_pos b) hphib_lt1; linarith
    have ha2 : 0 ≤ 6 * log (i : ℝ) := by positivity
    have ha3 : 0 ≤ (|u| + 1) ^ 2 := sq_nonneg _
    have hsum : 2 * (-log (B Q (q_j + u))) ≤
        2 * (-log (phi b)) + 6 * log (i : ℝ) + (|u| + 1) ^ 2 := by linarith
    calc √(2 * (-log (B Q (q_j + u))))
        ≤ √(2 * (-log (phi b)) + 6 * log (i : ℝ) + (|u| + 1) ^ 2) := Real.sqrt_le_sqrt hsum
      _ ≤ √(2 * (-log (phi b)) + 6 * log (i : ℝ)) + √((|u| + 1) ^ 2) :=
          sqrt_add_le (by linarith) ha3
      _ ≤ (√(2 * (-log (phi b))) + √(6 * log (i : ℝ))) + (|u| + 1) := by
          rw [Real.sqrt_sq (by positivity)]
          linarith [sqrt_add_le ha1 ha2]
      _ = √(2 * (-log (phi b))) + √(6 * log (i : ℝ)) + (|u| + 1) := by ring
  linarith

/-- **`one_cell_step`** (`eq:ky_alt` in the proof of `thm:kyle_bound`):
    Fix `b ≥ 1`. There exist `c₀ > 0` and `i₁ ≥ 4` (depending only on `b`) such that for any
    odd nondecreasing `Q` with `p̄(Q(v)) ≤ v` a.e. on `v > 0`, any `i ≥ i₁`, any `j ∈ {i - 1, i}`,
    and any `ϑ ∈ [i⁻¹, 1]`: if `h_j ≥ i⁻³` and `μ_y(J_j) ≥ ϑ` for all `y ∈ [j - 1, j + 2]`, then
    either `h_{j-1} ≥ c₀ ϑ h_j` or `p̄'(q) ≥ c₀ e^{-3T} ϑ² h_j` for all `q ∈ [i, i + 1)`,
    where `T = √(40 log i)`. -/
theorem one_cell_step {b : ℝ} (hb : 1 ≤ b) :
    ∃ (c₀ : ℝ) (i₁ : ℕ), 0 < c₀ ∧ 4 ≤ i₁ ∧
      ∀ (Q : ℝ → ℝ), (∀ v, Q (-v) = -Q v) → Monotone Q →
        (∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v) →
        ∀ (i j : ℕ) (ϑ : ℝ), i₁ ≤ i → (j = i ∨ j = i - 1) →
          (i : ℝ) ^ (-3 : ℝ) ≤ cellLen Q b j →
          (i : ℝ) ^ (-1 : ℝ) ≤ ϑ → ϑ ≤ 1 →
          (∀ y ∈ Icc ((j : ℝ) - 1) ((j : ℝ) + 2), ϑ ≤ (condLaw Q y).real (cellSet Q b j)) →
          c₀ * ϑ * cellLen Q b j ≤ cellLen Q b (j - 1) ∨
          ∀ q ∈ Ico (i : ℝ) (i + 1),
            c₀ * exp (-3 * √(40 * log i)) * ϑ ^ 2 * cellLen Q b j ≤ Pbd (kp Q) q := by
  set K_dens : ℝ := exp (b ^ 2 / 2 + 9 / 2)
  set α : ℝ := 1 / (2 * K_dens)
  have hα_pos : 0 < α := by positivity
  set c_R : ℝ := phi 1 * α
  have hcR_pos : 0 < c_R := mul_pos (phi_pos 1) hα_pos
  set c_I : ℝ := (c_R / 4) / (2 / phi 1 + 2)
  have hcI_pos : 0 < c_I := div_pos (by positivity) (by positivity [phi_pos 1])
  set c₀ : ℝ := min (c_R / 4) (c_I * exp (-2))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (mul_pos hcI_pos (exp_pos _))
  have hphib_lt1 : phi b < 1 := by
    unfold phi
    have h1 : exp (-b ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have h2 : (√(2 * Real.pi))⁻¹ < 1 := by
      rw [inv_lt_one₀ (by positivity), Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_three]
    nlinarith [exp_pos (-b ^ 2 / 2)]
  set C_b : ℝ := b + 5 + √(2 * (-log (phi b)))
  set i₁ : ℕ := max 4 (Nat.ceil (2 * (C_b + 6) / c_R) + 1)
  refine ⟨c₀, i₁, hc₀_pos, le_max_left _ _, ?_⟩
  intro Q hodd hQ hle i j ϑ hi hji hhj hϑ_lo hϑ_hi hmass
  have hQm := hQ.measurable
  have hi4 : 4 ≤ i := (le_max_left _ _).trans hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hj2 : 2 ≤ j := by rcases hji with rfl | rfl <;> omega
  have hj1 : 1 ≤ j := by omega
  have hhj_pos : 0 < cellLen Q b j := lt_of_lt_of_le (by positivity) hhj
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by positivity) hϑ_lo
  set h_j := cellLen Q b j
  set v_j := cellStart Q j
  set q_j := cellQ Q b j
  set T := √(40 * log (i : ℝ))
  have hlogi : 1 ≤ log (i : ℝ) := by
    have h3 : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 3 ≤ i)
    have he : exp 1 ≤ (i : ℝ) := by linarith [exp_one_lt_d9]
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) he
  have hT1 : 1 ≤ T := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hT_sq : T ^ 2 = 40 * log (i : ℝ) := Real.sq_sqrt (by positivity)
  have hexpT : exp (-T ^ 2 / 2) = (i : ℝ) ^ (-20 : ℝ) := by
    rw [hT_sq, show -(40 * log (i : ℝ)) / 2 = (-20 : ℝ) * log (i : ℝ) by ring,
      Real.rpow_def_of_pos hi_pos]; congr 1; ring
  obtain ⟨_, hIcc, hvb⟩ := cellSet_subset_Icc_len hodd hQ hj1 hhj_pos
  obtain ⟨hq_lo, hq_hi, hPb_le⟩ := cellQ_mem_and_Pb_le hodd hQ hle hj1 hhj_pos
  have hv_nn : 0 ≤ v_j := cellStart_nonneg' hodd hQ hj1 (let ⟨w, hw⟩ := cellSet_nonempty_of_pos hhj_pos; ⟨w, hw.2.1⟩)
  have hv_le_b : v_j ≤ b := by linarith
  set Rj : ℝ → ℝ := fun y => ∫ v, max (v - v_j) 0 ∂(condLaw Q y)
  set Lj : ℝ → ℝ := fun y => ∫ v, max (v_j - v) 0 ∂(condLaw Q y)
  have hLj_ub : ∀ u : ℝ, Lj (q_j + u) ≤ C_b - 1 + √(6 * log (i : ℝ)) + |u| :=
    fun u => one_cell_Lj_ub hQ hb hv_nn hv_le_b hi_pos (by linarith) hhj hq_lo hq_hi u
  -- Continuity and integrability of `Lj`, `Rj`
  have hLj_eg : EG (fun v => max (v_j - v) 0) :=
    ⟨by fun_prop, |v_j| + 1, 1, by positivity, zero_le_one, fun v => by
      rw [abs_of_nonneg (le_max_right _ _), one_mul]
      have h1 : |v| ≤ exp |v| := by linarith [add_one_le_exp |v|]
      have h2 : 1 ≤ exp |v| := one_le_exp (abs_nonneg v)
      exact max_le (by nlinarith [le_abs_self v_j, neg_abs_le v, abs_nonneg v_j]) (by positivity)⟩
  have hRj_eg : EG (fun v => max (v - v_j) 0) :=
    ⟨by fun_prop, |v_j| + 1, 1, by positivity, zero_le_one, fun v => by
      rw [abs_of_nonneg (le_max_right _ _), one_mul]
      have h1 : |v| ≤ exp |v| := by linarith [add_one_le_exp |v|]
      have h2 : 1 ≤ exp |v| := one_le_exp (abs_nonneg v)
      exact max_le (by nlinarith [neg_abs_le v_j, le_abs_self v, abs_nonneg v_j]) (by positivity)⟩
  have hLj_cont : Continuous Lj :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_condExp hQm hLj_eg y).continuousAt
  have hRj_cont : Continuous Rj :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_condExp hQm hRj_eg y).continuousAt
  have hLj_nn : ∀ y, 0 ≤ Lj y := fun y => integral_nonneg fun v => le_max_right _ _
  have hRj_nn : ∀ y, 0 ≤ Rj y := fun y => integral_nonneg fun v => le_max_right _ _
  have hLj_int : Integrable (fun u => Lj (q_j + u)) gam := by
    refine ((integrable_const (C_b - 1 + √(6 * log (i : ℝ)))).add EG.id.integrable.abs).mono'
      (hLj_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hLj_nn _)]; exact hLj_ub u)
  have hRL_diff : ∀ u, Rj (q_j + u) - Lj (q_j + u) = kp Q (q_j + u) - v_j := by
    intro u
    have := condLaw_isProb hQm (q_j + u)
    have i1 : Integrable (fun v => max (v - v_j) 0) (condLaw Q (q_j + u)) :=
      ((memLp_id_condLaw hQm _).integrable (by norm_num) |>.sub (integrable_const v_j)).pos_part
    have i2 : Integrable (fun v => max (v_j - v) 0) (condLaw Q (q_j + u)) :=
      ((integrable_const v_j).sub ((memLp_id_condLaw hQm _).integrable (by norm_num))).pos_part
    unfold Rj Lj
    rw [← integral_sub i1 i2, kp_eq_integral_condLaw hQm]
    have e : (fun v => max (v - v_j) 0 - max (v_j - v) 0) = fun v => v - v_j := by
      ext v; rcases le_total v v_j with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [e, integral_sub ((memLp_id_condLaw hQm _).integrable (by norm_num)) (integrable_const v_j),
      integral_const]
    simp
  have hRj_int : Integrable (fun u => Rj (q_j + u)) gam := by
    have heq : (fun u => Rj (q_j + u)) = fun u => Lj (q_j + u) + (kp Q (q_j + u) - v_j) := by
      ext u; linarith [hRL_diff u]
    rw [heq]
    exact hLj_int.add (((kp_EG hQm).shift q_j).integrable.sub (integrable_const v_j))
  -- Step 3a: `E[R_j(q_j + U)] ≤ E[L_j(q_j + U)]`
  have hR_le_L : ∫ u, Rj (q_j + u) ∂gam ≤ ∫ u, Lj (q_j + u) ∂gam := by
    have hdiff : ∫ u, Rj (q_j + u) ∂gam - ∫ u, Lj (q_j + u) ∂gam = Pb (kp Q) q_j - v_j := by
      rw [← integral_sub hRj_int hLj_int]
      have heq : (fun u => Rj (q_j + u) - Lj (q_j + u)) = fun u => kp Q (q_j + u) - v_j :=
        funext hRL_diff
      rw [heq, integral_sub ((kp_EG hQm).shift q_j).integrable (integrable_const v_j), integral_const]
      simp [Pb]
    linarith
  -- Step 3b: `c_R * ϑ * h_j ≤ E[R_j(q_j + U)]`
  have hR_lb : c_R * ϑ * h_j ≤ ∫ u, Rj (q_j + u) ∂gam := by
    have hpt_R : ∀ u ∈ Icc (-1 : ℝ) 1, (α / 2) * ϑ * h_j ≤ Rj (q_j + u) := by
      intro u hu
      have hy : q_j + u ∈ Icc ((j : ℝ) - 1) ((j : ℝ) + 2) :=
        ⟨by linarith [hq_lo, hu.1], by linarith [hq_hi, hu.2]⟩
      have h1 := one_cell_R_pt_lb hodd hQ hj1 hhj_pos hy (hmass (q_j + u) hy)
      have heq : α / 2 = 1 / (4 * K_dens) := by unfold α; ring
      rw [heq]; exact h1
    have hset_le : ∫ u in Icc (-1 : ℝ) 1, Rj (q_j + u) ∂gam ≤ ∫ u, Rj (q_j + u) ∂gam :=
      setIntegral_le_integral hRj_int (Eventually.of_forall fun u => hRj_nn _)
    have hconst_le : ((α / 2) * ϑ * h_j) * gam.real (Icc (-1 : ℝ) 1) ≤
        ∫ u in Icc (-1 : ℝ) 1, Rj (q_j + u) ∂gam := by
      have hconst : ((α / 2) * ϑ * h_j) * gam.real (Icc (-1 : ℝ) 1) =
          ∫ _u in Icc (-1 : ℝ) 1, ((α / 2) * ϑ * h_j) ∂gam := by
        rw [setIntegral_const, smul_eq_mul]; ring
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hRj_int.integrableOn measurableSet_Icc hpt_R
    have hprod : c_R * ϑ * h_j ≤ ((α / 2) * ϑ * h_j) * gam.real (Icc (-1 : ℝ) 1) := by
      have hnn : 0 ≤ (α / 2) * ϑ * h_j := by positivity
      calc c_R * ϑ * h_j = ((α / 2) * ϑ * h_j) * (2 * phi 1) := by unfold c_R; ring
        _ ≤ ((α / 2) * ϑ * h_j) * gam.real (Icc (-1 : ℝ) 1) := mul_le_mul_of_nonneg_left gam_real_Icc_m1_1 hnn
    linarith
  -- Step 3c: Tail bound on `∫_{|u| > T} L_j(q_j + u) dγ ≤ (c_R / 2) * ϑ * h_j`
  have htail_le : ∫ u in {u : ℝ | T < |u|}, Lj (q_j + u) ∂gam ≤ (c_R / 2) * ϑ * h_j := by
    set S_tail : Set ℝ := {u : ℝ | T < |u|}
    have hS_m : MeasurableSet S_tail := measurableSet_lt measurable_const measurable_id.abs
    have hsqrt_le : √(6 * log (i : ℝ)) ≤ 6 * (i : ℝ) := by
      have h1 : log (i : ℝ) ≤ (i : ℝ) := (Real.log_le_sub_one_of_pos hi_pos).trans (by linarith)
      have h2 : 6 * log (i : ℝ) ≤ (6 * (i : ℝ)) ^ 2 := by nlinarith [hi_pos]
      calc √(6 * log (i : ℝ)) ≤ √((6 * (i : ℝ)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 6 * (i : ℝ) := Real.sqrt_sq (by positivity)
    have h1 : ∫ u in S_tail, Lj (q_j + u) ∂gam ≤
        (C_b + 6 * (i : ℝ)) * gam.real S_tail + ∫ u in S_tail, |u| ∂gam := by
      have hpt : ∀ u ∈ S_tail, Lj (q_j + u) ≤ (C_b + 6 * (i : ℝ)) + |u| := fun u _ => by
        linarith [hLj_ub u]
      have hci : IntegrableOn (fun _ : ℝ => C_b + 6 * (i : ℝ)) S_tail gam := integrableOn_const (by simp)
      have hsum_i : IntegrableOn (fun u : ℝ => (C_b + 6 * (i : ℝ)) + |u|) S_tail gam :=
        hci.add EG.id.integrable.abs.integrableOn
      have h := setIntegral_mono_on hLj_int.integrableOn hsum_i hS_m hpt
      rw [integral_add hci EG.id.integrable.abs.integrableOn, setIntegral_const, smul_eq_mul] at h
      linarith
    have h2 : (C_b + 6 * (i : ℝ)) * gam.real S_tail + ∫ u in S_tail, |u| ∂gam ≤
        (C_b + 6) * (i : ℝ) * (i : ℝ) ^ (-20 : ℝ) := by
      have hg1 : gam.real S_tail ≤ (i : ℝ) ^ (-20 : ℝ) := (gam_real_tail_le hT1).trans hexpT.le
      have hg2 : ∫ u in S_tail, |u| ∂gam ≤ (i : ℝ) ^ (-20 : ℝ) :=
        (integral_abs_tail_gam_le (by linarith)).trans hexpT.le
      have hi4' : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
      have hCb1 : 1 ≤ C_b := by unfold C_b; linarith [Real.sqrt_nonneg (2 * (-log (phi b)))]
      have hcoef : C_b + 6 * (i : ℝ) + 1 ≤ (C_b + 6) * (i : ℝ) := by
        have : C_b * (i : ℝ) ≥ 4 * C_b := by
          calc C_b * (i : ℝ) ≥ C_b * 4 := mul_le_mul_of_nonneg_left hi4' (by linarith)
            _ = 4 * C_b := by ring
        linarith
      have hnn : 0 ≤ C_b + 6 * (i : ℝ) := by linarith
      have hpow_nn : 0 ≤ (i : ℝ) ^ (-20 : ℝ) := by positivity
      calc (C_b + 6 * (i : ℝ)) * gam.real S_tail + ∫ u in S_tail, |u| ∂gam
          ≤ (C_b + 6 * (i : ℝ)) * (i : ℝ) ^ (-20 : ℝ) + (i : ℝ) ^ (-20 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hg1 hnn) hg2
        _ = (C_b + 6 * (i : ℝ) + 1) * (i : ℝ) ^ (-20 : ℝ) := by ring
        _ ≤ (C_b + 6) * (i : ℝ) * (i : ℝ) ^ (-20 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hpow_nn
    have h3 : (C_b + 6) * (i : ℝ) * (i : ℝ) ^ (-20 : ℝ) ≤ (c_R / 2) * ϑ * h_j := by
      have hi_ge : 2 * (C_b + 6) / c_R ≤ (i : ℝ) := by
        have hceil : Nat.ceil (2 * (C_b + 6) / c_R) ≤ i := by
          have : Nat.ceil (2 * (C_b + 6) / c_R) + 1 ≤ i := (le_max_right _ _).trans hi
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hpow1 : (i : ℝ) * (i : ℝ) ^ (-20 : ℝ) = (i : ℝ) ^ (-19 : ℝ) := by
        calc (i : ℝ) * (i : ℝ) ^ (-20 : ℝ)
            = (i : ℝ) ^ (1 : ℝ) * (i : ℝ) ^ (-20 : ℝ) := by rw [Real.rpow_one]
          _ = (i : ℝ) ^ (-19 : ℝ) := by rw [← Real.rpow_add hi_pos]; norm_num
      have hpow2 : (i : ℝ) ^ (-19 : ℝ) = (i : ℝ) ^ (-15 : ℝ) * (i : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hi_pos]; norm_num
      have hpow3 : (i : ℝ) ^ (-15 : ℝ) ≤ (i : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ i)) (by norm_num)
      have hpow4 : (i : ℝ) ^ (-4 : ℝ) = (i : ℝ) ^ (-1 : ℝ) * (i : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hi_pos]; norm_num
      have hθh : (i : ℝ) ^ (-4 : ℝ) ≤ ϑ * h_j := by
        rw [hpow4]
        exact mul_le_mul hϑ_lo hhj (by positivity) hϑ_pos.le
      have hinv : (C_b + 6) * (i : ℝ) ^ (-1 : ℝ) ≤ c_R / 2 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hi_pos]
        rw [div_le_iff₀ hcR_pos] at hi_ge
        linarith
      calc (C_b + 6) * (i : ℝ) * (i : ℝ) ^ (-20 : ℝ)
          = (C_b + 6) * ((i : ℝ) * (i : ℝ) ^ (-20 : ℝ)) := by ring
        _ = (C_b + 6) * (i : ℝ) ^ (-15 : ℝ) * (i : ℝ) ^ (-4 : ℝ) := by rw [hpow1, hpow2]; ring
        _ ≤ (C_b + 6) * (i : ℝ) ^ (-1 : ℝ) * (i : ℝ) ^ (-4 : ℝ) := by gcongr
        _ ≤ (c_R / 2) * (i : ℝ) ^ (-4 : ℝ) := by gcongr
        _ ≤ (c_R / 2) * (ϑ * h_j) := by gcongr
        _ = (c_R / 2) * ϑ * h_j := by ring
    exact h1.trans (h2.trans h3)
  -- Therefore `(c_R / 2) * ϑ * h_j ≤ ∫_{|u| ≤ T} L_j(q_j + u) dγ`
  have hL_trunc : (c_R / 2) * ϑ * h_j ≤ ∫ u in Icc (-T) T, Lj (q_j + u) ∂gam := by
    have hcompl : (Icc (-T) T)ᶜ = {u : ℝ | T < |u|} := by
      ext u; simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, not_and_or, not_le, lt_abs]
      constructor
      · intro h; rcases h with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
      · intro h; rcases h with h | h
        · exact Or.inr h
        · exact Or.inl (by linarith)
    have hsplit : (∫ u in Icc (-T) T, Lj (q_j + u) ∂gam) + ∫ u in {u : ℝ | T < |u|}, Lj (q_j + u) ∂gam =
        ∫ u, Lj (q_j + u) ∂gam := by
      rw [← hcompl]
      exact integral_add_compl measurableSet_Icc hLj_int
    linarith
  -- Step 3d: Compare `L_j` with `ψ(y) = ∫ (v_{j-1} - v)_+ dμ_y`
  set v_jm1 := cellStart Q (j - 1)
  set h_jm1 := cellLen Q b (j - 1)
  have hdiff_v : v_j - v_jm1 = h_jm1 := cellStart_sub_eq_cellLen_pred hodd hQ hj2 hhj_pos
  set ψ : ℝ → ℝ := fun y => ∫ v, max (v_jm1 - v) 0 ∂(condLaw Q y)
  have hψ_eg : EG (fun v => max (v_jm1 - v) 0) :=
    ⟨by fun_prop, |v_jm1| + 1, 1, by positivity, zero_le_one, fun v => by
      rw [abs_of_nonneg (le_max_right _ _), one_mul]
      have h1 : |v| ≤ exp |v| := by linarith [add_one_le_exp |v|]
      have h2 : 1 ≤ exp |v| := one_le_exp (abs_nonneg v)
      exact max_le (by nlinarith [le_abs_self v_jm1, neg_abs_le v, abs_nonneg v_jm1]) (by positivity)⟩
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_condExp hQm hψ_eg y).continuousAt
  have hLj_le_ψ : ∀ y, Lj y ≤ ψ y + h_jm1 := by
    intro y
    have := condLaw_isProb hQm y
    have hpt : ∀ v, max (v_j - v) 0 ≤ max (v_jm1 - v) 0 + h_jm1 := fun v => by
      have hnn_h : 0 ≤ h_jm1 := measureReal_nonneg
      exact max_le (by linarith [le_max_left (v_jm1 - v) 0]) (by linarith [le_max_right (v_jm1 - v) 0])
    have hi1 : Integrable (fun v => max (v_j - v) 0) (condLaw Q y) :=
      ((integrable_const v_j).sub ((memLp_id_condLaw hQm y).integrable (by norm_num))).pos_part
    have hi2 : Integrable (fun v => max (v_jm1 - v) 0) (condLaw Q y) :=
      ((integrable_const v_jm1).sub ((memLp_id_condLaw hQm y).integrable (by norm_num))).pos_part
    have hsum_i : Integrable (fun v => max (v_jm1 - v) 0 + h_jm1) (condLaw Q y) :=
      hi2.add (integrable_const h_jm1)
    have h := integral_mono hi1 hsum_i hpt
    rw [integral_add hi2 (integrable_const h_jm1), integral_const] at h
    simpa [Lj, ψ] using h
  have hψ_lb : (c_R / 2) * ϑ * h_j ≤ (∫ u in Icc (-T) T, ψ (q_j + u) ∂gam) + h_jm1 := by
    have hψ_int_Icc : IntegrableOn (fun u => ψ (q_j + u)) (Icc (-T) T) gam :=
      (hψ_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
    have h1' : ∫ u in Icc (-T) T, Lj (q_j + u) ∂gam ≤
        (∫ u in Icc (-T) T, ψ (q_j + u) ∂gam) + h_jm1 * gam.real (Icc (-T) T) := by
      have hci : IntegrableOn (fun _ : ℝ => h_jm1) (Icc (-T) T) gam := integrableOn_const (by simp)
      have hsum_i : IntegrableOn (fun u => ψ (q_j + u) + h_jm1) (Icc (-T) T) gam := hψ_int_Icc.add hci
      have h := setIntegral_mono_on hLj_int.integrableOn hsum_i measurableSet_Icc (fun u _ => hLj_le_ψ (q_j + u))
      rw [integral_add hψ_int_Icc hci, setIntegral_const, smul_eq_mul] at h
      linarith
    have hgam_le1 : gam.real (Icc (-T) T) ≤ 1 := by
      calc gam.real (Icc (-T) T) ≤ gam.real univ := measureReal_mono (subset_univ _) (by simp)
        _ = 1 := by simp
    have hnn_h : 0 ≤ h_jm1 := measureReal_nonneg
    have hhm : h_jm1 * gam.real (Icc (-T) T) ≤ h_jm1 := by
      calc h_jm1 * gam.real (Icc (-T) T) ≤ h_jm1 * 1 := mul_le_mul_of_nonneg_left hgam_le1 hnn_h
        _ = h_jm1 := mul_one _
    linarith
  -- Split on the first alternative `c₀ * ϑ * h_j ≤ h_{j-1}`
  by_cases halt1 : c₀ * ϑ * h_j ≤ h_jm1
  · exact Or.inl halt1
  right
  have hjm1_lt : h_jm1 < (c_R / 4) * ϑ * h_j := by
    have hc0_le : c₀ ≤ c_R / 4 := min_le_left _ _
    have h1 : h_jm1 < c₀ * ϑ * h_j := not_le.1 halt1
    have h2 : c₀ * ϑ * h_j ≤ (c_R / 4) * ϑ * h_j := by gcongr
    linarith
  have hψ_core : (c_R / 4) * ϑ * h_j ≤ ∫ u in Icc (-T) T, ψ (q_j + u) * phi u := by
    have hgam_set : ∫ u in Icc (-T) T, ψ (q_j + u) ∂gam =
        ∫ u in Icc (-T) T, ψ (q_j + u) * phi u := by
      rw [← integral_indicator measurableSet_Icc, integral_gam, ← integral_indicator measurableSet_Icc]
      congr 1; ext u; by_cases hu : u ∈ Icc (-T) T <;> simp [hu]
    linarith
  -- Step 3d continued: apply `one_cell_psi_to_I`
  set I_int : ℝ := ∫ u in Icc (-T) T, kpd Q (q_j + u) * phi u
  have hkpd_c : Continuous fun u => kpd Q (q_j + u) :=
    (kpd_continuous hQm).comp (continuous_const.add continuous_id)
  have hphi_c : Continuous phi := by unfold phi; fun_prop
  have hne_j : {v : ℝ | (j : ℝ) ≤ Q v}.Nonempty := let ⟨w, hw⟩ := cellSet_nonempty_of_pos hhj_pos; ⟨w, hw.2.1⟩
  have hv_le : v_jm1 ≤ v_j := cellStart_mono hodd hQ (by omega) (by omega) hne_j
  have hgap : ∀ x v, v_j < x → v < v_jm1 → 1 ≤ Q x - Q v := by
    intro x v hx hv
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj1]; push_cast; ring
    have h1 : (j : ℝ) ≤ Q x := gt_cellStart_imp_Q_ge hQ hne_j hx
    have h2 : Q v < ((j - 1 : ℕ) : ℝ) := lt_cellStart_imp_Q_lt hodd hQ (by omega) hv
    linarith
  have htail_ge : ∀ u : ℝ, -1 ≤ u → ϑ ≤ (condLaw Q (q_j + u)).real (Ioi v_j) := by
    intro u hu
    have hmono := condLaw_Ioi_mono hQ v_j (show q_j - 1 ≤ q_j + u by linarith)
    have hqm1 : q_j - 1 ∈ Icc ((j : ℝ) - 1) ((j : ℝ) + 2) := ⟨by linarith, by linarith⟩
    have hmass1 : ϑ ≤ (condLaw Q (q_j - 1)).real (cellSet Q b j) := hmass (q_j - 1) hqm1
    have hsub_ae : (condLaw Q (q_j - 1)).real (cellSet Q b j) ≤ (condLaw Q (q_j - 1)).real (Ioi v_j) := by
      have := condLaw_isProb hQm (q_j - 1)
      have h1 : cellSet Q b j ⊆ Ioi v_j ∪ {v_j} := fun v hv => by
        have := (hIcc hv).1
        rcases lt_or_eq_of_le this with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq.symm
      have h2 := measureReal_mono (μ := condLaw Q (q_j - 1)) h1 (measure_ne_top _ _)
      have h3 : (condLaw Q (q_j - 1)).real (Ioi v_j ∪ {v_j}) ≤
          (condLaw Q (q_j - 1)).real (Ioi v_j) + (condLaw Q (q_j - 1)).real {v_j} :=
        measureReal_union_le _ _
      have h4 : (condLaw Q (q_j - 1)).real {v_j} = 0 := by
        simp [Measure.real, condLaw_singleton_zero (q_j - 1) v_j]
      linarith
    exact hmass1.trans (hsub_ae.trans hmono)
  have hpsi_to_I := one_cell_psi_to_I hQ hv_le hT1 hϑ_pos hϑ_hi hgap htail_ge
  have hI_lb : c_I * ϑ ^ 2 * h_j ≤ I_int := by
    have htot : (c_R / 4) * ϑ * h_j ≤ (2 / phi 1 + 2) * (I_int / ϑ) := hψ_core.trans hpsi_to_I
    have hden_pos : 0 < 2 / phi 1 + 2 := by positivity [phi_pos 1]
    have h1 : c_I * ϑ * h_j ≤ I_int / ϑ := by
      unfold c_I
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith
    rw [le_div_iff₀ hϑ_pos] at h1
    calc c_I * ϑ ^ 2 * h_j = c_I * ϑ * h_j * ϑ := by ring
      _ ≤ I_int := h1
  -- Step 3e: Shift `I_int` to `Pbd (kp Q) q` for any `q ∈ [i, i + 1)`
  intro q hq
  have hdiff_q : |q_j - q| ≤ 2 := by
    rcases hji with rfl | rfl
    · exact abs_le.2 ⟨by linarith [hq_lo, hq.2], by linarith [hq_hi, hq.1]⟩
    · have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at hq_lo hq_hi
      exact abs_le.2 ⟨by linarith [hq_lo, hq.2], by linarith [hq_hi, hq.1]⟩
  have hPbd_ge_I : exp (-2 * T - 2) * I_int ≤ Pbd (kp Q) q :=
    one_cell_shift_I hQ hdiff_q
  have hexp_mono : exp (-3 * T) * exp (-2) ≤ exp (-2 * T - 2) := by
    rw [← exp_add, exp_le_exp]; linarith
  have hc0_le : c₀ ≤ c_I * exp (-2) := min_le_right _ _
  calc c₀ * exp (-3 * T) * ϑ ^ 2 * h_j
      ≤ (c_I * exp (-2)) * exp (-3 * T) * ϑ ^ 2 * h_j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc0_le (exp_pos _).le) (sq_nonneg ϑ)) hhj_pos.le
    _ = (exp (-3 * T) * exp (-2)) * (c_I * ϑ ^ 2 * h_j) := by ring
    _ ≤ exp (-2 * T - 2) * I_int :=
        mul_le_mul hexp_mono hI_lb (mul_nonneg (mul_nonneg hcI_pos.le (sq_nonneg ϑ)) hhj_pos.le) (exp_pos _).le
    _ ≤ Pbd (kp Q) q := hPbd_ge_I

/-- **Conclusion (The Claim of `thm:kyle_bound`)**:
    Fix `b ≥ 1`. There is `i₀` (depending only on `b`) such that for every odd nondecreasing `Q`
    with `p̄(Q(v)) ≤ v` a.e. on `v > 0`, and every good cell `i ≥ i₀`,
    `p̄'(q) ≥ i^{-1/2} h_i` for all `q ∈ [i, i + 1)`. -/
theorem claim_of_good {b : ℝ} (hb : 1 ≤ b) :
    ∃ i₀ : ℕ, 4 ≤ i₀ ∧
      ∀ (Q : ℝ → ℝ), (∀ v, Q (-v) = -Q v) → Monotone Q →
        (∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v) →
        ∀ i : ℕ, i₀ ≤ i → Good (cellLen Q b) (cellBeta Q) i →
          ∀ q ∈ Ico (i : ℝ) (i + 1), (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i ≤ Pbd (kp Q) q := by
  obtain ⟨c₀, i₁, hc₀_pos, hi₁4, hstep⟩ := one_cell_step hb
  set c_m : ℝ := phi b * exp (-25 / 2)
  have hcm_pos : 0 < c_m := mul_pos (phi_pos b) (exp_pos _)
  have hcm_le1 : c_m ≤ 1 := by
    have h1 : phi b ≤ 1 := by
      unfold phi
      have : exp (-b ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have : (√(2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity), Real.one_le_sqrt]; linarith [Real.pi_gt_three]
      nlinarith [exp_pos (-b ^ 2 / 2)]
    have h2 : exp (-25 / 2) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    exact (mul_le_of_le_one_right (phi_pos b).le h2).trans h1
  set c₀' : ℝ := min c₀ 1
  have hc₀'_pos : 0 < c₀' := lt_min hc₀_pos zero_lt_one
  have hc₀'_le1 : c₀' ≤ 1 := min_le_right _ _
  set c₁ : ℝ := c₀' * c_m
  have hc₁_pos : 0 < c₁ := mul_pos hc₀'_pos hcm_pos
  have hc₁_le1 : c₁ ≤ 1 := by nlinarith
  set c₂ : ℝ := c₀' * c_m * c₁ ^ 2
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_le1 : c₂ ≤ 1 := by
    have : c₁ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set c_fin : ℝ := min (min (c₀' * c_m ^ 2) (c₀' * c_m ^ 2 * c₁ ^ 3)) ((2 * phi 1) * (c_m ^ 2 * c₁ * c₂))
  have hcfin_pos : 0 < c_fin := lt_min (lt_min (by positivity) (by positivity)) (by positivity [phi_pos 1])
  -- Choose `i₀` large enough so all power and `exp(-3√(40 log i))` bounds hold
  set S₀ : ℝ := 24 * √40 + 4 * √(|log c_fin| + 1)
  set i_th1 : ℕ := Nat.ceil ((1 / c_m) ^ 2) + 1
  set i_th2 : ℕ := Nat.ceil ((1 / c₁) ^ 2) + 1
  set i_th3 : ℕ := Nat.ceil ((1 / (c_m * c₁)) ^ 2) + 1
  set i_exp : ℕ := Nat.ceil (exp (S₀ ^ 2)) + 1
  set i₀ : ℕ := max (max i₁ i_exp) (max i_th1 (max i_th2 i_th3))
  refine ⟨i₀, hi₁4.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Q hodd hQ hle i hi hgood q hq
  have hi_i1 : i₁ ≤ i := ((le_max_left _ _).trans (le_max_left _ _)).trans hi
  have hi4 : 4 ≤ i := hi₁4.trans hi_i1
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
  set δ : ℝ := (i : ℝ) ^ (-(1 / 24) : ℝ)
  set T : ℝ := √(40 * log (i : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hi1 (by norm_num)
  have hT_nn : 0 ≤ T := Real.sqrt_nonneg _
  have hexpT_le1 : exp (-3 * T) ≤ 1 := exp_le_one_iff.2 (by linarith)
  -- Helper: reducing any of the three cases to `c_fin * exp (-3 * T) * δ^6 * h_i ≥ i^{-1/2} * h_i`
  have hfinal_ratio : (i : ℝ) ^ (-(1 / 2) : ℝ) ≤ c_fin * exp (-3 * T) * δ ^ 6 := by
    have hδ6 : δ ^ 6 = (i : ℝ) ^ (-(1 / 4) : ℝ) := by
      unfold δ
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le]; norm_num
    rw [hδ6]
    have hlogi_ge : S₀ ^ 2 ≤ log (i : ℝ) := by
      have hceil : Nat.ceil (exp (S₀ ^ 2)) ≤ i := by
        have : i_exp ≤ i := ((le_max_right _ _).trans (le_max_left _ _)).trans hi
        omega
      have hexp_le : exp (S₀ ^ 2) ≤ (i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      rw [← log_exp (S₀ ^ 2)]
      exact log_le_log (exp_pos _) hexp_le
    set s : ℝ := √(log (i : ℝ))
    have hS0_nn : 0 ≤ S₀ := by positivity
    have hs_ge : S₀ ≤ s := by
      rw [← Real.sqrt_sq hS0_nn]; exact Real.sqrt_le_sqrt hlogi_ge
    have hs_sq : s ^ 2 = log (i : ℝ) := Real.sq_sqrt (by linarith [sq_nonneg S₀])
    have hT_eq : T = √40 * s := by
      unfold T s
      rw [← Real.sqrt_mul (by norm_num)]
    have hquad : 3 * T ≤ log c_fin + (1 / 4 : ℝ) * log (i : ℝ) := by
      rw [hT_eq, ← hs_sq]
      have h1 : 24 * √40 ≤ s := le_trans (by unfold S₀; linarith [Real.sqrt_nonneg (|log c_fin| + 1)]) hs_ge
      have h2 : 4 * √(|log c_fin| + 1) ≤ s := le_trans (by unfold S₀; linarith [Real.sqrt_nonneg 40]) hs_ge
      have h3 : 3 * (√40 * s) ≤ (1 / 8 : ℝ) * s ^ 2 := by nlinarith
      have h4 : |log c_fin| + 1 ≤ (1 / 16 : ℝ) * s ^ 2 := by
        have hsq2 := pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq2
        linarith
      have h5 : -log c_fin ≤ |log c_fin| := neg_le_abs _
      linarith
    have hmul : exp (3 * T) ≤ c_fin * (i : ℝ) ^ (1 / 4 : ℝ) := by
      have hrhs : c_fin * (i : ℝ) ^ (1 / 4 : ℝ) = exp (log c_fin + (1 / 4 : ℝ) * log (i : ℝ)) := by
        rw [exp_add, exp_log hcfin_pos, Real.rpow_def_of_pos hi_pos]
        congr 2; ring
      rw [hrhs]; exact exp_le_exp.2 hquad
    have hpow_prod : (i : ℝ) ^ (-(1 / 2) : ℝ) * (i : ℝ) ^ (1 / 4 : ℝ) = (i : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hi_pos]; norm_num
    have hexp_inv : exp (-3 * T) = (exp (3 * T))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [hexp_inv]
    have h2 : (i : ℝ) ^ (-(1 / 2) : ℝ) * exp (3 * T) ≤ c_fin * (i : ℝ) ^ (-(1 / 4) : ℝ) := by
      calc (i : ℝ) ^ (-(1 / 2) : ℝ) * exp (3 * T)
          ≤ (i : ℝ) ^ (-(1 / 2) : ℝ) * (c_fin * (i : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = c_fin * ((i : ℝ) ^ (-(1 / 2) : ℝ) * (i : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = c_fin * (i : ℝ) ^ (-(1 / 4) : ℝ) := by rw [hpow_prod]
    rw [show c_fin * (exp (3 * T))⁻¹ * (i : ℝ) ^ (-(1 / 4) : ℝ) =
        (c_fin * (i : ℝ) ^ (-(1 / 4) : ℝ)) / exp (3 * T) by ring]
    exact (le_div_iff₀ (exp_pos _)).2 h2
  -- Helper for `c * i^(-a) ≥ i^(-b)` when `b - a ≥ 1/2`
  have hrpow_dom : ∀ (c a : ℝ), 0 < c → a ≤ 1 / 2 → (1 / c) ^ 2 ≤ (i : ℝ) →
      (i : ℝ) ^ (-1 : ℝ) ≤ c * (i : ℝ) ^ (-a) := by
    intro c a hc ha hci
    have h1 : 1 / c ≤ (i : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hi_pos.le]; exact hci
    have h2 : (i : ℝ) ^ (1 / 2 : ℝ) ≤ (i : ℝ) ^ (1 - a) :=
      Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
    have h3 : 1 / c ≤ (i : ℝ) ^ (1 - a) := h1.trans h2
    have h4 : 1 ≤ c * (i : ℝ) ^ (1 - a) := by rw [div_le_iff₀ hc] at h3; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (i : ℝ) ^ (-1 : ℝ))
    have h6 : (i : ℝ) ^ (-1 : ℝ) * (c * (i : ℝ) ^ (1 - a)) = c * (i : ℝ) ^ (-a) := by
      rw [show (i : ℝ) ^ (-1 : ℝ) * (c * (i : ℝ) ^ (1 - a)) = c * ((i : ℝ) ^ (-1 : ℝ) * (i : ℝ) ^ (1 - a)) by ring,
        ← Real.rpow_add hi_pos]; congr 2; ring
    linarith
  -- Step 1: Apply `one_cell_step` at `j = i`, `ϑ₁ = c_m * δ`
  set ϑ₁ : ℝ := c_m * δ
  have hϑ₁_le1 : ϑ₁ ≤ 1 := by nlinarith
  have hϑ₁_lo : (i : ℝ) ^ (-1 : ℝ) ≤ ϑ₁ := by
    refine hrpow_dom c_m (1 / 24) hcm_pos (by norm_num) ?_
    have hceil : Nat.ceil ((1 / c_m) ^ 2) ≤ i := by
      have : i_th1 ≤ i := ((le_max_left _ _).trans (le_max_right _ _)).trans hi
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hhi_ge3 : (i : ℝ) ^ (-3 : ℝ) ≤ cellLen Q b i :=
    (Real.rpow_le_rpow_of_exponent_le hi1 (by norm_num)).trans hgood.2
  have hmass_i : ∀ y ∈ Icc ((i : ℝ) - 1) ((i : ℝ) + 2), ϑ₁ ≤ (condLaw Q y).real (cellSet Q b i) := by
    intro y hy
    have hyW : y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hm := eq_ky_mass hQ (b := b) (i := i) (j := i) (by omega) le_rfl (by omega) hyW
    have hbetapos : 0 < cellBeta Q i := lt_of_lt_of_le (B_pos hQ.measurable y) (B_le_cellBeta hQ.measurable i hyW)
    have h1 : ϑ₁ ≤ c_m * cellLen Q b i / cellBeta Q i := by
      rw [le_div_iff₀ hbetapos]
      have hg := hgood.1
      have : c_m * (δ * cellBeta Q i) ≤ c_m * cellLen Q b i := mul_le_mul_of_nonneg_left hg hcm_pos.le
      unfold ϑ₁; linarith
    exact h1.trans hm
  rcases hstep Q hodd hQ hle i i ϑ₁ hi_i1 (Or.inl rfl) hhi_ge3 hϑ₁_lo hϑ₁_le1 hmass_i with hh_im1 | halt1
  · -- First alternative at `j = i`: `h_{i-1} ≥ c₀ ϑ₁ h_i ≥ c₁ δ h_i`
    have hh_im1' : c₁ * δ * cellLen Q b i ≤ cellLen Q b (i - 1) := by
      have h1 : c₀' ≤ c₀ := min_le_left _ _
      have h2 : c₁ * δ * cellLen Q b i = c₀' * ϑ₁ * cellLen Q b i := by unfold c₁ ϑ₁; ring
      rw [h2]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) measureReal_nonneg).trans hh_im1
    have hh_im1_ge3 : (i : ℝ) ^ (-3 : ℝ) ≤ cellLen Q b (i - 1) := by
      have h1 : (i : ℝ) ^ (-1 : ℝ) ≤ c₁ * δ := by
        refine hrpow_dom c₁ (1 / 24) hc₁_pos (by norm_num) ?_
        have hceil : Nat.ceil ((1 / c₁) ^ 2) ≤ i := by
          have : i_th2 ≤ i := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hi
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hpow : (i : ℝ) ^ (-3 : ℝ) = (i : ℝ) ^ (-1 : ℝ) * (i : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hi_pos]; norm_num
      calc (i : ℝ) ^ (-3 : ℝ) = (i : ℝ) ^ (-1 : ℝ) * (i : ℝ) ^ (-2 : ℝ) := hpow
        _ ≤ (c₁ * δ) * cellLen Q b i := mul_le_mul h1 hgood.2 (by positivity) (by positivity)
        _ = c₁ * δ * cellLen Q b i := by ring
        _ ≤ cellLen Q b (i - 1) := hh_im1'
    -- Step 2: Apply `one_cell_step` at `j = i - 1`, `ϑ₂ = c_m * c₁ * δ^2`
    set ϑ₂ : ℝ := c_m * c₁ * δ ^ 2
    have hϑ₂_le1 : ϑ₂ ≤ 1 := by
      have hcm1 : c_m * c₁ ≤ 1 := (mul_le_of_le_one_right hcm_pos.le hc₁_le1).trans hcm_le1
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_right (mul_nonneg hcm_pos.le hc₁_pos.le) hδ2).trans hcm1
    have hϑ₂_lo : (i : ℝ) ^ (-1 : ℝ) ≤ ϑ₂ := by
      have hδ2 : δ ^ 2 = (i : ℝ) ^ (-(1 / 12) : ℝ) := by
        unfold δ; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le]; norm_num
      rw [show ϑ₂ = (c_m * c₁) * (i : ℝ) ^ (-(1 / 12) : ℝ) by unfold ϑ₂; rw [hδ2]]
      refine hrpow_dom (c_m * c₁) (1 / 12) (mul_pos hcm_pos hc₁_pos) (by norm_num) ?_
      have hceil : Nat.ceil ((1 / (c_m * c₁)) ^ 2) ≤ i := by
        have : i_th3 ≤ i := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hi
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmass_im1 : ∀ y ∈ Icc (((i - 1 : ℕ) : ℝ) - 1) (((i - 1 : ℕ) : ℝ) + 2),
        ϑ₂ ≤ (condLaw Q y).real (cellSet Q b (i - 1)) := by
      intro y hy
      have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at hy
      have hyW : y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hm := eq_ky_mass hQ (b := b) (i := i) (j := i - 1) (by omega) (by omega) (by omega) hyW
      have hbetapos : 0 < cellBeta Q i := lt_of_lt_of_le (B_pos hQ.measurable y) (B_le_cellBeta hQ.measurable i hyW)
      have h1 : ϑ₂ ≤ c_m * cellLen Q b (i - 1) / cellBeta Q i := by
        rw [le_div_iff₀ hbetapos]
        have h2 : c_m * (c₁ * δ * (δ * cellBeta Q i)) ≤ c_m * cellLen Q b (i - 1) := by
          have hg := hgood.1
          have := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ c₁ * δ)
          exact mul_le_mul_of_nonneg_left (this.trans hh_im1') hcm_pos.le
        unfold ϑ₂; linarith
      exact h1.trans hm
    have hhi_nn : 0 ≤ cellLen Q b i := measureReal_nonneg
    rcases hstep Q hodd hQ hle i (i - 1) ϑ₂ hi_i1 (Or.inr rfl) hh_im1_ge3 hϑ₂_lo hϑ₂_le1 hmass_im1 with hh_im2 | halt2
    · -- First alternative at `j = i - 1`: use `pair_bound` on `J_{i-2}` and `J_i`
      have hh_im2' : c₂ * δ ^ 3 * cellLen Q b i ≤ cellLen Q b (i - 2) := by
        have h1 : c₀' ≤ c₀ := min_le_left _ _
        have hsub : i - 1 - 1 = i - 2 := by omega
        rw [hsub] at hh_im2
        calc c₂ * δ ^ 3 * cellLen Q b i
            = c₀' * ϑ₂ * (c₁ * δ * cellLen Q b i) := by unfold c₂ ϑ₂; ring
          _ ≤ c₀ * ϑ₂ * cellLen Q b (i - 1) := by gcongr
          _ ≤ cellLen Q b (i - 2) := hh_im2
      -- Lower bound `kpd Q y` for every `y ∈ W_i` via `pair_bound` on `J_{i-2}` and `J_i`
      have hkpd_W : ∀ y ∈ Icc ((i : ℝ) - 2) ((i : ℝ) + 3),
          (c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i ≤ kpd Q y := by
        intro y hyW
        have hbetapos : 0 < cellBeta Q i := lt_of_lt_of_le (B_pos hQ.measurable y) (B_le_cellBeta hQ.measurable i hyW)
        have hm_i : c_m * δ ≤ (condLaw Q y).real (cellSet Q b i) := by
          have hm := eq_ky_mass hQ (b := b) (i := i) (j := i) (by omega) le_rfl (by omega) hyW
          have h1 : c_m * δ ≤ c_m * cellLen Q b i / cellBeta Q i := by
            rw [le_div_iff₀ hbetapos]
            have := mul_le_mul_of_nonneg_left hgood.1 hcm_pos.le
            linarith
          exact h1.trans hm
        have hm_im2 : (c_m * c₂) * δ ^ 4 ≤ (condLaw Q y).real (cellSet Q b (i - 2)) := by
          have hm := eq_ky_mass hQ (b := b) (i := i) (j := i - 2) le_rfl (by omega) (by omega) hyW
          have h1 : (c_m * c₂) * δ ^ 4 ≤ c_m * cellLen Q b (i - 2) / cellBeta Q i := by
            rw [le_div_iff₀ hbetapos]
            have h2 : c_m * (c₂ * δ ^ 3 * (δ * cellBeta Q i)) ≤ c_m * cellLen Q b (i - 2) := by
              have := mul_le_mul_of_nonneg_left hgood.1 (by positivity : 0 ≤ c₂ * δ ^ 3)
              exact mul_le_mul_of_nonneg_left (this.trans hh_im2') hcm_pos.le
            linarith
          exact h1.trans hm
        have hhi_pos : 0 < cellLen Q b i := lt_of_lt_of_le (by positivity) hgood.2
        have hhim1_pos : 0 < cellLen Q b (i - 1) := lt_of_lt_of_le (by positivity) hh_im1_ge3
        have hv_gap : cellStart Q i - cellStart Q (i - 1) = cellLen Q b (i - 1) :=
          cellStart_sub_eq_cellLen_pred hodd hQ (by omega) hhi_pos
        have := condLaw_isProb hQ.measurable y
        have hpair := pair_bound (μ := condLaw Q y) hQ (memLp_Q_condLaw hQ.measurable y)
          (memLp_id_condLaw hQ.measurable y) (cellSet_meas hQ b (i - 2)) (cellSet_meas hQ b i)
          hhim1_pos zero_le_one fun x hx v hv => by
            have hne_i : {u : ℝ | (i : ℝ) ≤ Q u}.Nonempty := ⟨x, hx.2.1⟩
            have hne_im1 : {u : ℝ | ((i - 1 : ℕ) : ℝ) ≤ Q u}.Nonempty :=
              ⟨x, le_trans (by exact_mod_cast Nat.sub_le i 1) hx.2.1⟩
            have hx_ge : cellStart Q i ≤ x := csInf_le (cellStart_bddBelow hodd hQ (by omega)) hx.2.1
            have hcast2 : ((i - 2 : ℕ) : ℝ) + 1 = ((i - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            have hcast1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hv_le : v ≤ cellStart Q (i - 1) := by
              refine le_csInf hne_im1 fun u hu => ?_
              have hv2 := hv.2.2
              rw [hcast2] at hv2
              have hlt : Q v < Q u := hv2.trans_le hu
              by_contra hcon
              have := hQ (le_of_lt (not_le.1 hcon)); linarith
            refine ⟨by linarith, ?_⟩
            have hQv := hv.2.2
            rw [hcast2] at hQv
            have hQx : (i : ℝ) ≤ Q x := hx.2.1
            linarith
        have hprod : (c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i ≤
            (condLaw Q y).real (cellSet Q b (i - 2)) * (condLaw Q y).real (cellSet Q b i) *
              (cellLen Q b (i - 1) * 1) := by
          have h1 : (c_m * c₂) * δ ^ 4 * (c_m * δ) ≤
              (condLaw Q y).real (cellSet Q b (i - 2)) * (condLaw Q y).real (cellSet Q b i) :=
            mul_le_mul hm_im2 hm_i (by positivity) measureReal_nonneg
          have h2 : (c_m * c₂) * δ ^ 4 * (c_m * δ) * (c₁ * δ * cellLen Q b i) ≤
              (condLaw Q y).real (cellSet Q b (i - 2)) * (condLaw Q y).real (cellSet Q b i) *
                (cellLen Q b (i - 1) * 1) := by
            rw [mul_one]
            exact mul_le_mul h1 hh_im1' (by positivity) (mul_nonneg measureReal_nonneg measureReal_nonneg)
          linarith
        exact hprod.trans hpair
      -- Average `kpd Q (q + u)` over `u ∈ [-1, 1]`
      have hPbd_ge : (2 * phi 1) * ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) ≤ Pbd (kp Q) q := by
        rw [(Pbd_eq_integral_kpd hQ q).2]
        have h1 := setIntegral_le_integral (s := Icc (-1 : ℝ) 1) (Pbd_eq_integral_kpd hQ q).1
          (Eventually.of_forall fun u => kpd_nonneg hQ _)
        refine le_trans ?_ h1
        have hconst : ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) * gam.real (Icc (-1 : ℝ) 1) =
            ∫ _u in Icc (-1 : ℝ) 1, ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) ∂gam := by
          rw [setIntegral_const, smul_eq_mul]; ring
        have h2 : ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) * gam.real (Icc (-1 : ℝ) 1) ≤
            ∫ u in Icc (-1 : ℝ) 1, kpd Q (q + u) ∂gam := by
          rw [hconst]
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (Pbd_eq_integral_kpd hQ q).1.integrableOn measurableSet_Icc fun u hu =>
              hkpd_W (q + u) ⟨by linarith [hq.1, hu.1], by linarith [hq.2, hu.2]⟩
        have h3 : (2 * phi 1) * ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) ≤
            ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) * gam.real (Icc (-1 : ℝ) 1) := by
          rw [mul_comm (2 * phi 1)]
          exact mul_le_mul_of_nonneg_left gam_real_Icc_m1_1 (by positivity)
        exact h3.trans h2
      have hcfin_le : c_fin ≤ (2 * phi 1) * (c_m ^ 2 * c₁ * c₂) := min_le_right _ _
      calc (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i
          ≤ (c_fin * exp (-3 * T) * δ ^ 6) * cellLen Q b i :=
            mul_le_mul_of_nonneg_right hfinal_ratio measureReal_nonneg
        _ ≤ (c_fin * 1 * δ ^ 6) * cellLen Q b i := by gcongr
        _ ≤ ((2 * phi 1) * (c_m ^ 2 * c₁ * c₂)) * δ ^ 6 * cellLen Q b i := by
            rw [mul_one]; gcongr
        _ = (2 * phi 1) * ((c_m ^ 2 * c₁ * c₂) * δ ^ 6 * cellLen Q b i) := by ring
        _ ≤ Pbd (kp Q) q := hPbd_ge
    · -- Second alternative at `j = i - 1`
      have h2 := halt2 q hq
      have hcfin_le : c_fin ≤ c₀' * c_m ^ 2 * c₁ ^ 3 :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hδ6_le : δ ^ 6 ≤ δ ^ 5 := by
        have : δ ^ 6 = δ ^ 5 * δ := by ring
        rw [this]; exact mul_le_of_le_one_right (by positivity) hδ_le1
      have hc0'_le : c₀' ≤ c₀ := min_le_left _ _
      calc (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i
          ≤ (c_fin * exp (-3 * T) * δ ^ 6) * cellLen Q b i :=
            mul_le_mul_of_nonneg_right hfinal_ratio measureReal_nonneg
        _ ≤ ((c₀' * c_m ^ 2 * c₁ ^ 3) * exp (-3 * T) * δ ^ 5) * cellLen Q b i := by gcongr
        _ = c₀' * exp (-3 * T) * ϑ₂ ^ 2 * (c₁ * δ * cellLen Q b i) := by unfold ϑ₂; ring
        _ ≤ c₀ * exp (-3 * T) * ϑ₂ ^ 2 * cellLen Q b (i - 1) := by
            gcongr
        _ ≤ Pbd (kp Q) q := h2
  · -- Second alternative at `j = i`
    have h1 := halt1 q hq
    have hcfin_le : c_fin ≤ c₀' * c_m ^ 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hδ6_le : δ ^ 6 ≤ δ ^ 2 := by
      have : δ ^ 6 = δ ^ 2 * δ ^ 4 := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ_pos.le hδ_le1)
    have hc0'_le : c₀' ≤ c₀ := min_le_left _ _
    calc (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i
        ≤ (c_fin * exp (-3 * T) * δ ^ 6) * cellLen Q b i :=
          mul_le_mul_of_nonneg_right hfinal_ratio measureReal_nonneg
      _ ≤ ((c₀' * c_m ^ 2) * exp (-3 * T) * δ ^ 2) * cellLen Q b i := by
          gcongr; exact measureReal_nonneg
      _ = c₀' * exp (-3 * T) * ϑ₁ ^ 2 * cellLen Q b i := by unfold ϑ₁; ring
      _ ≤ c₀ * exp (-3 * T) * ϑ₁ ^ 2 * cellLen Q b i := by
          gcongr; exact measureReal_nonneg
      _ ≤ Pbd (kp Q) q := h1

/-! ## Section 5: `thm:kyle_bound` (Local bound uniform in the fee) -/

/-- **`thm:kyle_bound` (general form)**:
    For every `N ≥ 1` and `v₀ > 0`, there is `C(N, v₀)` such that `Q(v₀) ≤ C(N, v₀)` for every
    odd nondecreasing `Q` with `p̄(Q(v)) ≤ v` a.e. on `v > 0` and `E[Q^2 p̄'(Q)] ≤ N`. -/
theorem thm_kyle_bound_general {N v₀ : ℝ} (hN : 1 ≤ N) (hv₀ : 0 < v₀) :
    ∃ C : ℝ, ∀ Q : ℝ → ℝ,
      (∀ v, Q (-v) = -Q v) → Monotone Q →
      (∀ᵐ v ∂gam, 0 < v → Pb (kp Q) (Q v) ≤ v) →
      Integrable (fun v => Q v ^ 2 * Pbd (kp Q) (Q v)) gam →
      ∫ v, Q v ^ 2 * Pbd (kp Q) (Q v) ∂gam ≤ N →
      Q v₀ ≤ C := by
  have hb : 1 ≤ v₀ + 1 := by linarith
  obtain ⟨i₀, _, hclaim⟩ := claim_of_good hb
  obtain ⟨M₀, hM₀_ge, hnoblow⟩ := no_blowup_of_claim (v₀ := v₀) (C := 20) (E := N) hv₀.le (by linarith) i₀
  refine ⟨(M₀ : ℝ), fun Q hodd hQ hle hint hE => ?_⟩
  have hQm := hQ.measurable
  have hint_vol : Integrable (fun v => phi v * (Q v ^ 2 * Pbd (kp Q) (Q v))) volume := by
    have h1 := hint
    rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun v => ?_)
    simp [toReal_gaussianPDF, gaussianPDFReal, phi]; ring
  have hE_Icc : ∫ v in Icc 0 (v₀ + 1), phi v * (Q v ^ 2 * Pbd (kp Q) (Q v)) ≤ N := by
    have h1 : ∫ v in Icc 0 (v₀ + 1), phi v * (Q v ^ 2 * Pbd (kp Q) (Q v)) ≤
        ∫ v, phi v * (Q v ^ 2 * Pbd (kp Q) (Q v)) :=
      setIntegral_le_integral hint_vol
        (Eventually.of_forall fun v => mul_nonneg (phi_pos v).le (mul_nonneg (sq_nonneg _) (Pbd_nonneg hQ _)))
    have h2 : ∫ v, phi v * (Q v ^ 2 * Pbd (kp Q) (Q v)) = ∫ v, Q v ^ 2 * Pbd (kp Q) (Q v) ∂gam := by
      rw [integral_gam]; congr 1; ext v; ring
    linarith
  have hlt := hnoblow Q (Pbd (kp Q)) (cellBeta Q) hQ (Pbd_nonneg hQ) (cellBeta_nonneg hQm)
    (sum_cellBeta_le hQm) hint_vol.integrableOn hE_Icc
    (fun i hi hgood q hq => hclaim Q hodd hQ hle i (hM₀_ge.trans hi) hgood q hq)
  exact hlt.le

/-- **`thm:kyle_bound` (solution form)**:
    For every `N ≥ 1` and `v₀ > 0`, there is `C(N, v₀)` such that `Q(v₀) ≤ C(N, v₀)` for every
    fee `z ≥ 0` and every odd nondecreasing solution `Q` at fee `z`. -/
theorem thm_kyle_bound {N v₀ : ℝ} (hN : 1 ≤ N) (hv₀ : 0 < v₀) :
    ∃ C : ℝ, ∀ (z : ℝ) (Q : ℝ → ℝ), 0 ≤ z → IsKyleSolution N z Q → Q v₀ ≤ C := by
  obtain ⟨C, hC⟩ := thm_kyle_bound_general hN hv₀
  refine ⟨C, fun z Q hz hsol => ?_⟩
  obtain ⟨hle, _, _, _, hint_Q2, hQ2_le⟩ := lem_ky_energy_solution hN hz hsol
  exact hC Q hsol.1 hsol.2.1 hle hint_Q2 hQ2_le

end V77KyleNoBlowup
