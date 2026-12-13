import PublicationRevision95d11

/-!
# Paper 1, Revision 95D, part 12: Theorem T8.3, uniform cumulative predictive log-loss

`recordDensity` is the density of the record `x_1, …, x_T` under the known population and `bayesDensity` that of the
Bayesian AR(`L`) mixture with coefficient prior `N(0, I_L)`, known innovation variance and zero padding; the products of
the one-step predictive densities. `appendix_T8_3` is the displayed bound and `appendix_T8_3_rate` the uniform rate.
The upper bound replaces the Gaussian determinant of the printed proof by Jensen's inequality at a Gaussian tilt.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)

/-! ### Product Gaussians -/

section Tilt

/-- A product of measures with densities has the product density. -/
theorem pi_withDensity_prod {L : ℕ} (μ : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (f : Fin L → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (h : ∀ i, IsProbabilityMeasure ((μ i).withDensity (f i))) :
    Measure.pi (fun i => (μ i).withDensity (f i)) = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : (univ.pi s).indicator (fun x : Fin L → ℝ => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i trivial) _).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hmi (i : Fin L) : Measurable ((s i).indicator (f i)) := (hf i).indicator (hs i)
  have hind : iIndepFun (fun (i : Fin L) (x : Fin L → ℝ) => (s i).indicator (f i) (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => (s i).indicator (f i)) fun i => (hmi i).aemeasurable
  rw [h1, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun i =>
    (hmi i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  have := (measurePreserving_eval μ i).lintegral_comp (hmi i)
  simpa using this

variable {L : ℕ}

/-- The coefficient prior `N(0, I_L)`. -/
noncomputable def prior (L : ℕ) : Measure (Fin L → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (prior L) := by unfold prior; infer_instance

/-- The tilted law, centered at `θ0` with variance `w`. -/
noncomputable def tilt (θ0 : Fin L → ℝ) (w : ℝ≥0) : Measure (Fin L → ℝ) := Measure.pi fun i => gaussianReal (θ0 i) w

instance (θ0 : Fin L → ℝ) (w : ℝ≥0) : IsProbabilityMeasure (tilt θ0 w) := by unfold tilt; infer_instance

/-- The logarithm of the density of `N(0,1)` with respect to `N(m, w)`. -/
noncomputable def logTilt (m : ℝ) (w : ℝ≥0) (x : ℝ) : ℝ := Real.log w/2-x^2/2+(x-m)^2/(2*w)

theorem gaussian_tilt (m : ℝ) (w : ℝ≥0) (hw : w ≠ 0) :
    gaussianReal 0 1 = (gaussianReal m w).withDensity fun x => ENNReal.ofReal (Real.exp (logTilt m w x)) := by
  have hw' : (0:ℝ) < w := by exact_mod_cast pos_iff_ne_zero.mpr hw
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero m hw,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold logTilt; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal logTilt
  have h1 : Real.exp (Real.log w/2) = Real.sqrt w := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw']; congr 1; ring
  rw [Real.exp_add, Real.exp_sub, h1, Real.sqrt_mul (by positivity) (w:ℝ)]
  have h3 : Real.exp (-(x-0)^2/(2*((1:ℝ≥0):ℝ))) = 1/Real.exp (x^2/2) := by
    rw [one_div, ← Real.exp_neg]; congr 1; simp; ring
  have hs := (Real.sqrt_pos.mpr hw').ne'
  have hp := (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi)).ne'
  have he := (Real.exp_pos (x^2/2)).ne'
  rw [h3]
  simp only [NNReal.coe_one, mul_one]
  have h2' : Real.exp (-((x-m)^2/(2*w)))*Real.exp ((x-m)^2/(2*w)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  linear_combination -h2'

theorem prior_eq_tilt (θ0 : Fin L → ℝ) (w : ℝ≥0) (hw : w ≠ 0) :
    prior L = (tilt θ0 w).withDensity fun θ => ENNReal.ofReal (Real.exp (∑ i, logTilt (θ0 i) w (θ i))) := by
  have h1 : prior L = Measure.pi fun i => (gaussianReal (θ0 i) w).withDensity
      fun x => ENNReal.ofReal (Real.exp (logTilt (θ0 i) w x)) := by
    unfold prior; congr 1; funext i; exact gaussian_tilt (θ0 i) w hw
  rw [h1, pi_withDensity_prod _ _ (fun i => by unfold logTilt; fun_prop) fun i => by
    rw [← gaussian_tilt (θ0 i) w hw]; infer_instance]
  congr 1; funext θ
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]

theorem gaussian_moments (m : ℝ) (w : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal m w) ∧ Integrable (fun x : ℝ => x^2) (gaussianReal m w) ∧
      ∫ x, x ∂(gaussianReal m w) = m ∧ ∫ x, x^2 ∂(gaussianReal m w) = m^2+w := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal m w) := by
    simpa using memLp_id_gaussianReal (μ := m) (v := w) 2
  have h3 := variance_eq_sub h2
  have hv : Var[id; gaussianReal m w] = w := by simp
  have hm : ∫ x, x ∂(gaussianReal m w) = m := integral_id_gaussianReal
  refine ⟨h2.integrable one_le_two, by simpa using h2.integrable_sq, hm, ?_⟩
  rw [hv] at h3
  simp only [Pi.pow_apply, id] at h3
  rw [hm] at h3; linarith

/-- Second moments of an affine function of the coefficients under the tilted law. -/
theorem tilt_sq (θ0 : Fin L → ℝ) (w : ℝ≥0) (c : Fin L → ℝ) (z : ℝ) :
    Integrable (fun θ : Fin L → ℝ => (z-∑ i, θ i*c i)^2) (tilt θ0 w) ∧
      ∫ θ, (z-∑ i, θ i*c i)^2 ∂(tilt θ0 w) = (z-∑ i, θ0 i*c i)^2+w*∑ i, c i^2 := by
  have hL (i : Fin L) : MemLp (fun x : ℝ => x*c i) 2 (gaussianReal (θ0 i) w) := by
    have : MemLp (id : ℝ → ℝ) 2 (gaussianReal (θ0 i) w) := by
      simpa using memLp_id_gaussianReal (μ := θ0 i) (v := w) 2
    exact this.mul_const (c i)
  have hLp (i : Fin L) : MemLp (fun θ : Fin L → ℝ => θ i*c i) 2 (tilt θ0 w) :=
    (hL i).comp_measurePreserving (measurePreserving_eval _ i)
  have hS : MemLp (fun θ : Fin L → ℝ => ∑ i, θ i*c i) 2 (tilt θ0 w) := memLp_finsetSum _ fun i _ => hLp i
  have hmean : ∫ θ, ∑ i, θ i*c i ∂(tilt θ0 w) = ∑ i, θ0 i*c i := by
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable one_le_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := integral_comp_eval (μ := fun i => gaussianReal (θ0 i) w) (i := i) (f := fun x : ℝ => x*c i)
      (by fun_prop)
    unfold tilt
    rw [h1, integral_mul_const, (gaussian_moments (θ0 i) w).2.2.1]
  have hvar : Var[fun θ : Fin L → ℝ => ∑ i, θ i*c i; tilt θ0 w] = w*∑ i, c i^2 := by
    have h1 := variance_sum_pi (μ := fun i => gaussianReal (θ0 i) w) (X := fun (i : Fin L) (x : ℝ) => x*c i) hL
    have h2 : (∑ i, fun θ : Fin L → ℝ => θ i*c i) = fun θ => ∑ i, θ i*c i := by funext θ; simp
    unfold tilt
    rw [← h2, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_mul_const]
    have : Var[fun x : ℝ => x; gaussianReal (θ0 i) w] = w := variance_fun_id_gaussianReal
    rw [this]
  have hi : Integrable (fun θ : Fin L → ℝ => ∑ i, θ i*c i) (tilt θ0 w) := hS.integrable one_le_two
  have hi2 := hS.integrable_sq
  have hsq : ∫ θ, (∑ i, θ i*c i)^2 ∂(tilt θ0 w) = w*∑ i, c i^2+(∑ i, θ0 i*c i)^2 := by
    have h1 := variance_eq_sub hS
    rw [hvar, hmean] at h1
    simp only [Pi.pow_apply] at h1; linarith
  have e1 : (fun θ : Fin L → ℝ => (z-∑ i, θ i*c i)^2) =
      fun θ => (z^2-2*z*∑ i, θ i*c i)+(∑ i, θ i*c i)^2 := by funext θ; ring
  rw [e1]
  have hi3 : Integrable (fun θ : Fin L → ℝ => z^2-2*z*∑ i, θ i*c i) (tilt θ0 w) :=
    (integrable_const _).sub (hi.const_mul _)
  refine ⟨hi3.add hi2, ?_⟩
  rw [integral_add hi3 hi2, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, hmean, hsq]
  simp; ring

theorem tilt_log (θ0 : Fin L → ℝ) (w : ℝ≥0) (hw : w ≠ 0) :
    Integrable (fun θ : Fin L → ℝ => ∑ i, logTilt (θ0 i) w (θ i)) (tilt θ0 w) ∧
      ∫ θ, ∑ i, logTilt (θ0 i) w (θ i) ∂(tilt θ0 w) = L/2*(Real.log w+1-w)-(∑ i, θ0 i^2)/2 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast pos_iff_ne_zero.mpr hw
  have h1 (i : Fin L) : Integrable (logTilt (θ0 i) w) (gaussianReal (θ0 i) w) ∧
      ∫ x, logTilt (θ0 i) w x ∂(gaussianReal (θ0 i) w) = (Real.log w+1-w)/2-θ0 i^2/2 := by
    obtain ⟨g1, g2, g3, g4⟩ := gaussian_moments (θ0 i) w
    have e1 : logTilt (θ0 i) w = fun x => (Real.log w/2+θ0 i^2/(2*w)-x*(θ0 i/w))+x^2*(1/(2*w)-1/2) := by
      funext x; unfold logTilt; field_simp; ring
    have i1 : Integrable (fun x => Real.log w/2+θ0 i^2/(2*w)-x*(θ0 i/w)) (gaussianReal (θ0 i) w) :=
      (integrable_const _).sub (g1.mul_const _)
    rw [e1]
    refine ⟨i1.add (g2.mul_const _), ?_⟩
    rw [integral_add i1 (g2.mul_const _), integral_sub (integrable_const _) (g1.mul_const _), integral_mul_const,
      integral_mul_const, g3, g4]
    simp; field_simp; ring
  have h2 (i : Fin L) : Integrable (fun θ : Fin L → ℝ => logTilt (θ0 i) w (θ i)) (tilt θ0 w) :=
    (measurePreserving_eval (fun i => gaussianReal (θ0 i) w) i).integrable_comp_of_integrable (h1 i).1
  refine ⟨integrable_finsetSum _ fun i _ => h2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h2 i]
  have h3 (i : Fin L) : ∫ θ, logTilt (θ0 i) w (θ i) ∂(tilt θ0 w) = (Real.log w+1-w)/2-θ0 i^2/2 := by
    unfold tilt
    rw [integral_comp_eval (μ := fun i => gaussianReal (θ0 i) w) (i := i) (h1 i).1.aestronglyMeasurable, (h1 i).2]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, Finset.sum_div]
  simp; ring

/-- **Jensen at a tilt.** For nonpositive continuous `f`,
`log ∫ e^f dN(0, I) ≥ E_tilt f + E_tilt log(dN(0,I)/d tilt)`. -/
theorem jensen_tilt (θ0 : Fin L → ℝ) (w : ℝ≥0) (hw : w ≠ 0) (f : (Fin L → ℝ) → ℝ) (hf : Measurable f)
    (hf0 : ∀ θ, f θ ≤ 0) (hfi : Integrable f (tilt θ0 w)) :
    Real.exp ((∫ θ, f θ ∂(tilt θ0 w))+(L/2*(Real.log w+1-w)-(∑ i, θ0 i^2)/2)) ≤
      ∫ θ, Real.exp (f θ) ∂(prior L) := by
  obtain ⟨h1, h2⟩ := tilt_log θ0 w hw
  set g : (Fin L → ℝ) → ℝ := fun θ => ∑ i, logTilt (θ0 i) w (θ i)
  have hgm : Measurable g := by unfold g logTilt; fun_prop
  have hint : ∫ θ, Real.exp (f θ) ∂(prior L) = ∫ θ, Real.exp (f θ+g θ) ∂(tilt θ0 w) := by
    rw [prior_eq_tilt θ0 w hw, integral_withDensity_eq_integral_toReal_smul hgm.exp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [← Real.exp_add, add_comm]
  have hexp : Integrable (fun θ => Real.exp (f θ+g θ)) (tilt θ0 w) := by
    have h3 : Integrable (fun θ => Real.exp (f θ)) (prior L) :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (hf0 θ))
    rw [prior_eq_tilt θ0 w hw, integrable_withDensity_iff_integrable_smul' hgm.exp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h3
    refine h3.congr (ae_of_all _ fun θ => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [← Real.exp_add, add_comm]
  rw [hint, ← h2, ← integral_add hfi h1]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    (hfi.add h1) hexp

end Tilt

/-! ### Densities of the record -/

section LogLoss

/-- The value `j+1` dates before date `t`, zero before date one (date `t` here is the paper's date `t+1`). -/
def lagged (z : ℕ → ℝ) (t j : ℕ) : ℝ := if j < t then z (t-1-j) else 0

/-- The conditional mean of the known population with autoregressive coefficients `φ`. -/
noncomputable def popMean (φ z : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, φ j*z (t-1-j)

/-- The density of the record under the known population: the product of the one-step conditional densities. -/
noncomputable def recordDensity (σ2 : ℝ≥0) (φ : ℕ → ℝ) (T : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∏ t ∈ Finset.range T, gaussianPDFReal (popMean φ z t) σ2 (z t)

/-- The density of the Bayesian AR(`L`) forecasts: coefficient prior `N(0, I_L)`, known variance, zero padding. -/
noncomputable def bayesDensity (σ2 : ℝ≥0) (L T : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∫ θ, ∏ t ∈ Finset.range T, gaussianPDFReal (∑ j, θ j*lagged z t j) σ2 (z t) ∂(prior L)

variable {σ2 : ℝ≥0}

theorem prod_pdf (_hσ : σ2 ≠ 0) (T : ℕ) (m z : ℕ → ℝ) :
    ∏ t ∈ Finset.range T, gaussianPDFReal (m t) σ2 (z t) =
      ((Real.sqrt (2*Real.pi*σ2))⁻¹)^T*Real.exp (-(∑ t ∈ Finset.range T, (z t-m t)^2)/(2*σ2)) := by
  unfold gaussianPDFReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- **The pointwise bound.** At every path, for every center `θ0` and variance `w > 0` of the tilt. -/
theorem log_ratio_le (hσ : σ2 ≠ 0) (φ : ℕ → ℝ) (L T : ℕ) (θ0 : Fin L → ℝ) (w : ℝ≥0) (hw : w ≠ 0) (z : ℕ → ℝ) :
    0 < recordDensity σ2 φ T z ∧ 0 < bayesDensity σ2 L T z ∧
      Real.log (recordDensity σ2 φ T z/bayesDensity σ2 L T z) ≤
        (∑ t ∈ Finset.range T, ((z t-∑ j, θ0 j*lagged z t j)^2-(z t-popMean φ z t)^2))/(2*σ2)+
          w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged z t j^2)/(2*σ2)+(∑ i, θ0 i^2)/2+
          L/2*(w-1-Real.log w) := by
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  set K := ((Real.sqrt (2*Real.pi*σ2))⁻¹)^T
  have hK : 0 < K := by have := Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi*(σ2:ℝ)); positivity
  set f : (Fin L → ℝ) → ℝ := fun θ => -(∑ t ∈ Finset.range T, (z t-∑ j, θ j*lagged z t j)^2)/(2*σ2)
  have hfm : Measurable f := by unfold f; fun_prop
  have hf0 (θ : Fin L → ℝ) : f θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hi (t : ℕ) := tilt_sq θ0 w (fun j => lagged z t j) (z t)
  have hfi : Integrable f (tilt θ0 w) :=
    ((integrable_finsetSum _ fun t _ => (hi t).1).neg).div_const _
  have hfe : ∫ θ, f θ ∂(tilt θ0 w) = -(∑ t ∈ Finset.range T, ((z t-∑ j, θ0 j*lagged z t j)^2+
      w*∑ j : Fin L, lagged z t j^2))/(2*σ2) := by
    unfold f
    rw [integral_div, integral_neg, integral_finsetSum _ fun t _ => (hi t).1]
    congr 2; exact Finset.sum_congr rfl fun t _ => (hi t).2
  have hp : recordDensity σ2 φ T z = K*Real.exp (-(∑ t ∈ Finset.range T, (z t-popMean φ z t)^2)/(2*σ2)) :=
    prod_pdf hσ T _ z
  have hq : bayesDensity σ2 L T z = K*∫ θ, Real.exp (f θ) ∂(prior L) := by
    unfold bayesDensity
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ => prod_pdf hσ T _ z)
  have hJ := jensen_tilt θ0 w hw f hfm hf0 hfi
  have hI : 0 < ∫ θ, Real.exp (f θ) ∂(prior L) := (Real.exp_pos _).trans_le hJ
  have hp0 : 0 < recordDensity σ2 φ T z := by rw [hp]; positivity
  have hq0 : 0 < bayesDensity σ2 L T z := by rw [hq]; positivity
  refine ⟨hp0, hq0, ?_⟩
  have h1 := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, hfe] at h1
  rw [Real.log_div hp0.ne' hq0.ne', hp, hq, Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_mul hK.ne' hI.ne',
    Real.log_exp]
  have h2 : (∑ t ∈ Finset.range T, ((z t-∑ j, θ0 j*lagged z t j)^2-(z t-popMean φ z t)^2))/(2*σ2)+
      w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged z t j^2)/(2*σ2) =
      -(∑ t ∈ Finset.range T, (z t-popMean φ z t)^2)/(2*σ2)-(-(∑ t ∈ Finset.range T,
        ((z t-∑ j, θ0 j*lagged z t j)^2+w*∑ j : Fin L, lagged z t j^2))/(2*σ2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
  rw [h2]; linarith

/-! ### The expected loss -/

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The record driven by `e` from zero states: `x_t = ∑_{j < t} φ_j x_{t-1-j} + e_t`. -/
def DrivenRecord (φ : ℕ → ℝ) (e x : ℕ → Ω → ℝ) : Prop := ∀ t ω, x t ω = popMean φ (fun s => x s ω) t+e t ω

theorem driven_eq (φ : ℕ → ℝ) {e x : ℕ → Ω → ℝ} (h : DrivenRecord φ e x) (t : ℕ) (ω : Ω) :
    x t ω = ∑ k ∈ Finset.range (t+1), causalInverse φ k*e (t-k) ω := by
  -- the causal filter solves the recursion
  have hsol (u : ℕ → ℝ) (t : ℕ) : conv (causalInverse φ) u t =
      popMean φ (conv (causalInverse φ) u) t+u t := by
    have h1 : PowerSeries.mk (conv (causalInverse φ) u) =
        PowerSeries.mk u+PowerSeries.X*PowerSeries.mk (conv φ (conv (causalInverse φ) u)) := by
      have h2 := mk_causalInverse φ
      rw [mk_conv φ, mk_conv]
      linear_combination (PowerSeries.mk u)*h2
    have h3 := congrArg (PowerSeries.coeff t) h1
    cases t with
    | zero => simpa [popMean] using h3
    | succ t =>
      rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h3
      rw [h3, add_comm]; congr 1
  change x t ω = conv (causalInverse φ) (fun s => e s ω) t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [h t ω, hsol]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      change φ j*x (t-1-j) ω = _
      rw [ih (t-1-j) (by have := Finset.mem_range.mp hj; omega)]

/-- **The likelihood ratio integrates to one.** -/
theorem ratio_lintegral (hσ : σ2 ≠ 0) {e x : ℕ → Ω → ℝ} (hem : ∀ t, Measurable (e t))
    (hlaw : ∀ t, HasLaw (e t) (gaussianReal 0 σ2) P) (hind : iIndepFun e P) (φ : ℕ → ℝ) (h : DrivenRecord φ e x)
    (L : ℕ) (θ : Fin L → ℝ) (T : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∏ t ∈ Finset.range T, gaussianPDFReal (∑ j, θ j*lagged (fun s => x s ω) t j) σ2 (x t ω)/
      gaussianPDFReal (popMean φ (fun s => x s ω) t) σ2 (x t ω)) ∂P = 1 := by
  -- the record as a function of the shocks
  let Xs : (ℕ → ℝ) → ℕ → ℝ := fun u t => ∑ k ∈ Finset.range (t+1), causalInverse φ k*u (t-k)
  have hXs (ω : Ω) (t : ℕ) : x t ω = Xs (fun s => e s ω) t := driven_eq φ h t ω
  have hXm (t : ℕ) : Measurable fun u => Xs u t := by unfold Xs; fun_prop
  let R : (ℕ → ℝ) → ℕ → ℝ := fun z t => gaussianPDFReal (∑ j, θ j*lagged z t j) σ2 (z t)/
    gaussianPDFReal (popMean φ z t) σ2 (z t)
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hR0 (z : ℕ → ℝ) (t : ℕ) : 0 ≤ R z t := div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hRX (t : ℕ) : Measurable fun u => R (Xs u) t := by
    have h1 : Measurable fun u => ∑ j, θ j*lagged (Xs u) t j := Finset.measurable_fun_sum _ fun j _ => by
      unfold lagged; split_ifs
      · exact (hXm _).const_mul _
      · exact measurable_const
    have h2 : Measurable fun u => popMean φ (Xs u) t := Finset.measurable_fun_sum _ fun j _ => (hXm _).const_mul _
    simp only [R, gaussianPDFReal]
    have h3 := hXm t
    fun_prop
  induction T with
  | zero => simp
  | succ T ih =>
    let cut : (ℕ → ℝ) → ℕ → ℝ := fun u s => if s < T then u s else 0
    let U : Ω → ℕ → ℝ := fun ω => cut fun s => e s ω
    have hcut (u : ℕ → ℝ) (t : ℕ) (ht : t < T) : Xs (cut u) t = Xs u t :=
      Finset.sum_congr rfl fun k _ => by simp only [cut]; rw [ite_eq_left (by omega)]
    have hUm : Measurable U := Measurable.of_eval fun s => by
      simp only [U, cut]; split_ifs
      · exact hem s
      · exact measurable_const
    have hindU : IndepFun U (e T) P := by
      have h1 := hind.indepFun_finset (Finset.range T) {T} (by simp) hem
      have h2 : U = (fun (a : Finset.range T → ℝ) (s : ℕ) => if hs : s ∈ Finset.range T then a ⟨s, hs⟩ else 0) ∘
          fun ω (i : Finset.range T) => e i ω := by
        funext ω s; simp only [U, cut, Function.comp, Finset.mem_range]; split_ifs <;> rfl
      have h3 : e T = (fun a : ({T} : Finset ℕ) → ℝ => a ⟨T, by simp⟩) ∘ fun ω (i : ({T} : Finset ℕ)) => e i ω := by
        funext ω; rfl
      rw [h2, h3]
      refine h1.comp (Measurable.of_eval fun s => ?_) (measurable_pi_apply _)
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    let F : (ℕ → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (∏ t ∈ Finset.range T, R (Xs u) t)
    have hFm : Measurable F := (Finset.measurable_fun_prod _ fun t _ => hRX t).ennreal_ofReal
    let m1 : (ℕ → ℝ) → ℝ := fun u => ∑ j, θ j*lagged (Xs u) T j
    let m0 : (ℕ → ℝ) → ℝ := fun u => popMean φ (Xs u) T
    have hm1 : Measurable m1 := Finset.measurable_fun_sum _ fun j _ => by
      unfold lagged; split_ifs
      · exact (hXm _).const_mul _
      · exact measurable_const
    have hm0 : Measurable m0 := Finset.measurable_fun_sum _ fun j _ => (hXm _).const_mul _
    let G : (ℕ → ℝ) × ℝ → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (gaussianPDFReal (m1 p.1) σ2 (m0 p.1+p.2)/gaussianPDFReal (m0 p.1) σ2 (m0 p.1+p.2))
    have hGm : Measurable G := by
      simp only [G, gaussianPDFReal]; fun_prop
    have hGu (u : ℕ → ℝ) : Measurable fun y => G (u, y) := hGm.comp measurable_prodMk_left
    have hFG : Measurable fun p : (ℕ → ℝ) × ℝ => F p.1*G p := (hFm.comp measurable_fst).mul hGm
    have hG (u : ℕ → ℝ) : ∫⁻ y, G (u, y) ∂(gaussianReal 0 σ2) = 1 := by
      rw [gaussianReal_of_var_ne_zero 0 hσ, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
        (hGu u)]
      have h1 (y : ℝ) : (gaussianPDF 0 σ2*fun y => G (u, y)) y = gaussianPDF (m1 u-m0 u) σ2 y := by
        simp only [Pi.mul_apply, gaussianPDF, G]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        congr 1
        have h2 : gaussianPDFReal (m0 u) σ2 (m0 u+y) = gaussianPDFReal 0 σ2 y := by
          unfold gaussianPDFReal; congr 3; ring
        have h3 : gaussianPDFReal (m1 u) σ2 (m0 u+y) = gaussianPDFReal (m1 u-m0 u) σ2 y := by
          unfold gaussianPDFReal; congr 3; ring
        rw [h2, h3]
        have := (gaussianPDFReal_pos 0 σ2 y hσ).ne'
        field_simp
      simp_rw [h1]
      exact lintegral_gaussianPDF_eq_one _ hσ
    have hfac (ω : Ω) : ENNReal.ofReal (∏ t ∈ Finset.range (T+1), R (fun s => x s ω) t) = F (U ω)*G (U ω, e T ω) := by
      have h1 : (fun s => x s ω) = Xs (fun s => e s ω) := funext (hXs ω)
      rw [Finset.prod_range_succ, ENNReal.ofReal_mul (Finset.prod_nonneg fun t _ => hR0 _ t), h1]
      have hl (t : ℕ) (ht : t ≤ T) (j : ℕ) : lagged (Xs (U ω)) t j = lagged (Xs fun s => e s ω) t j := by
        unfold lagged; split_ifs with hj
        · exact hcut (fun s => e s ω) (t-1-j) (by omega)
        · rfl
      have hpm (t : ℕ) (ht : t ≤ T) : popMean φ (Xs (U ω)) t = popMean φ (Xs fun s => e s ω) t :=
        Finset.sum_congr rfl fun j hj => by
          rw [show Xs (U ω) (t-1-j) = _ from hcut (fun s => e s ω) (t-1-j) (by have := Finset.mem_range.mp hj; omega)]
      congr 1
      · simp only [F]; congr 1
        refine Finset.prod_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        simp only [R]
        rw [hpm t ht'.le, show Xs (U ω) t = _ from hcut (fun s => e s ω) t ht']
        simp only [hl t ht'.le]
      · simp only [G, R, m1, m0]
        have h2 : Xs (fun s => e s ω) T = popMean φ (Xs (U ω)) T+e T ω := by
          rw [hpm T le_rfl, ← hXs, h T ω, h1]
        rw [h2, hpm T le_rfl]
        simp only [hl T le_rfl]
    have hgoal : (∫⁻ ω, ENNReal.ofReal (∏ t ∈ Finset.range (T+1), R (fun s => x s ω) t) ∂P) = 1 := by
      simp_rw [hfac]
      have h1 : (∫⁻ ω, F (U ω)*G (U ω, e T ω) ∂P) =
          ∫⁻ p, F p.1*G p ∂(P.map fun ω => (U ω, e T ω)) := by
        rw [lintegral_map hFG (hUm.prodMk (hem T))]
      rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable (hem T).aemeasurable).mp hindU, (hlaw T).map_eq]
      have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).mpr inferInstance
      rw [lintegral_prod _ hFG.aemeasurable]
      change (∫⁻ u, ∫⁻ y, F u*G (u, y) ∂(gaussianReal 0 σ2) ∂(P.map U)) = 1
      have h2 (u : ℕ → ℝ) : ∫⁻ y, F u*G (u, y) ∂(gaussianReal 0 σ2) = F u := by
        rw [lintegral_const_mul _ (hGu u), hG, mul_one]
      simp_rw [h2]
      rw [lintegral_map hFm hUm, ← ih]
      refine lintegral_congr fun ω => ?_
      have h1' : (fun s => x s ω) = Xs (fun s => e s ω) := funext (hXs ω)
      simp only [F]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      simp only [R]
      have hl (j : ℕ) : lagged (Xs (U ω)) t j = lagged (Xs fun s => e s ω) t j := by
        unfold lagged; split_ifs with hj
        · exact hcut (fun s => e s ω) (t-1-j) (by omega)
        · rfl
      have hpm : popMean φ (Xs (U ω)) t = popMean φ (Xs fun s => e s ω) t :=
        Finset.sum_congr rfl fun j hj => by
          rw [show Xs (U ω) (t-1-j) = _ from hcut (fun s => e s ω) (t-1-j) (by have := Finset.mem_range.mp hj; omega)]
      rw [hpm, show Xs (U ω) t = _ from hcut (fun s => e s ω) t ht', hXs ω t, h1']
      simp only [hl]
    exact hgoal

/-- A record of the known population from zero states: `x 0` is the paper's `x_1`, and `y i t` the state after date
`t+1`. -/
structure StateRecord (a κ : ℝ) (q r : ι → ℝ) (e x : ℕ → Ω → ℝ) (y : ι → ℕ → Ω → ℝ) : Prop where
  first : ∀ ω, x 0 ω = e 0 ω
  state0 : ∀ i ω, y i 0 ω = (1-r i)*x 0 ω
  price : ∀ t ω, x (t+1) ω = a*x t ω+κ*∑ i, q i*y i t ω+e (t+1) ω
  state : ∀ i t ω, y i (t+1) ω = r i*y i t ω+(1-r i)*x (t+1) ω

theorem StateRecord.driven {a κ : ℝ} {q r : ι → ℝ} {e x : ℕ → Ω → ℝ} {y : ι → ℕ → Ω → ℝ}
    (h : StateRecord a κ q r e x y) : DrivenRecord (minuteTap a κ q r) e x := by
  have hyx (i : ι) (s : ℕ) (ω : Ω) : y i s ω = ∑ m ∈ Finset.range (s+1), (1-r i)*r i^m*x (s-m) ω := by
    induction s with
    | zero => rw [h.state0]; simp
    | succ s ih =>
      rw [h.state, ih, Finset.sum_range_succ' _ (s+1), Finset.mul_sum]
      simp only [pow_zero, mul_one, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_sub_add_right]; ring
  intro t ω
  cases t with
  | zero => rw [h.first]; simp [popMean]
  | succ t =>
    rw [h.price]
    congr 1
    unfold popMean minuteTap Paper1Revision40.passiveAR Paper1Revision40.kernelTap
    simp only [add_mul, Finset.sum_add_distrib, Nat.add_sub_cancel]
    congr 1
    · simp
    · simp only [hyx, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

/-- Moments of the shocks. -/
theorem shock_products {e : ℕ → Ω → ℝ} (hem : ∀ t, Measurable (e t)) (hlaw : ∀ t, HasLaw (e t) (gaussianReal 0 σ2) P)
    (hind : iIndepFun e P) : (∀ t, MemLp (e t) 2 P) ∧ ∀ s t, ∫ ω, e s ω*e t ω ∂P = if s = t then (σ2:ℝ) else 0 := by
  have hL (t : ℕ) : MemLp (e t) 2 P := by
    have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 σ2) := by simpa using memLp_id_gaussianReal (μ := 0) (v := σ2) 2
    rw [← (hlaw t).map_eq] at h1
    exact (memLp_map_measure_iff (by fun_prop) (hem t).aemeasurable).mp h1
  have h0 (t : ℕ) : ∫ ω, e t ω ∂P = 0 := by
    have := (gaussian_moments 0 σ2).2.2.1
    rw [← (hlaw t).map_eq, integral_map (hem t).aemeasurable (by fun_prop)] at this; exact this
  refine ⟨hL, fun s t => ?_⟩
  split_ifs with hst
  · subst hst
    have := (gaussian_moments 0 σ2).2.2.2
    rw [← (hlaw s).map_eq, integral_map (hem s).aemeasurable (by fun_prop)] at this
    simp only [← pow_two]; rw [this]; ring
  · rw [(hind.indepFun hst).integral_fun_mul_eq_mul_integral (hem s).aestronglyMeasurable
      (hem t).aestronglyMeasurable, h0, zero_mul]

/-- **Theorem T8.3.** The record starts from zero states, there are no probes, and the news are iid `N(0, σ²)`. Any
finite number of classes with nonnegative contributions, memory rates in `[0, r̄]`, `a ≥ 0` and budget `S ≤ s̄ < 1`. For
`T, L ≥ 1` the log-loss of the Bayesian AR(`L`) density relative to the known-population density is integrable and
`0 ≤ E_P log(p/q_L) ≤ s̄²/2 + (L/2) log(1 + T/(1-s̄)²) + T s̄² r̄^{2L}/(2 (1-s̄)²)`. -/
theorem appendix_T8_3 (hσ : σ2 ≠ 0) {a κ : ℝ} {q r : ι → ℝ} (h : PositiveLoop a κ q r) (sbar rbar : ℝ)
    (hs : a+κ*∑ i, q i ≤ sbar) (hs1 : sbar < 1) (hr : ∀ i, r i ≤ rbar) (hr0 : 0 ≤ rbar) {e x : ℕ → Ω → ℝ}
    {y : ι → ℕ → Ω → ℝ} (hem : ∀ t, Measurable (e t)) (hlaw : ∀ t, HasLaw (e t) (gaussianReal 0 σ2) P)
    (hind : iIndepFun e P) (hrec : StateRecord a κ q r e x y) (T L : ℕ) (hL : 1 ≤ L) :
    let p := fun ω => recordDensity σ2 (minuteTap a κ q r) T (fun s => x s ω)
    let qL := fun ω => bayesDensity σ2 L T (fun s => x s ω)
    Integrable (fun ω => Real.log (p ω/qL ω)) P ∧ 0 ≤ ∫ ω, Real.log (p ω/qL ω) ∂P ∧
      ∫ ω, Real.log (p ω/qL ω) ∂P ≤ sbar^2/2+L/2*Real.log (1+T/(1-sbar)^2)+
        T*sbar^2*rbar^(2*L)/(2*(1-sbar)^2) := by
  intro p qL
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  set φ := minuteTap a κ q r
  set ψ := causalInverse φ
  have hd : DrivenRecord φ e x := hrec.driven
  obtain ⟨heL, hcov⟩ := shock_products hem hlaw hind
  have hψ0 (k : ℕ) : 0 ≤ ψ k := h.response_nonneg k
  have hxe (t : ℕ) : x t = fun ω => ∑ k ∈ Finset.range (t+1), ψ k*e (t-k) ω := funext (driven_eq φ hd t)
  have hxm (t : ℕ) : Measurable (x t) := by rw [hxe]; fun_prop
  have hxL (t : ℕ) : MemLp (x t) 2 P := by rw [hxe]; exact memLp_finsetSum _ fun k _ => (heL _).const_mul _
  have hS0 : 0 ≤ a+κ*∑ i, q i := by
    rw [Finset.mul_sum]; exact add_nonneg h.carry (Finset.sum_nonneg fun i _ => h.weight i)
  have hs0 : 0 ≤ sbar := hS0.trans hs
  have h1s : 0 < 1-sbar := by linarith
  set B := (σ2:ℝ)/(1-sbar)^2
  have hB0 : 0 ≤ B := by positivity
  -- second moments of prices
  have hex (t s : ℕ) (hst : s < t) : ∫ ω, e t ω*x s ω ∂P = 0 := by
    have e1 : (fun ω => e t ω*x s ω) = fun ω => ∑ k ∈ Finset.range (s+1), ψ k*(e t ω*e (s-k) ω) := by
      funext ω; rw [hxe, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have i1 (k : ℕ) : Integrable (fun ω => ψ k*(e t ω*e (s-k) ω)) P := ((heL t).integrable_mul (heL _)).const_mul _
    rw [e1, integral_finsetSum _ fun k _ => i1 k]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, hcov, ite_eq_right (by omega), mul_zero]
  have hx2 (t : ℕ) : ∫ ω, x t ω^2 ∂P ≤ B := by
    have e1 : (fun ω => x t ω^2) = fun ω => ∑ k ∈ Finset.range (t+1), ∑ l ∈ Finset.range (t+1),
        ψ k*ψ l*(e (t-k) ω*e (t-l) ω) := by
      funext ω; rw [hxe, pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hi (k l : ℕ) : Integrable (fun ω => ψ k*ψ l*(e (t-k) ω*e (t-l) ω)) P :=
      ((heL _).integrable_mul (heL _)).const_mul _
    rw [e1, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    have e2 : ∀ k ∈ Finset.range (t+1), ∫ ω, ∑ l ∈ Finset.range (t+1), ψ k*ψ l*(e (t-k) ω*e (t-l) ω) ∂P = ψ k^2*σ2 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [integral_finsetSum _ fun l _ => hi k l, Finset.sum_eq_single k]
      · rw [integral_const_mul, hcov, ite_eq_left rfl]; ring
      · intro l hl hlk
        have hl' := Finset.mem_range.mp hl
        rw [integral_const_mul, hcov, ite_eq_right (by omega), mul_zero]
      · intro h'; exact absurd hk h'
    rw [Finset.sum_congr rfl e2, ← Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (t+1), ψ k^2 ≤ (∑ k ∈ Finset.range (t+1), ψ k)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hψ0 k
    have h2 : ∑ k ∈ Finset.range (t+1), ψ k ≤ 1/(1-sbar) := by
      have h3 := h.response_tsum
      have h4 : ∑ k ∈ Finset.range (t+1), ψ k ≤ ∑' m, ‖minuteResponse a κ q r m‖ := by
        calc _ = ∑ k ∈ Finset.range (t+1), ‖minuteResponse a κ q r k‖ :=
              Finset.sum_congr rfl fun k _ => (Real.norm_of_nonneg (hψ0 k)).symm
          _ ≤ _ := h.response_summable.sum_le_tsum _ fun _ _ => norm_nonneg _
      rw [h3] at h4
      exact h4.trans (one_div_le_one_div_of_le h1s (by linarith))
    have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hψ0 k) h2 2
    calc _ ≤ (1/(1-sbar))^2*σ2 := mul_le_mul_of_nonneg_right (h1.trans h3) hσ'.le
      _ = B := by simp only [B]; field_simp
  -- the taps
  have hκq (i : ι) : 0 ≤ κ*q i*(1-r i) := mul_nonneg (h.weight i) (by linarith [(h.memory i).2])
  have hφ0 (j : ℕ) : 0 ≤ φ j := by
    unfold φ; rw [minuteTap_eq_unit]
    exact Paper1Revision40.passive_ar_nonneg _ _ _ _ _ h.carry zero_le_one (fun i _ => hκq i)
      (fun i _ => (h.memory i).1) j
  have hφs : HasSum φ (a+κ*∑ i, q i) := by
    have h1 := Paper1Revision40.passive_ar_hasSum Finset.univ (fun i => κ*q i*(1-r i)) r a 1 fun i _ =>
      ⟨⟨(h.memory i).1, (h.memory i).2.le⟩, (h.memory i).2⟩
    rw [← minuteTap_eq_unit] at h1
    convert h1 using 1
    rw [one_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel_right₀ _ (by linarith [(h.memory i).2])).symm
  have hκS : ∑ i, κ*q i ≤ sbar := by rw [← Finset.mul_sum]; linarith [h.carry]
  have htailsum (t : ℕ) : ∑ j ∈ (Finset.range t).filter (fun j => L ≤ j), φ j ≤ sbar*rbar^L := by
    have h1 : HasSum (fun m => φ (m+L)) (∑ i, κ*q i*r i^L) := by
      have h2 (i : ι) : HasSum (fun m => κ*q i*(1-r i)*r i^(m+L)) (κ*q i*r i^L) := by
        have hg := (hasSum_geometric_of_lt_one (h.memory i).1 (h.memory i).2).mul_left (κ*q i*(1-r i)*r i^L)
        have hne : 1-r i ≠ 0 := by linarith [(h.memory i).2]
        convert hg using 1
        · funext m; ring
        · field_simp
      refine (hasSum_sum fun i (_ : i ∈ Finset.univ) => h2 i).congr_fun fun m => ?_
      simp only [φ, minuteTap_eq_unit]; unfold Paper1Revision40.passiveAR Paper1Revision40.kernelTap
      rw [ite_eq_right (by omega), zero_add, one_mul]
    have h2 : ∑ j ∈ (Finset.range t).filter (fun j => L ≤ j), φ j = ∑ m ∈ Finset.range (t-L), φ (m+L) := by
      refine Finset.sum_nbij' (fun j => j-L) (fun m => m+L) ?_ ?_ ?_ ?_ ?_
      all_goals intro j hj; simp at hj ⊢
      · omega
      · omega
      · omega
      · rw [Nat.sub_add_cancel hj.2]
    rw [h2]
    refine (sum_le_hasSum _ (fun m _ => hφ0 _) h1).trans ?_
    calc _ ≤ ∑ i, κ*q i*rbar^L := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.memory i).1 (hr i) _) (h.weight i)
      _ = (∑ i, κ*q i)*rbar^L := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hκS (pow_nonneg hr0 _)
  -- the center of the tilt and the tail
  set θ0 : Fin L → ℝ := fun j => φ j
  let tail : ℕ → Ω → ℝ := fun t ω => ∑ j ∈ (Finset.range t).filter (fun j => L ≤ j), φ j*x (t-1-j) ω
  have hresid (t : ℕ) (ω : Ω) : x t ω-∑ j, θ0 j*lagged (fun s => x s ω) t j = e t ω+tail t ω := by
    have h1 : ∑ j : Fin L, θ0 j*lagged (fun s => x s ω) t j =
        ∑ j ∈ (Finset.range t).filter (fun j => ¬L ≤ j), φ j*x (t-1-j) ω := by
      rw [Fin.sum_univ_eq_sum_range fun j => φ j*lagged (fun s => x s ω) t j]
      unfold lagged
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext j; simp; omega
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.range t) (fun j => L ≤ j) fun j => φ j*x (t-1-j) ω
    have h3 := hd t ω
    unfold popMean at h3
    rw [h1, h3, ← h2]; simp only [tail]; ring
  have htailL (t : ℕ) : MemLp (tail t) 2 P := memLp_finsetSum _ fun j _ => (hxL _).const_mul _
  have hetail (t : ℕ) : ∫ ω, e t ω*tail t ω ∂P = 0 := by
    have e1 : (fun ω => e t ω*tail t ω) = fun ω => ∑ j ∈ (Finset.range t).filter (fun j => L ≤ j),
        φ j*(e t ω*x (t-1-j) ω) := by
      funext ω; simp only [tail]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have i1 (j : ℕ) : Integrable (fun ω => φ j*(e t ω*x (t-1-j) ω)) P := ((heL t).integrable_mul (hxL _)).const_mul _
    rw [e1, integral_finsetSum _ fun j _ => i1 j]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [integral_const_mul, hex _ _ (by omega), mul_zero]
  have htail2 (t : ℕ) : ∫ ω, tail t ω^2 ∂P ≤ (sbar*rbar^L)^2*B := by
    set J := (Finset.range t).filter (fun j => L ≤ j)
    set c := ∑ j ∈ J, φ j
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun j _ => hφ0 j
    have h1 (ω : Ω) : tail t ω^2 ≤ c*∑ j ∈ J, φ j*x (t-1-j) ω^2 := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => Real.sqrt (φ j)) fun j => Real.sqrt (φ j)*x (t-1-j) ω
      have h3 : ∑ j ∈ J, Real.sqrt (φ j)*(Real.sqrt (φ j)*x (t-1-j) ω) = tail t ω :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hφ0 j)]
      have h4 : ∑ j ∈ J, Real.sqrt (φ j)^2 = c := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hφ0 j)
      have h5 : ∑ j ∈ J, (Real.sqrt (φ j)*x (t-1-j) ω)^2 = ∑ j ∈ J, φ j*x (t-1-j) ω^2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hφ0 j)]
      rwa [h3, h4, h5] at h2
    have hi : Integrable (fun ω => c*∑ j ∈ J, φ j*x (t-1-j) ω^2) P :=
      (integrable_finsetSum _ fun j _ => (hxL _).integrable_sq.const_mul _).const_mul _
    calc _ ≤ ∫ ω, c*∑ j ∈ J, φ j*x (t-1-j) ω^2 ∂P := integral_mono (htailL t).integrable_sq hi h1
      _ = c*∑ j ∈ J, φ j*∫ ω, x (t-1-j) ω^2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => (hxL _).integrable_sq.const_mul _]
          congr 1; exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      _ ≤ c*∑ j ∈ J, φ j*B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hx2 _) (hφ0 j)) hc0
      _ = c^2*B := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 (htailsum t) 2) hB0
  have hθ0 : ∑ i, θ0 i^2 ≤ sbar^2 := by
    have h1 : ∑ i : Fin L, θ0 i^2 = ∑ j ∈ Finset.range L, φ j^2 := Fin.sum_univ_eq_sum_range (fun j => φ j^2) L
    rw [h1]
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hφ0 j).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hφ0 j)
      ((sum_le_hasSum _ (fun j _ => hφ0 j) hφs).trans hs) 2
  -- the variance of the tilt
  set A := (T:ℝ)/(1-sbar)^2
  have hA0 : 0 ≤ A := by positivity
  set w : ℝ≥0 := ⟨1/(1+A), by positivity⟩
  have hwv : (w:ℝ) = 1/(1+A) := rfl
  have hw0 : w ≠ 0 := by
    intro h'; have : (w:ℝ) = 0 := by rw [h']; rfl
    rw [hwv] at this; have h2 : (0:ℝ) < 1/(1+A) := by positivity
    linarith
  -- the pointwise upper bound and its expectation
  let U : Ω → ℝ := fun ω => (∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2))/(2*σ2)+
    w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2)/(2*σ2)+(∑ i, θ0 i^2)/2+
    L/2*(w-1-Real.log w)
  have hpt (ω : Ω) := log_ratio_le hσ φ L T θ0 w hw0 (fun s => x s ω)
  have hle (ω : Ω) : Real.log (p ω/qL ω) ≤ U ω := by
    refine (hpt ω).2.2.trans (le_of_eq ?_)
    simp only [U, hresid]
    congr 5
    funext t
    rw [show x t ω-popMean φ (fun s => x s ω) t = e t ω by rw [hd t ω]; ring]
  have hlagI (t : ℕ) (j : ℕ) : Integrable (fun ω => lagged (fun s => x s ω) t j^2) P ∧
      ∫ ω, lagged (fun s => x s ω) t j^2 ∂P ≤ B := by
    unfold lagged
    by_cases hj : j < t
    · simp only [ite_eq_left hj]; exact ⟨(hxL _).integrable_sq, hx2 _⟩
    · simp only [ite_eq_right hj]; simp [hB0]
  have hdI (t : ℕ) : Integrable (fun ω => (e t ω+tail t ω)^2-e t ω^2) P ∧
      ∫ ω, ((e t ω+tail t ω)^2-e t ω^2) ∂P ≤ (sbar*rbar^L)^2*B := by
    have e1 : (fun ω => (e t ω+tail t ω)^2-e t ω^2) = fun ω => 2*(e t ω*tail t ω)+tail t ω^2 := by funext ω; ring
    have i1 : Integrable (fun ω => e t ω*tail t ω) P := (heL t).integrable_mul (htailL t)
    rw [e1]
    refine ⟨(i1.const_mul 2).add (htailL t).integrable_sq, ?_⟩
    rw [integral_add (i1.const_mul 2) (htailL t).integrable_sq, integral_const_mul, hetail, mul_zero, zero_add]
    exact htail2 t
  have I1 : Integrable (fun ω => ∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2)) P :=
    integrable_finsetSum _ fun t _ => (hdI t).1
  have I2 : Integrable (fun ω => ∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2) P :=
    integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun j _ => (hlagI t j).1
  have hUI : Integrable U P := (((I1.div_const _).add ((I2.const_mul _).div_const _)).add
    (integrable_const _)).add (integrable_const _)
  have hUE : ∫ ω, U ω ∂P ≤ sbar^2/2+L/2*Real.log (1+T/(1-sbar)^2)+T*sbar^2*rbar^(2*L)/(2*(1-sbar)^2) := by
    have e1 : ∫ ω, U ω ∂P = (∫ ω, ∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2) ∂P)/(2*σ2)+
        w*(∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2 ∂P)/(2*σ2)+(∑ i, θ0 i^2)/2+
        L/2*(w-1-Real.log w) := by
      simp only [U]
      have j1 : Integrable (fun ω => (∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2))/(2*σ2)) P := I1.div_const _
      have j2 : Integrable (fun ω => w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2)/(2*σ2)) P :=
        (I2.const_mul _).div_const _
      have j3 : Integrable (fun ω => (∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2))/(2*σ2)+
          w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2)/(2*σ2)) P := j1.add j2
      have j4 : Integrable (fun ω => (∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2))/(2*σ2)+
          w*(∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2)/(2*σ2)+(∑ i, θ0 i^2)/2) P :=
        j3.add (integrable_const _)
      rw [integral_add j4 (integrable_const _), integral_add j3 (integrable_const _), integral_add j1 j2, integral_div,
        integral_div, integral_const_mul]
      simp
    have b1 : ∫ ω, ∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2) ∂P ≤ T*((sbar*rbar^L)^2*B) := by
      rw [integral_finsetSum _ fun t _ => (hdI t).1]
      calc _ ≤ ∑ t ∈ Finset.range T, (sbar*rbar^L)^2*B := Finset.sum_le_sum fun t _ => (hdI t).2
        _ = _ := by simp
    have b2 : ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2 ∂P ≤ T*(L*B) := by
      have i2 (t : ℕ) : Integrable (fun ω => ∑ j : Fin L, lagged (fun s => x s ω) t j^2) P :=
        integrable_finsetSum _ fun j _ => (hlagI t j).1
      rw [integral_finsetSum _ fun t _ => i2 t]
      calc _ ≤ ∑ t ∈ Finset.range T, (L*B : ℝ) := Finset.sum_le_sum fun t _ => by
            have i3 (j : Fin L) : Integrable (fun ω => lagged (fun s => x s ω) t j^2) P := (hlagI t j).1
            rw [integral_finsetSum _ fun j _ => i3 j]
            calc _ ≤ ∑ j : Fin L, B := Finset.sum_le_sum fun j _ => (hlagI t j).2
              _ = _ := by simp
        _ = _ := by simp
    have hlogw : Real.log w = -Real.log (1+A) := by rw [hwv, one_div, Real.log_inv]
    have hwA : (w:ℝ)*A+w = 1 := by rw [hwv]; field_simp; ring
    rw [e1]
    have c1 : (∫ ω, ∑ t ∈ Finset.range T, ((e t ω+tail t ω)^2-e t ω^2) ∂P)/(2*σ2) ≤
        T*sbar^2*rbar^(2*L)/(2*(1-sbar)^2) := by
      calc _ ≤ T*((sbar*rbar^L)^2*B)/(2*σ2) := div_le_div_of_nonneg_right b1 (by positivity)
        _ = _ := by simp only [B]; field_simp; ring
    have c2 : w*(∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin L, lagged (fun s => x s ω) t j^2 ∂P)/(2*σ2) ≤ L/2*(w*A) := by
      calc _ ≤ w*(T*(L*B))/(2*σ2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b2 w.2) (by positivity)
        _ = _ := by simp only [B, A]; field_simp
    have c3 : L/2*(w*A)+L/2*(w-1-Real.log w) = L/2*Real.log (1+A) := by
      rw [hlogw]; linear_combination (L/2:ℝ)*hwA
    have hθ' : (∑ i, θ0 i^2)/2 ≤ sbar^2/2 := by linarith
    change _ ≤ sbar^2/2+L/2*Real.log (1+A)+_
    linarith
  -- the inverse ratio has expectation one
  let ratio : Ω → (Fin L → ℝ) → ℝ := fun ω θ => ∏ t ∈ Finset.range T,
    gaussianPDFReal (∑ j, θ j*lagged (fun s => x s ω) t j) σ2 (x t ω)/
      gaussianPDFReal (popMean φ (fun s => x s ω) t) σ2 (x t ω)
  have hlagm (t j : ℕ) : Measurable fun ω => lagged (fun s => x s ω) t j := by
    unfold lagged; split_ifs
    · exact hxm _
    · exact measurable_const
  have hpopm (t : ℕ) : Measurable fun ω => popMean φ (fun s => x s ω) t :=
    Finset.measurable_fun_sum _ fun j _ => (hxm _).const_mul _
  have hratm : Measurable (Function.uncurry ratio) := by
    refine Finset.measurable_fun_prod _ fun t _ => ?_
    have h1 : Measurable fun z : Ω × (Fin L → ℝ) => ∑ j : Fin L, z.2 j*lagged (fun s => x s z.1) t j :=
      Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul
        ((hlagm t j).comp measurable_fst)
    have h2 : Measurable fun z : Ω × (Fin L → ℝ) => popMean φ (fun s => x s z.1) t := (hpopm t).comp measurable_fst
    have h3 : Measurable fun z : Ω × (Fin L → ℝ) => x t z.1 := (hxm t).comp measurable_fst
    simp only [gaussianPDFReal]; fun_prop
  have hrat0 (ω : Ω) (θ : Fin L → ℝ) : 0 ≤ ratio ω θ :=
    Finset.prod_nonneg fun t _ => div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hqp (ω : Ω) : qL ω/p ω = ∫ θ, ratio ω θ ∂(prior L) := by
    simp only [qL, p, bayesDensity, recordDensity, ratio, Finset.prod_div_distrib]
    rw [integral_div]
  have hratI (ω : Ω) : Integrable (ratio ω) (prior L) := by
    have hKp : ∀ θ, ratio ω θ ≤ ((Real.sqrt (2*Real.pi*σ2))⁻¹)^T/p ω := fun θ => by
      simp only [ratio, Finset.prod_div_distrib]
      refine div_le_div_of_nonneg_right ?_ (hpt ω).1.le
      rw [prod_pdf hσ T _ fun s => x s ω]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    exact (integrable_const (((Real.sqrt (2*Real.pi*σ2))⁻¹)^T/p ω)).mono'
      (hratm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (hrat0 ω θ)]; exact hKp θ)
  have hqpm : Measurable fun ω => qL ω/p ω := by
    simp_rw [hqp]
    exact (hratm.stronglyMeasurable.integral_prod_right' (ν := prior L)).measurable
  have hone : ∫⁻ ω, ENNReal.ofReal (qL ω/p ω) ∂P = 1 := by
    simp_rw [hqp, ofReal_integral_eq_lintegral_ofReal (hratI _) (ae_of_all _ (hrat0 _))]
    rw [lintegral_lintegral_swap hratm.ennreal_ofReal.aemeasurable]
    have h1 (θ : Fin L → ℝ) : ∫⁻ ω, ENNReal.ofReal (ratio ω θ) ∂P = 1 := ratio_lintegral hσ hem hlaw hind φ hd L θ T
    simp_rw [h1]; simp
  have hqp0 (ω : Ω) : 0 < qL ω/p ω := div_pos (hpt ω).2.1 (hpt ω).1
  have hqpI : Integrable (fun ω => qL ω/p ω) P := by
    refine ⟨hqpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (hqp0 ω).le), hone]; exact ENNReal.one_lt_top
  have hqp1 : ∫ ω, qL ω/p ω ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hqp0 ω).le) hqpm.aestronglyMeasurable, hone]; simp
  have hlow (ω : Ω) : 1-qL ω/p ω ≤ Real.log (p ω/qL ω) := by
    have h1 := Real.log_le_sub_one_of_pos (hqp0 ω)
    rw [show p ω/qL ω = (qL ω/p ω)⁻¹ from (inv_div _ _).symm, Real.log_inv]; linarith
  have hlogm : Measurable fun ω => Real.log (p ω/qL ω) := by
    have : (fun ω => Real.log (p ω/qL ω)) = fun ω => -Real.log (qL ω/p ω) := by
      funext ω; rw [← inv_div, Real.log_inv]
    rw [this]; exact (Real.measurable_log.comp hqpm).neg
  have hlowI : Integrable (fun ω => 1-qL ω/p ω) P := (integrable_const _).sub hqpI
  have hI : Integrable (fun ω => Real.log (p ω/qL ω)) P :=
    (hlowI.norm.add hUI.norm).mono' hlogm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      have a1 := neg_abs_le (1-qL ω/p ω)
      have a2 := le_abs_self (U ω)
      have a3 := hlow ω
      have a4 := hle ω
      simp only [Pi.add_apply, Real.norm_eq_abs]
      constructor
      · linarith [abs_nonneg (U ω)]
      · linarith [abs_nonneg (1-qL ω/p ω)])
  refine ⟨hI, ?_, (integral_mono hI hUI hle).trans hUE⟩
  have h1 := integral_mono hlowI hI hlow
  rw [integral_sub (integrable_const _) hqpI, hqp1] at h1
  simpa using h1

/-- **Theorem T8.3, the rate.** For `0 < r̄ < 1` the choice `L = max{1, ⌈log T/(2 log(1/r̄))⌉}`, and for `r̄ = 0` the
choice `L = 1`, makes the average bound at most `C log²(T+1)/T` for every `T ≥ 1`, with `C` depending on `s̄` and
`r̄` only, so uniformly over the class. -/
theorem appendix_T8_3_rate (sbar rbar : ℝ) (hs0 : 0 ≤ sbar) (hs1 : sbar < 1) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) :
    ∃ C > 0, ∀ T : ℕ, 1 ≤ T →
      let L : ℕ := if rbar = 0 then 1 else max 1 ⌈Real.log T/(2*Real.log (1/rbar))⌉₊
      (sbar^2/2+L/2*Real.log (1+T/(1-sbar)^2)+T*sbar^2*rbar^(2*L)/(2*(1-sbar)^2))/T ≤ C*(Real.log (T+1))^2/T := by
  have h1s : 0 < 1-sbar := by linarith
  set D := 1/(1-sbar)^2
  have hD1 : 1 ≤ D := by
    simp only [D]; rw [le_div_iff₀ (by positivity)]; nlinarith
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  -- the depth is at most a multiple of `log (T+1)`
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ T : ℕ, 1 ≤ T →
      ((if rbar = 0 then 1 else max 1 ⌈Real.log T/(2*Real.log (1/rbar))⌉₊ : ℕ) : ℝ) ≤ c*Real.log (T+1) := by
    by_cases h0 : rbar = 0
    · refine ⟨1/l2, by positivity, fun T hT => ?_⟩
      rw [ite_eq_left h0, one_div_mul_eq_div, le_div_iff₀ hl2]
      simp only [Nat.cast_one, one_mul]
      have : (1:ℝ) ≤ T := by exact_mod_cast hT
      exact Real.log_le_log two_pos (by linarith)
    · have hrp : 0 < rbar := lt_of_le_of_ne hr0 (Ne.symm h0)
      have hlr : 0 < Real.log (1/rbar) := Real.log_pos ((one_lt_div hrp).mpr hr1)
      refine ⟨1/(2*Real.log (1/rbar))+1/l2, by positivity, fun T hT => ?_⟩
      have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
      have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
      have hl1 : Real.log T ≤ Real.log (T+1) := Real.log_le_log (by linarith) (by linarith)
      have hl3 : 1 ≤ 1/l2*Real.log (T+1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hl2, one_mul]; exact Real.log_le_log two_pos (by linarith)
      rw [ite_eq_right h0]
      push_cast
      refine max_le ?_ ?_
      · have : 0 ≤ 1/(2*Real.log (1/rbar))*Real.log (T+1) := mul_nonneg (by positivity) (hlT.trans hl1)
        linarith
      · have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log T/(2*Real.log (1/rbar)))).le
        have h3 : Real.log T/(2*Real.log (1/rbar)) ≤ 1/(2*Real.log (1/rbar))*Real.log (T+1) := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hl1 (by positivity)
        linarith
  set G := Real.log D/l2+1
  have hG : 0 < G := by have := Real.log_nonneg hD1; positivity
  refine ⟨sbar^2/(2*l2^2)+c*G/2+sbar^2*D/(2*l2^2)+1, by positivity, fun T hT => ?_⟩
  intro L
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  refine div_le_div_of_nonneg_right ?_ hT0.le
  set l := Real.log (T+1)
  have hl : l2 ≤ l := Real.log_le_log two_pos (by linarith)
  have hl0 : 0 < l := hl2.trans_le hl
  have hL := hc T hT
  change (L:ℝ) ≤ c*l at hL
  have hsq : 1 ≤ l^2/l2^2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hl2.le hl 2
  -- the three terms
  have t1 : sbar^2/2 ≤ sbar^2/(2*l2^2)*l^2 := by
    calc sbar^2/2 = sbar^2/2*1 := (mul_one _).symm
      _ ≤ sbar^2/2*(l^2/l2^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp
  have t2 : L/2*Real.log (1+T/(1-sbar)^2) ≤ c*G/2*l^2 := by
    have h1 : Real.log (1+T/(1-sbar)^2) ≤ G*l := by
      have h2 : 1+(T:ℝ)/(1-sbar)^2 ≤ D*(T+1) := by
        have : (T:ℝ)/(1-sbar)^2 = D*T := by simp only [D]; ring
        rw [this]; nlinarith
      calc _ ≤ Real.log (D*(T+1)) := Real.log_le_log (by positivity) h2
        _ = Real.log D+l := Real.log_mul (by positivity) (by positivity)
        _ ≤ Real.log D/l2*l+l := by
            have : Real.log D ≤ Real.log D/l2*l := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
              exact mul_le_mul_of_nonneg_left hl (Real.log_nonneg hD1)
            linarith
        _ = _ := by simp only [G]; ring
    have h3 : 0 ≤ Real.log (1+T/(1-sbar)^2) := Real.log_nonneg (by
      have : 0 ≤ (T:ℝ)/(1-sbar)^2 := by positivity
      linarith)
    calc _ ≤ c*l/2*(G*l) := mul_le_mul (by linarith) h1 h3 (by positivity)
      _ = _ := by ring
  have t3 : T*sbar^2*rbar^(2*L)/(2*(1-sbar)^2) ≤ sbar^2*D/(2*l2^2)*l^2 := by
    have h1 : T*rbar^(2*L) ≤ 1 := by
      by_cases h0 : rbar = 0
      · have : L = 1 := by simp only [L]; rw [ite_eq_left h0]
        rw [this, h0]; norm_num
      · have hrp : 0 < rbar := lt_of_le_of_ne hr0 (Ne.symm h0)
        have hlr : 0 < Real.log (1/rbar) := Real.log_pos ((one_lt_div hrp).mpr hr1)
        have h2 : Real.log T/(2*Real.log (1/rbar)) ≤ L := by
          simp only [L]; rw [ite_eq_right h0]
          exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
        rw [div_le_iff₀ (by positivity)] at h2
        have h3 : Real.log (T*rbar^(2*L)) ≤ 0 := by
          rw [Real.log_mul hT0.ne' (by positivity), Real.log_pow]
          rw [one_div, Real.log_inv] at h2
          push_cast; linarith
        by_contra hcon
        push Not at hcon
        linarith [Real.log_pos hcon]
    calc _ = sbar^2*D/2*(T*rbar^(2*L)) := by simp only [D]; field_simp
      _ ≤ sbar^2*D/2*1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ sbar^2*D/2*(l^2/l2^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp
  have t4 : 0 ≤ l^2 := sq_nonneg _
  linarith

end LogLoss

end Paper1Revision95D
