import PublicationRevision47a

/-!
# Revision 47c: Chernoff's theorem (exact converse) for the stationary Gaussian records

Revision 45 proves achievability (both errors of the likelihood-ratio test are eventually
`≤ exp(-n(C-ε))`) and Revision 47a a converse with exponent `2B`, `B = c(½)`. Here the exact
converse: for continuous even symbols in a positive band, for every `ε > 0`, eventually every
measurable test has `max(P₀(E), P₁(Eᶜ)) ≥ exp(-n(C+ε))`. Hence `-(1/n) log e*_n → C` for the
minimax error `e*_n`.

Proof (change of measure through a tilted Gaussian, with an `n`-dependent tilt chosen on a fixed
grid):
1. simultaneous whitening reduces the pair to `∏ N(0,1)` against `∏ N(0, v_i)`, with the generalized
   variances `v_i ∈ [m/M, M/m]` (`toeplitz_whitened_band`), and the finite Chernoff log becomes
   `∑_i ((1-λ) log v_i - log((1-λ) v_i + λ))/2` (`chernoffLog_eq_diag`);
2. the tilted law `∏ N(0, v_i/((1-λ)v_i + λ))` has density `exp(λ L - Λ(λ))` with respect to
   `∏ N(0,1)` (`wLLR_tilt`), which gives the change of measure in both directions
   (`tilt_change_of_measure`);
3. under the tilted law the log-likelihood ratio `L` concentrates around the explicit mean
   `μ(λ) = ∑_i ((v_i-1)/((1-λ)v_i+λ) - log v_i)/2` at the exponential rate of the existing
   Gaussian quadratic-form tail (`tilt_llr_tail`);
4. `μ(0) ≤ 0 ≤ μ(1)` and `μ` is Lipschitz in `λ` with constant `n b⁴/2`, so a discrete
   intermediate value argument finds an interior grid point `λ = k/N` with `|μ(λ)| ≤ nδ`
   (`discrete_ivt`, `tiltMean_sign`, `tiltMean_lipschitz`);
5. at that tilt, `max(P₀(E), P₁(Eᶜ)) ≥ ¼ exp(Λ_n(λ) - 2nδ)` (`diag_tilt_converse`), and
   `Λ_n(λ)/n → -c(λ) ≥ -C` on the finitely many grid points (Revision 45a).
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision47

open Paper1Revision39 Paper1Revision45 Paper1Revision27 Paper1Revision31 CurrentMM

section Diagonal

variable {n : ℕ}

/-- The log-likelihood ratio of `∏ N(0, v_i)` against `∏ N(0, 1)`. -/
noncomputable def wLLR (v : Fin n → ℝ≥0) (z : Fin n → ℝ) : ℝ :=
  ∑ i, ((z i)^2 / 2 - (z i)^2 / (2 * v i) - Real.log (v i) / 2)

theorem wLLR_measurable (v : Fin n → ℝ≥0) : Measurable (wLLR v) := by
  unfold wLLR; fun_prop

/-- The tilted variance `x/((1-λ)x + λ)`. -/
noncomputable def tiltVar (l : ℝ) (x : ℝ≥0) : ℝ≥0 := Real.toNNReal ((x : ℝ) / ((1 - l) * x + l))

theorem tiltVar_coe (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (x : ℝ≥0) :
    (tiltVar l x : ℝ) = x / ((1 - l) * x + l) :=
  Real.coe_toNNReal _ (div_nonneg x.2 (add_nonneg (mul_nonneg (sub_nonneg.mpr hl1) x.2) hl0))

theorem tiltVar_pos (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (x : ℝ≥0) (hx : x ≠ 0) :
    (0 : ℝ) < tiltVar l x := by
  rw [tiltVar_coe l hl0.le hl1.le]
  have hx0 : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.mpr hx
  have : 0 < 1 - l := sub_pos.mpr hl1
  positivity

/-- The Chernoff log of the whitened pair. -/
noncomputable def diagChernoffLog (v : Fin n → ℝ≥0) (l : ℝ) : ℝ :=
  ∑ i, ((1 - l) * Real.log (v i) - Real.log ((1 - l) * v i + l)) / 2

/-- The mean of the log-likelihood ratio under the tilted law. -/
noncomputable def tiltMean (v : Fin n → ℝ≥0) (l : ℝ) : ℝ :=
  ∑ i, (((v i : ℝ) - 1) / ((1 - l) * v i + l) - Real.log (v i)) / 2

/-- `∏ N(0, w_i) = ∏ N(0,1)` with density `exp(wLLR w)`. -/
theorem pi_gaussian_withDensity (w : Fin n → ℝ≥0) (hw : ∀ i, w i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (w i)) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).withDensity
        (fun z => ENNReal.ofReal (Real.exp (wLLR w z))) := by
  have h := pi_withDensity_fin n (fun _ => gaussianReal 0 1)
    (fun i z => ENNReal.ofReal (Real.exp (z^2 / 2 - z^2 / (2 * w i) - Real.log (w i) / 2)))
    (fun i => by fun_prop)
  calc Measure.pi (fun i => gaussianReal 0 (w i))
      = Measure.pi (fun i => (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal
          (Real.exp (z^2 / 2 - z^2 / (2 * w i) - Real.log (w i) / 2)))) := by
        congr 1; funext i; exact gaussianReal_eq_withDensity (w i) (hw i)
    _ = _ := by
        rw [h]
        congr 1
        funext z
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
        rfl

/-- The tilted log-likelihood ratio: `wLLR(tilt) = λ L - Λ(λ)`. -/
theorem wLLR_tilt (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (z : Fin n → ℝ) :
    wLLR (fun i => tiltVar l (v i)) z = l * wLLR v z - diagChernoffLog v l := by
  unfold wLLR diagChernoffLog
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hv0 : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  have hw : 0 < (1 - l) * (v i : ℝ) + l := by positivity
  rw [tiltVar_coe l hl0.le hl1.le, Real.log_div hv0.ne' hw.ne']
  field_simp
  ring

/-- Real form of a density inequality between finite measures. -/
theorem real_le_of_ennreal {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure ν]
    (G G' : Set X) (c : ℝ) (hc : 0 ≤ c) (h : μ G ≤ ENNReal.ofReal c * ν G') :
    μ.real G ≤ c * ν.real G' := by
  have hfin : ENNReal.ofReal c * ν G' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this
  exact this

/-- **Change of measure through the tilted law**, both directions. -/
theorem tilt_change_of_measure (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l < 1) (F : Set (Fin n → ℝ)) (hF : MeasurableSet F) (t : ℝ) :
    Real.exp (diagChernoffLog v l - l * t) *
        (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real (F ∩ {z | wLLR v z ≤ t}) ≤
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).real F ∧
    Real.exp (diagChernoffLog v l + (1 - l) * t) *
        (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real (F ∩ {z | t ≤ wLLR v z}) ≤
      (Measure.pi fun i => gaussianReal 0 (v i)).real F := by
  set ν₀ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set Λ := diagChernoffLog v l
  have hr : ∀ i, tiltVar l (v i) ≠ 0 := fun i => by
    have := tiltVar_pos l hl0 hl1 (v i) (hv i)
    exact_mod_cast this.ne'
  have hdl := pi_gaussian_withDensity (fun i => tiltVar l (v i)) hr
  have hd1 := pi_gaussian_withDensity v hv
  have hmL := wLLR_measurable v
  have hG1 : MeasurableSet (F ∩ {z | wLLR v z ≤ t}) := hF.inter (measurableSet_le hmL measurable_const)
  have hG2 : MeasurableSet (F ∩ {z | t ≤ wLLR v z}) := hF.inter (measurableSet_le measurable_const hmL)
  have hexp_pos : ∀ x : ℝ, 0 < Real.exp x := Real.exp_pos
  constructor
  · -- ν_l(G) ≤ e^{λt - Λ} ν₀(G)
    have h : (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))) (F ∩ {z | wLLR v z ≤ t}) ≤
        ENNReal.ofReal (Real.exp (l * t - Λ)) * ν₀ (F ∩ {z | wLLR v z ≤ t}) := by
      rw [hdl, withDensity_apply _ hG1, ← setLIntegral_const]
      apply setLIntegral_mono measurable_const
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp, wLLR_tilt v hv l hl0 hl1 z]
      have : wLLR v z ≤ t := hz.2
      nlinarith
    have hr' := real_le_of_ennreal _ ν₀ _ _ _ (hexp_pos _).le h
    have hmono : ν₀.real (F ∩ {z | wLLR v z ≤ t}) ≤ ν₀.real F :=
      measureReal_mono inter_subset_left
    have e : Real.exp (Λ - l * t) * Real.exp (l * t - Λ) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (Λ - l * t) * (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real
          (F ∩ {z | wLLR v z ≤ t})
        ≤ Real.exp (Λ - l * t) * (Real.exp (l * t - Λ) * ν₀.real (F ∩ {z | wLLR v z ≤ t})) :=
          mul_le_mul_of_nonneg_left hr' (hexp_pos _).le
      _ = ν₀.real (F ∩ {z | wLLR v z ≤ t}) := by rw [← mul_assoc, e, one_mul]
      _ ≤ ν₀.real F := hmono
  · -- ν_l(G) ≤ e^{-(1-λ)t - Λ} ν₁(G)
    have h : (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))) (F ∩ {z | t ≤ wLLR v z}) ≤
        ENNReal.ofReal (Real.exp (-(1 - l) * t - Λ)) *
          (Measure.pi fun i => gaussianReal 0 (v i)) (F ∩ {z | t ≤ wLLR v z}) := by
      rw [hdl, hd1, withDensity_apply _ hG2, withDensity_apply _ hG2,
        ← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_mono (by fun_prop)
      intro z hz
      rw [← ENNReal.ofReal_mul (hexp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp, wLLR_tilt v hv l hl0 hl1 z]
      have : t ≤ wLLR v z := hz.2
      nlinarith
    have hr' := real_le_of_ennreal _ (Measure.pi fun i => gaussianReal 0 (v i)) _ _ _
      (hexp_pos _).le h
    have hmono : (Measure.pi fun i => gaussianReal 0 (v i)).real (F ∩ {z | t ≤ wLLR v z}) ≤
        (Measure.pi fun i => gaussianReal 0 (v i)).real F := measureReal_mono inter_subset_left
    have e : Real.exp (Λ + (1 - l) * t) * Real.exp (-(1 - l) * t - Λ) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc Real.exp (Λ + (1 - l) * t) * (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real
          (F ∩ {z | t ≤ wLLR v z})
        ≤ Real.exp (Λ + (1 - l) * t) * (Real.exp (-(1 - l) * t - Λ) *
            (Measure.pi fun i => gaussianReal 0 (v i)).real (F ∩ {z | t ≤ wLLR v z})) :=
          mul_le_mul_of_nonneg_left hr' (hexp_pos _).le
      _ = (Measure.pi fun i => gaussianReal 0 (v i)).real (F ∩ {z | t ≤ wLLR v z}) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ _ := hmono

/-- The tilted law is the image of `∏ N(0,1)` under coordinatewise scaling by `√r_i`. -/
theorem pi_gaussian_eq_map_scale (r : Fin n → ℝ≥0) :
    Measure.pi (fun i => gaussianReal 0 (r i)) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
        (fun ξ i => Real.sqrt (r i) * ξ i) := by
  have hsc : ∀ i, (gaussianReal 0 1).map (fun x => Real.sqrt (r i) * x) = gaussianReal 0 (r i) := by
    intro i
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp
  have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun x => Real.sqrt (r i) * x)) := fun i => by
    rw [hsc i]; infer_instance
  rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable fun x : ℝ => Real.sqrt (r i) * x)
    |>.aemeasurable)]
  congr 1
  funext i
  exact (hsc i).symm

/-- **Concentration of the log-likelihood ratio under the tilted law.** With
`eig_i = (v_i - 1)/(2((1-λ)v_i + λ))`, for `θ ≥ 0` with `|2θ eig_i| ≤ ½`,
`ν_λ(|L - μ(λ)| ≥ e) ≤ 2 exp(-θ e + 4 θ² ∑ eig_i²)`. -/
theorem tilt_llr_tail (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (θ e : ℝ) (hθ : 0 ≤ θ)
    (hsize : ∀ i, |2 * (θ * ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2))| ≤ 1 / 2) :
    (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real
        {z | e ≤ |wLLR v z - tiltMean v l|} ≤
      2 * Real.exp (-θ * e + 4 * θ ^ 2 * ∑ i, ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2) ^ 2) := by
  set eig : Fin n → ℝ := fun i => (((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2 with heig
  set ν₀ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set sc : (Fin n → ℝ) → (Fin n → ℝ) := fun ξ i => Real.sqrt (tiltVar l (v i)) * ξ i
  have hsc : Measurable sc := by fun_prop
  have hset : MeasurableSet {z : Fin n → ℝ | e ≤ |wLLR v z - tiltMean v l|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((wLLR_measurable v).sub measurable_const))
  rw [pi_gaussian_eq_map_scale, map_measureReal_apply hsc hset]
  have hpre : sc ⁻¹' {z | e ≤ |wLLR v z - tiltMean v l|} =
      {ξ | e ≤ |∑ i ∈ Finset.univ, eig i * ((ξ i) ^ 2 - 1)|} := by
    ext ξ
    simp only [mem_preimage, mem_ofPred_eq]
    have hval : wLLR v (sc ξ) - tiltMean v l = ∑ i ∈ Finset.univ, eig i * ((ξ i) ^ 2 - 1) := by
      unfold wLLR tiltMean
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hv0 : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
      have h1l : 0 < 1 - l := sub_pos.mpr hl1
      have hw : 0 < (1 - l) * (v i : ℝ) + l := by positivity
      simp only [sc, heig, mul_pow]
      rw [Real.sq_sqrt (NNReal.coe_nonneg (tiltVar l (v i))), tiltVar_coe l hl0.le hl1.le]
      field_simp
      ring
    rw [hval]
  rw [hpre]
  have hind : iIndepFun (fun i (ξ : Fin n → ℝ) => ξ i) ν₀ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hlaw : ∀ i, ν₀.map (fun ξ : Fin n → ℝ => ξ i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  exact Paper1Revision25.independent_normal_quadratic_tail ν₀ (fun i ξ => ξ i) hind
    (fun i => measurable_pi_apply i) hlaw Finset.univ eig θ e hθ (fun i _ => hsize i)

/-- **Finite converse at a fixed tilt.** If the tilted law puts at most `½` outside the window
`|L - μ(λ)| < e`, then every measurable test has
`max(ν₀(F), ν₁(Fᶜ)) ≥ ¼ exp(Λ(λ) - e - |μ(λ)|)`. -/
theorem diag_tilt_converse (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l < 1) (e : ℝ) (he : 0 ≤ e)
    (htail : (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real
        {z | e ≤ |wLLR v z - tiltMean v l|} ≤ 1 / 2)
    (F : Set (Fin n → ℝ)) (hF : MeasurableSet F) :
    Real.exp (diagChernoffLog v l - e - |tiltMean v l|) / 4 ≤
      max ((Measure.pi fun _ : Fin n => gaussianReal 0 1).real F)
        ((Measure.pi fun i => gaussianReal 0 (v i)).real Fᶜ) := by
  set νl := Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))
  set μ := tiltMean v l
  set Λ := diagChernoffLog v l
  have hmL := wLLR_measurable v
  set G := {z : Fin n → ℝ | |wLLR v z - μ| < e}
  have hGm : MeasurableSet G :=
    measurableSet_lt (continuous_abs.measurable.comp (hmL.sub measurable_const)) measurable_const
  have hGc : Gᶜ = {z | e ≤ |wLLR v z - μ|} := by ext z; simp [G]
  have hG : 1 / 2 ≤ νl.real G := by
    have := probReal_compl_eq_one_sub (μ := νl) hGm
    rw [hGc] at this
    linarith
  have hsplit := measureReal_inter_add_sdiff (μ := νl) (s := G) hF
  have hdiff : G \ F = G ∩ Fᶜ := rfl
  rw [hdiff] at hsplit
  have hsub1 : G ∩ F ⊆ F ∩ {z | wLLR v z ≤ μ + e} := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    have := (abs_lt.mp (show |wLLR v z - μ| < e from hz.1)).2
    show wLLR v z ≤ μ + e
    linarith
  have hsub2 : G ∩ Fᶜ ⊆ Fᶜ ∩ {z | μ - e ≤ wLLR v z} := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    have := (abs_lt.mp (show |wLLR v z - μ| < e from hz.1)).1
    show μ - e ≤ wLLR v z
    linarith
  obtain ⟨hcm1, -⟩ := tilt_change_of_measure v hv l hl0 hl1 F hF (μ + e)
  obtain ⟨-, hcm2⟩ := tilt_change_of_measure v hv l hl0 hl1 Fᶜ hF.compl (μ - e)
  have hμ1 := le_abs_self μ
  have hμ2 := neg_abs_le μ
  have hb1 : Real.exp (Λ - e - |μ|) ≤ Real.exp (Λ - l * (μ + e)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hb2 : Real.exp (Λ - e - |μ|) ≤ Real.exp (Λ + (1 - l) * (μ - e)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hpos := Real.exp_pos (Λ - e - |μ|)
  rcases le_total (1 / 4) (νl.real (G ∩ F)) with h4 | h4
  · have hm1 : νl.real (G ∩ F) ≤ νl.real (F ∩ {z | wLLR v z ≤ μ + e}) := measureReal_mono hsub1
    refine le_trans ?_ (le_max_left _ _)
    calc Real.exp (Λ - e - |μ|) / 4 = Real.exp (Λ - e - |μ|) * (1 / 4) := by ring
      _ ≤ Real.exp (Λ - l * (μ + e)) * νl.real (F ∩ {z | wLLR v z ≤ μ + e}) :=
          mul_le_mul hb1 (h4.trans hm1) (by norm_num) (Real.exp_pos _).le
      _ ≤ _ := hcm1
  · have h4' : 1 / 4 ≤ νl.real (G ∩ Fᶜ) := by linarith
    have hm2 : νl.real (G ∩ Fᶜ) ≤ νl.real (Fᶜ ∩ {z | μ - e ≤ wLLR v z}) := measureReal_mono hsub2
    refine le_trans ?_ (le_max_right _ _)
    calc Real.exp (Λ - e - |μ|) / 4 = Real.exp (Λ - e - |μ|) * (1 / 4) := by ring
      _ ≤ Real.exp (Λ + (1 - l) * (μ - e)) * νl.real (Fᶜ ∩ {z | μ - e ≤ wLLR v z}) :=
          mul_le_mul hb2 (h4'.trans hm2) (by norm_num) (Real.exp_pos _).le
      _ ≤ _ := hcm2

/-- `μ(0) ≤ 0 ≤ μ(1)`. -/
theorem tiltMean_sign (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    tiltMean v 0 ≤ 0 ∧ 0 ≤ tiltMean v 1 := by
  unfold tiltMean
  constructor
  · apply Finset.sum_nonpos
    intro i _
    have hv0 : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
    have h := Real.one_sub_inv_le_log_of_pos hv0
    have e : ((v i : ℝ) - 1) / ((1 - 0) * v i + 0) = 1 - (v i : ℝ)⁻¹ := by
      field_simp
      ring
    rw [e]
    linarith
  · apply Finset.sum_nonneg
    intro i _
    have hv0 : (0 : ℝ) < v i := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
    have h := Real.log_le_sub_one_of_pos hv0
    have e : ((v i : ℝ) - 1) / ((1 - 1) * v i + 1) = (v i : ℝ) - 1 := by simp
    rw [e]
    linarith

/-- Bounds on the scalar tilt quantities for `v ∈ [1/b, b]`, `λ ∈ [0,1]`. -/
theorem tilt_denom_ge (x b l : ℝ) (hb : 1 ≤ b) (hx : x ∈ Icc (1 / b) b) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : 1 / b ≤ (1 - l) * x + l := by
  have h1b : 1 / b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb
  nlinarith [hx.1, mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hl1)]

theorem tilt_eig_le (x b l : ℝ) (hb : 1 ≤ b) (hx : x ∈ Icc (1 / b) b) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : |(x - 1) / ((1 - l) * x + l) / 2| ≤ b ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hw := tilt_denom_ge x b l hb hx hl0 hl1
  have hw0 : 0 < (1 - l) * x + l := lt_of_lt_of_le (by positivity) hw
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hxa : |x - 1| ≤ b := by rw [abs_le]; constructor <;> linarith [hx.2]
  rw [abs_div, abs_div, abs_of_pos hw0, abs_two, div_div, div_le_iff₀ (by positivity)]
  have : b * (1 / b) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ b ^ 2 by positivity)]

/-- **Lipschitz bound for the tilted mean.** For `v_i ∈ [1/b, b]` and `λ, λ' ∈ [0,1]`,
`|μ(λ) - μ(λ')| ≤ n b⁴ |λ - λ'| / 2`. -/
theorem tiltMean_lipschitz (v : Fin n → ℝ≥0) (b : ℝ) (hb : 1 ≤ b)
    (hband : ∀ i, (v i : ℝ) ∈ Icc (1 / b) b) (l l' : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hl0' : 0 ≤ l') (hl1' : l' ≤ 1) :
    |tiltMean v l - tiltMean v l'| ≤ n * (b ^ 4 / 2 * |l - l'|) := by
  unfold tiltMean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb0 : 0 < b := by linarith
  have hterm : ∀ i, |(((v i : ℝ) - 1) / ((1 - l) * v i + l) - Real.log (v i)) / 2 -
      (((v i : ℝ) - 1) / ((1 - l') * v i + l') - Real.log (v i)) / 2| ≤ b ^ 4 / 2 * |l - l'| := by
    intro i
    set x : ℝ := (v i : ℝ) with hx
    have hw := tilt_denom_ge x b l hb (hband i) hl0 hl1
    have hw' := tilt_denom_ge x b l' hb (hband i) hl0' hl1'
    have hw0 : 0 < (1 - l) * x + l := lt_of_lt_of_le (by positivity) hw
    have hw0' : 0 < (1 - l') * x + l' := lt_of_lt_of_le (by positivity) hw'
    have hxa : |x - 1| ≤ b := by
      rw [abs_le]; constructor <;> linarith [(hband i).1, (hband i).2, show 0 < 1 / b by positivity]
    have e : ((x - 1) / ((1 - l) * x + l) - Real.log x) / 2 -
        ((x - 1) / ((1 - l') * x + l') - Real.log x) / 2 =
        (x - 1) ^ 2 * (l - l') / (2 * (((1 - l) * x + l) * ((1 - l') * x + l'))) := by
      calc ((x - 1) / ((1 - l) * x + l) - Real.log x) / 2 -
            ((x - 1) / ((1 - l') * x + l') - Real.log x) / 2
          = ((x - 1) / ((1 - l) * x + l) - (x - 1) / ((1 - l') * x + l')) / 2 := by ring
        _ = ((x - 1) * ((1 - l') * x + l') - ((1 - l) * x + l) * (x - 1)) /
              (((1 - l) * x + l) * ((1 - l') * x + l')) / 2 := by
            rw [div_sub_div _ _ hw0.ne' hw0'.ne']
        _ = _ := by rw [div_div]; congr 1 <;> ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (((1 - l) * x + l) *
      ((1 - l') * x + l'))), abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    have hprod : 1 / b ^ 2 ≤ ((1 - l) * x + l) * ((1 - l') * x + l') := by
      calc 1 / b ^ 2 = (1 / b) * (1 / b) := by ring
        _ ≤ _ := mul_le_mul hw hw' (by positivity) hw0.le
    have hsq : (x - 1) ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
    have hbb : b ^ 2 * (1 / b ^ 2) = 1 := by field_simp
    have hl : 0 ≤ |l - l'| := abs_nonneg _
    calc (x - 1) ^ 2 * |l - l'| ≤ b ^ 2 * |l - l'| := mul_le_mul_of_nonneg_right hsq hl
      _ = b ^ 4 * (1 / b ^ 2) * |l - l'| := by
          rw [show b ^ 4 * (1 / b ^ 2) = b ^ 2 * (b ^ 2 * (1 / b ^ 2)) by ring, hbb, mul_one]
      _ ≤ b ^ 4 * (((1 - l) * x + l) * ((1 - l') * x + l')) * |l - l'| := by gcongr
      _ = b ^ 4 / 2 * |l - l'| * (2 * (((1 - l) * x + l) * ((1 - l') * x + l'))) := by ring
  calc ∑ i, |_| ≤ ∑ _i : Fin n, b ^ 4 / 2 * |l - l'| := Finset.sum_le_sum fun i _ => hterm i
    _ = n * (b ^ 4 / 2 * |l - l'|) := by simp

/-- **Discrete intermediate value step.** -/
theorem discrete_ivt (f : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (D : ℝ) (h0 : f 0 ≤ 0) (hN' : 0 ≤ f N)
    (hstep : ∀ k, k < N → |f (k + 1) - f k| ≤ D) :
    ∃ k, 1 ≤ k ∧ k + 1 ≤ N ∧ |f k| ≤ D := by
  classical
  have hex : ∃ k, 0 ≤ f k := ⟨N, hN'⟩
  have hk₁spec : 0 ≤ f (Nat.find hex) := Nat.find_spec hex
  have hk₁le : Nat.find hex ≤ N := Nat.find_min' hex hN'
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · have hf0 : f 0 = 0 := le_antisymm h0 (h ▸ hk₁spec)
    refine ⟨1, le_refl _, by omega, ?_⟩
    have := hstep 0 (by omega)
    simpa [hf0] using this
  · have hprev : f (Nat.find hex - 1) < 0 := by
      have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    have hst := hstep (Nat.find hex - 1) (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hst
    rw [abs_le] at hst
    by_cases hkN : Nat.find hex + 1 ≤ N
    · refine ⟨Nat.find hex, h, hkN, ?_⟩
      rw [abs_of_nonneg hk₁spec]
      linarith [hst.1, hst.2]
    · refine ⟨Nat.find hex - 1, by omega, by omega, ?_⟩
      rw [abs_of_neg hprev]
      linarith [hst.1, hst.2]

end Diagonal

section Whitening

variable {n : ℕ}

/-- The finite Chernoff log is whitening invariant. -/
theorem chernoffLog_eq_diag (S T A : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hT : T.PosDef)
    (v : Fin n → ℝ≥0) (hv : ∀ i, v i ≠ 0) (hbase : A * S * star A = 1)
    (hdiag : A * T * star A = Matrix.diagonal (fun i => (v i : ℝ))) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l < 1) :
    chernoffLog S T l = diagChernoffLog v l := by
  have hv0 : ∀ i, (0 : ℝ) < v i := fun i => by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
  have h1l : 0 < 1 - l := sub_pos.mpr hl1
  set W := l • S + (1 - l) • T
  have hW : W.PosDef := (hS.smul hl0).add (hT.smul h1l)
  have hdW : A * W * star A = Matrix.diagonal (fun i => (1 - l) * (v i : ℝ) + l) := by
    simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hdiag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Matrix.diagonal, hij]
  have h₀ := congrArg Matrix.det hbase
  have h₁ := congrArg Matrix.det hdiag
  have h₂ := congrArg Matrix.det hdW
  simp only [Matrix.det_mul, Matrix.det_one, Matrix.det_diagonal] at h₀ h₁ h₂
  set a := A.det * (star A).det with ha
  have ha0 : a * S.det = 1 := by rw [ha, ← h₀]; ring
  have hapos : 0 < a := by
    have := hS.det_pos
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  have hT' : T.det = (∏ i, (v i : ℝ)) / a := by
    rw [eq_div_iff hapos.ne', ← h₁]; ring
  have hW' : W.det = (∏ i, ((1 - l) * (v i : ℝ) + l)) / a := by
    rw [eq_div_iff hapos.ne', ← h₂]; ring
  have hS' : S.det = 1 / a := by rw [eq_div_iff hapos.ne']; linarith
  have hw0 : ∀ i, 0 < (1 - l) * (v i : ℝ) + l := fun i => by have := hv0 i; positivity
  unfold chernoffLog diagChernoffLog
  rw [hS', hT', hW', Real.log_div (Finset.prod_pos fun i _ => hv0 i).ne' hapos.ne',
    Real.log_div (Finset.prod_pos fun i _ => hw0 i).ne' hapos.ne', Real.log_div one_ne_zero hapos.ne',
    Real.log_prod (fun i _ => (hv0 i).ne'), Real.log_prod (fun i _ => (hw0 i).ne'), Real.log_one,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The diagonal entries of a congruence are quadratic forms in the rows. -/
theorem conj_diag_eq_quad (A S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A * S * star A) i i = (fun j => A i j) ⬝ᵥ (S *ᵥ fun j => A i j) := by
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

variable {T : ℝ} [Fact (0 < T)]

/-- **Generalized variances of two Toeplitz sections lie in `[m/M, M/m]`.** -/
theorem toeplitz_whitened_band (a₀ a₁ : C(AddCircle T, ℝ)) {m M : ℝ} (hm : 0 < m)
    (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ≥0) (hbase : A * toeplitzSection n a₀ * star A = 1)
    (hdiag : A * toeplitzSection n a₁ * star A = Matrix.diagonal (fun i => (v i : ℝ))) (i : Fin n) :
    (v i : ℝ) ∈ Icc (1 / (M / m)) (M / m) := by
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  set x : Fin n → ℝ := fun j => A i j
  have q0 := toeplitz_quadratic_bounds a₀ m M hb₀ x
  have q1 := toeplitz_quadratic_bounds a₁ m M hb₁ x
  have e0 : x ⬝ᵥ (toeplitzSection n a₀ *ᵥ x) = 1 := by
    rw [← conj_diag_eq_quad, hbase, Matrix.one_apply_eq]
  have e1 : x ⬝ᵥ (toeplitzSection n a₁ *ᵥ x) = v i := by
    rw [← conj_diag_eq_quad, hdiag, Matrix.diagonal_apply_eq]
  rw [e0] at q0
  rw [e1] at q1
  set s := ∑ j, (x j) ^ 2
  have hs0 : 0 < s := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith [q0.2]
  constructor
  · rw [one_div_div, div_le_iff₀ hM]
    nlinarith [q0.2, q1.1]
  · rw [le_div_iff₀ hm]
    nlinarith [q0.1, q1.2]

end Whitening

section Converse

variable {T : ℝ} [Fact (0 < T)]

/-- **One step of the converse, for a fixed record length `n`.** Given a grid of `N ≥ 2` tilts on
which `B_n(k/N) ≥ -n Λb`, and parameters `δ, θ` that make the tail bound at most `½`, every
measurable test has `max(P₀(E), P₁(Eᶜ)) ≥ ¼ exp(-nΛb - 2nδ)`. -/
theorem toeplitz_tilt_converse_step (n : ℕ) (a₀ a₁ : C(AddCircle T, ℝ)) {m M : ℝ} (hm : 0 < m)
    (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M)
    (N : ℕ) (hN2 : 2 ≤ N) (δ θ Λb : ℝ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / (4 * (M / m) ^ 2)) (hθ2 : θ ≤ δ / (8 * ((M / m) ^ 2) ^ 2))
    (hNδ : (M / m) ^ 4 / 2 / N ≤ δ)
    (hgrid : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ N →
      -(n * Λb) ≤ chernoffLog (toeplitzSection n a₀) (toeplitzSection n a₁) ((k : ℝ) / N))
    (htail : 2 * Real.exp (-((n : ℝ) * (θ * δ / 2))) ≤ 1 / 2)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E) :
    Real.exp (-(n * Λb) - n * δ - n * δ) / 4 ≤
      max ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real E)
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real Eᶜ) := by
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  set b := M / m with hbdef
  have hb1 : 1 ≤ b := by rw [hbdef, le_div_iff₀ hm]; linarith [(hb₀ 0).1, (hb₀ 0).2]
  have hb0 : 0 < b := by linarith
  set S := toeplitzSection n a₀
  set Tm := toeplitzSection n a₁
  have hS : S.PosDef := toeplitzSection_posDef n a₀ hm hb₀
  have hT : Tm.PosDef := toeplitzSection_posDef n a₁ hm hb₁
  obtain ⟨A, v, hA, hv, hbase, hdiag⟩ := Paper1Revision25.simultaneous_covariance_whitening S Tm hS hT
  have hband : ∀ i, (v i : ℝ) ∈ Icc (1 / b) b :=
    toeplitz_whitened_band a₀ a₁ hm hb₀ hb₁ A v hbase hdiag
  -- the two whitened laws
  have hp := hT.posSemidef.conjTranspose_mul_mul_same (star A)
  rw [← Matrix.star_eq_conjTranspose, star_star, hdiag] at hp
  have hOne : Matrix.diagonal (fun _ : Fin n => ((1 : ℝ≥0) : ℝ)) = 1 := by simp
  have hLS := Paper1Revision25.centered_gaussian_linear_covariance_law S A hS.posSemidef (fun _ => 1)
    (hbase.trans hOne.symm) (by rw [hOne]; exact Matrix.PosSemidef.one)
  have hLT := Paper1Revision25.centered_gaussian_linear_covariance_law Tm A hT.posSemidef v hdiag hp
  let e := Paper1Revision25.matrixUnitEquiv hA.unit
  have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hA.unit : Matrix (Fin n) (Fin n) ℝ) : _ → _) = _
    rw [hA.unit_spec]
  rw [← he] at hLS hLT
  -- transfer of the test
  set F : Set (Fin n → ℝ) := (WithLp.toLp 2) ⁻¹' (e.symm ⁻¹' E)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hEs : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
  have hF : MeasurableSet F := htoLp hEs
  have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by
    ext y; simp
  have hP0 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real E =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).real F := by
    rw [← hpre, ← map_measureReal_apply e.measurable hEs, hLS, map_measureReal_apply htoLp hEs]
  have hP1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Tm).real Eᶜ =
      (Measure.pi fun i => gaussianReal 0 (v i)).real Fᶜ := by
    have hpre' : e ⁻¹' (e.symm ⁻¹' E)ᶜ = Eᶜ := by rw [preimage_compl, hpre]
    rw [← hpre', ← map_measureReal_apply e.measurable hEs.compl, hLT,
      map_measureReal_apply htoLp hEs.compl]
    rfl
  rw [hP0, hP1]
  -- the grid tilt with small mean
  have hsgn := tiltMean_sign v hv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨k, hk1, hkN, hkμ⟩ := discrete_ivt (fun k => tiltMean v ((k : ℝ) / N)) N hN2
    (n * (b ^ 4 / 2 * (1 / N))) (by simpa using hsgn.1)
    (by simpa [div_self hNpos.ne'] using hsgn.2) (fun k hk => by
      have h0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have h1 : ((k : ℝ) + 1) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast (by omega : k + 1 ≤ N)
      have h0' : (0 : ℝ) ≤ ((k : ℝ) + 1) / N := by positivity
      have h1' : (k : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hk.le
      have hl := tiltMean_lipschitz v b hb1 hband (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N)
        (by push_cast; exact h0') (by push_cast; exact h1) h0 h1'
      have hd : |((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N| = 1 / N := by
        push_cast
        rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [hd] at hl
      exact hl)
  set l : ℝ := (k : ℝ) / N with hldef
  have hl0 : 0 < l := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  have hl1 : l < 1 := by
    rw [hldef, div_lt_one hNpos]; exact_mod_cast (by omega : k < N)
  have hμ : |tiltMean v l| ≤ n * δ := by
    refine hkμ.trans ?_
    have : b ^ 4 / 2 * (1 / (N : ℝ)) ≤ δ := by
      calc b ^ 4 / 2 * (1 / (N : ℝ)) = b ^ 4 / 2 / N := by ring
        _ ≤ δ := hNδ
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
  -- the tail at this tilt
  have heig : ∀ i, |(((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2| ≤ b ^ 2 := fun i =>
    tilt_eig_le _ b l hb1 (hband i) hl0.le hl1.le
  have hsize : ∀ i, |2 * (θ * ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2))| ≤ 1 / 2 := by
    intro i
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hθ]
    have h1 := mul_le_mul_of_nonneg_left (heig i) hθ.le
    have h2 : θ * b ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hθ1 (show (0 : ℝ) ≤ b ^ 2 by positivity)
      calc θ * b ^ 2 ≤ 1 / (4 * b ^ 2) * b ^ 2 := this
        _ = 1 / 4 := by field_simp
    linarith
  have hT1 := tilt_llr_tail v hv l hl0 hl1 θ (n * δ) hθ.le hsize
  have hsum : ∑ i, ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2) ^ 2 ≤ n * (b ^ 2) ^ 2 := by
    calc ∑ i, ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2) ^ 2 ≤ ∑ _i : Fin n, (b ^ 2) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      _ = n * (b ^ 2) ^ 2 := by simp
  have hexpo : -θ * (n * δ) + 4 * θ ^ 2 * ∑ i, ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2) ^ 2 ≤
      -((n : ℝ) * (θ * δ / 2)) := by
    have h4 : 4 * θ ^ 2 * ∑ i, ((((v i : ℝ) - 1) / ((1 - l) * v i + l)) / 2) ^ 2 ≤
        4 * θ ^ 2 * (n * (b ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    have h5 : θ * (8 * (b ^ 2) ^ 2) ≤ δ := by
      have := mul_le_mul_of_nonneg_right hθ2 (show (0 : ℝ) ≤ 8 * (b ^ 2) ^ 2 by positivity)
      calc θ * (8 * (b ^ 2) ^ 2) ≤ δ / (8 * (b ^ 2) ^ 2) * (8 * (b ^ 2) ^ 2) := this
        _ = δ := by field_simp
    have h6 : 4 * θ ^ 2 * (n * (b ^ 2) ^ 2) ≤ θ * n * δ / 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg hθ.le hn)]
    nlinarith
  have htail' : (Measure.pi fun i => gaussianReal 0 (tiltVar l (v i))).real
      {z | n * δ ≤ |wLLR v z - tiltMean v l|} ≤ 1 / 2 :=
    hT1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (by norm_num)).trans htail)
  have hconv := diag_tilt_converse v hv l hl0 hl1 (n * δ) (by positivity) htail' F hF
  refine le_trans ?_ hconv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hgl := hgrid k hk1 hkN
  rw [chernoffLog_eq_diag S Tm A hS hT v hv hbase hdiag l hl0 hl1] at hgl
  linarith

/-- **Chernoff's theorem, converse half, for continuous symbols.** For every `ε > 0`, eventually
every measurable test of `N(0, T_n(a₀))` against `N(0, T_n(a₁))` has
`max(P₀(E), P₁(Eᶜ)) ≥ exp(-n(C + ε))`, `C` the Chernoff information. -/
theorem continuous_symbol_chernoff_converse (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (chernoffInfo a₀ a₁ + ε))) ≤
        max ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real E)
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real Eᶜ) := by
  intro ε hε
  set C := chernoffInfo a₀ a₁
  have hci := continuous_symbol_chernoff_info a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  set b := M / m with hbdef
  have hb1 : 1 ≤ b := by rw [hbdef, le_div_iff₀ hm]; linarith [(hb₀ 0).1, (hb₀ 0).2]
  have hb0 : 0 < b := by linarith
  set δ := ε / 8 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN2, hNδ⟩ : ∃ N : ℕ, 2 ≤ N ∧ b ^ 4 / 2 / N ≤ δ := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (b ^ 4 / 2 / δ)
    refine ⟨N0 + 2, by omega, ?_⟩
    have hpos : (0 : ℝ) < ((N0 + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hδ] at hN0
    push_cast
    nlinarith
  set θ := min (1 / (4 * b ^ 2)) (δ / (8 * (b ^ 2) ^ 2))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hgrid : ∀ k : Fin (N + 1), ∀ᶠ n : ℕ in atTop, (1 ≤ (k : ℕ) → (k : ℕ) + 1 ≤ N →
      -(n * (C + δ)) ≤ chernoffLog (toeplitzSection n a₀) (toeplitzSection n a₁) (((k : ℕ) : ℝ) / N)) := by
    intro k
    by_cases hk : 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 ≤ N
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hl0 : (0 : ℝ) < ((k : ℕ) : ℝ) / N := by
        have : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hk.1
        positivity
      have hl1 : ((k : ℕ) : ℝ) / N < 1 := by
        rw [div_lt_one hNpos]; exact_mod_cast (by omega : (k : ℕ) < N)
      have hcC := hci.2.2.1 _ hl0 hl1
      have hlim := chernoffLog_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁ _ hl0 hl1
      filter_upwards [(tendsto_order.1 hlim).1 (-chernoffExponent a₀ a₁ (((k : ℕ) : ℝ) / N) - δ)
        (by linarith), eventually_gt_atTop 0] with n hn hn0 _ _
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [lt_div_iff₀ hn'] at hn
      nlinarith
    · exact Eventually.of_forall (fun n h1 h2 => absurd ⟨h1, h2⟩ hk)
  have hgrid' := Filter.eventually_all.2 hgrid
  have hk1 : 0 < θ * δ / 2 := by positivity
  have htail : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) * (θ * δ / 2)))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hk1))
    simpa using this.const_mul 2
  have hk2 : 0 < ε / 2 := by positivity
  have hfin : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (ε / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hk2))
  filter_upwards [hgrid', (tendsto_order.1 htail).2 (1 / 2) (by norm_num),
    (tendsto_order.1 hfin).2 (1 / 4) (by norm_num)] with n hgn htn hfn E hE
  have hstep := toeplitz_tilt_converse_step n a₀ a₁ hm hb₀ hb₁ N hN2 δ θ (C + δ) hδ hθ
    (min_le_left _ _) (min_le_right _ _) hNδ
    (fun k hk1 hkN => hgn ⟨k, by omega⟩ hk1 hkN) htn.le E hE
  refine le_trans ?_ hstep
  -- exp(-n(C+ε)) ≤ exp(-n(C+δ) - 2nδ)/4 since 3δ + ε/2 ≤ ε
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : Real.exp (-(n * (C + δ)) - n * δ - n * δ) * Real.exp (-((n : ℝ) * (ε / 2))) =
      Real.exp (-(n * (C + δ)) - n * δ - n * δ - n * (ε / 2)) := by rw [← Real.exp_add]; ring_nf
  have hle : Real.exp (-(n * (C + ε))) ≤
      Real.exp (-(n * (C + δ)) - n * δ - n * δ - n * (ε / 2)) := by
    apply Real.exp_le_exp.mpr
    rw [hδdef]
    nlinarith
  have hpos := Real.exp_pos (-(n * (C + δ)) - n * δ - n * δ)
  have := mul_le_mul_of_nonneg_left hfn.le hpos.le
  rw [e] at this
  linarith

/-- **Chernoff's theorem for continuous symbols (exact exponent).** The minimax error
`e*_n = inf_E max(P₀ⁿ(E), P₁ⁿ(Eᶜ))` satisfies `-(1/n) log e*_n → C`; for every `ε > 0`,
eventually `exp(-n(C+ε)) ≤ e*_n ≤ exp(-n(C-ε))`, and the zero-threshold likelihood-ratio test
attains the upper bound. -/
theorem continuous_symbol_chernoff_exact (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let C := chernoffInfo a₀ a₁
    let e := fun n : ℕ => minimaxError
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁))
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (C + ε))) ≤ e n ∧ e n ≤ Real.exp (-(n * (C - ε)))) ∧
    Tendsto (fun n : ℕ => -Real.log (e n) / n) atTop (𝓝 C) := by
  intro C e
  have hconv := continuous_symbol_chernoff_converse a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hbr := continuous_symbol_chernoff_bracket a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (C + ε))) ≤ e n ∧ e n ≤ Real.exp (-(n * (C - ε))) := by
    intro ε hε
    filter_upwards [hconv ε hε, (hbr.2.2.1 ε hε)] with n h1 h2
    exact ⟨le_minimaxError _ _ _ h1, h2.2⟩
  refine ⟨key, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < (C - a) / 2 := by linarith
    filter_upwards [key _ hε, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hpos : 0 < e n := (Real.exp_pos _).trans_le hn.1
    have hlog := Real.log_le_log hpos hn.2
    rw [Real.log_exp] at hlog
    rw [lt_div_iff₀ hn']
    nlinarith
  · intro a ha
    have hε : 0 < (a - C) / 2 := by linarith
    filter_upwards [key _ hε, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlog := Real.log_le_log (Real.exp_pos _) hn.1
    rw [Real.log_exp] at hlog
    rw [div_lt_iff₀ hn']
    nlinarith

end Converse

section PassiveExact

variable {T : ℝ} [Fact (0 < T)]

/-- **`prop:passive`, Chernoff's theorem for the stationary passive records of the model class.**
For two economies of the class of Theorem 6.1, with `C` the Chernoff information of the two
spectral symbols, `I` the divergence rate and `B' = ((1+s)/(1-s))²`:
`I/(2B'(B'+1)²) ≤ C ≤ I`; for every `ε > 0`, eventually every test based on `n` passive
observations has worst error `≥ exp(-n(C+ε))`, while both errors of the zero-threshold
likelihood-ratio test are `≤ exp(-n(C-ε))`; and the minimax error satisfies
`-(1/n) log e*_n → C`. -/
theorem passive_class_chernoff_exact {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    let C := chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let B' := (1 + s) ^ 2 / (1 - s) ^ 2
    let P₀ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₀ σ))
    let P₁ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₁ σ))
    I / (2 * B' * (B' + 1) ^ 2) ≤ C ∧ C ≤ I ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (C + ε))) ≤ max ((P₀ n).real E) ((P₁ n).real Eᶜ)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (P₀ n).real {y | 0 ≤ llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y} ≤ Real.exp (-(n * (C - ε))) ∧
      (P₁ n).real {y | llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y < 0} ≤ Real.exp (-(n * (C - ε)))) ∧
    Tendsto (fun n : ℕ => -Real.log (minimaxError (P₀ n) (P₁ n)) / n) atTop (𝓝 C) := by
  intro g₁ g₀ I C B' P₀ P₁
  have hk : ∀ m, CurrentMM.cohortKernel q rate m = ∑ i, w i * (c + d * sn i) ^ m := fun m => by
    simp only [CurrentMM.cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq i, hr i])
  have hk' : ∀ m, CurrentMM.cohortKernel q' rate' m = ∑ i, w' i * (c + d * sn' i) ^ m := fun m => by
    simp only [CurrentMM.cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
  have hK1 : ∀ N, ∑ m ∈ Finset.range N, |CurrentMM.cohortKernel q rate m| ≤ W / (1 - (c + d)) :=
    fun N => by
      simp only [hk]; exact CurrentMM.p1_population_kernel_l1 w sn c d W hc hd hcd hw hsum hsn N
  have hK1' : ∀ N, ∑ m ∈ Finset.range N, |CurrentMM.cohortKernel q' rate' m| ≤ W / (1 - (c + d)) :=
    fun N => by
      simp only [hk']
      exact CurrentMM.p1_population_kernel_l1 w' sn' c d W hc hd hcd hw' hsum' hsn' N
  obtain ⟨h₁0, h₁c, h₁s, h₁r⟩ := cohort_filter_hypotheses a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨h₀0, h₀c, h₀s, h₀r⟩ := cohort_filter_hypotheses a κ _ s hκ q' rate' hK1' hs hs1
  have hb₀ x := (filterSymbol_band (T := T) _ g₀ s σ hs1 hσ h₀0 h₀c h₀s h₀r x).1
  have hb₁ x := (filterSymbol_band (T := T) _ g₁ s σ hs1 hσ h₁0 h₁c h₁s h₁r x).1
  have hs0 : 0 ≤ s := by simpa using h₀c 0
  have hm : 0 < σ / (1 + s) ^ 2 := by positivity
  have hpe := passive_class_error_exponents (T := T) a κ c d W s σ hκ hc hd hcd hs hs1 hσ
    q rate q' rate' w sn w' sn' hr hr' hq hq' hw hw' hsum hsum' hsn hsn'
  obtain ⟨-, hlo, hhi, hach⟩ := hpe
  have hconv := continuous_symbol_chernoff_converse (filterSymbol (T := T) g₀ σ)
    (filterSymbol g₁ σ) (filterSymbol_even g₀ σ h₀s) (filterSymbol_even g₁ σ h₁s) hm hb₀ hb₁
  have hex := continuous_symbol_chernoff_exact (filterSymbol (T := T) g₀ σ)
    (filterSymbol g₁ σ) (filterSymbol_even g₀ σ h₀s) (filterSymbol_even g₁ σ h₁s) hm hb₀ hb₁
  have hsec₀ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₀ σ) =
      covarianceSection n (innovationCovariance g₀ σ) := fun n => filter_toeplitzSection g₀ σ h₀s n
  have hsec₁ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₁ σ) =
      covarianceSection n (innovationCovariance g₁ σ) := fun n => filter_toeplitzSection g₁ σ h₁s n
  refine ⟨hlo, hhi, fun ε hε => ?_, hach, ?_⟩
  · filter_upwards [hconv ε hε] with n hn
    simpa only [hsec₀, hsec₁] using hn
  · simpa only [hsec₀, hsec₁] using hex.2

/-- **`prop:passive`(i), Chernoff's theorem.** The δ pair (one group of merged weight `q` at memory
`c` against two groups of weight `q/2` at `c ∓ δ`): the minimax error of `n` passive observations
satisfies `-(1/n) log e*_n → C`, every test has worst error `≥ exp(-n(C+ε))` eventually, and
`I/(2B'(B'+1)²) ≤ C ≤ I` with `I = Θ(δ⁴)` (Revision 39e). -/
theorem passive_delta_pair_chernoff_exact (a κ c δ q s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hcd : c + δ < 1) (hq0 : 0 ≤ q) (hs : |a| + κ * (q / (1 - (c + δ))) ≤ s)
    (hs1 : s < 1) (hσ : 0 < σ) (q₀ rate₀ : Fin 1 → ℝ) (q₁ rate₁ : Fin 2 → ℝ)
    (hr₀ : ∀ i, 1 - rate₀ i = c + δ * 0)
    (hr₁ : ∀ i, 1 - rate₁ i = c + δ * ![-1, 1] i)
    (hq₀ : ∀ i, q₀ i * rate₀ i = q) (hq₁ : ∀ i, q₁ i * rate₁ i = q / 2) :
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let P₀ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₀ σ))
    let P₁ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₁ σ))
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (C + ε))) ≤ max ((P₀ n).real E) ((P₁ n).real Eᶜ)) ∧
    Tendsto (fun n : ℕ => -Real.log (minimaxError (P₀ n) (P₁ n)) / n) atTop (𝓝 C) := by
  intro g₁ g₀ C P₀ P₁
  have h := passive_class_chernoff_exact (T := T) a κ c δ q s σ hκ hc hδ hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ (fun _ => q / 2) ![-1, 1] (fun _ => q) (fun _ => 0) hr₁ hr₀ hq₁ hq₀
    (fun _ => by positivity) (fun _ => hq0) (by simp; linarith) (by simp)
    (fun i => by fin_cases i <;> simp) (fun _ => by simp)
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- **`prop:passive`(ii), Chernoff's theorem.** The moment-matched `τ` pair: the minimax error
of `n` passive observations satisfies `-(1/n) log e*_n → C`, and every test has worst error
`≥ exp(-n(C+ε))` eventually. -/
theorem passive_tau_pair_chernoff_exact (a κ c d q τ s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : c + d < 1) (hq : 0 < q) (hτ : 0 ≤ τ) (hτq : τ < q / 2)
    (hs : |a| + κ * (q / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q₀ rate₀ q₁ rate₁ : Fin 2 → ℝ) :
    let pm := 1 / 2 - τ / q
    let pp := 1 / 2 + τ / q
    (∀ i, 1 - rate₀ i = c + d * ![pp, -pm] i) →
    (∀ i, 1 - rate₁ i = c + d * ![pm, -pp] i) →
    (∀ i, q₀ i * rate₀ i = ![q * pm, q * pp] i) →
    (∀ i, q₁ i * rate₁ i = ![q * pp, q * pm] i) →
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let P₀ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₀ σ))
    let P₁ := fun n : ℕ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance g₁ σ))
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      Real.exp (-(n * (C + ε))) ≤ max ((P₀ n).real E) ((P₁ n).real Eᶜ)) ∧
    Tendsto (fun n : ℕ => -Real.log (minimaxError (P₀ n) (P₁ n)) / n) atTop (𝓝 C) := by
  intro pm pp hr₀ hr₁ hq₀ hq₁ g₁ g₀ C P₀ P₁
  have hpm : 0 ≤ pm := by
    simp only [pm]
    have : τ / q < 1 / 2 := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hpp : 0 ≤ pp := by simp only [pp]; positivity
  have hsum1 : pm + pp = 1 := by simp only [pm, pp]; ring
  have hpm1 : pm ≤ 1 := by linarith
  have hpp1 : pp ≤ 1 := by linarith
  have h := passive_class_chernoff_exact (T := T) a κ c d q s σ hκ hc hd hcd hs hs1 hσ
    q₁ rate₁ q₀ rate₀ ![q * pp, q * pm] ![pm, -pp] ![q * pm, q * pp] ![pp, -pm] hr₁ hr₀ hq₁ hq₀
    (fun i => by fin_cases i <;> simp <;> positivity)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; nlinarith) (by simp [Fin.sum_univ_two]; nlinarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp [abs_le] <;> constructor <;> linarith)
  exact ⟨h.2.2.1, h.2.2.2.2⟩

end PassiveExact

end Paper1Revision47
