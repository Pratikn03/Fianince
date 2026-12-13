import PublicationRevision93

/-!
# Paper 1, Revision 93b: populations without atoms that meet the hypotheses

* `small_population_in_class`: for every population on `[0, b]` with positive weight, every cut `θ ≥ 0` and all dealer
  primitives with `a + t < 1`, all small multiples of the population are in the class of Theorem 7.3(iv), with margins
  that do not depend on the multiple.
* `uniformPopulation`: the uniform distribution of weight on `[0, b]`; it has no atoms.
* `cut_class_witness`, `passive_class_witness`: classes of Theorems 7.3(iv), 7.4 and 6.2 that contain a population
  without atoms, with a stationary process driven by it. The extensions of Revisions 92 to 94 are not vacuous.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision93

open Paper1Revision33 Paper1Revision34 Paper1Revision82 Paper1Revision84 Paper1Revision92

/-- The population `s M`. -/
noncomputable def scaled (s : ℝ) (M : Measure ℝ) : Measure ℝ := ENNReal.ofReal s • M

theorem scaled_population {b s : ℝ} {M : Measure ℝ} (h : Population b M) : Population b (scaled s M) := by
  have := h.finite
  refine ⟨Measure.smul_finite M ENNReal.ofReal_ne_top, ?_⟩
  unfold scaled
  rw [Measure.smul_apply, h.support, smul_zero]

theorem integral_scaled {s : ℝ} (hs : 0 ≤ s) (M : Measure ℝ) (g : ℝ → ℝ) :
    (∫ r, g r ∂(scaled s M)) = s*∫ r, g r ∂M := by
  unfold scaled
  rw [integral_smul_measure, ENNReal.toReal_ofReal hs, smul_eq_mul]

theorem stieltjes_scaled {s : ℝ} (hs : 0 ≤ s) (M : Measure ℝ) (z : ℝ) : stieltjes (scaled s M) z = s*stieltjes M z :=
  integral_scaled hs M _

theorem mass_scaled {s : ℝ} (hs : 0 ≤ s) (M : Measure ℝ) : (scaled s M).real univ = s*M.real univ := by
  have h := integral_scaled hs M (fun _ => 1)
  rwa [integral_const_mass, integral_const_mass, one_mul, one_mul] at h

set_option maxHeartbeats 1000000 in
/-- **Small multiples of any population are in the class.** With `g = max(a + t, b) < 1`, margins `μ = (1 - g)/2`,
`δ₁ = (1 - g)/4`, `ν = 1/2` and `m = t/(2(a + t))` work for `s M`, `0 < s ≤ s₀`. -/
theorem small_population_in_class (a t c θ b : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hg : max (a+t) b < 1) (M : Measure ℝ) (hM : Population b M) :
    ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ D R : ℝ,
      MeasureCutClass a t c θ b (max (a+t) b+(1-max (a+t) b)/2) ((1-max (a+t) b)/4) (1/2) (s*M.real univ)
        (s*M.real univ) (t/(2*(a+t))) (scaled s M) D R := by
  have := hM.finite
  set g := max (a+t) b with hgdef
  set μ := (1-g)/2 with hμdef
  set δ₁ := (1-g)/4 with hδdef
  set f := g+μ with hfdef
  have hμ : 0 < μ := by simp only [μ]; linarith
  have hδ : 0 < δ₁ := by simp only [δ₁]; linarith
  have hag : a+t ≤ g := le_max_left _ _
  have hbg : b ≤ g := le_max_right _ _
  have hf : a+t < f := by linarith
  have hfμ : b+μ ≤ f := by linarith
  have hfδ : f = 1-2*δ₁ := by simp only [f, μ, δ₁]; ring
  set W := M.real univ with hWdef
  have hW : 0 ≤ W := measureReal_nonneg
  let K := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
  have hK : 0 ≤ K := by positivity
  let H := c/t*(W/μ)
  let K' := K*(W/μ)+c/t*(W/μ^2)
  let B := c/t*(W/μ^2)
  have hH : 0 ≤ H := by positivity
  have hK' : 0 ≤ K' := by positivity
  have hB : 0 ≤ B := by positivity
  let Z := (1+θ)*(H+K'+B)+1
  have hZ : 1 ≤ Z := by simp only [Z]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1+θ) (by linarith : 0 ≤ H+K'+B)]
  have hat : 0 < a+t := by linarith
  let e := min (min δ₁ (1/2)) (t/(2*(a+t)))
  have he : 0 < e := lt_min (lt_min hδ (by norm_num)) (by positivity)
  refine ⟨e/Z, by positivity, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := hs.1.le
  have hsZ : s*Z ≤ e := (le_div_iff₀ (by linarith)).mp hs.2
  have hpart (θ' X : ℝ) (h0 : 0 ≤ θ') (h1 : θ' ≤ 1+θ) (hX0 : 0 ≤ X) (hX : X ≤ H+K'+B) : θ'*s*X ≤ e := by
    refine le_trans ?_ hsZ
    have : θ'*X ≤ Z := by
      have := mul_le_mul h1 hX hX0 (by linarith : 0 ≤ 1+θ)
      simp only [Z]; linarith
    calc θ'*s*X = s*(θ'*X) := by ring
      _ ≤ s*Z := mul_le_mul_of_nonneg_left this hs0
  have hSm (z : ℝ) : stieltjes (scaled s M) z = s*stieltjes M z := stieltjes_scaled hs0 M z
  have hSb (z : ℝ) (hz : z ∈ Icc f 1) : 0 ≤ stieltjes M z ∧ stieltjes M z ≤ W/μ := by
    obtain ⟨h1, h2⟩ := stieltjes_mass_bounds hM hμ (hfμ.trans hz.1) hz.2
    exact ⟨hW.trans h1, h2⟩
  have hbz (z : ℝ) (hz : z ∈ Icc f 1) : b < z := by linarith [hz.1]
  have hprod (z : ℝ) (hz : z ∈ Icc f 1) : 0 ≤ dealerImpact a t c z*stieltjes M z ∧
      dealerImpact a t c z*stieltjes M z ≤ H := by
    have h1 := dealerImpact_bounds ha ht hc hf hz
    have h2 := hSb z hz
    exact ⟨mul_nonneg h1.1.le h2.1, mul_le_mul h1.2 h2.2 h2.1 (by positivity)⟩
  have hcont (θ' : ℝ) : ContinuousOn (fun z => z-1+θ'*dealerImpact a t c z*stieltjes (scaled s M) z) (Icc f 1) := by
    intro z hz
    have h1 := (dealerImpact_differentiableAt (c := c) ha ht hf hz).continuousAt
    have h2 := (stieltjes_hasDerivAt (scaled_population (s := s) hM) (hbz z hz)).continuousAt
    exact ((continuousAt_id.sub continuousAt_const).add ((continuousAt_const.mul h1).mul h2)).continuousWithinAt
  have hroot (θ' : ℝ) (h0 : 0 ≤ θ') (h1 : θ' ≤ 1+θ) : ∃ z ∈ Icc (1-δ₁) 1,
      z-1+θ'*dealerImpact a t c z*stieltjes (scaled s M) z = 0 := by
    have hsub : Icc (1-δ₁) 1 ⊆ Icc f 1 := Icc_subset_Icc (by linarith) le_rfl
    have hl : (1-δ₁)-1+θ'*dealerImpact a t c (1-δ₁)*stieltjes (scaled s M) (1-δ₁) ≤ 0 := by
      have h2 := hprod (1-δ₁) (hsub ⟨le_rfl, by linarith⟩)
      have h3 := hpart θ' _ h0 h1 h2.1 (by linarith [h2.2])
      have h4 : e ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
      rw [hSm, show θ'*dealerImpact a t c (1-δ₁)*(s*stieltjes M (1-δ₁)) =
        θ'*s*(dealerImpact a t c (1-δ₁)*stieltjes M (1-δ₁)) by ring]
      linarith
    have hr : 0 ≤ (1:ℝ)-1+θ'*dealerImpact a t c 1*stieltjes (scaled s M) 1 := by
      have h2 := hprod 1 (hsub ⟨by linarith, le_rfl⟩)
      rw [hSm, show θ'*dealerImpact a t c 1*(s*stieltjes M 1) = θ'*s*(dealerImpact a t c 1*stieltjes M 1) by ring]
      have := mul_nonneg (mul_nonneg h0 hs0) h2.1
      linarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by linarith : 1-δ₁ ≤ 1) ((hcont θ').mono hsub) ⟨hl, hr⟩
    exact ⟨z, hz, hz0⟩
  obtain ⟨D, hD, hD0⟩ := hroot 1 zero_le_one (by linarith)
  obtain ⟨R, hR, hR0⟩ := hroot θ hθ (by linarith)
  rw [one_mul] at hD0
  have hDf : D ∈ Icc f 1 := ⟨by linarith [hD.1], hD.2⟩
  have hD1 : a+t ≤ D := by linarith [hDf.1]
  have hDpos : 0 < D := by linarith
  refine ⟨D, R, scaled_population hM, hDf, ⟨by linarith [hR.1], hR.2⟩, by linarith [hR.1], (mass_scaled hs0 M).ge,
    (mass_scaled hs0 M).le, hD0, hR0, fun z hz => ?_, ?_⟩
  · rw [interior_Icc] at hz
    have hzf : f < z := by linarith [hR.1, hz.1]
    have hzI : z ∈ Icc f 1 := ⟨hzf.le, hz.2.le⟩
    have hκ := (dealerImpact_differentiableAt (c := c) ha ht hf hzI).hasDerivAt
    have hκb := dealerImpact_bounds ha ht hc hf hzI
    have hκ' : |deriv (dealerImpact a t c) z| ≤ K := by
      have hL : LipschitzOnWith K.toNNReal (dealerImpact a t c) (Icc f 1) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.coe_toNNReal K hK, Real.dist_eq, Real.dist_eq]
        exact dealer_impact_lipschitz a t c f x y ha ht hc hf hx hy
      have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hzf hz.2) hL
      rwa [Real.coe_toNNReal K hK] at this
    have h1 := stieltjes_hasDerivAt (scaled_population (s := s) hM) (hbz z hzI)
    rw [integral_neg, integral_scaled hs0] at h1
    have hder : deriv (fun x => x-1+θ*dealerImpact a t c x*stieltjes (scaled s M) x) z =
        1+(θ*deriv (dealerImpact a t c) z*stieltjes (scaled s M) z+
          θ*dealerImpact a t c z*(-(s*∫ r, 1/(z-r)^2 ∂M))) :=
      (((hasDerivAt_id' z).sub_const 1).add ((hκ.const_mul θ).mul h1)).deriv
    rw [hder, hSm]
    have hsq0 : 0 ≤ ∫ r, 1/(z-r)^2 ∂M := MeasureTheory.integral_nonneg fun r => by positivity
    have hsq : (∫ r, 1/(z-r)^2 ∂M) ≤ W/μ^2 := by
      have h2 := hM.abs_integral_le (g := fun r => 1/(z-r)^2) (C := 1/μ^2) (by positivity) (fun r hr => by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ hμ.le (by linarith [hr.2]) 2)) le_rfl
      exact ((le_abs_self _).trans h2).trans_eq (by ring)
    have hs1 := hSb z hzI
    have e1 : -(θ*s*(K*(W/μ))) ≤ θ*deriv (dealerImpact a t c) z*(s*stieltjes M z) := by
      have h2 : |deriv (dealerImpact a t c) z*stieltjes M z| ≤ K*(W/μ) := by
        rw [abs_mul, abs_of_nonneg hs1.1]
        exact mul_le_mul hκ' hs1.2 hs1.1 hK
      rw [show θ*deriv (dealerImpact a t c) z*(s*stieltjes M z) =
          θ*s*(deriv (dealerImpact a t c) z*stieltjes M z) by ring,
        ← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp h2).1 (mul_nonneg hθ hs0)
    have e2 : θ*dealerImpact a t c z*(s*∫ r, 1/(z-r)^2 ∂M) ≤ θ*s*(c/t*(W/μ^2)) := by
      rw [show θ*dealerImpact a t c z*(s*∫ r, 1/(z-r)^2 ∂M) = θ*s*(dealerImpact a t c z*∫ r, 1/(z-r)^2 ∂M) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hκb.2 hsq hsq0 (by positivity)) (mul_nonneg hθ hs0)
    have e3 := hpart θ K' hθ (by linarith) hK' (by linarith)
    have e4 : e ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
    have e5 : θ*s*K' = θ*s*(K*(W/μ))+θ*s*(c/t*(W/μ^2)) := by simp only [K']; ring
    rw [mul_neg]
    linarith
  · have hbD : b < D := hbz D hDf
    have h1 : dealerImpact a t c D/D ≤ c/t := by
      have := (dealer_den_band a t f D ha ht hf hDf).1
      rw [dealerImpact, mul_comm, mul_div_cancel_right₀ _ hDpos.ne']
      exact div_le_div_of_nonneg_left hc.le ht this
    have h0 : 0 ≤ dealerImpact a t c D/D := div_nonneg (dealerImpact_bounds ha ht hc hf hDf).1.le hDpos.le
    have h2 : stieltjes (tilt (scaled s M) D a) 1 ≤ s*(W/μ^2) := by
      unfold stieltjes
      rw [integral_tilt (scaled_population hM) hbD (by linarith), integral_scaled hs0]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      have h3 := hM.abs_integral_le (g := fun r => (D-a)/(D-r)*(1/(1-r))) (C := 1/μ^2) (by positivity) (fun r hr => by
        have k1 : μ ≤ D-r := by linarith [hr.2, hDf.1]
        have k2 : μ ≤ 1-r := by linarith [hr.2, hDf.1, hDf.2]
        have k3 : (D-a)/(D-r) ≤ 1/μ := div_le_div₀ zero_le_one (by linarith [hDf.2]) hμ k1
        have k4 : 1/(1-r) ≤ 1/μ := div_le_div_of_nonneg_left zero_le_one hμ k2
        have k5 : 0 ≤ (D-a)/(D-r) := div_nonneg (by linarith) (hμ.le.trans k1)
        have k6 : 0 ≤ 1/(1-r) := div_nonneg zero_le_one (hμ.le.trans k2)
        rw [abs_of_nonneg (mul_nonneg k5 k6)]
        exact (mul_le_mul k3 k4 k6 (by positivity)).trans_eq (by field_simp)) le_rfl
      exact ((le_abs_self _).trans h3).trans_eq (by ring)
    have h3 : a/D ≤ a/(a+t) := div_le_div_of_nonneg_left ha hat hD1
    have h4 : (dealerImpact a t c D/D)*stieltjes (tilt (scaled s M) D a) 1 ≤ 1*s*B :=
      (mul_le_mul_of_nonneg_left h2 h0).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
        (by simp only [B]; ring))
    have h5 := hpart 1 B zero_le_one (by linarith) hB (by linarith)
    have h6 : e ≤ t/(2*(a+t)) := min_le_right _ _
    have h7 : a/(a+t)+t/(2*(a+t)) = 1-t/(2*(a+t)) := by field_simp; ring
    linarith

/-! ## A population without atoms -/

/-- The uniform distribution of weight, with density one, on `[0, b]`. -/
noncomputable def uniformPopulation (b : ℝ) : Measure ℝ := volume.restrict (Icc 0 b)

theorem uniformPopulation_spec (b : ℝ) (hb : 0 ≤ b) : Population b (uniformPopulation b) ∧
    (uniformPopulation b).real univ = b ∧ ∀ s x, scaled s (uniformPopulation b) {x} = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, fun s x => ?_⟩
  · unfold uniformPopulation
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  · unfold uniformPopulation
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · unfold uniformPopulation
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hb]
  · unfold scaled uniformPopulation
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x)]
    rw [measure_mono_null inter_subset_left Real.volume_singleton, smul_zero]

/-- **The class of Theorems 7.3(iv) and 7.4 contains populations without atoms**, with the processes the theorems speak
about. For all dealer primitives with `a + 2 A σ_F σ_ξ < 1`, every cap `b ∈ (0, 1)` and every cut `θ ≥ 0` there are
positive margins and weight bounds for which a multiple of the uniform population on `[0, b]` is in the class and drives
a stationary equilibrium. -/
theorem cut_class_witness (a A θ b : ℝ) (sF sX : ℝ≥0) (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1) (hD : a+2*A*sF*sX < 1) :
    ∃ μ > 0, ∃ δ₁ > 0, ∃ ν > 0, ∃ W > 0, ∃ m > 0, ∃ (M : Measure ℝ) (D Dθ : ℝ),
      PrintedClass a A sF sX θ b μ δ₁ ν W W m M D Dθ ∧ (∀ x, M {x} = 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ news H x : ℤ → Ω → ℝ)
        (u : ℝ → ℤ → Lp ℝ 2 P), GaussianShocks P ξ (sX^2) ∧ GaussianShocks P news (sF^2) ∧
          IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P ∧
          MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have ht : 0 < 2*A*sF*sX := by positivity
  have hc : 0 < 2*A*(sF:ℝ)^2 := by positivity
  have hg : max (a+2*A*sF*sX) b < 1 := max_lt hD hb.2
  obtain ⟨hU, hmass, hatom⟩ := uniformPopulation_spec b hb.1.le
  obtain ⟨s₀, hs₀, h⟩ := small_population_in_class a (2*A*sF*sX) (2*A*sF^2) θ b ha ht hc hθ hg _ hU
  obtain ⟨D, R, hcl⟩ := h s₀ ⟨hs₀, le_rfl⟩
  rw [hmass] at hcl
  have hμ : 0 < (1-max (a+2*A*sF*sX) b)/2 := by linarith
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+(1-max (a+2*A*sF*sX) b)/2 := by
    have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+(1-max (a+2*A*sF*sX) b)/2 ≤ max (a+2*A*sF*sX) b+(1-max (a+2*A*sF*sX) b)/2 := by
    have := le_max_right (a+2*A*sF*sX) b; linarith
  have hm : 0 < 2*A*sF*sX/(2*(a+2*A*sF*sX)) := by positivity
  refine ⟨_, hμ, (1-max (a+2*A*sF*sX) b)/4, by linarith, 1/2, by norm_num, s₀*b, mul_pos hs₀ hb.1, _, hm, _, D, R, hcl,
    hatom s₀, ?_⟩
  rw [lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)]
  exact equilibrium_process_exists_measure ha ht hc hb.1.le hb.2 hμ hf hfμ hm hcl (sX^2) (sF^2)

/-- **The class of Theorem 6.2 contains populations without atoms.** For `0 ≤ a < 1`, `κ > 0` and `b ∈ (0, 1)` a
multiple of the uniform population on `[0, b]` is in the class with margin `(1 - a)/2` and drives a stationary loop. -/
theorem passive_class_witness (a κ b : ℝ) (σ : ℝ≥0) (ha : 0 ≤ a) (ha1 : a < 1) (hκ : 0 < κ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ W > 0, ∃ M : Measure ℝ, PassiveClass a κ b W ((1-a)/2) M ∧ M.real univ = W ∧ (∀ x, M {x} = 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (e x : ℤ → Ω → ℝ)
        (y : ℝ → ℤ → Lp ℝ 2 P), GaussianShocks P e σ ∧ MeasureStationaryLoop P M a κ e x y := by
  obtain ⟨hU, hmass, hatom⟩ := uniformPopulation_spec b hb.1.le
  have hS0 : 0 ≤ stieltjes (uniformPopulation b) 1 :=
    hU.integral_nonneg fun r hr => div_nonneg zero_le_one (by linarith [hr.2, hb.2])
  set S := stieltjes (uniformPopulation b) 1
  let s := (1-a)/2/(κ*S+1)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hcl : PassiveClass a κ b (s*b) ((1-a)/2) (scaled s (uniformPopulation b)) := by
    refine ⟨scaled_population hU, by rw [mass_scaled hs.le, hmass], ?_⟩
    rw [stieltjes_scaled hs.le]
    have h1 : s*(κ*S+1) = (1-a)/2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  exact ⟨s*b, mul_pos hs hb.1, _, hcl, by rw [mass_scaled hs.le, hmass], hatom s,
    loop_process_exists_measure ha hκ.le hb.1.le hb.2 (mul_pos hs hb.1).le (by linarith) hcl σ⟩

end Paper1Revision93
