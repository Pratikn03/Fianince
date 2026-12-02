import PublicationRevision45b

/-!
# Revision 47a: a converse to the Chernoff bound (Bhattacharyya form) for the passive records

Revision 45 proves achievability: both errors of the zero-threshold likelihood-ratio test are
eventually `≤ exp(-n(C-ε))`, `C = sup_{λ∈(0,1)} c(λ)` the Chernoff information. Here:

1. `gaussian_bhattacharyya_converse` (every `n`, exact): for every measurable test `E` of
   `P₀ = N(0,S)` against `P₁ = N(0,T)`,
   `max(P₀(E), P₁(Eᶜ)) ≥ ¼ (∫√(p₀p₁))² = ¼ exp(2 B_n(½))`, `B_n` the finite Chernoff log of 45a.
2. `chernoffExponent_le_two_half`, `chernoffInfo_bracket`: by concavity of `λ ↦ c(λ)` with
   `c(0) = c(1) = 0`, `B ≤ C ≤ 2B` for the Bhattacharyya exponent `B = c(½)`.
3. `continuous_symbol_chernoff_bracket`: for continuous even symbols in a positive band, the
   minimax error `e*_n = inf_E max(P₀(E), P₁(Eᶜ))` satisfies, for every `ε > 0`, eventually
   `¼ exp(-n(2B + ε)) ≤ e*_n ≤ exp(-n(C - ε))`; in particular no sequence of tests has both errors
   `≤ exp(-n(2B + ε))` eventually. So the optimal exponent of the worst error lies in
   `[C, 2B] ⊆ [C, 2C]`.
4. `passive_class_chernoff_bracket`: the same for the stationary passive records of the model class,
   together with `I/(2B'(B'+1)²) ≤ C ≤ I`, `B' = ((1+s)/(1-s))²`.

This is *not* Chernoff's theorem (exact exponent `C` for the lower bound); see Revision 47c.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ENNReal NNReal

namespace Paper1Revision47

open Paper1Revision39 Paper1Revision45 Paper1Revision27 Paper1Revision31 CurrentMM

section FiniteConverse

/-- The tilted statistic is the likelihood ratio of an intermediate Gaussian (the private
`llr_tilt` of Revision 45a, re-proved here because it is not exported). -/
theorem llr_tilt_exists {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hT : T.PosDef)
    (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.PosDef ∧ R⁻¹ = (1 - l) • S⁻¹ + l • T⁻¹ ∧
      ∀ y, llrStat S R y = l * llrStat S T y - chernoffLog S T l := by
  have hdS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hdT : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  let Q : Matrix (Fin n) (Fin n) ℝ := (1 - l) • S⁻¹ + l • T⁻¹
  let W : Matrix (Fin n) (Fin n) ℝ := l • S + (1 - l) • T
  have hQ : Q.PosDef := (hS.inv.smul (sub_pos.mpr hl1)).add (hT.inv.smul hl0)
  have hW : W.PosDef := (hS.smul hl0).add (hT.smul (sub_pos.mpr hl1))
  have hdQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hfac : Q = S⁻¹ * W * T⁻¹ := by
    simp only [Q, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.nonsing_inv_mul _ hdS, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdT, Matrix.mul_one, add_comm]
  have hdetQ : Q.det = W.det / (S.det * T.det) := by
    have h1 := Matrix.det_nonsing_inv_mul_det S hdS
    have h2 := Matrix.det_nonsing_inv_mul_det T hdT
    rw [hfac, Matrix.det_mul, Matrix.det_mul, eq_div_iff (mul_pos hS.det_pos hT.det_pos).ne']
    calc S⁻¹.det * W.det * T⁻¹.det * (S.det * T.det)
        = (S⁻¹.det * S.det) * (T⁻¹.det * T.det) * W.det := by ring
      _ = W.det := by rw [h1, h2, one_mul, one_mul]
  have hdetR : Q⁻¹.det = Q.det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det Q hdQ)
  have hRinv : Q⁻¹⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q hdQ
  refine ⟨Q⁻¹, hQ.inv, hRinv, fun y => ?_⟩
  have hlogR : Real.log Q⁻¹.det = Real.log S.det + Real.log T.det - Real.log W.det := by
    rw [hdetR, Real.log_inv, hdetQ, Real.log_div hW.det_pos.ne'
      (mul_pos hS.det_pos hT.det_pos).ne', Real.log_mul hS.det_pos.ne' hT.det_pos.ne']
    ring
  have hdiff : (1 / 2 : ℝ) • (S⁻¹ - Q) = l • ((1 / 2 : ℝ) • (S⁻¹ - T⁻¹)) := by
    simp only [Q]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  simp only [llrStat, chernoffLog]
  rw [hRinv, hdiff, hlogR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The arithmetic–geometric mean step: `exp(L/2) ≤ t/2 + exp(L)/(2t)` for `t > 0`. -/
theorem exp_half_le_amgm (L t : ℝ) (ht : 0 < t) :
    Real.exp (L / 2) ≤ t / 2 + 1 / (2 * t) * Real.exp L := by
  have hx : Real.exp L = Real.exp (L / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hx]
  have key : 0 ≤ (Real.exp (L / 2) - t) ^ 2 / (2 * t) := by positivity
  have e : t / 2 + 1 / (2 * t) * Real.exp (L / 2) ^ 2 - Real.exp (L / 2) =
      (Real.exp (L / 2) - t) ^ 2 / (2 * t) := by
    field_simp
    ring
  linarith

/-- For the half tilt `R` and any measurable set `F`, `e^{Λ} R(F) ≤ (t/2) P₀(F) + P₁(F)/(2t)`. -/
theorem half_tilt_set_bound {n : ℕ} (S T R : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (hT : T.PosDef) (hR : R.PosDef) (Λ : ℝ)
    (htilt : ∀ y, llrStat S R y = 1 / 2 * llrStat S T y - Λ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (hF : MeasurableSet F) (t : ℝ) (ht : 0 < t) :
    Real.exp Λ * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R).real F ≤
      t / 2 * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real F +
        1 / (2 * t) * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real F := by
  set P0 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hcR := llrStat_continuous S R
  have hcT := llrStat_continuous S T
  have hmR : Measurable fun y => ENNReal.ofReal (Real.exp (llrStat S R y)) := by fun_prop
  have hmT : Measurable fun y => ENNReal.ofReal (Real.exp (llrStat S T y)) := by fun_prop
  have hRd : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R) F =
      ∫⁻ y in F, ENNReal.ofReal (Real.exp (llrStat S R y)) ∂P0 := by
    rw [gaussian_record_density n S R hS hR, withDensity_apply _ hF]
  have hTd : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) F =
      ∫⁻ y in F, ENNReal.ofReal (Real.exp (llrStat S T y)) ∂P0 := by
    rw [gaussian_record_density n S T hS hT, withDensity_apply _ hF]
  have hE : ENNReal.ofReal (Real.exp Λ) * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R) F ≤
      ENNReal.ofReal (t / 2) * P0 F +
        ENNReal.ofReal (1 / (2 * t)) * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) F := by
    rw [hRd, hTd, ← lintegral_const_mul _ hmR, ← lintegral_const_mul _ hmT,
      ← setLIntegral_const F (ENNReal.ofReal (t / 2)),
      ← lintegral_add_left measurable_const]
    apply setLIntegral_mono (by fun_prop)
    intro y _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := exp_half_le_amgm (llrStat S T y) t ht
    rw [htilt y]
    have e : Λ + (1 / 2 * llrStat S T y - Λ) = llrStat S T y / 2 := by ring
    rw [e]
    exact h
  have hfin : ENNReal.ofReal (t / 2) * P0 F +
      ENNReal.ofReal (1 / (2 * t)) * (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) F ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have h := ENNReal.toReal_mono hfin hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- **Bhattacharyya converse, finite records (exact, every `n`).** If a measurable test `E`
has both error probabilities at most `δ`, then `¼ exp(2 B_n(½)) ≤ δ`, where
`exp B_n(½) = ∫ √(p₀ p₁)` is the Bhattacharyya coefficient of `N(0,S)` and `N(0,T)`. -/
theorem gaussian_bhattacharyya_converse (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ)
    (h0 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real E ≤ δ)
    (h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real Eᶜ ≤ δ) :
    Real.exp (2 * chernoffLog S T (1 / 2)) / 4 ≤ δ := by
  obtain ⟨R, hR, -, htilt⟩ := llr_tilt_exists S T hS hT (1 / 2) (by norm_num) (by norm_num)
  set Λ := chernoffLog S T (1 / 2)
  set P0 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  set P1 := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T
  set PR := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R
  set u := Real.sqrt δ with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hδ
  have hu2 : u ^ 2 = δ := Real.sq_sqrt hδ.le
  have hA := half_tilt_set_bound S T R hS hT hR Λ htilt E hE (1 / u) (by positivity)
  have hB := half_tilt_set_bound S T R hS hT hR Λ htilt Eᶜ hE.compl u hu0
  have hP1E : P1.real E ≤ 1 := measureReal_le_one
  have hP0c : P0.real Eᶜ ≤ 1 := measureReal_le_one
  have hsplit : PR.real E + PR.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE]; simp
  have e1 : 1 / u / 2 = 1 / (2 * u) := by field_simp
  have e2 : 1 / (2 * (1 / u)) = u / 2 := by field_simp
  rw [e1, e2] at hA
  have hbA : 1 / (2 * u) * P0.real E + u / 2 * P1.real E ≤ u := by
    have i1 : 1 / (2 * u) * P0.real E ≤ 1 / (2 * u) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by rw [hu2]; exact h0) (by positivity)
    have i2 : u / 2 * P1.real E ≤ u / 2 * 1 := mul_le_mul_of_nonneg_left hP1E (by positivity)
    have e : 1 / (2 * u) * u ^ 2 = u / 2 := by field_simp
    linarith
  have hbB : u / 2 * P0.real Eᶜ + 1 / (2 * u) * P1.real Eᶜ ≤ u := by
    have i1 : u / 2 * P0.real Eᶜ ≤ u / 2 * 1 := mul_le_mul_of_nonneg_left hP0c (by positivity)
    have i2 : 1 / (2 * u) * P1.real Eᶜ ≤ 1 / (2 * u) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by rw [hu2]; exact h1) (by positivity)
    have e : 1 / (2 * u) * u ^ 2 = u / 2 := by field_simp
    linarith
  have hx : Real.exp Λ ≤ 2 * u := by
    have : Real.exp Λ = Real.exp Λ * PR.real E + Real.exp Λ * PR.real Eᶜ := by
      rw [← mul_add, hsplit, mul_one]
    linarith
  have hx0 : 0 ≤ Real.exp Λ := (Real.exp_pos _).le
  have hsq : Real.exp (2 * Λ) = Real.exp Λ ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]
  have := pow_le_pow_left₀ hx0 hx 2
  nlinarith

/-- The minimax (worst-case) error of testing `P₀` against `P₁`:
`e* = inf_E max(P₀(E), P₁(Eᶜ))` over measurable acceptance regions `E` of `P₁`. -/
noncomputable def minimaxError {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) : ℝ :=
  sInf ((fun E => max (P₀.real E) (P₁.real Eᶜ)) '' {E : Set X | MeasurableSet E})

theorem minimaxError_le {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (E : Set X)
    (hE : MeasurableSet E) : minimaxError P₀ P₁ ≤ max (P₀.real E) (P₁.real Eᶜ) :=
  csInf_le ⟨0, by rintro _ ⟨F, _, rfl⟩; exact le_max_of_le_left measureReal_nonneg⟩ ⟨E, hE, rfl⟩

theorem le_minimaxError {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (b : ℝ)
    (hb : ∀ E : Set X, MeasurableSet E → b ≤ max (P₀.real E) (P₁.real Eᶜ)) :
    b ≤ minimaxError P₀ P₁ := by
  refine le_csInf ⟨_, Set.univ, MeasurableSet.univ, rfl⟩ ?_
  rintro _ ⟨E, hE, rfl⟩
  exact hb E hE

/-- **Bhattacharyya converse in max form**, every `n`: every measurable test has
`max(P₀(E), P₁(Eᶜ)) ≥ ¼ exp(2 B_n(½))`, hence so does the minimax error. -/
theorem gaussian_bhattacharyya_minimax (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) :
    Real.exp (2 * chernoffLog S T (1 / 2)) / 4 ≤
      minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) := by
  apply le_minimaxError
  intro E hE
  apply le_of_forall_pos_le_add
  intro η hη
  have hm : 0 ≤ max ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real E)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real Eᶜ) :=
    le_max_of_le_left measureReal_nonneg
  exact gaussian_bhattacharyya_converse n S T hS hT E hE _ (by linarith)
    ((le_max_left _ _).trans (le_add_of_nonneg_right hη.le))
    ((le_max_right _ _).trans (le_add_of_nonneg_right hη.le))

end FiniteConverse

section Bracket

variable {T : ℝ} [Fact (0 < T)]

private theorem cont_int'' {f : AddCircle T → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise: the tilted log-contrast `φ_λ(p,r) = log(λp + (1-λ)r) - λ log p - (1-λ) log r`
is nonnegative and at most `2 φ_{½}(p,r)` (concavity in `λ`, `φ₀ = φ₁ = 0`). -/
theorem tilt_contrast_le_two_half (p r l : ℝ) (hp : 0 < p) (hr : 0 < r) (hl0 : 0 < l)
    (hl1 : l < 1) :
    0 ≤ Real.log (l * p + (1 - l) * r) - l * Real.log p - (1 - l) * Real.log r ∧
    Real.log (l * p + (1 - l) * r) - l * Real.log p - (1 - l) * Real.log r ≤
      2 * (Real.log (1 / 2 * p + (1 - 1 / 2) * r) - 1 / 2 * Real.log p -
        (1 - 1 / 2) * Real.log r) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hlp : 0 < l * p + (1 - l) * r := by
    have : 0 < 1 - l := sub_pos.mpr hl1
    positivity
  have hnn : l * Real.log p + (1 - l) * Real.log r ≤ Real.log (l * p + (1 - l) * r) := by
    have := hconc.2 (show p ∈ Ioi (0 : ℝ) from hp) (show r ∈ Ioi (0 : ℝ) from hr) hl0.le
      (sub_pos.mpr hl1).le (by ring)
    simpa [smul_eq_mul] using this
  refine ⟨by linarith, ?_⟩
  rcases le_total l (1 / 2) with hl | hl
  · -- ½ = θ l + (1-θ)·1 with θ = 1/(2(1-l))
    set θ := 1 / (2 * (1 - l)) with hθ
    have h1l : 0 < 1 - l := sub_pos.mpr hl1
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
    have hθh : 1 / 2 ≤ θ := by rw [hθ, le_div_iff₀ (by positivity)]; nlinarith
    have hpt : θ * (l * p + (1 - l) * r) + (1 - θ) * p = 1 / 2 * p + (1 - 1 / 2) * r := by
      rw [hθ]; field_simp; ring
    have hcc : θ * Real.log (l * p + (1 - l) * r) + (1 - θ) * Real.log p ≤
        Real.log (1 / 2 * p + (1 - 1 / 2) * r) := by
      have := hconc.2 (show l * p + (1 - l) * r ∈ Ioi (0 : ℝ) from hlp)
        (show p ∈ Ioi (0 : ℝ) from hp) hθ0 (show 0 ≤ 1 - θ by linarith) (show θ + (1 - θ) = 1 by ring)
      rw [← hpt]
      simpa only [smul_eq_mul] using this
    have hlin : 1 / 2 * Real.log p + (1 - 1 / 2) * Real.log r =
        θ * (l * Real.log p + (1 - l) * Real.log r) + (1 - θ) * Real.log p := by
      have e1 : θ * l + (1 - θ) = 1 / 2 := by rw [hθ]; field_simp; ring
      have e2 : θ * (1 - l) = 1 / 2 := by rw [hθ]; field_simp
      linear_combination (-(Real.log p)) * e1 - (Real.log r) * e2
    have hφ0 : 0 ≤ Real.log (l * p + (1 - l) * r) - l * Real.log p - (1 - l) * Real.log r := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hθh hφ0]
  · -- ½ = θ l + (1-θ)·0 with θ = 1/(2l)
    set θ := 1 / (2 * l) with hθ
    have h1l : 0 < 1 - l := sub_pos.mpr hl1
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
    have hθh : 1 / 2 ≤ θ := by rw [hθ, le_div_iff₀ (by positivity)]; nlinarith
    have hpt : θ * (l * p + (1 - l) * r) + (1 - θ) * r = 1 / 2 * p + (1 - 1 / 2) * r := by
      rw [hθ]; field_simp; ring
    have hcc : θ * Real.log (l * p + (1 - l) * r) + (1 - θ) * Real.log r ≤
        Real.log (1 / 2 * p + (1 - 1 / 2) * r) := by
      have := hconc.2 (show l * p + (1 - l) * r ∈ Ioi (0 : ℝ) from hlp)
        (show r ∈ Ioi (0 : ℝ) from hr) hθ0 (show 0 ≤ 1 - θ by linarith) (show θ + (1 - θ) = 1 by ring)
      rw [← hpt]
      simpa only [smul_eq_mul] using this
    have hlin : 1 / 2 * Real.log p + (1 - 1 / 2) * Real.log r =
        θ * (l * Real.log p + (1 - l) * Real.log r) + (1 - θ) * Real.log r := by
      have e1 : θ * l = 1 / 2 := by rw [hθ]; field_simp
      have e2 : θ * (1 - l) + (1 - θ) = 1 / 2 := by rw [hθ]; field_simp; ring
      linear_combination (-(Real.log p)) * e1 - (Real.log r) * e2
    have hφ0 : 0 ≤ Real.log (l * p + (1 - l) * r) - l * Real.log p - (1 - l) * Real.log r := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hθh hφ0]

/-- `0 ≤ c(λ) ≤ 2 c(½)` for every tilt `λ ∈ (0,1)`. -/
theorem chernoffExponent_le_two_half (a₀ a₁ : C(AddCircle T, ℝ)) {m M : ℝ} (hm : 0 < m)
    (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    0 ≤ chernoffExponent a₀ a₁ l ∧ chernoffExponent a₀ a₁ l ≤ 2 * chernoffExponent a₀ a₁ (1 / 2) := by
  have hp₀ : ∀ x, 0 < a₀ x := fun x => hm.trans_le (hb₀ x).1
  have hp₁ : ∀ x, 0 < a₁ x := fun x => hm.trans_le (hb₁ x).1
  have hc0 : Continuous fun x => Real.log (a₀ x) := a₀.continuous.log (fun x => (hp₀ x).ne')
  have hc1 : Continuous fun x => Real.log (a₁ x) := a₁.continuous.log (fun x => (hp₁ x).ne')
  have hint : ∀ k : ℝ, 0 < k → k < 1 → Integrable (fun x => Real.log (k * a₀ x + (1 - k) * a₁ x) -
      k * Real.log (a₀ x) - (1 - k) * Real.log (a₁ x)) AddCircle.haarAddCircle := by
    intro k hk0 hk1
    have hpos : ∀ x, 0 < k * a₀ x + (1 - k) * a₁ x := fun x => by
      have := hp₀ x; have := hp₁ x; have : 0 < 1 - k := sub_pos.mpr hk1; positivity
    exact cont_int'' ((((continuous_const.mul a₀.continuous).add
      (continuous_const.mul a₁.continuous)).log (fun x => (hpos x).ne')).sub
      (continuous_const.mul hc0) |>.sub (continuous_const.mul hc1))
  have pw := fun x => tilt_contrast_le_two_half (a₀ x) (a₁ x) l (hp₀ x) (hp₁ x) hl0 hl1
  constructor
  · unfold chernoffExponent
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => (pw x).1)
  · unfold chernoffExponent
    have key := integral_mono (hint l hl0 hl1) ((hint (1 / 2) (by norm_num) (by norm_num)).const_mul 2)
      (fun x => (pw x).2)
    rw [integral_const_mul] at key
    linarith

/-- **`B ≤ C ≤ 2B`.** The Chernoff information lies between the Bhattacharyya exponent
`B = c(½)` and twice it. -/
theorem chernoffInfo_bracket (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    chernoffExponent a₀ a₁ (1 / 2) ≤ chernoffInfo a₀ a₁ ∧
      chernoffInfo a₀ a₁ ≤ 2 * chernoffExponent a₀ a₁ (1 / 2) := by
  have hci := continuous_symbol_chernoff_info a₀ a₁ h₀ h₁ hm hb₀ hb₁
  refine ⟨hci.2.2.1 (1 / 2) (by norm_num) (by norm_num), ?_⟩
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact ciSup_le fun l => (chernoffExponent_le_two_half a₀ a₁ hm hb₀ hb₁ l l.2.1 l.2.2).2

/-- **Chernoff bracket for continuous symbols.** With `B = c(½)` and `C` the Chernoff
information: `B ≤ C ≤ 2B`, and for every `ε > 0`, eventually
`¼ exp(-n(2B + ε)) ≤ e*_n ≤ exp(-n(C - ε))` for the minimax error
`e*_n = inf_E max(P₀ⁿ(E), P₁ⁿ(Eᶜ))`; moreover eventually no measurable test has both
error probabilities `≤ exp(-n(2B + ε))`. -/
theorem continuous_symbol_chernoff_bracket (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let B := chernoffExponent a₀ a₁ (1 / 2)
    let C := chernoffInfo a₀ a₁
    B ≤ C ∧ C ≤ 2 * B ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (2 * B + ε))) / 4 ≤
        minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)) ∧
      minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)) ≤
        Real.exp (-(n * (C - ε)))) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      ¬ ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real E ≤
          Real.exp (-(n * (2 * B + ε))) ∧
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real Eᶜ ≤
          Real.exp (-(n * (2 * B + ε))))) := by
  intro B C
  have hbr := chernoffInfo_bracket a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hci := continuous_symbol_chernoff_info a₀ a₁ h₀ h₁ hm hb₀ hb₁
  have hlim := chernoffLog_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁ (1 / 2) (by norm_num) (by norm_num)
  -- eventually 2 B_n(½) ≥ -n(2B + ε)
  have hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (2 * B + ε))) / 4 ≤
        minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)) := by
    intro ε hε
    filter_upwards [(tendsto_order.1 hlim).1 (-B - ε / 2) (by linarith)] with n hn
    have hmm := gaussian_bhattacharyya_minimax n (toeplitzSection n a₀) (toeplitzSection n a₁)
      (toeplitzSection_posDef n a₀ hm hb₀) (toeplitzSection_posDef n a₁ hm hb₁)
    refine le_trans ?_ hmm
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [chernoffLog]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [lt_div_iff₀ hn'] at hn
      nlinarith
  refine ⟨hbr.1, hbr.2, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hlow ε hε, hci.2.2.2 ε hε] with n h1 h2
    refine ⟨h1, (minimaxError_le _ _
      {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ?_).trans ?_⟩
    · exact measurableSet_le measurable_const (llrStat_continuous _ _).measurable
    · have hc : {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y}ᶜ =
          {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} := by
        ext y; simp
      rw [hc]
      exact max_le h2.1 h2.2
  · have hsmall : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (ε / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)))
    filter_upwards [hlow (ε / 2) (by linarith), (tendsto_order.1 hsmall).2 (1 / 4) (by norm_num)]
      with n h1 h2 E hE hboth
    have hmax := (h1.trans (minimaxError_le _ _ E hE)).trans (max_le hboth.1 hboth.2)
    have e : Real.exp (-(n * (2 * B + ε / 2))) =
        Real.exp (-(n * (2 * B + ε))) * Real.exp ((n : ℝ) * (ε / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at hmax
    have hpos := Real.exp_pos (-(n * (2 * B + ε)))
    have h3 : Real.exp ((n : ℝ) * (ε / 2)) ≤ 4 := by nlinarith
    have h4 : Real.exp (-((n : ℝ) * (ε / 2))) * Real.exp ((n : ℝ) * (ε / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : Real.exp (-((n : ℝ) * (ε / 2))) * Real.exp ((n : ℝ) * (ε / 2)) ≤
        Real.exp (-((n : ℝ) * (ε / 2))) * 4 :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    linarith

end Bracket

section Passive

variable {T : ℝ} [Fact (0 < T)]

/-- **`prop:passive`, the two-sided Chernoff statement for the model class.** For two economies
of the class of Theorem 6.1, with `C` the Chernoff information and `B = c(½)` the Bhattacharyya
exponent of the two spectral symbols, `I` the divergence rate and `B' = ((1+s)/(1-s))²`:
`I/(2B'(B'+1)²) ≤ C ≤ I`, `B ≤ C ≤ 2B`, and for every `ε > 0`, eventually
`¼ exp(-n(2B + ε)) ≤ e*_n ≤ exp(-n(C - ε))`, and no test has both errors `≤ exp(-n(2B + ε))`.
So the best exponent of the worst error is between `C` and `2B ≤ 2C`. -/
theorem passive_class_chernoff_bracket {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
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
    let B := chernoffExponent (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) (1 / 2)
    let C := chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    let B' := (1 + s) ^ 2 / (1 - s) ^ 2
    I / (2 * B' * (B' + 1) ^ 2) ≤ C ∧ C ≤ I ∧ B ≤ C ∧ C ≤ 2 * B ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (2 * B + ε))) / 4 ≤
        minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ)))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))) ∧
      minimaxError (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ)))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))) ≤
        Real.exp (-(n * (C - ε)))) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      ¬ ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real E ≤
          Real.exp (-(n * (2 * B + ε))) ∧
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real Eᶜ ≤
          Real.exp (-(n * (2 * B + ε))))) := by
  intro g₁ g₀ I B C B'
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
  obtain ⟨-, hlo, hhi, -⟩ := hpe
  have hbr := continuous_symbol_chernoff_bracket (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ)
    (filterSymbol_even g₀ σ h₀s) (filterSymbol_even g₁ σ h₁s) hm hb₀ hb₁
  have hsec₀ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₀ σ) =
      covarianceSection n (innovationCovariance g₀ σ) := fun n => filter_toeplitzSection g₀ σ h₀s n
  have hsec₁ : ∀ n, toeplitzSection n (filterSymbol (T := T) g₁ σ) =
      covarianceSection n (innovationCovariance g₁ σ) := fun n => filter_toeplitzSection g₁ σ h₁s n
  obtain ⟨hB1, hB2, hmm, hno⟩ := hbr
  refine ⟨hlo, hhi, hB1, hB2, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hmm ε hε] with n hn
    simpa only [hsec₀, hsec₁] using hn
  · filter_upwards [hno ε hε] with n hn
    simpa only [hsec₀, hsec₁] using hn

end Passive

end Paper1Revision47
