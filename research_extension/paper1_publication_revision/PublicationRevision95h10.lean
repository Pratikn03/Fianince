import PublicationRevision95b2
import PublicationRevision95h8

/-!
# Paper 1, Revision 95H, part 10: impulse-response records and a reference sample: the error terms

* `toeplitz_norm`, `refCov_posSemidef`: covariance matrices of a reference law.
* `tapMean`, `tapMean_error`: averages of the response records at one date have mean absolute error at most `σ/√N`.
* `tapTheta`, `tapTheta_expansion`: the coefficients `θ_m` from the averages by power series division, with the error
  split into a linear and a quadratic term.
* `tap_events`: with probability at least `1 - 2β` the linear term, summed against the incidence coefficients, is of
  order `σ/√N`, and the coefficients are close up to the number of dates used.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision95B (normalLaw priceResp)

section Toeplitz

/-- Even extension of covariances to all lags. -/
def evenCov (γ : ℕ → ℝ) (k : ℤ) : ℝ := γ k.natAbs

theorem evenCov_even (γ : ℕ → ℝ) (k : ℤ) : evenCov γ (-k) = evenCov γ k := by unfold evenCov; rw [Int.natAbs_neg]

theorem section_entry (γ : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    Paper1Revision27.covarianceSection n (evenCov γ) i j = γ (lagDist i j) := by
  unfold Paper1Revision27.covarianceSection evenCov
  congr 1; unfold lagDist; omega

variable {Γ ρ f₀ : ℝ} {γ : ℕ → ℝ}

theorem refCov_posSemidef (hf : 0 ≤ f₀) (hγ : RefLaw Γ ρ f₀ γ) (n : ℕ) :
    (Paper1Revision27.covarianceSection n (evenCov γ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, section_entry, section_entry]; congr 1; unfold lagDist; omega
  · let y : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0
    have h1 := hγ.floor n y
    have h2 : star x ⬝ᵥ (Paper1Revision27.covarianceSection n (evenCov γ) *ᵥ x) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, γ (lagDist i j)*(y i*y j) := by
      rw [star_trivial, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, γ (lagDist i j)*(y i*y j)) n]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun j => γ (lagDist i j)*(y i*y j)) n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [section_entry]
      simp only [y, i.isLt, j.isLt, dite_true, Fin.eta]; ring
    rw [h2]
    exact (mul_nonneg hf (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h1

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a covariance matrix of the class. -/
theorem toeplitz_norm (hΓ : 0 ≤ Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) (n : ℕ) :
    ‖Paper1Revision27.covarianceSection n (evenCov γ)‖ ≤ 2*Γ/(1-ρ) := by
  have h1ρ : 0 < 1-ρ := by linarith
  set D := 2*Γ/(1-ρ) with hD
  have hD0 : 0 ≤ D := by positivity
  -- row sums
  have hrow (i : Fin n) : ∑ j : Fin n, |γ (lagDist i j)| ≤ D := by
    rw [Fin.sum_univ_eq_sum_range (fun j => |γ (lagDist i j)|) n]
    have h2 : ∑ j ∈ Finset.range n, |γ (lagDist i j)| ≤ ∑ j ∈ Finset.range n, Γ*ρ^(lagDist i j) :=
      Finset.sum_le_sum fun j _ => hγ _
    refine h2.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt i.isLt)]
    have h3 : ∑ j ∈ Finset.range (i.val+1), ρ^(lagDist i j) ≤ 1/(1-ρ) := by
      have e : ∑ j ∈ Finset.range (i.val+1), ρ^(lagDist i j) = ∑ j ∈ Finset.range (i.val+1), ρ^j := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        congr 1; unfold lagDist; omega
      rw [e]; exact geom_range_le hρ0 hρ1 _
    have h4 : ∑ j ∈ Finset.Ico (i.val+1) n, ρ^(lagDist i j) ≤ 1/(1-ρ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (geom_range_le hρ0 hρ1 (n-(i.val+1)))
      exact pow_le_pow_of_le_one hρ0 hρ1.le (by unfold lagDist; omega)
    calc _ ≤ Γ*(1/(1-ρ)+1/(1-ρ)) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hΓ
      _ = D := by rw [hD]; ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ hD0 fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Paper1Revision27.covarianceSection n (evenCov γ)) x‖^2 ≤ (D*‖x‖)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, section_entry]
    have h5 (i : Fin n) : (∑ j : Fin n, γ (lagDist i j)*x j)^2 ≤ D*∑ j : Fin n, |γ (lagDist i j)| * (x j)^2 := by
      have h6 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => Real.sqrt |γ (lagDist i j)|)
        (fun j : Fin n => Real.sqrt |γ (lagDist i j)| * |x j|)
      have e1 : ∑ j : Fin n, Real.sqrt |γ (lagDist i j)| * (Real.sqrt |γ (lagDist i j)| * |x j|) =
          ∑ j : Fin n, |γ (lagDist i j)| * |x j| := Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∑ j : Fin n, (Real.sqrt |γ (lagDist i j)|)^2 = ∑ j : Fin n, |γ (lagDist i j)| :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∑ j : Fin n, (Real.sqrt |γ (lagDist i j)| * |x j|)^2 = ∑ j : Fin n, |γ (lagDist i j)| * (x j)^2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [e1, e2, e3] at h6
      have h7 : (∑ j : Fin n, γ (lagDist i j)*x j)^2 ≤ (∑ j : Fin n, |γ (lagDist i j)| * |x j|)^2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) 2
        exact Finset.sum_congr rfl fun j _ => abs_mul _ _
      exact h7.trans (h6.trans (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ => by positivity)))
    calc _ ≤ ∑ i : Fin n, D*∑ j : Fin n, |γ (lagDist i j)| * (x j)^2 := Finset.sum_le_sum fun i _ => h5 i
      _ = D*∑ j : Fin n, (∑ i : Fin n, |γ (lagDist j i)|)*(x j)^2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show lagDist i.val j.val = lagDist j.val i.val by unfold lagDist; omega]
      _ ≤ D*∑ j : Fin n, D*(x j)^2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)) hD0
      _ = _ := by rw [← Finset.mul_sum]; ring
  exact le_of_sq_le hsq (by positivity)
where
  le_of_sq_le {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := (abs_le.mp (abs_le_of_sq_le_sq h hy)).2

end Toeplitz

section Taps

/-- Average over the `N` records of the response at date `t`; zero beyond the record. -/
noncomputable def tapMean (N T : ℕ) (Y : Fin N × Fin T → ℝ) (t : ℕ) : ℝ :=
  if ht : t < T then (∑ i, Y (i, ⟨t, ht⟩))/N else 0

theorem tapMean_measurable (N T t : ℕ) : Measurable fun Y : Fin N × Fin T → ℝ => tapMean N T Y t := by
  unfold tapMean
  split_ifs
  · fun_prop
  · exact measurable_const

/-- The law of `N` independent records of the response `υ` at dates `t < T`, with independent normal noise of variance
`σ²`. -/
noncomputable def tapLaw (N T : ℕ) (υ : ℕ → ℝ) (σ : ℝ≥0) : Measure (Fin N × Fin T → ℝ) :=
  normalLaw (fun p => υ p.2) fun _ => σ^2

instance (N T : ℕ) (υ : ℕ → ℝ) (σ : ℝ≥0) : IsProbabilityMeasure (tapLaw N T υ σ) := by
  unfold tapLaw; infer_instance

theorem tapMean_error {N T : ℕ} (hN : 0 < N) (υ : ℕ → ℝ) (σ : ℝ≥0) (t : ℕ) (ht : t < T) :
    Integrable (fun Y => tapMean N T Y t-υ t) (tapLaw N T υ σ) ∧
      ∫ Y, |tapMean N T Y t-υ t| ∂(tapLaw N T υ σ) ≤ σ/Real.sqrt N := by
  set Q := tapLaw N T υ σ with hQ
  let ξ : Fin N → (Fin N × Fin T → ℝ) → ℝ := fun i Y => Y (i, ⟨t, ht⟩)-υ t
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hind0 : iIndepFun (fun (p : Fin N × Fin T) (Y : Fin N × Fin T → ℝ) => Y p) Q :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hind : iIndepFun ξ Q := (hind0.precomp (g := fun i : Fin N => (i, (⟨t, ht⟩ : Fin T)))
    fun a b h => (Prod.ext_iff.mp h).1).comp (fun _ z => z-υ t) fun _ => by fun_prop
  have hl (i : Fin N) : Q.map (ξ i) = gaussianReal 0 (σ^2) := by
    have h1 : Q.map (fun Y => Y (i, (⟨t, ht⟩ : Fin T))) = gaussianReal (υ t) (σ^2) :=
      (measurePreserving_eval _ (i, (⟨t, ht⟩ : Fin T))).map_eq
    have h2 : ξ i = (fun z => z-υ t) ∘ fun Y => Y (i, ⟨t, ht⟩) := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_sub_const, sub_self]
  have hm (i : Fin N) : Measurable (ξ i) := by fun_prop
  have hLp (i : Fin N) : MemLp (ξ i) 2 Q := by
    have h1 : MemLp id 2 (Q.map (ξ i)) := by rw [hl i]; exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff (by fun_prop) (hm i).aemeasurable).mp h1
  have hmean (i : Fin N) : ∫ Y, ξ i Y ∂Q = 0 := by
    have h1 : ∫ z, z ∂(Q.map (ξ i)) = ∫ Y, ξ i Y ∂Q := integral_map (hm i).aemeasurable (by fun_prop)
    rw [← h1, hl i, integral_id_gaussianReal]
  have hvar (i : Fin N) : Var[ξ i; Q] = (σ:ℝ)^2 := by
    have h1 : Var[fun z => z; Q.map (ξ i)] = Var[ξ i; Q] := by
      rw [variance_map (by fun_prop) (hm i).aemeasurable]; rfl
    rw [← h1, hl i, variance_fun_id_gaussianReal]; push_cast; rfl
  have hsum : Var[∑ i, ξ i; Q] = N*(σ:ℝ)^2 := by
    rw [IndepFun.variance_sum (fun i _ => hLp i) fun i _ j _ hij => hind.indepFun hij]
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSm : MemLp (∑ i, ξ i) 2 Q := memLp_finsetSum' _ fun i _ => hLp i
  have hS0 : ∫ Y, (∑ i, ξ i) Y ∂Q = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable one_le_two]; simp [hmean]
  have hS2 : ∫ Y, ((∑ i, ξ i) Y)^2 ∂Q = N*(σ:ℝ)^2 := by
    rw [← hsum, variance_of_integral_eq_zero hSm.aestronglyMeasurable.aemeasurable hS0]
  have e (Y : Fin N × Fin T → ℝ) : tapMean N T Y t-υ t = (N:ℝ)⁻¹*(∑ i, ξ i) Y := by
    unfold tapMean
    rw [dite_eq_left ht, Finset.sum_apply]
    simp only [ξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [e]
  refine ⟨(hSm.integrable one_le_two).const_mul _, ?_⟩
  simp only [abs_mul, abs_of_pos (inv_pos.mpr hNr)]
  rw [integral_const_mul]
  have h1 := Paper1Revision95B.abs_le_sqrt hSm
  rw [hS2, Real.sqrt_mul hNr.le, Real.sqrt_sq (NNReal.coe_nonneg σ)] at h1
  have hs : Real.sqrt N*Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  calc (N:ℝ)⁻¹*∫ Y, |(∑ i, ξ i) Y| ∂Q ≤ (N:ℝ)⁻¹*(Real.sqrt N*σ) := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hNr).le
    _ = σ/Real.sqrt N := by
        rw [eq_div_iff hs0.ne', inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff hNr.ne']
        calc Real.sqrt N*σ*Real.sqrt N = σ*(Real.sqrt N*Real.sqrt N) := by ring
          _ = _ := by rw [hs]

/-- The normalized response `1 + ∑_{t ≥ 1} (ȳ_t/κ) z^t` from averages `g`; the value at date zero is known. -/
noncomputable def tapSeries (κ : ℝ) (g : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun t => if t = 0 then 1 else g t/κ

/-- The coefficients `θ_m` from averages `g`: those of `(1 - 1/Ẑ(z))/z - a`. -/
noncomputable def tapTheta (κ a : ℝ) (g : ℕ → ℝ) (m : ℕ) : ℝ := -coeff (m+1) (tapSeries κ g)⁻¹-if m = 0 then a else 0

theorem tapSeries_const (κ : ℝ) (g : ℕ → ℝ) : constantCoeff (tapSeries κ g) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]; unfold tapSeries; rw [coeff_mk]; simp

variable {ι : Type*} [Fintype ι] {Sb rb : ℝ} {w r : ι → ℝ} {a κ : ℝ}

/-- The reciprocal of the true series: `1 - z φ(z)`, and the true coefficients. -/
theorem tapSeries_true (hκ : κ ≠ 0) (w r : ι → ℝ) (a : ℝ) :
    (tapSeries κ (priceResp a κ w r))⁻¹ = 1-X*PowerSeries.mk (Paper1Revision40.passiveAR Finset.univ w r a κ) := by
  set ψ := Paper1Revision86.response Finset.univ w r a κ with hψ
  have hZ : tapSeries κ (priceResp a κ w r) = PowerSeries.mk ψ := by
    ext t
    unfold tapSeries priceResp
    rw [coeff_mk, coeff_mk]
    split_ifs with h0
    · subst h0; exact (Paper1Revision86.response_zero).symm
    · rw [mul_div_cancel_left₀ _ hκ]
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [tapSeries_const]; exact one_ne_zero), hZ]
  ext t
  rcases t with _ | t
  · simp only [coeff_zero_eq_constantCoeff, map_mul, map_sub, constantCoeff_one, constantCoeff_X, zero_mul, sub_zero,
      one_mul]
    rw [← coeff_zero_eq_constantCoeff, coeff_mk]; exact Paper1Revision86.response_zero
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_mk, coeff_mul, coeff_one,
      ite_eq_right (Nat.succ_ne_zero t),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [hψ, Paper1Revision86.response_step, sub_self]

theorem tapTheta_true (hκ : κ ≠ 0) (w r : ι → ℝ) (a : ℝ) (m : ℕ) :
    tapTheta κ a (priceResp a κ w r) m = loopTheta Finset.univ w r κ m := by
  unfold tapTheta
  rw [tapSeries_true hκ, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero m), coeff_succ_X_mul, coeff_mk,
      passiveAR_eq]
  ring

theorem tapInverse_pn (hL : LoopClass Sb rb Finset.univ w r a κ) (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb)
    (hrb1 : rb < 1)
    (M : ℕ) : pn 1 M (tapSeries κ (priceResp a κ w r))⁻¹ ≤ 2 := by
  rw [tapSeries_true hL.κ0.ne']
  obtain ⟨ρ, -, -, hclass⟩ := loop_class hSb0 hSb1 hrb0 hrb1
  obtain ⟨hφ, hbud, -, -⟩ := hclass Finset.univ w r a κ hL
  refine (pn_sub zero_le_one M _ _).trans ?_
  have h1 : pn 1 M (1 : ℝ⟦X⟧) ≤ 1 := by
    unfold pn
    calc _ ≤ ∑ m ∈ Finset.range M, if m = 0 then (1:ℝ) else 0 := Finset.sum_le_sum fun m _ => by
          rw [coeff_one]; split_ifs with h0 <;> simp
      _ ≤ 1 := by rw [Finset.sum_ite_eq' (Finset.range M) 0]; split_ifs <;> norm_num
  have h2 : pn 1 M (X : ℝ⟦X⟧) ≤ 1 := by
    unfold pn
    calc _ ≤ ∑ m ∈ Finset.range M, if m = 1 then (1:ℝ) else 0 := Finset.sum_le_sum fun m _ => by
          rw [coeff_X]; split_ifs with h0 <;> simp
      _ ≤ 1 := by rw [Finset.sum_ite_eq' (Finset.range M) 1]; split_ifs <;> norm_num
  have h3 : pn 1 M (PowerSeries.mk (Paper1Revision40.passiveAR Finset.univ w r a κ)) ≤ 1 := by
    unfold pn
    simp only [coeff_mk, one_pow, mul_one]
    exact (hφ.sum_le_tsum (Finset.range M) fun _ _ => norm_nonneg _).trans (by linarith)
  have h4 := (pn_mul zero_le_one M (X : ℝ⟦X⟧) (PowerSeries.mk (Paper1Revision40.passiveAR Finset.univ w r a κ))).trans
    (mul_le_mul h2 h3 (pn_nonneg zero_le_one M _) zero_le_one)
  linarith

/-- **Linear and quadratic parts of the error of the taps.** `D = Ẑ - Z`, `Q = 1/Z`, and `W` is the absolute sum of `D`
up to order `M`. -/
theorem tap_expansion {Z Z' : ℝ⟦X⟧} (h0 : constantCoeff Z ≠ 0) (h0' : constantCoeff Z' ≠ 0) {M : ℕ}
    (hQ : pn 1 M Z⁻¹ ≤ 2) (hW : pn 1 M (Z'-Z) ≤ 1/4) :
    Z'⁻¹-Z⁻¹ = -(Z⁻¹*Z⁻¹*(Z'-Z))+Z'⁻¹*(Z⁻¹*Z⁻¹)*((Z'-Z)*(Z'-Z)) ∧ pn 1 M (Z⁻¹*Z⁻¹) ≤ 4 ∧
      pn 1 M (Z'⁻¹*(Z⁻¹*Z⁻¹)*((Z'-Z)*(Z'-Z))) ≤ 16*(pn 1 M (Z'-Z))^2 := by
  have e1 : Z*Z⁻¹ = 1 := PowerSeries.mul_inv_cancel Z h0
  have e2 : Z'*Z'⁻¹ = 1 := PowerSeries.mul_inv_cancel Z' h0'
  have i1 : Z'⁻¹ = Z⁻¹-Z'⁻¹*((Z'-Z)*Z⁻¹) := by
    have : Z⁻¹-Z'⁻¹*((Z'-Z)*Z⁻¹) = Z⁻¹-(Z'*Z'⁻¹)*Z⁻¹+Z'⁻¹*(Z*Z⁻¹) := by ring
    rw [this, e1, e2]; ring
  have hp := pn_nonneg zero_le_one M Z'⁻¹
  have hpW := pn_nonneg zero_le_one M (Z'-Z)
  have hpQ := pn_nonneg zero_le_one M Z⁻¹
  have hX : pn 1 M Z'⁻¹ ≤ 4 := by
    have q1 : pn 1 M Z'⁻¹ ≤ pn 1 M Z⁻¹+pn 1 M Z'⁻¹*(pn 1 M (Z'-Z)*pn 1 M Z⁻¹) := by
      conv_lhs => rw [i1]
      refine (pn_sub zero_le_one M _ _).trans (add_le_add le_rfl ((pn_mul zero_le_one M _ _).trans ?_))
      exact mul_le_mul_of_nonneg_left (pn_mul zero_le_one M _ _) hp
    have q2 : pn 1 M (Z'-Z)*pn 1 M Z⁻¹ ≤ 1/2 := by
      calc _ ≤ 1/4*2 := mul_le_mul hW hQ hpQ (by norm_num)
        _ = 1/2 := by norm_num
    have q3 := mul_le_mul_of_nonneg_left q2 hp
    linarith
  have hQQ : pn 1 M (Z⁻¹*Z⁻¹) ≤ 4 := by
    refine (pn_mul zero_le_one M _ _).trans ?_
    nlinarith
  refine ⟨?_, hQQ, ?_⟩
  · have e3 : Z'⁻¹-Z⁻¹ = -(Z'⁻¹*((Z'-Z)*Z⁻¹)) := by
      conv_lhs => rw [i1]
      ring
    rw [e3]
    have e4 : Z'⁻¹*((Z'-Z)*Z⁻¹) = (Z⁻¹-Z'⁻¹*((Z'-Z)*Z⁻¹))*((Z'-Z)*Z⁻¹) := by
      conv_lhs => rw [i1]
    rw [e4]; ring
  · refine (pn_mul zero_le_one M _ _).trans ?_
    have q1 : pn 1 M (Z'⁻¹*(Z⁻¹*Z⁻¹)) ≤ 16 := by
      refine (pn_mul zero_le_one M _ _).trans ?_
      calc _ ≤ 4*4 := mul_le_mul hX hQQ (pn_nonneg zero_le_one M _) (by norm_num)
        _ = 16 := by norm_num
    calc _ ≤ 16*(pn 1 M (Z'-Z)*pn 1 M (Z'-Z)) := mul_le_mul q1 (pn_mul zero_le_one M _ _) (pn_nonneg zero_le_one M _)
          (by norm_num)
      _ = _ := by ring

end Taps

end Paper1Revision95H
