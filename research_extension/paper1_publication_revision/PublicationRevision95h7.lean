import PublicationRevision86
import PublicationRevision95h6

/-!
# Paper 1, Revision 95H, part 7: the estimator is measurable; the orders of its error terms

* `fitted_measurable`, `thetaFit_measurable`: the estimator is a measurable function of the record.
* `passive_numbers`: with `sieve n` lags all error terms are at most `C/√n` for large `n`; no logarithm remains.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision40 Paper1Revision40a Paper1Revision40b Paper1Revision40c Paper1Revision30 Paper1Revision31
    Paper1Revision33 Paper1Revision86

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem coeff_inv_measurable {f : Ω → ℝ⟦X⟧} (hf : ∀ m, Measurable fun ω => coeff m (f ω)) (m : ℕ) :
    Measurable fun ω => coeff m (f ω)⁻¹ := by
  have h0 : Measurable fun ω => constantCoeff (f ω) := by simpa using hf 0
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have e : (fun ω => coeff m (f ω)⁻¹) = fun ω => if m = 0 then (constantCoeff (f ω))⁻¹ else
        -(constantCoeff (f ω))⁻¹*∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          if p.2 < m then coeff p.1 (f ω)*coeff p.2 (f ω)⁻¹ else 0 := funext fun ω => PowerSeries.coeff_inv m _
    rw [e]
    split_ifs with hm
    · exact h0.inv
    · refine (h0.inv.neg).mul (Finset.measurable_fun_sum _ fun p _ => ?_)
      by_cases hp : p.2 < m
      · simp only [hp, ite_true]; exact (hf _).mul (ih _ hp)
      · simp only [hp, ite_false]; exact measurable_const

theorem coeff_mul_measurable {f g : Ω → ℝ⟦X⟧} (hf : ∀ m, Measurable fun ω => coeff m (f ω))
    (hg : ∀ m, Measurable fun ω => coeff m (g ω)) (m : ℕ) : Measurable fun ω => coeff m (f ω*g ω) := by
  simp only [coeff_mul]
  exact Finset.measurable_fun_sum _ fun p _ => (hf _).mul (hg _)

theorem serB_measurable {g : Ω → ℕ → ℝ} (hg : ∀ k, Measurable fun ω => g ω k) (m : ℕ) :
    Measurable fun ω => coeff m (serB (g ω)) := by
  unfold serB; simp only [coeff_mk]; split_ifs
  · exact hg 0
  · exact (hg m).const_mul 2

theorem serC_measurable {g : Ω → ℕ → ℝ} (hg : ∀ k, Measurable fun ω => g ω k) (h m : ℕ) :
    Measurable fun ω => coeff m (serC h (g ω)) := by
  unfold serC; simp only [coeff_mk]
  exact (Finset.measurable_fun_sum _ fun i _ => (hg _).sub (hg _)).const_mul 2

/-- The fitted coefficients are measurable functions of the estimated covariances. -/
theorem fitted_measurable {g : Ω → ℕ → ℝ} (hg : ∀ k, Measurable fun ω => g ω k) (α α' b μ : ℝ) (h m : ℕ) :
    Measurable fun ω => coeff m (fitted α α' b μ h (g ω)) := by
  have hc (c : ℝ) (m : ℕ) : Measurable fun _ : Ω => coeff m (C c : ℝ⟦X⟧) := measurable_const
  unfold fitted
  refine coeff_mul_measurable (fun m => ?_) (fun m => coeff_inv_measurable (fun m => ?_) m) m
  · unfold num; simp only [map_add]
    exact (coeff_mul_measurable (hc α) (serC_measurable hg h) m).add
        (coeff_mul_measurable (hc α') (serC_measurable hg 1) m)
  · unfold den; simp only [map_add]
    exact (coeff_mul_measurable (hc b) (serB_measurable hg) m).add (coeff_mul_measurable (hc μ)
      (coeff_mul_measurable (f := fun _ => 1-X) (fun _ => measurable_const) (serC_measurable hg h)) m)

/-- The least-squares coefficients are measurable functions of the record. -/
theorem thetaFit_measurable (n l : ℕ) (hl : 0 < l) (a : ℝ) (j : Fin l) :
    Measurable fun y : Fin n → ℝ => passiveThetaFit n l hl a y j := by
  have hG : Measurable fun y : Fin n → ℝ => olsGram n l y :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => windowProduct_measurable n l _ _
  have hinv (i j : Fin l) : Measurable fun y : Fin n → ℝ => (olsGram n l y)⁻¹ i j := by
    have h1 : Measurable fun y : Fin n → ℝ => (olsGram n l y).det :=
      (Continuous.matrix_det continuous_id).measurable.comp hG
    have h2 : Measurable fun y : Fin n → ℝ => (olsGram n l y).adjugate i j :=
      ((continuous_apply_apply i j).comp (Continuous.matrix_adjugate continuous_id)).measurable.comp hG
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact h1.inv.mul h2
  unfold passiveThetaFit
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine Finset.measurable_fun_sum _ fun i _ => (hinv _ _).mul ?_
  simp only [olsTarget, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact (windowProduct_measurable n l _ _).sub ((windowProduct_measurable n l _ _).const_mul a)

end Measurability

section Numbers

set_option maxHeartbeats 2000000 in
/-- **The orders of all terms.** `l = sieve n` lags, `T = n - l` rows. -/
theorem passive_numbers {A m β Sb rb K Γ ρ : ℝ} (hA : 0 ≤ A) (hm : 0 < m) (hβ : 0 < β) (hSb : 0 ≤ Sb) (hrb0 : 0 ≤ rb)
    (hrb1 : rb < 1) (hK : 0 ≤ K) (hΓ : 0 ≤ Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ τ, 0 ≤ τ → τ ≤ Sb*rb^(sieve n)/(1-rb) →
      let l := sieve n
      let T : ℝ := ((n-l : ℕ) : ℝ)
      let e := Real.sqrt (2*K^2/T)+Γ*ρ^l
      let E := fitRadius m β τ (n-l) l
      128*(l:ℝ)^2/(m^4*β) ≤ T ∧ A*(l*e/β) ≤ 1 ∧
      4*A/m^2*(Real.sqrt (8/(T*β))+Real.sqrt l*τ+Real.sqrt (2*(l:ℝ)^2/(T*β))*E)+Sb*(A*(e/β))+A*(l*e/β)*E+A*(Sb*rb^l) ≤
        C*(Real.sqrt n)⁻¹ := by
  have h1r : 0 < 1-rb := by linarith
  obtain ⟨c1, hc1, hg1⟩ := geom_poly hrb0 hrb1 6
  obtain ⟨c2, hc2, hg2⟩ := geom_poly hρ0 hρ1 6
  set Ct := Sb*c1/(1-rb) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  set sb := Real.sqrt β with hsb
  have hsb0 : 0 < sb := Real.sqrt_pos.mpr hβ
  set CE := 8/m^2*(4/sb+Ct) with hCE
  have hCE0 : 0 ≤ CE := by positivity
  set Ce := 2*K+Γ*c2 with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  -- thresholds
  obtain ⟨n₁, hn₁⟩ := sieve_large (⌈32*(16/(m^2*sb)+A*Ce/β)⌉₊+1)
  set C := 4*A/m^2*(4/sb+Ct+64*CE/sb)+Sb*A*Ce/β+32*A*Ce*CE/β+A*Sb*c1 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C+1, by positivity, max n₁ 2, le_max_right _ _, fun n hn τ hτ0 hτ1 => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hl1, hln, hTn, hu1, hu2⟩ := sieve_facts hn2
  intro l T e E
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x := (Real.sqrt n)⁻¹ with hx
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hx0 : 0 < x := inv_pos.mpr hsn
  have hx2 : x^2 = (n:ℝ)⁻¹ := by rw [hx, inv_pow, Real.sq_sqrt hn0.le]
  set u : ℝ := (l:ℝ)+1 with hu
  have hl0 : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hu0 : 1 ≤ u := by rw [hu]; linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hTn
  have hlu : (l:ℝ) ≤ u := by rw [hu]; linarith
  have hsl : Real.sqrt l ≤ u := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hlu.trans (le_self_pow₀ hu0 two_ne_zero)
  -- `1/u^5 ≤ x` and `u^5 x ≤ 32`
  have hux : u^5*x ≤ 32 := by
    rw [hx, ← div_eq_mul_inv, div_le_iff₀ hsn]; exact hu2
  have hxu : 1 ≤ u^5*x := by
    rw [hx, ← div_eq_mul_inv, le_div_iff₀ hsn, one_mul]; exact hu1
  have hgeo {q c : ℝ} (hq : 0 ≤ q) (hc : ∀ l : ℕ, q^l*((l:ℝ)+1)^6 ≤ c) : q^l*u ≤ c*x := by
    have h1 := hc l
    have h2 : q^l*u ≤ q^l*u*(u^5*x) := le_mul_of_one_le_right (by positivity) hxu
    calc _ ≤ q^l*u*(u^5*x) := h2
      _ = q^l*u^6*x := by ring
      _ ≤ c*x := mul_le_mul_of_nonneg_right h1 hx0.le
  have g1 := hgeo hrb0 hg1
  have g2 := hgeo hρ0 hg2
  have hτu : u*τ ≤ Ct*x := by
    calc u*τ ≤ u*(Sb*rb^l/(1-rb)) := mul_le_mul_of_nonneg_left hτ1 (by linarith)
      _ = Sb/(1-rb)*(rb^l*u) := by ring
      _ ≤ Sb/(1-rb)*(c1*x) := mul_le_mul_of_nonneg_left g1 (by positivity)
      _ = _ := by rw [hCt]; ring
  have hτx : τ ≤ Ct*x := (le_mul_of_one_le_left hτ0 hu0).trans hτu
  -- square roots
  have hroot {c d : ℝ} (hd : 0 ≤ d) (hcd : 2*c ≤ d^2) (hc : 0 ≤ c) : Real.sqrt (c/T) ≤ d*x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hx2, div_le_iff₀ hT0]
    calc c ≤ d^2/2 := by linarith
      _ = d^2*(n:ℝ)⁻¹*(n/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hTn (by positivity)
  have r1 : Real.sqrt (8/(T*β)) ≤ 4/sb*x := by
    rw [show 8/(T*β) = (8/β)/T by field_simp]
    refine hroot (by positivity) ?_ (by positivity)
    rw [div_pow, hsb, Real.sq_sqrt hβ.le]; exact le_of_eq (by ring)
  have r2 : Real.sqrt (2*(l:ℝ)^2/(T*β)) ≤ 2*u/sb*x := by
    rw [show 2*(l:ℝ)^2/(T*β) = (2*(l:ℝ)^2/β)/T by field_simp]
    refine hroot (by positivity) ?_ (by positivity)
    rw [div_pow, hsb, Real.sq_sqrt hβ.le, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hβ.le
    have h3 : (l:ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) hlu 2
    calc 2*(2*(l:ℝ)^2) ≤ 2*(2*u^2) := by linarith
      _ = (2*u)^2 := by ring
  have r3 : Real.sqrt (2*K^2/T) ≤ 2*K*x := hroot (by positivity) (le_of_eq (by ring)) (by positivity)
  have he : e ≤ Ce*x := by
    have h1 : ρ^l ≤ c2*x := (le_mul_of_one_le_right (by positivity) hu0).trans g2
    have h2 := mul_le_mul_of_nonneg_left h1 hΓ
    calc e ≤ 2*K*x+Γ*(c2*x) := add_le_add r3 h2
      _ = _ := by rw [hCe]; ring
  have he0 : 0 ≤ e := by positivity
  have hE0 : 0 ≤ E := by simp only [E, fitRadius]; positivity
  have r4 : 2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) ≤ 1/m^2*(4/sb*x) := by
    have h1 : Real.sqrt (8/(T*β)) = 2*Real.sqrt 2/Real.sqrt (T*β) := by
      rw [Real.sqrt_div' _ (by positivity), show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    calc _ = 1/m^2*(2*Real.sqrt 2/Real.sqrt (T*β)) := by field_simp
      _ ≤ _ := by rw [← h1]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
  have hE : E ≤ CE*(u*x) := by
    have h1 : 2*Real.sqrt 2/(m^2*Real.sqrt (T*β))+τ/m^2 ≤ 1/m^2*(4/sb+Ct)*x := by
      have h2 : τ/m^2 ≤ Ct*x/m^2 := div_le_div_of_nonneg_right hτx (by positivity)
      calc _ ≤ 1/m^2*(4/sb*x)+Ct*x/m^2 := add_le_add r4 h2
        _ = _ := by ring
    calc E ≤ 8*u*(1/m^2*(4/sb+Ct)*x) := by
          simp only [E, fitRadius]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsl (by norm_num)) h1 (by positivity) (by positivity)
      _ = _ := by rw [hCE]; ring
  have hu2x : u^2*x ≤ 32 := by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu0 (by norm_num)) hx0.le) hux
  -- smallness
  have hsmall : u*x ≤ 32/u := by
    rw [le_div_iff₀ (by linarith)]; calc u*x*u = u^2*x := by ring
      _ ≤ 32 := hu2x
  have hbig : 32*(16/(m^2*sb)+A*Ce/β) ≤ u := by
    have h1 := hn₁ n ((le_max_left _ _).trans hn)
    have h2 : (⌈32*(16/(m^2*sb)+A*Ce/β)⌉₊:ℝ)+1 ≤ l := by exact_mod_cast h1
    linarith [Nat.le_ceil (32*(16/(m^2*sb)+A*Ce/β))]
  have hsm2 : u*x*(16/(m^2*sb)+A*Ce/β) ≤ 1 := by
    have h0 : 0 ≤ 16/(m^2*sb)+A*Ce/β := by positivity
    calc _ ≤ 32/u*(16/(m^2*sb)+A*Ce/β) := mul_le_mul_of_nonneg_right hsmall h0
      _ = 32*(16/(m^2*sb)+A*Ce/β)/u := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr hbig
  have hp1 : 0 ≤ u*x*(16/(m^2*sb)) := by positivity
  have hp2 : 0 ≤ u*x*(A*Ce/β) := by positivity
  have hs1 : u*x*(16/(m^2*sb)) ≤ 1 := by rw [mul_add] at hsm2; linarith
  have hs2 : u*x*(A*Ce/β) ≤ 1 := by rw [mul_add] at hsm2; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (u*x*(16/(m^2*sb)))^2 ≤ 1 := pow_le_one₀ hp1 hs1
    have h2 : (u*x*(16/(m^2*sb)))^2 = 256*u^2/(n*(m^4*β)) := by
      rw [mul_pow, mul_pow, hx2, div_pow, mul_pow, hsb, Real.sq_sqrt hβ.le]; field_simp; ring
    rw [h2, div_le_one (by positivity)] at h1
    have h3 : (l:ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) hlu 2
    have h4 : (n:ℝ)/2*(m^4*β) ≤ T*(m^4*β) := mul_le_mul_of_nonneg_right hTn (by positivity)
    linarith
  · calc A*(l*e/β) ≤ A*(u*(Ce*x)/β) := by gcongr
      _ = u*x*(A*Ce/β) := by ring
      _ ≤ 1 := hs2
  · have t1 : Real.sqrt l*τ ≤ Ct*x := (mul_le_mul_of_nonneg_right hsl hτ0).trans hτu
    have t2 : Real.sqrt (2*(l:ℝ)^2/(T*β))*E ≤ 64*CE/sb*x := by
      calc _ ≤ 2*u/sb*x*(CE*(u*x)) := mul_le_mul r2 hE hE0 (by positivity)
        _ = 2*CE/sb*x*(u^2*x) := by ring
        _ ≤ 2*CE/sb*x*32 := mul_le_mul_of_nonneg_left hu2x (by positivity)
        _ = _ := by ring
    have t3 : A*(l*e/β)*E ≤ 32*A*Ce*CE/β*x := by
      calc _ ≤ A*(u*(Ce*x)/β)*(CE*(u*x)) := mul_le_mul (by gcongr) hE hE0 (by positivity)
        _ = A*Ce*CE/β*x*(u^2*x) := by ring
        _ ≤ A*Ce*CE/β*x*32 := mul_le_mul_of_nonneg_left hu2x (by positivity)
        _ = _ := by ring
    have t4 : Sb*(A*(e/β)) ≤ Sb*A*Ce/β*x := by
      calc _ ≤ Sb*(A*(Ce*x/β)) := by gcongr
        _ = _ := by ring
    have t5 : A*(Sb*rb^l) ≤ A*Sb*c1*x := by
      have h1 : rb^l ≤ c1*x := (le_mul_of_one_le_right (by positivity) hu0).trans g1
      calc _ ≤ A*(Sb*(c1*x)) := by gcongr
        _ = _ := by ring
    have t6 : 4*A/m^2*(Real.sqrt (8/(T*β))+Real.sqrt l*τ+Real.sqrt (2*(l:ℝ)^2/(T*β))*E) ≤
        4*A/m^2*(4/sb*x+Ct*x+64*CE/sb*x) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add r1 t1) t2) (by positivity)
    calc _ ≤ 4*A/m^2*(4/sb*x+Ct*x+64*CE/sb*x)+Sb*A*Ce/β*x+32*A*Ce*CE/β*x+A*Sb*c1*x :=
          add_le_add (add_le_add (add_le_add t6 t4) t3) t5
      _ = C*x := by rw [hC]; ring
      _ ≤ (C+1)*x := mul_le_mul_of_nonneg_right (by linarith) hx0.le

end Numbers

end Paper1Revision95H
