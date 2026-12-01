import PublicationRevision37f

/-!
# Paper 1, Revision 37h: the sharp logarithmic power

Revisions 37e–37g prove the rate `(log T)^(11/2) T^(-h(D_θ)/2)`, half a logarithmic power above the
paper's `(log T)^5`, because Revision 34's price-record tap radius is `(log T)^(7/2) T^(-1/2)`. This
file supplies what the exact power needs.

* `sharp_logarithmic_tap_bound`, `uniform_price_record_tap_event_sharp`: the tap radius is
  `J (log T)^(3+ε) T^(-1/2)` for every `ε ∈ (0, 1/2]`, since the confidence level `log(2d/β)` of the
  lag events is `O(log log T)`. This matches the paper's `(log T)^3 {log(log T/β)/T}^(1/2)` up to
  `(log T)^ε`.
* `rate_comparisons_sharp`, `rate_log_bound_sharp`, `G_rate_bound_sharp`,
  `numeric_eventually_sharp`: the scalar lemmas of Revisions 37e–37f at a general noise exponent
  `κ` with `0 ≤ κ ≤ 9/2` and `κ h ≤ 3`, with final rate `(log n)^5 n^(-h/2)`.
-/

open Set Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Paper1Revision37

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34

/-- Comparisons of the rate functions at a general noise exponent `κ`, for `log n ≥ 1`,
`h ∈ [0, 1]`, `0 ≤ κ ≤ 9/2` and `κ h ≤ 3`. -/
theorem rate_comparisons_sharp (n : ℕ) (κ h : ℝ) (hL : 1 ≤ Real.log n) (hh : h ∈ Icc (0:ℝ) 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 9/2) (hκh : κ*h ≤ 3) :
    (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^κ * (n:ℝ)^(-(1/2):ℝ) ∧
    Real.log n^κ * (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^(5:ℝ) * (n:ℝ)^(-h/2) ∧
    Real.log n^(κ+1/2) * (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^(5:ℝ) * (n:ℝ)^(-h/2) ∧
    (n:ℝ)⁻¹ ≤ Real.log n^(5:ℝ) * (n:ℝ)^(-h/2) ∧
    (Real.log n^κ * (n:ℝ)^(-(1/2):ℝ))^h * Real.log n^2 ≤
      Real.log n^(5:ℝ) * (n:ℝ)^(-h/2) := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  set L := Real.log n
  have hLp (p q : ℝ) (hpq : p ≤ q) : L^p ≤ L^q := Real.rpow_le_rpow_of_exponent_le hL hpq
  have hnp (p q : ℝ) (hpq : p ≤ q) : (n:ℝ)^p ≤ (n:ℝ)^q :=
    Real.rpow_le_rpow_of_exponent_le hn1.le hpq
  have hL1 (p : ℝ) (hp : 0 ≤ p) : 1 ≤ L^p := Real.one_le_rpow hL hp
  have hpos1 : 0 < (n:ℝ)^(-(1/2):ℝ) := Real.rpow_pos_of_pos hn0 _
  have hpos2 : 0 < (n:ℝ)^(-h/2) := Real.rpow_pos_of_pos hn0 _
  have hn12 : (n:ℝ)^(-(1/2):ℝ) ≤ (n:ℝ)^(-h/2) := hnp _ _ (by linarith [hh.2])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_left hpos1.le (hL1 _ hκ0)
  · exact mul_le_mul (hLp _ _ (by linarith)) hn12 hpos1.le (by positivity)
  · exact mul_le_mul (hLp _ _ (by linarith)) hn12 hpos1.le (by positivity)
  · have h1 : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-h/2) := by
      rw [← Real.rpow_neg_one]; exact hnp _ _ (by linarith [hh.2])
    exact h1.trans (le_mul_of_one_le_left hpos2.le (hL1 _ (by norm_num)))
  · rw [Real.mul_rpow (by positivity) hpos1.le, ← Real.rpow_mul hL0.le, ← Real.rpow_mul hn0.le]
    have e1 : -(1/2:ℝ)*h = -h/2 := by ring
    rw [e1]
    have e2 : L^(κ*h) * (n:ℝ)^(-h/2) * L^2 = L^(κ*h+2) * (n:ℝ)^(-h/2) := by
      rw [Real.rpow_add hL0, Real.rpow_two]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (hLp _ _ (by linarith)) hpos2.le

/-- The logarithmic factor of Lemma B at the noise level `Cδ (log n)^κ n^(-1/2)`. -/
theorem rate_log_bound_sharp (n : ℕ) (W Cδ κ : ℝ) (hW : 0 < W) (hC : 0 < Cδ)
    (hL : 1 ≤ Real.log n) (hκ0 : 0 ≤ κ) :
    Real.log (W/(Cδ*(Real.log n^κ * (n:ℝ)^(-(1/2):ℝ)))) ≤
      (|Real.log W| + |Real.log Cδ| + 1) * Real.log n := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  have hu : 0 < Real.log n^κ * (n:ℝ)^(-(1/2):ℝ) := by positivity
  rw [Real.log_div hW.ne' (by positivity), Real.log_mul hC.ne' hu.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hL0, Real.log_rpow hn0]
  have hlogL : 0 ≤ κ * Real.log (Real.log n) := mul_nonneg hκ0 (Real.log_nonneg hL)
  have h1 := le_abs_self (Real.log W)
  have h2 := neg_abs_le (Real.log Cδ)
  have h3 : |Real.log W| ≤ |Real.log W| * Real.log n := le_mul_of_one_le_right (abs_nonneg _) hL
  have h4 : |Real.log Cδ| ≤ |Real.log Cδ| * Real.log n := le_mul_of_one_le_right (abs_nonneg _) hL
  nlinarith

/-- The plug-in error bound in terms of the rate function `(log n)^5 n^(-h/2)`. -/
theorem G_rate_bound_sharp (n : ℕ) (KB W Cδ Cℓ Λ κ h : ℝ) (hKB : 0 ≤ KB) (hW : 0 < W)
    (hC : 0 < Cδ) (hL : 1 ≤ Real.log n) (hh : h ∈ Icc (0:ℝ) 1) (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ Cℓ * Real.log n) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 9/2) (hκh : κ*h ≤ 3) :
    Real.exp 1 * KB * W * (Cδ*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))/W)^h * Λ^2 ≤
      (Real.exp 1 * KB * W * max 1 (Cδ/W) * Cℓ^2) * (Real.log n^(5:ℝ)*(n:ℝ)^(-h/2)) := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  have hu : 0 < Real.log n^κ*(n:ℝ)^(-(1/2):ℝ) := by positivity
  have hr := (rate_comparisons_sharp n κ h hL hh hκ0 hκ1 hκh).2.2.2.2
  have e1 : (Cδ*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))/W)^h =
      (Cδ/W)^h * (Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))^h := by
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) hu.le]
  have h2 : (Cδ/W)^h ≤ max 1 (Cδ/W) := rpow_le_max_one _ _ (by positivity) hh
  have h3 : Λ^2 ≤ (Cℓ * Real.log n)^2 := pow_le_pow_left₀ hΛ0 hΛ 2
  rw [e1]
  have hE : 0 ≤ Real.exp 1 * KB * W := by positivity
  have huh : 0 ≤ (Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))^h := by positivity
  calc Real.exp 1 * KB * W * ((Cδ/W)^h * (Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))^h) * Λ^2
      ≤ Real.exp 1 * KB * W * (max 1 (Cδ/W) * (Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))^h) *
          (Cℓ * Real.log n)^2 := by gcongr
    _ = (Real.exp 1 * KB * W * max 1 (Cδ/W) * Cℓ^2) *
          ((Real.log n^κ*(n:ℝ)^(-(1/2):ℝ))^h * Real.log n^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- Eventually in `n`, the noise level `(log n)^κ n^(-1/2)` is small enough for every numeric side
condition of the adaptive estimator (abstract scalar form). -/
theorem numeric_eventually_sharp (κ E₀ Cδ Wω CG Cσ C1 Cx K ν Z Lip Cℓ M r₀ δ₁ hmin : ℝ)
    (hE₀ : 0 < E₀) (hCδ : 0 < Cδ) (hWω : 0 < Wω) (hCG : 0 ≤ CG) (hCσ : 0 ≤ Cσ) (hC1 : 0 ≤ C1)
    (hCx : 0 ≤ Cx) (hK : 0 ≤ K) (hν : 0 < ν) (hZ : 0 ≤ Z) (hLip : 0 ≤ Lip) (hCℓ : 0 < Cℓ)
    (hM : 0 < M) (hr₀ : 0 < r₀) (hδ₁ : 0 < δ₁) (hmin0 : 0 < hmin) :
    ∀ᶠ n : ℕ in atTop, ∀ e δ Λ Gmax sG ρ₁ x s1 : ℝ,
      e = E₀*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ)) →
      δ = Cδ*(Real.log n^κ*(n:ℝ)^(-(1/2):ℝ)) →
      Λ ≤ Cℓ*Real.log n →
      Gmax ≤ CG*(Real.log n^(5:ℝ)*(n:ℝ)^(-(hmin/2))) →
      0 ≤ sG → (e ≤ 1 → sG ≤ Cσ*(e+Gmax)) → ρ₁ = 2*(K*sG)/ν + Z/(n:ℝ) →
      x ≤ Cx*(Real.log n^(κ+1/2)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) →
      (e ≤ 1 → s1 ≤ C1*(e+x)) →
      e ≤ 1 ∧ δ ≤ Wω/2 ∧ sG ≤ M/2 ∧ ρ₁ ≤ r₀ ∧ ρ₁ ≤ δ₁ ∧ Lip*ρ₁*Λ ≤ 1 ∧ x ≤ 1 ∧ s1 ≤ M/2 := by
  set cN := Cσ*(E₀+CG) with hcN
  have hcN0 : 0 ≤ cN := by positivity
  set Cρ := 2*K*cN/ν + Z with hCρ
  have hCρ0 : 0 ≤ Cρ := by positivity
  set c1 := C1*(E₀+2*Cx) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  set ε₀ := min (min (min (Wω/(2*Cδ)) (1/E₀)) (min ((M/2)/(cN+1)) (min r₀ δ₁/(Cρ+1))))
    (min (1/(Lip*Cℓ*Cρ+1)) (min (1/(2*Cx+1)) ((M/2)/(c1+1)))) with hε₀_def
  have hε₀ : 0 < ε₀ := by
    have : 0 < min r₀ δ₁ := lt_min hr₀ hδ₁
    simp only [hε₀_def]
    refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hε₀a : ε₀ ≤ Wω/(2*Cδ) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₀b : ε₀ ≤ 1/E₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₀c : ε₀ ≤ (M/2)/(cN+1) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀d : ε₀ ≤ min r₀ δ₁/(Cρ+1) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₀e : ε₀ ≤ 1/(Lip*Cℓ*Cρ+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀f : ε₀ ≤ 1/(2*Cx+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀g : ε₀ ≤ (M/2)/(c1+1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog,
    (tendsto_logpow κ (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow (κ+1) (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow (κ+1/2) (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 5 (hmin/2) (by positivity)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 6 (hmin/2) (by positivity)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 1 1 one_pos).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 0 1 one_pos).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 0 (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀)]
    with n hL h1 h2 h3 h4 h5 h6 h7 h8
  intro e δ Λ Gmax sG ρ₁ x s1 he hδ hΛ hG hsG0 hsG hρ₁ hx hs1
  have hL0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) (hc.trans zero_le_one)
    linarith
  set u := Real.log n^κ*(n:ℝ)^(-(1/2):ℝ) with hu
  rw [Real.rpow_zero, one_mul] at h7 h8
  rw [Real.rpow_one, Real.rpow_neg_one] at h6
  rw [Real.rpow_neg_one] at h7
  have hmulL : ∀ k p : ℝ, Real.log n * (Real.log n^k*(n:ℝ)^p) = Real.log n^(k+1)*(n:ℝ)^p := by
    intro k p; rw [Real.rpow_add_one hL0.ne']; ring
  have he1 : e ≤ 1 := by
    rw [he]
    have := mul_le_mul_of_nonneg_left (h1.trans hε₀b) hE₀.le
    rwa [mul_one_div_cancel hE₀.ne'] at this
  have heε : e ≤ E₀*ε₀ := by rw [he]; exact mul_le_mul_of_nonneg_left h1 hE₀.le
  have hGε : Gmax ≤ CG*ε₀ := hG.trans (mul_le_mul_of_nonneg_left h4 hCG)
  have hsGle := hsG he1
  have hsGε : sG ≤ cN*ε₀ := by
    calc sG ≤ Cσ*(e+Gmax) := hsGle
      _ ≤ Cσ*(E₀*ε₀+CG*ε₀) := mul_le_mul_of_nonneg_left (add_le_add heε hGε) hCσ
      _ = cN*ε₀ := by rw [hcN]; ring
  have hsGM : sG ≤ M/2 := hsGε.trans (mul_le_of_le_div_succ cN (M/2) ε₀ hcN0 hε₀.le hε₀c)
  have hZn : Z/(n:ℝ) ≤ Z*ε₀ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h7 hZ
  have hρε : ρ₁ ≤ Cρ*ε₀ := by
    have h : 2*(K*sG)/ν ≤ 2*K*cN/ν*ε₀ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hν.le
      have := mul_le_mul_of_nonneg_left hsGε (by positivity : 0 ≤ 2*K)
      linarith
    rw [hρ₁, hCρ, add_mul]; exact add_le_add h hZn
  have hρmin : ρ₁ ≤ min r₀ δ₁ :=
    hρε.trans (mul_le_of_le_div_succ Cρ (min r₀ δ₁) ε₀ hCρ0 hε₀.le hε₀d)
  have hρ0 : 0 ≤ ρ₁ := by rw [hρ₁]; positivity
  have heL : e*Real.log n ≤ E₀*ε₀ := by
    have : e*Real.log n = E₀*(Real.log n^(κ+1)*(n:ℝ)^(-(1/2):ℝ)) := by
      rw [he, hu, mul_assoc, mul_comm _ (Real.log n), hmulL]
    rw [this]; exact mul_le_mul_of_nonneg_left h2 hE₀.le
  have hGL : Gmax*Real.log n ≤ CG*ε₀ := by
    have h := mul_le_mul_of_nonneg_right hG hL0.le
    have e1 : CG*(Real.log n^(5:ℝ)*(n:ℝ)^(-(hmin/2)))*Real.log n =
        CG*(Real.log n^(6:ℝ)*(n:ℝ)^(-(hmin/2))) := by
      rw [mul_assoc, mul_comm _ (Real.log n), hmulL]; norm_num
    rw [e1] at h
    exact h.trans (mul_le_mul_of_nonneg_left h5 hCG)
  have hsGL : sG*Real.log n ≤ cN*ε₀ := by
    calc sG*Real.log n ≤ Cσ*(e+Gmax)*Real.log n := mul_le_mul_of_nonneg_right hsGle hL0.le
      _ = Cσ*(e*Real.log n + Gmax*Real.log n) := by ring
      _ ≤ Cσ*(E₀*ε₀+CG*ε₀) := mul_le_mul_of_nonneg_left (add_le_add heL hGL) hCσ
      _ = cN*ε₀ := by rw [hcN]; ring
  have hZL : Z/(n:ℝ)*Real.log n ≤ Z*ε₀ := by
    have : Z/(n:ℝ)*Real.log n = Z*(Real.log n*(n:ℝ)⁻¹) := by rw [div_eq_mul_inv]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h6 hZ
  have hρL : ρ₁*Real.log n ≤ Cρ*ε₀ := by
    have h : 2*(K*sG)/ν*Real.log n ≤ 2*K*cN/ν*ε₀ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hν.le
      have := mul_le_mul_of_nonneg_left hsGL (by positivity : 0 ≤ 2*K)
      linarith
    rw [hρ₁, hCρ, add_mul, add_mul]; exact add_le_add h hZL
  have hρΛ : Lip*ρ₁*Λ ≤ 1 := by
    have h1' : ρ₁*Λ ≤ Cℓ*(Cρ*ε₀) := by
      calc ρ₁*Λ ≤ ρ₁*(Cℓ*Real.log n) := mul_le_mul_of_nonneg_left hΛ hρ0
        _ = Cℓ*(ρ₁*Real.log n) := by ring
        _ ≤ Cℓ*(Cρ*ε₀) := mul_le_mul_of_nonneg_left hρL hCℓ.le
    have h2' : (Lip*Cℓ*Cρ)*ε₀ ≤ 1 :=
      mul_le_of_le_div_succ (Lip*Cℓ*Cρ) 1 ε₀ (by positivity) hε₀.le hε₀e
    calc Lip*ρ₁*Λ = Lip*(ρ₁*Λ) := by ring
      _ ≤ Lip*(Cℓ*(Cρ*ε₀)) := mul_le_mul_of_nonneg_left h1' hLip
      _ = (Lip*Cℓ*Cρ)*ε₀ := by ring
      _ ≤ 1 := h2'
  have hxε : x ≤ (2*Cx)*ε₀ := by
    calc x ≤ Cx*(Real.log n^(κ+1/2)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) := hx
      _ ≤ Cx*(ε₀+ε₀) := mul_le_mul_of_nonneg_left (add_le_add h3 h8) hCx
      _ = _ := by ring
  have hx1 : x ≤ 1 := hxε.trans (mul_le_of_le_div_succ (2*Cx) 1 ε₀ (by positivity) hε₀.le hε₀f)
  have hs1ε : s1 ≤ c1*ε₀ := by
    calc s1 ≤ C1*(e+x) := hs1 he1
      _ ≤ C1*(E₀*ε₀ + (2*Cx)*ε₀) := mul_le_mul_of_nonneg_left (add_le_add heε hxε) hC1
      _ = c1*ε₀ := by rw [hc1]; ring
  refine ⟨he1, ?_, hsGM, hρmin.trans (min_le_left _ _), hρmin.trans (min_le_right _ _), hρΛ, hx1,
    hs1ε.trans (mul_le_of_le_div_succ c1 (M/2) ε₀ hc10 hε₀.le hε₀g)⟩
  rw [hδ]
  have := mul_le_mul_of_nonneg_left (h1.trans hε₀a) hCδ.le
  rwa [show Cδ*(Wω/(2*Cδ)) = Wω/2 by field_simp] at this

/-- Eventually `log (c · log n) ≤ (log n)^r` for every `r > 0`. -/
theorem eventually_loglog_le (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.log (c * Real.log n) ≤ Real.log n ^ r := by
  have hLt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, 2*|Real.log c| ≤ Real.log n ^ r :=
    ((tendsto_rpow_atTop hr).comp hLt).eventually_ge_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, ‖Real.log (Real.log n)‖ ≤ 1/2 * ‖Real.log n ^ r‖ :=
    hLt.eventually ((isLittleO_log_rpow_atTop hr).bound (by norm_num))
  filter_upwards [h1, h2, hLt.eventually_ge_atTop 1] with n h1 h2 hL
  have hL0 : 0 < Real.log n := by linarith
  rw [Real.log_mul hc.ne' hL0.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le r)] at h2
  have := le_abs_self (Real.log c)
  have := le_abs_self (Real.log (Real.log n))
  linarith

/-- Tap radius at the logarithmic depths with the sharp logarithmic power: for every `ε ∈ (0, 1/2]`
the Yule–Walker tap radius of Revisions 33–34 is at most `J (log n)^(3+ε) n^(-1/2)`. Revision 34
proves `(log n)^(7/2)`; the improvement uses `log(2d/β) = O(log log n)`. -/
theorem sharp_logarithmic_tap_bound (b ρ β C K A σ ε : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ J, 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      let l := fitOrder b n
      let d := inversionDepth b ρ n
      let x := Real.log (2*(d:ℝ)/β)
      let η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x
      let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
      let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
        Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
      0 < l ∧ l ≤ d ∧ d < n ∧ 0 < x ∧ 0 ≤ e ∧ (l:ℝ)*e ≤ σ/8 ∧
      tap ≤ J*Real.log n^(3+ε)*(n:ℝ)^(-(1/2):ℝ) := by
  obtain ⟨D,hD,hdepth⟩ := eventual_log_depth_bounds b ρ β hb hb1 hρ hρ1 hβ hβ1
  let V := 12*K*D^2+C*(2*D+1)
  let W := Real.sqrt (A^2/(1-b^2))
  let U := A*C/(1-b)
  let J := (Real.sqrt D*V+D*V*W+Real.sqrt D*U)/(σ/8)+1
  have h1b : 0 < 1 - b := by linarith
  have hV : 0 ≤ V := by positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU : 0 ≤ U := by positivity
  have hJ : 0 < J := by positivity
  refine ⟨J,hJ,?_⟩
  have hlim := (tendsto_logpow (3+ε) (1/2) (by norm_num)).const_mul (D*V)
  rw [mul_zero] at hlim
  have hroom := hlim.eventually (gt_mem_nhds (show (0:ℝ) < σ/8 by positivity))
  have hxsmall := eventually_loglog_le (2*D/β) (2*ε) (by positivity) (by positivity)
  filter_upwards [hdepth,hroom,hxsmall,eventually_gt_atTop (1:ℕ)] with n hd hevent hxs hn
  dsimp only at hd ⊢
  rcases hd with ⟨hL,hl,hld,hdn,hdlog,hdhalf,⟨hx,_⟩,hbl,hρd⟩
  set l := fitOrder b n with hl_def
  set d := inversionDepth b ρ n with hd_def
  set x := Real.log (2*(d:ℝ)/β) with hx_def
  set L := Real.log n with hL_def
  set I := (n:ℝ)^(-(1/2):ℝ) with hI_def
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hL0 : 0 < L := by linarith
  have hI : 0 ≤ I := Real.rpow_nonneg hn0.le _
  have hsqrtN : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hIeq : (Real.sqrt n)⁻¹ = I := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
  have hd0 : 0 < ((n-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdn
  have hdpos : (0:ℝ) < d := by exact_mod_cast hl.trans_le hld
  have hLp (p q : ℝ) (hpq : p ≤ q) : L^p ≤ L^q := Real.rpow_le_rpow_of_exponent_le hL hpq
  have hLe0 : 0 < L^ε := Real.rpow_pos_of_pos hL0 _
  -- the confidence level is doubly logarithmic
  have hxle : x ≤ L^(2*ε) := by
    refine le_trans ?_ hxs
    apply Real.log_le_log (by positivity)
    have := mul_le_mul_of_nonneg_left hdlog (by positivity : (0:ℝ) ≤ 2/β)
    calc 2*(d:ℝ)/β = 2/β*d := by ring
      _ ≤ 2/β*(D*L) := this
      _ = 2*D/β*L := by ring
  have hL2e : L^(2*ε) = L^ε*L^ε := by rw [← Real.rpow_add hL0]; ring_nf
  have hsqrtx : Real.sqrt x ≤ L^ε := by
    rw [show L^ε = Real.sqrt (L^ε*L^ε) from (Real.sqrt_mul_self hLe0.le).symm, ← hL2e]
    exact Real.sqrt_le_sqrt hxle
  have hLesqrt : L^ε ≤ Real.sqrt n := by
    have hlogn : L ≤ (n:ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (sub_le_self _ zero_le_one)
    calc L^ε ≤ L^(1/2:ℝ) := hLp _ _ hε1
      _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hlogn
  set η := 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(K/((n-d:ℕ):ℝ))*x with hη_def
  have hη : 0 ≤ η := by positivity
  have hηbound : η ≤ (12*K)*L^ε*I := by
    have hone : Real.sqrt n ≤ Real.sqrt (2*((n-d:ℕ):ℝ)) :=
      Real.sqrt_le_sqrt (by linarith only [hdhalf])
    have htwo : K/((n-d:ℕ):ℝ) ≤ 2*K/(n:ℝ) := by
      calc
        _ ≤ K/((n:ℝ)/2) := div_le_div_of_nonneg_left hK (by positivity) hdhalf
        _ = _ := by ring
    have hterm : L^(2*ε)/(n:ℝ) ≤ L^ε*I := by
      rw [hL2e, ← hIeq, div_le_iff₀ hn0]
      have hnn : (n:ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0.le).symm
      have h1 : L^ε*(Real.sqrt n)⁻¹*(n:ℝ) = L^ε*Real.sqrt n := by
        rw [mul_assoc]; congr 1
        nth_rewrite 2 [hnn]
        rw [← mul_assoc, inv_mul_cancel₀ hsqrtN.ne', one_mul]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hLesqrt hLe0.le
    have hterm₁ : 4*(K/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x ≤ (4*K)*L^ε*I := by
      calc
        _ ≤ 4*(K/Real.sqrt n)*L^ε := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hK hsqrtN hone) (by norm_num))
            hsqrtx (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [← hIeq]; ring
    have hterm₂ : 4*(K/((n-d:ℕ):ℝ))*x ≤ (8*K)*L^ε*I := by
      calc
        _ ≤ 4*(2*K/(n:ℝ))*L^(2*ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htwo (by norm_num))
            hxle hx.le (by positivity)
        _ = (8*K)*(L^(2*ε)/(n:ℝ)) := by ring
        _ ≤ (8*K)*(L^ε*I) := mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = _ := by ring
    rw [hη_def]
    linarith only [hterm₁,hterm₂]
  set e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d) with he_def
  have hcast : (l:ℝ) ≤ (d:ℝ) := by exact_mod_cast hld
  have hlL : (l:ℝ) ≤ D*L := hcast.trans hdlog
  have hroot : Real.sqrt l ≤ Real.sqrt D*Real.sqrt L := by
    rw [← Real.sqrt_mul hD.le]
    exact Real.sqrt_le_sqrt hlL
  have hsqrtL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_eq_rpow]
    calc L^(1/2:ℝ) ≤ L^(1:ℝ) := hLp _ _ (by norm_num)
      _ = L := Real.rpow_one L
  have hL2 : L^2*L^ε = L^(2+ε) := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  have hL3 : L*L^(2+ε) = L^(3+ε) := by
    rw [show (3:ℝ)+ε = (2+ε)+1 by ring, Real.rpow_add_one hL0.ne']; ring
  have hLle : L ≤ L^(2+ε) := by
    calc L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(2+ε) := hLp _ _ (by linarith)
  have h1le : 1 ≤ L^(3+ε) := Real.one_le_rpow hL (by linarith)
  have hP2 : 0 ≤ L^(2+ε) := (Real.rpow_pos_of_pos hL0 _).le
  have hP3 : 0 ≤ L^(3+ε) := (Real.rpow_pos_of_pos hL0 _).le
  have he0 : 0 ≤ e := by positivity
  have heb : e ≤ V*L^(2+ε)*I := by
    have h1 : (d:ℝ)^2*η ≤ (12*K*D^2)*L^(2+ε)*I := by
      calc
        _ ≤ (D*L)^2*((12*K)*L^ε*I) := by gcongr
        _ = (12*K*D^2)*(L^2*L^ε)*I := by ring
        _ = _ := by rw [hL2]
    have h2 : C*((2*(d:ℝ)+1)*ρ^d) ≤ C*(2*D+1)*L^(2+ε)*I := by
      have hcoef : 2*(d:ℝ)+1 ≤ (2*D+1)*L := by nlinarith only [hdlog,hL]
      calc
        _ ≤ C*((2*D+1)*L*I) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact mul_le_mul hcoef hρd (pow_nonneg hρ.le _) (by positivity)
        _ = C*(2*D+1)*L*I := by ring
        _ ≤ _ := by gcongr
    have : V*L^(2+ε)*I = (12*K*D^2)*L^(2+ε)*I + C*(2*D+1)*L^(2+ε)*I := by
      simp only [V]; ring
    rw [this, he_def]
    exact add_le_add h1 h2
  have hle : (l:ℝ)*e ≤ (D*V)*L^(3+ε)*I := by
    have h := mul_le_mul hlL heb he0 (mul_nonneg hD.le hL0.le)
    rwa [show D*L*(V*L^(2+ε)*I) = (D*V)*(L*L^(2+ε))*I by ring, hL3] at h
  have hsmall : (l:ℝ)*e ≤ σ/8 := by
    have hevent' : (D*V)*(L^(3+ε)*I) < σ/8 := hevent
    linarith only [hle, hevent']
  have hden : σ/8 ≤ σ/4-l*e := by linarith
  have hDden : 0 < σ/4-l*e := (by positivity : 0 < σ/8).trans_le hden
  have hbudget1 : Real.sqrt l*e ≤ Real.sqrt D*V*L^(3+ε)*I := by
    calc
      _ ≤ (Real.sqrt D*L)*(V*L^(2+ε)*I) :=
        mul_le_mul (hroot.trans (mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _))) heb he0
          (by positivity)
      _ = Real.sqrt D*V*(L*L^(2+ε))*I := by ring
      _ = _ := by rw [hL3]
  have hbudget2 : (l:ℝ)*e*W ≤ D*V*W*L^(3+ε)*I := by
    calc
      _ ≤ (D*V)*L^(3+ε)*I*W := mul_le_mul_of_nonneg_right hle hW
      _ = _ := by ring
  have hbudget3 : Real.sqrt l*(A*C*b^l/(1-b)) ≤ Real.sqrt D*U*L^(3+ε)*I := by
    have ht : A*C*b^l/(1-b) ≤ U*I := by
      rw [show A*C*b^l/(1-b) = U*b^l by simp only [U]; ring]
      exact mul_le_mul_of_nonneg_left hbl hU
    calc
      _ ≤ (Real.sqrt D*L)*(U*I) :=
        mul_le_mul (hroot.trans (mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _))) ht
          (by positivity) (by positivity)
      _ = Real.sqrt D*U*L*I := by ring
      _ ≤ _ := by
        have : L ≤ L^(3+ε) := hLle.trans (hLp _ _ (by linarith))
        gcongr
  refine ⟨hl,hld,hdn,hx,he0,hsmall,?_⟩
  calc
    _ ≤ (Real.sqrt D*V+D*V*W+Real.sqrt D*U)*(L^(3+ε)*I)/(σ/8) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hden
      nlinarith only [hbudget1,hbudget2,hbudget3]
    _ = (J-1)*L^(3+ε)*I := by simp only [J]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self J zero_le_one) hP3) hI

/-- **Uniform tap event with the sharp logarithmic power.** As `uniform_price_record_tap_event`
(Revision 37b), with tap radius `J (log n)^(3+ε) n^(-1/2)` for any `ε ∈ (0, 1/2]`. -/
theorem uniform_price_record_tap_event_sharp (a t c b μ f U m σLo σHi σF β ε : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hU : 0 ≤ U)
    (hm : 0 < m) (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D σ : ℝ) (ψ : ℕ → ℝ),
      σ ∈ Icc σLo σHi → D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (observedReturnCovariance (innovationCovariance ψ σ) σF))
      let l := fitOrder b n
      let taps : EuclideanSpace ℝ (Fin l) :=
        WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val)
      P.real {y | ¬ ((lagGram l (fun h => recordCovariance n h (inversionDepth b ρ n-h) y)).PosDef ∧
        ‖recordYuleWalker n (inversionDepth b ρ n) l y - taps‖ ≤
          J*Real.log n^(3+ε)*(n:ℝ)^(-(1/2):ℝ))} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 := hbf.trans hf1
  obtain ⟨ρ,hρ,henvelope⟩ := Paper1Revision34.uniform_population_inverse_envelope a t c b μ f U m
    ha ht hc hb.le hb1 hμ hf hfμ hU hm
  have hρ0 := hb.trans hρ.1
  let C := σHi/(1-ρ^2)
  let Kobs := σF+4*σHi/m^2
  let A := 1+(c/t)*(U/μ)
  have hσH : 0 < σHi := hσLo.trans_le hσHi
  have hρ2 : ρ^2 < 1 := by nlinarith only [hρ.2, mul_pos hρ0 (sub_pos.mpr hρ.2)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKobs : 0 ≤ Kobs := by dsimp [Kobs]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨J,hJ,hbounds⟩ := sharp_logarithmic_tap_bound b ρ β C Kobs A σLo ε
    hb hb1 hρ0 hρ.2 hβ hβ1 hC hKobs hA hσLo hε hε1
  refine ⟨ρ,hρ,J,hJ,?_⟩
  filter_upwards [hbounds] with n hn
  obtain ⟨hl,hld,hdn,hx,he,hσ8,htapJ⟩ := hn
  intro ι s w r D σ ψ hσb hD hUW hw hr h0 hrec hbudget
  dsimp only
  let l := Paper1Revision34.fitOrder b n
  let d := Paper1Revision34.inversionDepth b ρ n
  let x := Real.log (2*(d:ℝ)/β)
  let η := 4*(Kobs/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Kobs/((n-d:ℕ):ℝ))*x
  let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
  let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σLo/4-l*e)
  have hσ : 0 < σ := hσLo.trans_le hσb.1
  let Ca := σ/(1-ρ^2)
  let Ka := σF+4*σ/m^2
  let ηa := 4*(Ka/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Ka/((n-d:ℕ):ℝ))*x
  let tapa := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*Ca*b^l/(1-b)))/(σ/4-l*e)
  have hCa : Ca ≤ C := div_le_div_of_nonneg_right hσb.2 (by linarith)
  have hKa : Ka ≤ Kobs := by
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσb.2 (by norm_num))
      (sq_nonneg m)) σF
  have hηa : ηa ≤ η := by dsimp [ηa,η]; gcongr
  have hlage : (d:ℝ)^2*ηa+Ca*((2*(d:ℝ)+1)*ρ^d) ≤ e := by
    dsimp [e]
    gcongr
  have hden : 0 < σLo/4-l*e := by linarith only [hσ8,hσLo]
  have hden' : σLo/4-l*e ≤ σ/4-l*e := by linarith [hσb.1]
  have hta : tapa ≤ tap := by
    unfold tapa tap
    apply div_le_div₀ (by positivity) _ hden hden'
    gcongr
  have hD0 : 0 < D := by linarith [hD.1]
  have hI : 0 ≤ dealerImpact a t c D := mul_nonneg hD0.le
    (div_nonneg hc.le (ht.le.trans (dealer_den_band a t f D ha ht hf hD).1))
  let φ := populationTap s w r D a (dealerImpact a t c D)
  have hφ : ∀ j, |φ j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb.le hμ hf hfμ hD hUW hw hr
  have hslack : (∑' j, ‖φ j‖) ≤ 1-m := by
    change (∑' j, ‖populationTap s w r D a (dealerImpact a t c D) j‖) ≤ 1-m
    rw [finite_population_ar_budget s w r a D (dealerImpact a t c D) b hD0 ha (by linarith [hD.1])
      hI hb1 (by linarith [hD.1]) hw hr]
    exact hbudget
  have hψ := henvelope s w r D ψ hD hUW hw hr hbudget h0 hrec
  have hev := price_record_tap_event n d l φ ψ A b ρ m σ σF x e hA hb.le hb1 hρ0.le hρ.2 hm hσ
    hσF hx hdn hld he hφ hψ h0 hslack hrec (by linarith only [hσ8,hσb.1,hσLo]) hlage
  have hprob := (price_lag_failure_level d β (hl.trans_le hld) hβ hβ1).2
  dsimp only at hev
  rw [hprob] at hev
  refine (measureReal_mono ?_).trans hev
  intro y hy hgood
  apply hy
  exact ⟨hgood.1, hgood.2.trans (hta.trans htapJ)⟩

end Paper1Revision37
