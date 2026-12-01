import PublicationRevision37e
import PublicationRevision40

/-!
# Paper 1, Revision 37f: one population and one record length

* `numeric_eventually`: eventually in the record length `n`, the noise level
  `(log n)^(7/2) n^(-1/2)` is small enough for all numeric side conditions of the adaptive
  estimator (abstract scalar form).
* `adaptive_population_step`: for one finite population of the class and one fitted tap vector
  within `E₀ (log n)^(7/2) n^(-1/2)` of its true taps, those side conditions and the Lemma B
  coefficient bound give the error bound `J (log n)^(11/2) n^(-h(D_θ)/2)` for the adaptive
  estimator `adaptivePriceCut` (Revision 37d). The passage from the exponent at grid nodes near the
  root to the exponent `h(D_θ)` uses the local Lipschitz bound of Revision 37c.

`set_option maxHeartbeats` only raises the elaboration time limit of one long proof; it does not
change what is checked.
-/

open Set
open scoped BigOperators

namespace Paper1Revision37

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Filter Topology MeasureTheory ProbabilityTheory

theorem mul_le_of_le_div_succ (C B ε : ℝ) (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε : ε ≤ B/(C+1)) :
    C*ε ≤ B := by
  rw [le_div_iff₀ (by linarith)] at hε
  nlinarith

/-- Eventually in `n`, the noise level is small enough for every numeric side condition of the
adaptive estimator. The quantities are abstract: only their defining bounds are used. -/
theorem numeric_eventually (E₀ Cδ Wω CG Cσ C1 Cx K ν Z Lip Cℓ M r₀ δ₁ hmin : ℝ)
    (hE₀ : 0 < E₀) (hCδ : 0 < Cδ) (hWω : 0 < Wω) (hCG : 0 ≤ CG) (hCσ : 0 ≤ Cσ) (hC1 : 0 ≤ C1)
    (hCx : 0 ≤ Cx) (hK : 0 ≤ K) (hν : 0 < ν) (hZ : 0 ≤ Z) (hLip : 0 ≤ Lip) (hCℓ : 0 < Cℓ)
    (hM : 0 < M) (hr₀ : 0 < r₀) (hδ₁ : 0 < δ₁) (hmin0 : 0 < hmin) :
    ∀ᶠ n : ℕ in atTop, ∀ e δ Λ Gmax sG ρ₁ x s1 : ℝ,
      e = E₀*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) →
      δ = Cδ*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) →
      0 ≤ Λ → Λ ≤ Cℓ*Real.log n →
      0 ≤ Gmax → Gmax ≤ CG*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(hmin/2))) →
      0 ≤ sG → (e ≤ 1 → sG ≤ Cσ*(e+Gmax)) → ρ₁ = 2*(K*sG)/ν + Z/(n:ℝ) →
      0 ≤ x → x ≤ Cx*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) →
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
    (tendsto_logpow (7/2) (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow (9/2) (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 4 (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow (11/2) (hmin/2) (by positivity)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow (13/2) (hmin/2) (by positivity)).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 1 1 one_pos).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 0 1 one_pos).eventually (ge_mem_nhds hε₀),
    (tendsto_logpow 0 (1/2) (by norm_num)).eventually (ge_mem_nhds hε₀)]
    with n hL h1 h2 h3 h4 h5 h6 h7 h8
  intro e δ Λ Gmax sG ρ₁ x s1 he hδ hΛ0 hΛ hG0 hG hsG0 hsG hρ₁ hx0 hx hs1
  have hL0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) (hc.trans zero_le_one)
    linarith
  set u := Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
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
  -- ρ₁ log n
  have heL : e*Real.log n ≤ E₀*ε₀ := by
    have : e*Real.log n = E₀*(Real.log n^(9/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) := by
      rw [he, hu, mul_assoc, mul_comm _ (Real.log n), hmulL]; norm_num
    rw [this]; exact mul_le_mul_of_nonneg_left h2 hE₀.le
  have hGL : Gmax*Real.log n ≤ CG*ε₀ := by
    have h := mul_le_mul_of_nonneg_right hG hL0.le
    have e1 : CG*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(hmin/2)))*Real.log n =
        CG*(Real.log n^(13/2:ℝ)*(n:ℝ)^(-(hmin/2))) := by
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
    calc x ≤ Cx*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) := hx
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

set_option maxHeartbeats 16000000 in
/-- One record length and one population: the numeric conditions on the noise level give the
adaptive estimator's error bound `J (log n)^(11/2) n^(-h(D_θ)/2)`. -/
theorem adaptive_population_step {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ)
    (n : ℕ) {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l))
    (coef : ℝ → Σ N : ℕ, (Fin N → ℝ))
    (a t c θ b μ f zhi δ₁ ν M U A Wω KB hmin r₀ Lip E₀ Cδ Dl : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b) (hb1 : b < 1)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hf1 : f < 1)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hE₀ : 0 < E₀) (hDl : 0 < Dl)
    (hKB : 0 < KB) (hLip0 : 0 ≤ Lip) (hmin0 : 0 < hmin)
    (hA_def : A = 1+(c/t)*(U/μ)) (hWω : Wω = (c/t)*(U/μ))
    (hCδ : Cδ = (1+|a|/f^2)*E₀ + A/Real.sqrt (1-b^2))
    (hzhi1 : zhi < 1)
    (hhb : ∀ z ∈ Icc f zhi, hmin ≤ Paper1Revision35.hSlit b z ∧ Paper1Revision35.hSlit b z ≤ 1)
    (hhLip : ∀ z ∈ Icc f zhi, ∀ z' ∈ Icc f zhi, |z - z'| ≤ r₀ →
      |Paper1Revision35.hSlit b z - Paper1Revision35.hSlit b z'| ≤ Lip * |z - z'|)
    (hn1 : 1 < n) (hL : 1 ≤ Real.log n) (hlD : (l:ℝ) ≤ Dl * Real.log n)
    (hbl : b^l ≤ (n:ℝ)^(-(1/2):ℝ))
    (hD : D ∈ Icc f 1) (hR : R ∈ Icc f 1) (hleft : f ≤ R-δ₁) (hRz : R ≤ zhi)
    (hMw : M ≤ ∑ i ∈ s, w i) (hUw : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hPost : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0)
    (hSlope : ∀ z ∈ interior (Icc (R-δ₁) 1),
      ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) :
    let u := Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)
    let e := E₀*u
    let δ := Cδ*u
    let Λ := Real.log (Wω/δ)
    let m := c*t/2
    let H := U/μ
    let LS := U/μ^2
    let K := θ*(c/t)
    let q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
    let Bω := A/(f-b) + |a|/f^2
    let Hq := (c/t)*H*q
    let Cσ := (2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))/m + Hq/m^2
    let Bw0 := A/(f-b) + |a|/f
    let C1 := (2 + |a|/f^2 + Bw0 + |a|/f^2/f)/m + Hq/m^2
    let Cℓ := |Real.log Wω| + |Real.log Cδ| + 1
    let CG := Real.exp 1 * KB * Wω * max 1 (Cδ/Wω) * Cℓ^2
    let Cx := Real.sqrt Dl * E₀ + A/(1-b)
    let Gmax := Real.exp 1 * KB * Wω * (δ/Wω)^hmin * Λ^2
    let σc := fun G : ℝ => ((e+|a| * e/f^2)+(e*(Bω+G) + ((|a| * e/f^2/f + G)+|a| * e/f^2/f)))/m +
      ((c/t)*H)*(q*e)/m^2
    let Δg := (zhi - f)/(n:ℝ)
    let ρ₁ := 2*(K*σc Gmax)/ν + Δg
    let x := Real.sqrt l*e + A*b^l/(1-b)
    let σ1 := ((e+|a| * e/f^2)+(e*(Real.sqrt l*e + A*b^l/(1-b) + A/(f-b) + |a|/f) +
      1*((Real.sqrt l*e + A*b^l/(1-b)) + |a| * e/f^2/f)))/m + ((c/t)*H)*(q*e)/m^2
    let cN := Cσ*(E₀+CG)
    let c1 := C1*(E₀+Cx)
    let cR := 2*K*cN/ν + (zhi - f)
    let P := (H + M/2)/(M/2)
    let J := (|a|/f^2)*P*cR + (1+|a|/f)*(c1/(M/2) + H*(cN + LS*cR)/(M/2)^2) + 1
    (∀ z ∈ Icc f zhi, ∀ {ι' : Type u} (s' : Finset ι') (w' r' : ι' → ℝ), (∀ i ∈ s', 0 ≤ w' i) →
      (∀ i ∈ s', r' i ∈ Icc (0:ℝ) b) → (∑ i ∈ s', w' i) ≤ Wω →
      ∀ khat : ℕ → ℝ, (∀ N : ℕ, Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s', w' i * r' i ^ (j:ℕ))^2)
        ≤ δ) →
      |∑ j : Fin (coef z).1, (coef z).2 j * khat j - finiteStieltjes s' w' r' z| ≤
        KB * Wω^(1-Paper1Revision35.hSlit b z) * δ^(Paper1Revision35.hSlit b z) * Λ^2) →
    ‖fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val) :
      EuclideanSpace ℝ (Fin l))‖ ≤ e →
    e ≤ 1 → δ ≤ Wω/2 → σc Gmax ≤ M/2 → ρ₁ ≤ r₀ → ρ₁ ≤ δ₁ → Lip*ρ₁*Λ ≤ 1 → x ≤ 1 →
    σ1 ≤ M/2 →
    ∃ est, adaptivePriceCut coef hl fit a θ f zhi n (dealerImpact a t c) = some est ∧
      |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
        J*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2)) := by
  intro u e δ Λ m H LS K q Bω Hq Cσ Bw0 C1 Cℓ CG Cx Gmax σc Δg ρ₁ x σ1 cN c1 cR P J
    hcoef_bound hfit he1 hδW hσmaxM hρ₁r1 hρ₁r2 hρΛ hx1 hσ1M
  have hρ₁r : ρ₁ ≤ r₀ ∧ ρ₁ ≤ δ₁ := ⟨hρ₁r1, hρ₁r2⟩
  have hbf : b < f := by linarith
  have hf0 : 0 < f := hb.trans hbf
  have hU0 : 0 < U := hM.trans_le (hMw.trans hUw)
  have hfz : f ≤ zhi := hR.1.trans hRz
  have hA : 0 ≤ A := by rw [hA_def]; positivity
  have hWω0 : 0 < Wω := by rw [hWω]; positivity
  have hCδ0 : 0 < Cδ := by rw [hCδ]; have : 0 < 1 - b^2 := by nlinarith
                           positivity
  have hm : 0 < m := by positivity
  have hq : 0 ≤ q := by positivity
  have hK : 0 ≤ K := by positivity
  have hBω : 0 ≤ Bω := by have : 0 < f - b := by linarith
                          positivity
  have hHq : 0 ≤ Hq := by positivity
  have hCσ : 0 ≤ Cσ := by positivity
  have hBw0 : 0 ≤ Bw0 := by have : 0 < f - b := by linarith
                            positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hCℓ : 0 < Cℓ := by positivity
  have hCG : 0 ≤ CG := by positivity
  have hCx : 0 ≤ Cx := by have : 0 < 1 - b := by linarith
                          positivity
  have hcN : 0 ≤ cN := by positivity
  have hc1 : 0 ≤ c1 := by positivity
  have hcR : 0 ≤ cR := by have : 0 ≤ zhi - f := by linarith
                          positivity
  have hP : 0 ≤ P := by positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn1)
  have hL0 : 0 < Real.log n := by linarith
  have hu : 0 < u := by positivity
  have he0 : 0 ≤ e := by positivity
  have hδeq : δ = Cδ * u := rfl
  have hδpos : 0 < δ := by positivity
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδpos]; linarith)
  have hΛL : Λ ≤ Cℓ * Real.log n := rate_log_bound n Wω Cδ hWω0 hCδ0 hL
  have hGmax0 : 0 ≤ Gmax := by positivity
  have hThalf : (n:ℝ)^(-(1/2):ℝ) ≤ u := (rate_comparisons n 0 hL ⟨le_rfl, zero_le_one⟩).1
  have hσlin : ∀ G, 0 ≤ G → σc G ≤ Cσ*(e+G) := by
    intro G hG
    have h := sigma_linear e G a f m Bω Hq he0 he1 hG hf0 hm hBω hHq
    calc σc G = ((e+|a| * e/f^2)+(e*(Bω+G) + ((|a| * e/f^2/f + G)+|a| * e/f^2/f)))/m +
          Hq*e/m^2 := by simp only [σc, Hq]; ring
      _ ≤ _ := h
  have hσmono : ∀ G G', 0 ≤ G → G ≤ G' → σc G ≤ σc G' := by
    intro G G' hG hGG
    simp only [σc]
    have : e*G ≤ e*G' := mul_le_mul_of_nonneg_left hGG he0
    gcongr
  have hσ0 : ∀ G, 0 ≤ G → 0 ≤ σc G := fun G hG => by simp only [σc]; positivity
  have hΔg0 : 0 < Δg := div_pos (by linarith) hn0
  have hRzhi' : R ≤ zhi := hRz
  -- the truncated part of S(1)
  have hx0 : 0 ≤ x := by have : 0 < 1 - b := by linarith
                         positivity
  have hxv : ∀ v : ℝ, Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) ≤ v → (n:ℝ)^(-(1/2):ℝ) ≤ v → x ≤ Cx*v := by
    intro v h4 h0
    have hsl : Real.sqrt l ≤ Real.sqrt Dl * Real.sqrt (Real.log n) := by
      rw [← Real.sqrt_mul hDl.le]
      exact Real.sqrt_le_sqrt hlD
    have hsq : Real.sqrt (Real.log n) * u = Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by
      simp only [u]
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hL0]; norm_num
    have h1 : Real.sqrt l * e ≤ Real.sqrt Dl*E₀*v := by
      calc Real.sqrt l * e ≤ Real.sqrt Dl * Real.sqrt (Real.log n) * e :=
            mul_le_mul_of_nonneg_right hsl he0
        _ = Real.sqrt Dl*E₀*(Real.sqrt (Real.log n) * u) := by simp only [e]; ring
        _ ≤ _ := by rw [hsq]; gcongr
    have h2 : A*b^l/(1-b) ≤ A/(1-b)*v := by
      have : 0 < 1 - b := by linarith
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hbl.trans h0) (by positivity)
    simp only [x, Cx]; rw [add_mul]; exact add_le_add h1 h2
  have hσ1lin : σ1 ≤ C1*(e+x) := by
    have h := sigma1_linear e x a f m Bw0 Hq he0 he1 hx0 hf0 hm hBw0 hHq
    calc σ1 = ((e+|a| * e/f^2)+(e*(x + Bw0) + 1*(x + |a| * e/f^2/f)))/m + Hq*e/m^2 := by
          simp only [σ1, x, Bw0, Hq]; ring
      _ ≤ _ := h
  -- the population
  have hRmem : R ∈ Icc f zhi := ⟨hR.1, hRz⟩
  set I := dealerImpact a t c with hI_def
  have hD0 : 0 < D := hf0.trans_le hD.1
  have hφ : ∀ j, |populationTap s w r D a (I D) j| ≤ A*b^j :=
    by rw [hA_def]; exact finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb.le hμ hf hfμ hD hUw hw hr
  set dhat := fittedDealerRoot a f 1 (fit ⟨0,hl⟩) with hdhat_def
  have hroot0 : D = 1+a-populationTap s w r D a (I D) 0 := by
    have ht0 := population_first_tap_from_root s w r D a (I D) hD0.ne' hPre
    linarith [ht0]
  have hV : |fit ⟨0,hl⟩ - populationTap s w r D a (I D) 0| ≤ e := by
    have := (PiLp.norm_apply_le (fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (I D) j.val) :
      EuclideanSpace ℝ (Fin l))) ⟨0,hl⟩).trans hfit
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using this
  have hdmem : dhat ∈ Icc f (1:ℝ) := ⟨le_max_left _ _, max_le hf1.le (min_le_left _ _)⟩
  have hrd : |dhat - D| ≤ e := fitted_dealer_root_error a f 1 _ _ D e hroot0 hD.1 hD.2 hV
  have hia : |a/dhat - a/D| ≤ |a| * e/f^2 := by
    simpa only [sub_self, abs_zero, zero_div, zero_add] using
      fitted_budget_ratio_error a a dhat D f |a| 0 e hf0 hdmem.1 hD.1 le_rfl (by simp) hrd
  -- the effective measure used by Lemma B
  let ωw : ι → ℝ := fun i => (I D/D)*effectiveMass w r D a i
  have hID : I D/D = c/dealerDen a t D := by
    simp only [hI_def, dealerImpact]; field_simp
  have hden := (dealer_den_band a t f D ha ht hf hD).1
  have hκ0 : 0 ≤ I D/D := by rw [hID]; exact div_nonneg hc.le (ht.le.trans hden)
  have hκ : I D/D ≤ c/t := by rw [hID]; exact div_le_div_of_nonneg_left hc.le ht hden
  have hem : ∀ i ∈ s, 0 ≤ effectiveMass w r D a i ∧ effectiveMass w r D a i ≤ w i/μ := by
    intro i hi
    have hDr : μ ≤ D - r i := by linarith [(hr i hi).2, hD.1]
    have hDa : 0 ≤ D - a := by linarith [hD.1]
    have hDa1 : D - a ≤ 1 := by linarith [hD.2]
    unfold effectiveMass
    constructor
    · exact div_nonneg (mul_nonneg (hw i hi) hDa) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) hμ]
      nlinarith [hw i hi, mul_le_mul_of_nonneg_left hDa1 (hw i hi)]
  have hω0 : ∀ i ∈ s, 0 ≤ ωw i := fun i hi => mul_nonneg hκ0 (hem i hi).1
  have hωsum : (∑ i ∈ s, ωw i) ≤ Wω := by
    calc (∑ i ∈ s, ωw i) ≤ ∑ i ∈ s, (c/t)*(w i/μ) :=
          Finset.sum_le_sum fun i hi => mul_le_mul hκ (hem i hi).2 (hem i hi).1 (by positivity)
      _ = (c/t)*((∑ i ∈ s, w i)/μ) := by rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ Wω := by rw [hWω]; gcongr
  have hmom : ∀ j : ℕ, (∑ i ∈ s, ωw i * r i ^ j) =
      populationTap s w r D a (I D) j - (if j = 0 then a/D else 0) := by
    intro j
    simp only [populationTap, ωw, Finset.mul_sum]
    ring_nf
  have hGω : ∀ z, (I D/D)*finiteStieltjes s (effectiveMass w r D a) r z = finiteStieltjes s ωw r z := by
    intro z; simp only [finiteStieltjes, Finset.mul_sum, ωw]; refine Finset.sum_congr rfl fun i _ => by ring
  let khat : ℕ → ℝ := fun j => tapAt fit j - if j = 0 then a/dhat else 0
  have hk : ∀ N : ℕ, Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, ωw i * r i ^ (j:ℕ))^2) ≤ δ := by
    intro N
    simp only [hmom]
    refine (lemmaB_tap_distance N fit (populationTap s w r D a (I D)) e (|a| * e/f^2) A b (a/D) (a/dhat)
      hb.le hb1 hA hfit hφ hia).trans ?_
    have hbl' : A*b^l/Real.sqrt (1-b^2) ≤ A/Real.sqrt (1-b^2)*u := by
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left (hbl.trans ?_) (by positivity)
      exact hThalf
    rw [hδeq, hCδ]
    simp only [e]
    have : |a| * (E₀*u)/f^2 = |a|/f^2*E₀*u := by ring
    rw [this]; nlinarith
  have hLBnode : ∀ z ∈ Icc f zhi, |lemmaBCore coef fit a dhat z -
      (I D/D)*finiteStieltjes s (effectiveMass w r D a) r z| ≤
      KB * Wω^(1-Paper1Revision35.hSlit b z) * δ^(Paper1Revision35.hSlit b z) * Λ^2 := by
    intro z hz
    rw [hGω, lemmaBCore]
    exact hcoef_bound z hz s ωw r hω0 hr hωsum khat hk
  have hnode : ∀ k ≤ n, gridNode f zhi n k ∈ Icc f zhi := by
    intro k hk
    have hmesh0 : 0 ≤ (zhi - f)/n := div_nonneg (by linarith) hn0.le
    have hkK : (k:ℝ) ≤ n := by exact_mod_cast hk
    refine ⟨by unfold gridNode; nlinarith, ?_⟩
    unfold gridNode
    have := mul_le_mul_of_nonneg_right hkK hmesh0
    rw [mul_div_cancel₀ _ hn0.ne'] at this
    linarith
  set Gnear := Real.exp 1 * KB * Wω * (δ/Wω)^(Paper1Revision35.hSlit b R) * Λ^2 with hGnear_def
  have hhR := hhb R hRmem
  have hhRI : Paper1Revision35.hSlit b R ∈ Icc (0:ℝ) 1 := ⟨hmin0.le.trans hhR.1, hhR.2⟩
  have hGnear0 : 0 ≤ Gnear := by positivity
  have hGnearle : Gnear ≤ Gmax := by
    have hx : 0 < δ/Wω := div_pos hδpos hWω0
    have hx1 : δ/Wω ≤ 1 := (div_le_one hWω0).2 (by linarith)
    have := Real.rpow_le_rpow_of_exponent_ge hx hx1 hhR.1
    rw [hGnear_def]; simp only [Gmax]; gcongr
  have hGall : ∀ k ≤ n, |lemmaBCore coef fit a dhat (gridNode f zhi n k) -
      (I D/D)*finiteStieltjes s (effectiveMass w r D a) r (gridNode f zhi n k)| ≤ Gmax := by
    intro k hk
    refine (hLBnode _ (hnode k hk)).trans ?_
    exact node_bound_far KB Wω δ Λ _ hmin hKB.le hWω0 hδpos (by linarith) (hhb _ (hnode k hk)).1
  have hGnearN : ∀ k ≤ n, |gridNode f zhi n k - R| ≤ ρ₁ →
      |lemmaBCore coef fit a dhat (gridNode f zhi n k) -
        (I D/D)*finiteStieltjes s (effectiveMass w r D a) r (gridNode f zhi n k)| ≤ Gnear := by
    intro k hk hgR
    refine (hLBnode _ (hnode k hk)).trans ?_
    have hlip := hhLip _ (hnode k hk) R hRmem (hgR.trans hρ₁r.1)
    have hh : Paper1Revision35.hSlit b R - Lip*ρ₁ ≤ Paper1Revision35.hSlit b (gridNode f zhi n k) := by
      have := (abs_le.mp hlip).1
      have := mul_le_mul_of_nonneg_left hgR hLip0
      linarith
    exact node_bound_near KB Wω δ Λ _ _ (Lip*ρ₁) hKB.le hWω0 hδpos (by linarith) rfl hh
      (by linarith [hρΛ])
  -- apply the certificate
  have hσnear : σc Gnear ≤ σc Gmax := hσmono _ _ hGnear0 hGnearle
  have hcert := adaptive_price_cut_certified s w r hl fit coef n (by exact_mod_cast
    (zero_lt_one.trans hn1)) a t c θ b μ f zhi D R δ₁ ν M U A e Gnear Gmax ρ₁ Δg ha ht hc hθ
    hb.le hb1 hf hfμ hμ hD hR hδ₁ hleft hν hM hA hMw hUw hw hr hPre hPost hSlope hzhi1.le hRz
    le_rfl hGnear0
  have hKσ0 : 0 ≤ K * σc Gmax := mul_nonneg hK (hσ0 _ hGmax0)
  have hρ₁eq : ρ₁ = 2*(K*σc Gmax)/ν + Δg := rfl
  have hmonoR : 2*(K*σc Gnear)/ν ≤ 2*(K*σc Gmax)/ν := by
    have := mul_le_mul_of_nonneg_left hσnear hK
    exact div_le_div_of_nonneg_right (by linarith) hν.le
  have a1 : 2*(K*σc Gnear)/ν + Δg ≤ δ₁ := by linarith
  have a2 : 2*(K*σc Gnear)/ν + Δg ≤ ρ₁ := by linarith
  have a3 : K*σc Gmax < ν*ρ₁ := by
    have : ν*ρ₁ = 2*(K*σc Gmax) + ν*Δg := by rw [hρ₁eq]; field_simp
    rw [this]; nlinarith [mul_pos hν hΔg0]
  obtain ⟨est, hest, herr⟩ := hcert hφ hfit hGall hGnearN a1 a2 a3 (hσnear.trans hσmaxM) hσ1M
  have herr' : |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
      (|a| * (2*(K*σc Gnear)/ν + Δg)/f^2)*((H+σ1)/(M/2)) +
        (1+|a|/f)*(σ1/(M/2) + H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg))/(M/2)^2) := herr
  refine ⟨est, hest, herr'.trans ?_⟩
  -- final rate
  set v := Real.log n^(11/2:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2) with hv_def
  obtain ⟨r1, r2, r3, r4, _⟩ := rate_comparisons n (Paper1Revision35.hSlit b R) hL hhRI
  have hv0 : 0 ≤ v := by positivity
  have hev : e ≤ E₀*v := mul_le_mul_of_nonneg_left r2 hE₀.le
  have hxv' : x ≤ Cx*v := hxv v r3 (r1.trans r2)
  have hGv : Gnear ≤ CG*v := by
    have := G_rate_bound n KB Wω Cδ Cℓ Λ _ hKB.le hWω0 hCδ0 hL hhRI hΛ0 hΛL
    simpa only [hGnear_def, hδeq, CG] using this
  have hσNv : σc Gnear ≤ cN*v := by
    refine (hσlin Gnear hGnear0).trans ?_
    calc Cσ*(e+Gnear) ≤ Cσ*(E₀*v + CG*v) := by gcongr
      _ = _ := by ring
  have hσ1v : σ1 ≤ c1*v := by
    refine hσ1lin.trans ?_
    calc C1*(e+x) ≤ C1*(E₀*v + Cx*v) := by gcongr
      _ = _ := by ring
  have hΔv : Δg ≤ (zhi - f)*v := by
    simp only [Δg]; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left r4 (by linarith)
  have heRv : 2*(K*σc Gnear)/ν + Δg ≤ cR*v := by
    simp only [cR]
    have : 2*(K*σc Gnear)/ν ≤ 2*K*cN/ν*v := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hν]
      have := mul_le_mul_of_nonneg_left hσNv (by positivity : 0 ≤ 2*K); linarith
    nlinarith
  have hHσ : (H+σ1)/(M/2) ≤ P := by
    simp only [P]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hσ10 : 0 ≤ σ1 := by
    simp only [σ1]; positivity
  have heR0 : 0 ≤ 2*(K*σc Gnear)/ν + Δg := by have := hσ0 Gnear hGnear0; positivity
  have hM2 : 0 < M/2 := by positivity
  have t1 : (|a| * (2*(K*σc Gnear)/ν + Δg)/f^2)*((H+σ1)/(M/2)) ≤ (|a|/f^2)*P*cR*v := by
    calc (|a| * (2*(K*σc Gnear)/ν + Δg)/f^2)*((H+σ1)/(M/2))
        = (|a|/f^2)*(2*(K*σc Gnear)/ν + Δg)*((H+σ1)/(M/2)) := by ring
      _ ≤ (|a|/f^2)*(cR*v)*P := by gcongr
      _ = _ := by ring
  have t2 : σ1/(M/2) + H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg))/(M/2)^2 ≤
      (c1/(M/2) + H*(cN + LS*cR)/(M/2)^2)*v := by
    have a1 : σ1/(M/2) ≤ c1/(M/2)*v := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hσ1v hM2.le
    have hLS0 : 0 ≤ LS := by positivity
    have hH0 : 0 ≤ H := by positivity
    have b1 : LS*(2*(K*σc Gnear)/ν + Δg) ≤ LS*(cR*v) := mul_le_mul_of_nonneg_left heRv hLS0
    have b2 : H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg)) ≤ H*(cN*v + LS*(cR*v)) :=
      mul_le_mul_of_nonneg_left (add_le_add hσNv b1) hH0
    have a2' : H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg))/(M/2)^2 ≤ H*(cN + LS*cR)/(M/2)^2*v := by
      calc H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg))/(M/2)^2
          ≤ H*(cN*v + LS*(cR*v))/(M/2)^2 := div_le_div_of_nonneg_right b2 (by positivity)
        _ = _ := by ring
    calc σ1/(M/2) + H*(σc Gnear + LS*(2*(K*σc Gnear)/ν + Δg))/(M/2)^2
        ≤ c1/(M/2)*v + H*(cN + LS*cR)/(M/2)^2*v := add_le_add a1 a2'
      _ = _ := by ring
  have t3 := mul_le_mul_of_nonneg_left t2 (by positivity : (0:ℝ) ≤ 1+|a|/f)
  have hJv : (|a|/f^2)*P*cR*v + (1+|a|/f)*((c1/(M/2) + H*(cN + LS*cR)/(M/2)^2)*v) ≤ J*v := by
    have hJeq : J*v = (|a|/f^2)*P*cR*v + (1+|a|/f)*((c1/(M/2) + H*(cN + LS*cR)/(M/2)^2)*v) + v := by
      simp only [J]; ring
    rw [hJeq]; linarith
  exact (add_le_add t1 t3).trans hJv

end Paper1Revision37
