import PublicationRevision37f

/-!
# Paper 1, Revision 37g: Main Theorem 7.4(iii), end to end, from a slit-disk certificate

* `adaptive_conditions_eventually`: the numeric side conditions of Revision 37f hold eventually.
* `adaptive_rate_core`: uniformly over the finite-population class, every fitted tap vector within
  `E₀ (log n)^(7/2) n^(-1/2)` of the true taps makes the adaptive estimator err by at most
  `J (log n)^(11/2) n^(-h(D_θ)/2)`. The Lemma B coefficients are chosen at the noise level and do
  not depend on the population.
* `price_record_adaptive_rate`: the probability statement for the price record (returns), using the
  tap event of Revision 37b.
* `error_record_adaptive_rate`: the probability statement for the pricing-error record, using
  W5's `Paper1Revision40.equilibrium_tap_error_rate`.

`set_option maxHeartbeats` only raises the elaboration time limit of one long proof.
-/

open Set
open scoped BigOperators

namespace Paper1Revision37

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Filter Topology MeasureTheory ProbabilityTheory

/-- The rate constant of the adaptive estimator, as a function of the class bounds. -/
noncomputable def adaptiveConst (a t c θ b μ f zhi ν M U A Wω KB E₀ Cδ Dl : ℝ) : ℝ :=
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
  let cN := Cσ*(E₀+CG)
  let c1 := C1*(E₀+Cx)
  let cR := 2*K*cN/ν + (zhi - f)
  let P := (H + M/2)/(M/2)
  (|a|/f^2)*P*cR + (1+|a|/f)*(c1/(M/2) + H*(cN + LS*cR)/(M/2)^2) + 1

theorem adaptiveConst_pos (a t c θ b μ f zhi ν M U A Wω KB E₀ Cδ Dl : ℝ)
    (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb1 : b < 1) (hbf : b < f) (hf0 : 0 < f)
    (hμ : 0 < μ) (hfz : f ≤ zhi) (hν : 0 < ν) (hM : 0 < M) (hU : 0 < U) (hA : 0 ≤ A)
    (hWω : 0 < Wω) (hKB : 0 < KB) (hE₀ : 0 < E₀) (hDl : 0 < Dl) :
    0 < adaptiveConst a t c θ b μ f zhi ν M U A Wω KB E₀ Cδ Dl := by
  have h1 : 0 < f - b := by linarith
  have h2 : 0 ≤ zhi - f := by linarith
  have h3 : 0 < 1 - b := by linarith
  simp only [adaptiveConst]
  positivity

set_option maxHeartbeats 4000000 in
/-- Eventually in `n`, all numeric side conditions of `adaptive_population_step` hold, for every
fit order `l` with `l ≤ Dl log n` and `b^l ≤ n^(-1/2)`. -/
theorem adaptive_conditions_eventually
    (a t c θ b μ f zhi δ₁ ν M U A Wω KB hmin r₀ Lip E₀ Cδ Dl : ℝ)
    (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b) (hb1 : b < 1) (hbf : b < f) (hf0 : 0 < f)
    (hμ : 0 < μ) (hfz : f ≤ zhi) (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : 0 < U)
    (hA : 0 ≤ A) (hWω : 0 < Wω) (hKB : 0 < KB) (hmin0 : 0 < hmin) (hmin1 : hmin ≤ 1)
    (hr₀ : 0 < r₀) (hLip : 0 ≤ Lip) (hE₀ : 0 < E₀) (hCδ : 0 < Cδ) (hDl : 0 < Dl) :
    let m := c*t/2
    let H := U/μ
    let K := θ*(c/t)
    let q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
    let Bω := A/(f-b) + |a|/f^2
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 1 ≤ Real.log n → (l:ℝ) ≤ Dl * Real.log n →
      b^l ≤ (n:ℝ)^(-(1/2):ℝ) →
      let u := Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)
      let e := E₀*u
      let δ := Cδ*u
      let Λ := Real.log (Wω/δ)
      let Gmax := Real.exp 1 * KB * Wω * (δ/Wω)^hmin * Λ^2
      let σc := fun G : ℝ => ((e+|a| * e/f^2)+(e*(Bω+G) + ((|a| * e/f^2/f + G)+|a| * e/f^2/f)))/m +
        ((c/t)*H)*(q*e)/m^2
      let Δg := (zhi - f)/(n:ℝ)
      let ρ₁ := 2*(K*σc Gmax)/ν + Δg
      let x := Real.sqrt l*e + A*b^l/(1-b)
      let σ1 := ((e+|a| * e/f^2)+(e*(Real.sqrt l*e + A*b^l/(1-b) + A/(f-b) + |a|/f) +
        1*((Real.sqrt l*e + A*b^l/(1-b)) + |a| * e/f^2/f)))/m + ((c/t)*H)*(q*e)/m^2
      e ≤ 1 ∧ δ ≤ Wω/2 ∧ σc Gmax ≤ M/2 ∧ ρ₁ ≤ r₀ ∧ ρ₁ ≤ δ₁ ∧ Lip*ρ₁*Λ ≤ 1 ∧ x ≤ 1 ∧
        σ1 ≤ M/2 := by
  intro m H K q Bω
  let Hq : ℝ := (c/t)*H*q
  let Cσ : ℝ := (2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))/m + Hq/m^2
  let Bw0 : ℝ := A/(f-b) + |a|/f
  let C1 : ℝ := (2 + |a|/f^2 + Bw0 + |a|/f^2/f)/m + Hq/m^2
  let Cℓ : ℝ := |Real.log Wω| + |Real.log Cδ| + 1
  let CG : ℝ := Real.exp 1 * KB * Wω * max 1 (Cδ/Wω) * Cℓ^2
  let Cx : ℝ := Real.sqrt Dl * E₀ + A/(1-b)
  have hfb : 0 < f - b := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hm : 0 < m := by positivity
  have hH : 0 ≤ H := by positivity
  have hq : 0 ≤ q := by positivity
  have hK : 0 ≤ K := by positivity
  have hBω : 0 ≤ Bω := by positivity
  have hHq : 0 ≤ Hq := by positivity
  have hCσ : 0 ≤ Cσ := by positivity
  have hBw0 : 0 ≤ Bw0 := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hCℓ : 0 < Cℓ := by positivity
  have hCG : 0 ≤ CG := by positivity
  have hCx : 0 ≤ Cx := by positivity
  filter_upwards [numeric_eventually E₀ Cδ Wω CG Cσ C1 Cx K ν (zhi - f) Lip Cℓ M r₀ δ₁ hmin
    hE₀ hCδ hWω hCG hCσ hC1 hCx hK hν (by linarith) hLip hCℓ hM hr₀ hδ₁ hmin0] with n hnum
  intro l hL hlD hbl u e δ Λ Gmax σc Δg ρ₁ x σ1
  have hL0 : 0 < Real.log n := by linarith
  have hn0 : (0:ℝ) < n := by
    by_contra hc'; push Not at hc'
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) (hc'.trans zero_le_one)
    linarith
  have hu : 0 < u := by positivity
  have he0 : 0 ≤ e := by positivity
  have hδpos : 0 < δ := by positivity
  have hT4 : 0 ≤ Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by positivity
  have hT0 : 0 ≤ (n:ℝ)^(-(1/2):ℝ) := by positivity
  -- first pass: the noise level is below the mass bound
  have hfirst := hnum e δ 0 0 0 (2*(K*0)/ν + (zhi - f)/(n:ℝ)) 0 0 rfl rfl le_rfl (by positivity)
    le_rfl (by positivity) le_rfl (fun _ => by positivity) rfl le_rfl (by positivity)
    (fun _ => by positivity)
  have hδW : δ ≤ Wω/2 := hfirst.2.1
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδpos]; linarith)
  have hΛL : Λ ≤ Cℓ * Real.log n := rate_log_bound n Wω Cδ hWω hCδ hL
  have hGmax0 : 0 ≤ Gmax := by positivity
  have hGmaxT : Gmax ≤ CG*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(hmin/2))) := by
    have := G_rate_bound n KB Wω Cδ Cℓ Λ hmin hKB.le hWω hCδ hL ⟨hmin0.le, hmin1⟩ hΛ0 hΛL
    rw [neg_div] at this
    exact this
  have hσ0 : 0 ≤ σc Gmax := by simp only [σc]; positivity
  have hσlin : e ≤ 1 → σc Gmax ≤ Cσ*(e+Gmax) := by
    intro he1
    have h := sigma_linear e Gmax a f m Bω Hq he0 he1 hGmax0 hf0 hm hBω hHq
    calc σc Gmax = ((e+|a| * e/f^2)+(e*(Bω+Gmax) + ((|a| * e/f^2/f + Gmax)+|a| * e/f^2/f)))/m +
          Hq*e/m^2 := by simp only [σc, Hq]; ring
      _ ≤ _ := h
  have hx0 : 0 ≤ x := by positivity
  have hxT : x ≤ Cx*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) := by
    have hsl : Real.sqrt l ≤ Real.sqrt Dl * Real.sqrt (Real.log n) := by
      rw [← Real.sqrt_mul hDl.le]
      exact Real.sqrt_le_sqrt hlD
    have hsq : Real.sqrt (Real.log n) * u = Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by
      simp only [u]
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hL0]; norm_num
    have h1 : Real.sqrt l * e ≤ Real.sqrt Dl*E₀*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ)) := by
      calc Real.sqrt l * e ≤ Real.sqrt Dl * Real.sqrt (Real.log n) * e :=
            mul_le_mul_of_nonneg_right hsl he0
        _ = Real.sqrt Dl*E₀*(Real.sqrt (Real.log n) * u) := by simp only [e]; ring
        _ = _ := by rw [hsq]
    have h2 : A*b^l/(1-b) ≤ A/(1-b)*(n:ℝ)^(-(1/2):ℝ) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hbl (by positivity)
    have hp : 0 ≤ Real.sqrt Dl*E₀ := by positivity
    have hq' : 0 ≤ A/(1-b) := by positivity
    calc x ≤ Real.sqrt Dl*E₀*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ)) + A/(1-b)*(n:ℝ)^(-(1/2):ℝ) :=
          add_le_add h1 h2
      _ ≤ (Real.sqrt Dl*E₀ + A/(1-b))*(Real.log n^(4:ℝ)*(n:ℝ)^(-(1/2):ℝ) + (n:ℝ)^(-(1/2):ℝ)) := by
          nlinarith [mul_nonneg hp hT0, mul_nonneg hq' hT4]
  have hσ1lin : e ≤ 1 → σ1 ≤ C1*(e+x) := by
    intro he1
    have h := sigma1_linear e x a f m Bw0 Hq he0 he1 hx0 hf0 hm hBw0 hHq
    calc σ1 = ((e+|a| * e/f^2)+(e*(x + Bw0) + 1*(x + |a| * e/f^2/f)))/m + Hq*e/m^2 := by
          simp only [σ1, x, Bw0, Hq]; ring
      _ ≤ _ := h
  exact hnum e δ Λ Gmax (σc Gmax) ρ₁ x σ1 rfl rfl hΛ0 hΛL hGmax0 hGmaxT hσ0 hσlin rfl hx0 hxT
    hσ1lin

set_option maxHeartbeats 2000000 in
/-- **Main Theorem 7.4(iii), deterministic part, uniform over the class.** There are a search
ceiling `zhi < 1`, coefficient functions `coef n` (Lemma B at the noise level
`δ_n ≍ (log n)^(7/2) n^(-1/2)`, independent of the population) and one constant `J` such that,
eventually in `n`, every fitted tap vector within `E₀ (log n)^(7/2) n^(-1/2)` of the true taps of
any finite population in the class makes the adaptive estimator succeed with error at most
`J (log n)^(11/2) n^(-h(D_θ)/2)`, where `h = hSlit b` is the exponent of Theorem 7.4. -/
theorem adaptive_rate_core {b : ℝ} (C : Paper1Revision35.SlitAnnulusCert b)
    (a t c θ μ f δ₁ ν M U E₀ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hE₀ : 0 < E₀) :
    ∃ zhi : ℝ, zhi < 1 ∧ ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ),
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ∀ fit : EuclideanSpace ℝ (Fin (fitOrder b n)),
        ‖fit - (WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val) :
          EuclideanSpace ℝ (Fin (fitOrder b n)))‖ ≤
            E₀*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) →
        ∃ est, adaptivePriceCut (coef n) hl fit a θ f zhi n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2)) := by
  have hbf : b < f := by linarith
  have hb1 : b < 1 := hbf.trans hf1
  have hf0 : 0 < f := hb.trans hbf
  have hU0 : 0 < U := hM.trans_le hU
  set q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2 with hq_def
  have hq : 0 ≤ q := by positivity
  set K' := 1+θ*((c/t)*(U/μ^2)+q*(U/μ)) with hK'
  have hK'0 : 0 < K' := by positivity
  set g₀ := min δ₁ (θ*(c/2)*M/K') with hg₀
  have hg₀0 : 0 < g₀ := lt_min hδ₁ (by positivity)
  set zhi := 1 - g₀/2 with hzhi_def
  have hzhi1 : zhi < 1 := by linarith
  have hRzhi : ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (R : ℝ), R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) → R + g₀ ≤ 1 := by
    intro ι s w r R hR hleft hMw hUw hw hr hPost
    exact ((finite_cut_branch_margins s w r a t c θ b μ f M U R δ₁ ha ht hc hθ hf hfμ hμ hδ₁ hR
      hleft hMw hM hUw hw hr hPost).2 g₀ le_rfl).2.2
  refine ⟨zhi, hzhi1, ?_⟩
  by_cases hfz : f ≤ zhi
  swap
  · refine ⟨fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro ι s w r D R hD hR hleft hMw hUw hw hr _ hPost
    have := hRzhi s w r R hR hleft hMw hUw hw hr hPost
    exfalso; apply hfz; linarith
  -- constants
  set Wω := (c/t)*(U/μ) with hWω
  have hWω0 : 0 < Wω := by positivity
  obtain ⟨KB, hKB, hLB⟩ := stieltjes_estimate_from_taps_univ.{u} C hb.le hb1 hbf hzhi1
  obtain ⟨hmin, hmax, r₀, Lip, hmin0, hmax1, hr₀, hLip0, hhb, hhLip⟩ :=
    hSlit_bounds_and_lipschitz C hbf hzhi1 hfz
  set A := 1+(c/t)*(U/μ) with hA_def
  have hA : 0 ≤ A := by positivity
  have hb2 : 0 < 1 - b^2 := by nlinarith
  set Cδ := (1+|a|/f^2)*E₀ + A/Real.sqrt (1-b^2) with hCδ
  have hCδ0 : 0 < Cδ := by positivity
  choose Nf cf hcf using hLB
  let δn : ℕ → ℝ := fun n => Cδ * (Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))
  let coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ) := fun n z => by
    classical
    exact if h : z ∈ Icc f zhi ∧ 0 < δn n ∧ δn n ≤ Wω/2 then
      ⟨Nf z h.1 Wω (δn n) h.2.1 h.2.2, cf z h.1 Wω (δn n) h.2.1 h.2.2⟩ else ⟨0, fun _ => 0⟩
  have hcoef_bound : ∀ n : ℕ, 0 < δn n → δn n ≤ Wω/2 → ∀ z ∈ Icc f zhi,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) →
      (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ Wω →
      ∀ khat : ℕ → ℝ, (∀ N : ℕ, Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2)
        ≤ δn n) →
      |∑ j : Fin (coef n z).1, (coef n z).2 j * khat j - finiteStieltjes s w r z| ≤
        KB * Wω^(1-Paper1Revision35.hSlit b z) * (δn n)^(Paper1Revision35.hSlit b z) *
          (Real.log (Wω/δn n))^2 := by
    intro n hδ hδW z hz ι s w r hw hr hW khat hk
    have hcond : z ∈ Icc f zhi ∧ 0 < δn n ∧ δn n ≤ Wω/2 := ⟨hz, hδ, hδW⟩
    have heq : coef n z = ⟨Nf z hz Wω (δn n) hδ hδW, cf z hz Wω (δn n) hδ hδW⟩ := by
      show (if h : z ∈ Icc f zhi ∧ 0 < δn n ∧ δn n ≤ Wω/2 then
        (⟨Nf z h.1 Wω (δn n) h.2.1 h.2.2, cf z h.1 Wω (δn n) h.2.1 h.2.2⟩ : Σ N : ℕ, (Fin N → ℝ))
        else ⟨0, fun _ => 0⟩) = _
      split_ifs
      rfl
    have key : ∀ p : Σ N : ℕ, (Fin N → ℝ),
        p = ⟨Nf z hz Wω (δn n) hδ hδW, cf z hz Wω (δn n) hδ hδW⟩ →
        |∑ j : Fin p.1, p.2 j * khat j - finiteStieltjes s w r z| ≤
          KB * Wω^(1-Paper1Revision35.hSlit b z) * (δn n)^(Paper1Revision35.hSlit b z) *
            (Real.log (Wω/δn n))^2 := by
      rintro p rfl
      exact hcf z hz Wω (δn n) hδ hδW s w r hw hr hW khat (hk _)
    exact key _ heq
  obtain ⟨Dl, hDl, hdepth⟩ := eventual_log_depth_bounds b b (1/2) hb hb1 hb hb1 (by norm_num)
    (by norm_num)
  have hmin1 : hmin ≤ 1 := ((hhb f ⟨le_rfl, hfz⟩).1.trans (hhb f ⟨le_rfl, hfz⟩).2).trans hmax1.le
  have hcond := adaptive_conditions_eventually a t c θ b μ f zhi δ₁ ν M U A Wω KB hmin r₀ Lip E₀
    Cδ Dl ht hc hθ hb hb1 hbf hf0 hμ hfz hδ₁ hν hM hU0 hA hWω0 hKB hmin0 hmin1 hr₀ hLip0 hE₀ hCδ0 hDl
  refine ⟨coef, adaptiveConst a t c θ b μ f zhi ν M U A Wω KB E₀ Cδ Dl,
    adaptiveConst_pos a t c θ b μ f zhi ν M U A Wω KB E₀ Cδ Dl ht hc hθ hb1 hbf hf0 hμ hfz hν hM
      hU0 hA hWω0 hKB hE₀ hDl, ?_⟩
  filter_upwards [hdepth, hcond, eventually_gt_atTop 1] with n hd hcn hn1
  dsimp only at hd
  obtain ⟨hL, hl, hld, _, hdD, _, _, hbl, _⟩ := hd
  refine ⟨hl, ?_⟩
  intro ι s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope fit hfit
  have hRz : R ≤ zhi := by
    have := hRzhi s w r R hR hleft hMw hUw hw hr hPost
    linarith
  have hlD : ((fitOrder b n : ℕ):ℝ) ≤ Dl*Real.log n :=
    (by exact_mod_cast hld : ((fitOrder b n : ℕ):ℝ) ≤ _).trans hdD
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcn (fitOrder b n) hL hlD hbl
  have hn0 : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn1)
  have hL0 : 0 < Real.log n := by linarith
  have hδn0 : 0 < δn n := by simp only [δn]; positivity
  have hδnW : δn n ≤ Wω/2 := c2
  have hstep := adaptive_population_step s w r D R n hl fit (coef n) a t c θ b μ f zhi δ₁ ν M U A
    Wω KB hmin r₀ Lip E₀ Cδ Dl ha ht hc hθ hb hb1 hf hfμ hμ hf1 hδ₁ hν hM hE₀ hDl hKB hLip0 hmin0
    hA_def hWω hCδ hzhi1 (fun z hz => ⟨(hhb z hz).1, (hhb z hz).2.trans hmax1.le⟩) hhLip hn1 hL
    hlD hbl hD hR hleft hRz hMw hUw hw hr hPre hPost hSlope
  exact hstep (fun z hz ι' s' w' r' hw' hr' hW' khat hk =>
    hcoef_bound n hδn0 hδnW z hz s' w' r' hw' hr' hW' khat hk) hfit c1 c2 c3 c4 c5 c6 c7 c8

/-- The adaptive estimator from a pricing-error record: least-squares taps (Revision 40), then the
Stage 2 estimator of `adaptivePriceCut`. -/
noncomputable def adaptiveCutFromErrors (coef : ℝ → Σ N : ℕ, (Fin N → ℝ))
    (n l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n)) (a θ floor zhi : ℝ) (K : ℕ)
    (impact : ℝ → ℝ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    if (Paper1Revision40b.olsGram n l y).PosDef then
      adaptivePriceCut coef hl (Paper1Revision40b.olsFit n l y) a θ floor zhi K impact
    else none

/-- **Main Theorem 7.4(iii), price record.** For the finite-population class of Theorem 7.4 (masses
in `[M, U]`, memories in `[0, b]`, pre-cut root in `[f, 1]`, effective budget at most `1 - m`,
innovation variance in `[σLo, σHi]`, post-cut slope `≥ ν` on `[D_θ - δ₁, 1]` with
`f ≤ D_θ - δ₁`), there are a covariance radius `ρ`, a search ceiling `zhi < 1`, coefficient
functions (Lemma B, independent of the population) and one constant `J`. Eventually in the record
length `n`, the adaptive estimator computed from the price record (returns) errs by at most
`J (log n)^(11/2) n^(-h(D_θ)/2)` with probability at least `1 - β`, uniformly over the class. -/
theorem price_record_adaptive_rate {b : ℝ} (C : Paper1Revision35.SlitAnnulusCert b)
    (a t c θ μ f δ₁ ν M U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ zhi : ℝ, zhi < 1 ∧ ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      σ ∈ Icc σLo σHi → D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n
          (observedReturnCovariance (innovationCovariance ψ σ) σF))).real
        {y | ¬ ∃ est, adaptivePriceCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n)
          hl y a θ f zhi n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β := by
  have hbf : b < f := by linarith
  have hU0 : 0 ≤ U := hM.le.trans hU
  obtain ⟨ρ, hρ, Jt, hJt, hev⟩ := uniform_price_record_tap_event a t c b μ f U m σLo σHi σF β
    ha ht hc hb hf1 hf hfμ hμ hU0 hm hσLo hσHi hσF hβ hβ1
  obtain ⟨zhi, hzhi, coef, J, hJ, hcore⟩ := adaptive_rate_core.{u} C a t c θ μ f δ₁ ν M U Jt
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hJt
  refine ⟨ρ, hρ, zhi, hzhi, coef, J, hJ, ?_⟩
  filter_upwards [hev, hcore] with n hn hc'
  obtain ⟨hl, hc'⟩ := hc'
  refine ⟨hl, ?_⟩
  intro ι s w r D R σ ψ hσ hD hR hleft hMw hUw hw hr hPre hPost hSlope h0 hrec hbudget
  have hn' := hn s w r D σ ψ hσ hD hUw hw hr h0 hrec hbudget
  dsimp only at hn'
  refine (measureReal_mono ?_).trans hn'
  intro y hy hgood
  apply hy
  obtain ⟨hpos, hfit⟩ := hgood
  obtain ⟨est, hest, herr⟩ := hc' s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope
    (recordYuleWalker n (inversionDepth b ρ n) (fitOrder b n) y) (by rw [← mul_assoc]; exact hfit)
  refine ⟨est, ?_, herr⟩
  unfold adaptivePriceCutFromReturns
  simp only [hθ.ne', ↓reduceIte, hpos]
  exact hest

/-- **Main Theorem 7.4(iii), pricing-error record.** The same estimator built on the
least-squares taps of the pricing-error record (Revision 40) attains the same rate with probability
at least `1 - β`, uniformly over the class. -/
theorem error_record_adaptive_rate {b : ℝ} (C : Paper1Revision35.SlitAnnulusCert b)
    (a t c θ μ f δ₁ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ zhi : ℝ, zhi < 1 ∧ ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ₁) 1),
        ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ ∃ est, adaptiveCutFromErrors (coef n) n (fitOrder b n) hl y a θ f zhi n
          (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(11/2:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 : b < 1 := hbf.trans hf1
  have hU0 : 0 ≤ U := hM.le.trans hU
  obtain ⟨Ce, hCe, hev⟩ := Paper1Revision40.equilibrium_tap_error_rate a t c b μ f U m β
    ha ht hc hb hf1 hf hfμ hμ hU0 hm hβ hβ1
  obtain ⟨Dl, hDl, hdepth⟩ := eventual_log_depth_bounds b b (1/2) hb hb1 hb hb1 (by norm_num)
    (by norm_num)
  obtain ⟨zhi, hzhi, coef, J, hJ, hcore⟩ := adaptive_rate_core.{u} C a t c θ μ f δ₁ ν M U
    (Ce*Real.sqrt Dl) ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU (by positivity)
  refine ⟨zhi, hzhi, coef, J, hJ, ?_⟩
  filter_upwards [hev, hcore, hdepth] with n hn hc' hd
  obtain ⟨hl, hc'⟩ := hc'
  dsimp only at hd
  obtain ⟨hL, _, hld, _, hdD, _⟩ := hd
  refine ⟨hl, ?_⟩
  intro ι s w r D R σ ψ hσ hD hR hleft hMw hUw hw hr hPre hPost hSlope h0 hrec hbudget
  have hn' := hn.2.2 s w r D σ ψ hσ hD hUw hw hr h0 hrec hbudget
  dsimp only at hn'
  refine (measureReal_mono ?_).trans hn'
  intro y hy hgood
  apply hy
  obtain ⟨hpos, hfit⟩ := hgood
  have hL0 : 0 < Real.log n := by linarith
  have hsl : Real.sqrt (fitOrder b n) ≤ Real.sqrt Dl * Real.log n^(7/2:ℝ) := by
    have h1 : Real.sqrt (fitOrder b n) ≤ Real.sqrt Dl * Real.sqrt (Real.log n) := by
      rw [← Real.sqrt_mul hDl.le]
      exact Real.sqrt_le_sqrt ((by exact_mod_cast hld : ((fitOrder b n : ℕ):ℝ) ≤ _).trans hdD)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hfit' : ‖Paper1Revision40b.olsFit n (fitOrder b n) y - (WithLp.toLp 2 (fun j =>
      populationTap s w r D a (dealerImpact a t c D) j.val) :
        EuclideanSpace ℝ (Fin (fitOrder b n)))‖ ≤
      Ce*Real.sqrt Dl*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ)) := by
    refine hfit.trans ?_
    have hp : 0 ≤ (n:ℝ)^(-(1/2):ℝ) := by positivity
    calc Ce*Real.sqrt (fitOrder b n)*(n:ℝ)^(-(1/2):ℝ)
        ≤ Ce*(Real.sqrt Dl * Real.log n^(7/2:ℝ))*(n:ℝ)^(-(1/2):ℝ) := by gcongr
      _ = _ := by ring
  obtain ⟨est, hest, herr⟩ := hc' s w r D R hD hR hleft hMw hUw hw hr hPre hPost hSlope _ hfit'
  refine ⟨est, ?_, herr⟩
  unfold adaptiveCutFromErrors
  simp only [hθ.ne', ↓reduceIte, hpos]
  exact hest

end Paper1Revision37
