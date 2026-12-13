import PublicationRevision94

/-!
# Paper 1, Revision 94b: Main Theorem 7.4(i) with the printed lag constant

The paper fixes the number of return lags as a constant times `log T` and says that this constant depends only on the stability margin,
`r̄`, `W̄`, `μ` and the dealer primitives. In Revision 94 the envelope `ρ` behind it was chosen after the cut, the confidence
level and the other bounds of the class. Here `ρ` is chosen first. The proofs are those of Revisions 34, 79 and 94 with `ρ`
as an input.

* `Envelope`: the uniform geometric envelope of `uniform_population_inverse_envelope` (Revision 34) as a property of `ρ`.
* `main_7_4_i_measure_lag`: Theorem 7.4(i) for a general population, with `ρ` fixed before `θ, δ₁, ν, W_min, β`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace NNReal ENNReal

namespace Paper1Revision94

universe v

open Asymptotics Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Paper1Revision79 Paper1Revision82 Paper1Revision83 Paper1Revision84 Paper1Revision92 Paper1Revision93
open Paper1Revision38 (causalInverse causalInverse_zero)

/-- `ρ` bounds the causal inverse filter of every finite population of the class geometrically. -/
def Envelope (a t c b f U m ρ : ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ) (D : ℝ) (ψ : ℕ → ℝ),
    D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
    a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m → ψ 0 = 1 →
    (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
    ∀ j, |ψ j| ≤ ρ^j

private theorem eventually_log_power_mul_decay (k : ℝ) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k hp).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 ≤ (n : ℝ) := by positivity
  change Real.log n ^ k / (n:ℝ)^p = _
  rw [Real.rpow_neg hpos, div_eq_mul_inv]

private theorem reconstruction_radius_mono (l : ℕ) (a f u v tail m q W B : ℝ)
    (hf : 0 < f) (hm : 0 < m) (hq : 0 ≤ q) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (huv : u ≤ v) (ht : 0 ≤ tail) :
    0 ≤ reconstructionRadius l a f u tail m q W B ∧
      reconstructionRadius l a f u tail m q W B ≤ reconstructionRadius l a f v tail m q W B := by
  simp only [reconstructionRadius]
  exact ⟨by positivity, by gcongr⟩

set_option maxHeartbeats 1400000 in

set_option maxHeartbeats 1000000 in
/-- `uniform_finite_population_price_rate` (Revision 34) for a given envelope `ρ`. -/
theorem price_rate_at
    (a t c θ b μ f δ ν M U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1)
    (ρ : ℝ) (hρ : ρ ∈ Ioo b 1) (henvelope : Envelope a t c b f U m ρ) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      σ ∈ Icc σLo σHi →
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ) 1),
        ν ≤ deriv (fun u => u-1+θ*dealerImpact a t c u*finiteStieltjes s w r u) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (observedReturnCovariance (innovationCovariance ψ σ) σF))
      let γ := Real.log (f/b)/Real.log (1/b)
      P.real {y | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
        y a θ f (dealerImpact a t c) = some est ∧
        |est-priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
          J*(Real.log n)^4*(n:ℝ)^(-γ/2)} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 := hbf.trans hf1
  have hf0 := hb.trans hbf
  have hU0 := hM.le.trans hU
  have hρ0 := hb.trans hρ.1
  let C := σHi/(1-ρ^2)
  let Kobs := σF+4*σHi/m^2
  let A := 1+(c/t)*(U/μ)
  let q := c/t+c*(1+2/Real.sqrt ((f-a)^2-t^2))/t^2
  let K := θ*(c/t)
  let L := U/μ^2
  let H := U/μ
  let W := A/(f-b)+1+a/f^2
  let B := (c/t)*H
  let V := 2*K/ν
  let G := (|a| *V/f^2)*((H+M/2)/(M/2))+
    (1+|a|/f)*(1/(M/2)+H*(1+L*V)/(M/2)^2)
  let gap := min δ (θ*(c/2)*M/(1+θ*((c/t)*L+q*H)))
  let γ := Real.log (f/b)/Real.log (1/b)
  have hσH : 0 < σHi := hσLo.trans_le hσHi
  have hρ2 : ρ^2 < 1 := by nlinarith only [hρ.2, mul_pos hρ0 (sub_pos.mpr hρ.2)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKobs : 0 ≤ Kobs := by dsimp [Kobs]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hgap : 0 < gap := by dsimp [gap]; exact lt_min hδ (by positivity)
  obtain ⟨J,hJ,hbounds⟩ := eventual_logarithmic_reconstruction b ρ β C Kobs A σLo a f
    (c*t/2) q W B hb hbf hf1 hρ0 hρ.2 hβ hβ1 hC hKobs hA hσLo (by positivity) hq hW hB
  refine ⟨(G+1)*J,by positivity,?_⟩
  have hg : 0 < γ/2 := by dsimp [γ]; exact half_pos (extrapolation_power_pos b f hb hbf hf1)
  have hlim : Tendsto (fun n : ℕ => J*((Real.log n)^4*(n:ℝ)^(-γ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.rpow_ofNat,neg_div] using
      (eventually_log_power_mul_decay 4 (γ/2) hg).const_mul J
  have hroom := hlim.eventually (gt_mem_nhds (show 0 < min 1 (min (M/2) (gap/V)) from
    lt_min one_pos (lt_min (by positivity) (div_pos hgap hV))))
  filter_upwards [hbounds,hroom] with n hn hsmall
  obtain ⟨hl,hld,hd,hx,he,hσ8,_,hwb,_,hEb⟩ := hn
  refine ⟨hl,?_⟩
  intro ι s w r D R σ ψ hσb hD hR hleft hMW hUW hw hr hPre hPost hSlope h0 hrec hbudget
  dsimp only
  let l := fitOrder b n
  let d := inversionDepth b ρ n
  let x := Real.log (2*(d:ℝ)/β)
  let η := 4*(Kobs/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Kobs/((n-d:ℕ):ℝ))*x
  let e := (d:ℝ)^2*η+C*((2*(d:ℝ)+1)*ρ^d)
  let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σLo/4-l*e)
  let tail := A/f*(b/f)^l/(1-b/f)
  let E := reconstructionRadius l a f tap tail (c*t/2) q W B
  let u := (Real.log n)^4*(n:ℝ)^(-γ/2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hJu : J*(Real.log n)^4*(n:ℝ)^(-γ/2) = J*u := by dsimp [u]; ring
  have hEb' : E ≤ J*u := hEb.trans_eq hJu
  have hwb' : Real.sqrt l*(f^l)⁻¹*tap+tail ≤ J*u := by
    exact hwb.trans_eq hJu
  have hσ : 0 < σ := hσLo.trans_le hσb.1
  let Ca := σ/(1-ρ^2)
  let Ka := σF+4*σ/m^2
  let ηa := 4*(Ka/Real.sqrt (2*((n-d:ℕ):ℝ)))*Real.sqrt x+4*(Ka/((n-d:ℕ):ℝ))*x
  let tapa := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*Ca*b^l/(1-b)))/(σ/4-l*e)
  let Ea := reconstructionRadius l a f tapa tail (c*t/2) q W B
  have hCa : Ca ≤ C := div_le_div_of_nonneg_right hσb.2 (by linarith)
  have hCc : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hKa : Ka ≤ Kobs := by
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσb.2 (by norm_num))
      (sq_nonneg m)) σF
  have hηa : ηa ≤ η := by dsimp [ηa,η]; gcongr
  have hlage : (d:ℝ)^2*ηa+Ca*((2*(d:ℝ)+1)*ρ^d) ≤ e := by
    dsimp [e]
    gcongr
  have hden : 0 < σLo/4-l*e := by linarith only [hσ8,hσLo]
  have hden' : σLo/4-l*e ≤ σ/4-l*e := by linarith [hσb.1]
  have hta0 : 0 ≤ tapa := by
    unfold tapa
    exact div_nonneg (by positivity) (hden.le.trans hden')
  have hta : tapa ≤ tap := by
    unfold tapa tap
    apply div_le_div₀ (by positivity) _ hden hden'
    gcongr
  have htail : 0 ≤ tail := by
    have hh : 0 < 1-b/f := sub_pos.mpr ((div_lt_one hf0).2 hbf)
    dsimp [tail]
    positivity
  obtain ⟨hEa0,hEa⟩ := reconstruction_radius_mono l a f tapa tap tail (c*t/2) q W B
    hf0 (by positivity) hq hW hB hta0 hta htail
  have hEaJ := hEa.trans hEb'
  have hwa : Real.sqrt l*(f^l)⁻¹*tapa+tail ≤ J*u := by
    apply LE.le.trans _ hwb'
    gcongr
  have hroom1 : J*u ≤ 1 := (hsmall.trans_le (min_le_left _ _)).le
  have hroom2 : Ea ≤ M/2 := hEaJ.trans
    ((hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le)
  have hroom3 : V*Ea ≤ gap := by
    have hh : Ea ≤ gap/V := hEaJ.trans
      ((hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
    rw [mul_comm]
    exact (le_div_iff₀ hV).1 hh
  have hΔ : 2*(K*Ea)/ν = V*Ea := by dsimp [V]; ring
  have hΔgap : 2*(K*Ea)/ν ≤ gap := hΔ.le.trans hroom3
  have hFail := finite_population_gaussian_price_cut s w r n d l hl ψ
    a t c θ b μ f D R δ ν M U ρ m σ σF x e
    ha ht hc hθ hb.le hb1 hf hfμ hμ hD hR hδ hleft hν hM hMW hUW hw hr hPre hPost hSlope
    hρ0.le hρ.2 hm hσ hσF hx he hd hld (henvelope s w r D ψ hD hUW hw hr hbudget h0 hrec) h0 hrec hbudget
    (by linarith only [hσ8,hσb.1,hσLo]) hlage (hwa.trans hroom1) hroom2 hΔgap
  have hprob := (price_lag_failure_level d β (hl.trans_le hld) hβ hβ1).2
  rw [hprob] at hFail
  refine (measureReal_mono ?_).trans hFail
  intro y hy hfit
  obtain ⟨est,hest,herr⟩ := hfit
  apply hy
  refine ⟨est,hest,herr.trans ?_⟩
  change (|a| *(2*(K*Ea)/ν)/f^2)*((H+Ea)/(M/2))+
    (1+|a|/f)*(Ea/(M/2)+H*(Ea+L*(2*(K*Ea)/ν))/(M/2)^2) ≤ _
  rw [hΔ]
  refine (budget_radius_of_reconstruction a f M H L V Ea hf0 hM hV.le hEa0 hroom2).trans ?_
  calc
    G*Ea ≤ G*(J*u) := mul_le_mul_of_nonneg_left hEaJ hG
    _ ≤ ((G+1)*J)*u := by nlinarith only [mul_nonneg hJ.le hu]
    _ = _ := by dsimp [γ,u]; ring

open Complex.HadamardThreeLines in

/-- `price_rate_equilibrium_variance` (Revision 79) for a given envelope `ρ`. -/
theorem price_rate_variance_at
    (a t c θ b μ f δ ν M U m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1)
    (ρ : ℝ) (hρ : ρ ∈ Ioo b 1) (henvelope : Envelope a t c b f U m ρ) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ) (ψ : ℕ → ℝ),
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ →
      M ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      (D-1+dealerImpact a t c D*finiteStieltjes s w r D=0) →
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0) →
      (∀ z ∈ interior (Icc (R-δ) 1),
        ν ≤ deriv (fun u => u-1+θ*dealerImpact a t c u*finiteStieltjes s w r u) z) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let σ := (dealerImpact a t c D/D)^2*ξ
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (observedReturnCovariance (innovationCovariance ψ σ) σF))
      let γ := Real.log (f/b)/Real.log (1/b)
      P.real {y | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
        y a θ f (dealerImpact a t c) = some est ∧
        |est-priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
          J*(Real.log n)^4*(n:ℝ)^(-γ/2)} ≤ β := by
  obtain ⟨J, hJ, hev⟩ := price_rate_at a t c θ b μ f δ ν M U m
    ((c/2)^2*ξ) ((c/t)^2*ξ) σF β ha ht hc hθ hb hf1 hf hfμ hμ hδ hν hM hU hm (by positivity)
    (equilibrium_band_ordered a t c f ξ ha ht hc hf1 hf hξ) hσF hβ hβ1 ρ hρ henvelope
  refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro ι s w r D R ψ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud
  have hband := population_innovation_variance_band a t c f D ξ ha ht hc hf hD hξ
  exact hn s w r D R _ ψ ⟨hband.1, hband.2⟩ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud

/-- `price_rate_gaussian_measure` for a given envelope `ρ`. -/
theorem price_rate_gaussian_measure_at (a t c θ b μ f δ₁ ν Wlo Whi m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1)
    (ρ : ℝ) (hρ : ρ ∈ Ioo b 1) (henvelope : Envelope a t c b f Whi m ρ) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ (M : Measure ℝ) (D R : ℝ), MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (observedReturnCovariance
        (innovationCovariance (causalInverse (measureTap M D a (dealerImpact a t c D)))
          ((dealerImpact a t c D/D)^2*ξ)) σF))).real
        {z | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl z a θ f (dealerImpact a t c) =
            some est ∧
          |est-measureCutBudget a M R| ≤
            J*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hWhi : 0 ≤ Whi := hW.le.trans hWW
  have hσ {M : Measure ℝ} {D R : ℝ} (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) :
      0 < (dealerImpact a t c D/D)^2*ξ := by
    have hD0 : 0 < D := by linarith [hcl.root_mem.1]
    have := (dealerImpact_bounds ha ht hc hf hcl.root_mem).1
    positivity
  rcases hθ.eq_or_lt with rfl | hθ'
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, fun M D R hcl => ?_⟩
    refine cutClass_return_transfer ha ht hc le_rfl hb.le hb1 hμ hf hfμ hν hWhi hm hcl (hσ hcl) hσF n _ β
      fun ι s w r hfin hbud => ?_
    have ht0 := (full_cut_target s w r a t c b μ Wlo R (by linarith) hμ hW hfin.mass_low hfin.weight hfin.memory
      hfin.cut).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    convert hβ.le using 1
    rw [show {z : EuclideanSpace ℝ (Fin n) | _} = ∅ from ?_, measureReal_empty]
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    refine hy ⟨a, full_cut_budget _ _ _ _ _ _ _ _, ?_⟩
    rw [← hbud]
    unfold cutBudget
    rw [ht0, sub_self, abs_zero]; positivity
  · obtain ⟨J, hJ, hev⟩ := price_rate_variance_at a t c θ b μ f δ₁ (ν/2) Wlo Whi m
      ξ σF β ha ht hc hθ' hb hf1 hf hfμ hμ hδ₁ (half_pos hν) hW hWW hm hξ hσF hβ hβ1 ρ hρ henvelope
    refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
    obtain ⟨hl, hn⟩ := hn
    refine ⟨hl, fun M D R hcl => ?_⟩
    refine cutClass_return_transfer ha ht hc hθ hb.le hb1 hμ hf hfμ hν hWhi hm hcl (hσ hcl) hσF n _ β
      fun ι s w r hfin hbud => ?_
    rw [← hbud]
    exact hn s w r D R _ hfin.root_mem hfin.cut_mem hfin.left hfin.mass_low hfin.mass_high hfin.weight
      hfin.memory hfin.root hfin.cut hfin.slope (causalInverse_zero _) (causalInverse_step _) hfin.budget

/-- `price_rate_on_equilibrium_measure` for a given envelope `ρ`. -/
theorem price_rate_on_equilibrium_measure_at (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ) (q qF : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hq : 0 < q) (hqF : 0 < qF) (hβ : 0 < β) (hβ1 : β < 1)
    (ρ : ℝ) (hρ : ρ ∈ Ioo b 1) (henvelope : Envelope a t c b f Whi m ρ) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D R : ℝ)
        (ξ news H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P) (offset : ℤ),
      MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      GaussianShocks P news qF → IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.real {ω | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
          (returnRecord x news n offset ω) a θ f (dealerImpact a t c) = some est ∧
        |est-measureCutBudget a M R| ≤ J*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨J, hJ, hev⟩ := price_rate_gaussian_measure_at a t c θ b μ f δ₁ ν Wlo Whi m q qF β ha ht hc hθ hb hf1 hf
    hfμ hμ hδ₁ hν hW hWW hm hq hqF hβ hβ1 ρ hρ henvelope
  refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro Ω _ P _ M D R ξ news H x u offset hcl hpath hξ hnews hcross
  have hlaw := (errorRecord_law_measure ha ht hc hb.le hb1 hμ hf hfμ hm hcl hpath hq hξ n offset).2 news qF hqF hnews
    hcross
  exact record_bound (returnRecord_aemeasurable_of_memLp hpath.memx hnews n offset) hlaw _ β (hn M D R hcl)

/-! ## Part (iii) -/

/-- **Main Theorem 7.4(i) for a general population, with the printed lag constant.** `ρ`, and with it the number of return
lags `inversionDepth b ρ T`, is fixed by the dealer primitives, `r̄`, `μ`, `W̄` and the stability margin, before the cut `θ`,
the level `β` and the bounds `δ₁, ν, W_min`. Everything else is as in `main_7_4_i_measure`. -/
theorem main_7_4_i_measure_lag (a A b μ Whi m : ℝ) (sF sX : ℝ≥0)
    (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hb : b ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hm : 0 < m) :
    ∃ ρ ∈ Ioo b 1, ∀ θ δ₁ ν Wlo β : ℝ, 0 ≤ θ → 0 < δ₁ → 0 < ν → 0 < Wlo → β ∈ Ioo (0:ℝ) 1 →
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ hl : 0 < fitOrder b T,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D Dθ : ℝ)
        (ξ F H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P),
      PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D Dθ →
      MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u → GaussianShocks P ξ (sX^2) →
      GaussianShocks P (fun t ω => F t ω-F (t-1) ω) (sF^2) →
      IndepFun (fun ω t => ξ t ω) (fun ω t => F t ω-F (t-1) ω) P →
      P.real {ω | ¬ ∃ est, priceCutFromReturns T (inversionDepth b ρ T) (fitOrder b T) hl
          (priceIncrements (priceRecord F x T ω)) a θ (max (a+2*A*sF*sX) b+μ)
          (dealerImpact a (2*A*sF*sX) (2*A*sF^2)) = some est ∧
        |est-measureCutBudget a M Dθ| ≤
          C*(Real.log T)^4*(T:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ β := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+μ := by have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+μ ≤ max (a+2*A*sF*sX) b+μ := by have := le_max_right (a+2*A*sF*sX) b; linarith
  obtain ⟨ρ, hρ, henv⟩ : ∃ ρ ∈ Ioo b 1, max (a+2*A*sF*sX) b+μ < 1 → 0 ≤ Whi →
      Envelope a (2*A*sF*sX) (2*A*sF^2) b (max (a+2*A*sF*sX) b+μ) Whi m ρ := by
    by_cases h : max (a+2*A*sF*sX) b+μ < 1 ∧ 0 ≤ Whi
    · obtain ⟨ρ, hρ, h1⟩ := uniform_population_inverse_envelope.{0} a (2*A*sF*sX) (2*A*sF^2) b μ _ Whi m ha
        (by positivity) (by positivity) hb.1.le hb.2 hμ hf hfμ h.2 hm
      exact ⟨ρ, hρ, fun _ _ => h1⟩
    · exact ⟨(b+1)/2, ⟨by linarith [hb.2], by linarith [hb.2]⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  refine ⟨ρ, hρ, fun θ δ₁ ν Wlo β hθ hδ₁ hν hW hβ => ?_⟩
  by_cases hne : max (a+2*A*sF*sX) b+μ < 1 ∧ Wlo ≤ Whi
  · obtain ⟨C, hC, hev⟩ := price_rate_on_equilibrium_measure_at.{v} a (2*A*sF*sX) (2*A*sF^2) θ b μ _ δ₁ ν Wlo Whi m
      β (sX^2) (sF^2) ha (by positivity) (by positivity) hθ hb.1 hne.1 hf hfμ hμ hδ₁ hν hW hne.2 hm (by positivity)
      (by positivity) hβ.1 hβ.2 ρ hρ (henv hne.1 (hW.le.trans hne.2))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    refine ⟨C, hC, max T₀ 1, fun T hT => ?_⟩
    obtain ⟨hl, h⟩ := hT₀ T ((le_max_left _ _).trans hT)
    have hT1 : (1:ℝ) ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
    refine ⟨hl, ?_⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl hpath hξ hF hcross
    have hI : lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D :=
      lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)
    rw [hI] at hpath
    refine (measureReal_mono ?_).trans (h P M D Dθ ξ _ H x u 1 hcl hpath hξ hF hcross)
    intro ω hω ⟨est, h1, h2⟩
    refine hω ⟨est, by rw [priceIncrements_eq]; exact h1, h2.trans ?_⟩
    have hlog1 : 0 < Real.log (1/b) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hb.1).mpr hb.2)
    have hbμ : 0 < (b+μ)/b := div_pos (by linarith [hb.1]) hb.1
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (by positivity)
    have h3 : Real.log ((b+μ)/b) ≤ Real.log ((max (a+2*A*sF*sX) b+μ)/b) :=
      Real.log_le_log hbμ (div_le_div_of_nonneg_right hfμ hb.1.le)
    have h4 := div_le_div_of_nonneg_right h3 hlog1.le
    linarith
  · refine ⟨1, one_pos, 2,
      fun T hT => ⟨(fit_order_bounds b T hb.1 hb.2 (by omega)).1, ?_⟩⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl
    exact absurd ⟨lt_of_le_of_lt hcl.left (by linarith [hcl.cut_mem.2]), hcl.mass_low.trans hcl.mass_high⟩ hne

end Paper1Revision94
