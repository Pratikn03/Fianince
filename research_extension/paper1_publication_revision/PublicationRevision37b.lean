import PublicationRevision37

/-!
# Paper 1, Revision 37b: a standalone tap-error event for the price record

Revisions 32–34 bound the price-record Yule–Walker error only inside the `priceCutFromReturns`
estimator. This file restates their covariance-event argument for the fitted taps themselves.
Under the stationary Gaussian return law of a causal pricing-error process, the Yule–Walker fit
`recordYuleWalker` is within `tapRadius` of the true autoregressive taps outside an event of
probability at most `#lags · 2e^(-x)`.

The proof copies `causal_gaussian_price_cut_confidence` (Revision 33),
`observed_price_cut_confidence`, `gaussian_price_cut_confidence` and
`price_cut_failure_of_covariance_event` (Revision 32), with the estimator-specific conclusion
replaced by the tap bound.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix InnerProductSpace

namespace Paper1Revision37

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34

open scoped Matrix.Norms.L2Operator in
/-- **Standalone tap event.** Same hypotheses as `causal_gaussian_price_cut_confidence`, but the
conclusion is the tap error itself: the fitted taps are within `tapRadius` of the true taps with
probability at least `1 - #lags · 2e^(-x)`. -/
theorem price_record_tap_event (n depth l : ℕ)
    (φ ψ : ℕ → ℝ) (A b ρ m σ σF x e : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hσ : 0 < σ) (hF : 0 < σF) (hx : 0 < x)
    (hdepth : depth < n) (hld : l ≤ depth) (he : 0 ≤ e)
    (hφ : ∀ j, |φ j| ≤ A*b^j) (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0=1)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k)) :
    let γ := innovationCovariance ψ σ
    let K := σF+4*σ/m^2
    let C := σ/(1-ρ^2)
    let S := Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    let tapRadius := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
    let η := 4*(K/Real.sqrt (2*((n-depth : ℕ):ℝ)))*Real.sqrt x+4*(K/((n-depth : ℕ):ℝ))*x
    (l:ℝ)*e < σ/4 → (depth:ℝ)^2*η+C*((2*(depth:ℝ)+1)*ρ^depth) ≤ e →
    P.real {y | ¬ ((lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef ∧
      ‖recordYuleWalker n depth l y - taps‖ ≤ tapRadius)} ≤
      (Finset.Icc 1 depth).card*(2*Real.exp (-x)) := by
  intro γ K C S P taps tapRadius η hsmall hlag
  have hps : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hψ j)
  have hfs : Summable (fun j => ‖φ j‖) :=
    ((summable_geometric_of_lt_one hb hb1).mul_left A).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => hφ j)
  have ⟨hG,hS,hK⟩ := causal_record_spectral_margins φ ψ n l m σ σF hm hσ hF
    hfs hps hbudget hψ0 hrec
  have hc (j : ℕ) : |γ (j : ℤ)| ≤ C*ρ^j :=
    innovation_covariance_geometric_decay ψ σ ρ hσ.le hρ hρ1 hψ j
  have heven := innovation_covariance_even ψ σ hps
  have hρ2 : ρ^2 < 1 := by
    have hh := mul_pos (sub_pos.mpr hρ1) (show 0 < 1+ρ by positivity)
    nlinarith only [hh]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCb (j : ℤ) : |γ j| ≤ C := by
    have hB (j : ℕ) : |γ (j : ℤ)| ≤ C := (hc j).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hρ hρ1.le))
    cases j with
    | ofNat j => exact hB j
    | negSucc j =>
      change |innovationCovariance ψ σ (-(↑(j+1):ℤ))| ≤ C
      rw [heven]
      exact hB (j+1)
  have hψb (j : ℕ) : ‖ψ j‖ ≤ 1 := (hψ j).trans (pow_le_one₀ hρ hρ1.le)
  have hY (i : Fin l) : γ ((i.val : ℤ)+1) = ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j) :=
    innovation_covariance_ar_equation φ ψ σ hfs hps hψb hrec i.val
  obtain ⟨htrue,htail⟩ := population_yule_walker_tail l γ φ A C b hA hC hb hb1
    hCb hφ heven hY
  have hK0 : 0 < K := by dsimp [K]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hpos : 0 < ((n-depth : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdepth
  have hm' : (l:ℝ)*e < σ/4 := hsmall
  -- the covariance event
  have hfail := record_covariance_failure n depth S hS.posSemidef (fun k : ℕ => γ k) C ρ
    (K/Real.sqrt (2*((n-depth : ℕ):ℝ))) (K/((n-depth : ℕ):ℝ)) x hx hdepth (by positivity)
    (by positivity) hc
    (fun h hh i => observed_section_sample_lag_means n γ σF heven h
      (Finset.mem_Icc.mp hh).1 i)
    (fun h hh H => (gaussian_sample_lag_scales n depth hdepth S hS.posSemidef K hK h hh H).1)
    (fun h hh H => (gaussian_sample_lag_scales n depth hdepth S hS.posSemidef K hK h hh H).2)
  refine (measureReal_mono ?_).trans hfail
  intro y hy
  by_contra hno
  have hlag' (k : ℕ) (hk : k ≤ l) : |recordCovariance n k (depth-k) y - γ k| ≤ e := by
    refine le_of_not_gt fun hgt => hno ⟨k, hk.trans hld, ?_⟩
    exact ((uniform_lag_inversion_radius depth k C ρ η (hk.trans hld) hC hρ hρ1.le hη).trans
      hlag).trans_lt hgt
  have hposdef := fitted_lag_gram_posDef n depth l y (fun k : ℕ => γ k) (σ/4) e he hm' hG hlag'
  have herr := (record_yule_walker_certified n depth l y (fun k : ℕ => γ k) taps _ (σ/4) e he hm'
    hG htrue hlag').2
  apply hy
  refine ⟨hposdef, herr.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hsmall.le)
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (finite_tap_norm l φ A b hb hb1 hφ) (by positivity))) htail


/-- **Uniform tap event at the logarithmic depths.** One envelope radius `ρ`, one constant `J` and
one eventual record length work for every finite population with the stated mass, memory,
effective-budget and innovation-variance bounds. With probability at least `1-β` under the
stationary Gaussian return law, the price-record Yule–Walker taps at order `fitOrder b n` are
within `J (log n)^(7/2) n^(-1/2)` in `ℓ²` of the true pre-cut autoregressive taps. -/
theorem uniform_price_record_tap_event (a t c b μ f U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hU : 0 ≤ U)
    (hm : 0 < m) (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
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
          J*(Real.log n)^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))} ≤ β := by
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
  obtain ⟨D₀,J,hJ,hD₀,hbounds⟩ := Paper1Revision34.eventual_logarithmic_tap_bound b ρ β C Kobs A σLo
    hb hb1 hρ0 hρ.2 hβ hβ1 hC hKobs hA hσLo
  refine ⟨ρ,hρ,J,hJ,?_⟩
  filter_upwards [hbounds] with n hn
  obtain ⟨_,hl,hld,hdn,hx,he,hσ8,_,_,htapJ⟩ := hn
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
