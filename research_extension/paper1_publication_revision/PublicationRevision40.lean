import PublicationRevision40c

/-!
# Revision 40: Theorem 6.2 and Theorem 7.3(iv) from one pricing-error record

* `passive_record_rate` — Theorem 6.2 (finite-sample statement) for a finite
  positive population, on the stationary Gaussian law of the record
  `x_{1-L}, …, x_T`, with the least-squares fit of `x_t - a x_{t-1}` on `L` lags.
* `equilibrium_tap_error_rate` — Step 1 of Theorem 7.3(iv): the least-squares
  tap error at the logarithmic depth is at most `C √L T^{-1/2}`, uniformly over
  finite populations meeting the bounds (exported for the 7.4(iii) estimator).
* `uniform_finite_population_error_rate` — Theorem 7.3(iv) end to end for
  finite populations: least squares on `L = ⌈log T/(2 log(1/r̄))⌉` lags,
  reconstruction of the Stieltjes transform, largest-root search and the budget
  formula give `|Ŝ*_θ - S*_θ| ≤ C (log T) T^{-γ/2}` with probability at least
  `1 - β`, one constant for every finite population meeting the bounds.
-/

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision40

open Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
open Paper1Revision40a Paper1Revision40b Paper1Revision40c

private theorem log_power_decay (k : ℝ) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k hp).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 ≤ (n : ℝ) := by positivity
  change Real.log n ^ k / (n:ℝ)^p = _
  rw [Real.rpow_neg hpos, div_eq_mul_inv]

/-- At the logarithmic fit order, the least-squares tap radius, the
transform error and the reconstruction radius are all of order
`(log n) n^{-γ/2}`, and the Chebyshev record-length condition holds. -/
theorem eventual_error_reconstruction (b β m A a f mm q W B : ℝ)
    (hb : 0 < b) (hbf : b < f) (hf : f < 1) (hβ : 0 < β) (hβ1 : β < 1) (hm : 0 < m)
    (hA : 0 ≤ A) (hmm : 0 < mm) (hq : 0 ≤ q) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    ∃ J > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let γ := Real.log (f/b)/Real.log (1/b)
      let l := fitOrder b n
      let e := 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) +
        (A*b^l/(1-b))/m^2)
      let tail := A/f*(b/f)^l/(1-b/f)
      let E := reconstructionRadius l a f e tail mm q W B
      0 < l ∧ l < n ∧ 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ) ∧ 0 ≤ e ∧
      e ≤ C*Real.sqrt l*(n:ℝ)^(-(1/2):ℝ) ∧ 0 ≤ tail ∧
      Real.sqrt l*(f^l)⁻¹*e+tail ≤ J*Real.log n*(n:ℝ)^(-γ/2) ∧
      0 ≤ E ∧ E ≤ J*Real.log n*(n:ℝ)^(-γ/2) := by
  have hb1 := hbf.trans hf
  have hf0 := hb.trans hbf
  have hratio : 0 < 1-b/f := sub_pos.mpr ((div_lt_one hf0).2 hbf)
  obtain ⟨D, hD, hdepth⟩ := eventual_log_depth_bounds b b β hb hb1 hb hb1 hβ hβ1
  let E₂ := 8*(4/(m^2*Real.sqrt β) + A/((1-b)*m^2))
  let T' := A/f/(1-b/f)
  let H := D*E₂*f⁻¹ + T'
  let G := (2+|a|/f^2+W+(|a|/f^2)/f)/mm+B*q/mm^2
  let J := (1+G)*H+1
  have hb1' : 0 < 1-b := by linarith
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hT' : 0 ≤ T' := by dsimp [T']; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J, hJ, E₂+1, by positivity, ?_⟩
  have hlim := (log_power_decay 2 1 one_pos).const_mul (128*D^2/(m^4*β))
  rw [mul_zero] at hlim
  have hroom := hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [hdepth, hroom, eventually_gt_atTop (1:ℕ)] with n hd hr hn1
  dsimp only at hd ⊢
  rcases hd with ⟨hlog, hl, hld, hdn, hdlog, hdhalf, _, hbl, _⟩
  set l := fitOrder b n with hl_def
  set d := inversionDepth b b n with hd_def
  have hn1' : (1:ℝ) < n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hlogn0 : 0 ≤ Real.log n := by linarith
  have hln : l < n := hld.trans_lt hdn
  have hTl : ((n-d : ℕ) : ℝ) ≤ ((n-l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left hld n
  have hThalf : (n:ℝ)/2 ≤ ((n-l : ℕ) : ℝ) := hdhalf.trans hTl
  have hlD : (l:ℝ) ≤ D*Real.log n := (by exact_mod_cast hld : (l:ℝ) ≤ d).trans hdlog
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  -- record-length condition
  have hthr : 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ) := by
    have hr' : 128*D^2/(m^4*β)*(Real.log n^(2:ℝ)*(n:ℝ)^(-(1:ℝ))) < 1/2 := hr
    rw [Real.rpow_neg_one, Real.rpow_two] at hr'
    have h1 : 128*(l:ℝ)^2/(m^4*β) ≤ 128*D^2/(m^4*β)*Real.log n^2 := by
      rw [show 128*D^2/(m^4*β)*Real.log n^2 = 128*(D*Real.log n)^2/(m^4*β) by ring]
      gcongr
    have h2 : 128*D^2/(m^4*β)*Real.log n^2 < (n:ℝ)/2 := by
      have := mul_lt_mul_of_pos_right hr' hn0
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one] at this
      linarith
    linarith
  -- the tap radius
  let e := 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) +
    (A*b^l/(1-b))/m^2)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hsqn : (Real.sqrt n)⁻¹ = (n:ℝ)^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
  have he : e ≤ Real.sqrt l*E₂*(n:ℝ)^(-(1/2):ℝ) := by
    have hTpos : 0 < ((n-l : ℕ) : ℝ) := by linarith
    have h1 : 2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) ≤
        4/(m^2*Real.sqrt β)*(n:ℝ)^(-(1/2):ℝ) := by
      rw [← hsqn]
      have hs : Real.sqrt (n:ℝ) * Real.sqrt β ≤ Real.sqrt 2 * Real.sqrt (((n-l : ℕ) : ℝ)*β) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_right hThalf hβ.le
        linarith
      have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have key : Real.sqrt 2 * (Real.sqrt n * Real.sqrt β) ≤
          2 * Real.sqrt (((n-l : ℕ) : ℝ)*β) := by
        have := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)
        calc _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (((n-l : ℕ) : ℝ)*β)) := this
          _ = _ := by rw [← mul_assoc, h22]
      have hpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
      have hpb : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
      have hpT : 0 < Real.sqrt (((n-l : ℕ) : ℝ)*β) := Real.sqrt_pos.2 (by positivity)
      rw [show 4/(m^2*Real.sqrt β)*(Real.sqrt (n:ℝ))⁻¹ =
        4/(m^2*(Real.sqrt n*Real.sqrt β)) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        2*Real.sqrt 2*(m^2*(Real.sqrt n*Real.sqrt β)) =
            2*m^2*(Real.sqrt 2*(Real.sqrt n*Real.sqrt β)) := by ring
        _ ≤ 2*m^2*(2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by ring
    have h2 : (A*b^l/(1-b))/m^2 ≤ A/((1-b)*m^2)*(n:ℝ)^(-(1/2):ℝ) := by
      rw [show (A*b^l/(1-b))/m^2 = A/((1-b)*m^2)*b^l by field_simp]
      exact mul_le_mul_of_nonneg_left hbl (by positivity)
    have h12 := add_le_add h1 h2
    calc
      e ≤ 8*Real.sqrt l*(4/(m^2*Real.sqrt β)*(n:ℝ)^(-(1/2):ℝ) +
          A/((1-b)*m^2)*(n:ℝ)^(-(1/2):ℝ)) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = _ := by dsimp only [E₂]; ring
  -- extrapolation exponents
  have hfo := fit_order_bounds b n hb hb1 hn1
  obtain ⟨hratiol, hinvl⟩ := logarithmic_horizon_extrapolation n b f l hn1'.le hb hbf hf
    hfo.2.1 hfo.2.2
  set γ := Real.log (f/b)/Real.log (1/b) with hγ
  have hpow : (n:ℝ)^((1-γ)/2) * (n:ℝ)^(-(1/2):ℝ) = (n:ℝ)^(-γ/2) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hnγ : 0 ≤ (n:ℝ)^(-γ/2) := by positivity
  have hfirst : Real.sqrt l*(f^l)⁻¹*e ≤ (D*E₂*f⁻¹)*Real.log n*(n:ℝ)^(-γ/2) := by
    calc
      _ ≤ Real.sqrt l*(f⁻¹*(n:ℝ)^((1-γ)/2))*(Real.sqrt l*E₂*(n:ℝ)^(-(1/2):ℝ)) := by
        gcongr
      _ = (Real.sqrt l*Real.sqrt l)*E₂*f⁻¹*((n:ℝ)^((1-γ)/2)*(n:ℝ)^(-(1/2):ℝ)) := by ring
      _ = (l:ℝ)*E₂*f⁻¹*(n:ℝ)^(-γ/2) := by rw [Real.mul_self_sqrt hl0.le, hpow]
      _ ≤ (D*Real.log n)*E₂*f⁻¹*(n:ℝ)^(-γ/2) := by gcongr
      _ = _ := by ring
  let tail := A/f*(b/f)^l/(1-b/f)
  have htail0 : 0 ≤ tail := by dsimp [tail]; positivity
  have htail : tail ≤ T'*Real.log n*(n:ℝ)^(-γ/2) := by
    calc
      tail = T'*(b/f)^l := by dsimp [tail, T']; ring
      _ ≤ T'*(n:ℝ)^(-γ/2) := mul_le_mul_of_nonneg_left hratiol hT'
      _ ≤ T'*(Real.log n*(n:ℝ)^(-γ/2)) := by
        gcongr
        exact le_mul_of_one_le_left hnγ hlog
      _ = _ := by ring
  have hw : Real.sqrt l*(f^l)⁻¹*e+tail ≤ H*Real.log n*(n:ℝ)^(-γ/2) := by
    have := add_le_add hfirst htail
    dsimp [H]
    linarith
  obtain ⟨hE0, hEK, hw0⟩ :=
    reconstruction_radius_of_transform l a f e tail mm q W B hl hf0 hf.le he0 htail0 hmm hq hW hB
  have hJ1 : H ≤ J := by dsimp [J]; nlinarith only [mul_nonneg hG hH]
  have hJ2 : G*H ≤ J := by dsimp [J]; nlinarith only [hH]
  have hu : 0 ≤ Real.log n*(n:ℝ)^(-γ/2) := mul_nonneg hlogn0 hnγ
  have heC : e ≤ (E₂+1)*Real.sqrt l*(n:ℝ)^(-(1/2):ℝ) := by
    have h0 : 0 ≤ Real.sqrt l*(n:ℝ)^(-(1/2):ℝ) := by positivity
    calc
      e ≤ Real.sqrt l*E₂*(n:ℝ)^(-(1/2):ℝ) := he
      _ = E₂*(Real.sqrt l*(n:ℝ)^(-(1/2):ℝ)) := by ring
      _ ≤ (E₂+1)*(Real.sqrt l*(n:ℝ)^(-(1/2):ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) h0
      _ = _ := by ring
  refine ⟨hl, hln, hthr, he0, heC, htail0, ?_, hE0, ?_⟩
  · calc
      _ ≤ H*Real.log n*(n:ℝ)^(-γ/2) := hw
      _ = H*(Real.log n*(n:ℝ)^(-γ/2)) := by ring
      _ ≤ J*(Real.log n*(n:ℝ)^(-γ/2)) := mul_le_mul_of_nonneg_right hJ1 hu
      _ = _ := by ring
  · calc
      _ ≤ G*(Real.sqrt l*(f^l)⁻¹*e+tail) := hEK
      _ ≤ G*(H*Real.log n*(n:ℝ)^(-γ/2)) := mul_le_mul_of_nonneg_left hw hG
      _ = (G*H)*(Real.log n*(n:ℝ)^(-γ/2)) := by ring
      _ ≤ J*(Real.log n*(n:ℝ)^(-γ/2)) := mul_le_mul_of_nonneg_right hJ2 hu
      _ = _ := by ring


/-- The omitted equilibrium tap mass beyond lag `l` is at most `A b^l/(1-b)`. -/
theorem tap_tail_mass_le (φ : ℕ → ℝ) (A b : ℝ) (l : ℕ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hφ : ∀ j, |φ j| ≤ A*b^j) :
    (∑' j, ‖φ (l+j)‖) ≤ A*b^l/(1-b) := by
  have hg : Summable (fun j : ℕ => A*b^l*b^j) :=
    (summable_geometric_of_lt_one hb hb1).mul_left _
  have hle (j : ℕ) : ‖φ (l+j)‖ ≤ A*b^l*b^j := by
    rw [Real.norm_eq_abs, mul_assoc, ← pow_add]; exact hφ _
  have hs : Summable (fun j => ‖φ (l+j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  refine (hs.tsum_le_tsum hle hg).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hb hb1, div_eq_mul_inv]

/-- Step 1 of Theorem 7.3(iv) for one finite population, at any fit order:
the least-squares taps of the pre-cut equilibrium record are within the explicit
radius except with probability `2β`. -/
theorem population_ols_event {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (n l : ℕ)
    (hl : 0 < l) (hln : l < n) (ψ : ℕ → ℝ) (a t c b μ f D U m σ ρ β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hD : D ∈ Icc f 1) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hm : 0 < m) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hβ : 0 < β)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
      populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k))
    (hbudget : a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m)
    (hT : 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ)) :
    let A := 1+(c/t)*(U/μ)
    let taps : EuclideanSpace ℝ (Fin l) :=
      WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧
        ‖olsFit n l y - taps‖ ≤ 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) +
          (A*b^l/(1-b))/m^2))} ≤ 2*β := by
  intro A taps
  let I := dealerImpact a t c
  let φ := populationTap s w r D a (I D)
  have hD0 : 0 < D := by linarith [hD.1]
  have hU0 : 0 ≤ U := (Finset.sum_nonneg hw).trans hU
  have hφ : ∀ j, |φ j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb hμ hf hfμ hD hU hw hr
  have hφs : Summable (fun j => ‖φ j‖) :=
    ((summable_geometric_of_lt_one hb hb1).mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact hφ j)
  have hI : 0 ≤ I D := mul_nonneg hD0.le
    (div_nonneg hc.le (ht.le.trans (dealer_den_band a t f D ha ht hf hD).1))
  have hslack : (∑' j, ‖φ j‖) ≤ 1-m := by
    have hp := finite_population_ar_budget s w r a D (I D) b hD0 ha (by linarith [hD.1])
      hI hb1 (by linarith [hD.1]) hw hr
    exact hp.le.trans hbudget
  have h := causal_ols_tap_rate n l hl hln φ ψ ρ m σ β hρ hρ1 hm hσ hβ hφs hslack hψ hψ0 hrec hT
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  refine ⟨hgood.1, hgood.2.trans ?_⟩
  have htm := tap_tail_mass_le φ A b l hb hb1 hφ
  gcongr

/-- The least-squares estimator of Theorem 7.3(iv) on a pricing-error record:
least squares on `l` own lags, then the reconstruction of the Stieltjes
transform, the largest-root search on `[floor, 1]` and the post-cut budget
formula (`priceCutFromFit`, Revision 32). A singular sample Gram matrix or a
failed root search abstains (`none`); a full cut returns the known budget. -/
noncomputable def errorCutFromRecord (n l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n))
    (a θ floor : ℝ) (impact : ℝ → ℝ) : Option ℝ := by
  classical
  exact if θ = 0 then some a else
    if (olsGram n l y).PosDef then priceCutFromFit hl (olsFit n l y) a θ floor impact else none

/-- **Tap error of Theorem 7.3(iv), Step 1, uniform over finite populations.**
At the fit order `L = ⌈log T/(2 log(1/r̄))⌉`, the least-squares taps of the
pre-cut equilibrium pricing-error record satisfy `E_φ ≤ C √L T^{-1/2}` with
probability at least `1 - β`, with one constant `C` for every finite population
with weights in `[0, U]`, memories in `[0, b]`, pre-cut root in `[f, 1]` and
effective budget at most `1 - m`. -/
theorem equilibrium_tap_error_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, 0 < fitOrder b n ∧ fitOrder b n < n ∧
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ → D ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) →
      a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m →
      let l := fitOrder b n
      let taps : EuclideanSpace ℝ (Fin l) :=
        WithLp.toLp 2 (fun j => populationTap s w r D a (dealerImpact a t c D) j.val)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ ((olsGram n l y).PosDef ∧
          ‖olsFit n l y - taps‖ ≤ C*Real.sqrt l*(n:ℝ)^(-(1/2):ℝ))} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 := hbf.trans hf1
  obtain ⟨ρ, hρ, henvelope⟩ := uniform_population_inverse_envelope a t c b μ f U m
    ha ht hc hb.le hb1 hμ hf hfμ hU hm
  have hρ0 := hb.trans hρ.1
  let A := 1+(c/t)*(U/μ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨J, hJ, C, hC, hbounds⟩ := eventual_error_reconstruction b (β/2) m A a f 1 0 0 0
    hb hbf hf1 (by positivity) (by linarith) hm hA one_pos le_rfl le_rfl le_rfl
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbounds] with n hn
  obtain ⟨hl, hln, hthr, _, heC, _⟩ := hn
  refine ⟨hl, hln, ?_⟩
  intro ι s w r D σ ψ hσ hD hUW hw hr h0 hrec hbudget
  dsimp only
  have hev := population_ols_event s w r n (fitOrder b n) hl hln ψ a t c b μ f D U m σ ρ (β/2)
    ha ht hc hb.le hb1 hμ hf hfμ hD hUW hw hr hm hσ hρ0.le hρ.2 (by positivity)
    (henvelope s w r D ψ hD hUW hw hr hbudget h0 hrec) h0 hrec hbudget hthr
  refine (measureReal_mono ?_).trans (hev.trans (le_of_eq (by ring)))
  intro y hy hgood
  apply hy
  exact ⟨hgood.1, hgood.2.trans heC⟩

set_option maxHeartbeats 1400000 in
/-- **Theorem 7.3(iv), finite populations, end to end.** Least squares on
`L = ⌈log T/(2 log(1/r̄))⌉` own lags of one stationary Gaussian record of the
pre-cut principal equilibrium's pricing error, the reconstruction of `S_M` on the
search interval `[f, 1]`, the largest-root search for the post-cut residual and
the budget formula give, with probability at least `1 - β`,
`|Ŝ*_θ - S*_θ| ≤ J (log T) T^{-γ/2}`, `γ = log((r̄+μ)/r̄)/log(1/r̄)`.
The constant `J` and the threshold on `T` are the same for every finite
population with weights in `[0,U]` of total at least `M`, memories in `[0,r̄]`,
pre-cut root `D ∈ [f,1]` and post-cut root `R ∈ [f,1]` with `f ≤ R - δ`,
residual slope at least `ν` on `[R-δ,1]`, effective budget at most `1-m`, and any
innovation variance; they do not depend on the number of groups or on the
spacing of their memories. Here `f` is the search floor, `r̄ + μ ≤ f`, and the
dealer primitives enter through `a, t, c`. -/
theorem uniform_finite_population_error_rate
    (a t c θ b μ f δ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (D R σ : ℝ) (ψ : ℕ → ℝ),
      0 < σ →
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
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))
      let γ := Real.log ((b+μ)/b)/Real.log (1/b)
      P.real {y | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) hl y a θ f (dealerImpact a t c)
          = some est ∧
        |est-priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
          J*Real.log n*(n:ℝ)^(-γ/2)} ≤ β := by
  have hbf : b < f := by linarith
  have hb1 := hbf.trans hf1
  have hf0 := hb.trans hbf
  have hU0 := hM.le.trans hU
  obtain ⟨ρ,hρ,henvelope⟩ := uniform_population_inverse_envelope a t c b μ f U m
    ha ht hc hb.le hb1 hμ hf hfμ hU0 hm
  have hρ0 := hb.trans hρ.1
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
  let γf := Real.log (f/b)/Real.log (1/b)
  let γ := Real.log ((b+μ)/b)/Real.log (1/b)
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
  obtain ⟨J,hJ,_,_,hbounds⟩ := eventual_error_reconstruction b (β/2) m A a f
    (c*t/2) q W B hb hbf hf1 (by positivity) (by linarith) hm hA (by positivity) hq hW hB
  refine ⟨(G+1)*J,by positivity,?_⟩
  have hg : 0 < γf/2 := by dsimp [γf]; exact half_pos (extrapolation_power_pos b f hb hbf hf1)
  have hγle : γ ≤ γf := search_floor_exponent_mono b (b+μ) f hb hb1 (by linarith) hfμ
  have hlim : Tendsto (fun n : ℕ => J*((Real.log n)^(1:ℝ)*(n:ℝ)^(-(γf/2)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_power_decay 1 (γf/2) hg).const_mul J
  have hroom := hlim.eventually (gt_mem_nhds (show 0 < min 1 (min (M/2) (gap/V)) from
    lt_min one_pos (lt_min (by positivity) (div_pos hgap hV))))
  filter_upwards [hbounds,hroom,eventually_gt_atTop (1:ℕ)] with n hn hsmall hn1
  obtain ⟨hl,hln,hthr,he0,_,ht0,hwb,hE0,hEb⟩ := hn
  refine ⟨hl,?_⟩
  intro ι s w r D R σ ψ hσ hD hR hleft hMW hUW hw hr hPre hPost hSlope h0 hrec hbudget
  dsimp only
  let l := fitOrder b n
  let e := 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*(β/2))) +
    (A*b^l/(1-b))/m^2)
  let tail := A/f*(b/f)^l/(1-b/f)
  let E := reconstructionRadius l a f e tail (c*t/2) q W B
  let u := Real.log n*(n:ℝ)^(-γf/2)
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1.le
  have hu : 0 ≤ u := by
    have : 0 ≤ Real.log n := Real.log_nonneg hn1'
    dsimp [u]; positivity
  have hJu : J*Real.log n*(n:ℝ)^(-γf/2) = J*u := by dsimp [u]; ring
  have hsmall' : J*u < min 1 (min (M/2) (gap/V)) := by
    have := hsmall
    rw [Real.rpow_one, ← neg_div] at this
    exact this
  have hEJ : E ≤ J*u := hEb.trans_eq hJu
  have hroom1 : Real.sqrt l*(f^l)⁻¹*e+tail ≤ 1 :=
    (hwb.trans_eq hJu).trans (hsmall'.trans_le (min_le_left _ _)).le
  have hroom2 : E ≤ M/2 := hEJ.trans
    ((hsmall'.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le)
  have hroom3 : V*E ≤ gap := by
    have hh : E ≤ gap/V := hEJ.trans
      ((hsmall'.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
    rw [mul_comm]
    exact (le_div_iff₀ hV).1 hh
  have hΔ : 2*(K*E)/ν = V*E := by dsimp [V]; ring
  have hΔgap : 2*(K*E)/ν ≤ gap := hΔ.le.trans hroom3
  -- the tap event
  have hev := population_ols_event s w r n l hl hln ψ a t c b μ f D U m σ ρ (β/2)
    ha ht hc hb.le hb1 hμ hf hfμ hD hUW hw hr hm hσ hρ0.le hρ.2 (by positivity)
    (henvelope s w r D ψ hD hUW hw hr hbudget h0 hrec) h0 hrec hbudget hthr
  have hφ : ∀ j, |populationTap s w r D a (dealerImpact a t c D) j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb.le hμ hf hfμ hD hUW hw hr
  refine (measureReal_mono ?_).trans (hev.trans (le_of_eq (by ring)))
  intro y hy hgood
  apply hy
  obtain ⟨hpd, hfit⟩ := hgood
  obtain ⟨est, hest, herr⟩ := price_cut_finite_population_fit s w r hl (olsFit n l y)
    a t c θ b μ f D R δ ν M U A e ha ht hc hθ hb.le hf hfμ hμ hD hR hδ hleft hν hM hA
    hMW hUW hw hr hPre hPost hSlope hφ hfit hroom1 hroom2 hΔgap
  refine ⟨est, ?_, herr.trans ?_⟩
  · unfold errorCutFromRecord
    rw [ite_eq_right_of_eq_false _ _ (eq_false hθ.ne'), ite_eq_left_of_eq_true _ _ (eq_true hpd)]
    exact hest
  · change (|a| *(2*(K*E)/ν)/f^2)*((H+E)/(M/2))+
      (1+|a|/f)*(E/(M/2)+H*(E+L*(2*(K*E)/ν))/(M/2)^2) ≤ _
    rw [hΔ]
    refine (budget_radius_of_reconstruction a f M H L V E hf0 hM hV.le hE0 hroom2).trans ?_
    have hmono : (n:ℝ)^(-γf/2) ≤ (n:ℝ)^(-γ/2) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
    calc
      G*E ≤ G*(J*u) := mul_le_mul_of_nonneg_left hEJ hG
      _ ≤ ((G+1)*J)*u := by nlinarith only [mul_nonneg hJ.le hu]
      _ = ((G+1)*J*Real.log n)*(n:ℝ)^(-γf/2) := by dsimp [u]; ring
      _ ≤ ((G+1)*J*Real.log n)*(n:ℝ)^(-γ/2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)


/-! ## Theorem 6.2: one passive pricing-error record -/

/-- Feedback kernel `k_j = ∑ᵢ wᵢ rᵢ^j` of a finite population. -/
noncomputable def kernelTap {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, w i * r i ^ j

/-- Autoregressive coefficients of the passive record of (1) with `v ≡ 0`:
`x_t = (a + κk₀) x_{t-1} + ∑_{j ≥ 1} κ k_j x_{t-1-j} + ε_t`. -/
noncomputable def passiveAR {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a else 0) + κ * kernelTap s w r j

/-- Least-squares coefficients `θ̂` of `x_t - a x_{t-1}` on `(x_{t-1}, …, x_{t-l})`.
Since `x_{t-1}` is the first regressor, the cross moments of the shifted response
are the sample cross moments minus `a` times the first Gram column. -/
noncomputable def passiveThetaFit (n l : ℕ) (hl : 0 < l) (a : ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y)⁻¹
    (olsTarget n l y - a • WithLp.toLp 2 (fun i => olsGram n l y i ⟨0, hl⟩))

/-- The first Gram column is the sample cross moment with `x_{t-1}`. -/
theorem passive_target_column (n l : ℕ) (hl : 0 < l) (y : Fin n → ℝ) (i : Fin l) :
    olsGram n l y i ⟨0, hl⟩ =
      (∑ k : Fin (n-l), y (rowIdx k i.succ) * y ⟨k.val + l - 1, by omega⟩) /
        ((n-l : ℕ) : ℝ) := by
  simp only [olsGram, windowProduct]
  congr 1

/-- On a positive-definite Gram matrix the shifted regression equals the
unshifted one minus `a` in the first coordinate. -/
theorem passive_theta_fit_eq (n l : ℕ) (hl : 0 < l) (a : ℝ) (y : Fin n → ℝ)
    (hpd : (olsGram n l y).PosDef) :
    passiveThetaFit n l hl a y = olsFit n l y - a • EuclideanSpace.single ⟨0, hl⟩ (1:ℝ) := by
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  have hunit : IsUnit (olsGram n l y).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hcol : (WithLp.toLp 2 (fun i => olsGram n l y i ⟨0, hl⟩) : EuclideanSpace ℝ (Fin l)) =
      M (olsGram n l y) (EuclideanSpace.single ⟨0, hl⟩ (1:ℝ)) := by
    ext i
    simp [M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hinv : M (olsGram n l y)⁻¹ (M (olsGram n l y) (EuclideanSpace.single ⟨0, hl⟩ (1:ℝ))) =
      EuclideanSpace.single ⟨0, hl⟩ (1:ℝ) := by
    have h1 : M (olsGram n l y)⁻¹ * M (olsGram n l y) = 1 := by
      rw [← map_mul, Matrix.nonsing_inv_mul _ hunit, map_one]
    change (M (olsGram n l y)⁻¹ * M (olsGram n l y)) _ = _
    rw [h1]; rfl
  unfold passiveThetaFit olsFit
  rw [hcol, map_sub, map_smul, hinv]

theorem passive_ar_nonneg {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, 0 ≤ r i) (j : ℕ) :
    0 ≤ passiveAR s w r a κ j := by
  unfold passiveAR kernelTap
  have : 0 ≤ ∑ i ∈ s, w i * r i ^ j :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hr i hi) _)
  split <;> positivity

theorem kernel_tap_le {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (rbar Wbar : ℝ)
    (hrbar : 0 ≤ rbar) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (j : ℕ) : kernelTap s w r j ≤ Wbar * rbar^j := by
  unfold kernelTap
  calc
    _ ≤ ∑ i ∈ s, w i * rbar^j := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i hi).1 (hr i hi).2 _) (hw i hi)
    _ = (∑ i ∈ s, w i) * rbar^j := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (pow_nonneg hrbar _)


theorem passive_ar_hasSum {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 1 ∧ r i < 1) :
    HasSum (passiveAR s w r a κ) (a + κ * ∑ i ∈ s, w i / (1 - r i)) := by
  unfold passiveAR kernelTap
  refine (hasSum_ite_eq 0 a).add ?_
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine hasSum_sum fun i hi => ?_
  have hg := (hasSum_geometric_of_lt_one (hr i hi).1.1 (hr i hi).2).mul_left (κ * w i)
  convert hg using 1
  · funext j; ring
  · rw [div_eq_mul_inv]; ring

/-- Absolute value of a coordinate sum by the Euclidean norm. -/
theorem abs_sum_le_sqrt_card_norm {l : ℕ} (v : EuclideanSpace ℝ (Fin l)) :
    |∑ j, v j| ≤ Real.sqrt l * ‖v‖ := by
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin l)) (fun _ => (1:ℝ)) (fun j => v j)
  simpa [mul_comm] using this

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.2 (finite-sample statement).** A positive finite population with
known `(a, κ)`, `a ≥ 0`, `κ > 0`, budget `S = a + κ ∑ wᵢ/(1-rᵢ) ≤ 1-m`, memories in
`[0, r̄]` and total weight at most `W̄` is observed through one stationary Gaussian
record `x_{1-L}, …, x_T` (length `n = T + L`) of (1) with `v ≡ 0`, any news
variance `σ > 0`. Let `θ̂` be the least-squares coefficients of `x_t - a x_{t-1}`
on `(x_{t-1}, …, x_{t-L})`, `k̂ = θ̂/κ`, `Ŝ = a + ∑_{j<L} θ̂_j`. If
`T ≥ 128 L²/(m⁴β)`, then with probability at least `1 - 2β`
`‖k̂ - k_{0:L-1}‖ ≤ (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)` and
`|Ŝ - S| ≤ κ√L‖k̂ - k_{0:L-1}‖ + ρ_L`, with `ρ_L = κ W̄ r̄^L/(1-r̄)`.
The news variance does not enter. (The constant of the score term differs from
the manuscript's `1/(m√(Tβ))`; see the correspondence note.) -/
theorem passive_record_rate {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    let T : ℝ := ((n-L : ℕ) : ℝ)
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a + κ * ∑ i ∈ s, w i / (1 - r i)
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => kernelTap s w r j.val)
    let khat := fun y : EuclideanSpace ℝ (Fin n) => κ⁻¹ • passiveThetaFit n L hL a y
    let Shat := fun y : EuclideanSpace ℝ (Fin n) => a + ∑ j, passiveThetaFit n L hL a y j
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ (‖khat y - k‖ ≤ 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2) ∧
        |Shat y - S| ≤ κ*Real.sqrt L*‖khat y - k‖ + ρL)} ≤ 2*β := by
  intro T ρL S k khat Shat
  let φ := passiveAR s w r a κ
  have hφ0 : ∀ j, 0 ≤ φ j := passive_ar_nonneg s w r a κ ha hκ.le hw (fun i hi => (hr i hi).1)
  have hr' : ∀ i ∈ s, r i ∈ Icc 0 1 ∧ r i < 1 := fun i hi =>
    ⟨⟨(hr i hi).1, ((hr i hi).2.trans hrbar.le)⟩, (hr i hi).2.trans_lt hrbar⟩
  have hsum : HasSum φ S := passive_ar_hasSum s w r a κ hr'
  have hφs : Summable (fun j => ‖φ j‖) := by
    simpa only [Real.norm_of_nonneg (hφ0 _)] using hsum.summable
  have hslack : (∑' j, ‖φ j‖) ≤ 1-m := by
    simp only [Real.norm_of_nonneg (hφ0 _)]
    rw [hsum.tsum_eq]; exact hS
  have hWbar : 0 ≤ Wbar := (Finset.sum_nonneg hw).trans hW
  let A := a + κ*Wbar
  have hgeo : ∀ j, |φ j| ≤ A*rbar^j := by
    intro j
    rw [abs_of_nonneg (hφ0 j)]
    have hk := kernel_tap_le s w r rbar Wbar hrbar0 hw hr hW j
    simp only [φ, passiveAR, A]
    split
    · subst j; simp only [pow_zero, mul_one] at hk ⊢
      nlinarith
    · have : 0 ≤ a*rbar^j := by positivity
      nlinarith
  obtain ⟨ρ, hρ, hweighted⟩ := uniform_weighted_ar_budget A rbar m (by positivity) hrbar0 hrbar hm
  have hψ : ∀ j, |ψ j| ≤ ρ^j :=
    causal_inverse_geometric_envelope φ ψ ρ (hrbar0.trans_lt hρ.1) hψ0 hrec
      (hweighted φ (by simpa only [Real.norm_eq_abs] using hφs)
        (by simpa only [Real.norm_eq_abs] using hslack) hgeo)
  have h := causal_ols_tap_rate n L hL hLn φ ψ ρ m σ β (hrbar0.trans hρ.1.le) hρ.2 hm hσ hβ
    hφs hslack hψ hψ0 hrec hT
  -- omitted tap mass
  have htailb : (∑' j, ‖φ (L+j)‖) ≤ ρL := by
    have hle (j : ℕ) : ‖φ (L+j)‖ ≤ κ*Wbar*rbar^L*rbar^j := by
      rw [Real.norm_of_nonneg (hφ0 _)]
      simp only [φ, passiveAR, show L + j ≠ 0 by omega, ite_false, zero_add]
      have := kernel_tap_le s w r rbar Wbar hrbar0 hw hr hW (L+j)
      calc κ * kernelTap s w r (L+j) ≤ κ*(Wbar*rbar^(L+j)) :=
            mul_le_mul_of_nonneg_left this hκ.le
        _ = _ := by rw [pow_add]; ring
    have hg : Summable (fun j : ℕ => κ*Wbar*rbar^L*rbar^j) :=
      (summable_geometric_of_lt_one hrbar0 hrbar).mul_left _
    have hs : Summable (fun j => ‖φ (L+j)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
    refine (hs.tsum_le_tsum hle hg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hrbar0 hrbar]
    simp only [ρL]; ring
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  obtain ⟨hpd, hfit⟩ := hgood
  let taps : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => φ j.val)
  have hθ : passiveThetaFit n L hL a y - κ • k = olsFit n L y - taps := by
    rw [passive_theta_fit_eq n L hL a y hpd]
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, taps, k, φ, passiveAR,
      PiLp.single_apply]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (by rw [h1]) h2
    · exact absurd (Fin.ext h2) h1
    · ring
  have hkdiff : khat y - k = κ⁻¹ • (olsFit n L y - taps) := by
    rw [← hθ, smul_sub, inv_smul_smul₀ hκ.ne']
  have hrad : ‖olsFit n L y - taps‖ ≤
      8*Real.sqrt L*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2) := by
    refine hfit.trans ?_
    gcongr
  have hk : ‖khat y - k‖ = κ⁻¹ * ‖olsFit n L y - taps‖ := by
    rw [hkdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
  constructor
  · rw [hk]
    calc κ⁻¹ * ‖olsFit n L y - taps‖ ≤
          κ⁻¹ * (8*Real.sqrt L*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2)) :=
        mul_le_mul_of_nonneg_left hrad (inv_nonneg.2 hκ.le)
      _ = _ := by ring
  · -- budget step
    have hsplit : S = (∑ j ∈ Finset.range L, φ j) + ∑' j, φ (L+j) := by
      rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add L]
      congr 1
      exact tsum_congr fun j => by rw [add_comm]
    have he0 : ∑ j : Fin L, (a • EuclideanSpace.single (⟨0, hL⟩ : Fin L) (1:ℝ)) j = a := by
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    have htaps : ∑ j : Fin L, taps j = ∑ j ∈ Finset.range L, φ j :=
      Fin.sum_univ_eq_sum_range (fun j => φ j) L
    have hθs : ∑ j, passiveThetaFit n L hL a y j =
        ∑ j, (olsFit n L y - taps) j + ∑ j ∈ Finset.range L, φ j - a := by
      rw [passive_theta_fit_eq n L hL a y hpd, ← htaps]
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      rw [he0]
      ring
    have hdiff : Shat y - S = ∑ j, (olsFit n L y - taps) j - ∑' j, φ (L+j) := by
      change a + ∑ j, passiveThetaFit n L hL a y j - S = _
      rw [hθs, hsplit]
      ring
    have hcs := abs_sum_le_sqrt_card_norm (olsFit n L y - taps)
    have hρ0 : 0 ≤ ∑' j, φ (L+j) := tsum_nonneg fun j => hφ0 _
    have hρle : ∑' j, φ (L+j) ≤ ρL := by
      simpa only [Real.norm_of_nonneg (hφ0 _)] using htailb
    have hkk : ‖olsFit n L y - taps‖ = κ*‖khat y - k‖ := by
      rw [hk, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    rw [hdiff]
    calc |∑ j, (olsFit n L y - taps) j - ∑' j, φ (L+j)|
        ≤ |∑ j, (olsFit n L y - taps) j| + |∑' j, φ (L+j)| := abs_sub _ _
      _ ≤ Real.sqrt L*‖olsFit n L y - taps‖ + ρL := by
        rw [abs_of_nonneg hρ0]; exact add_le_add hcs hρle
      _ = _ := by rw [hkk]; ring


/-- **The record law is the law of the actual stationary process.** For
independent `N(0,σ)` innovations on any probability space and an absolutely
summable causal filter `ψ`, the stationary pricing error
`x_t = ∑_j ψ_j e_{t-j}` (an `L²` series) has, at any `n` consecutive dates, the
centred Gaussian law with covariance section `innovationCovariance ψ σ`.
Hence the probability statements above, made on that law, are statements about
the record of the actual process. -/
theorem actual_error_record_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σ : NNReal)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) μ)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) (offset : ℤ)
    (hS : (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ)).PosSemidef) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ j • innov (t-(j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X (offset+i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ)) := by
  intro X
  classical
  have hX := Paper1Revision29.centered_gaussian_filter_law μ innov σ hind hLaw ψ hψ
  let t : Fin n → ℤ := fun i => offset + i.val
  let Y := fun i : Fin n => X (t i)
  have hy (i : Fin n) : MemLp (Y i) 2 μ := Lp.memLp _
  have hg : HasGaussianLaw (fun ω => WithLp.toLp 2 (fun i : Fin n => Y i ω)) μ := by
    let L : ((Finset.univ.image t) → ℝ) →L[ℝ] Fin n → ℝ :=
      { toFun x i := x ⟨t i, by simp⟩
        map_add' x y := by ext; simp
        map_smul' m x := by ext; simp }
    let toEuclidean :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    exact ((hX.1.hasGaussianLaw _).map L).map toEuclidean
  have hMean : (∫ ω, WithLp.toLp 2 (fun i : Fin n => Y i ω) ∂μ : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    let ev : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    change ev (∫ ω, WithLp.toLp 2 (fun i => Y i ω) ∂μ) = 0
    rw [← ev.integral_comp_comm hg.integrable]
    exact hX.2.1 _
  refine Paper1Revision31.centered_gaussian_record_law_of_covariance μ Y hy hg hMean _ hS ?_
  intro i j
  rw [hX.2.2]
  simp only [Paper1Revision27.covarianceSection, innovationCovariance, t]
  congr 1
  funext a; congr 1; funext b
  congr 1
  apply propext
  constructor <;> intro h <;> linarith


/-- The causal impulse response of an autoregression, by the convolution
recursion. It shows that the impulse-response hypotheses `ψ 0 = 1` and the
recursion used above are always satisfiable (and determine `ψ`). -/
noncomputable def causalInverse (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ j : Fin (n+1), φ j * causalInverse φ (n - j)
decreasing_by omega

theorem causal_inverse_spec (φ : ℕ → ℝ) :
    causalInverse φ 0 = 1 ∧
    ∀ n, causalInverse φ (n+1) =
      ∑ j ∈ Finset.range (n+1), φ j * causalInverse φ (n - j) := by
  refine ⟨by rw [causalInverse], fun n => ?_⟩
  rw [causalInverse]
  exact Fin.sum_univ_eq_sum_range (fun j => φ j * causalInverse φ (n - j)) (n+1)

/-- A full cut (`θ = 0`) returns the known budget `ā`. -/
theorem full_cut_error_budget (n l : ℕ) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin n))
    (a f : ℝ) (impact : ℝ → ℝ) :
    errorCutFromRecord n l hl y a 0 f impact = some a := by
  simp [errorCutFromRecord]

end Paper1Revision40
