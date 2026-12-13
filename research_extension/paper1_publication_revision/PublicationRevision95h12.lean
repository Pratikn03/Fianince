import PublicationRevision95h9
import PublicationRevision95h11

/-!
# Paper 1, Revision 95H, part 12: Proposition S20.1(i)-(ii), final statements

* `supp_S20_1_i_records`, `supp_S20_1_ii_records`: `N` impulse-response records and a reference sample of length `n`:
  the rate `n^{-1/2} + σ N^{-1/2}` at a lag depth of order `1 + log(√N/σ)`.
* `supp_S20_1_i_series`, `supp_S20_1_ii_split`: the incidence of a small charge and of a longer cycle **at** a small
  charge (the old scale already contains the charge) as a square-summable power series, plus `(1 - A_h)/(1 - r)` for
  the cycle.
* `supp_S20_1_ii_example`: a negative net reduction in numbers.
* `test_of_estimator`: an estimator within half the gap in both populations gives a test, so that the lower bound on
  the number of records in (iii) and (iv) applies to estimating the reduction.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95H

open Paper1Revision84 Paper1Revision85
open Paper1Revision95B (priceResp)

section Records

/-- **Response records and a reference sample, any cycle.** Known impact `κ` and persistence `a`. The population has
nonnegative weights, memories in `[0, r̄]` and budget at most `S̄ < 1`. The reference prices `x` have covariances `γ`
with `|γ_k| ≤ Γ ρ^k` and covariance matrices at least `f₀`; the reference sample `Z` is a stationary Gaussian record of
length `n` with these covariances; `Y` holds `N` records of the impulse response at dates `t < T` with normal noise of
variance `σ²`. The two samples may depend on each other. With `T` of order `1 + log(√N/σ)` the reduction net of
`(1 - A_h)(S - a)` is estimated with an error that exceeds `C (n^{-1/2} + σ N^{-1/2})` with probability at most `δ`;
`C` is chosen before `n, N, σ, T`, the population and the reference law. -/
theorem cycle_records_rate {Sb rb Γ ρ f₀ b κ : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hΓ : 0 < Γ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (hκ : 0 < κ) (h : ℕ) (hh : 0 < h) :
    ∃ νbar > 0, ∃ depth > 0, ∀ pers ν₀ ν : ℝ, 0 ≤ ν₀ → 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n N T : ℕ) → ℝ → ℝ → (Fin N × Fin T → ℝ) × (Fin n → ℝ) → ℝ, (∀ n N T σ a, Measurable (est n N T σ a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ (n N T : ℕ) (σ : ℝ≥0), 1 ≤ n → 1 ≤ N → 0 < σ →
        depth*(1+max 0 (Real.log (Real.sqrt N/σ))) ≤ T →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (w r : ι → ℝ)
          (a β : ℝ) (γ : ℕ → ℝ) (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (Y : Ω → Fin N × Fin T → ℝ)
          (Z : Ω → EuclideanSpace ℝ (Fin n)), LoopClass Sb rb Finset.univ w r a κ → β ≠ 0 → RefLaw Γ ρ f₀ γ →
          IsRef P x γ →
          (∀ i, IsSignal P x (r i) (y i)) → AEMeasurable Y P → AEMeasurable Z P → P.map Y =
          tapLaw N T (priceResp a κ w r) σ →
          P.map Z = multivariateGaussian 0 (Paper1Revision27.covarianceSection n (evenCov γ)) →
          P.real {ω | ¬ |est n N T σ a (Y ω, Z ω)-(deskReduction P β b pers ν₀ ν h Finset.univ w r κ y-
            (1-avgPersist pers h)*(κ*∑ i, w i/(1-r i)))| ≤ C*((Real.sqrt n)⁻¹+σ/Real.sqrt N)} ≤ δ := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  set q := max rb (1/2) with hq
  have hq0 : 0 < q := lt_max_of_lt_right (by norm_num)
  have hq1 : q < 1 := max_lt hrb1 (by norm_num)
  have hlq0 : 0 < Real.log (1/q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  obtain ⟨μ₀, hμ₀, hrate⟩ := tap_rate hSb0 hSb1 hrb0 hrb1 hΓ hρ0 hρ1 hf hb hκ h
  refine ⟨μ₀*h, by positivity, 3+1/Real.log (1/q), by positivity, fun pers ν₀ ν hν₀ hν hν1 => ?_⟩
  set A := avgPersist pers h with hA
  obtain ⟨B, hB, hrate⟩ := hrate (A*ν/h) (-(A*ν₀))
  refine ⟨fun n N T σ a p => tapEstimate B q (A*ν/h) (-(A*ν₀)) b (ν/h) h κ σ a n N T p.1 p.2,
    fun n N T σ a => tapEstimate_measurable _ _ _ _ _ _ _ _ _ _ _ _ _, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n N T σ hn hN hσ hT Ω _ P _ ι _ w r a β γ x y Y Z hL hβ hγ hx hy hYm hZm hYl hZl => ?_⟩
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hσ' : (0:ℝ) < σ := hσ
  have hdepth : depthOf q (σ/Real.sqrt N) < T := by
    have h1 : (depthOf q (σ/Real.sqrt N):ℝ)+1 ≤ (3+1/Real.log (1/q))*(1+max 0 (Real.log (Real.sqrt N/σ))) := by
      set L := Real.log (Real.sqrt N/σ) with hL
      have e : Real.log (1/(σ/Real.sqrt N)) = L := by rw [hL, one_div_div]
      have h2 : (depthOf q (σ/Real.sqrt N):ℝ) ≤ max 0 L/Real.log (1/q)+2 := by
        unfold depthOf
        rw [e]; push_cast
        have h3 : (⌈L/Real.log (1/q)⌉₊:ℝ) ≤ (⌈max 0 L/Real.log (1/q)⌉₊:ℝ) := by
          exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right (le_max_right _ _) hlq0.le)
        have h4 := (Nat.ceil_lt_add_one (div_nonneg (le_max_left 0 L) hlq0.le)).le
        linarith
      set m := max 0 L with hm
      have hm0 : 0 ≤ m := le_max_left _ _
      have e2 : (3+1/Real.log (1/q))*(1+m) = m/Real.log (1/q)+2+1+(1/Real.log (1/q)+3*m) := by field_simp; ring
      rw [e2]
      have : 0 ≤ 1/Real.log (1/q)+3*m := by positivity
      linarith
    have h5 : (depthOf q (σ/Real.sqrt N):ℝ)+1 ≤ T := h1.trans hT
    have h6 : depthOf q (σ/Real.sqrt N)+1 ≤ T := by exact_mod_cast h5
    omega
  obtain ⟨hcS, hD, hprob⟩ := hrate (ν/h) (by positivity) (by rw [div_le_iff₀ hh']; exact hν1) n N T σ hn hN hσ hdepth γ
      hγ
  have hred := analytic_part (κ := κ) (w := w) (s := Finset.univ) (fun i hi => (hL.mem i hi).2.trans_lt hrb1)
      fun i hi =>
    desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := ν₀) hΓ hρ0 hρ1 hf hγ hx (hy i) hh hβ hb hν₀ hν
        (hL.mem i hi).1
      ((hL.mem i hi).2.trans_lt hrb1) hD hcS
  have hred' : deskReduction P β b pers ν₀ ν h Finset.univ w r κ y-(1-A)*(κ*∑ i, w i/(1-r i)) =
      κ*∑ i, w i*ev (r i) (fitted (A*ν/h) (-(A*ν₀)) b (ν/h) h γ) := by
    unfold deskReduction
    rw [hred]; ring
  rw [hred']
  exact hprob P w r a Y Z hL hYm hZm hYl hZl

/-- **Proposition S20.1(i), response records and a reference sample.** A small quadratic charge `ν`, from no charge. -/
theorem supp_S20_1_i_records {Sb rb Γ ρ f₀ b κ : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hΓ : 0 < Γ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (hκ : 0 < κ) (pers : ℝ) :
    ∃ νbar > 0, ∃ depth > 0, ∀ ν : ℝ, 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n N T : ℕ) → ℝ → ℝ → (Fin N × Fin T → ℝ) × (Fin n → ℝ) → ℝ, (∀ n N T σ a, Measurable (est n N T σ a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ (n N T : ℕ) (σ : ℝ≥0), 1 ≤ n → 1 ≤ N → 0 < σ →
        depth*(1+max 0 (Real.log (Real.sqrt N/σ))) ≤ T →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (w r : ι → ℝ)
          (a β : ℝ) (γ : ℕ → ℝ) (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (Y : Ω → Fin N × Fin T → ℝ)
          (Z : Ω → EuclideanSpace ℝ (Fin n)), LoopClass Sb rb Finset.univ w r a κ → β ≠ 0 → RefLaw Γ ρ f₀ γ →
          IsRef P x γ →
          (∀ i, IsSignal P x (r i) (y i)) → AEMeasurable Y P → AEMeasurable Z P → P.map Y =
          tapLaw N T (priceResp a κ w r) σ →
          P.map Z = multivariateGaussian 0 (Paper1Revision27.covarianceSection n (evenCov γ)) →
          P.real {ω | ¬ |est n N T σ a (Y ω, Z ω)-deskReduction P β b pers 0 ν 1 Finset.univ w r κ y| ≤
            C*((Real.sqrt n)⁻¹+σ/Real.sqrt N)} ≤ δ := by
  obtain ⟨νbar, hνbar, depth, hdepth, hrate⟩ := cycle_records_rate hSb0 hSb1 hrb0 hrb1 hΓ hρ0 hρ1 hf hb hκ 1 one_pos
  refine ⟨νbar, hνbar, depth, hdepth, fun ν hν hν1 => ?_⟩
  obtain ⟨est, hest, hrate⟩ := hrate pers 0 ν le_rfl hν hν1
  refine ⟨est, hest, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n N T σ hn hN hσ hT Ω _ P _ ι _ w r a β γ x y Y Z h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have := hrate n N T σ hn hN hσ hT P w r a β γ x y Y Z h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [avgPersist_one, sub_self, zero_mul, sub_zero] at this
  exact this

/-- **Proposition S20.1(ii), response records and a reference sample.** The cycle is lengthened from `1` to `h` dates
at a small charge `ν`: the first component of the reduction has the rate of (i); for `ρ = 1` it is the whole reduction.
-/
theorem supp_S20_1_ii_records {Sb rb Γ ρ f₀ b κ : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1)
    (hΓ : 0 < Γ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (hκ : 0 < κ) (h : ℕ) (hh : 0 < h) :
    ∃ νbar > 0, ∃ depth > 0, ∀ pers ν : ℝ, 0 ≤ ν → ν ≤ νbar →
      ∃ est : (n N T : ℕ) → ℝ → ℝ → (Fin N × Fin T → ℝ) × (Fin n → ℝ) → ℝ, (∀ n N T σ a, Measurable (est n N T σ a)) ∧
      ∀ δ > 0, ∃ C > 0, ∀ (n N T : ℕ) (σ : ℝ≥0), 1 ≤ n → 1 ≤ N → 0 < σ →
        depth*(1+max 0 (Real.log (Real.sqrt N/σ))) ≤ T →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (w r : ι → ℝ)
          (a β : ℝ) (γ : ℕ → ℝ) (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (Y : Ω → Fin N × Fin T → ℝ)
          (Z : Ω → EuclideanSpace ℝ (Fin n)), LoopClass Sb rb Finset.univ w r a κ → β ≠ 0 → RefLaw Γ ρ f₀ γ →
          IsRef P x γ →
          (∀ i, IsSignal P x (r i) (y i)) → AEMeasurable Y P → AEMeasurable Z P → P.map Y =
          tapLaw N T (priceResp a κ w r) σ →
          P.map Z = multivariateGaussian 0 (Paper1Revision27.covarianceSection n (evenCov γ)) →
          P.real {ω | ¬ |est n N T σ a (Y ω, Z ω)-(deskReduction P β b pers ν ν h Finset.univ w r κ y-
            (1-avgPersist pers h)*(κ*∑ i, w i/(1-r i)))| ≤ C*((Real.sqrt n)⁻¹+σ/Real.sqrt N)} ≤ δ ∧
          (pers = 1 → P.real {ω | ¬ |est n N T σ a (Y ω, Z ω)-deskReduction P β b pers ν ν h Finset.univ w r κ y| ≤
            C*((Real.sqrt n)⁻¹+σ/Real.sqrt N)} ≤ δ) := by
  obtain ⟨νbar, hνbar, depth, hdepth, hrate⟩ := cycle_records_rate hSb0 hSb1 hrb0 hrb1 hΓ hρ0 hρ1 hf hb hκ h hh
  refine ⟨νbar, hνbar, depth, hdepth, fun pers ν hν hν1 => ?_⟩
  obtain ⟨est, hest, hrate⟩ := hrate pers ν ν hν hν hν1
  refine ⟨est, hest, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hrate⟩ := hrate δ hδ
  refine ⟨C, hC, fun n N T σ hn hN hσ hT Ω _ P _ ι _ w r a β γ x y Y Z h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have h10 := hrate n N T σ hn hN hσ hT P w r a β γ x y Y Z h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨h10, fun hp => ?_⟩
  subst hp
  simp only [avgPersist_rho_one hh, sub_self, zero_mul, sub_zero] at h10
  exact h10

end Records

section Split

/-- Absolutely summable coefficients are square-summable. -/
theorem AbsSum.sq {c : ℝ⟦X⟧} (hc : AbsSum c) : Summable fun m => (coeff m c)^2 := by
  have h1 : Summable fun m => ‖|coeff m c|‖ := by
    have h0 : Summable fun m => |coeff m c| := hc
    simpa using h0
  have h2 := h1.of_norm.mul_of_nonneg h1.of_norm (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have h3 := h2.comp_injective (i := fun m : ℕ => (m, m)) fun a b h => (Prod.ext_iff.mp h).1
  refine h3.congr fun m => ?_
  simp [← pow_two]

/-- **Proposition S20.1(i), the series.** For reference prices with geometric covariances and covariance matrices at
least `f₀`, and for every charge `ν ≤ ν̄`, the incidence of the charge is on `[0, 1)` a power series with
square-summable coefficients. -/
theorem supp_S20_1_i_series {Γ ρ f₀ b : ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) :
    ∃ νbar > 0, ∀ ν : ℝ, 0 ≤ ν → ν ≤ νbar → ∀ γ, RefLaw Γ ρ f₀ γ → ∃ c : ℕ → ℝ, (Summable fun m => (c m)^2) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x y : ℤ → Ω → ℝ) (r β pers : ℝ),
          IsRef P x γ →
        0 ≤ r → r < 1 → IsSignal P x r y → β ≠ 0 →
        HasSum (fun m => c m*r^m) ((1-scaleRatio P β b pers 0 ν 1 y)/(1-r)) := by
  obtain ⟨μ₀, hμ₀, L, hL, Cc, hCc, hinc⟩ := incidence_l1 hΓ hρ0 hρ1 hf hb 1
  refine ⟨μ₀, hμ₀, fun ν hν hν1 γ hγ => ?_⟩
  obtain ⟨hD, -, hnum⟩ := hinc γ hγ (ν/(1:ℕ)) (by positivity) (by simpa using hν1)
  have hcS : AbsSum (fitted (1*ν/(1:ℕ)) (-(1*0)) b (ν/(1:ℕ)) 1 γ) := absSum_of_pn (hnum _ _)
  refine ⟨fun m => coeff m (fitted (1*ν/(1:ℕ)) (-(1*0)) b (ν/(1:ℕ)) 1 γ), hcS.sq,
      fun P _ x y r β pers hx hr0 hr1 hy hβ => ?_⟩
  have h1 := desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := 0) (ν := ν) hΓ hρ0 hρ1 hf hγ hx hy one_pos hβ hb
      le_rfl hν
    hr0 hr1
  simp only [avgPersist_one, sub_self, zero_div, zero_add] at h1
  rw [h1 hD hcS]
  exact (hcS.summable hr0 hr1.le).of_norm.hasSum

/-- **Proposition S20.1(ii), the split**, with the printed baseline: at a charge `ν ≤ ν̄` the cycle is lengthened from
`1` to `h` dates, so the old scale is `β V/(b V + ν D_1)`. The incidence is a power series with square-summable
coefficients, which depend on the reference law and the desk's parameters only, plus `(1 - A_h)/(1 - r)`. The second
term vanishes for `ρ = 1`; its power series has the constant coefficients `1 - A_h` and is square-summable only if
`A_h = 1`. In the reduction it contributes `(1 - A_h)` times the initial feedback `κ ∑ w_i/(1 - r_i) = S - a`. -/
theorem supp_S20_1_ii_split {Γ ρ f₀ b : ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (h : ℕ)
    (hh : 0 < h) : ∃ νbar > 0, ∀ pers ν : ℝ, 0 ≤ ν → ν ≤ νbar → ∀ γ, RefLaw Γ ρ f₀ γ → ∃ c : ℕ → ℝ,
      (Summable fun m => (c m)^2) ∧ (pers = 1 → avgPersist pers h = 1) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → HasSum (fun m : ℕ => (1-avgPersist pers h)*r^m) ((1-avgPersist pers h)/(1-r))) ∧
      ((Summable fun _ : ℕ => (1-avgPersist pers h)^2) ↔ avgPersist pers h = 1) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : ℤ → Ω → ℝ) (β : ℝ), IsRef P x γ →
          β ≠ 0 →
        (∀ (r : ℝ) (y : ℤ → Ω → ℝ), 0 ≤ r → r < 1 → IsSignal P x r y →
          HasSum (fun m => c m*r^m) ((1-scaleRatio P β b pers ν ν h y)/(1-r)-(1-avgPersist pers h)/(1-r))) ∧
        ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (κ : ℝ) (y : ι → ℤ → Ω → ℝ), (∀ i ∈ s, r i ∈ Ico 0 1) →
          (∀ i ∈ s, IsSignal P x (r i) (y i)) → deskReduction P β b pers ν ν h s w r κ y =
            (1-avgPersist pers h)*(κ*∑ i ∈ s, w i/(1-r i))+κ*∑ i ∈ s, w i*∑' m, c m*r i^m := by
  obtain ⟨μ₀, hμ₀, L, hL, Cc, hCc, hinc⟩ := incidence_l1 hΓ hρ0 hρ1 hf hb h
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  refine ⟨μ₀*h, by positivity, fun pers ν hν hν1 γ hγ => ?_⟩
  set A := avgPersist pers h with hA
  obtain ⟨hD, -, hnum⟩ := hinc γ hγ (ν/h) (by positivity) (by rw [div_le_iff₀ hh']; exact hν1)
  set cc := fitted (A*ν/h) (-(A*ν)) b (ν/h) h γ with hcc
  have hcS : AbsSum cc := absSum_of_pn (hnum _ _)
  refine ⟨fun m => coeff m cc, hcS.sq, fun hp => by rw [hA, hp]; exact avgPersist_rho_one hh, fun r hr0 hr1 => ?_, ?_,
    fun P _ x β hx hβ => ⟨fun r y hr0 hr1 hy => ?_, fun s w r κ y hr hy => ?_⟩⟩
  · rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  · rw [summable_const_iff]
    constructor
    · intro h1; linarith [pow_eq_zero_iff two_ne_zero |>.mp h1]
    · intro h1; rw [h1]; ring
  · have h1 := desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := ν) (ν := ν) hΓ hρ0 hρ1 hf hγ hx hy hh hβ hb hν hν
      hr0 hr1
      hD hcS
    rw [h1, add_sub_cancel_left]
    exact (hcS.summable hr0 hr1.le).of_norm.hasSum
  · exact analytic_part (κ := κ) (w := w) (fun i hi => (hr i hi).2) fun i hi =>
      desk_incidence (P := P) (β := β) (pers := pers) (ν₀ := ν) (ν := ν) hΓ hρ0 hρ1 hf hγ hx (hy i hi) hh hβ hb hν hν
          (hr i hi).1
        (hr i hi).2 hD hcS

end Split

section Example

/-- The ratio of scales under white-noise reference prices with `ρ = 1`. -/
theorem white_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℤ → Ω → ℝ}
    {r β b ν g : ℝ} {h : ℕ} (hg : 0 < g) (hx : IsRef P x (whiteCov g)) (hy : IsSignal P x r y) (hr0 : 0 ≤ r)
    (hr1 : r < 1)
    (hβ : 0 < β) (hb : 0 < b) (hν : 0 ≤ ν) (hh : 0 < h) :
    scaleRatio P β b 1 ν ν h y = (b+2*ν*(1-r))/(b+2*ν*(1-r^h)/h) := by
  have hbd (k : ℕ) : |whiteCov g k| ≤ g := by
    unfold whiteCov; split_ifs
    · rw [abs_of_pos hg]
    · rw [abs_zero]; exact hg.le
  have htail (n : ℕ) : tailSum r (whiteCov g) (n+1) = 0 := by unfold tailSum whiteCov; simp
  have hpeak (n : ℕ) : peakSum r (whiteCov g) n = r^n*g := by
    induction n with
    | zero => rw [peakSum_zero, tailSum_succ hr0 hr1 hbd, htail]; simp [whiteCov]
    | succ n ih => rw [peakSum_succ hr0 hr1 hbd, ih]; simp [whiteCov]; ring
  have v0 := signal_var hx hy hr0 hr1 hbd 0
  have hB : ev r (serB (whiteCov g)) = g := by
    rw [ev_serB hr0 hr1 hbd, hpeak, show (1:ℕ) = 0+1 from rfl, htail]; ring
  rw [hB] at v0
  set V := ∫ ω, (y 0 ω)^2 ∂P with hV
  have hV0 : 0 < V := by
    have : 0 < (1+r)*V := by rw [v0]; exact mul_pos (by linarith) hg
    exact pos_of_mul_pos_right this (by linarith)
  have hD (n : ℕ) : ∫ ω, (y (0+n) ω-y 0 ω)^2 ∂P = 2*(1-r^n)*V := by
    have h1 := signal_revision hx hy hr0 hr1 hbd n 0
    rw [ev_serC hr0 hr1 hbd] at h1
    simp only [hpeak, htail, sub_zero] at h1
    rw [← Finset.sum_mul] at h1
    have h2 : 1+r ≠ 0 := by linarith
    have h3 := mul_neg_geom_sum r n
    refine mul_left_cancel₀ h2 ?_
    rw [h1, show (1+r)*(2*(1-r^n)*V) = 2*(1-r^n)*((1+r)*V) by ring, v0, ← h3]; ring
  have hD1 := hD 1
  rw [Nat.cast_one, pow_one] at hD1
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hrh : r^h ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hrh' : 0 ≤ 1-r^h := by linarith
  have hr' : 0 ≤ 1-r := by linarith
  have d1 : 0 < b+2*ν*(1-r^h)/h := by positivity
  have d2 : 0 < b+2*ν*(1-r) := by positivity
  unfold scaleRatio deskScale
  rw [avgPersist_rho_one hh, hD h, hD1, ← hV,
    show b*V+ν*(2*(1-r^h)*V)/h = (b+2*ν*(1-r^h)/h)*V by ring, show b*V+ν*(2*(1-r)*V)/1 = (b+2*ν*(1-r))*V by ring]
  field_simp

/-- **A negative net reduction in numbers.** White-noise reference prices with variance `1`, `β = b = 1`, `ρ = 1`,
charge `ν = 0.05`, the cycle lengthened from `1` to `2` dates, memory `r = 0.3`: such a process exists, and the desk's
scale rises: the reduction of its exposure is `1 - q¹/q⁰ = -49/2091`, about `-0.0234`. -/
theorem supp_S20_1_ii_example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (x y : ℤ → Ω → ℝ), IsRef P x (whiteCov 1) ∧ IsSignal P x 0.3 y ∧ 1-scaleRatio P 1 1 1 0.05 0.05 2 y = -(49/2091) ∧
      ∀ w κ : ℝ, 0 < w → 0 < κ → deskReduction P 1 1 1 0.05 0.05 2 (Finset.univ : Finset (Fin 1)) (fun _ => w)
          (fun _ => 0.3) κ
        (fun _ => y) < 0 := by
  obtain ⟨Ω, _, P, _, ξ, ε, x, y, hξ, -, -, hy⟩ := Paper1Revision95B.supp_S5_2_witness (K := 1) (a := 0) (κ := 1)
    (w := fun _ => 0) (r := fun _ => 0.3) le_rfl one_pos (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) 1 1
  have hxξ : ∀ t, x t =ᵐ[P] ξ t := fun t => by
    have h1 := hy.price (t-1)
    filter_upwards [h1] with ω hω
    rw [sub_add_cancel] at hω
    rw [hω]; simp
  have hx : IsRef P x (whiteCov 1) := by
    refine ⟨hy.memx, fun t n => ?_⟩
    have e1 : ∫ ω, x t ω*x (t+n) ω ∂P = ∫ ω, ξ t ω*ξ (t+n) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hxξ t, hxξ (t+n)] with ω h1 h2
      rw [h1, h2]
    rw [e1]; unfold whiteCov
    split_ifs with h0
    · subst h0
      have := hξ.var_t t
      simp only [NNReal.coe_one] at this
      rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
    · exact hξ.pair_mean (by omega)
  have hs : IsSignal P x 0.3 (y 0) := loop_isSignal (r := fun _ : Fin 1 => (0.3:ℝ)) hy 0 (Finset.mem_univ _)
  have hval : 1-scaleRatio P 1 1 1 0.05 0.05 2 (y 0) = -(49/2091) := by
    rw [white_ratio one_pos hx hs (by norm_num) (by norm_num) one_pos one_pos (by norm_num) two_pos]
    norm_num
  refine ⟨Ω, _, P, inferInstance, x, y 0, hx, hs, hval, fun w κ hw hκ => ?_⟩
  unfold deskReduction
  rw [Fin.sum_univ_one, hval]
  have : 0 < κ*(w/(1-0.3)) := mul_pos hκ (div_pos hw (by norm_num))
  linarith

end Example

section Testing

/-- **From estimating to deciding** (Proposition S20.1(iii)-(iv), Theorem S22.3(ii)-(iii)). Under `Q` the reduction is
`t`, under `Q'` it is `t'`. If an estimate is closer than half the gap `|t - t'|` with probability at least `3/4` under
both laws, the test that chooses the nearer value has both error probabilities at most `1/4`. So every lower bound on
the number of records for such tests is a lower bound for estimating the reduction to within half the gap. -/
theorem test_of_estimator {E : Type*} [MeasurableSpace E] {Q Q' : Measure E} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q']
    {est : E → ℝ} (hest : Measurable est) {t t' α : ℝ} (h0 : Q.real {z | ¬ |est z-t| < |t-t'|/2} ≤ α)
    (h1 : Q'.real {z | ¬ |est z-t'| < |t-t'|/2} ≤ α) :
    ∃ A : Set E, MeasurableSet A ∧ Q.real A ≤ α ∧ Q'.real Aᶜ ≤ α := by
  refine ⟨{z | |est z-t'| < |est z-t|}, ?_, ?_, ?_⟩
  · exact measurableSet_lt (continuous_abs.measurable.comp (hest.sub_const _))
      (continuous_abs.measurable.comp (hest.sub_const _))
  · refine (measureReal_mono (fun z hz hc => ?_) (measure_ne_top _ _)).trans h0
    have hz : |est z-t'| < |est z-t| := hz
    have := abs_sub_le t (est z) t'
    rw [abs_sub_comm t (est z)] at this
    linarith
  · refine (measureReal_mono (fun z hz hc => ?_) (measure_ne_top _ _)).trans h1
    have hz : ¬ |est z-t'| < |est z-t| := hz
    have := abs_sub_le t (est z) t'
    rw [abs_sub_comm t (est z)] at this
    linarith [not_lt.mp hz]

end Testing

end Paper1Revision95H
