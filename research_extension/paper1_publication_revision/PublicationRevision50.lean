import PublicationRevision37k
import PublicationRevision38i
import PublicationRevision46

/-!
# Paper 1, Revision 50: the Theorem 7.4 results stated with the harmonic measure

Main Theorem 7.4 (`n:exactrate`) and Supplement S18 (`\label{sec:exactrate}`) state their exponent with `h`, the
harmonic measure of the unit circle in the slit disk `Ω = {|w| < 1} \ [0, r̄]`. The Lean statements of
Revisions 36, 37k and 38i use `Paper1Revision35.hSlit`, the elliptic-integral formula of S18. Revision 46 defines
the harmonic measure by the Dirichlet problem (`Paper1Revision46.IsSlitHarmonicMeasure`,
`Paper1Revision46.slitHarmonicMeasure`) and proves `slitHarmonicMeasure_eq_hSlit` on `(b, 1)` for `0 < b < 1`.

Each theorem below is the earlier statement with `slitHarmonicMeasure b ·` in place of `hSlit b ·` and no other
change. Where the earlier statement uses the function `hSlit b : ℝ → ℝ` itself, the replacement is
`fun z : ℝ => slitHarmonicMeasure b z` (the harmonic measure restricted to real arguments). At every point where
the exponent is evaluated, membership in `(b, 1)` follows from the original hypotheses (for the post-cut roots of
7.4(ii) and 7.4(iii), by `postcut_root_mem_Ioo`), so no hypothesis is added.

| new theorem | original |
| --- | --- |
| `harmonic_gt_gamma` | `Paper1Revision36.hSlit_gt_gamma` |
| `harmonic_strictMonoOn` | `Paper1Revision36.hSlit_strictMonoOn` |
| `harmonic_continuousOn` | `Paper1Revision36.hSlit_continuousOn` |
| `harmonic_mem_Ioo` | `Paper1Revision36.hSlit_mem_Ioo` |
| `lemmaB_upper_modulus_harmonic` | `Paper1Revision37.lemmaB_upper_modulus_unconditional` |
| `price_record_exact_rate_harmonic` | `Paper1Revision37.price_record_exact_rate_unconditional` |
| `error_record_exact_rate_harmonic` | `Paper1Revision37.error_record_exact_rate_unconditional` |
| `main_theorem_7_4_ii_harmonic` | `Paper1Revision38.main_theorem_7_4_ii_unconditional` |
-/

namespace Paper1Revision50

universe u

open Paper1Revision46 (slitHarmonicMeasure slitHarmonicMeasure_eq_hSlit)

section RootLocation

open Set
open scoped BigOperators

/-- Every post-cut root `R` of a finite population of the class (memories in `[0, b]`, positive total mass,
`R ∈ [f, 1]` with `f ≤ R - δ`, `δ > 0`) lies in `(b, 1)`. `R > b` because `f ≥ b + μ`; `R < 1` is
`R + gap ≤ 1` with `gap > 0` from Revision 33's `finite_cut_branch_margins`. -/
theorem postcut_root_mem_Ioo {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c θ b μ f δ R : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ)
    (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ : 0 < δ)
    (hR : R ∈ Icc f 1) (hleft : f ≤ R-δ)
    (hmass : 0 < ∑ i ∈ s, w i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hroot : R-1+θ*Paper1Revision33.dealerImpact a t c R*Paper1Revision33.finiteStieltjes s w r R = 0) :
    R ∈ Ioo b 1 := by
  have h := Paper1Revision33.finite_cut_branch_margins s w r a t c θ b μ f
    (∑ i ∈ s, w i) (∑ i ∈ s, w i) R δ ha ht hc hθ hf hfμ hμ hδ hR hleft le_rfl hmass le_rfl hw hr hroot
  obtain ⟨hgap, hΔ⟩ := h
  refine ⟨by linarith, ?_⟩
  linarith [(hΔ _ le_rfl).2.2]

end RootLocation

section Properties

open Set

/-- **`h(z) > γ(z) = log(z/b)/log(1/b)`** on `(b, 1)`, `h` the harmonic measure
(`Paper1Revision36.hSlit_gt_gamma` with `slitHarmonicMeasure`). -/
theorem harmonic_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < slitHarmonicMeasure b z := by
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 hz]
  exact Paper1Revision36.hSlit_gt_gamma hb hb1 hz

/-- **The harmonic measure is strictly increasing on `(b, 1)`** (`Paper1Revision36.hSlit_strictMonoOn` with
`slitHarmonicMeasure`). -/
theorem harmonic_strictMonoOn {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    StrictMonoOn (fun z : ℝ => slitHarmonicMeasure b z) (Ioo b 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  show slitHarmonicMeasure b z₁ < slitHarmonicMeasure b z₂
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 hz₁, slitHarmonicMeasure_eq_hSlit hb hb1 hz₂]
  exact Paper1Revision36.hSlit_strictMonoOn hb hb1 hz₁ hz₂ h

/-- **The harmonic measure is continuous on `(b, 1)`** (`Paper1Revision36.hSlit_continuousOn` with
`slitHarmonicMeasure`). -/
theorem harmonic_continuousOn {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ContinuousOn (fun z : ℝ => slitHarmonicMeasure b z) (Ioo b 1) :=
  (Paper1Revision36.hSlit_continuousOn hb hb1).congr fun _ hz => slitHarmonicMeasure_eq_hSlit hb hb1 hz

/-- **`0 < h(z) < 1` on `(b, 1)`** for the harmonic measure (`Paper1Revision36.hSlit_mem_Ioo` with
`slitHarmonicMeasure`). -/
theorem harmonic_mem_Ioo {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitHarmonicMeasure b z ∈ Ioo 0 1 := by
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 hz]
  exact Paper1Revision36.hSlit_mem_Ioo hb hb1 hz

end Properties

section ExactRate

open Set
open scoped BigOperators
open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Paper1Revision35 Filter Topology MeasureTheory ProbabilityTheory
open Paper1Revision37

/-- **Lemma B (Supplement S18), real form, with the harmonic measure**
(`Paper1Revision37.lemmaB_upper_modulus_unconditional` with `slitHarmonicMeasure`). -/
theorem lemmaB_upper_modulus_harmonic (b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (ε : ℝ),
        (∀ r ∈ Icc (0:ℝ) b, |1/(z - r) - ∑ j : Fin N, c j * r^(j:ℕ)| ≤ ε) ∧
        δ*‖c‖ + B*ε ≤ K * B^(1 - slitHarmonicMeasure b z) * δ^(slitHarmonicMeasure b z) *
          (Real.log (B/δ))^2 := by
  obtain ⟨K, hK, hKb⟩ := lemmaB_upper_modulus_unconditional b hb hb1 hzlo hzhi
  refine ⟨K, hK, fun z hz => ?_⟩
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 ⟨hzlo.trans_le hz.1, hz.2.trans_lt hzhi⟩]
  exact hKb z hz

/-- **Main Theorem 7.4(iii), price record, with the harmonic measure**
(`Paper1Revision37.price_record_exact_rate_unconditional` with `slitHarmonicMeasure`). The exponent is
evaluated at the post-cut root `R`, which lies in `(b, 1)` by `postcut_root_mem_Ioo`. -/
theorem price_record_exact_rate_harmonic
    (a t c θ b μ f δ₁ ν M U m σLo σHi σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hσLo : 0 < σLo) (hσHi : σLo ≤ σHi) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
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
          hl y a θ f (searchCeiling a t c θ μ f δ₁ M U) n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨ρ, hρ, coef, J, hJ, hev⟩ := price_record_exact_rate_unconditional.{u} a t c θ b μ f δ₁ ν M U m
    σLo σHi σF β ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hσLo hσHi hσF hβ hβ1
  refine ⟨ρ, hρ, coef, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro ι s w r D R σ ψ hσ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 (postcut_root_mem_Ioo s w r a t c θ b μ f δ₁ R ha ht hc hθ
    hf hfμ hμ hδ₁ hR hRδ (hM.trans_le hMs) hw hr hReq)]
  exact hn s w r D R σ ψ hσ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud

/-- **Main Theorem 7.4(iii), pricing-error record, with the harmonic measure**
(`Paper1Revision37.error_record_exact_rate_unconditional` with `slitHarmonicMeasure`). The exponent is
evaluated at the post-cut root `R`, which lies in `(b, 1)` by `postcut_root_mem_Ioo`. -/
theorem error_record_exact_rate_harmonic
    (a t c θ b μ f δ₁ ν M U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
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
        {y | ¬ ∃ est, adaptiveCutFromErrors (coef n) n (fitOrder b n) hl y a θ f
          (searchCeiling a t c θ μ f δ₁ M U) n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨coef, J, hJ, hev⟩ := error_record_exact_rate_unconditional.{u} a t c θ b μ f δ₁ ν M U m β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hβ hβ1
  refine ⟨coef, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro ι s w r D R σ ψ hσ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 (postcut_root_mem_Ioo s w r a t c θ b μ f δ₁ R ha ht hc hθ
    hf hfμ hμ hδ₁ hR hRδ (hM.trans_le hMs) hw hr hReq)]
  exact hn s w r D R σ ψ hσ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud

end ExactRate

section LowerBound

open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open Matrix
open Paper1Revision27 Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision35
open Paper1Revision38

/-- **Main Theorem 7.4(ii), with the harmonic measure** (`Paper1Revision38.main_theorem_7_4_ii_unconditional`
with `slitHarmonicMeasure`). The exponent is evaluated at the post-cut root `z0` of the reference population,
which lies in `(b, 1)` by `postcut_root_mem_Ioo` (the class gives `z0 ∈ [f, 1]`, `f ≤ z0 - δ1` and the post-cut
equation; the weights are positive and `i1 ∈ s0`). -/
theorem main_theorem_7_4_ii_harmonic {b : ℝ} {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f D z0 δ1 ν κp m σ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hσ : 0 < σ)
    (hw0 : ∀ i ∈ s0, 0 < w0 i) (i1 : ι) (hi1 : i1 ∈ s0) (hri : 0 < r0 i1)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (ι ⊕ ℝ)) (wP wM : ι ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass a t c θ b f Tset wP (pairMemory r0) D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClass a t c θ b f Tset wM (pairMemory r0) D z0 (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass w0 k|) ≤ Ctv / Real.log T ^ 4 ∧
        let PP := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wP (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let PM := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap Tset wM (pairMemory r0) D a (dealerImpact a t c D))) σ))
        let SP := priceCutBudget a RP (finiteStieltjes Tset wP (pairMemory r0) 1)
          (finiteStieltjes Tset wP (pairMemory r0) RP)
        let SM := priceCutBudget a z0 (finiteStieltjes Tset wM (pairMemory r0) 1)
          (finiteStieltjes Tset wM (pairMemory r0) z0)
        let rad := c' * (T : ℝ) ^ (-(slitHarmonicMeasure b z0 / 2)) / Real.log T ^ 5
        (∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max (PP.real {y | rad ≤ |est y - SP|}) (PM.real {y | rad ≤ |est y - SM|})) ∧
        (∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] (R : Measure F)
          [IsProbabilityMeasure R] (obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y),
          Measurable obs → ∀ est : Y → ℝ, Measurable est →
          1 / 12 ≤ max (((PP.prod R).map obs).real {y | rad ≤ |est y - SP|})
            (((PM.prod R).map obs).real {y | rad ≤ |est y - SM|})) := by
  have hcls0 := hcls
  obtain ⟨hw, hr0, _, _, _, hz0, hleft, hroot, _, _, _⟩ := hcls0
  have hmass : 0 < ∑ i ∈ s0, w0 i :=
    (hw0 i1 hi1).trans_le (Finset.single_le_sum (fun i hi => (hw0 i hi).le) hi1)
  have hz0I : z0 ∈ Ioo b 1 := postcut_root_mem_Ioo s0 w0 r0 a t c θ b μ f δ1 z0 ha ht hc hθ hf hfμ hμ
    hδ1 hz0 hleft hmass hw hr0 hroot
  have hb0 : 0 < b := lt_of_le_of_lt (hr0 j1 hj1).1 hrj
  rw [slitHarmonicMeasure_eq_hSlit hb0 (hz0I.1.trans hz0I.2) hz0I]
  exact main_theorem_7_4_ii_unconditional s0 w0 r0 a t c θ μ f D z0 δ1 ν κp m σ ha ht hc hθ hθ1
    hμ hf hfμ hσ hw0 i1 hi1 hri j1 hj1 hrj hδ1 hν hκp hm hcls hQ

end LowerBound

end Paper1Revision50
