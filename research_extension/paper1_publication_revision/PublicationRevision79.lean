import PublicationRevision34
import PublicationRevision50

/-!
# Revision 79: Main Theorem 7.4, price record, with the equilibrium innovation variance

Blind panel of 5 December 2026 (AI review passes, not independent review), round 2, defect R1-011. The declarations
cited for the price-record parts of Main Theorem 7.4 (`Paper1Revision34.uniform_finite_population_price_rate` for
part (i), `Paper1Revision50.price_record_exact_rate_harmonic` for the price record of part (iii)) take the innovation
variance `σ` of the price record as a free parameter in a band `[σLo, σHi]`. The band lemma
`Paper1Revision34.population_innovation_variance_band` proves that the equilibrium value
`σ = (κ(D)/D)² σ_ξ²` (with `κ(D) = dealerImpact a t c D`) lies in `[(c/2)² σ_ξ², (c/t)² σ_ξ²]` for every root `D` in
`[f, 1]`, but no declaration composed the two.

The two theorems below compose them. Their conclusions are those of the cited declarations with `σ` replaced by the
equilibrium innovation variance of the population's own root, and they carry no band hypothesis: the band is
derived. The starting record length, the fit order and the rate constant are uniform over all finite populations
with the stated primitive bounds, as before.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators InnerProductSpace NNReal ENNReal
open Asymptotics Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Paper1Revision35 Paper1Revision37

namespace Paper1Revision79

universe u

/-- The equilibrium band is a band: `(c/2)² ξ ≤ (c/t)² ξ`, because `t < 1 ≤ 2`. -/
theorem equilibrium_band_ordered (a t c f ξ : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hf1 : f < 1) (hf : a+t < f) (hξ : 0 < ξ) : (c/2)^2*ξ ≤ (c/t)^2*ξ := by
  have ht2 : t ≤ 2 := by linarith
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hc.le ht ht2) _) hξ.le

/-- **Main Theorem 7.4(i), composed.** `uniform_finite_population_price_rate` with the innovation variance of the
price record equal to its equilibrium value `(κ(D)/D)² ξ`; the band hypothesis is discharged by
`population_innovation_variance_band`. -/
theorem price_rate_equilibrium_variance
    (a t c θ b μ f δ ν M U m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U)
    (hm : 0 < m) (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop,
      ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ) (ψ : ℕ → ℝ),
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
  obtain ⟨ρ, hρ, J, hJ, hev⟩ := uniform_finite_population_price_rate.{u} a t c θ b μ f δ ν M U m
    ((c/2)^2*ξ) ((c/t)^2*ξ) σF β ha ht hc hθ hb hf1 hf hfμ hμ hδ hν hM hU hm (by positivity)
    (equilibrium_band_ordered a t c f ξ ha ht hc hf1 hf hξ) hσF hβ hβ1
  refine ⟨ρ, hρ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro ι s w r D R ψ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud
  have hband := population_innovation_variance_band a t c f D ξ ha ht hc hf hD hξ
  exact hn s w r D R _ ψ ⟨hband.1, hband.2⟩ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud

/-- **Main Theorem 7.4(iii), price record, composed.** `price_record_exact_rate_harmonic` with the innovation
variance of the price record equal to its equilibrium value `(κ(D)/D)² ξ`; the band hypothesis is discharged by
`population_innovation_variance_band`. -/
theorem price_record_exact_rate_equilibrium_variance
    (a t c θ b μ f δ₁ ν M U m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ) (D R : ℝ) (ψ : ℕ → ℝ),
      D ∈ Icc f 1 → R ∈ Icc f 1 → f ≤ R-δ₁ →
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
          (observedReturnCovariance (innovationCovariance ψ ((dealerImpact a t c D/D)^2*ξ)) σF))).real
        {y | ¬ ∃ est, adaptivePriceCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n)
          hl y a θ f (searchCeiling a t c θ μ f δ₁ M U) n (dealerImpact a t c) = some est ∧
          |est - priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)| ≤
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision46.slitHarmonicMeasure b R)/2))} ≤ β := by
  obtain ⟨ρ, hρ, coef, J, hJ, hev⟩ := Paper1Revision50.price_record_exact_rate_harmonic.{u} a t c θ b μ f δ₁ ν M U m
    ((c/2)^2*ξ) ((c/t)^2*ξ) σF β ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm (by positivity)
    (equilibrium_band_ordered a t c f ξ ha ht hc hf1 hf hξ) hσF hβ hβ1
  refine ⟨ρ, hρ, coef, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro ι s w r D R ψ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud
  have hband := population_innovation_variance_band a t c f D ξ ha ht hc hf hD hξ
  exact hn s w r D R _ ψ ⟨hband.1, hband.2⟩ hD hR hRδ hMs hUs hw hr hDeq hReq hslope hψ0 hψ hbud

end Paper1Revision79
