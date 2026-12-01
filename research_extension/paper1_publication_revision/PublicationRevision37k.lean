import PublicationRevision37j
import PublicationRevision36

/-!
# Paper 1, Revision 37k: Lemma B and Main Theorem 7.4(iii) without a certificate argument

Revision 36 constructs a slit-disk certificate for every `0 < b < 1`
(`Paper1Revision36.slitAnnulusCert_exists`). This file combines it with Revisions 37a and 37j:
the statements below have no certificate hypothesis.
-/

open Set
open scoped BigOperators

namespace Paper1Revision37

universe u

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32 Paper1Revision33
  Paper1Revision34 Paper1Revision35 Filter Topology MeasureTheory ProbabilityTheory

/-- **Lemma B (Supplement S18), real form, unconditional.** -/
theorem lemmaB_upper_modulus_unconditional (b : ℝ) (hb : 0 < b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (ε : ℝ),
        (∀ r ∈ Icc (0:ℝ) b, |1/(z - r) - ∑ j : Fin N, c j * r^(j:ℕ)| ≤ ε) ∧
        δ*‖c‖ + B*ε ≤ K * B^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (B/δ))^2 := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact lemmaB_upper_modulus C hb.le hb1 hzlo hzhi

/-- **Main Theorem 7.4(iii), price record, unconditional.** For the finite-population class of Theorem 7.4 (masses
in `[M, U]`, memories in `[0, b]`, pre-cut root in `[f, 1]`, effective budget at most `1 - m`,
innovation variance in `[σLo, σHi]`, post-cut slope `≥ ν` on `[D_θ - δ₁, 1]` with
`f ≤ D_θ - δ₁`), there are a covariance radius `ρ`, coefficient functions (Lemma B, independent of
the population) and one constant `J`. Eventually in the record length `n`, the adaptive estimator
computed from the price record (returns) errs by at most `J (log n)^5 n^(-h(D_θ)/2)` with
probability at least `1 - β`, uniformly over the class. -/
theorem price_record_exact_rate_unconditional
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
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact price_record_exact_rate.{u} C a t c θ μ f δ₁ ν M U m σLo σHi σF β ha ht hc hθ hb hf1 hf
    hfμ hμ hδ₁ hν hM hU hm hσLo hσHi hσF hβ hβ1

/-- **Main Theorem 7.4(iii), pricing-error record, unconditional.** The same estimator built on the
least-squares taps of the pricing-error record (Revision 40) attains the same rate with probability
at least `1 - β`, uniformly over the class. -/
theorem error_record_exact_rate_unconditional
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
            J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(Paper1Revision35.hSlit b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact error_record_exact_rate.{u} C a t c θ μ f δ₁ ν M U m β ha ht hc hθ hb hf1 hf
    hfμ hμ hδ₁ hν hM hU hm hβ hβ1

end Paper1Revision37
