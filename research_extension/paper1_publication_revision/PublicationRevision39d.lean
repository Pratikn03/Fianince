import PublicationRevision39c

/-!
# Revision 39d: almost-sure likelihood limit for continuous symbols

The normalized Gaussian log-likelihood ratio of records with continuous even
symbols in a positive band converges almost surely, under the alternative,
to the Whittle rate. Revision 31 proved this for absolutely summable
covariance sequences; here the symbols are only continuous.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision31

variable {T : ℝ} [Fact (0 < T)]

/-- **Almost-sure Whittle limit for continuous symbols.** If each record
`Y n` has law `N(0, T_n(a₁))`, the normalized log-likelihood ratio of
`N(0, T_n(a₁))` against `N(0, T_n(a₀))` evaluated at `Y n` converges almost
surely to `½ ∫ (a₁/a₀ - 1 - log(a₁/a₀))`. The records need not be nested;
nested prefixes of one stationary process are a special case. -/
theorem continuous_symbol_likelihood_as_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M)
    (Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (hY : ∀ n, Measurable (Y n))
    (hLaw : ∀ n, μ.map (Y n) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (toeplitzSection n a₁)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      ((Y n ω ⬝ᵥ ((1/2 : ℝ) • ((toeplitzSection n a₀)⁻¹ - (toeplitzSection n a₁)⁻¹)) *ᵥ Y n ω) +
        (Real.log (toeplitzSection n a₀).det - Real.log (toeplitzSection n a₁).det) / 2) / (n : ℝ))
        atTop (𝓝 ((1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x))
          ∂AddCircle.haarAddCircle)) := by
  have hM : 0 < M := hm.trans_le ((hb₀ 0).1.trans (hb₀ 0).2)
  exact gaussian_prefix_log_likelihood_ratio μ Y hY (fun n => toeplitzSection n a₀)
    (fun n => toeplitzSection n a₁) (fun n => toeplitzSection_posDef n a₀ hm hb₀)
    (fun n => toeplitzSection_posDef n a₁ hm hb₁) hLaw m M _ hm hM
    (fun n i => (toeplitz_eigenvalues_in_band a₀ m M hb₀ i).1)
    (fun n i => toeplitz_eigenvalues_in_band a₁ m M hb₁ i)
    (continuous_whittle_kl_limit a₀ a₁ h₀ h₁ hm hb₀ hb₁)

end Paper1Revision39
