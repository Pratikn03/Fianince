import PublicationRevision86d

/-!
# Paper 1, Revision 86e: the band of the innovation variance in Theorem 7.4

`main_7_4_variance_band`: the last sentence of Theorem 7.4. The innovation variance of the pricing-error record,
`(κ₋(D)/D)² σ_ξ²`, lies between two positive numbers that depend on the dealer primitives only.
-/

open Set

namespace Paper1Revision86

open Paper1Revision33

/-- **Theorem 7.4, the constants.** `(c/2)² σ_ξ² ≤ (κ₋(D)/D)² σ_ξ² ≤ (c/t)² σ_ξ²` for every root `D ∈ [f, 1]`, `f > a + t`; in the
printed primitives `t = 2Aσ_Fσ_ξ` and `c = 2Aσ_F²`. -/
theorem main_7_4_variance_band (a t c f v : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < f) (hv : 0 < v) :
    0 < (c/2)^2*v ∧ ∀ D ∈ Icc f 1, (c/2)^2*v ≤ (dealerImpact a t c D/D)^2*v ∧ (dealerImpact a t c D/D)^2*v ≤ (c/t)^2*v := by
  refine ⟨by positivity, fun D hD => ?_⟩
  obtain ⟨h1, h2⟩ := dealer_den_band a t f D ha ht hf hD
  have hD0 : 0 < D := by linarith [hD.1]
  have h0 : 0 < dealerDen a t D := ht.trans_le h1
  have e : dealerImpact a t c D/D = c/dealerDen a t D := by unfold dealerImpact; field_simp
  rw [e]
  constructor
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hc.le h0 h2) 2) hv.le
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hc.le ht h1) 2) hv.le

end Paper1Revision86
