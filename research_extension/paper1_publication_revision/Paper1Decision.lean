import Mathlib

/- Additional algebra for the decision-cost revision.
The statistical inputs are explicit hypotheses. No normality or asymptotic
approximation is needed for these deterministic implications. -/
namespace Paper1Decision

/-- Any rule with state-specific error probabilities u and v and their
testing lower bound has this prior-weighted net loss floor. -/
theorem price_floor {b c u v t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 1 - t ≤ u + v) :
    min b c * (1 - t) / 2 ≤ (b * u + c * v) / 2 := by
  have h := mul_le_mul_of_nonneg_left ht (le_min hb hc)
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left b c) hu
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right b c) hv
  rw [mul_add] at h
  linarith

/-- If a measured signal satisfies the strict fee test, it beats every
price rule covered by the same testing bound, including randomized ones. -/
theorem buy_signal {b c u v t s f : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 1 - t ≤ u + v)
    (hf : f < min b c * (1 - t) / 2 - s) :
    s + f < (b * u + c * v) / 2 :=
  lt_of_lt_of_le (by linarith : s + f < min b c * (1 - t) / 2)
    (price_floor hb hc hu hv ht)

/-- A fee at least as large as the cheaper constant action's expected
regret precludes strict improvement, even with a perfect signal. -/
theorem no_purchase {b c s f : ℝ} (hs : 0 ≤ s) (hf : min b c / 2 ≤ f) :
    min b c / 2 ≤ s + f := by
  linarith

/-- Confidence rectangle transported to the fixed-impact post-cut budget. -/
theorem budget_band {t S a l h p q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hS : l ≤ S) (hS' : S ≤ h) (ha : p ≤ a) (ha' : a ≤ q) :
    t * l + (1 - t) * p ≤ t * S + (1 - t) * a ∧
    t * S + (1 - t) * a ≤ t * h + (1 - t) * q := by
  have hn : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hS ht) (mul_le_mul_of_nonneg_left ha hn),
    add_le_add (mul_le_mul_of_nonneg_left hS' ht) (mul_le_mul_of_nonneg_left ha' hn)⟩

/-- Observable determinant test on the simultaneous moment event. -/
theorem determinant_guard {m d dh : ℝ} (he : |dh - d| ≤ 2 * m)
    (ha : 6 * m ≤ |dh|) : 4 * m ≤ |d| ∧ |dh| - 2 * m ≤ |d| := by
  have h : |dh| ≤ |dh - d| + |d| := by
    simpa only [sub_add_cancel] using abs_add_le (dh - d) d
  constructor <;> linarith

end Paper1Decision

#print axioms Paper1Decision.price_floor
#print axioms Paper1Decision.buy_signal
#print axioms Paper1Decision.no_purchase
#print axioms Paper1Decision.budget_band
#print axioms Paper1Decision.determinant_guard
