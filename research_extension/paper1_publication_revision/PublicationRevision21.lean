import PublicationRevision14

/-!
# First-moment bound for the stationary price law

This extension combines the feedback-law moment estimate and the convolution
logarithm expansion from the frozen revision.
-/

open Finset

namespace Paper1Revision14

/-- First-moment budget for the logarithm coefficients of the positive feedback
price law. The stability bound applies to the original feedback coefficients. -/
theorem stationary_price_log_first_moment {ι : Type*} (cohorts : Finset ι)
    (q r : ι → ℝ) (a kappa S rMax : ℝ) (phi : ℕ → ℝ)
    (ha : 0 ≤ a) (hkappa : 0 ≤ kappa)
    (hq : ∀ i ∈ cohorts, 0 ≤ q i)
    (hr0 : ∀ i ∈ cohorts, 0 ≤ r i) (hr : ∀ i ∈ cohorts, r i ≤ rMax)
    (hrMax0 : 0 ≤ rMax) (hrMax1 : rMax < 1)
    (hS0 : 0 ≤ S) (hS1 : S < 1)
    (hmass : a + kappa * ∑ i ∈ cohorts, q i ≤ S)
    (hphi0 : phi 0 = 0)
    (hphi1 : phi 1 = a + kappa * ∑ i ∈ cohorts, q i * (1 - r i))
    (hphiNext : ∀ m : ℕ, 1 ≤ m →
      phi (m + 1) = kappa * ∑ i ∈ cohorts, q i * (1 - r i) * (r i) ^ m)
    (hstable : ∀ N, ∑ m ∈ range (N + 1), phi m ≤ S) :
    Summable (fun j : ℕ => (j : ℝ) * |logCoeff phi j|) ∧
      (∑' j : ℕ, (j : ℝ) * |logCoeff phi j|) ≤ S / ((1 - S) * (1 - rMax)) := by
  have hfeedback : ∀ m, 0 ≤ phi m := by
    intro m
    cases m with
    | zero => simp [hphi0]
    | succ m =>
      cases m with
      | zero =>
        rw [hphi1]
        exact add_nonneg ha (mul_nonneg hkappa (sum_nonneg fun i hi =>
          mul_nonneg (hq i hi) (sub_nonneg.mpr ((hr i hi).trans hrMax1.le))))
      | succ m =>
        rw [hphiNext (m + 1) (by omega)]
        exact mul_nonneg hkappa (sum_nonneg fun i hi =>
          mul_nonneg
            (mul_nonneg (hq i hi) (sub_nonneg.mpr ((hr i hi).trans hrMax1.le)))
            (pow_nonneg (hr0 i hi) _))
  have hmoment := fourier_first_moment_bound cohorts q r a kappa S rMax
    ha hkappa hq hr0 hr hrMax0 hrMax1 hmass phi hphi0 hphi1 hphiNext
  have hbudget : 0 ≤ S / (1 - rMax) := div_nonneg hS0 (sub_nonneg.mpr hrMax1.le)
  have hnonneg (j : ℕ) : 0 ≤ (j : ℝ) * |logCoeff phi j| :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hpartial (N : ℕ) :
      ∑ j ∈ range N, (j : ℝ) * |logCoeff phi j| ≤ S / ((1 - S) * (1 - rMax)) := by
    cases N with
    | zero =>
      simp only [range_zero, sum_empty]
      exact div_nonneg hS0 (mul_nonneg (sub_nonneg.mpr hS1.le) (sub_nonneg.mpr hrMax1.le))
    | succ N =>
      exact sum_j_logCoeff_le hfeedback hS0 le_rfl hS1 hrMax0 hrMax1
        hbudget le_rfl hstable hmoment N
  exact ⟨summable_of_sum_range_le hnonneg hpartial,
    Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

end Paper1Revision14
