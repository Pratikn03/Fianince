import Proofs.Formal.V77_TargetNumbers

/-!
# Technical Appendix Proposition `n:target`: the count of `2` verified class reports

A verified class report is read as in Panel B of Main Figure `fig:intervention`: one reading, with independent
`N(0, σ²)` noise, of the first response of the first class after a unit reset shock.  That response is `κ w₁`, in the
same units as the price response.  In the units of `V77_TargetNumbers` (unit shock, `σ = 0.02`) the first class trades
`w₁ = 1/10` in `M₁` and `1/20` in `M₂`.

* `reports_iff`: a test of `M₁` against `M₂` from `N` reports with both errors at most `5%` exists iff `N ≥ 2`.
* `reports_975`: with both errors at most `2.5%`, iff `N ≥ 3`.

So `2` is the exact count at the level printed next to it, for every test.  The same reading with price noise scaled to
the impulse `κ = 1/2` (contribution `κ w₁ = 0.05` or `0.025`, noise `0.01`) has the same ratio `2.5` of gap to noise.
The tex does not state what a report measures or its noise; both are taken from the script that draws the figure.
-/

namespace V77Target

open Finset MeasureTheory ProbabilityTheory

/-- A test of `M₁` against `M₂` from `N` independent reports on the first class with both errors at most `α`. -/
def ReportSeparable (N : ℕ) (α : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (resetLaw N 1 (fun _ => 1 / 10) 0.02).real E ≤ α ∧
    (resetLaw N 1 (fun _ => 1 / 20) 0.02).real Eᶜ ≤ α

/-- The first class trades `1/10` and `1/20` per unit of price in the two economies. -/
theorem report_means : M₁ (1 / 2 - 1 / 20 / √3) = 1 / 10 ∧ M₂ (9 / 20) = 1 / 20 := by
  have h : 1 / 2 + 1 / 20 / √3 ≠ 1 / 2 - 1 / 20 / √3 := by
    have : 0 < 1 / 20 / √3 := by positivity
    intro h; linarith
  constructor
  · simp only [M₁, V77Price.ofGroups, Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, h]
    norm_num
  · simp only [M₂, V77Price.ofGroups, Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-- **`2` verified class reports** at one-sided `5%` errors. -/
theorem reports_iff (N : ℕ) : ReportSeparable N 0.05 ↔ 2 ≤ N := by
  obtain ⟨z, hz⟩ := exists_quantile (q := 0.95) (b := 1.6481) (by norm_num) (by norm_num) Phi_95.2.le
  obtain ⟨h1, h2⟩ := quantile95 hz
  unfold ReportSeparable
  rw [tests_iff (z := z) (by norm_num) (by linarith) (by rw [hz]; norm_num) (by norm_num)]
  norm_num only [sum_range_one]
  constructor
  · intro h
    by_contra hN
    have : (N : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hN)
    nlinarith
  · intro h
    have : (2 : ℝ) ≤ N := by exact_mod_cast h
    nlinarith

/-- `3` reports at one-sided `2.5%` errors. -/
theorem reports_975 (N : ℕ) : ReportSeparable N 0.025 ↔ 3 ≤ N := by
  obtain ⟨z, hz⟩ := exists_quantile (q := 0.975) (b := 1.9624) (by norm_num) (by norm_num) Phi_975.2.le
  obtain ⟨h1, h2⟩ := quantile975 hz
  unfold ReportSeparable
  rw [tests_iff (z := z) (by norm_num) (by linarith) (by rw [hz]; norm_num) (by norm_num)]
  norm_num only [sum_range_one]
  constructor
  · intro h
    by_contra hN
    have : (N : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hN)
    nlinarith
  · intro h
    have : (3 : ℝ) ≤ N := by exact_mod_cast h
    nlinarith

end V77Target

#print axioms V77Target.reports_iff
#print axioms V77Target.reports_975
#print axioms V77Target.report_means
