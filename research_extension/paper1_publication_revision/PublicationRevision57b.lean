import PublicationRevision52a

/-!
# Paper 1, revision 57b: the Pinsker envelope of Theorem S9.4 for every randomized level-α test

Online Supplement, Theorem S9.4 (`n:paradox`): "Every level-$\alpha$ test satisfies the Pinsker envelope
$P_{\mathrm{d}}(J) - \alpha \le \sqrt{J/2}$, which part (i) uses."

`PublicationRevision54a.pinsker_envelope` proves the envelope for a non-randomized test (a measurable rejection region)
of any pair of probability measures. Here the test is randomized: a measurable `φ : Ω → [0, 1]`, the probability of
rejecting given the record, with size `∫ φ dP₀ ≤ α` under the null law `P₀` (for a composite null, the closest null
economy, at which a level-`α` test has size at most `α`) and power `∫ φ dP₁` under the alternative law `P₁` with
`KL(P₁ ‖ P₀) ≤ J`. The proof composes `abs_integral_sub_le_tvDist` and `tvDist_le_sqrt_of_klDiv_le` (Pinsker's
inequality) of `PublicationRevision52a`.
-/

namespace Paper1Revision57

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- **Theorem S9.4, the Pinsker envelope, for randomized tests.** A randomized test of size at most `α` under `P₀` has
power at most `α + √(J/2)` under any `P₁` with `KL(P₁ ‖ P₀) ≤ J`. -/
theorem pinsker_envelope_randomized {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (φ : Ω → ℝ) (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {α J : ℝ} (hlevel : ∫ x, φ x ∂P0 ≤ α)
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) :
    ∫ x, φ x ∂P1 - α ≤ Real.sqrt (J / 2) := by
  have h := Paper1Revision52.abs_integral_sub_le_tvDist P1 P0 φ hφ h0 h1
  have h2 := Paper1Revision52.tvDist_le_sqrt_of_klDiv_le P1 P0 hKL
  have h3 := le_abs_self (∫ x, φ x ∂P1 - ∫ x, φ x ∂P0)
  linarith

/-- The hypotheses are satisfiable: equal laws, the test that never rejects, `α = J = 0`. -/
theorem pinsker_envelope_randomized_instance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∫ _x, (0 : ℝ) ∂P ≤ 0 ∧ klDiv P P ≤ ENNReal.ofReal 0 ∧ ∫ _x, (0 : ℝ) ∂P - 0 ≤ Real.sqrt (0 / 2) := by
  refine ⟨by simp, by simp [klDiv_self], ?_⟩
  exact pinsker_envelope_randomized P P (fun _ => 0) measurable_const (fun _ => le_rfl) (fun _ => zero_le_one)
    (by simp) (by simp [klDiv_self])

end Paper1Revision57
