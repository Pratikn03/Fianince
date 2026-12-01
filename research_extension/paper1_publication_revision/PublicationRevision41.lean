import PublicationRevision41a
import PublicationRevision41b

/-!
# Paper 1, Revision 41: pilot inference (Theorem 7.5) and the targeted comparators (Theorems 7.1–7.2)

This module collects agent W6's results.

* `PublicationRevision41a`: Theorem 7.5(ii) end to end (`thm_7_5_ii_pilot_effect`) and the pilot ceiling policy
  (`pilot_post_budget_ceiling`).
* `PublicationRevision41b`: Proposition 7.2(iii) for every `K` (`prop_7_2_iii_horizon`), Proposition 7.2(ii) for
  any moment-matched pair with distinct largest weights (`prop_7_2_ii_halt_matched`) and unconditionally for
  `K = 2` (`prop_7_2_ii_halt_two`), each with the passive and the reset comparator.
* This file: Theorem 7.5(iii) with one group on each side of the cut (`thm_7_5_iii_one_atom`): weights and memories
  of both sides recovered to accuracy `ε` with probability at least `1 − β` from
  `N₀, N₁ ≥ 128 σ² log(8/β)/(ε² w_min²)` records in each regime, whatever the spacing of the two memories and
  under any joint law of the two regimes.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Paper1Revision41

/-- The average of the recorded tap `j` over `N` experiments. -/
noncomputable def tapAvg {N L : ℕ} (y : Fin N × Fin L → ℝ) (j : Fin L) : ℝ :=
  (∑ n : Fin N, y (n, j)) / N

theorem tapAvg_observed {Ω : Type*} {N L : ℕ} (hN : 0 < N) (k : ℕ → ℝ) (ξ : Fin N × Fin L → Ω → ℝ)
    (ω : Ω) (j : Fin L) :
    tapAvg (observedRecord k ξ ω) j = k j + (∑ n : Fin N, ξ (n, j) ω) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold tapAvg observedRecord
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Per-tap failure bound of one record. -/
theorem tap_noise_failure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N L : ℕ} (hN : 0 < N) (ξ : Fin N × Fin L → Ω → ℝ) (v : ℝ≥0) (hind : iIndepFun ξ P)
    (hsub : ∀ p, HasSubgaussianMGF (ξ p) v P) (j : Fin L) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u < |(∑ n : Fin N, ξ (n, j) ω) / N|} ≤ 2 * Real.exp (-(N * u ^ 2) / (2 * v)) := by
  have hind' : iIndepFun (fun n : Fin N => ξ (n, j)) P :=
    hind.precomp (g := fun n : Fin N => (n, j)) (fun a b h => (Prod.mk.inj h).1)
  refine le_trans (measureReal_mono fun ω hω => ?_) (CurrentMM.p1_mean_noise_tail P hN
    (fun n => ξ (n, j)) v hind' (fun n => hsub _) hu)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **Theorem 7.5(iii), one group on each side of the cut, deterministic step.** If every tap-average error is at
most `u ≤ w_min/8` (`w_min ≤ w_R, w_B`), then `ŵ_B = k̄¹_0`, `r̂_B = k̄¹_1/k̄¹_0`, `ŵ_R = k̄_0 − k̄¹_0`,
`r̂_R = (k̄_1 − k̄¹_1)/(k̄_0 − k̄¹_0)` are within `2u` (weights) and `8u/w_min` (memories). -/
theorem one_atom_pilot_succeeds (wR rR wB rB wmin u e0 e1 f0 f1 : ℝ) (hwmin : 0 < wmin)
    (hwR : wmin ≤ wR) (hwB : wmin ≤ wB) (hrR : 0 ≤ rR ∧ rR ≤ 1) (hrB : 0 ≤ rB ∧ rB ≤ 1)
    (hu : u ≤ wmin / 8) (he0 : |e0| ≤ u) (he1 : |e1| ≤ u) (hf0 : |f0| ≤ u) (hf1 : |f1| ≤ u) :
    |((wR * rR ^ 0 + wB * rB ^ 0 + e0) - (wB * rB ^ 0 + f0)) - wR| ≤ 2 * u ∧
    |((wR * rR ^ 1 + wB * rB ^ 1 + e1) - (wB * rB ^ 1 + f1)) /
        ((wR * rR ^ 0 + wB * rB ^ 0 + e0) - (wB * rB ^ 0 + f0)) - rR| ≤ 8 * u / wmin ∧
    |(wB * rB ^ 0 + f0) - wB| ≤ 2 * u ∧
    |(wB * rB ^ 1 + f1) / (wB * rB ^ 0 + f0) - rB| ≤ 8 * u / wmin := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans he0
  have hwR0 : 0 < wR := hwmin.trans_le hwR
  have hwB0 : 0 < wB := hwmin.trans_le hwB
  simp only [pow_zero, pow_one, mul_one]
  have hd0 : |e0 - f0| ≤ 2 * u := (abs_sub _ _).trans (by linarith)
  have hd1 : |e1 - f1| ≤ 2 * u := (abs_sub _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : wR + wB + e0 - (wB + f0) - wR = e0 - f0 := by ring
    rw [this]; exact hd0
  · have e : (wR * rR + wB * rB + e1 - (wB * rB + f1)) / (wR + wB + e0 - (wB + f0)) =
        (wR * rR + (e1 - f1)) / (wR + (e0 - f0)) := by ring_nf
    rw [e]
    have hhalf : |e0 - f0| ≤ wR / 2 := hd0.trans (by linarith)
    refine (CurrentMM.p1_one_atom_recovery wR rR (e0 - f0) (e1 - f1) hwR0 hrR.1 hhalf).trans ?_
    have hnum : 2 * (|e1 - f1| + rR * |e0 - f0|) ≤ 8 * u := by nlinarith [abs_nonneg (e0 - f0)]
    calc 2 * (|e1 - f1| + rR * |e0 - f0|) / wR ≤ 8 * u / wR :=
          div_le_div_of_nonneg_right hnum hwR0.le
      _ ≤ 8 * u / wmin := div_le_div_of_nonneg_left (by positivity) hwmin hwR
  · have : wB + f0 - wB = f0 := by ring
    rw [this]; linarith
  · have hhalf : |f0| ≤ wB / 2 := hf0.trans (by linarith)
    refine (CurrentMM.p1_one_atom_recovery wB rB f0 f1 hwB0 hrB.1 hhalf).trans ?_
    have hnum : 2 * (|f1| + rB * |f0|) ≤ 8 * u := by nlinarith [abs_nonneg f0]
    calc 2 * (|f1| + rB * |f0|) / wB ≤ 8 * u / wB := div_le_div_of_nonneg_right hnum hwB0.le
      _ ≤ 8 * u / wmin := div_le_div_of_nonneg_left (by positivity) hwmin hwB

/-- The removed and retained tap sequences of the one-group-per-side pilot. -/
noncomputable def preTaps (wR rR wB rB : ℝ) (j : ℕ) : ℝ := wR * rR ^ j + wB * rB ^ j
noncomputable def pilotTaps (wB rB : ℝ) (j : ℕ) : ℝ := wB * rB ^ j

/-- **Theorem 7.5(iii) (`n:pilot`), one group on each side of the cut, end to end.** The removed group has
merged weight `w_R` and memory `r_R`, the retained group `w_B` and `r_B`, both weights at least
`0 < w_min ≤ 1` and both memories in `[0, 1]`; nothing is assumed about `|r_R − r_B|`. `N₀` baseline and `N₁` pilot
experiments record taps `0, 1` with sub-Gaussian noise of variance proxy `v` (for example `N(0, σ²)`, see
`gaussian_noise_subgaussian`), independent within each regime and with any joint law across regimes. If
`N₀, N₁ ≥ 128 v log(8/β)/(ε² w_min²)` and `ε ≤ 1`, then with probability at least `1 − β` the pilot estimates
`ŵ_B = k̄¹_0`, `r̂_B = k̄¹_1/k̄¹_0`, `ŵ_R = k̄_0 − k̄¹_0`, `r̂_R = (k̄_1 − k̄¹_1)/(k̄_0 − k̄¹_0)` are all within `ε`. -/
theorem thm_7_5_iii_one_atom (wR rR wB rB wmin ε β : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N₀ N₁ : ℕ} (ξ₀ : Fin N₀ × Fin 2 → Ω → ℝ)
    (ξ₁ : Fin N₁ × Fin 2 → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hwmin : 0 < wmin) (hwmin1 : wmin ≤ 1) (hwR : wmin ≤ wR) (hwB : wmin ≤ wB)
    (hrR : 0 ≤ rR ∧ rR ≤ 1) (hrB : 0 ≤ rB ∧ rB ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ : 0 < β)
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hcount₀ : 128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N₀)
    (hcount₁ : 128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N₁)
    (hind₀ : iIndepFun ξ₀ P) (hsub₀ : ∀ q, HasSubgaussianMGF (ξ₀ q) v P)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    P.real {ω |
      let y₀ := observedRecord (preTaps wR rR wB rB) ξ₀ ω
      let y₁ := observedRecord (pilotTaps wB rB) ξ₁ ω
      ¬ (|(tapAvg y₀ 0 - tapAvg y₁ 0) - wR| ≤ ε ∧
         |(tapAvg y₀ 1 - tapAvg y₁ 1) / (tapAvg y₀ 0 - tapAvg y₁ 0) - rR| ≤ ε ∧
         |tapAvg y₁ 0 - wB| ≤ ε ∧ |tapAvg y₁ 1 / tapAvg y₁ 0 - rB| ≤ ε)} ≤ β := by
  set u := ε * wmin / 8 with hudef
  have hu0 : 0 ≤ u := by positivity
  have hu8 : u ≤ wmin / 8 := by rw [hudef]; nlinarith
  -- the four marginal failure bounds
  have hexp : ∀ N : ℕ, 128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N →
      2 * Real.exp (-(N * u ^ 2) / (2 * v)) ≤ β / 4 := by
    intro N hN
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    have hlog : Real.log (8 / β) ≤ N * u ^ 2 / (2 * v) := by
      rw [div_le_iff₀ (by positivity)] at hN
      rw [le_div_iff₀ (by positivity), hudef]
      nlinarith
    have : Real.exp (-(N * u ^ 2) / (2 * v)) ≤ β / 8 := by
      rw [neg_div]
      calc Real.exp (-(N * u ^ 2 / (2 * v))) ≤ Real.exp (-Real.log (8 / β)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = β / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  have F : ∀ {N : ℕ} (hN : 0 < N) (ξ : Fin N × Fin 2 → Ω → ℝ), iIndepFun ξ P →
      (∀ q, HasSubgaussianMGF (ξ q) v P) →
      128 * v * Real.log (8 / β) / (ε ^ 2 * wmin ^ 2) ≤ N → ∀ j : Fin 2,
      P.real {ω | u < |(∑ n : Fin N, ξ (n, j) ω) / N|} ≤ β / 4 :=
    fun hN ξ hi hs hc j => (tap_noise_failure P hN ξ v hi hs j hu0).trans (hexp _ hc)
  have h00 := F hN₀ ξ₀ hind₀ hsub₀ hcount₀ 0
  have h01 := F hN₀ ξ₀ hind₀ hsub₀ hcount₀ 1
  have h10 := F hN₁ ξ₁ hind₁ hsub₁ hcount₁ 0
  have h11 := F hN₁ ξ₁ hind₁ hsub₁ hcount₁ 1
  -- the policy succeeds off the union of the four failure events
  have hsub : {ω |
      let y₀ := observedRecord (preTaps wR rR wB rB) ξ₀ ω
      let y₁ := observedRecord (pilotTaps wB rB) ξ₁ ω
      ¬ (|(tapAvg y₀ 0 - tapAvg y₁ 0) - wR| ≤ ε ∧
         |(tapAvg y₀ 1 - tapAvg y₁ 1) / (tapAvg y₀ 0 - tapAvg y₁ 0) - rR| ≤ ε ∧
         |tapAvg y₁ 0 - wB| ≤ ε ∧ |tapAvg y₁ 1 / tapAvg y₁ 0 - rB| ≤ ε)} ⊆
      (({ω | u < |(∑ n : Fin N₀, ξ₀ (n, 0) ω) / N₀|} ∪ {ω | u < |(∑ n : Fin N₀, ξ₀ (n, 1) ω) / N₀|}) ∪
        {ω | u < |(∑ n : Fin N₁, ξ₁ (n, 0) ω) / N₁|}) ∪ {ω | u < |(∑ n : Fin N₁, ξ₁ (n, 1) ω) / N₁|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    obtain ⟨⟨⟨g00, g01⟩, g10⟩, g11⟩ := hc
    apply hω
    simp only [tapAvg_observed hN₀, tapAvg_observed hN₁, preTaps, pilotTaps]
    have hs := one_atom_pilot_succeeds wR rR wB rB wmin u _ _ _ _ hwmin hwR hwB hrR hrB hu8 g00 g01 g10 g11
    simp only [Fin.val_zero, Fin.val_one] at hs ⊢
    have h2u : 2 * u ≤ ε := by rw [hudef]; nlinarith
    have h8u : 8 * u / wmin = ε := by rw [hudef]; field_simp
    obtain ⟨a1, a2, a3, a4⟩ := hs
    refine ⟨a1.trans h2u, ?_, a3.trans h2u, ?_⟩
    · have := a2; rw [h8u] at this
      convert this using 3
    · rw [h8u] at a4; exact a4
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have hA := (measureReal_union_le (μ := P) ({ω | u < |(∑ n : Fin N₀, ξ₀ (n, 0) ω) / N₀|} ∪
    {ω | u < |(∑ n : Fin N₀, ξ₀ (n, 1) ω) / N₀|}) {ω | u < |(∑ n : Fin N₁, ξ₁ (n, 0) ω) / N₁|})
  have hB := measureReal_union_le (μ := P) {ω | u < |(∑ n : Fin N₀, ξ₀ (n, 0) ω) / N₀|}
    {ω | u < |(∑ n : Fin N₀, ξ₀ (n, 1) ω) / N₀|}
  linarith

end Paper1Revision41
