import PublicationRevision30
import CurrentProofs.Paper1ResetBudget
import CurrentProofs.Paper1PronyUpper
import CurrentProofs.Paper1RecordValue

/-!
# Paper 1, Theorem 7.5(ii) (`n:pilot`): the pilot estimate of a restriction's budget effect, end to end

A finite population `s` of groups with merged weights `w i ≥ 0` (total at most `W̄`) and memories
`0 ≤ r i ≤ r̄ < 1`. A restriction removes the groups satisfying `p`, and leaves impact `κ`, persistence
and the other groups unchanged. Before the restriction the kernel taps are `k_j = Σ_{i ∈ s} w_i r_i^j`; during
the pilot they are `k¹_j = Σ_{i ∈ s, ¬p i} w_i r_i^j` (`CurrentMM.p1_pilot_difference`).

The supervisor records `N₀` experiments before the restriction and `N₁` during the pilot, each recording the
taps `0, …, L − 1` with additive noise. Within each regime all noise terms are independent; **no assumption is
made on the joint law of the two regimes** (they may be arbitrarily dependent). The estimator is
`Ê = κ Σ_{j<L} (k̄_j − k̄¹_j)` with `k̄_j` the average of the recorded tap `j`.

* `record_sum_failure`, `scaled_record_failure`: the marginal failure bound of each observed record;
* `pilot_truncation`: the truncation error `κ Σ_R w r^L/(1 − r) ≤ κ W̄ r̄^L/(1 − r̄)`;
* `pilot_effect_succeeds`: on the intersection of the two marginal good events the estimate is within `ε`;
* `pilot_effect_failure`: combined through `Paper1Revision30.joint_pilot_budget_failure` (any joint law);
* `pilot_effect_failure_gaussian`: the same for `N(0, σ²)` noise;
* `pilot_depth_and_count`, `thm_7_5_ii_pilot_effect`: the paper's rate
  `N₀ = N₁ = O(σ² κ² ε⁻² log(1/ε) log(1/β))`, constant depending only on `(κ, r̄, W̄)`;
* `pilot_post_budget_ceiling`: the concrete ceiling policy on the post-restriction budget read from the pilot
  record alone errs with probability at most `β`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Paper1Revision41

/-- Kernel tap `j` of a finite population: `Σ_{i ∈ s} w_i r_i^j`. -/
noncomputable def popTap {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, w i * r i ^ j

/-- The observed record of `N` experiments of `L` taps: true tap plus noise. -/
def observedRecord {Ω : Type*} {N L : ℕ} (k : ℕ → ℝ) (ξ : Fin N × Fin L → Ω → ℝ) (ω : Ω) :
    Fin N × Fin L → ℝ :=
  fun p => k p.2 + ξ p ω

/-- The sum over taps `j < L` of the averaged recorded tap `j`. -/
noncomputable def summedTaps {N L : ℕ} (y : Fin N × Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, (∑ n : Fin N, y (n, j)) / N

/-- The pilot estimate of the budget effect, `κ Σ_{j<L} (k̄_j − k̄¹_j)`. -/
noncomputable def pilotEffectEstimate {N₀ N₁ L : ℕ} (κ : ℝ)
    (y₀ : Fin N₀ × Fin L → ℝ) (y₁ : Fin N₁ × Fin L → ℝ) : ℝ :=
  κ * summedTaps y₀ - κ * summedTaps y₁

/-- The budget effect of the restriction, `κ ∫ (1 − r)⁻¹ dM_R = κ Σ_{i ∈ R} w_i/(1 − r_i)`. -/
noncomputable def budgetEffect {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w r : ι → ℝ) (κ : ℝ) : ℝ :=
  κ * ∑ i ∈ s.filter p, w i / (1 - r i)

theorem summedTaps_observed {Ω : Type*} {N L : ℕ} (hN : 0 < N) (k : ℕ → ℝ)
    (ξ : Fin N × Fin L → Ω → ℝ) (ω : Ω) :
    summedTaps (observedRecord k ξ ω) = ∑ j ∈ range L, k j + (∑ p, ξ p ω) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold summedTaps observedRecord
  have h1 : ∀ j : Fin L, (∑ n : Fin N, (k j + ξ (n, j) ω)) / N = k j + (∑ n : Fin N, ξ (n, j) ω) / N := by
    intro j
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [h1]
  rw [sum_add_distrib, ← sum_div, Fin.sum_univ_eq_sum_range (fun j => k j) L]
  congr 2
  rw [Fintype.sum_prod_type, sum_comm]

/-- **Marginal failure bound of one observed record.** With the `N L` noise terms independent and
sub-Gaussian with variance proxy `v`, the summed averaged taps miss `Σ_{j<L} k_j` by more than `u` with
probability at most `2 exp(−N u²/(2 L v))`. -/
theorem record_sum_failure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (k : ℕ → ℝ) (ξ : Fin N × Fin L → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hind : iIndepFun ξ P) (hsub : ∀ p, HasSubgaussianMGF (ξ p) v P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u < |summedTaps (observedRecord k ξ ω) - ∑ j ∈ range L, k j|} ≤
      2 * Real.exp (-(N * u ^ 2) / (2 * (L * v))) := by
  refine le_trans (measureReal_mono ?_) (CurrentMM.p1_reset_sum_tail P hN hL ξ v hv hind hsub hu)
  intro ω hω
  simp only [Set.mem_ofPred_eq, summedTaps_observed hN] at hω ⊢
  have : ∑ j ∈ range L, k j + (∑ p, ξ p ω) / N - ∑ j ∈ range L, k j = (∑ p, ξ p ω) / N := by ring
  rw [this] at hω
  exact hω.le

/-- **Marginal failure bound at the paper's record count.** If `N ≥ 32 κ² L v log(4/β)/ε²`, the record's
scaled summed taps miss `κ Σ_{j<L} k_j` by more than `ε/4` with probability at most `β/2`. -/
theorem scaled_record_failure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (k : ℕ → ℝ) (ξ : Fin N × Fin L → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hind : iIndepFun ξ P) (hsub : ∀ p, HasSubgaussianMGF (ξ p) v P) {κ ε β : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hβ : 0 < β)
    (hcount : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N) :
    P.real {ω | ε / 4 < |κ * summedTaps (observedRecord k ξ ω) - κ * ∑ j ∈ range L, k j|} ≤ β / 2 := by
  have hu : 0 ≤ ε / (4 * κ) := by positivity
  have hfail := record_sum_failure P hN hL k ξ v hv hind hsub hu
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hset : {ω | ε / 4 < |κ * summedTaps (observedRecord k ξ ω) - κ * ∑ j ∈ range L, k j|} ⊆
      {ω | ε / (4 * κ) < |summedTaps (observedRecord k ξ ω) - ∑ j ∈ range L, k j|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hκ] at hω
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlog : Real.log (4 / β) ≤ N * (ε / (4 * κ)) ^ 2 / (2 * (L * v)) := by
    rw [div_le_iff₀ (by positivity)] at hcount
    rw [le_div_iff₀ (by positivity)]
    have e : N * (ε / (4 * κ)) ^ 2 = N * ε ^ 2 / (16 * κ ^ 2) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.exp (-(N * (ε / (4 * κ)) ^ 2) / (2 * (L * v))) ≤ β / 4 := by
    have e1 : -(N * (ε / (4 * κ)) ^ 2) / (2 * (L * v)) = -(N * (ε / (4 * κ)) ^ 2 / (2 * (L * v))) := by
      ring
    rw [e1]
    calc Real.exp (-(N * (ε / (4 * κ)) ^ 2 / (2 * (L * v)))) ≤ Real.exp (-Real.log (4 / β)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = β / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc _ ≤ _ := measureReal_mono hset
    _ ≤ _ := hfail
    _ ≤ β / 2 := by linarith

/-- **Truncation.** The taps before minus the taps during the pilot are the removed groups' moments, and their
sum over `j < L`, scaled by `κ`, misses the budget effect by at most `κ W̄ r̄^L/(1 − r̄)`. -/
theorem pilot_truncation {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (κ rbar Wbar : ℝ) (L : ℕ) (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ Wbar) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar)
    (hrbar : rbar < 1) :
    |κ * (∑ j ∈ range L, popTap s w r j) - κ * (∑ j ∈ range L, popTap (s.filter (fun i => ¬ p i)) w r j)
        - budgetEffect s p w r κ| ≤ κ * Wbar * rbar ^ L / (1 - rbar) := by
  have hdiff : ∀ j, popTap s w r j - popTap (s.filter (fun i => ¬ p i)) w r j =
      popTap (s.filter p) w r j := fun j => CurrentMM.p1_pilot_difference s p w r j
  have hsum : κ * (∑ j ∈ range L, popTap s w r j) -
      κ * (∑ j ∈ range L, popTap (s.filter (fun i => ¬ p i)) w r j) - budgetEffect s p w r κ =
      -(κ * ∑ i ∈ s.filter p, w i * r i ^ L / (1 - r i)) := by
    rw [← mul_sub, ← sum_sub_distrib]
    simp_rw [hdiff]
    unfold popTap budgetEffect
    rw [sum_comm, ← mul_sub, ← sum_sub_distrib, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_filter.1 hi).1
    have h1 : r i < 1 := (hr i hi').2.trans_lt hrbar
    have hne : r i ≠ 1 := h1.ne
    have hpos : (1 : ℝ) - r i ≠ 0 := by linarith
    rw [← mul_sum, geom_sum_eq hne]
    field_simp
    ring
  rw [hsum, abs_neg, abs_mul, abs_of_nonneg hκ, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ
  have h1r : 0 < 1 - rbar := by linarith
  have hterm : ∀ i ∈ s.filter p, |w i * r i ^ L / (1 - r i)| ≤ w i * (rbar ^ L / (1 - rbar)) := by
    intro i hi
    have hi' := (mem_filter.1 hi).1
    obtain ⟨hr0, hr1⟩ := hr i hi'
    have hden : 1 - rbar ≤ 1 - r i := by linarith
    have hpos : 0 < 1 - r i := by linarith
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hw i hi') (pow_nonneg hr0 L)) hpos.le), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i hi')
    exact div_le_div₀ (pow_nonneg (hr0.trans hr1) L) (pow_le_pow_left₀ hr0 hr1 L) h1r hden
  have hWR : ∑ i ∈ s.filter p, w i ≤ Wbar :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset p s) fun i hi _ => hw i hi).trans hW
  calc |∑ i ∈ s.filter p, w i * r i ^ L / (1 - r i)|
      ≤ ∑ i ∈ s.filter p, |w i * r i ^ L / (1 - r i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s.filter p, w i * (rbar ^ L / (1 - rbar)) := sum_le_sum hterm
    _ = (∑ i ∈ s.filter p, w i) * (rbar ^ L / (1 - rbar)) := by rw [sum_mul]
    _ ≤ Wbar * (rbar ^ L / (1 - rbar)) :=
        mul_le_mul_of_nonneg_right hWR (div_nonneg (pow_nonneg hrbar0 L) h1r.le)

/-- **Truncation of one population's budget.** `|κ Σ_{j<L} k_j − κ Σ_i w_i/(1 − r_i)| ≤ κ W̄ r̄^L/(1 − r̄)`. -/
theorem population_truncation {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (κ rbar Wbar : ℝ) (L : ℕ) (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : ∑ i ∈ s, w i ≤ Wbar) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar)
    (hrbar : rbar < 1) :
    |κ * (∑ j ∈ range L, popTap s w r j) - κ * ∑ i ∈ s, w i / (1 - r i)| ≤
      κ * Wbar * rbar ^ L / (1 - rbar) := by
  have hsum : κ * (∑ j ∈ range L, popTap s w r j) - κ * ∑ i ∈ s, w i / (1 - r i) =
      -(κ * ∑ i ∈ s, w i * r i ^ L / (1 - r i)) := by
    unfold popTap
    rw [sum_comm, ← mul_sub, ← sum_sub_distrib, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have h1 : r i < 1 := (hr i hi).2.trans_lt hrbar
    have hpos : (1 : ℝ) - r i ≠ 0 := by linarith
    have hneg : r i - 1 ≠ 0 := sub_ne_zero.mpr h1.ne
    rw [← mul_sum, geom_sum_eq h1.ne]
    field_simp
    ring
  rw [hsum, abs_neg, abs_mul, abs_of_nonneg hκ, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ
  have h1r : 0 < 1 - rbar := by linarith
  have hterm : ∀ i ∈ s, |w i * r i ^ L / (1 - r i)| ≤ w i * (rbar ^ L / (1 - rbar)) := by
    intro i hi
    obtain ⟨hr0, hr1⟩ := hr i hi
    have hden : 1 - rbar ≤ 1 - r i := by linarith
    have hpos : 0 < 1 - r i := by linarith
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hw i hi) (pow_nonneg hr0 L)) hpos.le), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact div_le_div₀ (pow_nonneg (hr0.trans hr1) L) (pow_le_pow_left₀ hr0 hr1 L) h1r hden
  calc |∑ i ∈ s, w i * r i ^ L / (1 - r i)|
      ≤ ∑ i ∈ s, |w i * r i ^ L / (1 - r i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * (rbar ^ L / (1 - rbar)) := sum_le_sum hterm
    _ = (∑ i ∈ s, w i) * (rbar ^ L / (1 - rbar)) := by rw [sum_mul]
    _ ≤ Wbar * (rbar ^ L / (1 - rbar)) :=
        mul_le_mul_of_nonneg_right hW (div_nonneg (pow_nonneg hrbar0 L) h1r.le)

/-- **The concrete pilot estimate succeeds whenever both marginal bounds hold.** If the baseline record's scaled
summed taps are within `ε/4` of `κ Σ_{j<L} k_j`, the pilot record's within `ε/4` of `κ Σ_{j<L} k¹_j`, and the
truncation error is at most `ε/2`, then `|Ê − κ ∫ (1 − r)⁻¹ dM_R| ≤ ε`. -/
theorem pilot_effect_succeeds {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (κ rbar Wbar ε : ℝ) {N₀ N₁ L : ℕ} (y₀ : Fin N₀ × Fin L → ℝ) (y₁ : Fin N₁ × Fin L → ℝ)
    (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (htail : κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2)
    (h₀ : |κ * summedTaps y₀ - κ * ∑ j ∈ range L, popTap s w r j| ≤ ε / 4)
    (h₁ : |κ * summedTaps y₁ - κ * ∑ j ∈ range L, popTap (s.filter fun i => ¬ p i) w r j| ≤ ε / 4) :
    |pilotEffectEstimate κ y₀ y₁ - budgetEffect s p w r κ| ≤ ε := by
  have htr := (pilot_truncation s p w r κ rbar Wbar L hκ hw hW hr hrbar0 hrbar).trans htail
  unfold pilotEffectEstimate
  obtain ⟨a₀, b₀⟩ := abs_le.1 h₀
  obtain ⟨a₁, b₁⟩ := abs_le.1 h₁
  obtain ⟨a₂, b₂⟩ := abs_le.1 htr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Theorem 7.5(ii), explicit form, any joint law of the two regimes.** Within each regime the noise terms are
independent and sub-Gaussian with variance proxy `v`; the two regimes may be arbitrarily dependent. If the depth
makes the truncation at most `ε/2` and `N₀, N₁ ≥ 32 κ² L v log(4/β)/ε²`, then
`P(|Ê − κ ∫ (1 − r)⁻¹ dM_R| > ε) ≤ β`. The baseline and pilot marginal bounds are `scaled_record_failure`; they
are combined by `Paper1Revision30.joint_pilot_budget_failure`. -/
theorem pilot_effect_failure {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ)
    (κ rbar Wbar ε β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N₀ N₁ L : ℕ} (ξ₀ : Fin N₀ × Fin L → Ω → ℝ) (ξ₁ : Fin N₁ × Fin L → Ω → ℝ) (v : ℝ≥0)
    (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hε : 0 < ε) (hβ : 0 < β) (hL : 0 < L) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (hv : 0 < v)
    (htail : κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2)
    (hcount₀ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₀)
    (hcount₁ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₁)
    (hind₀ : iIndepFun ξ₀ P) (hsub₀ : ∀ q, HasSubgaussianMGF (ξ₀ q) v P)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    P.real {ω | ε < |pilotEffectEstimate κ (observedRecord (popTap s w r) ξ₀ ω)
        (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω) - budgetEffect s p w r κ|} ≤ β := by
  have hpre := scaled_record_failure P hN₀ hL (popTap s w r) ξ₀ v hv hind₀ hsub₀ hκ hε hβ hcount₀
  have hpost := scaled_record_failure P hN₁ hL (popTap (s.filter fun i => ¬ p i) w r) ξ₁ v hv
    hind₁ hsub₁ hκ hε hβ hcount₁
  have hjoint := Paper1Revision30.joint_pilot_budget_failure P
    (fun ω => κ * summedTaps (observedRecord (popTap s w r) ξ₀ ω))
    (fun ω => κ * summedTaps (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω))
    (κ * ∑ j ∈ range L, popTap s w r j)
    (κ * ∑ j ∈ range L, popTap (s.filter fun i => ¬ p i) w r j) (ε / 4) (ε / 4) (β / 2) (β / 2)
    hpre hpost
  refine le_trans (measureReal_mono ?_) (hjoint.trans_eq (by ring))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  push Not at h
  obtain ⟨a, b⟩ := abs_le.1 h
  have htr := (pilot_truncation s p w r κ rbar Wbar L hκ.le hw hW hr hrbar0 hrbar).trans htail
  obtain ⟨a₂, b₂⟩ := abs_le.1 htr
  unfold pilotEffectEstimate at hω
  have hle : |κ * summedTaps (observedRecord (popTap s w r) ξ₀ ω) -
      κ * summedTaps (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω) -
      budgetEffect s p w r κ| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- `N(0, v)` noise is sub-Gaussian with variance proxy `v`. -/
theorem gaussian_noise_subgaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (v : ℝ≥0)
    (hX : Measurable X) (hlaw : P.map X = gaussianReal 0 v) : HasSubgaussianMGF X v P :=
  (HasSubgaussianMGF.id_map_iff hX.aemeasurable).1 (by rw [hlaw]; exact CurrentMM.p1_gaussian_hasSubgaussianMGF v)

/-- **Theorem 7.5(ii), explicit form, Gaussian tap noise.** Each recorded tap carries `N(0, v)` noise
(`v = σ²`), independent within each regime; the two regimes may be dependent in any way. -/
theorem pilot_effect_failure_gaussian {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w r : ι → ℝ) (κ rbar Wbar ε β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N₀ N₁ L : ℕ} (ξ₀ : Fin N₀ × Fin L → Ω → ℝ) (ξ₁ : Fin N₁ × Fin L → Ω → ℝ)
    (v : ℝ≥0) (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hε : 0 < ε) (hβ : 0 < β) (hL : 0 < L) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (hv : 0 < v)
    (htail : κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2)
    (hcount₀ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₀)
    (hcount₁ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₁)
    (hmeas₀ : ∀ q, Measurable (ξ₀ q)) (hlaw₀ : ∀ q, P.map (ξ₀ q) = gaussianReal 0 v)
    (hind₀ : iIndepFun ξ₀ P)
    (hmeas₁ : ∀ q, Measurable (ξ₁ q)) (hlaw₁ : ∀ q, P.map (ξ₁ q) = gaussianReal 0 v)
    (hind₁ : iIndepFun ξ₁ P) :
    P.real {ω | ε < |pilotEffectEstimate κ (observedRecord (popTap s w r) ξ₀ ω)
        (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω) - budgetEffect s p w r κ|} ≤ β :=
  pilot_effect_failure s p w r κ rbar Wbar ε β P ξ₀ ξ₁ v hκ hw hW hr hrbar0 hrbar hε hβ hL hN₀ hN₁ hv
    htail hcount₀ hcount₁ hind₀ (fun q => gaussian_noise_subgaussian P _ v (hmeas₀ q) (hlaw₀ q))
    hind₁ (fun q => gaussian_noise_subgaussian P _ v (hmeas₁ q) (hlaw₁ q))

/-- **Logarithmic depth.** For `0 < r̄ < 1` there is `C`, depending only on `(κ, r̄, W̄)`, such that for every
`ε ∈ (0, 1/2]` some depth `0 < L ≤ C log(1/ε)` makes the truncation `κ W̄ r̄^L/(1 − r̄)` at most `ε/2`. -/
theorem pilot_depth (κ rbar Wbar : ℝ) (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ C * Real.log (1 / ε) ∧
      κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2 := by
  have h1r : 0 < 1 - rbar := by linarith
  set A := max (Real.log (2 * κ * Wbar / (1 - rbar))) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  have hlam : 0 < Real.log (1 / rbar) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  set lam := Real.log (1 / rbar) with hlamdef
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(A / Real.log 2 + 1) / lam + 2 / Real.log 2, by positivity, ?_⟩
  intro ε hε hε2
  set x := Real.log (1 / ε) with hx
  have hx2 : Real.log 2 ≤ x := Real.log_le_log two_pos (by rw [le_div_iff₀ hε]; linarith)
  have hx0 : 0 < x := hl2.trans_le hx2
  set y := (A + x) / lam with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨⌈y⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · have hceil : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
    push_cast
    have hAx : A ≤ A / Real.log 2 * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hx2 hA0
    have h2x : 2 ≤ 2 / Real.log 2 * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      linarith
    have hyle : y ≤ (A / Real.log 2 + 1) / lam * x := by
      rw [hy, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlam]
      nlinarith
    nlinarith
  · -- `L lam ≥ A + x ≥ log(2κW̄/(1 − r̄)) + log(1/ε)`
    have hL : y ≤ ((⌈y⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil y]
    have hLlam : A + x ≤ ((⌈y⌉₊ + 1 : ℕ) : ℝ) * lam := by
      have := mul_le_mul_of_nonneg_right hL hlam.le
      rwa [hy, div_mul_cancel₀ _ hlam.ne'] at this
    set L := ⌈y⌉₊ + 1
    have hpos : 0 < 2 * κ * Wbar / (1 - rbar) := by positivity
    have hlogX : Real.log (2 * κ * Wbar / (1 - rbar) * (1 / ε)) ≤ L * lam := by
      rw [Real.log_mul hpos.ne' (by positivity)]
      have : Real.log (2 * κ * Wbar / (1 - rbar)) ≤ A := le_max_left _ _
      linarith
    have hrL : Real.log (rbar ^ L) = -(L * lam) := by
      rw [Real.log_pow, hlamdef, one_div, Real.log_inv]
      ring
    have hle : rbar ^ L ≤ (2 * κ * Wbar / (1 - rbar) * (1 / ε))⁻¹ := by
      rw [← Real.exp_log (pow_pos hr0 L), hrL, ← Real.exp_log (inv_pos.2 (by positivity) :
        0 < (2 * κ * Wbar / (1 - rbar) * (1 / ε))⁻¹), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith)
    calc κ * Wbar * rbar ^ L / (1 - rbar) ≤
        κ * Wbar * (2 * κ * Wbar / (1 - rbar) * (1 / ε))⁻¹ / (1 - rbar) := by
          gcongr
      _ = ε / 2 := by field_simp

/-- **Record count.** With `L ≤ C log(1/ε)` and `ε, β ≤ 1/2`, a count `N ≥ 96 C v κ² ε⁻² log(1/ε) log(1/β)`
meets the explicit requirement `N ≥ 32 κ² L v log(4/β)/ε²`. -/
theorem pilot_count (C κ ε β : ℝ) (v : ℝ≥0) (L : ℕ) (N : ℝ) (hC : 0 < C) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) (hLC : (L : ℝ) ≤ C * Real.log (1 / ε))
    (hN : 96 * C * v * κ ^ 2 * Real.log (1 / ε) * Real.log (1 / β) / ε ^ 2 ≤ N) :
    32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb2 : Real.log 2 ≤ Real.log (1 / β) := Real.log_le_log two_pos (by rw [le_div_iff₀ hβ]; linarith)
  have hlog4 : Real.log (4 / β) ≤ 3 * Real.log (1 / β) := by
    have e : (4 / β) = 4 * (1 / β) := by ring
    rw [e, Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hlog4' : 0 ≤ Real.log (4 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hxe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hprod : (L : ℝ) * Real.log (4 / β) ≤ (C * Real.log (1 / ε)) * (3 * Real.log (1 / β)) :=
    mul_le_mul hLC hlog4 hlog4' (by positivity)
  refine le_trans ?_ hN
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv : (0 : ℝ) ≤ v := v.2
  have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 32 * κ ^ 2 * v)
  nlinarith

/-- **Theorem 7.5(ii) (`n:pilot`), end to end.** Fix known `κ > 0`, a memory bound `0 < r̄ < 1` and total merged
weight at most `W̄ > 0`. There are constants `C_L, C_N > 0`, depending only on `(κ, r̄, W̄)`, such that for every
`ε, β ∈ (0, 1/2]` there is a depth `0 < L ≤ C_L log(1/ε)` with the following property. For every finite population
(any number of groups, any memories in `[0, r̄]`), every restriction `p`, and every probability space carrying
`N₀` baseline and `N₁` pilot records of the taps `0, …, L − 1` with i.i.d. `N(0, σ²)` noise within each regime
(any dependence across the two regimes), if `N₀, N₁ ≥ C_N σ² κ² ε⁻² log(1/ε) log(1/β)` then the pilot estimate
`Ê = κ Σ_{j<L} (k̄_j − k̄¹_j)` of the budget effect `κ ∫ (1 − r)⁻¹ dM_R` satisfies `P(|Ê − κ ∫ (1 − r)⁻¹ dM_R| > ε) ≤ β`. -/
theorem thm_7_5_ii_pilot_effect (κ rbar Wbar : ℝ) (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hW : 0 < Wbar) :
    ∃ CL > 0, ∃ CN > 0, ∀ ε β : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ CL * Real.log (1 / ε) ∧
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i ≤ Wbar → (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N₀ N₁ : ℕ)
        (ξ₀ : Fin N₀ × Fin L → Ω → ℝ) (ξ₁ : Fin N₁ × Fin L → Ω → ℝ) (σsq : ℝ≥0), 0 < σsq →
        0 < N₀ → 0 < N₁ →
        CN * σsq * κ ^ 2 * Real.log (1 / ε) * Real.log (1 / β) / ε ^ 2 ≤ N₀ →
        CN * σsq * κ ^ 2 * Real.log (1 / ε) * Real.log (1 / β) / ε ^ 2 ≤ N₁ →
        (∀ q, Measurable (ξ₀ q)) → (∀ q, P.map (ξ₀ q) = gaussianReal 0 σsq) → iIndepFun ξ₀ P →
        (∀ q, Measurable (ξ₁ q)) → (∀ q, P.map (ξ₁ q) = gaussianReal 0 σsq) → iIndepFun ξ₁ P →
        P.real {ω | ε < |pilotEffectEstimate κ (observedRecord (popTap s w r) ξ₀ ω)
          (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω) - budgetEffect s p w r κ|} ≤ β := by
  obtain ⟨C, hC, hdepth⟩ := pilot_depth κ rbar Wbar hκ hr0 hr1 hW
  refine ⟨C, hC, 96 * C, by positivity, ?_⟩
  intro ε β hε hε2 hβ hβ2
  obtain ⟨L, hL, hLC, htail⟩ := hdepth ε hε hε2
  refine ⟨L, hL, hLC, ?_⟩
  intro ι s p _ w r hw hWs hr Ω _ P _ N₀ N₁ ξ₀ ξ₁ σsq hσ hN₀ hN₁ hc₀ hc₁ hm₀ hl₀ hi₀ hm₁ hl₁ hi₁
  have hc₀' := pilot_count C κ ε β σsq L N₀ hC hε hε2 hβ hβ2 hLC (by simpa [mul_assoc] using hc₀)
  have hc₁' := pilot_count C κ ε β σsq L N₁ hC hε hε2 hβ hβ2 hLC (by simpa [mul_assoc] using hc₁)
  exact pilot_effect_failure_gaussian s p w r κ rbar Wbar ε β P ξ₀ ξ₁ σsq hκ hw hWs hr hr0.le hr1 hε hβ hL
    hN₀ hN₁ hσ htail hc₀' hc₁' hm₀ hl₀ hi₀ hm₁ hl₁ hi₁

/-- **The concrete pilot policy on the post-restriction budget.** The pilot record alone gives
`Ŝ' = a + κ Σ_{j<L} k̄¹_j` for the post-restriction budget `S' = a + κ ∫ (1 − r)⁻¹ dM_{R̄}`. The ceiling policy
`ceilingDecision Ŝ' ε s̄` (declare "meets" if `Ŝ' + ε < s̄`, "breaches" if `s̄ < Ŝ' − ε`, otherwise abstain)
makes a wrong declaration with probability at most `β/2`, under the same depth and count conditions. -/
theorem pilot_post_budget_ceiling {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w r : ι → ℝ) (a κ rbar Wbar ε β ceiling : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N₁ L : ℕ} (ξ₁ : Fin N₁ × Fin L → Ω → ℝ) (v : ℝ≥0)
    (hκ : 0 < κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hε : 0 < ε) (hβ : 0 < β) (hL : 0 < L) (hN₁ : 0 < N₁) (hv : 0 < v)
    (htail : κ * Wbar * rbar ^ L / (1 - rbar) ≤ ε / 2)
    (hcount₁ : 32 * κ ^ 2 * L * v * Real.log (4 / β) / ε ^ 2 ≤ N₁)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    let post := a + κ * ∑ i ∈ s.filter (fun i => ¬ p i), w i / (1 - r i)
    let est := fun ω => a + κ * summedTaps (observedRecord (popTap (s.filter fun i => ¬ p i) w r) ξ₁ ω)
    P.real {ω | (Paper1Revision29.ceilingDecision (est ω) ε ceiling = some true ∧ ceiling ≤ post) ∨
      (Paper1Revision29.ceilingDecision (est ω) ε ceiling = some false ∧ post ≤ ceiling)} ≤ β / 2 := by
  intro post est
  set t := s.filter (fun i => ¬ p i)
  have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (mem_filter.1 hi).1
  have hWt : ∑ i ∈ t, w i ≤ Wbar :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ => hw i hi).trans hW
  have hrt : ∀ i ∈ t, 0 ≤ r i ∧ r i ≤ rbar := fun i hi => hr i (mem_filter.1 hi).1
  have htr := (population_truncation t w r κ rbar Wbar L hκ.le hwt hWt hrt hrbar0 hrbar).trans htail
  have hpost := scaled_record_failure P hN₁ hL (popTap t w r) ξ₁ v hv hind₁ hsub₁ hκ hε hβ hcount₁
  refine le_trans (measureReal_mono ?_) hpost
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  push Not at h
  obtain ⟨a₁, b₁⟩ := abs_le.1 h
  obtain ⟨a₂, b₂⟩ := abs_le.1 htr
  have hclose : |est ω - post| ≤ ε := by
    simp only [est, post]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hs := Paper1Revision29.ceiling_decision_sound (est ω) post ε ceiling hclose
  rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (not_lt_of_ge h2) (hs.1 h1)
  · exact (not_lt_of_ge h2) (hs.2 h1)

end Paper1Revision41
