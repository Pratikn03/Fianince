import PublicationRevision48e
import PublicationRevision41c

/-!
# Paper 1, Theorem 7.1(ii) on the hard pair of the lower bound: the plug-in rule decides at the matching length

Theorem 7.1(ii): "For halting the largest group [...] there are pairs of `K`-group economies [...] on which, over a
nonempty interval of ceilings, the restriction meets `s̄` in one economy and breaches it in the other. Deciding
which, with both error probabilities at most `1/4`, requires `T ≥ c (Δη)^{-(4K−2)}`; on the compact classes of
Theorem 6.1(iii), a record of that length up to a logarithm suffices to recover the composition to any fixed
accuracy, and hence to decide."

`thm_7_1_ii_decide_logconf` (file 48e) needs a decision margin `μ_d` fixed independently of `Δ`. This file shows
that on the pair of Proposition 7.2(ii) (`lemma_everyK`, file 41c) such a margin exists: the gap between the two
post-halt budgets is at least `κ W (max ω² − max ω¹)/(2(1 − r_c))` for all small `Δ`, so at the midpoint ceiling
both economies are at distance at least a quarter of that from the ceiling. Consequently the plug-in rule from one
passive record of length `L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, `L ≤ A(1 + log(1/Δ))`, says "meets" in the
economy where the halt meets the ceiling and "breaches" in the other, each except with probability `β`.

* `targetK_margin_eventually_half`: the separation margin of `p1_targetK_separation` exceeds half its `Δ = 0` value
  for all small `Δ`;
* `pair_in_class`: the two rules (with merged weights `W ω`) lie in one compact class (`PronyClass`);
* `thm_7_1_ii_hard_pair_decides`: the statement above.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision48

open Paper1Revision41 CurrentMM

/-- The separation margin exceeds half its value at `Δ = 0` for all small `Δ`. -/
theorem targetK_margin_eventually_half {v₁ v₂ d : ℝ} (n : ℕ) (hn : n ≠ 0) (hd : 0 < d) (hv : v₁ < v₂) :
    ∃ δ > 0, ∀ Δ, 0 ≤ Δ → Δ < δ → (v₂ - v₁) / (2 * d) < p1TargetKMargin v₁ v₂ d Δ n := by
  have hcont : ContinuousAt (fun Δ : ℝ => p1TargetKMargin v₁ v₂ d Δ n) 0 := by
    unfold p1TargetKMargin
    have h1 : (d * (d - 0)) ≠ 0 := by simp [hd.ne']
    have h2 : (d ^ n * (d - 0)) ≠ 0 := by simp [hd.ne']
    apply ContinuousAt.sub
    apply ContinuousAt.sub continuousAt_const
    · exact (continuousAt_const.mul (continuousAt_id.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)) h1))
    · exact (continuousAt_const.mul ((continuousAt_id.pow n).div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)) h2))
  have h0 : p1TargetKMargin v₁ v₂ d 0 n = (v₂ - v₁) / d := by
    unfold p1TargetKMargin; simp [zero_pow hn]
  have hlt : (v₂ - v₁) / (2 * d) < p1TargetKMargin v₁ v₂ d 0 n := by
    rw [h0, div_lt_div_iff₀ (by positivity) hd]; nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hlt))
  exact ⟨δ, hδ, fun Δ h0 hlt => hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hlt)⟩

/-- **The two rules lie in one compact class** of Theorem 6.1(iii): nodes `{s₁, s₂}` (finite, hence compact),
separation `γ` = the least gap of either rule, merged weights `W ω` in `[W min_i min(ω₁ i, ω₂ i), W]`. -/
theorem pair_in_class {K : ℕ} (hK : 2 ≤ K) (s₁ s₂ ω₁ ω₂ : Fin K → ℝ) (W : ℝ)
    (h₁ : StrictMono s₁) (h₂ : StrictMono s₂) (hb₁ : ∀ i, |s₁ i| ≤ 1) (hb₂ : ∀ i, |s₂ i| ≤ 1)
    (hp₁ : ∀ i, 0 < ω₁ i) (hp₂ : ∀ i, 0 < ω₂ i) (hs₁ : ∑ i, ω₁ i = 1) (hs₂ : ∑ i, ω₂ i = 1) (hW : 0 < W) :
    ∃ C : PronyClass K, s₁ ∈ C.S ∧ s₂ ∈ C.S ∧ (∀ i, W * ω₁ i ∈ Icc C.ωmin C.ωmax) ∧
      (∀ i, W * ω₂ i ∈ Icc C.ωmin C.ωmax) := by
  classical
  set Pairs := (univ : Finset (Fin K × Fin K)).filter (fun p => p.1 < p.2) with hPairs
  set vals := Pairs.image (fun p => min (s₁ p.2 - s₁ p.1) (s₂ p.2 - s₂ p.1)) with hvals
  set Γ := insert (1 : ℝ) vals with hΓ
  have hΓne : Γ.Nonempty := insert_nonempty _ _
  set γ := Γ.min' hΓne with hγdef
  have hγpos : 0 < γ := by
    rw [hγdef, Finset.lt_min'_iff]
    intro y hy
    rcases mem_insert.1 hy with h | h
    · rw [h]; exact one_pos
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      have hlt := (mem_filter.1 hp).2
      exact lt_min (sub_pos.2 (h₁ hlt)) (sub_pos.2 (h₂ hlt))
  have hγle : ∀ i j : Fin K, i < j → γ ≤ min (s₁ j - s₁ i) (s₂ j - s₂ i) := by
    intro i j hij
    apply Finset.min'_le
    exact mem_insert_of_mem (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hij⟩, rfl⟩)
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  set wmin := univ.inf' hne (fun i => min (ω₁ i) (ω₂ i)) with hwmin
  have hwmin_pos : 0 < wmin := by
    rw [hwmin, Finset.lt_inf'_iff]; intro i _; exact lt_min (hp₁ i) (hp₂ i)
  have hwmin_le : ∀ i, wmin ≤ min (ω₁ i) (ω₂ i) := fun i => Finset.inf'_le _ (mem_univ i)
  have hω₁1 : ∀ i, ω₁ i ≤ 1 := fun i => by
    rw [← hs₁]; exact single_le_sum (fun j _ => (hp₁ j).le) (mem_univ i)
  have hω₂1 : ∀ i, ω₂ i ≤ 1 := fun i => by
    rw [← hs₂]; exact single_le_sum (fun j _ => (hp₂ j).le) (mem_univ i)
  have hwmin1 : wmin ≤ 1 := (hwmin_le ⟨0, by omega⟩).trans ((min_le_left _ _).trans (hω₁1 _))
  let C : PronyClass K :=
    { S := {s₁, s₂}
      compact := (Set.toFinite ({s₁, s₂} : Set (Fin K → ℝ))).isCompact
      γ := γ
      γpos := hγpos
      sep := by
        intro s hs i j hij
        rcases hs with rfl | hs
        · exact (hγle i j hij).trans (min_le_left _ _)
        · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact (hγle i j hij).trans (min_le_right _ _)
      box := by
        intro s hs i
        rcases hs with rfl | hs
        · exact hb₁ i
        · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hb₂ i
      ωmin := W * wmin
      ωmax := W
      ωmin_pos := mul_pos hW hwmin_pos
      ωle := by nlinarith }
  refine ⟨C, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left ((hwmin_le i).trans (min_le_left _ _)) hW.le
  · calc W * ω₁ i ≤ W * 1 := mul_le_mul_of_nonneg_left (hω₁1 i) hW.le
      _ = W := mul_one W
  · exact mul_le_mul_of_nonneg_left ((hwmin_le i).trans (min_le_right _ _)) hW.le
  · calc W * ω₂ i ≤ W * 1 := mul_le_mul_of_nonneg_left (hω₂1 i) hW.le
      _ = W := mul_one W

/-- `haltLargestBudget` of a rule with merged weights `W ω` is the post-halt budget of `p1_targetK_separation`
(`d = 1 − r_c`). -/
theorem haltLargestBudget_rule {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) (a κ rc Δ W : ℝ)
    (s ω : Fin K → ℝ) :
    haltLargestBudget hne a κ rc Δ (s, fun i => W * ω i) =
      (a + κ * W * p1Activity univ s ω (1 - rc) Δ) -
        κ * univ.sup' hne (fun i => W * ω i / ((1 - rc) - Δ * s i)) := by
  unfold haltLargestBudget groupLoad p1Activity
  have hf : (fun i => (s, fun i => W * ω i).2 i / (1 - (rc + Δ * (s, fun i => W * ω i).1 i))) =
      fun i => W * ω i / ((1 - rc) - Δ * s i) := by
    funext i; simp only; congr 1; ring
  rw [hf]
  have hs : ∑ i, W * ω i / ((1 - rc) - Δ * s i) = W * ∑ i, ω i / ((1 - rc) - Δ * s i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs]; ring

/-- **Theorem 7.1(ii) on the hard pair: the plug-in rule decides at the matching record length.** The rules of
`lemma_everyK` (the pair of Proposition 7.2(ii)) depend only on `K`. For all primitives there are `δ, A, B > 0` such
that for every spacing `Δ < δ` some depth `L ≤ A(1 + log(1/Δ))` works for every `β ∈ (0, 1]`: the post-halt
budgets satisfy `R² < R¹`, and at the midpoint ceiling `s̄ = (R¹ + R²)/2` (halting meets `s̄` in economy 2 and
breaches it in economy 1) the plug-in decision from one stationary record of length
`n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}` errs with probability at most `β` in each economy. -/
theorem thm_7_1_ii_hard_pair_decides (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      ∀ (a κ m rbar W rc : ℝ), 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < W → |rc| < 1 →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ 1 - |rc| →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ (hne : (univ : Finset (Fin K)).Nonempty),
        haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i) <
          haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) ∧
        ∀ β : ℝ, 0 < β → β ≤ 1 →
        ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
        ∀ (σ : ℝ), 0 < σ → 0 ≤ a →
        ∀ (ψ₁ ψ₂ : ℕ → ℝ),
          (∀ i, rc + Δ * s₁ i ∈ Icc 0 rbar) → (∀ i, rc + Δ * s₂ i ∈ Icc 0 rbar) →
          a + κ * ∑ i, W * ω₁ i / (1 - (rc + Δ * s₁ i)) ≤ 1 - m →
          a + κ * ∑ i, W * ω₂ i / (1 - (rc + Δ * s₂ i)) ≤ 1 - m →
          ψ₁ 0 = 1 → (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ω₁ i) (fun i => rc + Δ * s₁ i) a κ k * ψ₁ (j - k)) →
          ψ₂ 0 = 1 → (∀ j, ψ₂ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ω₂ i) (fun i => rc + Δ * s₂ i) a κ k * ψ₂ (j - k)) →
          (recordLaw n ψ₁ σ).real {y | haltLargestBudget hne a κ rc Δ
              (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
            (haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) +
              haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i)) / 2} ≤ β ∧
          (recordLaw n ψ₂ σ).real {y | ¬ haltLargestBudget hne a κ rc Δ
              (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
            (haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) +
              haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i)) / 2} ≤ β := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax⟩ := lemma_everyK K hK
  refine ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, ?_⟩
  intro a κ m rbar W rc hκ hm hr0 hr1 hW hrc
  obtain ⟨C, hC1, hC2, hw1, hw2⟩ := pair_in_class hK s₁ s₂ ω₁ ω₂ W hm1 hm2 hb1 hb2 hp1 hp2 hs1 hs2 hW
  set d : ℝ := 1 - rc with hddef
  have hd : 0 < d := by have := (abs_lt.1 hrc).2; rw [hddef]; linarith
  have hne0 : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  set v₁ := univ.sup' hne0 ω₁ with hv₁
  set v₂ := univ.sup' hne0 ω₂ with hv₂
  have hv : v₁ < v₂ := hmax hne0
  obtain ⟨δm, hδm, hmarg⟩ := targetK_margin_eventually_half (v₁ := v₁) (v₂ := v₂) (2 * K - 1) (by omega) hd hv
  set μd : ℝ := κ * W * ((v₂ - v₁) / (2 * d)) / 2 with hμddef
  have hμd : 0 < μd := by
    have : 0 < (v₂ - v₁) / (2 * d) := div_pos (by linarith) (by positivity)
    positivity
  obtain ⟨A, hA, B, hB, hdec⟩ :=
    thm_7_1_ii_decide_logconf (by omega) C κ m rbar W μd 1 hκ hm hr0 hr1 hW.le hμd one_pos
  refine ⟨min δm (min 1 d), lt_min hδm (lt_min one_pos hd), A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔδ hΔrc
  have hΔδm : Δ < δm := lt_of_lt_of_le hΔδ (min_le_left _ _)
  have hΔ1 : Δ < 1 := lt_of_lt_of_le hΔδ ((min_le_right _ _).trans (min_le_left _ _))
  have hΔd : Δ < d := lt_of_lt_of_le hΔδ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨L, hL, hKL, hLA, hrest⟩ := hdec Δ hΔ hΔ1.le
  refine ⟨L, hL, hLA, ?_⟩
  intro hne
  set R₁ := haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) with hR₁
  set R₂ := haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i) with hR₂
  -- the uniform gap between the post-halt budgets
  have hsep := p1_targetK_separation (a := a) (κ := κ) (W := W) (d := d) (Δ := Δ) univ univ hne hne s₁ ω₁ s₂ ω₂
    (2 * K - 1) hκ.le hW.le hΔ.le hΔd (fun i _ => hb1 i) (fun i _ => hb2 i) (fun i _ => (hp1 i).le)
    (fun i _ => (hp2 i).le) hs1 hs2 (fun k hk => hmom k hk)
  have e1 : R₁ = (a + κ * W * p1Activity univ s₁ ω₁ d Δ) -
      κ * univ.sup' hne (fun i => W * ω₁ i / (d - Δ * s₁ i)) := by
    rw [hR₁, haltLargestBudget_rule]
  have e2 : R₂ = (a + κ * W * p1Activity univ s₂ ω₂ d Δ) -
      κ * univ.sup' hne (fun i => W * ω₂ i / (d - Δ * s₂ i)) := by
    rw [hR₂, haltLargestBudget_rule]
  have hgap : 2 * μd < R₁ - R₂ := by
    rw [e1, e2]
    have hm' := hmarg Δ hΔ.le hΔδm
    have hκW : 0 < κ * W := mul_pos hκ hW
    have h1 : κ * W * ((v₂ - v₁) / (2 * d)) < κ * W * p1TargetKMargin v₁ v₂ d Δ (2 * K - 1) :=
      mul_lt_mul_of_pos_left hm' hκW
    have h2 : 2 * μd = κ * W * ((v₂ - v₁) / (2 * d)) := by rw [hμddef]; ring
    exact lt_of_lt_of_le (h2 ▸ h1) hsep
  have hlt : R₂ < R₁ := by linarith
  refine ⟨hlt, ?_⟩
  intro β hβ hβ1 n hn σ hσ ha ψ₁ ψ₂ hr1' hr2' hS1 hS2 hψ1 hrec1 hψ2 hrec2
  have hWs1 : ∑ i, W * ω₁ i ≤ W := by rw [← mul_sum, hs1, mul_one]
  have hWs2 : ∑ i, W * ω₂ i ≤ W := by rw [← mul_sum, hs2, mul_one]
  have hm1' : μd ≤ |R₁ - (R₁ + R₂) / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hm2' : μd ≤ |R₂ - (R₁ + R₂) / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hd1 := (hrest β hβ hβ1 n hn rc hrc hΔrc s₁ hC1 (fun i => W * ω₁ i) hw1 a σ ha hσ hr1' hWs1 hS1 ψ₁ hψ1
    hrec1).1 hne ((R₁ + R₂) / 2) hm1'
  have hd2 := (hrest β hβ hβ1 n hn rc hrc hΔrc s₂ hC2 (fun i => W * ω₂ i) hw2 a σ ha hσ hr2' hWs2 hS2 ψ₂ hψ2
    hrec2).1 hne ((R₁ + R₂) / 2) hm2'
  constructor
  · refine (measureReal_mono ?_).trans hd1
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hiff
    have : R₁ ≤ (R₁ + R₂) / 2 := hiff.1 hy
    linarith
  · refine (measureReal_mono ?_).trans hd2
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hiff
    exact hy (hiff.2 (by linarith))

end Paper1Revision48
