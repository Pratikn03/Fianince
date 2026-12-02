import PublicationRevision48f
import PublicationRevision41e

/-!
# Paper 1, Theorem 7.1(ii) (`n:separation`): the lower and the upper bound for the same record law

Theorem 7.1(ii): for halting the largest group there are pairs of `K`-group economies on which "deciding which, with
both error probabilities at most `1/4`, requires `T ≥ c (Δη)^{-(4K−2)}`" and on which "a record of that length up to
a logarithm suffices [...] to decide [...] at the midpoint ceiling".

The lower bound (`prop_7_2_ii_halt_everyK_stationary`, file 41e) is stated for the law
`stationaryRecordLaw a κ q rate σ n` (filter `cohortFilter a κ q rate`, the reset impulse response over impact);
the upper bound (`thm_7_1_ii_hard_pair_decides`, file 48f) for `recordLaw n ψ σ` with any `ψ` satisfying `ψ 0 = 1`
and the autoregressive recursion with coefficients `Paper1Revision40.passiveAR`. Revision 48's note (item 5) records
that no lemma identified the two filters for the same economy. This file supplies it:

* `cohortAR_eq_passiveAR`: with merged weights `w_i = q_i η_i` (`q i * rate i`) and memories `r_i = 1 − η_i`
  (`1 − rate i`) the two autoregressive coefficient sequences are equal;
* `cohortFilter_passive_recursion`: `cohortFilter` satisfies `ψ 0 = 1` and the `passiveAR` recursion (only `κ ≠ 0`
  is used; no stability assumption);
* `causal_filter_unique`, `filter_eq_cohortFilter`: the recursion determines the filter, so every `ψ` allowed by the
  48-series theorems **is** `cohortFilter`;
* `recordLaw_eq_stationaryRecordLaw`: hence `recordLaw n ψ σ = stationaryRecordLaw a κ q rate σ n`;
* `halt_pair_decides_of_rules`: the argument of 48f for any pair with the listed properties (48f states it only
  existentially, for the pair of `lemma_everyK`);
* `thm_7_1_ii_one_law`: **Theorem 7.1(ii) for halting the largest group, one law.** On the pair of Proposition
  7.2(ii) (`lemma_everyK`), for the same economies `(q, rate)`, `(q', rate')` and the same law
  `stationaryRecordLaw`: the clauses of Proposition 7.2(ii), the lower bound `n ≥ c Δ^{-(4K−2)}` for any test with
  both errors at most `1/4`, and the upper bound (plug-in decision at the midpoint ceiling with both errors at most
  `β` from `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, `L ≤ A(1 + log(1/Δ))`).
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision51

open Paper1Revision41 Paper1Revision48 CurrentMM

/-! ## The two filters agree -/

/-- The cohort kernel is the kernel tap of the merged weights `q_i η_i` at memories `1 − η_i`. -/
theorem cohortKernel_eq_kernelTap {K : ℕ} (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) (j : ℕ) :
    cohortKernel q rate j = Paper1Revision40.kernelTap univ w r j := by
  unfold cohortKernel Paper1Revision40.kernelTap
  exact sum_congr rfl fun i _ => by rw [← hw i, ← hr i]

/-- **The autoregressive coefficients agree**: `cohortAR` (file 41e) is `passiveAR` (Revision 40) of the same
economy. -/
theorem cohortAR_eq_passiveAR {K : ℕ} (a κ : ℝ) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) (j : ℕ) :
    cohortAR a κ q rate j = Paper1Revision40.passiveAR univ w r a κ j := by
  unfold cohortAR Paper1Revision40.passiveAR
  rw [cohortKernel_eq_kernelTap q rate w r hw hr j]

/-- `cohortFilter` satisfies `ψ 0 = 1` and its own autoregressive recursion; only `κ ≠ 0` is needed. -/
theorem cohortFilter_recursion {K : ℕ} (a κ : ℝ) (hκ : κ ≠ 0) (q rate : Fin K → ℝ) :
    cohortFilter a κ q rate 0 = 1 ∧
      ∀ j, cohortFilter a κ q rate (j + 1) =
        ∑ k ∈ range (j + 1), cohortAR a κ q rate k * cohortFilter a κ q rate (j - k) := by
  refine ⟨by simp [cohortFilter, p1_impulse_zero, hκ], fun t => ?_⟩
  simp only [cohortFilter, cohortAR]
  rw [p1_impulse_closed_loop_recursion, add_div]
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', Finset.mem_range,
    Nat.succ_pos, Nat.sub_zero]
  rw [mul_sum, sum_div]
  congr 1
  · simp only [ite_true]
    field_simp
  · exact sum_congr rfl fun j _ => by field_simp

/-- **`cohortFilter` satisfies the hypotheses of the 48-series theorems**: `ψ 0 = 1` and the `passiveAR` recursion
for the same economy (merged weights `w_i = q_i η_i`, memories `r_i = 1 − η_i`). -/
theorem cohortFilter_passive_recursion {K : ℕ} (a κ : ℝ) (hκ : κ ≠ 0) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) :
    cohortFilter a κ q rate 0 = 1 ∧
      ∀ j, cohortFilter a κ q rate (j + 1) =
        ∑ k ∈ range (j + 1), Paper1Revision40.passiveAR univ w r a κ k * cohortFilter a κ q rate (j - k) := by
  obtain ⟨h0, hrec⟩ := cohortFilter_recursion a κ hκ q rate
  refine ⟨h0, fun j => ?_⟩
  rw [hrec j]
  exact sum_congr rfl fun k _ => by rw [cohortAR_eq_passiveAR a κ q rate w r hw hr k]

/-- **A causal filter is determined by its recursion**: `ψ 0 = 1` and `ψ (j + 1) = Σ_{k ≤ j} φ_k ψ_{j−k}`. -/
theorem causal_filter_unique (φ ψ ψ' : ℕ → ℝ) (h0 : ψ 0 = 1) (h0' : ψ' 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ range (j + 1), φ k * ψ (j - k))
    (hrec' : ∀ j, ψ' (j + 1) = ∑ k ∈ range (j + 1), φ k * ψ' (j - k)) : ψ = ψ' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0, h0']
    | succ j =>
      rw [hrec, hrec']
      exact sum_congr rfl fun k hk => by
        have : j - k < j + 1 := by have := mem_range.1 hk; omega
        rw [ih (j - k) this]

/-- **Every filter allowed by the 48-series theorems is the cohort filter** of the same economy. -/
theorem filter_eq_cohortFilter {K : ℕ} (a κ : ℝ) (hκ : κ ≠ 0) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ range (j + 1), Paper1Revision40.passiveAR univ w r a κ k * ψ (j - k)) :
    ψ = cohortFilter a κ q rate := by
  obtain ⟨h0, hrec'⟩ := cohortFilter_passive_recursion a κ hκ q rate w r hw hr
  exact causal_filter_unique _ ψ _ hψ0 h0 hrec hrec'

/-- `recordLaw` of the cohort filter is, by definition, `stationaryRecordLaw`. -/
theorem recordLaw_cohortFilter {K : ℕ} (n : ℕ) (a κ : ℝ) (q rate : Fin K → ℝ) (σ : ℝ) :
    recordLaw n (cohortFilter a κ q rate) σ = stationaryRecordLaw a κ q rate σ n := rfl

/-- **The two record laws of the same economy are equal.** For any `ψ` with `ψ 0 = 1` and the `passiveAR`
recursion of the economy (merged weights `w_i = q_i η_i`, memories `r_i = 1 − η_i`),
`recordLaw n ψ σ = stationaryRecordLaw a κ q rate σ n`. -/
theorem recordLaw_eq_stationaryRecordLaw {K : ℕ} (n : ℕ) (a κ : ℝ) (hκ : κ ≠ 0) (q rate w r : Fin K → ℝ)
    (hw : ∀ i, q i * rate i = w i) (hr : ∀ i, 1 - rate i = r i) (σ : ℝ) (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ range (j + 1), Paper1Revision40.passiveAR univ w r a κ k * ψ (j - k)) :
    recordLaw n ψ σ = stationaryRecordLaw a κ q rate σ n := by
  rw [filter_eq_cohortFilter a κ hκ q rate w r hw hr ψ hψ0 hrec]
  rfl

/-- **The cohort parametrization is always available** (satisfiability of the economy hypotheses `hr`, `hq` used
below): for memories `r_i < 1` and merged weights `w_i` there are activities `q` and rates `η` with `1 − η_i = r_i`
and `q_i η_i = w_i`, namely `η_i = 1 − r_i`, `q_i = w_i/(1 − r_i)`. -/
theorem cohort_economy_exists {K : ℕ} (w r : Fin K → ℝ) (hr : ∀ i, r i < 1) :
    ∃ q rate : Fin K → ℝ, (∀ i, 1 - rate i = r i) ∧ (∀ i, q i * rate i = w i) := by
  refine ⟨fun i => w i / (1 - r i), fun i => 1 - r i, fun i => by ring, fun i => ?_⟩
  have hne : 1 - r i ≠ 0 := sub_ne_zero.2 (hr i).ne'
  exact div_mul_cancel₀ (w i) hne

/-! ## The decision on a given pair (the argument of file 48f, for any pair with the listed properties) -/

/-- On a cohort economy with memories `r_c + Δ s_i` and merged weights `W ω_i`, the group loads of the composition
`(s, W ω)` are the activities `q_i`, so `haltLargestBudget` is `S − κ max_i q_i`. -/
theorem haltLargestBudget_cohort {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) (a κ rc Δ W : ℝ)
    (s ω q rate : Fin K → ℝ) (hr : ∀ i, 1 - rate i = rc + Δ * s i) (hq : ∀ i, q i * rate i = W * ω i)
    (hrate : ∀ i, rate i ≠ 0) :
    haltLargestBudget hne a κ rc Δ (s, fun i => W * ω i) = econBudget a κ q - κ * univ.sup' hne q := by
  have hload : groupLoad rc Δ (s, fun i => W * ω i) = q := by
    funext i
    unfold groupLoad
    simp only
    rw [show 1 - (rc + Δ * s i) = rate i by linarith [hr i], ← hq i, mul_div_assoc, div_self (hrate i), mul_one]
  rw [haltLargestBudget_eq_econ, hload]

/-- **Theorem 7.1(ii) decision on a given hard pair** (file 48f's argument, for any pair of rules with the listed
properties). -/
theorem halt_pair_decides_of_rules (K : ℕ) (hK : 2 ≤ K) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ)
    (hm1 : StrictMono s₁) (hm2 : StrictMono s₂) (hb1 : ∀ i, |s₁ i| ≤ 1) (hb2 : ∀ i, |s₂ i| ≤ 1)
    (hp1 : ∀ i, 0 < ω₁ i) (hp2 : ∀ i, 0 < ω₂ i) (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j)
    (hmax : ∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) :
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

/-- Economy hypotheses of file 48 from those of file 41e: memories `r_c + Δ s_i ∈ [0, 1 − μ]` (`Δ ≤ r_c`,
`r_c + Δ ≤ 1 − μ`, nodes in `[−1, 1]`) and stability `a + κ Σ_i W ω_i/(1 − r_i) ≤ a + κ W/μ`. -/
theorem economy_bounds_of_window {K : ℕ} (κ W μ rc Δ : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ)
    (hΔ : 0 < Δ) (hΔrc : Δ ≤ rc) (hwin : rc + Δ ≤ 1 - μ) (s ω : Fin K → ℝ) (hb : ∀ i, |s i| ≤ 1)
    (hp : ∀ i, 0 < ω i) (hs : ∑ i, ω i = 1) :
    (∀ i, rc + Δ * s i ∈ Icc 0 (1 - μ)) ∧ κ * ∑ i, W * ω i / (1 - (rc + Δ * s i)) ≤ κ * (W / μ) := by
  have hmem : ∀ i, rc + Δ * s i ∈ Icc 0 (1 - μ) := fun i => by
    have := abs_le.1 (hb i)
    constructor <;> nlinarith
  refine ⟨hmem, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hκ.le
  have hterm : ∀ i ∈ (univ : Finset (Fin K)), W * ω i / (1 - (rc + Δ * s i)) ≤ W * ω i / μ := fun i _ => by
    have h1 : μ ≤ 1 - (rc + Δ * s i) := by have := (hmem i).2; linarith
    exact div_le_div_of_nonneg_left (mul_nonneg hW.le (hp i).le) hμ h1
  refine (sum_le_sum hterm).trans_eq ?_
  rw [← sum_div, ← mul_sum, hs, mul_one]

/-! ## Theorem 7.1(ii), halting the largest group: one law -/

/-- **Theorem 7.1(ii) for halting the largest group, lower and upper bound for the same record law.** The pair of
Proposition 7.2(ii) (`lemma_everyK`: rules depending only on `K`, unit mass, positive weights, equal moments of
degree `< 2K − 1`, distinct largest weights). For primitives `a ≥ 0`, `κ, W, μ > 0`, `0 < r_c < 1 − μ`,
`a + κW/μ ≤ s < 1`, `σ > 0`, there are `δ, A, B > 0` such that for every spacing `Δ < δ` with `Δ ≤ r_c`,
`r_c + Δ ≤ 1 − μ` some depth `L ≤ A(1 + log(1/Δ))` works, and for the two cohort economies
(memories `r_c + Δ s^ℓ_i`, merged weights `W ω^ℓ_i`):

* the clauses of Proposition 7.2(ii): budgets within `2κWΔ^{2K−1}/μ^{2K}`, post-halt budgets `R' < R`, and every
  ceiling in `[R', R)` is met in the second economy and breached in the first;
* **lower bound**: any test with both errors at most `1/4` under `stationaryRecordLaw` needs
  `n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}`;
* **upper bound, same law**: for every `β ∈ (0, 1]` and `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, the
  plug-in decision at the midpoint ceiling `(R + R')/2` errs with probability at most `β` in each economy under
  `stationaryRecordLaw` (with `β = 1/4` both errors are at most `1/4`). -/
theorem thm_7_1_ii_one_law (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc σ : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → 0 < rc → rc < 1 - μ →
        a + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ rc → rc + Δ ≤ 1 - μ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ (q rate q' rate' : Fin K → ℝ),
          (∀ i, 1 - rate i = rc + Δ * s₁ i) → (∀ i, 1 - rate' i = rc + Δ * s₂ i) →
          (∀ i, q i * rate i = W * ω₁ i) → (∀ i, q' i * rate' i = W * ω₂ i) →
          ∀ hne : (univ : Finset (Fin K)).Nonempty,
          |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
          econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
          (∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
            sbar < econBudget a κ q - κ * univ.sup' hne q →
            econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
            ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
          (∀ (n : ℕ) (Acc : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet Acc →
            (stationaryRecordLaw a κ q rate σ n).real Acc ≤ 1 / 4 →
            (stationaryRecordLaw a κ q' rate' σ n).real Accᶜ ≤ 1 / 4 →
            (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
          (∀ β : ℝ, 0 < β → β ≤ 1 →
            ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
            (stationaryRecordLaw a κ q rate σ n).real {y | haltLargestBudget hne a κ rc Δ
                (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - κ * univ.sup' hne q) +
                (econBudget a κ q' - κ * univ.sup' hne q')) / 2} ≤ β ∧
            (stationaryRecordLaw a κ q' rate' σ n).real {y | ¬ haltLargestBudget hne a κ rc Δ
                (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - κ * univ.sup' hne q) +
                (econBudget a κ q' - κ * univ.sup' hne q')) / 2} ≤ β) := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax⟩ := lemma_everyK K hK
  refine ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, ?_⟩
  intro a κ W μ s rc σ ha hκ hW hμ hrc hrcμ hs hs1' hσ
  have hrc1 : rc < 1 := by linarith
  have hsabs : |a| + κ * (W / μ) ≤ s := by rw [abs_of_nonneg ha]; exact hs
  obtain ⟨δ₁, hδ₁, hlow⟩ := halt_of_rules K hK s₁ ω₁ s₂ ω₂ hb1 hb2 hp1 hp2 hs1 hs2 hmom hmax
    a κ W μ s rc hκ hW hμ hrc.le hrc1 hsabs hs1'
  have hm0 : 0 < 1 - s := by linarith
  have hrbar0 : 0 ≤ 1 - μ := by linarith
  have hrc_abs : |rc| < 1 := by rw [abs_of_pos hrc]; exact hrc1
  obtain ⟨δ₂, hδ₂, A, hA, B, hB, hup⟩ := halt_pair_decides_of_rules K hK s₁ ω₁ s₂ ω₂ hm1 hm2 hb1 hb2 hp1 hp2
    hs1 hs2 hmom hmax a κ (1 - s) (1 - μ) W rc hκ hm0 hrbar0 (by linarith) hW hrc_abs
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔδ hΔrc hwin
  have hΔδ₁ : Δ < δ₁ := lt_of_lt_of_le hΔδ (min_le_left _ _)
  have hΔδ₂ : Δ < δ₂ := lt_of_lt_of_le hΔδ (min_le_right _ _)
  have hΔabs : Δ ≤ 1 - |rc| := by rw [abs_of_pos hrc]; linarith
  obtain ⟨L, hL, hLA, hdec⟩ := hup Δ hΔ hΔδ₂ hΔabs
  refine ⟨L, hL, hLA, ?_⟩
  intro q rate q' rate' hr hr' hq hq' hne
  obtain ⟨g1, g2, g3, -, -⟩ := hlow Δ hΔ hΔδ₁ hwin q rate q' rate' hr hr' hq hq' hne
  refine ⟨g1, g2, g3, ?_, ?_⟩
  · -- lower bound, as in `prop_7_2_ii_halt_everyK_stationary`
    intro n Acc hAcc herr1 herr0
    have h := stationary_matched_length (2 * K - 1) a κ rc Δ W μ s σ hκ hW hμ hrc.le hΔ hwin hsabs hs1' hσ
      q rate q' rate' ω₁ s₁ ω₂ s₂ hr hr' hq hq' (fun i => (hp1 i).le) (fun i => (hp2 i).le) hs1 hs2
      hb1 hb2 hmom n Acc hAcc herr1 herr0
    have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
    have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
    rwa [e1, e2] at h
  · -- upper bound for the same law
    intro β hβ hβ1 n hn
    obtain ⟨hmem1, hstab1⟩ := economy_bounds_of_window κ W μ rc Δ hκ hW hμ hΔ hΔrc hwin s₁ ω₁ hb1 hp1 hs1
    obtain ⟨hmem2, hstab2⟩ := economy_bounds_of_window κ W μ rc Δ hκ hW hμ hΔ hΔrc hwin s₂ ω₂ hb2 hp2 hs2
    have hrate1 : ∀ i, rate i ≠ 0 := fun i => by
      have h1 := (hmem1 i).2; have h2 := hr i
      have h3 : μ ≤ rate i := by linarith
      exact (lt_of_lt_of_le hμ h3).ne'
    have hrate2 : ∀ i, rate' i ≠ 0 := fun i => by
      have h1 := (hmem2 i).2; have h2 := hr' i
      have h3 : μ ≤ rate' i := by linarith
      exact (lt_of_lt_of_le hμ h3).ne'
    have hκ0 : κ ≠ 0 := hκ.ne'
    obtain ⟨hψ1, hrec1⟩ := cohortFilter_passive_recursion a κ hκ0 q rate (fun i => W * ω₁ i)
      (fun i => rc + Δ * s₁ i) hq hr
    obtain ⟨hψ2, hrec2⟩ := cohortFilter_passive_recursion a κ hκ0 q' rate' (fun i => W * ω₂ i)
      (fun i => rc + Δ * s₂ i) hq' hr'
    obtain ⟨-, hdec'⟩ := hdec hne
    have hd := hdec' β hβ hβ1 n hn σ hσ ha (cohortFilter a κ q rate) (cohortFilter a κ q' rate')
      hmem1 hmem2 (by linarith) (by linarith) hψ1 hrec1 hψ2 hrec2
    rw [recordLaw_cohortFilter, recordLaw_cohortFilter,
      haltLargestBudget_cohort hne a κ rc Δ W s₁ ω₁ q rate hr hq hrate1,
      haltLargestBudget_cohort hne a κ rc Δ W s₂ ω₂ q' rate' hr' hq' hrate2] at hd
    exact hd

end Paper1Revision51
