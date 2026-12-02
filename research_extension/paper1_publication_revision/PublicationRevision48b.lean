import PublicationRevision41k

/-!
# Paper 1, Theorem 7.5(iii) for general group counts from one passive record in each regime

Theorem 7.5 (`n:pilot`), preamble: "The supervisor records `N₀` experiments before the restriction and `N₁` during a
pilot, each recording kernel taps with independent `N(0, σ²)` noise (or, by Theorem 6.2, one passive record in each
regime)." Part (iii): "`M_{R̄}` is recovered from the pilot taps and `M_R` from the difference, each at the rate of
Theorem 6.1(iii) for its own number of groups: the exponent `4K − 2` falls to `max{4K_R − 2, 4K_{R̄} − 2}`."

File 41d proved (iii) from tap records (`thm_7_5_iii_general`) through the deterministic step
`pilot_composition_succeeds`; Revision 40 (`passive_record_rate`) controls the least-squares kernel taps of one
stationary passive record. This file combines them.

* The baseline population is `Fin K_R ⊕ Fin K_{R̄}` (`cutWeights`, `cutMemories`): the removed groups (left) are a
  `K_R`-atom measure at memories `r_c^R + Δ_R s^R_i`, the retained groups (right) a `K_{R̄}`-atom measure at
  `r_c^B + Δ_B s^B_i`. The restriction removes the left groups (`removedSide`); during the pilot the passive record
  is that of the retained population with the same `(a, κ)` (impact and persistence unchanged, as in (i)–(iii)).
* `passive_tap_failure`: the coordinatewise tap event of one passive record, probability `≥ 1 − 2β`.
* `pilot_passive_composition` — **finite-sample form**: under any joint law of the two records whose marginals are
  the two exact stationary record laws, with `u` the larger of the two tap radii of Theorem 6.2, both measures are
  recovered (the removed one by Prony on the difference of fitted taps, the retained one by Prony on the pilot's
  fitted taps), each at its own Prony rate, except with probability `4β`.
* `thm_7_5_iii_general_passive` — **the rate, uniformly**: for every accuracy `ε` there are `A, B` (depending on
  the two classes, `κ, m, r̄, W̄, β, ε` only) such that for all spacings `Δ_R, Δ_B ∈ (0, 1]` a depth
  `L ≤ A(1 + log(1/Δ_R) + log(1/Δ_B))` and record lengths
  `n₀, n₁ ≥ L + B L max(Δ_R^{-(4K_R−2)}, Δ_B^{-(4K_{R̄}−2)})` recover every node and weight on both sides within `ε`
  except with probability `4β`.
* `thm_7_5_iii_passive_common_spacing`: with a common spacing `Δ` the length is
  `L + B L Δ^{-max(4K_R−2, 4K_{R̄}−2)}` — the paper's exponent.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision48

open Paper1Revision41 CurrentMM

/-- Merged weights of the baseline population: removed groups on the left, retained groups on the right. -/
def cutWeights {KR KB : ℕ} (ωR : Fin KR → ℝ) (ωB : Fin KB → ℝ) : Fin KR ⊕ Fin KB → ℝ := Sum.elim ωR ωB

/-- Memories of the baseline population: `r_c^R + Δ_R s^R_i` on the left, `r_c^B + Δ_B s^B_i` on the right. -/
def cutMemories {KR KB : ℕ} (rcR ΔR : ℝ) (sR : Fin KR → ℝ) (rcB ΔB : ℝ) (sB : Fin KB → ℝ) :
    Fin KR ⊕ Fin KB → ℝ :=
  Sum.elim (fun i => rcR + ΔR * sR i) (fun i => rcB + ΔB * sB i)

/-- The restriction removes the left groups. -/
abbrev removedSide {KR KB : ℕ} (i : Fin KR ⊕ Fin KB) : Prop := i.isLeft = true

/-- The tap radius of Theorem 6.2: `(8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`, `ρ_L = κ W̄ r̄^L/(1 − r̄)`. -/
noncomputable def tapRadius (κ m rbar Wbar β : ℝ) (L : ℕ) (T : ℝ) : ℝ :=
  8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β)) + κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)

theorem kernelTap_cut_full {KR KB : ℕ} (rcR ΔR rcB ΔB : ℝ) (sR ωR : Fin KR → ℝ) (sB ωB : Fin KB → ℝ) (j : ℕ) :
    Paper1Revision40.kernelTap univ (cutWeights ωR ωB) (cutMemories rcR ΔR sR rcB ΔB sB) j =
      atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j := by
  unfold Paper1Revision40.kernelTap atomTaps cutWeights cutMemories
  rw [Fintype.sum_sum_type]
  simp

theorem kernelTap_cut_pilot {KR KB : ℕ} (rcR ΔR rcB ΔB : ℝ) (sR ωR : Fin KR → ℝ) (sB ωB : Fin KB → ℝ) (j : ℕ) :
    Paper1Revision40.kernelTap (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
      (cutMemories rcR ΔR sR rcB ΔB sB) j = atomTaps rcB ΔB sB ωB j := by
  unfold Paper1Revision40.kernelTap atomTaps cutWeights cutMemories
  rw [sum_filter, Fintype.sum_sum_type]
  simp

/-- **The fitted taps of one passive record** are within the tap radius of Theorem 6.2 coordinatewise, except with
probability `2β` (from `Paper1Revision40.passive_record_rate`). -/
theorem passive_tap_failure {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1), Paper1Revision40.passiveAR s w r a κ k * ψ (j - k)) :
    (recordLaw n ψ σ).real {y | ¬ ∀ j < L, |passiveTapSeq n L hL a κ y j - Paper1Revision40.kernelTap s w r j| ≤
      tapRadius κ m rbar Wbar β L ((n - L : ℕ) : ℝ)} ≤ 2 * β := by
  have h := Paper1Revision40.passive_record_rate s w r a κ m rbar Wbar σ β n L ha hκ hm hrbar0 hrbar hσ hβ
    hw hr hW hS hL hLn hT ψ hψ0 hrec
  dsimp only at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨h1, -⟩
  apply hy
  intro j hj
  have hcomp := PiLp.norm_apply_le (κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y -
      WithLp.toLp 2 (fun j : Fin L => Paper1Revision40.kernelTap s w r j.val)) ⟨j, hj⟩
  simp only [passiveTapSeq, hj, ↓reduceDIte]
  refine le_trans ?_ (hcomp.trans h1)
  rw [Real.norm_eq_abs]
  simp

/-- **Theorem 7.5(iii), general group counts, one passive record in each regime (finite-sample form).** Removed
groups: class `CR`, centring `r_c^R`, spacing `Δ_R`; retained groups: class `CB`, `r_c^B`, `Δ_B`. The baseline record
`y.1` (length `n₀`) is a stationary record of the whole population, the pilot record `y.2` (length `n₁`) one of the
retained population, with **any joint law** whose marginals are the two exact stationary laws. With
`u = max(R(n₀ − L), R(n₁ − L))` the larger tap radius of Theorem 6.2, if the Prony smallness conditions of both
sides hold at `u`, then except with probability `4β` Prony on the difference of fitted taps recovers the removed
measure within `L_R 2^{2K_R} (2u) Δ_R^{-(2K_R−1)}` and Prony on the pilot's fitted taps recovers the retained measure
within `L_B 2^{2K_{R̄}} u Δ_B^{-(2K_{R̄}−1)}`. -/
theorem pilot_passive_composition {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ (a κ m rbar Wbar σ₀ σ₁ β : ℝ) (n₀ n₁ L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ₀ → 0 < σ₁ → 0 < β →
      (∀ i, rcR + ΔR * sR i ∈ Icc 0 rbar) → (∀ i, rcB + ΔB * sB i ∈ Icc 0 rbar) →
      ∑ i, ωR i + ∑ i, ωB i ≤ Wbar →
      a + κ * (∑ i, ωR i / (1 - (rcR + ΔR * sR i)) + ∑ i, ωB i / (1 - (rcB + ΔB * sB i))) ≤ 1 - m →
      2 * KR ≤ L → 2 * KB ≤ L → L < n₀ → L < n₁ →
      128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₀ - L : ℕ) : ℝ) →
      128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₁ - L : ℕ) : ℝ) →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ (cutWeights ωR ωB) (cutMemories rcR ΔR sR rcB ΔB sB) a κ k *
            ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
            (cutMemories rcR ΔR sR rcB ΔB sB) a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
      2 ^ (2 * KR) * (2 * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
          (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ))) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
          (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ)) * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      P.real {y | ¬ (PronyRecovers KR rcR ΔR
          (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
            (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ))) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ y.2) sB ωB
          (LB * (2 ^ (2 * KB) * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
            (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ)) * (ΔB ^ (2 * KB - 1))⁻¹)))} ≤ 4 * β := by
  obtain ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, hdet⟩ := pilot_composition_succeeds CR CB
  refine ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, ?_⟩
  intro rcR ΔR rcB ΔB hrcR hΔR hΔR1 hrcB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB a κ m rbar Wbar σ₀ σ₁ β
    n₀ n₁ L hL ha hκ hm hr0 hr1 hσ₀ hσ₁ hβ hrR hrB hWsum hSsum hKRL hKBL hLn₀ hLn₁ hT₀ hT₁ ψ₀ ψ₁ hψ₀ hψ₁
    hrec₀ hrec₁ P _ hP₀ hP₁ hsmR hsmB
  set w := cutWeights ωR ωB with hwdef
  set r := cutMemories rcR ΔR sR rcB ΔB sB with hrdef
  set t := (univ : Finset (Fin KR ⊕ Fin KB)).filter fun i => ¬ removedSide i with htdef
  -- the hypotheses of Theorem 6.2 for the baseline population
  have hwR0 : ∀ i, 0 ≤ ωR i := fun i => CR.ωmin_pos.le.trans (hωR i).1
  have hwB0 : ∀ i, 0 ≤ ωB i := fun i => CB.ωmin_pos.le.trans (hωB i).1
  have hw : ∀ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), 0 ≤ w i := by
    intro i _; rcases i with i | i
    · exact hwR0 i
    · exact hwB0 i
  have hr : ∀ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), r i ∈ Icc 0 rbar := by
    intro i _; rcases i with i | i
    · exact hrR i
    · exact hrB i
  have hW : ∑ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), w i ≤ Wbar := by
    rw [hwdef]; unfold cutWeights; rw [Fintype.sum_sum_type]; simpa using hWsum
  have hS : a + κ * ∑ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), w i / (1 - r i) ≤ 1 - m := by
    rw [hwdef, hrdef]; unfold cutWeights cutMemories; rw [Fintype.sum_sum_type]; simpa using hSsum
  -- and for the retained population
  have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (mem_filter.1 hi).1
  have hrt : ∀ i ∈ t, r i ∈ Icc 0 rbar := fun i hi => hr i (mem_filter.1 hi).1
  have hWt : ∑ i ∈ t, w i ≤ Wbar :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hw i hi).trans hW
  have hnn : ∀ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), 0 ≤ w i / (1 - r i) := fun i hi =>
    div_nonneg (hw i hi) (by linarith [(hr i hi).2])
  have hsub : ∑ i ∈ t, w i / (1 - r i) ≤ ∑ i ∈ (univ : Finset (Fin KR ⊕ Fin KB)), w i / (1 - r i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hnn i hi
  have hSt : a + κ * ∑ i ∈ t, w i / (1 - r i) ≤ 1 - m := by
    have := mul_le_mul_of_nonneg_left hsub hκ.le; linarith
  have hW0 : 0 ≤ Wbar :=
    (add_nonneg (sum_nonneg fun i _ => hwR0 i) (sum_nonneg fun i _ => hwB0 i)).trans hWsum
  -- marginal failure bounds
  set R₀ := tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ) with hR₀
  set R₁ := tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ) with hR₁
  have h₀ := passive_tap_failure univ w r a κ m rbar Wbar σ₀ β n₀ L ha hκ hm hr0 hr1 hσ₀ hβ hw hr hW hS hL hLn₀
    hT₀ ψ₀ hψ₀ hrec₀
  have h₁ := passive_tap_failure t w r a κ m rbar Wbar σ₁ β n₁ L ha hκ hm hr0 hr1 hσ₁ hβ hwt hrt hWt hSt hL hLn₁
    hT₁ ψ₁ hψ₁ hrec₁
  set E₀ := {y : EuclideanSpace ℝ (Fin n₀) | ¬ ∀ j < L,
    |passiveTapSeq n₀ L hL a κ y j - Paper1Revision40.kernelTap univ w r j| ≤ R₀} with hE₀
  set E₁ := {y : EuclideanSpace ℝ (Fin n₁) | ¬ ∀ j < L,
    |passiveTapSeq n₁ L hL a κ y j - Paper1Revision40.kernelTap t w r j| ≤ R₁} with hE₁
  have hpre := (marginal_fst_le P _ hP₀ E₀).trans h₀
  have hpost := (marginal_snd_le P _ hP₁ E₁).trans h₁
  have hR₀0 : 0 ≤ R₀ := by rw [hR₀]; unfold tapRadius; have : 0 < 1 - rbar := by linarith
                           positivity
  have hu0 : 0 ≤ max R₀ R₁ := hR₀0.trans (le_max_left _ _)
  have hincl : {y : EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁) | ¬ (PronyRecovers KR rcR ΔR
          (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * max R₀ R₁) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ y.2) sB ωB
          (LB * (2 ^ (2 * KB) * max R₀ R₁ * (ΔB ^ (2 * KB - 1))⁻¹)))} ⊆
      {y | y.1 ∈ E₀} ∪ {y | y.2 ∈ E₁} := by
    intro y hy
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, hE₀, hE₁, not_or, not_not] at hc
    obtain ⟨g₀, g₁⟩ := hc
    apply hy
    refine hdet rcR ΔR rcB ΔB hrcR hΔR hΔR1 hrcB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB
      (passiveTapSeq n₀ L hL a κ y.1) (passiveTapSeq n₁ L hL a κ y.2) L (max R₀ R₁) hu0 hKRL hKBL
      (fun j hj => ?_) (fun j hj => ?_) hsmR hsmB
    · have := g₀ j hj
      rw [kernelTap_cut_full] at this
      exact this.trans (le_max_left _ _)
    · have := g₁ j hj
      rw [htdef, kernelTap_cut_pilot] at this
      exact this.trans (le_max_right _ _)
  refine (measureReal_mono hincl (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith

theorem one_div_pow_le_max (D₁ D₂ : ℝ) :
    1 / (min D₁ D₂) ^ 2 ≤ max (1 / D₁ ^ 2) (1 / D₂ ^ 2) := by
  rcases min_cases D₁ D₂ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

/-- **Theorem 7.5(iii), general group counts, one passive record in each regime, as a rate.** For every accuracy
`ε > 0` there are `A, B > 0`, depending only on the two classes and `(κ, m, r̄, W̄, β, ε)`, such that for all
spacings `Δ_R, Δ_B ∈ (0, 1]` some depth `2K_R, 2K_{R̄} ≤ L ≤ A(1 + log(1/Δ_R) + log(1/Δ_B))` and all record lengths
`n₀, n₁ ≥ L + B L max(Δ_R^{-(4K_R−2)}, Δ_B^{-(4K_{R̄}−2)})` recover every node and merged weight of both measures
within `ε` (the removed one from the difference of the fitted taps, the retained one from the pilot's fitted taps),
except with probability `4β`, uniformly over the centrings, the economies of the two classes meeting the bounds,
the news variances and the joint law of the two records. -/
theorem thm_7_5_iii_general_passive {KR KB : ℕ} (hKR : 1 ≤ KR) (hKB : 1 ≤ KB)
    (CR : PronyClass KR) (CB : PronyClass KB) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ ΔR ΔB : ℝ, 0 < ΔR → ΔR ≤ 1 → 0 < ΔB → ΔB ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * KR ≤ L ∧ 2 * KB ≤ L ∧
        (L : ℝ) ≤ A * (1 + Real.log (1 / ΔR) + Real.log (1 / ΔB)) ∧
      ∀ n₀ n₁ : ℕ,
        (L : ℝ) + B * L * max (1 / ΔR ^ (4 * KR - 2)) (1 / ΔB ^ (4 * KB - 2)) ≤ n₀ →
        (L : ℝ) + B * L * max (1 / ΔR ^ (4 * KR - 2)) (1 / ΔB ^ (4 * KB - 2)) ≤ n₁ →
      ∀ rcR rcB : ℝ, |rcR| < 1 → ΔR ≤ 1 - |rcR| → |rcB| < 1 → ΔB ≤ 1 - |rcB| →
      ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
      ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
      ∀ (a σ₀ σ₁ : ℝ), 0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i, rcR + ΔR * sR i ∈ Icc 0 rbar) → (∀ i, rcB + ΔB * sB i ∈ Icc 0 rbar) →
        ∑ i, ωR i + ∑ i, ωB i ≤ Wbar →
        a + κ * (∑ i, ωR i / (1 - (rcR + ΔR * sR i)) + ∑ i, ωB i / (1 - (rcB + ΔB * sB i))) ≤ 1 - m →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ (cutWeights ωR ωB) (cutMemories rcR ΔR sR rcB ΔB sB) a κ k *
            ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
            (cutMemories rcR ΔR sR rcB ΔB sB) a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
        P.real {y | ¬ (PronyRecovers KR rcR ΔR
            (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR ε ∧
          PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ y.2) sB ωB ε)} ≤ 4 * β := by
  obtain ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, hfin⟩ := pilot_passive_composition CR CB
  have hPR : (0 : ℝ) < 2 ^ (2 * KR) := by positivity
  have hPB : (0 : ℝ) < 2 ^ (2 * KB) := by positivity
  set e1R : ℝ := min (ε / LR) cR with he1Rdef
  set e1B : ℝ := min (ε / LB) cB with he1Bdef
  have he1R : 0 < e1R := lt_min (div_pos hε hLR) hcR
  have he1B : 0 < e1B := lt_min (div_pos hε hLB) hcB
  set e : ℝ := min (e1R / (2 * 2 ^ (2 * KR))) (e1B / 2 ^ (2 * KB)) with hedef
  have he : 0 < e := lt_min (by positivity) (by positivity)
  set e2 : ℝ := min 1 (e / 2) with he2def
  have he2 : 0 < e2 := lt_min one_pos (by positivity)
  have he21 : e2 ≤ 1 := min_le_left _ _
  have he2' : e2 ≤ e / 2 := min_le_right _ _
  have h1r : 0 < 1 - rbar := by linarith
  set c0 : ℝ := 8 * Wbar / ((1 - rbar) * m ^ 2) with hc0def
  have hc0 : 0 ≤ c0 := div_nonneg (by linarith) (by positivity)
  obtain ⟨A0, hA0, hdepth⟩ := log_depth_exists c0 rbar (2 * max KR KB) hc0 hr0 hr1
  have hle2 : 0 ≤ Real.log (1 / e2) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨he2, he21⟩)
  set kR : ℝ := ((2 * KR - 1 : ℕ) : ℝ) with hkRdef
  set kB : ℝ := ((2 * KB - 1 : ℕ) : ℝ) with hkBdef
  have hkR : 0 ≤ kR := Nat.cast_nonneg _
  have hkB : 0 ≤ kB := Nat.cast_nonneg _
  set A : ℝ := A0 * (1 + Real.log (1 / e2) + kR + kB) with hAdef
  have hA : 0 < A := by positivity
  set B1 : ℝ := 2048 / (κ ^ 2 * m ^ 4 * e ^ 2 * β) with hB1def
  set B : ℝ := B1 + 256 * A / (m ^ 4 * β) with hBdef
  have hB1 : 0 < B1 := by positivity
  have hB : 0 < B := by positivity
  have h256 : 0 ≤ 256 * A / (m ^ 4 * β) := by positivity
  refine ⟨A, hA, B, hB, ?_⟩
  intro ΔR ΔB hΔR hΔR1 hΔB hΔB1
  set DR : ℝ := ΔR ^ (2 * KR - 1) with hDRdef
  set DB : ℝ := ΔB ^ (2 * KB - 1) with hDBdef
  have hDR : 0 < DR := by positivity
  have hDB : 0 < DB := by positivity
  have hDR1 : DR ≤ 1 := pow_le_one₀ hΔR.le hΔR1
  have hDB1 : DB ≤ 1 := pow_le_one₀ hΔB.le hΔB1
  set D : ℝ := min DR DB with hDdef
  have hD : 0 < D := lt_min hDR hDB
  have hDDR : D ≤ DR := min_le_left _ _
  have hDDB : D ≤ DB := min_le_right _ _
  have hDP : DR * DB ≤ D :=
    le_min (mul_le_of_le_one_right hDR.le hDB1) (mul_le_of_le_one_left hDB.le hDR1)
  have hδ : 0 < e2 * (DR * DB) := by positivity
  have hδ1 : e2 * (DR * DB) ≤ 1 := by
    have h1 : DR * DB ≤ 1 := by nlinarith
    calc e2 * (DR * DB) ≤ 1 * 1 := mul_le_mul he21 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨L, hL0, hL1, hLA, htail⟩ := hdepth (e2 * (DR * DB)) hδ hδ1
  have hlR : 0 ≤ Real.log (1 / ΔR) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hΔR, hΔR1⟩)
  have hlB : 0 ≤ Real.log (1 / ΔB) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hΔB, hΔB1⟩)
  have hlDR : Real.log (1 / DR) = kR * Real.log (1 / ΔR) := by
    rw [hDRdef, hkRdef, one_div, ← inv_pow, Real.log_pow, one_div]
  have hlDB : Real.log (1 / DB) = kB * Real.log (1 / ΔB) := by
    rw [hDBdef, hkBdef, one_div, ← inv_pow, Real.log_pow, one_div]
  have hLA' : (L : ℝ) ≤ A * (1 + Real.log (1 / ΔR) + Real.log (1 / ΔB)) := by
    have hlog : Real.log (1 / (e2 * (DR * DB))) =
        Real.log (1 / e2) + (Real.log (1 / DR) + Real.log (1 / DB)) := by
      rw [show 1 / (e2 * (DR * DB)) = (1 / e2) * ((1 / DR) * (1 / DB)) by field_simp,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [hlog, hlDR, hlDB] at hLA
    have h1 : 0 ≤ A0 * (kR + kB) := by positivity
    have h2 : 0 ≤ A0 * ((1 + Real.log (1 / e2) + kB) * Real.log (1 / ΔR)) := by positivity
    have h3 : 0 ≤ A0 * ((1 + Real.log (1 / e2) + kR) * Real.log (1 / ΔB)) := by positivity
    have hid : A * (1 + Real.log (1 / ΔR) + Real.log (1 / ΔB)) -
        A0 * (1 + (Real.log (1 / e2) + (kR * Real.log (1 / ΔR) + kB * Real.log (1 / ΔB)))) =
        A0 * (kR + kB) + A0 * ((1 + Real.log (1 / e2) + kB) * Real.log (1 / ΔR)) +
          A0 * ((1 + Real.log (1 / e2) + kR) * Real.log (1 / ΔB)) := by rw [hAdef]; ring
    linarith
  have hKRL : 2 * KR ≤ L := le_trans (by omega) hL0
  have hKBL : 2 * KB ≤ L := le_trans (by omega) hL0
  refine ⟨L, by omega, hKRL, hKBL, hLA', ?_⟩
  -- the record-length arithmetic, shared by both records
  set Mx : ℝ := max (1 / ΔR ^ (4 * KR - 2)) (1 / ΔB ^ (4 * KB - 2)) with hMxdef
  have hpowR : ΔR ^ (4 * KR - 2) = DR ^ 2 := by rw [hDRdef, ← pow_mul]; congr 1; omega
  have hpowB : ΔB ^ (4 * KB - 2) = DB ^ 2 := by rw [hDBdef, ← pow_mul]; congr 1; omega
  have hMxD : 1 / D ^ 2 ≤ Mx := by
    rw [hMxdef, hpowR, hpowB, hDdef]; exact one_div_pow_le_max DR DB
  have hMxR : 1 / ΔR ≤ Mx := by
    have hp : ΔR ^ (4 * KR - 2) ≤ ΔR := pow_le_of_le_one hΔR.le hΔR1 (by omega)
    exact (one_div_le_one_div_of_le (by positivity) hp).trans (le_max_left _ _)
  have hMxB : 1 / ΔB ≤ Mx := by
    have hp : ΔB ^ (4 * KB - 2) ≤ ΔB := pow_le_of_le_one hΔB.le hΔB1 (by omega)
    exact (one_div_le_one_div_of_le (by positivity) hp).trans (le_max_right _ _)
  have hMx0 : 0 < Mx := lt_of_lt_of_le (by positivity) hMxR
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLMx : (L : ℝ) ≤ 2 * A * Mx := by
    have h1 : Real.log (1 / ΔR) ≤ 1 / ΔR - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / ΔB) ≤ 1 / ΔB - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : 1 + Real.log (1 / ΔR) + Real.log (1 / ΔB) ≤ 2 * Mx := by linarith
    calc (L : ℝ) ≤ A * (1 + Real.log (1 / ΔR) + Real.log (1 / ΔB)) := hLA'
      _ ≤ A * (2 * Mx) := mul_le_mul_of_nonneg_left h3 hA.le
      _ = 2 * A * Mx := by ring
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hsLL : Real.sqrt L ≤ L := by
    have h1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by exact_mod_cast hL1)
    calc Real.sqrt L = Real.sqrt L * 1 := (mul_one _).symm
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = L := hsL
  have htail' : 8 * Real.sqrt L / κ * (κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) ≤ e * D / 2 := by
    have e' : 8 * Real.sqrt L / κ * (κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) = c0 * Real.sqrt L * rbar ^ L := by
      rw [hc0def]; field_simp
    rw [e']
    have h1 : c0 * Real.sqrt L * rbar ^ L ≤ c0 * L * rbar ^ L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsLL hc0) (pow_nonneg hr0 _)
    have h2 : e2 * (DR * DB) ≤ e * D / 2 := by
      calc e2 * (DR * DB) ≤ (e / 2) * D := mul_le_mul he2' hDP (by positivity) (by positivity)
        _ = e * D / 2 := by ring
    linarith
  have key : ∀ n : ℕ, (L : ℝ) + B * L * Mx ≤ n →
      L < n ∧ 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ) ∧
      tapRadius κ m rbar Wbar β L ((n - L : ℕ) : ℝ) ≤ e * D := by
    intro n hn
    have hBL : 0 < B * L * Mx := by positivity
    have hLn : L < n := by
      have : (L : ℝ) < n := by linarith
      exact_mod_cast this
    set T : ℝ := ((n - L : ℕ) : ℝ) with hTdef
    have hTeq : T = (n : ℝ) - L := by rw [hTdef, Nat.cast_sub hLn.le]
    have hTB : B * L * Mx ≤ T := by rw [hTeq]; linarith
    have hT0 : 0 < T := lt_of_lt_of_le hBL hTB
    refine ⟨hLn, ?_, ?_⟩
    · have h1 : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ 256 * A / (m ^ 4 * β) * L * Mx := by
        rw [show 256 * A / (m ^ 4 * β) * L * Mx = 128 * L * (2 * A * Mx) / (m ^ 4 * β) by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLMx hLpos.le) (by norm_num)
      have h2 : 256 * A / (m ^ 4 * β) * L * Mx ≤ B * L * Mx := by
        apply mul_le_mul_of_nonneg_right _ hMx0.le
        exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) hLpos.le
      linarith
    · unfold tapRadius
      have hnoise : 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β))) ≤ e * D / 2 := by
        have e' : 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β))) =
            (16 * Real.sqrt 2 * Real.sqrt L / (κ * m ^ 2)) / Real.sqrt (T * β) := by
          field_simp; ring
        rw [e']
        refine div_sqrt_le (by positivity) hβ (by positivity) hT0 ?_
        have hk2 : (16 * Real.sqrt 2 * Real.sqrt L / (κ * m ^ 2)) ^ 2 = 512 * L / (κ ^ 2 * m ^ 4) := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hLpos.le]; ring
        rw [hk2]
        have h3 : 512 * L / (κ ^ 2 * m ^ 4) / ((e * D / 2) ^ 2 * β) = B1 * L * (1 / D ^ 2) := by
          rw [hB1def]; field_simp; ring
        rw [h3]
        calc B1 * L * (1 / D ^ 2) ≤ B1 * L * Mx := mul_le_mul_of_nonneg_left hMxD (by positivity)
          _ ≤ B * L * Mx := by
              apply mul_le_mul_of_nonneg_right _ hMx0.le
              exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith [h256]) hLpos.le
          _ ≤ T := hTB
      rw [mul_add]
      linarith
  intro n₀ n₁ hn₀ hn₁ rcR rcB hrcR hΔR1' hrcB hΔB1' sR hsR ωR hωR sB hsB ωB hωB a σ₀ σ₁ ha hσ₀ hσ₁ hrR hrB
    hWsum hSsum ψ₀ ψ₁ hψ₀ hψ₁ hrec₀ hrec₁ P _ hP₀ hP₁
  obtain ⟨hLn₀, hT₀, hR₀⟩ := key n₀ hn₀
  obtain ⟨hLn₁, hT₁, hR₁⟩ := key n₁ hn₁
  set u := max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ)) (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ))
    with hudef
  have hu : u ≤ e * D := max_le hR₀ hR₁
  have hsmR' : 2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ e1R := by
    rw [← hDRdef]
    have h1 : 2 * u * DR⁻¹ ≤ 2 * e := by
      rw [mul_assoc]
      have : u * DR⁻¹ ≤ e := by
        calc u * DR⁻¹ ≤ (e * D) * DR⁻¹ := mul_le_mul_of_nonneg_right hu (inv_nonneg.2 hDR.le)
          _ ≤ (e * DR) * DR⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDDR he.le)
              (inv_nonneg.2 hDR.le)
          _ = e := by field_simp
      linarith
    have he' : e ≤ e1R / (2 * 2 ^ (2 * KR)) := min_le_left _ _
    calc 2 ^ (2 * KR) * (2 * u) * DR⁻¹ = 2 ^ (2 * KR) * (2 * u * DR⁻¹) := by ring
      _ ≤ 2 ^ (2 * KR) * (2 * e) := mul_le_mul_of_nonneg_left h1 hPR.le
      _ ≤ 2 ^ (2 * KR) * (2 * (e1R / (2 * 2 ^ (2 * KR)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hPR.le
      _ = e1R := by field_simp
  have hsmB' : 2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹ ≤ e1B := by
    rw [← hDBdef]
    have h1 : u * DB⁻¹ ≤ e := by
      calc u * DB⁻¹ ≤ (e * D) * DB⁻¹ := mul_le_mul_of_nonneg_right hu (inv_nonneg.2 hDB.le)
        _ ≤ (e * DB) * DB⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDDB he.le)
            (inv_nonneg.2 hDB.le)
        _ = e := by field_simp
    have he' : e ≤ e1B / 2 ^ (2 * KB) := min_le_right _ _
    calc 2 ^ (2 * KB) * u * DB⁻¹ = 2 ^ (2 * KB) * (u * DB⁻¹) := by ring
      _ ≤ 2 ^ (2 * KB) * e := mul_le_mul_of_nonneg_left h1 hPB.le
      _ ≤ 2 ^ (2 * KB) * (e1B / 2 ^ (2 * KB)) := mul_le_mul_of_nonneg_left he' hPB.le
      _ = e1B := by field_simp
  have h := hfin rcR ΔR rcB ΔB hrcR hΔR hΔR1' hrcB hΔB hΔB1' sR hsR ωR hωR sB hsB ωB hωB a κ m rbar Wbar σ₀ σ₁ β
    n₀ n₁ L (by omega) ha hκ hm hr0 hr1 hσ₀ hσ₁ hβ hrR hrB hWsum hSsum hKRL hKBL hLn₀ hLn₁ hT₀ hT₁ ψ₀ ψ₁ hψ₀ hψ₁
    hrec₀ hrec₁ P hP₀ hP₁ (hsmR'.trans (min_le_right _ _)) (hsmB'.trans (min_le_right _ _))
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨hpR, hpB⟩
  apply hy
  refine ⟨pronyRecovers_mono hpR ?_, pronyRecovers_mono hpB ?_⟩
  · calc LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹) ≤ LR * e1R :=
          mul_le_mul_of_nonneg_left hsmR' hLR.le
      _ ≤ LR * (ε / LR) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLR.le
      _ = ε := by field_simp
  · calc LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹) ≤ LB * e1B :=
          mul_le_mul_of_nonneg_left hsmB' hLB.le
      _ ≤ LB * (ε / LB) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLB.le
      _ = ε := by field_simp

/-- For `0 < Δ ≤ 1`, `max(Δ^{-a}, Δ^{-b}) = Δ^{-max(a, b)}`. -/
theorem max_one_div_pow {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (a b : ℕ) :
    max (1 / Δ ^ a) (1 / Δ ^ b) = 1 / Δ ^ (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact max_eq_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hΔ.le hΔ1 h))
  · rw [max_eq_left h]
    exact max_eq_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hΔ.le hΔ1 h))

/-- **Theorem 7.5(iii) with a common spacing `Δ`**: the record length is `L + B L Δ^{-max(4K_R−2, 4K_{R̄}−2)}`, the
paper's "the exponent `4K − 2` falls to `max{4K_R − 2, 4K_{R̄} − 2}`", with `L ≤ A(1 + 2 log(1/Δ))`. -/
theorem thm_7_5_iii_passive_common_spacing {KR KB : ℕ} (hKR : 1 ≤ KR) (hKB : 1 ≤ KB)
    (CR : PronyClass KR) (CB : PronyClass KB) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * KR ≤ L ∧ 2 * KB ≤ L ∧ (L : ℝ) ≤ A * (1 + 2 * Real.log (1 / Δ)) ∧
      ∀ n₀ n₁ : ℕ,
        (L : ℝ) + B * L / Δ ^ (max (4 * KR - 2) (4 * KB - 2)) ≤ n₀ →
        (L : ℝ) + B * L / Δ ^ (max (4 * KR - 2) (4 * KB - 2)) ≤ n₁ →
      ∀ rcR rcB : ℝ, |rcR| < 1 → Δ ≤ 1 - |rcR| → |rcB| < 1 → Δ ≤ 1 - |rcB| →
      ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
      ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
      ∀ (a σ₀ σ₁ : ℝ), 0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i, rcR + Δ * sR i ∈ Icc 0 rbar) → (∀ i, rcB + Δ * sB i ∈ Icc 0 rbar) →
        ∑ i, ωR i + ∑ i, ωB i ≤ Wbar →
        a + κ * (∑ i, ωR i / (1 - (rcR + Δ * sR i)) + ∑ i, ωB i / (1 - (rcB + Δ * sB i))) ≤ 1 - m →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ (cutWeights ωR ωB) (cutMemories rcR Δ sR rcB Δ sB) a κ k *
            ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
            (cutMemories rcR Δ sR rcB Δ sB) a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
        P.real {y | ¬ (PronyRecovers KR rcR Δ
            (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR ε ∧
          PronyRecovers KB rcB Δ (passiveTapSeq n₁ L hL a κ y.2) sB ωB ε)} ≤ 4 * β := by
  obtain ⟨A, hA, B, hB, h⟩ := thm_7_5_iii_general_passive hKR hKB CR CB κ m rbar Wbar β ε hκ hm hr0 hr1 hW hβ hε
  refine ⟨A, hA, B, hB, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨L, hL, hKRL, hKBL, hLA, hrest⟩ := h Δ Δ hΔ hΔ1 hΔ hΔ1
  refine ⟨L, hL, hKRL, hKBL, by linarith, ?_⟩
  intro n₀ n₁ hn₀ hn₁
  have hmax := max_one_div_pow hΔ hΔ1 (4 * KR - 2) (4 * KB - 2)
  have e : B * L / Δ ^ (max (4 * KR - 2) (4 * KB - 2)) =
      B * L * max (1 / Δ ^ (4 * KR - 2)) (1 / Δ ^ (4 * KB - 2)) := by
    rw [hmax]; ring
  rw [e] at hn₀ hn₁
  exact hrest n₀ n₁ hn₀ hn₁

end Paper1Revision48
