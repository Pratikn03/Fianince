import PublicationRevision54c
import PublicationRevision52c

/-!
# Revision 54d: Theorem `n:recordvalue` (S9.5) (ii) and (iii), composed with Theorem `n:paradox`(ii)

Paper 1, online supplement, Theorem `n:recordvalue` ("More data does not substitute for records").
Part (ii) bounds the gain `V_P(N)` of any policy based on the price record when the group crowds
optimally against the test.  The claims register (`tab:claims`) lists, as on-paper inputs of the
earlier Lean statements (`Paper1Revision19`, `CurrentMM.p1_twosided_value_bound`): "the integral
form of (i), Pinsker's inequality, and the crowding bound of Theorem `n:paradox`(ii)".  Here these
are composed, so that no step is a hypothesis:

* the crowding bound is derived from optimality of the distance (`IsOptimalDistance`, revision
  54c) against a test whose power satisfies the paper's envelope (`crowding_of_optimal`,
  `Paper1Revision54.optimal_upper`; two-sided: `CurrentMM.p1_twosided_crowding`);
* the value of a record is the integral form of part (i) on an arbitrary record space, with
  Pinsker's inequality proved (`Paper1Revision52.record_value_le_kl`, revision 52c);
* for the paper's Gaussian tests the power envelope is proved (revision 54a), and the record of
  the limiting Gaussian shift experiment has `KL(P₁ ‖ P₀) = J` exactly (`gaussian_kl`).

Main statements.

* `recordvalue_ii_n4`, `recordvalue_ii_general`, `recordvalue_ii_twoSided`: part (ii) for an
  abstract test "as in Theorem `n:paradox`(ii)" (power `P` with `P 0 = α` and the envelope) and
  an arbitrary record whose laws satisfy `KL(P₁ ‖ P₀) ≤ J* = cN(δ*)ⁿ`.
* `recordvalue_ii_gaussian_oneSided_n4`, `recordvalue_ii_gaussian_oneSided`,
  `recordvalue_ii_gaussian_twoSided`, `recordvalue_ii_gaussian_twoSided_n4`: the same from the
  model primitives, for the one- and two-sided Gaussian tests and the Gaussian shift record;
  no testing or divergence hypothesis remains.
* `recordvalue_iii`, `recordvalue_iii_gaussian`: part (iii), record choice, and the gain strictly
  below `V*` at every record length (`tvDist_lt_one_of_ac`, `policyGain_lt_valueOfState`).
* `S9_5_ii_iii_gaussian`: the collected statement, with existence of the optimal distance.
-/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Paper1Revision54

open Paper1Revision42 Paper1Revision52

/-! ## Deterministic steps -/

/-- **Theorem `n:paradox`(ii) from optimality.** If `δ` is optimal for the group against a test
whose power `P` has `P 0 = α` and `P J - α ≥ β min{√J, √J̄}`, and stakes are high, then
`δ^{n-2} ≤ 4k²δ₀²/(L²β²cN)`.  (No positivity of `δ` is assumed: at `δ = 0` the bound is trivial.) -/
theorem crowding_of_optimal {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) := by
  have hden : 0 < L ^ 2 * β ^ 2 * c * N := by positivity
  rcases hopt.1.1.lt_or_eq with hpos | hzero
  · rw [le_div_iff₀ hden]
    exact (optimal_upper (by omega) hk hδ0 hL.le hβ.le hc.le hN.le hP0 henv hstakes hopt hpos).2
  · rw [← hzero, zero_pow (by omega)]
    positivity

/-- From `δ^{n-2} ≤ B` to `J = cNδⁿ ≤ cN B^{n/(n-2)}` (real exponent), `n > 2`. -/
theorem divergence_le_rpow {c N δ B : ℝ} {n : ℕ} (hn : 3 ≤ n) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (h : δ ^ (n - 2) ≤ B) :
    c * N * δ ^ n ≤ c * N * B ^ ((n : ℝ) / ((n : ℝ) - 2)) := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hm : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have e : δ ^ n = (δ ^ (n - 2)) ^ ((n : ℝ) / ((n : ℝ) - 2)) := by
    rw [← Real.rpow_natCast δ (n - 2), ← Real.rpow_mul hδ, hcast,
      mul_div_cancel₀ _ hm.ne', Real.rpow_natCast]
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (pow_nonneg hδ _) h (div_nonneg (by linarith) hm.le)) (mul_nonneg hc hN)

/-! ## The gain of a policy, and strictness -/

section Gain

variable {X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ]

/-- The gain over `W∅` of the policy rule `pol`, under equal priors, when the record has law `P0`
in state `0` and `P1` in state `1`: `½{E₀ W(pol, 0) + E₁ W(pol, 1)} - W∅`. -/
noncomputable def policyGain (W0 W1 : Θ → ℝ) (P0 P1 : Measure X) (pol : X → Θ) : ℝ :=
  (∫ x, W0 (pol x) ∂P0 + ∫ x, W1 (pol x) ∂P1) / 2 - welfareNoInfo W0 W1

/-- If `P₁ ≪ P₀` (in particular at finite divergence) the total variation is below one. -/
theorem tvDist_lt_one_of_ac (P0 P1 : Measure X) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (hac : P1 ≪ P0) : tvDist P0 P1 < 1 := by
  rw [tvDist_comm, tvDist_eq_upSet P1 P0 (P1 + P0) (absolutelyContinuous_add_left' P1 P0)
    (absolutelyContinuous_add_right' P1 P0)]
  set A := upSet P1 P0 (P1 + P0)
  have h1 : P1.real A ≤ 1 := measureReal_le_one
  have h0 : 0 ≤ P0.real A := measureReal_nonneg
  rcases h0.lt_or_eq with hpos | hz
  · linarith
  · have hA0 : P0 A = 0 := by
      have := hz.symm
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at this
    have hA1 : P1.real A = 0 := by rw [Measure.real, hac hA0]; rfl
    rw [hA1, ← hz]; norm_num

/-- With `V* > 0` and `P₁ ≪ P₀`, every policy's gain is strictly below `V*`. -/
theorem policyGain_lt_valueOfState [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ)
    (hpol : Measurable pol) (hV : 0 < valueOfState W0 W1) (hac : P1 ≪ P0) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 := by
  have h := record_value_le_tv W0 W1 hW0 hW1 P0 P1 pol hpol
  have ht := tvDist_lt_one_of_ac P0 P1 hac
  unfold policyGain
  nlinarith

theorem ac_of_klDiv_le {P0 P1 : Measure X} {κ : ℝ} (hκ : klDiv P1 P0 ≤ ENNReal.ofReal κ) :
    P1 ≪ P0 :=
  (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hκ)).1

/-- Part (i) with a divergence budget, in terms of `policyGain`. -/
theorem policyGain_le_of_kl [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (pol : X → Θ)
    (hpol : Measurable pol) {J κ : ℝ} (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) (hJκ : J ≤ κ) :
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 * Real.sqrt (κ / 2) := by
  have h := record_value_le_kl W0 W1 hW0 hW1 P0 P1 pol hpol
    (hKL.trans (ENNReal.ofReal_le_ofReal hJκ))
  unfold policyGain
  exact h.1.trans h.2

/-! ## Theorem `n:recordvalue`(ii): abstract test, arbitrary record -/

variable [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **Theorem `n:recordvalue`(ii), general `n > 2`.** The group's distance `δ` is optimal against a
test as in Theorem `n:paradox`(ii) under high stakes; the record's laws satisfy
`KL(P₁ ‖ P₀) ≤ cNδⁿ`.  Then `δ^{n-2} ≤ B_N`, and every policy's gain is at most
`V* {cN B_N^{n/(n-2)}/2}^{1/2}`, `B_N = 4k²δ₀²/(L²β²cN)`. -/
theorem recordvalue_ii_general {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) ∧
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)) ^
        ((n : ℝ) / ((n : ℝ) - 2)) / 2) := by
  have hcr := crowding_of_optimal hn hk hδ0 hL hβ hc hN hP0 henv hstakes hopt
  exact ⟨hcr, policyGain_le_of_kl W0 W1 hW0 hW1 P0 P1 pol hpol hKL
    (divergence_le_rpow hn hc.le hN.le hopt.1.1 hcr)⟩

/-- **Theorem `n:recordvalue`(ii), benchmark `n = 4`:**
`V_P(N) ≤ 2√2 k²δ₀²/(L²β²√(cN)) · V*` for every `N`. -/
theorem recordvalue_ii_n4 {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ}
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ 4)) (pol : X → Θ) (hpol : Measurable pol) :
    policyGain W0 W1 P0 P1 pol ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * Real.sqrt (c * N)) *
        valueOfState W0 W1 := by
  have hcr : δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N) := by
    simpa using crowding_of_optimal (n := 4) (by norm_num) hk hδ0 hL hβ hc hN hP0 henv hstakes hopt
  have hJ := Paper1Revision19.crowding_divergence_bound c N δ k δ0 L β hc hN hL hβ hcr
  have htv := Paper1Revision19.tv_bound_from_divergence c N (c * N * δ ^ 4) k δ0 L β hc hN hL hβ hJ
  have h := policyGain_le_of_kl W0 W1 hW0 hW1 P0 P1 pol hpol hKL le_rfl
  have hV := valueOfState_nonneg W0 W1 hW0 hW1
  calc policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 * Real.sqrt (c * N * δ ^ 4 / 2) := h
    _ ≤ valueOfState W0 W1 *
        (2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * Real.sqrt (c * N))) :=
      mul_le_mul_of_nonneg_left htv hV
    _ = _ := by ring

/-- **Theorem `n:recordvalue`(ii), two-sided test.** Power `P` with `P 0 = α` and
`P J - α ≥ β₂ min{J, J̄}`, `Lβ₂J̄ > kδ₀²`: then `δ^{n-1} ≤ 2kδ₀/(Lβ₂cN)` and every policy's gain
is at most `(V*/√2) (2kδ₀/(Lβ₂))^{n/(2(n-1))} (cN)^{-1/(2(n-1))}`. -/
theorem recordvalue_ii_twoSided {P : ℝ → ℝ} {α β2 Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ2 : 0 < β2) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → β2 * min J Jbar ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β2 * Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ ^ (n - 1) ≤ 2 * k * δ0 / (L * β2 * c * N) ∧
    policyGain W0 W1 P0 P1 pol ≤
      valueOfState W0 W1 / Real.sqrt 2 * (2 * k * δ0 / (L * β2)) ^ ((n : ℝ) / (2 * (n - 1)))
        * (c * N) ^ (-(1 : ℝ) / (2 * (n - 1))) := by
  have hcmp := hopt.2 0 ⟨le_rfl, hδ0.le⟩
  rw [groupCost_zero (by omega)] at hcmp
  unfold groupCost at hcmp
  have hcr := CurrentMM.p1_twosided_crowding P k δ0 L β2 Jbar c N α δ n hn hk hδ0 hL hβ2 hc hN
    hopt.1.1 hP0 henv hstakes hcmp
  have hV := valueOfState_nonneg W0 W1 hW0 hW1
  exact ⟨hcr, (policyGain_le_of_kl W0 W1 hW0 hW1 P0 P1 pol hpol hKL le_rfl).trans
    (CurrentMM.p1_twosided_value_bound (valueOfState W0 W1) k δ0 L β2 c N δ n hn hV hk hδ0 hL hβ2
      hc hN hopt.1.1 hcr).2⟩

/-- **Theorem `n:recordvalue`(iii), record choice (`n = 4`).** If `V* > 0`, an owner-linked record
costs `F_A < V*`, and `N > 8k⁴δ₀⁴V*²/(L⁴β⁴c(V* - F_A)²)`, then every policy based on the price
record gains strictly less than `V* - F_A`; and at every `N` the gain is strictly below `V*`. -/
theorem recordvalue_iii {P : ℝ → ℝ} {α β Jbar k L δ0 c N FA : ℝ}
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ 4)) (pol : X → Θ) (hpol : Measurable pol)
    (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧
    (8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
        (L ^ 4 * β ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
      policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 - FA) := by
  refine ⟨policyGain_lt_valueOfState W0 W1 hW0 hW1 P0 P1 pol hpol hV (ac_of_klDiv_le hKL),
    fun hNbig => ?_⟩
  have h := recordvalue_ii_n4 hk hδ0 hL hβ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL
    pol hpol
  set V := valueOfState W0 W1
  set A := 2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2) with hA
  have hA0 : 0 < A := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hVF : 0 < V - FA := by linarith
  have hthr : A ^ 2 * V ^ 2 / (c * (V - FA) ^ 2) < N := by
    have e : A ^ 2 * V ^ 2 / (c * (V - FA) ^ 2) =
        8 * k ^ 4 * δ0 ^ 4 * V ^ 2 / (L ^ 4 * β ^ 4 * c * (V - FA) ^ 2) := by
      rw [hA, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, h2]
      field_simp
      ring
    rw [e]; exact hNbig
  have ht := Paper1Revision19.trail_beats_prices A V FA c N hA0 hc hFA hV hthr
  have hs : 0 < Real.sqrt (c * N) := Real.sqrt_pos.mpr (mul_pos hc hN)
  have e2 : 2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * Real.sqrt (c * N)) * V =
      A * V / Real.sqrt (c * N) := by
    rw [hA]; field_simp
  rw [e2] at h
  exact h.trans_lt ht

end Gain

/-! ## From the model primitives: the Gaussian tests and the Gaussian shift record -/

section Gaussian

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ]

/-- The record of the limiting Gaussian shift experiment at divergence `J`: `N(0, 1)` in state 0
(the closest merged economy) and `N(√(2J), 1)` in state 1; `KL = J` (`gaussian_kl`). -/
noncomputable def gaussGain (W0 W1 : Θ → ℝ) (J : ℝ) (pol : ℝ → Θ) : ℝ :=
  policyGain W0 W1 (gaussianReal 0 1) (gaussianReal (Real.sqrt (2 * J)) 1) pol

theorem divergence_nonneg_of_optimal {P : ℝ → ℝ} {k L δ0 c N : ℝ} {n : ℕ} (hc : 0 ≤ c)
    (hN : 0 ≤ N) {δ : ℝ} (hopt : IsOptimalDistance P k L δ0 c N n δ) : 0 ≤ c * N * δ ^ n :=
  mul_nonneg (mul_nonneg hc hN) (pow_nonneg hopt.1.1 _)

/-- **Theorem `n:recordvalue`(ii), `n = 4`, one-sided Gaussian test, from primitives.**
`β = √2 φ(z_α)`, `J̄ = z_α²/2`. -/
theorem recordvalue_ii_gaussian_oneSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N)) *
        valueOfState W0 W1 :=
  recordvalue_ii_n4 hk hδ0 hL (beta1_pos α) hc hN (Pd1_zero hα0 (by linarith))
    (fun J _ => oneSided_power_envelope hα0 hα1 J) hst hopt W0 W1 hW0 hW1 _ _
    (gaussian_kl _ (divergence_nonneg_of_optimal hc.le hN.le hopt)).le pol hpol

/-- **Theorem `n:recordvalue`(ii), general `n > 2`, one-sided Gaussian test, from primitives.** -/
theorem recordvalue_ii_gaussian_oneSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
    gaussGain W0 W1 (c * N * δ ^ n) pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N)) ^
        ((n : ℝ) / ((n : ℝ) - 2)) / 2) :=
  recordvalue_ii_general hn hk hδ0 hL (beta1_pos α) hc hN (Pd1_zero hα0 (by linarith))
    (fun J _ => oneSided_power_envelope hα0 hα1 J) hst hopt W0 W1 hW0 hW1 _ _
    (gaussian_kl _ (divergence_nonneg_of_optimal hc.le hN.le hopt)).le pol hpol

/-- **Theorem `n:recordvalue`(ii), two-sided Gaussian test, from primitives.**
`β₂ = 2wφ(w)/(1 + 2w²)`, `J̄₂ = w²/2`, `w = z_{α/2}`. -/
theorem recordvalue_ii_gaussian_twoSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 2 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta2 α * Jbar2 α) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd2 α) k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    δ ^ (n - 1) ≤ 2 * k * δ0 / (L * beta2 α * c * N) ∧
    gaussGain W0 W1 (c * N * δ ^ n) pol ≤
      valueOfState W0 W1 / Real.sqrt 2 *
        (2 * k * δ0 / (L * beta2 α)) ^ ((n : ℝ) / (2 * (n - 1)))
        * (c * N) ^ (-(1 : ℝ) / (2 * (n - 1))) :=
  recordvalue_ii_twoSided hn hk hδ0 hL (beta2_pos hα0 hα1) hc hN (Pd2_zero hα0 hα1)
    (fun _ hJ => twoSided_power_envelope hα0 hα1 hJ) hst hopt W0 W1 hW0 hW1 _ _
    (gaussian_kl _ (divergence_nonneg_of_optimal hc.le hN.le hopt)).le pol hpol

/-- The two-sided bound at `n = 4`: order `N^{-1/6}`. -/
theorem recordvalue_ii_gaussian_twoSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta2 α * Jbar2 α) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd2 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
      valueOfState W0 W1 / Real.sqrt 2 * (2 * k * δ0 / (L * beta2 α)) ^ ((2 : ℝ) / 3)
        * (c * N) ^ (-(1 : ℝ) / 6) := by
  have h := (recordvalue_ii_gaussian_twoSided hα0 hα1 (n := 4) (by norm_num) hk hδ0 hL hc hN hst
    hopt W0 W1 hW0 hW1 pol hpol).2
  have e1 : ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = (2 : ℝ) / 3 := by norm_num
  have e2 : -(1 : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = -(1 : ℝ) / 6 := by norm_num
  rw [e1, e2] at h
  exact h

/-- **Theorem `n:recordvalue`(iii), one-sided Gaussian test, from primitives.** -/
theorem recordvalue_iii_gaussian {α k L δ0 c N FA : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (pol : ℝ → Θ)
    (hpol : Measurable pol) (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 ∧
    (8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
        (L ^ 4 * beta1 α ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
      gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 - FA) :=
  recordvalue_iii hk hδ0 hL (beta1_pos α) hc hN (Pd1_zero hα0 (by linarith))
    (fun J _ => oneSided_power_envelope hα0 hα1 J) hst hopt W0 W1 hW0 hW1 _ _
    (gaussian_kl _ (divergence_nonneg_of_optimal hc.le hN.le hopt)).le pol hpol hV hFA

/-- **Theorem `n:recordvalue` (ii) and (iii), collected, from the model primitives** (benchmark
`n = 4`, one-sided Gaussian test of level `α ∈ (0, 1/2)`, high stakes).  The test rejects when the
projection exceeds `z_α`; it has size `α` and power `P_d(J)` at the record of divergence `J`.  An
optimal distance exists, and for every optimal distance `δ*` and every measurable policy rule:
the crowding bound, the value bound `V_P(N) ≤ 2√2 k²δ₀²/(L²β²√(cN)) V*`, the gain strictly below
`V*` when `V* > 0`, and the record-length threshold. -/
theorem S9_5_ii_iii_gaussian {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α))
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) :
    (gaussianReal 0 1).real (Ioi (zq α)) = α ∧
    (∀ J, 0 ≤ J → (gaussianReal (Real.sqrt (2 * J)) 1).real (Ioi (zq α)) = Pd1 α J ∧
      klDiv (gaussianReal (Real.sqrt (2 * J)) 1) (gaussianReal 0 1) = ENNReal.ofReal J) ∧
    (∃ δ, IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ) ∧
    ∀ δ, IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ →
      δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
      ∀ pol : ℝ → Θ, Measurable pol →
        gaussGain W0 W1 (c * N * δ ^ 4) pol ≤
          2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N)) *
            valueOfState W0 W1 ∧
        (0 < valueOfState W0 W1 →
          gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 ∧
          ∀ FA, FA < valueOfState W0 W1 →
            8 * k ^ 4 * δ0 ^ 4 * valueOfState W0 W1 ^ 2 /
              (L ^ 4 * beta1 α ^ 4 * c * (valueOfState W0 W1 - FA) ^ 2) < N →
            gaussGain W0 W1 (c * N * δ ^ 4) pol < valueOfState W0 W1 - FA) := by
  refine ⟨oneSided_size hα0 (by linarith), fun J hJ => ⟨oneSided_power α _, gaussian_kl J hJ⟩,
    exists_optimal (continuous_Pd1 α) k L δ0 c N 4 hδ0.le, fun δ hopt => ⟨?_, fun pol hpol =>
      ⟨recordvalue_ii_gaussian_oneSided_n4 hα0 hα1 hk hδ0 hL hc hN hst hopt W0 W1 hW0 hW1 pol hpol,
        fun hV => ?_⟩⟩⟩
  · simpa using crowding_of_optimal (n := 4) (by norm_num) hk hδ0 hL (beta1_pos α) hc hN
      (Pd1_zero hα0 (by linarith)) (fun J _ => oneSided_power_envelope hα0 hα1 J) hst hopt
  · refine ⟨(recordvalue_iii_gaussian (FA := 0) hα0 hα1 hk hδ0 hL hc hN hst hopt W0 W1 hW0 hW1 pol
      hpol hV hV).1, fun FA hFA => ?_⟩
    exact (recordvalue_iii_gaussian hα0 hα1 hk hδ0 hL hc hN hst hopt W0 W1 hW0 hW1 pol hpol hV
      hFA).2

end Gaussian

end Paper1Revision54
