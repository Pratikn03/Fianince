import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.KyleNashDormancy

/-!
# N-Player Nonlinear Bayesian Kyle-Nash Symmetric Dormancy Uniqueness (v77)

Standalone core Lean 4.34.1 formalization of the algebraic core of
Theorem `thm:kyle_nash_endogenous_ii`(B) & (D):
1. Symmetric dormancy uniqueness on `|v| ≤ z` via two-sided FOC contradiction.
2. `H_N(z) > A(z)` linear Kyle-Nash identity for `N ≥ 2` and positive excess slope.
3. Buy-only FTT shorting profit positivity on `v ∈ (0, p_bar(0))`.

Uses only Lean 4.34.1 core (`Init.GrindInstances.Ring.Rat`).
Pure Lean 4.34.1 core library; fully proved with no placeholders or extra postulates.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 0. Elementary Core Helpers over `Rat`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Absolute value on `Rat`. -/
def absRat (x : Rat) : Rat :=
  if x ≥ 0 then x else -x

private theorem rat_inv_pos {a : Rat} (ha : a > 0) : a⁻¹ > 0 := by
  by_cases h : a⁻¹ > 0
  · exact h
  · have ha0 : a ≠ 0 := by grind
    have hmul : a * (-a⁻¹) ≥ 0 := by
      by_cases hn : -a⁻¹ = 0
      · simp [hn]
      · have hp : -a⁻¹ > 0 := by grind
        have := Rat.mul_pos ha hp
        grind
    have hcancel : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha0
    grind

private theorem rat_div_pos {a b : Rat} (ha : a > 0) (hb : b > 0) : a / b > 0 := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Symmetric Dormancy Uniqueness on `|v| ≤ z`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Positive-side FOC contradiction:
    if `v ≤ z`, `x > 0`, `pbar > 0`, and `pbar_prime > 0`,
    then `v - pbar - x * pbar_prime = z` is impossible. -/
theorem symmetric_dormancy_no_positive_trade
    {v z x pbar pbar_prime : Rat}
    (hv : v ≤ z) (hx : x > 0) (hp : pbar > 0) (hdp : pbar_prime > 0)
    (hfoc : v - pbar - x * pbar_prime = z) : False := by
  have hprod : x * pbar_prime > 0 := Rat.mul_pos hx hdp
  grind

/-- Negative-side FOC contradiction:
    if `-z ≤ v`, `x < 0`, `pbar < 0`, and `pbar_prime > 0`,
    then `v - pbar - x * pbar_prime = -z` is impossible. -/
theorem symmetric_dormancy_no_negative_trade
    {v z x pbar pbar_prime : Rat}
    (hv : -z ≤ v) (hx : x < 0) (hp : pbar < 0) (hdp : pbar_prime > 0)
    (hfoc : v - pbar - x * pbar_prime = -z) : False := by
  have hprod : (-x) * pbar_prime > 0 := Rat.mul_pos (by grind) hdp
  grind

/-- Combined two-sided symmetric dormancy uniqueness on `|v| ≤ z`:
    neither a strictly positive trade (with `pbar > 0`) nor a strictly negative
    trade (with `pbar < 0`) can satisfy the Kyle-Nash FOC. -/
theorem symmetric_dormancy_unique_on_band
    {v z x pbar pbar_prime : Rat}
    (hband : absRat v ≤ z) (hdp : pbar_prime > 0)
    (hsame_sign : (x > 0 → pbar > 0) ∧ (x < 0 → pbar < 0))
    (hfoc_pos : x > 0 → v - pbar - x * pbar_prime = z)
    (hfoc_neg : x < 0 → v - pbar - x * pbar_prime = -z) :
    x = 0 := by
  have hv_hi : v ≤ z := by
    unfold absRat at hband
    by_cases h : v ≥ 0 <;> simp [h] at hband <;> grind
  have hv_lo : -z ≤ v := by
    unfold absRat at hband
    by_cases h : v ≥ 0 <;> simp [h] at hband <;> grind
  by_cases hpos : x > 0
  · exact False.elim (symmetric_dormancy_no_positive_trade
      hv_hi hpos (hsame_sign.1 hpos) hdp (hfoc_pos hpos))
  · by_cases hneg : x < 0
    · exact False.elim (symmetric_dormancy_no_negative_trade
        hv_lo hneg (hsame_sign.2 hneg) hdp (hfoc_neg hneg))
    · grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. `H_N(z) > A(z)` Linear Kyle-Nash Identity
-- ─────────────────────────────────────────────────────────────────────────────

/-- Linear Kyle-Nash numerator term `H_N(z) = (N / (N + 1)) * margin`. -/
def kyleH (N margin : Rat) : Rat :=
  (N / (N + 1)) * margin

/-- Linear Kyle-Nash benchmark term `A(z) = (1 / (N + 1)) * margin`. -/
def kyleA (N margin : Rat) : Rat :=
  (1 / (N + 1)) * margin

/-- Exact algebraic gap identity:
    `H_N(z) - A(z) = ((N - 1) / (N + 1)) * margin`. -/
theorem kyle_H_minus_A_identity (N margin : Rat) :
    kyleH N margin - kyleA N margin = ((N - 1) / (N + 1)) * margin := by
  unfold kyleH kyleA
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  grind

/-- For `N ≥ 2` and `margin > 0`, `H_N(z) > A(z)` strictly. -/
theorem kyle_H_gt_A {N margin : Rat} (hN : N ≥ 2) (hm : margin > 0) :
    kyleH N margin > kyleA N margin := by
  have hid := kyle_H_minus_A_identity N margin
  have hnum : N - 1 > 0 := by grind
  have hden : N + 1 > 0 := by grind
  have hfrac : (N - 1) / (N + 1) > 0 := rat_div_pos hnum hden
  have hgap : ((N - 1) / (N + 1)) * margin > 0 := Rat.mul_pos hfrac hm
  grind

/-- Linear Kyle-Nash active order quantity `x*(v) = (v - z) / ((N + 1) * λ)` is
    strictly positive whenever `v > z`, `N ≥ 1`, and `λ > 0`. -/
theorem linear_kyle_active_order_pos {v z N lam : Rat}
    (hv : v > z) (hN : N ≥ 1) (hlam : lam > 0) :
    (v - z) / ((N + 1) * lam) > 0 := by
  have hden : (N + 1) * lam > 0 := Rat.mul_pos (by grind) hlam
  exact rat_div_pos (by grind) hden

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Buy-Only FTT Shorting Profit Positivity on `v ∈ (0, p_bar(0))`
-- ─────────────────────────────────────────────────────────────────────────────

/-- One-sided buy-only FTT induces strictly positive marginal shorting profit
    whenever `v < p_bar(0)`. -/
theorem one_sided_ftt_shorting_incentive
    {v pbar0 : Rat} (hlt : v < pbar0) :
    pbar0 - v > 0 := by
  grind

/-- For any valuation `v ∈ (0, p_bar(0))` and short size `s > 0` with execution
    price `p_exec > v`, buy-only FTT shorting profit `s * (p_exec - v)` is
    strictly positive. -/
theorem buy_only_ftt_shorting_profit_pos
    {v pbar0 p_exec s : Rat}
    (hv_pos : v > 0) (hv_lt : v < pbar0)
    (hs : s > 0) (hp_exec : p_exec > v) :
    pbar0 - v > 0 ∧ s * (p_exec - v) > 0 ∧ v > 0 := by
  refine ⟨by grind, Rat.mul_pos hs (by grind), hv_pos⟩

/-- Concrete sanity witness: `N = 3, margin = 1 → H_3 = 3/4 > A_3 = 1/4`. -/
theorem kyle_nash_rational_witness :
    kyleH 3 1 = 3 / 4 ∧
    kyleA 3 1 = 1 / 4 ∧
    kyleH 3 1 > kyleA 3 1 := by
  unfold kyleH kyleA
  decide +kernel

end MachineMarkets.KyleNashDormancy
