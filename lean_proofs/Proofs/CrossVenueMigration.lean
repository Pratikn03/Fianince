import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.CrossVenueMigration

/-!
# Proposition `prop:cross_venue_migration`: Cross-Venue Fragmentation Threshold
and Coordinated Fee Floor (Paper 1 v34)

Formalizes the variance-consistent impact identity, deadband zero-migration
sufficient condition, closed-form unilateral leakage profit identity,
upper-boundary derivative cancellation, and exact rational witnesses for
survival, unilateral breach, and coordinated fee-floor restoration over `Rat`,
with zero external dependencies and complete proofs.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 0. Elementary Helpers over `Rat`
-- ─────────────────────────────────────────────────────────────────────────────

/-- Absolute value on `Rat`. -/
def absRat (x : Rat) : Rat :=
  if x ≥ 0 then x else -x

private theorem rat_mul_nonneg {a b : Rat} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : a > 0 := by grind
      have hb' : b > 0 := by grind
      have hp : a * b > 0 := Rat.mul_pos ha' hb'
      grind

private theorem rat_sq_nonneg (x : Rat) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact rat_mul_nonneg hx hx
  · have hnx : -x ≥ 0 := by grind
    have h : (-x) * (-x) ≥ 0 := rat_mul_nonneg hnx hnx
    have hid : (-x) * (-x) = x * x := by grind
    grind

private theorem rat_half_nonneg {a : Rat} (ha : a ≥ 0) : a / 2 ≥ 0 := by
  by_cases h : a / 2 ≥ 0
  · exact h
  · have hneg : -(a / 2) > 0 := by grind
    have h2 : (2 : Rat) > 0 := by decide +kernel
    have hp : (2 : Rat) * (-(a / 2)) > 0 := Rat.mul_pos h2 hneg
    have hid : (2 : Rat) * (-(a / 2)) = -a := by grind
    grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Variance-Consistent Impact Identity
-- ─────────────────────────────────────────────────────────────────────────────

/-- Variance-consistent two-venue quadratic impact decomposition:
    `(wA + gamma*wB)^2 + (1 - gamma^2)*wB^2 = wA^2 + 2*gamma*wA*wB + wB^2`,
    and at `wA = 0`: `(gamma*wB)^2 + (1 - gamma^2)*wB^2 = wB^2`. -/
theorem variance_consistent_impact_identity (wA wB gamma : Rat) :
    (wA + gamma * wB) * (wA + gamma * wB) + (1 - gamma * gamma) * (wB * wB) =
      wA * wA + 2 * gamma * wA * wB + wB * wB ∧
    (gamma * wB) * (gamma * wB) + (1 - gamma * gamma) * (wB * wB) =
      wB * wB := by
  refine ⟨by grind, by grind⟩

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Two-Venue Profit & Deadband Zero-Migration Sufficient Condition
-- ─────────────────────────────────────────────────────────────────────────────

/-- Net profit of allocating positions `(wA, wB)` across regulated Venue A
    (linear fee `tau_lin`, quadratic fee `tau_quad`) and competing Venue B
    (migration cost `c_mig`, linear fee `tau_linB`) with cross-venue impact
    correlation `gamma`, variance `V2`, impact coefficient `c2`, and market
    multiplier `mu2`. -/
def twoVenueProfit
    (C2 gamma c2 V2 mu2 tau_lin tau_quad c_mig tau_linB wA wB : Rat) : Rat :=
  (wA + gamma * wB) * C2
    - (c2 / 2) * V2 * ((wA + gamma * wB) * (wA + gamma * wB) + (1 - gamma * gamma) * (wB * wB))
    - tau_lin * mu2 * absRat wA
    - (c_mig + tau_linB) * mu2 * absRat wB
    - (tau_quad / 2) * V2 * (wA * wA)

/-- Sufficient condition for the zero-migration deadband:
    when `|C2| <= tau_lin * mu2` and `|gamma * C2| <= (c_mig + tau_linB) * mu2`
    with non-negative `c2, tau_quad, V2` and `gamma^2 <= 1`, no `(wA, wB)` yields
    strictly positive net profit. -/
theorem deadband_zero_sufficient
    (C2 gamma c2 V2 mu2 tau_lin tau_quad c_mig tau_linB wA wB : Rat)
    (hA_hi : C2 ≤ tau_lin * mu2)
    (hA_lo : -C2 ≤ tau_lin * mu2)
    (hB_hi : gamma * C2 ≤ (c_mig + tau_linB) * mu2)
    (hB_lo : -gamma * C2 ≤ (c_mig + tau_linB) * mu2)
    (hc2 : c2 ≥ 0)
    (hquad : tau_quad ≥ 0)
    (hV2 : V2 ≥ 0)
    (hgam : gamma * gamma ≤ 1) :
    twoVenueProfit C2 gamma c2 V2 mu2 tau_lin tau_quad c_mig tau_linB wA wB ≤ 0 := by
  have hlinA : wA * C2 - tau_lin * mu2 * absRat wA ≤ 0 := by
    unfold absRat
    by_cases hwA : wA ≥ 0
    · rw [if_pos hwA]
      have hdiff : tau_lin * mu2 - C2 ≥ 0 := by grind
      have hp : wA * (tau_lin * mu2 - C2) ≥ 0 := rat_mul_nonneg hwA hdiff
      have hid : wA * C2 - tau_lin * mu2 * wA = -(wA * (tau_lin * mu2 - C2)) := by grind
      grind
    · rw [if_neg hwA]
      have hnwA : -wA ≥ 0 := by grind
      have hdiff : tau_lin * mu2 + C2 ≥ 0 := by grind
      have hp : (-wA) * (tau_lin * mu2 + C2) ≥ 0 := rat_mul_nonneg hnwA hdiff
      have hid : wA * C2 - tau_lin * mu2 * (-wA) = -((-wA) * (tau_lin * mu2 + C2)) := by grind
      grind
  have hlinB : wB * (gamma * C2) - (c_mig + tau_linB) * mu2 * absRat wB ≤ 0 := by
    unfold absRat
    by_cases hwB : wB ≥ 0
    · rw [if_pos hwB]
      have hdiff : (c_mig + tau_linB) * mu2 - gamma * C2 ≥ 0 := by grind
      have hp : wB * ((c_mig + tau_linB) * mu2 - gamma * C2) ≥ 0 := rat_mul_nonneg hwB hdiff
      have hid : wB * (gamma * C2) - (c_mig + tau_linB) * mu2 * wB =
          -(wB * ((c_mig + tau_linB) * mu2 - gamma * C2)) := by grind
      grind
    · rw [if_neg hwB]
      have hnwB : -wB ≥ 0 := by grind
      have hdiff : (c_mig + tau_linB) * mu2 + gamma * C2 ≥ 0 := by grind
      have hp : (-wB) * ((c_mig + tau_linB) * mu2 + gamma * C2) ≥ 0 := rat_mul_nonneg hnwB hdiff
      have hid : wB * (gamma * C2) - (c_mig + tau_linB) * mu2 * (-wB) =
          -((-wB) * ((c_mig + tau_linB) * mu2 + gamma * C2)) := by grind
      grind
  have h_imp_nn :
      (c2 / 2) * V2 * ((wA + gamma * wB) * (wA + gamma * wB) + (1 - gamma * gamma) * (wB * wB)) ≥ 0 := by
    have h1 : c2 / 2 ≥ 0 := rat_half_nonneg hc2
    have h2 : (c2 / 2) * V2 ≥ 0 := rat_mul_nonneg h1 hV2
    have h3 : (wA + gamma * wB) * (wA + gamma * wB) ≥ 0 := rat_sq_nonneg (wA + gamma * wB)
    have h4 : 1 - gamma * gamma ≥ 0 := by grind
    have h5 : wB * wB ≥ 0 := rat_sq_nonneg wB
    have h6 : (1 - gamma * gamma) * (wB * wB) ≥ 0 := rat_mul_nonneg h4 h5
    exact rat_mul_nonneg h2 (by grind)
  have h_qfee_nn : (tau_quad / 2) * V2 * (wA * wA) ≥ 0 := by
    have h1 : tau_quad / 2 ≥ 0 := rat_half_nonneg hquad
    have h2 : (tau_quad / 2) * V2 ≥ 0 := rat_mul_nonneg h1 hV2
    have h3 : wA * wA ≥ 0 := rat_sq_nonneg wA
    exact rat_mul_nonneg h2 h3
  have hlin_split : (wA + gamma * wB) * C2 = wA * C2 + wB * (gamma * C2) := by grind
  unfold twoVenueProfit
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Closed-Form Unilateral Leakage Profit Identity
-- ─────────────────────────────────────────────────────────────────────────────

/-- Cleared-denominator unilateral leakage profit identity:
    with `tau_linB = 0`, `wA = 0`, and optimal migrated position
    `wB = (gamma * C2 - c_mig * mu2) / (c2 * V2)` under `C2 >= 0`,
    `gamma * C2 > c_mig * mu2`, `c2 > 0`, and `V2 > 0`,
    `2 * c2 * V2 * twoVenueProfit = (gamma * C2 - c_mig * mu2)^2`. -/
theorem leakage_closed_form_profit
    (C2 gamma c2 V2 mu2 tau_lin tau_quad c_mig : Rat)
    (_hC2 : C2 ≥ 0)
    (h_gap : gamma * C2 > c_mig * mu2)
    (hc2 : c2 > 0)
    (hV2 : V2 > 0) :
    let wB : Rat := (gamma * C2 - c_mig * mu2) / (c2 * V2)
    2 * c2 * V2 * twoVenueProfit C2 gamma c2 V2 mu2 tau_lin tau_quad c_mig 0 0 wB =
      (gamma * C2 - c_mig * mu2) * (gamma * C2 - c_mig * mu2) := by
  intro wB
  have hdenom_pos : c2 * V2 > 0 := Rat.mul_pos hc2 hV2
  have hdenom_ne : c2 * V2 ≠ 0 := by grind
  have hmul : wB * (c2 * V2) = gamma * C2 - c_mig * mu2 := by
    dsimp [wB]
    grind
  have hwB_nn : wB ≥ 0 := by
    by_cases h : wB ≥ 0
    · exact h
    · have hneg : -wB > 0 := by grind
      have hp : (-wB) * (c2 * V2) > 0 := Rat.mul_pos hneg hdenom_pos
      have hneg_eq : (-wB) * (c2 * V2) = -(gamma * C2 - c_mig * mu2) := by grind
      grind
  have habs0 : absRat 0 = 0 := by
    unfold absRat
    decide +kernel
  have habsB : absRat wB = wB := by
    unfold absRat
    exact if_pos hwB_nn
  unfold twoVenueProfit
  rw [habs0, habsB]
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Upper-Boundary Derivative Cancellation
-- ─────────────────────────────────────────────────────────────────────────────

/-- At the pre-tax upper boundary `C1 = c1 * w1_pre * V1` and matched effective
    exposure `wA + gamma * wB = w1_pre`, the linear and coupled-quadratic
    marginal terms cancel identically. -/
theorem upper_boundary_cancellation
    (C1 c1 w1_pre V1 wA wB gamma : Rat)
    (hC1 : C1 = c1 * w1_pre * V1)
    (hw : wA + gamma * wB = w1_pre) :
    C1 - c1 * (wA + gamma * wB) * V1 = 0 := by
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 5. Exact Rational Witnesses (Survival, Unilateral Breach, Coordinated Floor)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Exact rational witnesses certifying the three regimes at `tau_star = 2451/10000`:
    1. Survival: `gamma = 4/5`, `c_mig = 22/100` satisfies `c_mig > gamma * tau_star`.
    2. Unilateral breach: `gamma = 1/2`, `c_mig = 5/100` satisfies `c_mig < gamma * tau_star`.
    3. Coordinated floor restoration: `tau_linB = 8/100 > gamma * tau_star - c_mig`. -/
theorem cross_venue_rational_witness :
    let tau_star : Rat := 2451 / 10000
    let gamma_s  : Rat := 4 / 5
    let c_mig_s  : Rat := 22 / 100
    let gamma_b  : Rat := 1 / 2
    let c_mig_b  : Rat := 5 / 100
    let tau_linB : Rat := 8 / 100
    c_mig_s > gamma_s * tau_star ∧
    c_mig_b < gamma_b * tau_star ∧
    tau_linB > gamma_b * tau_star - c_mig_b := by
  decide +kernel

end MachineMarkets.CrossVenueMigration
