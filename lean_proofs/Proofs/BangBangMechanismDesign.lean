import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.BangBangMechanismDesign

/-!
# Optimal Audited-Kink Mechanism: Binary Bang-Bang Phase Transition (v77)

Standalone core Lean 4.34.1 formalization of the algebraic core of
Theorem `thm:bang_bang_mechanism`:
1. Compliance-enforcing audit incentive compatibility: `q ≥ 1 / m`.
2. Binary bang-bang switching threshold:
   `L_seg* < L_net* ↔ c_audit / m < (1/2) * alpha * gbar^2 * (p_atom^(-2) - 1)`.
3. Strict audit-rate reduction when a positive penalty `F > 0` supplements
   disgorgement `m * tau`.

Uses only Lean 4.34.1 core (`Init.GrindInstances.Ring.Rat`).
Pure Lean 4.34.1 core library; fully proved with no placeholders or extra postulates.
-/

-- ─────────────────────────────────────────────────────────────────────────────
-- 0. Elementary Core Helpers over `Rat`
-- ─────────────────────────────────────────────────────────────────────────────

private theorem rat_mul_nonneg {a b : Rat} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : a > 0 := by grind
      have hb' : b > 0 := by grind
      have hp : a * b > 0 := Rat.mul_pos ha' hb'
      grind

private theorem rat_inv_pos {a : Rat} (ha : a > 0) : a⁻¹ > 0 := by
  by_cases h : a⁻¹ > 0
  · exact h
  · have hneg : -a⁻¹ ≥ 0 := by grind
    have ha0 : a ≠ 0 := by grind
    have hmul : a * (-a⁻¹) ≥ 0 := rat_mul_nonneg (by grind) hneg
    have hcancel : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha0
    grind

private theorem rat_mul_le_mul_of_nonneg_left {c a b : Rat}
    (hc : c ≥ 0) (hab : a ≤ b) : c * a ≤ c * b := by
  have hd : b - a ≥ 0 := by grind
  have hm : c * (b - a) ≥ 0 := rat_mul_nonneg hc hd
  grind

private theorem rat_mul_lt_mul_of_pos_left {c a b : Rat}
    (hc : c > 0) (hab : a < b) : c * a < c * b := by
  have hd : b - a > 0 := by grind
  have hm : c * (b - a) > 0 := Rat.mul_pos hc hd
  grind

private theorem rat_mul_div_cancel {a b : Rat} (ha : a ≠ 0) :
    a * (b / a) = b := by
  rw [Rat.div_def, Rat.mul_comm b a⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_div_sq (a b : Rat) :
    (a / b) * (a / b) = (a * a) * (b⁻¹ * b⁻¹) := by
  rw [Rat.div_def]
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Compliance-Enforcing Incentive Compatibility (`q ≥ 1 / m`)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Incumbent compliance-enforcing IC equivalence:
    for `tau > 0` and `p < 1`,
    `tau ≤ (p + q * m * (1 - p)) * tau ↔ 1 ≤ q * m`. -/
theorem incumbent_ic_iff_qm_ge_one
    {tau p q m : Rat} (htau : tau > 0) (hp : p < 1) :
    tau ≤ (p + q * m * (1 - p)) * tau ↔ 1 ≤ q * m := by
  have h1p : 1 - p > 0 := by grind
  constructor
  · intro h
    have hdiff : ((p + q * m * (1 - p)) - 1) * tau ≥ 0 := by grind
    have hfactor : p + q * m * (1 - p) - 1 ≥ 0 := by
      by_cases hf : p + q * m * (1 - p) - 1 ≥ 0
      · exact hf
      · have hneg : 1 - (p + q * m * (1 - p)) > 0 := by grind
        have hp' : (1 - (p + q * m * (1 - p))) * tau > 0 := Rat.mul_pos hneg htau
        grind
    have hprod : (q * m - 1) * (1 - p) ≥ 0 := by grind
    by_cases hqm : 1 ≤ q * m
    · exact hqm
    · have hneg : 1 - q * m > 0 := by grind
      have hp' : (1 - q * m) * (1 - p) > 0 := Rat.mul_pos hneg h1p
      grind
  · intro hqm
    have hprod : (q * m - 1) * (1 - p) ≥ 0 := rat_mul_nonneg (by grind) (by grind)
    have h1 : p + q * m * (1 - p) - 1 ≥ 0 := by grind
    have h2 : (p + q * m * (1 - p) - 1) * tau ≥ 0 := rat_mul_nonneg h1 (by grind)
    grind

/-- For `m > 0`, `1 ≤ q * m ↔ 1 / m ≤ q`. -/
theorem qm_ge_one_iff_q_ge_inv_m
    {q m : Rat} (hm : m > 0) :
    1 ≤ q * m ↔ 1 / m ≤ q := by
  have hm0 : m ≠ 0 := by grind
  have hinv : m⁻¹ > 0 := rat_inv_pos hm
  constructor
  · intro h
    have hmul : m⁻¹ * 1 ≤ m⁻¹ * (q * m) :=
      rat_mul_le_mul_of_nonneg_left (by grind) h
    have hcancel : m⁻¹ * (q * m) = q := by
      rw [Rat.mul_comm q m, ← Rat.mul_assoc, Rat.inv_mul_cancel m hm0, Rat.one_mul]
    rw [Rat.div_def]
    grind
  · intro h
    have hmul : m * (1 / m) ≤ m * q :=
      rat_mul_le_mul_of_nonneg_left (by grind) h
    have hcancel : m * (1 / m) = 1 := rat_mul_div_cancel hm0
    grind

/-- Combined compliance-enforcing IC threshold: `q ≥ 1 / m`. -/
theorem compliance_ic_iff_q_ge_inv_m
    {tau p q m : Rat} (htau : tau > 0) (hp : p < 1) (hm : m > 0) :
    tau ≤ (p + q * m * (1 - p)) * tau ↔ 1 / m ≤ q :=
  Iff.trans (incumbent_ic_iff_qm_ge_one htau hp) (qm_ge_one_iff_q_ge_inv_m hm)

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Binary Bang-Bang Switching Threshold (`L_seg* < L_net*`)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Optimal audited-segregation loss at `q = 1 / m, tau = gbar`. -/
def lossSeg (alpha gbar c_audit m : Rat) : Rat :=
  (1 / 2 : Rat) * alpha * (gbar * gbar) + c_audit / m

/-- Optimal zero-audit netting loss at `q = 0, tau = gbar / p_atom`. -/
def lossNet (alpha gbar p_atom : Rat) : Rat :=
  (1 / 2 : Rat) * alpha * ((gbar / p_atom) * (gbar / p_atom))

/-- Binary bang-bang dominance equivalence:
    `L_seg* < L_net* ↔ c_audit / m < (1/2) * alpha * gbar^2 * (p_atom^(-2) - 1)`. -/
theorem bang_bang_switching_threshold
    {alpha gbar p_atom c_audit m : Rat} :
    lossSeg alpha gbar c_audit m < lossNet alpha gbar p_atom ↔
    c_audit / m < (1 / 2 : Rat) * alpha * (gbar * gbar) * (p_atom⁻¹ * p_atom⁻¹ - 1) := by
  unfold lossSeg lossNet
  rw [rat_div_sq]
  constructor <;> intro h <;> grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Strict Audit-Rate Reduction under Positive Penalty (`F > 0`)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Minimum compliance-enforcing audit rate with disgorgement `m * tau` and
    fixed penalty `F`: `q_min(F) = tau / (m * tau + F)`. -/
def minAuditRateWithFine (tau m F : Rat) : Rat :=
  tau / (m * tau + F)

/-- For `tau > 0, m > 0, F > 0`, adding a positive penalty `F` strictly reduces
    the minimum compliance-enforcing audit rate below `1 / m`. -/
theorem positive_fine_reduces_audit_rate
    {tau m F : Rat} (htau : tau > 0) (hm : m > 0) (hF : F > 0) :
    minAuditRateWithFine tau m F < 1 / m := by
  unfold minAuditRateWithFine
  have hmt : m * tau > 0 := Rat.mul_pos hm htau
  have hden : m * tau + F > 0 := by grind
  have hmt0 : m * tau ≠ 0 := by grind
  have hden0 : m * tau + F ≠ 0 := by grind
  have hm0 : m ≠ 0 := by grind
  have hlt : m * tau < m * tau + F := by grind
  -- Multiply both sides by positive `m * (m * tau + F)`:
  -- LHS becomes `m * tau`, RHS becomes `m * tau + F`.
  have hprod_pos : m * (m * tau + F) > 0 := Rat.mul_pos hm hden
  by_cases hgoal : tau / (m * tau + F) < 1 / m
  · exact hgoal
  · have hge : 1 / m ≤ tau / (m * tau + F) := by grind
    have hmul := rat_mul_le_mul_of_nonneg_left (by grind : m * (m * tau + F) ≥ 0) hge
    have hlhs : m * (m * tau + F) * (1 / m) = m * tau + F := by
      have := rat_mul_div_cancel (a := m) (b := (1 : Rat)) hm0
      rw [Rat.mul_comm m (m * tau + F), Rat.mul_assoc, this, Rat.mul_one]
    have hrhs : m * (m * tau + F) * (tau / (m * tau + F)) = m * tau := by
      have := rat_mul_div_cancel (a := m * tau + F) (b := tau) hden0
      rw [Rat.mul_assoc, this]
    grind

/-- Concrete sanity witness: `tau = 1, m = 2, F = 1 → q_min(1) = 1/3 < 1/2`. -/
theorem bang_bang_rational_witness :
    minAuditRateWithFine 1 2 1 = 1 / 3 ∧
    minAuditRateWithFine 1 2 1 < 1 / 2 ∧
    lossSeg 2 1 (1 / 2) 2 < lossNet 2 1 (1 / 2) := by
  unfold minAuditRateWithFine lossSeg lossNet
  decide +kernel


-- ─────────────────────────────────────────────────────────────────────────────
-- 4. Constructive Three-Way Welfare-Dominance Frontier (thm:constructive_frontier)
-- ─────────────────────────────────────────────────────────────────────────────

private theorem rat_lt_div_iff_mul_lt {a b c : Rat} (hc : c > 0) :
    a < b / c ↔ a * c < b := by
  have hc0 : c ≠ 0 := by grind
  constructor
  · intro h
    have hmul : c * a < c * (b / c) := rat_mul_lt_mul_of_pos_left hc h
    have hcancel : c * (b / c) = b := rat_mul_div_cancel hc0
    grind
  · intro h
    have hinv : c⁻¹ > 0 := rat_inv_pos hc
    have hmul : c⁻¹ * (a * c) < c⁻¹ * b := rat_mul_lt_mul_of_pos_left hinv h
    have hcancel : c⁻¹ * (a * c) = a := by
      rw [Rat.mul_comm a c, ← Rat.mul_assoc, Rat.inv_mul_cancel c hc0, Rat.one_mul]
    rw [Rat.div_def]
    grind

private theorem rat_div_lt_iff_lt_mul {a b c : Rat} (hb : b > 0) :
    a / b < c ↔ a < c * b := by
  have hb0 : b ≠ 0 := by grind
  constructor
  · intro h
    have hmul : b * (a / b) < b * c := rat_mul_lt_mul_of_pos_left hb h
    have hcancel : b * (a / b) = a := rat_mul_div_cancel hb0
    grind
  · intro h
    have hinv : b⁻¹ > 0 := rat_inv_pos hb
    have hmul : b⁻¹ * a < b⁻¹ * (c * b) := rat_mul_lt_mul_of_pos_left hinv h
    have hcancel : b⁻¹ * (c * b) = c := by
      rw [Rat.mul_comm c b, ← Rat.mul_assoc, Rat.inv_mul_cancel b hb0, Rat.one_mul]
    rw [Rat.div_def]
    grind

/-- Irreducible non-netting liquidity distortion floor `D0 = (1/2) * alpha * gbar^2`. -/
def baseDistortion (alpha gbar : Rat) : Rat :=
  (1 / 2 : Rat) * alpha * (gbar * gbar)

/-- Architecture (A): Zero-audit gross kink loss `D0 / p_atom^2`. -/
def lossZero (D0 p_atom : Rat) : Rat :=
  D0 / (p_atom * p_atom)

/-- Architecture (B): Randomized custody-audited gross kink loss `D0 + c_audit / m`. -/
def lossAudit (D0 c_audit m : Rat) : Rat :=
  D0 + c_audit / m

/-- Architecture (C): Frequent batch auction loss `(1/2) * gamma_inv * sigma_F^2 * Delta_b + c_FBA`. -/
def lossFBA (gamma_inv sigma_F Delta_b c_FBA : Rat) : Rat :=
  (1 / 2 : Rat) * gamma_inv * (sigma_F * sigma_F) * Delta_b + c_FBA

/-- Squared netting-atom threshold `p_atom*^2 = D0 / (D0 + c_audit / m)`. -/
def pStarSq (D0 c_audit m : Rat) : Rat :=
  D0 / (D0 + c_audit / m)

/-- Squared netting-atom threshold vs FBA `p_FBA*^2 = D0 / L_FBA`. -/
def pFBASq (D0 lFBA : Rat) : Rat :=
  D0 / lFBA

/-- Consistency with `lossSeg` and `lossNet` from `thm:bang_bang_mechanism`. -/
theorem frontier_matches_bang_bang
    (alpha gbar p_atom c_audit m : Rat) :
    lossAudit (baseDistortion alpha gbar) c_audit m = lossSeg alpha gbar c_audit m ∧
    lossZero (baseDistortion alpha gbar) p_atom = lossNet alpha gbar p_atom := by
  unfold lossAudit lossZero baseDistortion lossSeg lossNet
  constructor
  · rfl
  · rw [rat_div_sq, Rat.div_def]
    grind

/-- Exact welfare gain of (B) over (A): `L_zero - L_audit = D0 * (p_atom^(-2) - 1) - c_audit / m`. -/
theorem zero_minus_audit_exact
    (D0 p_atom c_audit m : Rat) :
    lossZero D0 p_atom - lossAudit D0 c_audit m =
    D0 * ((p_atom * p_atom)⁻¹ - 1) - c_audit / m := by
  unfold lossZero lossAudit
  rw [Rat.div_def]
  grind

/-- (B) strictly dominates (A) iff `p_atom^2 < D0 / (D0 + c_audit / m)`. -/
theorem audit_dominates_zero_iff
    {D0 p_atom c_audit m : Rat}
    (hp : p_atom > 0) (hden : D0 + c_audit / m > 0) :
    lossAudit D0 c_audit m < lossZero D0 p_atom ↔
    p_atom * p_atom < pStarSq D0 c_audit m := by
  have hp2 : p_atom * p_atom > 0 := Rat.mul_pos hp hp
  unfold lossAudit lossZero pStarSq
  rw [rat_lt_div_iff_mul_lt hp2, rat_lt_div_iff_mul_lt hden]
  grind

/-- (A) strictly dominates (B) iff `D0 / (D0 + c_audit / m) < p_atom^2`. -/
theorem zero_dominates_audit_iff
    {D0 p_atom c_audit m : Rat}
    (hp : p_atom > 0) (hden : D0 + c_audit / m > 0) :
    lossZero D0 p_atom < lossAudit D0 c_audit m ↔
    pStarSq D0 c_audit m < p_atom * p_atom := by
  have hp2 : p_atom * p_atom > 0 := Rat.mul_pos hp hp
  unfold lossAudit lossZero pStarSq
  rw [rat_div_lt_iff_lt_mul hp2, rat_div_lt_iff_lt_mul hden]
  grind

/-- (A) strictly dominates (C) iff `D0 / L_FBA < p_atom^2`. -/
theorem zero_dominates_fba_iff
    {D0 p_atom lFBA : Rat}
    (hp : p_atom > 0) (hlFBA : lFBA > 0) :
    lossZero D0 p_atom < lFBA ↔
    pFBASq D0 lFBA < p_atom * p_atom := by
  have hp2 : p_atom * p_atom > 0 := Rat.mul_pos hp hp
  unfold lossZero pFBASq
  rw [rat_div_lt_iff_lt_mul hp2, rat_div_lt_iff_lt_mul hlFBA]
  grind

/-- Three-way dominance for (A): strictly beats both (B) and (C). -/
theorem zero_dominates_both_iff
    {D0 p_atom c_audit m lFBA : Rat}
    (hp : p_atom > 0) (hden : D0 + c_audit / m > 0) (hlFBA : lFBA > 0) :
    (lossZero D0 p_atom < lossAudit D0 c_audit m ∧ lossZero D0 p_atom < lFBA) ↔
    (pStarSq D0 c_audit m < p_atom * p_atom ∧ pFBASq D0 lFBA < p_atom * p_atom) := by
  rw [zero_dominates_audit_iff hp hden, zero_dominates_fba_iff hp hlFBA]

/-- Three-way dominance for (B): strictly beats both (A) and (C). -/
theorem audit_dominates_both_iff
    {D0 p_atom c_audit m lFBA : Rat}
    (hp : p_atom > 0) (hden : D0 + c_audit / m > 0) :
    (lossAudit D0 c_audit m < lossZero D0 p_atom ∧ lossAudit D0 c_audit m < lFBA) ↔
    (p_atom * p_atom < pStarSq D0 c_audit m ∧ D0 + c_audit / m < lFBA) := by
  rw [audit_dominates_zero_iff hp hden]
  unfold lossAudit
  rfl

/-- Three-way dominance for (C): strictly beats both (A) and (B). -/
theorem fba_dominates_both_iff
    {D0 p_atom c_audit m lFBA : Rat}
    (hp : p_atom > 0) (hlFBA : lFBA > 0) :
    (lFBA < lossZero D0 p_atom ∧ lFBA < lossAudit D0 c_audit m) ↔
    (p_atom * p_atom < pFBASq D0 lFBA ∧ lFBA < D0 + c_audit / m) := by
  have hp2 : p_atom * p_atom > 0 := Rat.mul_pos hp hp
  unfold lossZero lossAudit pFBASq
  rw [rat_lt_div_iff_mul_lt hp2, rat_lt_div_iff_mul_lt hlFBA]
  grind

/-- Concrete rational witness certifying all three strict regimes and the triple-indifference junction. -/
theorem constructive_frontier_rational_witness :
    (lossZero 1 (4 / 5) = 25 / 16 ∧
     lossZero 1 (4 / 5) < lossAudit 1 2 2 ∧
     lossZero 1 (4 / 5) < 3) ∧
    (lossAudit 1 2 2 = 2 ∧
     lossAudit 1 2 2 < lossZero 1 (1 / 2) ∧
     lossAudit 1 2 2 < 3) ∧
    (lossFBA 2 1 (1 / 2) 1 = 3 / 2 ∧
     lossFBA 2 1 (1 / 2) 1 < lossAudit 1 2 2 ∧
     lossFBA 2 1 (1 / 2) 1 < lossZero 1 (1 / 2)) ∧
    (pStarSq 1 2 2 = 1 / 2 ∧ pFBASq 1 2 = 1 / 2 ∧ lossAudit 1 2 2 = 2) := by
  unfold lossZero lossAudit lossFBA pStarSq pFBASq
  decide +kernel

end MachineMarkets.BangBangMechanismDesign
