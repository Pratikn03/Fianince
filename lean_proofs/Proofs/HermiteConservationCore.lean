import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.HermiteConservationCore

/-!
# Public-Price Certification Conservation Law & Exact Hermite Diagonalization (v77)

Standalone core Lean 4.34.1 formalization of the algebraic core of:
1. Public-Price Certification Conservation Law (Corollary / Theorem 2.27):
   `(m * q + p_atom^2) * (tau / gbar)^2 ≥ 1` in both the audited (`q ≥ 1/m, tau ≥ gbar`)
   and zero-audit (`q = 0, p_atom * tau ≥ gbar`) regimes.
2. Exact Hermite Diagonalization identities (Theorems 4.5 & 4.6):
   - `d_0(N) = 1 / (N + 1)`
   - `d_1(N) = 2 / (N + 1)`
   - `b_N(N) = 0` (exact finite truncation for all `N`, highlighted for `N ≥ 3`)
   - Buy-only FTT even-part price-intercept shift: `p_{1,even} = N / 2`.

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

private theorem rat_sq_nonneg (x : Rat) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact rat_mul_nonneg hx hx
  · have h := rat_mul_nonneg (by grind : -x ≥ 0) (by grind : -x ≥ 0)
    grind

private theorem rat_inv_pos {a : Rat} (ha : a > 0) : a⁻¹ > 0 := by
  by_cases h : a⁻¹ > 0
  · exact h
  · have ha0 : a ≠ 0 := by grind
    have hmul : a * (-a⁻¹) ≥ 0 := rat_mul_nonneg (by grind) (by grind)
    have hcancel : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha0
    grind

private theorem rat_mul_le_mul_of_nonneg_left {c a b : Rat}
    (hc : c ≥ 0) (hab : a ≤ b) : c * a ≤ c * b := by
  have hm : c * (b - a) ≥ 0 := rat_mul_nonneg hc (by grind)
  grind

private theorem rat_mul_div_cancel {a b : Rat} (ha : a ≠ 0) :
    a * (b / a) = b := by
  rw [Rat.div_def, Rat.mul_comm b a⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_one_le_div {a b : Rat} (hb : b > 0) (h : b ≤ a) :
    1 ≤ a / b := by
  have hb0 : b ≠ 0 := by grind
  have hinv : b⁻¹ > 0 := rat_inv_pos hb
  have hm := rat_mul_le_mul_of_nonneg_left (by grind : b⁻¹ ≥ 0) h
  have hcancel : b⁻¹ * b = 1 := Rat.inv_mul_cancel b hb0
  rw [Rat.div_def]
  grind

private theorem rat_one_le_sq {x : Rat} (hx : 1 ≤ x) : 1 ≤ x * x := by
  have hd : x - 1 ≥ 0 := by grind
  have hp : (x - 1) * (x + 1) ≥ 0 := rat_mul_nonneg hd (by grind)
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 1. Conservation Law (Corollary 2.27)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Conservation law in the audited compliance-enforcing regime
    (`m > 0`, `q ≥ 1 / m`, `gbar > 0`, `tau ≥ gbar`):
    `(m * q + p_atom^2) * (tau / gbar)^2 ≥ 1`. -/
theorem conservation_audited
    (m q p_atom tau gbar : Rat)
    (hm : m > 0) (hq : 1 / m ≤ q)
    (hg : gbar > 0) (htau : gbar ≤ tau) :
    (m * q + p_atom * p_atom) * ((tau / gbar) * (tau / gbar)) ≥ 1 := by
  have hm0 : m ≠ 0 := by grind
  have h1 : m * (1 / m) ≤ m * q := rat_mul_le_mul_of_nonneg_left (by grind) hq
  have h2 : m * (1 / m) = 1 := rat_mul_div_cancel hm0
  have hmq : 1 ≤ m * q := by grind
  have hratio : 1 ≤ tau / gbar := rat_one_le_div hg htau
  have hsq : 1 ≤ (tau / gbar) * (tau / gbar) := rat_one_le_sq hratio
  have hp2 : p_atom * p_atom ≥ 0 := rat_sq_nonneg p_atom
  have hlhs : 1 ≤ m * q + p_atom * p_atom := by grind
  have hprod : (m * q + p_atom * p_atom - 1) * ((tau / gbar) * (tau / gbar)) ≥ 0 :=
    rat_mul_nonneg (by grind) (by grind)
  grind

/-- Conservation law in the zero-audit regime
    (`q = 0`, `gbar > 0`, `p_atom * tau ≥ gbar`):
    `p_atom^2 * (tau / gbar)^2 ≥ 1`. -/
theorem conservation_zero_audit
    (p_atom tau gbar : Rat)
    (hg : gbar > 0) (hlock : gbar ≤ p_atom * tau) :
    (p_atom * p_atom) * ((tau / gbar) * (tau / gbar)) ≥ 1 := by
  have h1 : 1 ≤ (p_atom * tau) / gbar := rat_one_le_div hg hlock
  have h2 : (p_atom * tau) / gbar = p_atom * (tau / gbar) := by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have h3 : 1 ≤ p_atom * (tau / gbar) := by grind
  have hsq : 1 ≤ (p_atom * (tau / gbar)) * (p_atom * (tau / gbar)) := rat_one_le_sq h3
  have h4 : (p_atom * (tau / gbar)) * (p_atom * (tau / gbar)) =
      (p_atom * p_atom) * ((tau / gbar) * (tau / gbar)) := by grind
  grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 2. Exact Hermite Diagonalization Identities (Theorems 4.5 & 4.6)
-- ─────────────────────────────────────────────────────────────────────────────

/-- Hermite diagonal entry `d_0(N) = 1 / (N + 1)` for `N > 0`. -/
theorem hermite_d0 (N : Rat) (hN : N > 0) :
    1 + (0 - N * N) / (N * (N + 1)) = 1 / (N + 1) := by
  have hN0 : N ≠ 0 := by grind
  have hN1 : N + 1 ≠ 0 := by grind
  have hden0 : N * (N + 1) ≠ 0 := by
    intro h0; have := Rat.mul_pos hN (by grind : N + 1 > 0); grind
  have hmul : (N * (N + 1)) * (1 + (0 - N * N) / (N * (N + 1))) =
      (N * (N + 1)) * (1 / (N + 1)) := by
    have hc1 := rat_mul_div_cancel (a := N * (N + 1)) (b := 0 - N * N) hden0
    have hc2 := rat_mul_div_cancel (a := N + 1) (b := (1 : Rat)) hN1
    have hlhs : (N * (N + 1)) * (1 + (0 - N * N) / (N * (N + 1))) = N * (N + 1) + (0 - N * N) := by
      rw [Rat.mul_add, Rat.mul_one, hc1]
    have hrhs : (N * (N + 1)) * (1 / (N + 1)) = N := by
      rw [Rat.mul_assoc, hc2, Rat.mul_one]
    rw [hlhs, hrhs]; grind
  have hinv := congrArg (fun t => (N * (N + 1))⁻¹ * t) hmul
  have hcancel : (N * (N + 1))⁻¹ * (N * (N + 1)) = 1 := Rat.inv_mul_cancel (N * (N + 1)) hden0
  rw [← Rat.mul_assoc, hcancel, Rat.one_mul, ← Rat.mul_assoc, hcancel, Rat.one_mul] at hinv
  exact hinv

/-- Hermite diagonal entry `d_1(N) = 2 / (N + 1)` for `N > 0`. -/
theorem hermite_d1 (N : Rat) (hN : N > 0) :
    1 + ((1 - N * N) / (N * (N + 1))) * (N / (N + 1)) = 2 / (N + 1) := by
  have hN0 : N ≠ 0 := by grind
  have hN1 : N + 1 ≠ 0 := by grind
  have hN1sq : (N + 1) * (N + 1) ≠ 0 := by
    intro h0; have := Rat.mul_pos (by grind : N + 1 > 0) (by grind : N + 1 > 0); grind
  have hden0 : N * (N + 1) ≠ 0 := by
    intro h0; have := Rat.mul_pos hN (by grind : N + 1 > 0); grind
  have hterm : ((1 - N * N) / (N * (N + 1))) * (N / (N + 1)) = (1 - N * N) / ((N + 1) * (N + 1)) := by
    have hm1 : (N * (N + 1)) * (N + 1) ≠ 0 := by
      intro h0
      have := Rat.mul_pos (Rat.mul_pos hN (by grind : N + 1 > 0)) (by grind : N + 1 > 0)
      grind
    have heq : (N * (N + 1)) * (N + 1) * (((1 - N * N) / (N * (N + 1))) * (N / (N + 1))) =
        (N * (N + 1)) * (N + 1) * ((1 - N * N) / ((N + 1) * (N + 1))) := by
      have hc1 := rat_mul_div_cancel (a := N * (N + 1)) (b := 1 - N * N) hden0
      have hc2 := rat_mul_div_cancel (a := N + 1) (b := N) hN1
      have hc3 := rat_mul_div_cancel (a := (N + 1) * (N + 1)) (b := 1 - N * N) hN1sq
      have hlhs : (N * (N + 1)) * (N + 1) * (((1 - N * N) / (N * (N + 1))) * (N / (N + 1))) =
          (1 - N * N) * N := by
        calc (N * (N + 1)) * (N + 1) * (((1 - N * N) / (N * (N + 1))) * (N / (N + 1)))
            = ((N * (N + 1)) * ((1 - N * N) / (N * (N + 1)))) * ((N + 1) * (N / (N + 1))) := by grind
          _ = (1 - N * N) * N := by rw [hc1, hc2]
      have hrhs : (N * (N + 1)) * (N + 1) * ((1 - N * N) / ((N + 1) * (N + 1))) =
          N * (1 - N * N) := by
        calc (N * (N + 1)) * (N + 1) * ((1 - N * N) / ((N + 1) * (N + 1)))
            = N * (((N + 1) * (N + 1)) * ((1 - N * N) / ((N + 1) * (N + 1)))) := by grind
          _ = N * (1 - N * N) := by rw [hc3]
      rw [hlhs, hrhs]; grind
    have hinv := congrArg (fun t => ((N * (N + 1)) * (N + 1))⁻¹ * t) heq
    have hcancel := Rat.inv_mul_cancel ((N * (N + 1)) * (N + 1)) hm1
    rw [← Rat.mul_assoc, hcancel, Rat.one_mul, ← Rat.mul_assoc, hcancel, Rat.one_mul] at hinv
    exact hinv
  rw [hterm]
  have heq2 : ((N + 1) * (N + 1)) * (1 + (1 - N * N) / ((N + 1) * (N + 1))) =
      ((N + 1) * (N + 1)) * (2 / (N + 1)) := by
    have hc3 := rat_mul_div_cancel (a := (N + 1) * (N + 1)) (b := 1 - N * N) hN1sq
    have hc4 := rat_mul_div_cancel (a := N + 1) (b := (2 : Rat)) hN1
    rw [Rat.mul_add, Rat.mul_one, hc3, Rat.mul_assoc, hc4]
    grind
  have hinv2 := congrArg (fun t => ((N + 1) * (N + 1))⁻¹ * t) heq2
  have hcancel2 := Rat.inv_mul_cancel ((N + 1) * (N + 1)) hN1sq
  rw [← Rat.mul_assoc, hcancel2, Rat.one_mul, ← Rat.mul_assoc, hcancel2, Rat.one_mul] at hinv2
  exact hinv2

/-- Exact finite truncation at `n = N`: `b_N(N) = 0`. -/
theorem hermite_b_truncation (N : Rat) :
    (N * (N - 1) * (N - N)) / (N * (N + 1)) = 0 := by
  have hzero : N * (N - 1) * (N - N) = 0 := by grind
  rw [hzero, Rat.div_def, Rat.zero_mul]

/-- Explicit `N ≥ 3` truncation corollary for Theorem 4.5. -/
theorem hermite_b_truncation_ge3 {N : Rat} (_hN : N ≥ 3) :
    (N * (N - 1) * (N - N)) / (N * (N + 1)) = 0 :=
  hermite_b_truncation N

/-- Exact buy-only FTT even-part price-intercept shift: `p_{1,even} = N / 2`. -/
theorem buy_only_ftt_intercept_shift (N : Rat) (hN : N > 0) :
    ((0 - N) / (N + 1)) * (-(N + 1) / 2) = N / 2 := by
  have hN1 : N + 1 ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have hcancel : (N + 1)⁻¹ * (N + 1) = 1 := Rat.inv_mul_cancel (N + 1) hN1
  calc (0 - N) * (N + 1)⁻¹ * (-(N + 1) * (2 : Rat)⁻¹)
      = N * ((N + 1)⁻¹ * (N + 1)) * (2 : Rat)⁻¹ := by grind
    _ = N * (2 : Rat)⁻¹ := by rw [hcancel]; grind

-- ─────────────────────────────────────────────────────────────────────────────
-- 3. Concrete Kernel-Verified Witnesses (`N = 3, 5, 7`)
-- ─────────────────────────────────────────────────────────────────────────────

theorem hermite_identities_N357 :
    (1 + (0 - (3 : Rat) * 3) / (3 * (3 + 1)) = 1 / 4) ∧
    (1 + ((1 - (3 : Rat) * 3) / (3 * (3 + 1))) * (3 / (3 + 1)) = 2 / 4) ∧
    (((0 - (3 : Rat)) / (3 + 1)) * (-(3 + 1) / 2) = 3 / 2) ∧
    (1 + (0 - (5 : Rat) * 5) / (5 * (5 + 1)) = 1 / 6) ∧
    (1 + ((1 - (5 : Rat) * 5) / (5 * (5 + 1))) * (5 / (5 + 1)) = 2 / 6) ∧
    (1 + (0 - (7 : Rat) * 7) / (7 * (7 + 1)) = 1 / 8) ∧
    (1 + ((1 - (7 : Rat) * 7) / (7 * (7 + 1))) * (7 / (7 + 1)) = 2 / 8) := by
  decide +kernel

end MachineMarkets.HermiteConservationCore
