import Mathlib

/-!
# Verification inequality for the `N`-trader Gaussian Kyle game, `1 ≤ N ≤ 350`

Formalizes the analytic core of `T-thm:kyle_350` (Technical Appendix, `sec. kyle_350`) and a
sound integer fixed-point 3D interval checker (`chk350_sound`) at scale `S = 2^30` using
outward-rounded binary exponentiation (`bpowLo`, `bpowHi`).

## Contents
1. **Analytic definitions**: `deficit`, `deficit_h`, `deficit_a`, `kap350`, `G350`, `Gv350`,
   `Gy350`, `sR`, `cR`, `FF350`, `PP350`.
2. **Derivatives across all branches**: `hasDerivAt_G350_y` and `hasDerivAt_G350_v` for all
   `v ≠ 0`, `y > 0` (including the seam `y = v`).
3. **Exact identities**: `Gy350_identity` (`Gy350 * (1 + T)² = 1 + kap350 * T`) and
   `case_high350` (`FF350 * (1 + T)² = PP350`).
4. **All 12 polynomial/rational constants** from `scripts/check_kyle_uniqueness_350.py`
   (`const_c1` .. `const_c12`).
5. **All hand-case regions outside the compact box** `[1/3, 1] × [0, 20] × [0, 1]`:
   - `case_neg350` (`v < 0`)
   - `case_low350` (`0 < y ≤ v`, with equality iff `y = v ∧ x = 1`)
   - `reg_x_ge_1` (`x ≥ 1`, `h > 0`, `a > 0`)
   - `reg_h_ge_20` (`0 < x < 1`, `h ≥ 20`, `a > 0`)
   - `reg_r_le_third` (`0 < r ≤ 1/3`, `0 < h < 20`, `a > 0`, `e = 1/350`)
6. **Exact `N = 400` negative witness**: `witness_N400_neg`.
7. **Sound fixed-point 3D interval checker**: `mulLo`, `mulHi`, `divLo`, `divHi`, `bpowLo`,
   `bpowHi`, `sqrtLo`, `test350`, `chk350`, and `chk350_sound` (all `Nat`/`Int` arithmetic,
   no compiled decision tactics, no placeholders).
8. **Conditional reduction**: `certificate350_nat` proves `FF350 (1/N) v y x ≥ 0` (with equality
   only at `v > 0, y = v, x = 1`) for all `1 ≤ N ≤ 350`, conditional only on the compact-box
   hypothesis `hbox : ∀ r ∈ (1/3, 1), ∀ h ∈ (0, 20), ∀ a > 0, 0 < PP350 ...`.

## Differences from the printed statement
- Like `V77_KyleCertificate.lean`, this file proves the pointwise verification inequality
  `𝓕 ≥ 0` (and its equality case and partial derivatives), not the reduction of equilibrium
  uniqueness to `𝓕 ≥ 0` (Bayes' rule, BV integration by parts, behavior at infinity).
- The full `N = 350` compact box `[1/3, 1] × [0, 20] × [0, 1]` (~8.3M boxes in IEEE float64 in
  `scripts/check_kyle_uniqueness_350.py`) is NOT evaluated in Lean's kernel here; the main
  theorem `certificate350_nat` takes it as an explicit hypothesis `hbox`.
- `witness_N400_neg` certifies `FF350 (1/400) (112/10) (1188/100) ((9939/10000)^400) < 0`
  via exact kernel evaluation of outward-rounded binary exponentiation (`bpowLo`/`bpowHi`).
- The checker `chk350` uses arbitrary-precision `Nat`/`Int` at scale `S = 2^30` (with outward
  rounding identical to 64-bit fixed-point arithmetic and no silent overflow).
-/

namespace V77Kyle350

open Real

/-! ### 1. Constants and analytic definitions -/

noncomputable def A0 : ℝ := 62 / 100
noncomputable def B0 : ℝ := 39 / 10
noncomputable def C0 : ℝ := 9 / 10
noncomputable def D0 : ℝ := 1 / 2
noncomputable def M0 : ℝ := 115 / 100
noncomputable def N0 : ℝ := 88 / 10000

/-- Deficit function `D(h, a) = A0 + B0 h + C0 h/(h + D0) + M0/(1 + N0 a)`. -/
noncomputable def deficit (h a : ℝ) : ℝ :=
  A0 + B0 * h + C0 * h / (h + D0) + M0 / (1 + N0 * a)

/-- Partial derivative `∂_h D(h, a)`. -/
noncomputable def deficit_h (h : ℝ) : ℝ :=
  B0 + C0 * D0 / (h + D0) ^ 2

/-- Partial derivative `∂_a D(h, a)`. -/
noncomputable def deficit_a (a : ℝ) : ℝ :=
  -(M0 * N0) / (1 + N0 * a) ^ 2

/-- `κ = h D_h / D`. -/
noncomputable def kap350 (h a : ℝ) : ℝ :=
  h * deficit_h h / deficit h a

/-- `s(ε, x) = (x^(1-ε) + ε x^2) / (1 + ε)`. -/
noncomputable def sR (e x : ℝ) : ℝ := (x ^ (1 - e) + e * x ^ 2) / (1 + e)

/-- `C(ε, x) = (x^(2+2ε) - x^(1+ε)) / (1 + ε)`. -/
noncomputable def cR (e x : ℝ) : ℝ := (x ^ (2 + 2 * e) - x ^ (1 + e)) / (1 + e)

/-- The auxiliary function `G` for `N ≤ 350`. -/
noncomputable def G350 (v y : ℝ) : ℝ :=
  if v ≤ 0 then (y - v) * (1 + v ^ 2 / 2)
  else if y ≤ v then (y - v) - v / 2 * (y - v) ^ 2
  else (y - v) / (1 + v * (y - v) / deficit (y / v - 1) (v ^ 2))

/-- Its `v`-partial derivative. -/
noncomputable def Gv350 (v y : ℝ) : ℝ :=
  if v ≤ 0 then -(1 + v ^ 2 / 2) + (y - v) * v
  else if y ≤ v then -1 - (y - v) ^ 2 / 2 + v * (y - v)
  else
    let h := y / v - 1
    let a := v ^ 2
    let d := deficit h a
    let dh := deficit_h h
    let da := deficit_a a
    let t := v * (y - v) / d
    let dv := -dh * y / a + 2 * v * da
    let tv := (y - 2 * v) / d - t * dv / d
    let g := (y - v) / (1 + t)
    (-1 - g * tv) / (1 + t)

/-- Its `y`-partial derivative. -/
noncomputable def Gy350 (v y : ℝ) : ℝ :=
  if v ≤ 0 then 1 + v ^ 2 / 2
  else if y ≤ v then 1 - v * (y - v)
  else
    let h := y / v - 1
    let a := v ^ 2
    let d := deficit h a
    let dh := deficit_h h
    let t := v * (y - v) / d
    let dy := dh / v
    let ty := v / d - t * dy / d
    let g := (y - v) / (1 + t)
    (1 - g * ty) / (1 + t)

/-- The verification expression `𝓕 = y² s - v y x + C + G_v + G_y / x - v G`. -/
noncomputable def FF350 (e v y x : ℝ) : ℝ :=
  y ^ 2 * sR e x - v * y * x + cR e x + Gv350 v y + Gy350 v y / x - v * G350 v y

/-- The polynomial `P` in `T = v (y - v) / D` such that `𝓕 (1 + T)² = P` for `y > v > 0`. -/
noncomputable def PP350 (x s C h a T : ℝ) : ℝ :=
  let w := 1 + h
  let d := deficit h a
  let kap := kap350 h a
  let al := d * w * (w * s - x) / h
  let mda := -deficit_a a
  (C + 1 / x - 1)
    + (al + 2 * C - d - h - kap * w + kap / x) * T
    + (2 * al + C - d - 2 * mda) * T ^ 2
    + al * T ^ 3

/-! ### 2. Basic bounds on `deficit`, `deficit_h`, `deficit_a`, `kap350`, `sR`, `cR` -/

theorem deficit_pos {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) : 0 < deficit h a := by
  unfold deficit A0 B0 C0 D0 M0 N0
  have h1 : 0 < h + 1 / 2 := by linarith
  have h2 : 0 < 1 + 88 / 10000 * a := by linarith
  have h3 : 0 ≤ 9 / 10 * h / (h + 1 / 2) := by positivity
  have h4 : 0 < 115 / 100 / (1 + 88 / 10000 * a) := by positivity
  linarith

theorem deficit_lo {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    39 / 10 * h + 62 / 100 < deficit h a := by
  unfold deficit A0 B0 C0 D0 M0 N0
  have h1 : 0 < h + 1 / 2 := by linarith
  have h2 : 0 < 1 + 88 / 10000 * a := by linarith
  have h3 : 0 ≤ 9 / 10 * h / (h + 1 / 2) := by positivity
  have h4 : 0 < 115 / 100 / (1 + 88 / 10000 * a) := by positivity
  linarith

theorem deficit_hi {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    deficit h a < 39 / 10 * h + 267 / 100 := by
  unfold deficit A0 B0 C0 D0 M0 N0
  have h1 : 0 < h + 1 / 2 := by linarith
  have h2 : 0 < 1 + 88 / 10000 * a := by linarith
  have h3 : 9 / 10 * h / (h + 1 / 2) < 9 / 10 := by
    rw [div_lt_iff₀ h1]; linarith
  have h4 : 115 / 100 / (1 + 88 / 10000 * a) ≤ 115 / 100 := by
    rw [div_le_iff₀ h2]; nlinarith
  linarith

theorem deficit_h_pos {h : ℝ} (hh : 0 ≤ h) : 0 < deficit_h h := by
  unfold deficit_h B0 C0 D0
  have h1 : 0 < h + 1 / 2 := by linarith
  positivity

theorem deficit_h_lo {h : ℝ} : 39 / 10 ≤ deficit_h h := by
  unfold deficit_h B0 C0 D0
  have : 0 ≤ 9 / 10 * (1 / 2) / (h + 1 / 2) ^ 2 := by positivity
  linarith

theorem h_mul_deficit_h_le {h : ℝ} (hh : 0 ≤ h) :
    h * deficit_h h ≤ 39 / 10 * h + 225 / 1000 := by
  unfold deficit_h B0 C0 D0
  have h1 : 0 < (h + 1 / 2) ^ 2 := by positivity
  have h2 : 9 / 10 * (1 / 2) * h / (h + 1 / 2) ^ 2 ≤ 225 / 1000 := by
    rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (h - 1 / 2)]
  have e : h * (39 / 10 + 9 / 10 * (1 / 2) / (h + 1 / 2) ^ 2)
      = 39 / 10 * h + 9 / 10 * (1 / 2) * h / (h + 1 / 2) ^ 2 := by ring
  rw [e]; linarith

theorem kap350_nonneg {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) : 0 ≤ kap350 h a := by
  unfold kap350
  exact div_nonneg (mul_nonneg hh (deficit_h_pos hh).le) (deficit_pos hh ha).le

theorem kap350_lt_one {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) : kap350 h a < 1 := by
  unfold kap350
  rw [div_lt_one (deficit_pos hh ha)]
  have hd := deficit_lo hh ha
  have hh_dh := h_mul_deficit_h_le hh
  linarith

theorem kap350_lo {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    39 / 10 * h / deficit h a ≤ kap350 h a := by
  unfold kap350
  apply div_le_div_of_nonneg_right _ (deficit_pos hh ha).le
  linarith [mul_le_mul_of_nonneg_left (deficit_h_lo (h := h)) hh]

theorem minus_deficit_a_pos {a : ℝ} (ha : 0 ≤ a) : 0 < -deficit_a a := by
  unfold deficit_a M0 N0
  have h1 : 0 < 1 + 88 / 10000 * a := by linarith
  have h2 : 0 < (115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * a) ^ 2 := by positivity
  have e : -(-(115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * a) ^ 2)
      = (115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * a) ^ 2 := by ring
  linarith

theorem minus_deficit_a_lt {a : ℝ} (ha : 0 ≤ a) : -deficit_a a < 15 / 1000 := by
  unfold deficit_a M0 N0
  have h1 : 1 ≤ 1 + 88 / 10000 * a := by linarith
  have h2 : 1 ≤ (1 + 88 / 10000 * a) ^ 2 := by nlinarith
  have e : -(-(115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * a) ^ 2)
      = (115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * a) ^ 2 := by ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem sR_zero {x : ℝ} : sR 0 x = x := by simp [sR]
theorem cR_zero {x : ℝ} : cR 0 x = x ^ 2 - x := by simp [cR]

theorem sR_mono {e1 e2 x : ℝ} (he1 : 0 ≤ e1) (he : e1 ≤ e2) (hx : 0 < x) :
    sR e1 x ≤ sR e2 x := by
  have hderiv : ∀ e ∈ Set.Icc e1 e2,
      HasDerivAt (fun t => (x ^ (1 - t) + t * x ^ 2) / (1 + t))
        (((-Real.log x * x ^ (1 - e) + x ^ 2) * (1 + e) - (x ^ (1 - e) + e * x ^ 2)) / (1 + e) ^ 2) e := by
    intro e he_mem
    have hpos : 1 + e ≠ 0 := by linarith [he_mem.1]
    have h1' : HasDerivAt (fun t => x ^ (1 - t)) (x ^ (1 - e) * Real.log x * (-1)) e :=
      (((hasDerivAt_id e).const_sub 1).const_rpow hx).congr_deriv (by simp [mul_comm, mul_left_comm])
    have h2' : HasDerivAt (fun t => t * x ^ 2) (1 * x ^ 2) e :=
      (hasDerivAt_id e).mul_const (x ^ 2)
    have h3' : HasDerivAt (fun t => 1 + t) 1 e := (hasDerivAt_id e).const_add 1
    refine ((h1'.add h2').div h3' hpos).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hnonneg : ∀ e ∈ Set.Icc e1 e2,
      0 ≤ ((-Real.log x * x ^ (1 - e) + x ^ 2) * (1 + e) - (x ^ (1 - e) + e * x ^ 2)) / (1 + e) ^ 2 := by
    intro e he_mem
    apply div_nonneg _ (sq_nonneg _)
    have hpe : 0 ≤ e := by linarith [he_mem.1]
    have key : x ^ (1 - e) * (1 + (1 + e) * Real.log x) ≤ x ^ 2 := by
      have hlog_le : 1 + (1 + e) * Real.log x ≤ x ^ (1 + e) := by
        have := Real.add_one_le_exp ((1 + e) * Real.log x)
        rw [rpow_def_of_pos hx, mul_comm (Real.log x)]
        linarith
      calc x ^ (1 - e) * (1 + (1 + e) * Real.log x)
          ≤ x ^ (1 - e) * x ^ (1 + e) := mul_le_mul_of_nonneg_left hlog_le (rpow_nonneg hx.le _)
        _ = x ^ ((1 - e) + (1 + e)) := (rpow_add hx _ _).symm
        _ = x ^ (2 : ℕ) := by rw [show (1 - e) + (1 + e) = ((2 : ℕ) : ℝ) by ring, rpow_natCast]
    linarith
  have hmono : MonotoneOn (fun t => (x ^ (1 - t) + t * x ^ 2) / (1 + t)) (Set.Icc e1 e2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc e1 e2)
    · exact fun e he_mem => (hderiv e he_mem).continuousAt.continuousWithinAt
    · exact fun e he_mem => (hderiv e (interior_subset he_mem)).differentiableAt.differentiableWithinAt
    · intro e he_mem
      rw [(hderiv e (interior_subset he_mem)).deriv]
      exact hnonneg e (interior_subset he_mem)
  exact hmono ⟨le_rfl, he⟩ ⟨he, le_rfl⟩ he

theorem cR_mono {e1 e2 x : ℝ} (he1 : 0 ≤ e1) (he : e1 ≤ e2) (hx : 0 < x) :
    cR e1 x ≤ cR e2 x := by
  have hderiv : ∀ e ∈ Set.Icc e1 e2,
      HasDerivAt (fun t => (x ^ (2 + 2 * t) - x ^ (1 + t)) / (1 + t))
        (((2 * x ^ (2 + 2 * e) * Real.log x - x ^ (1 + e) * Real.log x) * (1 + e)
          - (x ^ (2 + 2 * e) - x ^ (1 + e))) / (1 + e) ^ 2) e := by
    intro e he_mem
    have hpos : 1 + e ≠ 0 := by linarith [he_mem.1]
    have h1' : HasDerivAt (fun t => x ^ (2 + 2 * t)) (x ^ (2 + 2 * e) * Real.log x * 2) e :=
      ((((hasDerivAt_id e).const_mul 2).const_add 2).const_rpow hx).congr_deriv (by simp [mul_comm, mul_left_comm])
    have h2' : HasDerivAt (fun t => x ^ (1 + t)) (x ^ (1 + e) * Real.log x * 1) e :=
      (((hasDerivAt_id e).const_add 1).const_rpow hx).congr_deriv (by simp [mul_comm, mul_left_comm])
    have h3' : HasDerivAt (fun t => 1 + t) 1 e := (hasDerivAt_id e).const_add 1
    refine ((h1'.sub h2').div h3' hpos).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hnonneg : ∀ e ∈ Set.Icc e1 e2,
      0 ≤ ((2 * x ^ (2 + 2 * e) * Real.log x - x ^ (1 + e) * Real.log x) * (1 + e)
        - (x ^ (2 + 2 * e) - x ^ (1 + e))) / (1 + e) ^ 2 := by
    intro e he_mem
    apply div_nonneg _ (sq_nonneg _)
    set u := x ^ (1 + e) with hu
    have hu_pos : 0 < u := rpow_pos_of_pos hx _
    have hlog : (1 + e) * Real.log x = Real.log u := by rw [hu, Real.log_rpow hx]
    have hsq : x ^ (2 + 2 * e) = u ^ 2 := by
      rw [hu, ← rpow_natCast, ← rpow_mul hx.le]; congr 1; push_cast; ring
    rw [hsq]
    have h1 : (2 * u ^ 2 * Real.log x - u * Real.log x) * (1 + e) - (u ^ 2 - u)
        = u * ((2 * u - 1) * Real.log u - (u - 1)) := by
      calc (2 * u ^ 2 * Real.log x - u * Real.log x) * (1 + e) - (u ^ 2 - u)
          = u * ((2 * u - 1) * ((1 + e) * Real.log x) - (u - 1)) := by ring
        _ = u * ((2 * u - 1) * Real.log u - (u - 1)) := by rw [hlog]
    rw [h1]
    apply mul_nonneg hu_pos.le
    rcases le_or_gt (1 / 2) u with hh | hh
    · have hlog_ge : 1 - 1 / u ≤ Real.log u := by
        have := Real.add_one_le_exp (-Real.log u)
        rw [Real.exp_neg, Real.exp_log hu_pos] at this
        have : 1 / u = (u)⁻¹ := one_div u
        linarith
      have hpos_m : 0 ≤ 2 * u - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hlog_ge hpos_m
      have heq : (2 * u - 1) * (1 - 1 / u) - (u - 1) = (u - 1) ^ 2 / u := by field_simp; ring
      have : 0 ≤ (u - 1) ^ 2 / u := div_nonneg (sq_nonneg _) hu_pos.le
      linarith
    · have hlog_le : Real.log u ≤ u - 1 := by
        have := Real.add_one_le_exp (Real.log u)
        rw [Real.exp_log hu_pos] at this
        linarith
      have hneg_m : 2 * u - 1 ≤ 0 := by linarith
      have := mul_le_mul_of_nonpos_left hlog_le hneg_m
      nlinarith [sq_nonneg (u - 1)]
  have hmono : MonotoneOn (fun t => (x ^ (2 + 2 * t) - x ^ (1 + t)) / (1 + t)) (Set.Icc e1 e2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc e1 e2)
    · exact fun e he_mem => (hderiv e he_mem).continuousAt.continuousWithinAt
    · exact fun e he_mem => (hderiv e (interior_subset he_mem)).differentiableAt.differentiableWithinAt
    · intro e he_mem
      rw [(hderiv e (interior_subset he_mem)).deriv]
      exact hnonneg e (interior_subset he_mem)
  exact hmono ⟨le_rfl, he⟩ ⟨he, le_rfl⟩ he

theorem c0_ge {x C : ℝ} (hx : 0 < x) (hC : x ^ 2 - x ≤ C) :
    (x - 1) ^ 2 * (1 + 1 / x) ≤ C + 1 / x - 1 := by
  have e : (x - 1) ^ 2 * (1 + 1 / x) = x ^ 2 - x + 1 / x - 1 := by field_simp; ring
  linarith

theorem cR_ge_neg_quarter {e x : ℝ} (he : 0 ≤ e) (hx : 0 < x) :
    -(1 / 4 : ℝ) ≤ cR e x := by
  calc -(1 / 4 : ℝ) ≤ x ^ 2 - x := by nlinarith [sq_nonneg (x - 1 / 2)]
    _ = cR 0 x := cR_zero.symm
    _ ≤ cR e x := cR_mono le_rfl he hx

theorem sR_pow {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    sR (1 / (N : ℝ)) (r ^ N) = (N * r ^ (N - 1) + r ^ (2 * N)) / (N + 1) := by
  unfold sR
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (r ^ N) ^ (1 - 1 / (N : ℝ)) = r ^ (N - 1) := by
    rw [← rpow_natCast r N, ← rpow_mul hr.le]
    have : (N : ℝ) * (1 - 1 / (N : ℝ)) = ((N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN, Nat.cast_one]; field_simp
    rw [this, rpow_natCast]
  have h2 : (r ^ N) ^ 2 = r ^ (2 * N) := by rw [← pow_mul]; ring_nf
  rw [h1, h2]
  field_simp

theorem cR_pow {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    cR (1 / (N : ℝ)) (r ^ N) = N * ((r ^ (N + 1)) ^ 2 - r ^ (N + 1)) / (N + 1) := by
  unfold cR
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (r ^ N) ^ (1 + 1 / (N : ℝ)) = r ^ (N + 1) := by
    rw [← rpow_natCast r N, ← rpow_mul hr.le]
    have : (N : ℝ) * (1 + 1 / (N : ℝ)) = ((N + 1 : ℕ) : ℝ) := by push_cast; field_simp
    rw [this, rpow_natCast]
  have h2 : (r ^ N) ^ (2 + 2 * (1 / (N : ℝ))) = (r ^ (N + 1)) ^ 2 := by
    rw [← rpow_natCast r N, ← rpow_mul hr.le, ← rpow_natCast (r ^ (N + 1)) 2,
      ← rpow_natCast r (N + 1), ← rpow_mul hr.le]
    congr 1; push_cast; field_simp
  rw [h1, h2]
  field_simp

/-! ### 3. Exact partial derivatives of `G350` across all branches -/

theorem hasDerivAt_deficit_h {h a : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (fun t => deficit t a) (deficit_h h) h := by
  unfold deficit deficit_h A0 B0 C0 D0 M0 N0
  have hD : h + 1 / 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => 62 / 100 + 39 / 10 * t) (39 / 10) h := by
    simpa using ((hasDerivAt_id h).const_mul (39 / 10)).const_add (62 / 100)
  have h2 : HasDerivAt (fun t => 9 / 10 * t / (t + 1 / 2))
      (9 / 10 * (1 / 2) / (h + 1 / 2) ^ 2) h := by
    have := ((hasDerivAt_id h).const_mul (9 / 10)).div ((hasDerivAt_id h).add_const (1 / 2)) hD
    refine this.congr_deriv ?_; simp only [id]; field_simp; ring
  simpa using (h1.add h2).add_const (115 / 100 / (1 + 88 / 10000 * a))

theorem hasDerivAt_G350_y {v y : ℝ} (hv : v ≠ 0) (hy : 0 < y) :
    HasDerivAt (fun t => G350 v t) (Gy350 v y) y := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have e : (fun t => G350 v t) = fun t => (t - v) * (1 + v ^ 2 / 2) := by
      funext t; unfold G350; rw [ite_eq_left hneg.le]
    rw [e]; unfold Gy350; rw [ite_eq_left hneg.le]
    simpa using ((hasDerivAt_id y).sub_const v).mul_const (1 + v ^ 2 / 2)
  have hnv := not_le.2 hpos
  have f2 : ∀ t : ℝ, HasDerivAt (fun t => (t - v) - v / 2 * (t - v) ^ 2) (1 - v * (t - v)) t := by
    intro t
    have h1 := (hasDerivAt_id t).sub_const v
    refine (h1.sub ((h1.pow 2).const_mul (v / 2))).congr_deriv ?_
    simp; ring
  have f3 : ∀ t : ℝ, v ≤ t →
      HasDerivAt (fun t => (t - v) / (1 + v * (t - v) / deficit (t / v - 1) (v ^ 2)))
        (let h := t / v - 1
         let d := deficit h (v ^ 2)
         let tval := v * (t - v) / d
         let ty := v / d - tval * (deficit_h h / v) / d
         (1 - (t - v) / (1 + tval) * ty) / (1 + tval)) t := by
    intro t ht
    have hh : 0 ≤ t / v - 1 := by rw [sub_nonneg, one_le_div hpos]; exact ht
    have ha : 0 ≤ v ^ 2 := sq_nonneg v
    have hd_pos : 0 < deficit (t / v - 1) (v ^ 2) := deficit_pos hh ha
    have hsub : HasDerivAt (fun u => u - v) 1 t := (hasDerivAt_id t).sub_const v
    have h_of_t : HasDerivAt (fun u => u / v - 1) (1 / v) t :=
      ((hasDerivAt_id t).div_const v).sub_const 1
    have hd_of_t : HasDerivAt (fun u => deficit (u / v - 1) (v ^ 2))
        (deficit_h (t / v - 1) / v) t := by
      refine ((hasDerivAt_deficit_h hh).comp t h_of_t).congr_deriv ?_; ring
    have ht_of_t : HasDerivAt (fun u => v * (u - v) / deficit (u / v - 1) (v ^ 2))
        (v / deficit (t / v - 1) (v ^ 2) -
          v * (t - v) / deficit (t / v - 1) (v ^ 2) * (deficit_h (t / v - 1) / v) /
            deficit (t / v - 1) (v ^ 2)) t := by
      refine ((hsub.const_mul v).div hd_of_t hd_pos.ne').congr_deriv ?_
      have hdne : deficit (t / v - 1) (v ^ 2) ≠ 0 := hd_pos.ne'
      field_simp [hdne]
    have hden_pos : 0 < 1 + v * (t - v) / deficit (t / v - 1) (v ^ 2) := by
      have : 0 ≤ v * (t - v) := mul_nonneg hpos.le (sub_nonneg.2 ht)
      positivity
    refine (hsub.div (ht_of_t.const_add 1) hden_pos.ne').congr_deriv ?_
    dsimp only
    generalize deficit (t / v - 1) (v ^ 2) = D at hd_pos hden_pos ⊢
    generalize deficit_h (t / v - 1) = Dh
    have hDvt : D + v * (t - v) ≠ 0 := by
      have : 0 ≤ v * (t - v) := mul_nonneg hpos.le (sub_nonneg.2 ht); linarith
    field_simp [hd_pos.ne', hden_pos.ne', hDvt]
  have g2 : ∀ t, t ≤ v → G350 v t = (t - v) - v / 2 * (t - v) ^ 2 := by
    intro t ht; unfold G350; rw [ite_eq_right hnv, ite_eq_left ht]
  have g3 : ∀ t, v ≤ t →
      G350 v t = (t - v) / (1 + v * (t - v) / deficit (t / v - 1) (v ^ 2)) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · unfold G350; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    · subst h; rw [g2 v le_rfl]; simp
  rcases lt_trichotomy y v with h | h | h
  · have : Gy350 v y = 1 - v * (y - v) := by unfold Gy350; rw [ite_eq_right hnv, ite_eq_left h.le]
    rw [this]
    refine (f2 y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht using g2 t (le_of_lt ht)
  · subst h
    have e : Gy350 y y = 1 := by unfold Gy350; rw [ite_eq_right hnv, ite_eq_left le_rfl]; ring
    rw [e, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := y)]
    apply HasDerivWithinAt.union
    · have := (f2 y).hasDerivWithinAt (s := Set.Iic y)
      refine (this.congr (fun t ht => g2 t ht) (g2 y le_rfl)).congr_deriv ?_; ring
    · have := (f3 y le_rfl).hasDerivWithinAt (s := Set.Ici y)
      refine (this.congr (fun t ht => g3 t ht) (g3 y le_rfl)).congr_deriv ?_
      dsimp only; simp
  · have : Gy350 v y =
        (let h := y / v - 1
         let d := deficit h (v ^ 2)
         let tval := v * (y - v) / d
         let ty := v / d - tval * (deficit_h h / v) / d
         (1 - (y - v) / (1 + tval) * ty) / (1 + tval)) := by
      unfold Gy350; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    rw [this]
    refine (f3 y h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht using g3 t (le_of_lt ht)

theorem hasDerivAt_G350_v {v y : ℝ} (hv : v ≠ 0) (hy : 0 < y) :
    HasDerivAt (fun t => G350 t y) (Gv350 v y) v := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have f1 : HasDerivAt (fun t => (y - t) * (1 + t ^ 2 / 2)) (-(1 + v ^ 2 / 2) + (y - v) * v) v := by
      have := ((hasDerivAt_id v).const_sub y).mul ((((hasDerivAt_id v).pow 2).div_const 2).const_add 1)
      refine this.congr_deriv ?_; simp
    have : Gv350 v y = -(1 + v ^ 2 / 2) + (y - v) * v := by unfold Gv350; rw [ite_eq_left hneg.le]
    rw [this]
    refine f1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    unfold G350; rw [ite_eq_left (le_of_lt ht)]
  have hnv := not_le.2 hpos
  have f2 : ∀ t : ℝ, HasDerivAt (fun t => (y - t) - t / 2 * (y - t) ^ 2)
      (-1 - (y - t) ^ 2 / 2 + t * (y - t)) t := by
    intro t
    have h1 := (hasDerivAt_id t).const_sub y
    refine (h1.sub (((hasDerivAt_id t).div_const 2).mul (h1.pow 2))).congr_deriv ?_
    simp; ring
  have f3 : ∀ t : ℝ, 0 < t → t ≤ y →
      HasDerivAt (fun u => (y - u) / (1 + u * (y - u) / deficit (y / u - 1) (u ^ 2)))
        (let h := y / t - 1
         let a := t ^ 2
         let d := deficit h a
         let tval := t * (y - t) / d
         let dv := -deficit_h h * y / a + 2 * t * deficit_a a
         let tv := (y - 2 * t) / d - tval * dv / d
         (-1 - (y - t) / (1 + tval) * tv) / (1 + tval)) t := by
    intro t ht0 hty
    have hh : 0 ≤ y / t - 1 := by rw [sub_nonneg, one_le_div ht0]; exact hty
    have ha : 0 ≤ t ^ 2 := sq_nonneg t
    have hd_pos : 0 < deficit (y / t - 1) (t ^ 2) := deficit_pos hh ha
    have hsub : HasDerivAt (fun u => y - u) (-1) t := (hasDerivAt_id t).const_sub y
    have h_num : HasDerivAt (fun u => u * (y - u)) (y - 2 * t) t := by
      refine ((hasDerivAt_id t).mul hsub).congr_deriv ?_; simp only [id]; ring
    have h_of_t : HasDerivAt (fun u => y / u - 1) (-y / t ^ 2) t := by
      have := ((hasDerivAt_const t y).div (hasDerivAt_id t) ht0.ne').sub_const 1
      refine this.congr_deriv ?_; simp only [id]; field_simp; ring
    have a_of_t : HasDerivAt (fun u => u ^ 2) (2 * t) t := by
      exact ((hasDerivAt_id t).pow 2).congr_deriv (by simp)
    have hd_of_t : HasDerivAt (fun u => deficit (y / u - 1) (u ^ 2))
        (-deficit_h (y / t - 1) * y / t ^ 2 + 2 * t * deficit_a (t ^ 2)) t := by
      unfold deficit deficit_h deficit_a A0 B0 C0 D0 M0 N0
      have hD1 : y / t - 1 + 1 / 2 ≠ 0 := by linarith
      have hD2 : 1 + 88 / 10000 * t ^ 2 ≠ 0 := by linarith
      have hp1 : HasDerivAt (fun u => 62 / 100 + 39 / 10 * (y / u - 1))
          (39 / 10 * (-y / t ^ 2)) t := by
        simpa using (h_of_t.const_mul (39 / 10)).const_add (62 / 100)
      have hp2 : HasDerivAt (fun u => 9 / 10 * (y / u - 1) / (y / u - 1 + 1 / 2))
          (9 / 10 * (1 / 2) / (y / t - 1 + 1 / 2) ^ 2 * (-y / t ^ 2)) t := by
        have := (h_of_t.const_mul (9 / 10)).div (h_of_t.add_const (1 / 2)) hD1
        refine this.congr_deriv ?_; field_simp; ring
      have hp3 : HasDerivAt (fun u => 115 / 100 / (1 + 88 / 10000 * u ^ 2))
          (-(115 / 100 * (88 / 10000)) / (1 + 88 / 10000 * t ^ 2) ^ 2 * (2 * t)) t := by
        have := (hasDerivAt_const t (115 / 100 : ℝ)).div
          ((a_of_t.const_mul (88 / 10000)).const_add 1) hD2
        refine this.congr_deriv ?_; field_simp; ring
      refine ((hp1.add hp2).add hp3).congr_deriv ?_; ring
    have ht_of_t : HasDerivAt (fun u => u * (y - u) / deficit (y / u - 1) (u ^ 2))
        ((y - 2 * t) / deficit (y / t - 1) (t ^ 2) -
          t * (y - t) / deficit (y / t - 1) (t ^ 2) *
            (-deficit_h (y / t - 1) * y / t ^ 2 + 2 * t * deficit_a (t ^ 2)) /
            deficit (y / t - 1) (t ^ 2)) t := by
      refine (h_num.div hd_of_t hd_pos.ne').congr_deriv ?_
      have hdne : deficit (y / t - 1) (t ^ 2) ≠ 0 := hd_pos.ne'
      field_simp [hdne]
    have hden_pos : 0 < 1 + t * (y - t) / deficit (y / t - 1) (t ^ 2) := by
      have : 0 ≤ t * (y - t) := mul_nonneg ht0.le (sub_nonneg.2 hty)
      positivity
    refine (hsub.div (ht_of_t.const_add 1) hden_pos.ne').congr_deriv ?_
    dsimp only
    generalize deficit (y / t - 1) (t ^ 2) = D at hd_pos hden_pos ⊢
    generalize deficit_h (y / t - 1) = Dh
    generalize deficit_a (t ^ 2) = Da
    have hDyt : D + t * (y - t) ≠ 0 := by
      have : 0 ≤ t * (y - t) := mul_nonneg ht0.le (sub_nonneg.2 hty); linarith
    field_simp [hd_pos.ne', hden_pos.ne', ht0.ne', hDyt]
  have g2 : ∀ t, 0 < t → y ≤ t → G350 t y = (y - t) - t / 2 * (y - t) ^ 2 := by
    intro t h0 ht; unfold G350; rw [ite_eq_right (not_le.2 h0), ite_eq_left ht]
  have g3 : ∀ t, 0 < t → t ≤ y →
      G350 t y = (y - t) / (1 + t * (y - t) / deficit (y / t - 1) (t ^ 2)) := by
    intro t h0 ht
    rcases ht.lt_or_eq with h | h
    · unfold G350; rw [ite_eq_right (not_le.2 h0), ite_eq_right (not_le.2 h)]
    · subst h; rw [g2 t h0 le_rfl]; simp
  rcases lt_trichotomy v y with h | h | h
  · have : Gv350 v y =
        (let h := y / v - 1
         let a := v ^ 2
         let d := deficit h a
         let tval := v * (y - v) / d
         let dv := -deficit_h h * y / a + 2 * v * deficit_a a
         let tv := (y - 2 * v) / d - tval * dv / d
         (-1 - (y - v) / (1 + tval) * tv) / (1 + tval)) := by
      unfold Gv350; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    rw [this]
    refine (f3 v hpos h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpos h] with t ht using g3 t ht.1 ht.2.le
  · subst h
    have e : Gv350 v v = -1 := by unfold Gv350; rw [ite_eq_right hnv, ite_eq_left le_rfl]; ring
    have hu : Set.Ioc 0 v ∪ Set.Ici v = Set.Ioi 0 := Set.Ioc_union_Ici_eq_Ioi hpos
    rw [e]
    refine HasDerivWithinAt.hasDerivAt (s := Set.Ioi 0) ?_ (Ioi_mem_nhds hpos)
    rw [← hu]
    apply HasDerivWithinAt.union
    · have := (f3 v hpos le_rfl).hasDerivWithinAt (s := Set.Ioc 0 v)
      refine (this.congr (fun t ht => g3 t ht.1 ht.2) (g3 v hpos le_rfl)).congr_deriv ?_
      dsimp only; simp
    · have := (f2 v).hasDerivWithinAt (s := Set.Ici v)
      refine (this.congr (fun t ht => g2 t (hpos.trans_le ht) ht) (g2 v hpos le_rfl)).congr_deriv ?_
      ring
  · have : Gv350 v y = -1 - (y - v) ^ 2 / 2 + v * (y - v) := by
      unfold Gv350; rw [ite_eq_right hnv, ite_eq_left h.le]
    rw [this]
    refine (f2 v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht using g2 t (hy.trans ht) (le_of_lt ht)

/-! ### 4. Exact algebraic identities `Gy * (1 + T)² = 1 + κ T` and `𝓕 (1 + T)² = P` -/

theorem Gy350_identity {v y : ℝ} (hv : 0 < v) (hyv : v < y) :
    let h := y / v - 1
    let a := v ^ 2
    let t := v * (y - v) / deficit h a
    Gy350 v y * (1 + t) ^ 2 = 1 + kap350 h a * t := by
  dsimp only
  have hnv : ¬ v ≤ 0 := not_le.2 hv
  have hny : ¬ y ≤ v := not_le.2 hyv
  unfold Gy350 kap350
  rw [ite_eq_right hnv, ite_eq_right hny]
  dsimp only
  have hh : 0 < y / v - 1 := by rw [sub_pos, one_lt_div hv]; exact hyv
  have hd : 0 < deficit (y / v - 1) (v ^ 2) := deficit_pos hh.le (sq_nonneg v)
  have ht_pos : 0 < v * (y - v) / deficit (y / v - 1) (v ^ 2) := by
    have : 0 < y - v := sub_pos.2 hyv; positivity
  have h1t : 0 < 1 + v * (y - v) / deficit (y / v - 1) (v ^ 2) := by linarith
  generalize deficit (y / v - 1) (v ^ 2) = D at hd ht_pos h1t ⊢
  generalize deficit_h (y / v - 1) = Dh
  have hDvy : D + v * (y - v) ≠ 0 := by
    have : 0 < v * (y - v) := mul_pos hv (sub_pos.2 hyv); linarith
  field_simp [hd.ne', h1t.ne', hv.ne', hDvy]
  ring

theorem case_high350 {e v y x : ℝ} (hx : 0 < x) (hv : 0 < v) (hyv : v < y) :
    let h := y / v - 1
    let a := v ^ 2
    let t := v * (y - v) / deficit h a
    FF350 e v y x * (1 + t) ^ 2 = PP350 x (sR e x) (cR e x) h a t := by
  dsimp only
  have hnv : ¬ v ≤ 0 := not_le.2 hv
  have hny : ¬ y ≤ v := not_le.2 hyv
  unfold FF350 G350 Gv350 Gy350 PP350 kap350
  rw [ite_eq_right hnv, ite_eq_right hny, ite_eq_right hnv, ite_eq_right hny,
    ite_eq_right hnv, ite_eq_right hny]
  dsimp only
  have hh : 0 < y / v - 1 := by rw [sub_pos, one_lt_div hv]; exact hyv
  have hd : 0 < deficit (y / v - 1) (v ^ 2) := deficit_pos hh.le (sq_nonneg v)
  have ht_pos : 0 < v * (y - v) / deficit (y / v - 1) (v ^ 2) := by
    have : 0 < y - v := sub_pos.2 hyv; positivity
  have h1t : 0 < 1 + v * (y - v) / deficit (y / v - 1) (v ^ 2) := by linarith
  generalize deficit (y / v - 1) (v ^ 2) = D at hd ht_pos h1t ⊢
  generalize deficit_h (y / v - 1) = Dh
  generalize deficit_a (v ^ 2) = Da
  generalize sR e x = s
  generalize cR e x = C
  have hDvy : D + v * (y - v) ≠ 0 := by
    have : 0 < v * (y - v) := mul_pos hv (sub_pos.2 hyv); linarith
  field_simp [hd.ne', h1t.ne', hv.ne', hx.ne', (sub_pos.2 hyv).ne', hDvy]
  ring

/-! ### 5. The 12 polynomial/rational constants of `check_kyle_uniqueness_350.py` -/

theorem const_c1 {h : ℝ} (hh : 20 ≤ h) :
    0 < 156 / 10 * h * (1 + h) - (39 / 10 * h + 267 / 100 + 3 / 100) ^ 2 := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c2 {h : ℝ} (hh : 20 ≤ h) :
    0 < 312 / 10 * h * (1 + h) + 4 * (39 / 10 * h + 62 / 100) * (1 + h) - 4
      - 2 * (39 / 10 * h + 267 / 100 + 2 * h + 1) * (39 / 10 * h + 267 / 100 + 3 / 100) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c3 {h : ℝ} (hh : 20 ≤ h) :
    0 < 156 / 10 * h * (1 + h) + 8 * (39 / 10 * h + 62 / 100) * (1 + h) - 12
      - (39 / 10 * h + 267 / 100 + 2 * h + 1) ^ 2
      - 2 * (39 / 10 * h + 267 / 100 + 3 / 100) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c4 {h : ℝ} (hh : 20 ≤ h) :
    0 < 7 * (39 / 10 * h + 62 / 100) * (1 + h)
      - 3 * (12 + 2 * (39 / 10 * h + 267 / 100 + 2 * h + 1)) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c5 {h : ℝ} (hh : 20 ≤ h) :
    0 < 4 * (39 / 10 * h + 62 / 100) * (1 + h) - 12
      - 2 * (39 / 10 * h + 267 / 100 + 2 * h + 1) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c6 {h : ℝ} (hh : 20 ≤ h) :
    0 < (39 / 10 * h + 62 / 100) * (1 + h) - 6 * (39 / 10 * h + 62 / 100 + 28 / 100) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c7 {h : ℝ} (hh : 20 ≤ h) :
    0 < (39 / 10 * h + 62 / 100) * (1 + h) / 4
      - (39 / 10 * h + 267 / 100 + 2 * h + 1) - 1 := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c8 {h : ℝ} (hh : 20 ≤ h) :
    0 < 23 / 100 * (39 / 10 * h + 62 / 100) * (1 + h)
      - 3 * (39 / 10 * h + 267 / 100 + 2 * h + 1 + 1) := by
  nlinarith [sq_nonneg (h - 20)]

theorem const_c9 : (1464 / 1000 : ℝ) ≤ 62 / 100 + 115 / 100 / (1 + 88 / 10000 * 41) := by
  norm_num

theorem const_c10 : (57 / 10 : ℝ) / (1464 / 1000) ≤ 39 / 10 := by norm_num

theorem const_c11 :
    (199 / 100 : ℝ) ≤ 3 / (351 / 350) - 1 ∧
    (55 / 10 : ℝ) ^ 2 ≤ 4 * (39 / 10) * (199 / 100) := by
  constructor <;> norm_num

theorem const_c12 : (36 * 21 : ℝ) < 56 / 10 * ((3 : ℝ) ^ 350 - 2) := by
  have h : (729 : ℝ) ≤ (3 : ℝ) ^ 350 := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : 6 ≤ 350)
    have h6 : (3 : ℝ) ^ 6 = 729 := by norm_num
    rwa [h6] at hpow
  have h7 : (727 : ℝ) ≤ (3 : ℝ) ^ 350 - 2 := by
    have : (727 : ℝ) = 729 - 2 := by norm_num
    rw [this]
    exact sub_le_sub_right h 2
  have h8 : (56 / 10 : ℝ) * 727 ≤ (56 / 10 : ℝ) * ((3 : ℝ) ^ 350 - 2) :=
    mul_le_mul_of_nonneg_left h7 (by norm_num)
  have h9 : (36 * 21 : ℝ) < (56 / 10 : ℝ) * 727 := by norm_num
  exact lt_of_lt_of_le h9 h8

/-! ### 6. Hand-case regions outside the compact box -/

theorem case_neg350 {x s C v y : ℝ} (hx : 0 < x) (hs : x ≤ s) (hC : x ^ 2 - x ≤ C)
    (hv : v < 0) (hy : 0 < y) :
    0 < y ^ 2 * s - v * y * x + C + (-(1 + v ^ 2 / 2) + (y - v) * v)
      + (1 + v ^ 2 / 2) / x - v * ((y - v) * (1 + v ^ 2 / 2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = -w := ⟨-v, by ring⟩
  have hw : 0 < w := by linarith
  have h0 := c0_ge hx hC
  have e : y ^ 2 * s - (-w) * y * x + C + (-(1 + (-w) ^ 2 / 2) + (y - (-w)) * (-w))
      + (1 + (-w) ^ 2 / 2) / x - (-w) * ((y - (-w)) * (1 + (-w) ^ 2 / 2))
      = y ^ 2 * s + w * y * x + (C + 1 / x - 1) + w ^ 2 / 2 * (1 / x - 1)
        + w ^ 4 / 2 + w ^ 3 * y / 2 := by field_simp; ring
  rw [e]
  have hs_pos : 0 < s := by linarith
  have a1 : 0 < y ^ 2 * s := by positivity
  have a2 : 0 < w * y * x := by positivity
  have a3 : 0 < w ^ 3 * y := by positivity
  have key : 0 ≤ (x - 1) ^ 2 * (1 + 1 / x) + w ^ 2 / 2 * (1 / x - 1) + w ^ 4 / 2 := by
    have : (x - 1) ^ 2 * (1 + 1 / x) + w ^ 2 / 2 * (1 / x - 1) + w ^ 4 / 2
        = ((x - 1) ^ 2 * (x + 1) - w ^ 2 / 2 * (x - 1) + w ^ 4 / 2 * x) / x := by field_simp; ring
    rw [this]
    apply div_nonneg _ hx.le
    nlinarith [sq_nonneg (w ^ 2 - (x - 1)), sq_nonneg (w ^ 2), sq_nonneg (x - 1),
      mul_nonneg hx.le (sq_nonneg (x - 1)), mul_nonneg hx.le (sq_nonneg (w ^ 2 - (x - 1) / 2)),
      mul_nonneg hx.le (sq_nonneg (w ^ 2)), sq_nonneg (w ^ 2 / 2 - (x - 1))]
  linarith

theorem case_low350 {x s C v y : ℝ} (hx : 0 < x) (hs : x ≤ s) (hC : x ^ 2 - x ≤ C)
    (hy : 0 < y) (hyv : y ≤ v) :
    0 ≤ y ^ 2 * s - v * y * x + C + (-1 - (y - v) ^ 2 / 2 + v * (y - v))
      + (1 - v * (y - v)) / x - v * ((y - v) - v / 2 * (y - v) ^ 2) ∧
    (y ^ 2 * s - v * y * x + C + (-1 - (y - v) ^ 2 / 2 + v * (y - v))
      + (1 - v * (y - v)) / x - v * ((y - v) - v / 2 * (y - v) ^ 2) = 0 → y = v ∧ x = 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, y = v - d := ⟨v - y, by ring⟩
  have hd : 0 ≤ d := by linarith
  have hv : 0 < v := by linarith
  have h0 := c0_ge hx hC
  have hq : (v - d) ^ 2 * x ≤ (v - d) ^ 2 * s := by gcongr
  set Z := (v - d) ^ 2 * s - v * (v - d) * x + C + (-1 - (v - d - v) ^ 2 / 2 + v * (v - d - v))
      + (1 - v * (v - d - v)) / x - v * ((v - d - v) - v / 2 * (v - d - v) ^ 2) with hZ
  have low : (x - 1) ^ 2 * (1 + 1 / x) - v * d * (x - 1) * (1 + 1 / x)
      + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2) ≤ Z := by
    have : Z = (v - d) ^ 2 * s - (v - d) ^ 2 * x + (C + 1 / x - 1)
        - v * d * (x - 1) * (1 + 1 / x) + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2) := by
      rw [hZ]; field_simp; ring
    linarith
  have hi : 0 < 1 / x := by positivity
  have low2 : 0 ≤ Z ∧ ((x ≠ 1 ∨ d ≠ 0) → 0 < Z) := by
    rcases le_or_gt 1 x with g | g
    · have hi1 : 1 / x ≤ 1 := by rw [div_le_one hx]; exact g
      have e : (x - 1) ^ 2 * (1 + 1 / x) - v * d * (x - 1) * (1 + 1 / x)
          + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2)
          = (1 + 1 / x) * (x - 1 - v * d / 2) ^ 2 + d ^ 2 * (x - 1 / 2)
            + d ^ 2 * (v ^ 2 / 4 * (1 - 1 / x)) := by ring
      have b1 : 0 ≤ (1 + 1 / x) * (x - 1 - v * d / 2) ^ 2 := by positivity
      have b2 : 0 ≤ d ^ 2 * (v ^ 2 / 4 * (1 - 1 / x)) := by
        have := sub_nonneg.2 hi1; positivity
      have b3 : d ^ 2 * (1 / 2) ≤ d ^ 2 * (x - 1 / 2) := by gcongr; linarith
      refine ⟨by nlinarith [sq_nonneg d], fun hne => ?_⟩
      by_cases hd0 : d = 0
      · have hx1 : x ≠ 1 := hne.resolve_right (not_not.2 hd0)
        have : 0 < (x - 1) ^ 2 * (1 + 1 / x) := by
          have := sub_ne_zero.2 hx1; positivity
        rw [hd0] at low; linarith
      · have : 0 < d ^ 2 := by positivity
        linarith
    · have hi1 : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
      have vd : d ^ 2 ≤ v * d := by nlinarith
      have b1 : 2 * (1 - x) ^ 2 ≤ (x - 1) ^ 2 * (1 + 1 / x) := by nlinarith [sq_nonneg (x - 1)]
      have b2 : 2 * d ^ 2 * (1 - x) ≤ v * d * (1 - x) * (1 + 1 / x) := by
        have : d ^ 2 * (1 - x) ≤ v * d * (1 - x) := by gcongr
        have h' : 0 ≤ v * d * (1 - x) := le_trans (by have := sub_nonneg.2 g.le; positivity) this
        nlinarith
      have b3 : 0 ≤ d ^ 2 * (v ^ 2 / 2) := by positivity
      have : 2 * (1 - x) ^ 2 + d ^ 2 / 2 ≤ Z := by
        nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 g.le)]
      have h1 : 0 < (1 - x) ^ 2 := by have := sub_pos.2 g; positivity
      exact ⟨by nlinarith [sq_nonneg d], fun _ => by nlinarith [sq_nonneg d]⟩
  refine ⟨low2.1, fun hz => ?_⟩
  by_contra hne
  have : x ≠ 1 ∨ d ≠ 0 := by
    by_contra hc; push Not at hc
    exact hne ⟨by rw [hc.2]; ring, hc.1⟩
  exact absurd hz (low2.2 this).ne'

/-- Hand case: `x ≥ 1` (for any `s ≥ x`, `C ≥ x² - x`, `h > 0`, `a > 0`, `T = a h / D`). -/
theorem reg_x_ge_1 {x s C h a : ℝ} (hx : 1 ≤ x) (hs : x ≤ s) (hC : x ^ 2 - x ≤ C)
    (hh : 0 < h) (ha : 0 < a) :
    0 < PP350 x s C h a (a * h / deficit h a) := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < deficit h a := deficit_pos hh.le ha.le
  set d := deficit h a with hd_def
  set kap := kap350 h a with hkap_def
  set T := a * h / d with hT_def
  have hT : 0 < T := by positivity
  have hkap0 : 0 ≤ kap := kap350_nonneg hh.le ha.le
  have hkap1 : kap < 1 := kap350_lt_one hh.le ha.le
  have hal_ge : d * (1 + h) * x ≤ d * (1 + h) * ((1 + h) * s - x) / h := by
    rw [le_div_iff₀ hh]
    have hws : x * h ≤ (1 + h) * s - x := by nlinarith only [hs, hh]
    have hdw : 0 ≤ d * (1 + h) := mul_nonneg hd.le (by linarith only [hh])
    have := mul_le_mul_of_nonneg_left hws hdw
    linarith only [this]
  have hC0 : 0 ≤ C := by nlinarith only [hx, hC]
  have hc0 : 0 ≤ C + 1 / x - 1 := by
    have hcg := c0_ge hx0 hC
    have : 0 ≤ (x - 1) ^ 2 * (1 + 1 / x) := by positivity
    linarith only [hcg, this]
  have hd_lo := deficit_lo hh.le ha.le
  have hh_dh := h_mul_deficit_h_le hh.le
  have hmda := minus_deficit_a_lt ha.le
  have hd_gt_kap : kap < d := by
    rw [hkap_def, kap350, div_lt_iff₀ hd]
    nlinarith [sq_nonneg h]
  have h_inv_x : kap / x ≤ kap := div_le_self hkap0 hx
  have hlow : (d - 1 - kap) * h * T + (d * (1 + 2 * h) - 2 * (-deficit_a a)) * T ^ 2
      ≤ PP350 x s C h a T := by
    unfold PP350
    rw [← hd_def, ← hkap_def]
    have h1 : d * (1 + h) * x * T ≤ d * (1 + h) * ((1 + h) * s - x) / h * T :=
      mul_le_mul_of_nonneg_right hal_ge hT.le
    have h2 : 2 * (d * (1 + h) * x) * T ^ 2
        ≤ 2 * (d * (1 + h) * ((1 + h) * s - x) / h) * T ^ 2 := by gcongr
    have h3 : 0 ≤ d * (1 + h) * ((1 + h) * s - x) / h * T ^ 3 := by
      have : 0 ≤ d * (1 + h) * ((1 + h) * s - x) / h := le_trans (by positivity) hal_ge
      positivity
    have hux : 0 ≤ (x - 1) * (d * (1 + h) - kap / x) := by
      have : kap / x ≤ d := le_trans h_inv_x hd_gt_kap.le
      have : kap / x ≤ d * (1 + h) := by nlinarith only [this, hd, hh]
      exact mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 this)
    have hux2 : 0 ≤ (x - 1) * (2 * d * (1 + h)) := by positivity
    have h_c1 : (d - 1 - kap) * h + (x - 1) * (d * (1 + h) - kap / x)
        = d * (1 + h) * x - d - h - kap * (1 + h) + kap / x := by
      field_simp; ring
    have h_c2 : d * (1 + 2 * h) + (x - 1) * (2 * d * (1 + h))
        = 2 * d * (1 + h) * x - d := by ring
    nlinarith [mul_nonneg hux hT.le, mul_nonneg hux2 (sq_nonneg T),
      mul_nonneg hC0 hT.le, mul_nonneg hC0 (sq_nonneg T)]
  refine lt_of_lt_of_le ?_ hlow
  rcases le_or_gt a 41 with ha41 | ha41
  · have hd_ge : 39 / 10 * h + 1464 / 1000 ≤ d := by
      rw [hd_def]; unfold deficit A0 B0 C0 D0 M0 N0
      have h1 : 0 ≤ 9 / 10 * h / (h + 1 / 2) := by positivity
      have h2 : 115 / 100 / (1 + 88 / 10000 * 41) ≤ 115 / 100 / (1 + 88 / 10000 * a) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have hc9 := const_c9
      linarith
    have hpos1 : 0 < d - 1 - kap := by
      rw [hkap_def, kap350]
      have : h * deficit_h h < d * (d - 1) := by nlinarith [sq_nonneg h]
      rw [sub_pos, div_lt_iff₀ hd]; linarith
    have hpos2 : 0 < d * (1 + 2 * h) - 2 * (-deficit_a a) := by nlinarith
    positivity
  · have e : (d - 1 - kap) * h * T + (d * (1 + 2 * h) - 2 * (-deficit_a a)) * T ^ 2
        = h * T * ((d - 1 - kap) + (d * (1 + 2 * h) - 2 * (-deficit_a a)) * (a / d)) := by
      rw [hT_def]; field_simp
    rw [e]
    apply mul_pos (mul_pos hh hT)
    have h1 : d / 2 < d * (1 + 2 * h) - 2 * (-deficit_a a) := by nlinarith
    have h2 : a / 2 < (d * (1 + 2 * h) - 2 * (-deficit_a a)) * (a / d) := by
      have := mul_lt_mul_of_pos_right h1 (div_pos ha hd)
      have : d / 2 * (a / d) = a / 2 := by field_simp
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- Hand case: `h ≥ 20` (for `0 < x < 1`, `s ≥ x`, `C ≥ x² - x`, `a > 0`, `T > 0`). -/
theorem reg_h_ge_20 {x s C h a T : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : x ≤ s)
    (hC : x ^ 2 - x ≤ C) (hh : 20 ≤ h) (ha : 0 < a) (hT : 0 < T) :
    0 < PP350 x s C h a T := by
  have hh0 : 0 < h := by linarith
  set w := 1 + h with hw_def
  set d := deficit h a with hd_def
  set kap := kap350 h a with hkap_def
  set lo := 39 / 10 * h + 62 / 100 with hlo_def
  set hi := 39 / 10 * h + 267 / 100 with hhi_def
  set lam := hi + 2 * h + 1 with hlam_def
  set dp := hi + 3 / 100 with hdp_def
  have hd_pos : 0 < d := deficit_pos hh0.le ha.le
  have hd_lo : lo < d := deficit_lo hh0.le ha.le
  have hd_hi : d < hi := deficit_hi hh0.le ha.le
  have hkap0 : 0 ≤ kap := kap350_nonneg hh0.le ha.le
  have hkap1 : kap < 1 := kap350_lt_one hh0.le ha.le
  have hkap_lo : 39 / 10 * h / d ≤ kap := kap350_lo hh0.le ha.le
  have hmda : -deficit_a a < 15 / 1000 := minus_deficit_a_lt ha.le
  have hw_pos : 0 < w := by linarith
  have hal_ge : d * w * x ≤ d * w * (w * s - x) / h := by
    rw [le_div_iff₀ hh0]
    have hws : x * h ≤ w * s - x := by rw [hw_def]; nlinarith
    nlinarith [mul_nonneg hd_pos.le hw_pos.le]
  have hlam_ge : d + h + kap * w ≤ lam := by
    have : kap * w ≤ w := by nlinarith
    linarith
  have hdp_ge : d + 2 * (-deficit_a a) ≤ dp := by linarith
  rcases le_or_gt (1 / 2 : ℝ) x with hxh | hxh
  · have hc0 : 0 < C + 1 / x - 1 := by
      have := c0_ge hx0 hC
      have : 0 < (x - 1) ^ 2 * (1 + 1 / x) := by have := sub_ne_zero.2 hx1.ne; positivity
      linarith
    have hC_ge : -(1 / 4 : ℝ) ≤ C := le_trans (by nlinarith [sq_nonneg (x - 1 / 2)]) hC
    have hc7 : 0 < lo * w / 4 - lam - 1 := by
      rw [hlo_def, hw_def, hlam_def, hhi_def]; exact const_c7 hh
    have hal_low : lo * w / 2 ≤ d * w * (w * s - x) / h := by
      have h1 : lo * w / 2 ≤ d * w * x := by
        have hlo_d : lo * w ≤ d * w := mul_le_mul_of_nonneg_right hd_lo.le hw_pos.le
        have hlo_pos : 0 ≤ lo * w := by positivity
        nlinarith
      exact h1.trans hal_ge
    have hc1 : 0 ≤ d * w * (w * s - x) / h + 2 * C - d - h - kap * w + kap / x := by
      have hkx : 0 ≤ kap / x := div_nonneg hkap0 hx0.le
      have hlo_w_nn : 0 ≤ lo * w := by positivity
      linarith only [hal_low, hC_ge, hlam_ge, hc7, hkx, hlo_w_nn]
    have hc2 : 0 ≤ 2 * (d * w * (w * s - x) / h) + C - d - 2 * (-deficit_a a) := by
      have hlo_w_nn : 0 ≤ lo * w := by positivity
      linarith only [hal_low, hC_ge, hdp_ge, hc7, hlo_w_nn, hlo_def, hdp_def, hlam_def, hh]
    have hc3 : 0 ≤ d * w * (w * s - x) / h := by linarith only [hal_low, mul_pos (by linarith : 0 < lo) hw_pos]
    unfold PP350
    rw [← hw_def, ← hd_def, ← hkap_def]
    nlinarith only [hc0, hc1, hc2, hc3, hT, sq_nonneg T, pow_nonneg hT.le 3,
      mul_nonneg hc1 hT.le, mul_nonneg hc2 (sq_nonneg T), mul_nonneg hc3 (pow_nonneg hT.le 3)]
  · have hCx : -x ≤ C := le_trans (by nlinarith [sq_nonneg x]) hC
    set u := 1 / x with hu_def
    have hu2 : 2 < u := by rw [hu_def, lt_div_iff₀ hx0]; linarith
    have hlam_pos : 0 < lam := by linarith
    rcases le_or_gt T (1 / (4 * lam)) with hTs | hTb
    · have hc0 : 1 / 2 < 1 / x - 1 - x := by linarith only [hu2, hxh]
      have hlamT : (lam + 2 * x) * T ≤ 1 / 3 := by
        have h1 : lam + 2 * x ≤ 4 / 3 * lam := by linarith only [hlam_def, hhi_def, hh, hxh, hx1]
        have h2 : (lam + 2 * x) * T ≤ (4 / 3 * lam) * (1 / (4 * lam)) :=
          mul_le_mul h1 hTs hT.le (by positivity)
        have h3 : (4 / 3 * lam) * (1 / (4 * lam)) = 1 / 3 := by field_simp
        linarith only [h2, h3]
      have hdpT : (dp + x) * T ^ 2 ≤ 1 / 16 := by
        have h1 : dp + x ≤ lam := by linarith only [hdp_def, hlam_def, hhi_def, hh, hx1]
        have h2 : T ≤ 1 / 4 := by
          have hlam1 : 1 ≤ lam := by linarith only [hlam_def, hhi_def, hh]
          calc T ≤ 1 / (4 * lam) := hTs
            _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlam1]
        have h4 : lam * T ^ 2 ≤ 1 / 16 := by
          have hsq : T ^ 2 ≤ (1 / (4 * lam)) * (1 / 4) := by
            have := mul_le_mul hTs h2 hT.le (by positivity)
            simpa [sq] using this
          calc lam * T ^ 2 ≤ lam * ((1 / (4 * lam)) * (1 / 4)) :=
                mul_le_mul_of_nonneg_left hsq hlam_pos.le
            _ = 1 / 16 := by field_simp; ring
        have hdp_sq : (dp + x) * T ^ 2 ≤ lam * T ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg T)
        linarith only [hdp_sq, h4]
      have hlow : 1 / x - 1 - x - (lam + 2 * x) * T - (dp + x) * T ^ 2 ≤ PP350 x s C h a T := by
        unfold PP350
        rw [← hw_def, ← hd_def, ← hkap_def]
        have ha_nn : 0 ≤ d * w * (w * s - x) / h := le_trans (by positivity) hal_ge
        have hk_nn : 0 ≤ kap / x := div_nonneg hkap0 hx0.le
        have ht1 : -(lam + 2 * x) * T ≤ (d * w * (w * s - x) / h + 2 * C - d - h - kap * w + kap / x) * T :=
          mul_le_mul_of_nonneg_right (by linarith only [hCx, hlam_ge, ha_nn, hk_nn]) hT.le
        have ht2 : -(dp + x) * T ^ 2 ≤ (2 * (d * w * (w * s - x) / h) + C - d - 2 * (-deficit_a a)) * T ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hCx, hdp_ge, ha_nn]) (sq_nonneg T)
        have ht3 : 0 ≤ d * w * (w * s - x) / h * T ^ 3 := mul_nonneg ha_nn (pow_nonneg hT.le 3)
        linarith only [hCx, ht1, ht2, ht3]
      linarith only [hc0, hlamT, hdpT, hlow]
    · set A := 1 + kap * T
      set B := 1 + lam * T + dp * T ^ 2
      set Cc := (d * w * T - 1) * (1 + T) ^ 2
      have hA_pos : 0 < A := by positivity
      have hlow : u * A - B + x * Cc ≤ PP350 x s C h a T := by
        unfold PP350
        rw [← hw_def, ← hd_def, ← hkap_def]
        have h1 : d * w * x * T ≤ d * w * (w * s - x) / h * T :=
          mul_le_mul_of_nonneg_right hal_ge hT.le
        have h2 : 2 * (d * w * x) * T ^ 2 ≤ 2 * (d * w * (w * s - x) / h) * T ^ 2 := by gcongr
        have h3 : d * w * x * T ^ 3 ≤ d * w * (w * s - x) / h * T ^ 3 := by gcongr
        have heq : u * A - B + x * Cc
            = (-x + 1 / x - 1)
              + (d * w * x - 2 * x - lam + kap / x) * T
              + (2 * d * w * x - x - dp) * T ^ 2
              + d * w * x * T ^ 3 := by
          rw [hu_def]; dsimp only [A, B, Cc]; field_simp; ring
        rw [heq]
        have ht1 : (d * w * x - 2 * x - lam + kap / x) * T
            ≤ (d * w * (w * s - x) / h + 2 * C - d - h - kap * w + kap / x) * T :=
          mul_le_mul_of_nonneg_right (by linarith only [hal_ge, hCx, hlam_ge]) hT.le
        have ht2 : (2 * d * w * x - x - dp) * T ^ 2
            ≤ (2 * (d * w * (w * s - x) / h) + C - d - 2 * (-deficit_a a)) * T ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hal_ge, hCx, hdp_ge]) (sq_nonneg T)
        linarith only [hCx, ht1, ht2, h3]
      refine lt_of_lt_of_le ?_ hlow
      have hux : u * x = 1 := by rw [hu_def]; field_simp
      have hAC : (lo * w * T + 39 / 10 * h * w * T ^ 2 - 1 - T) * (1 + T) ^ 2 ≤ A * Cc := by
        have h1 : lo * w * T ≤ d * w * T := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo.le hw_pos.le) hT.le
        have h2 : 39 / 10 * h * w * T ^ 2 ≤ (kap * T) * (d * w * T) := by
          have hkdh : 39 / 10 * h ≤ kap * d := by
            have := mul_le_mul_of_nonneg_right hkap_lo hd_pos.le
            rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
          calc 39 / 10 * h * w * T ^ 2
              ≤ (kap * d) * w * T ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkdh hw_pos.le) (sq_nonneg T)
            _ = (kap * T) * (d * w * T) := by ring
        have h3 : kap * T ≤ T := by nlinarith only [hkap1, hT]
        have : lo * w * T + 39 / 10 * h * w * T ^ 2 - 1 - T ≤ A * (d * w * T - 1) := by
          dsimp only [A]; linarith only [h1, h2, h3]
        calc (lo * w * T + 39 / 10 * h * w * T ^ 2 - 1 - T) * (1 + T) ^ 2
            ≤ A * (d * w * T - 1) * (1 + T) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = A * Cc := by dsimp only [Cc]; ring
      have hc1 : 0 < 156 / 10 * h * w - dp ^ 2 := by
        rw [hw_def, hdp_def, hhi_def]; exact const_c1 hh
      have hc2 : 0 < 312 / 10 * h * w + 4 * lo * w - 4 - 2 * lam * dp := by
        rw [hlo_def, hw_def, hlam_def, hdp_def, hhi_def]; exact const_c2 hh
      have hc3 : 0 < 156 / 10 * h * w + 8 * lo * w - 12 - lam ^ 2 - 2 * dp := by
        rw [hlo_def, hw_def, hlam_def, hdp_def, hhi_def]; exact const_c3 hh
      have hc5 : 0 < 4 * lo * w - 12 - 2 * lam := by
        rw [hlo_def, hw_def, hlam_def, hhi_def]; exact const_c5 hh
      have hdisc_pos : 0 < 4 * A * Cc - B ^ 2 := by
        have heq : 4 * ((lo * w * T + 39 / 10 * h * w * T ^ 2 - 1 - T) * (1 + T) ^ 2) - B ^ 2
            = (156 / 10 * h * w - dp ^ 2) * T ^ 4
              + (312 / 10 * h * w + 4 * lo * w - 4 - 2 * lam * dp) * T ^ 3
              + (156 / 10 * h * w + 8 * lo * w - 12 - lam ^ 2 - 2 * dp) * T ^ 2
              + (4 * lo * w - 12 - 2 * lam) * T - 5 := by
          dsimp only [B]; ring
        have hc5_big : 5 < (4 * lo * w - 12 - 2 * lam) * T := by
          have h20 : 20 * lam < 4 * lo * w - 12 - 2 * lam := by
            rw [hlo_def, hw_def, hlam_def, hhi_def]; nlinarith [sq_nonneg (h - 20)]
          have hlt : 20 * lam * (1 / (4 * lam)) < (4 * lo * w - 12 - 2 * lam) * T := by
            calc 20 * lam * (1 / (4 * lam)) < (4 * lo * w - 12 - 2 * lam) * (1 / (4 * lam)) :=
                  mul_lt_mul_of_pos_right h20 (by positivity)
              _ ≤ (4 * lo * w - 12 - 2 * lam) * T :=
                  mul_le_mul_of_nonneg_left hTb.le (by linarith)
          have h5 : 20 * lam * (1 / (4 * lam)) = 5 := by field_simp; ring
          linarith
        have ht2 : 0 ≤ (156 / 10 * h * w + 8 * lo * w - 12 - lam ^ 2 - 2 * dp) * T ^ 2 :=
          mul_nonneg hc3.le (sq_nonneg T)
        have ht3 : 0 ≤ (312 / 10 * h * w + 4 * lo * w - 4 - 2 * lam * dp) * T ^ 3 :=
          mul_nonneg hc2.le (pow_nonneg hT.le 3)
        have ht4 : 0 ≤ (156 / 10 * h * w - dp ^ 2) * T ^ 4 :=
          mul_nonneg hc1.le (pow_nonneg hT.le 4)
        linarith
      have hquad : 0 < 4 * A * x * (u * A - B + x * Cc) := by
        have hsq_eq : 4 * A * x * (u * A - B + x * Cc)
            = (2 * A - x * B) ^ 2 + x ^ 2 * (4 * A * Cc - B ^ 2) := by
          calc 4 * A * x * (u * A - B + x * Cc)
              = 4 * (u * x) * A ^ 2 - 4 * A * x * B + 4 * A * x ^ 2 * Cc := by ring
            _ = 4 * 1 * A ^ 2 - 4 * A * x * B + 4 * A * x ^ 2 * Cc := by rw [hux]
            _ = (2 * A - x * B) ^ 2 + x ^ 2 * (4 * A * Cc - B ^ 2) := by ring
        rw [hsq_eq]
        have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
        have hterm : 0 < x ^ 2 * (4 * A * Cc - B ^ 2) := mul_pos hx2_pos hdisc_pos
        linarith only [sq_nonneg (2 * A - x * B), hterm]
      exact (mul_pos_iff_of_pos_left (mul_pos (by linarith : 0 < 4 * A) hx0)).1 hquad

/-- Hand case: `0 < r ≤ 1/3`, `0 < h < 20`, `e = 1/350`. -/
theorem reg_r_le_third {r h a T : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 3)
    (hh0 : 0 < h) (hh20 : h < 20) (ha : 0 < a) (hT : 0 < T) :
    0 < PP350 (r ^ 350) (sR (1 / 350) (r ^ 350)) (cR (1 / 350) (r ^ 350)) h a T := by
  set x := r ^ 350 with hx_def
  set s := sR (1 / 350) x with hs_def
  set C := cR (1 / 350) x with hC_def
  set w := 1 + h with hw_def
  set d := deficit h a with hd_def
  set kap := kap350 h a with hkap_def
  have hx0 : 0 < x := by positivity
  have hx_le : x ≤ (1 / 3 : ℝ) ^ 350 := pow_le_pow_left₀ hr0.le hr1 350
  have hinv_x : (3 : ℝ) ^ 350 ≤ 1 / x := by
    rw [le_div_iff₀ hx0]
    have hmul : (3 : ℝ) ^ 350 * x ≤ (3 : ℝ) ^ 350 * (1 / 3 : ℝ) ^ 350 :=
      mul_le_mul_of_nonneg_left hx_le (by positivity)
    have h1 : (3 : ℝ) ^ 350 * (1 / 3 : ℝ) ^ 350 = 1 := by rw [← mul_pow]; norm_num
    linarith only [hmul, h1]
  have hs_ge : 299 / 100 * x ≤ s := by
    have hsp := sR_pow (N := 350) (by norm_num) hr0
    have hsp' : sR (1 / 350 : ℝ) (r ^ 350) = (350 * r ^ 349 + r ^ 700) / 351 := by
      rw [show (1 / 350 : ℝ) = 1 / ((350 : ℕ) : ℝ) by norm_num, hsp]; norm_num
    rw [hs_def, hx_def, hsp']
    have hrpow : r ^ 350 = r * r ^ 349 := by ring
    have h1 : 3 * r ^ 350 ≤ r ^ 349 := by
      rw [hrpow]
      have hmul : r * r ^ 349 ≤ 1 / 3 * r ^ 349 :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      linarith only [hmul]
    have h2 : 0 ≤ r ^ 700 := by positivity
    rw [le_div_iff₀ (by norm_num)]
    have h3 : (299 / 100 : ℝ) * r ^ 350 * 351 ≤ 350 * (3 * r ^ 350) := by
      have hrp_nn : 0 ≤ r ^ 350 := by positivity
      linarith only [hrp_nn]
    linarith only [h1, h2, h3]
  have hC_ge : -(1 / 4 : ℝ) ≤ C := cR_ge_neg_quarter (by norm_num) hx0
  have hd_pos : 0 < d := deficit_pos hh0.le ha.le
  have hd_lo : 39 / 10 * h + 62 / 100 < d := deficit_lo hh0.le ha.le
  have hd_hi : d < 39 / 10 * h + 267 / 100 := deficit_hi hh0.le ha.le
  have hkap0 : 0 ≤ kap := kap350_nonneg hh0.le ha.le
  have hkap1 : kap < 1 := kap350_lt_one hh0.le ha.le
  have hkap_lo : 39 / 10 * h / d ≤ kap := kap350_lo hh0.le ha.le
  have hmda : -deficit_a a < 15 / 1000 := minus_deficit_a_lt ha.le
  have hw_pos : 0 < w := by linarith
  have hal_pos : 0 < d * w * (w * s - x) / h := by
    have : 0 < w * s - x := by nlinarith
    positivity
  have hprod : 39 / 10 * (199 / 100) * w ^ 2 ≤ (d * w * (w * s - x) / h) * (kap / x) := by
    have h1 : 39 / 10 * h ≤ kap * d := by
      have := mul_le_mul_of_nonneg_right hkap_lo hd_pos.le
      rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
    have h2 : 199 / 100 * w * x ≤ w * s - x := by nlinarith
    have h3 : (d * w * (w * s - x) / h) * (kap / x) = (kap * d) * w * ((w * s - x) / (h * x)) := by
      field_simp
    rw [h3]
    have h4 : 39 / 10 * h * w * ((199 / 100 * w * x) / (h * x))
        ≤ (kap * d) * w * ((w * s - x) / (h * x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 hw_pos.le)
        (div_le_div_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
    have h5 : 39 / 10 * h * w * ((199 / 100 * w * x) / (h * x))
        = 39 / 10 * (199 / 100) * w ^ 2 := by field_simp
    linarith
  have hamgm : 55 / 10 * w * T ^ 2 ≤ (kap / x) * T + (d * w * (w * s - x) / h) * T ^ 3 := by
    have hc11 := const_c11.2
    set α := d * w * (w * s - x) / h
    have hsq : (55 / 10 * w) ^ 2 ≤ 4 * (α * (kap / x)) := by
      nlinarith only [hc11, hprod, sq_nonneg w]
    have hdiff : 0 ≤ α * T ^ 2 - 55 / 10 * w * T + kap / x := by
      have hid : 4 * α * (α * T ^ 2 - 55 / 10 * w * T + kap / x)
          = (2 * α * T - 55 / 10 * w) ^ 2 + (4 * (α * (kap / x)) - (55 / 10 * w) ^ 2) := by ring
      have hpos_rhs : 0 ≤ (2 * α * T - 55 / 10 * w) ^ 2 + (4 * (α * (kap / x)) - (55 / 10 * w) ^ 2) := by
        linarith only [sq_nonneg (2 * α * T - 55 / 10 * w), hsq]
      nlinarith only [hid, hpos_rhs, hal_pos]
    nlinarith only [hdiff, hT]
  have hlow : ((3 : ℝ) ^ 350 - 2) - 6 * w * T + 14 / 10 * w * T ^ 2 ≤ PP350 x s C h a T := by
    unfold PP350
    rw [← hw_def, ← hd_def, ← hkap_def]
    set α := d * w * (w * s - x) / h
    have hc0 : (3 : ℝ) ^ 350 - 2 ≤ C + 1 / x - 1 := by linarith only [hinv_x, hC_ge]
    have hlin : -6 * w ≤ 2 * C - d - h - kap * w := by
      have hkw : kap * w ≤ w := by nlinarith only [hkap1, hw_pos]
      linarith only [hC_ge, hd_hi, hkw, hw_def, hh0]
    have hquad : 14 / 10 * w ≤ 55 / 10 * w + C - d - 2 * (-deficit_a a) := by
      linarith only [hC_ge, hd_hi, hmda, hw_def, hh0]
    have h_al_t : 0 ≤ α * T := mul_nonneg hal_pos.le hT.le
    have h_al_t2 : 0 ≤ 2 * α * T ^ 2 := by positivity
    have hT_lin : -6 * w * T ≤ (2 * C - d - h - kap * w) * T := mul_le_mul_of_nonneg_right hlin hT.le
    have hT_sq : 14 / 10 * w * T ^ 2 ≤ (55 / 10 * w + C - d - 2 * (-deficit_a a)) * T ^ 2 :=
      mul_le_mul_of_nonneg_right hquad (sq_nonneg T)
    linarith only [hc0, hT_lin, hT_sq, hamgm, h_al_t, h_al_t2]
  refine lt_of_lt_of_le ?_ hlow
  have hw_lt : w < 21 := by linarith
  have hc12 := const_c12
  have hdisc : (6 * w) ^ 2 < 4 * ((3 : ℝ) ^ 350 - 2) * (14 / 10 * w) := by
    have hmul : (36 * 21 : ℝ) * w < 56 / 10 * ((3 : ℝ) ^ 350 - 2) * w :=
      mul_lt_mul_of_pos_right hc12 hw_pos
    have h36 : (6 * w) ^ 2 < (36 * 21 : ℝ) * w := by nlinarith only [hw_pos, hw_lt]
    linarith only [h36, hmul]
  have hsq_id : 4 * (14 / 10 * w) * (((3 : ℝ) ^ 350 - 2) - 6 * w * T + 14 / 10 * w * T ^ 2)
      = (2 * (14 / 10 * w) * T - 6 * w) ^ 2
        + (4 * ((3 : ℝ) ^ 350 - 2) * (14 / 10 * w) - (6 * w) ^ 2) := by ring
  have hpos_rhs : 0 < 4 * (14 / 10 * w) * (((3 : ℝ) ^ 350 - 2) - 6 * w * T + 14 / 10 * w * T ^ 2) := by
    rw [hsq_id]; linarith only [sq_nonneg (2 * (14 / 10 * w) * T - 6 * w), hdisc]
  have hfac_pos : 0 < 4 * (14 / 10 * w) := by positivity
  exact (mul_pos_iff_of_pos_left hfac_pos).1 hpos_rhs

/-! ### 7. Sound fixed-point arithmetic (`S = 2^30`) and binary exponentiation -/

/-- Fixed-point scale `S = 2^30` (products fit comfortably in 64-bit arithmetic). -/
abbrev S350 : ℕ := 2 ^ 30

/-- Outward-rounded fixed-point multiplication (lower bound). -/
def mulLo (S a b : ℕ) : ℕ := (a * b) / S

/-- Outward-rounded fixed-point multiplication (upper bound). -/
def mulHi (S a b : ℕ) : ℕ := (a * b + S - 1) / S

/-- Outward-rounded fixed-point division (lower bound). -/
def divLo (S a b : ℕ) : ℕ := (a * S) / b

/-- Outward-rounded fixed-point division (upper bound). -/
def divHi (S a b : ℕ) : ℕ := (a * S + b - 1) / b

/-- Outward-rounded binary exponentiation (lower bound) by `Nat` recursion on fuel. -/
def bpowLo (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | _ + 1, 0, acc, _ => acc
  | k + 1, n, acc, base =>
    bpowLo S k (n / 2) (if n % 2 = 1 then mulLo S acc base else acc) (mulLo S base base)

/-- Outward-rounded binary exponentiation (upper bound) by `Nat` recursion on fuel. -/
def bpowHi (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | _ + 1, 0, acc, _ => acc
  | k + 1, n, acc, base =>
    bpowHi S k (n / 2) (if n % 2 = 1 then mulHi S acc base else acc) (mulHi S base base)

/-- Fixed-point lower bound of `√(m / S)`. -/
def sqrtLo (S m : ℕ) : ℕ := Nat.sqrt (m * S)

private theorem nat_div_le_real {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private theorem real_le_ceil_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a ≤ (a + b - 1) / b * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hmul : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
    omega
  exact_mod_cast h

theorem mulLo_sound {S a b : ℕ} (hS : 0 < S) {x y : ℝ}
    (hx : (a : ℝ) / S ≤ x) (hy : (b : ℝ) / S ≤ y) :
    (mulLo S a b : ℝ) / S ≤ x * y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have ha0 : 0 ≤ (a : ℝ) / S := by positivity
  have hb0 : 0 ≤ (b : ℝ) / S := by positivity
  calc (mulLo S a b : ℝ) / S
      = (((a * b) / S : ℕ) : ℝ) / S := rfl
    _ ≤ ((a * b : ℕ) : ℝ) / S / S := by gcongr; exact nat_div_le_real hS
    _ = ((a : ℝ) / S) * ((b : ℝ) / S) := by push_cast; field_simp
    _ ≤ x * y := mul_le_mul hx hy hb0 (ha0.trans hx)

theorem mulHi_sound {S a b : ℕ} (hS : 0 < S) {x y : ℝ}
    (_hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / S) (hy0 : 0 ≤ y) (hy : y ≤ (b : ℝ) / S) :
    x * y ≤ (mulHi S a b : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  calc x * y
      ≤ ((a : ℝ) / S) * ((b : ℝ) / S) := mul_le_mul hx hy hy0 (by positivity)
    _ = ((a * b : ℕ) : ℝ) / S / S := by push_cast; field_simp
    _ ≤ (((a * b + S - 1) / S : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div hS
    _ = (mulHi S a b : ℝ) / S := rfl

theorem divLo_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) {x y : ℝ}
    (hy0 : 0 < y) (hx : (a : ℝ) / S ≤ x) (hy : y ≤ (b : ℝ) / S) :
    (divLo S a b : ℝ) / S ≤ x / y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  calc (divLo S a b : ℝ) / S
      = (((a * S) / b : ℕ) : ℝ) / S := rfl
    _ ≤ ((a * S : ℕ) : ℝ) / b / S := by gcongr; exact nat_div_le_real hb
    _ = ((a : ℝ) / S) / ((b : ℝ) / S) := by push_cast; field_simp
    _ ≤ x / y := div_le_div₀ hx0 hx hy0 hy

theorem divHi_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / S) (hy : (b : ℝ) / S ≤ y) :
    x / y ≤ (divHi S a b : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  calc x / y
      ≤ ((a : ℝ) / S) / ((b : ℝ) / S) := div_le_div₀ (by positivity) hx (by positivity) hy
    _ = ((a * S : ℕ) : ℝ) / b / S := by push_cast; field_simp
    _ ≤ (((a * S + b - 1) / b : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div hb
    _ = (divHi S a b : ℝ) / S := rfl

theorem bpowLo_sound {S : ℕ} (hS : 0 < S) :
    ∀ (k n acc base : ℕ) {accR baseR : ℝ}, n < 2 ^ k →
    (acc : ℝ) / S ≤ accR → (base : ℝ) / S ≤ baseR →
    (bpowLo S k n acc base : ℝ) / S ≤ accR * baseR ^ n := by
  intro k
  induction k with
  | zero =>
    intro n acc base accR baseR hn hacc _
    have hn0 : n = 0 := by omega
    subst hn0; simpa [bpowLo] using hacc
  | succ k ih =>
    intro n acc base accR baseR hn hacc hbase
    by_cases hn0 : n = 0
    · subst hn0; simpa [bpowLo] using hacc
    · unfold bpowLo
      have hdiv : n / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hsq : (mulLo S base base : ℝ) / S ≤ baseR ^ 2 := by
        simpa [sq] using mulLo_sound hS hbase hbase
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hstep : (mulLo S acc base : ℝ) / S ≤ accR * baseR := mulLo_sound hS hacc hbase
        have hres := ih (n / 2) (mulLo S acc base) (mulLo S base base) hdiv hstep hsq
        have heq : (accR * baseR) * (baseR ^ 2) ^ (n / 2) = accR * baseR ^ n := by
          rw [← pow_mul, mul_assoc, ← pow_succ']
          congr 2; omega
        rwa [heq] at hres
      · simp only [hodd, ↓reduceIte]
        have hres := ih (n / 2) acc (mulLo S base base) hdiv hacc hsq
        have heq : accR * (baseR ^ 2) ^ (n / 2) = accR * baseR ^ n := by
          rw [← pow_mul]; congr 2; omega
        rwa [heq] at hres

theorem bpowHi_sound {S : ℕ} (hS : 0 < S) :
    ∀ (k n acc base : ℕ) {accR baseR : ℝ}, n < 2 ^ k →
    0 ≤ accR → accR ≤ (acc : ℝ) / S → 0 ≤ baseR → baseR ≤ (base : ℝ) / S →
    accR * baseR ^ n ≤ (bpowHi S k n acc base : ℝ) / S := by
  intro k
  induction k with
  | zero =>
    intro n acc base accR baseR hn _ hacc _ _
    have hn0 : n = 0 := by omega
    subst hn0; simpa [bpowHi] using hacc
  | succ k ih =>
    intro n acc base accR baseR hn hacc0 hacc hbase0 hbase
    by_cases hn0 : n = 0
    · subst hn0; simpa [bpowHi] using hacc
    · unfold bpowHi
      have hdiv : n / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hsq : baseR ^ 2 ≤ (mulHi S base base : ℝ) / S := by
        simpa [sq] using mulHi_sound hS hbase0 hbase hbase0 hbase
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hstep : accR * baseR ≤ (mulHi S acc base : ℝ) / S :=
          mulHi_sound hS hacc0 hacc hbase0 hbase
        have hres := ih (n / 2) (mulHi S acc base) (mulHi S base base) hdiv
          (mul_nonneg hacc0 hbase0) hstep (sq_nonneg _) hsq
        have heq : (accR * baseR) * (baseR ^ 2) ^ (n / 2) = accR * baseR ^ n := by
          rw [← pow_mul, mul_assoc, ← pow_succ']
          congr 2; omega
        rwa [heq] at hres
      · simp only [hodd, ↓reduceIte]
        have hres := ih (n / 2) acc (mulHi S base base) hdiv hacc0 hacc (sq_nonneg _) hsq
        have heq : accR * (baseR ^ 2) ^ (n / 2) = accR * baseR ^ n := by
          rw [← pow_mul]; congr 2; omega
        rwa [heq] at hres

theorem sqrtLo_sound {S m : ℕ} (hS : 0 < S) {x : ℝ} (hx : (m : ℝ) / S ≤ x) :
    (sqrtLo S m : ℝ) / S ≤ Real.sqrt x := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [Real.le_sqrt (by positivity) (le_trans (by positivity) hx)]
  have hsq : (Nat.sqrt (m * S) : ℕ) ^ 2 ≤ m * S := by
    rw [sq]; exact Nat.sqrt_le (m * S)
  calc ((sqrtLo S m : ℝ) / S) ^ 2
      = ((Nat.sqrt (m * S) ^ 2 : ℕ) : ℝ) / (S ^ 2) := by
          unfold sqrtLo; push_cast; ring
    _ ≤ ((m * S : ℕ) : ℝ) / (S ^ 2) := by gcongr
    _ = (m : ℝ) / S := by push_cast; field_simp
    _ ≤ x := hx

/-! ### 8. Exact `N = 400` negative witness (via kernel-evaluated `bpowLo`/`bpowHi`) -/

private theorem r400_bounds :
    let S := S350
    let rLo : ℕ := (9939 * S) / 10000
    let rHi : ℕ := (9939 * S + 9999) / 10000
    let xLo : ℕ := bpowLo S 10 400 S rLo
    let xHi : ℕ := bpowHi S 10 400 S rHi
    (xLo : ℝ) / S ≤ (9939 / 10000 : ℝ) ^ 400 ∧
    (9939 / 10000 : ℝ) ^ 400 ≤ (xHi : ℝ) / S := by
  have hS : 0 < S350 := by norm_num [S350]
  have hS' : (0 : ℝ) < S350 := by exact_mod_cast hS
  have hrLo : (((9939 * S350) / 10000 : ℕ) : ℝ) / S350 ≤ (9939 / 10000 : ℝ) := by
    calc (((9939 * S350) / 10000 : ℕ) : ℝ) / S350
        ≤ ((9939 * S350 : ℕ) : ℝ) / 10000 / S350 := by gcongr; exact nat_div_le_real (by norm_num)
      _ = 9939 / 10000 := by push_cast; field_simp
  have hrHi : (9939 / 10000 : ℝ) ≤ (((9939 * S350 + 9999) / 10000 : ℕ) : ℝ) / S350 := by
    calc (9939 / 10000 : ℝ)
        = ((9939 * S350 : ℕ) : ℝ) / 10000 / S350 := by push_cast; field_simp
      _ ≤ (((9939 * S350 + 9999) / 10000 : ℕ) : ℝ) / S350 := by
          gcongr; exact real_le_ceil_div (a := 9939 * S350) (b := 10000) (by norm_num)
  refine ⟨?_, ?_⟩
  · have := bpowLo_sound hS 10 400 S350 ((9939 * S350) / 10000) (accR := 1) (baseR := 9939 / 10000)
      (by norm_num) (by rw [div_self hS'.ne']) hrLo
    simpa using this
  · have := bpowHi_sound hS 10 400 S350 ((9939 * S350 + 9999) / 10000) (accR := 1) (baseR := 9939 / 10000)
      (by norm_num) (by norm_num) (by rw [div_self hS'.ne']) (by norm_num) hrHi
    simpa using this

private theorem r400_lo_num : (86511 / 1000000 : ℝ) ≤ (9939 / 10000 : ℝ) ^ 400 := by
  have h := r400_bounds.1
  have hk : (86511 * S350 : ℕ) ≤ 1000000 * bpowLo S350 10 400 S350 ((9939 * S350) / 10000) := by
    decide +kernel
  have hk' : (86511 / 1000000 : ℝ) ≤ (bpowLo S350 10 400 S350 ((9939 * S350) / 10000) : ℝ) / S350 := by
    have hS' : (0 : ℝ) < S350 := by norm_num [S350]
    rw [div_le_div_iff₀ (by norm_num) hS']
    exact_mod_cast hk
  exact hk'.trans h

private theorem r400_hi_num : (9939 / 10000 : ℝ) ^ 400 ≤ (86512 / 1000000 : ℝ) := by
  have h := r400_bounds.2
  have hk : 1000000 * bpowHi S350 10 400 S350 ((9939 * S350 + 9999) / 10000) ≤ 86512 * S350 := by
    decide +kernel
  have hk' : (bpowHi S350 10 400 S350 ((9939 * S350 + 9999) / 10000) : ℝ) / S350 ≤ (86512 / 1000000 : ℝ) := by
    have hS' : (0 : ℝ) < S350 := by norm_num [S350]
    rw [div_le_div_iff₀ hS' (by norm_num)]
    exact_mod_cast hk
  exact h.trans hk'

/-- Exact negative witness for `N = 400` from `scripts/check_kyle_uniqueness_350.py` line 266:
`exact_f(400, 9939/10000, 112/10, 1188/100) < 0`. -/
theorem witness_N400_neg :
    FF350 (1 / 400) (112 / 10) (1188 / 100) ((9939 / 10000 : ℝ) ^ 400) < 0 := by
  set r : ℝ := 9939 / 10000
  set v : ℝ := 112 / 10
  set y : ℝ := 1188 / 100
  set x : ℝ := r ^ 400
  have hr : 0 < r := by norm_num [r]
  have hv : 0 < v := by norm_num [v]
  have hyv : v < y := by norm_num [v, y]
  have hx : 0 < x := by positivity
  have hx_lo : (86511 / 1000000 : ℝ) ≤ x := r400_lo_num
  have hx_hi : x ≤ (86512 / 1000000 : ℝ) := r400_hi_num
  have hhigh := case_high350 (e := (1 / 400 : ℝ)) hx hv hyv
  dsimp only at hhigh
  set h : ℝ := y / v - 1
  set a : ℝ := v ^ 2
  set T : ℝ := v * (y - v) / deficit h a
  have hden_pos : 0 < (1 + T) ^ 2 := by
    have hh : 0 ≤ h := by norm_num [h, v, y]
    have hd : 0 < deficit h a := deficit_pos hh (by positivity)
    have hT : 0 < T := by
      have : 0 < v * (y - v) := by norm_num [v, y]
      exact div_pos this hd
    positivity
  have hs_eq : sR (1 / 400) x = (400 * (x / r) + x ^ 2) / 401 := by
    have hsp := sR_pow (N := 400) (by norm_num) hr
    have hrp : r ^ 400 = r * r ^ 399 := by ring
    have h2p : r ^ (2 * 400) = x ^ 2 := by dsimp [x]; rw [← pow_mul]
    have hdiv : x / r = r ^ 399 := by dsimp [x]; rw [hrp]; field_simp
    rw [show (1 / 400 : ℝ) = 1 / ((400 : ℕ) : ℝ) by norm_num, hsp, h2p, hdiv]
    norm_num
  have hc_eq : cR (1 / 400) x = 400 * ((r * x) ^ 2 - r * x) / 401 := by
    have hcp := cR_pow (N := 400) (by norm_num) hr
    have hrp : r ^ (400 + 1) = r * x := by dsimp [x]; ring
    rw [show (1 / 400 : ℝ) = 1 / ((400 : ℕ) : ℝ) by norm_num, hcp, hrp]
    norm_num
  have hpp_neg : PP350 x (sR (1 / 400) x) (cR (1 / 400) x) h a T < 0 := by
    rw [hs_eq, hc_eq]
    set s0 := (400 * (x / r) + x ^ 2) / 401
    set Cval := 400 * ((r * x) ^ 2 - r * x) / 401
    have h_h : h = 17 / 280 := by norm_num [h, v, y]
    have h_a : a = 3136 / 25 := by norm_num [a, v]
    have h_w : 1 + h = 297 / 280 := by rw [h_h]; norm_num
    have h_d_lo : (1500849 / 1000000 : ℝ) ≤ deficit h a := by
      unfold deficit A0 B0 C0 D0 M0 N0; rw [h_h, h_a]; norm_num
    have h_d_hi : deficit h a ≤ (1500850 / 1000000 : ℝ) := by
      unfold deficit A0 B0 C0 D0 M0 N0; rw [h_h, h_a]; norm_num
    have h_d_pos : 0 < deficit h a := lt_of_lt_of_le (by norm_num) h_d_lo
    have h_kap_lo : (215668 / 1000000 : ℝ) ≤ kap350 h a := by
      unfold kap350 deficit_h deficit A0 B0 C0 D0 M0 N0; rw [h_h, h_a]; norm_num
    have h_kap_hi : kap350 h a ≤ (215669 / 1000000 : ℝ) := by
      unfold kap350 deficit_h deficit A0 B0 C0 D0 M0 N0; rw [h_h, h_a]; norm_num
    have h_mda_lo : (22863 / 10000000 : ℝ) ≤ -deficit_a a := by
      unfold deficit_a M0 N0; rw [h_a]; norm_num
    have h_T_lo : (507445 / 100000 : ℝ) ≤ T := by
      have hnum : v * (y - v) = 7616 / 1000 := by norm_num [v, y]
      change (507445 / 100000 : ℝ) ≤ v * (y - v) / deficit h a
      rw [hnum, le_div_iff₀ h_d_pos]
      nlinarith only [h_d_hi]
    have h_T_hi : T ≤ (507447 / 100000 : ℝ) := by
      have hnum : v * (y - v) = 7616 / 1000 := by norm_num [v, y]
      change v * (y - v) / deficit h a ≤ (507447 / 100000 : ℝ)
      rw [hnum, div_le_iff₀ h_d_pos]
      nlinarith only [h_d_lo]
    have hinv_hi : 1 / x ≤ (1000000 / 86511 : ℝ) := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 86511 / 1000000) hx_lo
      norm_num at this ⊢; exact this
    have hs_hi : s0 ≤ (868446 / 10000000 : ℝ) := by
      dsimp [s0]
      have hx2 : x ^ 2 ≤ (86512 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ hx.le hx_hi 2
      have hx_div : x / r ≤ (86512 / 1000000 : ℝ) / (9939 / 10000) := by
        rw [show r = 9939 / 10000 from rfl]; gcongr
      norm_num at hx2 hx_div ⊢
      linarith only [hx_div, hx2]
    have hc_hi : Cval ≤ -(78394 / 1000000 : ℝ) := by
      dsimp [Cval]
      have hrx_le : r * x ≤ 859843 / 10000000 := by norm_num [r]; linarith only [hx_hi]
      have hrx_ge : (859832 / 10000000 : ℝ) ≤ r * x := by norm_num [r]; linarith only [hx_lo]
      nlinarith only [hrx_le, hrx_ge]
    have hx_le_s0 : x ≤ s0 := by
      dsimp [s0]
      have hrx : (401 / 400) * x * r ≤ x := by norm_num [r]; linarith only [hx.le]
      have hxr : (401 / 400) * x ≤ x / r := (le_div_iff₀ hr).2 hrx
      rw [le_div_iff₀ (by norm_num)]
      linarith only [hxr, sq_nonneg x]
    have hal_hi : deficit h a * (1 + h) * ((1 + h) * s0 - x) / h ≤ (147002 / 1000000 : ℝ) := by
      have hws : (1 + h) * s0 - x ≤ (297 / 280) * (868446 / 10000000) - 86511 / 1000000 := by
        rw [h_w]; linarith only [hs_hi, hx_lo]
      have hws_nn : 0 ≤ (1 + h) * s0 - x := by rw [h_w]; linarith only [hx_le_s0, hx]
      have hdw : deficit h a * (1 + h) ≤ (1500850 / 1000000) * (297 / 280) := by
        rw [h_w]; linarith only [h_d_hi]
      have hnum : deficit h a * (1 + h) * ((1 + h) * s0 - x)
          ≤ ((1500850 / 1000000) * (297 / 280)) * ((297 / 280) * (868446 / 10000000) - 86511 / 1000000) :=
        mul_le_mul hdw hws hws_nn (by norm_num)
      rw [h_h, div_le_iff₀ (by norm_num)]
      linarith only [hnum]
    set al := deficit h a * (1 + h) * ((1 + h) * s0 - x) / h
    have hal_nn : 0 ≤ al := by
      have hws_nn : 0 ≤ (1 + h) * s0 - x := by rw [h_w]; linarith only [hx_le_s0, hx]
      exact div_nonneg (mul_nonneg (mul_nonneg h_d_pos.le (by rw [h_w]; norm_num)) hws_nn) (by rw [h_h]; norm_num)
    have hc0_hi : Cval + 1 / x - 1 ≤ (104809 / 10000 : ℝ) := by linarith only [hc_hi, hinv_hi]
    have hc1_hi : al + 2 * Cval - deficit h a - h - kap350 h a * (1 + h) + kap350 h a / x
        ≤ (6929 / 10000 : ℝ) := by
      have hkx : kap350 h a / x ≤ (215669 / 1000000) * (1000000 / 86511) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul h_kap_hi (by simpa [one_div] using hinv_hi) (inv_nonneg.2 hx.le) (by norm_num)
      have hkw : (215668 / 1000000) * (297 / 280) ≤ kap350 h a * (1 + h) := by rw [h_w]; linarith only [h_kap_lo]
      linarith only [hal_hi, hc_hi, h_d_lo, h_h, hkw, hkx]
    have hc2_hi : 2 * al + Cval - deficit h a - 2 * (-deficit_a a) ≤ -(12898 / 10000 : ℝ) := by
      linarith only [hal_hi, hc_hi, h_d_lo, h_mda_lo]
    have ht1 : (al + 2 * Cval - deficit h a - h - kap350 h a * (1 + h) + kap350 h a / x) * T
        ≤ (6929 / 10000) * (507447 / 100000) := by
      calc _ ≤ (6929 / 10000) * T := mul_le_mul_of_nonneg_right hc1_hi (by linarith only [h_T_lo])
        _ ≤ (6929 / 10000) * (507447 / 100000) := by linarith only [h_T_hi]
    have ht2 : (2 * al + Cval - deficit h a - 2 * (-deficit_a a)) * T ^ 2
        ≤ -(12898 / 10000) * (507445 / 100000) ^ 2 := by
      have hsq_lo : (507445 / 100000 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) h_T_lo 2
      calc _ ≤ -(12898 / 10000) * T ^ 2 := mul_le_mul_of_nonneg_right hc2_hi (sq_nonneg T)
        _ ≤ -(12898 / 10000) * (507445 / 100000) ^ 2 := by linarith only [hsq_lo]
    have ht3 : al * T ^ 3 ≤ (147002 / 1000000) * (507447 / 100000) ^ 3 := by
      have hcu_hi : T ^ 3 ≤ (507447 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [h_T_lo]) h_T_hi 3
      exact mul_le_mul hal_hi hcu_hi (by positivity) (by norm_num)
    unfold PP350
    have hsum : (104809 / 10000 : ℝ) + (6929 / 10000) * (507447 / 100000)
        + -(12898 / 10000) * (507445 / 100000) ^ 2 + (147002 / 1000000) * (507447 / 100000) ^ 3 < 0 := by
      norm_num
    change Cval + 1 / x - 1
        + (al + 2 * Cval - deficit h a - h - kap350 h a * (1 + h) + kap350 h a / x) * T
        + (2 * al + Cval - deficit h a - 2 * (-deficit_a a)) * T ^ 2
        + al * T ^ 3 < 0
    linarith only [hc0_hi, ht1, ht2, ht3, hsum]
  have : FF350 (1 / 400) v y x * (1 + T) ^ 2 < 0 := by linarith
  nlinarith

/-! ### 9. Sound 3D interval checker (`test350`, `chk350`) and `chk350_sound` -/

/-- Fixed-point cubic positivity test on a 3D box `[r0, r1] × [h0, h1] × [th0, th1]` (scaled by `S`).
Returns `true` only when `PP350 (r^N) (sR (1/N) (r^N)) (cR (1/N) (r^N)) h a T > 0` for all points
in the box (using the quadratic lower bound `q0 + q1 T + q2 T²` from `d1` at `t = 0` and `d2` via
AM-GM). -/
def test350 (S N r0 r1 h0 h1 th0 th1 : ℕ) : Bool :=
  if r0 = 0 ∨ r1 < r0 ∨ S < r1 ∨ h1 < h0 ∨ th1 < th0 ∨ S < th1 ∨ N = 0 then false
  else
    let fuel := 10 -- supports N < 2^10 = 1024
    let x0 := bpowLo S fuel N S r0
    let x1 := Nat.min (bpowHi S fuel N S r1) S
    if x0 = 0 ∨ x1 = 0 then false
    else
      let eLoS := S / N
      let kLo := (N + 1) * S / N
      let kHi := ((N + 1) * S + N - 1) / N
      let w0 := S + h0
      let w1 := S + h1
      let invR1Lo := divLo S S r1
      let psiNum := invR1Lo + mulLo S eLoS x0
      let psi := divLo S psiNum kHi - S
      let z0 := mulLo S x0 r0
      let z1 := Nat.min (mulHi S x1 r1) S
      let mid := S / 2
      let mz := if z1 ≤ mid then z1 else if mid ≤ z0 then z0 else mid
      -- upper bound of -C on `[z0, z1]`
      let negC : ℤ := Int.ofNat (((mz * (S - mz) + S - 1) / S * S + kLo - 1) / kLo)
      let invX1Lo := divLo S S x1
      let c0 : ℤ := Int.ofNat invX1Lo - Int.ofNat S - negC
      -- bounds on f = h / (h + 0.5)
      let dHalfLo := S / 2
      let dHalfHi := (S + 1) / 2
      let f0 := divLo S h0 (h0 + dHalfHi)
      let f1 := Nat.min (divHi S h1 (h1 + dHalfLo)) S
      -- bounds on D = A0 + B0*h + C0*f + M0*th
      let A_lo := (62 * S) / 100
      let A_hi := (62 * S + 99) / 100
      let B_lo := (39 * S) / 10
      let B_hi := (39 * S + 9) / 10
      let C_lo := (9 * S) / 10
      let C_hi := (9 * S + 9) / 10
      let M_lo := (115 * S) / 100
      let M_hi := (115 * S + 99) / 100
      let N_hi := (88 * S + 9999) / 10000
      let d0 := A_lo + mulLo S B_lo h0 + mulLo S C_lo f0 + mulLo S M_lo th0
      let d1 := A_hi + mulHi S B_hi h1 + mulHi S C_hi f1 + mulHi S M_hi th1
      -- bounds on kap in [0, 1]
      let kap0 := divLo S (mulLo S B_lo h0 + mulLo S C_lo (mulLo S f0 (S - f1))) d1
      let kap1 := Nat.min S (divHi S (mulHi S B_hi h1 + mulHi S C_hi (mulHi S f1 (S - f0))) d0)
      let g2 : ℤ := Int.ofNat (mulHi S (2 * M_hi) (mulHi S N_hi (mulHi S th1 th1)))
      let gx := if h1 = 0 then mulLo S x0 w0
                else mulLo S x0 (w0 + mulLo S psi (divLo S S h1 + 2 * S + h0))
      let dg1 : ℤ := if S ≤ gx then Int.ofNat (mulLo S d0 (gx - S))
                     else -Int.ofNat (mulHi S d1 (S - gx))
      let dg2 : ℤ := if S ≤ 2 * gx then Int.ofNat (mulLo S d0 (2 * gx - S))
                     else -Int.ofNat (mulHi S d1 (S - 2 * gx))
      let base : ℤ := dg1 - 2 * negC - Int.ofNat h1
      let c1 : ℤ := base + Int.ofNat (mulLo S kap0 invX1Lo) - Int.ofNat (mulHi S kap1 w1)
      let c2 : ℤ := dg2 - negC - g2
      let qPos (q0 q1 q2 : ℤ) : Bool :=
        decide (0 < q0 ∧ 0 ≤ q2 ∧ (0 ≤ q1 ∨ q1 * q1 < 4 * q0 * q2))
      let ok1 := qPos c0 c1 c2
      let z := divLo S S (h1 + dHalfHi)
      let m := mulLo S (B_lo + mulLo S C_lo (mulLo S dHalfLo (mulLo S z z)))
                     (mulLo S h0 w0 + mulLo S (mulLo S w0 w0) psi)
      let root : ℤ := Int.ofNat (sqrtLo S m)
      let ok2 := qPos c0 (base - Int.ofNat (mulHi S kap1 w1)) (c2 + 2 * root)
      ok1 || ok2

/-- Recursive 3D adaptive interval checker with fuel `depth`. -/
def chk350 (S N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | depth + 1, r0, r1, h0, h1, th0, th1 =>
    test350 S N r0 r1 h0 h1 th0 th1 ||
    (if N * (r1 - r0) * S ≥ (h1 - h0) * r1 ∧ N * (r1 - r0) * S ≥ (th1 - th0) * r1 * 2 then
       chk350 S N depth r0 ((r0 + r1) / 2) h0 h1 th0 th1 &&
       chk350 S N depth ((r0 + r1) / 2) r1 h0 h1 th0 th1
     else if h1 - h0 ≥ (th1 - th0) * 2 then
       chk350 S N depth r0 r1 h0 ((h0 + h1) / 2) th0 th1 &&
       chk350 S N depth r0 r1 ((h0 + h1) / 2) h1 th0 th1
     else
       chk350 S N depth r0 r1 h0 h1 th0 ((th0 + th1) / 2) &&
       chk350 S N depth r0 r1 h0 h1 ((th0 + th1) / 2) th1)

/-- Helper: if `0 < q0`, `0 ≤ q2`, and `0 ≤ q1 ∨ q1² < 4 q0 q2`, then `q0 + q1 T + q2 T² > 0`
for all `T ≥ 0`. -/
theorem quad_pos {q0 q1 q2 T : ℝ} (h0 : 0 < q0) (h2 : 0 ≤ q2)
    (H : 0 ≤ q1 ∨ q1 ^ 2 < 4 * q0 * q2) (hT : 0 ≤ T) :
    0 < q0 + q1 * T + q2 * T ^ 2 := by
  rcases H with h1 | hd
  · positivity
  · rcases eq_or_lt_of_le h2 with rfl | h2p
    · exfalso; nlinarith [sq_nonneg q1]
    · have : 4 * q2 * (q0 + q1 * T + q2 * T ^ 2)
          = (2 * q2 * T + q1) ^ 2 + (4 * q0 * q2 - q1 ^ 2) := by ring
      nlinarith [sq_nonneg (2 * q2 * T + q1)]

private theorem qPos_sound {S : ℕ} (hS : 0 < S) {q0 q1 q2 : ℤ} {c0 c1 c2 T : ℝ}
    (hq : decide (0 < q0 ∧ 0 ≤ q2 ∧ (0 ≤ q1 ∨ q1 * q1 < 4 * q0 * q2)) = true)
    (h0 : (q0 : ℝ) / S ≤ c0) (h1 : (q1 : ℝ) / S ≤ c1) (h2 : (q2 : ℝ) / S ≤ c2)
    (hT : 0 ≤ T) :
    0 < c0 + c1 * T + c2 * T ^ 2 := by
  rw [decide_eq_true_eq] at hq
  rcases hq with ⟨hq0, hq2, hqd⟩
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hpos : 0 < ((q0 : ℝ) / S) + ((q1 : ℝ) / S) * T + ((q2 : ℝ) / S) * T ^ 2 := by
    apply quad_pos (div_pos (by exact_mod_cast hq0) hS')
      (div_nonneg (by exact_mod_cast hq2) hS'.le) _ hT
    rcases hqd with hq1 | hd
    · exact Or.inl (div_nonneg (by exact_mod_cast hq1) hS'.le)
    · right
      have hd' : (q1 : ℝ) * q1 < 4 * q0 * q2 := by exact_mod_cast hd
      have : ((q1 : ℝ) / S) ^ 2 = ((q1 : ℝ) * q1) / (S ^ 2) := by ring
      have : 4 * ((q0 : ℝ) / S) * ((q2 : ℝ) / S) = (4 * (q0 : ℝ) * q2) / (S ^ 2) := by ring
      have hS2 : (0 : ℝ) < S ^ 2 := sq_pos_of_pos hS'
      linarith [div_lt_div_of_pos_right hd' hS2]
  have ht1 : ((q1 : ℝ) / S) * T ≤ c1 * T := mul_le_mul_of_nonneg_right h1 hT
  have ht2 : ((q2 : ℝ) / S) * T ^ 2 ≤ c2 * T ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg T)
  linarith

private theorem min_q_le {S z0 z1 : ℕ} (hS : 0 < S) (hSeven : S % 2 = 0) (hz1S : z1 ≤ S) {z : ℝ}
    (hz0 : (z0 : ℝ) / S ≤ z) (hz1 : z ≤ (z1 : ℝ) / S) :
    let mid := S / 2
    let mz := if z1 ≤ mid then z1 else if mid ≤ z0 then z0 else mid
    (mz : ℝ) * ((S - mz : ℕ) : ℝ) / (S ^ 2) ≥ z - z ^ 2 := by
  intro mid mz
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hmid2 : 2 * mid = S := by dsimp [mid]; omega
  have hmid_real : (mid : ℝ) / S = 1 / 2 := by
    rw [div_eq_div_iff hS'.ne' (by norm_num)]
    have hm2 : mid * 2 = S := by rw [mul_comm]; exact hmid2
    have hm2' : (mid : ℝ) * 2 = (S : ℝ) := by exact_mod_cast hm2
    linarith only [hm2']
  have hmz_le : mz ≤ S := by
    dsimp [mz]
    by_cases c1 : z1 ≤ mid
    · rw [ite_eq_left c1]; exact hz1S
    · rw [ite_eq_right c1]
      by_cases c2 : mid ≤ z0
      · rw [ite_eq_left c2]
        have : z0 ≤ z1 := by
          have : (z0 : ℝ) / S ≤ (z1 : ℝ) / S := hz0.trans hz1
          exact_mod_cast (div_le_div_iff_of_pos_right hS').1 this
        exact this.trans hz1S
      · rw [ite_eq_right c2]; exact Nat.div_le_self S 2
  have heq : (mz : ℝ) * ((S - mz : ℕ) : ℝ) / (S ^ 2)
      = ((mz : ℝ) / S) - ((mz : ℝ) / S) ^ 2 := by
    rw [Nat.cast_sub hmz_le]; field_simp
  rw [heq]
  dsimp [mz]
  split_ifs with h1 h2
  · have hhalf : (z1 : ℝ) / S ≤ 1 / 2 := by
      rw [← hmid_real]; gcongr
    nlinarith
  · have hhalf : (1 / 2 : ℝ) ≤ (z0 : ℝ) / S := by
      rw [← hmid_real]; gcongr
    nlinarith
  · rw [hmid_real]; nlinarith [sq_nonneg (z - 1 / 2)]

set_option maxHeartbeats 800000 in
/-- Soundness of `test350`: if `test350 S N r0 r1 h0 h1 th0 th1 = true` (with even `S > 0`),
then `PP350 (r^N) (sR (1/N) (r^N)) (cR (1/N) (r^N)) h a T > 0` for every point in the box. -/
theorem test350_sound {S N r0 r1 h0 h1 th0 th1 : ℕ} (hS : 2 ≤ S) (hSeven : S % 2 = 0)
    (hN : N < 1024)
    (ht : test350 S N r0 r1 h0 h1 th0 th1 = true)
    {r h a T : ℝ}
    (hr0 : (r0 : ℝ) / S ≤ r) (hr1 : r ≤ (r1 : ℝ) / S)
    (hh0 : (h0 : ℝ) / S ≤ h) (hh1 : h ≤ (h1 : ℝ) / S) (hh_pos : 0 < h)
    (ha_nonneg : 0 ≤ a)
    (hth0 : (th0 : ℝ) / S ≤ 1 / (1 + N0 * a))
    (hth1 : 1 / (1 + N0 * a) ≤ (th1 : ℝ) / S)
    (hT : 0 ≤ T) :
    0 < PP350 (r ^ N) (sR (1 / (N : ℝ)) (r ^ N)) (cR (1 / (N : ℝ)) (r ^ N)) h a T := by
  have hS_ge2 : 2 ≤ S := hS
  have hS_pos : 0 < S := by omega
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS_pos
  have hS := hS_pos
  have hh1_pos : 0 < h1 := by
    by_contra hc; push Not at hc
    have hh10 : h1 = 0 := by omega
    rw [hh10] at hh1; simp at hh1; linarith
  have h_test : test350 S N r0 r1 h0 h1 th0 th1 = true := ht
  unfold test350 at h_test
  by_cases hbad : r0 = 0 ∨ r1 < r0 ∨ S < r1 ∨ h1 < h0 ∨ th1 < th0 ∨ S < th1 ∨ N = 0
  · simp [hbad] at h_test
  rw [if_neg hbad] at h_test
  push Not at hbad
  rcases hbad with ⟨hr0_ne, hr_le, hr1_le, hh_le, hth_le, hth1_le, hN_ne⟩
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN_ne
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  have hr0_pos : 0 < r0 := Nat.pos_of_ne_zero hr0_ne
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr0_pos hr_le
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have hr_le_1 : r ≤ 1 := by
    calc r ≤ (r1 : ℝ) / S := hr1
      _ ≤ (S : ℝ) / S := by gcongr
      _ = 1 := div_self hS'.ne'
  set fuel : ℕ := 10
  have hN_lt : N < 2 ^ fuel := by simpa [fuel] using hN
  set x0 := bpowLo S fuel N S r0
  set x1 := Nat.min (bpowHi S fuel N S r1) S
  by_cases hxz : x0 = 0 ∨ x1 = 0
  · exfalso
    have hx_b : (bpowLo S fuel N S r0 = 0 ∨ (bpowHi S fuel N S r1).min S = 0) := hxz
    simp only [hx_b, ↓reduceIte, Bool.false_eq_true] at h_test
  rw [ite_eq_right hxz] at h_test
  push Not at hxz
  rcases hxz with ⟨hx0_ne, hx1_ne⟩
  set x := r ^ N
  have hx_pos : 0 < x := by positivity
  have hx_le_1 : x ≤ 1 := pow_le_one₀ hr_pos.le hr_le_1
  have hx0_pos : 0 < x0 := Nat.pos_of_ne_zero hx0_ne
  have hx1_pos : 0 < x1 := Nat.pos_of_ne_zero hx1_ne
  have hx1_le_S : x1 ≤ S := Nat.min_le_right _ _
  -- Bounds on x0, x1
  have hx0_le : (x0 : ℝ) / S ≤ x := by
    have := bpowLo_sound hS fuel N S r0 (accR := 1) (baseR := r) hN_lt (by rw [div_self hS'.ne']) hr0
    simpa [x, x0] using this
  have hx1_ge : x ≤ (x1 : ℝ) / S := by
    have hhi : x ≤ (bpowHi S fuel N S r1 : ℝ) / S := by
      have := bpowHi_sound hS fuel N S r1 (accR := 1) (baseR := r) hN_lt
        (by norm_num) (by rw [div_self hS'.ne']) hr_pos.le hr1
      simpa [x] using this
    have hx1_eq : (x1 : ℝ) / S = min ((bpowHi S fuel N S r1 : ℝ) / S) 1 := by
      change (Nat.min (bpowHi S fuel N S r1) S : ℝ) / S = _
      rw [Nat.cast_min, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.2 hS'.le),
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_self hS'.ne']
    rw [hx1_eq]
    exact le_min hhi hx_le_1
  -- Bounds on eLoS, kLo, kHi
  set w0 := S + h0
  set w1 := S + h1
  set eLoS := S / N
  set kLo := (N + 1) * S / N
  set kHi := ((N + 1) * S + N - 1) / N
  have hkLo_pos : 0 < kLo := Nat.div_pos (by nlinarith) hN1
  have hkHi_pos : 0 < kHi := Nat.div_pos (by
    have : N ≤ (N + 1) * S := by nlinarith
    omega) hN1
  have he_le : (eLoS : ℝ) / S ≤ 1 / (N : ℝ) := by
    have h := nat_div_le_real (a := S) (b := N) hN1
    calc (eLoS : ℝ) / S ≤ ((S : ℝ) / N) / S := by gcongr
      _ = 1 / (N : ℝ) := by field_simp
  have hkLo_le : (kLo : ℝ) / S ≤ 1 + 1 / (N : ℝ) := by
    have h := nat_div_le_real (a := (N + 1) * S) (b := N) hN1
    calc (kLo : ℝ) / S ≤ (((N + 1) * S : ℕ) : ℝ) / N / S := by gcongr
      _ = 1 + 1 / (N : ℝ) := by push_cast; field_simp
  have hkHi_ge : 1 + 1 / (N : ℝ) ≤ (kHi : ℝ) / S := by
    have h := real_le_ceil_div (a := (N + 1) * S) (b := N) hN1
    calc 1 + 1 / (N : ℝ) = (((N + 1) * S : ℕ) : ℝ) / N / S := by push_cast; field_simp
      _ ≤ (kHi : ℝ) / S := by gcongr
  -- Bound on psi = s/x - 1 (using `x0 ≤ x` since `+ e * x` increases in `x`)
  set psiNum := divLo S S r1 + mulLo S eLoS x0
  set psi := divLo S psiNum kHi - S
  have hpsi_le : (psi : ℝ) / S ≤ sR (1 / (N : ℝ)) x / x - 1 := by
    have hsp := sR_pow hN1 hr_pos
    have hsx : sR (1 / (N : ℝ)) x / x = (1 / r + (1 / (N : ℝ)) * x) / (1 + 1 / (N : ℝ)) := by
      rw [hsp]
      have hrp : r ^ N = r * r ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN1]
      have h2p : r ^ (2 * N) = x * x := by dsimp [x]; rw [← pow_add, two_mul]
      rw [h2p]
      have : (N : ℝ) * r ^ (N - 1) = (N : ℝ) * x / r := by dsimp [x]; rw [hrp]; field_simp
      rw [this]; field_simp
    rw [hsx]
    have hinv_r1 : (divLo S S r1 : ℝ) / S ≤ 1 / r :=
      divLo_sound hS hr1_pos hr_pos (by rw [div_self hS'.ne']) hr1
    have h_ex : (mulLo S eLoS x0 : ℝ) / S ≤ (1 / (N : ℝ)) * x :=
      mulLo_sound hS he_le hx0_le
    have hnum : (psiNum : ℝ) / S ≤ 1 / r + (1 / (N : ℝ)) * x := by
      dsimp [psiNum]; push_cast; rw [add_div]; linarith
    have hdiv : (divLo S psiNum kHi : ℝ) / S ≤ (1 / r + (1 / (N : ℝ)) * x) / (1 + 1 / (N : ℝ)) :=
      divLo_sound hS hkHi_pos (by positivity) hnum hkHi_ge
    by_cases hsub : S ≤ divLo S psiNum kHi
    · dsimp [psi]; rw [Nat.cast_sub hsub, sub_div, div_self hS'.ne']; linarith
    · have hzero : psi = 0 := by dsimp [psi]; omega
      rw [hzero]; simp only [Nat.cast_zero, zero_div]
      have hs_ge_x : x ≤ sR (1 / (N : ℝ)) x := by
        calc x = sR 0 x := sR_zero.symm
          _ ≤ sR (1 / (N : ℝ)) x := sR_mono le_rfl (by positivity) hx_pos
      have : 1 ≤ sR (1 / (N : ℝ)) x / x := (one_le_div hx_pos).2 hs_ge_x
      rw [hsx] at this; linarith
  -- Bound on `invX1Lo ≤ 1/x`
  set invX1Lo := divLo S S x1
  have hinvX1 : (invX1Lo : ℝ) / S ≤ 1 / x :=
    divLo_sound hS hx1_pos hx_pos (by rw [div_self hS'.ne']) hx1_ge
  -- Bounds on `z = r * x`
  set z0 := mulLo S x0 r0
  set z1 := Nat.min (mulHi S x1 r1) S
  have hz1_le_S : z1 ≤ S := Nat.min_le_right _ _
  have hz0_le : (z0 : ℝ) / S ≤ r * x := by
    rw [mul_comm]; exact mulLo_sound hS hx0_le hr0
  have hz1_ge : r * x ≤ (z1 : ℝ) / S := by
    have hhi : r * x ≤ (mulHi S x1 r1 : ℝ) / S := by
      rw [mul_comm]; exact mulHi_sound hS hx_pos.le hx1_ge hr_pos.le hr1
    have hrx_le : r * x ≤ 1 := by nlinarith
    have hz1_eq : (z1 : ℝ) / S = min ((mulHi S x1 r1 : ℝ) / S) 1 := by
      change (Nat.min (mulHi S x1 r1) S : ℝ) / S = _
      rw [Nat.cast_min, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.2 hS'.le),
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_self hS'.ne']
    rw [hz1_eq]
    exact le_min hhi hrx_le
  -- Helper for `-C` upper bounds
  have hnegC_bound : ∀ (m : ℕ), m ≤ S → ∀ (Cval : ℝ),
      (m : ℝ) * ((S - m : ℕ) : ℝ) / (S ^ 2) ≥ -(Cval * (1 + 1 / (N : ℝ))) →
      -(((m * (S - m) + S - 1) / S * S + kLo - 1) / kLo : ℕ) / (S : ℝ) ≤ Cval := by
    intro m hm Cval hCval
    set num := ((m * (S - m) + S - 1) / S * S)
    have hm1 : ((m * (S - m) : ℕ) : ℝ) / S ≤ (((m * (S - m) + S - 1) / S : ℕ) : ℝ) :=
      real_le_ceil_div hS
    have hm2 : (num : ℝ) / kLo ≤ (((num + kLo - 1) / kLo : ℕ) : ℝ) :=
      real_le_ceil_div hkLo_pos
    have hm3 : (m : ℝ) * ((S - m : ℕ) : ℝ) / (S ^ 2) / (1 + 1 / (N : ℝ))
        ≤ (((num + kLo - 1) / kLo : ℕ) : ℝ) / S := by
      calc (m : ℝ) * ((S - m : ℕ) : ℝ) / (S ^ 2) / (1 + 1 / (N : ℝ))
          = ((m * (S - m) : ℕ) : ℝ) / S / S / (1 + 1 / (N : ℝ)) := by
              rw [Nat.cast_mul]; ring
        _ ≤ (((m * (S - m) + S - 1) / S : ℕ) : ℝ) / S / (1 + 1 / (N : ℝ)) := by gcongr
        _ ≤ (((m * (S - m) + S - 1) / S : ℕ) : ℝ) / S / ((kLo : ℝ) / S) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hkLo_le
        _ = (num : ℝ) / kLo / S := by dsimp [num]; push_cast; field_simp
        _ ≤ (((num + kLo - 1) / kLo : ℕ) : ℝ) / S := by gcongr
    have hm4 : -Cval ≤ (m : ℝ) * ((S - m : ℕ) : ℝ) / (S ^ 2) / (1 + 1 / (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hm_trans : -Cval ≤ (((num + kLo - 1) / kLo : ℕ) : ℝ) / S := hm4.trans hm3
    rw [neg_div]; linarith
  -- Bounds on `f = h / (h + 0.5)`, `d`, `kap`
  set dHalfLo := S / 2
  set dHalfHi := (S + 1) / 2
  have hdHalf_lo : (dHalfLo : ℝ) / S ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hS' (by norm_num)]
    have : dHalfLo * 2 ≤ 1 * S := by dsimp [dHalfLo]; omega
    exact_mod_cast this
  have hdHalf_hi : (1 / 2 : ℝ) ≤ (dHalfHi : ℝ) / S := by
    rw [div_le_div_iff₀ (by norm_num) hS']
    have : 1 * S ≤ dHalfHi * 2 := by dsimp [dHalfHi]; omega
    exact_mod_cast this
  set f0 := divLo S h0 (h0 + dHalfHi)
  set f1 := Nat.min (divHi S h1 (h1 + dHalfLo)) S
  have hf_val_pos : 0 < h + 1 / 2 := by linarith
  have hf0_le : (f0 : ℝ) / S ≤ h / (h + 1 / 2) := by
    have hden_pos : 0 < h0 + dHalfHi := by omega
    have hf0a : (h0 : ℝ) / S / ((h0 : ℝ) / S + 1 / 2) ≤ h / (h + 1 / 2) := by
      rw [div_le_div_iff₀ (by positivity) hf_val_pos]; nlinarith only [hh0]
    have hf0b : (f0 : ℝ) / S ≤ ((h0 : ℝ) / S) / ((h0 : ℝ) / S + 1 / 2) :=
      divLo_sound hS hden_pos (by positivity) le_rfl (by push_cast; rw [add_div]; linarith only [hdHalf_hi])
    exact hf0b.trans hf0a
  have hf1_ge : h / (h + 1 / 2) ≤ (f1 : ℝ) / S := by
    have hden_pos : 0 < h1 + dHalfLo := by omega
    have hf1a : h / (h + 1 / 2) ≤ ((h1 : ℝ) / S) / ((h1 : ℝ) / S + 1 / 2) := by
      rw [div_le_div_iff₀ hf_val_pos (by positivity)]; nlinarith only [hh1]
    have hf1b : ((h1 : ℝ) / S) / ((h1 : ℝ) / S + 1 / 2) ≤ (divHi S h1 (h1 + dHalfLo) : ℝ) / S :=
      divHi_sound hS hden_pos (by positivity) le_rfl (by push_cast; rw [add_div]; linarith only [hdHalf_lo])
    have hf1c : h / (h + 1 / 2) ≤ 1 := by rw [div_le_one hf_val_pos]; linarith
    have hf1_eq : (f1 : ℝ) / S = min ((divHi S h1 (h1 + dHalfLo) : ℝ) / S) 1 := by
      change (Nat.min (divHi S h1 (h1 + dHalfLo)) S : ℝ) / S = _
      rw [Nat.cast_min, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.2 hS'.le),
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_self hS'.ne']
    rw [hf1_eq]
    exact le_min (hf1a.trans hf1b) hf1c
  -- Rational constant bounds
  have hA_lo : (((62 * S) / 100 : ℕ) : ℝ) / S ≤ A0 := by
    unfold A0; calc (((62 * S) / 100 : ℕ) : ℝ) / S ≤ ((62 * S : ℕ) : ℝ) / 100 / S := by gcongr; exact nat_div_le_real (by norm_num)
      _ = 62 / 100 := by push_cast; field_simp
  have hA_hi : A0 ≤ (((62 * S + 99) / 100 : ℕ) : ℝ) / S := by
    unfold A0; calc (62 / 100 : ℝ) = ((62 * S : ℕ) : ℝ) / 100 / S := by push_cast; field_simp
      _ ≤ (((62 * S + 99) / 100 : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div (a := 62 * S) (b := 100) (by norm_num)
  have hB_lo : (((39 * S) / 10 : ℕ) : ℝ) / S ≤ B0 := by
    unfold B0; calc (((39 * S) / 10 : ℕ) : ℝ) / S ≤ ((39 * S : ℕ) : ℝ) / 10 / S := by gcongr; exact nat_div_le_real (by norm_num)
      _ = 39 / 10 := by push_cast; field_simp
  have hB_hi : B0 ≤ (((39 * S + 9) / 10 : ℕ) : ℝ) / S := by
    unfold B0; calc (39 / 10 : ℝ) = ((39 * S : ℕ) : ℝ) / 10 / S := by push_cast; field_simp
      _ ≤ (((39 * S + 9) / 10 : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div (a := 39 * S) (b := 10) (by norm_num)
  have hC_lo : (((9 * S) / 10 : ℕ) : ℝ) / S ≤ C0 := by
    unfold C0; calc (((9 * S) / 10 : ℕ) : ℝ) / S ≤ ((9 * S : ℕ) : ℝ) / 10 / S := by gcongr; exact nat_div_le_real (by norm_num)
      _ = 9 / 10 := by push_cast; field_simp
  have hC_hi : C0 ≤ (((9 * S + 9) / 10 : ℕ) : ℝ) / S := by
    unfold C0; calc (9 / 10 : ℝ) = ((9 * S : ℕ) : ℝ) / 10 / S := by push_cast; field_simp
      _ ≤ (((9 * S + 9) / 10 : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div (a := 9 * S) (b := 10) (by norm_num)
  have hM_lo : (((115 * S) / 100 : ℕ) : ℝ) / S ≤ M0 := by
    unfold M0; calc (((115 * S) / 100 : ℕ) : ℝ) / S ≤ ((115 * S : ℕ) : ℝ) / 100 / S := by gcongr; exact nat_div_le_real (by norm_num)
      _ = 115 / 100 := by push_cast; field_simp
  have hM_hi : M0 ≤ (((115 * S + 99) / 100 : ℕ) : ℝ) / S := by
    unfold M0; calc (115 / 100 : ℝ) = ((115 * S : ℕ) : ℝ) / 100 / S := by push_cast; field_simp
      _ ≤ (((115 * S + 99) / 100 : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div (a := 115 * S) (b := 100) (by norm_num)
  have hN_hi : N0 ≤ (((88 * S + 9999) / 10000 : ℕ) : ℝ) / S := by
    unfold N0; calc (88 / 10000 : ℝ) = ((88 * S : ℕ) : ℝ) / 10000 / S := by push_cast; field_simp
      _ ≤ (((88 * S + 9999) / 10000 : ℕ) : ℝ) / S := by gcongr; exact real_le_ceil_div (a := 88 * S) (b := 10000) (by norm_num)
  -- Bounds on `d`
  set A_lo := (62 * S) / 100; set A_hi := (62 * S + 99) / 100
  set B_lo := (39 * S) / 10; set B_hi := (39 * S + 9) / 10
  set C_lo := (9 * S) / 10; set C_hi := (9 * S + 9) / 10
  set M_lo := (115 * S) / 100; set M_hi := (115 * S + 99) / 100
  set N_hi := (88 * S + 9999) / 10000
  set d0 := A_lo + mulLo S B_lo h0 + mulLo S C_lo f0 + mulLo S M_lo th0
  set d1 := A_hi + mulHi S B_hi h1 + mulHi S C_hi f1 + mulHi S M_hi th1
  have hth_nn : 0 ≤ 1 / (1 + N0 * a) := by
    have : 0 < 1 + N0 * a := by unfold N0; linarith
    positivity
  have hd0_le : (d0 : ℝ) / S ≤ deficit h a := by
    unfold deficit
    have e1 := mulLo_sound hS hB_lo hh0
    have e2 := mulLo_sound hS hC_lo hf0_le
    have e3 := mulLo_sound hS hM_lo hth0
    have heq : C0 * h / (h + D0) = C0 * (h / (h + 1 / 2)) := by unfold D0; ring
    have heq2 : M0 / (1 + N0 * a) = M0 * (1 / (1 + N0 * a)) := by ring
    dsimp [d0]; push_cast; rw [add_div, add_div, add_div, heq, heq2]; linarith only [hA_lo, e1, e2, e3]
  have hd1_ge : deficit h a ≤ (d1 : ℝ) / S := by
    unfold deficit
    have e1 := mulHi_sound hS (by unfold B0; norm_num) hB_hi hh_pos.le hh1
    have e2 := mulHi_sound hS (by unfold C0; norm_num) hC_hi (by positivity) hf1_ge
    have e3 := mulHi_sound hS (by unfold M0; norm_num) hM_hi hth_nn hth1
    have heq : C0 * h / (h + D0) = C0 * (h / (h + 1 / 2)) := by unfold D0; ring
    have heq2 : M0 / (1 + N0 * a) = M0 * (1 / (1 + N0 * a)) := by ring
    dsimp [d1]; push_cast; rw [add_div, add_div, add_div, heq, heq2]; linarith only [hA_hi, e1, e2, e3]
  have hd0_pos : 0 < d0 := by
    have hA : 0 < A_lo := Nat.div_pos (by linarith only [hS_ge2]) (by norm_num)
    exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left hA _) _) _
  have hd1_pos : 0 < d1 := by
    have hA : 0 < A_hi := Nat.div_pos (by linarith only [hS_ge2]) (by norm_num)
    exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left hA _) _) _
  -- Bounds on `kap`
  set kap0 := divLo S (mulLo S B_lo h0 + mulLo S C_lo (mulLo S f0 (S - f1))) d1
  set kap1 := Nat.min S (divHi S (mulHi S B_hi h1 + mulHi S C_hi (mulHi S f1 (S - f0))) d0)
  have hf_identity : h * deficit_h h = B0 * h + C0 * (h / (h + 1 / 2)) * (1 - h / (h + 1 / 2)) := by
    unfold deficit_h D0; field_simp; ring
  have hf1_le_S : f1 ≤ S := Nat.min_le_right _ _
  have hf0_le_S : f0 ≤ S := by
    exact Nat.div_le_of_le_mul (by
      have : h0 ≤ h0 + dHalfHi := Nat.le_add_right _ _
      exact Nat.mul_le_mul_right S this)
  have hkap0_le : (kap0 : ℝ) / S ≤ kap350 h a := by
    unfold kap350
    rw [hf_identity]
    have e1 := mulLo_sound hS hB_lo hh0
    have hsf1 : ((S - f1 : ℕ) : ℝ) / S ≤ 1 - h / (h + 1 / 2) := by
      rw [Nat.cast_sub hf1_le_S, sub_div, div_self hS'.ne']; linarith
    have e2 := mulLo_sound hS hf0_le hsf1
    have e3 := mulLo_sound hS hC_lo e2
    have hnum : ((mulLo S B_lo h0 + mulLo S C_lo (mulLo S f0 (S - f1)) : ℕ) : ℝ) / S
        ≤ B0 * h + C0 * (h / (h + 1 / 2)) * (1 - h / (h + 1 / 2)) := by
      push_cast; rw [add_div]; linarith
    exact divLo_sound hS hd1_pos (deficit_pos hh_pos.le ha_nonneg) hnum hd1_ge
  have hkap1_ge : kap350 h a ≤ (kap1 : ℝ) / S := by
    unfold kap350
    rw [hf_identity]
    have e1 := mulHi_sound hS (by unfold B0; norm_num) hB_hi hh_pos.le hh1
    have hsf0 : 1 - h / (h + 1 / 2) ≤ ((S - f0 : ℕ) : ℝ) / S := by
      rw [Nat.cast_sub hf0_le_S, sub_div, div_self hS'.ne']; linarith
    have hf_nn : 0 ≤ h / (h + 1 / 2) := by positivity
    have h1f_nn : 0 ≤ 1 - h / (h + 1 / 2) := by rw [sub_nonneg, div_le_one hf_val_pos]; linarith
    have e2 := mulHi_sound hS hf_nn hf1_ge h1f_nn hsf0
    have e3 := mulHi_sound hS (by unfold C0; norm_num) hC_hi (by positivity) e2
    have hnum : B0 * h + C0 * (h / (h + 1 / 2)) * (1 - h / (h + 1 / 2))
        ≤ ((mulHi S B_hi h1 + mulHi S C_hi (mulHi S f1 (S - f0)) : ℕ) : ℝ) / S := by
      push_cast; rw [add_div]; linarith
    have hdiv := divHi_sound hS hd0_pos (by unfold B0 C0; positivity) hnum hd0_le
    have hkap1_eq : (kap1 : ℝ) / S = min 1 ((divHi S (mulHi S B_hi h1 + mulHi S C_hi (mulHi S f1 (S - f0))) d0 : ℝ) / S) := by
      change (Nat.min S (divHi S (mulHi S B_hi h1 + mulHi S C_hi (mulHi S f1 (S - f0))) d0) : ℝ) / S = _
      rw [Nat.cast_min, div_eq_mul_inv (min _ _), min_mul_of_nonneg _ _ (inv_nonneg.2 hS'.le),
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_self hS'.ne']
    have hkap_le_one : kap350 h a ≤ 1 := (kap350_lt_one hh_pos.le ha_nonneg).le
    have hkap_eq : (B0 * h + C0 * (h / (h + 1 / 2)) * (1 - h / (h + 1 / 2))) / deficit h a = kap350 h a := by
      unfold kap350; rw [hf_identity]
    rw [hkap1_eq]
    exact le_min (hkap_eq.symm ▸ hkap_le_one) hdiv
  -- Upper bound `g2 ≥ 2 * (-deficit_a a)`
  set g2 : ℤ := Int.ofNat (mulHi S (2 * M_hi) (mulHi S N_hi (mulHi S th1 th1)))
  have hg2_ge : 2 * (-deficit_a a) ≤ (g2 : ℝ) / S := by
    unfold deficit_a
    have e_neg : 2 * -(-(M0 * N0) / (1 + N0 * a) ^ 2)
        = (2 * M0) * (N0 * ((1 / (1 + N0 * a)) * (1 / (1 + N0 * a)))) := by field_simp
    rw [e_neg]
    have e1 := mulHi_sound hS hth_nn hth1 hth_nn hth1
    have e2 := mulHi_sound hS (by unfold N0; norm_num) hN_hi (by positivity) e1
    have h2M : 2 * M0 ≤ ((2 * M_hi : ℕ) : ℝ) / S := by
      push_cast; rw [mul_div_assoc]; linarith only [hM_hi]
    have h2M_nn : 0 ≤ 2 * M0 := by unfold M0; norm_num
    have e3 := mulHi_sound hS h2M_nn h2M (by unfold N0; positivity) e2
    simpa [g2] using e3
  -- Bounds on `gx ≤ g := x * ((1 + h) + (s/x - 1) * (1/h + 2 + h))`
  set gx := mulLo S x0 (w0 + mulLo S psi (divLo S S h1 + 2 * S + h0))
  set gR := x * ((1 + h) + (sR (1 / (N : ℝ)) x / x - 1) * (1 / h + 2 + h))
  have hgx_eq : deficit h a * gR = deficit h a * (1 + h) * ((1 + h) * sR (1 / (N : ℝ)) x - x) / h := by
    dsimp [gR]; field_simp; ring
  have hgx_le : (gx : ℝ) / S ≤ gR := by
    have hinv_h1 : (divLo S S h1 : ℝ) / S ≤ 1 / h :=
      divLo_sound hS hh1_pos hh_pos (by rw [div_self hS'.ne']) hh1
    have hterm : ((divLo S S h1 + 2 * S + h0 : ℕ) : ℝ) / S ≤ 1 / h + 2 + h := by
      push_cast; rw [add_div, add_div, mul_div_cancel_right₀ _ hS'.ne']; linarith
    have hp := mulLo_sound hS hpsi_le hterm
    have hw : ((w0 + mulLo S psi (divLo S S h1 + 2 * S + h0) : ℕ) : ℝ) / S
        ≤ (1 + h) + (sR (1 / (N : ℝ)) x / x - 1) * (1 / h + 2 + h) := by
      dsimp [w0]; push_cast; rw [add_div, add_div, div_self hS'.ne']; linarith
    exact mulLo_sound hS hx0_le hw
  have hd_g1 : ((if S ≤ gx then Int.ofNat (mulLo S d0 (gx - S))
                  else -Int.ofNat (mulHi S d1 (S - gx))) : ℝ) / S ≤ deficit h a * (gR - 1) := by
    split_ifs with hsg
    · have hsub : ((gx - S : ℕ) : ℝ) / S ≤ gR - 1 := by
        rw [Nat.cast_sub hsg, sub_div, div_self hS'.ne']; linarith only [hgx_le]
      simpa using mulLo_sound hS hd0_le hsub
    · have hsg' : gx ≤ S := by omega
      rcases le_or_gt gR 1 with hgR1 | hgR1
      · have hsub : 1 - gR ≤ ((S - gx : ℕ) : ℝ) / S := by
          rw [Nat.cast_sub hsg', sub_div, div_self hS'.ne']; linarith only [hgx_le]
        have hmul := mulHi_sound hS (deficit_pos hh_pos.le ha_nonneg).le hd1_ge (sub_nonneg.2 hgR1) hsub
        rw [show (Int.ofNat (mulHi S d1 (S - gx)) : ℤ) = (mulHi S d1 (S - gx) : ℤ) from rfl, Int.cast_natCast, neg_div]
        have hstep : -(((mulHi S d1 (S - gx) : ℕ) : ℝ) / S) ≤ -(deficit h a * (1 - gR)) := neg_le_neg hmul
        linarith only [hstep, show deficit h a * (gR - 1) = -(deficit h a * (1 - gR)) by ring]
      · have hpos_rhs : 0 < deficit h a * (gR - 1) := mul_pos (deficit_pos hh_pos.le ha_nonneg) (sub_pos.2 hgR1)
        have hneg_lhs : ((-Int.ofNat (mulHi S d1 (S - gx)) : ℤ) : ℝ) / S ≤ 0 := by
          push_cast
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hS'.le
        simpa using hneg_lhs.trans hpos_rhs.le
  have hd_g2 : ((if S ≤ 2 * gx then Int.ofNat (mulLo S d0 (2 * gx - S))
                  else -Int.ofNat (mulHi S d1 (S - 2 * gx))) : ℝ) / S ≤ deficit h a * (2 * gR - 1) := by
    split_ifs with hsg
    · have hsub : ((2 * gx - S : ℕ) : ℝ) / S ≤ 2 * gR - 1 := by
        rw [Nat.cast_sub hsg, sub_div, div_self hS'.ne']; push_cast; rw [mul_div_assoc]; linarith only [hgx_le]
      simpa using mulLo_sound hS hd0_le hsub
    · have hsg' : 2 * gx ≤ S := by omega
      rcases le_or_gt (2 * gR) 1 with hgR1 | hgR1
      · have hsub : 1 - 2 * gR ≤ ((S - 2 * gx : ℕ) : ℝ) / S := by
          rw [Nat.cast_sub hsg', sub_div, div_self hS'.ne']; push_cast; rw [mul_div_assoc]; linarith only [hgx_le]
        have hmul := mulHi_sound hS (deficit_pos hh_pos.le ha_nonneg).le hd1_ge (sub_nonneg.2 hgR1) hsub
        rw [show (Int.ofNat (mulHi S d1 (S - 2 * gx)) : ℤ) = (mulHi S d1 (S - 2 * gx) : ℤ) from rfl, Int.cast_natCast, neg_div]
        have hstep : -(((mulHi S d1 (S - 2 * gx) : ℕ) : ℝ) / S) ≤ -(deficit h a * (1 - 2 * gR)) := neg_le_neg hmul
        linarith only [hstep, show deficit h a * (2 * gR - 1) = -(deficit h a * (1 - 2 * gR)) by ring]
      · have hpos_rhs : 0 < deficit h a * (2 * gR - 1) := mul_pos (deficit_pos hh_pos.le ha_nonneg) (sub_pos.2 hgR1)
        have hneg_lhs : ((-Int.ofNat (mulHi S d1 (S - 2 * gx)) : ℤ) : ℝ) / S ≤ 0 := by
          push_cast
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hS'.le
        simpa using hneg_lhs.trans hpos_rhs.le
  -- Bounds on `negC`, `c0`, `base`, `c1`, `c2`
  set mid := S / 2
  set mz := if z1 ≤ mid then z1 else if mid ≤ z0 then z0 else mid
  have hmz_le_S : mz ≤ S := by
    dsimp [mz, mid]
    split_ifs
    · exact hz1_le_S
    · have hz01 : (z0 : ℝ) / S ≤ (z1 : ℝ) / S := hz0_le.trans hz1_ge
      have : z0 ≤ z1 := by exact_mod_cast (div_le_div_iff_of_pos_right hS').1 hz01
      exact this.trans hz1_le_S
    · exact Nat.div_le_self S 2
  set negC : ℤ := Int.ofNat (((mz * (S - mz) + S - 1) / S * S + kLo - 1) / kLo)
  have hc_eq : cR (1 / (N : ℝ)) x = ((r * x) ^ 2 - r * x) / (1 + 1 / (N : ℝ)) := by
    have hcp := cR_pow hN1 hr_pos
    have hrp : r ^ (N + 1) = r * x := by dsimp [x]; ring
    rw [hcp, hrp]; field_simp
  have hnegC_le : -(negC : ℝ) / S ≤ cR (1 / (N : ℝ)) x := by
    have hmq := min_q_le hS hSeven hz1_le_S hz0_le hz1_ge
    have hC_geq : (mz : ℝ) * ((S - mz : ℕ) : ℝ) / (S ^ 2) ≥ -(cR (1 / (N : ℝ)) x * (1 + 1 / (N : ℝ))) := by
      rw [hc_eq, div_mul_cancel₀ _ (by positivity)]; linarith
    exact hnegC_bound mz hmz_le_S (cR (1 / (N : ℝ)) x) hC_geq
  -- Connect `ok1 || ok2 = true` via `qPos_sound`
  have hP_eq : PP350 x (sR (1 / (N : ℝ)) x) (cR (1 / (N : ℝ)) x) h a T
      = (cR (1 / (N : ℝ)) x + 1 / x - 1)
        + (deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h
            + kap350 h a * (1 / x) - kap350 h a * (1 + h)) * T
        + (deficit h a * (2 * gR - 1) + cR (1 / (N : ℝ)) x - 2 * (-deficit_a a)) * T ^ 2
        + (deficit h a * gR) * T ^ 3 := by
    unfold PP350
    have h1 : deficit h a * (1 + h) * ((1 + h) * sR (1 / (N : ℝ)) x - x) / h = deficit h a * gR :=
      hgx_eq.symm
    dsimp only; rw [h1]; ring
  set c0Z : ℤ := Int.ofNat invX1Lo - Int.ofNat S - negC
  set dg1Z : ℤ := if S ≤ gx then Int.ofNat (mulLo S d0 (gx - S)) else -Int.ofNat (mulHi S d1 (S - gx))
  set dg2Z : ℤ := if S ≤ 2 * gx then Int.ofNat (mulLo S d0 (2 * gx - S)) else -Int.ofNat (mulHi S d1 (S - 2 * gx))
  set baseZ : ℤ := dg1Z - 2 * negC - Int.ofNat h1
  set c1Z : ℤ := baseZ + Int.ofNat (mulLo S kap0 invX1Lo) - Int.ofNat (mulHi S kap1 w1)
  set c2Z : ℤ := dg2Z - negC - g2
  have hnegC_le' : -((negC : ℝ) / S) ≤ cR (1 / (N : ℝ)) x := by
    simpa [neg_div] using hnegC_le
  have hd_g1' : (dg1Z : ℝ) / S ≤ deficit h a * (gR - 1) := by
    dsimp [dg1Z]; split_ifs with h <;> simpa [h] using hd_g1
  have hd_g2' : (dg2Z : ℝ) / S ≤ deficit h a * (2 * gR - 1) := by
    dsimp [dg2Z]; split_ifs with h <;> simpa [h] using hd_g2
  have hc0_le : (c0Z : ℝ) / S ≤ cR (1 / (N : ℝ)) x + 1 / x - 1 := by
    dsimp [c0Z]; push_cast; rw [sub_div, sub_div, div_self hS'.ne']
    linarith only [hinvX1, hnegC_le']
  have hbase_le : (baseZ : ℝ) / S ≤ deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h := by
    dsimp [baseZ]; push_cast; rw [sub_div, sub_div, mul_div_assoc]
    linarith only [hd_g1', hnegC_le', hh1]
  have hkw_ge : kap350 h a * (1 + h) ≤ (mulHi S kap1 w1 : ℝ) / S := by
    have hw1_ge : 1 + h ≤ (w1 : ℝ) / S := by dsimp [w1]; push_cast; rw [add_div, div_self hS'.ne']; linarith
    exact mulHi_sound hS (kap350_nonneg hh_pos.le ha_nonneg) hkap1_ge (by linarith) hw1_ge
  have hc1_le : (c1Z : ℝ) / S ≤ deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h
      + kap350 h a * (1 / x) - kap350 h a * (1 + h) := by
    have hkx := mulLo_sound hS hkap0_le hinvX1
    dsimp [c1Z]; push_cast; rw [sub_div, add_div]; linarith only [hbase_le, hkx, hkw_ge]
  have hc2_le : (c2Z : ℝ) / S ≤ deficit h a * (2 * gR - 1) + cR (1 / (N : ℝ)) x - 2 * (-deficit_a a) := by
    dsimp [c2Z]; push_cast; rw [sub_div, sub_div]; linarith only [hd_g2', hnegC_le', hg2_ge]
  have hal_nn : 0 ≤ deficit h a * gR := by
    have hd_p := deficit_pos hh_pos.le ha_nonneg
    have hs_ge_x : x ≤ sR (1 / (N : ℝ)) x := by
      calc x = sR 0 x := sR_zero.symm
        _ ≤ _ := sR_mono le_rfl (by positivity) hx_pos
    have : 0 ≤ deficit h a * (1 + h) * ((1 + h) * sR (1 / (N : ℝ)) x - x) / h := by
      have : 0 ≤ (1 + h) * sR (1 / (N : ℝ)) x - x := by nlinarith only [hh_pos, hs_ge_x, hx_pos]
      positivity
    linarith only [hgx_eq, this]
  have htest_or : (decide (0 < c0Z ∧ 0 ≤ c2Z ∧ (0 ≤ c1Z ∨ c1Z * c1Z < 4 * c0Z * c2Z))
      || decide (0 < c0Z ∧ 0 ≤ c2Z + 2 * Int.ofNat (sqrtLo S (mulLo S
          (B_lo + mulLo S C_lo (mulLo S dHalfLo (mulLo S (divLo S S (h1 + dHalfHi)) (divLo S S (h1 + dHalfHi)))))
          (mulLo S h0 w0 + mulLo S (mulLo S w0 w0) psi))) ∧
          (0 ≤ baseZ - Int.ofNat (mulHi S kap1 w1) ∨
           (baseZ - Int.ofNat (mulHi S kap1 w1)) * (baseZ - Int.ofNat (mulHi S kap1 w1)) <
           4 * c0Z * (c2Z + 2 * Int.ofNat (sqrtLo S (mulLo S
             (B_lo + mulLo S C_lo (mulLo S dHalfLo (mulLo S (divLo S S (h1 + dHalfHi)) (divLo S S (h1 + dHalfHi)))))
             (mulLo S h0 w0 + mulLo S (mulLo S w0 w0) psi))))))) = true := by
    simpa [c0Z, dg1Z, dg2Z, baseZ, c1Z, c2Z, negC, mid, mz, gx, invX1Lo, psi, psiNum,
      eLoS, kLo, kHi, z0, z1, dHalfLo, dHalfHi, f0, f1, A_lo, A_hi, B_lo, B_hi, C_lo, C_hi,
      M_lo, M_hi, N_hi, d0, d1, kap0, kap1, g2, hh1_pos.ne'] using h_test
  rw [Bool.or_eq_true] at htest_or
  rw [hP_eq]
  rcases htest_or with hok1 | hok2
  · have hq := qPos_sound hS hok1 hc0_le hc1_le hc2_le hT
    have ht3 : 0 ≤ (deficit h a * gR) * T ^ 3 := by positivity
    linarith
  · set z := divLo S S (h1 + dHalfHi)
    set m := mulLo S (B_lo + mulLo S C_lo (mulLo S dHalfLo (mulLo S z z)))
                     (mulLo S h0 w0 + mulLo S (mulLo S w0 w0) psi)
    set root := sqrtLo S m
    have hz_le : (z : ℝ) / S ≤ 1 / (h + 1 / 2) :=
      divLo_sound hS (by omega) hf_val_pos (by rw [div_self hS'.ne']) (by push_cast; rw [add_div]; linarith)
    have hdh_lo : ((B_lo + mulLo S C_lo (mulLo S dHalfLo (mulLo S z z)) : ℕ) : ℝ) / S ≤ deficit_h h := by
      unfold deficit_h
      have e1 := mulLo_sound hS hz_le hz_le
      have e2 := mulLo_sound hS hdHalf_lo e1
      have e3 := mulLo_sound hS hC_lo e2
      have heq : C0 * D0 / (h + D0) ^ 2 = C0 * (1 / 2 * (1 / (h + 1 / 2) * (1 / (h + 1 / 2)))) := by
        unfold D0; field_simp
      push_cast; rw [add_div, heq]; linarith only [e3, hB_lo]
    have hw0_le : (w0 : ℝ) / S ≤ 1 + h := by dsimp [w0]; push_cast; rw [add_div, div_self hS'.ne']; linarith only [hh0]
    have hg_term_lo : ((mulLo S h0 w0 + mulLo S (mulLo S w0 w0) psi : ℕ) : ℝ) / S
        ≤ gR * h / x := by
      have e1 := mulLo_sound hS hh0 hw0_le
      have e2 := mulLo_sound hS hw0_le hw0_le
      have e3 := mulLo_sound hS e2 hpsi_le
      have heq : gR * h / x = h * (1 + h) + ((1 + h) * (1 + h)) * (sR (1 / (N : ℝ)) x / x - 1) := by
        dsimp [gR]; field_simp; ring
      push_cast; rw [add_div, heq]; linarith only [e1, e3]
    have hm_le : (m : ℝ) / S ≤ (deficit h a * gR) * (kap350 h a / x) := by
      have e1 := mulLo_sound hS hdh_lo hg_term_lo
      have heq : deficit_h h * (gR * h / x) = (deficit h a * gR) * (kap350 h a / x) := by
        unfold kap350; have hdne := (deficit_pos hh_pos.le ha_nonneg).ne'; field_simp [hdne]
      linarith
    have hroot_le : (root : ℝ) / S ≤ Real.sqrt ((deficit h a * gR) * (kap350 h a / x)) :=
      sqrtLo_sound hS hm_le
    have hamgm : 2 * ((root : ℝ) / S) * T ^ 2 ≤ (kap350 h a / x) * T + (deficit h a * gR) * T ^ 3 := by
      set Rr : ℝ := (root : ℝ) / S
      set alR : ℝ := deficit h a * gR
      set kR : ℝ := kap350 h a / x
      have hRr_nn : 0 ≤ Rr := by dsimp [Rr]; positivity
      have hkR_nn : 0 ≤ kR := div_nonneg (kap350_nonneg hh_pos.le ha_nonneg) hx_pos.le
      have hsq : Rr ^ 2 ≤ alR * kR := (Real.le_sqrt hRr_nn (mul_nonneg hal_nn hkR_nn)).1 hroot_le
      have hquad : 0 ≤ alR * T ^ 2 - 2 * Rr * T + kR := by
        rcases eq_or_lt_of_le hal_nn with heq0 | hpos_al
        · have h0 : Rr ^ 2 ≤ 0 := by rw [← heq0, zero_mul] at hsq; exact hsq
          have hr0 : Rr = 0 := by nlinarith only [h0, sq_nonneg Rr]
          rw [hr0, ← heq0]; linarith only [hkR_nn]
        · have hid : alR * (alR * T ^ 2 - 2 * Rr * T + kR) = (alR * T - Rr) ^ 2 + (alR * kR - Rr ^ 2) := by ring
          have hprod_nn : 0 ≤ alR * (alR * T ^ 2 - 2 * Rr * T + kR) := by
            rw [hid]; exact add_nonneg (sq_nonneg _) (sub_nonneg.2 hsq)
          exact nonneg_of_mul_nonneg_right hprod_nn hpos_al
      have hmulT := mul_le_mul_of_nonneg_right hquad hT
      linarith only [hmulT]
    have hc1_d2 : ((baseZ - Int.ofNat (mulHi S kap1 w1) : ℤ) : ℝ) / S
        ≤ deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h - kap350 h a * (1 + h) := by
      simp only [Int.cast_sub, Int.cast_natCast, sub_div]; exact sub_le_sub hbase_le hkw_ge
    have hc2_d2 : ((c2Z + 2 * Int.ofNat root : ℤ) : ℝ) / S
        ≤ deficit h a * (2 * gR - 1) + cR (1 / (N : ℝ)) x - 2 * (-deficit_a a) + 2 * ((root : ℝ) / S) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, add_div, mul_div_assoc]
      exact add_le_add_left hc2_le _
    have hq := qPos_sound hS hok2 hc0_le hc1_d2 hc2_d2 hT
    have hid1 : (kap350 h a * (1 / x)) * T = (kap350 h a / x) * T := by ring
    have hid2 : (deficit h a * (2 * gR - 1) + cR (1 / (N : ℝ)) x - 2 * (-deficit_a a) + 2 * ((root : ℝ) / S)) * T ^ 2
        = (deficit h a * (2 * gR - 1) + cR (1 / (N : ℝ)) x - 2 * (-deficit_a a)) * T ^ 2 + 2 * ((root : ℝ) / S) * T ^ 2 := by ring
    have hid3 : (deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h + kap350 h a * (1 / x) - kap350 h a * (1 + h)) * T
        = (deficit h a * (gR - 1) + 2 * cR (1 / (N : ℝ)) x - h - kap350 h a * (1 + h)) * T + (kap350 h a * (1 / x)) * T := by ring
    linarith only [hq, hamgm, hid1, hid2, hid3]

/-- Soundness of the recursive 3D interval checker `chk350`. -/
theorem chk350_sound {S N : ℕ} (hS : 2 ≤ S) (hSeven : S % 2 = 0) (hN : N < 1024) :
    ∀ (depth r0 r1 h0 h1 th0 th1 : ℕ),
    chk350 S N depth r0 r1 h0 h1 th0 th1 = true →
    ∀ {r h a T : ℝ},
    (r0 : ℝ) / S ≤ r → r ≤ (r1 : ℝ) / S →
    (h0 : ℝ) / S ≤ h → h ≤ (h1 : ℝ) / S → 0 < h →
    0 ≤ a →
    (th0 : ℝ) / S ≤ 1 / (1 + N0 * a) →
    1 / (1 + N0 * a) ≤ (th1 : ℝ) / S →
    0 ≤ T →
    0 < PP350 (r ^ N) (sR (1 / (N : ℝ)) (r ^ N)) (cR (1 / (N : ℝ)) (r ^ N)) h a T := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ hc; exact absurd hc (by simp [chk350])
  | succ depth ih =>
    intro r0 r1 h0 h1 th0 th1 hc r h a T hr0 hr1 hh0 hh1 hh_pos ha hth0 hth1 hT
    unfold chk350 at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with ht | hrec
    · exact test350_sound hS hSeven hN ht hr0 hr1 hh0 hh1 hh_pos ha hth0 hth1 hT
    · by_cases c1 : N * (r1 - r0) * S ≥ (h1 - h0) * r1 ∧ N * (r1 - r0) * S ≥ (th1 - th0) * r1 * 2
      · rw [ite_eq_left c1] at hrec
        obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp hrec
        rcases le_total r ((((r0 + r1) / 2 : ℕ) : ℝ) / S) with gm | gm
        · exact ih r0 ((r0 + r1) / 2) h0 h1 th0 th1 g1 hr0 gm hh0 hh1 hh_pos ha hth0 hth1 hT
        · exact ih ((r0 + r1) / 2) r1 h0 h1 th0 th1 g2 gm hr1 hh0 hh1 hh_pos ha hth0 hth1 hT
      · rw [ite_eq_right c1] at hrec
        by_cases c2 : h1 - h0 ≥ (th1 - th0) * 2
        · rw [ite_eq_left c2] at hrec
          obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp hrec
          rcases le_total h ((((h0 + h1) / 2 : ℕ) : ℝ) / S) with gm | gm
          · exact ih r0 r1 h0 ((h0 + h1) / 2) th0 th1 g1 hr0 hr1 hh0 gm hh_pos ha hth0 hth1 hT
          · exact ih r0 r1 ((h0 + h1) / 2) h1 th0 th1 g2 hr0 hr1 gm hh1 hh_pos ha hth0 hth1 hT
        · rw [ite_eq_right c2] at hrec
          obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp hrec
          rcases le_total (1 / (1 + N0 * a)) ((((th0 + th1) / 2 : ℕ) : ℝ) / S) with gm | gm
          · exact ih r0 r1 h0 h1 th0 ((th0 + th1) / 2) g1 hr0 hr1 hh0 hh1 hh_pos ha hth0 gm hT
          · exact ih r0 r1 h0 h1 ((th0 + th1) / 2) th1 g2 hr0 hr1 hh0 hh1 hh_pos ha gm hth1 hT

/-! ### 10. Main conditional certificate theorem for all `1 ≤ N ≤ 350` -/

/-- **Pointwise certificate for `1 ≤ N ≤ 350`**, conditional on the compact-box positivity
hypothesis `hbox` (`r ∈ (1/3, 1)`, `h ∈ (0, 20)`, `a > 0`), which is verified in IEEE float64
over ~8.3M sub-boxes by `scripts/check_kyle_uniqueness_350.py`. -/
theorem certificate350_nat {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 350)
    (hbox : ∀ r h a : ℝ, 1 / 3 < r → r < 1 → 0 < h → h < 20 → 0 < a →
      0 < PP350 (r ^ 350) (sR (1 / 350) (r ^ 350)) (cR (1 / 350) (r ^ 350))
            h a (a * h / deficit h a))
    {v y x : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : v ≠ 0) :
    0 ≤ FF350 (1 / (N : ℝ)) v y x ∧ (FF350 (1 / (N : ℝ)) v y x = 0 → 0 < v ∧ y = v ∧ x = 1) := by
  have he : (1 / 350 : ℝ) ≤ 1 / (N : ℝ) := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast h1
    have hN350 : (N : ℝ) ≤ 350 := by exact_mod_cast h2
    exact one_div_le_one_div_of_le hN' hN350
  have he0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hs : x ≤ sR (1 / (N : ℝ)) x := by
    calc x = sR 0 x := sR_zero.symm
      _ ≤ _ := sR_mono le_rfl he0 hx
  have hC : x ^ 2 - x ≤ cR (1 / (N : ℝ)) x := by
    rw [← cR_zero]; exact cR_mono le_rfl he0 hx
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have : 0 < FF350 (1 / (N : ℝ)) v y x := by
      unfold FF350 Gv350 Gy350 G350
      rw [ite_eq_left hneg.le, ite_eq_left hneg.le, ite_eq_left hneg.le]
      exact case_neg350 hx hs hC hneg hy
    exact ⟨this.le, fun h => absurd h this.ne'⟩
  · rcases le_or_gt y v with hyv | hyv
    · have := case_low350 hx hs hC hy hyv
      unfold FF350 Gv350 Gy350 G350
      rw [ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos),
        ite_eq_left hyv, ite_eq_left hyv, ite_eq_left hyv]
      exact ⟨this.1, fun h => ⟨hpos, this.2 h⟩⟩
    · have : 0 < FF350 (1 / (N : ℝ)) v y x := by
        have mono : FF350 (1 / 350) v y x ≤ FF350 (1 / (N : ℝ)) v y x := by
          have a := sR_mono (by norm_num) he hx
          have b := cR_mono (by norm_num) he hx
          have : y ^ 2 * sR (1 / 350) x ≤ y ^ 2 * sR (1 / (N : ℝ)) x := by gcongr
          unfold FF350; linarith
        refine lt_of_lt_of_le ?_ mono
        have hhigh := case_high350 (e := (1 / 350 : ℝ)) hx hpos hyv
        dsimp only at hhigh
        set h := y / v - 1
        set a := v ^ 2
        set T := v * (y - v) / deficit h a
        have hh : 0 < h := by dsimp [h]; rw [sub_pos, one_lt_div hpos]; exact hyv
        have ha : 0 < a := sq_pos_of_pos hpos
        have hTeq : T = a * h / deficit h a := by dsimp [T, a, h]; field_simp
        have hT : 0 < T := by
          rw [hTeq]; exact div_pos (mul_pos ha hh) (deficit_pos hh.le ha.le)
        have hden : 0 < (1 + T) ^ 2 := by positivity
        have hPP : 0 < PP350 x (sR (1 / 350) x) (cR (1 / 350) x) h a T := by
          rcases le_or_gt 1 x with hx1 | hx1
          · rw [hTeq]
            exact reg_x_ge_1 hx1
              (le_trans (le_of_eq sR_zero.symm) (sR_mono le_rfl (by norm_num) hx))
              (le_trans (le_of_eq cR_zero.symm) (cR_mono le_rfl (by norm_num) hx)) hh ha
          · rcases le_or_gt 20 h with hh20 | hh20
            · exact reg_h_ge_20 hx hx1
                (le_trans (le_of_eq sR_zero.symm) (sR_mono le_rfl (by norm_num) hx))
                (le_trans (le_of_eq cR_zero.symm) (cR_mono le_rfl (by norm_num) hx)) hh20 ha hT
            · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ x = r ^ 350 :=
                ⟨x ^ ((1 : ℝ) / 350), by positivity, by
                  rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num⟩
              have hr1 : r < 1 := by
                by_contra hc; exact absurd (one_le_pow₀ (n := 350) (not_lt.1 hc)) (not_le.2 hx1)
              rcases le_or_gt r (1 / 3) with hr3 | hr3
              · exact reg_r_le_third hr hr3 hh hh20 ha hT
              · rw [hTeq]; exact hbox r h a hr3 hr1 hh hh20 ha
        nlinarith
      exact ⟨this.le, fun h => absurd h this.ne'⟩

end V77Kyle350
