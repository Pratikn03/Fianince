import Mathlib

/-!
# Partial-Closure Theorems for Paper 1 (Theorem 3.5, Theorem 5.3, Proposition S10.1)

This module closes paper-only analytic and algebraic steps flagged in Online Supplement
Table S24:
1. **Main Theorem 3.5 (`thm_eqreduced`) parts (ii)–(iv)**:
   - Transmission-zero non-cancellation at distinct memory rates `r_i` (`thm35_ii_transmission_zero_noncancel`)
   - Exact bijection and inverse between primitive weights `w` and effective weights `w_tilde`
     (`thm35_iii_upsilon_bijection`, `thm35_iii_D_from_phi0`)
   - Lipschitz upper-bound transfer `|w_A_i - w_B_i| ≤ (1 / μ) |w_tilde_A_i - w_tilde_B_i|`
     (`thm35_iv_weight_lipschitz_transfer`)
2. **Main Theorem 5.3 (`n:eqcut`)**:
   - Lower bound `S_M(1) ≥ ∑ w_i` (`thm53_SM_one_ge_Wmin`)
   - Existence of a greatest (principal) equilibrium root on `[d0, 1]` via IVT + `csSup`
     (`thm53_largest_root_exists`, `thm53_F_theta_at_one_pos`)
3. **Online Supplement Proposition S10.1 (`prop:principalbarrier`)**:
   - Mean-value-theorem slope lower bound `ν |x - y| ≤ |F x - F y|` (`propS10_1_mvt_slope_bound`)
   - Principal-root separation `|D_A - D_B| ≤ e / ν` (`propS10_1_root_diff_bound`)
   - Lipschitz stability of `a*(D) = a_bar / D` and `Υ_D(r) = (D - a_bar)/(D - r)`
     (`propS10_1_a_star_lipschitz`, `propS10_1_upsilon_lipschitz`)
   - Resolvent difference identity `B_A - B_B = B_A * (Φ_A - Φ_B) * B_B` (`propS10_1_resolvent_identity`)
-/

namespace CurrentMM

open Set Real

/-! ## 1. Main Theorem 3.5 (ii)–(iv): Transmission Zeros, Bijection, Lipschitz Transfer -/

/-- Effective rescaling factor `Υ_D(r) = (D - a_bar) / (D - r)`. -/
noncomputable def upsilonFactor (a_bar D r : ℝ) : ℝ :=
  (D - a_bar) / (D - r)

/-- **Theorem 3.5(ii) (Transmission-zero non-cancellation):**
When memory rates `r_i` are pairwise distinct, `w_i > 0`, and `D > max a_bar r_i`,
the effective numerator polynomial `∑ j, w_tilde j * ∏ m ≠ j, (z - r m)` evaluated at `z = r i`
equals `w_tilde i * ∏ m ≠ i, (r i - r m) ≠ 0`, so `r i` is a transmission zero that never
cancels with the denominator. -/
theorem thm35_ii_transmission_zero_noncancel {K : ℕ}
    (r w : Fin K → ℝ) (a_bar D : ℝ)
    (hr_inj : Function.Injective r)
    (hw : ∀ j, 0 < w j)
    (hDa : a_bar < D)
    (hDr : ∀ j, r j < D)
    (i : Fin K) :
    (∑ j : Fin K, (w j * upsilonFactor a_bar D (r j)) *
      (∏ m ∈ Finset.univ.erase j, (r i - r m))) ≠ 0 := by
  have hsum :
      (∑ j : Fin K, (w j * upsilonFactor a_bar D (r j)) *
        (∏ m ∈ Finset.univ.erase j, (r i - r m))) =
      (w i * upsilonFactor a_bar D (r i)) * (∏ m ∈ Finset.univ.erase i, (r i - r m)) := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hji
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hprod : (∏ m ∈ Finset.univ.erase j, (r i - r m)) = 0 :=
        Finset.prod_eq_zero hi_mem (sub_self (r i))
      simp [hprod]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not
  rw [hsum]
  have hwtilde_pos : 0 < w i * upsilonFactor a_bar D (r i) := by
    unfold upsilonFactor
    exact mul_pos (hw i) (div_pos (sub_pos.mpr hDa) (sub_pos.mpr (hDr i)))
  have hprod_ne : (∏ m ∈ Finset.univ.erase i, (r i - r m)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    exact sub_ne_zero.mpr (fun h => hmi (hr_inj h.symm))
  exact mul_ne_zero hwtilde_pos.ne' hprod_ne

/-- **Theorem 3.5(iii) (Exact `Υ_D` bijection):**
For `D > max a_bar r_i`, `w_tilde_i = w_i * Υ_D(r_i)` and `w_i = w_tilde_i * (D - r_i) / (D - a_bar)`
are exact mutual inverses. -/
theorem thm35_iii_upsilon_bijection (a_bar D r w w_tilde : ℝ)
    (hDa : D - a_bar ≠ 0) (hDr : D - r ≠ 0) :
    (w_tilde = w * upsilonFactor a_bar D r ↔ w = w_tilde * ((D - r) / (D - a_bar))) := by
  unfold upsilonFactor
  constructor <;> intro h <;> rw [h] <;> field_simp [hDa, hDr]

/-- **Theorem 3.5(iii) (Root recovery from `φ_0`):**
`φ_0 = 1 + a_bar - D ↔ D = 1 + a_bar - φ_0`. -/
theorem thm35_iii_D_from_phi0 (a_bar D phi0 : ℝ) :
    phi0 = 1 + a_bar - D ↔ D = 1 + a_bar - phi0 := by
  constructor <;> intro h <;> linarith

/-- **Theorem 3.5(iv) (Upper-bound Lipschitz weight transfer):**
If `0 ≤ r ≤ D ≤ 1` and `D - a_bar ≥ μ > 0`, then recovering primitive weights `w_i`
from effective weights `w_tilde_i` amplifies `L^∞` weight errors by at most `1 / μ`. -/
theorem thm35_iv_weight_lipschitz_transfer (a_bar D r μ wA_tilde wB_tilde : ℝ)
    (hD1 : D ≤ 1) (hr0 : 0 ≤ r) (hrD : r ≤ D) (hμ_pos : 0 < μ) (hDa_μ : μ ≤ D - a_bar) :
    |wA_tilde * ((D - r) / (D - a_bar)) - wB_tilde * ((D - r) / (D - a_bar))| ≤
      (1 / μ) * |wA_tilde - wB_tilde| := by
  have hDa_pos : 0 < D - a_bar := lt_of_lt_of_le hμ_pos hDa_μ
  have hDr_nonneg : 0 ≤ D - r := sub_nonneg.mpr hrD
  have hDr_le1 : D - r ≤ 1 := by linarith
  have hfactor : (D - r) / (D - a_bar) ≤ 1 / μ :=
    (div_le_div_iff₀ hDa_pos hμ_pos).mpr (by nlinarith)
  have hfactor_nonneg : 0 ≤ (D - r) / (D - a_bar) := div_nonneg hDr_nonneg hDa_pos.le
  rw [← sub_mul, abs_mul, abs_of_nonneg hfactor_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)

/-! ## 2. Main Theorem 5.3: `S_M(1) ≥ W_min` and Largest-Root Existence -/

/-- **Theorem 5.3 (`S_M(1) ≥ s_0`):**
For nonnegative weights `w_i ≥ 0` and memory rates `r_i ∈ [0, 1)`, `S_M(1) ≥ ∑ w_i`. -/
theorem thm53_SM_one_ge_Wmin {K : ℕ} (r w : Fin K → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : Fin K, w i) ≤ ∑ i : Fin K, w i / (1 - r i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1r_pos : 0 < 1 - r i := sub_pos.mpr (hr1 i)
  have h1r_le1 : 1 - r i ≤ 1 := sub_le_self 1 (hr0 i)
  rw [le_div_iff₀ h1r_pos]
  nlinarith [hw i]

/-- **Theorem 5.3 (Existence of the largest / principal equilibrium root):**
If `F : ℝ → ℝ` is continuous on `[d0, 1]` with `d0 < 1`, `F d0 < 0`, and `0 < F 1`,
then the root set `{D ∈ [d0, 1] | F D = 0}` is nonempty and attains its maximum `D* ∈ (d0, 1)`. -/
theorem thm53_largest_root_exists (F : ℝ → ℝ) (d0 : ℝ) (hd0 : d0 < 1)
    (hcont : ContinuousOn F (Set.Icc d0 1))
    (hneg : F d0 < 0) (hpos : 0 < F 1) :
    ∃ D_star : ℝ, IsGreatest {D ∈ Set.Icc d0 1 | F D = 0} D_star ∧ D_star ∈ Set.Ioo d0 1 := by
  let Z : Set ℝ := {D ∈ Set.Icc d0 1 | F D = 0}
  have h0_mem : 0 ∈ F '' Set.Icc d0 1 := by
    refine intermediate_value_Icc hd0.le hcont ?_
    exact ⟨hneg.le, hpos.le⟩
  rcases h0_mem with ⟨D0, hD0_mem, hFD0⟩
  have hZ_nonempty : Z.Nonempty := ⟨D0, hD0_mem, hFD0⟩
  have hZ_bdd : BddAbove Z := ⟨1, fun _ hx => hx.1.2⟩
  have hZ_closed : IsClosed Z :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsup_mem : sSup Z ∈ Z := hZ_closed.csSup_mem hZ_nonempty hZ_bdd
  refine ⟨sSup Z, ⟨hsup_mem, fun _ hx => le_csSup hZ_bdd hx⟩, ?_⟩
  have hne_d0 : sSup Z ≠ d0 := fun h => by
    have := hsup_mem.2
    rw [h] at this
    linarith
  have hne_1 : sSup Z ≠ 1 := fun h => by
    have := hsup_mem.2
    rw [h] at this
    linarith
  exact ⟨lt_of_le_of_ne hsup_mem.1.1 hne_d0.symm, lt_of_le_of_ne hsup_mem.1.2 hne_1⟩

/-- **Theorem 5.3 endpoint sign at `D = 1`:**
For `F(D; θ) = D - 1 + θ * κ_1 * S_1`, `F(1; θ) = θ * κ_1 * S_1 > 0` when `θ, κ_1, S_1 > 0`. -/
theorem thm53_F_theta_at_one_pos (θ κ1 S1 : ℝ) (hθ : 0 < θ) (hκ : 0 < κ1) (hS : 0 < S1) :
    0 < (1 : ℝ) - 1 + θ * κ1 * S1 := by
  nlinarith [mul_pos (mul_pos hθ hκ) hS]

/-! ## 3. Online Supplement Proposition S10.1 (`prop:principalbarrier`) -/

/-- **Proposition S10.1 (MVT slope lower bound):**
If `F` has derivative `F' x ≥ ν` at every `x ∈ [a, b]`, then `ν * |x - y| ≤ |F x - F y|`
for all `x, y ∈ [a, b]`. -/
theorem propS10_1_mvt_slope_bound (F F' : ℝ → ℝ) (a b ν : ℝ)
    (hν : 0 ≤ ν)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hslope : ∀ x ∈ Set.Icc a b, ν ≤ F' x) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ν * |x - y| ≤ |F x - F y| := by
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    have hle : ν * (y - x) ≤ F y - F x := by
      have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
      exact hconv.mul_sub_le_image_sub_of_le_deriv
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hderiv z (interior_subset hz)).deriv]; exact hslope z (interior_subset hz))
        x hx y hy hxy
    have hF_nonneg : 0 ≤ F y - F x := le_trans (mul_nonneg hν (sub_nonneg.mpr hxy)) hle
    rw [abs_sub_comm, abs_of_nonneg hF_nonneg]
    exact hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hle : ν * (x - y) ≤ F x - F y := by
      have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
      exact hconv.mul_sub_le_image_sub_of_le_deriv
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hderiv z (interior_subset hz)).deriv]; exact hslope z (interior_subset hz))
        y hy x hx hyx
    have hF_nonneg : 0 ≤ F x - F y := le_trans (mul_nonneg hν (sub_nonneg.mpr hyx)) hle
    rw [abs_of_nonneg hF_nonneg]
    exact hle

/-- **Proposition S10.1 (Principal-root separation):**
If `F_A D_A = 0`, `F_B D_B = 0`, `|F_A D_B - F_B D_B| ≤ e`, and `ν * |D_A - D_B| ≤ |F_A D_A - F_A D_B|`
with `ν > 0`, then `|D_A - D_B| ≤ e / ν`. -/
theorem propS10_1_root_diff_bound (F_A F_B : ℝ → ℝ) (D_A D_B e ν : ℝ)
    (hν : 0 < ν)
    (hFA : F_A D_A = 0) (hFB : F_B D_B = 0)
    (hdiff : |F_A D_B - F_B D_B| ≤ e)
    (hslope : ν * |D_A - D_B| ≤ |F_A D_A - F_A D_B|) :
    |D_A - D_B| ≤ e / ν := by
  have h1 : |F_A D_A - F_A D_B| = |F_A D_B - F_B D_B| := by
    rw [hFA, hFB, zero_sub, sub_zero, abs_neg]
  rw [h1] at hslope
  rw [le_div_iff₀ hν]
  linarith

/-- **Proposition S10.1 (Lipschitz bound on `a*(D) = a_bar / D`):** -/
theorem propS10_1_a_star_lipschitz (a_bar D_A D_B μ : ℝ)
    (ha : 0 ≤ a_bar) (hμ : 0 < μ) (hDA : μ ≤ D_A) (hDB : μ ≤ D_B) :
    |a_bar / D_A - a_bar / D_B| ≤ (a_bar / μ ^ 2) * |D_A - D_B| := by
  have hDA_pos : 0 < D_A := lt_of_lt_of_le hμ hDA
  have hDB_pos : 0 < D_B := lt_of_lt_of_le hμ hDB
  have hEq : a_bar / D_A - a_bar / D_B = a_bar * (D_B - D_A) / (D_A * D_B) := by
    field_simp [hDA_pos.ne', hDB_pos.ne']
  rw [hEq, abs_div, abs_mul, abs_of_nonneg ha, abs_sub_comm,
      abs_of_pos (mul_pos hDA_pos hDB_pos)]
  have hden : μ ^ 2 ≤ D_A * D_B := by nlinarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (abs_nonneg _)) (pow_pos hμ 2) hden

/-- **Proposition S10.1 (Lipschitz bound on `Υ_D(r) = (D - a_bar)/(D - r)`):**
When `D_A - r ≥ μ > 0`, `D_B - r ≥ μ > 0`, and `|r - a_bar| ≤ 1`,
`|Υ_{D_A}(r) - Υ_{D_B}(r)| ≤ μ⁻² |D_A - D_B|`. -/
theorem propS10_1_upsilon_lipschitz (a_bar D_A D_B r μ : ℝ)
    (hμ : 0 < μ) (hAr : μ ≤ D_A - r) (hBr : μ ≤ D_B - r) (hra : |r - a_bar| ≤ 1) :
    |upsilonFactor a_bar D_A r - upsilonFactor a_bar D_B r| ≤
      (1 / μ ^ 2) * |D_A - D_B| := by
  unfold upsilonFactor
  have hAr_pos : 0 < D_A - r := lt_of_lt_of_le hμ hAr
  have hBr_pos : 0 < D_B - r := lt_of_lt_of_le hμ hBr
  have hEq : (D_A - a_bar) / (D_A - r) - (D_B - a_bar) / (D_B - r) =
      (a_bar - r) * (D_A - D_B) / ((D_A - r) * (D_B - r)) := by
    field_simp [hAr_pos.ne', hBr_pos.ne']
    ring
  rw [hEq, abs_div, abs_mul, abs_of_pos (mul_pos hAr_pos hBr_pos)]
  have hnum : |a_bar - r| * |D_A - D_B| ≤ 1 * |D_A - D_B| := by
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hra (abs_nonneg _)
  have hden : μ ^ 2 ≤ (D_A - r) * (D_B - r) := by nlinarith
  have hstep : |a_bar - r| * |D_A - D_B| / ((D_A - r) * (D_B - r)) ≤
      |D_A - D_B| / ((D_A - r) * (D_B - r)) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hAr_pos hBr_pos).le
  have hstep2 : |D_A - D_B| / ((D_A - r) * (D_B - r)) ≤ |D_A - D_B| / μ ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hμ 2) hden
  linarith [show (1 / μ ^ 2) * |D_A - D_B| = |D_A - D_B| / μ ^ 2 by ring]

/-- **Proposition S10.1 (Matrix resolvent difference identity):**
If `B_A * (1 - Φ_A) = 1` and `(1 - Φ_B) * B_B = 1`, then
`B_A - B_B = B_A * (Φ_A - Φ_B) * B_B`. -/
theorem propS10_1_resolvent_identity {n : ℕ}
    (B_A B_B Φ_A Φ_B : Matrix (Fin n) (Fin n) ℝ)
    (hA : B_A * (1 - Φ_A) = 1)
    (hB : (1 - Φ_B) * B_B = 1) :
    B_A - B_B = B_A * (Φ_A - Φ_B) * B_B := by
  calc
    B_A - B_B = B_A * ((1 - Φ_B) * B_B) - (B_A * (1 - Φ_A)) * B_B := by
      rw [hB, hA, Matrix.mul_one, Matrix.one_mul]
    _ = B_A * ((1 - Φ_B) - (1 - Φ_A)) * B_B := by
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    _ = B_A * (Φ_A - Φ_B) * B_B := by
      congr 2
      ext i j
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

end CurrentMM
