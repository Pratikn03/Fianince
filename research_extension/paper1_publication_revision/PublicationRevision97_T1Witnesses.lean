import CurrentProofs.Paper1EquilibriumCut
import CurrentProofs.Paper1EquilibriumExtras
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Paper 1, Revision 97 (Workstream T1): Analytic Non-Vacuity Witnesses for Theorems 7.3(iii) and 7.5(iv)

Explicit, exact-rational / closed-form analytic witnesses certifying every single hypothesis
and conclusion of:
* **Workstream T1.1 (Main Theorem 7.3(iii) / `CurrentMM.p1_eqcut_iii`):**
  Two finite populations `M_A = g Q_A` and `M_B = g Q_B` (`K = 2`) on `[9/50, 11/50]` with
  strictly positive analytic density `g(u) = 1 + u/2`, matching moments through `2K - 2 = 2`
  and diverging at order `3`. Under shared dealer primitives `(ā, A, σ_F², σ_ξ²) = (1/4, 1/5, 1/4, 1)`
  and cut `θ = 381568 / 1059363`, `D_A = 27/28` is an exact rational root of `F_A(·; θ) = 0`,
  `∂_D F_A(·; θ) ≥ ν = 3/4` and `∂_D F_B(·; θ) ≥ ν = 3/4` on ALL of `[d₀, 1] = [7/10, 1]`,
  a unique principal root `D_B ∈ (27/28, 1)` exists, `F_A(·; θ), F_B(·; θ) < 0` on `[D_min, d₀]`,
  every equilibrium (pre-cut and post-cut) satisfies `CurrentMM.p1_eq_stability_K`,
  `CurrentMM.p1_eqcut_iii` applies verbatim, and `S^*_θ(M_B) < S^*_θ(M_A)` strictly.
* **Workstream T1.2 (Theorem 7.5(iv) / `CurrentMM.p1_pilot_equilibrium_correction`):**
  A fixed 2-group population `(r₀, r₁) = (1/10, 2/5)` with `w₀ = 121/270` (retained) and
  `w₁ = 4753/8073` (removed), yielding exact rational pre-pilot and post-pilot principal roots
  `D = 13/15 < D' = 27/28` via Pythagorean triples, satisfying every Theorem 7.3(iv) regularity
  inequality (`∂_D F ≥ 1/3` on `[3/4, 1]`, `S^* ≤ 1 - 1/2`, `p1_eq_stability_K`) at both roots,
  and satisfying `CurrentMM.p1_pilot_equilibrium_correction` with strictly positive geometric-tail
  correction `(205/4347) * (1/10)^m` and nonzero naive bias `-(41/4140) * (1/10)^m` for all `m : ℕ`.
-/

namespace Paper1Revision97

noncomputable section

open Finset Set
open CurrentMM (p1SM p1KappaMinus p1Fcut p1PostBudget p1ReducedBudget p1EffTap
  p1_eqcut_iii p1_eqcut_budget p1_eqcut_phi0 p1_postBudget_strictAntiOn p1_eq_stability_K
  p1_pilot_equilibrium_correction p1_kappaMinus_pos p1_SM_pos p1_SM_continuousOn
  p1_kappaMinus_continuous)

/-! ## Section 1: Shared Analytic Derivative & Monotonicity Infrastructure -/

/-- Rationalized form of `κ_-(D)` avoiding subtraction cancellation when `D > ā` and discriminant `≥ 0`. -/
lemma kappaMinus_eq_div {abar A sF2 sX2 D : ℝ} (hDa : abar < D)
    (hdisc : 0 ≤ (D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2) (hA : 0 < A) (hX : 0 < sX2) :
    p1KappaMinus abar A sF2 sX2 D =
      D * (4 * A ^ 2 * sF2 * sX2) /
        (2 * A * sX2 * ((D - abar) + Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2))) := by
  set s := Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hpos : 0 < (D - abar) + s := by linarith
  have hs2 : s ^ 2 = (D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2 := Real.sq_sqrt hdisc
  unfold p1KappaMinus
  have hdiff : ((D - abar) - s) * ((D - abar) + s) = 4 * A ^ 2 * sF2 * sX2 := by linarith
  have hAX : 2 * A * sX2 ≠ 0 := by positivity
  have hsum : (D - abar) + s ≠ 0 := ne_of_gt hpos
  field_simp
  linear_combination D * hdiff

/-- Derivative of `p1KappaMinus` wherever `(D - ā)² > 4 A² σ_F² σ_ξ²`. -/
lemma kappaMinus_hasDerivAt {abar A sF2 sX2 D : ℝ} (hA : 0 < A) (hX : 0 < sX2)
    (hdisc : 4 * A ^ 2 * sF2 * sX2 < (D - abar) ^ 2) :
    let s := Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2)
    HasDerivAt (p1KappaMinus abar A sF2 sX2)
      (-(((D - abar) - s) * (D - s) / s) / (2 * A * sX2)) D := by
  intro s
  have hpos : 0 < (D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2 := sub_pos.mpr hdisc
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hinner : HasDerivAt (fun x : ℝ => (x - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2)
      (2 * (D - abar)) D := by
    have h1 := ((hasDerivAt_id D).sub_const abar).pow 2
    have h2 := h1.sub_const (4 * A ^ 2 * sF2 * sX2)
    refine h2.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt ((x - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2))
      ((2 * (D - abar)) / (2 * s)) D := hinner.sqrt (ne_of_gt hpos)
  have hdiff : HasDerivAt (fun x : ℝ => (x - abar) - Real.sqrt ((x - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2))
      (1 - (2 * (D - abar)) / (2 * s)) D :=
    ((hasDerivAt_id D).sub_const abar).sub hsqrt
  have hprod := (hasDerivAt_id D).mul hdiff
  have hdiv := hprod.div_const (2 * A * sX2)
  refine hdiv.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- Derivative of `p1SM` away from its poles. -/
lemma p1SM_hasDerivAt {ι : Type*} (s : Finset ι) (w r : ι → ℝ) {D : ℝ} (hr : ∀ i ∈ s, r i ≠ D) :
    HasDerivAt (p1SM s w r) (-(∑ i ∈ s, w i / (D - r i) ^ 2)) D := by
  have hterm : ∀ i ∈ s, HasDerivAt (fun x : ℝ => w i / (x - r i)) (-(w i / (D - r i) ^ 2)) D := by
    intro i hi
    have hne : D - r i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hr i hi))
    have h1 := HasDerivAt.inv ((hasDerivAt_id D).sub_const (r i)) hne
    have h2 := h1.const_mul (w i)
    refine h2.congr_deriv ?_
    simp only [id]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  unfold p1SM
  rw [← Finset.sum_neg_distrib]
  exact hsum

/-- Explicit derivative of `p1Fcut` wherever `(D - ā)² > 4 A² σ_F² σ_ξ²` and `D ∉ r`. -/
lemma p1Fcut_hasDerivAt {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar A sF2 sX2 θ D : ℝ)
    (hA : 0 < A) (hX : 0 < sX2) (hdisc : 4 * A ^ 2 * sF2 * sX2 < (D - abar) ^ 2)
    (hr : ∀ i ∈ s, r i ≠ D) :
    let sD := Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2)
    let kD := p1KappaMinus abar A sF2 sX2 D
    let dkD := -(((D - abar) - sD) * (D - sD) / sD) / (2 * A * sX2)
    let SD := p1SM s w r D
    let dSD := -(∑ i ∈ s, w i / (D - r i) ^ 2)
    HasDerivAt (fun x => p1Fcut s w r abar A sF2 sX2 θ x) (1 + θ * (dkD * SD + kD * dSD)) D := by
  intro sD kD dkD SD dSD
  have hk := kappaMinus_hasDerivAt hA hX hdisc
  have hS := p1SM_hasDerivAt s w r hr
  have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 D := (hasDerivAt_id D).sub_const 1
  have hprod := (hk.const_mul θ).mul hS
  have htot := hlin.add hprod
  refine htot.congr_deriv ?_
  ring

/-- `κ_-(D)` is antitone on `(ā + 2 A σ_F σ_ξ, ∞)` when `ā ≥ 0` and `A, σ_F², σ_ξ² > 0`
(via the positive decreasing denominator `(1 - ā/D) + √((1 - ā/D)² - 4 A² σ_F² σ_ξ² / D²)`). -/
lemma kappaMinus_antitone_on {abar A sF2 sX2 D1 D2 : ℝ} (habar : 0 ≤ abar) (hA : 0 < A)
    (hF : 0 < sF2) (hX : 0 < sX2) (h1a : abar < D1)
    (hdisc1 : 4 * A ^ 2 * sF2 * sX2 ≤ (D1 - abar) ^ 2) (h12 : D1 ≤ D2) :
    p1KappaMinus abar A sF2 sX2 D2 ≤ p1KappaMinus abar A sF2 sX2 D1 := by
  have hD1 : 0 < D1 := by linarith
  have hD2 : 0 < D2 := by linarith
  have h2a : abar < D2 := by linarith
  have hdisc2 : 4 * A ^ 2 * sF2 * sX2 ≤ (D2 - abar) ^ 2 := by
    have : (D1 - abar) ^ 2 ≤ (D2 - abar) ^ 2 := by nlinarith
    linarith
  have h01 : 0 ≤ (D1 - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2 := sub_nonneg.mpr hdisc1
  have h02 : 0 ≤ (D2 - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2 := sub_nonneg.mpr hdisc2
  rw [kappaMinus_eq_div h1a h01 hA hX, kappaMinus_eq_div h2a h02 hA hX]
  set c := 4 * A ^ 2 * sF2 * sX2
  set s1 := Real.sqrt ((D1 - abar) ^ 2 - c)
  set s2 := Real.sqrt ((D2 - abar) ^ 2 - c)
  have hs1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hd1_pos : 0 < 2 * A * sX2 * ((D1 - abar) + s1) := mul_pos (by positivity) (by linarith)
  have hd2_pos : 0 < 2 * A * sX2 * ((D2 - abar) + s2) := mul_pos (by positivity) (by linarith)
  rw [div_le_div_iff₀ hd2_pos hd1_pos]
  -- Goal: D2 * c * (2 * A * sX2 * ((D1 - abar) + s1)) ≤ D1 * c * (2 * A * sX2 * ((D2 - abar) + s2))
  -- Equivalently: D2 * (D1 - abar) + D2 * s1 ≤ D1 * (D2 - abar) + D1 * s2,
  -- since c * (2 * A * sX2) > 0, i.e., D2 * s1 ≤ abar * (D2 - D1) + D1 * s2, and in fact D2 * s1 ≤ D1 * s2!
  have hrad : D2 ^ 2 * ((D1 - abar) ^ 2 - c) ≤ D1 ^ 2 * ((D2 - abar) ^ 2 - c) := by
    have hdiff : D1 ^ 2 * ((D2 - abar) ^ 2 - c) - D2 ^ 2 * ((D1 - abar) ^ 2 - c)
        = (D2 - D1) * (abar * (2 * D1 * D2 - abar * (D1 + D2)) + c * (D1 + D2)) := by ring
    have h2D : 0 ≤ 2 * D1 * D2 - abar * (D1 + D2) := by nlinarith
    have hc0 : 0 ≤ c := by positivity
    have hrhs : 0 ≤ (D2 - D1) * (abar * (2 * D1 * D2 - abar * (D1 + D2)) + c * (D1 + D2)) :=
      mul_nonneg (sub_nonneg.mpr h12) (add_nonneg (mul_nonneg habar h2D) (mul_nonneg hc0 (by linarith)))
    linarith
  have hs_le : D2 * s1 ≤ D1 * s2 := by
    rw [← Real.sqrt_sq hD2.le, ← Real.sqrt_sq hD1.le, ← Real.sqrt_mul (sq_nonneg D2),
      ← Real.sqrt_mul (sq_nonneg D1)]
    exact Real.sqrt_le_sqrt hrad
  have hc_pos : 0 < c * (2 * A * sX2) := by positivity
  have hmain : D2 * ((D1 - abar) + s1) ≤ D1 * ((D2 - abar) + s2) := by nlinarith
  calc D2 * c * (2 * A * sX2 * ((D1 - abar) + s1))
      = (c * (2 * A * sX2)) * (D2 * ((D1 - abar) + s1)) := by ring
    _ ≤ (c * (2 * A * sX2)) * (D1 * ((D2 - abar) + s2)) := mul_le_mul_of_nonneg_left hmain hc_pos.le
    _ = D1 * c * (2 * A * sX2 * ((D2 - abar) + s2)) := by ring

/-- Uniform lower bound on `F'(D; θ)` on an interval `D ∈ [lo, hi]` for our shared dealer primitives
`(ā, A, σ_F², σ_ξ²) = (1/4, 1/5, 1/4, 1)` whenever `s_lo ≤ √((lo - 1/4)² - 1/25)`,
weights are nonnegative, and every rate satisfies `r i < lo`. -/
lemma deriv_lb_shared {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (θ lo hi s_lo S_ub dS_ub ν : ℝ)
    (hθ0 : 0 ≤ θ) (hlo_a : (1 / 4 : ℝ) < lo) (hlo_hi : lo ≤ hi) (hs_lo : 0 < s_lo)
    (hs_sq : s_lo ^ 2 ≤ (lo - 1 / 4) ^ 2 - 1 / 25)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr_lo : ∀ i ∈ s, r i < lo)
    (hS_ub : ∑ i ∈ s, w i / (lo - r i) ≤ S_ub)
    (hdS_ub : ∑ i ∈ s, w i / (lo - r i) ^ 2 ≤ dS_ub)
    (hnum : let umins_max := (1 / 25 : ℝ) / ((lo - 1 / 4) + s_lo)
            let k_max := (5 / 2 : ℝ) * hi * umins_max
            let dk_max := (5 / 2 : ℝ) * umins_max * (umins_max + 1 / 4) / s_lo
            ν ≤ 1 - θ * (dk_max * S_ub + k_max * dS_ub))
    {D : ℝ} (hD : D ∈ Icc lo hi) :
    let sD := Real.sqrt ((D - 1 / 4) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1)
    let kD := p1KappaMinus (1 / 4) (1 / 5) (1 / 4) 1 D
    let dkD := -(((D - 1 / 4) - sD) * (D - sD) / sD) / (2 * (1 / 5) * 1)
    let SD := p1SM s w r D
    let dSD := -(∑ i ∈ s, w i / (D - r i) ^ 2)
    HasDerivAt (fun x => p1Fcut s w r (1 / 4) (1 / 5) (1 / 4) 1 θ x) (1 + θ * (dkD * SD + kD * dSD)) D ∧
      ν ≤ 1 + θ * (dkD * SD + kD * dSD) := by
  intro sD kD dkD SD dSD
  have hD_lo : lo ≤ D := hD.1
  have hD_hi : D ≤ hi := hD.2
  have hhi0 : 0 ≤ hi := by linarith
  have hsD_ge : s_lo ≤ sD := by
    rw [← Real.sqrt_sq hs_lo.le]
    apply Real.sqrt_le_sqrt
    have : (lo - 1 / 4) ^ 2 ≤ (D - 1 / 4) ^ 2 := by nlinarith
    linarith
  have hsD_pos : 0 < sD := lt_of_lt_of_le hs_lo hsD_ge
  have hdisc : 4 * (1 / 5 : ℝ) ^ 2 * (1 / 4) * 1 < (D - 1 / 4) ^ 2 := by
    have : (1 / 25 : ℝ) < (D - 1 / 4) ^ 2 := by
      have hs2 : s_lo ^ 2 ≤ (D - 1 / 4) ^ 2 - 1 / 25 := by nlinarith
      nlinarith [sq_pos_of_pos hs_lo]
    linarith
  have hrD : ∀ i ∈ s, r i ≠ D := fun i hi => ne_of_lt (lt_of_lt_of_le (hr_lo i hi) hD_lo)
  have hderiv := p1Fcut_hasDerivAt s w r (1 / 4) (1 / 5) (1 / 4) 1 θ D (by norm_num) (by norm_num) hdisc hrD
  refine ⟨hderiv, ?_⟩
  set umins_max := (1 / 25 : ℝ) / ((lo - 1 / 4) + s_lo)
  have hus_sum : (lo - 1 / 4) + s_lo ≤ (D - 1 / 4) + sD := by linarith
  have hus_pos0 : 0 < (lo - 1 / 4) + s_lo := by linarith
  have hus_pos : 0 < (D - 1 / 4) + sD := by linarith
  have hsq_sD : sD ^ 2 = (D - 1 / 4) ^ 2 - 1 / 25 := by
    have hc : 4 * (1 / 5 : ℝ) ^ 2 * (1 / 4) * 1 = 1 / 25 := by norm_num
    rw [show sD = Real.sqrt ((D - 1 / 4) ^ 2 - 1 / 25) by simp only [sD, hc]]
    exact Real.sq_sqrt (by
      have : s_lo ^ 2 ≤ (D - 1 / 4) ^ 2 - 1 / 25 := by nlinarith
      linarith [sq_nonneg s_lo])
  have hrat : (D - 1 / 4) - sD = (1 / 25 : ℝ) / ((D - 1 / 4) + sD) := by
    rw [eq_div_iff (ne_of_gt hus_pos)]
    linarith
  have humins_nn : 0 ≤ (D - 1 / 4) - sD := by rw [hrat]; positivity
  have humins_le : (D - 1 / 4) - sD ≤ umins_max := by
    rw [hrat]
    exact div_le_div_of_nonneg_left (by norm_num) hus_pos0 hus_sum
  have hkD_eq : kD = (5 / 2 : ℝ) * D * ((D - 1 / 4) - sD) := by
    simp only [kD, p1KappaMinus, sD]
    ring
  have hkD_nn : 0 ≤ kD := by
    rw [hkD_eq]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) humins_nn
  have hkD_le : kD ≤ (5 / 2 : ℝ) * hi * umins_max := by
    rw [hkD_eq]
    have hD0 : 0 ≤ D := by linarith
    nlinarith
  have hDs_nn : 0 ≤ D - sD := by linarith
  have hDs_le : D - sD ≤ umins_max + 1 / 4 := by linarith
  have hdk_eq : -dkD = (5 / 2 : ℝ) * ((D - 1 / 4) - sD) * (D - sD) / sD := by
    simp only [dkD, sD]
    ring
  have hdk_nn : 0 ≤ -dkD := by rw [hdk_eq]; positivity
  have hdk_le : -dkD ≤ (5 / 2 : ℝ) * umins_max * (umins_max + 1 / 4) / s_lo := by
    rw [hdk_eq]
    refine div_le_div₀ ?_ ?_ hs_lo hsD_ge
    · positivity
    · exact mul_le_mul (mul_le_mul_of_nonneg_left humins_le (by norm_num)) hDs_le hDs_nn (by positivity)
  have hSD_nn : 0 ≤ SD := Finset.sum_nonneg fun i hi =>
    div_nonneg (hw i hi) (by linarith [hr_lo i hi])
  have hSD_le : SD ≤ S_ub := by
    calc SD = ∑ i ∈ s, w i / (D - r i) := rfl
      _ ≤ ∑ i ∈ s, w i / (lo - r i) := Finset.sum_le_sum fun i hi =>
          div_le_div_of_nonneg_left (hw i hi) (sub_pos.mpr (hr_lo i hi)) (by linarith)
      _ ≤ S_ub := hS_ub
  have hdSD_nn : 0 ≤ -dSD := by
    simp only [dSD, neg_neg]
    exact Finset.sum_nonneg fun i hi => div_nonneg (hw i hi) (sq_nonneg _)
  have hdSD_le : -dSD ≤ dS_ub := by
    simp only [dSD, neg_neg]
    calc ∑ i ∈ s, w i / (D - r i) ^ 2 ≤ ∑ i ∈ s, w i / (lo - r i) ^ 2 := Finset.sum_le_sum fun i hi => by
          refine div_le_div_of_nonneg_left (hw i hi) (sq_pos_of_pos (sub_pos.mpr (hr_lo i hi))) ?_
          have h1 : lo - r i ≤ D - r i := by linarith
          have h2 : 0 ≤ lo - r i := sub_nonneg.mpr (hr_lo i hi).le
          nlinarith
      _ ≤ dS_ub := hdS_ub
  have hprod1 : (-dkD) * SD ≤ ((5 / 2 : ℝ) * umins_max * (umins_max + 1 / 4) / s_lo) * S_ub :=
    mul_le_mul hdk_le hSD_le hSD_nn (by positivity)
  have hprod2 : kD * (-dSD) ≤ ((5 / 2 : ℝ) * hi * umins_max) * dS_ub :=
    mul_le_mul hkD_le hdSD_le hdSD_nn (by positivity)
  have hcomb : -(dkD * SD + kD * dSD) ≤
      ((5 / 2 : ℝ) * umins_max * (umins_max + 1 / 4) / s_lo) * S_ub +
      ((5 / 2 : ℝ) * hi * umins_max) * dS_ub := by linarith
  have hfin := mul_le_mul_of_nonneg_left hcomb hθ0
  linarith

/-- Strict monotonicity of `F(·; θ)` from positive derivative on `[lo, hi]`. -/
lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {lo hi : ℝ} (_hlo : lo ≤ hi)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc lo hi, 0 < f' x) :
    StrictMonoOn f (Icc lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc lo hi)
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hf' x (interior_subset hx)

/-! ## Section 2: Workstream T1.1 — Theorem 7.3(iii) Non-Vacuity Witness -/

section T1_1

def t1_abar : ℝ := 1 / 4
def t1_A : ℝ := 1 / 5
def t1_sF2 : ℝ := 1 / 4
def t1_sX2 : ℝ := 1
def t1_lo : ℝ := 9 / 50
def t1_hi : ℝ := 11 / 50
def t1_rbar : ℝ := 2 / 5
def t1_g (u : ℝ) : ℝ := 1 + u / 2

def t1_a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
def t1_x : Fin 2 → ℝ := ![19 / 100, 21 / 100]
def t1_b : Fin 2 → ℝ := ![1 / 5, 4 / 5]
def t1_y : Fin 2 → ℝ := ![9 / 50, 41 / 200]

noncomputable def t1_wA (i : Fin 2) : ℝ := t1_a i * t1_g (t1_x i)
noncomputable def t1_wB (j : Fin 2) : ℝ := t1_b j * t1_g (t1_y j)

def t1_DA : ℝ := 27 / 28
def t1_theta : ℝ := 381568 / 1059363
def t1_mu : ℝ := 1 / 4
def t1_d0 : ℝ := 7 / 10
def t1_delta1 : ℝ := 37 / 140
def t1_nu : ℝ := 3 / 4
def t1_s0 : ℝ := 109 / 100
def t1_Wbar : ℝ := 1
def t1_Wg : ℝ := 11 / 10
def t1_C : ℝ := 390625 / 2304

/-- Exact moment matching through `n = 2K - 2 = 2` and strict mismatch at `m = 3`. -/
lemma t1_moments_match :
    (∀ m ≤ 2, ∑ i : Fin 2, t1_a i * t1_x i ^ m = ∑ j : Fin 2, t1_b j * t1_y j ^ m) ∧
    (∑ i : Fin 2, t1_a i * t1_x i ^ 3 ≠ ∑ j : Fin 2, t1_b j * t1_y j ^ 3) := by
  constructor
  · intro m hm
    interval_cases m <;> norm_num [Fin.sum_univ_two, t1_a, t1_x, t1_b, t1_y]
  · norm_num [Fin.sum_univ_two, t1_a, t1_x, t1_b, t1_y]

/-- Derivatives of `u ↦ (z - u)⁻¹` on `[lo, hi]` for `hi < z`. -/
lemma t1_resolvent_iteratedDerivWithin {lo hi z : ℝ} (hlh : lo < hi) (hz : hi < z) (k : ℕ) :
    ∀ u ∈ Icc lo hi, iteratedDerivWithin k (fun u => (z - u)⁻¹) (Icc lo hi) u =
      (k.factorial : ℝ) * ((z - u) ^ (k + 1))⁻¹ := by
  induction k with
  | zero => intro u _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro u hu
    have hne : z - u ≠ 0 := by linarith [hu.2]
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih u hu)]
    have h1 : HasDerivAt (fun u : ℝ => (k.factorial : ℝ) * ((z - u) ^ (k + 1))⁻¹)
        (((k + 1).factorial : ℝ) * ((z - u) ^ (k + 1 + 1))⁻¹) u := by
      have h2 := (HasDerivAt.inv (((hasDerivAt_id u).const_sub z).pow (k + 1)) (pow_ne_zero _ hne)).const_mul
        (k.factorial : ℝ)
      refine h2.congr_deriv ?_
      simp only [id, Pi.pow_apply, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlh u hu)

/-- `u ↦ g(u)/(z - u)` is `C³` on `[9/50, 11/50]` and its 3rd derivative is bounded by `390625/2304`. -/
lemma t1_fz_regularity :
    (∀ z ∈ Icc t1_d0 1, ContDiffOn ℝ (2 + 1) (fun u => t1_g u / (z - u)) (Icc t1_lo t1_hi)) ∧
    (∀ z ∈ Icc t1_d0 1, ∀ u ∈ Icc t1_lo t1_hi,
      ‖iteratedDerivWithin (2 + 1) (fun u => t1_g u / (z - u)) (Icc t1_lo t1_hi) u‖ ≤ t1_C) := by
  have hlh : t1_lo < t1_hi := by norm_num [t1_lo, t1_hi]
  have hI : UniqueDiffOn ℝ (Icc t1_lo t1_hi) := uniqueDiffOn_Icc hlh
  refine ⟨fun z hz => ?_, fun z hz u hu => ?_⟩
  · have hnum : ContDiffOn ℝ 3 t1_g (Icc t1_lo t1_hi) :=
      contDiffOn_const.add (contDiffOn_id.div_const 2)
    have hden : ContDiffOn ℝ 3 (fun u : ℝ => z - u) (Icc t1_lo t1_hi) :=
      contDiffOn_const.sub contDiffOn_id
    exact hnum.div hden fun u hu => by linarith [hz.1, hu.2, show t1_hi < t1_d0 by norm_num [t1_hi, t1_d0]]
  · have hz_gt : t1_hi < z := by linarith [hz.1, show t1_hi < t1_d0 by norm_num [t1_hi, t1_d0]]
    set I := Icc t1_lo t1_hi
    have h1 : ∀ x ∈ I, iteratedDerivWithin 1 (fun u => t1_g u / (z - u)) I x = (1 + z / 2) / (z - x) ^ 2 := by
      intro x hx
      have hne : z - x ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun u => t1_g u / (z - u)) ((1 + z / 2) / (z - x) ^ 2) x := by
        have hnum := ((hasDerivAt_id x).div_const 2).const_add (1 : ℝ)
        have hden := (hasDerivAt_id x).const_sub z
        refine (hnum.div hden hne).congr_deriv ?_
        simp only [id]
        field_simp
        ring
      rw [iteratedDerivWithin_one]
      exact hd.hasDerivWithinAt.derivWithin (hI x hx)
    have h2 : ∀ x ∈ I, iteratedDerivWithin 2 (fun u => t1_g u / (z - u)) I x =
        2 * (1 + z / 2) / (z - x) ^ 3 := by
      intro x hx
      have hne : z - x ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun u => (1 + z / 2) / (z - u) ^ 2) (2 * (1 + z / 2) / (z - x) ^ 3) x := by
        have hden := ((hasDerivAt_id x).const_sub z).pow 2
        have hinv := (HasDerivAt.inv hden (pow_ne_zero _ hne)).const_mul (1 + z / 2)
        refine hinv.congr_deriv ?_
        simp only [id, Pi.pow_apply, Nat.cast_ofNat]
        field_simp
        ring
      rw [iteratedDerivWithin_succ, derivWithin_congr h1 (h1 x hx)]
      exact hd.hasDerivWithinAt.derivWithin (hI x hx)
    have h3 : iteratedDerivWithin 3 (fun u => t1_g u / (z - u)) I u = 6 * (1 + z / 2) / (z - u) ^ 4 := by
      have hne : z - u ≠ 0 := by linarith [hu.2]
      have hd : HasDerivAt (fun x => 2 * (1 + z / 2) / (z - x) ^ 3) (6 * (1 + z / 2) / (z - u) ^ 4) u := by
        have hden := ((hasDerivAt_id u).const_sub z).pow 3
        have hinv := (HasDerivAt.inv hden (pow_ne_zero _ hne)).const_mul (2 * (1 + z / 2))
        refine hinv.congr_deriv ?_
        simp only [id, Pi.pow_apply, Nat.cast_ofNat]
        field_simp
        ring
      rw [iteratedDerivWithin_succ, derivWithin_congr h2 (h2 u hu)]
      exact hd.hasDerivWithinAt.derivWithin (hI u hu)
    rw [show (2 + 1 : ℕ) = 3 by rfl, h3]
    have hzu : (12 / 25 : ℝ) ≤ z - u := by
      have : t1_d0 - t1_hi = 12 / 25 := by norm_num [t1_d0, t1_hi]
      linarith [hz.1, hu.2]
    have hzu_pos : 0 < z - u := by linarith
    have hz_pos : 0 < 1 + z / 2 := by linarith [hz.1, show (0 : ℝ) < t1_d0 by norm_num [t1_d0]]
    have hval_nn : 0 ≤ 6 * (1 + z / 2) / (z - u) ^ 4 := by positivity
    rw [Real.norm_of_nonneg hval_nn]
    have hnum_le : 1 + z / 2 ≤ 3 / 2 := by linarith [hz.2]
    have hpow_ge : (12 / 25 : ℝ) ^ 4 ≤ (z - u) ^ 4 := by gcongr
    calc 6 * (1 + z / 2) / (z - u) ^ 4
        ≤ 6 * (3 / 2) / (12 / 25 : ℝ) ^ 4 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hpow_ge
      _ = t1_C := by norm_num [t1_C]

/-- Exact value `κ_-(27/28) = 27/392`. -/
lemma t1_kappa_at_DA : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_DA = 27 / 392 := by
  unfold p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_DA
  have hsq : Real.sqrt ((27 / 28 - 1 / 4 : ℝ) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1) = 24 / 35 := by
    rw [show (27 / 28 - 1 / 4 : ℝ) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1 = (24 / 35) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- `D_A = 27/28` is an exact root of `F_A(·; θ) = 0`. -/
lemma t1_FA_root :
    p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 t1_theta t1_DA = 0 := by
  unfold p1Fcut p1SM
  rw [t1_kappa_at_DA]
  norm_num [Fin.sum_univ_two, t1_wA, t1_a, t1_g, t1_x, t1_theta, t1_DA]

/-- Shared derivative lower bound `≥ 3/4` on `[7/10, 1]` for ANY population on `[9/50, 11/50]`
with total weight `≤ 11/10` at `θ = 381568 / 1059363`. -/
lemma t1_deriv_ge_nu (w r : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i : Fin 2, w i ≤ t1_Wg)
    (hr : ∀ i, r i ≤ t1_hi) :
    ∃ F' : ℝ → ℝ,
      (∀ u ∈ Icc t1_d0 1,
        HasDerivAt (fun D => p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 t1_theta D) (F' u) u) ∧
      (∀ u ∈ Icc t1_d0 1, t1_nu ≤ F' u) := by
  refine ⟨fun D =>
      let sD := Real.sqrt ((D - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2)
      let kD := p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D
      let dkD := -(((D - t1_abar) - sD) * (D - sD) / sD) / (2 * t1_A * t1_sX2)
      let SD := p1SM Finset.univ w r D
      let dSD := -(∑ i : Fin 2, w i / (D - r i) ^ 2)
      1 + t1_theta * (dkD * SD + kD * dSD),
    fun u hu => ?_, fun u hu => ?_⟩
  · have hdisc : 4 * t1_A ^ 2 * t1_sF2 * t1_sX2 < (u - t1_abar) ^ 2 := by
      have hu1 : t1_d0 ≤ u := hu.1
      unfold t1_d0 t1_abar t1_A t1_sF2 t1_sX2 at *
      nlinarith
    have hru : ∀ i ∈ (Finset.univ : Finset (Fin 2)), r i ≠ u := fun i _ => by
      have : r i ≤ t1_hi := hr i
      have : t1_hi < t1_d0 := by norm_num [t1_hi, t1_d0]
      linarith [hu.1]
    exact p1Fcut_hasDerivAt Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 t1_theta u
      (by norm_num [t1_A]) (by norm_num [t1_sX2]) hdisc hru
  · have hS1 : ∑ i : Fin 2, w i / (7 / 10 - r i) ≤ t1_Wg / (7 / 10 - t1_hi) := by
      calc ∑ i : Fin 2, w i / (7 / 10 - r i)
          ≤ ∑ i : Fin 2, w i / (7 / 10 - t1_hi) := Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_left (hw i) (by norm_num [t1_hi]) (by linarith [hr i])
        _ = (∑ i : Fin 2, w i) / (7 / 10 - t1_hi) := (Finset.sum_div _ _ _).symm
        _ ≤ t1_Wg / (7 / 10 - t1_hi) := div_le_div_of_nonneg_right hW (by norm_num [t1_hi])
    have hdS1 : ∑ i : Fin 2, w i / (7 / 10 - r i) ^ 2 ≤ t1_Wg / (7 / 10 - t1_hi) ^ 2 := by
      calc ∑ i : Fin 2, w i / (7 / 10 - r i) ^ 2
          ≤ ∑ i : Fin 2, w i / (7 / 10 - t1_hi) ^ 2 := Finset.sum_le_sum fun i _ => by
            refine div_le_div_of_nonneg_left (hw i) (by norm_num [t1_hi]) ?_
            have h1 : (7 / 10 : ℝ) - t1_hi ≤ 7 / 10 - r i := by linarith [hr i]
            have h2 : (0 : ℝ) ≤ 7 / 10 - t1_hi := by norm_num [t1_hi]
            nlinarith
        _ = (∑ i : Fin 2, w i) / (7 / 10 - t1_hi) ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ t1_Wg / (7 / 10 - t1_hi) ^ 2 := div_le_div_of_nonneg_right hW (by norm_num [t1_hi])
    have hS2 : ∑ i : Fin 2, w i / (4 / 5 - r i) ≤ t1_Wg / (4 / 5 - t1_hi) := by
      calc ∑ i : Fin 2, w i / (4 / 5 - r i)
          ≤ ∑ i : Fin 2, w i / (4 / 5 - t1_hi) := Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_left (hw i) (by norm_num [t1_hi]) (by linarith [hr i])
        _ = (∑ i : Fin 2, w i) / (4 / 5 - t1_hi) := (Finset.sum_div _ _ _).symm
        _ ≤ t1_Wg / (4 / 5 - t1_hi) := div_le_div_of_nonneg_right hW (by norm_num [t1_hi])
    have hdS2 : ∑ i : Fin 2, w i / (4 / 5 - r i) ^ 2 ≤ t1_Wg / (4 / 5 - t1_hi) ^ 2 := by
      calc ∑ i : Fin 2, w i / (4 / 5 - r i) ^ 2
          ≤ ∑ i : Fin 2, w i / (4 / 5 - t1_hi) ^ 2 := Finset.sum_le_sum fun i _ => by
            refine div_le_div_of_nonneg_left (hw i) (by norm_num [t1_hi]) ?_
            have h1 : (4 / 5 : ℝ) - t1_hi ≤ 4 / 5 - r i := by linarith [hr i]
            have h2 : (0 : ℝ) ≤ 4 / 5 - t1_hi := by norm_num [t1_hi]
            nlinarith
        _ = (∑ i : Fin 2, w i) / (4 / 5 - t1_hi) ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ t1_Wg / (4 / 5 - t1_hi) ^ 2 := div_le_div_of_nonneg_right hW (by norm_num [t1_hi])
    rcases le_total u (4 / 5) with hle | hge
    · have h := deriv_lb_shared Finset.univ w r t1_theta (7 / 10) (4 / 5) (2 / 5)
        (t1_Wg / (7 / 10 - t1_hi)) (t1_Wg / (7 / 10 - t1_hi) ^ 2) t1_nu
        (by norm_num [t1_theta]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun i _ => hw i) (fun i _ => by linarith [hr i, show t1_hi < 7 / 10 by norm_num [t1_hi]])
        hS1 hdS1 (by norm_num [t1_theta, t1_hi, t1_Wg, t1_nu]) ⟨hu.1, hle⟩
      simpa only [t1_abar, t1_A, t1_sF2, t1_sX2] using h.2
    · have h := deriv_lb_shared Finset.univ w r t1_theta (4 / 5) 1 (1 / 2)
        (t1_Wg / (4 / 5 - t1_hi)) (t1_Wg / (4 / 5 - t1_hi) ^ 2) t1_nu
        (by norm_num [t1_theta]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun i _ => hw i) (fun i _ => by linarith [hr i, show t1_hi < 4 / 5 by norm_num [t1_hi]])
        hS2 hdS2 (by norm_num [t1_theta, t1_hi, t1_Wg, t1_nu]) ⟨hge, hu.2⟩
      simpa only [t1_abar, t1_A, t1_sF2, t1_sX2] using h.2

/-- Strict negativity of `F_A(·; θ)` and `F_B(·; θ)` on `[D_min, d₀] = [9/20, 7/10]`. -/
lemma t1_F_neg_below :
    ∀ u ∈ Icc (9 / 20 : ℝ) t1_d0,
      p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 t1_theta u < 0 ∧
      p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta u < 0 := by
  have hk_920 : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 (9 / 20) = 9 / 40 := by
    unfold p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2
    rw [show (9 / 20 - 1 / 4 : ℝ) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1 = 0 by norm_num, Real.sqrt_zero]
    norm_num
  have hk_1120 : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 (11 / 20) ≤ 11 / 100 := by
    rw [kappaMinus_eq_div (by norm_num [t1_abar]) (by norm_num [t1_abar, t1_A, t1_sF2, t1_sX2])
      (by norm_num [t1_A]) (by norm_num [t1_sX2])]
    have hs : (1 / 5 : ℝ) ≤ Real.sqrt ((11 / 20 - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2) := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num [t1_abar, t1_A, t1_sF2, t1_sX2]
    have hden : (1 : ℝ) / 5 ≤ (11 / 20 - t1_abar) +
        Real.sqrt ((11 / 20 - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2) := by
      linarith [show t1_abar = 1 / 4 by rfl]
    unfold t1_abar t1_A t1_sF2 t1_sX2 at *
    have hpos : 0 < 2 * (1 / 5 : ℝ) * 1 * ((11 / 20 - 1 / 4) +
        Real.sqrt ((11 / 20 - 1 / 4) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1)) := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  intro u hu
  rcases le_total u (11 / 20) with hle | hge
  · have hk_le : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 u ≤ 9 / 40 := by
      rw [← hk_920]
      exact kappaMinus_antitone_on (by norm_num [t1_abar]) (by norm_num [t1_A])
        (by norm_num [t1_sF2]) (by norm_num [t1_sX2]) (by norm_num [t1_abar])
        (by norm_num [t1_abar, t1_A, t1_sF2, t1_sX2]) hu.1
    have hSA_le : p1SM Finset.univ t1_wA t1_x u ≤ p1SM Finset.univ t1_wA t1_x (9 / 20) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact le_rfl
      · exact (CurrentMM.p1_SM_strictAntiOn Finset.univ Finset.univ_nonempty t1_wA t1_x
          (fun i _ => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x]) (11 / 50)
          (fun i _ => by fin_cases i <;> norm_num [t1_x])
          (show (11 / 50 : ℝ) < 9 / 20 by norm_num) (show (11 / 50 : ℝ) < u by linarith [hu.1]) hlt).le
    have hSB_le : p1SM Finset.univ t1_wB t1_y u ≤ p1SM Finset.univ t1_wB t1_y (9 / 20) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact le_rfl
      · exact (CurrentMM.p1_SM_strictAntiOn Finset.univ Finset.univ_nonempty t1_wB t1_y
          (fun i _ => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y]) (11 / 50)
          (fun i _ => by fin_cases i <;> norm_num [t1_y])
          (show (11 / 50 : ℝ) < 9 / 20 by norm_num) (show (11 / 50 : ℝ) < u by linarith [hu.1]) hlt).le
    have hSA_nn : 0 ≤ p1SM Finset.univ t1_wA t1_x u :=
      (p1_SM_pos Finset.univ Finset.univ_nonempty t1_wA t1_x
        (fun i _ => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x]) u
        (fun i _ => by fin_cases i <;> [norm_num [t1_x] at *; norm_num [t1_x] at *]; all_goals linarith [hu.1])).le
    have hSB_nn : 0 ≤ p1SM Finset.univ t1_wB t1_y u :=
      (p1_SM_pos Finset.univ Finset.univ_nonempty t1_wB t1_y
        (fun i _ => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y]) u
        (fun i _ => by fin_cases i <;> [norm_num [t1_y] at *; norm_num [t1_y] at *]; all_goals linarith [hu.1])).le
    have hk_nn : 0 ≤ p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 u := by
      have := p1_kappaMinus_pos t1_abar t1_A t1_sF2 t1_sX2 u (by norm_num [t1_A])
        (by norm_num [t1_sF2]) (by norm_num [t1_sX2]) (by linarith [hu.1]) (by norm_num [t1_abar]; linarith [hu.1])
      exact this.le
    have hSA920 : t1_theta * (9 / 40) * p1SM Finset.univ t1_wA t1_x (9 / 20) < 9 / 20 := by
      unfold p1SM
      norm_num [Fin.sum_univ_two, t1_theta, t1_wA, t1_a, t1_g, t1_x]
    have hSB920 : t1_theta * (9 / 40) * p1SM Finset.univ t1_wB t1_y (9 / 20) < 9 / 20 := by
      unfold p1SM
      norm_num [Fin.sum_univ_two, t1_theta, t1_wB, t1_b, t1_g, t1_y]
    have hth : (0 : ℝ) ≤ t1_theta := by norm_num [t1_theta]
    constructor
    · unfold p1Fcut
      nlinarith [mul_le_mul hk_le hSA_le hSA_nn (by norm_num)]
    · unfold p1Fcut
      nlinarith [mul_le_mul hk_le hSB_le hSB_nn (by norm_num)]
  · have hk_le : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 u ≤ 11 / 100 :=
      (kappaMinus_antitone_on (by norm_num [t1_abar]) (by norm_num [t1_A])
        (by norm_num [t1_sF2]) (by norm_num [t1_sX2]) (by norm_num [t1_abar])
        (by norm_num [t1_abar, t1_A, t1_sF2, t1_sX2]) hge).trans hk_1120
    have hSA_le : p1SM Finset.univ t1_wA t1_x u ≤ 10 / 3 := by
      unfold p1SM
      have h1 : t1_wA 0 / (u - t1_x 0) + t1_wA 1 / (u - t1_x 1) ≤ t1_wA 0 / (11 / 20 - 11 / 50) +
          t1_wA 1 / (11 / 20 - 11 / 50) := by
        apply add_le_add
        · refine div_le_div_of_nonneg_left (by norm_num [t1_wA, t1_a, t1_g, t1_x]) (by norm_num) ?_
          norm_num [t1_x]; linarith
        · refine div_le_div_of_nonneg_left (by norm_num [t1_wA, t1_a, t1_g, t1_x]) (by norm_num) ?_
          norm_num [t1_x]; linarith
      norm_num [Fin.sum_univ_two, t1_wA, t1_a, t1_g, t1_x] at h1 ⊢
      linarith
    have hSB_le : p1SM Finset.univ t1_wB t1_y u ≤ 10 / 3 := by
      unfold p1SM
      have h1 : t1_wB 0 / (u - t1_y 0) + t1_wB 1 / (u - t1_y 1) ≤ t1_wB 0 / (11 / 20 - 11 / 50) +
          t1_wB 1 / (11 / 20 - 11 / 50) := by
        apply add_le_add
        · refine div_le_div_of_nonneg_left (by norm_num [t1_wB, t1_b, t1_g, t1_y]) (by norm_num) ?_
          norm_num [t1_y]; linarith
        · refine div_le_div_of_nonneg_left (by norm_num [t1_wB, t1_b, t1_g, t1_y]) (by norm_num) ?_
          norm_num [t1_y]; linarith
      norm_num [Fin.sum_univ_two, t1_wB, t1_b, t1_g, t1_y] at h1 ⊢
      linarith
    have hSA_nn : 0 ≤ p1SM Finset.univ t1_wA t1_x u :=
      (p1_SM_pos Finset.univ Finset.univ_nonempty t1_wA t1_x
        (fun i _ => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x]) u
        (fun i _ => by fin_cases i <;> [norm_num [t1_x] at *; norm_num [t1_x] at *]; all_goals linarith)).le
    have hSB_nn : 0 ≤ p1SM Finset.univ t1_wB t1_y u :=
      (p1_SM_pos Finset.univ Finset.univ_nonempty t1_wB t1_y
        (fun i _ => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y]) u
        (fun i _ => by fin_cases i <;> [norm_num [t1_y] at *; norm_num [t1_y] at *]; all_goals linarith)).le
    have hbd : t1_theta * (11 / 100) * (10 / 3) < 3 / 10 := by norm_num [t1_theta]
    have hth : (0 : ℝ) ≤ t1_theta := by norm_num [t1_theta]
    have hu_le : u - 1 ≤ -(3 / 10 : ℝ) := by linarith [hu.2, show t1_d0 = 7 / 10 by rfl]
    constructor
    · unfold p1Fcut
      nlinarith [mul_le_mul hk_le hSA_le hSA_nn (by norm_num)]
    · unfold p1Fcut
      nlinarith [mul_le_mul hk_le hSB_le hSB_nn (by norm_num)]

/-- Existence and uniqueness of the post-cut root `D_B ∈ (D_A, 1)` for `F_B(·; θ)`. -/
lemma t1_DB_exists :
    ∃ DB ∈ Ioo t1_DA 1,
      p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta DB = 0 ∧
      (∀ u ∈ Ioc DB 1, p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0) ∧
      (∀ u ∈ Icc (9 / 20 : ℝ) 1, u ≠ DB →
        p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0) := by
  have hwB : ∀ i : Fin 2, 0 ≤ t1_wB i := fun i => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y]
  have hWB : ∑ i : Fin 2, t1_wB i ≤ t1_Wg := by norm_num [Fin.sum_univ_two, t1_wB, t1_b, t1_g, t1_y, t1_Wg]
  have hrB : ∀ i : Fin 2, t1_y i ≤ t1_hi := fun i => by fin_cases i <;> norm_num [t1_y, t1_hi]
  obtain ⟨FB', hFB_d, hFB_nu⟩ := t1_deriv_ge_nu t1_wB t1_y hwB hWB hrB
  have hmono : StrictMonoOn (fun D => p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta D)
      (Icc t1_d0 1) :=
    strictMonoOn_of_hasDerivAt_pos (by norm_num [t1_d0]) hFB_d (fun x hx => lt_of_lt_of_le (by norm_num [t1_nu]) (hFB_nu x hx))
  have hcont : ContinuousOn (fun D => p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta D)
      (Icc t1_DA 1) := by
    unfold p1Fcut
    exact ((continuousOn_id.sub continuousOn_const).add
      ((continuousOn_const.mul (p1_kappaMinus_continuous t1_abar t1_A t1_sF2 t1_sX2).continuousOn).mul
        ((p1_SM_continuousOn Finset.univ t1_wB t1_y t1_hi (fun i _ => hrB i)).mono
          fun z hz => show t1_hi < z by linarith [hz.1, show t1_hi < t1_DA by norm_num [t1_hi, t1_DA]])))
  have hFDA : p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta t1_DA < 0 := by
    have hlt : p1SM Finset.univ t1_wB t1_y t1_DA < p1SM Finset.univ t1_wA t1_x t1_DA := by
      unfold p1SM
      norm_num [Fin.sum_univ_two, t1_wA, t1_wB, t1_a, t1_b, t1_g, t1_x, t1_y, t1_DA]
    have hFA0 := t1_FA_root
    unfold p1Fcut at hFA0 ⊢
    rw [t1_kappa_at_DA] at hFA0 ⊢
    have hth : 0 < t1_theta * (27 / 392) := by norm_num [t1_theta]
    nlinarith
  have hF1 : 0 < p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta 1 := by
    unfold p1Fcut
    have hk1 := p1_kappaMinus_pos t1_abar t1_A t1_sF2 t1_sX2 1 (by norm_num [t1_A])
      (by norm_num [t1_sF2]) (by norm_num [t1_sX2]) one_pos (by norm_num [t1_abar])
    have hS1 := p1_SM_pos Finset.univ Finset.univ_nonempty t1_wB t1_y
      (fun i _ => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y]) 1
      (fun i _ => by fin_cases i <;> norm_num [t1_y])
    have hth : 0 < t1_theta := by norm_num [t1_theta]
    nlinarith [mul_pos (mul_pos hth hk1) hS1]
  obtain ⟨DB, hDB_mem, hDB_eq⟩ := intermediate_value_Icc (by norm_num [t1_DA]) hcont ⟨hFDA.le, hF1.le⟩
  have hDB_oo : DB ∈ Ioo t1_DA 1 := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hDB_mem.1 with h | h
      · rw [← h] at hDB_eq; linarith
      · exact h
    · rcases eq_or_lt_of_le hDB_mem.2 with h | h
      · rw [h] at hDB_eq; linarith
      · exact h
  have hDB_d0 : DB ∈ Icc t1_d0 1 := ⟨by linarith [hDB_oo.1, show t1_d0 < t1_DA by norm_num [t1_d0, t1_DA]], hDB_oo.2.le⟩
  refine ⟨DB, hDB_oo, hDB_eq, fun u hu => ?_, fun u hu hne => ?_⟩
  · have hu_d0 : u ∈ Icc t1_d0 1 := ⟨by linarith [hDB_d0.1, hu.1], hu.2⟩
    exact ne_of_gt (hDB_eq ▸ hmono hDB_d0 hu_d0 hu.1)
  · rcases le_or_gt u t1_d0 with hle | hgt
    · exact ne_of_lt (t1_F_neg_below u ⟨hu.1, hle⟩).2
    · have hu_d0 : u ∈ Icc t1_d0 1 := ⟨hgt.le, hu.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact ne_of_lt (hDB_eq ▸ hmono hu_d0 hDB_d0 hlt)
      · exact ne_of_gt (hDB_eq ▸ hmono hDB_d0 hu_d0 hgt')

/-- Pre-cut principal roots exist in `(d₀, 1)` for both `M_A` and `M_B` (with `θ = 1`). -/
lemma t1_pre_roots_exist :
    (∃ DpreA ∈ Ioo t1_d0 1, p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 1 DpreA = 0) ∧
    (∃ DpreB ∈ Ioo t1_d0 1, p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 1 DpreB = 0) := by
  have h_one : ∀ (w r : Fin 2 → ℝ), (∀ i, 0 < w i) → (∀ i, r i ≤ t1_hi) →
      p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 1 t1_d0 < 0 →
      ∃ Dpre ∈ Ioo t1_d0 1, p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 1 Dpre = 0 := by
    intro w r hw hr hFd0
    have hcont : ContinuousOn (fun D => p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 1 D)
        (Icc t1_d0 1) := by
      unfold p1Fcut
      exact ((continuousOn_id.sub continuousOn_const).add
        ((continuousOn_const.mul (p1_kappaMinus_continuous t1_abar t1_A t1_sF2 t1_sX2).continuousOn).mul
          ((p1_SM_continuousOn Finset.univ w r t1_hi (fun i _ => hr i)).mono
            fun z hz => show t1_hi < z by linarith [hz.1, show t1_hi < t1_d0 by norm_num [t1_hi, t1_d0]])))
    have hF1 : 0 < p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 1 1 := by
      unfold p1Fcut
      have hk1 := p1_kappaMinus_pos t1_abar t1_A t1_sF2 t1_sX2 1 (by norm_num [t1_A])
        (by norm_num [t1_sF2]) (by norm_num [t1_sX2]) one_pos (by norm_num [t1_abar])
      have hS1 := p1_SM_pos Finset.univ Finset.univ_nonempty w r (fun i _ => hw i) 1
        (fun i _ => by linarith [hr i, show t1_hi < 1 by norm_num [t1_hi]])
      nlinarith
    obtain ⟨D, hD_mem, hD_eq⟩ := intermediate_value_Icc (by norm_num [t1_d0]) hcont ⟨hFd0.le, hF1.le⟩
    refine ⟨D, ⟨?_, ?_⟩, hD_eq⟩
    · rcases eq_or_lt_of_le hD_mem.1 with h | h
      · rw [← h] at hD_eq; linarith
      · exact h
    · rcases eq_or_lt_of_le hD_mem.2 with h | h
      · rw [h] at hD_eq; linarith
      · exact h
  have hk_d0 : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_d0 ≤ 7 / 85 := by
    rw [kappaMinus_eq_div (by norm_num [t1_d0, t1_abar]) (by norm_num [t1_d0, t1_abar, t1_A, t1_sF2, t1_sX2])
      (by norm_num [t1_A]) (by norm_num [t1_sX2])]
    have hs : (2 / 5 : ℝ) ≤ Real.sqrt ((t1_d0 - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2) := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num [t1_d0, t1_abar, t1_A, t1_sF2, t1_sX2]
    unfold t1_d0 t1_abar t1_A t1_sF2 t1_sX2 at *
    have hpos : 0 < 2 * (1 / 5 : ℝ) * 1 * ((7 / 10 - 1 / 4) +
        Real.sqrt ((7 / 10 - 1 / 4) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1)) := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have hFA_d0 : p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 1 t1_d0 < 0 := by
    unfold p1Fcut p1SM
    have hSA_pos : 0 ≤ ∑ i : Fin 2, t1_wA i / (t1_d0 - t1_x i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x])
        (by fin_cases i <;> norm_num [t1_d0, t1_x])
    have hSA_val : (∑ i : Fin 2, t1_wA i / (t1_d0 - t1_x i)) * (7 / 85) < 3 / 10 := by
      simp only [Fin.sum_univ_two, t1_wA, t1_a, t1_g, t1_x, t1_d0]
      norm_num
    have : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_d0 * (∑ i : Fin 2, t1_wA i / (t1_d0 - t1_x i)) ≤
        (7 / 85) * (∑ i : Fin 2, t1_wA i / (t1_d0 - t1_x i)) :=
      mul_le_mul_of_nonneg_right hk_d0 hSA_pos
    norm_num [t1_d0] at *
    linarith
  have hFB_d0 : p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 1 t1_d0 < 0 := by
    unfold p1Fcut p1SM
    have hSB_pos : 0 ≤ ∑ i : Fin 2, t1_wB i / (t1_d0 - t1_y i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y])
        (by fin_cases i <;> norm_num [t1_d0, t1_y])
    have hSB_val : (∑ i : Fin 2, t1_wB i / (t1_d0 - t1_y i)) * (7 / 85) < 3 / 10 := by
      simp only [Fin.sum_univ_two, t1_wB, t1_b, t1_g, t1_y, t1_d0]
      norm_num
    have : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_d0 * (∑ i : Fin 2, t1_wB i / (t1_d0 - t1_y i)) ≤
        (7 / 85) * (∑ i : Fin 2, t1_wB i / (t1_d0 - t1_y i)) :=
      mul_le_mul_of_nonneg_right hk_d0 hSB_pos
    norm_num [t1_d0] at *
    linarith
  exact ⟨h_one t1_wA t1_x (fun i => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x])
      (fun i => by fin_cases i <;> norm_num [t1_x, t1_hi]) hFA_d0,
    h_one t1_wB t1_y (fun i => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y])
      (fun i => by fin_cases i <;> norm_num [t1_y, t1_hi]) hFB_d0⟩

/-- Closed-loop Schur stability criterion (`CurrentMM.p1_eq_stability_K`) at any equilibrium root
`D ∈ (d₀, 1)` with `0 < θ`, `w > 0`, and `r ≤ hi`. -/
lemma t1_stability_of_root (w r : Fin 2 → ℝ) (θ D : ℝ) (hθ : 0 < θ) (hw : ∀ i, 0 < w i)
    (hr : ∀ i, r i ≤ t1_hi) (hD_d0 : t1_d0 < D) (hD_lt1 : D < 1)
    (hroot : p1Fcut Finset.univ w r t1_abar t1_A t1_sF2 t1_sX2 θ D = 0) :
    p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D *
      ∑ i : Fin 2, (θ * w i / (D - r i)) / (1 - r i) < 1 := by
  refine p1_eq_stability_K (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D) D r
    (fun i => θ * w i / (D - r i))
    (p1_kappaMinus_pos t1_abar t1_A t1_sF2 t1_sX2 D (by norm_num [t1_A]) (by norm_num [t1_sF2])
      (by norm_num [t1_sX2]) (by linarith [hD_d0, show (0 : ℝ) < t1_d0 by norm_num [t1_d0]])
      (by linarith [hD_d0, show t1_abar < t1_d0 by norm_num [t1_abar, t1_d0]]))
    hD_lt1
    (fun i => by linarith [hr i, hD_d0, show t1_hi < t1_d0 by norm_num [t1_hi, t1_d0]])
    (fun i => div_pos (mul_pos hθ (hw i))
      (sub_pos.mpr (by linarith [hr i, hD_d0, show t1_hi < t1_d0 by norm_num [t1_hi, t1_d0]])))
    ?_
  unfold p1Fcut p1SM at hroot
  calc p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D * ∑ i : Fin 2, θ * w i / (D - r i)
      = θ * p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D * ∑ i : Fin 2, w i / (D - r i) := by
        simp only [Fin.sum_univ_two]; ring
    _ = 1 - D := by linarith

/-- Master T1.1 certification theorem: verifies every hypothesis of `CurrentMM.p1_eqcut_iii`,
invokes `CurrentMM.p1_eqcut_iii`, certifies uniqueness on `[D_min, 1]`, Schur stability via
`CurrentMM.p1_eq_stability_K` at all four equilibria (pre-cut and post-cut), and strict
nondegeneracy `S*_θ(M_B) < S*_θ(M_A)`. -/
theorem t1_1_theorem_7_3_iii_witness :
    (∀ m ≤ 2, ∑ i : Fin 2, t1_a i * t1_x i ^ m = ∑ j : Fin 2, t1_b j * t1_y j ^ m) ∧
    (∑ i : Fin 2, t1_a i * t1_x i ^ 3 ≠ ∑ j : Fin 2, t1_b j * t1_y j ^ 3) ∧
    (p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 t1_theta t1_DA = 0) ∧
    (∃ DpreA ∈ Ioo t1_d0 1,
      p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 1 DpreA = 0 ∧
      p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DpreA *
        ∑ i : Fin 2, (t1_wA i / (DpreA - t1_x i)) / (1 - t1_x i) < 1) ∧
    (∃ DpreB ∈ Ioo t1_d0 1,
      p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 1 DpreB = 0 ∧
      p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DpreB *
        ∑ i : Fin 2, (t1_wB i / (DpreB - t1_y i)) / (1 - t1_y i) < 1) ∧
    (∃ DB ∈ Ioo t1_DA 1,
      p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta DB = 0 ∧
      (∀ u ∈ Ioc DB 1, p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0) ∧
      (∀ u ∈ Icc (9 / 20 : ℝ) 1, u ≠ t1_DA →
        p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0) ∧
      (∀ u ∈ Icc (9 / 20 : ℝ) 1, u ≠ DB →
        p1Fcut Finset.univ t1_wB t1_y t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0) ∧
      p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_DA *
        ∑ i : Fin 2, (t1_theta * t1_wA i / (t1_DA - t1_x i)) / (1 - t1_x i) < 1 ∧
      p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DB *
        ∑ i : Fin 2, (t1_theta * t1_wB i / (DB - t1_y i)) / (1 - t1_y i) < 1 ∧
      p1PostBudget Finset.univ t1_wB t1_y t1_abar DB < p1PostBudget Finset.univ t1_wA t1_x t1_abar t1_DA ∧
      |p1PostBudget Finset.univ t1_wA t1_x t1_abar t1_DA - p1PostBudget Finset.univ t1_wB t1_y t1_abar DB|
        ≤ (t1_abar / t1_d0 ^ 2 + t1_Wg / t1_mu ^ 2 / t1_s0) *
            (2 * (2 * t1_Wbar * (t1_C * (t1_hi - t1_lo) ^ (2 + 1) / (2 : ℕ).factorial) /
              (2 * t1_A * t1_sX2)) / t1_nu) +
          4 * (2 * t1_Wbar * (t1_C * (t1_hi - t1_lo) ^ (2 + 1) / (2 : ℕ).factorial)) / t1_s0) := by
  obtain ⟨hmom, hm3⟩ := t1_moments_match
  obtain ⟨⟨DpreA, hDpreA, hpreA⟩, ⟨DpreB, hDpreB, hpreB⟩⟩ := t1_pre_roots_exist
  obtain ⟨DB, hDB_oo, hDB_eq, hDB_above, hDB_uniq⟩ := t1_DB_exists
  obtain ⟨hfz, hCz⟩ := t1_fz_regularity
  have hwA : ∀ i : Fin 2, 0 ≤ t1_wA i := fun i => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x]
  have hWA : ∑ i : Fin 2, t1_wA i ≤ t1_Wg := by norm_num [Fin.sum_univ_two, t1_wA, t1_a, t1_g, t1_x, t1_Wg]
  have hrA : ∀ i : Fin 2, t1_x i ≤ t1_hi := fun i => by fin_cases i <;> norm_num [t1_x, t1_hi]
  obtain ⟨FA', hFA_d, hFA_nu⟩ := t1_deriv_ge_nu t1_wA t1_x hwA hWA hrA
  have hsub : Icc (t1_DA - t1_delta1) 1 ⊆ Icc t1_d0 1 := by
    intro u hu; exact ⟨by linarith [hu.1, show t1_d0 ≤ t1_DA - t1_delta1 by norm_num [t1_d0, t1_DA, t1_delta1]], hu.2⟩
  have hbound := p1_eqcut_iii (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    t1_a t1_x t1_b t1_y t1_g t1_lo t1_hi t1_C t1_Wbar t1_Wg t1_mu 2 t1_abar t1_A t1_sF2 t1_sX2
    t1_theta t1_d0 t1_s0 t1_nu t1_delta1 t1_DA DB FA'
    (by norm_num [t1_lo, t1_hi])
    (fun i _ => by fin_cases i <;> norm_num [t1_a])
    (fun j _ => by fin_cases j <;> norm_num [t1_b])
    (fun i _ => by fin_cases i <;> norm_num [t1_x, t1_lo, t1_hi])
    (fun j _ => by fin_cases j <;> norm_num [t1_y, t1_lo, t1_hi])
    hmom
    (by norm_num [Fin.sum_univ_two, t1_a, t1_Wbar])
    (by norm_num [Fin.sum_univ_two, t1_b, t1_Wbar])
    (fun u hu => by unfold t1_g; linarith [hu.1, show (0 : ℝ) < t1_lo by norm_num [t1_lo]])
    (by norm_num [Fin.sum_univ_two, t1_a, t1_g, t1_x, t1_Wg])
    hfz hCz
    (by norm_num [t1_mu])
    (by norm_num [t1_hi, t1_mu, t1_d0])
    (by norm_num [t1_abar])
    (by norm_num [t1_abar, t1_d0])
    (by norm_num [t1_A])
    (by norm_num [t1_sF2])
    (by norm_num [t1_sX2])
    (by norm_num [t1_theta])
    (by norm_num [t1_theta])
    (by norm_num [t1_s0])
    (by unfold p1SM; norm_num [Fin.sum_univ_two, t1_s0, t1_a, t1_g, t1_x])
    (by norm_num [t1_Wbar, t1_C, t1_hi, t1_lo, t1_s0, Nat.factorial])
    (by norm_num [t1_nu])
    (by norm_num [t1_delta1])
    (by norm_num [t1_d0, t1_DA, t1_delta1])
    (by norm_num [t1_DA])
    (fun u hu => hFA_d u (hsub hu))
    (fun u hu => hFA_nu u (hsub hu))
    t1_FA_root
    (by norm_num [t1_Wbar, t1_C, t1_hi, t1_lo, t1_A, t1_sX2, t1_nu, t1_delta1, Nat.factorial])
    (le_of_lt hDB_oo.2)
    hDB_eq
    hDB_above
  have hFA_uniq : ∀ u ∈ Icc (9 / 20 : ℝ) 1, u ≠ t1_DA →
      p1Fcut Finset.univ t1_wA t1_x t1_abar t1_A t1_sF2 t1_sX2 t1_theta u ≠ 0 := by
    have hmonoA := strictMonoOn_of_hasDerivAt_pos (by norm_num [t1_d0]) hFA_d
      (fun x hx => lt_of_lt_of_le (by norm_num [t1_nu]) (hFA_nu x hx))
    have hDAd0 : t1_DA ∈ Icc t1_d0 1 := by norm_num [t1_d0, t1_DA]
    intro u hu hne
    rcases le_or_gt u t1_d0 with hle | hgt
    · exact ne_of_lt (t1_F_neg_below u ⟨hu.1, hle⟩).1
    · have hu_d0 : u ∈ Icc t1_d0 1 := ⟨hgt.le, hu.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact ne_of_lt (t1_FA_root ▸ hmonoA hu_d0 hDAd0 hlt)
      · exact ne_of_gt (t1_FA_root ▸ hmonoA hDAd0 hu_d0 hgt')
  have hstab_preA : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DpreA *
      ∑ i : Fin 2, (t1_wA i / (DpreA - t1_x i)) / (1 - t1_x i) < 1 := by
    simpa only [one_mul] using t1_stability_of_root t1_wA t1_x 1 DpreA one_pos
      (fun i => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x])
      (fun i => by fin_cases i <;> norm_num [t1_x, t1_hi])
      hDpreA.1 hDpreA.2 hpreA
  have hstab_preB : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DpreB *
      ∑ i : Fin 2, (t1_wB i / (DpreB - t1_y i)) / (1 - t1_y i) < 1 := by
    simpa only [one_mul] using t1_stability_of_root t1_wB t1_y 1 DpreB one_pos
      (fun i => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y])
      (fun i => by fin_cases i <;> norm_num [t1_y, t1_hi])
      hDpreB.1 hDpreB.2 hpreB
  have hstabA : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t1_DA *
      ∑ i : Fin 2, (t1_theta * t1_wA i / (t1_DA - t1_x i)) / (1 - t1_x i) < 1 :=
    t1_stability_of_root t1_wA t1_x t1_theta t1_DA (by norm_num [t1_theta])
      (fun i => by fin_cases i <;> norm_num [t1_wA, t1_a, t1_g, t1_x])
      (fun i => by fin_cases i <;> norm_num [t1_x, t1_hi])
      (by norm_num [t1_d0, t1_DA]) (by norm_num [t1_DA]) t1_FA_root
  have hstabB : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 DB *
      ∑ i : Fin 2, (t1_theta * t1_wB i / (DB - t1_y i)) / (1 - t1_y i) < 1 :=
    t1_stability_of_root t1_wB t1_y t1_theta DB (by norm_num [t1_theta])
      (fun i => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y])
      (fun i => by fin_cases i <;> norm_num [t1_y, t1_hi])
      (by linarith [hDB_oo.1, show t1_d0 < t1_DA by norm_num [t1_d0, t1_DA]])
      hDB_oo.2 hDB_eq
  have hbud_strict : p1PostBudget Finset.univ t1_wB t1_y t1_abar DB <
      p1PostBudget Finset.univ t1_wA t1_x t1_abar t1_DA := by
    have hanti := p1_postBudget_strictAntiOn (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      t1_wB t1_y (fun i _ => by fin_cases i <;> norm_num [t1_wB, t1_b, t1_g, t1_y])
      t1_abar (3 / 10) (by norm_num [t1_abar]) (by norm_num [t1_abar])
      (fun i _ => by fin_cases i <;> norm_num [t1_y])
      (fun i _ => by fin_cases i <;> norm_num [t1_y])
      (show (3 / 10 : ℝ) < t1_DA by norm_num [t1_DA])
      (show (3 / 10 : ℝ) < DB by linarith [hDB_oo.1, show (3 / 10 : ℝ) < t1_DA by norm_num [t1_DA]]) hDB_oo.1
    have hgap_at_DA : p1PostBudget Finset.univ t1_wB t1_y t1_abar t1_DA <
        p1PostBudget Finset.univ t1_wA t1_x t1_abar t1_DA := by
      unfold p1PostBudget p1SM
      norm_num [Fin.sum_univ_two, t1_wA, t1_wB, t1_a, t1_b, t1_g, t1_x, t1_y, t1_abar, t1_DA]
    exact hanti.trans hgap_at_DA
  exact ⟨hmom, hm3, t1_FA_root, ⟨DpreA, hDpreA, hpreA, hstab_preA⟩, ⟨DpreB, hDpreB, hpreB, hstab_preB⟩,
    ⟨DB, hDB_oo, hDB_eq, hDB_above, hFA_uniq, hDB_uniq, hstabA, hstabB, hbud_strict, hbound⟩⟩

end T1_1

/-! ## Section 3: Workstream T1.2 — Theorem 7.5(iv) Before/After Pilot Witness -/

section T1_2

def t2_r : Fin 2 → ℝ := ![1 / 10, 2 / 5]
def t2_w : Fin 2 → ℝ := ![121 / 270, 4753 / 8073]
def t2_D : ℝ := 13 / 15
def t2_D' : ℝ := 27 / 28
def t2_rbar : ℝ := 2 / 5
def t2_mu : ℝ := 3 / 10
def t2_d0 : ℝ := 3 / 4
def t2_delta1 : ℝ := 1 / 10
def t2_nu : ℝ := 1 / 3
def t2_Wmin : ℝ := 2 / 5
def t2_Wbar : ℝ := 11 / 10
def t2_m : ℝ := 1 / 2

def t2_p (i : Fin 2) : Prop := i = 1
instance : DecidablePred t2_p := fun i => inferInstanceAs (Decidable (i = 1))

lemma t2_retained_filter : Finset.univ.filter (fun i => ¬ t2_p i) = ({0} : Finset (Fin 2)) := by
  decide

lemma t2_removed_filter : Finset.univ.filter t2_p = ({1} : Finset (Fin 2)) := by
  decide

lemma t2_kappa_pre : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D = 13 / 180 := by
  unfold p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D
  rw [show (13 / 15 - 1 / 4 : ℝ) ^ 2 - 4 * (1 / 5) ^ 2 * (1 / 4) * 1 = (7 / 12) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

lemma t2_kappa_post : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D' = 27 / 392 := by
  rw [show t2_D' = t1_DA by norm_num [t2_D', t1_DA]]
  exact t1_kappa_at_DA

lemma t2_pre_post_roots :
    p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 t2_D = 0 ∧
    p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 t2_D' = 0 := by
  constructor
  · unfold p1Fcut p1SM
    rw [t2_kappa_pre]
    norm_num [Fin.sum_univ_two, t2_w, t2_r, t2_D]
  · unfold p1Fcut p1SM
    rw [t2_kappa_post, t2_retained_filter]
    norm_num [t2_w, t2_r, t2_D']

/-- Theorem 7.3(iv) slope condition `≥ 1/3` on ALL of `[3/4, 1]` at both pre-pilot and post-pilot,
and root isolation on `(D, 1]` and `(D', 1]`. -/
lemma t2_regularity_and_isolation :
    (∃ Fpre' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpre' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpre' u)) ∧
    (∃ Fpost' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
          t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpost' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpost' u)) ∧
    (∀ u ∈ Ioc t2_D 1, p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 u ≠ 0) ∧
    (∀ u ∈ Ioc t2_D' 1,
      p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 u ≠ 0) := by
  have hpre_ex : ∃ Fpre' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpre' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpre' u) := by
    refine ⟨fun D =>
        let sD := Real.sqrt ((D - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2)
        let kD := p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D
        let dkD := -(((D - t1_abar) - sD) * (D - sD) / sD) / (2 * t1_A * t1_sX2)
        let SD := p1SM Finset.univ t2_w t2_r D
        let dSD := -(∑ i : Fin 2, t2_w i / (D - t2_r i) ^ 2)
        1 + 1 * (dkD * SD + kD * dSD),
      fun u hu => ?_, fun u hu => ?_⟩
    · have hdisc : 4 * t1_A ^ 2 * t1_sF2 * t1_sX2 < (u - t1_abar) ^ 2 := by
        have : t2_d0 ≤ u := hu.1
        unfold t2_d0 t1_abar t1_A t1_sF2 t1_sX2 at *; nlinarith
      have hru : ∀ i ∈ (Finset.univ : Finset (Fin 2)), t2_r i ≠ u := fun i _ => by
        have : t2_r i ≤ 2 / 5 := by fin_cases i <;> norm_num [t2_r]
        linarith [hu.1, show (2 / 5 : ℝ) < t2_d0 by norm_num [t2_d0]]
      exact p1Fcut_hasDerivAt Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 u
        (by norm_num [t1_A]) (by norm_num [t1_sX2]) hdisc hru
    · have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ t2_w i := fun i _ => by
        fin_cases i <;> norm_num [t2_w]
      have hr1 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), t2_r i < 3 / 4 := fun i _ => by
        fin_cases i <;> norm_num [t2_r]
      have hr2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), t2_r i < 4 / 5 := fun i _ => by
        fin_cases i <;> norm_num [t2_r]
      rcases le_total u (4 / 5) with hle | hge
      · have h := deriv_lb_shared Finset.univ t2_w t2_r 1 (3 / 4) (4 / 5) (9 / 20)
          (∑ i : Fin 2, t2_w i / (3 / 4 - t2_r i)) (∑ i : Fin 2, t2_w i / (3 / 4 - t2_r i) ^ 2) t2_nu
          zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hw hr1 le_rfl le_rfl (by simp only [Fin.sum_univ_two, t2_w, t2_r, t2_nu]; norm_num) ⟨hu.1, hle⟩
        simpa only [t1_abar, t1_A, t1_sF2, t1_sX2] using h.2
      · have h := deriv_lb_shared Finset.univ t2_w t2_r 1 (4 / 5) 1 (1 / 2)
          (∑ i : Fin 2, t2_w i / (4 / 5 - t2_r i)) (∑ i : Fin 2, t2_w i / (4 / 5 - t2_r i) ^ 2) t2_nu
          zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hw hr2 le_rfl le_rfl (by simp only [Fin.sum_univ_two, t2_w, t2_r, t2_nu]; norm_num) ⟨hge, hu.2⟩
        simpa only [t1_abar, t1_A, t1_sF2, t1_sX2] using h.2
  have hpost_ex : ∃ Fpost' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
          t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpost' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpost' u) := by
    refine ⟨fun D =>
        let sD := Real.sqrt ((D - t1_abar) ^ 2 - 4 * t1_A ^ 2 * t1_sF2 * t1_sX2)
        let kD := p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 D
        let dkD := -(((D - t1_abar) - sD) * (D - sD) / sD) / (2 * t1_A * t1_sX2)
        let SD := p1SM (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r D
        let dSD := -(∑ i ∈ (Finset.univ.filter fun i => ¬ t2_p i), t2_w i / (D - t2_r i) ^ 2)
        1 + 1 * (dkD * SD + kD * dSD),
      fun u hu => ?_, fun u hu => ?_⟩
    · have hdisc : 4 * t1_A ^ 2 * t1_sF2 * t1_sX2 < (u - t1_abar) ^ 2 := by
        have : t2_d0 ≤ u := hu.1
        unfold t2_d0 t1_abar t1_A t1_sF2 t1_sX2 at *; nlinarith
      have hru : ∀ i ∈ (Finset.univ.filter fun i => ¬ t2_p i), t2_r i ≠ u := fun i hi => by
        rw [t2_retained_filter, Finset.mem_singleton] at hi
        subst hi; norm_num [t2_r]; linarith [hu.1, show (1 / 10 : ℝ) < t2_d0 by norm_num [t2_d0]]
      exact p1Fcut_hasDerivAt (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
        t1_abar t1_A t1_sF2 t1_sX2 1 u (by norm_num [t1_A]) (by norm_num [t1_sX2]) hdisc hru
    · have h := deriv_lb_shared (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r 1
        (3 / 4) 1 (9 / 20)
        (∑ i ∈ (Finset.univ.filter fun i => ¬ t2_p i), t2_w i / (3 / 4 - t2_r i))
        (∑ i ∈ (Finset.univ.filter fun i => ¬ t2_p i), t2_w i / (3 / 4 - t2_r i) ^ 2) t2_nu
        zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun i _ => by fin_cases i <;> norm_num [t2_w])
        (fun i hi => by rw [t2_retained_filter, Finset.mem_singleton] at hi; subst hi; norm_num [t2_r])
        le_rfl le_rfl
        (by rw [t2_retained_filter]; simp only [Finset.sum_singleton, t2_w, t2_r, t2_nu]; norm_num) hu
      simpa only [t1_abar, t1_A, t1_sF2, t1_sX2] using h.2
  obtain ⟨Fpre', hpre_d, hpre_nu⟩ := hpre_ex
  obtain ⟨Fpost', hpost_d, hpost_nu⟩ := hpost_ex
  have hmono_pre := strictMonoOn_of_hasDerivAt_pos (by norm_num [t2_d0]) hpre_d
    (fun x hx => lt_of_lt_of_le (by norm_num [t2_nu]) (hpre_nu x hx))
  have hmono_post := strictMonoOn_of_hasDerivAt_pos (by norm_num [t2_d0]) hpost_d
    (fun x hx => lt_of_lt_of_le (by norm_num [t2_nu]) (hpost_nu x hx))
  refine ⟨⟨Fpre', hpre_d, hpre_nu⟩, ⟨Fpost', hpost_d, hpost_nu⟩, fun u hu => ?_, fun u hu => ?_⟩
  · have hD_mem : t2_D ∈ Icc t2_d0 1 := by norm_num [t2_d0, t2_D]
    have hu_mem : u ∈ Icc t2_d0 1 := ⟨by linarith [hD_mem.1, hu.1], hu.2⟩
    exact ne_of_gt (t2_pre_post_roots.1 ▸ hmono_pre hD_mem hu_mem hu.1)
  · have hDp_mem : t2_D' ∈ Icc t2_d0 1 := by norm_num [t2_d0, t2_D']
    have hu_mem : u ∈ Icc t2_d0 1 := ⟨by linarith [hDp_mem.1, hu.1], hu.2⟩
    exact ne_of_gt (t2_pre_post_roots.2 ▸ hmono_post hDp_mem hu_mem hu.1)

/-- Theorem 7.5(iv) (`CurrentMM.p1_pilot_equilibrium_correction`) for ALL `m : ℕ`, with exact
closed forms for the geometric series, strictly positive correction term, and nonzero naive bias. -/
lemma t2_pilot_correction_all_m (m : ℕ) :
    HasSum (fun n : ℕ => p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' (m + n) /
      t2_D ^ (n + 1)) ((100 / 207 : ℝ) * (1 / 10 : ℝ) ^ m) ∧
    (∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
      (25123 / 32292 : ℝ) * (2 / 5 : ℝ) ^ m) ∧
    (∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
      p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m - (t2_D - t1_abar) / (t2_D' - t1_abar) *
        (p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m +
          (t2_D' - t2_D) * ∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
            t1_abar t2_D' (m + n) / t2_D ^ (n + 1))) ∧
    ((t2_D' - t2_D) * ∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
        t1_abar t2_D' (m + n) / t2_D ^ (n + 1) = (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m) ∧
    0 < (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m ∧
    ((p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m -
        p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m) -
      ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
      -(41 / 4140 : ℝ) * (1 / 10 : ℝ) ^ m) ∧
    ((p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m -
        p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m) ≠
      ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i))) := by
  have hpil := p1_pilot_equilibrium_correction (Finset.univ : Finset (Fin 2)) t2_p t2_w t2_r
    t1_abar t2_D t2_D' m (by norm_num [t2_D])
    (fun i _ => by fin_cases i <;> norm_num [t2_r, t2_D])
    (fun i _ => by fin_cases i <;> norm_num [t2_r, t2_D'])
    (by norm_num [t2_D', t1_abar])
  have hlim : (∑ i ∈ Finset.univ.filter fun i => ¬ t2_p i,
      t2_w i * t2_r i ^ m * ((t2_D' - t1_abar) / (t2_D' - t2_r i)) / (t2_D - t2_r i)) =
      (100 / 207 : ℝ) * (1 / 10 : ℝ) ^ m := by
    rw [t2_retained_filter, Finset.sum_singleton]
    norm_num [t2_w, t2_r, t2_D', t1_abar, t2_D]
    ring
  have hHS : HasSum (fun n : ℕ => p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
      t1_abar t2_D' (m + n) / t2_D ^ (n + 1)) ((100 / 207 : ℝ) * (1 / 10 : ℝ) ^ m) := by
    simpa only [hlim] using hpil.1
  have htsum : (∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
      t1_abar t2_D' (m + n) / t2_D ^ (n + 1)) = (100 / 207 : ℝ) * (1 / 10 : ℝ) ^ m := hHS.tsum_eq
  have htrue : ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
      (25123 / 32292 : ℝ) * (2 / 5 : ℝ) ^ m := by
    rw [t2_removed_filter, Finset.sum_singleton]
    norm_num [t2_w, t2_r, t2_D, t1_abar]
    ring
  have hcorr : (t2_D' - t2_D) * ∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
      t1_abar t2_D' (m + n) / t2_D ^ (n + 1) = (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m := by
    rw [htsum]
    norm_num [t2_D', t2_D]
    ring
  have hcorr_pos : 0 < (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m := by positivity
  have hbias : (p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m -
      p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m) -
      ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
      -(41 / 4140 : ℝ) * (1 / 10 : ℝ) ^ m := by
    rw [htrue]
    unfold p1EffTap
    rw [t2_retained_filter, Finset.sum_singleton]
    norm_num [Fin.sum_univ_two, t2_w, t2_r, t2_D, t2_D', t1_abar]
    ring
  have hne : (p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m -
      p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m) ≠
      ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) := by
    intro heq
    have h0 : (-(41 / 4140 : ℝ) * (1 / 10 : ℝ) ^ m) = 0 := by rw [← hbias, heq, sub_self]
    have hneg : -(41 / 4140 : ℝ) * (1 / 10 : ℝ) ^ m < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  exact ⟨hHS, htrue, hpil.2, hcorr, hcorr_pos, hbias, hne⟩

/-- Master T1.2 certification theorem: verifies all Theorem 7.3(iv) population/root/slope/budget/Schur-stability
conditions at both `D = 13/15` (full) and `D' = 27/28` (retained) AND verifies the exact
`CurrentMM.p1_pilot_equilibrium_correction` identity and nondegeneracy for all `m : ℕ`. -/
theorem t1_2_theorem_7_5_iv_witness :
    (t2_r 0 ≠ t1_abar) ∧
    (t2_Wmin ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ t2_p i), t2_w i ∧
      ∑ i ∈ Finset.univ.filter (fun i => ¬ t2_p i), t2_w i ≤ t2_Wbar) ∧
    (t2_Wmin ≤ ∑ i : Fin 2, t2_w i ∧ ∑ i : Fin 2, t2_w i ≤ t2_Wbar) ∧
    (max (t1_abar + 2 * t1_A * (1 / 2) * 1) t2_rbar + t2_mu = t2_d0 ∧ t2_rbar + t2_mu < 1) ∧
    (t2_d0 ≤ t2_D - t2_delta1 ∧ t2_d0 ≤ t2_D' - t2_delta1 ∧ t2_D < t2_D' ∧ t2_D' < 1) ∧
    (p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 t2_D = 0) ∧
    (p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 t2_D' = 0) ∧
    (∃ Fpre' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpre' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpre' u)) ∧
    (∃ Fpost' : ℝ → ℝ,
      (∀ u ∈ Icc t2_d0 1,
        HasDerivAt (fun x => p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
          t1_abar t1_A t1_sF2 t1_sX2 1 x) (Fpost' u) u) ∧
      (∀ u ∈ Icc t2_d0 1, t2_nu ≤ Fpost' u)) ∧
    (∀ u ∈ Ioc t2_D 1, p1Fcut Finset.univ t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 u ≠ 0) ∧
    (∀ u ∈ Ioc t2_D' 1,
      p1Fcut (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t1_A t1_sF2 t1_sX2 1 u ≠ 0) ∧
    (p1PostBudget Finset.univ t2_w t2_r t1_abar t2_D = 1499267 / 3487536 ∧
      p1PostBudget Finset.univ t2_w t2_r t1_abar t2_D ≤ 1 - t2_m) ∧
    (p1PostBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' = 491 / 1701 ∧
      p1PostBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' ≤ 1 - t2_m) ∧
    (p1ReducedBudget Finset.univ t2_w t2_r t1_abar (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D) 1 t2_D =
      p1PostBudget Finset.univ t2_w t2_r t1_abar t2_D) ∧
    (p1ReducedBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar
        (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D') 1 t2_D' =
      p1PostBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D') ∧
    (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D *
        ∑ i : Fin 2, (t2_w i / (t2_D - t2_r i)) / (1 - t2_r i) < 1) ∧
    (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D' *
        ((t2_w 0 / (t2_D' - t2_r 0)) / (1 - t2_r 0)) < 1) ∧
    (∀ m : ℕ,
      HasSum (fun n : ℕ => p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' (m + n) /
        t2_D ^ (n + 1)) ((100 / 207 : ℝ) * (1 / 10 : ℝ) ^ m) ∧
      (∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)) =
        p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m - (t2_D - t1_abar) / (t2_D' - t1_abar) *
          (p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m +
            (t2_D' - t2_D) * ∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
              t1_abar t2_D' (m + n) / t2_D ^ (n + 1))) ∧
      ((t2_D' - t2_D) * ∑' n : ℕ, p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r
          t1_abar t2_D' (m + n) / t2_D ^ (n + 1) = (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m) ∧
      0 < (205 / 4347 : ℝ) * (1 / 10 : ℝ) ^ m ∧
      (p1EffTap Finset.univ t2_w t2_r t1_abar t2_D m -
          p1EffTap (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' m ≠
        ∑ i ∈ Finset.univ.filter t2_p, t2_w i * t2_r i ^ m * ((t2_D - t1_abar) / (t2_D - t2_r i)))) := by
  obtain ⟨hreg_pre, hreg_post, huniq_pre, huniq_post⟩ := t2_regularity_and_isolation
  have hred_pre : p1ReducedBudget Finset.univ t2_w t2_r t1_abar
      (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D) 1 t2_D =
      p1PostBudget Finset.univ t2_w t2_r t1_abar t2_D := by
    refine p1_eqcut_budget Finset.univ t2_w t2_r t1_abar _ 1 t2_D
      (by norm_num [t2_D]) (by norm_num [t2_D])
      (fun i _ => by fin_cases i <;> norm_num [t2_r, t2_D])
      (fun i _ => by fin_cases i <;> norm_num [t2_r])
      (by unfold p1SM; norm_num [Fin.sum_univ_two, t2_w, t2_r, t2_D])
      ?_
    have hr := t2_pre_post_roots.1
    unfold p1Fcut at hr
    linarith
  have hred_post : p1ReducedBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar
      (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D') 1 t2_D' =
      p1PostBudget (Finset.univ.filter fun i => ¬ t2_p i) t2_w t2_r t1_abar t2_D' := by
    refine p1_eqcut_budget _ t2_w t2_r t1_abar _ 1 t2_D'
      (by norm_num [t2_D']) (by norm_num [t2_D'])
      (fun i hi => by rw [t2_retained_filter, Finset.mem_singleton] at hi; subst hi; norm_num [t2_r, t2_D'])
      (fun i hi => by rw [t2_retained_filter, Finset.mem_singleton] at hi; subst hi; norm_num [t2_r])
      (by rw [t2_retained_filter]; unfold p1SM; norm_num [t2_w, t2_r, t2_D'])
      ?_
    have hr := t2_pre_post_roots.2
    unfold p1Fcut at hr
    linarith
  have hstab_pre : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D *
      ∑ i : Fin 2, (t2_w i / (t2_D - t2_r i)) / (1 - t2_r i) < 1 := by
    refine p1_eq_stability_K (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D) t2_D t2_r
      (fun i => t2_w i / (t2_D - t2_r i))
      (by rw [t2_kappa_pre]; norm_num) (by norm_num [t2_D])
      (fun i => by fin_cases i <;> norm_num [t2_r, t2_D])
      (fun i => by fin_cases i <;> norm_num [t2_w, t2_r, t2_D])
      ?_
    have hr := t2_pre_post_roots.1
    unfold p1Fcut p1SM at hr
    linarith
  have hstab_post : p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D' *
      ((t2_w 0 / (t2_D' - t2_r 0)) / (1 - t2_r 0)) < 1 := by
    have h := p1_eq_stability_K (K := 1) (p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D') t2_D'
      (fun _ => t2_r 0) (fun _ => t2_w 0 / (t2_D' - t2_r 0))
      (by rw [t2_kappa_post]; norm_num) (by norm_num [t2_D'])
      (fun _ => by norm_num [t2_r, t2_D']) (fun _ => by norm_num [t2_w, t2_r, t2_D'])
      ?_
    · simpa using h
    · have hr := t2_pre_post_roots.2
      rw [t2_retained_filter] at hr
      unfold p1Fcut p1SM at hr
      rw [Finset.sum_singleton] at hr
      simpa using show p1KappaMinus t1_abar t1_A t1_sF2 t1_sX2 t2_D' *
        (t2_w 0 / (t2_D' - t2_r 0)) = 1 - t2_D' by linarith
  refine ⟨by norm_num [t2_r, t1_abar],
    ⟨by rw [t2_retained_filter]; norm_num [t2_w, t2_Wmin],
      by rw [t2_retained_filter]; norm_num [t2_w, t2_Wbar]⟩,
    ⟨by norm_num [Fin.sum_univ_two, t2_w, t2_Wmin],
      by norm_num [Fin.sum_univ_two, t2_w, t2_Wbar]⟩,
    ⟨by norm_num [t1_abar, t1_A, t2_rbar, t2_mu, t2_d0], by norm_num [t2_rbar, t2_mu]⟩,
    by norm_num [t2_d0, t2_D, t2_D', t2_delta1],
    t2_pre_post_roots.1, t2_pre_post_roots.2, hreg_pre, hreg_post, huniq_pre, huniq_post,
    ⟨by unfold p1PostBudget p1SM; norm_num [Fin.sum_univ_two, t2_w, t2_r, t1_abar, t2_D],
      by unfold p1PostBudget p1SM; norm_num [Fin.sum_univ_two, t2_w, t2_r, t1_abar, t2_D, t2_m]⟩,
    ⟨by rw [t2_retained_filter]; unfold p1PostBudget p1SM; norm_num [t2_w, t2_r, t1_abar, t2_D'],
      by rw [t2_retained_filter]; unfold p1PostBudget p1SM; norm_num [t2_w, t2_r, t1_abar, t2_D', t2_m]⟩,
    hred_pre, hred_post, hstab_pre, hstab_post, fun m => ?_⟩
  obtain ⟨h1, _, h3, h4, h5, _, h7⟩ := t2_pilot_correction_all_m m
  exact ⟨h1, h3, h4, h5, h7⟩

end T1_2

end

end Paper1Revision97
