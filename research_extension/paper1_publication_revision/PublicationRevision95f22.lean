import PublicationRevision95f21

/-!
# Paper 1, Revision 95f22: existence thresholds of the dealer equation, the budgets after a memory cutoff, and small
feedback

* Part 1: the largest dealer risk aversion `A*` at which an admissible equilibrium exists (Online Supplement,
  "Fragility",
  "Several groups" and "Existence region"), for `ā = 0.6`, `σ_F² = 1`, `σ_ξ² = 0.25`.
* Part 2: the budgets `0.4081, 0.5134, 0.4009, 0.5016` after a rule that halts memories below `0.5`.
* Part 3: the first-order formula for small feedback, and the root between two memory rates.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-! ## Part 1: existence thresholds -/

/-- The largest `A` with an admissible root is within `e` of `p`: every `A ≤ p - e` has one and no `A ≥ p + e` has. -/
def Capacity {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (p e : ℝ) : Prop :=
  (∀ A : ℝ, 0 < A → A ≤ p - e → ∃ D, Admissible s r 0.6 A 1 0.25 D ∧ p1Fcut s w r 0.6 A 1 0.25 1 D = 0) ∧
  ∀ A : ℝ, p + e ≤ A → ∀ D, Admissible s r 0.6 A 1 0.25 D → p1Fcut s w r 0.6 A 1 0.25 1 D ≠ 0

theorem Fcut_mono_A {ι : Type*} {s : Finset ι} {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {A A' D m : ℝ}
    (hr : ∀ i ∈ s, r i ≤ m) (hA : 0 < A) (h : A ≤ A') (hD : 0.6 + A' < D) (hm : m < D) :
    p1Fcut s w r 0.6 A 1 0.25 1 D ≤ p1Fcut s w r 0.6 A' 1 0.25 1 D := by
  have := mul_le_mul_of_nonneg_right (kappa_mono_A hA h hD) ((SM_facts s hw hr).2.2 D hm)
  unfold p1Fcut
  linarith

/-- A point with `F ≤ 0` at `A₀` gives an admissible root at every smaller `A`. -/
theorem roots_below {ι : Type*} {s : Finset ι} {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {A0 d m : ℝ}
    (hr : ∀ i ∈ s, r i ≤ m) (hd : 0.6 + A0 < d) (hm : m < d) (h1 : d ≤ 1) (neg : p1Fcut s w r 0.6 A0 1 0.25 1 d ≤ 0) :
    ∀ A : ℝ, 0 < A → A ≤ A0 → ∃ D, Admissible s r 0.6 A 1 0.25 D ∧ p1Fcut s w r 0.6 A 1 0.25 1 D = 0 := by
  intro A hA h
  have neg' := (Fcut_mono_A hw hr hA h hd hm).trans neg
  have k := (kappaMinus_facts (abar := 0.6) (A := A) (sF2 := 1) (sX2 := 0.25) (by norm_num) hA (by norm_num)
    (by norm_num)).2.2 1 (by rw [dmin_cap]; show 0.6 + A < 1; linarith)
  have k2 := (SM_facts s hw hr).2.2 1 (hm.trans_le h1)
  have one : 0 ≤ p1Fcut s w r 0.6 A 1 0.25 1 1 := by
    unfold p1Fcut
    rw [sub_self, zero_add, one_mul]
    exact mul_nonneg k k2
  have hc : ConvexOn ℝ (Ioi (max (0.6 + A) m)) (p1Fcut s w r 0.6 A 1 0.25 1) :=
    Fcut_convex _ hw (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
      (by rw [dmin_cap]; exact le_max_left _ _) (fun i hi => (hr i hi).trans (le_max_right _ _))
  have lo : max (0.6 + A) m < d := max_lt (by linarith) hm
  have cont : ContinuousOn (p1Fcut s w r 0.6 A 1 0.25 1) (Icc d 1) :=
    (hc.continuousOn isOpen_Ioi).mono fun x hx => lt_of_lt_of_le lo hx.1
  obtain ⟨D, hD, h0⟩ := intermediate_value_Icc h1 cont ⟨neg', one⟩
  have l2 := max_lt_iff.1 (lt_of_lt_of_le lo hD.1)
  refine ⟨D, ⟨?_, fun i hi => (hr i hi).trans_lt l2.2, hD.2⟩, h0⟩
  rw [dmin_cap]
  exact l2.1

/-- The impact `κ_-` solves `A (σ_F² D² + σ_ξ² κ²) = D (D - ā) κ`. -/
theorem kappa_quadratic {A D : ℝ} (hA : 0 < A) (hD : 0.6 + A < D) :
    A * (D ^ 2 + 0.25 * p1KappaMinus 0.6 A 1 0.25 D ^ 2) = D * (D - 0.6) * p1KappaMinus 0.6 A 1 0.25 D := by
  have q := Real.sq_sqrt (show 0 ≤ (D - 0.6) ^ 2 - A ^ 2 by nlinarith)
  have e : p1KappaMinus 0.6 A 1 0.25 D * A = 2 * D * ((D - 0.6) - √((D - 0.6) ^ 2 - A ^ 2)) := by
    unfold p1KappaMinus
    rw [show (D - 0.6) ^ 2 - 4 * A ^ 2 * 1 * 0.25 = (D - 0.6) ^ 2 - A ^ 2 by ring]
    field_simp
    ring
  set k := p1KappaMinus 0.6 A 1 0.25 D
  set t := √((D - 0.6) ^ 2 - A ^ 2)
  refine mul_left_cancel₀ hA.ne' ?_
  linear_combination (0.25 * k * A + D * (D - 0.6 - t) / 2 - D * (D - 0.6)) * e + D ^ 2 * q

/-- No root at any `A ≥ A₀`, from a polynomial inequality: with `N S_M(D) = M`, `N > 0`, the inequality
`D (D - ā)(1 - D) N M < A₀ (σ_ξ² (1 - D)² N² + D² M²)`. -/
theorem no_roots_above {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {A0 : ℝ} (h0 : 0 < A0) (N M : ℝ → ℝ)
    (hN : ∀ D, Admissible s r 0.6 A0 1 0.25 D → 0 < N D ∧ p1SM s w r D * N D = M D)
    (hp : ∀ D, Admissible s r 0.6 A0 1 0.25 D →
      D * (D - 0.6) * ((1 - D) * N D) * M D < A0 * (0.25 * ((1 - D) * N D) ^ 2 + D ^ 2 * M D ^ 2)) :
    ∀ A : ℝ, A0 ≤ A → ∀ D, Admissible s r 0.6 A 1 0.25 D → p1Fcut s w r 0.6 A 1 0.25 1 D ≠ 0 := by
  intro A hA D hD hz
  have d1 := hD.1
  rw [dmin_cap] at d1
  have ad : Admissible s r 0.6 A0 1 0.25 D := ⟨by rw [dmin_cap]; linarith, hD.2⟩
  obtain ⟨n0, e⟩ := hN D ad
  have p := hp D ad
  have q := kappa_quadratic (h0.trans_le hA) d1
  unfold p1Fcut at hz
  set k := p1KappaMinus 0.6 A 1 0.25 D
  set S := p1SM s w r D
  have u : (1 - D) * N D = k * M D := by
    rw [← e]
    linear_combination (-(N D)) * hz
  rw [u] at p
  have c : D * (D - 0.6) * (k * M D) * M D = A * (0.25 * (k * M D) ^ 2 + D ^ 2 * M D ^ 2) := by
    linear_combination (-(M D) ^ 2) * q
  rw [c] at p
  have nn : 0 ≤ 0.25 * (k * M D) ^ 2 + D ^ 2 * M D ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hA nn]

theorem one_cleared {w A0 : ℝ} : ∀ D, Admissible Finset.univ (oneR 0.7) 0.6 A0 1 0.25 D →
    0 < D - 0.7 ∧ p1SM Finset.univ (oneW w) (oneR 0.7) D * (D - 0.7) = w := by
  intro D hD
  have h : 0 < D - 0.7 := sub_pos.2 (hD.2.1 0 (Finset.mem_univ _))
  refine ⟨h, ?_⟩
  simp only [p1SM, Fin.sum_univ_one, oneW, oneR]
  exact div_mul_cancel₀ _ h.ne'

/-- One group at `0.7` with weight `0.0005`: `A* = 0.3967`. -/
theorem capacity_w0005 : Capacity Finset.univ (oneW 0.0005) (oneR 0.7) 0.3967 0.00005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((996669 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 3967 4).sub (In.sci 5 5)) In.one (In.sci 25 2) In.one (oneEnc (In.sci 5 4)
        (In.sci 7 1))
      ((In.natCast 996669).div (In.natCast 1000000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 0.0005) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 0.0005) D hD).1
    have h1 := hD.2.2
    have d9 := hD.1
    rw [dmin_cap] at d9
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.95)
    have sq := sq_nonneg (D - 311459 / 312500)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- One group at `0.7` with weight `0.05`: `A* = 0.1297`. -/
theorem capacity_w05 : Capacity Finset.univ (oneW 0.05) (oneR 0.7) 0.1297 0.00005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((88098 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 1297 4).sub (In.sci 5 5)) In.one (In.sci 25 2) In.one (oneEnc (In.sci 5 2)
        (In.sci 7 1))
      ((In.natCast 88098).div (In.natCast 100000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 0.05) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 0.05) D hD).1
    have h1 := hD.2.2
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.7)
    have sq := sq_nonneg (D - 44049 / 50000)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- One group at `0.7` with weight `0.1`: `A* = 0.0677`. -/
theorem capacity_w1 : Capacity Finset.univ (oneW 0.1) (oneR 0.7) 0.0677 0.00005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((87792 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 677 4).sub (In.sci 5 5)) In.one (In.sci 25 2) In.one (oneEnc (In.sci 1 1)
        (In.sci 7 1))
      ((In.natCast 87792).div (In.natCast 100000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 0.1) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 0.1) D hD).1
    have h1 := hD.2.2
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.7)
    have sq := sq_nonneg (D - 5487 / 6250)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- One group at `0.7` with weight `0.2`: `A* = 0.0342`. -/
theorem capacity_w2 : Capacity Finset.univ (oneW 0.2) (oneR 0.7) 0.0342 0.00005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((877158 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 342 4).sub (In.sci 5 5)) In.one (In.sci 25 2) In.one (oneEnc (In.sci 2 1)
        (In.sci 7 1))
      ((In.natCast 877158).div (In.natCast 1000000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 0.2) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 0.2) D hD).1
    have h1 := hD.2.2
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.7)
    have sq := sq_nonneg (D - 438579 / 500000)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- One group at `0.7` with weight `1`: `A* = 0.006875`. -/
theorem capacity_one : Capacity Finset.univ (oneW 1) (oneR 0.7) 0.006875 0.0000005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((876914 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 6875 6).sub (In.sci 5 7)) In.one (In.sci 25 2) In.one (oneEnc In.one
        (In.sci 7 1))
      ((In.natCast 876914).div (In.natCast 1000000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 1) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 1) D hD).1
    have h1 := hD.2.2
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.7)
    have sq := sq_nonneg (D - 438457 / 500000)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- One group at `0.7` with weight `10`: `A* = 0.00068764`. -/
theorem capacity_ten : Capacity Finset.univ (oneW 10) (oneR 0.7) 0.00068764 0.000000005 := by
  constructor
  · refine fun A hA h => roots_below (m := 0.7) (d := ((876904 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ))
      (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR]) (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 68764 8).sub (In.sci 5 9)) In.one (In.sci 25 2) In.one (oneEnc (In.ofNat 10)
        (In.sci 7 1))
      ((In.natCast 876904).div (In.natCast 1000000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => D - 0.7) (fun _ => 10) one_cleared fun D hD => ?_
    have h7 := (one_cleared (w := 10) D hD).1
    have h1 := hD.2.2
    have a0 : (0 : ℝ) ≤ 1 - D := by linarith
    have b0 := (by linarith : (0 : ℝ) ≤ D - 0.7)
    have sq := sq_nonneg (D - 109613 / 125000)
    nlinarith only [mul_nonneg sq (mul_nonneg a0 a0), mul_nonneg sq (mul_nonneg a0 b0),
        mul_nonneg sq (mul_nonneg b0 b0), a0, b0]

/-- Two groups at `0.5` and `0.85` with weight `0.2` each: `A* = 0.0084`. -/
theorem capacity_two : Capacity Finset.univ ![0.2, 0.2] ![0.5, 0.85] 0.0084 0.00005 := by
  have rm : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (![0.5, 0.85] : Fin 2 → ℝ) i ≤ 0.85 := fun i _ => by
    fin_cases i <;> norm_num
  constructor
  · refine fun A hA h => roots_below (m := 0.85) (d := ((926 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) (fun i _ => by
      fin_cases i <;> norm_num) rm (by norm_num) (by norm_num) (by norm_num) ?_ A hA h
    exact (In.fcut (In.sci 6 1) ((In.sci 84 4).sub (In.sci 5 5)) In.one (In.sci 25 2) In.one
      (smEnc_two (w := ![0.2, 0.2]) (r := ![0.5, 0.85]) (In.sci 2 1) (In.sci 2 1) (In.sci 5 1) (In.sci 85 2))
      ((In.natCast 926).div (In.natCast 1000))).le In.zero (by decide +kernel)
  · refine no_roots_above (by norm_num) (fun D => (D - 0.5) * (D - 0.85)) (fun D => 0.4 * D - 0.27) (fun D hD => ?_)
      fun D hD => ?_
    · have h8 : (0.85 : ℝ) < D := hD.2.1 1 (Finset.mem_univ _)
      have p1 : 0 < D - 0.5 := by linarith
      have p2 : 0 < D - 0.85 := by linarith
      refine ⟨mul_pos p1 p2, ?_⟩
      simp only [p1SM, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · have h8 : (0.85 : ℝ) < D := hD.2.1 1 (Finset.mem_univ _)
      have a0 : (0 : ℝ) ≤ 1 - D := by linarith [hD.2.2]
      have b0 : (0 : ℝ) ≤ D - 0.85 := by linarith
      have sq := sq_nonneg (D - 92599 / 100000)
      have aa := mul_nonneg a0 a0
      have ab := mul_nonneg a0 b0
      have bb := mul_nonneg b0 b0
      nlinarith only [mul_nonneg sq (mul_nonneg aa aa), mul_nonneg sq (mul_nonneg aa ab),
          mul_nonneg sq (mul_nonneg ab ab),
        mul_nonneg sq (mul_nonneg ab bb), mul_nonneg sq (mul_nonneg bb bb), a0, b0]

/-- The factor `w A*` printed at `w = 1` and `w = 10`. -/
theorem capacity_scaled : (1 : ℝ) * 0.006875 = 0.006875 ∧ (10 : ℝ) * 0.00068764 = 0.0068764 := by norm_num

/-! ## Part 2: budgets after the cutoff rule -/

/-- The budget after halting every memory below `1/2`, for `a = 0.30`, `κ = 0.50` and two classes of weight `0.10`. -/
noncomputable def spacingBudget (r0 r1 : ℝ) : ℝ :=
  0.30 + ∑ i : Fin 2, if 1 / 2 < ![r0, r1] i then 0.50 * 0.10 / (1 - ![r0, r1] i) else 0

/-- **Budgets after the rule**: `0.4081` and `0.5134` at `Δ = 0.05`, `0.4009` and `0.5016` at `Δ = 0.00625`, for
memories
`c ∓ Δ/2` and `c + 3Δ/4`; the limits are `0.40` and `0.50`. -/
theorem cutoff_budgets_spacing :
    |spacingBudget (0.5 - 0.05 / 2) (0.5 + 3 * 0.05 / 4) - 0.4081| ≤ 0.00005 ∧
    |spacingBudget (0.5 + 0.05 / 2) (0.5 + 3 * 0.05 / 4) - 0.5134| ≤ 0.00005 ∧
    |spacingBudget (0.5 - 0.00625 / 2) (0.5 + 3 * 0.00625 / 4) - 0.4009| ≤ 0.00005 ∧
    |spacingBudget (0.5 + 0.00625 / 2) (0.5 + 3 * 0.00625 / 4) - 0.5016| ≤ 0.00005 := by
  unfold spacingBudget
  norm_num [Fin.sum_univ_two, abs_le]

/-! ## Part 3: small feedback, and a root between two memory rates -/

/-- The first-order values of part (iv) of the theorem at `ā = 0.6`, `A = 0.2`, with `k = κ_-` without feedback. -/
noncomputable def firstKappa (S : ℝ) : ℝ := let k := p1KappaMinus 0.6 0.2 1 0.25 1
  k + k ^ 2 * (0.6 + 2 * 0.2 * k * 0.25) / √0.12 * S
noncomputable def firstD (S : ℝ) : ℝ := 1 - p1KappaMinus 0.6 0.2 1 0.25 1 * S

/-- Weight `0.005` at `0.7`: the solved values and the first-order values. -/
theorem small_feedback_005 : ∃ D, IsPrincipal Finset.univ (oneW 0.005) (oneR 0.7) 0.6 0.2 1 0.25 1 D ∧
    |p1KappaMinus 0.6 0.2 1 0.25 D - 0.5457| ≤ 0.00005 ∧ |D - 0.9906| ≤ 0.00005 ∧
    |firstKappa (0.005 / (1 - 0.7)) - 0.5449| ≤ 0.00005 ∧ |firstD (0.005 / (1 - 0.7)) - 0.9911| ≤ 0.00005 := by
  have S := oneEnc (In.sci 5 3) (In.sci 7 1)
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  obtain ⟨D, hD, p, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.005) (r := oneR 0.7) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l := 990611367830)
        (u := 990611367836)
    (d := 1000000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  have kD := In.kappa (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) hD
  unfold firstKappa firstD
  exact ⟨D, p, by cert, by cert, by cert, by cert⟩

/-- Weight `0.01` at `0.7`: the solved values and the first-order values. -/
theorem small_feedback_01 : ∃ D, IsPrincipal Finset.univ (oneW 0.01) (oneR 0.7) 0.6 0.2 1 0.25 1 D ∧
    |p1KappaMinus 0.6 0.2 1 0.25 D - 0.5574| ≤ 0.00005 ∧
    |firstKappa (0.01 / (1 - 0.7)) - 0.5540| ≤ 0.00005 := by
  have S := oneEnc (In.sci 1 2) (In.sci 7 1)
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  obtain ⟨D, hD, p, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.01) (r := oneR 0.7) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l := 980099659147)
        (u := 980099659153)
    (d := 1000000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  have kD := In.kappa (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) hD
  unfold firstKappa
  exact ⟨D, p, by cert, by cert⟩

/-- **A root between two memory rates.** For `ā = 0.4`, `A = 0.1` and weight `0.02` at `0.55` and `0.9`, the equation
has a root
`D = 0.567` above `D_min = 0.5` and between the memories. (The spectral radius `0.95` is not covered.) -/
theorem root_between : dealerMin 0.4 0.1 1 0.25 = 0.5 ∧ ∃ D ∈ Ioo (0.55 : ℝ) 0.9, |D - 0.567| ≤ 0.0005 ∧
    p1Fcut Finset.univ ![0.02, 0.02] ![0.55, 0.9] 0.4 0.1 1 0.25 1 D = 0 := by
  constructor
  · unfold dealerMin
    rw [show √((1 : ℝ) * 0.25) = 0.5 by
      rw [show (1 : ℝ) * 0.25 = 0.5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    norm_num
  have S := smEnc_two (w := ![0.02, 0.02]) (r := ![0.55, 0.9]) (In.sci 2 2) (In.sci 2 2) (In.sci 55 2) (In.sci 9 1)
  have e := fun n : ℤ => In.fcut (In.sci 4 1) (In.sci 1 1) In.one (In.sci 25 2) In.one S (In.frac n 1000000000000)
  have c1 : Continuous (p1KappaMinus 0.4 0.1 1 0.25) := p1_kappaMinus_continuous 0.4 0.1 1 0.25
  have cont : ContinuousOn (p1Fcut Finset.univ ![0.02, 0.02] ![0.55, 0.9] 0.4 0.1 1 0.25 1)
      (Icc (((566574413250 : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ)) (((566574413256 : ℤ) : ℝ) /
          ((1000000000000 : ℕ) : ℝ))) := by
    unfold p1Fcut p1SM
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) ?_) (ContinuousOn.div continuousOn_const (by fun_prop) ?_)))
    · intro x hx
      have : (0.55 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      exact (by linarith : 0 < x - 0.55).ne'
    · intro x hx
      have : x < (0.9 : ℝ) := lt_of_le_of_lt hx.2 (by norm_num)
      exact (by linarith : x - 0.9 < 0).ne
  obtain ⟨D, hD, h⟩ := intermediate_value_Icc' (by norm_num) cont
    ⟨(e _).le In.zero (by decide +kernel), In.zero.le (e _) (by decide +kernel)⟩
  exact ⟨D, ⟨lt_of_lt_of_le (by norm_num) hD.1, lt_of_le_of_lt hD.2 (by norm_num)⟩,
    abs_le.2 ⟨by norm_num at hD ⊢; linarith [hD.1], by norm_num at hD ⊢; linarith [hD.2]⟩, h⟩

end Paper1Revision95F
