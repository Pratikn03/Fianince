import PublicationRevision95f14

/-!
# Paper 1, Revision 95f21: the table of solved equilibria (Online Supplement, numerical solution of Theorem
S-thm:inventory)

Primitives `ā = 0.6`, `A = 0.2`, `σ_F² = 1`, `σ_ξ² = 0.25`. Roots, impacts `κ_-(D)` and `κ_-(D) / D`. The column of
spectral radii is
not covered.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-- `κ`, `D` and `κ / D` of one row, each within its rounding error. -/
def Solved (D k d kd ek ed ekd : ℝ) : Prop :=
  |p1KappaMinus 0.6 0.2 1 0.25 D - k| ≤ ek ∧ |D - d| ≤ ed ∧ |p1KappaMinus 0.6 0.2 1 0.25 D / D - kd| ≤ ekd

/-- **Benchmark.** `Λ₀ = 0.12`; the two impacts without feedback are `0.536` (`0.5359`) and `7.46`, both roots of
`κ (1 - ā) = A (σ_F² + κ² σ_ξ²)`. -/
theorem solver_benchmark : ((1 - 0.6) ^ 2 - 4 * 0.2 ^ 2 * 1 * 0.25 : ℝ) = 0.12 ∧
    |p1KappaMinus 0.6 0.2 1 0.25 1 - 0.5359| ≤ 0.00005 ∧
    |((1 - 0.6 + √0.12) / (2 * 0.2 * 0.25) : ℝ) - 7.46| ≤ 0.005 ∧
    (let k := ((1 - 0.6 + √0.12) / (2 * 0.2 * 0.25) : ℝ); k * (1 - 0.6) = 0.2 * (1 + k ^ 2 * 0.25)) := by
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  refine ⟨by norm_num, by cert, by cert, ?_⟩
  have h : √(0.12 : ℝ) ^ 2 = 0.12 := Real.sq_sqrt (by norm_num)
  intro k
  simp only [k]
  linear_combination (-5 : ℝ) * h

theorem solved_cert {D k d kd ek ed ekd : ℝ} {X K' D' KD E1 E2 E3 : Iv} (h : In D X) (a : In k K') (b : In d D')
    (c : In kd KD)
    (e1 : In ek E1) (e2 : In ed E2) (e3 : In ekd E3)
    (t : ((Iv.abs (Iv.sub (Iv.foldK X) K')).below E1 && (Iv.abs (Iv.sub X D')).below E2 &&
      (Iv.abs (Iv.sub (Iv.div (Iv.foldK X) X) KD)).below E3) = true) : Solved D k d kd ek ed ekd := by
  simp only [Bool.and_eq_true] at t
  have q : In (p1KappaMinus 0.6 0.2 1 0.25 D) (Iv.foldK X) := In.kappa (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) h
  exact ⟨(q.sub a).abs.le e1 t.1.1, (h.sub b).abs.le e2 t.1.2, ((q.div h).sub c).abs.le e3 t.2⟩

/-- One group at `0.7` with weight `0.02`: exactly two admissible roots, `0.8180` (`κ = 1.0738`, slope `-2.42`) and the
principal
`0.9533` (`κ = 0.5916`, `κ / D = 0.6206`). -/
theorem solver_one_group : ∃ D1 D2 : ℝ, TwoRoots Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 1 D1 D2 ∧
    Solved D2 0.5916 0.9533 0.6206 0.00005 0.00005 0.00005 ∧ |D1 - 0.8180| ≤ 0.00005 ∧
    |p1KappaMinus 0.6 0.2 1 0.25 D1 - 1.0738| ≤ 0.00005 ∧
    |slopeF Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 1 D1 - -2.42| ≤ 0.005 := by
  have S := oneEnc (In.sci 2 2) (In.sci 7 1)
  have T : SM2Enc Finset.univ (oneW 0.02) (oneR 0.7) fun X => Iv.div (Iv.frac (2 : ℕ) (10 ^ 2))
      (Iv.pow (Iv.sub X (Iv.frac (7 : ℕ) (10 ^ 1))) 2) := by
    intro y Y hy
    rw [Fin.sum_univ_one]
    exact (In.sci 2 2).div ((hy.sub (In.sci 7 1)).pow 2)
  obtain ⟨D1, D2, h1, h2, h⟩ := twoRoots_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l1 := 817992897986) (u1 := 817992897992)
    (l2 := 953282060819) (u2 := 953282060825) (d := 1000000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  have k := In.kappa (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) h1
  have sl := In.slopeF (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S T h1
  exact ⟨D1, D2, h, solved_cert h2 (In.sci 5916 4) (In.sci 9533 4) (In.sci 6206 4) (In.sci 5 5) (In.sci 5 5)
      (In.sci 5 5)
    (by decide +kernel), by cert, by cert, (sl.sub (In.sci 242 2).neg).abs.le (In.sci 5 3) (by decide +kernel)⟩

/-- Weights `0.005, 0.005` at `0.5, 0.85`: `κ = 0.569147`, `D = 0.970292`, `κ / D = 0.586573`. -/
theorem solver_two_groups : ∃ D : ℝ, IsPrincipal Finset.univ ![0.005, 0.005] ![0.5, 0.85] 0.6 0.2 1 0.25 1 D ∧
    Solved D 0.569147 0.970292 0.586573 0.0000005 0.0000005 0.0000005 := by
  have r0 : In (0.5 : ℝ) _ := In.sci 5 1
  have r1 : In (0.85 : ℝ) _ := In.sci 85 2
  have S := smEnc_two (w := ![0.005, 0.005]) (r := ![0.5, 0.85]) (In.sci 5 3) (In.sci 5 3) r0 r1
  obtain ⟨D, hD, p, -⟩ := principal_cert (s := Finset.univ) (w := ![0.005, 0.005]) (r := ![0.5,
      0.85]) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l := 970292122745)
        (u := 970292122751)
    (d := 1000000000000) (fun i _ => by
      fin_cases i
      · exact r0.lt (In.frac _ _) (by decide +kernel)
      · exact r1.lt (In.frac _ _) (by decide +kernel)) (by decide +kernel)
  exact ⟨D, p, solved_cert hD (In.sci 569147 6) (In.sci 970292 6) (In.sci 586573 6) (In.sci 5 7) (In.sci 5 7)
      (In.sci 5 7) (by decide +kernel)⟩

/-- Gauss pair `0.01, 0.01` at `0.6 ± 0.2/√3`: `0.5759`, `0.9649`, `0.5969`. -/
theorem solver_gauss_pair : ∃ D : ℝ, IsPrincipal Finset.univ ![0.01, 0.01] ![0.6 - 0.2 / √3,
    0.6 + 0.2 / √3] 0.6 0.2 1 0.25 1 D ∧
    Solved D 0.5759 0.9649 0.5969 0.00005 0.00005 0.00005 := by
  have r0 : In (0.6 - 0.2 / √3 : ℝ) _ := (In.sci 6 1).sub ((In.sci 2 1).div (In.ofNat 3).sqrt)
  have r1 : In (0.6 + 0.2 / √3 : ℝ) _ := (In.sci 6 1).add ((In.sci 2 1).div (In.ofNat 3).sqrt)
  have S := smEnc_two (w := ![0.01, 0.01]) (r := ![0.6 - 0.2 / √3, 0.6 + 0.2 / √3]) (In.sci 1 2) (In.sci 1 2) r0 r1
  obtain ⟨D, hD, p, -⟩ := principal_cert (s := Finset.univ) (w := ![0.01, 0.01]) (r := ![0.6 - 0.2 / √3,
      0.6 + 0.2 / √3]) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l := 964923154580)
        (u := 964923154586)
    (d := 1000000000000) (fun i _ => by
      fin_cases i
      · exact r0.lt (In.frac _ _) (by decide +kernel)
      · exact r1.lt (In.frac _ _) (by decide +kernel)) (by decide +kernel)
  exact ⟨D, p, solved_cert hD (In.sci 5759 4) (In.sci 9649 4) (In.sci 5969 4) (In.sci 5 5) (In.sci 5 5) (In.sci 5 5)
      (by decide +kernel)⟩

/-- Radau pair `0.005, 0.015` at `0.4, 0.667` (`0.6 + 0.2/3`): `0.5743`, `0.9662`, `0.5945`. -/
theorem solver_radau_pair : ∃ D : ℝ, IsPrincipal Finset.univ ![0.005, 0.015] ![0.4, 0.6 + 0.2 / 3] 0.6 0.2 1 0.25 1 D ∧
    Solved D 0.5743 0.9662 0.5945 0.00005 0.00005 0.00005 := by
  have r0 : In (0.4 : ℝ) _ := In.sci 4 1
  have r1 : In (0.6 + 0.2 / 3 : ℝ) _ := (In.sci 6 1).add ((In.sci 2 1).div (In.ofNat 3))
  have S := smEnc_two (w := ![0.005, 0.015]) (r := ![0.4, 0.6 + 0.2 / 3]) (In.sci 5 3) (In.sci 15 3) r0 r1
  obtain ⟨D, hD, p, -⟩ := principal_cert (s := Finset.univ) (w := ![0.005, 0.015]) (r := ![0.4,
      0.6 + 0.2 / 3]) (a := 0.6) (A := 0.2)
    (f := 1) (x := 0.25) (th := 1) (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (l := 966162030221)
        (u := 966162030227)
    (d := 1000000000000) (fun i _ => by
      fin_cases i
      · exact r0.lt (In.frac _ _) (by decide +kernel)
      · exact r1.lt (In.frac _ _) (by decide +kernel)) (by decide +kernel)
  exact ⟨D, p, solved_cert hD (In.sci 5743 4) (In.sci 9662 4) (In.sci 5945 4) (In.sci 5 5) (In.sci 5 5) (In.sci 5 5)
      (by decide +kernel)⟩

/-- The split configuration `0.0025, 0.0025, 0.005` at `0.5, 0.5, 0.85` has the dealer equation of the two-group one at
every `D`. -/
theorem solver_split (a A f x θ D : ℝ) : p1Fcut Finset.univ ![0.0025, 0.0025, 0.005] ![0.5, 0.5, 0.85] a A f x θ D =
    p1Fcut Finset.univ ![0.005, 0.005] ![0.5, 0.85] a A f x θ D := by
  unfold p1Fcut p1SM
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Negative feedback**, `-0.2` at `0.7`: a root `D = 1.1767` of the dealer equation with `κ = 0.4212`,
`κ / D = 0.3579`. -/
theorem solver_negative : ∃ D : ℝ, p1Fcut Finset.univ (oneW (-0.2)) (oneR 0.7) 0.6 0.2 1 0.25 1 D = 0 ∧
    Solved D 0.4212 1.1767 0.3579 0.00005 0.00005 0.00005 := by
  have S := oneEnc (In.sci 2 1).neg (In.sci 7 1)
  have e := fun n : ℤ => In.fcut (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S (In.frac n 1000000000000)
  have c1 : Continuous (p1KappaMinus 0.6 0.2 1 0.25) := p1_kappaMinus_continuous 0.6 0.2 1 0.25
  have cont : ContinuousOn (p1Fcut Finset.univ (oneW (-0.2)) (oneR 0.7) 0.6 0.2 1 0.25 1)
      (Icc (((1176695799064 : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ)) (((1176695799070 : ℤ) : ℝ) /
          ((1000000000000 : ℕ) : ℝ))) := by
    unfold p1Fcut p1SM
    simp only [Fin.sum_univ_one, oneW, oneR]
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) (ContinuousOn.div continuousOn_const
        (by fun_prop) ?_))
    intro x hx
    have : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
    exact (by linarith : 0 < x - 0.7).ne'
  obtain ⟨D, hD, h⟩ := intermediate_value_Icc (by norm_num) cont
    ⟨(e _).le In.zero (by decide +kernel), In.zero.le (e _) (by decide +kernel)⟩
  exact ⟨D, h, solved_cert ((In.frac _ _).between (In.frac _ _) hD.1 hD.2) (In.sci 4212 4) (In.sci 11767 4)
      (In.sci 3579 4)
    (In.sci 5 5) (In.sci 5 5) (In.sci 5 5) (by decide +kernel)⟩

/-- No admissible root: `κ_- S_M` is decreasing, so `F(x) ≥ x - 1 + κ_-(1) S_M(1) > 0` above `D_min = 0.8`. -/
theorem no_root {ι : Type*} {s : Finset ι} {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i < 1)
    (h : 0.2 < p1KappaMinus 0.6 0.2 1 0.25 1 * p1SM s w r 1) :
    ∀ x, Admissible s r 0.6 0.2 1 0.25 x → p1Fcut s w r 0.6 0.2 1 0.25 1 x ≠ 0 := by
  intro x hx h0
  obtain ⟨-, k2, k3⟩ := kappaMinus_facts (abar := 0.6) (A := 0.2) (sF2 := 1) (sX2 := 0.25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hx8 := hx.1
  have e1 : (1 : ℝ) ∈ Ioi (dealerMin 0.6 0.2 1 0.25) := hx.1.trans_le hx.2.2
  have a := k2 (show x ∈ Ioi (dealerMin 0.6 0.2 1 0.25) from hx.1) e1 hx.2.2
  have b : p1SM s w r 1 ≤ p1SM s w r x := Finset.sum_le_sum fun i hi =>
    div_le_div_of_nonneg_left (hw i hi) (sub_pos.2 (hx.2.1 i hi)) (by linarith [hx.2.2])
  have b0 : 0 ≤ p1SM s w r 1 := Finset.sum_nonneg fun i hi => div_nonneg (hw i hi) (sub_pos.2 (hr i hi)).le
  have m := mul_le_mul a b b0 (k3 x hx.1)
  rw [dmin_fold] at hx8
  unfold p1Fcut at h0
  linarith

/-- **"No equilibrium" in the table**: weight `0.2` at `0.7`, and weights `0.1, 0.1` at `0.5, 0.85`, have no admissible
root. -/
theorem solver_none : (∀ x, Admissible Finset.univ (oneR 0.7) 0.6 0.2 1 0.25 x →
      p1Fcut Finset.univ (oneW 0.2) (oneR 0.7) 0.6 0.2 1 0.25 1 x ≠ 0) ∧
    ∀ x, Admissible Finset.univ ![0.5, 0.85] 0.6 0.2 1 0.25 x →
      p1Fcut Finset.univ ![0.1, 0.1] ![0.5, 0.85] 0.6 0.2 1 0.25 1 x ≠ 0 := by
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  have s1 := oneEnc (In.sci 2 1) (In.sci 7 1) 1 _ In.one
  have s2 := smEnc_two (w := ![0.1, 0.1]) (r := ![0.5, 0.85]) (In.sci 1 1) (In.sci 1 1) (In.sci 5 1)
      (In.sci 85 2) 1 _ In.one
  refine ⟨no_root (fun _ _ => by norm_num [oneW]) (fun _ _ => by norm_num [oneR]) (by cert),
    no_root (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) (by cert)⟩

end Paper1Revision95F
