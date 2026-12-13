import PublicationRevision95f5

/-!
# Paper 1, Revision 95f14: the other dealer examples

* Part 1: the second example after Main Theorem 7.3 (check (c)): two populations with the same pre-cut root and budget.
* Part 2: the realization whose shared root is principal (check (f)).
* Part 3: the one-group example of the Technical Appendix (why the largest root has to be checked).
* Part 4: the fold of the calibration "Near the fold" of the Technical Appendix, and the dealer capacity `A* = 0.2547`.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-! ## Part 1: equal before the cut, different after it -/

/-- One group. -/
def oneW (w : ℝ) : Fin 1 → ℝ := fun _ => w
def oneR (r : ℝ) : Fin 1 → ℝ := fun _ => r

/-- Memories `0` and `0.93` of the second population. -/
noncomputable def pairR : Fin 2 → ℝ := ![0, 0.93]

theorem oneEnc {w r : ℝ} {W R : Iv} (hw : In w W) (hr : In r R) :
    SMEnc Finset.univ (oneW w) (oneR r) (Iv.sm1 W R) := smEnc_one hw hr

/-- Weights that match `S_M(D)` and `S_M(1)` of the one-group population, solved for. -/
theorem matched_weights {w : Fin 2 → ℝ} {D : ℝ} (h0 : D ≠ 0) (h1 : D - 0.93 ≠ 0)
    (hc : 1 / (D - 0.93) - 1 / (1 - 0.93) / D ≠ 0)
    (e1 : p1SM Finset.univ w pairR D = p1SM Finset.univ (oneW 0.02) (oneR 0.7) D)
    (e2 : p1SM Finset.univ w pairR 1 = p1SM Finset.univ (oneW 0.02) (oneR 0.7) 1) :
    w 1 = (0.02 / (D - 0.7) - 0.02 / (1 - 0.7) / D) / (1 / (D - 0.93) - 1 / (1 - 0.93) / D) ∧
      w 0 = 0.02 / (1 - 0.7) - w 1 / (1 - 0.93) := by
  have a1 : w 0 / D + w 1 / (D - 0.93) = 0.02 / (D - 0.7) := by
    have := e1
    simp only [p1SM, Fin.sum_univ_two, Fin.sum_univ_one, pairR, oneW, oneR, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero] at this
    exact this
  have a2 : w 0 + w 1 / (1 - 0.93) = 0.02 / (1 - 0.7) := by
    have := e2
    simp only [p1SM, Fin.sum_univ_two, Fin.sum_univ_one, pairR, oneW, oneR, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, div_one] at this
    exact this
  refine ⟨?_, by linarith⟩
  rw [eq_div_iff hc, ← a1, ← a2]
  field_simp
  ring

/-- The pre-cut principal root of the one-group population. -/
theorem c_root : ∃ D, In D ((Iv.frac 95328206082282428821 100000000000000000000).hullOf
    (Iv.frac 95328206082282428827 100000000000000000000)) ∧
    IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 1 D := by
  obtain ⟨D, h, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 1) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one (oneEnc (In.sci 2 2) (In.sci 7 1))
    (l := 95328206082282428821) (u := 95328206082282428827) (d := 100000000000000000000)
    (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  exact ⟨D, h, k⟩

/-- **Check (c).** The one-group population (memory `0.7`, weight `0.02`) and the population with memories `0` and
`0.93`
whose weights solve the two matching equations share the principal root `0.9533` (`0.953`) and the budget `0.6871`
(`0.687`).
The weights exist, are positive, and are `0.062054` and `0.00032288`. After a 50% cut the budgets are `0.6379` and
`0.6286`
(`0.638` and `0.629`); the reductions differ by `16%` of the larger. -/
theorem second_example : ∃ (D Q Q' : ℝ) (w : Fin 2 → ℝ),
    IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 1 D ∧
    (p1SM Finset.univ w pairR D = p1SM Finset.univ (oneW 0.02) (oneR 0.7) D ∧
      p1SM Finset.univ w pairR 1 = p1SM Finset.univ (oneW 0.02) (oneR 0.7) 1) ∧
    IsPrincipal Finset.univ w pairR 0.6 0.2 1 0.25 1 D ∧
    IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (1 / 2) Q ∧
    IsPrincipal Finset.univ w pairR 0.6 0.2 1 0.25 (1 / 2) Q' ∧
    (0 < w 0 ∧ |w 0 - 0.062054| ≤ 0.0000005 ∧ 0 < w 1 ∧ |w 1 - 0.00032288| ≤ 0.000000005) ∧
    |D - 0.9533| ≤ 0.00005 ∧ |p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 D - 0.6871| ≤ 0.00005 ∧
    p1PostBudget Finset.univ w pairR 0.6 D = p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 D ∧
    |p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 Q - 0.6379| ≤ 0.00005 ∧
    |p1PostBudget Finset.univ w pairR 0.6 Q' - 0.6286| ≤ 0.00005 ∧
    |1 - (p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 D - p1PostBudget Finset.univ (oneW 0.02)
        (oneR 0.7) 0.6 Q) /
      (p1PostBudget Finset.univ w pairR 0.6 D - p1PostBudget Finset.univ w pairR 0.6 Q') - 0.16| ≤ 0.005 := by
  obtain ⟨D, hD, pD⟩ := c_root
  have S1 := oneEnc (In.sci 2 2) (In.sci 7 1)
  have d0 : 0 < D := In.zero.lt hD (by decide +kernel)
  have d1 : 0 < D - 0.93 := In.zero.lt (hD.sub (In.sci 93 2)) (by decide +kernel)
  have dc : 0 < 1 / (D - 0.93) - 1 / (1 - 0.93) / D := by cert
  set x := (0.02 / (D - 0.7) - 0.02 / (1 - 0.7) / D) / (1 / (D - 0.93) - 1 / (1 - 0.93) / D) with hx
  set w : Fin 2 → ℝ := ![0.02 / (1 - 0.7) - x / (1 - 0.93), x] with hw
  have hxI : In x _ := (((In.sci 2 2).div (hD.sub (In.sci 7 1))).sub (((In.sci 2 2).div (In.one.sub
      (In.sci 7 1))).div hD)).div
    ((In.one.div (hD.sub (In.sci 93 2))).sub ((In.one.div (In.one.sub (In.sci 93 2))).div hD))
  have w0I : In (w 0) _ := ((In.sci 2 2).div (In.one.sub (In.sci 7 1))).sub (hxI.div (In.one.sub (In.sci 93 2)))
  have w1I : In (w 1) _ := hxI
  have p0 : 0 < w 0 := In.zero.lt w0I (by decide +kernel)
  have p1 : 0 < w 1 := In.zero.lt w1I (by decide +kernel)
  have S2 := smEnc_two (w := w) (r := pairR) w0I w1I In.zero (In.sci 93 2)
  have e2 : p1SM Finset.univ w pairR 1 = p1SM Finset.univ (oneW 0.02) (oneR 0.7) 1 := by
    simp only [p1SM, Fin.sum_univ_two, Fin.sum_univ_one, pairR, oneW, oneR, Matrix.cons_val_zero, Matrix.cons_val_one,
        hw]
    ring
  have e1 : p1SM Finset.univ w pairR D = p1SM Finset.univ (oneW 0.02) (oneR 0.7) D := by
    simp only [p1SM, Fin.sum_univ_two, Fin.sum_univ_one, pairR, oneW, oneR, Matrix.cons_val_zero, Matrix.cons_val_one,
        hw,
      sub_zero]
    have k : x * (1 / (D - 0.93) - 1 / (1 - 0.93) / D) = 0.02 / (D - 0.7) - 0.02 / (1 - 0.7) / D := by
      rw [hx, div_mul_cancel₀ _ dc.ne']
    have k2 : (0.02 / (1 - 0.7) - x / (1 - 0.93)) / D + x / (D - 0.93) =
        0.02 / (1 - 0.7) / D + x * (1 / (D - 0.93) - 1 / (1 - 0.93) / D) := by ring
    rw [k2, k]
    ring
  have rlt : ∀ y : ℝ, 0.93 < y → ∀ i ∈ (Finset.univ : Finset (Fin 2)), pairR i < y := by
    intro y hy i _
    fin_cases i
    · show (0 : ℝ) < y
      linarith
    · exact hy
  have wpos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact p0.le
    · exact p1.le
  -- the shared root is principal for the second population
  obtain ⟨D', hD', pD', un⟩ := principal_cert (s := Finset.univ) (w := w) (r := pairR) (a := 0.6) (A := 0.2) (f := 1)
    (x := 0.25) (th := 1) wpos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one S2
    (l := 95328206) (u := 95328207) (d := 100000000) (rlt _ (by norm_num)) (by decide +kernel)
  have root2 : p1Fcut Finset.univ w pairR 0.6 0.2 1 0.25 1 D = 0 := by
    have := pD.2.1
    unfold p1Fcut at this ⊢
    rw [e1]
    exact this
  have eD : D = D' := un D ((In.frac 95328206 100000000).le hD (by decide +kernel)) root2
  rw [← eD] at pD'
  obtain ⟨Q, hQ, pQ, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 1 / 2) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) (In.one.div (In.ofNat 2)) S1
    (l := 980099659147) (u := 980099659153) (d := 1000000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  obtain ⟨Q', hQ', pQ', -⟩ := principal_cert (s := Finset.univ) (w := w) (r := pairR) (a := 0.6) (A := 0.2) (f := 1)
    (x := 0.25) (th := 1 / 2) wpos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) (In.one.div (In.ofNat 2)) S2
    (l := 980605311285) (u := 980605311291) (d := 1000000000000) (rlt _ (by norm_num)) (by decide +kernel)
  have b1 := In.post (In.sci 6 1) S1 hD
  have b2 := In.post (In.sci 6 1) S1 hQ
  have b3 := In.post (In.sci 6 1) S2 hQ'
  have eB : p1PostBudget Finset.univ w pairR 0.6 D = p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 D := by
    unfold p1PostBudget
    rw [e1, e2]
  refine ⟨D, Q, Q', w, pD, ⟨e1, e2⟩, pD', pQ, pQ', ⟨p0, ?_, p1, ?_⟩, by cert, by cert, eB, by cert, by cert, ?_⟩
  · exact (w0I.sub (In.sci 62054 6)).abs.le (In.sci 5 7) (by decide +kernel)
  · exact (w1I.sub (In.sci 32288 8)).abs.le (In.sci 5 9) (by decide +kernel)
  · rw [eB]
    cert

/-! ## Part 2: a shared principal root -/

/-- Primitives of check (f): `a* = 0.05`, `κ* = 0.1`, effective weight `0.2`, `σ_F² = 1`, `σ_ξ² = 0.25`. The root is
`D = 1 - κ* W̃ / (1 - a*) = 93/95`, and `ā = a* D`, `A = κ* (D - ā) / (σ_F² + κ*² σ_ξ²)`. -/
noncomputable def fA : ℝ := 0.1 * (93 / 95 - 0.05 * (93 / 95)) / (1 + 0.1 ^ 2 * 0.25)

def Iv.fA : Iv := div (mul (frac (1 : ℕ) (10 ^ 1)) (sub (div (frac (93 : ℕ) 1) (frac (95 : ℕ) 1))
  (mul (frac (5 : ℕ) (10 ^ 2)) (div (frac (93 : ℕ) 1) (frac (95 : ℕ) 1))))) (add (frac 1 1)
    (mul (pow (frac (1 : ℕ) (10 ^ 1)) 2) (frac (25 : ℕ) (10 ^ 2))))

theorem fA_enc : In fA Iv.fA := ((In.sci 1 1).mul (((In.ofNat 93).div (In.ofNat 95)).sub ((In.sci 5 2).mul
  ((In.ofNat 93).div (In.ofNat 95))))).div (In.one.add (((In.sci 1 1).pow 2).mul (In.sci 25 2)))

/-- At the constructed root the reduced form has `a* = 0.05` and `κ* = 0.1`, for every rule with weights adding to one.
-/
theorem f_constructed (ω r : Fin 2 → ℝ) (hω : ω 0 + ω 1 = 1) (hr : ∀ i, r i < 93 / 95) :
    p1Fcut Finset.univ (primW 0.2 (93 / 95) (0.05 * (93 / 95)) ω r) r (0.05 * (93 / 95)) fA 1 0.25 1 (93 / 95) = 0 ∧
      0.05 * (93 / 95) / (93 / 95) = (0.05 : ℝ) ∧ p1KappaMinus (0.05 * (93 / 95)) fA 1 0.25 (93 / 95) /
          (93 / 95) = 0.1 := by
  have q2 : ((93 / 95 : ℝ) - 0.05 * (93 / 95)) ^ 2 - 4 * fA ^ 2 * 1 * 0.25 = (0.93 * (0.9975 / 1.0025)) ^ 2 := by
    unfold fA; norm_num
  refine ⟨constructed_root ω r hω hr (q := 0.93 * (0.9975 / 1.0025)) (by norm_num) q2 (by unfold fA; norm_num),
    by norm_num, ?_⟩
  unfold p1KappaMinus
  rw [q2, Real.sqrt_sq (by norm_num)]
  unfold fA
  norm_num

/-- Check (f), Gauss economy: the two admissible roots are `0.670` and the constructed `93/95 = 0.979`, where the slope
is `0.94`. -/
theorem f_gauss : ∃ D1 : ℝ, TwoRoots Finset.univ (primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO (gaussR 0.6 0.1))
    (gaussR 0.6 0.1)
    (0.05 * (93 / 95)) fA 1 0.25 1 D1 (93 / 95) ∧ |D1 - 0.670| ≤ 0.0005 ∧ |(93 / 95 : ℝ) - 0.979| ≤ 0.0005 ∧
    |slopeF Finset.univ (primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO (gaussR 0.6 0.1)) (gaussR 0.6 0.1)
      (0.05 * (93 / 95)) fA 1 0.25 1 (93 / 95) - 0.94| ≤ 0.005 := by
  have hD : In (93 / 95 : ℝ) _ := (In.ofNat 93).div (In.ofNat 95)
  have ha : In (0.05 * (93 / 95) : ℝ) _ := (In.sci 5 2).mul hD
  obtain ⟨r0, r1⟩ := In.gauss (c := 0.6) (Δ := 0.1) (In.sci 6 1) (In.sci 1 1)
  have w0 : In (primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO (gaussR 0.6 0.1) 0) _ := In.primW (In.sci 2 1) hD ha
      (In.one.div (In.ofNat 2)) r0
  have w1 : In (primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO (gaussR 0.6 0.1) 1) _ := In.primW (In.sci 2 1) hD ha
      (In.one.div (In.ofNat 2)) r1
  have S := smEnc_two w0 w1 r0 r1
  have T := sm2Enc_two w0 w1 r0 r1
  have wp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO
      (gaussR 0.6 0.1) i := by
    intro i _
    fin_cases i
    · exact In.zero.le w0 (by decide +kernel)
    · exact In.zero.le w1 (by decide +kernel)
  have rl : ∀ i ∈ (Finset.univ : Finset (Fin 2)), gaussR 0.6 0.1 i < ((669587763640 : ℤ) : ℝ) /
      ((1000000000000 : ℕ) : ℝ) := by
    intro i _
    fin_cases i
    · exact r0.lt (In.frac _ _) (by decide +kernel)
    · exact r1.lt (In.frac _ _) (by decide +kernel)
  obtain ⟨D1, D2, h1, h2, h⟩ := twoRoots_cert (s := Finset.univ)
    (w := primW 0.2 (93 / 95) (0.05 * (93 / 95)) gaussO (gaussR 0.6 0.1)) (r := gaussR 0.6 0.1) (a := 0.05 *
        (93 / 95)) (A := fA)
    (f := 1) (x := 0.25) (th := 1) wp (by norm_num) (by unfold fA; norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha fA_enc In.one (In.sci 25 2) In.one S (l1 := 669587763640) (u1 := 669587763646) (l2 := 978947368418)
        (u2 := 978947368424) (d := 1000000000000) rl
    (by decide +kernel)
  have hr : ∀ i, gaussR 0.6 0.1 i < 93 / 95 := fun i => by
    fin_cases i
    · exact r0.lt hD (by decide +kernel)
    · exact r1.lt hD (by decide +kernel)
  have root := (f_constructed gaussO (gaussR 0.6 0.1) (by norm_num [gaussO]) hr).1
  have ad : Admissible Finset.univ (gaussR 0.6 0.1) (0.05 * (93 / 95)) fA 1 0.25 (93 / 95) :=
    ⟨(In.dealerMin ha fA_enc In.one (In.sci 25 2)).lt hD (by decide +kernel), fun i _ => hr i, by norm_num⟩
  have e : D2 = 93 / 95 := by
    rcases (h.2 (93 / 95)).1 ⟨ad, root⟩ with e | e
    · exact absurd e.symm (h1.lt hD (by decide +kernel)).ne
    · exact e.symm
  rw [e] at h
  have k := In.slopeF ha fA_enc In.one (In.sci 25 2) In.one S T hD
  exact ⟨D1, h, by cert, by norm_num [abs_le], by cert⟩

/-- Check (f), Gauss-Radau economy: the two admissible roots are `0.650` and the constructed `93/95 = 0.979`, where the
slope
is `0.94`. -/
theorem f_radau : ∃ D1 : ℝ, TwoRoots Finset.univ (primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO (radauR 0.6 0.1))
    (radauR 0.6 0.1)
    (0.05 * (93 / 95)) fA 1 0.25 1 D1 (93 / 95) ∧ |D1 - 0.650| ≤ 0.0005 ∧ |(93 / 95 : ℝ) - 0.979| ≤ 0.0005 ∧
    |slopeF Finset.univ (primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO (radauR 0.6 0.1)) (radauR 0.6 0.1)
      (0.05 * (93 / 95)) fA 1 0.25 1 (93 / 95) - 0.94| ≤ 0.005 := by
  have hD : In (93 / 95 : ℝ) _ := (In.ofNat 93).div (In.ofNat 95)
  have ha : In (0.05 * (93 / 95) : ℝ) _ := (In.sci 5 2).mul hD
  obtain ⟨r0, r1⟩ := In.radau (c := 0.6) (Δ := 0.1) (In.sci 6 1) (In.sci 1 1)
  have w0 : In (primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO (radauR 0.6 0.1) 0) _ := In.primW (In.sci 2 1) hD ha
      (In.one.div (In.ofNat 4)) r0
  have w1 : In (primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO (radauR 0.6 0.1) 1) _ := In.primW (In.sci 2 1) hD ha
      ((In.ofNat 3).div (In.ofNat 4)) r1
  have S := smEnc_two w0 w1 r0 r1
  have T := sm2Enc_two w0 w1 r0 r1
  have wp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO
      (radauR 0.6 0.1) i := by
    intro i _
    fin_cases i
    · exact In.zero.le w0 (by decide +kernel)
    · exact In.zero.le w1 (by decide +kernel)
  have rl : ∀ i ∈ (Finset.univ : Finset (Fin 2)), radauR 0.6 0.1 i < ((650255989148 : ℤ) : ℝ) /
      ((1000000000000 : ℕ) : ℝ) := by
    intro i _
    fin_cases i
    · exact r0.lt (In.frac _ _) (by decide +kernel)
    · exact r1.lt (In.frac _ _) (by decide +kernel)
  obtain ⟨D1, D2, h1, h2, h⟩ := twoRoots_cert (s := Finset.univ)
    (w := primW 0.2 (93 / 95) (0.05 * (93 / 95)) radauO (radauR 0.6 0.1)) (r := radauR 0.6 0.1) (a := 0.05 *
        (93 / 95)) (A := fA)
    (f := 1) (x := 0.25) (th := 1) wp (by norm_num) (by unfold fA; norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha fA_enc In.one (In.sci 25 2) In.one S (l1 := 650255989148) (u1 := 650255989154) (l2 := 978947368418)
        (u2 := 978947368424) (d := 1000000000000) rl
    (by decide +kernel)
  have hr : ∀ i, radauR 0.6 0.1 i < 93 / 95 := fun i => by
    fin_cases i
    · exact r0.lt hD (by decide +kernel)
    · exact r1.lt hD (by decide +kernel)
  have root := (f_constructed radauO (radauR 0.6 0.1) (by norm_num [radauO]) hr).1
  have ad : Admissible Finset.univ (radauR 0.6 0.1) (0.05 * (93 / 95)) fA 1 0.25 (93 / 95) :=
    ⟨(In.dealerMin ha fA_enc In.one (In.sci 25 2)).lt hD (by decide +kernel), fun i _ => hr i, by norm_num⟩
  have e : D2 = 93 / 95 := by
    rcases (h.2 (93 / 95)).1 ⟨ad, root⟩ with e | e
    · exact absurd e.symm (h1.lt hD (by decide +kernel)).ne
    · exact e.symm
  rw [e] at h
  have k := In.slopeF ha fA_enc In.one (In.sci 25 2) In.one S T hD
  exact ⟨D1, h, by cert, by norm_num [abs_le], by cert⟩

/-! ## Part 3: the one-group example of the Technical Appendix -/

/-- `ā = r = 0.20`, `w = 0.15`, `σ_ξ = σ_e = 1`, `A = 0.60 / (1 + ϱ²)`: `D = 0.80` is a root for every `ϱ ≥ 1`, with
impact
`κ = 0.80`, and for `ϱ > 1` the slope there is `1 - (1 + ϱ²) / (3 (ϱ² - 1)) - 1/12`. -/
theorem one_group_root {ϱ : ℝ} (h : 1 ≤ ϱ) :
    p1Fcut Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + ϱ ^ 2)) (ϱ ^ 2) 1 1 0.8 = 0 ∧
    p1KappaMinus 0.2 (0.6 / (1 + ϱ ^ 2)) (ϱ ^ 2) 1 0.8 = 0.8 ∧
    (1 < ϱ → slopeF Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + ϱ ^ 2)) (ϱ ^ 2) 1 1 0.8 =
      1 - (1 + ϱ ^ 2) / (3 * (ϱ ^ 2 - 1)) - 1 / 12) := by
  have h2 : 1 ≤ ϱ ^ 2 := by nlinarith
  have q2 : ((0.8 : ℝ) - 0.2) ^ 2 - 4 * (0.6 / (1 + ϱ ^ 2)) ^ 2 * ϱ ^ 2 * 1 = (0.6 * (ϱ ^ 2 - 1) /
      (1 + ϱ ^ 2)) ^ 2 := by
    field_simp
    ring
  have q0 : 0 ≤ 0.6 * (ϱ ^ 2 - 1) / (1 + ϱ ^ 2) := div_nonneg (by nlinarith) (by positivity)
  have s1 : p1SM Finset.univ (oneW 0.15) (oneR 0.2) 0.8 = 0.25 := by
    rw [p1SM, Fin.sum_univ_one]
    norm_num [oneW, oneR]
  have k : p1KappaMinus 0.2 (0.6 / (1 + ϱ ^ 2)) (ϱ ^ 2) 1 0.8 = 0.8 := by
    unfold p1KappaMinus
    rw [q2, Real.sqrt_sq q0]
    field_simp
    ring
  refine ⟨?_, k, fun h1 => ?_⟩
  · unfold p1Fcut
    rw [k, s1]
    norm_num
  · have h3 : 0 < ϱ ^ 2 - 1 := by nlinarith
    unfold slopeF
    rw [k, s1, q2, Real.sqrt_sq q0, Fin.sum_univ_one]
    simp only [oneW, oneR]
    field_simp
    ring

/-- **The fold example.** At `ϱ = 3` the slope is `0.5` and `0.80` is the principal root; at `ϱ = √(15/7)` the slope is
zero;
at `ϱ = 1.1` the slope is `-2.59`, there are exactly two roots, and the largest is `0.8672`. -/
theorem one_group_example :
    (slopeF Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + 3 ^ 2)) (3 ^ 2) 1 1 0.8 = 0.5 ∧
      IsPrincipal Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + 3 ^ 2)) (3 ^ 2) 1 1 0.8) ∧
    slopeF Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + √(15 / 7) ^ 2)) (√(15 / 7) ^ 2) 1 1 0.8 = 0 ∧
    |slopeF Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + 1.1 ^ 2)) (1.1 ^ 2) 1 1 0.8 - -2.59| ≤ 0.005 ∧
    ∃ D, TwoRoots Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + 1.1 ^ 2)) (1.1 ^ 2) 1 1 0.8 D ∧
      |D - 0.8672| ≤ 0.00005 := by
  have S := oneEnc (In.sci 15 2) (In.sci 2 1)
  have wp : ∀ i ∈ (Finset.univ : Finset (Fin 1)), 0 ≤ oneW 0.15 i := fun _ _ => by norm_num [oneW]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [(one_group_root (by norm_num)).2.2 (by norm_num)]
    norm_num
  · have hA : In (0.6 / (1 + 3 ^ 2) : ℝ) _ := (In.sci 6 1).div (In.one.add ((In.ofNat 3).pow 2))
    obtain ⟨D, hD, pD, un⟩ := principal_cert (s := Finset.univ) (w := oneW 0.15) (r := oneR 0.2) (a := 0.2)
      (A := 0.6 / (1 + 3 ^ 2)) (f := 3 ^ 2) (x := 1) (th := 1) wp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      (by norm_num) (In.sci 2 1) hA ((In.ofNat 3).pow 2) In.one In.one S (l := 79) (u := 81) (d := 100)
      (fun _ _ => by norm_num [oneR]) (by decide +kernel)
    have := un 0.8 (by norm_num) (one_group_root (ϱ := 3) (by norm_num)).1
    rw [this]
    exact pD
  · have r2 : √(15 / 7 : ℝ) ^ 2 = 15 / 7 := Real.sq_sqrt (by norm_num)
    have h1 : 1 < √(15 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [(one_group_root h1.le).2.2 h1, r2]
    norm_num
  · rw [(one_group_root (ϱ := 1.1) (by norm_num)).2.2 (by norm_num), abs_le]
    constructor <;> norm_num
  · have hA : In (0.6 / (1 + 1.1 ^ 2) : ℝ) _ := (In.sci 6 1).div (In.one.add ((In.sci 11 1).pow 2))
    obtain ⟨D1, D2, h1, h2, h⟩ := twoRoots_cert (s := Finset.univ) (w := oneW 0.15) (r := oneR 0.2) (a := 0.2)
      (A := 0.6 / (1 + 1.1 ^ 2)) (f := 1.1 ^ 2) (x := 1) (th := 1) wp (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      (by norm_num) (In.sci 2 1) hA ((In.sci 11 1).pow 2) In.one In.one S (l1 := 799999999997) (u1 := 800000000003)
      (l2 := 867191523945) (u2 := 867191523951) (d := 1000000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
    have ad : Admissible Finset.univ (oneR 0.2) 0.2 (0.6 / (1 + 1.1 ^ 2)) (1.1 ^ 2) 1 0.8 :=
      ⟨(In.dealerMin (In.sci 2 1) hA ((In.sci 11 1).pow 2) In.one).lt (In.sci 8 1) (by decide +kernel),
        fun _ _ => by norm_num [oneR], by norm_num⟩
    have e : D1 = 0.8 := by
      rcases (h.2 0.8).1 ⟨ad, (one_group_root (ϱ := 1.1) (by norm_num)).1⟩ with e | e
      · exact e.symm
      · exact absurd e ((In.sci 8 1).lt h2 (by decide +kernel)).ne
    rw [e] at h
    exact ⟨D2, h, by cert⟩

/-- The slope at the left end `0.85` of the bracket `[0.85, 0.89]` around the larger root at `ϱ = 1.1` is `0.394`, below
`0.5`. -/
theorem bracket_slope : |slopeF Finset.univ (oneW 0.15) (oneR 0.2) 0.2 (0.6 / (1 + 1.1 ^ 2))
    (1.1 ^ 2) 1 1 0.85 - 0.394| ≤
    0.0005 := by
  have T : SM2Enc Finset.univ (oneW 0.15) (oneR 0.2) fun X => Iv.div (Iv.frac (15 : ℕ) (10 ^ 2))
      (Iv.pow (Iv.sub X (Iv.frac (2 : ℕ) (10 ^ 1))) 2) := by
    intro y Y hy
    rw [Fin.sum_univ_one]
    exact (In.sci 15 2).div ((hy.sub (In.sci 2 1)).pow 2)
  have k := In.slopeF (s := Finset.univ) (w := oneW 0.15) (r := oneR 0.2) (In.sci 2 1)
    ((In.sci 6 1).div (In.one.add ((In.sci 11 1).pow 2))) ((In.sci 11 1).pow 2) In.one In.one
    (oneEnc (In.sci 15 2) (In.sci 2 1)) T (In.sci 85 2)
  exact (k.sub (In.sci 394 3)).abs.le (In.sci 5 4) (by decide +kernel)

/-! ## Part 4: the fold -/

section Fold

/-- No zero: a convex function that is positive at `a < b < c < d`, decreasing from `a` to `b`, increasing from `c` to
`d`,
and whose two chords stay positive up to the opposite end, is positive everywhere. -/
theorem convex_pos {F : ℝ → ℝ} {m a b c d : ℝ} (hc : ConvexOn ℝ (Ioi m) F) (hm : m < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hb : 0 < F b) (hc0 : 0 < F c) (h1 : F b ≤ F a) (h2 : F c ≤ F d)
    (k1 : (F a - F b) * (d - b) < F b * (b - a)) (k2 : (F d - F c) * (c - a) < F c * (d - c)) :
    ∀ x, m < x → 0 < F x := by
  intro x hx
  have ma := hm
  have mb : m < b := hm.trans hab
  have mc : m < c := mb.trans hbc
  by_contra hn
  have hn' := not_lt.1 hn
  rcases lt_trichotomy x a with h | h | h
  · have := convex_between hc hx h hab
    nlinarith
  · subst h; linarith
  · rcases lt_trichotomy x b with h' | h' | h'
    · have := convex_between hc hx (h'.trans hbc) hcd
      nlinarith
    · subst h'; linarith
    · rcases lt_trichotomy x d with h'' | h'' | h''
      · have := convex_between hc ma hab h'
        nlinarith
      · subst h''; linarith
      · have := convex_between hc mc hcd h''
        nlinarith

/-- The dealer equation of the calibration: `ā = 0.6`, `A = 0.2`, `σ_F² = 1`, `σ_ξ² = 0.25`, one group with memory
`0.7` and
weight `0.02` scaled by `lam`. -/
noncomputable def foldF (lam D : ℝ) : ℝ := p1Fcut Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 lam D

def FoldAdm (D : ℝ) : Prop := Admissible Finset.univ (oneR 0.7) 0.6 0.2 1 0.25 D

theorem dmin_fold : dealerMin 0.6 0.2 1 0.25 = 0.8 := by
  unfold dealerMin
  rw [show √((1 : ℝ) * 0.25) = 0.5 by
    rw [show (1 : ℝ) * 0.25 = 0.5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  norm_num

theorem foldAdm_iff (D : ℝ) : FoldAdm D ↔ 0.8 < D ∧ D ≤ 1 := by
  unfold FoldAdm Admissible
  rw [dmin_fold]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, fun _ _ => by simp only [oneR]; linarith [h.1], h.2⟩

theorem foldF_convex {lam : ℝ} (h : 0 ≤ lam) : ConvexOn ℝ (Ioi 0.8) (foldF lam) :=
  Fcut_convex _ (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    (by rw [dmin_fold]) (fun _ _ => by norm_num [oneR])

def Iv.foldF (L X : Iv) : Iv := fcut (frac (6 : ℕ) (10 ^ 1)) (frac (2 : ℕ) (10 ^ 1)) (frac 1 1) (frac (25 : ℕ)
    (10 ^ 2)) L
  (sm1 (frac (2 : ℕ) (10 ^ 2)) (frac (7 : ℕ) (10 ^ 1))) X

theorem foldF_enc {lam D : ℝ} {L X : Iv} (h : In lam L) (hD : In D X) : In (foldF lam D) (Iv.foldF L X) :=
  In.fcut (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) h (oneEnc (In.sci 2 2) (In.sci 7 1)) hD

/-- The equation increases with the load. -/
theorem foldF_mono {lam lam' D : ℝ} (h : lam ≤ lam') (hD : 0.8 < D) : foldF lam D ≤ foldF lam' D := by
  have k := (kappaMinus_facts (abar := 0.6) (A := 0.2) (sF2 := 1) (sX2 := 0.25) (by norm_num) (by norm_num)
      (by norm_num)
    (by norm_num)).2.2 D (by rw [dmin_fold]; exact hD)
  have k2 := (SM_facts Finset.univ (w := oneW 0.02) (r := oneR 0.7) (m := 0.8) (fun _ _ => by norm_num [oneW])
    (fun _ _ => by norm_num [oneR])).2.2 D hD
  unfold foldF p1Fcut
  have := mul_le_mul_of_nonneg_right h (mul_nonneg k k2)
  linarith

/-- **The threshold `lam_crit = 1.468`.** Up to `1.46788464036318` there is an equilibrium on the principal branch; from
`1.46788464036358` on there is none. -/
theorem fold_threshold : (∀ lam : ℝ, 0 ≤ lam → lam ≤ 146788464036318 / 100000000000000 → ∃ D,
    FoldAdm D ∧ foldF lam D = 0) ∧
    (∀ lam : ℝ, 146788464036358 / 100000000000000 ≤ lam → ∀ D, FoldAdm D → foldF lam D ≠ 0) ∧
    |(146788464036318 / 100000000000000 : ℝ) - 1.468| ≤ 0.0005 ∧ |(146788464036358 / 100000000000000 : ℝ) - 1.468| ≤
        0.0005 := by
  refine ⟨fun lam h0 h1 => ?_, fun lam h1 D hD => ?_, by norm_num [abs_le], by norm_num [abs_le]⟩
  · have hD : In (88864623962891 / 100000000000000 : ℝ) _ := (In.ofNat 88864623962891).div (In.ofNat 100000000000000)
    have hl : In (146788464036318 / 100000000000000 : ℝ) _ := (In.ofNat 146788464036318).div (In.ofNat 100000000000000)
    have neg : foldF (146788464036318 / 100000000000000) (88864624962 / 100000000000) < 0 :=
      (foldF_enc hl ((In.ofNat 88864624962).div (In.ofNat 100000000000))).lt In.zero (by decide +kernel)
    have neg' := (foldF_mono h1 (by norm_num : (0.8 : ℝ) < 88864624962 / 100000000000)).trans_lt neg
    have one : 0 ≤ foldF lam 1 := by
      have k := (kappaMinus_facts (abar := 0.6) (A := 0.2) (sF2 := 1) (sX2 := 0.25) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2.2 1 (by rw [dmin_fold]; norm_num)
      have k2 := (SM_facts Finset.univ (w := oneW 0.02) (r := oneR 0.7) (m := 0.8) (fun _ _ => by norm_num [oneW])
        (fun _ _ => by norm_num [oneR])).2.2 1 (by norm_num)
      unfold foldF p1Fcut
      rw [sub_self, zero_add]
      exact mul_nonneg (mul_nonneg h0 k) k2
    have cont : ContinuousOn (foldF lam) (Icc (88864624962 / 100000000000) 1) :=
      ((foldF_convex h0).continuousOn isOpen_Ioi).mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1
    obtain ⟨D, hD, h⟩ := intermediate_value_Icc (by norm_num) cont ⟨neg'.le, one⟩
    exact ⟨D, (foldAdm_iff D).2 ⟨lt_of_lt_of_le (by norm_num) hD.1, hD.2⟩, h⟩
  · have hl : In (146788464036358 / 100000000000000 : ℝ) _ := (In.ofNat 146788464036358).div (In.ofNat 100000000000000)
    have e := fun n : ℤ => foldF_enc hl (In.frac n 100000000000000)
    have key := convex_pos (foldF_convex (lam := 146788464036358 / 100000000000000) (by norm_num)) (a :=
        ((88864621962891 : ℤ) : ℝ) / ((100000000000000 : ℕ) : ℝ)) (b := ((88864623962891 : ℤ) : ℝ) /
        ((100000000000000 : ℕ) : ℝ))
      (c := ((88864625962891 : ℤ) : ℝ) / ((100000000000000 : ℕ) : ℝ)) (d := ((88864627962891 : ℤ) : ℝ) /
          ((100000000000000 : ℕ) : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (In.zero.lt (e _) (by decide +kernel)) (In.zero.lt (e _) (by decide +kernel))
      ((e _).le (e _) (by decide +kernel)) ((e _).le (e _) (by decide +kernel))
      ((((e _).sub (e _)).mul ((In.frac _ _).sub (In.frac _ _))).lt ((e _).mul ((In.frac _ _).sub (In.frac _ _)))
        (by decide +kernel))
      ((((e _).sub (e _)).mul ((In.frac _ _).sub (In.frac _ _))).lt ((e _).mul ((In.frac _ _).sub (In.frac _ _)))
        (by decide +kernel)) D ((foldAdm_iff D).1 hD).1
    exact (key.trans_le (foldF_mono h1 ((foldAdm_iff D).1 hD).1)).ne'

/-- The bound `[κ_-(1) S_M(1)]⁻¹ = 27.99` of Theorem S-thm:fragility(i) on the threshold. -/
theorem fold_upper_bound : |1 / (p1KappaMinus 0.6 0.2 1 0.25 1 * p1SM Finset.univ (oneW 0.02)
    (oneR 0.7) 1) - 27.99| ≤ 0.005 := by
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  have q := oneEnc (In.sci 2 2) (In.sci 7 1) 1 _ In.one
  cert

/-- `V / σ_F² = 1 + κ² σ_ξ² / (D² σ_F²)`, the reduced-form budget and the depth `D / κ` at a root `D`. -/
noncomputable def foldV (D : ℝ) : ℝ := 1 + p1KappaMinus 0.6 0.2 1 0.25 D ^ 2 * 0.25 / D ^ 2
noncomputable def foldS (D : ℝ) : ℝ := p1PostBudget Finset.univ (oneW 0.02) (oneR 0.7) 0.6 D
noncomputable def foldDepth (D : ℝ) : ℝ := D / p1KappaMinus 0.6 0.2 1 0.25 D

def Iv.foldK (X : Iv) : Iv := kappa (frac (6 : ℕ) (10 ^ 1)) (frac (2 : ℕ) (10 ^ 1)) (frac 1 1) (frac (25 : ℕ)
    (10 ^ 2)) X
def Iv.foldV (X : Iv) : Iv := add (frac 1 1) (div (mul (pow (foldK X) 2) (frac (25 : ℕ) (10 ^ 2))) (pow X 2))
def Iv.foldS (X : Iv) : Iv := post (frac (6 : ℕ) (10 ^ 1)) (sm1 (frac (2 : ℕ) (10 ^ 2)) (frac (7 : ℕ) (10 ^ 1))) X
def Iv.foldDepth (X : Iv) : Iv := div X (foldK X)

theorem fold_enc {D : ℝ} {X : Iv} (h : In D X) :
    In (foldV D) (Iv.foldV X) ∧ In (foldS D) (Iv.foldS X) ∧ In (foldDepth D) (Iv.foldDepth X) := by
  have k : In (p1KappaMinus 0.6 0.2 1 0.25 D) (Iv.foldK X) := In.kappa (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) h
  exact ⟨In.one.add (((k.pow 2).mul (In.sci 25 2)).div (h.pow 2)),
    In.post (In.sci 6 1) (oneEnc (In.sci 2 2) (In.sci 7 1)) h, h.div k⟩

/-- **At the threshold.** Whatever the load between the two numbers of `fold_threshold`, an equilibrium has
`D = 0.889 > 0.8 = D_min`, variance ratio `1.162` (below 2), budget `0.796` (below one) and depth `1.24`. -/
theorem fold_at_threshold {lam D : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lam) (hD : FoldAdm D)
    (h : foldF lam D = 0) :
    D ∈ Ioo (0.8886452 : ℝ) 0.8886473 ∧ |D - 0.889| ≤ 0.0005 ∧ |foldV D - 1.162| ≤ 0.0005 ∧ |foldS D - 0.796| ≤ 0.0005 ∧
      |foldDepth D - 1.24| ≤ 0.005 := by
  have hl : In (146788464036318 / 100000000000000 : ℝ) _ := (In.ofNat 146788464036318).div (In.ofNat 100000000000000)
  have hc := foldF_convex (lam := 146788464036318 / 100000000000000) (by norm_num)
  have neg : foldF (146788464036318 / 100000000000000) (88864624962 / 100000000000) < 0 :=
    (foldF_enc hl ((In.ofNat 88864624962).div (In.ofNat 100000000000))).lt In.zero (by decide +kernel)
  have pa : 0 < foldF (146788464036318 / 100000000000000) 0.8886452 := In.zero.lt (foldF_enc hl (In.sci 8886452 7))
      (by decide +kernel)
  have pd : 0 < foldF (146788464036318 / 100000000000000) 0.8886473 := In.zero.lt (foldF_enc hl (In.sci 8886473 7))
      (by decide +kernel)
  have d8 := ((foldAdm_iff D).1 hD).1
  have le0 : foldF (146788464036318 / 100000000000000) D ≤ 0 := (foldF_mono h0 d8).trans h.le
  have k1 : 0.8886452 < D := by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | e
    · rw [e] at le0; linarith
    · have := convex_between hc d8 e (by norm_num : (0.8886452 : ℝ) < 88864624962 / 100000000000)
      nlinarith
  have k2 : D < 0.8886473 := by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | e
    · rw [← e] at le0; linarith
    · have := convex_between hc (by norm_num : (0.8 : ℝ) < 88864624962 / 100000000000)
        (by norm_num : (88864624962 / 100000000000 : ℝ) < 0.8886473) e
      nlinarith
  have hI : In D _ := (In.sci 8886452 7).between (In.sci 8886473 7) k1.le k2.le
  obtain ⟨a1, a2, a3⟩ := fold_enc hI
  exact ⟨⟨k1, k2⟩, by cert, by cert, by cert, by cert⟩

/-- At load zero: `1.072`, `0.600` and `1.87`. -/
theorem fold_row_0 : |foldV 1 - 1.072| ≤ 0.0005 ∧ |foldS 1 - 0.600| ≤ 0.0005 ∧ |foldDepth 1 - 1.87| ≤ 0.005 := by
  obtain ⟨a1, a2, a3⟩ := fold_enc In.one
  exact ⟨by cert, by cert, by cert⟩

/-- The principal equilibrium at `lam / lam_crit = 0.5`, for every candidate value `lc` of the threshold. -/
theorem fold_row_5 {lc : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lc)
    (h1 : lc ≤ 146788464036358 / 100000000000000) :
    ∃ D, IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (0.5 * lc) D ∧ |foldV D - 1.087| ≤ 0.0005 ∧
      |foldS D - 0.659| ≤ 0.0005 ∧ |foldDepth D - 1.70| ≤ 0.005 := by
  have hl : In lc _ := ((In.ofNat 146788464036318).div (In.ofNat 100000000000000)).between
      ((In.ofNat 146788464036358).div (In.ofNat 100000000000000)) h0 h1
  have pos : 0 < lc := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨D, hD, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 0.5 * lc) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) ((In.sci 5 1).mul hl) (oneEnc (In.sci 2 2)
        (In.sci 7 1))
    (l := 9688220009) (u := 9688220809) (d := 10000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := fold_enc hD
  exact ⟨D, k, by cert, by cert, by cert⟩

/-- The principal equilibrium at `lam / lam_crit = 0.9`, for every candidate value `lc` of the threshold. -/
theorem fold_row_9 {lc : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lc)
    (h1 : lc ≤ 146788464036358 / 100000000000000) :
    ∃ D, IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (0.9 * lc) D ∧ |foldV D - 1.118| ≤ 0.0005 ∧
      |foldS D - 0.736| ≤ 0.0005 ∧ |foldDepth D - 1.46| ≤ 0.005 := by
  have hl : In lc _ := ((In.ofNat 146788464036318).div (In.ofNat 100000000000000)).between
      ((In.ofNat 146788464036358).div (In.ofNat 100000000000000)) h0 h1
  have pos : 0 < lc := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨D, hD, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 0.9 * lc) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) ((In.sci 9 1).mul hl) (oneEnc (In.sci 2 2)
        (In.sci 7 1))
    (l := 9255203081) (u := 9255203881) (d := 10000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := fold_enc hD
  exact ⟨D, k, by cert, by cert, by cert⟩

/-- The principal equilibrium at `lam / lam_crit = 0.99`, for every candidate value `lc` of the threshold. -/
theorem fold_row_99 {lc : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lc)
    (h1 : lc ≤ 146788464036358 / 100000000000000) :
    ∃ D, IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (0.99 * lc) D ∧ |foldV D - 1.145| ≤ 0.0005 ∧
      |foldS D - 0.777| ≤ 0.0005 ∧ |foldDepth D - 1.31| ≤ 0.005 ∧
      ∀ Dc, FoldAdm Dc → foldF lc Dc = 0 → |(D - Dc) / √(lc - 0.99 * lc) - 0.098| ≤ 0.0005 := by
  have hl : In lc _ := ((In.ofNat 146788464036318).div (In.ofNat 100000000000000)).between
      ((In.ofNat 146788464036358).div (In.ofNat 100000000000000)) h0 h1
  have pos : 0 < lc := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨D, hD, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 0.99 * lc) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by positivity) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) ((In.sci 99 2).mul hl) (oneEnc (In.sci 2 2)
        (In.sci 7 1))
    (l := 9005154855) (u := 9005155655) (d := 10000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := fold_enc hD
  refine ⟨D, k, by cert, by cert, by cert, fun Dc hc hz => ?_⟩
  have m := (fold_at_threshold h0 hc hz).1
  have hc' : In Dc _ := (In.sci 8886452 7).between (In.sci 8886473 7) m.1.le m.2.le
  exact (((hD.sub hc').div ((hl.sub ((In.sci 99 2).mul hl)).sqrt)).sub (In.sci 98 3)).abs.le (In.sci 5 4)
      (by decide +kernel)

/-- The principal equilibrium at `lam / lam_crit = 0.999`, for every candidate value `lc` of the threshold. -/
theorem fold_row_999 {lc : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lc)
    (h1 : lc ≤ 146788464036358 / 100000000000000) :
    ∃ D, IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (0.999 * lc) D ∧ |foldV D - 1.156| ≤ 0.0005 ∧
      |foldS D - 0.790| ≤ 0.0005 ∧ |foldDepth D - 1.26| ≤ 0.005 ∧
      ∀ Dc, FoldAdm Dc → foldF lc Dc = 0 → |(D - Dc) / √(lc - 0.999 * lc) - 0.099| ≤ 0.0005 := by
  have hl : In lc _ := ((In.ofNat 146788464036318).div (In.ofNat 100000000000000)).between
      ((In.ofNat 146788464036358).div (In.ofNat 100000000000000)) h0 h1
  have pos : 0 < lc := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨D, hD, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 0.999 * lc) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by positivity) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) ((In.sci 999 3).mul hl) (oneEnc (In.sci 2 2)
        (In.sci 7 1))
    (l := 8924220294) (u := 8924221094) (d := 10000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := fold_enc hD
  refine ⟨D, k, by cert, by cert, by cert, fun Dc hc hz => ?_⟩
  have m := (fold_at_threshold h0 hc hz).1
  have hc' : In Dc _ := (In.sci 8886452 7).between (In.sci 8886473 7) m.1.le m.2.le
  exact (((hD.sub hc').div ((hl.sub ((In.sci 999 3).mul hl)).sqrt)).sub (In.sci 99 3)).abs.le (In.sci 5 4)
      (by decide +kernel)

/-- The square-root law at `lam / lam_crit = 0.9999`: `0.099`. -/
theorem fold_row_9999 {lc : ℝ} (h0 : 146788464036318 / 100000000000000 ≤ lc)
    (h1 : lc ≤ 146788464036358 / 100000000000000) :
    ∃ D, IsPrincipal Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 (0.9999 * lc) D ∧
      ∀ Dc, FoldAdm Dc → foldF lc Dc = 0 → |(D - Dc) / √(lc - 0.9999 * lc) - 0.099| ≤ 0.0005 := by
  have hl : In lc _ := ((In.ofNat 146788464036318).div (In.ofNat 100000000000000)).between
      ((In.ofNat 146788464036358).div (In.ofNat 100000000000000)) h0 h1
  have pos : 0 < lc := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨D, hD, k, -⟩ := principal_cert (s := Finset.univ) (w := oneW 0.02) (r := oneR 0.7) (a := 0.6) (A := 0.2)
      (f := 1)
    (x := 0.25) (th := 0.9999 * lc) (fun _ _ => by norm_num [oneW]) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by positivity) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) ((In.sci 9999 4).mul hl) (oneEnc (In.sci 2 2)
        (In.sci 7 1))
    (l := 8898425194) (u := 8898425994) (d := 10000000000) (fun _ _ => by norm_num [oneR]) (by decide +kernel)
  refine ⟨D, k, fun Dc hc hz => ?_⟩
  have m := (fold_at_threshold h0 hc hz).1
  have hc' : In Dc _ := (In.sci 8886452 7).between (In.sci 8886473 7) m.1.le m.2.le
  exact (((hD.sub hc').div ((hl.sub ((In.sci 9999 4).mul hl)).sqrt)).sub (In.sci 99 3)).abs.le (In.sci 5 4)
      (by decide +kernel)

/-- The dealer equation of the same group at dealer risk aversion `A` (Online Supplement, the capacity example). -/
noncomputable def capF (A D : ℝ) : ℝ := p1Fcut Finset.univ (oneW 0.02) (oneR 0.7) 0.6 A 1 0.25 1 D

theorem capF_enc {A D : ℝ} {A' X : Iv} (hA : In A A') (hD : In D X) : In (capF A D) (Iv.fcut (Iv.frac (6 : ℕ)
    (10 ^ 1)) A'
    (Iv.frac 1 1) (Iv.frac (25 : ℕ) (10 ^ 2)) (Iv.frac 1 1) (Iv.sm1 (Iv.frac (2 : ℕ) (10 ^ 2)) (Iv.frac (7 : ℕ)
        (10 ^ 1))) X) :=
  In.fcut (In.sci 6 1) hA In.one (In.sci 25 2) In.one (oneEnc (In.sci 2 2) (In.sci 7 1)) hD

/-- The checks of `convex_pos` at `a / 10⁵ < b / 10⁵ < c / 10⁵ < d / 10⁵`. -/
def capChk (A' : Iv) (a b c d : ℤ) : Bool :=
  let f := fun n => Iv.fcut (Iv.frac (6 : ℕ) (10 ^ 1)) A' (Iv.frac 1 1) (Iv.frac (25 : ℕ) (10 ^ 2)) (Iv.frac 1 1)
    (Iv.sm1 (Iv.frac (2 : ℕ) (10 ^ 2)) (Iv.frac (7 : ℕ) (10 ^ 1))) (Iv.frac n 100000)
  let p := fun n : ℤ => Iv.frac n 100000
  decide (a < b ∧ b < c ∧ c < d) && (Iv.frac 0 1).sbelow (f b) && (Iv.frac 0 1).sbelow (f c) && (f b).below (f a) &&
    (f c).below (f d) && (Iv.mul (Iv.sub (f a) (f b)) (Iv.sub (p d) (p b))).sbelow (Iv.mul (f b) (Iv.sub (p b)
        (p a))) &&
    (Iv.mul (Iv.sub (f d) (f c)) (Iv.sub (p c) (p a))).sbelow (Iv.mul (f c) (Iv.sub (p d) (p c)))

theorem capF_none {A : ℝ} {A' : Iv} (hA : In A A') (hA0 : 0 < A) {a b c d : ℤ} (hm : dealerMin 0.6 A 1 0.25 <
    (a : ℝ) / (100000 : ℕ))
    (h7 : 0.7 ≤ dealerMin 0.6 A 1 0.25) (h : capChk A' a b c d = true) :
    ∀ D, dealerMin 0.6 A 1 0.25 < D → 0 < capF A D := by
  intro D hD
  simp only [capChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨o1, o2, o3⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  have e := fun n : ℤ => capF_enc hA (In.frac n 100000)
  have p := fun n : ℤ => In.frac n 100000
  have hc : ConvexOn ℝ (Ioi (dealerMin 0.6 A 1 0.25)) (capF A) :=
    Fcut_convex _ (fun _ _ => by norm_num [oneW]) (by norm_num) hA0 (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ _ => h7)
  have q : ∀ {m n : ℤ}, m < n → (m : ℝ) / (100000 : ℕ) < (n : ℝ) / (100000 : ℕ) := fun h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
  exact (convex_pos hc hm (q o1) (q o2) (q o3) (In.zero.lt (e b) c1) (In.zero.lt (e c) c2) ((e b).le (e a) c3)
    ((e c).le (e d) c4) ((((e a).sub (e b)).mul ((p d).sub (p b))).lt ((e b).mul ((p b).sub (p a))) c5)
    ((((e d).sub (e c)).mul ((p c).sub (p a))).lt ((e c).mul ((p d).sub (p c))) c6) D hD)

theorem dmin_cap (A : ℝ) : dealerMin 0.6 A 1 0.25 = 0.6 + A := by
  unfold dealerMin
  rw [show √((1 : ℝ) * 0.25) = 0.5 by
    rw [show (1 : ℝ) * 0.25 = 0.5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  ring

/-- The low impact root increases with the dealers' risk aversion. -/
theorem kappa_mono_A {A A' D : ℝ} (hA : 0 < A) (h : A ≤ A') (hD : 0.6 + A' < D) :
    p1KappaMinus 0.6 A 1 0.25 D ≤ p1KappaMinus 0.6 A' 1 0.25 D := by
  have r : ∀ B : ℝ, 0 < B → 0.6 + B < D → p1KappaMinus 0.6 B 1 0.25 D = 2 * B * D / (D - 0.6 +
      √((D - 0.6) ^ 2 - B ^ 2)) := by
    intro B hB hBD
    have q0 : 0 ≤ (D - 0.6) ^ 2 - B ^ 2 := by nlinarith
    have q := Real.sq_sqrt q0
    have p : 0 < D - 0.6 + √((D - 0.6) ^ 2 - B ^ 2) := add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    unfold p1KappaMinus
    rw [show (D - 0.6) ^ 2 - 4 * B ^ 2 * 1 * 0.25 = (D - 0.6) ^ 2 - B ^ 2 by ring, div_eq_div_iff (by positivity) p.ne']
    linear_combination (-D) * q
  have hA' := hA.trans_le h
  rw [r A hA (by linarith), r A' hA' hD]
  have s1 : √((D - 0.6) ^ 2 - A' ^ 2) ≤ √((D - 0.6) ^ 2 - A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have p : 0 < D - 0.6 + √((D - 0.6) ^ 2 - A' ^ 2) := add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  exact div_le_div₀ (by nlinarith) (by nlinarith) p (by linarith)

theorem capF_mono {A A' D : ℝ} (hA : 0 < A) (h : A ≤ A') (hD : 0.6 + A' < D) (h7 : 0.7 < D) : capF A D ≤ capF A' D := by
  have k2 := (SM_facts Finset.univ (w := oneW 0.02) (r := oneR 0.7) (m := 0.7) (fun _ _ => by norm_num [oneW])
    (fun _ _ => by norm_num [oneR])).2.2 D h7
  have := mul_le_mul_of_nonneg_right (kappa_mono_A hA h hD) k2
  unfold capF p1Fcut
  linarith

/-- **The capacity threshold `A* = 0.2547`.** Every `A ≤ 0.25465` has an admissible equilibrium, and no `A ≥ 0.25475`
has one
(in particular not `A = 0.26`). -/
theorem capacity_threshold : (∀ A : ℝ, 0 < A → A ≤ 0.25465 →
      ∃ D, Admissible Finset.univ (oneR 0.7) 0.6 A 1 0.25 D ∧ capF A D = 0) ∧
    ∀ A : ℝ, 0.25475 ≤ A → ∀ D, Admissible Finset.univ (oneR 0.7) 0.6 A 1 0.25 D → capF A D ≠ 0 := by
  constructor
  · intro A hA h
    have neg : capF 0.25465 (901 / 1000) < 0 :=
      (capF_enc (In.sci 25465 5) ((In.ofNat 901).div (In.ofNat 1000))).lt In.zero (by decide +kernel)
    have neg' := (capF_mono hA h (by norm_num) (by norm_num : (0.7 : ℝ) < 901 / 1000)).trans_lt neg
    have k := (kappaMinus_facts (abar := 0.6) (A := A) (sF2 := 1) (sX2 := 0.25) (by norm_num) hA (by norm_num)
      (by norm_num)).2.2 1 (by rw [dmin_cap]; show 0.6 + A < 1; linarith)
    have k2 := (SM_facts Finset.univ (w := oneW 0.02) (r := oneR 0.7) (m := 0.8) (fun _ _ => by norm_num [oneW])
      (fun _ _ => by norm_num [oneR])).2.2 1 (by norm_num)
    have one : 0 ≤ capF A 1 := by
      unfold capF p1Fcut
      rw [sub_self, zero_add, one_mul]
      exact mul_nonneg k k2
    have hc : ConvexOn ℝ (Ioi (max (0.6 + A) 0.7)) (capF A) :=
      Fcut_convex _ (fun _ _ => by norm_num [oneW]) (by norm_num) hA (by norm_num) (by norm_num) (by norm_num)
        (by rw [dmin_cap]; exact le_max_left _ _) (fun _ _ => le_max_right _ _)
    have lo : max (0.6 + A) 0.7 < (901 / 1000 : ℝ) := max_lt (by linarith) (by norm_num)
    have cont : ContinuousOn (capF A) (Icc (901 / 1000) 1) :=
      (hc.continuousOn isOpen_Ioi).mono fun x hx => lt_of_lt_of_le lo hx.1
    obtain ⟨D, hD, h0⟩ := intermediate_value_Icc (by norm_num) cont ⟨neg'.le, one⟩
    have l2 := lt_of_lt_of_le lo hD.1
    refine ⟨D, ⟨?_, fun _ _ => (max_lt_iff.1 l2).2, hD.2⟩, h0⟩
    rw [dmin_cap]
    exact (max_lt_iff.1 l2).1
  · intro A hA D hD h0
    have d1 : 0.6 + A < D := by have := hD.1; rwa [dmin_cap] at this
    have key := capF_none (In.sci 25475 5) (by norm_num) (a := 90025) (b := 90075) (c := 90125) (d := 90175)
      (by rw [dmin_cap]; norm_num) (by rw [dmin_cap]; norm_num) (by decide +kernel) D (by rw [dmin_cap]; linarith)
    have := capF_mono (by norm_num) hA d1 (by linarith)
    linarith

end Fold

end Paper1Revision95F
