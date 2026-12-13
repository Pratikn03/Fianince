import PublicationRevision95f10

/-!
# Paper 1, Revision 95f11: the memory cutoff of Main Section 7.2 and the stakes table (Table tab:stakes)

* Part 1: two classes of weight `0.10`, memories `0.50 + 0.75 Δ` and `0.50 ∓ 0.50 Δ`, `a = 0.30`, `κ = 0.50`, noise
  `0.01`,
  30 price responses and the flows of both classes at the first two dates. A 5% test needs exactly 25, 100, 400 and
  1,603
  tagged resets at `Δ = 0.05, 0.025, 0.0125, 0.00625`.
* Part 2: the budgets `0.40` and `0.50` after the rule, on either side of `0.45`.
-/

namespace Paper1Revision95F

open Set Paper1Revision87 Filter
open scoped Nat Topology

/-! ## Part 1: the tagged resets -/

/-- Mean of the 34 tagged measurements when the first class has memory `rA` and the second `rB`: the prices `κ h_t`,
and for
each class the flows `w v₀` and `w (r v₀ + v₁)`, `v_t = κ h_t`. -/
noncomputable def tagged (rA rB : ℝ) : EuclideanSpace ℝ (Fin (30 + 4)) :=
  let v : ℕ → ℝ := fun t => 0.5 * resp 0.3 0.5 0.1 rA 0.1 rB t
  WithLp.toLp 2 (Fin.append (fun t : Fin 30 => v t)
    ![0.1 * v 0, 0.1 * (rA * v 0 + v 1), 0.1 * v 0, 0.1 * (rB * v 0 + v 1)])

/-- The two markets of the example at half-width `Δ`. -/
noncomputable def cutMean (Δ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin (30 + 4)) :=
  ![tagged (0.5 - 0.5 * Δ) (0.5 + 0.75 * Δ), tagged (0.5 + 0.5 * Δ) (0.5 + 0.75 * Δ)]

/-- The second flow of the first class is the only flow that differs, by `0.1 · Δ · 0.5`. -/
theorem tagged_dist (rA rA' rB : ℝ) : ‖tagged rA' rB - tagged rA rB‖ ^ 2 =
    0.5 ^ 2 * ∑ j ∈ Finset.range 30, (resp 0.3 0.5 0.1 rA' 0.1 rB j - resp 0.3 0.5 0.1 rA 0.1 rB j) ^ 2 +
      (0.1 * (0.5 * (rA' - rA))) ^ 2 := by
  have r0 : ∀ r, resp 0.3 0.5 0.1 r 0.1 rB 0 = 1 := fun r => rfl
  have r1 : ∀ r, resp 0.3 0.5 0.1 r 0.1 rB 1 = 0.3 * 1 + 0.5 * (0.1 + 0.1) := fun r => rfl
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => (0.5 : ℝ) ^ 2 *
      (resp 0.3 0.5 0.1 rA' 0.1 rB j - resp 0.3 0.5 0.1 rA 0.1 rB j) ^ 2) 30]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tagged, PiLp.sub_apply, Fin.append_left]
    ring
  · simp only [tagged, PiLp.sub_apply, Fin.append_right, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, r0, r1]
    ring

/-- Separation of one tagged reset in units of the noise. -/
noncomputable def cutSep (Δ : ℝ) : ℝ := ‖cutMean Δ 1 - cutMean Δ 0‖ / 0.01

def Iv.cutSep (D : Iv) : Iv :=
  let w := frac (1 : ℕ) (10 ^ 1)
  let h := frac (5 : ℕ) (10 ^ 1)
  let rA := sub h (mul h D)
  let rA' := add h (mul h D)
  let rB := add h (mul (frac (75 : ℕ) (10 ^ 2)) D)
  div (sqrt (add (mul (pow h 2) (gap (frac (3 : ℕ) (10 ^ 1)) h w rA' w rB w rA w rB 30 (frac 1 1, w, w) (frac 1 1, w,
      w)))
    (pow (mul w (mul h (sub rA' rA))) 2))) (frac (1 : ℕ) (10 ^ 2))

theorem cutSep_enc {Δ : ℝ} {D : Iv} (h : In Δ D) : In (cutSep Δ) (Iv.cutSep D) := by
  have e : ‖cutMean Δ 1 - cutMean Δ 0‖ = √(0.5 ^ 2 * ∑ j ∈ Finset.range 30,
      (resp 0.3 0.5 0.1 (0.5 + 0.5 * Δ) 0.1 (0.5 + 0.75 * Δ) j -
        resp 0.3 0.5 0.1 (0.5 - 0.5 * Δ) 0.1 (0.5 + 0.75 * Δ) j) ^ 2 +
          (0.1 * (0.5 * ((0.5 + 0.5 * Δ) - (0.5 - 0.5 * Δ)))) ^ 2) := by
    rw [← tagged_dist, Real.sqrt_sq (norm_nonneg _)]
    rfl
  unfold cutSep
  rw [e]
  have w := In.sci 1 1
  have c := In.sci 5 1
  have a := c.sub (c.mul h)
  have a' := c.add (c.mul h)
  have b := c.add ((In.sci 75 2).mul h)
  exact (((c.pow 2).mul (In.gap (In.sci 3 1) c w a' w b w a w b 30)).add ((w.mul (c.mul (a'.sub a))).pow 2)).sqrt.div
    (In.sci 1 2)

theorem cut_count {Δ : ℝ} {D : Iv} (h : In Δ D) {n : ℕ}
    (c0 : (Iv.frac 0 1).sbelow (Iv.cutSep D) = true)
    (c1 : (Iv.phi 40 (Iv.neg (Iv.div (Iv.mul (Iv.sqrt (Iv.frac (n + 1 : ℕ) 1)) (Iv.cutSep D)) (Iv.frac
        (2 : ℕ) 1)))).below
      (Iv.frac (5 : ℕ) (10 ^ 2)) = true)
    (c2 : (Iv.frac (5 : ℕ) (10 ^ 2)).sbelow
      (Iv.phi 40 (Iv.neg (Iv.div (Iv.mul (Iv.sqrt (Iv.frac n 1)) (Iv.cutSep D)) (Iv.frac (2 : ℕ) 1)))) = true) (N : ℕ) :
    stdCdf (-(√N * ‖cutMean Δ 1 - cutMean Δ 0‖ / (2 * 0.01))) ≤ 0.05 ↔ n + 1 ≤ N := by
  have hs := cutSep_enc h
  have e : √(N : ℝ) * ‖cutMean Δ 1 - cutMean Δ 0‖ / (2 * 0.01) = √(N : ℝ) * cutSep Δ / 2 := by
    unfold cutSep
    field_simp
  rw [e]
  have a1 := (((In.natCast (n + 1)).sqrt.mul hs).div (In.ofNat 2)).neg.phi 40
  have a2 := (((In.natCast n).sqrt.mul hs).div (In.ofNat 2)).neg.phi 40
  exact count_cert (In.zero.lt hs c0) (a1.le (In.sci 5 2) c1) ((In.sci 5 2).lt a2 c2) N

/-- **25, 100, 400 and 1,603 tagged resets.** The likelihood-ratio test from `N` tagged resets has both errors at most
5%
(`Paper1Revision87.tagged_errors`) exactly from these counts on. -/
theorem cutoff_counts (N : ℕ) :
    (stdCdf (-(√N * ‖cutMean 0.05 1 - cutMean 0.05 0‖ / (2 * 0.01))) ≤ 0.05 ↔ 25 ≤ N) ∧
    (stdCdf (-(√N * ‖cutMean 0.025 1 - cutMean 0.025 0‖ / (2 * 0.01))) ≤ 0.05 ↔ 100 ≤ N) ∧
    (stdCdf (-(√N * ‖cutMean 0.0125 1 - cutMean 0.0125 0‖ / (2 * 0.01))) ≤ 0.05 ↔ 400 ≤ N) ∧
    (stdCdf (-(√N * ‖cutMean 0.00625 1 - cutMean 0.00625 0‖ / (2 * 0.01))) ≤ 0.05 ↔ 1603 ≤ N) :=
  ⟨cut_count (n := 24) (In.sci 5 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) N,
    cut_count (n := 99) (In.sci 25 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) N,
    cut_count (n := 399) (In.sci 125 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) N,
    cut_count (n := 1602) (In.sci 625 5) (by decide +kernel) (by decide +kernel) (by decide +kernel) N⟩

/-! ## Part 2: the budgets after the rule -/

/-- Budget after the rule "halt every memory below 0.50" in market 0 (the first class is halted) and market 1 (none
is). -/
noncomputable def ruleBudget (Δ : ℝ) : Fin 2 → ℝ :=
  ![0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ)), 0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.5 * Δ)) + 0.5 * 0.1 / (1 -
    (0.5 + 0.75 * Δ))]

/-- The budgets tend to `0.40` and `0.50`, and for `0 < Δ ≤ 0.05` they lie on either side of `0.45`. The first class is
on
different sides of the cutoff in the two markets. -/
theorem cutoff_budgets : Tendsto (fun Δ => ruleBudget Δ 0) (𝓝 0) (𝓝 0.40) ∧
    Tendsto (fun Δ => ruleBudget Δ 1) (𝓝 0) (𝓝 0.50) ∧
    ∀ Δ : ℝ, 0 < Δ → Δ ≤ 0.05 → (0.5 - 0.5 * Δ < 0.5 ∧ 0.5 < 0.5 + 0.5 * Δ ∧ 0.5 < 0.5 + 0.75 * Δ) ∧
      ruleBudget Δ 0 < 0.45 ∧ 0.45 < ruleBudget Δ 1 := by
  have c1 : ContinuousAt (fun Δ : ℝ => 0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ))) 0 := by
    refine ContinuousAt.add continuousAt_const (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num))
  have c2 : ContinuousAt (fun Δ : ℝ => 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ))) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  have c3 : ContinuousAt (fun Δ : ℝ => 0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.5 * Δ))) 0 := by
    refine ContinuousAt.add continuousAt_const (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num))
  refine ⟨?_, ?_, fun Δ h0 h1 => ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_⟩⟩
  · have k := c1.tendsto
    have e : (0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.75 * 0)) : ℝ) = 0.40 := by norm_num
    rw [e] at k
    exact k
  · have k := (c3.add c2).tendsto
    have e : (0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.5 * 0)) + 0.5 * 0.1 / (1 - (0.5 + 0.75 * 0)) : ℝ) = 0.50 := by norm_num
    rw [Pi.add_apply, e] at k
    exact k
  · show 0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ)) < 0.45
    have d : 0 < 1 - (0.5 + 0.75 * Δ) := by linarith
    have : 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ)) < 0.15 := by
      rw [div_lt_iff₀ d]
      linarith
    linarith
  · show 0.45 < 0.3 + 0.5 * 0.1 / (1 - (0.5 + 0.5 * Δ)) + 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ))
    have d1 : 0 < 1 - (0.5 + 0.5 * Δ) := by linarith
    have d2 : 0 < 1 - (0.5 + 0.75 * Δ) := by linarith
    have k1 : 0.1 < 0.5 * 0.1 / (1 - (0.5 + 0.5 * Δ)) := by
      rw [lt_div_iff₀ d1]
      linarith
    have k2 : 0.1 < 0.5 * 0.1 / (1 - (0.5 + 0.75 * Δ)) := by
      rw [lt_div_iff₀ d2]
      linarith
    linarith

end Paper1Revision95F
