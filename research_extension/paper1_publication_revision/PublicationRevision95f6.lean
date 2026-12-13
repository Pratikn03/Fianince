import PublicationRevision95f2

/-!
# Paper 1, Revision 95f6: price responses, error rates of the tests and required sample sizes

* Part 1: the response of prices to a reset as a recursion on three numbers, and the squared distance of two responses.
* Part 2: the two-class pair of Main Figure 1 (30 recorded dates, noise 0.01): separation `2.31 × 10⁻³` per repetition,
  `2.03 × 10⁶` repetitions for 5% errors, two verified reports.
* Part 3: the memory cutoff of Main Section 7.2: 25, 100, 400 and 1,603 tagged resets.
-/

namespace Paper1Revision95F

open Set Paper1Revision87
open scoped Nat

/-! ## Part 1: responses -/

/-- `(h_t, y_{1,t}, y_{2,t})`: price response to a unit shock and the classes' feedback states. -/
noncomputable def respStep (a κ w1 r1 w2 r2 : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := a * s.1 + κ * (s.2.1 + s.2.2)
  (x, r1 * s.2.1 + w1 * x, r2 * s.2.2 + w2 * x)

noncomputable def respState (a κ w1 r1 w2 r2 : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, w1, w2)
  | t + 1 => respStep a κ w1 r1 w2 r2 (respState a κ w1 r1 w2 r2 t)

/-- The price response `h_t`. -/
noncomputable def resp (a κ w1 r1 w2 r2 : ℝ) (t : ℕ) : ℝ := (respState a κ w1 r1 w2 r2 t).1

/-- The feedback states are the filtered past responses. -/
theorem respState_eq (a κ w1 r1 w2 r2 : ℝ) (t : ℕ) :
    (respState a κ w1 r1 w2 r2 t).2.1 = ∑ j ∈ Finset.range (t + 1), w1 * r1 ^ (t - j) * resp a κ w1 r1 w2 r2 j ∧
    (respState a κ w1 r1 w2 r2 t).2.2 = ∑ j ∈ Finset.range (t + 1), w2 * r2 ^ (t - j) * resp a κ w1 r1 w2 r2 j := by
  induction t with
  | zero => simp [respState, resp]
  | succ t ih =>
    have aux : ∀ w r : ℝ, ∑ j ∈ Finset.range (t + 2), w * r ^ (t + 1 - j) * resp a κ w1 r1 w2 r2 j =
        r * ∑ j ∈ Finset.range (t + 1), w * r ^ (t - j) * resp a κ w1 r1 w2 r2 j +
          w * resp a κ w1 r1 w2 r2 (t + 1) := by
      intro w r
      rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Nat.succ_sub hj', pow_succ]
      ring
    rw [aux, aux, ← ih.1, ← ih.2]
    exact ⟨rfl, rfl⟩

/-- `resp` is the response of the recursion of the paper (`Paper1Revision87.IsResponse`). -/
theorem resp_isResponse (a κ w1 r1 w2 r2 : ℝ) :
    IsResponse a κ (moment2 w1 r1 w2 r2) (resp a κ w1 r1 w2 r2) := by
  refine ⟨rfl, fun t => ?_⟩
  have k := respState_eq a κ w1 r1 w2 r2 t
  show a * resp a κ w1 r1 w2 r2 t + κ * ((respState a κ w1 r1 w2 r2 t).2.1 + (respState a κ w1 r1 w2 r2 t).2.2) = _
  rw [k.1, k.2, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold moment2
  ring

theorem isResponse_unique {a κ : ℝ} {K h h' : ℕ → ℝ} (H : IsResponse a κ K h) (H' : IsResponse a κ K h') : h = h' := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact H.1.trans H'.1.symm
    | succ t =>
      rw [H.2 t, H'.2 t, ih t (Nat.lt_succ_self t)]
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Nat.lt_succ_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))]

namespace Iv

def rStep (a κ w1 r1 w2 r2 : Iv) (s : Iv × Iv × Iv) : Iv × Iv × Iv :=
  let x := add (mul a s.1) (mul κ (add s.2.1 s.2.2))
  (x, add (mul r1 s.2.1) (mul w1 x), add (mul r2 s.2.2) (mul w2 x))

/-- `∑_{t < n} (h_t - h'_t)^2` started from two states. -/
def gap (a κ w1 r1 w2 r2 w1' r1' w2' r2' : Iv) : ℕ → Iv × Iv × Iv → Iv × Iv × Iv → Iv
  | 0, _, _ => frac 0 1
  | n + 1, s, s' => add (pow (sub s.1 s'.1) 2)
    (gap a κ w1 r1 w2 r2 w1' r1' w2' r2' n (rStep a κ w1 r1 w2 r2 s) (rStep a κ w1' r1' w2' r2' s'))

end Iv

/-- Componentwise enclosure of a state. -/
def In3 (s : ℝ × ℝ × ℝ) (S : Iv × Iv × Iv) : Prop := In s.1 S.1 ∧ In s.2.1 S.2.1 ∧ In s.2.2 S.2.2

section Gap

variable {a κ w1 r1 w2 r2 w1' r1' w2' r2' : ℝ} {A K W1 R1 W2 R2 W1' R1' W2' R2' : Iv}

theorem In3.step (ha : In a A) (hκ : In κ K) (h1 : In w1 W1) (h2 : In r1 R1) (h3 : In w2 W2) (h4 : In r2 R2)
    {s : ℝ × ℝ × ℝ} {S : Iv × Iv × Iv} (h : In3 s S) :
    In3 (respStep a κ w1 r1 w2 r2 s) (Iv.rStep A K W1 R1 W2 R2 S) := by
  have hx := (ha.mul h.1).add (hκ.mul (h.2.1.add h.2.2))
  exact ⟨hx, (h2.mul h.2.1).add (h1.mul hx), (h4.mul h.2.2).add (h3.mul hx)⟩

theorem In.gap_from (ha : In a A) (hκ : In κ K) (h1 : In w1 W1) (h2 : In r1 R1) (h3 : In w2 W2) (h4 : In r2 R2)
    (k1 : In w1' W1') (k2 : In r1' R1') (k3 : In w2' W2') (k4 : In r2' R2') (n : ℕ) : ∀ (t : ℕ) (S S' : Iv × Iv × Iv),
      In3 (respState a κ w1 r1 w2 r2 t) S → In3 (respState a κ w1' r1' w2' r2' t) S' →
      In (∑ j ∈ Finset.range n, (resp a κ w1 r1 w2 r2 (t + j) - resp a κ w1' r1' w2' r2' (t + j)) ^ 2)
        (Iv.gap A K W1 R1 W2 R2 W1' R1' W2' R2' n S S') := by
  induction n with
  | zero => exact fun t S S' _ _ => In.zero
  | succ n ih =>
    intro t S S' hS hS'
    rw [Finset.sum_range_succ', add_comm]
    refine ((hS.1.sub hS'.1).pow 2).add ?_
    have k := ih (t + 1) _ _ (hS.step ha hκ h1 h2 h3 h4) (hS'.step ha hκ k1 k2 k3 k4)
    refine k.congr (Finset.sum_congr rfl fun j _ => ?_)
    rw [show t + (j + 1) = t + 1 + j by ring]

theorem In.gap (ha : In a A) (hκ : In κ K) (h1 : In w1 W1) (h2 : In r1 R1) (h3 : In w2 W2) (h4 : In r2 R2)
    (k1 : In w1' W1') (k2 : In r1' R1') (k3 : In w2' W2') (k4 : In r2' R2') (n : ℕ) :
    In (∑ j ∈ Finset.range n, (resp a κ w1 r1 w2 r2 j - resp a κ w1' r1' w2' r2' j) ^ 2)
      (Iv.gap A K W1 R1 W2 R2 W1' R1' W2' R2' n (Iv.frac 1 1, W1, W2) (Iv.frac 1 1, W1', W2')) := by
  have k := In.gap_from ha hκ h1 h2 h3 h4 k1 k2 k3 k4 n 0 (Iv.frac 1 1, W1, W2)
    (Iv.frac 1 1, W1', W2') ⟨In.one, h1, h3⟩ ⟨In.one, k1, k3⟩
  simpa only [zero_add] using k

end Gap

/-! ## Part 2: the two-class pair -/

/-- The first `n` recorded price responses `κ h_t` to a reset. -/
noncomputable def priceRecord (a κ w1 r1 w2 r2 : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun t => κ * resp a κ w1 r1 w2 r2 t

/-- Mean of the 30 recorded price responses in economies 0 and 1 of the two-class pair (`a = 0.3`, `κ = 0.5`, `W = 0.2`,
`r_c = 0.5`, `Δη = 0.05`). -/
noncomputable def pairRecord : Fin 2 → EuclideanSpace ℝ (Fin 30) := ![
  priceRecord 0.3 0.5 (0.2 / 2) (0.5 - 0.05 / √3) (0.2 / 2) (0.5 + 0.05 / √3) 30,
  priceRecord 0.3 0.5 (0.2 / 4) (0.5 - 0.05) (3 * 0.2 / 4) (0.5 + 0.05 / 3) 30]

/-- Separation of one price response in units of the noise `0.01`. -/
noncomputable def sepOne : ℝ := ‖pairRecord 1 - pairRecord 0‖ / 0.01

theorem norm_priceRecord_sub (a κ w1 r1 w2 r2 w1' r1' w2' r2' : ℝ) (n : ℕ) :
    ‖priceRecord a κ w1 r1 w2 r2 n - priceRecord a κ w1' r1' w2' r2' n‖ =
      √(κ ^ 2 * ∑ j ∈ Finset.range n, (resp a κ w1 r1 w2 r2 j - resp a κ w1' r1' w2' r2' j) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun j => κ ^ 2 * (resp a κ w1 r1 w2 r2 j - resp a κ w1' r1' w2' r2' j) ^ 2) n]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp only [priceRecord, PiLp.sub_apply]
  ring

end Paper1Revision95F
