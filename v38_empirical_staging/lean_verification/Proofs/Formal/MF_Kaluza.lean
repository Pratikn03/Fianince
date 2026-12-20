import Mathlib

/-!
# Kaluza's sign lemma (Online Supplement Section `app:h1_dynamic`, Proposition `prop:dyn_regimeA`)

Kaluza (1928): the reciprocal of a power series with positive, log-convex coefficients
(`R 0 = 1`, ratios `R (n+1) / R n` nondecreasing) has nonpositive coefficients after the first.
The ratio monotonicity is a hypothesis; that the feedback economy's `R_n` satisfy it, and the
consequences for impulse responses and twin profits, are proved on paper.
-/

open Finset BigOperators

namespace MFKaluza

/-- Kaluza's sign lemma (the step used in Supplement Proposition `prop:dyn_regimeA`):
if `R 0 = 1`, `R n > 0`, the ratios `R (n+1) / R n` are nondecreasing
(`R (i+1) * R j ≤ R (j+1) * R i` for `i ≤ j`), and `b` is the reciprocal series of `R`
(`b 0 = 1`, `∑_{k ≤ m} R (m-k) b k = 0` for `m ≥ 1`), then `b n ≤ 0` for all `n ≥ 1`. -/
theorem kaluza_sign (R b : ℕ → ℝ) (hR0 : R 0 = 1) (hpos : ∀ n, 0 < R n)
    (hratio : ∀ i j, i ≤ j → R (i + 1) * R j ≤ R (j + 1) * R i)
    (hb0 : b 0 = 1)
    (hconv : ∀ m, 1 ≤ m → ∑ k ∈ range (m + 1), R (m - k) * b k = 0) :
    ∀ n, 1 ≤ n → b n ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n =>
      rcases Nat.eq_zero_or_pos n with h0 | hnpos
      · -- n = 0 : b 1 = - R 1 < 0
        subst h0
        have h := hconv 1 le_rfl
        simp [Finset.sum_range_succ, hR0, hb0] at h
        have := hpos 1
        linarith
      · -- key identity: R n * b (n+1) = ∑_{k<n+1} b k (R(n+1) R(n-k) - R n R(n+1-k))
        have e1 := hconv (n + 1) (by omega)
        have e0 := hconv n hnpos
        rw [Finset.sum_range_succ] at e1
        simp only [Nat.sub_self, hR0, one_mul] at e1
        have key : R n * b (n + 1) =
            ∑ k ∈ range (n + 1), b k * (R (n + 1) * R (n - k) - R n * R (n + 1 - k)) := by
          have : ∑ k ∈ range (n + 1), b k * (R (n + 1) * R (n - k) - R n * R (n + 1 - k))
              = R (n + 1) * ∑ k ∈ range (n + 1), R (n - k) * b k
                - R n * ∑ k ∈ range (n + 1), R (n + 1 - k) * b k := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            ring
          rw [this, e0]
          have : ∑ k ∈ range (n + 1), R (n + 1 - k) * b k = - b (n + 1) := by linarith
          rw [this]; ring
        have hsum : ∑ k ∈ range (n + 1), b k * (R (n + 1) * R (n - k) - R n * R (n + 1 - k)) ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          rw [Finset.mem_range] at hk
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · subst hk0
            simp [hb0]
            ring_nf
            exact le_refl _
          · have hbk : b k ≤ 0 := ih k (by omega) hkpos
            have hbr : R (n - k + 1) * R n ≤ R (n + 1) * R (n - k) := hratio (n - k) n (by omega)
            have e : n + 1 - k = n - k + 1 := by omega
            rw [e]
            have : 0 ≤ R (n + 1) * R (n - k) - R n * R (n - k + 1) := by nlinarith
            exact mul_nonpos_of_nonpos_of_nonneg hbk this
        have hRn := hpos n
        have : R n * b (n + 1) ≤ 0 := by rw [key]; exact hsum
        by_contra hc
        push Not at hc
        have : 0 < R n * b (n + 1) := mul_pos hRn hc
        linarith

end MFKaluza

#print axioms MFKaluza.kaluza_sign
