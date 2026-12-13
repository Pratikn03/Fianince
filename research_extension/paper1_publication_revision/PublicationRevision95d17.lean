import PublicationRevision88
import PublicationRevision95d2

/-!
# Paper 1, Revision 95D, part 17: around Conjecture T7.2 and Proposition T21.1(iii)

Conjecture T7.2 lets orders be submitted, revised and cancelled within a batch and does not say how the standing
orders of a population at the close depend on its members. The two results here show that the answer turns on that rule.

* `batch_per_unit_rule`: if each unit of weight follows any rule that depends on its memory rate, the past prices, the
  clock and the date, the conclusion holds for every realization of the clock, so for both clocks of the conjecture.
* `batch_size_rule_counterexample`: if a group cancels an order smaller than a threshold, two populations with the same
  kernel, both uncongested, have different prices.

Neither settles the printed statement, which stays a conjecture.

* `appendix_T21_1_iii_closed`: the condition (eq:rootslope) survives a larger `ā` or a larger `ϱ`.
-/

open Set
open scoped BigOperators

namespace Paper1Revision95D

open CurrentMM (p1_thm_merged_measure_identified p1_weighted_sum_eq_of_mergedWeight_eq)

/-- The price path of a batch market: in batch `t` the standing net order at the close is `N t x`, a function of the
past prices, and is executed in full; `v` are probes and `ε` the news. -/
def ClearedPath (a κ : ℝ) (v ε : ℕ → ℝ) (N : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t, x t = (if t = 0 then 0 else a*x (t-1))+κ*N t x+κ*v t+ε t

/-- **Rules per unit of weight.** `rule r T t x` is the standing order at the close of batch `t` of one unit of
weight with memory rate `r`, when the closing times are `T` and the past prices are `x`; it may be any function that
uses the prices of earlier batches only. If two finite populations have the same kernel `k_m = ∑ w_i r_i^m` for every
`m`, then for every sequence of closing times, probes and news their markets have the same prices. The closing times
may be random with any law, so the laws of the price records agree under both clocks of Conjecture T7.2. -/
theorem batch_per_unit_rule {ι ι' : Type*} [Fintype ι] [Fintype ι'] (w r : ι → ℝ) (w' r' : ι' → ℝ)
    (hk : ∀ m : ℕ, ∑ i, w i*r i^m = ∑ i, w' i*r' i^m) (rule : ℝ → (ℕ → ℝ) → ℕ → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ ρ T t x y, (∀ s < t, x s = y s) → rule ρ T t x = rule ρ T t y) (T : ℕ → ℝ) (a κ : ℝ) (v ε x x' : ℕ → ℝ)
    (hx : ClearedPath a κ v ε (fun t x => ∑ i, w i*rule (r i) T t x) x)
    (hx' : ClearedPath a κ v ε (fun t x => ∑ i, w' i*rule (r' i) T t x) x') : x = x' := by
  have hm := p1_thm_merged_measure_identified Finset.univ Finset.univ r w r' w' hk
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : ∑ i, w i*rule (r i) T t x = ∑ i, w' i*rule (r' i) T t x' := by
      rw [p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w' (fun ρ => rule ρ T t x) hm]
      exact Finset.sum_congr rfl fun i _ => by rw [hcausal (r' i) T t x x' ih]
    have e1 := hx t
    have e2 := hx' t
    dsimp only at e1 e2
    rw [e1, e2, h1]
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rfl
    · rw [ih (t-1) (by omega)]

/-- **A cancellation rule that depends on the size of the order.** A group's order at the close of batch `t` is
`w_i ∑_{m<t} r_i^m x_{t-1-m}`, and the group cancels it when it is smaller than `c` in absolute value. One group of
weight `2` and two groups of weight `1`, all of memory zero, have the same kernel. With `c = 3/2`, no persistence, unit
impact, no probes and one unit of news in the first batch, the first market trades two units in the second batch and the
second market none. Nothing is congested: every standing order is executed in full. -/
theorem batch_size_rule_counterexample :
    let size : ℝ → ℝ → ℕ → (ℕ → ℝ) → ℝ := fun w r t x => w*∑ m ∈ Finset.range t, r^m*x (t-1-m)
    let keep : ℝ → ℝ → ℕ → (ℕ → ℝ) → ℝ := fun w r t x => if |size w r t x| < 3/2 then 0 else size w r t x
    (∀ m : ℕ, ∑ _i : Fin 1, (2:ℝ)*0^m = ∑ _i : Fin 2, (1:ℝ)*0^m) ∧
      ∀ x x' : ℕ → ℝ, ClearedPath 0 1 (fun _ => 0) (fun t => if t = 0 then 1 else 0)
          (fun t x => ∑ _i : Fin 1, keep 2 0 t x) x →
        ClearedPath 0 1 (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fun t x => ∑ _i : Fin 2, keep 1 0 t x) x' →
        x 1 = 2 ∧ x' 1 = 0 := by
  intro size keep
  refine ⟨fun m => by simp, fun x x' hx hx' => ?_⟩
  have h0 : x 0 = 1 := by have := hx 0; simpa [keep, size] using this
  have h0' : x' 0 = 1 := by have := hx' 0; simpa [keep, size] using this
  have h1 := hx 1
  have h1' := hx' 1
  simp only [keep, size, Finset.sum_range_one, pow_zero, one_mul, h0, h0', Nat.sub_self, Fin.sum_univ_one,
    Fin.sum_univ_two] at h1 h1'
  norm_num at h1 h1'
  exact ⟨h1, h1'⟩

/-- The left side of (eq:rootslope): the slope of the dealer equation at the candidate root `D = 1 - φ_0 + ā`. -/
noncomputable def rootSlope {K : ℕ} (φ0 : ℝ) (c r : Fin K → ℝ) (abar ϱ : ℝ) : ℝ :=
  1-(1-(1-φ0+abar))*(1+ϱ^2)/((1-φ0)*(ϱ^2-1))-1/(1-φ0)*∑ i, c i*r i/((1-φ0+abar)-r i)

/-- **Proposition T21.1(iii), the condition is closed upwards.** Positive atoms at memory rates below `D = 1 - φ_0 + ā`,
`φ_0 < 1`, `ϱ > 1` and `D ≤ 1`. If (eq:rootslope) holds at `(ā, ϱ)` it holds at every pair with a larger `ā` (as long as
`D ≤ 1`) and a larger `ϱ`. -/
theorem appendix_T21_1_iii_closed {K : ℕ} (φ0 : ℝ) (hφ : φ0 < 1) (c r : Fin K → ℝ) (hc : ∀ i, 0 < c i)
    (hr : ∀ i, 0 ≤ r i) (abar abar' ϱ ϱ' : ℝ) (hϱ : 1 < ϱ) (h1 : abar ≤ abar') (h2 : ϱ ≤ ϱ')
    (hD : ∀ i, r i < 1-φ0+abar) (hD1 : abar' ≤ φ0) (h : 0 ≤ rootSlope φ0 c r abar ϱ) :
    0 ≤ rootSlope φ0 c r abar' ϱ' := by
  refine h.trans ?_
  unfold rootSlope
  have hd : 0 < 1-φ0 := by linarith
  have hq : 0 < ϱ^2-1 := by nlinarith
  have hq' : ϱ^2 ≤ ϱ'^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hq1 : 0 < ϱ'^2-1 := by linarith
  have e1 : (1-(1-φ0+abar'))*(1+ϱ'^2)/((1-φ0)*(ϱ'^2-1)) ≤ (1-(1-φ0+abar))*(1+ϱ^2)/((1-φ0)*(ϱ^2-1)) := by
    have e2 : (1+ϱ'^2)/(ϱ'^2-1) ≤ (1+ϱ^2)/(ϱ^2-1) := by
      rw [div_le_div_iff₀ hq1 hq]; nlinarith
    have e3 : 0 ≤ (1+ϱ'^2)/(ϱ'^2-1) := by positivity
    calc _ = (φ0-abar')/(1-φ0)*((1+ϱ'^2)/(ϱ'^2-1)) := by field_simp; ring
      _ ≤ (φ0-abar)/(1-φ0)*((1+ϱ^2)/(ϱ^2-1)) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hd.le) e2 e3
            (div_nonneg (by linarith) hd.le)
      _ = _ := by field_simp; ring
  have e4 : ∑ i, c i*r i/((1-φ0+abar')-r i) ≤ ∑ i, c i*r i/((1-φ0+abar)-r i) := Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_left (mul_nonneg (hc i).le (hr i)) (by linarith [hD i]) (by linarith)
  have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ 1/(1-φ0))
  linarith

end Paper1Revision95D
