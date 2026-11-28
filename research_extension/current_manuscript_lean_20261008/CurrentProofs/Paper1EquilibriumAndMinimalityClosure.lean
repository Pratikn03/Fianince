import CurrentProofs.Paper1EquilibriumInvariance
import CurrentProofs.Paper1CoreExtensions
import CurrentProofs.Paper1InventoryEquilibrium
import CurrentProofs.Paper1InventoryIFT
import CurrentProofs.Paper1EquilibriumReducedForm
import CurrentProofs.Paper1FragilityAndDesign
import CurrentProofs.Paper1ModelLink
import CurrentProofs.Paper1KCohortUniform
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Machine-Checked Closure of Results 3.1, 3.2, 4.1, 4.4, and 4.5

This module eliminates the remaining paper-only gaps in Sections 3 and 4:
1. **Theorem 3.1 (`n:suff` / `thm:eqinv` & `prop:anylinear`):**
   - `p1_eq_nash_and_solution_equivalence`: formal passage from pathwise outcome/payoff invariance
     to identical Nash equilibria, expected-payoff equilibria under any expectation/measure over
     `(v, z)`, and arbitrary history/payoff-based solution concepts.
   - `p1_eq_unbounded_horizon_merged`: unbounded-horizon flow equivalence iff equal merged measures.
2. **Theorem 3.2 (`n:ident` / `thm:merged(i)`):**
   - `p1_tfBottomRev_tfTopRev_isCoprime`, `p1_cayley_hamilton_impulse_rational`, and
     `p1_kalman_mcmillan_minimal_dimension`: proves classical McMillan / Kalman state-space
     minimality directly from `Matrix.aeval_self_charpoly` and formal power series (`d ≥ K + 1`
     when `a ≠ 0`, and `d ≥ K` for all `a`, including `a = 0` and arbitrary direct feedthrough).
3. **Theorem 4.1 (`n:thm_inventory`):**
   - `p1_inventory_stieltjes_invariance`: Part (iii) Stieltjes-transform & merged-measure invariance
     of equilibrium tuples `(κ, D, V)` and induced price paths.
   - `p1_inventory_small_feedback_uniform`: Part (iv) uniform contraction fixed-point theorem over
     all `C¹` feedback transforms `S_M` satisfying `sup_{|D-1| ≤ δ} (|S_M(D)| + |S_M'(D)|) ≤ ε`,
     giving uniform existence, uniqueness on `[1 - δ, 1 + δ]`, and uniform `O(ε²)` error bounds.
4. **Theorem 4.4 (`thm:fragility`):**
   - `p1_fragility_kappaMinus_deriv_signs` and `p1_fragility_FDD_pos_all_K`: proves `κ_-'(D) < 0`,
     `κ_-''(D) > 0`, and `F_{DD}(D; λ) > 0` **unconditionally for every `K ≥ 1`** with positive
     weights on the principal branch (removing the need to assume `F_{DD} > 0`).
   - `p1_fragility_sqrt_fold_asymptotics`: proves two-sided square-root fold bounds
     `c₁ √(λ_crit - λ) ≤ D(λ) - D_crit ≤ c₂ √(λ_crit - λ)` and `(λ_crit - λ)^{-1/2}` sensitivity
     divergence.
5. **Theorem 4.5 (`n:thm_eqreduced`):**
   - `p1_eqreduced_transmission_zeros`: Part (ii) exact equilibrium transmission zeros over `ℂ`.
   - `p1_eqreduced_measure_bijection`: Part (iii) bijection `M ↔ M̃` and primitive recovery.
   - `p1_eqreduced_minimax_lower_bound_uniform`: Part (iv) full sample-complexity lower bound
     across two inventory equilibria with identical primitives `(A, σ_F², σ_ξ², ā)`.
-/

namespace CurrentMM

open Finset BigOperators Polynomial Filter Topology

/-! ## 1. Theorem 3.1: Passage from Pathwise Equality to Equal Equilibria & Unbounded Horizon -/

/-- Unique causal market paths constructed recursively period by period for any causal `(X, Pr, S)`. -/
noncomputable def causalPathPair {K : ℕ} (w r : Fin K → ℝ) (v : ℝ) (z : ℕ → ℝ)
    (X : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (Pr : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (S : ℕ → (ℕ → ℝ) → ℝ) : ℕ → ℝ × ℝ
  | t =>
    let ps0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).1 else 0
    let ys0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).2 else 0
    let yt : ℝ := X t v ps0 ys0 + z t + eqAggFlow w r (fun j => S j ps0) t
    let ys1 : ℕ → ℝ := fun j => if j = t then yt else ys0 j
    let pt : ℝ := Pr t ps0 ys1
    (pt, yt)
termination_by t => t

theorem p1_causal_path_is_eqMarketPath {K : ℕ} (w r : Fin K → ℝ) (v : ℝ) (z : ℕ → ℝ)
    (X : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (Pr : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (S : ℕ → (ℕ → ℝ) → ℝ) (hc : EqCausal X Pr S) :
    EqMarketPath w r v z X Pr S
      (fun t => (causalPathPair w r v z X Pr S t).1)
      (fun t => (causalPathPair w r v z X Pr S t).2) := by
  set ps := fun t => (causalPathPair w r v z X Pr S t).1
  set ys := fun t => (causalPathPair w r v z X Pr S t).2
  constructor
  · intro t
    let ps0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).1 else 0
    let ys0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).2 else 0
    have hys_def : ys t = X t v ps0 ys0 + z t + eqAggFlow w r (fun j => S j ps0) t := by
      dsimp [ys]; rw [causalPathPair]
    have hp : ∀ j < t, ps0 j = ps j := fun j hj => dif_pos hj
    have hy : ∀ j < t, ys0 j = ys j := fun j hj => dif_pos hj
    have hX : X t v ps0 ys0 = X t v ps ys := hc.insider t v ps0 ps ys0 ys hp hy
    have hsig : ∀ j < t, S j ps0 = S j ps := fun j hj =>
      hc.signal j ps0 ps (fun k hk => hp k (Nat.lt_of_le_of_lt hk hj))
    have hF : eqAggFlow w r (fun j => S j ps0) t = eqAggFlow w r (fun j => S j ps) t :=
      p1_eqAggFlow_congr w r _ _ t hsig
    rw [hys_def, hX, hF]
  · intro t
    let ps0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).1 else 0
    let ys0 : ℕ → ℝ := fun j => if _h : j < t then (causalPathPair w r v z X Pr S j).2 else 0
    let yt : ℝ := X t v ps0 ys0 + z t + eqAggFlow w r (fun j => S j ps0) t
    let ys1 : ℕ → ℝ := fun j => if j = t then yt else ys0 j
    have hps_def : ps t = Pr t ps0 ys1 := by
      dsimp [ps]; rw [causalPathPair]
    have hyt : yt = ys t := by
      dsimp [ys]; rw [causalPathPair]
    have hp : ∀ j < t, ps0 j = ps j := fun j hj => dif_pos hj
    have hy1 : ∀ j ≤ t, ys1 j = ys j := by
      intro j hj
      dsimp [ys1]
      by_cases hjt : j = t
      · rw [if_pos hjt, hjt, hyt]
      · have hlt : j < t := Nat.lt_of_le_of_ne hj hjt
        rw [if_neg hjt]
        exact dif_pos hlt
    rw [hps_def]
    exact hc.dealer t ps0 ps ys1 ys hp hy1

/-- Realized insider profit and arbitrary public-history dealer payoff from causal strategies. -/
noncomputable def realizedInsiderPayoff {K : ℕ} (w r : Fin K → ℝ) (T : ℕ) (v : ℝ) (z : ℕ → ℝ)
    (S : ℕ → (ℕ → ℝ) → ℝ)
    (X : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (Pr : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : ℝ :=
  let ps := fun t => (causalPathPair w r v z X Pr S t).1
  let ys := fun t => (causalPathPair w r v z X Pr S t).2
  ∑ t ∈ range T, (v - ps t) * X t v ps ys

noncomputable def realizedDealerPayoff {K : ℕ} (w r : Fin K → ℝ) (T : ℕ) (v : ℝ) (z : ℕ → ℝ)
    (S : ℕ → (ℕ → ℝ) → ℝ) (uD : ℝ → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ)
    (X : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (Pr : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : ℝ :=
  uD v (fun t => (causalPathPair w r v z X Pr S t.1).1)
    (fun t => (causalPathPair w r v z X Pr S t.1).2)

/-- Nash equilibrium predicate on causal strategy sets `StratI × StratD`. -/
def IsTwoPlayerNash {StratI StratD : Type*} (UI UD : StratI → StratD → ℝ)
    (prof : StratI × StratD) : Prop :=
  (∀ x' : StratI, UI x' prof.2 ≤ UI prof.1 prof.2) ∧
  (∀ p' : StratD, UD prof.1 p' ≤ UD prof.1 prof.2)

/-- **Theorem 3.1 (Passage from pathwise equality to equal payoff functions and equal equilibria).** -/
theorem p1_eq_nash_and_solution_equivalence {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ)
    (T : ℕ) (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m)
    (S : ℕ → (ℕ → ℝ) → ℝ)
    {StratI StratD Omega : Type*} (vOf : Omega → ℝ) (zOf : Omega → ℕ → ℝ)
    (Xof : StratI → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (Prof : StratD → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
    (hcausal : ∀ (si : StratI) (sd : StratD), EqCausal (Xof si) (Prof sd) S)
    (uD : ℝ → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ)
    (E : (Omega → ℝ) → ℝ) :
    let UI := fun si sd => E (fun ω => realizedInsiderPayoff w r T (vOf ω) (zOf ω) S (Xof si) (Prof sd))
    let UD := fun si sd => E (fun ω => realizedDealerPayoff w r T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd))
    let UI' := fun si sd => E (fun ω => realizedInsiderPayoff w' r' T (vOf ω) (zOf ω) S (Xof si) (Prof sd))
    let UD' := fun si sd => E (fun ω => realizedDealerPayoff w' r' T (vOf ω) (zOf ω) S uD (Xof si) (Prof sd))
    (UI = UI' ∧ UD = UD') ∧
    (∀ prof : StratI × StratD, IsTwoPlayerNash UI UD prof ↔ IsTwoPlayerNash UI' UD' prof) ∧
    (∀ Sol : ((StratI → StratD → ℝ) × (StratI → StratD → ℝ)) → Set (StratI × StratD),
      Sol (UI, UD) = Sol (UI', UD')) := by
  intro UI UD UI' UD'
  have hUI : UI = UI' := by
    funext si sd
    show E _ = E _
    congr 1
    funext ω
    unfold realizedInsiderPayoff
    have hm1 := p1_causal_path_is_eqMarketPath w r (vOf ω) (zOf ω) (Xof si) (Prof sd) S (hcausal si sd)
    have hm2 := p1_causal_path_is_eqMarketPath w' r' (vOf ω) (zOf ω) (Xof si) (Prof sd) S (hcausal si sd)
    exact (p1_eq_insider_profit_invariance w r w' r' T hk (vOf ω) (zOf ω) (Xof si) (Prof sd) S
      (hcausal si sd) _ _ _ _ hm1 hm2).1
  have hUD : UD = UD' := by
    funext si sd
    show E _ = E _
    congr 1
    funext ω
    unfold realizedDealerPayoff
    have hm1 := p1_causal_path_is_eqMarketPath w r (vOf ω) (zOf ω) (Xof si) (Prof sd) S (hcausal si sd)
    have hm2 := p1_causal_path_is_eqMarketPath w' r' (vOf ω) (zOf ω) (Xof si) (Prof sd) S (hcausal si sd)
    have hpaths := p1_eq_market_invariance w r w' r' T hk (vOf ω) (zOf ω) (Xof si) (Prof sd) S
      (hcausal si sd) _ _ _ _ hm1 hm2
    have hp : (fun t : Fin (T + 1) => (causalPathPair w r (vOf ω) (zOf ω) (Xof si) (Prof sd) S t.1).1) =
        (fun t : Fin (T + 1) => (causalPathPair w' r' (vOf ω) (zOf ω) (Xof si) (Prof sd) S t.1).1) := by
      funext t; exact (hpaths t.1 (Nat.lt_succ_iff.mp t.2)).1
    have hy : (fun t : Fin (T + 1) => (causalPathPair w r (vOf ω) (zOf ω) (Xof si) (Prof sd) S t.1).2) =
        (fun t : Fin (T + 1) => (causalPathPair w' r' (vOf ω) (zOf ω) (Xof si) (Prof sd) S t.1).2) := by
      funext t; exact (hpaths t.1 (Nat.lt_succ_iff.mp t.2)).2
    rw [hp, hy]
  refine ⟨⟨hUI, hUD⟩, ?_, ?_⟩
  · intro prof; rw [hUI, hUD]
  · intro Sol; rw [hUI, hUD]

/-- Any functional `∑_i w_i g(r_i)` depends on `(w, r)` solely through `mergedWeight`. -/
theorem p1_weighted_sum_eq_of_mergedWeight_eq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (r w : ι → ℝ) (r' w' : κ → ℝ) (g : ℝ → ℝ)
    (hmw : ∀ ρ : ℝ, mergedWeight S r w ρ = mergedWeight T r' w' ρ) :
    ∑ i ∈ S, w i * g (r i) = ∑ j ∈ T, w' j * g (r' j) := by
  classical
  set R : Finset ℝ := S.image r ∪ T.image r'
  have fib : ∑ i ∈ S, w i * g (r i) = ∑ ρ ∈ R, mergedWeight S r w ρ * g ρ := by
    rw [← sum_fiberwise_of_maps_to (g := r) (t := R) (fun i hi => mem_union_left _ (mem_image_of_mem r hi))]
    refine sum_congr rfl (fun ρ _ => ?_)
    unfold mergedWeight
    rw [sum_mul]
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  have fib' : ∑ j ∈ T, w' j * g (r' j) = ∑ ρ ∈ R, mergedWeight T r' w' ρ * g ρ := by
    rw [← sum_fiberwise_of_maps_to (g := r') (t := R) (fun j hj => mem_union_right _ (mem_image_of_mem r' hj))]
    refine sum_congr rfl (fun ρ _ => ?_)
    unfold mergedWeight
    rw [sum_mul]
    exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
  rw [fib, fib']
  exact sum_congr rfl (fun ρ _ => by rw [hmw ρ])

/-- **Theorem 3.1 (Unbounded-horizon moment equivalence).** -/
theorem p1_eq_unbounded_horizon_merged {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) :
    (∀ T : ℕ, ∀ s : ℕ → ℝ, ∀ t ≤ T, eqAggFlow w r s t = eqAggFlow w' r' s t) ↔
      (∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ) := by
  constructor
  · intro hall
    have hk : ∀ m : ℕ, eqKernel w r m = eqKernel w' r' m := by
      intro m
      exact p1_kernel_of_eqAggFlow w r w' r' (m + 1) (hall (m + 1)) m (Nat.lt_succ_self m)
    apply p1_thm_merged_measure_identified
    intro m
    simpa [eqKernel] using hk m
  · intro hmw T s t ht
    apply p1_eqAggFlow_of_kernel w r w' r' T _ s t ht
    intro m _
    unfold eqKernel
    exact p1_weighted_sum_eq_of_mergedWeight_eq univ univ r w r' w' (fun ρ => ρ ^ m) hmw

/-! ## 2. Theorem 3.2: McMillan / Kalman State-Space Realization Minimality -/

/-- Explicit Bézout coprimality between any polynomial `p` and `1 - C r₀ * X` when `p.eval r₀⁻¹ ≠ 0`. -/
lemma p1_isCoprime_one_sub_C_mul_X (p : ℝ[X]) (r0 : ℝ) (hr0 : r0 ≠ 0) (hp : p.eval r0⁻¹ ≠ 0) :
    IsCoprime p (1 - C r0 * X) := by
  have hroot : (p - C (p.eval r0⁻¹)).IsRoot r0⁻¹ := by simp [IsRoot]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hlin : (X - C r0⁻¹ : ℝ[X]) = C (-r0⁻¹) * (1 - C r0 * X) := by
    symm
    calc C (-r0⁻¹) * (1 - C r0 * X : ℝ[X])
        = C (-r0⁻¹) - (C (-r0⁻¹) * C r0) * X := by ring
      _ = C (-r0⁻¹) - C (-r0⁻¹ * r0) * X := by rw [← C_mul]
      _ = X - C r0⁻¹ := by rw [neg_mul, inv_mul_cancel₀ hr0]; simp only [map_neg, map_one]; ring
  refine ⟨C (p.eval r0⁻¹)⁻¹, -C (p.eval r0⁻¹)⁻¹ * q * C (-r0⁻¹), ?_⟩
  have h1 : p - q * C (-r0⁻¹) * (1 - C r0 * X) = C (p.eval r0⁻¹) := by
    have h2 : p - (X - C r0⁻¹) * q = C (p.eval r0⁻¹) := by linear_combination hq
    rw [hlin] at h2
    linear_combination h2
  calc C (p.eval r0⁻¹)⁻¹ * p + (-C (p.eval r0⁻¹)⁻¹ * q * C (-r0⁻¹)) * (1 - C r0 * X)
      = C (p.eval r0⁻¹)⁻¹ * (p - q * C (-r0⁻¹) * (1 - C r0 * X)) := by ring
    _ = C (p.eval r0⁻¹)⁻¹ * C (p.eval r0⁻¹) := by rw [h1]
    _ = C ((p.eval r0⁻¹)⁻¹ * p.eval r0⁻¹) := by rw [← C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hp, C_1]

/-- `tfBottomRev` and `tfTopRev` are coprime in `ℝ[X]` for any `a` (both `a ≠ 0` and `a = 0`). -/
theorem p1_tfBottomRev_tfTopRev_isCoprime {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ)
    (hκ : κ ≠ 0) (hr : Function.Injective r) (hr0 : ∀ i, r i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    IsCoprime (tfBottomRev a κ w r) (tfTopRev κ r) := by
  unfold tfTopRev tfDenRev
  have hunit : IsCoprime (tfBottomRev a κ w r) (C κ) :=
    ⟨0, C κ⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hκ, C_1]⟩
  refine hunit.mul_right (IsCoprime.prod_right fun i _ => ?_)
  apply p1_isCoprime_one_sub_C_mul_X _ (r i) (hr0 i)
  unfold tfBottomRev tfDenRev tfNumRev
  simp only [eval_sub, eval_mul, eval_prod, eval_finsetSum, eval_one, eval_C, eval_X]
  have hzero : ∏ j : Fin K, (1 - r j * (r i)⁻¹) = 0 :=
    prod_eq_zero (mem_univ i) (by rw [mul_inv_cancel₀ (hr0 i), sub_self])
  rw [hzero, mul_zero, zero_sub, neg_ne_zero]
  have hsingle : (∑ k : Fin K, w k * ∏ j ∈ univ.erase k, (1 - r j * (r i)⁻¹)) =
      w i * ∏ j ∈ univ.erase i, (1 - r j * (r i)⁻¹) := by
    refine sum_eq_single i (fun k _ hki => ?_) (fun h => absurd (mem_univ i) h)
    have hz : ∏ j ∈ univ.erase k, (1 - r j * (r i)⁻¹) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm hki, mem_univ i⟩)
        (by rw [mul_inv_cancel₀ (hr0 i), sub_self])
    rw [hz, mul_zero]
  rw [hsingle]
  refine mul_ne_zero (mul_ne_zero hκ (inv_ne_zero (hr0 i))) (mul_ne_zero (hw i) ?_)
  refine prod_ne_zero_iff.mpr (fun j hj => ?_)
  have hji : j ≠ i := (mem_erase.mp hj).1
  intro hsub
  have heq : r j * (r i)⁻¹ = 1 := by linarith
  have hrji : r j = r i := by
    calc r j = r j * ((r i)⁻¹ * r i) := by rw [inv_mul_cancel₀ (hr0 i), mul_one]
      _ = (r j * (r i)⁻¹) * r i := by ring
      _ = r i := by rw [heq, one_mul]
  exact hji (hr hrji)

lemma p1_one_sub_C_mul_X_natDegree (c : ℝ) (hc : c ≠ 0) :
    (1 - C c * X : ℝ[X]).natDegree = 1 ∧ (1 - C c * X : ℝ[X]) ≠ 0 := by
  have hle : (1 - C c * X : ℝ[X]).natDegree ≤ 1 := by
    have h1 : (1 : ℝ[X]).natDegree = 0 := natDegree_one
    have h2 : (C c * X : ℝ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_C_mul_le c X) (le_of_eq natDegree_X)
    exact le_trans (natDegree_sub_le _ _) (by omega)
  have hc1 : (1 - C c * X : ℝ[X]).coeff 1 = -c := by
    rw [coeff_sub, coeff_one, if_neg (by decide : ¬ (1 : ℕ) = 0), coeff_C_mul, coeff_X_one]
    ring
  have hc1_ne : (1 - C c * X : ℝ[X]).coeff 1 ≠ 0 := by rw [hc1]; exact neg_ne_zero.mpr hc
  have hge : 1 ≤ (1 - C c * X : ℝ[X]).natDegree := Polynomial.le_natDegree_of_ne_zero hc1_ne
  have hdeg : (1 - C c * X : ℝ[X]).natDegree = 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  intro h0; rw [h0, coeff_zero] at hc1_ne; exact hc1_ne rfl

/-- Exact degrees of `tfTopRev` (`K`) and `tfBottomRev` (`K + 1` when `a ≠ 0`). -/
theorem p1_tfRev_natDegrees {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ)
    (hκ : κ ≠ 0) (hr0 : ∀ i, r i ≠ 0) :
    (tfTopRev κ r).natDegree = K ∧ (tfTopRev κ r ≠ 0) ∧
    (a ≠ 0 → (tfBottomRev a κ w r).natDegree = K + 1 ∧ tfBottomRev a κ w r ≠ 0) := by
  have hlin_deg : ∀ i : Fin K, (1 - C (r i) * X : ℝ[X]).natDegree = 1 :=
    fun i => (p1_one_sub_C_mul_X_natDegree (r i) (hr0 i)).1
  have hlin_ne : ∀ i : Fin K, (1 - C (r i) * X : ℝ[X]) ≠ 0 :=
    fun i => (p1_one_sub_C_mul_X_natDegree (r i) (hr0 i)).2
  have hDen_ne : tfDenRev r ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hlin_ne i)
  have hDen_deg : (tfDenRev r).natDegree = K := by
    unfold tfDenRev
    rw [natDegree_prod _ _ (fun i _ => hlin_ne i)]
    simp [hlin_deg]
  have hTop_ne : tfTopRev κ r ≠ 0 := mul_ne_zero (C_ne_zero.mpr hκ) hDen_ne
  have hTop_deg : (tfTopRev κ r).natDegree = K := by
    unfold tfTopRev
    rw [natDegree_C_mul hκ, hDen_deg]
  refine ⟨hTop_deg, hTop_ne, fun ha => ?_⟩
  obtain ⟨h1a_deg, h1a_ne⟩ := p1_one_sub_C_mul_X_natDegree a ha
  have hmain_ne : (1 - C a * X) * tfDenRev r ≠ 0 := mul_ne_zero h1a_ne hDen_ne
  have hmain_deg : ((1 - C a * X) * tfDenRev r).natDegree = K + 1 := by
    rw [natDegree_mul h1a_ne hDen_ne, h1a_deg, hDen_deg]; ring
  have hsub_deg : (C κ * X * tfNumRev w r).natDegree ≤ K := by
    by_cases hK : K = 0
    · subst hK
      have : tfNumRev w r = 0 := by unfold tfNumRev; simp
      simp [this]
    · have hnum : (tfNumRev w r).natDegree ≤ K - 1 := by
        unfold tfNumRev
        refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
        refine le_trans (natDegree_C_mul_le _ _) ?_
        rw [natDegree_prod _ _ (fun j _ => hlin_ne j)]
        simp [hlin_deg, card_erase_of_mem (mem_univ i)]
      have hCKX : (C κ * X : ℝ[X]).natDegree ≤ 1 :=
        le_trans (natDegree_C_mul_le κ X) (le_of_eq natDegree_X)
      calc (C κ * X * tfNumRev w r).natDegree
          ≤ (C κ * X).natDegree + (tfNumRev w r).natDegree := natDegree_mul_le
        _ ≤ 1 + (K - 1) := add_le_add hCKX hnum
        _ = K := by omega
  have hBdeg : (tfBottomRev a κ w r).natDegree = K + 1 := by
    unfold tfBottomRev
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hmain_deg
    · omega
  refine ⟨hBdeg, ?_⟩
  intro hB0
  rw [hB0, natDegree_zero] at hBdeg
  omega

/-- **Cayley–Hamilton rational generating-series lemma.** -/
theorem p1_cayley_hamilton_impulse_rational {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b' c' : Fin d → ℝ) (d0 : ℝ) (h : ℕ → ℝ)
    (_hh0 : h 0 = d0)
    (hht : ∀ t : ℕ, h (t + 1) = dotProduct c' ((A ^ t).mulVec b')) :
    ∃ P Q : ℝ[X], Q.eval 0 = 1 ∧ Q ≠ 0 ∧ Q.natDegree ≤ d ∧ P.natDegree ≤ d ∧
      PowerSeries.mk h * (Q : PowerSeries ℝ) = (P : PowerSeries ℝ) := by
  let χ : ℝ[X] := A.charpoly
  have hmon : χ.Monic := Matrix.charpoly_monic A
  have hdegχ : χ.natDegree = d := by
    show A.charpoly.natDegree = d
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcoeff_d : χ.coeff d = 1 := by
    rw [← hdegχ]
    exact hmon.leadingCoeff
  have hCH : Polynomial.aeval A χ = 0 := Matrix.aeval_self_charpoly A
  let Q : ℝ[X] := ∑ j ∈ range (d + 1), C (χ.coeff (d - j)) * X ^ j
  have hQ0 : Q.eval 0 = 1 := by
    have hcoeff0 : Q.coeff 0 = 1 := by
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [sum_eq_single 0]
      · simp [hcoeff_d]
      · intro j _ hj0; simp [Ne.symm hj0]
      · simp
    rw [← coeff_zero_eq_eval_zero, hcoeff0]
  have hQne : Q ≠ 0 := by intro h0; rw [h0, eval_zero] at hQ0; norm_num at hQ0
  have hQdeg : Q.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hvanish : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff (m + d) (PowerSeries.mk h * (Q : PowerSeries ℝ)) = 0 := by
    intro m hm
    rw [PowerSeries.coeff_mul]
    have hQcoeff : ∀ j : ℕ, PowerSeries.coeff j (Q : PowerSeries ℝ) =
        if j ≤ d then χ.coeff (d - j) else 0 := by
      intro j
      rw [Polynomial.coeff_coe]
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hjd : j ≤ d
      · rw [if_pos hjd, sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hjmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hjd)) hjmem
      · rw [if_neg hjd, sum_eq_zero]
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hne : j ≠ k := by omega
        simp [hne]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (PowerSeries.mk h) *
      PowerSeries.coeff j (Q : PowerSeries ℝ)) (m + d)]
    rw [← sum_range_reflect]
    have hsimp_idx : ∑ x ∈ range (m + d + 1),
        PowerSeries.coeff ((m + d).succ - 1 - x) (PowerSeries.mk h) *
          PowerSeries.coeff (m + d - ((m + d).succ - 1 - x)) (Q : PowerSeries ℝ) =
        ∑ x ∈ range (m + d + 1),
          PowerSeries.coeff (m + d - x) (PowerSeries.mk h) *
            PowerSeries.coeff x (Q : PowerSeries ℝ) := by
      refine sum_congr rfl (fun x hx => ?_)
      have hle : x ≤ m + d := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have e1 : (m + d).succ - 1 - x = m + d - x := by omega
      have e2 : m + d - (m + d - x) = x := by omega
      rw [e1, e2]
    rw [hsimp_idx]
    have hsplit : range (m + d + 1) = range (d + 1) ∪ Ico (d + 1) (m + d + 1) := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, sum_union (disjoint_iff_ne.mpr (fun x hx y hy => by
      have hx' := mem_range.mp hx; have hy' := (mem_Ico.mp hy).1; omega))]
    have htail0 : ∑ x ∈ Ico (d + 1) (m + d + 1),
        PowerSeries.coeff (m + d - x) (PowerSeries.mk h) *
          PowerSeries.coeff x (Q : PowerSeries ℝ) = 0 := by
      refine sum_eq_zero (fun x hx => ?_)
      have hxd : ¬ x ≤ d := by have := (mem_Ico.mp hx).1; omega
      rw [hQcoeff x, if_neg hxd, mul_zero]
    rw [htail0, add_zero]
    rw [← sum_range_reflect]
    have hrewrite : ∑ k ∈ range (d + 1),
        PowerSeries.coeff (m + d - (d + 1 - 1 - k)) (PowerSeries.mk h) *
          PowerSeries.coeff (d + 1 - 1 - k) (Q : PowerSeries ℝ) =
        ∑ k ∈ range (d + 1), χ.coeff k * dotProduct c' ((A ^ (m - 1 + k)).mulVec b') := by
      refine sum_congr rfl (fun k hk => ?_)
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have idx1 : d + 1 - 1 - k = d - k := by omega
      have idx2 : m + d - (d - k) = (m - 1 + k) + 1 := by omega
      rw [idx1, idx2, PowerSeries.coeff_mk, hht (m - 1 + k), hQcoeff (d - k), if_pos (by omega),
        show d - (d - k) = k by omega]
      ring
    rw [hrewrite]
    have hpoly : Polynomial.aeval A χ = ∑ k ∈ range (d + 1), χ.coeff k • A ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdegχ))]
    have hmat0 : ∑ k ∈ range (d + 1), χ.coeff k • (A ^ (m - 1) * A ^ k) = 0 := by
      calc ∑ k ∈ range (d + 1), χ.coeff k • (A ^ (m - 1) * A ^ k)
          = A ^ (m - 1) * ∑ k ∈ range (d + 1), χ.coeff k • A ^ k := by
            rw [Finset.mul_sum]
            refine sum_congr rfl (fun k _ => (Matrix.mul_smul (A ^ (m - 1)) (χ.coeff k) (A ^ k)).symm)
        _ = A ^ (m - 1) * 0 := by rw [← hpoly, hCH]
        _ = 0 := Matrix.mul_zero _
    have hvec0 : dotProduct c'
        ((∑ k ∈ range (d + 1), χ.coeff k • (A ^ (m - 1) * A ^ k)).mulVec b') = 0 := by
      rw [hmat0, Matrix.zero_mulVec, dotProduct_zero]
    rw [← hvec0]
    have hpow : ∀ k, A ^ (m - 1 + k) = A ^ (m - 1) * A ^ k := fun k => pow_add A (m - 1) k
    simp_rw [hpow]
    have hmv : (∑ k ∈ range (d + 1), χ.coeff k • (A ^ (m - 1) * A ^ k)).mulVec b' =
        ∑ k ∈ range (d + 1), χ.coeff k • ((A ^ (m - 1) * A ^ k).mulVec b') := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => by ring))
    rw [hmv]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ k ∈ range (d + 1), χ.coeff k * ∑ i : Fin d, c' i * ((A ^ (m - 1) * A ^ k).mulVec b') i
        = ∑ k ∈ range (d + 1), ∑ i : Fin d, c' i * (χ.coeff k * ((A ^ (m - 1) * A ^ k).mulVec b') i) :=
          sum_congr rfl (fun k _ => by rw [Finset.mul_sum]; exact sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin d, c' i * ∑ k ∈ range (d + 1), χ.coeff k * ((A ^ (m - 1) * A ^ k).mulVec b') i := by
          rw [Finset.sum_comm]
          exact sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  let P : ℝ[X] := ∑ n ∈ range (d + 1), C (PowerSeries.coeff n (PowerSeries.mk h * (Q : PowerSeries ℝ))) * X ^ n
  have hPdeg : P.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ (fun n hn => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (mem_range.mp hn)
  refine ⟨P, Q, hQ0, hQne, hQdeg, hPdeg, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hnd : n ≤ d
  · rw [sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hnmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hnd)) hnmem
  · have hm : 1 ≤ n - d ∧ (n - d) + d = n := ⟨by omega, by omega⟩
    rw [sum_eq_zero]
    · rw [← hm.2, hvanish (n - d) hm.1]
    · intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hne : n ≠ k := by omega
      simp [hne]

/-- **Theorem 3.2 (McMillan / Kalman minimal state-space dimension).** -/
theorem p1_kalman_mcmillan_minimal_dimension {K d : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ)
    (hκ : κ ≠ 0) (hrate0 : ∀ i, 0 < rate i) (hrate1 : ∀ i, rate i < 1)
    (hq : ∀ i, q i ≠ 0) (hinj : Function.Injective rate)
    (A : Matrix (Fin d) (Fin d) ℝ) (b' c' : Fin d → ℝ) (d0 : ℝ)
    (hh0 : actualCohortImpulse a κ q rate 0 = d0)
    (hht : ∀ t : ℕ, actualCohortImpulse a κ q rate (t + 1) = dotProduct c' ((A ^ t).mulVec b')) :
    K ≤ d ∧ (a ≠ 0 → K + 1 ≤ d) := by
  let w : Fin K → ℝ := fun i => q i * rate i
  let r : Fin K → ℝ := fun i => 1 - rate i
  have hw : ∀ i, w i ≠ 0 := fun i => mul_ne_zero (hq i) (hrate0 i).ne'
  have hr0 : ∀ i, r i ≠ 0 := fun i => sub_ne_zero.mpr (hrate1 i).ne'
  have hrinj : Function.Injective r := fun i j hij => hinj (by dsimp [r] at hij; linarith)
  have hcop : IsCoprime (tfBottomRev a κ w r) (tfTopRev κ r) :=
    p1_tfBottomRev_tfTopRev_isCoprime a κ w r hκ hrinj hr0 hw
  obtain ⟨hTop_deg, hTop_ne, hBot_fn⟩ := p1_tfRev_natDegrees a κ w r hκ hr0
  obtain ⟨P, Q, _, hQne, hQdeg, hPdeg, hPQ⟩ :=
    p1_cayley_hamilton_impulse_rational A b' c' d0 (actualCohortImpulse a κ q rate) hh0 hht
  have hgen := p1_impulse_generating a κ q rate
  have hps_eq : ((P * tfBottomRev a κ w r : ℝ[X]) : PowerSeries ℝ) =
      ((Q * tfTopRev κ r : ℝ[X]) : PowerSeries ℝ) := by
    calc ((P * tfBottomRev a κ w r : ℝ[X]) : PowerSeries ℝ)
        = (P : PowerSeries ℝ) * (tfBottomRev a κ w r : PowerSeries ℝ) := by push_cast; rfl
      _ = (PowerSeries.mk (actualCohortImpulse a κ q rate) * (Q : PowerSeries ℝ)) *
            (tfBottomRev a κ w r : PowerSeries ℝ) := by rw [← hPQ]
      _ = (Q : PowerSeries ℝ) *
            (PowerSeries.mk (actualCohortImpulse a κ q rate) * (tfBottomRev a κ w r : PowerSeries ℝ)) := by ring
      _ = (Q : PowerSeries ℝ) * (tfTopRev κ r : PowerSeries ℝ) := by rw [hgen]
      _ = ((Q * tfTopRev κ r : ℝ[X]) : PowerSeries ℝ) := by push_cast; rfl
  have hpoly_eq : P * tfBottomRev a κ w r = Q * tfTopRev κ r := by
    apply Polynomial.ext
    intro n
    have hcoeff := congrArg (PowerSeries.coeff n) hps_eq
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe] at hcoeff
    exact hcoeff
  have hdvdP : tfTopRev κ r ∣ P := by
    have hdvd_prod : tfTopRev κ r ∣ P * tfBottomRev a κ w r := ⟨Q, by rw [hpoly_eq]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdvd_prod
  have hPne : P ≠ 0 := by
    intro hP0
    rw [hP0, zero_mul] at hpoly_eq
    exact mul_ne_zero hQne hTop_ne hpoly_eq.symm
  have hKle : K ≤ d := by
    have := Polynomial.natDegree_le_of_dvd hdvdP hPne
    omega
  refine ⟨hKle, fun ha => ?_⟩
  obtain ⟨hBot_deg, _⟩ := hBot_fn ha
  have hdvdQ : tfBottomRev a κ w r ∣ Q := by
    have hdvd_prod : tfBottomRev a κ w r ∣ Q * tfTopRev κ r := ⟨P, by rw [← hpoly_eq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right hdvd_prod
  have := Polynomial.natDegree_le_of_dvd hdvdQ hQne
  omega

/-- Corollary for standard state-first realizations `h t = c'ᵀ Jᵗ b'`. -/
theorem p1_kalman_state_first_minimal_dimension {K d : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ)
    (ha : a ≠ 0) (hκ : κ ≠ 0) (hrate0 : ∀ i, 0 < rate i) (hrate1 : ∀ i, rate i < 1)
    (hq : ∀ i, q i ≠ 0) (hinj : Function.Injective rate)
    (J : Matrix (Fin d) (Fin d) ℝ) (b' c' : Fin d → ℝ)
    (hh : ∀ t : ℕ, actualCohortImpulse a κ q rate t = dotProduct c' ((J ^ t).mulVec b')) :
    K + 1 ≤ d := by
  have hht : ∀ t : ℕ, actualCohortImpulse a κ q rate (t + 1) =
      dotProduct c' ((J ^ t).mulVec (J.mulVec b')) := by
    intro t
    rw [hh (t + 1), pow_succ, Matrix.mulVec_mulVec]
  exact (p1_kalman_mcmillan_minimal_dimension a κ q rate hκ hrate0 hrate1 hq hinj
    J (J.mulVec b') c' (dotProduct c' b') (by rw [hh 0]; simp) hht).2 ha

/-! ## 3. Theorem 4.1(iii) & Uniform Theorem 4.1(iv) -/

/-- **Theorem 4.1(iii) (Stieltjes and merged-measure invariance in inventory equilibrium).** -/
theorem p1_inventory_stieltjes_invariance {K K' : ℕ}
    (A sF2 sX2 ab : ℝ) (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ)
    (hmw : ∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ)
    (κ D V : ℝ) (_hDr : ∀ i, D ≠ r i) (_hDr' : ∀ j, D ≠ r' j) :
    (∑ i, w i / (D - r i) = ∑ j, w' j / (D - r' j)) ∧
    ((D = 1 - κ * ∑ i, w i / (D - r i) ∧ κ * (D - ab) = A * V * D ∧ V = sF2 + κ ^ 2 * sX2 / D ^ 2) ↔
     (D = 1 - κ * ∑ j, w' j / (D - r' j) ∧ κ * (D - ab) = A * V * D ∧ V = sF2 + κ ^ 2 * sX2 / D ^ 2)) ∧
    (∀ m : ℕ, ∑ i, (w i * (D - ab) / (D - r i)) * r i ^ m =
      ∑ j, (w' j * (D - ab) / (D - r' j)) * r' j ^ m) := by
  have hS : ∑ i, w i / (D - r i) = ∑ j, w' j / (D - r' j) := by
    simpa [div_eq_mul_inv] using
      p1_weighted_sum_eq_of_mergedWeight_eq univ univ r w r' w' (fun ρ => (D - ρ)⁻¹) hmw
  refine ⟨hS, by rw [hS], fun m => ?_⟩
  have hrew1 : ∑ i, (w i * (D - ab) / (D - r i)) * r i ^ m =
      ∑ i, w i * ((D - ab) / (D - r i) * r i ^ m) :=
    sum_congr rfl (fun i _ => by ring)
  have hrew2 : ∑ j, (w' j * (D - ab) / (D - r' j)) * r' j ^ m =
      ∑ j, w' j * ((D - ab) / (D - r' j) * r' j ^ m) :=
    sum_congr rfl (fun j _ => by ring)
  rw [hrew1, hrew2]
  exact p1_weighted_sum_eq_of_mergedWeight_eq univ univ r w r' w'
    (fun ρ => (D - ab) / (D - ρ) * ρ ^ m) hmw

/-- Exact first derivative formula of `p1_kappaMinus`. -/
noncomputable def p1_kappaMinusDeriv (A sF sXi abar D : ℝ) : ℝ :=
  let s := Real.sqrt (p1_fragilityDisc A sF sXi abar D)
  (-(D - s) * ((D - abar) - s)) / (2 * A * sXi ^ 2 * s)

/-- Exact second derivative formula of `p1_kappaMinus`. -/
noncomputable def p1_kappaMinusSecondDeriv (A sF sXi abar D : ℝ) : ℝ :=
  let s := Real.sqrt (p1_fragilityDisc A sF sXi abar D)
  let c2 := 4 * A ^ 2 * sF ^ 2 * sXi ^ 2
  let u := D - abar
  (abar * c2 + (u - s) ^ 2 * (u + 2 * s)) / (2 * A * sXi ^ 2 * s ^ 3)

theorem p1_hasDerivAt_kappaMinus (A sF sXi abar D : ℝ)
    (hA : 0 < A) (hsXi : 0 < sXi) (hdisc : 0 < p1_fragilityDisc A sF sXi abar D) :
    HasDerivAt (p1_kappaMinus A sF sXi abar) (p1_kappaMinusDeriv A sF sXi abar D) D := by
  set s := Real.sqrt (p1_fragilityDisc A sF sXi abar D)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hden_ne : 2 * A * sXi ^ 2 ≠ 0 := by positivity
  have hd_disc : HasDerivAt (p1_fragilityDisc A sF sXi abar) (2 * (D - abar)) D := by
    unfold p1_fragilityDisc
    have h1 : HasDerivAt (fun x => (x - abar) ^ 2) ((2 : ℕ) * (D - abar) ^ (2 - 1) * 1) D :=
      ((hasDerivAt_id D).sub_const abar).pow 2
    exact (h1.sub_const (4 * A ^ 2 * sF ^ 2 * sXi ^ 2)).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (p1_fragilityDisc A sF sXi abar x))
      ((2 * (D - abar)) / (2 * s)) D := by
    simpa [s] using hd_disc.sqrt hdisc.ne'
  have hd_u_sub : HasDerivAt (fun x => (x - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar x))
      (1 - (2 * (D - abar)) / (2 * s)) D :=
    ((hasDerivAt_id D).sub_const abar).fun_sub hd_sqrt
  have hd_prod : HasDerivAt (fun x => x * ((x - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar x)))
      (1 * ((D - abar) - s) + D * (1 - (2 * (D - abar)) / (2 * s))) D :=
    (hasDerivAt_id D).fun_mul hd_u_sub
  have hd_div := hd_prod.div_const (2 * A * sXi ^ 2)
  refine hd_div.congr_deriv ?_
  unfold p1_kappaMinusDeriv
  dsimp only
  field_simp [hs_ne, hden_ne]
  ring

theorem p1_hasDerivAt_kappaMinusDeriv (A sF sXi abar D : ℝ)
    (hA : 0 < A) (hsXi : 0 < sXi) (hdisc : 0 < p1_fragilityDisc A sF sXi abar D) :
    HasDerivAt (p1_kappaMinusDeriv A sF sXi abar) (p1_kappaMinusSecondDeriv A sF sXi abar D) D := by
  set s := Real.sqrt (p1_fragilityDisc A sF sXi abar D) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = (D - abar) ^ 2 - 4 * A ^ 2 * sF ^ 2 * sXi ^ 2 :=
    Real.sq_sqrt hdisc.le
  have hden_ne : 2 * A * sXi ^ 2 ≠ 0 := by positivity
  have hd_disc : HasDerivAt (p1_fragilityDisc A sF sXi abar) (2 * (D - abar)) D := by
    unfold p1_fragilityDisc
    have h1 : HasDerivAt (fun x => (x - abar) ^ 2) ((2 : ℕ) * (D - abar) ^ (2 - 1) * 1) D :=
      ((hasDerivAt_id D).sub_const abar).pow 2
    exact (h1.sub_const (4 * A ^ 2 * sF ^ 2 * sXi ^ 2)).congr_deriv (by ring)
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (p1_fragilityDisc A sF sXi abar x))
      ((D - abar) / s) D := by
    have h := hd_disc.sqrt hdisc.ne'
    refine h.congr_deriv ?_
    change 2 * (D - abar) / (2 * s) = (D - abar) / s
    field_simp [hs_ne]
  have hd_f1 : HasDerivAt (fun x => -(x - Real.sqrt (p1_fragilityDisc A sF sXi abar x)))
      (-(1 - (D - abar) / s)) D :=
    ((hasDerivAt_id D).fun_sub hd_sqrt).fun_neg
  have hd_f2 : HasDerivAt (fun x => (x - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar x))
      (1 - (D - abar) / s) D :=
    ((hasDerivAt_id D).sub_const abar).fun_sub hd_sqrt
  have hd_num : HasDerivAt
      (fun x => -(x - Real.sqrt (p1_fragilityDisc A sF sXi abar x)) *
        ((x - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar x)))
      (-(1 - (D - abar) / s) * ((D - abar) - s) + -(D - s) * (1 - (D - abar) / s)) D :=
    hd_f1.fun_mul hd_f2
  have hd_den : HasDerivAt (fun x => 2 * A * sXi ^ 2 * Real.sqrt (p1_fragilityDisc A sF sXi abar x))
      (2 * A * sXi ^ 2 * ((D - abar) / s)) D :=
    hd_sqrt.const_mul (2 * A * sXi ^ 2)
  have hd_quot := hd_num.fun_div hd_den (mul_ne_zero hden_ne hs_ne)
  refine hd_quot.congr_deriv ?_
  unfold p1_kappaMinusSecondDeriv
  dsimp only
  rw [← hs_def]
  field_simp [hs_ne, hden_ne]
  ring_nf
  linear_combination (-abar) * hs_sq

/-- **Theorem 4.1(iv), Uniform Banach/C¹ Contraction Version.** -/
theorem p1_inventory_small_feedback_uniform
    (A sF sXi abar δ M0 M1 M2 ε : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (_hab0 : 0 ≤ abar)
    (hδ : 0 < δ) (hdom : abar + 2 * A * sF * sXi < 1 - δ)
    (hM0 : ∀ D ∈ Set.Icc (1 - δ) (1 + δ), |p1_kappaMinus A sF sXi abar D| ≤ M0)
    (hM1 : ∀ D ∈ Set.Icc (1 - δ) (1 + δ), |p1_kappaMinusDeriv A sF sXi abar D| ≤ M1)
    (hM2 : ∀ D ∈ Set.Icc (1 - δ) (1 + δ), |p1_kappaMinusSecondDeriv A sF sXi abar D| ≤ M2)
    (hM0pos : 0 < M0) (hM1nn : 0 ≤ M1) (_hM2nn : 0 ≤ M2)
    (_hε0 : 0 ≤ ε) (hε_map : M0 * ε ≤ δ) (hε_lip : (M0 + M1) * ε < 1)
    (SM SM' : ℝ → ℝ)
    (hSM_deriv : ∀ D ∈ Set.Icc (1 - δ) (1 + δ), HasDerivAt SM (SM' D) D)
    (hSM_norm : ∀ D ∈ Set.Icc (1 - δ) (1 + δ), |SM D| + |SM' D| ≤ ε) :
    let k0 := p1_kappaMinus A sF sXi abar 1
    let lam0 := p1_fragilityDisc A sF sXi abar 1
    ∃! Dstar : ℝ, Dstar ∈ Set.Icc (1 - δ) (1 + δ) ∧
      Dstar = 1 - p1_kappaMinus A sF sXi abar Dstar * SM Dstar ∧
      |Dstar - (1 - k0 * SM 1)| ≤ M0 * (M0 + M1) * ε ^ 2 ∧
      |p1_kappaMinus A sF sXi abar Dstar -
        (k0 + k0 ^ 2 * (abar + 2 * A * k0 * sXi ^ 2) / Real.sqrt lam0 * SM 1)| ≤
        (M1 * M0 * (M0 + M1) + M2 * M0 ^ 2 / 2) * ε ^ 2 := by
  intro k0 lam0
  set I := Set.Icc (1 - δ) (1 + δ)
  have h1mem : (1 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have h2pos : 0 < 2 * A * sF * sXi := by positivity
  have hdisc_I : ∀ D ∈ I, 0 < p1_fragilityDisc A sF sXi abar D := by
    intro D hD
    have hDgt : abar + 2 * A * sF * sXi < D := lt_of_lt_of_le hdom hD.1
    have habD : abar < D := by linarith
    exact (p1_fragility_discriminant_pos_iff A sF sXi abar D hA hsF hsXi habD).mpr hDgt
  let Φ : ℝ → ℝ := fun D => 1 - p1_kappaMinus A sF sXi abar D * SM D
  have hΦ_maps : ∀ D ∈ I, Φ D ∈ I := by
    intro D hD
    have hSM : |SM D| ≤ ε := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hSM_norm D hD)
    have hprod : |p1_kappaMinus A sF sXi abar D * SM D| ≤ δ := by
      rw [abs_mul]
      exact le_trans (mul_le_mul (hM0 D hD) hSM (abs_nonneg _) (le_of_lt hM0pos)) hε_map
    rw [abs_le] at hprod
    exact ⟨by dsimp [Φ]; linarith, by dsimp [Φ]; linarith⟩
  have hΦ_deriv : ∀ D ∈ I, HasDerivAt Φ
      (-(p1_kappaMinusDeriv A sF sXi abar D * SM D + p1_kappaMinus A sF sXi abar D * SM' D)) D := by
    intro D hD
    have hk := p1_hasDerivAt_kappaMinus A sF sXi abar D hA hsXi (hdisc_I D hD)
    exact ((hk.fun_mul (hSM_deriv D hD)).const_sub 1)
  have hΦ_lip_bound : ∀ D ∈ I,
      |-(p1_kappaMinusDeriv A sF sXi abar D * SM D + p1_kappaMinus A sF sXi abar D * SM' D)| ≤
        (M0 + M1) * ε := by
    intro D hD
    rw [abs_neg]
    calc |p1_kappaMinusDeriv A sF sXi abar D * SM D + p1_kappaMinus A sF sXi abar D * SM' D|
        ≤ |p1_kappaMinusDeriv A sF sXi abar D| * |SM D| +
            |p1_kappaMinus A sF sXi abar D| * |SM' D| := by
          simpa [abs_mul] using abs_add_le
            (p1_kappaMinusDeriv A sF sXi abar D * SM D)
            (p1_kappaMinus A sF sXi abar D * SM' D)
      _ ≤ M1 * |SM D| + M0 * |SM' D| :=
          add_le_add (mul_le_mul_of_nonneg_right (hM1 D hD) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hM0 D hD) (abs_nonneg _))
      _ ≤ (M0 + M1) * (|SM D| + |SM' D|) := by
          nlinarith [abs_nonneg (SM D), abs_nonneg (SM' D), hM0pos, hM1nn]
      _ ≤ (M0 + M1) * ε := mul_le_mul_of_nonneg_left (hSM_norm D hD) (by linarith)
  have hΦ_lip : ∀ x ∈ I, ∀ y ∈ I, |Φ x - Φ y| ≤ (M0 + M1) * ε * |x - y| := by
    intro x hx y hy
    have hconv : Convex ℝ I := convex_Icc (1 - δ) (1 + δ)
    have hbound := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hΦ_deriv z hz).hasDerivWithinAt)
      (fun z hz => by simpa [Real.norm_eq_abs] using hΦ_lip_bound z hz) hy hx
    simpa [Real.norm_eq_abs] using hbound
  let g : ℝ → ℝ := fun D => D - Φ D
  have hg_cont : ContinuousOn g I := by
    intro D hD
    exact ((continuousAt_id.sub (hΦ_deriv D hD).continuousAt).continuousWithinAt)
  have hg_left : g (1 - δ) ≤ 0 := by
    have := (hΦ_maps (1 - δ) ⟨le_rfl, by linarith⟩).1
    dsimp [g]; linarith
  have hg_right : 0 ≤ g (1 + δ) := by
    have := (hΦ_maps (1 + δ) ⟨by linarith, le_rfl⟩).2
    dsimp [g]; linarith
  rcases intermediate_value_Icc (by linarith : 1 - δ ≤ 1 + δ) hg_cont ⟨hg_left, hg_right⟩ with ⟨Dstar, hDmem, hg0⟩
  have hfp : Dstar = Φ Dstar := sub_eq_zero.mp hg0
  have hD_step1 : |Dstar - 1| ≤ M0 * ε := by
    have heq : Dstar - 1 = -(p1_kappaMinus A sF sXi abar Dstar * SM Dstar) := by
      have : Dstar = 1 - p1_kappaMinus A sF sXi abar Dstar * SM Dstar := hfp
      linarith
    rw [heq, abs_neg, abs_mul]
    exact mul_le_mul (hM0 Dstar hDmem)
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hSM_norm Dstar hDmem))
      (abs_nonneg _) (le_of_lt hM0pos)
  have hD_err : |Dstar - (1 - k0 * SM 1)| ≤ M0 * (M0 + M1) * ε ^ 2 := by
    have heq : Dstar - (1 - k0 * SM 1) = Φ Dstar - Φ 1 := by
      have : Dstar = Φ Dstar := hfp
      dsimp [Φ, k0] at this ⊢
      linarith
    rw [heq]
    calc |Φ Dstar - Φ 1| ≤ (M0 + M1) * ε * |Dstar - 1| := hΦ_lip Dstar hDmem 1 h1mem
      _ ≤ (M0 + M1) * ε * (M0 * ε) :=
          mul_le_mul_of_nonneg_left hD_step1 (by positivity)
      _ = M0 * (M0 + M1) * ε ^ 2 := by ring
  have hk_deriv_id : -p1_kappaMinusDeriv A sF sXi abar 1 * k0 =
      k0 ^ 2 * (abar + 2 * A * k0 * sXi ^ 2) / Real.sqrt lam0 := by
    set s1 := Real.sqrt lam0 with hs1_def
    have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (hdisc_I 1 h1mem)
    have hs1_ne : s1 ≠ 0 := hs1_pos.ne'
    have hden_ne : 2 * A * sXi ^ 2 ≠ 0 := by positivity
    have hk0_def : 2 * A * sXi ^ 2 * k0 = (1 - abar) - s1 := by
      dsimp [k0, p1_kappaMinus, s1, lam0]
      field_simp [hden_ne]
    have hk0_sub : 1 - abar - s1 = 2 * A * sXi ^ 2 * k0 := hk0_def.symm
    have h1ms1 : 1 - s1 = abar + 2 * A * k0 * sXi ^ 2 := by linarith [hk0_def]
    unfold p1_kappaMinusDeriv
    dsimp only
    rw [show p1_fragilityDisc A sF sXi abar 1 = lam0 from rfl, ← hs1_def, hk0_sub, h1ms1]
    field_simp [hs1_ne, hden_ne]
  have hk_taylor : |p1_kappaMinus A sF sXi abar Dstar - k0 -
      p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - 1)| ≤ M2 / 2 * (Dstar - 1) ^ 2 := by
    set d1 := p1_kappaMinusDeriv A sF sXi abar 1
    have hconv : Convex ℝ I := convex_Icc (1 - δ) (1 + δ)
    have hd1_lip : ∀ x ∈ I, |p1_kappaMinusDeriv A sF sXi abar x - d1| ≤ M2 * |x - 1| := by
      intro x hx
      have hb := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (p1_hasDerivAt_kappaMinusDeriv A sF sXi abar z hA hsXi (hdisc_I z hz)).hasDerivWithinAt)
        (fun z hz => by simpa [Real.norm_eq_abs] using hM2 z hz) h1mem hx
      simpa [Real.norm_eq_abs, d1] using hb
    let ψ : ℝ → ℝ := fun x => p1_kappaMinus A sF sXi abar x - k0 - d1 * (x - 1)
    have hψ1 : ψ 1 = 0 := by dsimp [ψ, k0]; ring
    have hψ_deriv : ∀ x ∈ I, HasDerivAt ψ (p1_kappaMinusDeriv A sF sXi abar x - d1) x := by
      intro x hx
      have hk := p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi (hdisc_I x hx)
      have hlin_d : HasDerivAt (fun z => d1 * (z - 1)) d1 x :=
        (((hasDerivAt_id' x).sub_const 1).const_mul d1).congr_deriv (by ring)
      exact (hk.sub_const k0).fun_sub hlin_d
    have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun z => M2 / 2 * (z - 1) ^ 2) (M2 * (x - 1)) x := by
      intro x
      exact ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (M2 / 2)).congr_deriv (by ring)
    rcases le_total 1 Dstar with hle | hge
    · have hsubI : Set.Icc 1 Dstar ⊆ I := Set.Icc_subset_Icc h1mem.1 hDmem.2
      have hup : ψ Dstar ≤ M2 / 2 * (Dstar - 1) ^ 2 := by
        let gu : ℝ → ℝ := fun x => M2 / 2 * (x - 1) ^ 2 - ψ x
        have hgu_d : ∀ x ∈ I, HasDerivAt gu (M2 * (x - 1) - (p1_kappaMinusDeriv A sF sXi abar x - d1)) x :=
          fun x hx => (hsq_deriv x).fun_sub (hψ_deriv x hx)
        have hgu_mono : MonotoneOn gu (Set.Icc 1 Dstar) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 1 Dstar)
          · exact fun x hx => (hgu_d x (hsubI hx)).continuousAt.continuousWithinAt
          · exact fun x hx => (hgu_d x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxI : x ∈ I := hsubI (interior_subset hx)
            rw [(hgu_d x hxI).deriv]
            have hlip := hd1_lip x hxI
            have hxge : 0 ≤ x - 1 := by have := (interior_subset hx).1; linarith
            rw [abs_of_nonneg hxge] at hlip
            linarith [(abs_le.mp hlip).2]
        have := hgu_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
        dsimp [gu] at this; linarith [hψ1]
      have hdn : -(M2 / 2 * (Dstar - 1) ^ 2) ≤ ψ Dstar := by
        let gd : ℝ → ℝ := fun x => M2 / 2 * (x - 1) ^ 2 + ψ x
        have hgd_d : ∀ x ∈ I, HasDerivAt gd (M2 * (x - 1) + (p1_kappaMinusDeriv A sF sXi abar x - d1)) x :=
          fun x hx => (hsq_deriv x).fun_add (hψ_deriv x hx)
        have hgd_mono : MonotoneOn gd (Set.Icc 1 Dstar) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 1 Dstar)
          · exact fun x hx => (hgd_d x (hsubI hx)).continuousAt.continuousWithinAt
          · exact fun x hx => (hgd_d x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxI : x ∈ I := hsubI (interior_subset hx)
            rw [(hgd_d x hxI).deriv]
            have hlip := hd1_lip x hxI
            have hxge : 0 ≤ x - 1 := by have := (interior_subset hx).1; linarith
            rw [abs_of_nonneg hxge] at hlip
            linarith [(abs_le.mp hlip).1]
        have := hgd_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
        dsimp [gd] at this; linarith [hψ1]
      exact abs_le.mpr ⟨hdn, hup⟩
    · have hsubI : Set.Icc Dstar 1 ⊆ I := Set.Icc_subset_Icc hDmem.1 h1mem.2
      have hup : ψ Dstar ≤ M2 / 2 * (Dstar - 1) ^ 2 := by
        let gu : ℝ → ℝ := fun x => ψ x - M2 / 2 * (x - 1) ^ 2
        have hgu_d : ∀ x ∈ I, HasDerivAt gu ((p1_kappaMinusDeriv A sF sXi abar x - d1) - M2 * (x - 1)) x :=
          fun x hx => (hψ_deriv x hx).fun_sub (hsq_deriv x)
        have hgu_mono : MonotoneOn gu (Set.Icc Dstar 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc Dstar 1)
          · exact fun x hx => (hgu_d x (hsubI hx)).continuousAt.continuousWithinAt
          · exact fun x hx => (hgu_d x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxI : x ∈ I := hsubI (interior_subset hx)
            rw [(hgu_d x hxI).deriv]
            have hlip := hd1_lip x hxI
            have hxle : x - 1 ≤ 0 := by have := (interior_subset hx).2; linarith
            rw [abs_of_nonpos hxle] at hlip
            linarith [(abs_le.mp hlip).1]
        have := hgu_mono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
        dsimp [gu] at this; linarith [hψ1]
      have hdn : -(M2 / 2 * (Dstar - 1) ^ 2) ≤ ψ Dstar := by
        let gd : ℝ → ℝ := fun x => -ψ x - M2 / 2 * (x - 1) ^ 2
        have hgd_d : ∀ x ∈ I, HasDerivAt gd (-(p1_kappaMinusDeriv A sF sXi abar x - d1) - M2 * (x - 1)) x :=
          fun x hx => ((hψ_deriv x hx).fun_neg).fun_sub (hsq_deriv x)
        have hgd_mono : MonotoneOn gd (Set.Icc Dstar 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc Dstar 1)
          · exact fun x hx => (hgd_d x (hsubI hx)).continuousAt.continuousWithinAt
          · exact fun x hx => (hgd_d x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt
          · intro x hx
            have hxI : x ∈ I := hsubI (interior_subset hx)
            rw [(hgd_d x hxI).deriv]
            have hlip := hd1_lip x hxI
            have hxle : x - 1 ≤ 0 := by have := (interior_subset hx).2; linarith
            rw [abs_of_nonpos hxle] at hlip
            linarith [(abs_le.mp hlip).2]
        have := hgd_mono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
        dsimp [gd] at this; linarith [hψ1]
      exact abs_le.mpr ⟨hdn, hup⟩
  have hk_err : |p1_kappaMinus A sF sXi abar Dstar -
      (k0 + k0 ^ 2 * (abar + 2 * A * k0 * sXi ^ 2) / Real.sqrt lam0 * SM 1)| ≤
      (M1 * M0 * (M0 + M1) + M2 * M0 ^ 2 / 2) * ε ^ 2 := by
    rw [← hk_deriv_id]
    have hsplit : p1_kappaMinus A sF sXi abar Dstar -
        (k0 + -p1_kappaMinusDeriv A sF sXi abar 1 * k0 * SM 1) =
        (p1_kappaMinus A sF sXi abar Dstar - k0 - p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - 1)) +
          p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - (1 - k0 * SM 1)) := by ring
    rw [hsplit]
    have hsq_le : (Dstar - 1) ^ 2 ≤ (M0 * ε) ^ 2 := by
      rw [← sq_abs (Dstar - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hD_step1 2
    calc |(p1_kappaMinus A sF sXi abar Dstar - k0 - p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - 1)) +
            p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - (1 - k0 * SM 1))|
        ≤ |p1_kappaMinus A sF sXi abar Dstar - k0 - p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - 1)| +
            |p1_kappaMinusDeriv A sF sXi abar 1| * |Dstar - (1 - k0 * SM 1)| := by
          simpa [abs_mul] using abs_add_le
            (p1_kappaMinus A sF sXi abar Dstar - k0 - p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - 1))
            (p1_kappaMinusDeriv A sF sXi abar 1 * (Dstar - (1 - k0 * SM 1)))
      _ ≤ M2 / 2 * (M0 * ε) ^ 2 + M1 * (M0 * (M0 + M1) * ε ^ 2) := by
          refine add_le_add (le_trans hk_taylor (mul_le_mul_of_nonneg_left hsq_le (by positivity))) ?_
          exact mul_le_mul (hM1 1 h1mem) hD_err (abs_nonneg _) hM1nn
      _ = (M1 * M0 * (M0 + M1) + M2 * M0 ^ 2 / 2) * ε ^ 2 := by ring
  refine ⟨Dstar, ⟨hDmem, hfp, hD_err, hk_err⟩, ?_⟩
  intro D2 ⟨hD2mem, hfp2, _, _⟩
  by_contra hne
  have hpos : 0 < |D2 - Dstar| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hfp2' : D2 = Φ D2 := hfp2
  have hcontr : |D2 - Dstar| ≤ (M0 + M1) * ε * |D2 - Dstar| := by
    have heq : D2 - Dstar = Φ D2 - Φ Dstar := by linarith [hfp2', hfp]
    calc |D2 - Dstar| = |Φ D2 - Φ Dstar| := congrArg abs heq
      _ ≤ (M0 + M1) * ε * |D2 - Dstar| := hΦ_lip D2 hD2mem Dstar hDmem
  have hlt : (M0 + M1) * ε * |D2 - Dstar| < 1 * |D2 - Dstar| :=
    mul_lt_mul_of_pos_right hε_lip hpos
  linarith

/-! ## 4. Theorem 4.4: Unconditional `F_{DD} > 0` for ALL `K ≥ 1` & Square-Root Fold Asymptotics -/

theorem p1_fragility_kappaMinus_deriv_signs (A sF sXi abar D : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar)
    (hD : abar + 2 * A * sF * sXi < D) :
    0 < p1_kappaMinus A sF sXi abar D ∧
    p1_kappaMinusDeriv A sF sXi abar D < 0 ∧
    0 < p1_kappaMinusSecondDeriv A sF sXi abar D := by
  have h2pos : 0 < 2 * A * sF * sXi := by positivity
  have habD : abar < D := by linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar D :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar D hA hsF hsXi habD).mpr hD
  have hkm_pos := (p1_fragility_quadratic_roots_ordered A sF sXi abar D hA hsF hsXi hab0 habD hdisc).1
  set s := Real.sqrt (p1_fragilityDisc A sF sXi abar D)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_lt_u : s < D - abar := by
    have hsq : s ^ 2 < (D - abar) ^ 2 := by
      rw [Real.sq_sqrt hdisc.le]
      unfold p1_fragilityDisc
      have h4pos : 0 < 4 * A ^ 2 * sF ^ 2 * sXi ^ 2 := by positivity
      linarith
    have hu_pos : 0 < D - abar := sub_pos.mpr habD
    nlinarith
  have hs_lt_D : s < D := by linarith
  refine ⟨hkm_pos, ?_, ?_⟩
  · unfold p1_kappaMinusDeriv
    dsimp only
    have hnum_neg : -(D - s) * ((D - abar) - s) < 0 := by
      have h1 : 0 < D - s := sub_pos.mpr hs_lt_D
      have h2 : 0 < (D - abar) - s := sub_pos.mpr hs_lt_u
      nlinarith
    have hden_pos : 0 < 2 * A * sXi ^ 2 * s := by positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  · unfold p1_kappaMinusSecondDeriv
    dsimp only
    have hu_sub_pos : 0 < (D - abar) - s := sub_pos.mpr hs_lt_u
    have hu2s_pos : 0 < (D - abar) + 2 * s := by linarith
    have hterm2 : 0 < ((D - abar) - s) ^ 2 * ((D - abar) + 2 * s) :=
      mul_pos (sq_pos_of_pos hu_sub_pos) hu2s_pos
    have hterm1 : 0 ≤ abar * (4 * A ^ 2 * sF ^ 2 * sXi ^ 2) := by positivity
    have hden_pos : 0 < 2 * A * sXi ^ 2 * s ^ 3 := by positivity
    exact div_pos (by linarith) hden_pos

/-- **Theorem 4.4(ii) (`F_{DD} > 0` proved unconditionally for EVERY `K ≥ 1`).** -/
theorem p1_fragility_FDD_pos_all_K {K : ℕ} (hK : 0 < K)
    (A sF sXi abar lam D : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hlam : 0 < lam)
    (hw : ∀ i, 0 < w i) (hDr : ∀ i, r i < D) (hDmin : abar + 2 * A * sF * sXi < D) :
    let SM := ∑ i, w i / (D - r i)
    let SM' := -∑ i, w i / (D - r i) ^ 2
    let SM'' := ∑ i, 2 * w i / (D - r i) ^ 3
    let FDD := lam * (p1_kappaMinusSecondDeriv A sF sXi abar D * SM +
      2 * p1_kappaMinusDeriv A sF sXi abar D * SM' +
      p1_kappaMinus A sF sXi abar D * SM'')
    HasDerivAt (fun x => (x - 1 + lam * p1_kappaMinus A sF sXi abar x * ∑ i, w i / (x - r i)))
      (1 + lam * (p1_kappaMinusDeriv A sF sXi abar D * SM + p1_kappaMinus A sF sXi abar D * SM')) D ∧
    HasDerivAt (fun x => 1 + lam * (p1_kappaMinusDeriv A sF sXi abar x * (∑ i, w i / (x - r i)) +
        p1_kappaMinus A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2))) FDD D ∧
    0 < FDD := by
  intro SM SM' SM'' FDD
  have h2pos : 0 < 2 * A * sF * sXi := by positivity
  have habD : abar < D := by linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar D :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar D hA hsF hsXi habD).mpr hDmin
  obtain ⟨hkm_pos, hkm1_neg, hkm2_pos⟩ :=
    p1_fragility_kappaMinus_deriv_signs A sF sXi abar D hA hsF hsXi hab0 hDmin
  have hd_km := p1_hasDerivAt_kappaMinus A sF sXi abar D hA hsXi hdisc
  have hd_km1 := p1_hasDerivAt_kappaMinusDeriv A sF sXi abar D hA hsXi hdisc
  have hd_SM : HasDerivAt (fun x => ∑ i, w i / (x - r i)) SM' D := by
    have hterm : ∀ i : Fin K, HasDerivAt (fun x => w i / (x - r i)) (-(w i / (D - r i) ^ 2)) D := by
      intro i
      have hne : D - r i ≠ 0 := (sub_pos.mpr (hDr i)).ne'
      have h := (((hasDerivAt_id D).sub_const (r i)).inv hne).const_mul (w i)
      have h' : HasDerivAt (fun x => w i / (x - r i)) (w i * (-1 / (D - r i) ^ 2)) D := by
        simpa [div_eq_mul_inv] using h
      exact h'.congr_deriv (by ring)
    have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)
    exact hs.congr_deriv (by simp [SM', sum_neg_distrib])
  have hd_SM' : HasDerivAt (fun x => -∑ i, w i / (x - r i) ^ 2) SM'' D := by
    have hterm : ∀ i : Fin K, HasDerivAt (fun x => w i / (x - r i) ^ 2) (-(2 * w i / (D - r i) ^ 3)) D := by
      intro i
      have hne : D - r i ≠ 0 := (sub_pos.mpr (hDr i)).ne'
      have hsq : HasDerivAt (fun x => (x - r i) ^ 2) (2 * (D - r i)) D :=
        (((hasDerivAt_id' D).sub_const (r i)).pow 2).congr_deriv (by ring)
      have h := (hsq.inv (pow_ne_zero 2 hne)).const_mul (w i)
      have h' : HasDerivAt (fun x => w i / (x - r i) ^ 2)
          (w i * (-(2 * (D - r i)) / ((D - r i) ^ 2) ^ 2)) D := by
        simpa [div_eq_mul_inv] using h
      exact h'.congr_deriv (by field_simp [hne])
    have hs := (HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)).fun_neg
    exact hs.congr_deriv (by simp [SM'', sum_neg_distrib])
  have hd_F1 : HasDerivAt (fun x => x - 1 + lam * p1_kappaMinus A sF sXi abar x * ∑ i, w i / (x - r i))
      (1 + lam * (p1_kappaMinusDeriv A sF sXi abar D * SM + p1_kappaMinus A sF sXi abar D * SM')) D := by
    have hprod := (hd_km.const_mul lam).fun_mul hd_SM
    have htot := ((hasDerivAt_id D).sub_const 1).fun_add hprod
    exact htot.congr_deriv (by dsimp [SM, SM']; ring)
  have hd_F2 : HasDerivAt (fun x => 1 + lam * (p1_kappaMinusDeriv A sF sXi abar x * (∑ i, w i / (x - r i)) +
        p1_kappaMinus A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2))) FDD D := by
    have hp1 := hd_km1.fun_mul hd_SM
    have hp2 := hd_km.fun_mul hd_SM'
    have htot := ((hp1.fun_add hp2).const_mul lam).const_add 1
    exact htot.congr_deriv (by dsimp [FDD, SM, SM', SM'']; ring)
  let i0 : Fin K := ⟨0, hK⟩
  have hSM_pos : 0 < SM := by
    refine sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hDr i))) ⟨i0, mem_univ i0⟩
  have hSM'_neg : SM' < 0 := by
    dsimp [SM']
    rw [neg_lt_zero]
    exact sum_pos (fun i _ => div_pos (hw i) (pow_pos (sub_pos.mpr (hDr i)) 2)) ⟨i0, mem_univ i0⟩
  have hSM''_pos : 0 < SM'' := by
    refine sum_pos (fun i _ => div_pos (by linarith [hw i]) (pow_pos (sub_pos.mpr (hDr i)) 3)) ⟨i0, mem_univ i0⟩
  have hFDD_pos : 0 < FDD := by
    dsimp [FDD]
    have t1 : 0 < p1_kappaMinusSecondDeriv A sF sXi abar D * SM := mul_pos hkm2_pos hSM_pos
    have t2 : 0 < 2 * p1_kappaMinusDeriv A sF sXi abar D * SM' := by nlinarith
    have t3 : 0 < p1_kappaMinus A sF sXi abar D * SM'' := mul_pos hkm_pos hSM''_pos
    exact mul_pos hlam (by linarith)
  exact ⟨hd_F1, hd_F2, hFDD_pos⟩

/-- **Theorem 4.4(ii)–(iii) (Square-root fold asymptotics and `(λ_crit - λ)^{-1/2}` sensitivity blow-up).** -/
theorem p1_fragility_sqrt_fold_asymptotics
    (D_crit lam_crit lam D g_min g_max m2 M2 : ℝ)
    (hg_pos : 0 < g_min) (hg_le : g_min ≤ g_max)
    (hm2 : 0 < m2) (hM2 : m2 ≤ M2)
    (hlam_lt : lam < lam_crit) (hD_gt : D_crit < D)
    (htaylor_lo : m2 / 2 * (D - D_crit) ^ 2 ≤ (lam_crit - lam) * g_max)
    (htaylor_hi : (lam_crit - lam) * g_min ≤ M2 / 2 * (D - D_crit) ^ 2)
    (FD D_deriv : ℝ) (hFD_pos : 0 < FD) (hFD_ub : FD ≤ M2 * (D - D_crit))
    (himp : FD * D_deriv + g_min ≤ 0) :
    Real.sqrt (2 * g_min / M2) * Real.sqrt (lam_crit - lam) ≤ D - D_crit ∧
    D - D_crit ≤ Real.sqrt (2 * g_max / m2) * Real.sqrt (lam_crit - lam) ∧
    g_min / (M2 * Real.sqrt (2 * g_max / m2)) / Real.sqrt (lam_crit - lam) ≤ -D_deriv := by
  have hdlam : 0 < lam_crit - lam := sub_pos.mpr hlam_lt
  have hdD : 0 < D - D_crit := sub_pos.mpr hD_gt
  have hM2_pos : 0 < M2 := lt_of_lt_of_le hm2 hM2
  have _hgmax_pos : 0 < g_max := lt_of_lt_of_le hg_pos hg_le
  have hsq_lo : (2 * g_min / M2) * (lam_crit - lam) ≤ (D - D_crit) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
    linarith [htaylor_hi]
  have hlo : Real.sqrt (2 * g_min / M2) * Real.sqrt (lam_crit - lam) ≤ D - D_crit := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hdD.le]
    exact Real.sqrt_le_sqrt hsq_lo
  have hsq_hi : (D - D_crit) ^ 2 ≤ (2 * g_max / m2) * (lam_crit - lam) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm2]
    linarith [htaylor_lo]
  have hhi : D - D_crit ≤ Real.sqrt (2 * g_max / m2) * Real.sqrt (lam_crit - lam) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hdD.le]
    exact Real.sqrt_le_sqrt hsq_hi
  refine ⟨hlo, hhi, ?_⟩
  have hderiv_ge : g_min / FD ≤ -D_deriv := by
    rw [div_le_iff₀ hFD_pos]
    linarith [himp]
  have hFD_le2 : FD ≤ M2 * (Real.sqrt (2 * g_max / m2) * Real.sqrt (lam_crit - lam)) :=
    le_trans hFD_ub (mul_le_mul_of_nonneg_left hhi hM2_pos.le)
  have hstep : g_min / (M2 * (Real.sqrt (2 * g_max / m2) * Real.sqrt (lam_crit - lam))) ≤ g_min / FD :=
    div_le_div_of_nonneg_left hg_pos.le hFD_pos hFD_le2
  have hrew : g_min / (M2 * Real.sqrt (2 * g_max / m2)) / Real.sqrt (lam_crit - lam) =
      g_min / (M2 * (Real.sqrt (2 * g_max / m2) * Real.sqrt (lam_crit - lam))) := by
    rw [div_div, mul_assoc]
  rw [hrew]
  exact le_trans hstep hderiv_ge

/-! ## 5. Theorem 4.5(ii)–(iv): Complete Equilibrium Identification & Minimax Closure -/

/-- **Theorem 4.5(ii) (Transmission zeros in inventory equilibrium).** -/
theorem p1_eqreduced_transmission_zeros {K : ℕ} (ab κ D : ℝ) (w r : Fin K → ℝ)
    (hab : 0 < ab) (hκ : 0 < κ) (hDab : ab < D) (hDr : ∀ i, r i < D)
    (hr : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, 0 < w i) :
    let as := ab / D
    let ks := κ / D
    let wt := fun i => w i * (D - ab) / (D - r i)
    (∀ z : ℂ, ((tfTop ks r).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = 0 ∨ ∃ i, z = (r i : ℂ)) ∧
    (∀ z : ℂ, ((tfTop ks r).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((tfBottom as ks wt r).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ z : ℂ, ((tfTop ks r).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < 1) := by
  have hDpos : 0 < D := lt_trans hab hDab
  have has_ne : ab / D ≠ 0 := (div_pos hab hDpos).ne'
  have hks_ne : κ / D ≠ 0 := (div_pos hκ hDpos).ne'
  have hwt_ne : ∀ i, w i * (D - ab) / (D - r i) ≠ 0 := fun i =>
    (div_pos (mul_pos (hw i) (sub_pos.mpr hDab)) (sub_pos.mpr (hDr i))).ne'
  exact p1_thm_minphase_zeros (ab / D) (κ / D) (fun i => w i * (D - ab) / (D - r i)) r
    has_ne hks_ne hr hr0 hr1 hwt_ne

lemma p1_mergedWeight_eq_scale {n : ℕ} (ab D : ℝ) (rv wv : Fin n → ℝ)
    (hDrv : ∀ i, rv i < D) (ρ : ℝ) :
    mergedWeight univ rv (fun i => wv i * (D - ab) / (D - rv i)) ρ =
      (if ρ < D then (D - ab) / (D - ρ) else 0) * mergedWeight univ rv wv ρ := by
  unfold mergedWeight
  by_cases hρ : ρ < D
  · rw [if_pos hρ, mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    dsimp only
    rw [(mem_filter.mp hi).2]
    ring
  · rw [if_neg hρ, zero_mul]
    refine sum_eq_zero (fun i hi => ?_)
    exfalso
    have heq := (mem_filter.mp hi).2
    have hlt := hDrv i
    rw [heq] at hlt
    exact hρ hlt

/-- **Theorem 4.5(iii) (Bijection `M ↔ M̃` and primitive recovery in inventory equilibrium).** -/
theorem p1_eqreduced_measure_bijection {K K' : ℕ} (ab κ D : ℝ)
    (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ)
    (hDpos : 0 < D) (hDab : ab < D) (_hab1 : ab / D < 1)
    (hDr : ∀ i, r i < D) (hDr' : ∀ j, r' j < D)
    (hDeq : D = 1 - κ * ∑ i, w i / (D - r i)) :
    let as := ab / D
    let ks := κ / D
    let wt := fun i => w i * (D - ab) / (D - r i)
    let wt' := fun j => w' j * (D - ab) / (D - r' j)
    ((∀ ρ : ℝ, mergedWeight univ r wt ρ = mergedWeight univ r' wt' ρ) ↔
     (∀ ρ : ℝ, mergedWeight univ r w ρ = mergedWeight univ r' w' ρ)) ∧
    (D = 1 - ks * (∑ i, wt i) / (1 - as) ∧
     ab = as * D ∧ κ = ks * D ∧
     ∀ i, w i = wt i * (D - r i) / (D - ab)) := by
  intro as ks wt wt'
  have hDne : D ≠ 0 := hDpos.ne'
  have hDab_ne : D - ab ≠ 0 := (sub_pos.mpr hDab).ne'
  refine ⟨?_, ?_⟩
  · constructor
    · intro htilde ρ
      by_cases hρ : ρ < D
      · have h1 := p1_mergedWeight_eq_scale ab D r w hDr ρ
        have h2 := p1_mergedWeight_eq_scale ab D r' w' hDr' ρ
        rw [if_pos hρ] at h1 h2
        have hfac_ne : (D - ab) / (D - ρ) ≠ 0 :=
          div_ne_zero hDab_ne (sub_pos.mpr hρ).ne'
        have heq : (D - ab) / (D - ρ) * mergedWeight univ r w ρ =
            (D - ab) / (D - ρ) * mergedWeight univ r' w' ρ := by
          calc (D - ab) / (D - ρ) * mergedWeight univ r w ρ = mergedWeight univ r wt ρ := h1.symm
            _ = mergedWeight univ r' wt' ρ := htilde ρ
            _ = (D - ab) / (D - ρ) * mergedWeight univ r' w' ρ := h2
        exact mul_left_cancel₀ hfac_ne heq
      · have z1 : mergedWeight univ r w ρ = 0 := by
          unfold mergedWeight
          refine sum_eq_zero (fun i hi => ?_)
          exfalso; exact hρ ((mem_filter.mp hi).2 ▸ hDr i)
        have z2 : mergedWeight univ r' w' ρ = 0 := by
          unfold mergedWeight
          refine sum_eq_zero (fun j hj => ?_)
          exfalso; exact hρ ((mem_filter.mp hj).2 ▸ hDr' j)
        rw [z1, z2]
    · intro hprim ρ
      rw [p1_mergedWeight_eq_scale ab D r w hDr ρ,
          p1_mergedWeight_eq_scale ab D r' w' hDr' ρ, hprim ρ]
  · refine ⟨?_, by dsimp [as]; field_simp [hDne], by dsimp [ks]; field_simp [hDne], fun i => ?_⟩
    · have hsum : ∑ i, wt i = (D - ab) * ∑ i, w i / (D - r i) := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by dsimp [wt]; ring)
      have h1mas : 1 - as = (D - ab) / D := by dsimp [as]; field_simp [hDne]
      rw [hsum, h1mas]
      dsimp [ks]
      have hterm : κ / D * ((D - ab) * ∑ i, w i / (D - r i)) / ((D - ab) / D) =
          κ * ∑ i, w i / (D - r i) := by
        field_simp [hDne, hDab_ne]
      rw [hterm, ← hDeq]
    · have hDr_ne : D - r i ≠ 0 := (sub_pos.mpr (hDr i)).ne'
      dsimp [wt]
      field_simp [hDab_ne, hDr_ne]

/-- **Theorem 4.5(iv) (Full equilibrium minimax lower bound beyond one realization).** -/
theorem p1_eqreduced_minimax_lower_bound_uniform
    (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    let D := 1 - ks * W / (1 - as)
    let ab := as * D
    let κ := ks * D
    let V := sF2 + ks ^ 2 * sX2
    let A := ks * D * (1 - as) / V
    let w := fun i => (qtilde i * rate i) * (D - (1 - rate i)) / (D - ab)
    let w' := fun i => (qtilde' i * rate' i) * (D - (1 - rate' i)) / (D - ab)
    0 < D ∧ (∀ i, 1 - rate i < D) ∧ (∀ i, 1 - rate' i < D) ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    D + κ * ∑ i, w i / (D - (1 - rate i)) = 1 ∧
    D + κ * ∑ i, w' i / (D - (1 - rate' i)) = 1 ∧
    κ * (D - ab) = A * V * D ∧
    (∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
      ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde rate))
          variance).real Ev ≤ α₀ →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde' rate'))
          variance).real Evᶜ ≤ β₀ →
        4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤
          N * (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2) * d ^ (2 * L + 1)) ^ 2) := by
  intro D ab κ V A w w'
  have h1as_pos : 0 < 1 - as := sub_pos.mpr has1
  have h1cd_pos : 0 < 1 - (c + d) := sub_pos.mpr hcd
  have hstab_raw : as + ks * (W / (1 - (c + d))) < 1 := by
    have hlt : |as| + |ks| * (W / (1 - (c + d))) < 1 := lt_of_le_of_lt hs hs1
    rw [abs_of_nonneg has0, abs_of_pos hks] at hlt
    exact hlt
  have hD_gt_cd : c + d < D := by
    dsimp [D]
    have h1 : ks * W / (1 - (c + d)) < 1 - as := by
      have heq : ks * (W / (1 - (c + d))) = ks * W / (1 - (c + d)) := (mul_div_assoc ks W _).symm
      linarith
    have h2 : ks * W < (1 - as) * (1 - (c + d)) := (div_lt_iff₀ h1cd_pos).mp h1
    have h3 : ks * W / (1 - as) < 1 - (c + d) := (div_lt_iff₀ h1as_pos).mpr (by linarith)
    linarith
  have hcd_pos : 0 < c + d := by linarith
  have hDpos : 0 < D := lt_trans hcd_pos hD_gt_cd
  have hDr : ∀ i, 1 - rate i < D := by
    intro i
    rw [hr i]
    have hgn : gridNode L (2 * (i : ℕ) + 1) ≤ 1 := (abs_le.mp (p1_gridNode_abs_le L _ (by omega))).2
    have : d * gridNode L (2 * (i : ℕ) + 1) ≤ d * 1 := mul_le_mul_of_nonneg_left hgn hd.le
    linarith
  have hDr' : ∀ i, 1 - rate' i < D := by
    intro i
    rw [hr' i]
    have hgn : gridNode L (2 * (i : ℕ)) ≤ 1 := (abs_le.mp (p1_gridNode_abs_le L _ (by omega))).2
    have : d * gridNode L (2 * (i : ℕ)) ≤ d * 1 := mul_le_mul_of_nonneg_left hgn hd.le
    linarith
  have hDab_pos : 0 < D - ab := by
    have : D - ab = D * (1 - as) := by dsimp [ab]; ring
    rw [this]; exact mul_pos hDpos h1as_pos
  obtain ⟨hmA, hmB⟩ := p1_gm_pair_mass L W
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    dsimp [w]
    rw [hq i]
    have hch : 0 < ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact div_pos (mul_pos (div_pos (mul_pos hW hch) (by positivity)) (sub_pos.mpr (hDr i))) hDab_pos
  have hw'_pos : ∀ i, 0 < w' i := by
    intro i
    dsimp [w']
    rw [hq' i]
    have hch : 0 < ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact div_pos (mul_pos (div_pos (mul_pos hW hch) (by positivity)) (sub_pos.mpr (hDr' i))) hDab_pos
  have hsum1 : ∑ i, qtilde i * rate i = W := by simp only [hq]; exact hmA
  have hsum2 : ∑ i, qtilde' i * rate' i = W := by simp only [hq']; exact hmB
  have hreal1 := p1_eq_realize_D as ks W D (fun i => qtilde i * rate i) (fun i => 1 - rate i)
    hsum1 h1as_pos.ne' hDpos.ne' rfl (fun i => (sub_pos.mpr (hDr i)).ne')
  have hreal2 := p1_eq_realize_D as ks W D (fun i => qtilde' i * rate' i) (fun i => 1 - rate' i)
    hsum2 h1as_pos.ne' hDpos.ne' rfl (fun i => (sub_pos.mpr (hDr' i)).ne')
  have hVne : V ≠ 0 := (by dsimp [V]; positivity : 0 < V).ne'
  have hdeal := p1_eq_realize_dealer as ks D V hVne
  refine ⟨hDpos, hDr, hDr', hw_pos, hw'_pos, hreal1, hreal2, hdeal, ?_⟩
  intro α₀ β₀ hab Ev hEv herr0 herr1
  exact p1_thm_kcohort_lower_bound_uniform L as ks c d W s N T qtilde rate qtilde' rate'
    variance hv hc hd.le hcd_pos hcd hW.le hs hs1 hr hr' hq hq' α₀ β₀ hab Ev hEv herr0 herr1

end CurrentMM
