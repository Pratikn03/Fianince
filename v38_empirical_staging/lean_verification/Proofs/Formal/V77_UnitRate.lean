import Proofs.Formal.V77_ConservationSample

/-!
# thm:unit_rate — the largest billing unit sets the exponent of the cost of composition

`K` is the printed `K'` (atoms per unit), `U` the printed `Ū`, `R` the printed `r̄`, `L = 2K`.

* Step 1: `del_rec`, `sizes_found`, `steps_enough`.
* Step 4: `good_matching` (Hall), `good_close`, `one_matching`.
* Step 5, every `K ≥ 1`: `moments_to_measure`, with `C' = 4KW + (1+4K)4^{2K-2}`.
* Lower bound, the pair: `pair_mass`, `kernel_lag`, `kernel_bound`, `pair_dist`.
* Steps 1–5 together: `sizes_to_loss`, `upper_finite` (finite sample), `upper_rate`
  (`C ε^{-(4K-2)} log²(1/ε)` records).
* Lower bound for adaptive designs: `mean_gap`, `path_bound`, `kl_bound`, `lower_rate`
  (`N ≥ c ε^{-(4K-2)}`).  `price_is_market` links the records of the upper bound to the market of
  the lower bound.

Differences from print.
* `N*(ε)` is not defined; the two bounds are separate theorems.  The upper bound is stated on a space
  with iid `N(0,σ²)` news, one for each record, the lower bound on the sequential law of the history.
* `upper_rate`: the estimator is a function of the data and the event `d ≤ ε` contains a measurable
  event of probability at least `3/4`; measurability of the estimator itself is not proved.
* `lower_rate`: records have exactly `T` dates (a shorter one can be padded); the estimator takes values
  in finite measures and its success events are measurable; private randomization is allowed.
* Step 5 bounds interpolants by Neville's recursion instead of Newton's divided differences, so the
  constant differs from the printed one.
* Lower bound: `E max_t x_t²` is bounded with `E Σ_t ε_t² ≤ Tσ²` instead of the printed
  `log(2T₀)`, and `KL ≥ log(4/3)` (Le Cam and Jensen, as in `V77_ConservationSample`) replaces
  Pinsker.  Both change constants only.
-/

open Finset

namespace V77Unit

/-! ## Step 1: sorted sizes by bisection -/

/-- One bisection of `[0,Z]` with threshold `E`; `R j θ` is the value read at step `j`, rate `θ`. -/
noncomputable def cut (Z E : ℝ) (R : ℕ → ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, Z)
  | j + 1 =>
    if E < R j (((cut Z E R j).1 + (cut Z E R j).2) / 2) then
      (((cut Z E R j).1 + (cut Z E R j).2) / 2, (cut Z E R j).2)
    else ((cut Z E R j).1, ((cut Z E R j).1 + (cut Z E R j).2) / 2)

/-- The rate asked at step `j`. -/
noncomputable def ask (Z E : ℝ) (R : ℕ → ℝ → ℝ) (j : ℕ) : ℝ :=
  ((cut Z E R j).1 + (cut Z E R j).2) / 2

/-- `δ_k` (`k` counted from `0`): the paper's `δ_1, δ_2, …` are `del 0, del 1, …`. -/
def del (e : ℝ) (k : ℕ) : ℝ := 2 ^ (k + 1) * e

/-- `E_k = e + Σ_{i<k} δ_i`. -/
def Ek (e : ℝ) (k : ℕ) : ℝ := e + ∑ i ∈ range k, del e i

/-- **Step 1, the recursion** `δ_k = e + E_k = 2e + Σ_{i<k} δ_i` has the solution `2^k e`. -/
theorem del_rec (e : ℝ) (k : ℕ) : del e k = e + Ek e k ∧
    del e k = 2 * e + ∑ i ∈ range k, del e i := by
  have h : ∀ k, del e k = 2 * e + ∑ i ∈ range k, del e i := fun k => by
    induction k with
    | zero => simp [del]
    | succ k ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]; unfold del; ring
  exact ⟨by rw [h k]; unfold Ek; ring, h k⟩

/-- Part of the flow already explained, and with it the next estimate.  `obs k j θ` is the reading of
the total flow at step `j` of the search for the `k`-th size. -/
noncomputable def expl (Z e : ℝ) (J : ℕ) (obs : ℕ → ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun θ => expl Z e J obs k θ +
      max (((cut Z (Ek e k) (fun j θ => obs k j θ - expl Z e J obs k θ) J).1 +
        ((cut Z (Ek e k) (fun j θ => obs k j θ - expl Z e J obs k θ) J).2 + 2 * Ek e k)) / 2 - θ) 0

/-- The residual reading `R̂`. -/
noncomputable def resid (Z e : ℝ) (J : ℕ) (obs : ℕ → ℕ → ℝ → ℝ) (k : ℕ) : ℕ → ℝ → ℝ :=
  fun j θ => obs k j θ - expl Z e J obs k θ

/-- The estimate `ẑ_k`: the midpoint of `[l, l' + 2E_k]`. -/
noncomputable def est (Z e : ℝ) (J : ℕ) (obs : ℕ → ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  ((cut Z (Ek e k) (resid Z e J obs k) J).1 +
    ((cut Z (Ek e k) (resid Z e J obs k) J).2 + 2 * Ek e k)) / 2

lemma expl_eq (Z e : ℝ) (J : ℕ) (obs : ℕ → ℕ → ℝ → ℝ) (k : ℕ) (θ : ℝ) :
    expl Z e J obs k θ = ∑ i ∈ range k, max (est Z e J obs i - θ) 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]; rfl

lemma pos_lip (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := abs_max_sub_max_le_abs a b 0

/-- Total flow at a common rate `θ` when the sizes are `z 0, …, z (U-1)`. -/
noncomputable def flow (U : ℕ) (z : ℕ → ℝ) (θ : ℝ) : ℝ := ∑ i ∈ range U, max (z i - θ) 0

/-- One search, given the residual reading is within `E` of the residual flow. -/
lemma cut_inv {U k : ℕ} (hk : k < U) {z : ℕ → ℝ} (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i) {Z E : ℝ}
    (h0 : 0 ≤ z k) (hZ : z k ≤ Z) (hE : 0 ≤ E) {R : ℕ → ℝ → ℝ} {J : ℕ}
    (hR : ∀ j < J, |R j (ask Z E R j) - ∑ i ∈ Ico k U, max (z i - ask Z E R j) 0| ≤ E) :
    ∀ j ≤ J, (cut Z E R j).2 - (cut Z E R j).1 = Z / 2 ^ j ∧ (cut Z E R j).1 ≤ z k ∧
      z k ≤ (cut Z E R j).2 + 2 * E := by
  intro j
  induction j with
  | zero => intro _; exact ⟨by simp [cut], h0, by simp only [cut]; linarith⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have ho := abs_le.1 (hR j (by omega))
    set θ := ask Z E R j with hθ
    have hc : cut Z E R (j + 1) = if E < R j θ then (θ, (cut Z E R j).2)
        else ((cut Z E R j).1, θ) := rfl
    have hhalf : Z / 2 ^ (j + 1) = Z / 2 ^ j / 2 := by rw [pow_succ]; field_simp
    have hθ' : θ = ((cut Z E R j).1 + (cut Z E R j).2) / 2 := rfl
    rw [hc, hhalf, ← h1]
    split_ifs with hlt
    · refine ⟨by simp only; linarith, ?_, h3⟩
      by_contra hcon
      push Not at hcon
      have : ∑ i ∈ Ico k U, max (z i - θ) 0 = 0 := by
        refine sum_eq_zero fun i hi => max_eq_right ?_
        rw [mem_Ico] at hi
        have := hz k i hi.1 hi.2
        simp only at hcon; linarith
      linarith [ho.2]
    · refine ⟨by simp only; linarith, h2, ?_⟩
      have h4 : max (z k - θ) 0 ≤ ∑ i ∈ Ico k U, max (z i - θ) 0 :=
        single_le_sum (f := fun i => max (z i - θ) 0) (fun _ _ => le_max_right _ _)
          (mem_Ico.2 ⟨le_rfl, hk⟩)
      have h5 := le_max_left (z k - θ) 0
      push Not at hlt
      simp only; linarith [ho.1]

/-- **Step 1.** `z 0 ≥ … ≥ z (U-1)` in `[0,Z]` are the sorted sizes in one direction.  If each of the
`U·J` readings that the search asks for is within `e` of the total flow at the rate asked, and
`Z/2^J ≤ 2e`, then the `k`-th size is found within `δ_k`, so every size within `2^U e`. -/
theorem sizes_found {U : ℕ} {z : ℕ → ℝ} (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i) {Z e : ℝ}
    (h0 : ∀ i < U, 0 ≤ z i) (hZ : ∀ i < U, z i ≤ Z) (he : 0 ≤ e) {J : ℕ}
    (hJ : Z / 2 ^ J ≤ 2 * e) {obs : ℕ → ℕ → ℝ → ℝ}
    (hobs : ∀ k < U, ∀ j < J, |obs k j (ask Z (Ek e k) (resid Z e J obs k) j) -
      flow U z (ask Z (Ek e k) (resid Z e J obs k) j)| ≤ e) :
    ∀ k < U, |est Z e J obs k - z k| ≤ del e k ∧ |est Z e J obs k - z k| ≤ 2 ^ U * e := by
  have main : ∀ k < U, |est Z e J obs k - z k| ≤ del e k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hdel : ∀ i, 0 ≤ del e i := fun i => by unfold del; positivity
      have hE : 0 ≤ Ek e k := add_nonneg he (sum_nonneg fun i _ => hdel i)
      have hR : ∀ j < J, |resid Z e J obs k j (ask Z (Ek e k) (resid Z e J obs k) j) -
          ∑ i ∈ Ico k U, max (z i - ask Z (Ek e k) (resid Z e J obs k) j) 0| ≤ Ek e k := by
        intro j hj
        have h1 := hobs k hk j hj
        set θ := ask Z (Ek e k) (resid Z e J obs k) j
        have h2 : flow U z θ = ∑ i ∈ range k, max (z i - θ) 0 +
            ∑ i ∈ Ico k U, max (z i - θ) 0 := (sum_range_add_sum_Ico _ hk.le).symm
        have h3 : |∑ i ∈ range k, max (z i - θ) 0 - expl Z e J obs k θ| ≤
            ∑ i ∈ range k, del e i := by
          rw [expl_eq, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          have hi := mem_range.1 hi
          refine (pos_lip _ _).trans (le_trans (le_of_eq ?_) (ih i hi (hi.trans hk)))
          rw [abs_sub_comm]; congr 1; ring
        have e1 : resid Z e J obs k j θ - ∑ i ∈ Ico k U, max (z i - θ) 0 =
            (obs k j θ - flow U z θ) + (∑ i ∈ range k, max (z i - θ) 0 - expl Z e J obs k θ) := by
          rw [h2]; unfold resid; ring
        rw [e1]
        exact (abs_add_le _ _).trans (add_le_add h1 h3)
      obtain ⟨a1, a2, a3⟩ := cut_inv hk hz (h0 k hk) (hZ k hk) hE hR J le_rfl
      rw [(del_rec e k).1]
      unfold est
      rw [abs_le]
      constructor <;> linarith
  intro k hk
  refine ⟨main k hk, (main k hk).trans ?_⟩
  unfold del
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) he

/-- The printed number of steps `J = ⌈log₂(Z/2e)⌉` is enough. -/
lemma steps_enough {Z e : ℝ} (hZ : 0 < Z) (he : 0 < e) :
    Z / 2 ^ ⌈Real.logb 2 (Z / (2 * e))⌉₊ ≤ 2 * e := by
  rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
  calc Z / (2 * e) = (2 : ℝ) ^ Real.logb 2 (Z / (2 * e)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (Z / (2 * e))⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

/-! ## Step 4: one matching for all directions -/

section Matching
variable {U L : ℕ} {S : Type*} [Fintype S]

/-- `(u,u')` is good if it is matched in at least `L` directions. -/
def Good (L : ℕ) (π : S → Equiv.Perm (Fin U)) (u u' : Fin U) : Prop :=
  L ≤ #{s | π s u = u'}

/-- The counting step: a set of `q` units with only `n < q` good partners limits the number of
directions. -/
lemma count_bound (hL : 1 ≤ L) (π : S → Equiv.Perm (Fin U)) (A N : Finset (Fin U))
    (hN : ∀ u ∈ A, ∀ u', Good L π u u' → u' ∈ N) :
    Fintype.card S * #A ≤ Fintype.card S * #N + #A * (U - #N) * (L - 1) := by
  classical
  have h1 : ∀ s, #A ≤ #N + #{u ∈ A | π s u ∉ N} := fun s => by
    have h2 : #{u ∈ A | π s u ∈ N} ≤ #N :=
      card_le_card_of_injOn (π s) (fun u hu => (mem_filter.1 hu).2) (π s).injective.injOn
    have h3 := card_filter_add_card_filter_not (s := A) (fun u => π s u ∈ N)
    omega
  have h2 : ∑ s : S, #{u ∈ A | π s u ∉ N} ≤ #A * (U - #N) * (L - 1) := by
    calc ∑ s : S, #{u ∈ A | π s u ∉ N}
        = ∑ s : S, ∑ u ∈ A, ∑ u' ∈ Nᶜ, if π s u = u' then 1 else 0 := by
          refine sum_congr rfl fun s _ => ?_
          rw [card_filter]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_ite_eq]; simp
      _ = ∑ u ∈ A, ∑ u' ∈ Nᶜ, #{s | π s u = u'} := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun u' _ => ?_
          rw [card_filter]
      _ ≤ ∑ u ∈ A, ∑ u' ∈ Nᶜ, (L - 1) := by
          refine sum_le_sum fun u hu => sum_le_sum fun u' hu' => ?_
          have : ¬ Good L π u u' := fun hg => (mem_compl.1 hu') (hN u hu u' hg)
          unfold Good at this; omega
      _ = _ := by simp [card_compl, mul_assoc]
  calc Fintype.card S * #A = ∑ _s : S, #A := by simp
    _ ≤ ∑ s : S, (#N + #{u ∈ A | π s u ∉ N}) := sum_le_sum fun s _ => h1 s
    _ ≤ _ := by rw [sum_add_distrib]; simp only [sum_const, card_univ, smul_eq_mul]; omega

/-- **Step 4, the matching.** With at least `⌊(L-1)(U+1)²/4⌋ + 1` directions, the good pairs contain a
perfect matching. -/
theorem good_matching (hL : 1 ≤ L) (hS : (L - 1) * (U + 1) ^ 2 / 4 + 1 ≤ Fintype.card S)
    (π : S → Equiv.Perm (Fin U)) : ∃ σ : Equiv.Perm (Fin U), ∀ u, Good L π u (σ u) := by
  classical
  have hall := (Fintype.all_card_le_filter_rel_iff_exists_injective (Good L π)).1 ?_
  · obtain ⟨f, hf, hg⟩ := hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), hg⟩
  intro A
  by_contra hcon
  push Not at hcon
  set N : Finset (Fin U) := {b | ∃ a ∈ A, Good L π a b} with hNd
  have h := count_bound hL π A N (fun u hu u' hg => by
    rw [hNd, mem_filter]; exact ⟨mem_univ _, u, hu, hg⟩)
  have hlt : #N < #A := by rw [hNd]; convert hcon
  have hA : #A ≤ U := by simpa using card_le_univ A
  obtain ⟨d, hd⟩ : ∃ d, #A = #N + (d + 1) := ⟨#A - #N - 1, by clear hcon h; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, U = #A + m := ⟨U - #A, by omega⟩
  have hs : (L - 1) * (U + 1) ^ 2 < 4 * Fintype.card S := by omega
  have e1 : U - #N = m + (d + 1) := by omega
  rw [e1] at h
  set q := #A
  set v := Fintype.card S
  set l := L - 1
  have h2 : v * (d + 1) ≤ q * (m + (d + 1)) * l := by rw [hd] at h ⊢; nlinarith
  have h3 : v * (d + 1) ≤ (q * (m + 1) * l) * (d + 1) := by
    refine h2.trans ?_
    have : m + (d + 1) ≤ (m + 1) * (d + 1) := by nlinarith
    calc q * (m + (d + 1)) * l ≤ q * ((m + 1) * (d + 1)) * l := by gcongr
      _ = _ := by ring
  have h4 : v ≤ q * (m + 1) * l := Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos d)
  have h5 : 4 * (q * (m + 1)) ≤ (U + 1) ^ 2 := by
    rw [hm]; zify; nlinarith [sq_nonneg ((q : ℤ) - (m + 1))]
  have h6 : 4 * v ≤ l * (U + 1) ^ 2 := by
    calc 4 * v ≤ 4 * (q * (m + 1) * l) := by omega
      _ = 4 * (q * (m + 1)) * l := by ring
      _ ≤ (U + 1) ^ 2 * l := by gcongr
      _ = _ := by ring
  omega

/-- `ℓ^∞` operator norm of a square matrix: the largest absolute row sum. -/
noncomputable def opInf (A : Matrix (Fin L) (Fin L) ℝ) : ℝ := ⨆ i, ∑ j, |A i j|

/-- `C_V`: the largest `ℓ^∞` operator norm of the inverse of an `L × L` matrix whose rows are `L`
different vectors `v_s = (1, t_s, …, t_s^{L-1})`. -/
noncomputable def CV (L : ℕ) (t : S → ℝ) : ℝ :=
  ⨆ e : Fin L ↪ S, opInf (Matrix.vandermonde fun i => t (e i))⁻¹

lemma opInf_bound (A : Matrix (Fin L) (Fin L) ℝ) (y : Fin L → ℝ) {η : ℝ} (hy : ∀ j, |y j| ≤ η)
    (i : Fin L) : |A.mulVec y i| ≤ opInf A * η := by
  have h1 : ∑ j, |A i j| ≤ opInf A :=
    le_ciSup (f := fun i => ∑ j, |A i j|) (Set.finite_range _).bddAbove i
  have hη : 0 ≤ η := (abs_nonneg _).trans (hy i)
  calc |A.mulVec y i| ≤ ∑ j, |A i j * y j| :=
        abs_sum_le_sum_abs (fun j => A i j * y j) univ
    _ ≤ ∑ j, |A i j| * η := sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hy j
    _ = (∑ j, |A i j|) * η := (sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

omit [Fintype S] in
lemma CV_nonneg (L : ℕ) (t : S → ℝ) : 0 ≤ CV L t :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => sum_nonneg fun _ _ => abs_nonneg _

/-- **Step 4, a good pair is close.** If `⟨v_s, a⟩` is at most `η` in absolute value for at least `L`
directions `s` with distinct nodes `t_s`, every coordinate of `a` is at most `C_V η`. -/
theorem good_close {t : S → ℝ} (ht : Function.Injective t) {a : Fin L → ℝ} {η : ℝ} (G : Finset S)
    (hG : L ≤ #G) (h : ∀ s ∈ G, |∑ j : Fin L, t s ^ (j : ℕ) * a j| ≤ η) (i : Fin L) :
    |a i| ≤ CV L t * η := by
  classical
  obtain ⟨G', hG', hc⟩ := exists_subset_card_eq hG
  let e : Fin L ↪ S := (G'.equivFinOfCardEq hc).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : ∀ j, e j ∈ G := fun j => hG' ((G'.equivFinOfCardEq hc).symm j).2
  set V := Matrix.vandermonde fun i => t (e i) with hV
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, Matrix.det_vandermonde_ne_zero_iff]
    exact ht.comp e.injective
  have hy : ∀ j, |V.mulVec a j| ≤ η := fun j => by
    simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using h (e j) (he j)
  have hinv : V⁻¹.mulVec (V.mulVec a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h1 := opInf_bound V⁻¹ _ hy i
  rw [hinv] at h1
  have h2 : opInf V⁻¹ ≤ CV L t :=
    le_ciSup (f := fun e : Fin L ↪ S => opInf (Matrix.vandermonde fun i => t (e i))⁻¹)
      (Set.finite_range _).bddAbove e
  exact h1.trans (mul_le_mul_of_nonneg_right h2 ((abs_nonneg _).trans (hy i)))

/-- The entries of `x` in increasing order. -/
noncomputable def sorted (x : Fin U → ℝ) : Fin U → ℝ := x ∘ Tuple.sort x

/-- **Step 4.** `a u`, `b u ∈ ℝ^L` are the scaled moment vectors of two populations.  If in each of at
least `⌊(L-1)(U+1)²/4⌋ + 1` directions with distinct nodes the sorted projections agree within `η`,
one permutation matches all units within `C_V η` in every coordinate. -/
theorem one_matching (hL : 1 ≤ L) (hS : (L - 1) * (U + 1) ^ 2 / 4 + 1 ≤ Fintype.card S)
    {t : S → ℝ} (ht : Function.Injective t) {a b : Fin U → Fin L → ℝ} {η : ℝ}
    (h : ∀ s i, |sorted (fun u => ∑ j : Fin L, t s ^ (j : ℕ) * a u j) i -
      sorted (fun u => ∑ j : Fin L, t s ^ (j : ℕ) * b u j) i| ≤ η) :
    ∃ σ : Equiv.Perm (Fin U), ∀ u j, |a u j - b (σ u) j| ≤ CV L t * η := by
  classical
  let π : S → Equiv.Perm (Fin U) := fun s =>
    (Tuple.sort fun u => ∑ j : Fin L, t s ^ (j : ℕ) * a u j).symm.trans
      (Tuple.sort fun u => ∑ j : Fin L, t s ^ (j : ℕ) * b u j)
  obtain ⟨σ, hσ⟩ := good_matching hL hS π
  refine ⟨σ, fun u j => good_close (a := fun j => a u j - b (σ u) j) ht _ (hσ u) ?_ j⟩
  intro s hs
  have hs := (mem_filter.1 hs).2
  have h1 := h s ((Tuple.sort fun u => ∑ j : Fin L, t s ^ (j : ℕ) * a u j).symm u)
  simp only [sorted, Function.comp_apply, Equiv.apply_symm_apply] at h1
  have h2 : Tuple.sort (fun u => ∑ j : Fin L, t s ^ (j : ℕ) * b u j)
      ((Tuple.sort fun u => ∑ j : Fin L, t s ^ (j : ℕ) * a u j).symm u) = σ u := hs
  rw [h2] at h1
  simpa [mul_sub, sum_sub_distrib] using h1

end Matching

/-! ## The distance and discrete measures -/

section Dist
open MeasureTheory

/-- Test functions of the bounded-Lipschitz distance. -/
def Adm (f : ℝ → ℝ) : Prop := (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x - f y| ≤ |x - y|

/-- `ρ(μ,ν) = sup {∫ f d(μ-ν) : |f| ≤ 1, Lip f ≤ 1}`. -/
noncomputable def rho (μ ν : Measure ℝ) : ℝ :=
  sSup {v | ∃ f, Adm f ∧ v = ∫ x, f x ∂μ - ∫ x, f x ∂ν}

/-- `Σ_i w_i δ_{r_i}`. -/
noncomputable def atoms {K : ℕ} (r w : Fin K → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (r i)

/-- Positive measures on `[0,R]` with at most `K` atoms and mass at most `W`. -/
def Cls (K : ℕ) (W R : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ r w : Fin K → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ R) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ W ∧ μ = atoms r w

lemma integral_atoms {K : ℕ} {r w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ x, f x ∂(atoms r w) = ∑ i, w i * f (r i) := by
  unfold atoms
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

lemma rho_bdd {K K' : ℕ} {W W' R R' : ℝ} {μ ν : Measure ℝ} (hμ : Cls K W R μ) (hν : Cls K' W' R' ν) :
    BddAbove {v | ∃ f, Adm f ∧ v = ∫ x, f x ∂μ - ∫ x, f x ∂ν} := by
  obtain ⟨r, w, -, hw, hW, rfl⟩ := hμ
  obtain ⟨r', w', -, hw', hW', rfl⟩ := hν
  refine ⟨W + W', ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [integral_atoms hw, integral_atoms hw']
  have h1 : ∑ i, w i * f (r i) ≤ ∑ i, w i := sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hw i) (abs_le.1 (hf.1 _)).2
  have h2 : -∑ i, w' i ≤ ∑ i, w' i * f (r' i) := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i _ => by nlinarith [hw' i, (abs_le.1 (hf.1 (r' i))).1]
  linarith

lemma le_rho {K K' : ℕ} {W W' R R' : ℝ} {μ ν : Measure ℝ} (hμ : Cls K W R μ) (hν : Cls K' W' R' ν)
    {f : ℝ → ℝ} (hf : Adm f) : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ rho μ ν :=
  le_csSup (rho_bdd hμ hν) ⟨f, hf, rfl⟩

lemma rho_le {μ ν : Measure ℝ} {B : ℝ} (h : ∀ f, Adm f → ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ B) :
    rho μ ν ≤ B :=
  csSup_le ⟨_, fun _ => 0, ⟨by simp, by simp⟩, rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

/-! ## The hard pair of the lower bound -/

/-- `M₁`: the positive part of `ν = W 2^{-(p-1)} Σ_i (-1)^{p-i} C(p,i) δ_{ih}`, `p = 2K-1`. -/
noncomputable def M1 (K : ℕ) (W h : ℝ) : Measure ℝ :=
  atoms (fun a : Fin K => (2 * (a : ℕ) + 1 : ℕ) * h)
    (fun a : Fin K => W / 2 ^ (2 * K - 2) * ((2 * K - 1).choose (2 * (a : ℕ) + 1) : ℝ))

/-- `M₀`: the negative part. -/
noncomputable def M0 (K : ℕ) (W h : ℝ) : Measure ℝ :=
  atoms (fun a : Fin K => (2 * (a : ℕ) : ℕ) * h)
    (fun a : Fin K => W / 2 ^ (2 * K - 2) * ((2 * K - 1).choose (2 * (a : ℕ)) : ℝ))

lemma sum_pairs (F : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range (2 * K), F i = ∑ a : Fin K, F (2 * (a : ℕ)) + ∑ a : Fin K, F (2 * (a : ℕ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => F (2 * a)), Fin.sum_univ_eq_sum_range (fun a => F (2 * a + 1))]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]; ring

lemma masses {K : ℕ} (hK : 1 ≤ K) :
    ∑ a : Fin K, ((2 * K - 1).choose (2 * (a : ℕ) + 1) : ℝ) = 2 ^ (2 * K - 2) ∧
      ∑ a : Fin K, ((2 * K - 1).choose (2 * (a : ℕ)) : ℝ) = 2 ^ (2 * K - 2) := by
  have hr : 2 * K - 1 + 1 = 2 * K := by omega
  have h1 : ∑ i ∈ range (2 * K), ((2 * K - 1).choose i : ℝ) = 2 ^ (2 * K - 1) := by
    have := Nat.sum_range_choose (2 * K - 1); rw [hr] at this; exact_mod_cast this
  have h2 : ∑ i ∈ range (2 * K), (-1 : ℝ) ^ i * ((2 * K - 1).choose i : ℝ) = 0 := by
    have := Int.alternating_sum_range_choose_of_ne (n := 2 * K - 1) (by omega)
    rw [hr] at this; exact_mod_cast this
  rw [sum_pairs] at h1 h2
  have ee : ∀ a : ℕ, (-1 : ℝ) ^ (2 * a) = 1 := fun a => by rw [pow_mul, neg_one_sq, one_pow]
  have eo : ∀ a : ℕ, (-1 : ℝ) ^ (2 * a + 1) = -1 := fun a => by rw [pow_succ, ee, one_mul]
  simp only [ee, eo, one_mul, neg_mul, sum_neg_distrib] at h2
  have h3 : (2 : ℝ) ^ (2 * K - 1) = 2 * 2 ^ (2 * K - 2) := by
    rw [← pow_succ']; congr 1; omega
  constructor <;> linarith

lemma M1_cls {K : ℕ} (hK : 1 ≤ K) {W h R : ℝ} (hW : 0 ≤ W) (hh : 0 ≤ h)
    (hR : (2 * K - 1 : ℕ) * h ≤ R) : Cls K W R (M1 K W h) := by
  refine ⟨_, _, fun a => ⟨by positivity, le_trans ?_ hR⟩, fun a => by positivity, ?_, rfl⟩
  · gcongr; have := a.2; omega
  · rw [← mul_sum, (masses hK).1, div_mul_cancel₀ _ (by positivity)]

lemma M0_cls {K : ℕ} (hK : 1 ≤ K) {W h R : ℝ} (hW : 0 ≤ W) (hh : 0 ≤ h)
    (hR : (2 * K - 1 : ℕ) * h ≤ R) : Cls K W R (M0 K W h) := by
  refine ⟨_, _, fun a => ⟨by positivity, le_trans ?_ hR⟩, fun a => by positivity, ?_, rfl⟩
  · gcongr; have := a.2; omega
  · rw [← mul_sum, (masses hK).2, div_mul_cancel₀ _ (by positivity)]

/-- Both have mass `W`. -/
theorem pair_mass {K : ℕ} (hK : 1 ≤ K) {W h : ℝ} (hW : 0 ≤ W) :
    ∫ _x, (1 : ℝ) ∂(M1 K W h) = W ∧ ∫ _x, (1 : ℝ) ∂(M0 K W h) = W := by
  constructor
  · rw [M1, integral_atoms fun _ => by positivity]
    simp only [mul_one]; rw [← mul_sum, (masses hK).1, div_mul_cancel₀ _ (by positivity)]
  · rw [M0, integral_atoms fun _ => by positivity]
    simp only [mul_one]; rw [← mul_sum, (masses hK).2, div_mul_cancel₀ _ (by positivity)]

/-- `ν` is a multiple of the `p`-th forward difference at `0`, `p = 2K-1`. -/
lemma pair_diff {K : ℕ} (hK : 1 ≤ K) {W h : ℝ} (hW : 0 ≤ W) (f : ℝ → ℝ) :
    ∫ x, f x ∂(M1 K W h) - ∫ x, f x ∂(M0 K W h) =
      W / 2 ^ (2 * K - 2) * (fwdDiff h)^[2 * K - 1] f 0 := by
  rw [M1, M0, integral_atoms fun _ => by positivity, integral_atoms fun _ => by positivity,
    fwdDiff_iter_eq_sum_shift, show 2 * K - 1 + 1 = 2 * K by omega, sum_pairs]
  have e1 : ∀ a : Fin K, (((-1 : ℤ) ^ (2 * K - 1 - 2 * (a : ℕ)) * ((2 * K - 1).choose (2 * (a : ℕ)) : ℤ)) •
      f (0 + (2 * (a : ℕ)) • h) : ℝ) = -(((2 * K - 1).choose (2 * (a : ℕ)) : ℝ) * f ((2 * (a : ℕ) : ℕ) * h)) := by
    intro a
    have ho : Odd (2 * K - 1 - 2 * (a : ℕ)) := ⟨K - 1 - a, by have := a.2; omega⟩
    rw [ho.neg_one_pow, zero_add, nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  have e2 : ∀ a : Fin K, (((-1 : ℤ) ^ (2 * K - 1 - (2 * (a : ℕ) + 1)) *
      ((2 * K - 1).choose (2 * (a : ℕ) + 1) : ℤ)) • f (0 + (2 * (a : ℕ) + 1) • h) : ℝ) =
      ((2 * K - 1).choose (2 * (a : ℕ) + 1) : ℝ) * f ((2 * (a : ℕ) + 1 : ℕ) * h) := by
    intro a
    have ho : Even (2 * K - 1 - (2 * (a : ℕ) + 1)) := ⟨K - 1 - a, by have := a.2; omega⟩
    rw [ho.neg_one_pow, zero_add, nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  simp only [e1, e2, sum_neg_distrib, mul_assoc]
  rw [← mul_sum, ← mul_sum]; ring

lemma fwd_deriv (h : ℝ) (p : ℕ) : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) →
    ∀ x, HasDerivAt ((fwdDiff h)^[p] f) ((fwdDiff h)^[p] f' x) x := by
  induction p with
  | zero => intro f f' hf x; exact hf x
  | succ p ih =>
    intro f f' hf x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih (fun y => ?_) x
    exact ((hf (y + h)).comp_add_const y h).sub (hf y)

/-- A `p`-th difference with step `h` is at most `h^p` times the largest `p`-th derivative.
`F m` is the `m`-th derivative. -/
lemma fwd_bound {F : ℕ → ℝ → ℝ} (hF : ∀ m x, HasDerivAt (F m) (F (m + 1) x) x) {h R B : ℝ}
    (hh : 0 ≤ h) : ∀ (p m : ℕ) (x : ℝ), 0 ≤ x → x + p * h ≤ R →
      (∀ y, 0 ≤ y → y ≤ R → |F (m + p) y| ≤ B) → |(fwdDiff h)^[p] (F m) x| ≤ h ^ p * B := by
  intro p
  induction p with
  | zero => intro m x hx hxR hB; simpa using hB x hx (by simpa using hxR)
  | succ p ih =>
    intro m x hx hxR hB
    rw [Function.iterate_succ_apply']
    show |(fwdDiff h)^[p] (F m) (x + h) - (fwdDiff h)^[p] (F m) x| ≤ _
    have hd : ∀ y, HasDerivAt ((fwdDiff h)^[p] (F m)) ((fwdDiff h)^[p] (F (m + 1)) y) y :=
      fwd_deriv h p (hF m)
    push_cast at hxR
    have := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := (fwdDiff h)^[p] (F m)) (f' := (fwdDiff h)^[p] (F (m + 1))) (C := h ^ p * B)
      (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => ?_) (Set.left_mem_Icc.2 (by linarith))
      (Set.right_mem_Icc.2 (by linarith))
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at this
      rw [pow_succ]; linarith
    · refine ih (m + 1) y (hx.trans hy.1) (by linarith [hy.2]) fun u h1 h2 => ?_
      rw [show m + 1 + p = m + (p + 1) by ring]; exact hB u h1 h2

/-- The kernel gap at lag `j`: `|Δk_j| ≤ W 2^{-(p-1)} h^p · j!/(j-p)! · r̄^{j-p}`; it is `0` for
`j < p`. -/
theorem kernel_lag {K : ℕ} (hK : 1 ≤ K) {W h R : ℝ} (hW : 0 ≤ W) (hh : 0 ≤ h)
    (hR : (2 * K - 1 : ℕ) * h ≤ R) (j : ℕ) :
    |∫ r, r ^ j ∂(M1 K W h) - ∫ r, r ^ j ∂(M0 K W h)| ≤ W / 2 ^ (2 * K - 2) * (h ^ (2 * K - 1) *
      ((j.descFactorial (2 * K - 1) : ℝ) * R ^ (j - (2 * K - 1)))) := by
  rw [pair_diff hK hW, abs_mul, abs_of_nonneg (by positivity : 0 ≤ W / 2 ^ (2 * K - 2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hF : ∀ m x, HasDerivAt (fun x : ℝ => (j.descFactorial m : ℝ) * x ^ (j - m))
      ((j.descFactorial (m + 1) : ℝ) * x ^ (j - (m + 1))) x := fun m x => by
    refine ((hasDerivAt_pow (j - m) x).const_mul (j.descFactorial m : ℝ)).congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.sub_sub]; push_cast; ring
  have := fwd_bound (F := fun m x => (j.descFactorial m : ℝ) * x ^ (j - m)) hF (h := h) (R := R)
    (B := (j.descFactorial (2 * K - 1) : ℝ) * R ^ (j - (2 * K - 1))) hh (2 * K - 1) 0 0 le_rfl
    (by simpa using hR) (fun y h1 h2 => by
      rw [zero_add, abs_of_nonneg (by positivity)]; gcongr)
  simpa using this

/-- `D = W 2^{-(p-1)} p! / (1-r̄)^{p+1}`, `p = 2K-1`. -/
noncomputable def DD (K : ℕ) (W R : ℝ) : ℝ :=
  W / 2 ^ (2 * K - 2) * ((2 * K - 1).factorial : ℝ) / (1 - R) ^ (2 * K)

lemma desc_sum (p : ℕ) {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) :
    HasSum (fun j : ℕ => (j.descFactorial p : ℝ) * R ^ (j - p)) (p.factorial / (1 - R) ^ (p + 1)) := by
  have hz : ∑ i ∈ range p, (i.descFactorial p : ℝ) * R ^ (i - p) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.descFactorial_eq_zero_iff_lt.2 (mem_range.1 hi)]; simp
  rw [← hasSum_nat_add_iff' p, hz, sub_zero]
  have := (hasSum_choose_mul_geometric_of_norm_lt_one p
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖R‖ < 1)).mul_left (p.factorial : ℝ)
  rw [mul_one_div] at this
  refine this.congr_fun fun j => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel]; push_cast; ring

/-- **Lower bound, the kernels.** `Δk_j = 0` for `j < p` and `‖Δk‖₁ ≤ D h^p`, `p = 2K-1`. -/
theorem kernel_bound {K : ℕ} (hK : 1 ≤ K) {W h R : ℝ} (hW : 0 ≤ W) (hh : 0 ≤ h) (h1 : R < 1)
    (hR : (2 * K - 1 : ℕ) * h ≤ R) :
    (∀ j < 2 * K - 1, ∫ r, r ^ j ∂(M1 K W h) = ∫ r, r ^ j ∂(M0 K W h)) ∧
    Summable (fun j : ℕ => |∫ r, r ^ j ∂(M1 K W h) - ∫ r, r ^ j ∂(M0 K W h)|) ∧
      ∑' j : ℕ, |∫ r, r ^ j ∂(M1 K W h) - ∫ r, r ^ j ∂(M0 K W h)| ≤ DD K W R * h ^ (2 * K - 1) := by
  have h0 : 0 ≤ R := le_trans (by positivity) hR
  have hs := ((desc_sum (2 * K - 1) h0 h1).mul_left (h ^ (2 * K - 1))).mul_left (W / 2 ^ (2 * K - 2))
  have hle := kernel_lag hK hW hh hR
  have hsum := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs.summable
  refine ⟨fun j hj => ?_, hsum, (hsum.tsum_le_tsum hle hs.summable).trans (le_of_eq ?_)⟩
  · have := hle j
    rw [Nat.descFactorial_eq_zero_iff_lt.2 hj] at this
    simp only [Nat.cast_zero, zero_mul, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · rw [hs.tsum_eq, DD, show 2 * K - 1 + 1 = 2 * K by omega]; ring

/-- **Lower bound, the distance.** `ρ(M₁, M₀) ≥ W h` for `0 < h ≤ 1`. -/
theorem pair_dist {K : ℕ} (hK : 1 ≤ K) {W h : ℝ} (hW : 0 ≤ W) (hh : 0 < h) (hh1 : h ≤ 1) :
    W * h ≤ rho (M1 K W h) (M0 K W h) := by
  set s : Set ℝ := Set.range fun a : Fin K => ((2 * (a : ℕ) : ℕ) : ℝ) * h with hs
  have hne : s.Nonempty := ⟨_, ⟨⟨0, hK⟩, rfl⟩⟩
  have hf : Adm fun x => min (Metric.infDist x s) 1 := by
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [abs_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]; exact min_le_right _ _
    · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      have := (Metric.lipschitz_infDist_pt s).dist_le_mul x y
      simpa [Real.dist_eq] using this
  refine le_trans ?_ (le_rho (M1_cls hK hW hh.le le_rfl) (M0_cls hK hW hh.le le_rfl) hf)
  rw [M1, M0, integral_atoms fun _ => by positivity, integral_atoms fun _ => by positivity]
  have e0 : ∑ a : Fin K, W / 2 ^ (2 * K - 2) * ((2 * K - 1).choose (2 * (a : ℕ)) : ℝ) *
      min (Metric.infDist (((2 * (a : ℕ) : ℕ) : ℝ) * h) s) 1 = 0 := sum_eq_zero fun a _ => by
    have hm : (((2 * (a : ℕ) : ℕ) : ℝ) * h) ∈ s := ⟨a, rfl⟩
    rw [Metric.infDist_zero_of_mem hm]; simp
  rw [e0, sub_zero]
  have e1 : ∑ a : Fin K, W / 2 ^ (2 * K - 2) * ((2 * K - 1).choose (2 * (a : ℕ) + 1) : ℝ) * h =
      W * h := by
    rw [← sum_mul, ← mul_sum, (masses hK).1, div_mul_cancel₀ _ (by positivity)]
  rw [← e1]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_min ?_ hh1) (by positivity)
  rw [Metric.le_infDist hne]
  rintro _ ⟨b, rfl⟩
  simp only [Real.dist_eq]
  rw [← sub_mul, abs_mul, abs_of_pos hh]
  refine le_mul_of_one_le_left hh.le ?_
  have : (1 : ℤ) ≤ |((2 * (a : ℕ) + 1 : ℕ) : ℤ) - ((2 * (b : ℕ) : ℕ) : ℤ)| :=
    Int.one_le_abs (by push_cast; omega)
  exact_mod_cast this

/-! ## Step 5: from moments to measures -/

/-- Neville's recursion for the polynomial that interpolates `g` at `z i, …, z (i+q)`. -/
noncomputable def nev (z g : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, _ => g i
  | q + 1, i, x => ((x - z i) * nev z g q (i + 1) x - (x - z (i + q + 1)) * nev z g q i x) /
      (z (i + q + 1) - z i)

lemma nev_interp {z g : ℕ → ℝ} {n : ℕ} (hz : ∀ a b, a < b → b < n → z a < z b) :
    ∀ q i, i + q < n → ∀ m ≤ q, nev z g q i (z (i + m)) = g (i + m) := by
  intro q
  induction q with
  | zero => intro i _ m hm; obtain rfl : m = 0 := by omega
            rfl
  | succ q ih =>
    intro i hi m hm
    have hg : z (i + q + 1) - z i ≠ 0 := (sub_pos.2 (hz _ _ (by omega) (by omega))).ne'
    unfold nev
    rw [div_eq_iff hg]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have := ih i (by omega) 0 (by omega)
      rw [this]; simp only [add_zero]; ring
    · have h1 := ih (i + 1) (by omega) (m - 1) (by omega)
      rw [show i + 1 + (m - 1) = i + m by omega] at h1
      rw [h1]
      rcases Nat.lt_or_ge q m with h | h
      · obtain rfl : m = q + 1 := by omega
        rw [show i + (q + 1) = i + q + 1 by ring]; ring
      · rw [ih i (by omega) m h]; ring

lemma nev_const {z g : ℕ → ℝ} {n : ℕ} (hz : ∀ a b, a < b → b < n → z a < z b) (c : ℝ) :
    ∀ q i, i + q < n → (∀ m ≤ q, g (i + m) = c) → ∀ x, nev z g q i x = c := by
  intro q
  induction q with
  | zero => intro i _ h x; exact h 0 le_rfl
  | succ q ih =>
    intro i hi h x
    have hg : z (i + q + 1) - z i ≠ 0 := (sub_pos.2 (hz _ _ (by omega) (by omega))).ne'
    unfold nev
    rw [ih i (by omega) (fun m hm => h m (by omega)) x, ih (i + 1) (by omega) (fun m hm => by
      rw [show i + 1 + m = i + (m + 1) by ring]; exact h _ (by omega)) x, div_eq_iff hg]
    ring

section Core
variable {ι : Type*} [Fintype ι]

/-- `φ` behaves like a polynomial of degree `q` whose coefficients sum to at most `M`: the signed
measure `Σ c_i δ_{p_i}` gives `x^k φ` at most `M δ` as long as `k + q < N`. -/
def Bd (p c : ι → ℝ) (N : ℕ) (δ : ℝ) (q : ℕ) (M : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ k, k + q < N → |∑ i, c i * (p i ^ k * φ (p i))| ≤ M * δ

variable {p c : ι → ℝ} {N : ℕ} {δ : ℝ}

lemma Bd.mono {q q' : ℕ} {M M' : ℝ} {φ : ℝ → ℝ} (h : Bd p c N δ q M φ) (hδ : 0 ≤ δ) (hq : q ≤ q')
    (hM : M ≤ M') : Bd p c N δ q' M' φ := fun k hk =>
  (h k (by omega)).trans (mul_le_mul_of_nonneg_right hM hδ)

lemma Bd.lin {q : ℕ} {M M' : ℝ} {φ ψ : ℝ → ℝ} (h : Bd p c N δ q M φ) (h' : Bd p c N δ q M' ψ)
    (s t : ℝ) : Bd p c N δ q (|s| * M + |t| * M') fun x => s * φ x + t * ψ x := fun k hk => by
  have e : ∑ i, c i * (p i ^ k * (s * φ (p i) + t * ψ (p i))) =
      s * ∑ i, c i * (p i ^ k * φ (p i)) + t * ∑ i, c i * (p i ^ k * ψ (p i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h' k hk) (abs_nonneg _))

lemma Bd.shift {q : ℕ} {M a : ℝ} {φ : ℝ → ℝ} (h : Bd p c N δ q M φ)
    (ha : |a| ≤ 1) : Bd p c N δ (q + 1) (2 * M) fun x => (x - a) * φ x := fun k hk => by
  have e : ∑ i, c i * (p i ^ k * ((p i - a) * φ (p i))) =
      ∑ i, c i * (p i ^ (k + 1) * φ (p i)) - a * ∑ i, c i * (p i ^ k * φ (p i)) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h1 := h (k + 1) (by omega)
  have h2 := h k (by omega)
  have h3 : |a| * |∑ i, c i * (p i ^ k * φ (p i))| ≤ 1 * (M * δ) :=
    mul_le_mul ha h2 (abs_nonneg _) zero_le_one
  linarith

lemma Bd.const (hmom : ∀ k < N, |∑ i, c i * p i ^ k| ≤ δ) {a M : ℝ} (ha : |a| ≤ M) :
    Bd p c N δ 0 M fun _ => a := fun k hk => by
  have e : ∑ i, c i * (p i ^ k * a) = a * ∑ i, c i * p i ^ k := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e, abs_mul]
  exact mul_le_mul ha (hmom k (by omega)) (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The values of `f` at the first point of each cluster. -/
noncomputable def clus (z : ℕ → ℝ) (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => f (z 0)
  | i + 1 => if z (i + 1) - z i < h then clus z h f i else f (z (i + 1))

lemma clus_near {z : ℕ → ℝ} {n : ℕ} (hz : ∀ a b, a < b → b < n → z a < z b) {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : Adm f) : ∀ i < n, |clus z h f i| ≤ 1 ∧ |clus z h f i - f (z i)| ≤ i * h := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hf.1 _, by simp [clus]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    unfold clus
    split_ifs with hc
    · refine ⟨h1, ?_⟩
      have h3 := hf.2 (z i) (z (i + 1))
      have h4 := hz i (i + 1) (by omega) hi
      rw [abs_sub_comm (z i), abs_of_pos (sub_pos.2 h4)] at h3
      have h5 := abs_sub_le (clus z h f i) (f (z i)) (f (z (i + 1)))
      push_cast; linarith
    · exact ⟨hf.1 _, by rw [sub_self, abs_zero]; positivity⟩

lemma nev_bd (hmom : ∀ k < N, |∑ i, c i * p i ^ k| ≤ δ) (hδ : 0 ≤ δ) {z : ℕ → ℝ} {n : ℕ}
    (hn : n ≤ N) (hz : ∀ a b, a < b → b < n → z a < z b) (hz1 : ∀ i < n, |z i| ≤ 1) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) {f : ℝ → ℝ} (hf : Adm f) :
    ∀ q i, i + (q + 1) < n →
      Bd p c N δ (q + 1) ((1 + 2 * N) * (4 / h) ^ q) (nev z (clus z h f) (q + 1) i) := by
  have hh4 : 1 ≤ 4 / h := by rw [le_div_iff₀ hh]; linarith
  intro q
  induction q with
  | zero =>
    intro i hi
    have hgap : 0 < z (i + 1) - z i := sub_pos.2 (hz _ _ (by omega) (by omega))
    obtain ⟨a1, a2⟩ := clus_near hz hh hf i (by omega)
    set g := clus z h f with hg
    have hs : |(g (i + 1) - g i) / (z (i + 1) - z i)| ≤ N := by
      rw [abs_div, abs_of_pos hgap, div_le_iff₀ hgap]
      have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : i + 1 ≤ N)
      have : g (i + 1) = if z (i + 1) - z i < h then g i else f (z (i + 1)) := rfl
      rw [this]
      split_ifs with hc
      · rw [sub_self, abs_zero]; positivity
      · push Not at hc
        have h3 := hf.2 (z (i + 1)) (z i)
        rw [abs_of_pos hgap] at h3
        have h4 := abs_sub_le (f (z (i + 1))) (f (z i)) (g i)
        rw [abs_sub_comm (f (z i))] at h4
        have h5 : (i : ℝ) * h ≤ i * (z (i + 1) - z i) := by gcongr
        nlinarith
    have b1 := (Bd.const (p := p) (c := c) hmom (le_refl |(1 : ℝ)|)).shift (a := z i)
      (hz1 i (by omega))
    have b2 := (Bd.const (p := p) (c := c) hmom a1).mono hδ (Nat.zero_le 1) le_rfl
    have b3 := (b2.lin b1 1 ((g (i + 1) - g i) / (z (i + 1) - z i))).mono hδ le_rfl
      (M' := (1 + 2 * N) * (4 / h) ^ 0) (by
        rw [abs_one, pow_zero]; nlinarith)
    have e : nev z g (0 + 1) i = fun x => 1 * g i +
        (g (i + 1) - g i) / (z (i + 1) - z i) * ((x - z i) * 1) := by
      funext x
      show ((x - z i) * g (i + 1) - (x - z (i + 0 + 1)) * g i) / (z (i + 0 + 1) - z i) = _
      rw [add_zero]; have := hgap.ne'; field_simp; ring
    rw [e]; exact b3
  | succ q ih =>
    intro i hi
    have hgap : 0 < z (i + (q + 1) + 1) - z i := sub_pos.2 (hz _ _ (by omega) (by omega))
    have hN1 : (1 : ℝ) ≤ 1 + 2 * N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    set g := clus z h f with hg
    by_cases hall : ∀ m < q + 1 + 1, z (i + m + 1) - z (i + m) < h
    · have hc : ∀ m ≤ q + 1 + 1, g (i + m) = g i := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          have : g (i + (m + 1)) = if z (i + m + 1) - z (i + m) < h then g (i + m)
            else f (z (i + m + 1)) := rfl
          rw [this, ite_eq_left (hall m (by omega))]; exact ihm (by omega)
      have e : nev z g (q + 1 + 1) i = fun _ => g i :=
        funext fun x => nev_const hz (g i) (q + 1 + 1) i (by omega) hc x
      rw [e]
      refine (Bd.const (p := p) (c := c) hmom (clus_near hz hh hf i (by omega)).1).mono hδ
        (Nat.zero_le _) ?_
      exact one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hh4)
    · push Not at hall
      obtain ⟨m, hm, hmh⟩ := hall
      have hle : ∀ a b, a ≤ b → b < n → z a ≤ z b := fun a b hab hb => by
        rcases eq_or_lt_of_le hab with rfl | h'
        · exact le_rfl
        · exact (hz a b h' hb).le
      have hbig : h ≤ z (i + (q + 1) + 1) - z i := by
        have h1 := hle i (i + m) (by omega) (by omega)
        have h2 := hle (i + m + 1) (i + (q + 1) + 1) (by omega) (by omega)
        linarith
      have b1 := (ih (i + 1) (by omega)).shift (a := z i) (hz1 i (by omega))
      have b2 := (ih i (by omega)).shift (a := z (i + (q + 1) + 1)) (hz1 _ (by omega))
      set G := z (i + (q + 1) + 1) - z i
      have b3 := (b1.lin b2 (1 / G) (-(1 / G))).mono hδ le_rfl
        (M' := (1 + 2 * N) * (4 / h) ^ (q + 1)) (by
          rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / G), pow_succ]
          have : 1 / G ≤ 1 / h := one_div_le_one_div_of_le hh hbig
          calc 1 / G * (2 * ((1 + 2 * (N : ℝ)) * (4 / h) ^ q)) +
                1 / G * (2 * ((1 + 2 * N) * (4 / h) ^ q))
              = 1 / G * (4 * ((1 + 2 * N) * (4 / h) ^ q)) := by ring
            _ ≤ 1 / h * (4 * ((1 + 2 * N) * (4 / h) ^ q)) := by gcongr
            _ = _ := by ring)
      have e : nev z g (q + 1 + 1) i = fun x => 1 / G * ((x - z i) * nev z g (q + 1) (i + 1) x) +
          -(1 / G) * ((x - z (i + (q + 1) + 1)) * nev z g (q + 1) i x) := by
        funext x
        show ((x - z i) * nev z g (q + 1) (i + 1) x -
          (x - z (i + (q + 1) + 1)) * nev z g (q + 1) i x) / G = _
        ring
      rw [e]; exact b3

/-- Step 5 for a signed discrete measure `Σ c_i δ_{p_i}` with at most `N` different points. -/
lemma core [DecidableEq ι] (hN : 2 ≤ N) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hcard : #(univ.image p) ≤ N)
    {A : ℝ} (hA : ∑ i, |c i| ≤ A) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hδ : δ = h ^ (N - 1))
    (hmom : ∀ k < N, |∑ i, c i * p i ^ k| ≤ δ) {f : ℝ → ℝ} (hf : Adm f) :
    |∑ i, c i * f (p i)| ≤ (A * N + (1 + 2 * N) * 4 ^ (N - 2)) * h := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hA0 : 0 ≤ A := (sum_nonneg fun _ _ => abs_nonneg _).trans hA
  set F := univ.image p with hF
  set n := #F with hn
  let z : ℕ → ℝ := fun i => if hi : i < n then F.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have hzv : ∀ i (hi : i < n), z i = F.orderEmbOfFin rfl ⟨i, hi⟩ := fun i hi => dite_eq_left hi
  have hz : ∀ a b, a < b → b < n → z a < z b := fun a b hab hb => by
    rw [hzv a (hab.trans hb), hzv b hb]
    exact (F.orderEmbOfFin rfl).strictMono (by exact hab)
  have hzF : ∀ i < n, z i ∈ F := fun i hi => by rw [hzv i hi]; exact orderEmbOfFin_mem _ _ _
  have hz1 : ∀ i < n, |z i| ≤ 1 := fun i hi => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (hzF i hi)
    rw [← hj, abs_of_nonneg (hp j).1]; exact (hp j).2
  have hsurj : ∀ i, ∃ m < n, z m = p i := fun i => by
    have : p i ∈ Set.range (F.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_image_of_mem _ (mem_univ i))
    obtain ⟨m, hm⟩ := this
    exact ⟨m, m.2, by rw [hzv m m.2]; exact hm⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : ∀ i : ι, False := fun i => by obtain ⟨m, hm, -⟩ := hsurj i; omega
    rw [sum_eq_zero fun i _ => (this i).elim, abs_zero]; positivity
  set g := clus z h f with hg
  set P := nev z g (n - 1) 0 with hP
  have hPi : ∀ i, |f (p i) - P (p i)| ≤ N * h := fun i => by
    obtain ⟨m, hm, hmp⟩ := hsurj i
    have h1 := nev_interp (g := g) hz (n - 1) 0 (by omega) m (by omega)
    rw [zero_add] at h1
    rw [← hmp, hP, h1, abs_sub_comm]
    refine (clus_near hz hh hf m hm).2.trans ?_
    have : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
    gcongr
  have s1 : |∑ i, c i * (f (p i) - P (p i))| ≤ A * (N * h) := by
    calc _ ≤ ∑ i, |c i * (f (p i) - P (p i))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |c i| * (N * h) := sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hPi i) (abs_nonneg _)
      _ = (∑ i, |c i|) * (N * h) := (sum_mul _ _ _).symm
      _ ≤ _ := by gcongr
  have hpow : ((4 : ℝ) / h) ^ (N - 2) * δ = 4 ^ (N - 2) * h := by
    rw [hδ, div_pow, show N - 1 = N - 2 + 1 by omega, pow_succ]; field_simp
  have h4 : (1 : ℝ) ≤ 4 / h := by rw [le_div_iff₀ hh]; linarith
  have s2 : |∑ i, c i * P (p i)| ≤ (1 + 2 * N) * (4 ^ (N - 2) * h) := by
    rw [← hpow]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases Nat.lt_or_ge 1 n with h2 | h2
    · have hb := nev_bd (p := p) (c := c) hmom hδ0 hcard hz hz1 hh hh1 hf (n - 2) 0 (by omega) 0
        (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at hb
      simp only [pow_zero, one_mul] at hb
      refine hb.trans ?_
      rw [mul_assoc]
      have : ((4 : ℝ) / h) ^ (n - 2) ≤ (4 / h) ^ (N - 2) := pow_le_pow_right₀ h4 (by omega)
      gcongr
    · have hb := Bd.const (p := p) (c := c) hmom (clus_near hz hh hf 0 hpos).1 0 (by omega)
      have e : P = fun _ => g 0 := by rw [hP, show n - 1 = 0 by omega]; rfl
      rw [e]
      simp only [pow_zero, one_mul] at hb
      refine hb.trans ?_
      have h5 : 1 ≤ ((4 : ℝ) / h) ^ (N - 2) := one_le_pow₀ h4
      have h6 : δ ≤ (4 / h) ^ (N - 2) * δ := le_mul_of_one_le_left hδ0 h5
      nlinarith [mul_nonneg hN0 (hδ0.trans h6)]
  have e : ∑ i, c i * f (p i) = ∑ i, c i * (f (p i) - P (p i)) + ∑ i, c i * P (p i) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add s1 s2).trans (le_of_eq ?_))
  ring

end Core

/-- The constant `C'(K,W)` of Step 5. -/
noncomputable def C5 (K : ℕ) (W : ℝ) : ℝ := 4 * K * W + (1 + 4 * K) * 4 ^ (2 * K - 2)

/-- **Step 5, every `K' ≥ 1`.** Positive measures on `[0,1]` with at most `K` atoms and mass at most
`W`, whose moments of orders `0, …, 2K-1` differ by at most `δ ∈ (0,1]`, satisfy
`ρ ≤ C' δ^{1/(2K-1)}`. -/
theorem moments_to_measure {K : ℕ} (hK : 1 ≤ K) {W : ℝ} {μ μ' : Measure ℝ} (hμ : Cls K W 1 μ)
    (hμ' : Cls K W 1 μ') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmom : ∀ j < 2 * K, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂μ'| ≤ δ) :
    rho μ μ' ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ)) := by
  obtain ⟨r, w, hr, hw, hW, rfl⟩ := hμ
  obtain ⟨r', w', hr', hw', hW', rfl⟩ := hμ'
  refine rho_le fun f hf => ?_
  set h := δ ^ (1 / (2 * K - 1 : ℝ)) with hh
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : 0 < h := Real.rpow_pos_of_pos hδ _
  have hle : h ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by apply div_nonneg <;> linarith)
  have hpow : δ = h ^ (2 * K - 1) := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have : (1 / (2 * K - 1 : ℝ)) * ((2 * K - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast
      exact one_div_mul_cancel (by linarith)
    rw [this, Real.rpow_one]
  let p : Fin K ⊕ Fin K → ℝ := Sum.elim r r'
  let c : Fin K ⊕ Fin K → ℝ := Sum.elim w fun i => -w' i
  have hint : ∀ φ : ℝ → ℝ, ∫ x, φ x ∂(atoms r w) - ∫ x, φ x ∂(atoms r' w') =
      ∑ i, c i * φ (p i) := fun φ => by
    rw [integral_atoms hw, integral_atoms hw', Fintype.sum_sum_type]
    simp [p, c, sub_eq_add_neg]
  have hc := core (p := p) (c := c) (N := 2 * K) (δ := δ) (by omega) (fun i => ?_) ?_ (A := 2 * W) ?_
    hpos hle hpow (fun k hk => by rw [← hint fun x => x ^ k]; exact hmom k hk) hf
  · rw [hint]
    refine (le_abs_self _).trans (hc.trans (le_of_eq ?_))
    unfold C5; push_cast; ring
  · rcases i with i | i
    · exact hr i
    · exact hr' i
  · refine card_image_le.trans ?_
    simp; omega
  · rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, abs_neg]
    rw [sum_congr rfl fun i _ => abs_of_nonneg (hw i), sum_congr rfl fun i _ => abs_of_nonneg (hw' i)]
    linarith

end Dist

/-! ## Populations, the loss, and the upper bound -/

section Upper
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {U : ℕ}

/-- The class of populations: `U` units, each a positive measure on `[0,R]` with at most `K` atoms,
total mass at most `W`. -/
def InPop (K : ℕ) (W R : ℝ) (P : Fin U → Measure ℝ) : Prop :=
  ∃ r w : Fin U → Fin K → ℝ, (∀ u i, 0 ≤ r u i ∧ r u i ≤ R) ∧ (∀ u i, 0 ≤ w u i) ∧
    ∑ u, ∑ i, w u i ≤ W ∧ ∀ u, P u = atoms (r u) (w u)

/-- The loss `d`: `min` over bijections of the units of the `max` over units of `ρ`. -/
noncomputable def dPop (P Q : Fin U → Measure ℝ) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin U), ⨆ u, rho (P u) (Q (σ u))

lemma dPop_le_iff (hU : 1 ≤ U) {P Q : Fin U → Measure ℝ} {ε : ℝ} :
    dPop P Q ≤ ε ↔ ∃ σ : Equiv.Perm (Fin U), ∀ u, rho (P u) (Q (σ u)) ≤ ε := by
  have : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite
      (f := fun σ : Equiv.Perm (Fin U) => ⨆ u, rho (P u) (Q (σ u)))
    refine ⟨σ, fun u => le_trans ?_ (hσ.le.trans h)⟩
    exact le_ciSup (f := fun u => rho (P u) (Q (σ u))) (Set.finite_range _).bddAbove u
  · rintro ⟨σ, hσ⟩
    exact (ciInf_le (Set.finite_range _).bddBelow σ).trans (ciSup_le hσ)

lemma InPop.cls {K : ℕ} {W R : ℝ} {P : Fin U → Measure ℝ} (h : InPop K W R P) (u : Fin U) :
    Cls K W R (P u) := by
  obtain ⟨r, w, hr, hw, hW, hP⟩ := h
  refine ⟨r u, w u, hr u, hw u, le_trans ?_ hW, hP u⟩
  exact single_le_sum (f := fun u => ∑ i, w u i) (fun u _ => sum_nonneg fun i _ => hw u i) (mem_univ u)

/-- Kernel of a unit, `k_j = ∫ r^j dM`. -/
noncomputable def ker (μ : Measure ℝ) (j : ℕ) : ℝ := ∫ r, r ^ j ∂μ

lemma ker_bounds {K : ℕ} {W R : ℝ} (hR : R ≤ 1) {μ : Measure ℝ} (h : Cls K W R μ) (j : ℕ) :
    0 ≤ ker μ j ∧ ker μ j ≤ W := by
  obtain ⟨r, w, hr, hw, hW, rfl⟩ := h
  unfold ker
  rw [integral_atoms hw]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hr i).1 _), le_trans ?_ hW⟩
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i)
    (pow_le_one₀ (hr i).1 ((hr i).2.trans hR))

/-- The soft threshold `sgn(q)(|q|-θ)₊`. -/
noncomputable def soft (q θ : ℝ) : ℝ := SignType.sign q * max (|q| - θ) 0

lemma soft_eq {θ : ℝ} (hθ : 0 ≤ θ) (q : ℝ) : soft q θ = V77KinkCurve.resp q θ θ := by
  unfold soft V77KinkCurve.resp
  rcases lt_trichotomy q 0 with h | rfl | h
  · rw [sign_neg h, abs_of_neg h, max_eq_right (by linarith : q - θ ≤ 0)]; simp
  · simp [hθ]
  · rw [sign_pos h, abs_of_pos h, max_eq_right (by linarith : -q - θ ≤ 0)]; simp

lemma soft_nonneg {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 ≤ θ) : soft q θ = max (q - θ) 0 := by
  rw [soft_eq hθ]; unfold V77KinkCurve.resp
  rw [max_eq_right (by linarith : -q - θ ≤ 0), sub_zero]

/-- No-fee flow of unit `u` at date `L` of a record with direction `t`: the past pricing errors are
`x_{L-1-j} = Ā t^j`. -/
noncomputable def size (L : ℕ) (Ab t : ℝ) (P : Fin U → Measure ℝ) (u : Fin U) : ℝ :=
  ∑ j : Fin L, ker (P u) j * (Ab * t ^ (j : ℕ))

/-- The pricing error at date `L` of a record with direction `t`, common rate `θ` and news `ε`. -/
noncomputable def price (a κ : ℝ) (L : ℕ) (Ab t : ℝ) (P : Fin U → Measure ℝ) (θ ε : ℝ) : ℝ :=
  a * (Ab * t ^ 0) + κ * ∑ u, soft (size L Ab t P u) θ + ε

/-- Sizes in decreasing order, `0`-based. -/
noncomputable def desc (x : Fin U → ℝ) (i : ℕ) : ℝ :=
  if h : i < U then sorted x (Fin.rev ⟨i, h⟩) else 0

lemma desc_anti (x : Fin U → ℝ) : ∀ i j, i ≤ j → j < U → desc x j ≤ desc x i := fun i j hij hj => by
  unfold desc
  rw [dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]
  exact Tuple.monotone_sort x (Fin.rev_le_rev.2 hij)

lemma desc_mem (x : Fin U → ℝ) {i : ℕ} (hi : i < U) : ∃ u, desc x i = x u := by
  unfold desc; rw [dite_eq_left hi]; exact ⟨_, rfl⟩

lemma flow_desc (x : Fin U → ℝ) (θ : ℝ) : flow U (desc x) θ = ∑ u, max (x u - θ) 0 := by
  unfold flow
  rw [← Fin.sum_univ_eq_sum_range (fun i => max (desc x i - θ) 0) U]
  have e : ∀ i : Fin U, desc x i = x (Tuple.sort x (Fin.rev i)) := fun i => by
    unfold desc; rw [dite_eq_left i.2]; rfl
  simp only [e]
  exact (Equiv.sum_comp (Fin.revPerm.trans (Tuple.sort x)) fun u => max (x u - θ) 0)

lemma size_bounds {K L : ℕ} {W R Ab t : ℝ} (hR : R ≤ 1) (hA : 0 ≤ Ab) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P : Fin U → Measure ℝ} (h : InPop K W R P) (u : Fin U) :
    0 ≤ size L Ab t P u ∧ size L Ab t P u ≤ Ab * L * W := by
  have hk := ker_bounds hR (h.cls u)
  have hW : 0 ≤ W := (hk 0).1.trans (hk 0).2
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hk j).1 (by positivity), ?_⟩
  calc size L Ab t P u ≤ ∑ _j : Fin L, W * Ab := sum_le_sum fun j _ => by
        have h1 : t ^ (j : ℕ) ≤ 1 := pow_le_one₀ ht0 ht1
        refine mul_le_mul (hk j).2 (by nlinarith) (by positivity) hW
    _ = _ := by simp; ring

/-- **Steps 3–5, deterministic.** Two populations of the class whose sorted sizes agree within `η` in
every one of at least `⌊(L-1)(U+1)²/4⌋+1` directions, `L = 2K`, are at distance at most
`C' (C_V η/Ā)^{1/(2K-1)}`. -/
theorem sizes_to_loss {K : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) {W R Ab : ℝ} (hR : R ≤ 1) (hA : 0 < Ab)
    {S : Type*} [Fintype S] (hS : (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 ≤ Fintype.card S) {t : S → ℝ}
    (ht : Function.Injective t) {P Q : Fin U → Measure ℝ} (hP : InPop K W R P)
    (hQ : InPop K W R Q) {η : ℝ}
    (h : ∀ s, ∀ k < U, |desc (size (2 * K) Ab (t s) P) k - desc (size (2 * K) Ab (t s) Q) k| ≤ η)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hle : CV (2 * K) t * η / Ab ≤ δ) :
    dPop P Q ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ)) := by
  have cls1 : ∀ {M : Measure ℝ}, Cls K W R M → Cls K W 1 M := fun ⟨r, w, h1, h2, h3, h4⟩ =>
    ⟨r, w, fun i => ⟨(h1 i).1, (h1 i).2.trans hR⟩, h2, h3, h4⟩
  have e : ∀ (T : Fin U → Measure ℝ) s, size (2 * K) Ab (t s) T =
      fun u => ∑ j : Fin (2 * K), t s ^ (j : ℕ) * (Ab * ker (T u) j) := fun T s => by
    funext u; exact sum_congr rfl fun j _ => by ring
  obtain ⟨σ, hσ⟩ := one_matching (L := 2 * K) (by omega) hS ht
    (a := fun u j => Ab * ker (P u) j) (b := fun u j => Ab * ker (Q u) j) (η := η) (fun s i => by
      have h1 := h s (Fin.rev i) (Fin.rev i).2
      unfold desc at h1
      rw [dite_eq_left (Fin.rev i).2, dite_eq_left (Fin.rev i).2, e, e] at h1
      simp only [Fin.eta, Fin.rev_rev] at h1
      exact h1)
  refine (dPop_le_iff hU).2 ⟨σ, fun u => ?_⟩
  refine moments_to_measure hK (cls1 (hP.cls u)) (cls1 (hQ.cls (σ u))) hδ hδ1 fun j hj => ?_
  have h1 := hσ u ⟨j, hj⟩
  simp only at h1
  rw [← mul_sub, abs_mul, abs_of_pos hA, ← le_div_iff₀' hA] at h1
  exact h1.trans hle

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- The reading for direction `s`, size `k`, step `j` at rate `θ`: the mean of `n₀` fresh records,
after `x_L ↦ (x_L - a x_{L-1})/κ`.  `ε (s,k,j,i)` is the news of record `i` of this query. -/
noncomputable def reading (a κ : ℝ) (L : ℕ) (Ab : ℝ) (P : Fin U → Measure ℝ) {nv : ℕ}
    (t : Fin nv → ℝ) (n₀ : ℕ) (ε : ℕ × ℕ × ℕ × ℕ → ℝ) (s : Fin nv) (k j : ℕ) (θ : ℝ) : ℝ :=
  (∑ i ∈ range n₀, (price a κ L Ab (t s) P θ (ε (s, k, j, i)) - a * (Ab * t s ^ 0)) / κ) / n₀

/-- The size estimates computed from the readings by Step 1. -/
noncomputable def sizeEst (a κ : ℝ) (L : ℕ) (Ab Z e : ℝ) (J : ℕ) (P : Fin U → Measure ℝ) {nv : ℕ}
    (t : Fin nv → ℝ) (n₀ : ℕ) (ε : ℕ × ℕ × ℕ × ℕ → ℝ) (s : Fin nv) (k : ℕ) : ℝ :=
  est Z e J (reading a κ L Ab P t n₀ ε s) k

/-- `Q` qualifies in Step 3 if it is in the class and its sorted sizes are within `2^U e` of the
estimates. -/
def Qual (K : ℕ) (W R Ab e : ℝ) {nv : ℕ} (t : Fin nv → ℝ) (zh : Fin nv → ℕ → ℝ)
    (Q : Fin U → Measure ℝ) : Prop :=
  InPop K W R Q ∧ ∀ s, ∀ k < U, |zh s k - desc (size (2 * K) Ab (t s) Q) k| ≤ 2 ^ U * e

open Classical in
/-- Step 3: any qualifying population; the zero population if none qualifies.  It is a function of
the size estimates only, hence of the data only. -/
noncomputable def choice (K : ℕ) (W R Ab e : ℝ) {nv : ℕ} (t : Fin nv → ℝ) (zh : Fin nv → ℕ → ℝ) :
    Fin U → Measure ℝ :=
  if h : ∃ Q : Fin U → Measure ℝ, Qual K W R Ab e t zh Q then h.choose else fun _ => 0

/-- **Upper bound, finite sample.** With `n₀ ≥ 2σ² log(8 n_v U J)/(κe)²` records per query and
`Z/2^J ≤ 2e`, `Z = ĀLW`, the estimator is within `C'(C_V 2^{U+1} e/Ā)^{1/(2K-1)}` of the truth with
probability at least `3/4`.  The number of records is `n_v U J n₀`, each of `2K+1` dates. -/
theorem upper_finite {K : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) {a κ σ W R Ab e : ℝ} (hκ : 0 < κ)
    (hσ : 0 < σ) (hR : R ≤ 1) (hA : 0 < Ab) (he : 0 < e) {nv : ℕ}
    (hnv : (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 ≤ nv) {t : Fin nv → ℝ} (ht : Function.Injective t)
    (ht01 : ∀ s, 0 ≤ t s ∧ t s ≤ 1) {J n₀ : ℕ} (hJ : Ab * (2 * K : ℕ) * W / 2 ^ J ≤ 2 * e)
    (hn₀ : 2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2 ≤ n₀)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hle : CV (2 * K) t * (2 ^ (U + 1) * e) / Ab ≤ δ)
    {P : Fin U → Measure ℝ} (hP : InPop K W R P) {ε : ℕ × ℕ × ℕ × ℕ → Ω → ℝ}
    (hind : iIndepFun ε Pr) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, Pr.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) :
    3 / 4 ≤ Pr.real {ω | dPop (choice K W R Ab e t (sizeEst a κ (2 * K) Ab (Ab * (2 * K : ℕ) * W) e J
      P t n₀ fun i => ε i ω)) P ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))} := by
  classical
  set Z := Ab * (2 * K : ℕ) * W with hZ
  -- the bad events, one for each query
  let bad : Fin nv × Fin U × Fin J → Set Ω := fun q =>
    {ω | n₀ * (κ * e) ≤ |∑ i ∈ range n₀, (if true then (1 : ℝ) else -1) *
      ε ((q.1 : ℕ), (q.2.1 : ℕ), (q.2.2 : ℕ), i) ω|}
  have hbad : ∀ q, Pr.real (bad q) ≤ 1 / (8 * (nv * U * J : ℕ)) := fun q => by
    have hc : 1 ≤ nv * U * J := by
      have h1 : 0 < nv := q.1.pos
      have h2 : 0 < J := q.2.2.pos
      exact Nat.succ_le_of_lt (by positivity)
    have hc' : (1 : ℝ) ≤ (nv * U * J : ℕ) := by exact_mod_cast hc
    have hlog : 0 < Real.log (8 * (nv * U * J : ℕ)) := Real.log_pos (by linarith)
    have hn : (0 : ℝ) < n₀ := lt_of_lt_of_le (by positivity) hn₀
    have hn' : 0 < n₀ := by exact_mod_cast hn
    have h := V77KinkGroups.signed_tail (P := Pr) hσ
      (ε := fun i : ℕ => ε ((q.1 : ℕ), (q.2.1 : ℕ), (q.2.2 : ℕ), i))
      (hind.precomp (g := fun i : ℕ => ((q.1 : ℕ), (q.2.1 : ℕ), (q.2.2 : ℕ), i))
        fun i j hij => by simpa using hij) (fun i => hm _) (fun i => hlaw _) (fun _ => true)
      (range n₀) (by simpa using hn') (t := n₀ * (κ * e)) (by positivity)
    refine h.trans ?_
    rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < 8 * (nv * U * J : ℕ)), ← Real.exp_neg,
      card_range]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity)] at hn₀
    have e1 : -(n₀ * (κ * e)) ^ 2 / (2 * (n₀ * σ ^ 2)) = -(n₀ * (κ * e) ^ 2 / (2 * σ ^ 2)) := by
      field_simp
    rw [e1, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith
  have hunion : Pr.real (⋃ q, bad q) ≤ 1 / 4 := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun q _ => hbad q).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos (nv * U * J) with h0 | h0
    · rw [h0]; norm_num
    · have : (0 : ℝ) < (nv * U * J : ℕ) := by exact_mod_cast h0
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmeas : MeasurableSet (⋃ q, bad q) := by
    refine MeasurableSet.iUnion fun q => measurableSet_le measurable_const ?_
    exact (Finset.measurable_sum _ fun i _ => (hm _).const_mul _).abs
  have hgood : (⋃ q, bad q)ᶜ ⊆ {ω | dPop (choice K W R Ab e t (sizeEst a κ (2 * K) Ab Z e J
      P t n₀ fun i => ε i ω)) P ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    set zh := sizeEst a κ (2 * K) Ab Z e J P t n₀ fun i => ε i ω with hzh
    have hsz := fun s u => size_bounds (L := 2 * K) hR hA.le (ht01 s).1 (ht01 s).2 hP u
    have hread : ∀ s : Fin nv, ∀ k < U, ∀ j < J, ∀ θ, 0 ≤ θ →
        |reading a κ (2 * K) Ab P t n₀ (fun i => ε i ω) s k j θ -
          flow U (desc (size (2 * K) Ab (t s) P)) θ| ≤ e := by
      intro s k hk j hj θ hθ
      have hb := hω (s, ⟨k, hk⟩, ⟨j, hj⟩)
      simp only [bad, Set.mem_ofPred_eq, not_le, ite_true, one_mul] at hb
      have hn : (0 : ℝ) < n₀ := by
        rcases Nat.eq_zero_or_pos n₀ with h0 | h0
        · rw [h0] at hb; simp at hb
        · exact_mod_cast h0
      have e1 : reading a κ (2 * K) Ab P t n₀ (fun i => ε i ω) s k j θ -
          flow U (desc (size (2 * K) Ab (t s) P)) θ =
          (∑ i ∈ range n₀, ε ((s : ℕ), k, j, i) ω) / (n₀ * κ) := by
        have h1 : ∀ i, (price a κ (2 * K) Ab (t s) P θ (ε ((s : ℕ), k, j, i) ω) -
            a * (Ab * t s ^ 0)) / κ = flow U (desc (size (2 * K) Ab (t s) P)) θ +
              ε ((s : ℕ), k, j, i) ω / κ := fun i => by
          rw [flow_desc]; unfold price
          rw [sum_congr rfl fun u _ => soft_nonneg (hsz s u).1 hθ]
          field_simp; ring
        unfold reading
        simp only [h1]
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
        field_simp; ring
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < n₀ * κ), div_le_iff₀ (by positivity)]
      linarith
    have hZ0 : 0 ≤ Z := by
      have := hsz (⟨0, by omega⟩ : Fin nv) ⟨0, hU⟩
      exact this.1.trans this.2
    have hask : ∀ (E : ℝ) (Rr : ℕ → ℝ → ℝ) j, 0 ≤ (cut Z E Rr j).1 ∧ 0 ≤ (cut Z E Rr j).2 := by
      intro E Rr j
      induction j with
      | zero => exact ⟨le_rfl, hZ0⟩
      | succ j ih =>
        unfold cut; split_ifs
        · exact ⟨by simp only; linarith [ih.1, ih.2], ih.2⟩
        · exact ⟨ih.1, by simp only; linarith [ih.1, ih.2]⟩
    have hest : ∀ s, ∀ k < U, |zh s k - desc (size (2 * K) Ab (t s) P) k| ≤ 2 ^ U * e := by
      intro s k hk
      refine (sizes_found (desc_anti _) (fun i hi => ?_) (fun i hi => ?_) he.le hJ
        (fun k hk j hj => hread s k hk j hj _ ?_) k hk).2
      · obtain ⟨u, hu⟩ := desc_mem (size (2 * K) Ab (t s) P) hi
        rw [hu]; exact (hsz s u).1
      · obtain ⟨u, hu⟩ := desc_mem (size (2 * K) Ab (t s) P) hi
        rw [hu]; exact (hsz s u).2
      · unfold ask; linarith [(hask (Ek e k) (resid Z e J
          (reading a κ (2 * K) Ab P t n₀ (fun i => ε i ω) s) k) j).1, (hask (Ek e k) (resid Z e J
          (reading a κ (2 * K) Ab P t n₀ (fun i => ε i ω) s) k) j).2]
    have hex : ∃ Q : Fin U → Measure ℝ, Qual K W R Ab e t zh Q := ⟨P, hP, hest⟩
    have hq : Qual K W R Ab e t zh (choice K W R Ab e t zh : Fin U → Measure ℝ) := by
      unfold choice; rw [dite_eq_left hex]; exact hex.choose_spec
    refine sizes_to_loss hK hU hR hA (S := Fin nv) (by simpa using hnv) ht hq.1 hP
      (η := 2 ^ (U + 1) * e) (fun s k hk => ?_) hδ hδ1 hle
    have h1 := hq.2 s k hk
    have h2 := hest s k hk
    rw [abs_sub_comm] at h1
    refine (abs_sub_le _ (zh s k) _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [pow_succ]; ring
  have h1 := measureReal_mono (μ := Pr) hgood
  rw [probReal_compl_eq_one_sub hmeas] at h1
  linarith

/-- Directions `t_s = (s+1)/n_v ∈ (0,1]`. -/
noncomputable def dirs (nv : ℕ) (s : Fin nv) : ℝ := ((s : ℕ) + 1 : ℝ) / nv

lemma dirs_ok (nv : ℕ) : Function.Injective (dirs nv) ∧ ∀ s, 0 ≤ dirs nv s ∧ dirs nv s ≤ 1 := by
  refine ⟨fun s s' h => ?_, fun s => ⟨by unfold dirs; positivity, ?_⟩⟩
  · have hn : (0 : ℝ) < nv := by exact_mod_cast s.pos
    unfold dirs at h
    rw [div_left_inj' hn.ne', add_left_inj] at h
    exact Fin.ext (by exact_mod_cast h)
  · have hn : (0 : ℝ) < nv := by exact_mod_cast s.pos
    unfold dirs; rw [div_le_one hn]; exact_mod_cast s.2

set_option maxHeartbeats 1000000 in
/-- **Upper bound, the rate.** There are `C, ε₀ > 0` such that for `ε ≤ ε₀` some design with a common
rate that uses at most `C ε^{-(4K-2)} log²(1/ε)` records, and the estimator of Step 3, have
`P(d ≤ ε) ≥ 3/4` for every population of the class. -/
theorem upper_rate {K : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) {a κ σ W R Ab : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hW : 0 < W) (hR : R ≤ 1) (hA : 0 < Ab) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ (nv J n₀ : ℕ) (e : ℝ), ((nv * U * J * n₀ : ℕ) : ℝ) ≤
        C * (1 / ε ^ (4 * K - 2)) * Real.log (1 / ε) ^ 2 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (P : Fin U → Measure ℝ), InPop K W R P → ∀ ξ : ℕ × ℕ × ℕ × ℕ → Ω → ℝ, iIndepFun ξ Pr →
        (∀ i, Measurable (ξ i)) → (∀ i, Pr.map (ξ i) = gaussianReal 0 (σ ^ 2).toNNReal) →
        3 / 4 ≤ Pr.real {ω | dPop (choice K W R Ab e (dirs nv) (sizeEst a κ (2 * K) Ab
          (Ab * (2 * K : ℕ) * W) e J P (dirs nv) n₀ fun i => ξ i ω)) P ≤ ε} := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  obtain ⟨nv, hnv⟩ : ∃ nv, nv = (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 := ⟨_, rfl⟩
  set p := 2 * K - 1 with hp
  have hp1 : 1 ≤ p := by omega
  have hC5 : 1 ≤ C5 K W := by
    unfold C5
    have h1 : (1 : ℝ) ≤ 4 ^ (2 * K - 2) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 4 * (K : ℝ) * W := by positivity
    nlinarith
  have hCV := CV_nonneg (2 * K) (dirs nv)
  set Z := Ab * (2 * K : ℕ) * W with hZ
  have hZ0 : 0 < Z := by
    have : (0 : ℝ) < (2 * K : ℕ) := by exact_mod_cast (by omega : 0 < 2 * K)
    positivity
  set c₁ := Ab / ((CV (2 * K) (dirs nv) + 1) * 2 ^ (U + 1) * C5 K W ^ p) with hc₁
  have hc0 : 0 < c₁ := by positivity
  set a₁ := (|Real.log (Z / (2 * c₁))| + p) / Real.log 2 with ha₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a₁ := by positivity
  set x := 8 * ((nv * U : ℕ) : ℝ) * (a₁ + 1) with hx
  have hnvU : (0 : ℝ) < (nv * U : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < nv) (by omega : 0 < U)
  have hx0 : 0 < x := by positivity
  set C := ((nv * U : ℕ) : ℝ) * (a₁ + 1) * (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) with hC
  refine ⟨C, Real.exp (-1), by positivity, Real.exp_pos _, fun ε hε hε0 => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (Real.exp_le_one_iff.2 (by norm_num))
  set ℓ := Real.log (1 / ε) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv]
    have := Real.log_le_log hε hε0
    rw [Real.log_exp] at this; linarith
  set e := c₁ * ε ^ p with he
  have he0 : 0 < e := by positivity
  set J := ⌈Real.logb 2 (Z / (2 * e))⌉₊ with hJ
  set n₀ := ⌈2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2⌉₊ with hn₀
  refine ⟨nv, J, n₀, e, ?_, ?_⟩
  · -- the count
    have hJ1 : (J : ℝ) ≤ (a₁ + 1) * ℓ := by
      have h1 : Real.logb 2 (Z / (2 * e)) ≤ a₁ * ℓ := by
        have e1 : Z / (2 * e) = Z / (2 * c₁) * (1 / ε) ^ p := by
          rw [he, one_div, inv_pow]; field_simp
        rw [Real.logb, e1, Real.log_mul (by positivity) (by positivity), Real.log_pow, ha₁,
          div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hl2.le
        have := le_abs_self (Real.log (Z / (2 * c₁)))
        have h3 := abs_nonneg (Real.log (Z / (2 * c₁)))
        nlinarith
      have h2 : (J : ℝ) ≤ a₁ * ℓ + 1 := by
        rcases le_total 0 (Real.logb 2 (Z / (2 * e))) with h | h
        · exact (Nat.ceil_lt_add_one h).le.trans (by linarith)
        · rw [hJ, Nat.ceil_eq_zero.2 h]; push_cast; positivity
      linarith
    have hlog : Real.log (8 * (nv * U * J : ℕ)) ≤ (x + 1) * ℓ := by
      rcases Nat.eq_zero_or_pos J with h | h
      · rw [h]; simp; positivity
      · have hJ0 : (0 : ℝ) < J := by exact_mod_cast h
        have h1 : (8 : ℝ) * (nv * U * J : ℕ) ≤ x * ℓ := by
          rw [Nat.cast_mul (nv * U) J, hx]
          calc (8 : ℝ) * (((nv * U : ℕ) : ℝ) * J) ≤ 8 * (((nv * U : ℕ) : ℝ) * ((a₁ + 1) * ℓ)) := by
                gcongr
            _ = _ := by ring
        have h2 : (0 : ℝ) < 8 * (nv * U * J : ℕ) := by
          rw [Nat.cast_mul (nv * U) J]; positivity
        refine (Real.log_le_log h2 h1).trans ?_
        rw [Real.log_mul hx0.ne' (by positivity)]
        have h3 := Real.log_le_sub_one_of_pos hx0
        have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < ℓ)
        nlinarith
    have hq : (1 : ℝ) ≤ 1 / ε ^ (4 * K - 2) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hε.le hε1
    have hn1 : (n₀ : ℝ) ≤ (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ *
        (1 / ε ^ (4 * K - 2)) := by
      have h1 : 2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2 ≤
          2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) := by
        have e2 : (κ * e) ^ 2 = κ ^ 2 * c₁ ^ 2 * ε ^ (4 * K - 2) := by
          rw [he, mul_pow, mul_pow, ← pow_mul, show p * 2 = 4 * K - 2 by omega]; ring
        rw [e2]
        calc _ ≤ 2 * σ ^ 2 * ((x + 1) * ℓ) / (κ ^ 2 * c₁ ^ 2 * ε ^ (4 * K - 2)) := by gcongr
          _ = _ := by field_simp
      have h0 : 0 ≤ 2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) := by
        positivity
      have h2 : (n₀ : ℝ) ≤ 2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) + 1 := by
        rcases le_total 0 (2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2) with h | h
        · exact (Nat.ceil_lt_add_one h).le.trans (by linarith)
        · rw [hn₀, Nat.ceil_eq_zero.2 h]; push_cast; linarith
      have h5 := one_le_mul_of_one_le_of_one_le hℓ1 hq
      have e5 : (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ * (1 / ε ^ (4 * K - 2)) =
          2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) +
            ℓ * (1 / ε ^ (4 * K - 2)) := by ring
      rw [e5]; linarith
    rw [Nat.cast_mul, Nat.cast_mul (nv * U) J]
    calc ((nv * U : ℕ) : ℝ) * J * n₀ ≤ ((nv * U : ℕ) : ℝ) * ((a₁ + 1) * ℓ) *
          ((2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ * (1 / ε ^ (4 * K - 2))) := by gcongr
      _ = _ := by rw [hC]; ring
  · intro Ω _ Pr _ P hP ξ hind hm hlaw
    set δ := (ε / C5 K W) ^ p with hδ
    have hC0 : 0 < C5 K W := by linarith
    have hδ0 : 0 < δ := by positivity
    have hεC : ε / C5 K W ≤ 1 := (div_le_one hC0).2 (hε1.trans hC5)
    have hδ1 : δ ≤ 1 := pow_le_one₀ (by positivity) hεC
    have hle : CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab ≤ δ := by
      have e1 : CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab =
          CV (2 * K) (dirs nv) / (CV (2 * K) (dirs nv) + 1) * δ := by
        rw [he, hc₁, hδ, div_pow]; field_simp
      rw [e1]
      exact mul_le_of_le_one_left hδ0.le ((div_le_one (by linarith)).2 (by linarith))
    have h := upper_finite hK hU (a := a) hκ hσ hR hA he0 hnv.ge (dirs_ok nv).1 (dirs_ok nv).2
      (steps_enough hZ0 he0) (Nat.le_ceil _) hδ0 hδ1 hle hP hind hm hlaw
    have e2 : C5 K W * δ ^ (1 / (2 * K - 1 : ℝ)) = ε := by
      have e3 : (2 * K - 1 : ℝ) = ((p : ℕ) : ℝ) := by rw [hp, Nat.cast_sub (by omega)]; push_cast; ring
      rw [e3, hδ, one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
      field_simp
    rw [e2] at h
    exact h

end Upper

/-! ## The lower bound for adaptive designs -/

section Lower
open MeasureTheory ProbabilityTheory V77Seq
open scoped NNReal

variable {U : ℕ} {Sd : Type} [MeasurableSpace Sd]

/-- A design.  The history before date `n` is a seed and the pricing errors seen so far.  At each date
the supervisor sets one rate per unit and, after seeing the pricing error `x`, keeps it or replaces it
by a value in `[-Ā, Ā]`.  Replacements and rates are functions of the history. -/
structure Design (Sd : Type) [MeasurableSpace Sd] (U : ℕ) (Ab : ℝ) where
  rate : ∀ n, Fin U → Hist Sd n → ℝ
  rate_nonneg : ∀ n u h, 0 ≤ rate n u h
  rate_meas : ∀ n u, Measurable (rate n u)
  put : ∀ n, Hist Sd n × ℝ → ℝ
  put_meas : ∀ n, Measurable (put n)
  put_ok : ∀ n h x, put n (h, x) = x ∨ |put n (h, x)| ≤ Ab

variable {Ab : ℝ}

/-- The pricing error (after replacement) `i+1` dates before date `n`, `0` if that is before the start
of the current record.  Records have `T` dates and start from rest. -/
def past (T : ℕ) (D : Design Sd U Ab) : ∀ n, Hist Sd n → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun h i => if (n + 1) % T = 0 then 0 else
      match i with
      | 0 => D.put n h
      | i + 1 => past T D n h.1 i

lemma past_meas (T : ℕ) (D : Design Sd U Ab) : ∀ n i, Measurable fun h : Hist Sd n => past T D n h i
  | 0, _ => measurable_const
  | n + 1, i => by
    by_cases hT : (n + 1) % T = 0
    · simp only [past, hT, ite_true]; exact measurable_const
    · cases i with
      | zero => simp only [past, hT, ite_false]; exact D.put_meas n
      | succ i =>
        simp only [past, hT, ite_false]
        exact (past_meas T D n i).comp (measurable_fst : Measurable (Prod.fst : Hist Sd n × ℝ → _))

/-- Conditional mean of the pricing error at date `n`: `a x_{n-1} + κ Σ_u soft(q_u, θ_u)`,
`q_u = Σ_i k^u_i x_{n-1-i}`. -/
noncomputable def mean (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab) (n : ℕ)
    (h : Hist Sd n) : ℝ :=
  a * past T D n h 0 + κ * ∑ u, soft (∑ i ∈ range n, k u i * past T D n h i) (D.rate n u h)

lemma soft_lip {θ : ℝ} (hθ : 0 ≤ θ) (x y : ℝ) : |soft x θ - soft y θ| ≤ |x - y| := by
  rw [soft_eq hθ, soft_eq hθ]; exact (V77Cons.dead_soft hθ).lip x y

lemma soft_abs {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : |soft x θ| ≤ |x| := by
  have := soft_lip hθ x 0
  have h0 : soft 0 θ = 0 := by simp [soft]
  rwa [h0, sub_zero, sub_zero] at this

lemma mean_meas (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab) (n : ℕ) :
    Measurable (mean T a κ k D n) := by
  have e : mean T a κ k D n = fun h => a * past T D n h 0 +
      κ * ∑ u, V77KinkCurve.resp (∑ i ∈ range n, k u i * past T D n h i) (D.rate n u h)
        (D.rate n u h) := by
    funext h; unfold mean; congr 2
    exact sum_congr rfl fun u _ => soft_eq (D.rate_nonneg n u h) _
  rw [e]
  have hq : ∀ u, Measurable fun h : Hist Sd n => ∑ i ∈ range n, k u i * past T D n h i := fun u =>
    Finset.measurable_sum _ fun i _ => (past_meas T D n i).const_mul _
  refine ((past_meas T D n 0).const_mul a).add ((Finset.measurable_sum _ fun u _ => ?_).const_mul κ)
  unfold V77KinkCurve.resp
  exact (((hq u).sub (D.rate_meas n u)).max measurable_const).sub
    (((hq u).neg.sub (D.rate_meas n u)).max measurable_const)

lemma flow_abs {k : ℕ → ℝ} {n : ℕ} {x : ℕ → ℝ} {M : ℝ} (hx : ∀ i, |x i| ≤ M) :
    |∑ i ∈ range n, k i * x i| ≤ (∑ i ∈ range n, |k i|) * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

/-- **Lower bound, one date.** At every rate policy the two conditional means differ by at most
`κ ‖Δk‖₁ max |x_s|`, given the past. -/
theorem mean_gap (T : ℕ) (a : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (k k' : Fin U → ℕ → ℝ) (D : Design Sd U Ab)
    (n : ℕ) (h : Hist Sd n) {M : ℝ} (hM : ∀ i, |past T D n h i| ≤ M) :
    |mean T a κ k D n h - mean T a κ k' D n h| ≤
      κ * (∑ u, ∑ i ∈ range n, |k u i - k' u i|) * M := by
  have e : mean T a κ k D n h - mean T a κ k' D n h = κ * ∑ u,
      (soft (∑ i ∈ range n, k u i * past T D n h i) (D.rate n u h) -
        soft (∑ i ∈ range n, k' u i * past T D n h i) (D.rate n u h)) := by
    unfold mean; rw [sum_sub_distrib]; ring
  rw [e, abs_mul, abs_of_nonneg hκ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hκ
  rw [sum_mul]
  refine sum_le_sum fun u _ => (soft_lip (D.rate_nonneg n u h) _ _).trans ?_
  rw [← sum_sub_distrib]
  simp only [← sub_mul]
  exact flow_abs hM

/-- Sum of squared news since the start of the current record, under kernels `k`. -/
noncomputable def news (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab) :
    ∀ n, Hist Sd n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun h => if (n + 1) % T = 0 then 0 else
      news T a κ k D n h.1 + (h.2 - mean T a κ k D n h.1) ^ 2

lemma news_nonneg (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab) :
    ∀ n h, 0 ≤ news T a κ k D n h
  | 0, _ => le_rfl
  | n + 1, h => by
    unfold news; split_ifs
    · exact le_rfl
    · exact add_nonneg (news_nonneg T a κ k D n h.1) (sq_nonneg _)

lemma news_meas (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab) :
    ∀ n, Measurable (news T a κ k D n)
  | 0 => measurable_const
  | n + 1 => by
    by_cases hT : (n + 1) % T = 0
    · have : news T a κ k D (n + 1) = fun _ => 0 := by funext h; simp [news, hT]
      rw [this]; exact measurable_const
    · have : news T a κ k D (n + 1) = fun h : Hist Sd n × ℝ =>
          news T a κ k D n h.1 + (h.2 - mean T a κ k D n h.1) ^ 2 := by
        funext h; simp [news, hT]
      rw [this]
      exact ((news_meas T a κ k D n).comp measurable_fst).add
        ((measurable_snd.sub ((mean_meas T a κ k D n).comp measurable_fst)).pow_const 2)

/-- **Lower bound, the path.** `|x_s| ≤ Ā + (Σ news²)^{1/2}/m` throughout a record, for every design. -/
theorem path_bound {T : ℕ} {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {k : Fin U → ℕ → ℝ} {Kb m : ℝ}
    (hk : ∀ n, ∑ u, ∑ i ∈ range n, |k u i| ≤ Kb) (hm : 0 < m) (hst : a + κ * Kb ≤ 1 - m)
    (hA : 0 ≤ Ab) (D : Design Sd U Ab) : ∀ n (h : Hist Sd n) i,
      |past T D n h i| ≤ Ab + √(news T a κ k D n h) / m := by
  intro n
  induction n with
  | zero => intro h i; simp only [past, abs_zero]; positivity
  | succ n ih =>
    intro h i
    by_cases hT : (n + 1) % T = 0
    · simp only [past, hT, ite_true, abs_zero]; positivity
    have e1 : news T a κ k D (n + 1) h = news T a κ k D n h.1 + (h.2 - mean T a κ k D n h.1) ^ 2 := by
      simp [news, hT]
    have h0 := news_nonneg T a κ k D n h.1
    set G := news T a κ k D n h.1
    set z := h.2 - mean T a κ k D n h.1 with hz
    have s1 : √G ≤ √(G + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
    have s2 : |z| ≤ √(G + z ^ 2) := Real.abs_le_sqrt (by linarith)
    rw [e1]
    have hmono : Ab + √G / m ≤ Ab + √(G + z ^ 2) / m := by gcongr
    cases i with
    | succ i => simp only [past, hT, ite_false]; exact (ih h.1 i).trans hmono
    | zero =>
      simp only [past, hT, ite_false]
      rcases D.put_ok n h.1 h.2 with hp | hp
      · have hp' : D.put n h = h.2 := hp
        rw [hp']
        set M := Ab + √G / m
        have hM0 : 0 ≤ M := by positivity
        have hKb : 0 ≤ Kb := by simpa using hk 0
        have hmean : |mean T a κ k D n h.1| ≤ (1 - m) * M := by
          unfold mean
          have b1 : |∑ u, soft (∑ i ∈ range n, k u i * past T D n h.1 i) (D.rate n u h.1)| ≤ Kb * M := by
            refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
              (mul_le_mul_of_nonneg_right (hk n) hM0))
            rw [sum_mul]
            exact sum_le_sum fun u _ => (soft_abs (D.rate_nonneg n u h.1) _).trans (flow_abs (ih h.1))
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hκ]
          calc a * |past T D n h.1 0| + κ * _ ≤ a * M + κ * (Kb * M) := by
                gcongr; exact ih h.1 0
            _ = (a + κ * Kb) * M := by ring
            _ ≤ _ := by gcongr
        have hx : h.2 = mean T a κ k D n h.1 + z := by rw [hz]; ring
        have h1 : |h.2| ≤ (1 - m) * M + √(G + z ^ 2) := by
          rw [hx]; exact (abs_add_le _ _).trans (add_le_add hmean s2)
        have hm1 : m ≤ 1 := by nlinarith [mul_nonneg hκ hKb]
        have h2 : (1 - m) * M ≤ (1 - m) * (Ab + √(G + z ^ 2) / m) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
        have h3 : (1 - m) * (Ab + √(G + z ^ 2) / m) + √(G + z ^ 2) =
            (1 - m) * Ab + √(G + z ^ 2) / m := by field_simp; ring
        nlinarith
      · have hp' : |D.put n h| ≤ Ab := hp
        exact hp'.trans (le_add_of_nonneg_right (by positivity))

/-- `E[Σ news²] ≤ T σ²` at every date. -/
lemma news_int {T : ℕ} (hT : 1 ≤ T) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Design Sd U Ab)
    {ρ : Measure Sd} [IsProbabilityMeasure ρ] (v : ℝ≥0) : ∀ n,
    Integrable (news T a κ k D n) (law ρ v (mean T a κ k D) n) ∧
      ∫ h, news T a κ k D n h ∂(law ρ v (mean T a κ k D) n) ≤ (n % T : ℕ) * v := by
  have hmm := mean_meas T a κ k D
  intro n
  have := law_prob (ρ := ρ) (v := v) hmm n
  induction n with
  | zero => exact ⟨integrable_const (0 : ℝ), by simp [news]⟩
  | succ n ih =>
    have hP := law_prob (ρ := ρ) (v := v) hmm n
    obtain ⟨i1, i2⟩ := ih hP
    by_cases hT0 : (n + 1) % T = 0
    · have e : news T a κ k D (n + 1) = fun _ => 0 := by funext h; simp [news, hT0]
      rw [e]; exact ⟨integrable_const _, by simp [hT0]⟩
    have hmod : (n + 1) % T = n % T + 1 := by
      have h1 : n % T < T := Nat.mod_lt _ (by omega)
      rcases Nat.lt_or_ge (n % T + 1) T with h | h
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h]
      · exfalso; apply hT0
        rw [← Nat.mod_add_mod, show n % T + 1 = T by omega, Nat.mod_self]
    have hstep := meas_step (m := mean T a κ k D) hmm n
    set μ := (law ρ v (mean T a κ k D) n).prod (gaussianReal 0 v)
    have hcomp : ∀ p : Hist Sd n × ℝ, news T a κ k D (n + 1) (p.1, mean T a κ k D n p.1 + p.2) =
        news T a κ k D n p.1 + p.2 ^ 2 := fun p => by simp [news, hT0]
    have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
    have j1 : Integrable (fun p : Hist Sd n × ℝ => news T a κ k D n p.1) μ := i1.comp_fst _
    have j2 : Integrable (fun p : Hist Sd n × ℝ => p.2 ^ 2) μ := hsq.comp_snd _
    have hM := news_meas T a κ k D (n + 1)
    constructor
    · show Integrable _ (μ.map _)
      refine (integrable_map_measure hM.aestronglyMeasurable hstep.aemeasurable).2 ?_
      exact (j1.add j2).congr (Filter.Eventually.of_forall fun p => (hcomp p).symm)
    · have h1 : ∫ h, news T a κ k D (n + 1) h ∂(law ρ v (mean T a κ k D) (n + 1)) =
          ∫ p, news T a κ k D (n + 1) (p.1, mean T a κ k D n p.1 + p.2) ∂μ :=
        integral_map hstep.aemeasurable hM.aestronglyMeasurable
      rw [h1]
      simp only [hcomp]
      have k1 : ∫ p : Hist Sd n × ℝ, news T a κ k D n p.1 ∂μ =
          ∫ h, news T a κ k D n h ∂(law ρ v (mean T a κ k D) n) := by
        have := integral_fun_fst (μ := law ρ v (mean T a κ k D) n) (ν := gaussianReal 0 v)
          (f := news T a κ k D n)
        simpa using this
      have k2 : ∫ p : Hist Sd n × ℝ, p.2 ^ 2 ∂μ = v := by
        have := integral_fun_snd (μ := law ρ v (mean T a κ k D) n) (ν := gaussianReal 0 v)
          (f := fun x : ℝ => x ^ 2)
        have hv : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = v := by
          have h2 := variance_id_gaussianReal (μ := 0) (v := v)
          rw [variance_eq_integral measurable_id.aemeasurable] at h2
          simpa using h2
        rw [hv] at this; simpa using this
      rw [integral_add j1 j2, k1, k2, hmod]; push_cast; linarith

/-- **Lower bound, the divergence.** After `n` dates, `KL ≤ n (κ B)² (Ā² + Tσ²/m²)/σ²`, where `B`
bounds the `ℓ¹` distance of the kernels, summed over units. -/
theorem kl_bound {T : ℕ} (hT : 1 ≤ T) {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {k k' : Fin U → ℕ → ℝ}
    {Kb B m : ℝ} (hk : ∀ n, ∑ u, ∑ i ∈ range n, |k u i| ≤ Kb) (hm : 0 < m)
    (hst : a + κ * Kb ≤ 1 - m) (hB : ∀ n, ∑ u, ∑ i ∈ range n, |k u i - k' u i| ≤ B)
    (hA : 0 ≤ Ab) (D : Design Sd U Ab) {ρ : Measure Sd} [IsProbabilityMeasure ρ] {v : ℝ≥0}
    (hv : v ≠ 0) (n : ℕ) :
    Integrable (llrS v (mean T a κ k D) (mean T a κ k' D) n) (law ρ v (mean T a κ k D) n) ∧
    ∫ h, llrS v (mean T a κ k D) (mean T a κ k' D) n h ∂(law ρ v (mean T a κ k D) n) ≤
      n * ((κ * B) ^ 2 * (Ab ^ 2 + T * v / m ^ 2) / v) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hmm := mean_meas T a κ k D
  have hmm' := mean_meas T a κ k' D
  have hpt : ∀ i h, (mean T a κ k D i h - mean T a κ k' D i h) ^ 2 ≤
      (κ * B) ^ 2 * (2 * (Ab ^ 2 + news T a κ k D i h / m ^ 2)) := fun i h => by
    have hG := news_nonneg T a κ k D i h
    set M := Ab + √(news T a κ k D i h) / m
    have hM0 : 0 ≤ M := by positivity
    have h1 := mean_gap T a hκ k k' D i h (path_bound ha hκ hk hm hst hA D i h)
    have h2 : |mean T a κ k D i h - mean T a κ k' D i h| ≤ κ * B * M :=
      h1.trans (by gcongr; exact hB i)
    have h3 : M ^ 2 ≤ 2 * (Ab ^ 2 + news T a κ k D i h / m ^ 2) := by
      have e : news T a κ k D i h / m ^ 2 = (√(news T a κ k D i h) / m) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hG]
      rw [e]; nlinarith [sq_nonneg (Ab - √(news T a κ k D i h) / m)]
    calc _ = |mean T a κ k D i h - mean T a κ k' D i h| ^ 2 := (sq_abs _).symm
      _ ≤ (κ * B * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = (κ * B) ^ 2 * M ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hint : ∀ i, Integrable (fun h => (κ * B) ^ 2 * (2 * (Ab ^ 2 + news T a κ k D i h / m ^ 2)))
      (law ρ v (mean T a κ k D) i) := fun i => by
    have := law_prob (ρ := ρ) (v := v) hmm i
    exact ((((integrable_const _).add ((news_int hT a κ k D v i).1.div_const _)).const_mul 2).const_mul _)
  have hgm : ∀ i, Measurable fun h => mean T a κ k D i h - mean T a κ k' D i h :=
    fun i => (hmm i).sub (hmm' i)
  have hsqi : ∀ i, Integrable (fun h => (mean T a κ k D i h - mean T a κ k' D i h) ^ 2)
      (law ρ v (mean T a κ k D) i) := fun i =>
    (hint i).mono' ((hgm i).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt i h)
  have hL : ∀ i, MemLp (fun h => mean T a κ k D i h - mean T a κ k' D i h) 2
      (law ρ v (mean T a κ k D) i) := fun i =>
    (memLp_two_iff_integrable_sq (hgm i).aestronglyMeasurable).2 (hsqi i)
  obtain ⟨h1, h2⟩ := V77Cons.kl_sum (ρ := ρ) hv hmm hmm' hL n
  refine ⟨h1, ?_⟩
  rw [h2]
  have hone : ∀ i, (∫ h, (mean T a κ k D i h - mean T a κ k' D i h) ^ 2
      ∂(law ρ v (mean T a κ k D) i)) / (2 * v) ≤ (κ * B) ^ 2 * (Ab ^ 2 + T * v / m ^ 2) / v := by
    intro i
    have := law_prob (ρ := ρ) (v := v) hmm i
    have b1 := integral_mono (hsqi i) (hint i) (hpt i)
    have hn := news_int (ρ := ρ) hT a κ k D v i
    rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) (hn.1.div_const _),
      integral_const, probReal_univ, one_smul, integral_div] at b1
    have b2 : ∫ h, news T a κ k D i h ∂(law ρ v (mean T a κ k D) i) ≤ T * v := by
      refine hn.2.trans ?_
      have : (i % T : ℕ) ≤ T := (Nat.mod_lt _ (by omega)).le
      gcongr
    rw [div_le_iff₀ (by positivity)]
    refine b1.trans ?_
    calc _ ≤ (κ * B) ^ 2 * (2 * (Ab ^ 2 + T * v / m ^ 2)) := by gcongr
      _ = _ := by field_simp
  refine (sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ### The hard pair as populations -/

lemma atoms_fin {K : ℕ} (r w : Fin K → ℝ) : IsFiniteMeasure (atoms r w) := by
  unfold atoms
  have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (r i)) := fun i =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

lemma le_rho_fin {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Adm f) : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ rho μ ν := by
  refine le_csSup ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hg.1 x))
  have h2 := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hg.1 x))
  rw [Real.norm_eq_abs, one_mul] at h1 h2
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- One unit `μ`, all others empty. -/
noncomputable def solo (hU : 1 ≤ U) (μ : Measure ℝ) (u : Fin U) : Measure ℝ :=
  if u = ⟨0, hU⟩ then μ else 0

lemma solo_pop (hU : 1 ≤ U) {K : ℕ} {W R : ℝ} (hR : 0 ≤ R) {μ : Measure ℝ} (h : Cls K W R μ) :
    InPop K W R (solo hU μ) := by
  obtain ⟨r, w, hr, hw, hW, rfl⟩ := h
  refine ⟨fun u i => if u = ⟨0, hU⟩ then r i else 0, fun u i => if u = ⟨0, hU⟩ then w i else 0,
    fun u i => ?_, fun u i => ?_, ?_, fun u => ?_⟩
  · beta_reduce; split_ifs
    · exact hr i
    · exact ⟨le_rfl, hR⟩
  · beta_reduce; split_ifs
    · exact hw i
    · exact le_rfl
  · rw [sum_eq_single ⟨0, hU⟩ (fun u _ hu => by simp [hu]) (fun h => (h (mem_univ _)).elim)]
    simpa using hW
  · unfold solo; split_ifs with hu
    · simp [hu]
    · simp [atoms, hu]

lemma solo_ker (hU : 1 ≤ U) (μ : Measure ℝ) (F : (ℕ → ℝ) → ℝ) (hF : F (fun _ => 0) = 0) :
    ∑ u, F (ker (solo hU μ u)) = F (ker μ) := by
  rw [sum_eq_single ⟨0, hU⟩ (fun u _ hu => ?_) (fun h => (h (mem_univ _)).elim)]
  · simp [solo]
  · have : ker (solo hU μ u) = fun _ => 0 := by funext j; simp [solo, hu, ker]
    rw [this, hF]

/-- An estimate cannot be within `ε` of both populations when `2ε < W h`. -/
lemma not_both (hU : 1 ≤ U) {K : ℕ} (hK : 1 ≤ K) {W h ε : ℝ} (hW : 0 ≤ W) (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 2 * ε < W * h) {Q : Fin U → Measure ℝ} (hQ : ∀ u, IsFiniteMeasure (Q u))
    (h1 : dPop Q (solo hU (M1 K W h)) ≤ ε) (h0 : dPop Q (solo hU (M0 K W h)) ≤ ε) : False := by
  obtain ⟨σ, hσ⟩ := (dPop_le_iff hU).1 h1
  obtain ⟨τ, hτ⟩ := (dPop_le_iff hU).1 h0
  set u := σ.symm ⟨0, hU⟩ with hu
  have a1 := hσ u
  have a0 := hτ u
  have e1 : solo hU (M1 K W h) (σ u) = M1 K W h := by simp [solo, hu]
  rw [e1] at a1
  have f1 : IsFiniteMeasure (M1 K W h) := atoms_fin _ _
  have f0 : IsFiniteMeasure (solo hU (M0 K W h) (τ u)) := by
    unfold solo; split_ifs
    · exact atoms_fin _ _
    · infer_instance
  have := hQ u
  have tri : rho (M1 K W h) (solo hU (M0 K W h) (τ u)) ≤ 2 * ε := by
    refine rho_le fun f hf => ?_
    have hf' : Adm fun x => -f x := ⟨fun x => by rw [abs_neg]; exact hf.1 x, fun x y => by
      rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hf.2 x y⟩
    have b1 := (le_rho_fin (μ := Q u) (ν := M1 K W h) hf').trans a1
    have b0 := (le_rho_fin (μ := Q u) (ν := solo hU (M0 K W h) (τ u)) hf).trans a0
    rw [integral_neg, integral_neg] at b1
    linarith
  by_cases hτu : τ u = ⟨0, hU⟩
  · have e0 : solo hU (M0 K W h) (τ u) = M0 K W h := by simp [solo, hτu]
    rw [e0] at tri
    linarith [pair_dist hK hW hh hh1]
  · have e0 : solo hU (M0 K W h) (τ u) = 0 := by simp [solo, hτu]
    have hone : Adm fun _ => (1 : ℝ) := ⟨by simp, by simp⟩
    have b := (le_rho_fin (μ := M1 K W h) (ν := solo hU (M0 K W h) (τ u)) hone).trans tri
    rw [(pair_mass hK hW).1, e0] at b
    simp only [integral_zero_measure, sub_zero] at b
    nlinarith

/-- The kernel of a unit decays: `k_j ≤ W r̄^j`. -/
lemma ker_decay {K : ℕ} {W R : ℝ} (hR : 0 ≤ R) {μ : Measure ℝ} (h : Cls K W R μ) (j : ℕ) :
    |ker μ j| ≤ W * R ^ j := by
  obtain ⟨r, w, hr, hw, hW, rfl⟩ := h
  unfold ker
  rw [integral_atoms hw, abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hr i).1 _))]
  calc ∑ i, w i * r i ^ j ≤ ∑ i, w i * R ^ j := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).1 (hr i).2 j) (hw i)
    _ = (∑ i, w i) * R ^ j := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (pow_nonneg hR _)

/-- **Lower bound.** There are `c, ε₀ > 0` such that for `ε ≤ ε₀` every design with `N` records of `T`
dates, whatever its rates, replacements and private randomization, and every estimator that has
`P(d ≤ ε) ≥ 3/4` for every population of the class need `N ≥ c ε^{-(4K-2)}`. -/
theorem lower_rate {K : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) {T : ℕ} (hT : 1 ≤ T) {a κ σ W R m : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hA : 0 ≤ Ab) : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (N : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Design Sd U Ab)
      (Ph : Hist Sd (N * T) → Fin U → Measure ℝ), (∀ h u, IsFiniteMeasure (Ph h u)) →
      (∀ P, InPop K W R P → MeasurableSet {h | dPop (Ph h) P ≤ ε}) →
      (∀ P, InPop K W R P → 3 / 4 ≤ (law ρ (σ ^ 2).toNNReal
        (mean T a κ (fun u => ker (P u)) D) (N * T)).real {h | dPop (Ph h) P ≤ ε}) →
      c * (1 / ε ^ (4 * K - 2)) ≤ N := by
  set p := 2 * K - 1 with hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have h1R : 0 < 1 - R := by linarith
  have hD : 0 < DD K W R := by unfold DD; positivity
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set X := Ab ^ 2 + T * σ ^ 2 / m ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  set c := Real.log (4 / 3) * σ ^ 2 / (T * (κ * DD K W R) ^ 2 * X * (3 / W) ^ (4 * K - 2)) with hc
  refine ⟨c, W * R / (3 * p), by positivity, by positivity, ?_⟩
  intro ε hε hε0 N Sd _ ρ _ D Ph hfin hmeas hsucc
  set h := 3 * ε / W with hh
  have hh0 : 0 < h := by positivity
  have hph : (p : ℝ) * h ≤ R := by
    rw [le_div_iff₀ (by positivity)] at hε0
    rw [hh, mul_div_assoc', div_le_iff₀ hW]; linarith
  have hh1 : h ≤ 1 := by nlinarith
  have hWh : 2 * ε < W * h := by rw [hh, mul_div_cancel₀ _ hW.ne']; linarith
  have c1 := M1_cls hK hW.le hh0.le hph
  have c0 := M0_cls hK hW.le hh0.le hph
  have P1 := solo_pop hU hR0.le c1
  have P0 := solo_pop hU hR0.le c0
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h0
    have h0' : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hvv, h0] at h0'; simp at h0'
  set k1 : Fin U → ℕ → ℝ := fun u => ker (solo hU (M1 K W h) u)
  set k0 : Fin U → ℕ → ℝ := fun u => ker (solo hU (M0 K W h) u)
  have hgeo : ∀ n, ∑ i ∈ range n, R ^ i ≤ 1 / (1 - R) := fun n => by
    have hs := summable_geometric_of_lt_one hR0.le hR1
    have := hs.sum_le_tsum (range n) (fun i _ => by positivity)
    rwa [tsum_geometric_of_lt_one hR0.le hR1, ← one_div] at this
  have hKb : ∀ n, ∑ u, ∑ i ∈ range n, |k1 u i| ≤ W / (1 - R) := fun n => by
    have := solo_ker hU (M1 K W h) (fun k => ∑ i ∈ range n, |k i|) (by simp)
    rw [this]
    refine (sum_le_sum fun i _ => ker_decay hR0.le c1 i).trans ?_
    rw [← mul_sum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hgeo n) hW.le
  have hB : ∀ n, ∑ u, ∑ i ∈ range n, |k1 u i - k0 u i| ≤ DD K W R * h ^ p := fun n => by
    rw [sum_eq_single ⟨0, hU⟩ (fun u _ hu => by simp [k1, k0, solo, hu, ker])
      (fun h => (h (mem_univ _)).elim)]
    obtain ⟨-, s1, s2⟩ := kernel_bound hK hW.le hh0.le hR1 hph
    refine le_trans ?_ s2
    have := s1.sum_le_tsum (range n) (fun i _ => abs_nonneg _)
    simpa [k1, k0, solo, ker] using this
  have hKL := kl_bound (k := k1) (k' := k0) hT ha hκ.le hKb hm
    (by rwa [mul_div_assoc] at hst) hB hA D (ρ := ρ) hv (N * T)
  have hneed := V77Cons.kl_needed (ρ := ρ) hv (mean_meas T a κ k1 D) (mean_meas T a κ k0 D) (N * T)
    hKL.1 (hmeas _ P0) (by
      have s1 := hsucc _ P1
      have s0 := hsucc _ P0
      have pr1 := law_prob (ρ := ρ) (v := (σ ^ 2).toNNReal) (mean_meas T a κ k1 D) (N * T)
      have pr0 := law_prob (ρ := ρ) (v := (σ ^ 2).toNNReal) (mean_meas T a κ k0 D) (N * T)
      have t0 := probReal_compl_eq_one_sub (μ := law ρ (σ ^ 2).toNNReal (mean T a κ k0 D) (N * T))
        (hmeas _ P0)
      have t1 := probReal_compl_eq_one_sub (μ := law ρ (σ ^ 2).toNNReal (mean T a κ k1 D) (N * T))
        (hmeas _ P1)
      have t2 : (law ρ (σ ^ 2).toNNReal (mean T a κ k1 D) (N * T)).real
          {h' | dPop (Ph h') (solo hU (M0 K W h)) ≤ ε} ≤
          (law ρ (σ ^ 2).toNNReal (mean T a κ k1 D) (N * T)).real
            {h' | dPop (Ph h') (solo hU (M1 K W h)) ≤ ε}ᶜ :=
        measureReal_mono fun h' a0 a1 => not_both hU hK hW.le hh0 hh1 hWh (hfin h') a1 a0
      linarith)
  have hfinal := hneed.trans hKL.2
  rw [hvv, ← hX] at hfinal
  have e1 : (κ * (DD K W R * h ^ p)) ^ 2 = (κ * DD K W R) ^ 2 * (3 / W) ^ (4 * K - 2) *
      ε ^ (4 * K - 2) := by
    rw [hh, show 4 * K - 2 = p * 2 by omega, pow_mul, pow_mul, div_pow, div_pow, mul_pow]; ring
  rw [e1] at hfinal
  rw [hc, mul_one_div, div_div, div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hfinal
  push_cast at hfinal
  refine hfinal.trans (le_of_eq ?_)
  ring

/-! ### The records of the upper bound are records of this market -/

/-- If the supervisor puts the pricing errors `Ā τ^{L-1-c}` at the first `L` dates `c = 0, …, L-1` of
each record (`τ = τ(r)` may depend on the record `r`), then `i+1` dates before date `c ≤ L` of a
record the pricing error is `Ā τ^{L-c+i}`; at `c = L` it is `Ā τ^i`. -/
lemma past_placed {T L : ℕ} (hT : 1 ≤ T) (D : Design Sd U Ab) (τ : ℕ → ℝ)
    (hput : ∀ n p, n % T < L → D.put n p = Ab * τ (n / T) ^ (L - 1 - n % T)) :
    ∀ n (h : Hist Sd n), n % T ≤ L → ∀ i,
      past T D n h i = if i < n % T then Ab * τ (n / T) ^ (L - n % T + i) else 0 := by
  intro n
  induction n with
  | zero => intro h _ i; simp [past]
  | succ n ih =>
    intro h hL i
    by_cases h0 : (n + 1) % T = 0
    · simp [past, h0]
    have h1 : n % T < T := Nat.mod_lt _ (by omega)
    have hlt : n % T + 1 < T := by
      by_contra hcon
      apply h0
      rw [← Nat.mod_add_mod, show n % T + 1 = T by omega, Nat.mod_self]
    have hmod : (n + 1) % T = n % T + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
    have hdiv : (n + 1) / T = n / T := by
      have a1 := Nat.div_add_mod n T
      have a2 := Nat.div_add_mod (n + 1) T
      rw [hmod] at a2
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < T) (by omega)
    rw [hmod] at hL
    rw [hmod, hdiv]
    cases i with
    | zero =>
      simp only [past, h0, ite_false]
      rw [hput n h (by omega), ite_eq_left (Nat.succ_pos _)]
      congr 2; omega
    | succ i =>
      simp only [past, h0, ite_false]
      rw [ih h.1 (by omega) i]
      by_cases hi : i < n % T
      · rw [ite_eq_left hi, ite_eq_left (by omega)]; congr 2; omega
      · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- At date `L` of such a record, with the common rate `θ`, the conditional mean plus the news is the
`price` used in the upper bound. -/
theorem price_is_market {T L : ℕ} (hT : 1 ≤ T) (hL : 1 ≤ L) (a κ : ℝ) (P : Fin U → Measure ℝ)
    (D : Design Sd U Ab) (τ : ℕ → ℝ)
    (hput : ∀ n p, n % T < L → D.put n p = Ab * τ (n / T) ^ (L - 1 - n % T)) {n : ℕ}
    (hn : n % T = L) (h : Hist Sd n) {θ : ℝ} (hθ : ∀ u, D.rate n u h = θ) (ε : ℝ) :
    mean T a κ (fun u => ker (P u)) D n h + ε = price a κ L Ab (τ (n / T)) P θ ε := by
  have hp := past_placed hT D τ hput n h hn.le
  rw [hn] at hp
  simp only [Nat.sub_self, zero_add] at hp
  have hnL : L ≤ n := hn ▸ Nat.mod_le n T
  unfold mean price size
  rw [hp 0, ite_eq_left (by omega)]
  congr 3
  refine sum_congr rfl fun u _ => ?_
  rw [hθ u]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => ker (P u) j * (Ab * τ (n / T) ^ j)) L,
    ← sum_subset (range_mono hnL) fun i _ hi => by
      rw [hp i, ite_eq_right (by simpa using hi), mul_zero]]
  exact sum_congr rfl fun i hi => by rw [hp i, ite_eq_left (mem_range.1 hi)]

end Lower

end V77Unit
