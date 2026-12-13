import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Paper 1, Revision 95H, part 1: power series with absolutely summable coefficients

For the sampling rates in Online Supplement Proposition S20.1(i)-(ii) and Theorem S22.3(i). Everything here is algebra
of real power series and finite sums; no complex analysis is used.

* `pn s M f`: the weighted sum `∑_{m < M} |f_m| s^m`; it is submultiplicative (`pn_mul`).
* `quot_close`: the coefficients of `N'/D'` are close to those of `N/D` when `N', D'` are close to `N, D`.
* `inv_coeff_bound`: if the lower triangular Toeplitz form of `D(R z)` is at least `η`, the coefficients of `1/D` are
  at most `R^{-m}/η`.
-/

open Finset PowerSeries
open scoped BigOperators

namespace Paper1Revision95H

/-- Weighted absolute sum of the first `M` coefficients. -/
noncomputable def pn (s : ℝ) (M : ℕ) (f : ℝ⟦X⟧) : ℝ := ∑ m ∈ range M, |coeff m f| * s^m

theorem pn_nonneg {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (f : ℝ⟦X⟧) : 0 ≤ pn s M f :=
  sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg hs m)

theorem pn_add {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (f g : ℝ⟦X⟧) : pn s M (f+g) ≤ pn s M f+pn s M g := by
  unfold pn
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hs m)

theorem pn_neg (s : ℝ) (M : ℕ) (f : ℝ⟦X⟧) : pn s M (-f) = pn s M f := by
  unfold pn; simp

theorem pn_sub {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (f g : ℝ⟦X⟧) : pn s M (f-g) ≤ pn s M f+pn s M g := by
  rw [sub_eq_add_neg, ← pn_neg s M g]; exact pn_add hs M f (-g)

theorem pn_mul {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (f g : ℝ⟦X⟧) : pn s M (f*g) ≤ pn s M f*pn s M g := by
  classical
  let F : ℕ × ℕ → ℝ := fun p => |coeff p.1 f| * s^p.1*(|coeff p.2 g| * s^p.2)
  have hF (p : ℕ × ℕ) : 0 ≤ F p := by positivity
  have h1 : pn s M (f*g) ≤ ∑ m ∈ range M, ∑ p ∈ antidiagonal m, F p := by
    refine sum_le_sum fun m _ => ?_
    rw [coeff_mul]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hs m)).trans ?_
    rw [sum_mul]
    refine le_of_eq (sum_congr rfl fun p hp => ?_)
    rw [← mem_antidiagonal.mp hp, abs_mul, pow_add]; simp only [F]; ring
  refine h1.trans ?_
  rw [← sum_biUnion (fun i _ j _ hij => by
    rw [Function.onFun, disjoint_left]
    intro p hp hq
    exact hij ((mem_antidiagonal.mp hp).symm.trans (mem_antidiagonal.mp hq)))]
  unfold pn
  rw [sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF p
  obtain ⟨m, hm, hp⟩ := mem_biUnion.mp hp
  have h2 := mem_antidiagonal.mp hp
  rw [mem_range] at hm
  rw [mem_product, mem_range, mem_range]
  omega

theorem pn_le_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (M : ℕ) (f : ℝ⟦X⟧) : pn s M f ≤ pn 1 M f :=
  sum_le_sum fun m _ => by
    rw [one_pow]; exact mul_le_mul_of_nonneg_left (pow_le_one₀ hs hs1) (abs_nonneg _)

/-- **Quotients of close series are close.** -/
theorem quot_close {N N' D D' : ℝ⟦X⟧} (hD : constantCoeff D ≠ 0) (hD' : constantCoeff D' ≠ 0) {M : ℕ} {L Cc : ℝ}
    (hL : 0 < L)
    (h1 : pn 1 M D⁻¹ ≤ L) (h2 : pn 1 M (D'-D) ≤ 1/(2*L)) (h3 : pn 1 M (N*D⁻¹) ≤ Cc) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    pn s M (N'*D'⁻¹-N*D⁻¹) ≤ 2*L*(pn s M (N'-N)+Cc*pn s M (D'-D)) := by
  have e1 : D*D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD
  have e2 : D'*D'⁻¹ = 1 := PowerSeries.mul_inv_cancel D' hD'
  have i1 : D'⁻¹ = D⁻¹-D'⁻¹*((D'-D)*D⁻¹) := by
    have : D⁻¹-D'⁻¹*((D'-D)*D⁻¹) = D⁻¹-(D'*D'⁻¹)*D⁻¹+D'⁻¹*(D*D⁻¹) := by ring
    rw [this, e1, e2]; ring
  have i2 : N'*D'⁻¹-N*D⁻¹ = D'⁻¹*((N'-N)-(N*D⁻¹)*(D'-D)) := by
    have : D'⁻¹*((N'-N)-(N*D⁻¹)*(D'-D)) = N'*D'⁻¹-N*D'⁻¹-(D'*D'⁻¹)*(N*D⁻¹)+N*D'⁻¹*(D*D⁻¹) := by ring
    rw [this, e1, e2]; ring
  have p1 := pn_nonneg zero_le_one M D'⁻¹
  have hX : pn 1 M D'⁻¹ ≤ 2*L := by
    have q1 : pn 1 M D'⁻¹ ≤ pn 1 M D⁻¹+pn 1 M D'⁻¹*(pn 1 M (D'-D)*pn 1 M D⁻¹) := by
      conv_lhs => rw [i1]
      refine (pn_sub zero_le_one M _ _).trans (add_le_add le_rfl ((pn_mul zero_le_one M _ _).trans ?_))
      exact mul_le_mul_of_nonneg_left (pn_mul zero_le_one M _ _) p1
    have q2 : pn 1 M (D'-D)*pn 1 M D⁻¹ ≤ 1/2 := by
      calc _ ≤ 1/(2*L)*L := mul_le_mul h2 h1 (pn_nonneg zero_le_one M _) (by positivity)
        _ = 1/2 := by field_simp
    have q3 := mul_le_mul_of_nonneg_left q2 p1
    linarith
  rw [i2]
  refine (pn_mul hs M _ _).trans (mul_le_mul ((pn_le_one hs hs1 M _).trans hX) ?_ (pn_nonneg hs M _) (by positivity))
  refine (pn_sub hs M _ _).trans (add_le_add le_rfl ((pn_mul hs M _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right ((pn_le_one hs hs1 M _).trans h3) (pn_nonneg hs M _)

/-- The lower triangular Toeplitz form of the coefficients `d_k`. -/
noncomputable def triForm (d : ℕ → ℝ) (M : ℕ) (y : ℕ → ℝ) : ℝ := ∑ m ∈ range M, ∑ i ∈ range (m+1), d (m-i)*(y i*y m)

/-- **Coefficients of the reciprocal.** -/
theorem inv_coeff_bound {D : ℝ⟦X⟧} (hD : constantCoeff D ≠ 0) {R η : ℝ} (hη : 0 < η)
    (h : ∀ M y, η*∑ m ∈ range M, (y m)^2 ≤ triForm (fun k => coeff k D*R^k) M y) (m : ℕ) : |coeff m D⁻¹| * |R|^m ≤
    1/η := by
  let y : ℕ → ℝ := fun m => coeff m D⁻¹*R^m
  have hconv (m : ℕ) : ∑ i ∈ range (m+1), coeff (m-i) D*R^(m-i)*y i = if m = 0 then 1 else 0 := by
    have e1 : coeff m (D⁻¹*D) = if m = 0 then 1 else 0 := by
      rw [PowerSeries.inv_mul_cancel D hD, coeff_one]
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e1
    have e2 : ∑ i ∈ range (m+1), coeff (m-i) D*R^(m-i)*y i = R^m*∑ i ∈ range (m+1), coeff i D⁻¹*coeff (m-i) D := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      simp only [y]
      rw [show R^m = R^(m-i)*R^i by rw [← pow_add]; congr 1; omega]; ring
    rw [e2]
    simp only at e1
    rw [e1]
    split
    · next h0 => rw [h0]; simp
    · simp
  have hform : triForm (fun k => coeff k D*R^k) (m+1) y = y 0 := by
    unfold triForm
    have e3 (j : ℕ) : ∑ i ∈ range (j+1), coeff (j-i) D*R^(j-i)*(y i*y j) = (if j = 0 then 1 else 0)*y j := by
      rw [← hconv j, sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp only [e3]
    rw [sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h0 => absurd (mem_range.mpr (Nat.succ_pos m)) h0)]
    simp
  have h1 := h (m+1) y
  rw [hform] at h1
  have h0 : (y 0)^2 ≤ ∑ j ∈ range (m+1), (y j)^2 :=
    single_le_sum (f := fun j => (y j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.succ_pos m))
  have hm : (y m)^2 ≤ ∑ j ∈ range (m+1), (y j)^2 :=
    single_le_sum (f := fun j => (y j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self m))
  set Q := ∑ j ∈ range (m+1), (y j)^2
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans h0
  -- `η Q ≤ y 0 ≤ √Q`
  have hQ : Q ≤ (1/η)^2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hy0 : 0 ≤ y 0 := (mul_nonneg hη.le hQ0).trans h1
    have h2 : (η*Q)^2 ≤ Q := (pow_le_pow_left₀ (mul_nonneg hη.le hQ0) h1 2).trans h0
    have h3 : 0 < Q := lt_trans (by positivity) hcon
    have h4 : η^2*Q ≤ 1 := by
      have : η^2*Q*Q ≤ 1*Q := by nlinarith
      exact le_of_mul_le_mul_right this h3
    have h5 : η^2*(1/η)^2 = 1 := by field_simp
    nlinarith [mul_lt_mul_of_pos_left hcon (by positivity : 0 < η^2)]
  have h6 : |y m| ≤ 1/η := abs_le_of_sq_le_sq (hm.trans hQ) (by positivity)
  rwa [abs_mul, abs_pow] at h6

/-- A form with small coefficients is small. -/
theorem triForm_small (e : ℕ → ℝ) (M : ℕ) (y : ℕ → ℝ) {E : ℝ} (hE : ∑ k ∈ range M, |e k| ≤ E) :
    |triForm e M y| ≤ E*∑ m ∈ range M, (y m)^2 := by
  have h1 : |triForm e M y| ≤ ∑ m ∈ range M, ∑ i ∈ range (m+1), |e (m-i)| * ((y i)^2/2+(y m)^2/2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i+y m), sq_nonneg (y i-y m)]
  have h2 : ∑ m ∈ range M, ∑ i ∈ range (m+1), |e (m-i)| * ((y m)^2/2) ≤ E*(∑ m ∈ range M, (y m)^2)/2 := by
    rw [mul_sum, sum_div]
    refine sum_le_sum fun m hm => ?_
    rw [← sum_mul]
    have : ∑ i ∈ range (m+1), |e (m-i)| ≤ E := by
      have e1 : ∑ i ∈ range (m+1), |e (m-i)| = ∑ i ∈ range (m+1), |e i| := sum_range_reflect (fun i => |e i|) (m+1)
      rw [e1]
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _).trans hE
      exact range_subset_range.mpr (mem_range.mp hm)
    calc _ ≤ E*((y m)^2/2) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have h3 : ∑ m ∈ range M, ∑ i ∈ range (m+1), |e (m-i)| * ((y i)^2/2) ≤ E*(∑ m ∈ range M, (y m)^2)/2 := by
    have e1 : ∑ m ∈ range M, ∑ i ∈ range (m+1), |e (m-i)| * ((y i)^2/2) =
        ∑ i ∈ range M, ∑ m ∈ Ico i M, |e (m-i)| * ((y i)^2/2) := by
      rw [range_eq_Ico]
      have := sum_Ico_Ico_comm (0:ℕ) M (fun i m => |e (m-i)| * ((y i)^2/2))
      rw [this]
      simp only [range_eq_Ico]
    rw [e1, mul_sum, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul, sum_Ico_eq_sum_range]
    have : ∑ k ∈ range (M-i), |e (i+k-i)| ≤ E := by
      simp only [Nat.add_sub_cancel_left]
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _).trans hE
      exact range_subset_range.mpr (Nat.sub_le M i)
    calc _ ≤ E*((y i)^2/2) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  refine h1.trans ?_
  simp only [mul_add, sum_add_distrib]
  linarith

end Paper1Revision95H
