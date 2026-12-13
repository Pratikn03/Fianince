import PublicationRevision95h1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Paper 1, Revision 95H, part 2: the incidence series of a quadratic charge and of a longer revision cycle

Reference covariances `γ_0, γ_1, …` with `|γ_k| ≤ Γ ρ^k` and all covariance matrices at least `f₀` (`RefLaw`).

* `serB`, `serC`: the printed series `B(z) = ∑_k γ_k z^{|k|}` and `C_h(z) = 2 (B(z) - B_h(z))/(1 - z)`, by coefficients.
* `den`, `num`: the denominator `b B + μ (1 - z) C_h`, `μ = ν/h`, and a numerator `α C_h + α' C_1`.
* `den_inv_bound`: for a small charge the coefficients of `1/den` decay geometrically, with constants for the whole
  class.
* `incidence_l1`: the coefficients of `num/den` have a bounded absolute sum; hence they are square-summable.
* `ev`, `ev_mul`: evaluation of such series on `[0, 1]`.
-/

open Finset PowerSeries Filter
open scoped BigOperators Topology

namespace Paper1Revision95H

/-- The distance of two dates. -/
def lagDist (m i : ℕ) : ℕ := (m-i)+(i-m)

/-- `B(z) = γ_0 + 2 ∑_{k ≥ 1} γ_k z^k`. -/
noncomputable def serB (γ : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun m => if m = 0 then γ 0 else 2*γ m

/-- `C_h(z) = 2 (B(z) - B_h(z))/(1 - z)`: the coefficient of `z^m` is `2 ∑_{i < h} (γ_{|m-i|} - γ_{m+1+i})`. -/
noncomputable def serC (h : ℕ) (γ : ℕ → ℝ) : ℝ⟦X⟧ :=
    PowerSeries.mk fun m => 2*∑ i ∈ range h, (γ (lagDist m i)-γ (m+1+i))

/-- The denominator `b B + μ (1 - z) C_h`. -/
noncomputable def den (b μ : ℝ) (h : ℕ) (γ : ℕ → ℝ) : ℝ⟦X⟧ := C b*serB γ+C μ*((1-X)*serC h γ)

/-- The numerator `α C_h + α' C_1`. -/
noncomputable def num (α α' : ℝ) (h : ℕ) (γ : ℕ → ℝ) : ℝ⟦X⟧ := C α*serC h γ+C α'*serC 1 γ

/-- A class of reference laws: geometric decay of the covariances, and all covariance matrices at least `f₀` (the
spectrum is bounded away from zero). -/
structure RefLaw (Γ ρ f₀ : ℝ) (γ : ℕ → ℝ) : Prop where
  decay : ∀ k, |γ k| ≤ Γ*ρ^k
  floor : ∀ (M : ℕ) (y : ℕ → ℝ), f₀*∑ m ∈ range M, (y m)^2 ≤ ∑ i ∈ range M, ∑ j ∈ range M, γ (lagDist i j)*(y i*y j)

theorem triForm_add (d e : ℕ → ℝ) (M : ℕ) (y : ℕ → ℝ) : triForm (fun k => d k+e k) M y = triForm d M y+triForm e M y :=
    by
  unfold triForm; simp only [add_mul, sum_add_distrib]

theorem triForm_smul (c : ℝ) (d : ℕ → ℝ) (M : ℕ) (y : ℕ → ℝ) : triForm (fun k => c*d k) M y = c*triForm d M y := by
  unfold triForm
  rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- The triangular form of `B` is the covariance form. -/
theorem triForm_serB (γ : ℕ → ℝ) (M : ℕ) (y : ℕ → ℝ) :
    triForm (fun k => coeff k (serB γ)) M y = ∑ i ∈ range M, ∑ j ∈ range M, γ (lagDist i j)*(y i*y j) := by
  unfold triForm
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    have e0 : ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), γ (lagDist i j)*(y i*y j) =
        (∑ i ∈ range M, ∑ j ∈ range (M+1), γ (lagDist i j)*(y i*y j))+∑ j ∈ range (M+1), γ (lagDist M j)*(y M*y j) :=
      sum_range_succ _ _
    have e1 : ∑ i ∈ range M, ∑ j ∈ range (M+1), γ (lagDist i j)*(y i*y j) =
        (∑ i ∈ range M, ∑ j ∈ range M, γ (lagDist i j)*(y i*y j))+∑ i ∈ range M, γ (M-i)*(y i*y M) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [sum_range_succ, show lagDist i M = M-i by unfold lagDist; omega]
    have e2 : ∑ j ∈ range (M+1), γ (lagDist M j)*(y M*y j) = (∑ i ∈ range M, γ (M-i)*(y i*y M))+γ 0*(y M*y M) := by
      rw [sum_range_succ, show lagDist M M = 0 by unfold lagDist; omega]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show lagDist M i = M-i by unfold lagDist; omega]; ring
    have e3 : ∑ i ∈ range (M+1), coeff (M-i) (serB γ)*(y i*y M) = 2*(∑ i ∈ range M, γ (M-i)*(y i*y M))+γ 0*(y M*y M) :=
        by
      rw [sum_range_succ, mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold serB; rw [coeff_mk, ite_eq_right (by omega)]; ring
      · unfold serB; simp
    rw [e0, e1, e2]
    refine (congrArg₂ (· + ·) rfl e3).trans ?_
    ring

section Bounds

variable {Γ ρ f₀ b : ℝ} {γ : ℕ → ℝ}

theorem geom_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (M : ℕ) : ∑ m ∈ range M, x^m ≤ 1/(1-x) := by
  have := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (range M) fun _ _ => pow_nonneg h0 _
  rwa [tsum_geometric_of_lt_one h0 h1, ← one_div] at this

/-- Coefficients of `C_h` for covariances bounded by `Γ ρ^k`. -/
theorem serC_coeff_le (hΓ : 0 ≤ Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) (h m : ℕ) :
    |coeff m (serC h γ)| ≤ 4*h*Γ*(ρ^h)⁻¹*ρ^m := by
  unfold serC
  rw [coeff_mk, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
  have hterm (i : ℕ) (hi : i ∈ range h) : |γ (lagDist m i)-γ (m+1+i)| ≤ 2*(Γ*(ρ^h)⁻¹*ρ^m) := by
    have hi' := mem_range.mp hi
    have hh : 0 < ρ^h := pow_pos hρ0 h
    have q1 : ρ^(lagDist m i) ≤ (ρ^h)⁻¹*ρ^m := by
      rw [← div_eq_inv_mul, le_div_iff₀ hh, ← pow_add]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (by unfold lagDist; omega)
    have q2 : ρ^(m+1+i) ≤ (ρ^h)⁻¹*ρ^m := by
      rw [← div_eq_inv_mul, le_div_iff₀ hh, ← pow_add]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have a1 := (hγ (lagDist m i)).trans (mul_le_mul_of_nonneg_left q1 hΓ)
    have a2 := (hγ (m+1+i)).trans (mul_le_mul_of_nonneg_left q2 hΓ)
    have a3 := abs_sub (γ (lagDist m i)) (γ (m+1+i))
    calc _ ≤ |γ (lagDist m i)|+|γ (m+1+i)| := a3
      _ ≤ _ := by linarith
  have h1 := (abs_sum_le_sum_abs (fun i => γ (lagDist m i)-γ (m+1+i)) (range h)).trans (sum_le_sum hterm)
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  calc 2 * |∑ i ∈ range h, (γ (lagDist m i)-γ (m+1+i))| ≤ 2*(h*(2*(Γ*(ρ^h)⁻¹*ρ^m))) :=
      mul_le_mul_of_nonneg_left h1 two_pos.le
    _ = _ := by ring

theorem serC_pn_le (hΓ : 0 ≤ Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) (h : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hρR : ρ*R < 1) (M : ℕ) : pn R M (serC h γ) ≤ 4*h*Γ*(ρ^h)⁻¹/(1-ρ*R) := by
  have hc : 0 ≤ 4*h*Γ*(ρ^h)⁻¹ := by positivity
  calc pn R M (serC h γ) ≤ ∑ m ∈ range M, 4*h*Γ*(ρ^h)⁻¹*(ρ*R)^m := sum_le_sum fun m _ => by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (serC_coeff_le hΓ hρ0 hρ1 hγ h m) (pow_nonneg hR m)
    _ = 4*h*Γ*(ρ^h)⁻¹*∑ m ∈ range M, (ρ*R)^m := by rw [mul_sum]
    _ ≤ 4*h*Γ*(ρ^h)⁻¹*(1/(1-ρ*R)) := mul_le_mul_of_nonneg_left (geom_range_le (by positivity) hρR M) hc
    _ = _ := by rw [mul_one_div]

theorem pn_C {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (c : ℝ) (f : ℝ⟦X⟧) : pn s M (C c*f) = |c| * pn s M f := by
  have _ := hs
  unfold pn
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, abs_mul, mul_assoc]

theorem pn_one_sub_X {s : ℝ} (hs : 0 ≤ s) (M : ℕ) : pn s M (1-X) ≤ 1+s := by
  refine (pn_sub hs M _ _).trans (add_le_add ?_ ?_)
  · unfold pn
    calc _ ≤ ∑ m ∈ range M, if m = 0 then (1:ℝ) else 0 := sum_le_sum fun m _ => by
          rw [coeff_one]; split_ifs with h0 <;> simp [h0]
      _ ≤ 1 := by rw [sum_ite_eq' (range M) 0]; split_ifs <;> norm_num
  · unfold pn
    calc _ ≤ ∑ m ∈ range M, if m = 1 then s else 0 := sum_le_sum fun m _ => by
          rw [coeff_X]; split_ifs with h0 <;> simp [h0]
      _ ≤ s := by
          rw [sum_ite_eq' (range M) 1]; split_ifs
          · exact le_rfl
          · exact hs

/-- **The reciprocal of the denominator**, uniformly over the class and over small charges. -/
theorem den_inv_bound (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (h : ℕ) :
    ∃ R > 1, ∃ μ₀ > 0, ∀ γ, RefLaw Γ ρ f₀ γ → ∀ μ, 0 ≤ μ → μ ≤ μ₀ → constantCoeff (den b μ h γ) ≠ 0 ∧
      ∀ m, |coeff m (den b μ h γ)⁻¹| * R^m ≤ 2/(b*f₀) := by
  -- the radius
  have hcont : Tendsto (fun R : ℝ => 2*Γ*(1/(1-ρ*R)-1/(1-ρ))) (𝓝[>] 1) (𝓝 0) := by
    have h1 : ContinuousAt (fun R : ℝ => 2*Γ*(1/(1-ρ*R)-1/(1-ρ))) 1 := by
      have : 1-ρ*1 ≠ 0 := by rw [mul_one]; linarith
      fun_prop (disch := assumption)
    have h2 := h1.tendsto
    rw [show 2*Γ*(1/(1-ρ*1)-1/(1-ρ)) = 0 by rw [mul_one]; ring] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hρlt : 1 < 1/ρ := by rw [lt_div_iff₀ hρ0]; linarith
  obtain ⟨R, hR3, hR1, hR2⟩ := ((hcont.eventually_le_const (show (0:ℝ) < f₀/4 by positivity)).and
    ((Ioo_mem_nhdsGT hρlt : Set.Ioo (1:ℝ) (1/ρ) ∈ 𝓝[>] 1))).exists
  have hR0 : 0 < R := by linarith
  have hρR : ρ*R < 1 := by rw [lt_div_iff₀ hρ0] at hR2; linarith
  set Kc := (1+R)*(4*h*Γ*(ρ^h)⁻¹/(1-ρ*R)) with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 < 1-ρ*R := by linarith
    positivity
  refine ⟨R, hR1, b*f₀/(4*(Kc+1)), by positivity, fun γ hγ μ hμ0 hμ1 => ?_⟩
  set D := den b μ h γ with hD
  let e : ℕ → ℝ := fun k => coeff k D*R^k-b*coeff k (serB γ)
  have he (M : ℕ) : ∑ k ∈ range M, |e k| ≤ b*f₀/2 := by
    have q1 (k : ℕ) : |e k| ≤ 2*b*Γ*((ρ*R)^k-ρ^k)+μ*(|coeff k ((1-X)*serC h γ)| * R^k) := by
      have e1 : e k = b*(coeff k (serB γ)*(R^k-1))+μ*(coeff k ((1-X)*serC h γ)*R^k) := by
        simp only [e, hD, den]; rw [map_add, coeff_C_mul, coeff_C_mul]; ring
      have hRk : 0 ≤ R^k-1 := by linarith [one_le_pow₀ (M₀ := ℝ) (n := k) hR1.le]
      have q2 : |coeff k (serB γ)| * (R^k-1) ≤ 2*Γ*((ρ*R)^k-ρ^k) := by
        have q3 : |coeff k (serB γ)| ≤ 2*Γ*ρ^k := by
          unfold serB; rw [coeff_mk]
          have := hγ.decay k
          split_ifs with h0
          · subst h0; nlinarith [abs_nonneg (γ 0)]
          · rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]; linarith
        calc _ ≤ 2*Γ*ρ^k*(R^k-1) := mul_le_mul_of_nonneg_right q3 hRk
          _ = _ := by rw [mul_pow]; ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hb, abs_mul, abs_of_nonneg hRk]
        calc _ ≤ b*(2*Γ*((ρ*R)^k-ρ^k)) := mul_le_mul_of_nonneg_left q2 hb.le
          _ = _ := by ring
      · rw [abs_mul, abs_of_nonneg hμ0, abs_mul, abs_of_nonneg (pow_nonneg hR0.le k)]
    refine (sum_le_sum fun k _ => q1 k).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have q4 : ∑ k ∈ range M, ((ρ*R)^k-ρ^k) ≤ 1/(1-ρ*R)-1/(1-ρ) := by
      have s1 := summable_geometric_of_lt_one (by positivity : 0 ≤ ρ*R) hρR
      have s2 := summable_geometric_of_lt_one hρ0.le hρ1
      have := (s1.sub s2).sum_le_tsum (range M) fun k _ => by
        have : ρ^k ≤ (ρ*R)^k := pow_le_pow_left₀ hρ0.le (by nlinarith) k
        linarith
      rwa [s1.tsum_sub s2, tsum_geometric_of_lt_one (by positivity) hρR, tsum_geometric_of_lt_one hρ0.le hρ1, ← one_div,
        ← one_div] at this
    have q5 : ∑ k ∈ range M, |coeff k ((1-X)*serC h γ)| * R^k ≤ Kc := by
      refine (pn_mul hR0.le M _ _).trans (mul_le_mul (pn_one_sub_X hR0.le M)
        (serC_pn_le hΓ.le hρ0 hρ1 hγ.decay h hR0.le hρR M) (pn_nonneg hR0.le M _) (by positivity))
    have q6 : μ*Kc ≤ b*f₀/4 := by
      rw [le_div_iff₀ (by positivity)] at hμ1
      nlinarith
    have q7 : 2*b*Γ*∑ k ∈ range M, ((ρ*R)^k-ρ^k) ≤ b*(f₀/4) := by
      calc _ ≤ 2*b*Γ*(1/(1-ρ*R)-1/(1-ρ)) := mul_le_mul_of_nonneg_left q4 (by positivity)
        _ = b*(2*Γ*(1/(1-ρ*R)-1/(1-ρ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hR3 hb.le
    have q8 := mul_le_mul_of_nonneg_left q5 hμ0
    linarith
  have hcoer (M : ℕ) (y : ℕ → ℝ) : b*f₀/2*∑ m ∈ range M, (y m)^2 ≤ triForm (fun k => coeff k D*R^k) M y := by
    have e1 : (fun k => coeff k D*R^k) = fun k => b*coeff k (serB γ)+e k := by funext k; simp only [e]; ring
    rw [e1, triForm_add, triForm_smul, triForm_serB]
    have h1 := mul_le_mul_of_nonneg_left (hγ.floor M y) hb.le
    have h2 := (abs_le.mp (triForm_small e M y (he M))).1
    nlinarith
  have hD0 : constantCoeff D ≠ 0 := by
    have h1 := hcoer 1 fun _ => 1
    simp only [triForm, range_one, sum_singleton, zero_add, Nat.sub_self, pow_zero, mul_one, one_pow,
      coeff_zero_eq_constantCoeff] at h1
    have : 0 < b*f₀/2 := by positivity
    have h3 : (0:ℝ) < constantCoeff D := by linarith
    exact h3.ne'
  refine ⟨hD0, fun m => ?_⟩
  have h1 := inv_coeff_bound hD0 (by positivity : 0 < b*f₀/2) hcoer m
  rw [abs_of_pos hR0] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

end Bounds

section Evaluation

/-- The absolute sums are bounded. -/
def AbsSum (f : ℝ⟦X⟧) : Prop := Summable fun m => |coeff m f|

theorem absSum_of_pn {f : ℝ⟦X⟧} {K : ℝ} (h : ∀ M, pn 1 M f ≤ K) : AbsSum f := by
  refine summable_of_sum_range_le (c := K) (fun _ => abs_nonneg _) fun M => ?_
  have := h M
  unfold pn at this
  simpa using this

theorem AbsSum.pn_le {f : ℝ⟦X⟧} (h : AbsSum f) (M : ℕ) : pn 1 M f ≤ ∑' m, |coeff m f| := by
  unfold pn
  simp only [one_pow, mul_one]
  exact h.sum_le_tsum _ fun _ _ => abs_nonneg _

theorem AbsSum.mul {f g : ℝ⟦X⟧} (hf : AbsSum f) (hg : AbsSum g) : AbsSum (f*g) :=
  absSum_of_pn fun M => (pn_mul zero_le_one M f g).trans
      (mul_le_mul (hf.pn_le M) (hg.pn_le M) (pn_nonneg zero_le_one M _)
    (tsum_nonneg fun _ => abs_nonneg _))

theorem AbsSum.add {f g : ℝ⟦X⟧} (hf : AbsSum f) (hg : AbsSum g) : AbsSum (f+g) :=
  absSum_of_pn fun M => (pn_add zero_le_one M f g).trans (add_le_add (hf.pn_le M) (hg.pn_le M))

theorem absSum_C (c : ℝ) : AbsSum (C c) := absSum_of_pn (K := |c|) fun M => by
  have h1 := pn_C zero_le_one M c 1
  rw [mul_one] at h1
  rw [h1]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  unfold pn
  calc _ ≤ ∑ m ∈ range M, if m = 0 then (1:ℝ) else 0 := sum_le_sum fun m _ => by
        rw [coeff_one]; split_ifs with h0 <;> simp
    _ ≤ 1 := by rw [sum_ite_eq' (range M) 0]; split_ifs <;> norm_num

theorem absSum_one_sub_X : AbsSum (1-X) := absSum_of_pn fun M => pn_one_sub_X zero_le_one M

/-- The value of a series at `r`. -/
noncomputable def ev (r : ℝ) (f : ℝ⟦X⟧) : ℝ := ∑' m, coeff m f*r^m

variable {r : ℝ}

theorem AbsSum.summable {f : ℝ⟦X⟧} (hf : AbsSum f) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Summable fun m => ‖coeff m f*r^m‖ := by
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)

theorem ev_add {f g : ℝ⟦X⟧} (hf : AbsSum f) (hg : AbsSum g) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ev r (f+g) = ev r f+ev r g := by
  unfold ev
  rw [← (hf.summable h0 h1).of_norm.tsum_add (hg.summable h0 h1).of_norm]
  exact tsum_congr fun m => by rw [map_add, add_mul]

theorem ev_mul {f g : ℝ⟦X⟧} (hf : AbsSum f) (hg : AbsSum g) (h0 : 0 ≤ r) (h1 : r ≤ 1) : ev r (f*g) = ev r f*ev r g := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable h0 h1) (hg.summable h0 h1)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, pow_add]; ring

theorem ev_C (c r : ℝ) : ev r (C c) = c := by
  unfold ev
  rw [tsum_eq_single 0 fun m hm => by rw [coeff_C, ite_eq_right hm, zero_mul]]
  simp

theorem ev_one_sub_X (r : ℝ) : ev r (1-X) = 1-r := by
  unfold ev
  rw [tsum_eq_sum (s := range 2) fun m hm => by
    have : 2 ≤ m := not_lt.mp fun h => hm (mem_range.mpr h)
    rw [map_sub, coeff_one, coeff_X, ite_eq_right (by omega), ite_eq_right (by omega)]; ring]
  simp [sum_range_succ, coeff_one, coeff_X]; ring

/-- **The incidence series** `num/den`: bounded absolute sums, uniformly over the class and over charges `μ ≤ μ₀`. -/
theorem incidence_l1 {Γ ρ f₀ b : ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (h : ℕ) :
    ∃ μ₀ > 0, ∃ L > 0, ∃ Cc > 0, ∀ γ, RefLaw Γ ρ f₀ γ → ∀ μ, 0 ≤ μ → μ ≤ μ₀ → constantCoeff (den b μ h γ) ≠ 0 ∧
      (∀ M, pn 1 M (den b μ h γ)⁻¹ ≤ L) ∧
      ∀ α α' : ℝ, ∀ M, pn 1 M (num α α' h γ*(den b μ h γ)⁻¹) ≤ (|α|+|α'|)*Cc := by
  obtain ⟨R, hR, μ₀, hμ₀, hden⟩ := den_inv_bound hΓ hρ0 hρ1 hf hb h
  have hR0 : 0 < R := by linarith
  have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  set L := 2/(b*f₀)*(1/(1-R⁻¹)) with hL
  have hL0 : 0 < L := by
    have : 0 < 1-R⁻¹ := by linarith
    positivity
  set K := 4*((h:ℝ)+1)*Γ*(ρ^(h+1))⁻¹/(1-ρ) with hK
  have h1ρ : 0 < 1-ρ := by linarith
  have hK0 : 0 < K := by positivity
  refine ⟨μ₀, hμ₀, L, hL0, K*L, by positivity, fun γ hγ μ hμ0 hμ1 => ?_⟩
  obtain ⟨hD, hb1⟩ := hden γ hγ μ hμ0 hμ1
  have hinv (M : ℕ) : pn 1 M (den b μ h γ)⁻¹ ≤ L := by
    unfold pn
    calc _ ≤ ∑ m ∈ range M, 2/(b*f₀)*(R⁻¹)^m := sum_le_sum fun m _ => by
          rw [one_pow, mul_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR0 m)]; exact hb1 m
      _ = 2/(b*f₀)*∑ m ∈ range M, (R⁻¹)^m := by rw [mul_sum]
      _ ≤ L := mul_le_mul_of_nonneg_left (geom_range_le (by positivity) hRi M) (by positivity)
  have hserC (j : ℕ) (hj : j ≤ h+1) (M : ℕ) : pn 1 M (serC j γ) ≤ K := by
    have h1 := serC_pn_le hΓ.le hρ0 hρ1 hγ.decay j zero_le_one (by rwa [mul_one]) M
    rw [mul_one] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ h1ρ.le)
    have hj' : (j:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hj
    have h2 : (ρ^j)⁻¹ ≤ (ρ^(h+1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one hρ0.le hρ1.le hj)
    exact mul_le_mul (by gcongr) h2 (by positivity) (by positivity)
  refine ⟨hD, hinv, fun α α' M => ?_⟩
  have hnum : pn 1 M (num α α' h γ) ≤ (|α|+|α'|)*K := by
    unfold num
    refine (pn_add zero_le_one M _ _).trans ?_
    rw [pn_C zero_le_one, pn_C zero_le_one, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hserC h (Nat.le_succ h) M) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hserC 1 (by omega) M) (abs_nonneg _))
  calc _ ≤ pn 1 M (num α α' h γ)*pn 1 M (den b μ h γ)⁻¹ := pn_mul zero_le_one M _ _
    _ ≤ (|α|+|α'|)*K*L := mul_le_mul hnum (hinv M) (pn_nonneg zero_le_one M _) (by positivity)
    _ = _ := by ring

theorem absSum_serC {Γ ρ : ℝ} {γ : ℕ → ℝ} (hΓ : 0 ≤ Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) (h : ℕ) :
    AbsSum (serC h γ) :=
  absSum_of_pn fun M => serC_pn_le hΓ hρ0 hρ1 hγ h zero_le_one (by rwa [mul_one]) M

theorem absSum_serB {Γ ρ : ℝ} {γ : ℕ → ℝ} (hΓ : 0 ≤ Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) :
    AbsSum (serB γ) := by
  refine ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (2*Γ)).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
  unfold serB; rw [coeff_mk]
  have h1 := hγ m
  split_ifs with h0
  · subst h0; nlinarith [abs_nonneg (γ 0)]
  · rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]; linarith

/-- The incidence series times the denominator is the numerator, at every point of `[0, 1]`. -/
theorem ev_incidence {Γ ρ b μ α α' : ℝ} {γ : ℕ → ℝ} {h : ℕ} (hΓ : 0 ≤ Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : ∀ k, |γ k| ≤ Γ*ρ^k) (hD : constantCoeff (den b μ h γ) ≠ 0) (hA : AbsSum (num α α' h γ*(den b μ h γ)⁻¹))
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ev r (num α α' h γ*(den b μ h γ)⁻¹)*(b*ev r (serB γ)+μ*((1-r)*ev r (serC h γ))) =
      α*ev r (serC h γ)+α'*ev r (serC 1 γ) := by
  have aB := absSum_serB hΓ hρ0 hρ1 hγ
  have aC (j : ℕ) := absSum_serC hΓ hρ0 hρ1 hγ j
  have d1 : AbsSum (C b*serB γ) := (absSum_C b).mul aB
  have d2 : AbsSum (C μ*((1-X)*serC h γ)) := (absSum_C μ).mul (absSum_one_sub_X.mul (aC h))
  have aD : AbsSum (den b μ h γ) := d1.add d2
  have e1 : ev r (den b μ h γ) = b*ev r (serB γ)+μ*((1-r)*ev r (serC h γ)) := by
    unfold den
    rw [ev_add d1 d2 h0 h1, ev_mul (absSum_C b) aB h0 h1, ev_mul (absSum_C μ) (absSum_one_sub_X.mul (aC h)) h0 h1,
      ev_mul absSum_one_sub_X (aC h) h0 h1, ev_C, ev_C, ev_one_sub_X]
  rw [← e1, ← ev_mul hA aD h0 h1, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  unfold num
  rw [ev_add ((absSum_C α).mul (aC h)) ((absSum_C α').mul (aC 1)) h0 h1, ev_mul (absSum_C α) (aC h) h0 h1,
    ev_mul (absSum_C α') (aC 1) h0 h1, ev_C, ev_C]

end Evaluation

end Paper1Revision95H
