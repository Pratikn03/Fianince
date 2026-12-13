import PublicationRevision95b10
import PublicationRevision95h2

/-!
# Paper 1, Revision 95H, part 5: the estimated incidence series, and the error of the estimated reduction

* `fitted`: the incidence series computed from estimated covariances.
* `covErr`, `covErr_mean`: the weighted errors of the three printed series have a mean of the order of the covariance
  error, with no factor for the number of coefficients when the weight is below one.
* `fitted_error`: hence, with probability `1 - β`, the fitted coefficients are within `C e/β` in the weighted norm and
  within `C M e/β` in the unweighted norm.
* `assembly`: the error of `∑ ĉ_m θ̂_m` as an estimate of `∑ c_m θ_m`.
-/

open Set Filter MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators Topology

namespace Paper1Revision95H

/-- The incidence series computed from covariances `g`. -/
noncomputable def fitted (α α' b μ : ℝ) (h : ℕ) (g : ℕ → ℝ) : ℝ⟦X⟧ := num α α' h g*(den b μ h g)⁻¹

theorem serB_sub (g γ : ℕ → ℝ) : serB g-serB γ = serB fun k => g k-γ k := by
  ext m; unfold serB; rw [map_sub, coeff_mk, coeff_mk, coeff_mk]; split_ifs <;> ring

theorem serC_sub (h : ℕ) (g γ : ℕ → ℝ) : serC h g-serC h γ = serC h fun k => g k-γ k := by
  ext m; unfold serC
  rw [map_sub, coeff_mk, coeff_mk, coeff_mk, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- Weighted error of the three series. -/
noncomputable def covErr (s : ℝ) (M h : ℕ) (d : ℕ → ℝ) : ℝ := pn s M (serB d)+pn s M (serC h d)+pn s M (serC 1 d)

theorem covErr_nonneg {s : ℝ} (hs : 0 ≤ s) (M h : ℕ) (d : ℕ → ℝ) : 0 ≤ covErr s M h d :=
  add_nonneg (add_nonneg (pn_nonneg hs M _) (pn_nonneg hs M _)) (pn_nonneg hs M _)

theorem den_sub_pn {s b μ : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (M h : ℕ) (g γ : ℕ → ℝ) :
    pn s M (den b μ h g-den b μ h γ) ≤ (b+2*μ)*covErr s M h fun k => g k-γ k := by
  have e : den b μ h g-den b μ h γ = C b*serB (fun k => g k-γ k)+C μ*((1-X)*serC h fun k => g k-γ k) := by
    rw [← serB_sub, ← serC_sub]; unfold den; ring
  rw [e]
  refine (pn_add hs M _ _).trans ?_
  rw [pn_C hs, pn_C hs, abs_of_nonneg hb, abs_of_nonneg hμ]
  have h1 : pn s M ((1-X)*serC h fun k => g k-γ k) ≤ 2*pn s M (serC h fun k => g k-γ k) :=
    (pn_mul hs M _ _).trans (mul_le_mul_of_nonneg_right ((pn_one_sub_X hs M).trans (by linarith)) (pn_nonneg hs M _))
  have p1 := pn_nonneg hs M (serB fun k => g k-γ k)
  have p2 := pn_nonneg hs M (serC h fun k => g k-γ k)
  have p3 := pn_nonneg hs M (serC 1 fun k => g k-γ k)
  unfold covErr
  nlinarith [mul_le_mul_of_nonneg_left h1 hμ, mul_nonneg hb p2, mul_nonneg hb p3, mul_nonneg hμ p1, mul_nonneg hμ p3]

theorem num_sub_pn {s : ℝ} (hs : 0 ≤ s) (α α' : ℝ) (M h : ℕ) (g γ : ℕ → ℝ) :
    pn s M (num α α' h g-num α α' h γ) ≤ (|α|+|α'|)*covErr s M h fun k => g k-γ k := by
  have e : num α α' h g-num α α' h γ = C α*serC h (fun k => g k-γ k)+C α'*serC 1 fun k => g k-γ k := by
    rw [← serC_sub, ← serC_sub]; unfold num; ring
  rw [e]
  refine (pn_add hs M _ _).trans ?_
  rw [pn_C hs, pn_C hs]
  have p1 := pn_nonneg hs M (serB fun k => g k-γ k)
  have p2 := pn_nonneg hs M (serC h fun k => g k-γ k)
  have p3 := pn_nonneg hs M (serC 1 fun k => g k-γ k)
  unfold covErr
  nlinarith [mul_nonneg (abs_nonneg α) p1, mul_nonneg (abs_nonneg α) p3, mul_nonneg (abs_nonneg α') p1,
    mul_nonneg (abs_nonneg α') p2]

section Random

variable {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- Means of the weighted errors. -/
theorem covErr_mean {d : ℕ → E → ℝ} (hd : ∀ k, Integrable (d k) Q) {e : ℝ} (he : ∀ k, ∫ y, |d k y| ∂Q ≤ e) (h M : ℕ)
    {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun y => covErr s M h fun k => d k y) Q ∧
      ∫ y, covErr s M h (fun k => d k y) ∂Q ≤ (4*h+6)*e*∑ m ∈ Finset.range M, s^m := by
  have hdi (k : ℕ) : Integrable (fun y => |d k y|) Q := (hd k).abs
  -- one series with coefficients of mean absolute value at most `c`
  have key (f : E → ℝ⟦X⟧) (c : ℝ) (hf : ∀ m, Integrable (fun y => coeff m (f y)) Q)
      (hc : ∀ m, ∫ y, |coeff m (f y)| ∂Q ≤ c) :
      Integrable (fun y => pn s M (f y)) Q ∧ ∫ y, pn s M (f y) ∂Q ≤ c*∑ m ∈ Finset.range M, s^m := by
    have hi (m : ℕ) : Integrable (fun y => |coeff m (f y)| * s^m) Q := (hf m).abs.mul_const _
    refine ⟨integrable_finsetSum _ fun m _ => hi m, ?_⟩
    unfold pn
    rw [integral_finsetSum _ fun m _ => hi m, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hc m) (pow_nonneg hs m)
  have hB := key (fun y => serB fun k => d k y) (2*e) (fun m => by
      unfold serB; simp only [coeff_mk]; split_ifs
      · exact hd 0
      · exact (hd m).const_mul 2) (fun m => by
      unfold serB; simp only [coeff_mk]
      have h0 : 0 ≤ ∫ y, |d 0 y| ∂Q := integral_nonneg fun _ => abs_nonneg _
      split_ifs
      · linarith [he 0]
      · simp only [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
        rw [integral_const_mul]; linarith [he m])
  have hC (j : ℕ) := key (fun y => serC j fun k => d k y) (4*j*e) (fun m => by
      unfold serC; simp only [coeff_mk]
      exact (integrable_finsetSum _ fun i _ => (hd (lagDist m i)).sub (hd (m+1+i))).const_mul 2) (fun m => by
      unfold serC; simp only [coeff_mk, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
      rw [integral_const_mul]
      have hs (i : ℕ) : Integrable (fun y => |d (lagDist m i) y|+|d (m+1+i) y|) Q := (hdi _).add (hdi _)
      have h1 : ∫ y, |∑ i ∈ Finset.range j, (d (lagDist m i) y-d (m+1+i) y)| ∂Q ≤ ∑ _i ∈ Finset.range j, 2*e := by
        calc _ ≤ ∫ y, ∑ i ∈ Finset.range j, (|d (lagDist m i) y|+|d (m+1+i) y|) ∂Q :=
              integral_mono ((integrable_finsetSum _ fun i _ => (hd (lagDist m i)).sub (hd (m+1+i))).abs)
                (integrable_finsetSum _ fun i _ => hs i) fun y =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_sub _ _)
          _ = ∑ i ∈ Finset.range j, ((∫ y, |d (lagDist m i) y| ∂Q)+∫ y, |d (m+1+i) y| ∂Q) := by
              rw [integral_finsetSum _ fun i _ => hs i]
              exact Finset.sum_congr rfl fun i _ => integral_add (hdi _) (hdi _)
          _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [he (lagDist m i), he (m+1+i)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      linarith)
  refine ⟨(hB.1.add (hC h).1).add (hC 1).1, ?_⟩
  have e1 : ∫ y, covErr s M h (fun k => d k y) ∂Q = (∫ y, pn s M (serB fun k => d k y) ∂Q)+
      (∫ y, pn s M (serC h fun k => d k y) ∂Q)+∫ y, pn s M (serC 1 fun k => d k y) ∂Q :=
    (integral_add (hB.1.add (hC h).1) (hC 1).1).trans (congrArg (fun z => z+_) (integral_add hB.1 (hC h).1))
  rw [e1]
  have h1 := (hC 1).2
  rw [Nat.cast_one] at h1
  calc _ ≤ 2*e*(∑ m ∈ Finset.range M, s^m)+4*h*e*(∑ m ∈ Finset.range M, s^m)+4*1*e*∑ m ∈ Finset.range M, s^m :=
        add_le_add (add_le_add hB.2 (hC h).2) h1
    _ = _ := by ring

theorem markov_abs {f : E → ℝ} (hf : Integrable f Q) (h0 : ∀ y, 0 ≤ f y) {c β : ℝ} (hβ : 0 < β) (hc : ∫ y, f y ∂Q ≤ c) :
    Q.real {y | ¬ f y ≤ c/β} ≤ β := by
  have hc0 : 0 ≤ c := (integral_nonneg h0).trans hc
  rcases hc0.eq_or_lt with h1 | h1
  · -- the mean is zero
    have h2 : ∫ y, f y ∂Q = 0 := le_antisymm (hc.trans_eq h1.symm) (integral_nonneg h0)
    have h3 := (integral_eq_zero_iff_of_nonneg h0 hf).mp h2
    have h4 : Q {y | ¬ f y ≤ c/β} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp h3)
      intro h5
      have h5 : f y = 0 := h5
      exact hy (by rw [h5]; positivity)
    rw [measureReal_def, h4]; simpa using hβ.le
  · have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hf (c/β)
    have h3 : Q.real {y | ¬ f y ≤ c/β} ≤ Q.real {y | c/β ≤ f y} :=
      measureReal_mono (fun y (hy : ¬ f y ≤ c/β) => (not_le.mp hy).le) (measure_ne_top _ _)
    have h4 : c/β*Q.real {y | c/β ≤ f y} ≤ c := h2.trans hc
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at h4
    exact h3.trans (le_of_mul_le_mul_left (by linarith) h1)

/-- A bad event contained in another one. -/
theorem real_mono_imp {p q : E → Prop} {a : ℝ} (h : Q.real {y | ¬ q y} ≤ a) (hpq : ∀ y, q y → p y) :
    Q.real {y | ¬ p y} ≤ a :=
  (measureReal_mono (fun y (hy : ¬ p y) (hq : q y) => hy (hpq y hq)) (measure_ne_top _ _)).trans h

/-- Two bad events. -/
theorem union_two {p q : E → Prop} {a b : ℝ} (h1 : Q.real {y | ¬ p y} ≤ a) (h2 : Q.real {y | ¬ q y} ≤ b) :
    Q.real {y | ¬ (p y ∧ q y)} ≤ a+b := by
  refine le_trans (measureReal_mono (fun y (hy : ¬ (p y ∧ q y)) => ?_) (measure_ne_top _ _))
    ((measureReal_union_le {y | ¬ p y} {y | ¬ q y}).trans (add_le_add h1 h2))
  by_cases h : p y
  · exact Or.inr fun hq => hy ⟨h, hq⟩
  · exact Or.inl h

/-- **The fitted incidence series.** `e` bounds the mean absolute errors of all covariances. With probability at least
`1 - β`, provided `M e/β` is below a constant: the constant term of the fitted denominator is nonzero, and the
coefficients are close in both norms. The constants depend on the class, the desk's parameters and the weight `s < 1`
only. -/
theorem fitted_error {Γ ρ f₀ b : ℝ} (hΓ : 0 < Γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (h : ℕ) :
    ∃ μ₀ > 0, ∀ α α' s : ℝ, 0 ≤ s → s < 1 → ∃ A > 0, ∀ μ, 0 ≤ μ → μ ≤ μ₀ → ∀ γ, RefLaw Γ ρ f₀ γ →
      constantCoeff (den b μ h γ) ≠ 0 ∧ (∀ M, pn 1 M (fitted α α' b μ h γ) ≤ A) ∧
      ∀ {E : Type*} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q] (g : E → ℕ → ℝ) (e β : ℝ) (M : ℕ), 0 <
          M →
        (∀ k, Integrable (fun y => g y k-γ k) Q) → (∀ k, ∫ y, |g y k-γ k| ∂Q ≤ e) → 0 < β → A*(M*e/β) ≤ 1 →
        Q.real {y | ¬ (pn s M (fitted α α' b μ h (g y)-fitted α α' b μ h γ) ≤ A*(e/β) ∧
          pn 1 M (fitted α α' b μ h (g y)-fitted α α' b μ h γ) ≤ A*(M*e/β))} ≤ β := by
  obtain ⟨μ₀, hμ₀, L, hL, Cc, hCc, hinc⟩ := incidence_l1 hΓ hρ0 hρ1 hf hb h
  refine ⟨μ₀, hμ₀, fun α α' s hs hs1 => ?_⟩
  set a := |α|+|α'| with ha
  have ha0 : 0 ≤ a := by positivity
  have h1s : 0 < 1-s := by linarith
  set c1 : ℝ := b+2*μ₀ with hc1
  have hc10 : 0 < c1 := by positivity
  set c2 : ℝ := 2*(4*h+6) with hc2
  have hc20 : 0 < c2 := by positivity
  -- one constant
  set A := a*Cc+4*L*c1*c2+2*L*(a+a*Cc*c1)*c2*(1+1/(1-s))+1 with hA
  have hA0 : 0 < A := by positivity
  have hA1 : a*Cc ≤ A := by
    have : 0 ≤ 4*L*c1*c2+2*L*(a+a*Cc*c1)*c2*(1+1/(1-s)) := by positivity
    linarith
  have hA2 : 2*L*c1*c2 ≤ A := by
    have : 0 ≤ a*Cc+2*L*c1*c2+2*L*(a+a*Cc*c1)*c2*(1+1/(1-s)) := by positivity
    linarith
  have hA3 : 2*L*(a+a*Cc*c1)*(c2*(1/(1-s))) ≤ A := by
    have : 0 ≤ a*Cc+4*L*c1*c2+2*L*(a+a*Cc*c1)*c2 := by positivity
    have e1 : 2*L*(a+a*Cc*c1)*c2*(1+1/(1-s)) = 2*L*(a+a*Cc*c1)*c2+2*L*(a+a*Cc*c1)*(c2*(1/(1-s))) := by ring
    linarith
  have hA4 : 2*L*(a+a*Cc*c1)*c2 ≤ A := by
    have : 0 ≤ a*Cc+4*L*c1*c2+2*L*(a+a*Cc*c1)*(c2*(1/(1-s))) := by positivity
    have e1 : 2*L*(a+a*Cc*c1)*c2*(1+1/(1-s)) = 2*L*(a+a*Cc*c1)*c2+2*L*(a+a*Cc*c1)*(c2*(1/(1-s))) := by ring
    linarith
  refine ⟨A, hA0, fun μ hμ0 hμ1 γ hγ => ?_⟩
  obtain ⟨hD, hinv, hnum⟩ := hinc γ hγ μ hμ0 hμ1
  refine ⟨hD, fun M => (hnum α α' M).trans hA1, ?_⟩
  intro E _ Q _ g e β M hM hint he hβ hsmall
  have he0 : 0 ≤ e := (integral_nonneg fun _ => abs_nonneg _).trans (he 0)
  have m1 := covErr_mean hint he h M hs
  have m2 := covErr_mean hint he h M zero_le_one
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at m2
  have m1' : ∫ y, covErr s M h (fun k => g y k-γ k) ∂Q ≤ (4*h+6)*e*(1/(1-s)) :=
    m1.2.trans (mul_le_mul_of_nonneg_left (geom_range_le hs hs1 M) (by positivity))
  have k1 := markov_abs m1.1 (fun y => covErr_nonneg hs M h _) (half_pos hβ) m1'
  have k2 := markov_abs m2.1 (fun y => covErr_nonneg zero_le_one M h _) (half_pos hβ) m2.2
  refine real_mono_imp ((union_two k1 k2).trans_eq (add_halves β)) fun y hgood => ?_
  obtain ⟨b1, b2⟩ := hgood
  have e1 : (4*h+6)*e*(1/(1-s))/(β/2) = c2*(1/(1-s))*(e/β) := by rw [hc2]; field_simp
  have e2 : (4*(h:ℝ)+6)*e*M/(β/2) = c2*(M*e/β) := by rw [hc2]; field_simp
  rw [e1] at b1
  rw [e2] at b2
  have hμc : b+2*μ ≤ c1 := by rw [hc1]; linarith
  have d1 (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : pn t M (den b μ h (g y)-den b μ h γ) ≤
      c1*covErr t M h fun k => g y k-γ k :=
    (den_sub_pn ht ht1 hb.le hμ0 M h _ _).trans (mul_le_mul_of_nonneg_right hμc (covErr_nonneg ht M h _))
  have d2 : pn 1 M (den b μ h (g y)-den b μ h γ) ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ c1*(c2*(M*e/β))*(2*L) := mul_le_mul_of_nonneg_right ((d1 1 zero_le_one le_rfl).trans
          (mul_le_mul_of_nonneg_left b2 hc10.le)) (by positivity)
      _ = 2*L*c1*c2*(M*e/β) := by ring
      _ ≤ A*(M*e/β) := mul_le_mul_of_nonneg_right hA2 (by positivity)
      _ ≤ 1 := hsmall
  -- the fitted constant term
  have hD' : constantCoeff (den b μ h (g y)) ≠ 0 := by
    intro h0
    have q1 : |coeff 0 (den b μ h (g y)-den b μ h γ)| ≤ 1/(2*L) := by
      refine le_trans ?_ d2
      unfold pn
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun m => |coeff m (den b μ h (g y)-den b μ h γ)| * 1^m)
        (fun m _ => by positivity) (Finset.mem_range.mpr hM))
      simp
    rw [map_sub, coeff_zero_eq_constantCoeff, h0, zero_sub, abs_neg] at q1
    have q2 : |coeff 0 (den b μ h γ)⁻¹| ≤ L := by
      refine le_trans ?_ (hinv 1)
      unfold pn; simp
    have q3 : constantCoeff (den b μ h γ)*coeff 0 (den b μ h γ)⁻¹ = 1 := by
      have := congrArg (coeff 0) (PowerSeries.mul_inv_cancel _ hD)
      simpa using this
    have q4 : (1:ℝ) ≤ 1/(2*L)*L := by
      calc (1:ℝ) = |constantCoeff (den b μ h γ)*coeff 0 (den b μ h γ)⁻¹| := by rw [q3, abs_one]
        _ = |constantCoeff (den b μ h γ)| * |coeff 0 (den b μ h γ)⁻¹| := abs_mul _ _
        _ ≤ _ := mul_le_mul q1 q2 (abs_nonneg _) (by positivity)
    have q5 : 1/(2*L)*L = 1/2 := by field_simp
    linarith
  have hq (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : pn t M (fitted α α' b μ h (g y)-fitted α α' b μ h γ) ≤
      2*L*(a+a*Cc*c1)*covErr t M h fun k => g y k-γ k := by
    have q := quot_close (N := num α α' h γ) (N' := num α α' h (g y)) hD hD' hL (hinv M) d2 (hnum α α' M) ht ht1
    refine q.trans ?_
    have q1 := num_sub_pn ht α α' M h (g y) γ
    have q2 := mul_le_mul_of_nonneg_left (d1 t ht ht1) (by positivity : 0 ≤ a*Cc)
    calc _ ≤ 2*L*(a*covErr t M h (fun k => g y k-γ k)+a*Cc*(c1*covErr t M h fun k => g y k-γ k)) :=
          mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by positivity)
      _ = _ := by ring
  have hc : 0 ≤ 2*L*(a+a*Cc*c1) := by positivity
  constructor
  · calc _ ≤ 2*L*(a+a*Cc*c1)*(c2*(1/(1-s))*(e/β)) := (hq s hs hs1.le).trans (mul_le_mul_of_nonneg_left b1 hc)
      _ = 2*L*(a+a*Cc*c1)*(c2*(1/(1-s)))*(e/β) := by ring
      _ ≤ A*(e/β) := mul_le_mul_of_nonneg_right hA3 (by positivity)
  · calc _ ≤ 2*L*(a+a*Cc*c1)*(c2*(M*e/β)) := (hq 1 zero_le_one le_rfl).trans (mul_le_mul_of_nonneg_left b2 hc)
      _ = 2*L*(a+a*Cc*c1)*c2*(M*e/β) := by ring
      _ ≤ A*(M*e/β) := mul_le_mul_of_nonneg_right hA4 (by positivity)

end Random

/-- **The error of the estimated reduction.** `c` has absolute sum at most `A`; `θ_m` is at most `B s^m`; the estimates
`θ̂_m` are within `Θ` of `θ_m` for `m < M`. -/
theorem assembly {c c' : ℝ⟦X⟧} {θ θ' : ℕ → ℝ} {A B s Θ : ℝ} {M : ℕ} (hc : ∀ M, pn 1 M c ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hθ : ∀ m, |θ m| ≤ B*s^m) (hΘ : ∀ m < M, |θ' m-θ m| ≤ Θ) :
    |∑ m ∈ Finset.range M, coeff m c'*θ' m-∑' m, coeff m c*θ m| ≤
      |∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m)|+B*pn s M (c'-c)+pn 1 M (c'-c)*Θ+A*(B*s^M) := by
  have hA := absSum_of_pn hc
  have hsum : Summable fun m => ‖coeff m c*θ m‖ := by
    refine (hA.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hθ m).trans (mul_le_of_le_one_right hB (pow_le_one₀ hs hs1))) (abs_nonneg _)
  have htail : |∑' m, coeff (m+M) c*θ (m+M)| ≤ A*(B*s^M) := by
    have hA' : Summable fun m => |coeff (m+M) c| := (summable_nat_add_iff M).mpr hA
    have h2 : Summable fun m => |coeff (m+M) c| * (B*s^M) := hA'.mul_right _
    have h3 : ‖∑' m, coeff (m+M) c*θ (m+M)‖ ≤ ∑' m, |coeff (m+M) c| * (B*s^M) :=
      tsum_of_norm_bounded h2.hasSum fun m => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((hθ _).trans (mul_le_mul_of_nonneg_left ?_ hB)) (abs_nonneg _)
        exact pow_le_pow_of_le_one hs hs1 (Nat.le_add_left M m)
    rw [Real.norm_eq_abs, tsum_mul_right] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h4 : ∑' m, |coeff m c| ≤ A := by
      refine hA.tsum_le_of_sum_range_le fun M => ?_
      have := hc M; unfold pn at this; simpa using this
    refine le_trans ?_ h4
    have h5 := hA.sum_add_tsum_nat_add M
    have h6 : 0 ≤ ∑ m ∈ Finset.range M, |coeff m c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hsplit := hsum.of_norm.sum_add_tsum_nat_add M
  have e1 : ∑ m ∈ Finset.range M, coeff m c'*θ' m-∑' m, coeff m c*θ m =
      (∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m))+(∑ m ∈ Finset.range M, coeff m (c'-c)*θ m)+
        (∑ m ∈ Finset.range M, coeff m (c'-c)*(θ' m-θ m))-∑' m, coeff (m+M) c*θ (m+M) := by
    rw [← hsplit]
    have : ∑ m ∈ Finset.range M, coeff m c'*θ' m-∑ m ∈ Finset.range M, coeff m c*θ m =
        (∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m))+(∑ m ∈ Finset.range M, coeff m (c'-c)*θ m)+
          ∑ m ∈ Finset.range M, coeff m (c'-c)*(θ' m-θ m) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [map_sub]; ring
    linarith
  have t1 : |∑ m ∈ Finset.range M, coeff m (c'-c)*θ m| ≤ B*pn s M (c'-c) := by
    unfold pn
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul]
    calc _ ≤ |coeff m (c'-c)| * (B*s^m) := mul_le_mul_of_nonneg_left (hθ m) (abs_nonneg _)
      _ = _ := by ring
  have t2 : |∑ m ∈ Finset.range M, coeff m (c'-c)*(θ' m-θ m)| ≤ pn 1 M (c'-c)*Θ := by
    unfold pn
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [abs_mul, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (hΘ m (Finset.mem_range.mp hm)) (abs_nonneg _)
  rw [e1]
  have a1 := abs_sub ((∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m))+(∑ m ∈ Finset.range M, coeff m (c'-c)*θ m)+
    (∑ m ∈ Finset.range M, coeff m (c'-c)*(θ' m-θ m))) (∑' m, coeff (m+M) c*θ (m+M))
  have a2 := abs_add_le ((∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m))+(∑ m ∈ Finset.range M, coeff m (c'-c)*θ m))
    (∑ m ∈ Finset.range M, coeff m (c'-c)*(θ' m-θ m))
  have a3 := abs_add_le (∑ m ∈ Finset.range M, coeff m c*(θ' m-θ m)) (∑ m ∈ Finset.range M, coeff m (c'-c)*θ m)
  linarith

end Paper1Revision95H
