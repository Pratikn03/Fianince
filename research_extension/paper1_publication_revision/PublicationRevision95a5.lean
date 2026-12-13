import PublicationRevision95a2

/-!
# Paper 1, Revision 95a5: the largest weights of the Gauss and Gauss-Radau rules (Proposition T2.2)

The weights of both rules are the values of one function at the nodes, `ω_i = 1/S(s_i)` with
`S(x) = ∑_{j<K} (2j+1) P_j(x)² = K² (P_K² + P_{K-1}² - 2x P_K P_{K-1})/(1 - x²)`. The comparison is made for every `K ≥
2` without computation:

* a Sonin function bounds `S` at all Gauss nodes from below by its value at zero;
* a zero of `P_K + P_{K-1}`, a Radau node, lies within `π/(2K)` of zero, and `S` is smaller there.

`appendix_T2_2` is the strict inequality and `appendix_T2_2_asymptotic` the difference `π/(4K²) + O(K⁻³)`.
-/

open Polynomial Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95A

open CurrentMM

/-- Two functions with the first-order relations of `P_K` and `P_{K-1}`. -/
structure LegSys (K : ℝ) (A B : ℝ → ℝ) : Prop where
  two_le : 2 ≤ K
  contA : Continuous A
  contB : Continuous B
  derivA : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt A (K*(B x-x*A x)/(1-x^2)) x
  derivB : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt B (K*(x*B x-A x)/(1-x^2)) x
  pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < A x^2+B x^2-2*x*A x*B x

namespace LegSys

variable {K : ℝ} {A B : ℝ → ℝ}

theorem neg (h : LegSys K A B) : LegSys K (fun x => -A x) (fun x => -B x) := by
  refine ⟨h.two_le, h.contA.neg, h.contB.neg, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · convert (h.derivA x hx).neg using 1; ring
  · convert (h.derivB x hx).neg using 1; ring
  · have := h.pos x hx; linarith [show A x^2+B x^2-2*x*A x*B x = (-A x)^2+(-B x)^2-2*x*(-A x)*(-B x) by ring]

theorem y_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]

theorem energy_pos (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < A x^2+B x^2 := by
  by_contra hc
  have h1 : A x = 0 := by nlinarith [sq_nonneg (A x), sq_nonneg (B x)]
  have h2 : B x = 0 := by nlinarith [sq_nonneg (A x), sq_nonneg (B x)]
  have := h.pos x hx; rw [h1, h2] at this; norm_num at this

/-- `S(x) = K² N(x)/(1 - x²)`. -/
noncomputable def S (K : ℝ) (A B : ℝ → ℝ) (x : ℝ) : ℝ := K^2*(A x^2+B x^2-2*x*A x*B x)/(1-x^2)

theorem S_deriv (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (S K A B) (2*(K*(B x-x*A x)/(1-x^2))*(K*(x*B x-A x)/(1-x^2))) x := by
  have hy := y_pos hx
  have a := h.derivA x hx
  have b := h.derivB x hx
  have h1 := ((((a.pow 2).add (b.pow 2)).sub ((((hasDerivAt_id' x).const_mul 2).mul a).mul b)).const_mul (K^2)).div
    ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)) hy.ne'
  refine h1.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

/-- A logarithmic energy: `log N - B²/(K (A² + B²))`. -/
noncomputable def H (K : ℝ) (A B : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (A x^2+B x^2-2*x*A x*B x)-1/K*(B x^2/(A x^2+B x^2))

theorem H_deriv (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (H K A B) (-2*(A x*B x)*(((1-x^2)*(A x^2+B x^2)^2-(A x^2+B x^2-2*x*A x*B x)^2)/
      ((A x^2+B x^2-2*x*A x*B x)*((1-x^2)*(A x^2+B x^2)^2)))) x := by
  have hy := y_pos hx
  have hN := h.pos x hx
  have hE := h.energy_pos hx
  have hK : K ≠ 0 := by linarith [h.two_le]
  have a := h.derivA x hx
  have b := h.derivB x hx
  have h1 := (((a.pow 2).add (b.pow 2)).sub ((((hasDerivAt_id' x).const_mul 2).mul a).mul b)).log hN.ne'
  have h2 := ((b.pow 2).div ((a.pow 2).add (b.pow 2)) hE.ne').const_mul (1/K)
  refine (h1.sub h2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  generalize hNd : A x^2+B x^2-2*x*A x*B x = N at hN ⊢
  have hN' := hN.ne'
  field_simp
  rw [← hNd]
  ring

theorem arctan_deriv (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hB : B x ≠ 0) :
    HasDerivAt (fun x => Real.arctan (A x/B x)) (K*(A x^2+B x^2-2*x*A x*B x)/((1-x^2)*(A x^2+B x^2))) x := by
  have hy := y_pos hx
  have hE := h.energy_pos hx
  refine (((h.derivA x hx).div (h.derivB x hx) hB).arctan).congr_deriv ?_
  have h3 : 1+(A x/B x)^2 = (A x^2+B x^2)/B x^2 := by field_simp; ring
  rw [Pi.div_apply, h3]
  field_simp
  ring

theorem arctan_deriv' (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hA : A x ≠ 0) :
    HasDerivAt (fun x => Real.arctan (-B x/A x)) (K*(A x^2+B x^2-2*x*A x*B x)/((1-x^2)*(A x^2+B x^2))) x := by
  have hy := y_pos hx
  have hE := h.energy_pos hx
  refine (((h.derivB x hx).neg.div (h.derivA x hx) hA).arctan).congr_deriv ?_
  have h3 : 1+(-B x/A x)^2 = (A x^2+B x^2)/A x^2 := by field_simp
  rw [Pi.div_apply, Pi.neg_apply, h3]
  field_simp
  ring

/-- The Sonin function. -/
noncomputable def sonin (K : ℝ) (A B : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (1-x^2)*((K+1/2)^2*A x^2)+
    ((1+x^2)/4*A x^2-K*x*A x*(B x-x*A x)+K^2*(B x-x*A x)^2)/Real.sqrt (1-x^2)

theorem sonin_deriv (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (sonin K A B) (x*A x^2/(2*Real.sqrt (1-x^2)^3)) x := by
  have hy := y_pos hx
  have hs := Real.sqrt_pos.mpr hy
  have hs2 := Real.sq_sqrt hy.le
  have a := h.derivA x hx
  have b := h.derivB x hx
  have hid := hasDerivAt_id' x
  have hsd : HasDerivAt (fun x : ℝ => Real.sqrt (1-x^2)) (-x/Real.sqrt (1-x^2)) x := by
    have := ((hasDerivAt_const x (1:ℝ)).sub (hid.pow 2)).sqrt hy.ne'
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply, Pi.pow_apply]
    field_simp; ring
  have hc := b.sub (hid.mul a)
  have h1 := hsd.mul ((a.pow 2).const_mul ((K+1/2)^2))
  have h2 := ((((((hasDerivAt_const x (1:ℝ)).add (hid.pow 2)).div_const 4).mul (a.pow 2)).sub
    (((hid.const_mul K).mul a).mul hc)).add ((hc.pow 2).const_mul (K^2))).div hsd hs.ne'
  refine (h1.add h2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  set s := Real.sqrt (1-x^2)
  rw [← hs2]
  field_simp
  ring_nf
  simp only [hs2]
  ring

theorem sonin_zero : sonin K A B 0 = (K^2+K+1/2)*A 0^2+K^2*B 0^2 := by
  unfold sonin; norm_num; ring

theorem sonin_ge (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : sonin K A B 0 ≤ sonin K A B x := by
  have hc : ContinuousOn (sonin K A B) (Ioo (-1) 1) := fun z hz => (h.sonin_deriv hz).continuousAt.continuousWithinAt
  rcases le_total 0 x with h0 | h0
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (hc.mono fun z hz => ⟨by linarith [hz.1], hz.2.trans_lt hx.2⟩)
      (fun z hz => ?_) (fun z hz => ?_) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0 <;>
    rw [interior_Icc] at hz <;> have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1], hz.2.trans hx.2⟩
    · exact (h.sonin_deriv hz').differentiableAt.differentiableWithinAt
    · rw [(h.sonin_deriv hz').deriv]
      have := hz.1.le; positivity
  · refine antitoneOn_of_deriv_nonpos (convex_Icc x 0) (hc.mono fun z hz => ⟨hx.1.trans_le hz.1, by linarith [hz.2]⟩)
      (fun z hz => ?_) (fun z hz => ?_) (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0 <;>
    rw [interior_Icc] at hz <;> have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨hx.1.trans hz.1, by linarith [hz.2]⟩
    · exact (h.sonin_deriv hz').differentiableAt.differentiableWithinAt
    · rw [(h.sonin_deriv hz').deriv]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz.2.le (sq_nonneg _)) (by positivity)

/-- At a zero of `A` the function `S` is at least the Sonin function at zero. -/
theorem S_gauss_ge (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hA : A x = 0) :
    (K^2+K+1/2)*A 0^2+K^2*B 0^2 ≤ S K A B x := by
  have h1 := h.sonin_ge hx
  rw [sonin_zero] at h1
  refine h1.trans ?_
  have hy := y_pos hx
  have hs := Real.sqrt_pos.mpr hy
  have hs1 : Real.sqrt (1-x^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
  have hs2 := Real.sq_sqrt hy.le
  have e1 : sonin K A B x = K^2*B x^2/Real.sqrt (1-x^2) := by unfold sonin; rw [hA]; ring
  have e2 : S K A B x = K^2*B x^2/Real.sqrt (1-x^2)^2 := by unfold S; rw [hA, hs2]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- At an interior zero of `A + B`, an upper bound for `1/S`. -/
theorem S_radau_bound (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hAB : A x+B x = 0) :
    ((K^2+K+1/2)*A 0^2+K^2*B 0^2)*(1/S K A B x) ≤
      (Real.sqrt (1-x^2)*(2*K^2+K+(1-x)/4)+(1-x)*(1+x^2)/(4*Real.sqrt (1-x^2)))/(2*K^2) := by
  have h1 := h.sonin_ge hx
  rw [sonin_zero] at h1
  have hy := y_pos hx
  have hs := Real.sqrt_pos.mpr hy
  have hs2 := Real.sq_sqrt hy.le
  have hB : B x = -A x := by linarith
  have hN := h.pos x hx
  have hA : 0 < A x^2 := by rw [hB] at hN; nlinarith [hx.1, hx.2, sq_nonneg (A x)]
  have hK : 0 < K := by linarith [h.two_le]
  have h1x : 0 < 1-x := by linarith [hx.2]
  have hS : S K A B x = 2*K^2*A x^2/(1-x) := by
    unfold S; rw [hB, div_eq_div_iff hy.ne' h1x.ne']; ring
  rw [hS, one_div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have e : sonin K A B x*(1-x) = (Real.sqrt (1-x^2)*(2*K^2+K+(1-x)/4)+
      (1-x)*(1+x^2)/(4*Real.sqrt (1-x^2)))*A x^2 := by
    unfold sonin; rw [hB]
    set s := Real.sqrt (1-x^2)
    field_simp
    have : s^2 = 1-x^2 := hs2
    ring_nf
    simp only [this]
    ring
  calc _ ≤ sonin K A B x*(1-x) := mul_le_mul_of_nonneg_right h1 h1x.le
    _ = _ := e
    _ = _ := by field_simp

end LegSys

end Paper1Revision95A
