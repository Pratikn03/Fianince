import PublicationRevision95a5
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Paper 1, Revision 95a6: nodes near zero, and Proposition T2.2

`LegSys.odd_zero`, `LegSys.even_zero`, `LegSys.even_gauss_zero`: a zero of `P_K + P_{K-1}`, and for even `K` one of
`P_K`, within `π/(2K)` of zero, with the size of `S` there.
-/

open Polynomial Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95A

open CurrentMM

/-- A lower bound for the derivative of the logarithmic energy, left of zero. -/
theorem energy_slope {A B x : ℝ} (hx0 : x ≤ 0) (hx : -x < 4/5) (hA : A ≤ 0) (hB : 0 < B)
    (hN : 0 < A^2+B^2-2*x*A*B) :
    -(14*x^2) ≤ -2*(A*B)*(((1-x^2)*(A^2+B^2)^2-(A^2+B^2-2*x*A*B)^2)/
      ((A^2+B^2-2*x*A*B)*((1-x^2)*(A^2+B^2)^2))) := by
  have hE : 0 < A^2+B^2 := by positivity
  have hxA : 0 ≤ x*A := mul_nonneg_of_nonpos_of_nonpos hx0 hA
  have hAB2 : -2*(A*B) ≤ A^2+B^2 := by nlinarith [sq_nonneg (A+B)]
  have hAB0 : 0 ≤ -2*(A*B) := by nlinarith [mul_nonneg (neg_nonneg.mpr hA) hB.le]
  have hNE : A^2+B^2-2*x*A*B ≤ A^2+B^2 := by nlinarith [mul_nonneg hxA hB.le]
  have hN5 : (A^2+B^2)/5 ≤ A^2+B^2-2*x*A*B := by
    have h1 : -x*(-2*(A*B)) ≤ 4/5*(A^2+B^2) := mul_le_mul hx.le hAB2 hAB0 (by norm_num)
    linarith [show 2*x*A*B = -x*(-2*(A*B)) by ring]
  have hy5 : 9/25 ≤ 1-x^2 := by nlinarith
  generalize A^2+B^2 = E at *
  generalize E-2*x*A*B = N at *
  generalize -2*(A*B) = p at *
  have hy : 0 < 1-x^2 := by linarith
  have hden : 0 < N*((1-x^2)*E^2) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hden]
  have hlow : -(x^2*E^2) ≤ (1-x^2)*E^2-N^2 := by nlinarith [pow_le_pow_left₀ hN.le hNE 2]
  have h1 : -(E*(x^2*E^2)) ≤ p*((1-x^2)*E^2-N^2) := by
    calc -(E*(x^2*E^2)) ≤ -(p*(x^2*E^2)) := neg_le_neg (mul_le_mul_of_nonneg_right hAB2 (by positivity))
      _ = p*(-(x^2*E^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hAB0
  refine le_trans ?_ h1
  have h3 : E/14 ≤ N*(1-x^2) := by
    calc E/14 ≤ E/5*(9/25) := by linarith
      _ ≤ _ := mul_le_mul hN5 hy5 (by norm_num) hN.le
  have h2 : E/14*E^2 ≤ N*(1-x^2)*E^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
  linarith [show -(14*x^2)*(N*((1-x^2)*E^2)) = -14*(x^2*(N*(1-x^2)*E^2)) by ring,
    show -(E*(x^2*E^2)) = -14*(x^2*(E/14*E^2)) by ring]

namespace LegSys

variable {K : ℝ} {A B : ℝ → ℝ}

theorem D_deriv (h : LegSys K A B) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x => A x-x*B x) ((K-1)*B x) x := by
  have hy := y_pos hx
  refine ((h.derivA x hx).sub ((hasDerivAt_id' x).mul (h.derivB x hx))).congr_deriv ?_
  field_simp; ring

/-- Left of zero: as long as `A + B > 0`, `B` stays positive and `A < x B`. -/
theorem odd_region (h : LegSys K A B) (hA0 : A 0 = 0) (hB0 : 0 < B 0) {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 0)
    (hpos : ∀ x ∈ Ioc v 0, 0 < A x+B x) : ∀ x ∈ Icc v 0, 0 < B x ∧ (x < 0 → A x < x*B x) := by
  have hK := h.two_le
  have hD : ∀ w ∈ Ico v 0, (∀ x ∈ Ioc w 0, 0 < B x) → A w < w*B w := by
    intro w hw hBw
    have hcont : Continuous fun x => A x-x*B x := h.contA.sub (continuous_id.mul h.contB)
    have hm : StrictMonoOn (fun x => A x-x*B x) (Icc w 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(h.D_deriv ⟨by linarith [hv.1, hw.1, hx.1], by linarith [hx.2]⟩).deriv]
      exact mul_pos (by linarith) (hBw x ⟨hx.1, hx.2.le⟩)
    have := hm (left_mem_Icc.mpr hw.2.le) (right_mem_Icc.mpr hw.2.le) hw.2
    simp only [hA0, zero_mul, sub_zero] at this; linarith
  have hBpos : ∀ x ∈ Icc v 0, 0 < B x := by
    by_contra hc
    push Not at hc
    obtain ⟨z, hz, hBz⟩ := hc
    have hcomp : IsCompact (Icc v 0 ∩ B ⁻¹' Iic 0) := isCompact_Icc.inter_right (isClosed_Iic.preimage h.contB)
    obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn ⟨z, hz, hBz⟩ continuous_id.continuousOn
    have hw0 : w < 0 := by
      rcases hw.1.2.eq_or_lt with h0 | h0
      · exfalso; have := hw.2; rw [h0] at this; exact absurd hB0 (not_lt.mpr this)
      · exact h0
    have hright : ∀ x ∈ Ioc w 0, 0 < B x := fun x hx => by
      by_contra hcx
      have := hmax (show x ∈ Icc v 0 ∩ B ⁻¹' Iic 0 from ⟨⟨hw.1.1.trans hx.1.le, hx.2⟩, not_lt.mp hcx⟩)
      exact absurd hx.1 (not_lt.mpr this)
    have hBw : 0 ≤ B w := by
      refine ge_of_tendsto (h.contB.continuousWithinAt (s := Ioi w) (x := w)) ?_
      filter_upwards [Ioo_mem_nhdsGT hw0] with x hx using (hright x ⟨hx.1, hx.2.le⟩).le
    have hBw0 : B w = 0 := le_antisymm hw.2 hBw
    have hAw := hD w ⟨hw.1.1, hw0⟩ hright
    rw [hBw0, mul_zero] at hAw
    have hsum : 0 ≤ A w+B w := by
      refine ge_of_tendsto ((h.contA.add h.contB).continuousWithinAt (s := Ioi w) (x := w)) ?_
      filter_upwards [Ioo_mem_nhdsGT hw0] with x hx using (hpos x ⟨hw.1.1.trans_lt hx.1, hx.2.le⟩).le
    linarith
  exact fun x hx => ⟨hBpos x hx, fun hx0 => hD x ⟨hx.1, hx0⟩ fun z hz => hBpos z ⟨hx.1.trans hz.1.le, hz.2⟩⟩

/-- `A(0) = 0`: a zero of `A + B` in `[-π/(2K), 0)` with `S` smaller than at zero, and the size of `S` there. -/
theorem odd_zero (h : LegSys K A B) (hA0 : A 0 = 0) (hB0 : 0 < B 0) :
    ∃ u ∈ Ico (-(Real.pi/(2*K))) 0, A u+B u = 0 ∧ LegSys.S K A B u < LegSys.S K A B 0 ∧
      H K A B u ≤ H K A B 0+14*(Real.pi/(2*K))^3 ∧ 0 < B u := by
  have hK := h.two_le
  have hpi := Real.pi_pos
  set d := Real.pi/(2*K) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < 4/5 := by
    rw [hd, div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_lt_d2]
  have hex : ∃ x ∈ Icc (-d) 0, A x+B x ≤ 0 := by
    by_contra hc
    push Not at hc
    have hreg := h.odd_region hA0 hB0 (v := -d) ⟨by linarith, by linarith⟩ fun x hx => hc x ⟨hx.1.le, hx.2⟩
    have hmono : MonotoneOn (fun x => Real.arctan (A x/B x)-K/2*x) (Icc (-d) 0) := by
      have hdv : ∀ x ∈ Icc (-d) 0, HasDerivAt (fun x => Real.arctan (A x/B x)-K/2*x)
          (K*(A x^2+B x^2-2*x*A x*B x)/((1-x^2)*(A x^2+B x^2))-K/2) x := fun x hx => by
        have := (h.arctan_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hreg x hx).1.ne').sub
          ((hasDerivAt_id' x).const_mul (K/2))
        exact this.congr_deriv (by ring)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hdv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdv x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(hdv x hx').deriv, sub_nonneg]
      have hx1 : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy := y_pos hx1
      have hE := h.energy_pos hx1
      obtain ⟨hB, hA⟩ := hreg x hx'
      have hA' : A x ≤ 0 := (hA hx.2).le.trans (mul_nonpos_of_nonpos_of_nonneg hx.2.le hB.le)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : 2*(-x)*(-A x)*B x ≤ (-x)*(A x^2+B x^2) := by
        nlinarith [sq_nonneg (-A x-B x), mul_nonneg (neg_nonneg.mpr hx.2.le) (sq_nonneg (-A x-B x))]
      have h2 : (1-x^2)*(A x^2+B x^2) ≤ 2*(A x^2+B x^2-2*x*A x*B x) := by nlinarith [sq_nonneg (1+x)]
      nlinarith
    have h1 := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith : -d ≤ 0)
    simp only [hA0, zero_div, Real.arctan_zero, mul_zero, sub_zero] at h1
    have h2 : Real.arctan (A (-d)/B (-d)) ≤ Real.arctan (-1) := by
      rw [Real.arctan_neg, Real.arctan_one]
      have : K/2*d = Real.pi/4 := by rw [hd]; field_simp; ring
      linarith
    have h3 := Real.arctan_strictMono.le_iff_le.mp h2
    have hB := (hreg (-d) (left_mem_Icc.mpr (by linarith))).1
    rw [div_le_iff₀ hB] at h3
    have := hc (-d) (left_mem_Icc.mpr (by linarith)); linarith
  obtain ⟨z, hz, hz0⟩ := hex
  have hcomp : IsCompact (Icc (-d) 0 ∩ (fun x => A x+B x) ⁻¹' Iic 0) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage (h.contA.add h.contB))
  obtain ⟨u, hu, hmax⟩ := hcomp.exists_isMaxOn ⟨z, hz, hz0⟩ continuous_id.continuousOn
  have hu0 : u < 0 := by
    rcases hu.1.2.eq_or_lt with h0 | h0
    · exfalso; have : A u+B u ≤ 0 := hu.2; rw [h0, hA0] at this; linarith
    · exact h0
  have hright : ∀ x ∈ Ioc u 0, 0 < A x+B x := fun x hx => by
    by_contra hcx
    have := hmax (show x ∈ Icc (-d) 0 ∩ (fun x => A x+B x) ⁻¹' Iic 0 from
      ⟨⟨hu.1.1.trans hx.1.le, hx.2⟩, not_lt.mp hcx⟩)
    exact absurd hx.1 (not_lt.mpr this)
  have hzero : A u+B u = 0 := le_antisymm hu.2 (by
    refine ge_of_tendsto ((h.contA.add h.contB).continuousWithinAt (s := Ioi u) (x := u)) ?_
    filter_upwards [Ioo_mem_nhdsGT hu0] with x hx using (hright x ⟨hx.1, hx.2.le⟩).le)
  have hreg := h.odd_region hA0 hB0 (v := u) ⟨by linarith [hu.1.1], hu0⟩ hright
  have hin : ∀ x ∈ Icc u 0, x ∈ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hu.1.1, hx.1], by linarith [hx.2]⟩
  refine ⟨u, ⟨hu.1.1, hu0⟩, hzero, ?_, ?_, (hreg u (left_mem_Icc.mpr hu0.le)).1⟩
  · have hm : StrictMonoOn (LegSys.S K A B) (Icc u 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx => (h.S_deriv (hin x hx)).continuousAt.continuousWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(h.S_deriv (hin x hx')).deriv]
      have hy := y_pos (hin x hx')
      obtain ⟨hB, hA⟩ := hreg x hx'
      have hA1 := hA hx.2
      have hA' : A x ≤ 0 := hA1.le.trans (mul_nonpos_of_nonpos_of_nonneg hx.2.le hB.le)
      have hAB := hright x ⟨hx.1, hx.2.le⟩
      have h1 : 0 < B x-x*A x := by nlinarith [(hin x hx').1, mul_nonneg (neg_nonneg.mpr hx.2.le) (neg_nonneg.mpr hA')]
      have h2 : 0 < x*B x-A x := by linarith
      have hK0 : 0 < K := by linarith
      positivity
    exact hm (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0
  · have hm : MonotoneOn (fun x => H K A B x+14*d^2*x) (Icc u 0) := by
      have hdv : ∀ x ∈ Icc u 0, HasDerivAt (fun x => H K A B x+14*d^2*x) _ x := fun x hx =>
        (h.H_deriv (hin x hx)).add ((hasDerivAt_id' x).const_mul (14*d^2))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hdv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdv x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(hdv x hx').deriv, mul_one]
      have hy := y_pos (hin x hx')
      have hN := h.pos x (hin x hx')
      have hE := h.energy_pos (hin x hx')
      obtain ⟨hB, hA⟩ := hreg x hx'
      have hA' : A x ≤ 0 := (hA hx.2).le.trans (mul_nonpos_of_nonpos_of_nonneg hx.2.le hB.le)
      have hxd : -x ≤ d := by linarith [hu.1.1, hx.1]
      have hfrac := energy_slope hx.2.le (by linarith) hA' hB hN
      have hxsq : x^2 ≤ d^2 := by nlinarith [hx.2]
      linarith
    have h1 := hm (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0.le
    simp only [mul_zero, add_zero] at h1
    nlinarith [hu.1.1, mul_nonneg (sq_nonneg d) (by linarith [hu.1.1] : 0 ≤ u+d)]

/-- Right of zero, `B(0) = 0`, `K = 2j`: as long as a sum `A + c B` (`c ∈ {0, 1}`) is positive, `A > 0 ≥ B`. -/
theorem even_region (h : LegSys K A B) {j : ℕ} (hj : K = 2*j) (hB0 : B 0 = 0) (hA0 : 0 < A 0) {c v : ℝ}
    (hc : 0 ≤ c) (hv : v ∈ Ioo (0:ℝ) 1) (hpos : ∀ x ∈ Ico 0 v, 0 < A x+c*B x) (hc' : 0 < c ∨ 0 < A v) :
    ∀ x ∈ Icc 0 v, 0 < A x ∧ B x ≤ 0 := by
  have hK := h.two_le
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hj; norm_num at hj; linarith
    · exact h0
  have hcont : Continuous fun x : ℝ => (1-x^2)^j*B x := ((continuous_const.sub (continuous_pow 2)).pow j).mul h.contB
  have hg : ∀ w ∈ Ioc 0 v, (∀ x ∈ Ico 0 w, 0 < A x) → B w < 0 := by
    intro w hw hAw
    have hm : StrictAntiOn (fun x : ℝ => (1-x^2)^j*B x) (Icc 0 w) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      have hx1 : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hw.2, hv.2]⟩
      have hy := y_pos hx1
      have hdv := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).pow j).mul (h.derivB x hx1)
      have e : (1-x^2)^j = (1-x^2)^(j-1)*(1-x^2) := by rw [← pow_succ]; congr 1; omega
      have hd2 : HasDerivAt (fun x : ℝ => (1-x^2)^j*B x) (-((1-x^2)^(j-1)*(K*A x))) x := by
        refine hdv.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply, Pi.pow_apply]
        rw [e, hj]; field_simp; ring
      rw [hd2.deriv, neg_lt_zero]
      have := hAw x ⟨hx.1.le, hx.2⟩
      have hK0 : 0 < K := by linarith
      positivity
    have h1 := hm (left_mem_Icc.mpr hw.1.le) (right_mem_Icc.mpr hw.1.le) hw.1
    simp only [hB0, mul_zero] at h1
    have hy : 0 < (1-w^2)^j := pow_pos (y_pos ⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩) _
    by_contra hcw
    exact absurd h1 (not_lt.mpr (mul_nonneg hy.le (not_lt.mp hcw)))
  have hApos : ∀ x ∈ Icc 0 v, 0 < A x := by
    by_contra hcc
    push Not at hcc
    obtain ⟨z, hz, hAz⟩ := hcc
    have hcomp : IsCompact (Icc 0 v ∩ A ⁻¹' Iic 0) := isCompact_Icc.inter_right (isClosed_Iic.preimage h.contA)
    obtain ⟨w, hw, hmin⟩ := hcomp.exists_isMinOn ⟨z, hz, hAz⟩ continuous_id.continuousOn
    have hw0 : 0 < w := by
      rcases hw.1.1.eq_or_lt with h0 | h0
      · exfalso; have : A w ≤ 0 := hw.2; rw [← h0] at this; linarith
      · exact h0
    have hleft : ∀ x ∈ Ico 0 w, 0 < A x := fun x hx => by
      by_contra hcx
      have := hmin (show x ∈ Icc 0 v ∩ A ⁻¹' Iic 0 from ⟨⟨hx.1, hx.2.le.trans hw.1.2⟩, not_lt.mp hcx⟩)
      exact absurd hx.2 (not_lt.mpr this)
    have hBw := hg w ⟨hw0, hw.1.2⟩ hleft
    have hAw : A w ≤ 0 := hw.2
    rcases hw.1.2.eq_or_lt with h0 | h0
    · rcases hc' with hc' | hc'
      · have hsum : 0 ≤ A w+c*B w := by
          refine ge_of_tendsto ((h.contA.add (continuous_const.mul h.contB)).continuousWithinAt (s := Iio w) (x := w))
              ?_
          filter_upwards [Ioo_mem_nhdsLT hw0] with x hx using (hpos x ⟨hx.1.le, hx.2.trans_le hw.1.2⟩).le
        nlinarith
      · rw [← h0] at hc'; linarith
    · have := hpos w ⟨hw0.le, h0⟩; nlinarith
  intro x hx
  refine ⟨hApos x hx, ?_⟩
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, hB0]
  · exact (hg x ⟨h0, hx.2⟩ fun z hz => hApos z ⟨hz.1, hz.2.le.trans hx.2⟩).le

/-- On a region with `A > 0 ≥ B`, right of zero, the energy `H` falls and the angle `arctan(-B/A)` grows at rate `K`. -/
theorem even_monotone (h : LegSys K A B) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hreg : ∀ x ∈ Ico 0 v, 0 < A x ∧ B x ≤ 0) :
    H K A B v ≤ H K A B 0 ∧ ((0 < A v) → Real.arctan (-B 0/A 0)+K*v ≤ Real.arctan (-B v/A v)) := by
  have hK := h.two_le
  have hin : ∀ x ∈ Icc 0 v, x ∈ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hv.2]⟩
  have hNE : ∀ x ∈ Ioo 0 v, A x^2+B x^2 ≤ A x^2+B x^2-2*x*A x*B x := fun x hx => by
    obtain ⟨h1, h2⟩ := hreg x ⟨hx.1.le, hx.2⟩
    nlinarith [mul_nonneg (mul_nonneg hx.1.le h1.le) (neg_nonneg.mpr h2)]
  constructor
  · have hm : AntitoneOn (H K A B) (Icc 0 v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (h.H_deriv (hin x hx)).continuousAt.continuousWithinAt)
        (fun x hx => (h.H_deriv (hin x (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(h.H_deriv (hin x hx')).deriv]
      have hy := y_pos (hin x hx')
      have hN := h.pos x (hin x hx')
      have hE := h.energy_pos (hin x hx')
      obtain ⟨h1, h2⟩ := hreg x ⟨hx.1.le, hx.2⟩
      have h3 := hNE x hx
      refine mul_nonpos_of_nonneg_of_nonpos (by nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h2)])
        (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      nlinarith [pow_le_pow_left₀ hE.le h3 2, mul_nonneg (sq_nonneg x) (sq_nonneg (A x^2+B x^2))]
    exact hm (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le) hv.1.le
  · intro hAv
    have hA : ∀ x ∈ Icc 0 v, 0 < A x := fun x hx => by
      rcases hx.2.eq_or_lt with h0 | h0
      · rw [h0]; exact hAv
      · exact (hreg x ⟨hx.1, h0⟩).1
    have hdv : ∀ x ∈ Icc 0 v, HasDerivAt (fun x => Real.arctan (-B x/A x)-K*x)
        (K*(A x^2+B x^2-2*x*A x*B x)/((1-x^2)*(A x^2+B x^2))-K) x := fun x hx => by
      have := (h.arctan_deriv' (hin x hx) (hA x hx).ne').sub ((hasDerivAt_id' x).const_mul K)
      exact this.congr_deriv (by ring)
    have hm : MonotoneOn (fun x => Real.arctan (-B x/A x)-K*x) (Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hdv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdv x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [interior_Icc] at hx
      rw [(hdv x hx').deriv, sub_nonneg, le_div_iff₀ (mul_pos (y_pos (hin x hx')) (h.energy_pos (hin x hx')))]
      have hE := h.energy_pos (hin x hx')
      nlinarith [hNE x hx, mul_nonneg (sq_nonneg x) hE.le]
    have := hm (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le) hv.1.le
    simp only [mul_zero, sub_zero] at this; linarith

/-- `B(0) = 0`, `K = 2j`: a zero of `A + B` in `(0, π/(4K)]` and a zero of `A` in `(0, π/(2K)]`, with the energies
there. -/
theorem even_zero (h : LegSys K A B) {j : ℕ} (hj : K = 2*j) (hB0 : B 0 = 0) (hA0 : 0 < A 0) :
    (∃ u ∈ Ioc 0 (Real.pi/(4*K)), A u+B u = 0 ∧ H K A B u ≤ H K A B 0) ∧
    ∃ t ∈ Ioc 0 (Real.pi/(2*K)), A t = 0 ∧ H K A B t ≤ H K A B 0 := by
  have hK := h.two_le
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have key : ∀ c d : ℝ, (c = 0 ∨ c = 1) → 0 < d → d < 1 → (∀ v ∈ Ioc 0 d, (∀ x ∈ Ico 0 v, 0 < A x+c*B x) →
      (∀ x ∈ Ico 0 v, 0 < A x ∧ B x ≤ 0)) → (∃ x ∈ Icc 0 d, A x+c*B x ≤ 0) →
      ∃ u ∈ Ioc 0 d, A u+c*B u = 0 ∧ H K A B u ≤ H K A B 0 := by
    intro c d hc hd0 hd1 hreg hex
    obtain ⟨z, hz, hz0⟩ := hex
    have hcont : Continuous fun x => A x+c*B x := h.contA.add (continuous_const.mul h.contB)
    have hcomp : IsCompact (Icc 0 d ∩ (fun x => A x+c*B x) ⁻¹' Iic 0) :=
      isCompact_Icc.inter_right (isClosed_Iic.preimage hcont)
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn ⟨z, hz, hz0⟩ continuous_id.continuousOn
    have hu0 : 0 < u := by
      rcases hu.1.1.eq_or_lt with h0 | h0
      · exfalso; have : A u+c*B u ≤ 0 := hu.2; rw [← h0, hB0] at this; linarith
      · exact h0
    have hleft : ∀ x ∈ Ico 0 u, 0 < A x+c*B x := fun x hx => by
      by_contra hcx
      have := hmin (show x ∈ Icc 0 d ∩ (fun x => A x+c*B x) ⁻¹' Iic 0 from ⟨⟨hx.1, hx.2.le.trans hu.1.2⟩,
          not_lt.mp hcx⟩)
      exact absurd hx.2 (not_lt.mpr this)
    have hzero : A u+c*B u = 0 := le_antisymm hu.2 (by
      refine ge_of_tendsto (hcont.continuousWithinAt (s := Iio u) (x := u)) ?_
      filter_upwards [Ioo_mem_nhdsLT hu0] with x hx using (hleft x ⟨hx.1.le, hx.2⟩).le)
    exact ⟨u, ⟨hu0, hu.1.2⟩, hzero, (h.even_monotone ⟨hu0, hu.1.2.trans_lt hd1⟩ (hreg u ⟨hu0, hu.1.2⟩ hleft)).1⟩
  constructor
  · set d := Real.pi/(4*K) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d < 1 := by rw [hd, div_lt_one (by linarith)]; linarith
    obtain ⟨u, hu, h1, h2⟩ := key 1 d (Or.inr rfl) hd0 hd1 (fun v hv hp x hx =>
      h.even_region hj hB0 hA0 zero_le_one ⟨hv.1, hv.2.trans_lt hd1⟩ hp (Or.inl one_pos) x ⟨hx.1, hx.2.le⟩) (by
        by_contra hc
        push Not at hc
        have hreg := h.even_region hj hB0 hA0 (c := 1) zero_le_one ⟨hd0, hd1⟩ (fun x hx => hc x ⟨hx.1, hx.2.le⟩)
          (Or.inl one_pos)
        have hAd := (hreg d (right_mem_Icc.mpr hd0.le)).1
        have h3 := (h.even_monotone ⟨hd0, hd1⟩ (fun x hx => hreg x ⟨hx.1, hx.2.le⟩)).2 hAd
        have h4 : K*d = Real.pi/4 := by rw [hd]; field_simp
        rw [hB0, neg_zero, zero_div, Real.arctan_zero, zero_add, h4, ← Real.arctan_one,
          Real.arctan_strictMono.le_iff_le, le_div_iff₀ hAd] at h3
        have := hc d (right_mem_Icc.mpr hd0.le); linarith)
    exact ⟨u, hu, by linarith, h2⟩
  · set d := Real.pi/(2*K) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d < 1 := by rw [hd, div_lt_one (by linarith)]; linarith
    have hsub : ∀ v ∈ Ioc 0 d, (∀ x ∈ Ico 0 v, 0 < A x) → ∀ x ∈ Ico 0 v, 0 < A x ∧ B x ≤ 0 := by
      intro v hv hp x hx
      refine ⟨hp x hx, ?_⟩
      rcases hx.1.eq_or_lt with h0 | h0
      · rw [← h0, hB0]
      · exact (h.even_region hj hB0 hA0 (c := 0) le_rfl ⟨h0, by linarith [hx.2, hv.2]⟩
          (fun z hz => by simpa using hp z ⟨hz.1, hz.2.trans hx.2⟩) (Or.inr (hp x hx)) x ⟨hx.1, le_rfl⟩).2
    obtain ⟨u, hu, h1, h2⟩ := key 0 d (Or.inl rfl) hd0 hd1 (fun v hv hp => hsub v hv fun x hx => by simpa using hp x hx)
        (by
      by_contra hc
      push Not at hc
      simp only [zero_mul, add_zero] at hc
      have h3 := (h.even_monotone ⟨hd0, hd1⟩ (hsub d ⟨hd0, le_rfl⟩ fun x hx => hc x ⟨hx.1, hx.2.le⟩)).2
        (hc d (right_mem_Icc.mpr hd0.le))
      have h4 : K*d = Real.pi/2 := by rw [hd]; field_simp
      rw [hB0, neg_zero, zero_div, Real.arctan_zero, zero_add, h4] at h3
      exact absurd (Real.arctan_lt_pi_div_two _) (not_lt.mpr h3))
    exact ⟨u, hu, by simpa using h1, h2⟩

end LegSys

end Paper1Revision95A
