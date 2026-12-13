import PublicationRevision90c
import PublicationRevision95d17

/-!
# Paper 1, Revision 95G, part 1: the post-cut equation at a given law of the pricing error

For Proposition T21.1(iii). Fix the law of the record: `d = 1 - φ_0` and the atoms `c_i` at the positive memory rates
`r_i`. A pair `(ā, ϱ)` enters through `D = d + ā` and `e = 2 d ϱ²/(1 + ϱ²) ∈ (d, 2d)`; the value `e = 2d` is the limit
`ϱ → ∞`. With `y = D_θ - D` the printed equation `G(y) = 0` is
`(1 - D - y) k(y) = θ {1 - D - y X(D + y)/d}`, `k = 1/h`, `X(z) = ∑ c_i r_i/(z - r_i)`.

* `invRatio`: the function `k`; it starts at one, its chords from the origin flatten, it falls in `e`.
* `IsCutRoot`: the equation on `0 < y < 1 - D`; `cutRoot_exists`, `cutRoot_rigid`: one solution, which moves down when
  `D` or `e` rises.
* `shortfall`: one minus the post-cut budget; `shortfall_lt_of_lt_D`, `shortfall_lt_of_lt_e`: it falls in both.
* `cutRoot_tendsto`: the solution is continuous at `e = 2d`.
* `noRoot_of_slope`, `root_of_slope_neg`: at `θ = 1`, when the equation has a solution `y > 0`.
-/

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95G

/-! ## The impact ratio -/

/-- `k(y) = 1/h(y)`: the ratio `(v + √(v² - s))/(d + √(d² - s))`, `v = d + y`, in terms of `e = d + √(d² - s)`, so that
`s = e (2d - e)`. -/
noncomputable def invRatio (d e y : ℝ) : ℝ := ((d+y)+Real.sqrt ((d+y)^2-e*(2*d-e)))/e

section Ratio

variable {d e y : ℝ}

theorem rad_lower (hd : 0 < d) (hy : 0 ≤ y) : (e-d)^2 ≤ (d+y)^2-e*(2*d-e) := by nlinarith

theorem sqrt_lower (hd : 0 < d) (hy : 0 ≤ y) : e-d ≤ Real.sqrt ((d+y)^2-e*(2*d-e)) :=
  Real.le_sqrt_of_sq_le (rad_lower hd hy)

theorem invRatio_zero (hd : 0 < d) (he : d < e) : invRatio d e 0 = 1 := by
  unfold invRatio
  rw [add_zero, show d^2-e*(2*d-e) = (e-d)^2 by ring, Real.sqrt_sq (by linarith)]
  rw [show d+(e-d) = e by ring]
  exact div_self (by linarith)

theorem invRatio_ge (hd : 0 < d) (he : d < e) (hy : 0 ≤ y) : 1 ≤ invRatio d e y := by
  unfold invRatio
  rw [le_div_iff₀ (by linarith)]
  linarith [sqrt_lower (e := e) hd hy]

theorem invRatio_mono (hd : 0 < d) (he : d < e) {y' : ℝ} (hy : 0 ≤ y) (h : y < y') :
    invRatio d e y < invRatio d e y' := by
  unfold invRatio
  refine div_lt_div_of_pos_right ?_ (by linarith)
  have := Real.sqrt_le_sqrt (show (d+y)^2-e*(2*d-e) ≤ (d+y')^2-e*(2*d-e) by nlinarith)
  linarith

theorem invRatio_continuous : Continuous (fun p : ℝ × ℝ => (d+p.2)+Real.sqrt ((d+p.2)^2-p.1*(2*d-p.1))) := by
  fun_prop

/-- The square root is concave along the ray: its chord from `0` to `y'` lies below it. -/
theorem sqrt_chord (hd : 0 < d) (he : d < e) (he2 : e ≤ 2*d) {y' : ℝ} (hy : 0 < y) (h : y ≤ y') :
    (1-y/y')*(e-d)+y/y'*Real.sqrt ((d+y')^2-e*(2*d-e)) ≤ Real.sqrt ((d+y)^2-e*(2*d-e)) := by
  have hy' : 0 < y' := hy.trans_le h
  set t := y/y' with ht
  have ht0 : 0 ≤ t := (div_pos hy hy').le
  have ht1 : t ≤ 1 := (div_le_one hy').mpr h
  have hty : y = t*y' := by rw [ht]; field_simp
  set s := e*(2*d-e) with hs
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) (by linarith)
  set q := Real.sqrt ((d+y')^2-s) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hrad : 0 ≤ (d+y')^2-s := (sq_nonneg (e-d)).trans (rad_lower hd hy'.le)
  have hq2 : q^2 = (d+y')^2-s := Real.sq_sqrt hrad
  have hp2 : (e-d)^2 = d^2-s := by rw [hs]; ring
  have hcross : (e-d)*q ≤ d*(d+y')-s := by
    have hR : 0 ≤ d*(d+y')-s := by nlinarith
    refine le_of_sq_le_sq ?_ hR
    rw [mul_pow, hq2, hp2]
    nlinarith [mul_nonneg hs0 (sq_nonneg y')]
  refine Real.le_sqrt_of_sq_le ?_
  have e1 : ((1-t)*(e-d)+t*q)^2 = (1-t)^2*(e-d)^2+t^2*q^2+2*(t*(1-t))*((e-d)*q) := by ring
  have h2 : 0 ≤ 2*(t*(1-t)) := by have := mul_nonneg ht0 (by linarith : 0 ≤ 1-t); linarith
  rw [e1, hp2, hq2, hty]
  calc _ ≤ (1-t)^2*(d^2-s)+t^2*((d+y')^2-s)+2*(t*(1-t))*(d*(d+y')-s) := by
        have := mul_le_mul_of_nonneg_left hcross h2; linarith
    _ = _ := by ring

/-- `(k(y) - 1)/y` does not rise in `y`. -/
theorem invRatio_chord (hd : 0 < d) (he : d < e) (he2 : e ≤ 2*d) {y' : ℝ} (hy : 0 < y) (h : y ≤ y') :
    y*(invRatio d e y'-1) ≤ y'*(invRatio d e y-1) := by
  have hy' : 0 < y' := hy.trans_le h
  have he0 : 0 < e := by linarith
  have h1 := mul_le_mul_of_nonneg_left (sqrt_chord hd he he2 hy h) hy'.le
  unfold invRatio
  set q' := Real.sqrt ((d+y')^2-e*(2*d-e))
  set q := Real.sqrt ((d+y)^2-e*(2*d-e))
  have e1 : y'*((1-y/y')*(e-d)+y/y'*q') = (y'-y)*(e-d)+y*q' := by field_simp
  rw [e1] at h1
  have e2 : y*(((d+y')+q')/e-1) = (y*(d+y'+q'-e))/e := by field_simp
  have e3 : y'*(((d+y)+q)/e-1) = (y'*(d+y+q-e))/e := by field_simp
  rw [e2, e3]
  exact div_le_div_of_nonneg_right (by nlinarith) he0.le

/-- The tangent at the origin lies strictly above `k`. -/
theorem invRatio_tangent (hd : 0 < d) (he : d < e) (he2 : e < 2*d) (hy : 0 < y) :
    invRatio d e y < 1+y/(e-d) := by
  have hp : 0 < e-d := by linarith
  have h1 : Real.sqrt ((d+y)^2-e*(2*d-e)) < (e-d)+d/(e-d)*y := by
    rw [Real.sqrt_lt' (by positivity)]
    have h2 : 1 < d/(e-d) := (one_lt_div hp).mpr (by linarith)
    have h3 : ((e-d)+d/(e-d)*y)^2 = (e-d)^2+2*d*y+(d/(e-d))^2*y^2 := by field_simp; ring
    rw [h3]
    have h4 : 1 < (d/(e-d))^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h4 (pow_pos hy 2)]
  unfold invRatio
  rw [div_lt_iff₀ (by linarith)]
  have e1 : (1+y/(e-d))*e = e+y+d/(e-d)*y := by field_simp; ring
  rw [e1]; linarith

/-- `k(y)` falls strictly when `e` rises. -/
theorem invRatio_anti (hd : 0 < d) {e' : ℝ} (he : d < e) (h : e < e') (he2 : e' ≤ 2*d) (hy : 0 < y) :
    invRatio d e' y < invRatio d e y := by
  have key (e : ℝ) (he : d < e) (he2 : e ≤ 2*d) :
      invRatio d e y*(invRatio d e y*e-2*(d+y))+(2*d-e) = 0 := by
    have he0 : e ≠ 0 := by linarith
    have hrad : 0 ≤ (d+y)^2-e*(2*d-e) := (sq_nonneg (e-d)).trans (rad_lower hd hy.le)
    have hq := Real.sq_sqrt hrad
    unfold invRatio
    set q := Real.sqrt ((d+y)^2-e*(2*d-e))
    field_simp
    nlinarith
  by_contra hcon
  rw [not_lt] at hcon
  have k1 := key e he (h.le.trans he2)
  have k2 := key e' (he.trans h) he2
  have g1 : 1 < invRatio d e y := by
    rw [← invRatio_zero hd he]; exact invRatio_mono hd he le_rfl hy
  set a := invRatio d e y
  set a' := invRatio d e' y
  -- `x ↦ x e' + (2d - e')/x` rises for `x ≥ 1`
  have h11 : 1 < a*a' := one_lt_mul g1.le (g1.trans_le hcon)
  have hfac : 0 < e'*(a*a')-(2*d-e') := by
    have := mul_lt_mul_of_pos_left h11 (by linarith : 0 < e')
    linarith
  have h1 : (a'-a)*(e'*(a*a')-(2*d-e')) = -(a'*((e'-e)*(a^2-1))) := by
    have e1 : a*a'*(2*(d+y)) = a'*(a*(a*e)+(2*d-e)) := by linear_combination (-a')*k1
    have e2 : a*a'*(2*(d+y)) = a*(a'*(a'*e')+(2*d-e')) := by linear_combination (-a)*k2
    linear_combination e1-e2
  have h2 : 0 ≤ (a'-a)*(e'*(a*a')-(2*d-e')) := mul_nonneg (by linarith) hfac.le
  have h3 : 0 < a'*((e'-e)*(a^2-1)) := mul_pos (by linarith) (mul_pos (by linarith) (by nlinarith))
  linarith

end Ratio

/-! ## The post-cut equation -/

section Cut

variable {K : ℕ} {c r : Fin K → ℝ} {d e D θ y : ℝ}

/-- `X(z) = ∑ c_i r_i/(z - r_i)`. -/
noncomputable def feedX (c r : Fin K → ℝ) (z : ℝ) : ℝ := ∑ i, c i*r i/(z-r i)

theorem feedX_nonneg (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) {z : ℝ} (hz : ∀ i, r i < z) : 0 ≤ feedX c r z :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_pos (hc i) (hr i)).le (by linarith [hz i])

theorem feedX_anti (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) {z z' : ℝ} (hz : ∀ i, r i < z) (h : z ≤ z') :
    feedX c r z' ≤ feedX c r z :=
  Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_left (mul_pos (hc i) (hr i)).le (by linarith [hz i]) (by linarith)

/-- `y X(D + y)` does not fall in `y`. -/
theorem mul_feedX_mono (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) (hD : ∀ i, r i < D) {y y' : ℝ} (hy : 0 ≤ y)
    (h : y ≤ y') : y*feedX c r (D+y) ≤ y'*feedX c r (D+y') := by
  unfold feedX
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hD i
  have h2 : 0 < c i*r i := mul_pos (hc i) (hr i)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  have : 0 ≤ c i*r i*((y'-y)*(D-r i)) := mul_nonneg h2.le (mul_nonneg (by linarith) (by linarith))
  nlinarith

theorem feedX_continuousAt (z : ℝ) (hz : ∀ i, r i < z) : ContinuousAt (feedX c r) z := by
  unfold feedX
  refine tendsto_finsetSum _ fun i _ => ?_
  have : z-r i ≠ 0 := by have := hz i; linarith
  have h : ContinuousAt (fun z => c i*r i/(z-r i)) z := ContinuousAt.div continuousAt_const (by fun_prop) this
  exact h

/-- The difference of the two sides of the post-cut equation. -/
noncomputable def cutGap (c r : Fin K → ℝ) (d e D θ y : ℝ) : ℝ :=
  θ*((1-D)-y/d*feedX c r (D+y))-(1-D-y)*invRatio d e y

/-- `y = D_θ - D` solves the post-cut equation on `(0, 1 - D)`. -/
def IsCutRoot (c r : Fin K → ℝ) (d e D θ y : ℝ) : Prop := y ∈ Ioo 0 (1-D) ∧ cutGap c r d e D θ y = 0

/-- The standing conditions: positive atoms at positive rates below `D < 1`, and `X(1) < d` (budget below one). -/
structure CutData (c r : Fin K → ℝ) (d D : ℝ) : Prop where
  d0 : 0 < d
  c0 : ∀ i, 0 < c i
  r0 : ∀ i, 0 < r i
  rD : ∀ i, r i < D
  D1 : D < 1
  one : feedX c r 1 < d

namespace CutData

variable (h : CutData c r d D)
include h

theorem cutGap_continuousOn (he : d < e) : ContinuousOn (cutGap c r d e D θ) (Ici 0) := by
  intro y hy
  have h1 : ContinuousAt (feedX c r) (D+y) := feedX_continuousAt _ fun i => by
    have := h.rD i; have : 0 ≤ y := hy; linarith
  have h2 : ContinuousAt (fun y => feedX c r (D+y)) y := h1.comp (f := fun y => D+y) (by fun_prop)
  have he0 : e ≠ 0 := by have := h.d0; linarith
  unfold cutGap invRatio
  have h3 : ContinuousAt (fun y => ((d+y)+Real.sqrt ((d+y)^2-e*(2*d-e)))/e) y := by fun_prop
  exact ((continuousAt_const.mul (continuousAt_const.sub ((continuousAt_id.div_const d).mul h2))).sub
    ((by fun_prop : ContinuousAt (fun y : ℝ => 1-D-y) y).mul h3)).continuousWithinAt

theorem cutGap_zero (he : d < e) (hθ1 : θ < 1) : cutGap c r d e D θ 0 < 0 := by
  unfold cutGap
  rw [invRatio_zero h.d0 he]
  have := mul_lt_mul_of_pos_right hθ1 (by linarith [h.D1] : 0 < 1-D)
  simp only [zero_div, zero_mul, sub_zero, mul_one]
  linarith

theorem cutGap_end (hθ : 0 < θ) : 0 < cutGap c r d e D θ (1-D) := by
  unfold cutGap
  have h1 : feedX c r 1/d < 1 := (div_lt_one h.d0).mpr h.one
  have h2 : 0 < 1-D := by linarith [h.D1]
  rw [show D+(1-D) = 1 by ring, sub_self, zero_mul, sub_zero,
    show (1-D)-(1-D)/d*feedX c r 1 = (1-D)*(1-feedX c r 1/d) by ring]
  exact mul_pos hθ (mul_pos h2 (by linarith))

theorem cutRoot_exists (he : d < e) (hθ : 0 < θ) (hθ1 : θ < 1) : ∃ y, IsCutRoot c r d e D θ y := by
  have hD : 0 ≤ 1-D := by linarith [h.D1]
  have h0 := h.cutGap_zero he hθ1
  have h1 := h.cutGap_end (e := e) hθ
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hD ((h.cutGap_continuousOn he).mono fun x hx => hx.1) ⟨h0.le, h1.le⟩
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 fun hh => ?_, lt_of_le_of_ne hy.2 fun hh => ?_⟩, hy0⟩
  · rw [← hh] at hy0; linarith
  · rw [hh] at hy0; linarith

/-- The equation as `u (k - θ) = θ y (1 - x)`, `u = 1 - D - y`, `x = X(D + y)/d`; in particular `x < 1`. -/
theorem root_identity (he : d < e) (hθ : 0 < θ) (hθ1 : θ < 1) (hy : IsCutRoot c r d e D θ y) :
    (1-D-y)*(invRatio d e y-θ) = θ*(y*(1-feedX c r (D+y)/d)) ∧ feedX c r (D+y)/d < 1 := by
  obtain ⟨⟨hy0, hy1⟩, hr⟩ := hy
  unfold cutGap at hr
  have e1 : (1-D-y)*(invRatio d e y-θ) = θ*(y*(1-feedX c r (D+y)/d)) := by
    have : y/d*feedX c r (D+y) = y*(feedX c r (D+y)/d) := by ring
    rw [this] at hr; linarith
  refine ⟨e1, ?_⟩
  have h1 := invRatio_ge h.d0 he hy0.le
  have h2 : 0 < (1-D-y)*(invRatio d e y-θ) := mul_pos (by linarith) (by linarith)
  rw [e1] at h2
  have h3 := (mul_pos_iff_of_pos_left hθ).mp h2
  have h4 := (mul_pos_iff_of_pos_left hy0).mp h3
  linarith

end CutData

/-- **Rigidity.** For `D ≤ D'` and `e ≤ e'` the solutions satisfy `y' < y`, unless the parameters and the solutions
coincide. -/
theorem cutRoot_rigid {D' e' y' : ℝ} (h : CutData c r d D) (h' : CutData c r d D') (he : d < e) (hee : e ≤ e')
    (he2 : e' ≤ 2*d) (hθ : 0 < θ) (hθ1 : θ < 1) (hDD : D ≤ D') (hy : IsCutRoot c r d e D θ y)
    (hy' : IsCutRoot c r d e' D' θ y') (hyy : y ≤ y') : D = D' ∧ y = y' ∧ e = e' := by
  obtain ⟨i1, x1⟩ := h.root_identity he hθ hθ1 hy
  obtain ⟨i2, x2⟩ := h'.root_identity (he.trans_le hee) hθ hθ1 hy'
  obtain ⟨⟨y0, y1⟩, -⟩ := hy
  obtain ⟨⟨y0', y1'⟩, -⟩ := hy'
  have hXle : feedX c r (D'+y') ≤ feedX c r (D+y) :=
    feedX_anti h.c0 h.r0 (fun i => by have := h.rD i; linarith) (by linarith)
  have hx : feedX c r (D'+y')/d ≤ feedX c r (D+y)/d := div_le_div_of_nonneg_right hXle h.d0.le
  set x := feedX c r (D+y)/d
  set x' := feedX c r (D'+y')/d
  have hk : invRatio d e' y' ≤ invRatio d e y' := by
    rcases hee.eq_or_lt with hh | hh
    · rw [hh]
    · exact (invRatio_anti h.d0 he hh he2 y0').le
  have hch := invRatio_chord h.d0 he (hee.trans he2) y0 hyy
  set k := invRatio d e y
  set k' := invRatio d e' y'
  have hu : 0 < 1-D-y := by linarith
  have hu' : 0 < 1-D'-y' := by linarith
  -- `y (k' - θ) ≤ y' (k - θ)`
  have s1 : y*(k'-θ) ≤ y'*(k-θ)-(1-θ)*(y'-y) := by nlinarith [mul_le_mul_of_nonneg_left hk y0.le]
  -- cross-multiplied with the two identities
  have s2 : (1-D-y)*(1-D'-y')*(y*(k'-θ)) = θ*(y*y')*((1-D-y)*(1-x')) := by
    calc _ = (1-D-y)*y*((1-D'-y')*(k'-θ)) := by ring
      _ = _ := by rw [i2]; ring
  have s3 : (1-D-y)*(1-D'-y')*(y'*(k-θ)) = θ*(y*y')*((1-D'-y')*(1-x)) := by
    calc _ = (1-D'-y')*y'*((1-D-y)*(k-θ)) := by ring
      _ = _ := by rw [i1]; ring
  have s4 : (1-D'-y')*(1-x) ≤ (1-D-y)*(1-x') :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hu.le
  have hpp : 0 < (1-D-y)*(1-D'-y') := mul_pos hu hu'
  have hyp : 0 < θ*(y*y') := mul_pos hθ (mul_pos y0 y0')
  have s5 := mul_le_mul_of_nonneg_left s1 hpp.le
  have s6 := mul_le_mul_of_nonneg_left s4 hyp.le
  have hy_eq : y = y' := by
    by_contra hne
    have : y < y' := lt_of_le_of_ne hyy hne
    have := mul_pos hpp (mul_pos (by linarith : 0 < 1-θ) (by linarith : 0 < y'-y))
    nlinarith
  have hD_eq : D = D' := by
    by_contra hne
    have hlt : D < D' := lt_of_le_of_ne hDD hne
    have h7 : (1-D'-y')*(1-x) < (1-D-y)*(1-x') :=
      mul_lt_mul (by linarith) (by linarith) (by linarith) hu.le
    have h8 := mul_lt_mul_of_pos_left h7 hyp
    have h9 : 0 ≤ (1-D-y)*(1-D'-y')*((1-θ)*(y'-y)) := mul_nonneg hpp.le (mul_nonneg (by linarith) (by linarith))
    nlinarith
  refine ⟨hD_eq, hy_eq, ?_⟩
  by_contra hne
  have hlt := invRatio_anti h.d0 he (lt_of_le_of_ne hee hne) he2 y0'
  have hxx : x' = x := by simp only [x, x', hD_eq, hy_eq]
  have hkk : k = k' := by
    have : (1-D-y)*(k-θ) = (1-D-y)*(k'-θ) := by
      rw [i1, ← hxx]
      have := i2
      rw [← hD_eq, ← hy_eq] at this
      rw [this]
    have := mul_left_cancel₀ hu.ne' this
    linarith
  have hk0 : k = invRatio d e y' := by simp only [k, hy_eq]
  rw [← hk0, hkk] at hlt
  exact lt_irrefl _ hlt

theorem cutRoot_unique {y' : ℝ} (h : CutData c r d D) (he : d < e) (he2 : e ≤ 2*d) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hy : IsCutRoot c r d e D θ y) (hy' : IsCutRoot c r d e D θ y') : y = y' := by
  rcases le_total y y' with hh | hh
  · exact (cutRoot_rigid h h he le_rfl he2 hθ hθ1 le_rfl hy hy' hh).2.1
  · exact (cutRoot_rigid h h he le_rfl he2 hθ hθ1 le_rfl hy' hy hh).2.1.symm

/-- The sign of the gap: negative before the solution, positive after it. -/
theorem cutGap_sign (h : CutData c r d D) (he : d < e) (he2 : e ≤ 2*d) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hy : IsCutRoot c r d e D θ y) {η : ℝ} (hη : η ∈ Icc 0 (1-D)) :
    (η < y → cutGap c r d e D θ η < 0) ∧ (y < η → 0 < cutGap c r d e D θ η) := by
  have h0 := h.cutGap_zero he hθ1
  have h1 := h.cutGap_end (e := e) hθ
  have hc := h.cutGap_continuousOn (θ := θ) he
  constructor
  · intro hlt
    by_contra hcon
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hη.1 (hc.mono fun x hx => hx.1) ⟨h0.le, not_lt.mp hcon⟩
    have hx1 : 0 < x := lt_of_le_of_ne hx.1 fun hh => by rw [← hh] at hx0; linarith
    have := cutRoot_unique h he he2 hθ hθ1 hy ⟨⟨hx1, by linarith [hx.2, hy.1.2]⟩, hx0⟩
    linarith [hx.2]
  · intro hlt
    by_contra hcon
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hη.2 (hc.mono fun x hx => hη.1.trans hx.1)
      ⟨not_lt.mp hcon, h1.le⟩
    have hx1 : x < 1-D := lt_of_le_of_ne hx.2 fun hh => by rw [hh] at hx0; linarith
    have := cutRoot_unique h he he2 hθ hθ1 hy ⟨⟨by linarith [hx.1, hy.1.1], hx1⟩, hx0⟩
    linarith [hx.1]

/-! ## One minus the post-cut budget -/

/-- `1 - S*_θ` at the post-cut root `D + y`: `(d + y)(1 - D)(d - X(1))/(d (1 - D) - y X(D + y))`. -/
noncomputable def shortfall (c r : Fin K → ℝ) (d D y : ℝ) : ℝ :=
  (d+y)*((1-D)*(d-feedX c r 1))/(d*(1-D)-y*feedX c r (D+y))

theorem shortfall_den_pos (h : CutData c r d D) {y : ℝ} (hy : y ∈ Icc 0 (1-D)) :
    0 < d*(1-D)-y*feedX c r (D+y) := by
  have h1 := mul_feedX_mono h.c0 h.r0 h.rD hy.1 hy.2
  rw [show D+(1-D) = 1 by ring] at h1
  have h2 := mul_lt_mul_of_pos_left h.one (by linarith [h.D1] : 0 < 1-D)
  linarith

theorem shortfall_pos (h : CutData c r d D) {y : ℝ} (hy : y ∈ Icc 0 (1-D)) : 0 < shortfall c r d D y :=
  div_pos (mul_pos (by linarith [h.d0, hy.1]) (mul_pos (by linarith [h.D1]) (by linarith [h.one])))
    (shortfall_den_pos h hy)

/-- At a given pair the shortfall rises with the post-cut root. -/
theorem shortfall_mono (h : CutData c r d D) {y y' : ℝ} (hy : 0 ≤ y) (hlt : y < y') (hy' : y' ≤ 1-D) :
    shortfall c r d D y < shortfall c r d D y' := by
  have p := shortfall_den_pos h ⟨hy, hlt.le.trans hy'⟩
  have p' := shortfall_den_pos h ⟨hy.trans hlt.le, hy'⟩
  have h1 := mul_feedX_mono h.c0 h.r0 h.rD hy hlt.le
  have h2 : 0 < (1-D)*(d-feedX c r 1) := mul_pos (by linarith [h.D1]) (by linarith [h.one])
  have h3 := h.d0
  unfold shortfall
  exact div_lt_div₀ (mul_lt_mul_of_pos_right (by linarith) h2) (by linarith)
    (mul_pos (by linarith) h2).le p'

/-- The shortfall falls strictly when `e` (that is, `ϱ`) rises. -/
theorem shortfall_lt_of_lt_e {e' y' : ℝ} (h : CutData c r d D) (he : d < e) (hee : e < e') (he2 : e' ≤ 2*d)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hy : IsCutRoot c r d e D θ y) (hy' : IsCutRoot c r d e' D θ y') :
    y' < y ∧ shortfall c r d D y' < shortfall c r d D y := by
  have hlt : y' < y := by
    by_contra hcon
    exact hee.ne (cutRoot_rigid h h he hee.le he2 hθ hθ1 le_rfl hy hy' (not_lt.mp hcon)).2.2
  exact ⟨hlt, shortfall_mono h hy'.1.1.le hlt hy.1.2.le⟩

/-- The shortfall at a solution, with `1 - D - y` and `y` separated. -/
theorem shortfall_at_root (h : CutData c r d D) (he : d < e) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hy : IsCutRoot c r d e D θ y) :
    shortfall c r d D y = (d-feedX c r 1)/d*((d+y)*((1-θ/invRatio d e y*(feedX c r (D+y)/d))/
      (1-feedX c r (D+y)/d))) := by
  obtain ⟨i1, x1⟩ := h.root_identity he hθ hθ1 hy
  have hden := shortfall_den_pos h ⟨hy.1.1.le, hy.1.2.le⟩
  have hk := invRatio_ge h.d0 he hy.1.1.le
  have hd := h.d0
  unfold shortfall
  have e0 : feedX c r (D+y) = d*(feedX c r (D+y)/d) := by field_simp
  set x := feedX c r (D+y)/d with hx
  set k := invRatio d e y
  rw [e0] at hden ⊢
  have hu : 0 < 1-D-y := by linarith [hy.1.2]
  have hx1 : 0 < 1-x := by linarith
  have hden' : 0 < (1-D)-y*x := by
    have : d*(1-D)-y*(d*x) = d*((1-D)-y*x) := by ring
    rw [this] at hden; exact (mul_pos_iff_of_pos_left hd).mp hden
  have hk0 : k ≠ 0 := by linarith
  have key : (1-D)*(k*(1-x)) = (k-θ*x)*((1-D)-y*x) := by linear_combination (-x)*i1
  rw [show d*(1-D)-y*(d*x) = d*((1-D)-y*x) by ring]
  rw [show (1-θ/k*x)/(1-x) = (k-θ*x)/(k*(1-x)) by field_simp]
  have e2 : (1-D)/((1-D)-y*x) = (k-θ*x)/(k*(1-x)) := by
    rw [div_eq_div_iff hden'.ne' (by positivity)]; exact key
  rw [← e2]
  field_simp

/-- The shortfall falls strictly when `D` (that is, `ā`) rises. -/
theorem shortfall_lt_of_lt_D {D' y' : ℝ} (h : CutData c r d D) (h' : CutData c r d D') (he : d < e) (he2 : e ≤ 2*d)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hDD : D < D') (hy : IsCutRoot c r d e D θ y) (hy' : IsCutRoot c r d e D' θ y') :
    y' < y ∧ D+y ≤ D'+y' ∧ shortfall c r d D' y' < shortfall c r d D y := by
  have hlt : y' < y := by
    by_contra hcon
    exact hDD.ne (cutRoot_rigid h h' he le_rfl he2 hθ hθ1 hDD.le hy hy' (not_lt.mp hcon)).1
  obtain ⟨i1, x1⟩ := h.root_identity he hθ hθ1 hy
  obtain ⟨i2, x2⟩ := h'.root_identity he hθ hθ1 hy'
  have hy0 := hy.1.1
  have hy0' := hy'.1.1
  have hu : 0 < 1-D-y := by linarith [hy.1.2]
  have hu' : 0 < 1-D'-y' := by linarith [hy'.1.2]
  have hk := invRatio_ge h.d0 he hy0.le
  have hk' := invRatio_ge h.d0 he hy0'.le
  have hkk := invRatio_mono h.d0 he hy0'.le hlt
  have hch := invRatio_chord h.d0 he he2 hy0' hlt.le
  have hz : D+y ≤ D'+y' := by
    by_contra hcon
    rw [not_le] at hcon
    have hx : feedX c r (D+y)/d ≤ feedX c r (D'+y')/d := div_le_div_of_nonneg_right
      (feedX_anti h.c0 h.r0 (fun i => by have := h'.rD i; linarith) hcon.le) h.d0.le
    set x := feedX c r (D+y)/d
    set x' := feedX c r (D'+y')/d
    set k := invRatio d e y
    set k' := invRatio d e y'
    have s1 : y'*(k-θ) ≤ y*(k'-θ)-(1-θ)*(y-y') := by nlinarith
    have s2 : (1-D-y)*(1-D'-y')*(y'*(k-θ)) = θ*(y*y')*((1-D'-y')*(1-x)) := by
      calc _ = (1-D'-y')*y'*((1-D-y)*(k-θ)) := by ring
        _ = _ := by rw [i1]; ring
    have s3 : (1-D-y)*(1-D'-y')*(y*(k'-θ)) = θ*(y*y')*((1-D-y)*(1-x')) := by
      calc _ = (1-D-y)*y*((1-D'-y')*(k'-θ)) := by ring
        _ = _ := by rw [i2]; ring
    have s4 : (1-D-y)*(1-x') ≤ (1-D'-y')*(1-x) := mul_le_mul (by linarith) (by linarith) (by linarith) hu'.le
    have hpp : 0 < (1-D-y)*(1-D'-y') := mul_pos hu hu'
    have s5 := mul_le_mul_of_nonneg_left s1 hpp.le
    have s6 := mul_le_mul_of_nonneg_left s4 (mul_pos hθ (mul_pos hy0 hy0')).le
    have := mul_pos hpp (mul_pos (by linarith : 0 < 1-θ) (by linarith : 0 < y-y'))
    nlinarith
  refine ⟨hlt, hz, ?_⟩
  rw [shortfall_at_root h he hθ hθ1 hy, shortfall_at_root h' he hθ hθ1 hy']
  have hx : feedX c r (D'+y')/d ≤ feedX c r (D+y)/d := div_le_div_of_nonneg_right
    (feedX_anti h.c0 h.r0 (fun i => by have := h.rD i; linarith) hz) h.d0.le
  have hx0 : 0 ≤ feedX c r (D'+y')/d :=
    div_nonneg (feedX_nonneg h.c0 h.r0 fun i => by have := h'.rD i; linarith) h.d0.le
  set x := feedX c r (D+y)/d
  set x' := feedX c r (D'+y')/d
  set k := invRatio d e y
  set k' := invRatio d e y'
  have hp : θ/k ≤ θ/k' := div_le_div_of_nonneg_left hθ.le (by linarith) hkk.le
  have hp1 : θ/k' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp0 : 0 < θ/k := div_pos hθ (by linarith)
  have hfac : 0 < (1-θ/k'*x')/(1-x') := div_pos (by nlinarith) (by linarith)
  have hle : (1-θ/k'*x')/(1-x') ≤ (1-θ/k*x)/(1-x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    set p := θ/k
    set p' := θ/k'
    have t1 : (1-p'*x')*(1-x) ≤ (1-p*x')*(1-x) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have t2 : (1-p*x')*(1-x) ≤ (1-p*x)*(1-x') := by nlinarith
    linarith
  have hC : 0 < (d-feedX c r 1)/d := div_pos (by linarith [h.one]) h.d0
  refine mul_lt_mul_of_pos_left ?_ hC
  exact mul_lt_mul (by linarith) hle hfac (by linarith [h.d0])

/-! ## The limit `e → 2d` -/

/-- The solutions converge to the solution at `e = 2d`. -/
theorem cutRoot_tendsto (h : CutData c r d D) (hθ : 0 < θ) (hθ1 : θ < 1) {y₁ : ℝ}
    (hy₁ : IsCutRoot c r d (2*d) D θ y₁) {Y : ℝ → ℝ} (hY : ∀ e ∈ Ioo d (2*d), IsCutRoot c r d e D θ (Y e)) :
    Tendsto Y (𝓝[<] (2*d)) (𝓝 y₁) := by
  have hd := h.d0
  have hev : ∀ᶠ e in 𝓝[<] (2*d), e ∈ Ioo d (2*d) := Ioo_mem_nhdsLT (by linarith)
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hev] with e he
    exact ha.trans (shortfall_lt_of_lt_e h he.1 he.2 le_rfl hθ hθ1 (hY e he) hy₁).1
  · intro a ha
    set η := min a (1-D) with hη
    have h1 : y₁ < η := lt_min ha hy₁.1.2
    have hηm : η ∈ Icc 0 (1-D) := ⟨hy₁.1.1.le.trans h1.le, min_le_right _ _⟩
    have h2 := (cutGap_sign h (by linarith : d < 2*d) le_rfl hθ hθ1 hy₁ hηm).2 h1
    have h3 : ContinuousAt (fun e => cutGap c r d e D θ η) (2*d) := by
      have h4 : ContinuousAt (fun e : ℝ => ((d+η)+Real.sqrt ((d+η)^2-e*(2*d-e)))/e) (2*d) :=
        ContinuousAt.div (by fun_prop) continuousAt_id (by linarith : (0:ℝ) < 2*d).ne'
      unfold cutGap invRatio
      exact continuousAt_const.sub (continuousAt_const.mul h4)
    have h5 : ∀ᶠ e in 𝓝[<] (2*d), 0 < cutGap c r d e D θ η := nhdsWithin_le_nhds (h3.eventually (lt_mem_nhds h2))
    filter_upwards [hev, h5] with e he h6
    by_contra hcon
    rw [not_lt] at hcon
    rcases ((min_le_left a (1-D)).trans hcon).eq_or_lt with hh | hh
    · rw [← hη] at hh; rw [hh] at h6; exact absurd (hY e he).2 h6.ne'
    · exact absurd ((cutGap_sign h he.1 he.2.le hθ hθ1 (hY e he) hηm).1 hh) (not_lt.mpr h6.le)

theorem shortfall_continuousAt (h : CutData c r d D) {y : ℝ} (hy : y ∈ Icc 0 (1-D)) :
    ContinuousAt (shortfall c r d D) y := by
  have h1 : ContinuousAt (feedX c r) (D+y) := feedX_continuousAt _ fun i => by have := h.rD i; linarith [hy.1]
  have h2 : ContinuousAt (fun y => feedX c r (D+y)) y := h1.comp (f := fun y => D+y) (by fun_prop)
  unfold shortfall
  exact ContinuousAt.div (by fun_prop) (continuousAt_const.sub (continuousAt_id.mul h2)) (shortfall_den_pos h hy).ne'

/-! ## The pre-cut equation, `θ = 1` -/

/-- The slope (eq:rootslope) in the parameter `e`: `1 - (1 - D)/(e - d) - X(D)/d`. -/
noncomputable def slopeAt (c r : Fin K → ℝ) (d e D : ℝ) : ℝ := 1-(1-D)/(e-d)-feedX c r D/d

/-- A nonnegative slope at `D` leaves no larger solution: the gap at `θ = 1` is positive on `(0, 1 - D]`. -/
theorem noRoot_of_slope (h : CutData c r d D) (he : d < e) (he2 : e < 2*d) (hs : 0 ≤ slopeAt c r d e D) {y : ℝ}
    (hy : 0 < y) (hy1 : y ≤ 1-D) : 0 < cutGap c r d e D 1 y := by
  have hd := h.d0
  rcases hy1.eq_or_lt with hh | hh
  · rw [hh]; exact h.cutGap_end one_pos
  have ht := invRatio_tangent hd he he2 hy
  have hx : feedX c r (D+y)/d ≤ feedX c r D/d :=
    div_le_div_of_nonneg_right (feedX_anti h.c0 h.r0 h.rD (by linarith)) hd.le
  have hp : 0 < e-d := by linarith
  unfold slopeAt at hs
  unfold cutGap
  have h1 := mul_lt_mul_of_pos_left ht (by linarith : 0 < 1-D-y)
  have h2 : (1-D-y)/(e-d) ≤ 1-feedX c r (D+y)/d := by
    have : (1-D-y)/(e-d) ≤ (1-D)/(e-d) := div_le_div_of_nonneg_right (by linarith) hp.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  have e1 : (1-D-y)*(1+y/(e-d)) = (1-D-y)+y*((1-D-y)/(e-d)) := by ring
  have e2 : y/d*feedX c r (D+y) = y*(feedX c r (D+y)/d) := by ring
  rw [one_mul, e2]; linarith

theorem feedX_hasDerivAt {z : ℝ} (hz : ∀ i, r i < z) :
    HasDerivAt (feedX c r) (∑ i, -(c i*r i/(z-r i)^2)) z := by
  unfold feedX
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : z-r i ≠ 0 := by have := hz i; linarith
  have h2 := (hasDerivAt_const z (c i*r i)).div ((hasDerivAt_id' z).sub_const (r i)) h1
  refine h2.congr_deriv ?_
  ring

theorem invRatio_hasDerivAt_zero (hd : 0 < d) (he : d < e) : HasDerivAt (invRatio d e) (1/(e-d)) 0 := by
  have hp : 0 < e-d := by linarith
  have h0 : (d+0)^2-e*(2*d-e) = (e-d)^2 := by ring
  have h1 : HasDerivAt (fun y : ℝ => (d+y)^2-e*(2*d-e)) (2*d) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).const_add d).pow 2).sub_const (e*(2*d-e))
    refine this.congr_deriv ?_
    norm_num
  have h2 := h1.sqrt (by rw [h0]; positivity)
  have h3 := (((hasDerivAt_id' (0:ℝ)).const_add d).add h2).div_const e
  refine h3.congr_deriv ?_
  rw [h0, Real.sqrt_sq hp.le]
  have : e ≠ 0 := by linarith
  field_simp
  ring

/-- The derivative of the gap at `θ = 1`, `y = 0`, is the slope. -/
theorem cutGap_hasDerivAt_zero (h : CutData c r d D) (he : d < e) :
    HasDerivAt (cutGap c r d e D 1) (slopeAt c r d e D) 0 := by
  have h1 : HasDerivAt (fun y => feedX c r (D+y)) (∑ i, -(c i*r i/((D+0)-r i)^2)) 0 :=
    (feedX_hasDerivAt (z := D+0) (by simpa using h.rD)).comp_const_add D 0
  have h2 := (((hasDerivAt_id' (0:ℝ)).div_const d).mul h1).const_sub (1-D)
  have h3 := ((hasDerivAt_id' (0:ℝ)).const_sub (1-D)).mul (invRatio_hasDerivAt_zero h.d0 he)
  have h4 := (h2.const_mul 1).sub h3
  have hfun : cutGap c r d e D 1 = ((fun y => 1*((1-D)-y/d*feedX c r (D+y)))-
      ((fun y => 1-D-y)*invRatio d e)) := by
    funext y; simp only [cutGap, Pi.sub_apply, Pi.mul_apply]
  rw [hfun]
  refine h4.congr_deriv ?_
  rw [invRatio_zero h.d0 he]
  unfold slopeAt
  simp only [add_zero, zero_div, zero_mul, sub_zero]
  ring

/-- A negative slope at `D` leaves a larger solution below one. -/
theorem root_of_slope_neg (h : CutData c r d D) (he : d < e) (hs : slopeAt c r d e D < 0) :
    ∃ y ∈ Ioo 0 (1-D), cutGap c r d e D 1 y = 0 := by
  have hD : 0 < 1-D := by linarith [h.D1]
  have h0 : cutGap c r d e D 1 0 = 0 := by unfold cutGap; rw [invRatio_zero h.d0 he]; ring
  have h1 := (cutGap_hasDerivAt_zero h he).tendsto_slope_zero_right
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (cutGap c r d e D 1 (0+t)-cutGap c r d e D 1 0) < 0 :=
    h1.eventually (gt_mem_nhds hs)
  obtain ⟨t, ht, ht1⟩ := (h2.and (Ioo_mem_nhdsGT hD)).exists
  rw [h0, sub_zero, zero_add, smul_eq_mul] at ht
  have h3 : cutGap c r d e D 1 t < 0 := by
    by_contra hcon
    exact absurd ht (not_lt.mpr (mul_nonneg (inv_pos.mpr ht1.1).le (not_lt.mp hcon)))
  have h4 := h.cutGap_end (e := e) (θ := 1) one_pos
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc ht1.2.le
    ((h.cutGap_continuousOn he).mono fun x hx => ht1.1.le.trans hx.1) ⟨h3.le, h4.le⟩
  refine ⟨y, ⟨ht1.1.trans_le hy.1, lt_of_le_of_ne hy.2 fun hh => ?_⟩, hy0⟩
  rw [hh] at hy0; linarith

end Cut

end Paper1Revision95G
