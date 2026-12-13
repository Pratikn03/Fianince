import CurrentProofs.Paper1EquilibriumCut
import PublicationRevision95f1

/-!
# Paper 1, Revision 95f3: roots of the dealer equation

`F(D; θ) = D - 1 + θ κ_-(D) S_M(D)` (`CurrentMM.p1Fcut`) is convex on the admissible interval
`(max(D_min, max r_i), ∞)`. A sign change of `F` on rational points therefore locates every root, and the largest root
(the principal equilibrium) is certified without a search: no root lies above the bracket.

* `kappaMinus_convex`, `Fcut_convex`: convexity, for nonnegative weights.
* `root_above`, `root_below`: a root between two points of opposite sign, unique on its side.
* `IsPrincipal`: the largest root on `(max(D_min, max r_i), 1]`, the definition of the text.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-! ## Convexity -/

/-- The smaller root `u - √(u² - t²)` as a function of `u ≥ t ≥ 0`: nonnegative, decreasing, convex. -/
theorem smallRoot_facts {t : ℝ} (ht : 0 ≤ t) :
    (∀ u, t ≤ u → 0 ≤ u - √(u ^ 2 - t ^ 2)) ∧
    (∀ u v, t ≤ u → u ≤ v → v - √(v ^ 2 - t ^ 2) ≤ u - √(u ^ 2 - t ^ 2)) ∧
    (∀ u v p q, t ≤ u → t ≤ v → 0 ≤ p → 0 ≤ q → p + q = 1 →
      (p * u + q * v) - √((p * u + q * v) ^ 2 - t ^ 2) ≤
        p * (u - √(u ^ 2 - t ^ 2)) + q * (v - √(v ^ 2 - t ^ 2))) := by
  have nn : ∀ u, t ≤ u → 0 ≤ u ^ 2 - t ^ 2 := fun u hu => by nlinarith
  refine ⟨fun u hu => ?_, fun u v hu huv => ?_, fun u v p q hu hv hp hq hpq => ?_⟩
  · have : √(u ^ 2 - t ^ 2) ≤ u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  · have hv : t ≤ v := hu.trans huv
    have s1 := Real.sq_sqrt (nn u hu)
    have s2 := Real.sq_sqrt (nn v hv)
    have a1 := Real.sqrt_nonneg (u ^ 2 - t ^ 2)
    have a2 := Real.sqrt_nonneg (v ^ 2 - t ^ 2)
    have b1 : √(u ^ 2 - t ^ 2) ≤ u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have b2 : √(v ^ 2 - t ^ 2) ≤ v := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have c : √(u ^ 2 - t ^ 2) ≤ √(v ^ 2 - t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 c) (add_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2))]
  · have s1 := Real.sq_sqrt (nn u hu)
    have s2 := Real.sq_sqrt (nn v hv)
    set x := √(u ^ 2 - t ^ 2) with hx
    set y := √(v ^ 2 - t ^ 2) with hy
    have a1 : 0 ≤ x := Real.sqrt_nonneg _
    have a2 : 0 ≤ y := Real.sqrt_nonneg _
    have hw : 0 ≤ u * v - t ^ 2 := by nlinarith
    have hxy : x * y ≤ u * v - t ^ 2 := by
      refine abs_le_of_sq_le_sq' ?_ hw |>.2
      rw [mul_pow, s1, s2]
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (u - v))]
    have key : p * x + q * y ≤ √((p * u + q * v) ^ 2 - t ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have e : (p * u + q * v) ^ 2 - t ^ 2 = p ^ 2 * (u ^ 2 - t ^ 2) + q ^ 2 * (v ^ 2 - t ^ 2) +
          2 * (p * q) * (u * v - t ^ 2) := by
        linear_combination (t ^ 2 * (p + q + 1)) * hpq
      rw [e, ← s1, ← s2]
      nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hp hq)]
    linarith

theorem convexOn_inv_sub (r : ℝ) : ConvexOn ℝ (Ioi r) fun D => (D - r)⁻¹ := by
  refine ⟨convex_Ioi r, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have hx' : 0 < x - r := sub_pos.2 hx
  have hy' : 0 < y - r := sub_pos.2 hy
  have e : p * x + q * y - r = p * (x - r) + q * (y - r) := by linear_combination r * hpq
  rw [e]
  set u := x - r
  set v := y - r
  have hz : 0 < p * u + q * v := by
    rcases hp.eq_or_lt with h | h
    · have : q = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h hx'
      have := mul_nonneg hq hy'.le
      linarith
  rw [inv_le_iff_one_le_mul₀ hz]
  have e2 : (p * u⁻¹ + q * v⁻¹) * (p * u + q * v) = 1 + p * q * (u - v) ^ 2 / (u * v) := by
    field_simp
    linear_combination (p * u * v + q * u * v + u * v) * hpq
  rw [e2]
  have : 0 ≤ p * q * (u - v) ^ 2 / (u * v) := by positivity
  linarith

/-- The admissible lower end: `D_min = ā + 2 A √(σ_F² σ_ξ²)`. -/
noncomputable def dealerMin (abar A sF2 sX2 : ℝ) : ℝ := abar + 2 * A * √(sF2 * sX2)

theorem kappaMinus_facts {abar A sF2 sX2 : ℝ} (ha : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2) :
    ConvexOn ℝ (Ioi (dealerMin abar A sF2 sX2)) (p1KappaMinus abar A sF2 sX2) ∧
    AntitoneOn (p1KappaMinus abar A sF2 sX2) (Ioi (dealerMin abar A sF2 sX2)) ∧
    ∀ D ∈ Ioi (dealerMin abar A sF2 sX2), 0 ≤ p1KappaMinus abar A sF2 sX2 D := by
  set t := 2 * A * √(sF2 * sX2) with ht
  have t0 : 0 ≤ t := by positivity
  have t2 : 4 * A ^ 2 * sF2 * sX2 = t ^ 2 := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨f0, f1, f2⟩ := smallRoot_facts t0
  have hc : 0 < 2 * A * sX2 := by positivity
  set g : ℝ → ℝ := fun u => u - √(u ^ 2 - t ^ 2) with hg
  have e : ∀ D, abar + t < D →
      p1KappaMinus abar A sF2 sX2 D = ((g (D - abar) ^ 2 + t ^ 2) / 2 + abar * g (D - abar)) / (2 * A * sX2) := by
    intro D hD
    have s := Real.sq_sqrt (show 0 ≤ (D - abar) ^ 2 - t ^ 2 by nlinarith)
    unfold p1KappaMinus
    rw [t2]
    congr 1
    simp only [hg]
    linear_combination (-(1 : ℝ) / 2) * s
  have hm : ∀ D, D ∈ Ioi (dealerMin abar A sF2 sX2) → abar + t < D := fun D hD => hD
  refine ⟨⟨convex_Ioi _, fun x hx y hy p q hp hq hpq => ?_⟩, fun x hx y hy hxy => ?_, fun D hD => ?_⟩
  · have hz := convex_Ioi _ hx hy hp hq hpq
    simp only [smul_eq_mul] at hz ⊢
    rw [e _ (hm _ hx), e _ (hm _ hy), e _ (hm _ hz)]
    have ux : t ≤ x - abar := by linarith [hm _ hx]
    have uy : t ≤ y - abar := by linarith [hm _ hy]
    have k := f2 _ _ p q ux uy hp hq hpq
    have ez : p * x + q * y - abar = p * (x - abar) + q * (y - abar) := by linear_combination abar * hpq
    have gz : g (p * x + q * y - abar) ≤ p * g (x - abar) + q * g (y - abar) := by
      rw [ez]; exact k
    have g0 : 0 ≤ g (p * x + q * y - abar) := f0 _ (by linarith [hm _ hz])
    have gx := f0 _ ux
    have gy := f0 _ uy
    change 0 ≤ g (x - abar) at gx
    change 0 ≤ g (y - abar) at gy
    set X := g (x - abar)
    set Y := g (y - abar)
    set Z := g (p * x + q * y - abar)
    have sq1 : Z ^ 2 ≤ p * X ^ 2 + q * Y ^ 2 := by
      have a1 : Z ^ 2 ≤ (p * X + q * Y) ^ 2 := pow_le_pow_left₀ g0 gz 2
      have a2 : (p * X + q * Y) ^ 2 = p * X ^ 2 + q * Y ^ 2 - p * q * (X - Y) ^ 2 := by
        have hq' : q = 1 - p := by linarith
        rw [hq']; ring
      have a3 : 0 ≤ p * q * (X - Y) ^ 2 := by positivity
      linarith
    have k2 : (Z ^ 2 + t ^ 2) / 2 + abar * Z ≤
        p * ((X ^ 2 + t ^ 2) / 2 + abar * X) + q * ((Y ^ 2 + t ^ 2) / 2 + abar * Y) := by
      have : t ^ 2 = p * t ^ 2 + q * t ^ 2 := by rw [← add_mul, hpq, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left gz ha]
    calc _ ≤ (p * ((X ^ 2 + t ^ 2) / 2 + abar * X) + q * ((Y ^ 2 + t ^ 2) / 2 + abar * Y)) / (2 * A * sX2) :=
          div_le_div_of_nonneg_right k2 hc.le
      _ = _ := by ring
  · rw [e _ (hm _ hx), e _ (hm _ hy)]
    have ux : t ≤ x - abar := by linarith [hm _ hx]
    have k := f1 (x - abar) (y - abar) ux (by linarith)
    change g (y - abar) ≤ g (x - abar) at k
    have g0 : 0 ≤ g (y - abar) := f0 _ (by linarith)
    refine div_le_div_of_nonneg_right ?_ hc.le
    have := pow_le_pow_left₀ g0 k 2
    nlinarith [mul_le_mul_of_nonneg_left k ha]
  · rw [e _ (hm _ hD)]
    have g0 : 0 ≤ g (D - abar) := f0 _ (by linarith [hm _ hD])
    positivity

theorem SM_facts {ι : Type*} (s : Finset ι) {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {m : ℝ} (hr : ∀ i ∈ s, r i ≤ m) :
    ConvexOn ℝ (Ioi m) (p1SM s w r) ∧ AntitoneOn (p1SM s w r) (Ioi m) ∧ ∀ D ∈ Ioi m, 0 ≤ p1SM s w r D := by
  refine ⟨⟨convex_Ioi m, fun x hx y hy p q hp hq hpq => ?_⟩, fun x hx y hy hxy => ?_, fun D hD => ?_⟩
  · simp only [smul_eq_mul]
    unfold p1SM
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have k := (convexOn_inv_sub (r i)).2 (lt_of_le_of_lt (hr i hi) hx) (lt_of_le_of_lt (hr i hi) hy) hp hq hpq
    simp only [smul_eq_mul] at k
    have := mul_le_mul_of_nonneg_left k (hw i hi)
    simp only [div_eq_mul_inv]
    linarith
  · refine Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (hw i hi) ?_ (by linarith)
    exact sub_pos.2 (lt_of_le_of_lt (hr i hi) hx)
  · exact Finset.sum_nonneg fun i hi => div_nonneg (hw i hi) (sub_pos.2 (lt_of_le_of_lt (hr i hi) hD)).le

/-- **The dealer equation is convex** on the admissible interval when no weight is negative. -/
theorem Fcut_convex {ι : Type*} (s : Finset ι) {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {abar A sF2 sX2 θ m : ℝ}
    (ha : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2) (hθ : 0 ≤ θ) (hm : dealerMin abar A sF2 sX2 ≤ m)
    (hr : ∀ i ∈ s, r i ≤ m) : ConvexOn ℝ (Ioi m) (p1Fcut s w r abar A sF2 sX2 θ) := by
  obtain ⟨k1, k2, k3⟩ := kappaMinus_facts ha hA hF hX
  obtain ⟨l1, l2, l3⟩ := SM_facts s hw hr
  have sub : Ioi m ⊆ Ioi (dealerMin abar A sF2 sX2) := Ioi_subset_Ioi hm
  have k := (k1.subset sub (convex_Ioi m)).mul l1 (fun x hx => k3 x (sub hx)) (fun x hx => l3 x hx)
    ((k2.mono sub).monovaryOn l2)
  refine ⟨convex_Ioi m, fun x hx y hy p q hp hq hpq => ?_⟩
  have h := mul_le_mul_of_nonneg_left (k.2 hx hy hp hq hpq) hθ
  simp only [smul_eq_mul, Pi.mul_apply] at h ⊢
  unfold p1Fcut
  have hq' : q = 1 - p := by linarith
  subst hq'
  linarith

/-! ## Roots of a convex function -/

section Roots

variable {F : ℝ → ℝ} {m : ℝ}

theorem convex_between (hc : ConvexOn ℝ (Ioi m) F) {x y z : ℝ} (hx : m < x) (hxy : x < y) (hyz : y < z) :
    (z - x) * F y ≤ (z - y) * F x + (y - x) * F z := by
  have hd : 0 < z - x := by linarith
  have k := hc.2 (show x ∈ Ioi m from hx) (show z ∈ Ioi m from hx.trans (hxy.trans hyz))
    (div_nonneg (by linarith : 0 ≤ z - y) hd.le) (div_nonneg (by linarith : 0 ≤ y - x) hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at k
  have e : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
  rw [e] at k
  have := mul_le_mul_of_nonneg_left k hd.le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- A sign change from negative to positive contains one root, and `F` is positive above it. -/
theorem root_above (hc : ConvexOn ℝ (Ioi m) F) {l u : ℝ} (hl : m < l) (hlu : l < u) (h0 : F l < 0) (h1 : 0 < F u) :
    ∃ D ∈ Ioo l u, F D = 0 ∧ (∀ x, D < x → 0 < F x) ∧ ∀ x, l ≤ x → F x = 0 → x = D := by
  have cont : ContinuousOn F (Icc l u) := by
    have := hc.continuousOn isOpen_Ioi
    exact this.mono fun x hx => hl.trans_le hx.1
  obtain ⟨D, hD, hz⟩ := intermediate_value_Ioo hlu.le cont (show (0 : ℝ) ∈ Ioo (F l) (F u) from ⟨h0, h1⟩)
  have pos : ∀ x, D < x → 0 < F x := by
    intro x hx
    have k := convex_between hc hl hD.1 hx
    rw [hz, mul_zero] at k
    have a : (x - D) * F l < 0 := mul_neg_of_pos_of_neg (by linarith) h0
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hD.1] : 0 ≤ D - l) (not_lt.1 hn)
    linarith
  refine ⟨D, hD, hz, pos, fun x hx hx0 => ?_⟩
  rcases lt_trichotomy x D with h | h | h
  · exfalso
    rcases hx.eq_or_lt with e | hlx
    · rw [← e] at hx0; linarith
    · have k := convex_between hc hl hlx h
      rw [hz, hx0, mul_zero, mul_zero, add_zero] at k
      have : (D - x) * F l < 0 := mul_neg_of_pos_of_neg (by linarith) h0
      linarith
  · exact h
  · exact absurd hx0 (pos x h).ne'

/-- A sign change from positive to negative contains one root, and `F` is positive below it. -/
theorem root_below (hc : ConvexOn ℝ (Ioi m) F) {l u : ℝ} (hl : m < l) (hlu : l < u) (h0 : 0 < F l) (h1 : F u < 0) :
    ∃ D ∈ Ioo l u, F D = 0 ∧ (∀ x, m < x → x < D → 0 < F x) ∧ ∀ x, m < x → x ≤ u → F x = 0 → x = D := by
  have cont : ContinuousOn F (Icc l u) := by
    have := hc.continuousOn isOpen_Ioi
    exact this.mono fun x hx => hl.trans_le hx.1
  obtain ⟨D, hD, hz⟩ := intermediate_value_Ioo' hlu.le cont (show (0 : ℝ) ∈ Ioo (F u) (F l) from ⟨h1, h0⟩)
  have pos : ∀ x, m < x → x < D → 0 < F x := by
    intro x hm hx
    have k := convex_between hc hm hx hD.2
    rw [hz, mul_zero] at k
    have a : (D - x) * F u < 0 := mul_neg_of_pos_of_neg (by linarith) h1
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hD.2] : 0 ≤ u - D) (not_lt.1 hn)
    linarith
  refine ⟨D, hD, hz, pos, fun x hm hx hx0 => ?_⟩
  rcases lt_trichotomy x D with h | h | h
  · exact absurd hx0 (pos x hm h).ne'
  · exact h
  · exfalso
    rcases hx.eq_or_lt with e | hxu
    · rw [e] at hx0; linarith
    · have k := convex_between hc (hl.trans hD.1) h hxu
      rw [hz, hx0, mul_zero, mul_zero, zero_add] at k
      have : (x - D) * F u < 0 := mul_neg_of_pos_of_neg (by linarith) h1
      linarith

end Roots

/-! ## The principal root -/

section Principal

variable {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar A sF2 sX2 θ : ℝ)

/-- `x` is admissible: above `D_min` and above every memory, and at most one. -/
def Admissible (x : ℝ) : Prop := dealerMin abar A sF2 sX2 < x ∧ (∀ i ∈ s, r i < x) ∧ x ≤ 1

/-- `D` is the principal equilibrium at the cut `θ`: an admissible root of `F(·; θ)`, and the largest one. -/
def IsPrincipal (D : ℝ) : Prop :=
  Admissible s r abar A sF2 sX2 D ∧ p1Fcut s w r abar A sF2 sX2 θ D = 0 ∧
    ∀ x, Admissible s r abar A sF2 sX2 x → p1Fcut s w r abar A sF2 sX2 θ x = 0 → x ≤ D

/-- The exact set of admissible roots is `{D₁, D₂}`, `D₁ < D₂`. -/
def TwoRoots (D1 D2 : ℝ) : Prop :=
  D1 < D2 ∧ ∀ x, (Admissible s r abar A sF2 sX2 x ∧ p1Fcut s w r abar A sF2 sX2 θ x = 0) ↔ (x = D1 ∨ x = D2)

variable {s w r abar A sF2 sX2 θ}

theorem TwoRoots.principal {D1 D2 : ℝ} (h : TwoRoots s w r abar A sF2 sX2 θ D1 D2) :
    IsPrincipal s w r abar A sF2 sX2 θ D2 := by
  have k := (h.2 D2).2 (Or.inr rfl)
  exact ⟨k.1, k.2, fun x hx hx0 => by
    rcases (h.2 x).1 ⟨hx, hx0⟩ with e | e
    · rw [e]; exact h.1.le
    · exact e.le⟩

theorem IsPrincipal.unique {D D' : ℝ} (h : IsPrincipal s w r abar A sF2 sX2 θ D)
    (h' : IsPrincipal s w r abar A sF2 sX2 θ D') : D = D' :=
  le_antisymm (h'.2.2 D h.1 h.2.1) (h.2.2 D' h'.1 h'.2.1)

/-- Convexity on the admissible half line, for a finite population with `s` nonempty. -/
theorem Fcut_convex_admissible (hw : ∀ i ∈ s, 0 ≤ w i) (ha : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2)
    (hθ : 0 ≤ θ) {x : ℝ} (hx : dealerMin abar A sF2 sX2 < x ∧ ∀ i ∈ s, r i < x) :
    ∃ m < x, ConvexOn ℝ (Ioi m) (p1Fcut s w r abar A sF2 sX2 θ) ∧ ∀ y, m < y ↔
      (dealerMin abar A sF2 sX2 < y ∧ ∀ i ∈ s, r i < y) := by
  rcases s.eq_empty_or_nonempty with e | hs
  · subst e
    exact ⟨_, hx.1, Fcut_convex _ hw ha hA hF hX hθ le_rfl (by simp), fun y => by simp⟩
  · refine ⟨max (dealerMin abar A sF2 sX2) (s.sup' hs r), max_lt hx.1 ((Finset.sup'_lt_iff hs).2 hx.2),
      Fcut_convex _ hw ha hA hF hX hθ (le_max_left _ _)
        (fun i hi => (Finset.le_sup' r hi).trans (le_max_right _ _)), fun y => ?_⟩
    rw [max_lt_iff, Finset.sup'_lt_iff hs]

/-- **Certificate for the principal root.** An admissible point `l` with `F(l) < 0` and a point `u ≤ 1` above it with
`F(u) > 0` enclose the principal root, and no other root lies above `l`. -/
theorem principal_of_bracket (hw : ∀ i ∈ s, 0 ≤ w i) (ha : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2)
    (hθ : 0 ≤ θ) {l u : ℝ} (hl : dealerMin abar A sF2 sX2 < l ∧ ∀ i ∈ s, r i < l) (hlu : l < u) (hu : u ≤ 1)
    (h0 : p1Fcut s w r abar A sF2 sX2 θ l < 0) (h1 : 0 < p1Fcut s w r abar A sF2 sX2 θ u) :
    ∃ D ∈ Ioo l u, IsPrincipal s w r abar A sF2 sX2 θ D ∧
      ∀ x, l ≤ x → p1Fcut s w r abar A sF2 sX2 θ x = 0 → x = D := by
  obtain ⟨m, hm, hc, hiff⟩ := Fcut_convex_admissible hw ha hA hF hX hθ hl
  obtain ⟨D, hD, hz, pos, un⟩ := root_above hc hm hlu h0 h1
  have k := (hiff D).1 (hm.trans hD.1)
  refine ⟨D, hD, ⟨⟨k.1, k.2, hD.2.le.trans hu⟩, hz, fun x _ hx0 => ?_⟩, un⟩
  by_contra hn
  exact absurd hx0 (pos x (not_le.1 hn)).ne'

/-- **Certificate for all roots.** Signs `+, -, +` at admissible points give exactly two admissible roots. -/
theorem twoRoots_of_brackets (hw : ∀ i ∈ s, 0 ≤ w i) (ha : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2)
    (hθ : 0 ≤ θ) {l1 u1 l2 u2 : ℝ} (hl : dealerMin abar A sF2 sX2 < l1 ∧ ∀ i ∈ s, r i < l1) (h12 : l1 < u1)
    (h23 : u1 ≤ l2) (h34 : l2 < u2) (hu : u2 ≤ 1) (a1 : 0 < p1Fcut s w r abar A sF2 sX2 θ l1)
    (a2 : p1Fcut s w r abar A sF2 sX2 θ u1 < 0) (a3 : p1Fcut s w r abar A sF2 sX2 θ l2 < 0)
    (a4 : 0 < p1Fcut s w r abar A sF2 sX2 θ u2) :
    ∃ D1 ∈ Ioo l1 u1, ∃ D2 ∈ Ioo l2 u2, TwoRoots s w r abar A sF2 sX2 θ D1 D2 := by
  obtain ⟨m, hm, hc, hiff⟩ := Fcut_convex_admissible hw ha hA hF hX hθ hl
  obtain ⟨D1, hD1, z1, -, un1⟩ := root_below hc hm h12 a1 a2
  obtain ⟨D2, hD2, z2, -, un2⟩ := root_above hc (hm.trans (h12.trans_le h23)) h34 a3 a4
  refine ⟨D1, hD1, D2, hD2, by linarith [hD1.2, hD2.1], fun x => ⟨fun ⟨hx, hx0⟩ => ?_, fun h => ?_⟩⟩
  · have hmx := (hiff x).2 ⟨hx.1, hx.2.1⟩
    rcases le_total x u1 with h | h
    · exact Or.inl (un1 x hmx h hx0)
    · refine Or.inr ?_
      rcases le_total l2 x with h' | h'
      · exact un2 x h' hx0
      · exfalso
        rcases h.eq_or_lt with e | h
        · rw [← e] at hx0; linarith
        rcases h'.eq_or_lt with e | h'
        · rw [e] at hx0; linarith
        have k := convex_between hc (hm.trans h12) h h'
        rw [hx0, mul_zero] at k
        have b1 := mul_neg_of_pos_of_neg (sub_pos.2 h') a2
        have b2 := mul_neg_of_pos_of_neg (sub_pos.2 h) a3
        linarith
  · rcases h with e | e
    · subst e
      have k := (hiff x).1 (hm.trans hD1.1)
      exact ⟨⟨k.1, k.2, by linarith [hD1.2, hD2.1, hD2.2]⟩, z1⟩
    · subst e
      have k := (hiff x).1 (hm.trans (h12.trans (h23.trans_lt hD2.1)))
      exact ⟨⟨k.1, k.2, by linarith [hD2.2]⟩, z2⟩

end Principal

end Paper1Revision95F
