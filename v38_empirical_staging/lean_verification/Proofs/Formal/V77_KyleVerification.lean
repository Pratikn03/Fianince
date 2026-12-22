import Mathlib

/-!
# Verification function of the no-fee Kyle uniqueness theorem (Online Supplement, `lem:ku_cert`)

Algebra and calculus of the function `G`, the integrand `L` and the certificate `𝓕 = L + G_v + G_y/x - v G`.
Everything is proved here except strict positivity of one explicit function of three variables on a box,
which is the hypothesis `KyleBox`.
-/

open Real

namespace V77KyleU

/-- `s_ε(x) = (x^{1-ε} + ε x²)/(1+ε)` -/
noncomputable def sF (e x : ℝ) : ℝ := (x ^ (1 - e) + e * x ^ 2) / (1 + e)
/-- `C_ε(x) = (x^{2(1+ε)} - x^{1+ε})/(1+ε)` -/
noncomputable def cF (e x : ℝ) : ℝ := (x ^ (2 * (1 + e)) - x ^ (1 + e)) / (1 + e)
/-- `L(v,y,x) = y² s(x) - v y x + C(x)` -/
noncomputable def Lf (e v y x : ℝ) : ℝ := y ^ 2 * sF e x - v * y * x + cF e x

/-- The verification function. -/
noncomputable def G (v y : ℝ) : ℝ :=
  if v ≤ 0 then (y - v) * (1 + v ^ 2 / 2)
  else if y ≤ v then (y - v) - v / 2 * (y - v) ^ 2
  else 2 * y * (y - v) / (2 * y + v ^ 2 * (y - v))
/-- `∂G/∂v` (for `v ≠ 0`; see `hasDerivAt_G_left`) -/
noncomputable def Gv (v y : ℝ) : ℝ :=
  if v ≤ 0 then -(1 + v ^ 2 / 2) + (y - v) * v
  else if y ≤ v then -1 - (y - v) ^ 2 / 2 + v * (y - v)
  else -(4 * y ^ 2 + 4 * y * v * (y - v) ^ 2) / (2 * y + v ^ 2 * (y - v)) ^ 2
/-- `∂G/∂y` -/
noncomputable def Gy (v y : ℝ) : ℝ :=
  if v ≤ 0 then 1 + v ^ 2 / 2
  else if y ≤ v then 1 - v * (y - v)
  else (4 * y ^ 2 + 2 * v ^ 2 * (y - v) ^ 2) / (2 * y + v ^ 2 * (y - v)) ^ 2

/-- The certificate function `𝓕 = L + G_v + G_y / x - v G`. -/
noncomputable def Fcert (e v y x : ℝ) : ℝ := Lf e v y x + Gv v y + Gy v y / x - v * G v y

/-! ### Elementary bounds on `s` and `C` -/

lemma rpow_le_affine {a t : ℝ} (ha : 0 < a) (h0 : 0 ≤ t) (h1 : t ≤ 1) : a ^ t ≤ 1 + t * (a - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1) ha.le zero_le_one (by ring)
  rw [one_rpow, mul_one] at h
  linarith

/-- `s_ε(x)` is nondecreasing in `ε`. -/
lemma sF_mono {x e e' : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hee : e ≤ e') : sF e x ≤ sF e' x := by
  have hk : 0 < 1 + e := by linarith
  have hk' : 0 < 1 + e' := by linarith
  have key : ∀ d, 0 ≤ d → sF d x = x ^ 2 * (1 - (1 - x ^ (-(1 + d))) / (1 + d)) := by
    intro d hd
    have h1 : x ^ (1 - d) = x ^ 2 * x ^ (-(1 + d)) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; push_cast; ring
    have : (1 + d) ≠ 0 := by positivity
    unfold sF; rw [h1]; field_simp; ring
  rw [key e he, key e' (he.trans hee)]
  have ht := rpow_le_affine (a := x ^ (-(1 + e'))) (t := (1 + e) / (1 + e')) (by positivity)
    (by positivity) ((div_le_one hk').2 (by linarith))
  rw [← Real.rpow_mul hx.le, show -(1 + e') * ((1 + e) / (1 + e')) = -(1 + e) by field_simp] at ht
  have h2 : (1 - x ^ (-(1 + e'))) / (1 + e') ≤ (1 - x ^ (-(1 + e))) / (1 + e) := by
    rw [le_div_iff₀ hk]
    have : (1 - x ^ (-(1 + e'))) / (1 + e') * (1 + e) = (1 + e) / (1 + e') * (1 - x ^ (-(1 + e'))) := by ring
    rw [this]; linarith
  gcongr

/-- `C_ε(x)` is nondecreasing in `ε`. -/
lemma cF_mono {x e e' : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hee : e ≤ e') : cF e x ≤ cF e' x := by
  have hk : 0 < 1 + e := by linarith
  have hk' : 0 < 1 + e' := by linarith
  set a := x ^ (1 + e') with ha
  have hapos : 0 < a := by positivity
  set t := (1 + e) / (1 + e') with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hk').2 (by linarith)
  have e1 : x ^ (1 + e) = a ^ t := by rw [ha, ← Real.rpow_mul hx.le]; congr 1; rw [ht]; field_simp
  have sq : ∀ d : ℝ, x ^ (2 * (1 + d)) = (x ^ (1 + d)) ^ 2 := by
    intro d; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  unfold cF
  rw [sq, sq, ← ha, e1, div_le_div_iff₀ hk hk']
  have aff := rpow_le_affine hapos ht0.le ht1
  have hbpos : 0 < a ^ t := by positivity
  have main : (a ^ t) ^ 2 - a ^ t ≤ t * (a ^ 2 - a) := by
    rcases le_total 1 a with h | h
    · have h1 : a ^ t ≤ a := by
        calc a ^ t ≤ a ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h ht1
          _ = a := Real.rpow_one a
      have h2 : 0 ≤ t * (a - 1) := mul_nonneg ht0.le (by linarith)
      nlinarith
    · have h1 : a ≤ a ^ t := by
        calc a = a ^ (1:ℝ) := (Real.rpow_one a).symm
          _ ≤ a ^ t := Real.rpow_le_rpow_of_exponent_ge hapos h ht1
      have h2 : 0 ≤ t * (1 - a) := mul_nonneg ht0.le (by linarith)
      nlinarith
  have : 1 + e = t * (1 + e') := by rw [ht]; field_simp
  rw [this]; nlinarith

lemma sF_ge {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) : x ≤ sF e x := by
  have h := sF_mono hx le_rfl he
  simpa [sF] using h

lemma cF_ge {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) : x ^ 2 - x ≤ cF e x := by
  have h := cF_mono hx le_rfl he
  have h2 : x ^ (2:ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
  simpa [cF, h2] using h

/-- Monotonicity of the certificate in `ε = 1/N`. -/
lemma Fcert_mono {v y x e e' : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hee : e ≤ e') :
    Fcert e v y x ≤ Fcert e' v y x := by
  unfold Fcert Lf
  have h1 := mul_le_mul_of_nonneg_left (sF_mono hx he hee) (sq_nonneg y)
  have h2 := cF_mono hx he hee
  linarith

/-- `C + 1/x - 1 ≥ (x-1)²(1+1/x)` -/
lemma c0_ge {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e) :
    (x - 1) ^ 2 * (1 + 1 / x) ≤ cF e x + 1 / x - 1 := by
  have h := cF_ge hx he
  have : (x - 1) ^ 2 * (1 + 1 / x) = x ^ 2 - x + 1 / x - 1 := by field_simp; ring
  linarith

/-! ### Case `v < 0` -/

lemma Fcert_neg {e v y x : ℝ} (he : 0 ≤ e) (hx : 0 < x) (hy : 0 < y) (hv : v < 0) :
    0 < Fcert e v y x := by
  have h0 := c0_ge hx he
  have hs := sF_ge hx he
  have e1 : Fcert e v y x = y ^ 2 * sF e x + (-v) * y * x + (cF e x + 1 / x - 1)
      + v ^ 2 / 2 * (1 / x - 1) + v ^ 4 / 2 + (-v) ^ 3 * y / 2 := by
    unfold Fcert Lf G Gv Gy
    simp only [hv.le, ite_true]
    field_simp; ring
  have p1 : 0 < y ^ 2 * sF e x := by have := hx.trans_le hs; positivity
  have p2 : 0 < (-v) * y * x := by have := neg_pos.2 hv; positivity
  have p3 : 0 < (-v) ^ 3 * y / 2 := by have := neg_pos.2 hv; positivity
  have p4 : 0 ≤ (x - 1) ^ 2 * (1 + 1 / x) + v ^ 2 / 2 * (1 / x - 1) + v ^ 4 / 2 := by
    have hq : 0 < 1 / x := by positivity
    have hqx : 1 / x * x = 1 := by field_simp
    set q := 1 / x
    rcases le_total x 1 with h | h
    · have : 1 ≤ q := by nlinarith
      have : 0 ≤ q - 1 := by linarith
      positivity
    · have hq1 : q ≤ 1 := by nlinarith
      have : 1 - q = q * (x - 1) := by linarith
      have h3 : (1 - q) ^ 2 ≤ (x - 1) ^ 2 := by
        rw [this, mul_pow]; have : q ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (x - 1)]
      nlinarith [sq_nonneg (v ^ 2 / 2 - (1 - q) / 2), mul_nonneg (sq_nonneg (x - 1)) hq.le, sq_nonneg (v ^ 2)]
  rw [e1]; linarith

/-! ### Case `0 < y ≤ v` -/

lemma Fcert_mid {e v y x : ℝ} (he : 0 ≤ e) (hx : 0 < x) (hy : 0 < y) (hyv : y ≤ v) :
    0 ≤ Fcert e v y x ∧ (Fcert e v y x = 0 → y = v ∧ x = 1) := by
  have hv : 0 < v := hy.trans_le hyv
  have h0 := c0_ge hx he
  have hs := sF_ge hx he
  have hq : 0 < 1 / x := by positivity
  have hqx : 1 / x * x = 1 := by field_simp
  obtain ⟨d, rfl⟩ : ∃ d, y = v - d := ⟨v - y, by ring⟩
  have hd : 0 ≤ d := by linarith
  have hdv : d < v := by linarith
  have e1 : Fcert e v (v - d) x = (v - d) ^ 2 * (sF e x - x) + (cF e x + 1 / x - 1)
      - v * d * (x - 1) * (1 + 1 / x) + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2) := by
    unfold Fcert Lf G Gv Gy
    simp only [not_le.2 hv, ite_false, hyv, ite_true]
    field_simp; ring
  have p1 : 0 ≤ (v - d) ^ 2 * (sF e x - x) := mul_nonneg (sq_nonneg _) (by linarith)
  have low : (x - 1) ^ 2 * (1 + 1 / x) - v * d * (x - 1) * (1 + 1 / x)
      + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2) ≤ Fcert e v (v - d) x := by rw [e1]; linarith
  have pos : (x - 1) ^ 2 + 0 * d ^ 2 ≤ 0 → x = 1 := by
    intro h; have : (x - 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  rcases le_total 1 x with h | h
  · have hq1 : 1 / x ≤ 1 := by rw [div_le_one hx]; exact h
    have id : (x - 1) ^ 2 * (1 + 1 / x) - v * d * (x - 1) * (1 + 1 / x) + d ^ 2 * (x - 1 / 2 + v ^ 2 / 2)
        = (1 + 1 / x) * (x - 1 - v * d / 2) ^ 2 + d ^ 2 * (x - 1 / 2 + v ^ 2 / 4 * (1 - 1 / x)) := by ring
    have a1 : 0 ≤ (1 + 1 / x) * (x - 1 - v * d / 2) ^ 2 := by positivity
    have a2 : d ^ 2 * (1 / 2) ≤ d ^ 2 * (x - 1 / 2 + v ^ 2 / 4 * (1 - 1 / x)) := by
      have : 0 ≤ v ^ 2 / 4 * (1 - 1 / x) := mul_nonneg (by positivity) (by linarith)
      gcongr; linarith
    refine ⟨by nlinarith [sq_nonneg d], fun hz => ?_⟩
    have hd0 : d = 0 := by
      have : d ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg d)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hd0
    refine ⟨by ring, pos ?_⟩
    have : (x - 1) ^ 2 ≤ (x - 1) ^ 2 * (1 + 1 / x) := by nlinarith [sq_nonneg (x - 1)]
    nlinarith
  · have hq1 : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    have b0 : 0 ≤ 1 - x := by linarith
    have b1 : 2 * (1 - x) ^ 2 ≤ (x - 1) ^ 2 * (1 + 1 / x) := by nlinarith [sq_nonneg (x - 1)]
    have b2 : d ^ 2 * (1 - x) * 2 ≤ -(v * d * (x - 1) * (1 + 1 / x)) := by
      have c1 : d ^ 2 * (1 - x) ≤ v * d * (1 - x) := by
        apply mul_le_mul_of_nonneg_right _ b0; nlinarith
      have c2 : 0 ≤ v * d * (1 - x) := by positivity
      nlinarith
    have low2 : 2 * (1 - x) ^ 2 + d ^ 2 / 2 ≤ Fcert e v (v - d) x := by
      have : 0 ≤ d ^ 2 * (1 - x) := by positivity
      nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg v)]
    have n1 := sq_nonneg d
    have n2 := sq_nonneg (1 - x)
    refine ⟨by linarith, fun hz => ?_⟩
    rw [hz] at low2
    have hd0 : d = 0 := by
      have : d ^ 2 = 0 := le_antisymm (by linarith) n1
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact ⟨by rw [hd0]; ring, pos (by have : (x - 1) ^ 2 = (1 - x) ^ 2 := by ring
                                      linarith)⟩

/-! ### Case `y > v > 0` -/

/-- The numerator polynomial `P(x,h,T)` of the last case, as a function of `s = s(x)` and `C = C(x)`. -/
noncomputable def Pnum (s C x h T : ℝ) : ℝ :=
  (C + 1 / x - 1)
    + (2 * (1 + h) ^ 2 * ((1 + h) * s - x) / h - 4 * (1 + h) + 2 + 2 * C + h / ((1 + h) * x)) * T
    + (2 * (2 * (1 + h) ^ 2 * ((1 + h) * s - x) / h) - 2 * (1 + h) + C) * T ^ 2
    + 2 * (1 + h) ^ 2 * ((1 + h) * s - x) / h * T ^ 3

/-- **The computer-certified inequality**, for `ε = 1/18` and `x = r^18`. -/
def KyleBox : Prop := ∀ r h T : ℝ, 10 / 19 ≤ r → r ≤ 997159 / 1000000 → 0 < h → h ≤ 2 → 0 ≤ T →
  0 < Pnum ((18 * r ^ 17 + r ^ 36) / 19) (18 * (r ^ 38 - r ^ 19) / 19) (r ^ 18) h T

lemma Fcert_eq_Pnum {e v y x : ℝ} (hx : 0 < x) (hv : 0 < v) (hyv : v < y) :
    Fcert e v y x * (1 + v ^ 2 * (y - v) / (2 * y)) ^ 2
      = Pnum (sF e x) (cF e x) x (y / v - 1) (v ^ 2 * (y - v) / (2 * y)) := by
  have hy : 0 < y := hv.trans hyv
  have hd : 0 < y - v := sub_pos.2 hyv
  have h1 : (2 * y + v ^ 2 * (y - v)) ≠ 0 := by positivity
  have h2 : y / v - 1 = (y - v) / v := by field_simp
  have h3 : (1 + (y - v) / v) = y / v := by field_simp; ring
  unfold Fcert Lf G Gv Gy Pnum
  simp only [not_le.2 hv, not_le.2 hyv, ite_false, h2, h3]
  generalize sF e x = s
  generalize cF e x = C
  have h4 : y - v ≠ 0 := hd.ne'
  have h5 : 1 + v ^ 2 * (y - v) / (2 * y) = (2 * y + v ^ 2 * (y - v)) / (2 * y) := by field_simp
  rw [h5]
  field_simp
  ring

/-- `x ≥ 1` -/
lemma Pnum_pos_a {s C x h T : ℝ} (hx : 1 ≤ x) (hs : x ≤ s) (hC : x ^ 2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) :
    0 < Pnum s C x h T := by
  have hx0 : 0 < x := by linarith
  have hC0 : 0 ≤ C := by nlinarith
  unfold Pnum; set w := 1 + h with hw; set al := 2 * w ^ 2 * (w * s - x) / h with hald
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hal : 2 * w ^ 2 ≤ al := by
    rw [hald, le_div_iff₀ hh]
    have : h ≤ w * s - x := by rw [hw]; nlinarith
    nlinarith [sq_nonneg w, mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * w ^ 2)]
  have q0 : 0 ≤ C + 1 / x - 1 := by
    have : (x - 1) ^ 2 * (1 + 1 / x) = x ^ 2 - x + 1 / x - 1 := by field_simp; ring
    have : 0 ≤ (x - 1) ^ 2 * (1 + 1 / x) := by positivity
    linarith
  have q1 : 0 ≤ al - 4 * w + 2 + 2 * C + h / (w * x) := by
    have : 0 < h / (w * x) := by positivity
    nlinarith [sq_nonneg (w - 1)]
  have q2 : 0 ≤ 2 * al - 2 * w + C := by nlinarith
  have q3 : 0 < al := by nlinarith
  positivity

/-- `0.95 ≤ x < 1` -/
lemma Pnum_pos_b {s C x h T : ℝ} (hx : 95 / 100 ≤ x) (hx1 : x < 1) (hs : x + 2 / 100 * (1 - x) ^ 2 ≤ s)
    (hC : x ^ 2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) : 0 < Pnum s C x h T := by
  have hx0 : 0 < x := by linarith
  obtain ⟨b, rfl⟩ : ∃ b, x = 1 - b := ⟨1 - x, by ring⟩
  have hb : 0 < b := by linarith
  have hb5 : b ≤ 5 / 100 := by linarith
  have hC' : -((1 - b) * b) ≤ C := by nlinarith
  unfold Pnum; set w := 1 + h with hw; set al := 2 * w ^ 2 * (w * s - (1 - b)) / h with hald
  have hw0 : 0 < w := by linarith
  have hal : 2 * w ^ 2 * (1 - b) + 4 / 100 * b ^ 2 / h ≤ al := by
    rw [hald, le_div_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
    have e1 : (1 - b) * h + 2 / 100 * b ^ 2 ≤ w * s - (1 - b) := by
      rw [hw]; nlinarith [sq_nonneg b, mul_nonneg hh.le (sq_nonneg b)]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * w ^ 2)
    have e3 : (1:ℝ) ≤ w ^ 2 := by rw [hw]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e3 (sq_nonneg b)]
  have hdiv : 0 ≤ 4 / 100 * b ^ 2 / h := by positivity
  have q0 : 2 * b ^ 2 ≤ C + 1 / (1 - b) - 1 := by
    have e : (1 - b) ^ 2 - (1 - b) + 1 / (1 - b) - 1 = b ^ 2 * (1 + 1 / (1 - b)) := by field_simp; ring
    have : 1 ≤ 1 / (1 - b) := by rw [le_div_iff₀ hx0]; linarith
    nlinarith [sq_nonneg b]
  have amgm : 35 / 100 * b ≤ 8 / 10 * h + 4 / 100 * b ^ 2 / h := by
    have : 8 / 10 * h + 4 / 100 * b ^ 2 / h - 35 / 100 * b
        = (8 / 10 * h ^ 2 + 4 / 100 * b ^ 2 - 35 / 100 * b * h) / h := by field_simp
    have h2 : 0 ≤ 8 / 10 * h ^ 2 + 4 / 100 * b ^ 2 - 35 / 100 * b * h := by
      nlinarith [sq_nonneg (h - 35 / 160 * b), sq_nonneg b]
    have := div_nonneg h2 hh.le
    linarith
  have frac : h * (1 - h) ≤ h / (w * (1 - b)) := by
    rw [le_div_iff₀ (by positivity), hw]
    have : (1 - h) * ((1 + h) * (1 - b)) ≤ 1 := by nlinarith [sq_nonneg h, mul_nonneg hb.le (sq_nonneg h)]
    nlinarith
  have q1 : -(365 / 100) * b ≤ al - 4 * w + 2 + 2 * C + h / (w * (1 - b)) := by
    have e : 2 * w ^ 2 * (1 - b) - 4 * w + 2 = 2 * h ^ 2 - 2 * b * (1 + h) ^ 2 := by rw [hw]; ring
    nlinarith [mul_nonneg hh.le (sub_nonneg.2 hb5), mul_nonneg (sq_nonneg h) (sub_nonneg.2 hb5), sq_nonneg b, sq_nonneg h]
  have q2 : 7 / 4 ≤ 2 * al - 2 * w + C := by
    have : 2 * w ^ 2 * (95 / 100) ≤ 2 * w ^ 2 * (1 - b) := by gcongr
    have : (1:ℝ) ≤ w := by linarith
    nlinarith
  have q3 : 0 < al := by have : 0 < 2 * w ^ 2 * (1 - b) := by positivity
                         linarith
  have h3 : 0 < al * T ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right q1 hT.le
  have h2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg T)
  nlinarith [sq_nonneg (T - 365 / 350 * b), sq_nonneg b]

/-- `w ≥ 3`, `x < 1` -/
lemma Pnum_pos_c {s C x h T : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : x ≤ s)
    (hC : x ^ 2 - x ≤ C) (hh : 2 ≤ h) (hT : 0 < T) : 0 < Pnum s C x h T := by
  unfold Pnum; set w := 1 + h with hw; set al := 2 * w ^ 2 * (w * s - x) / h with hald
  have hw3 : 3 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := by linarith
  have hal : 2 * w ^ 2 * x ≤ al := by
    rw [hald, le_div_iff₀ hh0]
    have : x * h ≤ w * s - x := by rw [hw]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * w ^ 2)]
  -- first arithmetic-geometric step
  have s1 : (2 * w + 9 / 10) * T ^ 2 ≤ al * T ^ 3 + h / (w * x) * T := by
    have a1 : (2 * w + 9 / 10) * T ≤ 2 * w ^ 2 * x * T ^ 2 + h / (w * x) := by
      have : 2 * w ^ 2 * x * T ^ 2 + h / (w * x) - (2 * w + 9 / 10) * T
          = (2 * w * (w * x * T) ^ 2 + h - (2 * w + 9 / 10) * (w * x * T)) / (w * x) := by field_simp
      have h2 : 0 ≤ 2 * w * (w * x * T) ^ 2 + h - (2 * w + 9 / 10) * (w * x * T) := by
        set z := w * x * T
        have hh' : h = w - 1 := by linarith
        have : 0 ≤ 8 * w * (2 * w * z ^ 2 + h - (2 * w + 9 / 10) * z) := by
          rw [hh']; nlinarith [sq_nonneg (4 * w * z - (2 * w + 9 / 10)), mul_nonneg (sub_nonneg.2 hw3) hw0.le]
        exact nonneg_of_mul_nonneg_right this (by positivity)
      have := div_nonneg h2 (by positivity : 0 ≤ w * x)
      linarith
    have a2 := mul_le_mul_of_nonneg_right hal (pow_nonneg hT.le 3)
    have a3 := mul_le_mul_of_nonneg_right a1 hT.le
    nlinarith
  have s2 : 4 * w ^ 2 * x * T ^ 2 - 4 * w * T + 1 / x = (2 * w * x * T - 1) ^ 2 / x := by field_simp; ring
  have s3 : 2 * (2 * w ^ 2 * x) * T ^ 2 ≤ 2 * al * T ^ 2 := by gcongr
  have s4 : 3 * (2 * w * x * T) ≤ al * T := by
    have : 3 * (2 * w * x) ≤ al := by nlinarith [mul_le_mul_of_nonneg_right hw3 (by positivity : 0 ≤ 2 * w * x)]
    nlinarith
  have s5 : -(x * (1 - x)) - 1 / 2 * T - 1 / 4 * T ^ 2 ≤ C * (1 + T) ^ 2 := by
    have c1 : -(x * (1 - x)) ≤ C := by nlinarith
    have c2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg (1 + T))
    have c3 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right c3 (by positivity : 0 ≤ 2 * T + T ^ 2)]
  set t := 2 * w * x * T with ht
  have ht0 : 0 < t := by positivity
  have s6 : (2 - x) * (t - 1) ^ 2 ≤ (t - 1) ^ 2 / x := by
    rw [le_div_iff₀ hx0]; nlinarith [sq_nonneg (t - 1), sq_nonneg (x - 1), mul_nonneg (sq_nonneg (t - 1)) (sq_nonneg (x - 1))]
  have s7 : 1 + x * (1 - x) ≤ (2 - x) * (t - 1) ^ 2 + 3 * t := by
    rcases le_total (1 / 2) x with h5 | h5
    · nlinarith [mul_nonneg ht0.le (by linarith : 0 ≤ 2 * x - 1), mul_nonneg (by linarith : 0 ≤ 2 - x) (sq_nonneg t), sq_nonneg (x - 1)]
    · nlinarith [sq_nonneg (t - 1 / 4), sq_nonneg (t - 1), mul_nonneg (by linarith : 0 ≤ 1 / 2 - x) (sq_nonneg (t - 1)), sq_nonneg (x - 1 / 2)]
  have s8 : 0 < T ^ 2 := by positivity
  have s9 : (C + 1 / x - 1) + (al - 4 * w + 2 + 2 * C + h / (w * x)) * T + (2 * al - 2 * w + C) * T ^ 2 + al * T ^ 3
      = C * (1 + T) ^ 2 + (4 * w ^ 2 * x * T ^ 2 - 4 * w * T + 1 / x) - 1 + al * T + 2 * T
        + (2 * al * T ^ 2 - 2 * (2 * w ^ 2 * x) * T ^ 2)
        + (al * T ^ 3 + h / (w * x) * T - (2 * w + 9 / 10) * T ^ 2) + 9 / 10 * T ^ 2 := by ring
  rw [s9, s2]
  linarith

/-- `x` tiny -/
lemma Pnum_pos_d {s C x h T : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 10) (hs : 9 / 5 * x ≤ s)
    (hC : x ^ 2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) : 0 < Pnum s C x h T := by
  unfold Pnum; set w := 1 + h with hw; set al := 2 * w ^ 2 * (w * s - x) / h with hald
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have al1 : 2 * w ^ 2 * x * (9 / 5 * w - 1) / h ≤ al := by
    rw [hald]; refine div_le_div_of_nonneg_right ?_ hh.le
    have : x * (9 / 5 * w - 1) ≤ w * s - x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * w ^ 2)]
  have al2 : 18 / 5 * w ^ 2 * x ≤ al := by
    refine le_trans ?_ al1
    rw [le_div_iff₀ hh, hw]
    have : 0 ≤ (1 + h) ^ 2 * x := by positivity
    nlinarith
  have s1 : 2 * w * T ^ 2 ≤ al * T ^ 3 + h / (w * x) * T := by
    have a1 : 2 * w * T ≤ 2 * w ^ 2 * x * (9 / 5 * w - 1) / h * T ^ 2 + h / (w * x) := by
      have : 2 * w ^ 2 * x * (9 / 5 * w - 1) / h * T ^ 2 + h / (w * x) - 2 * w * T
          = (2 * w * (9 / 5 * w - 1) * (w * x * T) ^ 2 + h ^ 2 - 2 * w * h * (w * x * T)) / (h * (w * x)) := by
        field_simp
      have h2 : 0 ≤ 2 * w * (9 / 5 * w - 1) * (w * x * T) ^ 2 + h ^ 2 - 2 * w * h * (w * x * T) := by
        set z := w * x * T
        have : w ^ 2 ≤ 2 * w * (9 / 5 * w - 1) := by nlinarith
        nlinarith [sq_nonneg (h - w * z), mul_le_mul_of_nonneg_right this (sq_nonneg z)]
      have := div_nonneg h2 (by positivity : 0 ≤ h * (w * x))
      linarith
    have a2 := mul_le_mul_of_nonneg_right al1 (pow_nonneg hT.le 3)
    have a3 := mul_le_mul_of_nonneg_right a1 hT.le
    nlinarith
  have s2 : 4 * w * T ≤ 5 * w ^ 2 * x * T ^ 2 + 8 / 10 * (1 / x) := by
    have : 5 * w ^ 2 * x * T ^ 2 + 8 / 10 * (1 / x) - 4 * w * T
        = (5 * (w * x * T) ^ 2 + 8 / 10 - 4 * (w * x * T)) / x := by field_simp
    have h2 : 0 ≤ 5 * (w * x * T) ^ 2 + 8 / 10 - 4 * (w * x * T) := by
      nlinarith [sq_nonneg (w * x * T - 4 / 10)]
    have := div_nonneg h2 hx0.le
    linarith
  have s3 : 2 * (18 / 5 * w ^ 2 * x) * T ^ 2 ≤ 2 * al * T ^ 2 := by gcongr
  have s4 : 0 < al * T := by have : 0 < 18 / 5 * w ^ 2 * x := by positivity
                             have := this.trans_le al2
                             positivity
  have s5 : -(2 * x) - 2 * (x * T ^ 2) ≤ C * (1 + T) ^ 2 := by
    have c1 : -x ≤ C := by nlinarith [sq_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_right c1 (sq_nonneg (1 + T)), mul_nonneg hx0.le (sq_nonneg (T - 1))]
  have s6 : 10 ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  have s7 : 0 ≤ (w ^ 2 - 1) * (x * T ^ 2) := mul_nonneg (by nlinarith) (by positivity)
  nlinarith [mul_nonneg hx0.le (sq_nonneg T)]

/-- Values of `s`, `C` at `ε = 1/18`, `x = r^18`. -/
lemma sF_18 {r : ℝ} (hr : 0 < r) : sF (1 / 18) (r ^ 18) = (18 * r ^ 17 + r ^ 36) / 19 := by
  have : (r ^ 18 : ℝ) ^ (1 - 1 / 18 : ℝ) = r ^ 17 := by
    rw [← Real.rpow_natCast r 18, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 17]; norm_num
  unfold sF; rw [this]; ring

lemma cF_18 {r : ℝ} (hr : 0 < r) : cF (1 / 18) (r ^ 18) = 18 * (r ^ 38 - r ^ 19) / 19 := by
  have h1 : (r ^ 18 : ℝ) ^ (1 + 1 / 18 : ℝ) = r ^ 19 := by
    rw [← Real.rpow_natCast r 18, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 19]; norm_num
  have h2 : (r ^ 18 : ℝ) ^ (2 * (1 + 1 / 18) : ℝ) = r ^ 38 := by
    rw [← Real.rpow_natCast r 18, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 38]; norm_num
  unfold cF; rw [h1, h2]; ring

/-- `P > 0` at `ε = 1/18`, given the box. -/
lemma Pnum_pos_18 (hbox : KyleBox) {x h T : ℝ} (hx : 0 < x) (hh : 0 < h) (hT : 0 < T) :
    0 < Pnum (sF (1 / 18) x) (cF (1 / 18) x) x h T := by
  have hs := sF_ge hx (by norm_num : (0:ℝ) ≤ 1 / 18)
  have hC := cF_ge hx (by norm_num : (0:ℝ) ≤ 1 / 18)
  rcases le_or_gt 1 x with h1 | h1
  · exact Pnum_pos_a h1 hs hC hh hT
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ x = r ^ 18 :=
    ⟨x ^ (1 / 18 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num⟩
  have hr1 : r < 1 := by
    by_contra hc; exact absurd h1 (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))
  rcases le_or_gt (95 / 100) (r ^ 18) with h2 | h2
  · refine Pnum_pos_b h2 h1 ?_ hC hh hT
    rw [sF_18 hr]
    have hp : ∀ i, i ≤ 18 → 95 / 100 ≤ r ^ i := fun i hi =>
      h2.trans (pow_le_pow_of_le_one hr.le hr1.le hi)
    have b1 : 1 - r ^ 18 ≤ 18 * (1 - r) := by
      have := one_add_mul_le_pow (a := r - 1) (by linarith) 18
      rw [show 1 + (r - 1) = r by ring] at this; push_cast at this; linarith
    have b2 : (1 - r ^ 18) ^ 2 ≤ 324 * (1 - r) ^ 2 := by nlinarith
    have fac : 18 * r ^ 17 + r ^ 36 - 19 * r ^ 18 = r ^ 17 * ((1 - r) ^ 2 *
        (18 + 17 * r ^ 1 + 16 * r ^ 2 + 15 * r ^ 3 + 14 * r ^ 4 + 13 * r ^ 5 + 12 * r ^ 6 + 11 * r ^ 7 + 10 * r ^ 8
          + 9 * r ^ 9 + 8 * r ^ 10 + 7 * r ^ 11 + 6 * r ^ 12 + 5 * r ^ 13 + 4 * r ^ 14 + 3 * r ^ 15 + 2 * r ^ 16
          + r ^ 17)) := by ring
    have sum : 162 ≤ (18 + 17 * r ^ 1 + 16 * r ^ 2 + 15 * r ^ 3 + 14 * r ^ 4 + 13 * r ^ 5 + 12 * r ^ 6 + 11 * r ^ 7
          + 10 * r ^ 8 + 9 * r ^ 9 + 8 * r ^ 10 + 7 * r ^ 11 + 6 * r ^ 12 + 5 * r ^ 13 + 4 * r ^ 14 + 3 * r ^ 15
          + 2 * r ^ 16 + r ^ 17) := by
      linarith [hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num),
        hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num), hp 10 (by norm_num),
        hp 11 (by norm_num), hp 12 (by norm_num), hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num),
        hp 16 (by norm_num), hp 17 (by norm_num)]
    have c1 : 95 / 100 * ((1 - r) ^ 2 * 162) ≤ 18 * r ^ 17 + r ^ 36 - 19 * r ^ 18 := by
      rw [fac]
      exact mul_le_mul (hp 17 (by norm_num)) (mul_le_mul_of_nonneg_left sum (sq_nonneg _)) (by positivity)
        (by positivity)
    nlinarith [sq_nonneg (1 - r)]
  rcases le_or_gt 2 h with h3 | h3
  · exact Pnum_pos_c hx h1 hs hC h3 hT
  rcases le_or_gt (10 / 19) r with h4 | h4
  · rw [sF_18 hr, cF_18 hr]
    refine hbox r h T h4 ?_ hh h3.le hT.le
    by_contra hc
    have : (997159 / 1000000 : ℝ) ^ 18 ≤ r ^ 18 := pow_le_pow_left₀ (by norm_num) (not_le.1 hc).le 18
    have h5 : (95 / 100 : ℝ) ≤ (997159 / 1000000) ^ 18 := by norm_num
    linarith
  · refine Pnum_pos_d hx ?_ ?_ hC hh hT
    · calc r ^ 18 ≤ (10 / 19) ^ 18 := pow_le_pow_left₀ hr.le h4.le 18
        _ ≤ 1 / 10 := by norm_num
    · rw [sF_18 hr]
      have : r ^ 18 = r * r ^ 17 := by ring
      have h6 : 0 < r ^ 17 := by positivity
      have h7 : 0 < r ^ 36 := by positivity
      nlinarith

/-- **`lem:ku_cert`, from the box.** For `ε ∈ [1/18, 1]` (only `ε ≥ 1/18` is used), `x, y > 0`, `v ≠ 0`:
`𝓕 ≥ 0`, with equality only if `v > 0`, `y = v`, `x = 1`. -/
theorem certificate (hbox : KyleBox) {e v y x : ℝ} (he : 1 / 18 ≤ e) (hv : v ≠ 0) (hy : 0 < y) (hx : 0 < x) :
    0 ≤ Fcert e v y x ∧ (Fcert e v y x = 0 → 0 < v ∧ y = v ∧ x = 1) := by
  have he0 : 0 ≤ e := le_trans (by norm_num) he
  rcases lt_or_gt_of_ne hv with h | h
  · have := Fcert_neg he0 hx hy h
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  rcases le_or_gt y v with h1 | h1
  · obtain ⟨a, b⟩ := Fcert_mid he0 hx hy h1
    exact ⟨a, fun h0 => ⟨h, b h0⟩⟩
  · have hd : 0 < y - v := sub_pos.2 h1
    have hT : 0 < v ^ 2 * (y - v) / (2 * y) := by positivity
    have hP := Pnum_pos_18 hbox hx (h := y / v - 1) (by rw [sub_pos, lt_div_iff₀ h]; linarith) hT
    rw [← Fcert_eq_Pnum hx h h1] at hP
    have h2 : 0 < Fcert (1 / 18) v y x := (pos_iff_pos_of_mul_pos hP).2 (by positivity)
    have h3 := h2.trans_le (Fcert_mono (v := v) (y := y) hx (by norm_num) he)
    exact ⟨h3.le, fun h0 => absurd h0 h3.ne'⟩

/-! ### Calculus of `G` -/

lemma Gy_nonneg {v y : ℝ} (_hy : 0 ≤ y) : 0 ≤ Gy v y := by
  unfold Gy
  split_ifs with h1 h2
  · positivity
  · nlinarith [not_le.1 h1]
  · positivity

lemma G_zero (v : ℝ) : G v 0 = -v * (1 + v ^ 2 / 2) := by
  unfold G
  split_ifs with h1 h2
  · ring
  · ring
  · exact absurd (not_le.1 h1).le h2

/-- The two boundary values at the zero of the order cancel. -/
lemma G_zero_add (v : ℝ) : G v 0 + G (-v) 0 = 0 := by
  rw [G_zero v, G_zero (-v)]; ring

/-- `G(v,·)` is nondecreasing on `[0,∞)`. -/
lemma G_mono {v y y' : ℝ} (hyy : y ≤ y') : G v y ≤ G v y' := by
  unfold G
  split_ifs with h1 h2 h3 h3
  · gcongr
  · have hv := not_le.1 h1
    have a1 : 0 ≤ (y' - y) * (1 + v / 2 * ((v - y') + (v - y))) := by
      have : 0 ≤ y' - y := by linarith
      have : 0 ≤ (v - y') + (v - y) := by linarith
      positivity
    nlinarith
  · have hv := not_le.1 h1
    have h3' := not_le.1 h3
    have a : (y - v) - v / 2 * (y - v) ^ 2 ≤ 0 := by nlinarith [mul_nonneg hv.le (sq_nonneg (y - v))]
    have : 0 ≤ 2 * y' * (y' - v) / (2 * y' + v ^ 2 * (y' - v)) := by
      have : 0 < y' - v := by linarith
      have : 0 < y' := by linarith
      positivity
    linarith
  · exact absurd (hyy.trans h3) h2
  · have hv := not_le.1 h1
    have h2' := not_le.1 h2
    have a1 : 0 < y - v := by linarith
    have a2 : 0 < y' - v := by linarith
    have a3 : 0 < y := by linarith
    have a4 : 0 < y' := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * y' * (y' - v) * (2 * y + v ^ 2 * (y - v)) - 2 * y * (y - v) * (2 * y' + v ^ 2 * (y' - v))
        = 4 * y * y' * (y' - y) + 2 * v ^ 2 * (y - v) * (y' - v) * (y' - y) := by ring
    have : 0 ≤ 4 * y * y' * (y' - y) + 2 * v ^ 2 * (y - v) * (y' - v) * (y' - y) := by
      have : 0 ≤ y' - y := by linarith
      positivity
    linarith

/-- For `v > 0`, `G(v,y) ≤ y`. -/
lemma G_le {v y : ℝ} (hv : 0 < v) : G v y ≤ y := by
  unfold G
  rw [ite_eq_right (not_le.2 hv)]
  split_ifs with h2
  · nlinarith [mul_nonneg hv.le (sq_nonneg (y - v))]
  · have h2' := not_le.1 h2
    have a1 : 0 < y - v := by linarith
    have a3 : 0 < y := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos a3 a1, mul_pos (mul_pos a3 (sq_pos_of_pos hv)) a1]

/-- Chain rule for `G` along a differentiable `y(·) > 0`, at `v ≠ 0`. -/
lemma hasDerivAt_G_comp {y : ℝ → ℝ} {v y' : ℝ} (hv : v ≠ 0) (hy0 : 0 < y v) (hy : HasDerivAt y y' v) :
    HasDerivAt (fun w => G w (y w)) (Gv v (y v) + Gy v (y v) * y') v := by
  have hid := hasDerivAt_id v
  have hd : HasDerivAt (fun w => y w - w) (y' - 1) v := hy.sub hid
  have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hdsq : HasDerivAt (fun w => (y w - w) ^ 2) (2 * (y v - v) * (y' - 1)) v := by
    refine (hd.fun_pow 2).congr_deriv ?_
    norm_num
  rcases lt_or_gt_of_ne hv with h | h
  · have e : (fun w => G w (y w)) =ᶠ[nhds v] fun w => (y w - w) * (1 + w ^ 2 / 2) := by
      filter_upwards [Iio_mem_nhds h] with w hw
      unfold G; rw [ite_eq_left (le_of_lt hw)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have := hd.mul ((hsq.div_const 2).const_add 1)
    refine this.congr_deriv ?_
    unfold Gv Gy; simp only [h.le, ite_true]; ring
  -- the two branches as functions of `(w, y w)`
  have B1 : HasDerivAt (fun w => (y w - w) - w / 2 * (y w - w) ^ 2)
      (-1 - (y v - v) ^ 2 / 2 + v * (y v - v) + (1 - v * (y v - v)) * y') v := by
    have := hd.sub ((hid.div_const 2).mul hdsq)
    refine this.congr_deriv ?_
    simp only [id]; norm_num; ring
  have B2 : v ≤ y v → HasDerivAt (fun w => 2 * y w * (y w - w) / (2 * y w + w ^ 2 * (y w - w)))
      (-(4 * y v ^ 2 + 4 * y v * v * (y v - v) ^ 2) / (2 * y v + v ^ 2 * (y v - v)) ^ 2
        + (4 * y v ^ 2 + 2 * v ^ 2 * (y v - v) ^ 2) / (2 * y v + v ^ 2 * (y v - v)) ^ 2 * y') v := by
    intro hle
    have hne : 2 * y v + v ^ 2 * (y v - v) ≠ 0 := by
      have : 0 ≤ y v - v := by linarith
      positivity
    have := ((hy.const_mul 2).mul hd).div ((hy.const_mul 2).add (hsq.mul hd)) hne
    refine this.congr_deriv ?_
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    norm_num; ring
  have hpos : ∀ᶠ w in nhds v, 0 < w := Ioi_mem_nhds h
  rcases lt_trichotomy (y v) v with h1 | h1 | h1
  · have e : (fun w => G w (y w)) =ᶠ[nhds v] fun w => (y w - w) - w / 2 * (y w - w) ^ 2 := by
      have : ∀ᶠ w in nhds v, y w - w < 0 := hd.continuousAt.eventually_lt continuousAt_const (by linarith)
      filter_upwards [hpos, this] with w hw hw2
      unfold G; rw [ite_eq_right (not_le.2 hw), ite_eq_left (by linarith)]
    refine (HasDerivAt.congr_of_eventuallyEq B1 e).congr_deriv ?_
    unfold Gv Gy; simp only [not_le.2 h, h1.le, ite_true, ite_false]
  · have hB2 := B2 h1.ge
    have e1 : Gv v (y v) + Gy v (y v) * y' = -1 + y' := by
      unfold Gv Gy; rw [h1]; simp [not_le.2 h]
    rw [e1]
    have c1 := B1.congr_deriv (g' := -1 + y') (by rw [h1]; ring)
    have c2 := hB2.congr_deriv (g' := -1 + y') (by rw [h1]; field_simp; ring)
    rw [hasDerivAt_iff_isLittleO] at c1 c2 ⊢
    rw [Asymptotics.isLittleO_iff] at c1 c2 ⊢
    intro c hc
    filter_upwards [c1 hc, c2 hc, hpos] with w w1 w2 hw
    have g0 : G v (y v) = 0 := by unfold G; simp [not_le.2 h, h1]
    rw [g0]
    unfold G; rw [ite_eq_right (not_le.2 hw)]
    split_ifs with h2
    · simpa [h1] using w1
    · simpa [h1] using w2
  · have e : (fun w => G w (y w)) =ᶠ[nhds v] fun w => 2 * y w * (y w - w) / (2 * y w + w ^ 2 * (y w - w)) := by
      have : ∀ᶠ w in nhds v, 0 < y w - w := continuousAt_const.eventually_lt hd.continuousAt (by linarith)
      filter_upwards [hpos, this] with w hw hw2
      unfold G; rw [ite_eq_right (not_le.2 hw), ite_eq_right (by linarith)]
    refine (HasDerivAt.congr_of_eventuallyEq (B2 h1.le) e).congr_deriv ?_
    unfold Gv Gy; simp only [not_le.2 h, not_le.2 h1, ite_false]

end V77KyleU

#print axioms V77KyleU.certificate
#print axioms V77KyleU.hasDerivAt_G_comp
#print axioms V77KyleU.G_mono
#print axioms V77KyleU.Fcert_mono
