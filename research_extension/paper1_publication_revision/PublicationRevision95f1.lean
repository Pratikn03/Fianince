import Mathlib

/-!
# Paper 1, Revision 95f1: interval arithmetic that the Lean kernel can evaluate

Numbers printed in the paper are certified by outward rounded interval arithmetic on integers: the interval `I` stands
for
the real numbers between `I.lo / 2^110` and `I.hi / 2^110`. Every operation below comes with a theorem saying that the
exact result lies in the computed interval. The flag `ok` becomes false when a division or a square root is not
covered; a
membership statement is then empty and the final check fails. The computations are run by the kernel (`decide +kernel`);
no compiled code and no floating-point number enters a proof.
-/

namespace Paper1Revision95F

open MeasureTheory Set

/-! ## Intervals -/

/-- The scale `2^110`. -/
def P : ℤ := 1298074214633706907132624082305024

theorem P_pos : (0 : ℝ) < (P : ℝ) := by norm_num [P]

theorem P_posInt : (0 : ℤ) < P := by norm_num [P]

/-- A scaled integer interval with a validity flag. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  ok : Bool

/-- `x` lies in the interval `I`, provided that the flag of `I` is set. -/
def In (x : ℝ) (I : Iv) : Prop := I.ok = true → (I.lo : ℝ) ≤ x * P ∧ x * P ≤ I.hi

/-- Floor division by a positive integer. -/
theorem floor_le {a b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_ceil {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ ((-(-a / b) : ℤ) : ℝ) := by
  have := floor_le (a := -a) hb
  push_cast at this ⊢
  rw [neg_div] at this
  linarith

namespace Iv

/-- The fraction `n / d`. -/
def frac (n : ℤ) (d : ℕ) : Iv := ⟨n * P / d, -(-(n * P) / d), decide (0 < d)⟩

def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi, I.ok && J.ok⟩

def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo, I.ok⟩

def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo, I.ok && J.ok⟩

/-- Product; the two common sign patterns need two products only. -/
def mul (I J : Iv) : Iv :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then ⟨I.lo * J.lo / P, -(-(I.hi * J.hi) / P), I.ok && J.ok⟩
  else ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) / P,
    -(-(max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) / P), I.ok && J.ok⟩

def inv (I : Iv) : Iv :=
  if 0 < I.lo then ⟨P * P / I.hi, -(-(P * P) / I.lo), I.ok⟩
  else ⟨-(-(-(P * P) / -I.hi)), -(P * P / -I.lo), I.ok && decide (I.hi < 0)⟩

/-- Quotient; a positive divisor is handled without forming its inverse. -/
def div (I J : Iv) : Iv :=
  if 0 < J.lo then ⟨min (I.lo * P / J.lo) (I.lo * P / J.hi), max (-(-(I.hi * P) / J.lo)) (-(-(I.hi * P) / J.hi)),
    I.ok && J.ok⟩
  else mul I (inv J)

/-- Newton steps for the integer square root. -/
def sqrtIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then sqrtIter f n ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := sqrtIter 20 n (2 ^ (Nat.log2 n / 2 + 1))

/-- Square root; the two integer roots are checked after they are computed. -/
def sqrt (I : Iv) : Iv :=
  ⟨isqrt (I.lo * P).toNat, isqrt (I.hi * P).toNat + 1,
    I.ok && decide (0 ≤ I.lo ∧ (isqrt (I.lo * P).toNat : ℤ) * isqrt (I.lo * P).toNat ≤ I.lo * P ∧
      I.hi * P ≤ ((isqrt (I.hi * P).toNat : ℤ) + 1) * ((isqrt (I.hi * P).toNat : ℤ) + 1))⟩

def abs (I : Iv) : Iv := if 0 ≤ I.lo then I else ⟨0, max (-I.lo) I.hi, I.ok⟩

def pow (I : Iv) : ℕ → Iv
  | 0 => frac 1 1
  | n + 1 => mul (pow I n) I

/-- `I` enlarged by the upper end of `E` on both sides. -/
def widen (I E : Iv) : Iv := ⟨I.lo - E.hi, I.hi + E.hi, I.ok && E.ok⟩

/-- Every point of `I` lies in `[n₁ / d, n₂ / d]`. -/
def within (I : Iv) (n1 n2 : ℤ) (d : ℕ) : Bool :=
  I.ok && decide (0 < d ∧ n1 * P ≤ I.lo * d ∧ I.hi * d ≤ n2 * P)

def subset (I J : Iv) : Bool := I.ok && decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

/-- All numbers between a point of `I` and a point of `J`. -/
def hullOf (I J : Iv) : Iv := ⟨I.lo, J.hi, I.ok && J.ok⟩

/-- All of `I` lies below all of `J`. -/
def below (I J : Iv) : Bool := I.ok && J.ok && decide (I.hi ≤ J.lo)

def sbelow (I J : Iv) : Bool := I.ok && J.ok && decide (I.hi < J.lo)

end Iv

namespace In

variable {x y : ℝ} {I J : Iv}

theorem frac (n : ℤ) (d : ℕ) : In ((n : ℝ) / d) (Iv.frac n d) := by
  intro h
  have hd : 0 < d := by simpa [Iv.frac] using h
  have hd' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have e : (n : ℝ) / d * P = ((n * P : ℤ) : ℝ) / ((d : ℤ) : ℝ) := by push_cast; ring
  rw [e]
  exact ⟨floor_le hd', le_ceil hd'⟩

theorem zero : In 0 (Iv.frac 0 1) := by simpa using frac 0 1

theorem one : In 1 (Iv.frac 1 1) := by simpa using frac 1 1

theorem ofNat (n : ℕ) [n.AtLeastTwo] : In (OfNat.ofNat n : ℝ) (Iv.frac n 1) := by
  have h := frac n 1
  have e : (((n : ℕ) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = (OfNat.ofNat n : ℝ) := by
    rw [Nat.cast_one, div_one, Int.cast_natCast]
    rfl
  rwa [e] at h

theorem natCast (n : ℕ) : In (n : ℝ) (Iv.frac n 1) := by
  have := frac n 1
  simpa using this

theorem sci (m e : ℕ) : In (OfScientific.ofScientific m true e : ℝ) (Iv.frac m (10 ^ e)) := by
  have h := frac m (10 ^ e)
  have k : (OfScientific.ofScientific m true e : ℝ) = ((m : ℤ) : ℝ) / ((10 ^ e : ℕ) : ℝ) := by
    rw [← Rat.cast_ofScientific]
    show ((Rat.ofScientific m true e : ℚ) : ℝ) = _
    rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]
    push_cast
    rfl
  rw [k]
  exact h

theorem add (hx : In x I) (hy : In y J) : In (x + y) (I.add J) := by
  intro h
  simp only [Iv.add, Bool.and_eq_true] at h ⊢
  have a := hx h.1
  have b := hy h.2
  push_cast
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem neg (hx : In x I) : In (-x) I.neg := by
  intro h
  have a := hx h
  simp only [Iv.neg]
  push_cast
  constructor <;> nlinarith [a.1, a.2]

theorem sub (hx : In x I) (hy : In y J) : In (x - y) (I.sub J) := by
  intro h
  simp only [Iv.sub, Bool.and_eq_true] at h ⊢
  have a := hx h.1
  have b := hy h.2
  push_cast
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- A product of two numbers lies between the extreme products of the ends. -/
theorem mul_bounds {a b c d u v : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ u * v ∧
      u * v ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : ∀ s : ℝ, min (a * s) (b * s) ≤ u * s ∧ u * s ≤ max (a * s) (b * s) := by
    intro s
    rcases le_total 0 s with hs | hs
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hu.1 hs),
        le_max_of_le_right (mul_le_mul_of_nonneg_right hu.2 hs)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hu.2 hs),
        le_max_of_le_left (mul_le_mul_of_nonpos_right hu.1 hs)⟩
  have h2 : min (u * c) (u * d) ≤ u * v ∧ u * v ≤ max (u * c) (u * d) := by
    rcases le_total 0 u with hs | hs
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hv.1 hs),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv.2 hs)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv.2 hs),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hv.1 hs)⟩
  have c1 := h1 c
  have c2 := h1 d
  constructor
  · refine le_trans ?_ h2.1
    refine le_min (le_trans ?_ c1.1) (le_trans ?_ c2.1)
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
    · exact le_min ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  · refine le_trans h2.2 ?_
    refine max_le (le_trans c1.2 ?_) (le_trans c2.2 ?_)
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    · exact max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))

theorem mul (hx : In x I) (hy : In y J) : In (x * y) (I.mul J) := by
  intro h
  have hP := P_pos
  have e : x * y * P = x * P * (y * P) / P := by field_simp
  unfold Iv.mul at h ⊢
  split_ifs at h ⊢ with hs
  · simp only [Bool.and_eq_true] at h
    have a := hx h.1
    have b := hy h.2
    have s1 : (0 : ℝ) ≤ I.lo := by exact_mod_cast hs.1
    have s2 : (0 : ℝ) ≤ J.lo := by exact_mod_cast hs.2
    rw [e]
    constructor
    · refine (floor_le P_posInt).trans (div_le_div_of_nonneg_right ?_ hP.le)
      push_cast
      exact mul_le_mul a.1 b.1 s2 (s1.trans a.1)
    · refine le_trans (div_le_div_of_nonneg_right ?_ hP.le) (le_ceil P_posInt)
      push_cast
      exact mul_le_mul a.2 b.2 (s2.trans b.1) ((s1.trans a.1).trans a.2)
  · simp only [Bool.and_eq_true] at h
    have a := hx h.1
    have b := hy h.2
    have k := mul_bounds a b
    rw [e]
    constructor
    · refine (floor_le P_posInt).trans (div_le_div_of_nonneg_right ?_ hP.le)
      push_cast
      exact k.1
    · refine le_trans (div_le_div_of_nonneg_right ?_ hP.le) (le_ceil P_posInt)
      push_cast
      exact k.2

theorem inv (hx : In x I) : In x⁻¹ I.inv := by
  intro h
  have hP := P_pos
  unfold Iv.inv at h ⊢
  split_ifs at h ⊢ with hs
  · have a := hx h
    have s1 : (0 : ℝ) < I.lo := by exact_mod_cast hs
    have hx0 : 0 < x * P := s1.trans_le a.1
    have hx1 : 0 < x := pos_of_mul_pos_left hx0 hP.le
    have hh : (0 : ℝ) < I.hi := hx0.trans_le a.2
    have hh' : 0 < I.hi := by exact_mod_cast hh
    have e : x⁻¹ * P = ((P * P : ℤ) : ℝ) / (x * P) := by push_cast; field_simp
    rw [e]
    exact ⟨(floor_le hh').trans (div_le_div_of_nonneg_left (by push_cast; positivity) hx0 a.2),
      le_trans (div_le_div_of_nonneg_left (by push_cast; positivity) s1 a.1) (le_ceil hs)⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have a := hx h.1
    have hh : (I.hi : ℝ) < 0 := by exact_mod_cast h.2
    have hx0 : x * P < 0 := a.2.trans_lt hh
    have hl : (I.lo : ℝ) < 0 := a.1.trans_lt hx0
    have hl' : 0 < -I.lo := by
      have : I.lo < 0 := by exact_mod_cast hl
      linarith
    have hh' : 0 < -I.hi := by linarith [h.2]
    have hx1 : x < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) hP.le
      linarith
    have hx2 : x ≠ 0 := hx1.ne
    have e : x⁻¹ * P = -(((P * P : ℤ) : ℝ) / (-(x * P))) := by push_cast; field_simp
    rw [e]
    constructor
    · have k := le_ceil (a := P * P) hh'
      have k2 : ((P * P : ℤ) : ℝ) / (-(x * P)) ≤ ((P * P : ℤ) : ℝ) / ((-I.hi : ℤ) : ℝ) :=
        div_le_div_of_nonneg_left (by push_cast; positivity) (by push_cast; linarith) (by push_cast; linarith [a.2])
      push_cast at k k2 ⊢
      linarith
    · have k := floor_le (a := P * P) hl'
      have k2 : ((P * P : ℤ) : ℝ) / ((-I.lo : ℤ) : ℝ) ≤ ((P * P : ℤ) : ℝ) / (-(x * P)) :=
        div_le_div_of_nonneg_left (by push_cast; positivity) (by linarith) (by push_cast; linarith [a.1])
      push_cast at k k2 ⊢
      linarith

/-- A quotient by a number between two positive numbers lies between the quotients by these numbers. -/
theorem div_bounds {u c v d : ℝ} (hc : 0 < c) (h1 : c ≤ v) (h2 : v ≤ d) :
    min (u / c) (u / d) ≤ u / v ∧ u / v ≤ max (u / c) (u / d) := by
  have hv := hc.trans_le h1
  rcases le_total 0 u with hu | hu
  · exact ⟨min_le_of_right_le (div_le_div_of_nonneg_left hu hv h2),
      le_max_of_le_left (div_le_div_of_nonneg_left hu hc h1)⟩
  · have e : ∀ s : ℝ, u / s = -(-u / s) := fun s => by ring
    have a := div_le_div_of_nonneg_left (neg_nonneg.2 hu) hv h2
    have b := div_le_div_of_nonneg_left (neg_nonneg.2 hu) hc h1
    rw [e c, e d, e v]
    exact ⟨min_le_of_left_le (neg_le_neg b), le_max_of_le_right (neg_le_neg a)⟩

theorem div (hx : In x I) (hy : In y J) : In (x / y) (I.div J) := by
  intro h
  unfold Iv.div at h ⊢
  split_ifs at h ⊢ with hs
  · simp only [Bool.and_eq_true] at h
    have hP := P_pos
    have a := hx h.1
    have b := hy h.2
    have s1 : (0 : ℝ) < J.lo := by exact_mod_cast hs
    have v0 := s1.trans_le b.1
    have s2 : (0 : ℝ) < J.hi := v0.trans_le b.2
    have s2' : 0 < J.hi := by exact_mod_cast s2
    have y0 : y ≠ 0 := by
      rintro rfl
      simp at v0
    have e : x / y * P = x * P * P / (y * P) := by field_simp
    have d1 := div_bounds (u := I.lo * P) s1 b.1 b.2
    have d2 := div_bounds (u := I.hi * P) s1 b.1 b.2
    rw [e]
    push_cast
    constructor
    · refine le_trans (le_trans ?_ d1.1) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a.1 hP.le) v0.le)
      refine min_le_min ?_ ?_
      · simpa using floor_le (a := I.lo * P) hs
      · simpa using floor_le (a := I.lo * P) s2'
    · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a.2 hP.le) v0.le) (le_trans d2.2 ?_)
      refine max_le_max ?_ ?_
      · simpa using le_ceil (a := I.hi * P) hs
      · simpa using le_ceil (a := I.hi * P) s2'
  · have k := hx.mul hy.inv
    rw [← div_eq_mul_inv] at k
    exact k h

theorem sqrt (hx : In x I) : In (√x) I.sqrt := by
  intro h
  have hP := P_pos
  simp only [Iv.sqrt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨h0, h1, h2, h3⟩ := h
  have a := hx h0
  have s1 : (0 : ℝ) ≤ I.lo := by exact_mod_cast h1
  have hx0 : 0 ≤ x := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hP
    linarith
  set s : ℕ := Iv.isqrt (I.lo * P).toNat
  set t : ℕ := Iv.isqrt (I.hi * P).toNat
  have e : √x * P = √(x * P * P) := by
    rw [show x * P * P = x * (P : ℝ) ^ 2 by ring, Real.sqrt_mul hx0, Real.sqrt_sq hP.le]
  have k2 : ((s : ℝ)) * s ≤ I.lo * P := by exact_mod_cast h2
  have k3 : (I.hi : ℝ) * P ≤ ((t : ℝ) + 1) * (t + 1) := by exact_mod_cast h3
  rw [e]
  push_cast
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_le_mul_of_nonneg_right a.1 hP.le]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right a.2 hP.le]

theorem widen {e : ℝ} {E : Iv} (hx : In x I) (he : In e E) (h : |y - x| ≤ e) : In y (I.widen E) := by
  intro hk
  have hP := P_pos
  simp only [Iv.widen, Bool.and_eq_true] at hk ⊢
  have a := hx hk.1
  have b := he hk.2
  have c := abs_le.1 h
  push_cast
  constructor <;> nlinarith

/-- Two intervals for one number, and monotone enclosure. -/
theorem mono (hx : In x I) (h : I.subset J = true) : In x J := by
  intro _
  simp only [Iv.subset, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := hx h.1
  exact ⟨le_trans (by exact_mod_cast h.2.1) a.1, a.2.trans (by exact_mod_cast h.2.2)⟩

theorem bounds (hx : In x I) {n1 n2 : ℤ} {d : ℕ} (h : I.within n1 n2 d = true) :
    (n1 : ℝ) / d ≤ x ∧ x ≤ (n2 : ℝ) / d := by
  have hP := P_pos
  simp only [Iv.within, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have a := hx h0
  have hd : (0 : ℝ) < d := by exact_mod_cast h1
  have k2 : (n1 : ℝ) * P ≤ I.lo * d := by exact_mod_cast h2
  have k3 : (I.hi : ℝ) * d ≤ n2 * P := by exact_mod_cast h3
  rw [div_le_iff₀ hd, le_div_iff₀ hd]
  constructor
  · have : (n1 : ℝ) * P ≤ x * d * P := by nlinarith [mul_le_mul_of_nonneg_right a.1 hd.le]
    exact le_of_mul_le_mul_right this hP
  · have : x * d * P ≤ n2 * P := by nlinarith [mul_le_mul_of_nonneg_right a.2 hd.le]
    exact le_of_mul_le_mul_right this hP

theorem abs (hx : In x I) : In |x| I.abs := by
  intro h
  have hP := P_pos
  unfold Iv.abs at h ⊢
  have e : |x| * P = |x * P| := by rw [abs_mul, abs_of_pos hP]
  rw [e]
  split_ifs at h ⊢ with h1
  · have a := hx h
    have s1 : (0 : ℝ) ≤ I.lo := by exact_mod_cast h1
    rw [abs_of_nonneg (s1.trans a.1)]
    exact a
  · have a := hx h
    push_cast
    exact ⟨abs_nonneg _, abs_le.2 ⟨by linarith [le_max_left (-(I.lo : ℝ)) I.hi], a.2.trans (le_max_right _ _)⟩⟩

theorem pow (hx : In x I) : ∀ n : ℕ, In (x ^ n) (I.pow n)
  | 0 => by simpa [Iv.pow] using one
  | n + 1 => by
    rw [pow_succ]
    exact (hx.pow n).mul hx

theorem congr (hx : In x I) (h : y = x) : In y I := h ▸ hx

theorem between {z : ℝ} (hx : In x I) (hy : In y J) (h1 : x ≤ z) (h2 : z ≤ y) : In z (I.hullOf J) := by
  intro h
  simp only [Iv.hullOf, Bool.and_eq_true] at h ⊢
  have a := hx h.1
  have b := hy h.2
  exact ⟨a.1.trans (mul_le_mul_of_nonneg_right h1 P_pos.le), le_trans (mul_le_mul_of_nonneg_right h2 P_pos.le) b.2⟩

/-- Comparison of two numbers through their intervals. -/
theorem le (hx : In x I) (hy : In y J) (h : I.below J = true) : x ≤ y := by
  simp only [Iv.below, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := hx h.1.1
  have b := hy h.1.2
  have c : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast h.2
  exact le_of_mul_le_mul_right (a.2.trans (c.trans b.1)) P_pos

theorem lt (hx : In x I) (hy : In y J) (h : I.sbelow J = true) : x < y := by
  simp only [Iv.sbelow, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := hx h.1.1
  have b := hy h.1.2
  have c : (I.hi : ℝ) < J.lo := by exact_mod_cast h.2
  exact lt_of_mul_lt_mul_right (a.2.trans_lt (c.trans_le b.1)) P_pos.le

end In

/-- Builds the interval of an expression from its syntax; hypotheses `In x I` in the context are used for variables. -/
macro "enc" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | exact In.zero
  | exact In.one
  | exact In.ofNat _
  | exact In.sci _ _
  | exact In.natCast _
  | with_reducible apply In.add
  | with_reducible apply In.sub
  | with_reducible apply In.mul
  | with_reducible apply In.div
  | with_reducible apply In.neg
  | with_reducible apply In.inv
  | with_reducible apply In.sqrt
  | with_reducible apply In.pow
  | with_reducible apply In.abs)

/-- Proves `x ≤ y` or `x < y` by enclosing both sides and comparing the enclosures in the kernel. -/
macro "cert" : tactic => `(tactic|
  ((first | apply In.le | apply In.lt); (· enc); (· enc); (· decide +kernel)))

end Paper1Revision95F
