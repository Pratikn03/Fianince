import PublicationRevision40
import PublicationRevision83

/-!
# Paper 1, Revision 96C, part 2: the root stage

Rational interval arithmetic and a checker for the largest root of the dealer equation of Main Theorem 7.3, with the
budget after the cut.

* `Iv`, `Iv.Has`: closed intervals with rational ends, and membership of a real number. Every operation is total or
  returns `none`; each has a containment lemma.
* `rootCheck`: a certificate is a bracket `[l, u]` and a list of cells. The function must be negative at `l` and
  positive on every cell, and the cells must join `u` to `1` without a gap. `rootCheck_sound`: then the largest root
  on every admissible set lies strictly inside the bracket. `smaller_root_rejected`: if the function vanishes anywhere
  in `[u, 1]`, every certificate for the bracket is rejected.
* `popCheck`: the equation `F(z; θ) = z - 1 + θ κ₋(z) S_M(z)` of a finite population with parameters in a rational
  box; `popCheck_sound` gives the principal root and the budget of Theorem 7.3(i) for every parameter in the box.
* `fitCheck`: the plug-in equation of the estimator of Theorem 7.3(iv) (`priceCutFromFit`) for fitted coefficients in
  a box; `fitCheck_sound` gives the value that the estimator returns.
-/

open Set
open scoped BigOperators

namespace Paper1Revision96C

open Paper1Revision29 Paper1Revision31 Paper1Revision32 Paper1Revision33

section Interval

/-- A closed interval with rational ends. -/
structure Iv where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Iv

/-- The real number `x` lies in the interval. -/
def Has (X : Iv) (x : ℝ) : Prop := (X.lo:ℝ) ≤ x ∧ x ≤ (X.hi:ℝ)

def pt (q : ℚ) : Iv := ⟨q, q⟩

def add (X Y : Iv) : Iv := ⟨X.lo+Y.lo, X.hi+Y.hi⟩

def sub (X Y : Iv) : Iv := ⟨X.lo-Y.hi, X.hi-Y.lo⟩

def mul (X Y : Iv) : Iv :=
  ⟨min (min (X.lo*Y.lo) (X.lo*Y.hi)) (min (X.hi*Y.lo) (X.hi*Y.hi)),
    max (max (X.lo*Y.lo) (X.lo*Y.hi)) (max (X.hi*Y.lo) (X.hi*Y.hi))⟩

/-- The reciprocal of an interval of positive numbers; `none` if the lower end is not positive. -/
def inv? (X : Iv) : Option Iv := if 0 < X.lo then some ⟨X.hi⁻¹, X.lo⁻¹⟩ else none

def npow (X : Iv) : ℕ → Iv
  | 0 => pt 1
  | n+1 => mul (npow X n) X

/-- Intersection with `[lo, hi]` of a value that is clamped there. -/
def clamp (lo hi : ℚ) (X : Iv) : Iv := ⟨max lo (min hi X.lo), max lo (min hi X.hi)⟩

/-- A lower square root by bisection on binary digits. -/
def sqrtDigits : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k+1, n, r => if (r+2^k)*(r+2^k) ≤ n then sqrtDigits k n (r+2^k) else sqrtDigits k n r

/-- A candidate for the square root with `p` binary digits after the point. -/
def sqrtCand (p : ℕ) (q : ℚ) : ℚ := (sqrtDigits (p+8) ⌊q*4^p⌋₊ 0 : ℚ)/2^p

/-- Enclosure of the square root. The candidates are tested by squaring, so nothing about the digits has to be proved.
-/
def sqrt (p : ℕ) (X : Iv) : Iv :=
  ⟨if 0 ≤ sqrtCand p X.lo ∧ sqrtCand p X.lo^2 ≤ X.lo then sqrtCand p X.lo else 0,
    if 0 ≤ sqrtCand p X.hi+1/2^p ∧ X.hi ≤ (sqrtCand p X.hi+1/2^p)^2 then sqrtCand p X.hi+1/2^p else max X.hi 1⟩

theorem has_pt (q : ℚ) : (pt q).Has q := ⟨le_rfl, le_rfl⟩

theorem has_add {X Y : Iv} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X.add Y).Has (x+y) := by
  unfold Has add at *; push_cast; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem has_sub {X Y : Iv} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X.sub Y).Has (x-y) := by
  unfold Has sub at *; push_cast; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem has_mul {X Y : Iv} {x y : ℝ} (hx : X.Has x) (hy : Y.Has y) : (X.mul Y).Has (x*y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have key : ∀ m : ℝ, (m ≤ X.lo*Y.lo → m ≤ X.lo*Y.hi → m ≤ X.hi*Y.lo → m ≤ X.hi*Y.hi → m ≤ x*y) ∧
      ((X.lo:ℝ)*Y.lo ≤ m → (X.lo:ℝ)*Y.hi ≤ m → (X.hi:ℝ)*Y.lo ≤ m → (X.hi:ℝ)*Y.hi ≤ m → x*y ≤ m) := by
    intro m
    constructor
    · intro a b c d
      have e1 : m ≤ X.lo*y := by
        rcases le_total 0 (X.lo:ℝ) with h | h
        · exact a.trans (mul_le_mul_of_nonneg_left h3 h)
        · exact b.trans (mul_le_mul_of_nonpos_left h4 h)
      have e2 : m ≤ X.hi*y := by
        rcases le_total 0 (X.hi:ℝ) with h | h
        · exact c.trans (mul_le_mul_of_nonneg_left h3 h)
        · exact d.trans (mul_le_mul_of_nonpos_left h4 h)
      rcases le_total 0 y with h | h
      · exact e1.trans (mul_le_mul_of_nonneg_right h1 h)
      · exact e2.trans (mul_le_mul_of_nonpos_right h2 h)
    · intro a b c d
      have e1 : X.lo*y ≤ m := by
        rcases le_total 0 (X.lo:ℝ) with h | h
        · exact (mul_le_mul_of_nonneg_left h4 h).trans b
        · exact (mul_le_mul_of_nonpos_left h3 h).trans a
      have e2 : X.hi*y ≤ m := by
        rcases le_total 0 (X.hi:ℝ) with h | h
        · exact (mul_le_mul_of_nonneg_left h4 h).trans d
        · exact (mul_le_mul_of_nonpos_left h3 h).trans c
      rcases le_total 0 y with h | h
      · exact (mul_le_mul_of_nonneg_right h2 h).trans e2
      · exact (mul_le_mul_of_nonpos_right h1 h).trans e1
  unfold Has mul
  push_cast
  exact ⟨(key _).1 ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)),
    (key _).2 ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem has_inv {X Y : Iv} {x : ℝ} (h : X.inv? = some Y) (hx : X.Has x) : 0 < x ∧ Y.Has x⁻¹ := by
  unfold inv? at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  have h0' : (0:ℝ) < X.lo := by exact_mod_cast h0
  have hx0 : 0 < x := h0'.trans_le hx.1
  refine ⟨hx0, ?_⟩
  unfold Has; push_cast
  exact ⟨inv_anti₀ hx0 hx.2, inv_anti₀ h0' hx.1⟩

theorem has_npow {X : Iv} {x : ℝ} (hx : X.Has x) (n : ℕ) : (X.npow n).Has (x^n) := by
  induction n with
  | zero => simpa [npow] using has_pt 1
  | succ n ih => rw [pow_succ]; exact has_mul ih hx

theorem has_clamp {X : Iv} {x : ℝ} (lo hi : ℚ) (hx : X.Has x) : (X.clamp lo hi).Has (max (lo:ℝ) (min (hi:ℝ) x)) := by
  unfold Has clamp; push_cast
  exact ⟨max_le_max le_rfl (min_le_min le_rfl hx.1), max_le_max le_rfl (min_le_min le_rfl hx.2)⟩

theorem has_sqrt {X : Iv} {x : ℝ} (p : ℕ) (hx : X.Has x) : (X.sqrt p).Has (Real.sqrt x) := by
  unfold Has sqrt
  constructor
  · simp only
    split_ifs with h
    · have h1 : (0:ℝ) ≤ sqrtCand p X.lo := by exact_mod_cast h.1
      have h2 : (sqrtCand p X.lo:ℝ)^2 ≤ X.lo := by exact_mod_cast h.2
      exact Real.le_sqrt_of_sq_le (h2.trans hx.1)
    · push_cast; exact Real.sqrt_nonneg _
  · simp only
    split_ifs with h
    · have h1 : (0:ℝ) ≤ ((sqrtCand p X.hi+1/2^p : ℚ):ℝ) := by exact_mod_cast h.1
      have h2 : (X.hi:ℝ) ≤ ((sqrtCand p X.hi+1/2^p : ℚ):ℝ)^2 := by exact_mod_cast h.2
      exact Real.sqrt_le_iff.2 ⟨h1, hx.2.trans h2⟩
    · push_cast
      have h1 : (1:ℝ) ≤ max (X.hi:ℝ) 1 := le_max_right _ _
      refine Real.sqrt_le_iff.2 ⟨by linarith, hx.2.trans ?_⟩
      have h2 : (X.hi:ℝ) ≤ max (X.hi:ℝ) 1 := le_max_left _ _
      nlinarith

end Iv

/-- A finite sum of optional intervals. -/
def sumIv : (K : ℕ) → (Fin K → Option Iv) → Option Iv
  | 0, _ => some (Iv.pt 0)
  | K+1, f => (f 0).bind fun X => (sumIv K fun i => f i.succ).bind fun Y => some (X.add Y)

theorem has_sumIv : ∀ (K : ℕ) (f : Fin K → Option Iv) (g : Fin K → ℝ) (X : Iv),
    sumIv K f = some X → (∀ i Y, f i = some Y → Y.Has (g i)) → X.Has (∑ i, g i)
  | 0, f, g, X, h, _ => by
    obtain rfl := Option.some.inj h
    simpa using Iv.has_pt 0
  | K+1, f, g, X, h, hf => by
    simp only [sumIv, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, B, hB, hX⟩ := h
    obtain rfl := Option.some.inj hX
    rw [Fin.sum_univ_succ]
    exact Iv.has_add (hf 0 A hA) (has_sumIv K _ _ B hB fun i Y hY => hf i.succ Y hY)

end Interval

section Root

/-- `FI` encloses `F`: whenever it returns an interval for `Z`, that interval contains `F z` for every `z` in `Z`. -/
def Encloses (FI : Iv → Option Iv) (F : ℝ → ℝ) : Prop :=
  ∀ Z Y, FI Z = some Y → ∀ z, Z.Has z → Y.Has (F z)

/-- The enclosure of the value exists and is strictly positive. -/
def posOn (FI : Iv → Option Iv) (Z : Iv) : Bool := match FI Z with
  | some Y => decide (0 < Y.lo)
  | none => false

/-- The enclosure of the value exists and is strictly negative. -/
def negOn (FI : Iv → Option Iv) (Z : Iv) : Bool := match FI Z with
  | some Y => decide (Y.hi < 0)
  | none => false

/-- The cells join `x` to `1` in order, each starting where the one before ended, and the function is certified positive
on each. -/
def tailCheck (FI : Iv → Option Iv) : ℚ → List Iv → Bool
  | x, [] => decide (x = 1)
  | x, Z :: L => decide (Z.lo = x) && decide (Z.lo ≤ Z.hi) && posOn FI Z && tailCheck FI Z.hi L

/-- **The root checker.** Negative at the left end of the bracket, positive on a chain of cells from its right end to
1. -/
def rootCheck (FI : Iv → Option Iv) (l u : ℚ) (cells : List Iv) : Bool :=
  decide (l < u) && decide (u < 1) && negOn FI (Iv.pt l) && tailCheck FI u cells

theorem posOn_sound {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) {Z : Iv} (h : posOn FI Z = true) {z : ℝ}
    (hz : Z.Has z) : 0 < F z := by
  unfold posOn at h
  split at h
  · next Y hY =>
    have h0 : (0:ℝ) < Y.lo := by exact_mod_cast of_decide_eq_true h
    exact h0.trans_le (hF Z Y hY z hz).1
  · exact absurd h (by simp)

theorem negOn_sound {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) {Z : Iv} (h : negOn FI Z = true) {z : ℝ}
    (hz : Z.Has z) : F z < 0 := by
  unfold negOn at h
  split at h
  · next Y hY =>
    have h0 : (Y.hi:ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
    exact (hF Z Y hY z hz).2.trans_lt h0
  · exact absurd h (by simp)

/-- The chain of cells leaves no point out: the function is positive on the whole of `[x, 1]`. -/
theorem tailCheck_sound {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) :
    ∀ (cells : List Iv) (x : ℚ), x < 1 → tailCheck FI x cells = true → ∀ z : ℝ, (x:ℝ) ≤ z → z ≤ 1 → 0 < F z
  | [], x, hx, h, z, _, _ => by
    simp only [tailCheck, decide_eq_true_eq] at h; exact absurd h hx.ne
  | Z :: L, x, hx, h, z, hz, hz1 => by
    simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases le_or_gt z (Z.hi:ℝ) with hc | hc
    · exact posOn_sound hF h3 ⟨by rw [h1]; exact hz, hc⟩
    · exact tailCheck_sound hF L Z.hi (by exact_mod_cast hc.trans_le hz1) h4 z hc.le hz1

/-- **The largest root.** If the checker accepts, then on every set `A` of admissible points that contains `[l, 1]` and
does not go above `1` the function has a largest root, and that root lies strictly inside the bracket. -/
theorem rootCheck_sound {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) {l u : ℚ} {cells : List Iv}
    (h : rootCheck FI l u cells = true) (hc : ContinuousOn F (Icc (l:ℝ) 1)) {A : Set ℝ}
    (hA : Icc (l:ℝ) 1 ⊆ A) (hA1 : ∀ z ∈ A, z ≤ 1) :
    ∃ D, IsGreatest {z | z ∈ A ∧ F z = 0} D ∧ (l:ℝ) < D ∧ D < u := by
  unfold rootCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlu, hu1⟩, hl⟩, ht⟩ := h
  have hlu' : (l:ℝ) < u := by exact_mod_cast hlu
  have hu1' : (u:ℝ) < 1 := by exact_mod_cast hu1
  have hneg : F l < 0 := negOn_sound hF hl (Iv.has_pt l)
  have hpos := tailCheck_sound hF cells u hu1 ht
  have hcu : ContinuousOn F (Icc (l:ℝ) u) := hc.mono (Icc_subset_Icc_right hu1'.le)
  have hcpt : IsCompact {z | z ∈ Icc (l:ℝ) u ∧ F z = 0} := by
    have : {z | z ∈ Icc (l:ℝ) u ∧ F z = 0} = Icc (l:ℝ) u ∩ F ⁻¹' {0} := rfl
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (hcu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hlu'.le hcu ⟨hneg.le, (hpos u le_rfl hu1'.le).le⟩
  obtain ⟨D, hD⟩ := hcpt.exists_isGreatest ⟨x, hx, hx0⟩
  have hDl : (l:ℝ) ≠ D := by rintro he; rw [he] at hneg; linarith [hD.1.2]
  have hDu : D ≠ u := by rintro he; have := hpos u le_rfl hu1'.le; rw [← he, hD.1.2] at this; exact lt_irrefl _ this
  refine ⟨D, ⟨⟨hA ⟨hD.1.1.1, hD.1.1.2.trans hu1'.le⟩, hD.1.2⟩, ?_⟩, lt_of_le_of_ne hD.1.1.1 hDl,
    lt_of_le_of_ne hD.1.1.2 hDu⟩
  rintro z ⟨hzA, hz0⟩
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt z (u:ℝ) with hzu | hzu
  · exact absurd (hD.2 ⟨⟨hD.1.1.1.trans hlt.le, hzu⟩, hz0⟩) (not_le.2 hlt)
  · have := hpos z hzu.le (hA1 z hzA); rw [hz0] at this; exact lt_irrefl _ this

/-- **An enclosure of a smaller root is rejected**, whatever cells are offered: if the function vanishes at some point
of `[u, 1]`, no certificate for the bracket `[l, u]` is accepted. -/
theorem smaller_root_rejected {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) {l u : ℚ} {z : ℝ}
    (hz : (u:ℝ) ≤ z) (hz1 : z ≤ 1) (h0 : F z = 0) (cells : List Iv) : rootCheck FI l u cells = false := by
  rw [Bool.eq_false_iff]
  intro h
  unfold rootCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := tailCheck_sound hF cells u h.1.1.2 h.2 z hz hz1
  rw [h0] at this; exact lt_irrefl _ this

/-- **A gap is rejected**: if the first cell does not start at `x`, or a cell does not start where the previous one
ended, the chain is not accepted. -/
theorem gap_rejected (FI : Iv → Option Iv) (x : ℚ) (Z : Iv) (L : List Iv) (h : Z.lo ≠ x) :
    tailCheck FI x (Z :: L) = false := by
  simp [tailCheck, h]

end Root

section Dealer

/-- Enclosures of the dealer primitives and of the cut: `a` is the carry share, `t = 2Aσ_Fσ_ξ`, `c = 2Aσ_F²`. The last
field is the number of binary digits used for square roots; it does not affect correctness. -/
structure Box where
  a : Iv
  t : Iv
  c : Iv
  θ : Iv
  p : ℕ

/-- The real parameters lie in the box. -/
structure Box.Has (P : Box) (a t c θ : ℝ) : Prop where
  ha : P.a.Has a
  ht : P.t.Has t
  hc : P.c.Has c
  hθ : P.θ.Has θ

/-- Enclosure of the low-impact root `κ₋(z)` (`dealerImpact`). -/
def impactIv (P : Box) (Z : Iv) : Option Iv :=
  let U := Z.sub P.a
  (U.add (((U.mul U).sub (P.t.mul P.t)).sqrt P.p)).inv?.bind fun I => some (Z.mul (P.c.mul I))

theorem has_impact {P : Box} {a t c θ : ℝ} (hP : P.Has a t c θ) : Encloses (impactIv P) (dealerImpact a t c) := by
  intro Z Y h z hz
  simp only [impactIv, Option.bind_eq_some_iff] at h
  obtain ⟨I, hI, hY⟩ := h
  obtain rfl := Option.some.inj hY
  have hU := Iv.has_sub hz hP.ha
  have hS := Iv.has_sqrt P.p (Iv.has_sub (Iv.has_mul hU hU) (Iv.has_mul hP.ht hP.ht))
  have hD := (Iv.has_inv hI (Iv.has_add hU hS)).2
  unfold dealerImpact dealerDen
  rw [pow_two, pow_two, div_eq_mul_inv]
  exact Iv.has_mul hz (Iv.has_mul hP.hc hD)

/-- Enclosure of `F(z) = z - 1 + θ κ₋(z) S(z)` from an enclosure of the transform `S`. -/
def eqIv (P : Box) (SI : Iv → Option Iv) (Z : Iv) : Option Iv :=
  (impactIv P Z).bind fun K => (SI Z).bind fun S => some ((Z.sub (Iv.pt 1)).add ((P.θ.mul K).mul S))

theorem has_eq {P : Box} {a t c θ : ℝ} (hP : P.Has a t c θ) {SI : Iv → Option Iv} {S : ℝ → ℝ} (hS : Encloses SI S) :
    Encloses (eqIv P SI) (fun z => z-1+θ*dealerImpact a t c z*S z) := by
  intro Z Y h z hz
  simp only [eqIv, Option.bind_eq_some_iff] at h
  obtain ⟨K, hK, T, hT, hY⟩ := h
  obtain rfl := Option.some.inj hY
  have h1 := Iv.has_sub hz (Iv.has_pt 1)
  push_cast at h1
  exact Iv.has_add h1 (Iv.has_mul (Iv.has_mul hP.hθ (has_impact hP Z K hK z hz)) (hS Z T hT z hz))

/-- The claimed enclosure `B` of the budget after the cut, `1 - (1 - a/D) S(1)/S(D)`, for every root in the bracket; the
transform must be certified positive at `1` and on the bracket. -/
def budgetCheck (P : Box) (SI : Iv → Option Iv) (l u : ℚ) (B : Iv) : Bool :=
  match SI (Iv.pt 1), SI ⟨l, u⟩, Iv.inv? ⟨l, u⟩ with
  | some S1, some SD, some I => decide (0 < S1.lo) && match SD.inv? with
    | some J =>
      let V := (Iv.pt 1).sub (((Iv.pt 1).sub (P.a.mul I)).mul (S1.mul J))
      decide (B.lo ≤ V.lo) && decide (V.hi ≤ B.hi)
    | none => false
  | _, _, _ => false

theorem budgetCheck_sound {P : Box} {a t c θ : ℝ} (hP : P.Has a t c θ) {SI : Iv → Option Iv} {S : ℝ → ℝ}
    (hS : Encloses SI S) {l u : ℚ} {B : Iv} (h : budgetCheck P SI l u B = true) {D : ℝ} (hl : (l:ℝ) ≤ D)
    (hu : D ≤ (u:ℝ)) : 0 < S 1 ∧ 0 < S D ∧ B.Has (priceCutBudget a D (S 1) (S D)) := by
  unfold budgetCheck at h
  split at h
  · next S1 SD I h1 h2 h3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · next J hJ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hD : (⟨l, u⟩ : Iv).Has D := ⟨hl, hu⟩
      have e1 := hS _ _ h1 1 (by simpa using Iv.has_pt 1)
      have e2 := Iv.has_inv hJ (hS _ _ h2 D hD)
      have e3 := (Iv.has_inv h3 hD).2
      have one : (Iv.pt 1).Has 1 := by simpa using Iv.has_pt 1
      have e4 := Iv.has_sub one (Iv.has_mul (Iv.has_sub one (Iv.has_mul hP.ha e3)) (Iv.has_mul e1 e2.2))
      rw [← div_eq_mul_inv, ← div_eq_mul_inv] at e4
      have h0' : (0:ℝ) < S1.lo := by exact_mod_cast h0
      refine ⟨h0'.trans_le e1.1, e2.1, ?_⟩
      have b1 : (B.lo:ℝ) ≤ _ := Rat.cast_le.2 h.1
      have b2 : _ ≤ (B.hi:ℝ) := Rat.cast_le.2 h.2
      exact ⟨b1.trans e4.1, e4.2.trans b2⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The bracket starts strictly inside the domain where the discriminant is positive. -/
def domainCheck (P : Box) (l : ℚ) : Bool :=
  decide (0 ≤ P.a.lo) && decide (0 < P.t.lo) && decide (P.a.hi+P.t.hi < l)

theorem domainCheck_sound {P : Box} {a t c θ : ℝ} (hP : P.Has a t c θ) {l : ℚ} (h : domainCheck P l = true) :
    0 ≤ a ∧ 0 < t ∧ a+t < l := by
  unfold domainCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0:ℝ) ≤ P.a.lo := by exact_mod_cast h.1.1
  have h2 : (0:ℝ) < P.t.lo := by exact_mod_cast h.1.2
  have h3 : (P.a.hi:ℝ)+P.t.hi < l := by exact_mod_cast h.2
  exact ⟨h1.trans hP.ha.1, h2.trans_le hP.ht.1, by linarith [hP.ha.2, hP.ht.2]⟩

/-- The rationalized form of the low-impact root is the printed one:
`κ₋(D) = D {(D - a) - [(D - a)² - 4A²σ_F²σ_ξ²]^{1/2}}/(2Aσ_ξ²)`. -/
theorem printed_impact (a A sF sX D : ℝ) (hA : 0 < A) (hF : 0 < sF) (hX : 0 < sX) (hD : a+2*A*sF*sX ≤ D) :
    D*((D-a)-Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2))/(2*A*sX^2) = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D := by
  have ht : 0 < 2*A*sF*sX := by positivity
  have hu : 2*A*sF*sX ≤ D-a := by linarith
  have h := dealer_impact_rationalization (D-a) _ ht hu
  rw [show 4*A^2*sF^2*sX^2 = (2*A*sF*sX)^2 by ring, h]
  have hp : 0 < (D-a)+Real.sqrt ((D-a)^2-(2*A*sF*sX)^2) :=
    add_pos_of_pos_of_nonneg (ht.trans_le hu) (Real.sqrt_nonneg _)
  unfold dealerImpact dealerDen
  field_simp

end Dealer

section Population

/-- Enclosure of the Stieltjes transform `S_M(z) = Σ w_i/(z - r_i)`; `none` unless every `z - r_i` is positive. -/
def stieltjesIv {K : ℕ} (W R : Fin K → Iv) (Z : Iv) : Option Iv :=
  sumIv K fun i => (Z.sub (R i)).inv?.bind fun I => some ((W i).mul I)

theorem has_stieltjes {K : ℕ} {W R : Fin K → Iv} {w r : Fin K → ℝ} (hw : ∀ i, (W i).Has (w i))
    (hr : ∀ i, (R i).Has (r i)) : Encloses (stieltjesIv W R) (finiteStieltjes Finset.univ w r) := by
  intro Z Y h z hz
  refine has_sumIv K _ _ Y h fun i X hX => ?_
  simp only [Option.bind_eq_some_iff] at hX
  obtain ⟨I, hI, hY⟩ := hX
  obtain rfl := Option.some.inj hY
  rw [div_eq_mul_inv]
  exact Iv.has_mul (hw i) (Iv.has_inv hI (Iv.has_sub hz (hr i))).2

/-- The admissible points of the dealer equation, `(max(a + t, max_i r_i), 1]`. -/
def dealerDomain {K : ℕ} (a t : ℝ) (r : Fin K → ℝ) : Set ℝ := {z | a+t < z ∧ (∀ i, r i < z) ∧ z ≤ 1}

/-- The checker for a population in a box: domain, root bracket with the tail above it, and the budget. -/
def popCheck {K : ℕ} (P : Box) (W R : Fin K → Iv) (l u : ℚ) (cells : List Iv) (B : Iv) : Bool :=
  domainCheck P l && decide (∀ i, (R i).hi < l) && rootCheck (eqIv P (stieltjesIv W R)) l u cells &&
    budgetCheck P (stieltjesIv W R) l u B

/-- **Root stage, population equation.** If the checker accepts, then for every choice of the parameters in the box
the equation `F(z; θ) = 0` of Main Theorem 7.3 has a largest root `D` on the admissible set `(max(D_min, max_i r_i),
1]`, the root lies strictly inside the bracket, and the budget of Theorem 7.3(i) at `D` lies in `B`. -/
theorem popCheck_sound {K : ℕ} {P : Box} {W R : Fin K → Iv} {l u : ℚ} {cells : List Iv} {B : Iv}
    (h : popCheck P W R l u cells B = true) {a t c θ : ℝ} {w r : Fin K → ℝ} (hP : P.Has a t c θ)
    (hw : ∀ i, (W i).Has (w i)) (hr : ∀ i, (R i).Has (r i)) :
    ∃ D, IsGreatest {z | z ∈ dealerDomain a t r ∧
        z-1+θ*dealerImpact a t c z*finiteStieltjes Finset.univ w r z = 0} D ∧ (l:ℝ) < D ∧ D < u ∧
      B.Has (priceCutBudget a D (finiteStieltjes Finset.univ w r 1) (finiteStieltjes Finset.univ w r D)) := by
  unfold popCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨ha, ht, hl⟩ := domainCheck_sound hP h1
  have hrl : ∀ i, r i < l := fun i => (hr i).2.trans_lt (by exact_mod_cast h2 i)
  have hS := has_stieltjes hw hr
  have hc : ContinuousOn (fun z => z-1+θ*dealerImpact a t c z*finiteStieltjes Finset.univ w r z) (Icc (l:ℝ) 1) := by
    have hk := Paper1Revision83.dealerImpact_continuousOn a t c l 1 ha ht hl le_rfl
    have hs : ContinuousOn (finiteStieltjes Finset.univ w r) (Icc (l:ℝ) 1) := by
      unfold finiteStieltjes
      refine continuousOn_finsetSum _ fun i _ => continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
      intro z hz; have := hrl i; have := hz.1; intro h; linarith
    exact (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul hk).mul hs)
  obtain ⟨D, hD, hlD, hDu⟩ := rootCheck_sound (has_eq hP hS) h3 hc (A := dealerDomain a t r)
    (fun z hz => ⟨hl.trans_le hz.1, fun i => (hrl i).trans_le hz.1, hz.2⟩) (fun z hz => hz.2.2)
  exact ⟨D, hD, hlD, hDu, (budgetCheck_sound hP hS h4 hlD.le hDu.le).2.2⟩

/-- **A smaller root is rejected (population equation).** If for one parameter of the box some root of the equation lies
in `[u, 1]`, every certificate with the bracket `[l, u]` is rejected. -/
theorem popCheck_rejects {K : ℕ} {P : Box} {W R : Fin K → Iv} {a t c θ : ℝ} {w r : Fin K → ℝ} (hP : P.Has a t c θ)
    (hw : ∀ i, (W i).Has (w i)) (hr : ∀ i, (R i).Has (r i)) {u : ℚ} {z : ℝ} (hz : (u:ℝ) ≤ z) (hz1 : z ≤ 1)
    (h0 : z-1+θ*dealerImpact a t c z*finiteStieltjes Finset.univ w r z = 0) (l : ℚ) (cells : List Iv) (B : Iv) :
    popCheck P W R l u cells B = false := by
  unfold popCheck
  rw [smaller_root_rejected (has_eq hP (has_stieltjes hw hr)) hz hz1 h0 cells]
  simp

end Population

section Fitted

/-- Enclosure of the truncated autoregressive transform `Σ φ_j z^{-(j+1)}`. -/
def fitTransformIv {l : ℕ} (Φ : Fin l → Iv) (Z : Iv) : Option Iv :=
  sumIv l fun j => (Z.npow (j.val+1)).inv?.bind fun I => some ((Φ j).mul I)

theorem has_fitTransform {l : ℕ} {Φ : Fin l → Iv} {tap : EuclideanSpace ℝ (Fin l)} (hΦ : ∀ j, (Φ j).Has (tap j)) :
    Encloses (fitTransformIv Φ) (fittedARTransform tap) := by
  intro Z Y h z hz
  refine has_sumIv l _ _ Y h fun j X hX => ?_
  simp only [Option.bind_eq_some_iff] at hX
  obtain ⟨I, hI, hY⟩ := hX
  obtain rfl := Option.some.inj hY
  exact Iv.has_mul (hΦ j) (Iv.has_inv hI (Iv.has_npow hz _)).2

/-- The pre-cut root of the estimator: `1 + a - φ₀` projected on `[floor, 1]`. -/
def fitRootIv (P : Box) (floor : ℚ) (V : Iv) : Iv := (((Iv.pt 1).add P.a).sub V).clamp floor 1

/-- Enclosure of the plug-in Stieltjes transform of Theorem 7.3(iv) (`reconstructedStieltjes`). -/
def fitStieltjesIv {l : ℕ} (P : Box) (floor : ℚ) (hl : 0 < l) (Φ : Fin l → Iv) (Z : Iv) : Option Iv :=
  let V := Φ ⟨0, hl⟩
  let D := fitRootIv P floor V
  D.inv?.bind fun DI => (impactIv P D).bind fun K => (((K.mul DI).mul (D.sub P.a)).inv?).bind fun N =>
    Z.inv?.bind fun ZI => (fitTransformIv Φ Z).bind fun T =>
      some (((V.sub (P.a.mul DI)).add ((D.sub Z).mul (T.sub ((P.a.mul DI).mul ZI)))).mul N)

theorem has_fitStieltjes {l : ℕ} {P : Box} {a t c θ : ℝ} (hP : P.Has a t c θ) (floor : ℚ) (hl : 0 < l)
    {Φ : Fin l → Iv} {tap : EuclideanSpace ℝ (Fin l)} (hΦ : ∀ j, (Φ j).Has (tap j)) :
    Encloses (fitStieltjesIv P floor hl Φ) (fun z => reconstructedStieltjes a (dealerImpact a t c) (tap ⟨0, hl⟩)
      (fittedDealerRoot a floor 1 (tap ⟨0, hl⟩)) (fittedARTransform tap z) z) := by
  intro Z Y h z hz
  simp only [fitStieltjesIv, Option.bind_eq_some_iff] at h
  obtain ⟨DI, h1, K, h2, N, h3, ZI, h4, T, h5, hY⟩ := h
  obtain rfl := Option.some.inj hY
  have one : (Iv.pt 1).Has 1 := by simpa using Iv.has_pt 1
  have hV := hΦ ⟨0, hl⟩
  have hD : (fitRootIv P floor (Φ ⟨0, hl⟩)).Has (fittedDealerRoot a floor 1 (tap ⟨0, hl⟩)) := by
    have := Iv.has_clamp floor 1 (Iv.has_sub (Iv.has_add one hP.ha) hV)
    unfold fittedDealerRoot fitRootIv
    simpa using this
  have e1 := (Iv.has_inv h1 hD).2
  have e2 := has_impact hP _ _ h2 _ hD
  have e3 := (Iv.has_inv h3 (Iv.has_mul (Iv.has_mul e2 e1) (Iv.has_sub hD hP.ha))).2
  have e4 := (Iv.has_inv h4 hz).2
  have e5 := has_fitTransform hΦ Z T h5 z hz
  have e6 := Iv.has_mul hP.ha e1
  unfold reconstructedStieltjes
  simp only [div_eq_mul_inv]
  exact Iv.has_mul (Iv.has_add (Iv.has_sub hV e6) (Iv.has_mul (Iv.has_sub hD hz) (Iv.has_sub e5 (Iv.has_mul e6 e4)))) e3

/-- The checker for the estimator: fitted coefficients in a box, search interval `[floor, 1]`. -/
def fitCheck {l : ℕ} (P : Box) (floor : ℚ) (hl : 0 < l) (Φ : Fin l → Iv) (lo u : ℚ) (cells : List Iv) (B : Iv) : Bool :=
  decide (0 < P.θ.lo) && decide (floor ≤ lo) && domainCheck P lo &&
    rootCheck (eqIv P (fitStieltjesIv P floor hl Φ)) lo u cells && budgetCheck P (fitStieltjesIv P floor hl Φ) lo u B

/-- **Root stage, estimator.** If the checker accepts, then for all coefficients and primitives in the boxes the
estimator of Main Theorem 7.3(iv) (`priceCutFromFit`: largest root of the plug-in equation on `[floor, 1]`, then the
budget formula) does not abstain, and the value it returns lies in `B`. -/
theorem fitCheck_sound {l : ℕ} {P : Box} {floor : ℚ} {hl : 0 < l} {Φ : Fin l → Iv} {lo u : ℚ} {cells : List Iv}
    {B : Iv} (h : fitCheck P floor hl Φ lo u cells B = true) {a t c θ : ℝ} (hP : P.Has a t c θ)
    {tap : EuclideanSpace ℝ (Fin l)} (hΦ : ∀ j, (Φ j).Has (tap j)) :
    ∃ b, priceCutFromFit hl tap a θ floor (dealerImpact a t c) = some b ∧ B.Has b := by
  unfold fitCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, hfl⟩, h1⟩, h3⟩, h4⟩ := h
  obtain ⟨ha, ht, hlo⟩ := domainCheck_sound hP h1
  have hθ : 0 < θ := lt_of_lt_of_le (by exact_mod_cast h0) hP.hθ.1
  have hfl' : (floor:ℝ) ≤ lo := by exact_mod_cast hfl
  have hlo0 : (0:ℝ) < lo := by linarith
  have hS := has_fitStieltjes hP floor hl hΦ
  set S : ℝ → ℝ := fun z => reconstructedStieltjes a (dealerImpact a t c) (tap ⟨0, hl⟩)
      (fittedDealerRoot a floor 1 (tap ⟨0, hl⟩)) (fittedARTransform tap z) z with hSdef
  have hc : ContinuousOn (fun z => z-1+θ*dealerImpact a t c z*S z) (Icc (lo:ℝ) 1) := by
    have hk := Paper1Revision83.dealerImpact_continuousOn a t c lo 1 ha ht hlo le_rfl
    have hw : ContinuousOn (fittedARTransform tap) (Icc (lo:ℝ) 1) := by
      unfold fittedARTransform
      refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((continuousOn_id.pow _).inv₀ ?_)
      intro z hz; exact pow_ne_zero _ (hlo0.trans_le hz.1).ne'
    have hs := Paper1Revision83.reconstructed_continuousOn a (dealerImpact a t c) (tap ⟨0, hl⟩)
      (fittedDealerRoot a floor 1 (tap ⟨0, hl⟩)) lo 1 (fittedARTransform tap) hlo0 hw
    exact (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul hk).mul hs)
  obtain ⟨D, hD, hlD, hDu⟩ := rootCheck_sound (has_eq hP hS) h3 hc (A := Icc (floor:ℝ) 1)
    (Icc_subset_Icc_left hfl') (fun z hz => hz.2)
  obtain ⟨hS1, hSD, hB⟩ := budgetCheck_sound hP hS h4 hlD.le hDu.le
  refine ⟨_, ?_, hB⟩
  have hsel : selectPrincipalRoot (fun z => z-1+θ*dealerImpact a t c z*S z) floor 1 = some D := by
    classical
    have hne : {x ∈ Icc (floor:ℝ) 1 | x-1+θ*dealerImpact a t c x*S x = 0}.Nonempty := ⟨D, hD.1⟩
    unfold selectPrincipalRoot
    simp only
    rw [ite_eq_left hne]
    exact congrArg some hD.csSup_eq
  unfold priceCutFromFit
  simp only
  rw [ite_eq_right hθ.ne']
  change (selectPrincipalRoot (fun z => z-1+θ*dealerImpact a t c z*S z) floor 1).bind _ = _
  rw [hsel]
  simp only [Option.bind_some]
  exact ite_eq_left ⟨hS1, hSD⟩

/-- **A smaller root of the plug-in equation is rejected**, whatever cells are offered. -/
theorem fitCheck_rejects {l : ℕ} {P : Box} {floor : ℚ} (hl : 0 < l) {Φ : Fin l → Iv} {a t c θ : ℝ}
    (hP : P.Has a t c θ) {tap : EuclideanSpace ℝ (Fin l)} (hΦ : ∀ j, (Φ j).Has (tap j)) {u : ℚ} {z : ℝ}
    (hz : (u:ℝ) ≤ z) (hz1 : z ≤ 1)
    (h0 : z-1+θ*dealerImpact a t c z*reconstructedStieltjes a (dealerImpact a t c) (tap ⟨0, hl⟩)
      (fittedDealerRoot a floor 1 (tap ⟨0, hl⟩)) (fittedARTransform tap z) z = 0)
    (lo : ℚ) (cells : List Iv) (B : Iv) : fitCheck P floor hl Φ lo u cells B = false := by
  unfold fitCheck
  rw [smaller_root_rejected (has_eq hP (has_fitStieltjes hP floor hl hΦ)) hz hz1 h0 cells]
  simp

end Fitted

end Paper1Revision96C
