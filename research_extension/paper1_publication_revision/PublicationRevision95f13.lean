import PublicationRevision36
import PublicationRevision95f5
import PublicationRevision95f2

/-!
# Paper 1, Revision 95f13: the exponents `γ` and `h` of Main Section 7.5 and Online Supplement Section S-sec:exactrate

`h(z)` is `Paper1Revision35.hSlit b z`, the elliptic formula of the supplement.

* Part 1: `arctan` by its Taylor polynomial and two half-angle steps.
* Part 2: `(1 - y)^(-1/2)` by its Taylor polynomial, and the integrals of even powers of the sine.
* Part 3: `hSlit` as a quotient of two integrals without singularities, and its enclosure.
* Part 4: the printed pairs `(γ, h)`.
-/

namespace Paper1Revision95F

open Set MeasureTheory Paper1Revision35 Paper1Revision36 Paper1Revision87

/-! ## Part 1: the arctangent -/

theorem arctan_taylor (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.arctan t - t * ∑ n ∈ Finset.range N, 1 / ((2 * n + 1 : ℕ) : ℝ) * (-(t * t)) ^ n| ≤ t * (t * t) ^ N := by
  have hc : Continuous fun x : ℝ => 1 / (1 + x ^ 2) := by
    refine continuous_const.div (by fun_prop) fun x => ?_
    positivity
  have hs : ∫ x in (0 : ℝ)..t, ∑ n ∈ Finset.range N, (-(x ^ 2)) ^ n =
      t * ∑ n ∈ Finset.range N, 1 / ((2 * n + 1 : ℕ) : ℝ) * (-(t * t)) ^ n := by
    rw [intervalIntegral.integral_finsetSum fun n _ =>
      (by fun_prop : Continuous fun x : ℝ => (-(x ^ 2)) ^ n).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (fun x : ℝ => (-(x ^ 2)) ^ n) = fun x : ℝ => (-1 : ℝ) ^ n * x ^ (2 * n) := by
      funext x
      rw [neg_pow, pow_mul]
    rw [e, intervalIntegral.integral_const_mul, integral_pow, neg_pow (t * t), ← sq, ← pow_mul]
    push_cast
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [pow_succ]
    field_simp
  have ha : Real.arctan t = ∫ x in (0 : ℝ)..t, 1 / (1 + x ^ 2) := by
    rw [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
  have hc2 : Continuous fun x : ℝ => ∑ n ∈ Finset.range N, (-(x ^ 2)) ^ n := by fun_prop
  rw [ha, ← hs, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := (t * t) ^ N)
    (f := fun x : ℝ => 1 / (1 + x ^ 2) - ∑ n ∈ Finset.range N, (-(x ^ 2)) ^ n) fun x hx => by
      rw [uIoc_of_le ht] at hx
      have h1 : 0 < 1 + x ^ 2 := by positivity
      have g : ∑ n ∈ Finset.range N, (-(x ^ 2)) ^ n = (1 - (-(x ^ 2)) ^ N) / (1 + x ^ 2) := by
        rw [geom_sum_eq (by linarith [sq_nonneg x] : -(x ^ 2) ≠ 1) N]
        rw [div_eq_div_iff (by linarith) h1.ne']
        ring
      rw [g, ← sub_div, sub_sub_cancel, Real.norm_eq_abs, abs_div, abs_of_pos h1, abs_pow, abs_neg,
        abs_of_nonneg (sq_nonneg x), div_le_iff₀ h1]
      have k1 : (x ^ 2) ^ N ≤ (t * t) ^ N := pow_le_pow_left₀ (sq_nonneg x) (by nlinarith [hx.1, hx.2]) N
      have k2 : 0 ≤ (t * t) ^ N * x ^ 2 := by positivity
      nlinarith
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at b
  linarith

/-- Half-angle step. -/
theorem arctan_half {t : ℝ} (ht : 0 ≤ t) : Real.arctan t = 2 * Real.arctan (t / (1 + √(1 + t ^ 2))) := by
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  set s := √(1 + t ^ 2)
  have hd : 0 < 1 + s := by linarith
  have u1 : t / (1 + s) < 1 := by
    rw [div_lt_one hd]
    nlinarith
  have u0 : 0 ≤ t / (1 + s) := by positivity
  rw [Real.two_mul_arctan (by linarith) u1]
  congr 1
  have e : 1 - (t / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp
    linear_combination hs
  rw [e]
  field_simp

def Iv.atHalf (T : Iv) : Iv := div T (add (frac 1 1) (sqrt (add (frac 1 1) (pow T 2))))

/-- `arctan t` for `0 ≤ t` with two half-angle steps and `n` terms. -/
def Iv.arctan (n : ℕ) (T : Iv) : Iv :=
  let V := atHalf (atHalf T)
  let W := mul V V
  mul (frac (2 : ℕ) 1) (mul (frac (2 : ℕ) 1)
    (widen (mul V (horner (fun i => frac 1 (2 * i + 1)) (neg W) n 0)) (mul V (pow W n))))

theorem In.arctan {t : ℝ} {T : Iv} (h : In t T) (ht : 0 ≤ t) (n : ℕ) : In (Real.arctan t) (Iv.arctan n T) := by
  have half : ∀ {t : ℝ} {T : Iv}, In t T → In (t / (1 + √(1 + t ^ 2))) (Iv.atHalf T) := fun h =>
    h.div (In.one.add (In.one.add (h.pow 2)).sqrt)
  set u := t / (1 + √(1 + t ^ 2)) with hu
  have u0 : 0 ≤ u := by positivity
  set v := u / (1 + √(1 + u ^ 2)) with hv
  have v0 : 0 ≤ v := by positivity
  rw [arctan_half ht, ← hu, arctan_half u0, ← hv]
  have V := half (half h)
  refine (In.ofNat 2).mul ((In.ofNat 2).mul ?_)
  refine (V.mul (In.horner (c := fun i => 1 / ((2 * i + 1 : ℕ) : ℝ)) (fun i => In.fracInv _) (V.mul V).neg n 0)).widen
    (V.mul ((V.mul V).pow n)) ?_
  rw [horner_eq]
  refine le_trans (le_of_eq ?_) (arctan_taylor n v0)
  congr 3
  exact Finset.sum_congr rfl fun j _ => by rw [zero_add]

/-! ## Part 2: the integrand -/

/-- Taylor coefficients of `(1 - y)^(-1/2)`. -/
noncomputable def bc : ℕ → ℝ
  | 0 => 1
  | n + 1 => bc n * ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)

theorem bc_pos (n : ℕ) : 0 < bc n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => unfold bc; positivity

theorem bc_le_one (n : ℕ) : bc n ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    unfold bc
    rw [div_le_one (by positivity)]
    push_cast
    have := bc_pos n
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The polynomial `∑_{n < N} c_n y^n` is below `(1 - y)^(-1/2)` by at most `y^N / (1 - y)`. -/
theorem bc_sum (N : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ (√(1 - y))⁻¹ - ∑ n ∈ Finset.range N, bc n * y ^ n ∧
      (√(1 - y))⁻¹ - ∑ n ∈ Finset.range N, bc n * y ^ n ≤ y ^ N / (1 - y) := by
  set T : ℝ → ℝ := fun x => ∑ n ∈ Finset.range N, bc n * x ^ n with hT
  -- derivative of `T x * √(1 - x)`
  have dT : ∀ x, HasDerivAt T (∑ n ∈ Finset.range N, bc n * (n * x ^ (n - 1))) x := fun x =>
    HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul _
  have tel : ∀ x : ℝ, (∑ n ∈ Finset.range N, bc n * (n * x ^ (n - 1))) * (1 - x) - T x / 2 =
      -(N * bc N * x ^ (N - 1)) := by
    intro x
    simp only [hT]
    clear dT hT T
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, add_div, add_sub_add_comm, ih]
      have hb : ((N + 1 : ℕ) : ℝ) * bc (N + 1) = bc N * (N + 1 / 2) := by
        rw [bc]
        push_cast
        field_simp
      rw [hb, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp [bc]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        push_cast
        ring
  have dS : ∀ x ∈ Iio (1 : ℝ), HasDerivAt (fun x => √(1 - x)) (-1 / (2 * √(1 - x))) x := fun x hx =>
    ((hasDerivAt_id x).const_sub 1).sqrt (sub_pos.2 hx).ne'
  have dU : ∀ x ∈ Iio (1 : ℝ), HasDerivAt (fun x => T x * √(1 - x)) (-(N * bc N * x ^ (N - 1)) / √(1 - x)) x := by
    intro x hx
    have hp : 0 < √(1 - x) := Real.sqrt_pos.2 (sub_pos.2 hx)
    refine ((dT x).mul (dS x hx)).congr_deriv ?_
    rw [← tel x]
    have h2 : √(1 - x) * √(1 - x) = 1 - x := Real.mul_self_sqrt (sub_pos.2 hx).le
    field_simp
    rw [sq, h2]
    ring
  have hsy : 0 < √(1 - y) := Real.sqrt_pos.2 (sub_pos.2 hy.2)
  set q := (√(1 - y))⁻¹ with hq
  have q0 : 0 < q := inv_pos.2 hsy
  have sub1 : ∀ x ∈ Icc (0 : ℝ) y, x ∈ Iio (1 : ℝ) := fun x hx => hx.2.trans_lt hy.2
  have dP : ∀ x, HasDerivAt (fun x : ℝ => bc N * q * x ^ N) (bc N * q * (N * x ^ (N - 1))) x := fun x =>
    (hasDerivAt_pow N x).const_mul _
  have T0 : 0 < N → T 0 = 1 := by
    intro h
    simp only [hT]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h) fun n _ hn => by simp [hn]]
    simp [bc]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
    refine ⟨q0.le, ?_⟩
    rw [hq, inv_eq_one_div]
    refine one_div_le_one_div_of_le (sub_pos.2 hy.2) ?_
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hy.1, hy.2]
  have a1 : AntitoneOn (fun x => T x * √(1 - x)) (Icc 0 y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 y)
      (fun x hx => (dU x (sub1 x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (dU x (sub1 x (interior_subset hx))).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have := bc_pos N
    have h3 : 0 ≤ x := hx.1.le
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)
    rw [neg_nonpos]
    positivity
  have a2 : MonotoneOn (fun x => T x * √(1 - x) + bc N * q * x ^ N) (Icc 0 y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
      (fun x hx => ((dU x (sub1 x hx)).add (dP x)).continuousAt.continuousWithinAt)
      (fun x hx => ((dU x (sub1 x (interior_subset hx))).add (dP x)).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hb := bc_pos N
    have h3 : 0 ≤ x := hx.1.le
    have hp : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith [hx.2, hy.2])
    have h4 : (√(1 - x))⁻¹ ≤ q := inv_anti₀ hsy (Real.sqrt_le_sqrt (by linarith [hx.2]))
    have h5 : 0 ≤ (N : ℝ) * bc N * x ^ (N - 1) := by positivity
    have := mul_le_mul_of_nonneg_left h4 h5
    rw [neg_div, div_eq_mul_inv]
    linarith
  have m0 : (0 : ℝ) ∈ Icc 0 y := ⟨le_rfl, hy.1⟩
  have my : y ∈ Icc 0 y := ⟨hy.1, le_rfl⟩
  have b1 := a1 m0 my hy.1
  have b2 := a2 m0 my hy.1
  simp only [T0 hN, sub_zero, Real.sqrt_one, mul_one, zero_pow hN.ne', mul_zero, add_zero] at b1 b2
  have e1 : T y = T y * √(1 - y) * q := by rw [hq, mul_assoc, mul_inv_cancel₀ hsy.ne', mul_one]
  have e2 : q * q = 1 / (1 - y) := by
    rw [hq, ← mul_inv, Real.mul_self_sqrt (sub_pos.2 hy.2).le, one_div]
  constructor
  · have := mul_le_mul_of_nonneg_right b1 q0.le
    change 0 ≤ q - T y
    linarith
  · have k1 := mul_le_mul_of_nonneg_right b2 q0.le
    have k2 : bc N * q * y ^ N * q = bc N * (y ^ N / (1 - y)) := by
      rw [show bc N * q * y ^ N * q = bc N * y ^ N * (q * q) by ring, e2]
      ring
    have k3 : bc N * (y ^ N / (1 - y)) ≤ 1 * (y ^ N / (1 - y)) :=
      mul_le_mul_of_nonneg_right (bc_le_one N) (div_nonneg (pow_nonneg hy.1 _) (sub_pos.2 hy.2).le)
    change q - T y ≤ _
    linarith

/-- `I_n(φ) = ∫₀^φ sin^(2n)`. -/
noncomputable def sinInt (φ : ℝ) (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..φ, Real.sin x ^ (2 * n)

theorem sinInt_zero (φ : ℝ) : sinInt φ 0 = φ := by simp [sinInt]

theorem sinInt_succ (φ : ℝ) (n : ℕ) : sinInt φ (n + 1) =
    (((2 * n + 1 : ℕ) : ℝ) * sinInt φ n - Real.sin φ ^ (2 * n + 1) * Real.cos φ) / ((2 * n + 2 : ℕ) : ℝ) := by
  unfold sinInt
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_sin_pow]
  push_cast
  simp only [Real.sin_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  field_simp
  ring

/-- `∫₀^φ (1 - m sin²)^(-1/2)`. -/
noncomputable def ellInt (m φ : ℝ) : ℝ := ∫ x in (0 : ℝ)..φ, (√(1 - m * Real.sin x ^ 2))⁻¹

theorem ellInt_taylor (N : ℕ) {m φ : ℝ} (hm : m ∈ Ico (0 : ℝ) 1) (hφ : 0 ≤ φ) :
    |ellInt m φ - ∑ n ∈ Finset.range N, bc n * m ^ n * sinInt φ n| ≤ φ * (m ^ N / (1 - m)) := by
  have hy : ∀ x, m * Real.sin x ^ 2 ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg hm.1 (sq_nonneg _), by nlinarith [Real.sin_sq_le_one x, hm.1, hm.2, sq_nonneg (Real.sin x)]⟩
  have hc : Continuous fun x : ℝ => (√(1 - m * Real.sin x ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun x => ?_
    exact (Real.sqrt_pos.2 (sub_pos.2 (hy x).2)).ne'
  have hs : ∫ x in (0 : ℝ)..φ, ∑ n ∈ Finset.range N, bc n * (m * Real.sin x ^ 2) ^ n =
      ∑ n ∈ Finset.range N, bc n * m ^ n * sinInt φ n := by
    rw [intervalIntegral.integral_finsetSum fun n _ =>
      (by fun_prop : Continuous fun x : ℝ => bc n * (m * Real.sin x ^ 2) ^ n).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold sinInt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [mul_pow, ← pow_mul]
    ring
  have hc2 : Continuous fun x : ℝ => ∑ n ∈ Finset.range N, bc n * (m * Real.sin x ^ 2) ^ n := by fun_prop
  unfold ellInt
  rw [← hs, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := φ) (C := m ^ N / (1 - m))
    (f := fun x : ℝ => (√(1 - m * Real.sin x ^ 2))⁻¹ - ∑ n ∈ Finset.range N, bc n * (m * Real.sin x ^ 2) ^ n)
    fun x _ => by
      obtain ⟨k1, k2⟩ := bc_sum N (hy x)
      rw [Real.norm_eq_abs, abs_of_nonneg k1]
      refine k2.trans ?_
      have hle : m * Real.sin x ^ 2 ≤ m := by nlinarith [Real.sin_sq_le_one x, hm.1]
      exact div_le_div₀ (pow_nonneg hm.1 _) (pow_le_pow_left₀ (hy x).1 hle N) (sub_pos.2 hm.2) (by linarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ] at b
  linarith

namespace Iv

/-- `∑_{j < k} c_{n+j} m^{n+j} I_{n+j}` from `C = c_n m^n`, `J = I_n`, `S = s^(2n+1)`. -/
def ellSum (m s2 sc : Iv) : ℕ → ℕ → Iv → Iv → Iv → Iv
  | 0, _, _, _, _ => frac 0 1
  | k + 1, n, C, J, S => add (mul C J) (ellSum m s2 sc k (n + 1)
      (div (mul (mul C (frac (2 * n + 1 : ℕ) 1)) m) (frac (2 * n + 2 : ℕ) 1))
      (div (sub (mul (frac (2 * n + 1 : ℕ) 1) J) (mul S sc)) (frac (2 * n + 2 : ℕ) 1)) (mul S s2))

/-- `ellInt m φ` from `m`, `φ`, `sin φ` and `cos φ`. -/
def ellInt (N : ℕ) (m φ s c : Iv) : Iv :=
  widen (ellSum m (mul s s) c N 0 (frac 1 1) φ s) (mul φ (div (pow m N) (sub (frac 1 1) m)))

end Iv

theorem In.ellSum {m φ : ℝ} {M s2 c : Iv} (hm : In m M) (hs : In (Real.sin φ * Real.sin φ) s2) (hc : In (Real.cos φ) c)
    (k : ℕ) : ∀ (n : ℕ) (C J S : Iv), In (bc n * m ^ n) C → In (sinInt φ n) J → In (Real.sin φ ^ (2 * n + 1)) S →
      In (∑ j ∈ Finset.range k, bc (n + j) * m ^ (n + j) * sinInt φ (n + j)) (Iv.ellSum M s2 c k n C J S) := by
  induction k with
  | zero => exact fun n C J S _ _ _ => In.zero
  | succ k ih =>
    intro n C J S hC hJ hS
    rw [Finset.sum_range_succ', add_comm]
    refine (hC.mul hJ).add ?_
    have h1 : In (bc (n + 1) * m ^ (n + 1)) (Iv.div (Iv.mul (Iv.mul C (Iv.frac (2 * n + 1 : ℕ) 1)) M)
        (Iv.frac (2 * n + 2 : ℕ) 1)) := by
      refine (((hC.mul (In.natCast (2 * n + 1))).mul hm).div (In.natCast (2 * n + 2))).congr ?_
      rw [bc, pow_succ]
      ring
    have h2 : In (sinInt φ (n + 1)) (Iv.div (Iv.sub (Iv.mul (Iv.frac (2 * n + 1 : ℕ) 1) J) (Iv.mul S c))
        (Iv.frac (2 * n + 2 : ℕ) 1)) :=
      (((In.natCast (2 * n + 1)).mul hJ).sub (hS.mul hc)).div (In.natCast (2 * n + 2)) |>.congr (sinInt_succ φ n)
    have h3 : In (Real.sin φ ^ (2 * (n + 1) + 1)) (Iv.mul S s2) := (hS.mul hs).congr (by ring)
    refine (ih (n + 1) _ _ _ h1 h2 h3).congr (Finset.sum_congr rfl fun j _ => ?_)
    rw [show n + (j + 1) = n + 1 + j by ring]

theorem In.ellInt {m φ : ℝ} {M F s c : Iv} (hm : In m M) (hm1 : m ∈ Ico (0 : ℝ) 1) (hφ : In φ F) (hφ0 : 0 ≤ φ)
    (hs : In (Real.sin φ) s) (hc : In (Real.cos φ) c) (N : ℕ) :
    In (Paper1Revision95F.ellInt m φ) (Iv.ellInt N M F s c) := by
  have k := In.ellSum hm (hs.mul hs) hc N 0 (Iv.frac 1 1) F s (by simpa [bc] using In.one)
    (hφ.congr (sinInt_zero φ)) (by simpa using hs)
  simp only [zero_add] at k
  exact k.widen (hφ.mul ((hm.pow N).div (In.one.sub hm))) (ellInt_taylor N hm1 hφ0)

/-! ## Part 3: the elliptic quotient without singular integrals -/

/-- With `t = √(A² - (A² - 4) sin² θ)` the singular integral becomes `A⁻¹ ∫₀^θ (1 - m sin²)^(-1/2)`,
`m = (A² - 4) / A²`. -/
theorem ellF_eq {A θ : ℝ} (hA : 2 < A) (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ellF A (√(A ^ 2 - (A ^ 2 - 4) * Real.sin θ ^ 2)) = A⁻¹ * ellInt ((A ^ 2 - 4) / A ^ 2) θ := by
  have hA0 : 0 < A := by linarith
  set C := A ^ 2 - 4 with hC
  have C0 : 0 < C := by nlinarith
  set τ : ℝ → ℝ := fun x => √(A ^ 2 - C * Real.sin x ^ 2) with hτ
  have rad : ∀ x, 4 ≤ A ^ 2 - C * Real.sin x ^ 2 := fun x => by nlinarith [Real.sin_sq_le_one x]
  have τsq : ∀ x, τ x ^ 2 = A ^ 2 - C * Real.sin x ^ 2 := fun x => Real.sq_sqrt (by linarith [rad x])
  have τ2 : ∀ x, 2 ≤ τ x := fun x => Real.le_sqrt_of_sq_le (by linarith [rad x])
  have τA : ∀ x, τ x ≤ A := fun x => Real.sqrt_le_iff.2 ⟨hA0.le, by nlinarith [sq_nonneg (Real.sin x)]⟩
  have τc : Continuous τ := by simp only [hτ]; fun_prop
  have hd : ∀ x ∈ Ioo 0 θ, HasDerivAt (fun x => ellF A (τ x)) ((τ x)⁻¹) x := by
    intro x hx
    have s0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, hθ.2, Real.pi_pos])
    have c0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hθ.2]⟩
    have pyth := Real.sin_sq_add_cos_sq x
    have e1 : A ^ 2 - τ x ^ 2 = C * Real.sin x ^ 2 := by rw [τsq]; ring
    have e2 : τ x ^ 2 - 4 = C * Real.cos x ^ 2 := by rw [τsq]; linear_combination (-C) * pyth
    have t0 : 0 < τ x := by linarith [τ2 x]
    have h1 : 2 < τ x := by nlinarith [mul_pos C0 (pow_pos c0 2)]
    have h2 : τ x < A := by nlinarith [mul_pos C0 (pow_pos s0 2)]
    have dτ : HasDerivAt τ (-(C * (2 * Real.sin x * Real.cos x)) / (2 * τ x)) x := by
      have k : HasDerivAt (fun x => A ^ 2 - C * Real.sin x ^ 2) (-(C * (2 * Real.sin x * Real.cos x))) x := by
        refine ((((Real.hasDerivAt_sin x).pow 2).const_mul C).const_sub (A ^ 2)).congr_deriv ?_
        push_cast
        ring
      exact k.sqrt (by linarith [rad x])
    have dens : ellipticDensity A (τ x) = 1 / (C * Real.sin x * Real.cos x) := by
      have q := ellipticDensity_sq (A := A) (x := τ x) (by rw [e1, e2]; positivity)
      have nn : 0 ≤ ellipticDensity A (τ x) := Real.rpow_nonneg (by rw [e1, e2]; positivity) _
      have q2 : ellipticDensity A (τ x) ^ 2 = (1 / (C * Real.sin x * Real.cos x)) ^ 2 := by
        rw [q, e1, e2, div_pow, one_pow]
        congr 1
        ring
      exact (pow_left_inj₀ nn (by positivity) two_ne_zero).1 q2
    refine ((hasDerivAt_ellF hA ⟨h1, h2⟩).comp x dτ).congr_deriv ?_
    rw [dens]
    field_simp
  have cont : ContinuousOn (fun x => ellF A (τ x)) (Icc 0 θ) :=
    (continuousOn_ellF hA).comp τc.continuousOn fun x _ => ⟨τ2 x, τA x⟩
  have ci : Continuous fun x => (τ x)⁻¹ := τc.inv₀ fun x => by linarith [τ2 x]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 cont hd (ci.intervalIntegrable _ _)
  have z : ellF A (τ 0) = 0 := by
    have : τ 0 = A := by
      simp only [hτ, Real.sin_zero]
      rw [zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_sq hA0.le]
    rw [this, ellF_self]
  rw [z, sub_zero] at ftc
  change ellF A (τ θ) = _
  rw [← ftc, ellInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [hτ]
  have e : A ^ 2 - C * Real.sin x ^ 2 = A ^ 2 * (1 - C / A ^ 2 * Real.sin x ^ 2) := by
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0.le, mul_inv]

/-- The angle `φ = 2 arctan (s / (1 + c))` with `s = √((A² - x²) / (A² - 4))`, `c = √(1 - s²)`. -/
theorem angle_facts {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    let φ := 2 * Real.arctan (s / (1 + √(1 - s ^ 2)))
    φ ∈ Icc 0 (Real.pi / 2) ∧ Real.sin φ = s ∧ Real.cos φ = √(1 - s ^ 2) := by
  intro φ
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 ≤ √(1 - s ^ 2) := Real.sqrt_nonneg _
  set c := √(1 - s ^ 2)
  set t := s / (1 + c) with ht
  have hd : 0 < 1 + c := by linarith
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one hd]
    nlinarith
  have sq1 : 1 + t ^ 2 = 2 / (1 + c) := by
    rw [ht]
    field_simp
    linear_combination hc2
  have cosu : Real.cos (Real.arctan t) ^ 2 = (1 + c) / 2 := by
    rw [Real.cos_sq_arctan, sq1, one_div_div]
  have cpos : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
  have sinu : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff cpos.ne'] at this
    exact this
  refine ⟨⟨by have := Real.arctan_nonneg.2 t0; positivity, ?_⟩, ?_, ?_⟩
  · have : Real.arctan t ≤ Real.arctan 1 := Real.arctan_mono t1
    rw [Real.arctan_one] at this
    show 2 * Real.arctan t ≤ _
    linarith
  · show Real.sin (2 * Real.arctan t) = s
    rw [Real.sin_two_mul, sinu, show 2 * (t * Real.cos (Real.arctan t)) * Real.cos (Real.arctan t) =
      2 * t * Real.cos (Real.arctan t) ^ 2 by ring, cosu, ht]
    field_simp
  · show Real.cos (2 * Real.arctan t) = c
    rw [Real.cos_two_mul, cosu]
    ring

/-- **`h(z)` as a quotient of two regular integrals.** -/
theorem hSlit_eq_ellInt {b z : ℝ} (hb : 0 < b) (hb1 : b < 1) (hz : z ∈ Ioo b 1) :
    let m := (bigA b ^ 2 - 4) / bigA b ^ 2
    let s := √((bigA b ^ 2 - xOf b z ^ 2) / (bigA b ^ 2 - 4))
    hSlit b z = ellInt m (2 * Real.arctan (s / (1 + √(1 - s ^ 2)))) / ellInt m (Real.pi / 2) ∧
      m ∈ Ico (0 : ℝ) 1 ∧ 0 ≤ s ∧ s ≤ 1 := by
  intro m s
  have hA := two_lt_bigA hb hb1
  obtain ⟨x1, x2⟩ := xOf_mem hb hb1 hz
  have C0 : 0 < bigA b ^ 2 - 4 := by nlinarith
  have q0 : 0 ≤ (bigA b ^ 2 - xOf b z ^ 2) / (bigA b ^ 2 - 4) := div_nonneg (by nlinarith) C0.le
  have q1 : (bigA b ^ 2 - xOf b z ^ 2) / (bigA b ^ 2 - 4) ≤ 1 := by
    rw [div_le_one C0]
    nlinarith
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := Real.sqrt_le_one.2 q1
  have s2 : s ^ 2 = (bigA b ^ 2 - xOf b z ^ 2) / (bigA b ^ 2 - 4) := Real.sq_sqrt q0
  obtain ⟨a1, a2, -⟩ := angle_facts s0 s1
  have A0 : 0 < bigA b := by linarith
  refine ⟨?_, ⟨div_nonneg C0.le (sq_nonneg _), by rw [div_lt_one (by positivity)]; linarith⟩, s0, s1⟩
  have k1 := ellF_eq hA a1
  have k2 := ellF_eq hA (θ := Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
  have e1 : bigA b ^ 2 - (bigA b ^ 2 - 4) * Real.sin (2 * Real.arctan (s / (1 + √(1 - s ^ 2)))) ^ 2 = xOf b z ^ 2 := by
    rw [a2, s2, mul_div_cancel₀ _ C0.ne']
    ring
  have e2 : bigA b ^ 2 - (bigA b ^ 2 - 4) * Real.sin (Real.pi / 2) ^ 2 = 2 ^ 2 := by
    rw [Real.sin_pi_div_two]
    ring
  rw [e1, Real.sqrt_sq (by linarith)] at k1
  rw [e2, Real.sqrt_sq (by norm_num)] at k2
  rw [hSlit_eq, k1, k2]
  exact mul_div_mul_left _ _ (inv_ne_zero A0.ne')

namespace Iv

def piI : Iv := ⟨P * 314159265358979323846 / 10 ^ 20, P * 314159265358979323847 / 10 ^ 20 + 1, true⟩

/-- Enclosure of `hSlit b z` with `N` terms of the integrand and 40 terms of the arctangent. -/
def hS (N : ℕ) (b z : Iv) : Iv :=
  let a := div b (add (frac 1 1) (sqrt (sub (frac 1 1) (pow b 2))))
  let w := div (sub z a) (sub (frac 1 1) (mul a z))
  let A2 := pow (add a (inv a)) 2
  let x2 := pow (add w (inv w)) 2
  let m := div (sub A2 (frac (4 : ℕ) 1)) A2
  let s := sqrt (div (sub A2 x2) (sub A2 (frac (4 : ℕ) 1)))
  let c := sqrt (sub (frac 1 1) (pow s 2))
  div (ellInt N m (mul (frac (2 : ℕ) 1) (arctan 40 (div s (add (frac 1 1) c)))) s c)
    (ellInt N m (div piI (frac (2 : ℕ) 1)) (frac 1 1) (frac 0 1))

/-- Enclosure of `γ(z) = log (z / b) / log (1 / b)`. -/
def gam (n : ℕ) (b z : Iv) : Iv := div (log n (div z b)) (log n (div (frac 1 1) b))

end Iv

theorem In.hSlit {b z : ℝ} {B Z : Iv} (hB : In b B) (hZ : In z Z) (hb : 0 < b) (hb1 : b < 1) (hz : z ∈ Ioo b 1)
    (N : ℕ) :
    In (Paper1Revision35.hSlit b z) (Iv.hS N B Z) := by
  obtain ⟨e, hm, s0, s1⟩ := hSlit_eq_ellInt hb hb1 hz
  rw [e]
  have ha : In (slitA b) _ := hB.div (In.one.add (In.one.sub (hB.pow 2)).sqrt)
  have hw : In (wOf b z) _ := (hZ.sub ha).div (In.one.sub (ha.mul hZ))
  have hA2 : In (bigA b ^ 2) _ := (ha.add ha.inv).pow 2
  have hx2 : In (xOf b z ^ 2) _ := (hw.add hw.inv).pow 2
  have hM := (hA2.sub (In.ofNat 4)).div hA2
  have hs := ((hA2.sub hx2).div (hA2.sub (In.ofNat 4))).sqrt
  have hc := (In.one.sub (hs.pow 2)).sqrt
  obtain ⟨a1, a2, a3⟩ := angle_facts s0 s1
  refine In.div ?_ ?_
  · refine In.ellInt hM hm ((In.ofNat 2).mul (In.arctan (hs.div (In.one.add hc)) ?_ 40)) a1.1 ?_ ?_ N
    · positivity
    · exact hs.congr a2
    · exact hc.congr a3
  · exact In.ellInt hM hm (In.pi.div (In.ofNat 2)) (by positivity) (In.one.congr Real.sin_pi_div_two)
      (In.zero.congr Real.cos_pi_div_two) N

/-- `γ(z) = log (z / b) / log (1 / b)`. -/
noncomputable def gamE (b z : ℝ) : ℝ := Real.log (z / b) / Real.log (1 / b)

theorem In.gamE {b z : ℝ} {B Z : Iv} (hB : In b B) (hZ : In z Z) (n : ℕ) :
    In (Paper1Revision95F.gamE b z) (Iv.gam n B Z) := ((hZ.div hB).log n).div ((In.one.div hB).log n)

/-! ## Part 4: the printed pairs -/

/-- `γ(z)` and `h(z)` at the memory bound `b` round to `g` and `h`, with error `e`, and `γ < h`. -/
def Pair (b z g h e : ℝ) : Prop := |gamE b z - g| ≤ e ∧ |Paper1Revision35.hSlit b z - h| ≤ e ∧
  gamE b z < Paper1Revision35.hSlit b z

theorem pair_cert {b z g h e : ℝ} {B Z G H E : Iv} (hB : In b B) (hZ : In z Z) (hG : In g G) (hH : In h H) (hE : In e E)
    (n N : ℕ) (hb : 0 < b) (hz : z < 1)
    (c : (B.sbelow Z && (Iv.abs (Iv.sub (Iv.gam n B Z) G)).below E && (Iv.abs (Iv.sub
        (Iv.hS N B Z) H)).below E) = true) :
    Pair b z g h e := by
  simp only [Bool.and_eq_true] at c
  have hbz : b < z := hB.lt hZ c.1.1
  have hz' : z ∈ Ioo b 1 := ⟨hbz, hz⟩
  have hb1 := hbz.trans hz
  exact ⟨((In.gamE hB hZ n).sub hG).abs.le hE c.1.2, ((In.hSlit hB hZ hb hb1 hz' N).sub hH).abs.le hE c.2,
    hSlit_gt_gamma hb hb1 hz'⟩

set_option maxHeartbeats 1000000 in
-- eight elliptic quotients
/-- **The pairs `(γ, h)` of check (a)** at `(r̄, z)`, three digits. -/
theorem exponent_pairs :
    Pair 0.5 0.55 0.138 0.335 0.0005 ∧
    Pair 0.5 0.65 0.379 0.570 0.0005 ∧
    Pair 0.5 0.75 0.585 0.725 0.0005 ∧
    Pair 0.5 0.9 0.848 0.902 0.0005 ∧
    Pair 0.9 0.91 0.105 0.294 0.0005 ∧
    Pair 0.9 0.93 0.311 0.516 0.0005 ∧
    Pair 0.9 0.95 0.513 0.676 0.0005 ∧
    Pair 0.9 0.98 0.808 0.877 0.0005 :=
  ⟨pair_cert (In.sci 5 1) (In.sci 55 2) (In.sci 138 3) (In.sci 335 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 5 1) (In.sci 65 2) (In.sci 379 3) (In.sci 570 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 5 1) (In.sci 75 2) (In.sci 585 3) (In.sci 725 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 5 1) (In.sci 9 1) (In.sci 848 3) (In.sci 902 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 9 1) (In.sci 91 2) (In.sci 105 3) (In.sci 294 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 9 1) (In.sci 93 2) (In.sci 311 3) (In.sci 516 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 9 1) (In.sci 95 2) (In.sci 513 3) (In.sci 676 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 9 1) (In.sci 98 2) (In.sci 808 3) (In.sci 877 3) (In.sci 5 4) 160 60
      (by norm_num) (by norm_num) (by decide +kernel)⟩

set_option maxHeartbeats 1000000 in
-- four elliptic quotients
/-- The pairs at `r̄ = 0.7`: `(0.1934, 0.4018)` at `0.75` and `(0.5444, 0.6981)` at `0.85` (check (b)), and the pairs
`(0.19, 0.40)` at `0.75` and `(0.86, 0.91)` at `0.95` of Main Section 7.5. -/
theorem exponent_pairs_07 : Pair 0.7 0.75 0.1934 0.4018 0.00005 ∧ Pair 0.7 0.85 0.5444 0.6981 0.00005 ∧
    Pair 0.7 0.75 0.19 0.40 0.005 ∧ Pair 0.7 0.95 0.86 0.91 0.005 :=
  ⟨pair_cert (In.sci 7 1) (In.sci 75 2) (In.sci 1934 4) (In.sci 4018 4) (In.sci 5 5) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 7 1) (In.sci 85 2) (In.sci 5444 4) (In.sci 6981 4) (In.sci 5 5) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 7 1) (In.sci 75 2) (In.sci 19 2) (In.sci 40 2) (In.sci 5 3) 160 60
      (by norm_num) (by norm_num) (by decide +kernel),
    pair_cert (In.sci 7 1) (In.sci 95 2) (In.sci 86 2) (In.sci 91 2) (In.sci 5 3) 160 60
      (by norm_num) (by norm_num) (by decide +kernel)⟩

/-- **The exponents of Table tab:returnsvserrors.** With `r̄` the larger memory `0.6 + 0.05 / √3` of the realization,
`μ = 0.2` and `D_θ` its post-cut principal root: `γ(r̄ + μ) = 0.60`, `γ(D_θ) = 0.90`, `h(D_θ) = 0.93`, and the rates
`T^(-0.30)`, `T^(-0.47)`. -/
theorem returns_exponents : ∃ Q1 Q2 : ℝ, Roots (gW (1 / 20)) (gR (1 / 20)) (1 / 2) Q1 Q2 ∧
    |gamE (gR (1 / 20) 1) (gR (1 / 20) 1 + 0.2) - 0.60| ≤ 0.005 ∧ |gamE (gR (1 / 20) 1) Q2 - 0.90| ≤ 0.005 ∧
    |Paper1Revision35.hSlit (gR (1 / 20) 1) Q2 - 0.93| ≤ 0.005 ∧
    |gamE (gR (1 / 20) 1) (gR (1 / 20) 1 + 0.2) / 2 - 0.30| ≤ 0.005 ∧
    |Paper1Revision35.hSlit (gR (1 / 20) 1) Q2 / 2 - 0.47| ≤ 0.005 := by
  obtain ⟨Q1, Q2, -, k2, k⟩ := roots_g20h
  have hb := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1.2
  have b0 : 0 < gR (1 / 20) 1 := In.zero.lt hb (by decide +kernel)
  have b1 : gR (1 / 20) 1 < 1 := hb.lt In.one (by decide +kernel)
  have h1 := In.gamE hb (hb.add (In.sci 2 1)) 100
  have h2 := In.gamE hb k2 100
  have h3 := In.hSlit hb k2 b0 b1 ⟨hb.lt k2 (by decide +kernel), k2.lt In.one (by decide +kernel)⟩ 50
  exact ⟨Q1, Q2, k, by cert, by cert, by cert, by cert, by cert⟩

/-- The exponents `γ/2 = 0.32, 0.30, 0.29` guaranteed at `Δη = 0.1, 0.05, 0.025` with `μ = 0.2` (check (e)). -/
theorem truncation_exponents : |gamE (gR (1 / 10) 1) (gR (1 / 10) 1 + 0.2) / 2 - 0.32| ≤ 0.005 ∧
    |gamE (gR (1 / 20) 1) (gR (1 / 20) 1 + 0.2) / 2 - 0.30| ≤ 0.005 ∧
    |gamE (gR (1 / 40) 1) (gR (1 / 40) 1 + 0.2) / 2 - 0.29| ≤ 0.005 := by
  have b1 := (gIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1.2
  have b2 := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1.2
  have b3 := (gIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).1.2
  have h1 := In.gamE b1 (b1.add (In.sci 2 1)) 100
  have h2 := In.gamE b2 (b2.add (In.sci 2 1)) 100
  have h3 := In.gamE b3 (b3.add (In.sci 2 1)) 100
  exact ⟨by cert, by cert, by cert⟩

end Paper1Revision95F
