import PublicationRevision87d
import PublicationRevision95f1

/-!
# Paper 1, Revision 95f2: verified enclosures of the logarithm, the exponential and the normal distribution function

* `exp_neg_taylor`, `gauss_integral_taylor`: Taylor polynomials with the remainder bound of an alternating series.
* `stdCdf_eq_integral`: `Φ(y) = 1/2 + (2π)^(-1/2) ∫₀^y exp(-t²/2) dt`.
* `In.log`, `In.expNeg`, `In.phi`: the enclosures used for the printed numbers.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Paper1Revision87
open scoped Nat

/-! ## Polynomials -/

/-- `∑_{j < m} c (i + j) x^j` in Horner form. -/
def horner (c : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, i => c i + x * horner c x m (i + 1)

theorem horner_eq (c : ℕ → ℝ) (x : ℝ) (m : ℕ) : ∀ i, horner c x m i = ∑ j ∈ Finset.range m, c (i + j) * x ^ j := by
  induction m with
  | zero => intro i; simp [horner]
  | succ m ih =>
    intro i
    rw [horner, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, show i + 1 + j = i + (j + 1) by ring]
      ring
    · simp

/-- `∑_{j < m} b (i + j) x^j i! / (i + j)!`, evaluated from the inside; the factorials never appear. -/
noncomputable def hornerF (b : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, i => b i + x / ((i + 1 : ℕ) : ℝ) * hornerF b x m (i + 1)

theorem hornerF_eq (b : ℕ → ℝ) (x : ℝ) (m : ℕ) :
    ∀ i, hornerF b x m i = ∑ j ∈ Finset.range m, b (i + j) * x ^ j * (i ! / (i + j)! : ℝ) := by
  induction m with
  | zero => intro i; simp [hornerF]
  | succ m ih =>
    intro i
    rw [hornerF, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i + 1 + j = i + (j + 1) by ring, Nat.factorial_succ i, pow_succ]
      have h1 : ((i + (j + 1))! : ℝ) ≠ 0 := by positivity
      have h2 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at h2 ⊢
      field_simp
    · have h : (i ! : ℝ) ≠ 0 := by positivity
      simp [h]

namespace Iv

/-- Interval version of `hornerF`. -/
def hornerF (b : ℕ → Iv) (x : Iv) : ℕ → ℕ → Iv
  | 0, _ => frac 0 1
  | m + 1, i => add (b i) (mul (div x (frac (i + 1 : ℕ) 1)) (hornerF b x m (i + 1)))

/-- Interval version of `horner`. -/
def horner (c : ℕ → Iv) (x : Iv) : ℕ → ℕ → Iv
  | 0, _ => frac 0 1
  | m + 1, i => add (c i) (mul x (horner c x m (i + 1)))

/-- `log` on `(1/2, ∞)` by `log y = -log (1 - x)`, `x = (y - 1) / y`, and `n` terms. -/
def log (n : ℕ) (I : Iv) : Iv :=
  let X := div (sub I (frac 1 1)) I
  let J := widen (mul X (horner (fun i => frac 1 (i + 1)) X n 0)) (div (pow (abs X) (n + 1)) (sub (frac 1 1) (abs X)))
  ⟨J.lo, J.hi, I.ok && X.ok && J.ok && decide (X.abs.hi < P ∧ 0 < I.lo)⟩

/-- `exp (-u)` for `u ≥ 0` with `n` terms. -/
def expNeg (n : ℕ) (U : Iv) : Iv :=
  let J := widen (hornerF (fun _ => frac 1 1) (neg U) n 0) (div (pow U n) (frac n ! 1))
  ⟨J.lo, J.hi, U.ok && J.ok && decide (0 ≤ U.lo)⟩

/-- An interval for `(2π)^(-1/2)`. -/
def phiZero : Iv := inv (sqrt (mul (frac 2 1) ⟨P * 314159265358979323846 / 10 ^ 20,
    P * 314159265358979323847 / 10 ^ 20 + 1,
  true⟩))

/-- The standard normal distribution function with `n` terms. -/
def phi (n : ℕ) (Y : Iv) : Iv :=
  let V := div (mul Y Y) (frac 2 1)
  add (frac 1 2) (mul phiZero (widen (mul Y (hornerF (fun i => frac 1 (2 * i + 1)) (neg V) n 0))
    (mul (abs Y) (div (pow V n) (frac n ! 1)))))

end Iv

namespace In

theorem horner {c : ℕ → ℝ} {C : ℕ → Iv} {x : ℝ} {X : Iv} (hc : ∀ i, In (c i) (C i)) (hx : In x X) (m : ℕ) :
    ∀ i, In (Paper1Revision95F.horner c x m i) (Iv.horner C X m i) := by
  induction m with
  | zero => exact fun _ => In.zero
  | succ m ih => exact fun i => (hc i).add (hx.mul (ih (i + 1)))

theorem hornerF {b : ℕ → ℝ} {B : ℕ → Iv} {x : ℝ} {X : Iv} (hb : ∀ i, In (b i) (B i)) (hx : In x X) (m : ℕ) :
    ∀ i, In (Paper1Revision95F.hornerF b x m i) (Iv.hornerF B X m i) := by
  induction m with
  | zero => exact fun _ => In.zero
  | succ m ih => exact fun i => (hb i).add ((hx.div (In.natCast (i + 1))).mul (ih (i + 1)))

theorem fracInv (k : ℕ) : In (1 / (k : ℝ)) (Iv.frac 1 k) := by simpa using In.frac 1 k

end In

/-! ## The exponential -/

/-- The remainder of the Taylor polynomial of `exp (-u)`, `u ≥ 0`, has the sign of the first omitted term and is at most
that term in absolute value. -/
theorem exp_neg_taylor_signed (N : ℕ) : ∀ u : ℝ, 0 ≤ u →
    0 ≤ (-1) ^ N * (Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !) ∧
      (-1) ^ N * (Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !) ≤ u ^ N / N ! := by
  induction N with
  | zero =>
    intro u hu
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  | succ N ih =>
    set g : ℝ → ℝ := fun u => (-1) ^ (N + 1) * (Real.exp (-u) - ∑ n ∈ Finset.range (N + 1), (-u) ^ n / n !) with hg
    set q : ℝ → ℝ := fun u => (-1) ^ N * (Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !) with hq
    have hsum : ∀ u : ℝ, HasDerivAt (fun v : ℝ => ∑ n ∈ Finset.range (N + 1), (-v) ^ n / n !)
        (-∑ n ∈ Finset.range N, (-u) ^ n / n !) u := by
      intro u
      have e : (fun v : ℝ => ∑ n ∈ Finset.range (N + 1), (-v) ^ n / (n ! : ℝ)) =
          fun v : ℝ => ∑ n ∈ Finset.range N, (-v) ^ (n + 1) / ((n + 1) ! : ℝ) + 1 := by
        funext v
        rw [Finset.sum_range_succ']
        simp
      rw [e, ← Finset.sum_neg_distrib]
      refine (HasDerivAt.fun_sum fun n _ => ?_).add_const 1
      have k := (((hasDerivAt_id u).neg).pow (n + 1)).div_const ((n + 1) ! : ℝ)
      refine k.congr_deriv ?_
      have h1 : (n ! : ℝ) ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      simp only [Pi.neg_apply, id]
      field_simp
    have hd : ∀ u : ℝ, HasDerivAt g (q u) u := by
      intro u
      have k := (((hasDerivAt_neg u).exp).sub (hsum u)).const_mul ((-1 : ℝ) ^ (N + 1))
      refine k.congr_deriv ?_
      simp only [hq]
      ring
    have hd2 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ (N + 1) / ((N + 1) ! : ℝ)) (u ^ N / N !) u := by
      intro u
      have k := ((hasDerivAt_id u).pow (N + 1)).div_const ((N + 1) ! : ℝ)
      refine k.congr_deriv ?_
      have h1 : (N ! : ℝ) ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      simp only [id]
      field_simp
    have g0 : g 0 = 0 := by
      simp [hg, Finset.sum_range_succ']
    have m1 : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
      rw [interior_Ici] at hu
      exact (ih u (le_of_lt hu)).1
    have m2 : MonotoneOn (fun v : ℝ => v ^ (N + 1) / ((N + 1) ! : ℝ) - g v) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u _ => ((hd2 u).sub (hd u)).continuousAt.continuousWithinAt)
        (fun u _ => ((hd2 u).sub (hd u)).hasDerivWithinAt) fun u hu => ?_
      rw [interior_Ici] at hu
      exact sub_nonneg.2 (ih u (le_of_lt hu)).2
    intro u hu
    have a := m1 (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
    have b := m2 (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
    rw [g0] at a
    simp only [g0, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at b
    exact ⟨a, by linarith⟩

theorem exp_neg_taylor (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !| ≤ u ^ N / N ! := by
  have h := exp_neg_taylor_signed N u hu
  have e : |Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !| =
      |(-1) ^ N * (Real.exp (-u) - ∑ n ∈ Finset.range N, (-u) ^ n / n !)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e, abs_of_nonneg h.1]
  exact h.2

theorem In.expNeg {u : ℝ} {U : Iv} (hu : In u U) (n : ℕ) : In (Real.exp (-u)) (Iv.expNeg n U) := by
  intro h
  simp only [Iv.expNeg, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hU, hJ⟩, hl⟩ := h
  have a := hu hU
  have hu0 : 0 ≤ u := by
    have s : (0 : ℝ) ≤ U.lo := by exact_mod_cast hl
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) P_pos
    linarith [a.1]
  have k := (In.hornerF (b := fun _ => 1) (fun _ => In.one) hu.neg n 0).widen
    ((hu.pow n).div (In.natCast n !)) (y := Real.exp (-u)) ?_
  · exact k hJ
  · rw [hornerF_eq]
    refine le_trans (le_of_eq ?_) (exp_neg_taylor n hu0)
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [zero_add, Nat.factorial_zero, Nat.cast_one]; ring

/-! ## The logarithm -/

theorem In.log {y : ℝ} {I : Iv} (hy : In y I) (n : ℕ) : In (Real.log y) (Iv.log n I) := by
  intro h
  simp only [Iv.log, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hI, hX⟩, hJ⟩, hX1, hl⟩ := h
  have hP := P_pos
  set X := Iv.div (Iv.sub I (Iv.frac 1 1)) I with hXdef
  have hx : In ((y - 1) / y) X := (hy.sub In.one).div hy
  set x := (y - 1) / y with hxdef
  have y0 : 0 < y := by
    have a := hy hI
    have s : (0 : ℝ) < I.lo := by exact_mod_cast hl
    exact pos_of_mul_pos_left (s.trans_le a.1) hP.le
  have hx1 : |x| < 1 := by
    have ok : X.abs.ok = true := by
      unfold Iv.abs
      split_ifs <;> simpa using hX
    have a := hx.abs ok
    have s : (X.abs.hi : ℝ) < P := by exact_mod_cast hX1
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) hP.le, a.2]
  have e : 1 - x = y⁻¹ := by
    rw [hxdef]
    field_simp
    ring
  have k := (hx.neg.neg.mul (In.horner (c := fun i => 1 / ((i + 1 : ℕ) : ℝ)) (fun i => In.fracInv (i + 1)) hx n 0))
  have k2 := (hx.mul (In.horner (c := fun i => 1 / ((i + 1 : ℕ) : ℝ)) (fun i => In.fracInv (i + 1)) hx n 0)).widen
    ((hx.abs.pow (n + 1)).div (In.one.sub hx.abs)) (y := Real.log y) ?_
  · exact k2 hJ
  · have b := Real.abs_log_sub_add_sum_range_le hx1 n
    rw [e, Real.log_inv] at b
    rw [horner_eq]
    refine le_trans (le_of_eq ?_) b
    rw [← abs_neg]
    congr 1
    rw [Finset.mul_sum, neg_sub, sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [zero_add, pow_succ]
    ring

/-! ## The normal distribution function -/

theorem gauss_integral_taylor (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |(∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2))) -
      ∑ n ∈ Finset.range N, (-(1 / 2)) ^ n * y ^ (2 * n + 1) / (n ! * (2 * n + 1))| ≤
        y ^ (2 * N + 1) / (2 ^ N * N ! * (2 * N + 1)) := by
  have hc : Continuous fun t : ℝ => Real.exp (-(t ^ 2 / 2)) := by fun_prop
  have hp : ∀ n : ℕ, ∫ t in (0 : ℝ)..y, (-(t ^ 2 / 2)) ^ n / n ! =
      (-(1 / 2)) ^ n * y ^ (2 * n + 1) / (n ! * (2 * n + 1)) := by
    intro n
    have e : (fun t : ℝ => (-(t ^ 2 / 2)) ^ n / (n ! : ℝ)) =
        fun t : ℝ => (-(1 / 2) : ℝ) ^ n / (n ! : ℝ) * t ^ (2 * n) := by
      funext t
      rw [show -(t ^ 2 / 2) = -(1 / 2) * t ^ 2 by ring, mul_pow, pow_mul]
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    field_simp
  have hs : ∫ t in (0 : ℝ)..y, ∑ n ∈ Finset.range N, (-(t ^ 2 / 2)) ^ n / (n ! : ℝ) =
      ∑ n ∈ Finset.range N, (-(1 / 2)) ^ n * y ^ (2 * n + 1) / (n ! * (2 * n + 1)) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun n _ => hp n
    · exact fun n _ => (by fun_prop : Continuous fun t : ℝ => (-(t ^ 2 / 2)) ^ n / (n ! : ℝ)).intervalIntegrable _ _
  rw [← hs, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, (-(t ^ 2 / 2)) ^ n /
        (n ! : ℝ)).intervalIntegrable _ _)]
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hy
    (f := fun t : ℝ => Real.exp (-(t ^ 2 / 2)) - ∑ n ∈ Finset.range N, (-(t ^ 2 / 2)) ^ n / (n ! : ℝ))
    (g := fun t : ℝ => (t ^ 2 / 2) ^ N / (N ! : ℝ))
    (Filter.Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs]
      exact exp_neg_taylor N (by positivity)) ((by fun_prop : Continuous fun t : ℝ => (t ^ 2 / 2) ^ N /
          (N ! : ℝ)).intervalIntegrable _ _)
  rw [Real.norm_eq_abs] at b
  refine b.trans (le_of_eq ?_)
  have e : (fun t : ℝ => (t ^ 2 / 2) ^ N / (N ! : ℝ)) =
      fun t : ℝ => (1 / 2 : ℝ) ^ N / (N ! : ℝ) * t ^ (2 * N) := by
    funext t
    rw [show t ^ 2 / 2 = 1 / 2 * t ^ 2 by ring, mul_pow, pow_mul]
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [div_pow, one_pow]
  field_simp

theorem stdCdf_zero : stdCdf 0 = 1 / 2 := by
  have k := (gaussianReal_tails 0 (v := 1) one_pos (by norm_num) 0).1
  have c := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, k, ← stdCdf_eq, sub_zero, zero_div] at c
  linarith

/-- The normal distribution function through an integral over a bounded interval. -/
theorem stdCdf_eq_integral (y : ℝ) :
    stdCdf y = 1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
  have hi : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have k : ∀ x, stdCdf x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
    intro x
    rw [stdCdf_eq, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg _ _ _)]
  have d := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic (0 : ℝ))) (hi.integrableOn (s := Iic y))
  rw [← k, ← k, stdCdf_zero] at d
  have e : (fun t : ℝ => gaussianPDFReal 0 1 t) = fun t => (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    funext t
    simp [gaussianPDFReal, neg_div]
  rw [e, intervalIntegral.integral_const_mul] at d
  linarith

theorem stdCdf_neg (y : ℝ) : stdCdf (-y) = 1 - stdCdf y := by
  have e : ∫ t in (0 : ℝ)..(-y), Real.exp (-(t ^ 2 / 2)) = -∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
    have k := intervalIntegral.integral_comp_neg (a := 0) (b := y) fun t : ℝ => Real.exp (-(t ^ 2 / 2))
    simp only [neg_sq, neg_zero] at k
    rw [k, intervalIntegral.integral_symm]
  rw [stdCdf_eq_integral, stdCdf_eq_integral, e]
  ring

theorem stdCdf_mono {x y : ℝ} (h : x ≤ y) : stdCdf x ≤ stdCdf y := monotone_cdf _ h

theorem stdCdf_nonneg (y : ℝ) : 0 ≤ stdCdf y := cdf_nonneg _ _

theorem stdCdf_le_one (y : ℝ) : stdCdf y ≤ 1 := cdf_le_one _ _

/-- The polynomial of the integral, both signs of `y`, with a slightly larger remainder. -/
theorem gauss_integral_taylor_abs (N : ℕ) (y : ℝ) :
    |(∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2))) -
      y * ∑ n ∈ Finset.range N, 1 / (n ! * (2 * n + 1) : ℝ) * (-(y * y / 2)) ^ n| ≤ |y| * ((y * y / 2) ^ N / N !) := by
  have key : ∀ y : ℝ, 0 ≤ y → |(∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2))) -
      y * ∑ n ∈ Finset.range N, 1 / (n ! * (2 * n + 1) : ℝ) * (-(y * y / 2)) ^ n| ≤ |y| * ((y * y / 2) ^ N / N !) := by
    intro y hy
    have b := gauss_integral_taylor N hy
    have e1 : y * ∑ n ∈ Finset.range N, 1 / (n ! * (2 * n + 1) : ℝ) * (-(y * y / 2)) ^ n =
        ∑ n ∈ Finset.range N, (-(1 / 2)) ^ n * y ^ (2 * n + 1) / (n ! * (2 * n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show -(y * y / 2) = -(1 / 2) * y ^ 2 by ring, mul_pow, ← pow_mul, pow_succ]
      ring
    rw [e1]
    refine b.trans ?_
    rw [abs_of_nonneg hy, show y * y / 2 = y ^ 2 / 2 by ring, div_pow, ← pow_mul, pow_succ]
    have f0 : (0 : ℝ) < N ! := by positivity
    rw [show y * (y ^ (2 * N) / 2 ^ N / N !) = y ^ (2 * N) * y / (2 ^ N * N ! * 1) by field_simp]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by positivity)
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · have b := key (-y) (by linarith)
    have e : ∫ t in (0 : ℝ)..(-y), Real.exp (-(t ^ 2 / 2)) = -∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
      have k := intervalIntegral.integral_comp_neg (a := 0) (b := y) fun t : ℝ => Real.exp (-(t ^ 2 / 2))
      simp only [neg_sq, neg_zero] at k
      rw [k, intervalIntegral.integral_symm]
    rw [e, neg_mul_neg, abs_neg] at b
    rw [← abs_neg]
    refine le_trans (le_of_eq ?_) b
    congr 1
    ring

theorem In.pi : In Real.pi ⟨P * 314159265358979323846 / 10 ^ 20, P * 314159265358979323847 / 10 ^ 20 + 1, true⟩ := by
  intro _
  have hP := P_pos
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have e1 : ((P * 314159265358979323846 / 10 ^ 20 : ℤ) : ℝ) ≤ 3.14159265358979323846 * P := by
    refine (floor_le (by norm_num)).trans (le_of_eq ?_)
    push_cast
    ring
  have e2 : (3.14159265358979323847 : ℝ) * P ≤ ((P * 314159265358979323847 / 10 ^ 20 + 1 : ℤ) : ℝ) := by
    have := Int.lt_mul_of_ediv_lt (by norm_num : (0 : ℤ) < 10 ^ 20) (Int.lt_succ (P * 314159265358979323847 / 10 ^ 20))
    have k : ((P * 314159265358979323847 : ℤ) : ℝ) <
        ((P * 314159265358979323847 / 10 ^ 20 + 1 : ℤ) : ℝ) * ((10 ^ 20 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at k ⊢
    linarith
  exact ⟨e1.trans (by nlinarith), le_trans (by nlinarith) e2⟩

theorem In.phiZero : In (√(2 * Real.pi))⁻¹ Iv.phiZero := ((In.ofNat 2).mul In.pi).sqrt.inv

theorem In.phi {y : ℝ} {Y : Iv} (hy : In y Y) (n : ℕ) : In (stdCdf y) (Iv.phi n Y) := by
  rw [stdCdf_eq_integral]
  have hv : In (y * y / 2) (Iv.div (Iv.mul Y Y) (Iv.frac 2 1)) := (hy.mul hy).div (In.ofNat 2)
  refine In.add (by simpa using In.frac 1 2) (In.phiZero.mul ?_)
  refine (hy.mul (In.hornerF (b := fun i => 1 / ((2 * i + 1 : ℕ) : ℝ)) (fun i => In.fracInv _) hv.neg n 0)).widen
    (hy.abs.mul ((hv.pow n).div (In.natCast n !))) ?_
  rw [hornerF_eq]
  refine le_trans (le_of_eq ?_) (gauss_integral_taylor_abs n y)
  congr 3
  exact Finset.sum_congr rfl fun j _ => by
    rw [zero_add, Nat.factorial_zero]
    push_cast
    field_simp

end Paper1Revision95F
