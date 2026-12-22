import Proofs.Formal.V77_ContinuousNetting
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Probability.Independence.Basic

/-!
# thm:cts_reveal (i), (iii) and the analytic part of thm:cts_window (Technical Appendix)

* `Theta_expansion`: `Θ(y) = 1 - √(2y/π) + e(y)`, `0 ≤ e(y) ≤ 2√(2y/π) e^{-2/y}` (Poisson summation).
* `product_determines`: `∏ (1 - y_i x)` at infinitely many `x` determines `n` and `{y_i}`.
* `idle_expansion`, `idle_determines`: `I(r) = ∏ Θ(y_i² r)` on any `(0, δ)` determines `n` and `{y_i}`.
* `volumeCurve_eq`, `volume_does_not_count`: the volume curve is one number times `τ^{-1/3}`; one unit
  `(σ, b)` and `n` units `(σ, b/n³)` have the same curve.
* `classes_determine`: idle curves of the classes of equal `σ`, at one known rate, determine
  `{(σ_i, b_i)}`.
* `idle_product`, `netting_atom_product`, `identical_books`: product rule for independent books.
* `tauN_exists_unique`, `all_locked_iff`, `tauN_expansion`: the root `τ_N`, the threshold, and
  `τ_N = ḡ(1 + √(2Δ/π) ∑ σ_i/h_i(ḡ)) + O(Δ)`.

Differences from print.
1. No Brownian motion.  That a stationary banded book is idle over a period with probability
   `Θ(σ²Δ/h²)` and that its flow has no other atom (thm:cts_window (i)), that the long-run idle
   fraction of a record equals `I(r)`, that the volume rate is `σ²/(2h)`, and the iterated-logarithm
   fingerprint (thm:cts_reveal (ii)) are not formalized.  `idle`, `volumeCurve` and `atom` are defined
   by the printed formulas.
2. `netting_atom_product` takes "no atom off zero" for each book as a hypothesis.  It holds for
   arbitrary independent flows, banded or not.
3. In `all_locked_iff` the condition that strategy `k` is locked is written as `G k ≤ τ · atom`, which
   is Main Theorem `mf_netting_atom` for mean-zero flows independent of the books (MF_NettingAtom).
4. `idle_determines` needs the curve only near `r = 0`.
-/

open Filter Topology Set Real
open V77ContinuousNetting (band)

namespace V77IdleCount

/-! ### A. The function `Θ` -/

/-- `Θ(y) = (8/π²) ∑_{n odd} e^{-n²π²y/8}/n²`. -/
noncomputable def Theta (y : ℝ) : ℝ :=
  8 / π ^ 2 * ∑' n : ℕ, exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y)) / (2 * n + 1 : ℝ) ^ 2

/-- `∑_{n odd} e^{-n²π²y/8}`. -/
noncomputable def oddSum (y : ℝ) : ℝ := ∑' n : ℕ, exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y))

/-- `T(s) = ∑_{n ≥ 1} e^{-s n²}`. -/
noncomputable def T (s : ℝ) : ℝ := ∑' n : ℕ, exp (-(s * ((n : ℝ) + 1) ^ 2))

lemma summable_T {s : ℝ} (hs : 0 < s) : Summable fun n : ℕ => exp (-(s * ((n : ℝ) + 1) ^ 2)) := by
  have hg : Summable fun n : ℕ => exp (-s) ^ n :=
    summable_geometric_of_lt_one (exp_nonneg _) ((exp_lt_exp.2 (by linarith : -s < 0)).trans_eq exp_zero)
  refine Summable.of_nonneg_of_le (fun _ => exp_nonneg _) (fun n => ?_) hg
  rw [← exp_nat_mul]
  refine exp_le_exp.2 ?_
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_nonneg hs.le this, mul_nonneg hs.le (mul_nonneg this this)]

/-- Poisson summation for `1 + 2T`. -/
lemma T_poisson {a : ℝ} (ha : 0 < a) :
    1 + 2 * T (π * a) = 1 / a ^ (1 / 2 : ℝ) * (1 + 2 * T (π / a)) := by
  have key : ∀ s : ℝ, 0 < s → ∑' n : ℤ, exp (-s * (n : ℝ) ^ 2) = 1 + 2 * T s := by
    intro s hs
    have h1 : Summable fun n : ℕ => exp (-s * ((n : ℤ) : ℝ) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_T hs).congr fun n => ?_
      push_cast; congr 1; ring
    have h2 : Summable fun n : ℕ => exp (-s * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) := by
      refine (summable_T hs).congr fun n => ?_
      push_cast; congr 1; ring
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => exp (-s * (n : ℝ) ^ 2)) h1 h2,
      h1.tsum_eq_zero_add]
    have e1 : ∑' n : ℕ, exp (-s * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) = T s :=
      tsum_congr fun n => by push_cast; congr 1; ring
    have e2 : ∑' n : ℕ, exp (-s * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) = T s :=
      tsum_congr fun n => by push_cast; congr 1; ring
    rw [e1, e2]; simp; ring
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have e1 := key (π * a) (by positivity)
  have e2 := key (π / a) (by positivity)
  rw [← e1, ← e2]
  simp only [neg_mul, neg_div] at h ⊢
  exact h

lemma odd_even {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => exp (-(s * (2 * n + 1 : ℝ) ^ 2))) ∧
      T s = ∑' n : ℕ, exp (-(s * (2 * n + 1 : ℝ) ^ 2)) + T (4 * s) := by
  have h := summable_T hs
  have h1 : Summable (fun n : ℕ => exp (-(s * (2 * n + 1 : ℝ) ^ 2))) := by
    refine (h.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).congr fun n => ?_
    simp only [Function.comp]; push_cast; rfl
  refine ⟨h1, ?_⟩
  have h2 : Summable fun n : ℕ => exp (-(s * (((2 * n + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_T (by positivity : 0 < 4 * s)).congr fun n => by push_cast; congr 1; ring
  have h3 : Summable fun n : ℕ => exp (-(s * (((2 * n : ℕ) : ℝ) + 1) ^ 2)) :=
    h1.congr fun n => by push_cast; rfl
  rw [T, ← tsum_even_add_odd (f := fun n : ℕ => exp (-(s * ((n : ℝ) + 1) ^ 2))) h3 h2, T]
  congr 1
  · exact tsum_congr fun n => by push_cast; rfl
  · exact tsum_congr fun n => by push_cast; congr 1; ring

/-- The alternating remainder `r(y) = 2 ∑_{n≥1} (-1)^{n+1} e^{-2n²/y}`. -/
noncomputable def rem (y : ℝ) : ℝ := 2 * T (2 / y) - 4 * T (8 / y)

lemma rem_bounds {y : ℝ} (hy : 0 < y) : 0 ≤ rem y ∧ rem y ≤ 2 * exp (-(2 / y)) := by
  have hs : 0 < 2 / y := by positivity
  set t : ℕ → ℝ := fun n => exp (-(2 / y * ((n : ℝ) + 1) ^ 2)) with ht
  have hanti : Antitone t := antitone_nat_of_succ_le fun n => by
    refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs.le))
    push_cast; have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have hsum : Summable t := summable_T hs
  have h1 : Summable fun n => t (2 * n) := hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have h2 : Summable fun n => t (2 * n + 1) :=
    hsum.comp_injective fun a b h => by simpa using h
  have h3 : Summable fun n => t (2 * (n + 1)) := (summable_nat_add_iff 1).2 h1
  obtain ⟨-, h4⟩ := odd_even hs
  have e8 : 4 * (2 / y) = 8 / y := by ring
  rw [e8] at h4
  have h5 : T (2 / y) = ∑' n, t (2 * n) + ∑' n, t (2 * n + 1) := (tsum_even_add_odd h1 h2).symm
  have h6 : ∑' n : ℕ, exp (-(2 / y * (2 * n + 1 : ℝ) ^ 2)) = ∑' n, t (2 * n) :=
    tsum_congr fun n => by simp only [ht]; push_cast; rfl
  rw [h6] at h4
  have hr : rem y = 2 * (∑' n, t (2 * n) - ∑' n, t (2 * n + 1)) := by rw [rem]; linarith
  have h7 : ∑' n, t (2 * n + 1) ≤ ∑' n, t (2 * n) :=
    h2.tsum_le_tsum (fun n => hanti (Nat.le_succ _)) h1
  have h8 : ∑' n, t (2 * (n + 1)) ≤ ∑' n, t (2 * n + 1) :=
    h3.tsum_le_tsum (fun n => hanti (by omega)) h2
  have h9 : ∑' n, t (2 * n) = t 0 + ∑' n, t (2 * (n + 1)) := h1.tsum_eq_zero_add
  have h0 : t 0 = exp (-(2 / y)) := by simp [ht]
  rw [hr]
  constructor <;> linarith

/-- `∑_{n odd} e^{-n²π²y/8} = (2πy)^{-1/2} (1 - r(y))` (Jacobi). -/
lemma oddSum_eq {y : ℝ} (hy : 0 < y) : oddSum y = 1 / √(2 * π * y) * (1 - rem y) := by
  have hpi := pi_pos
  have ha : 0 < π * y / 8 := by positivity
  have hs : 0 < π ^ 2 / 8 * y := by positivity
  obtain ⟨-, h⟩ := odd_even hs
  have e0 : ∑' n : ℕ, exp (-(π ^ 2 / 8 * y * (2 * n + 1 : ℝ) ^ 2)) = oddSum y :=
    tsum_congr fun n => by congr 1; ring
  rw [e0] at h
  have p1 := T_poisson ha
  have p2 := T_poisson (by positivity : 0 < 4 * (π * y / 8))
  rw [show π * (π * y / 8) = π ^ 2 / 8 * y by ring,
    show π / (π * y / 8) = 8 / y by field_simp, ← sqrt_eq_rpow] at p1
  rw [show π * (4 * (π * y / 8)) = 4 * (π ^ 2 / 8 * y) by ring,
    show π / (4 * (π * y / 8)) = 2 / y by field_simp; norm_num, ← sqrt_eq_rpow] at p2
  have q1 : 1 / √(π * y / 8) = 4 * (1 / √(2 * π * y)) := by
    rw [show π * y / 8 = 2 * π * y / 4 ^ 2 by ring, sqrt_div (by positivity),
      sqrt_sq (by norm_num)]
    field_simp
  have q2 : 1 / √(4 * (π * y / 8)) = 2 * (1 / √(2 * π * y)) := by
    rw [show 4 * (π * y / 8) = 2 * π * y / 2 ^ 2 by ring, sqrt_div (by positivity),
      sqrt_sq (by norm_num)]
    field_simp
  rw [q1] at p1; rw [q2] at p2
  rw [rem]
  linear_combination (-1 : ℝ) * h + p1 / 2 - p2 / 2

lemma summable_inv_odd : Summable fun n : ℕ => 1 / (2 * n + 1 : ℝ) ^ 2 := by
  have h := (summable_one_div_nat_pow (p := 2)).2 one_lt_two
  refine (h.comp_injective (i := fun n : ℕ => 2 * n + 1) fun a b h => by simpa using h).congr
    fun n => ?_
  simp only [Function.comp]; push_cast; rfl

lemma term_le {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ‖exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y)) / (2 * n + 1 : ℝ) ^ 2‖ ≤
      1 / (2 * n + 1 : ℝ) ^ 2 := by
  rw [norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    (by positivity)

lemma summable_Theta {y : ℝ} (hy : 0 ≤ y) :
    Summable fun n : ℕ => exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y)) / (2 * n + 1 : ℝ) ^ 2 :=
  Summable.of_norm_bounded summable_inv_odd (term_le hy)

lemma Theta_zero : Theta 0 = 1 := by
  have h := hasSum_zeta_two
  have hodd : Summable fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
    summable_inv_odd.congr fun n => by push_cast; rfl
  have heven : Summable fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ 2 :=
    h.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have h1 := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) heven hodd
  have h2 : ∑' n : ℕ, (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ 2 = 1 / 4 * (π ^ 2 / 6) := by
    rw [← h.tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => by push_cast; rw [mul_pow, one_div_mul_one_div]; norm_num
  rw [h2, h.tsum_eq] at h1
  have h3 : ∑' n : ℕ, (1 : ℝ) / (2 * n + 1 : ℝ) ^ 2 = π ^ 2 / 8 := by
    have : ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 = ∑' n : ℕ, (1 : ℝ) / (2 * n + 1 : ℝ) ^ 2 :=
      tsum_congr fun n => by push_cast; rfl
    rw [← this]; linarith
  rw [Theta]
  simp only [mul_zero, neg_zero, exp_zero]
  rw [h3]
  have := pi_ne_zero
  field_simp

lemma Theta_cont : ContinuousOn Theta (Ici 0) := by
  refine continuousOn_const.mul (continuousOn_tsum (fun n => ?_) summable_inv_odd fun n y hy =>
    term_le hy n)
  fun_prop

lemma Theta_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt Theta (-oddSum y) y := by
  have hpi := pi_pos
  set c := π ^ 2 / 8 with hc
  have hc0 : 0 < c := by positivity
  have hu : Summable fun n : ℕ => c * exp (-((2 * n + 1 : ℝ) ^ 2 * c * (y / 2))) := by
    refine Summable.mul_left c ?_
    refine (odd_even (by positivity : 0 < c * (y / 2))).1.congr fun n => ?_
    congr 1; ring
  have h := hasDerivAt_tsum_of_isPreconnected (t := Ioi (y / 2)) (y₀ := y) (y := y)
    (g := fun (n : ℕ) z => exp (-((2 * n + 1 : ℝ) ^ 2 * c * z)) / (2 * n + 1 : ℝ) ^ 2)
    (g' := fun (n : ℕ) z => -c * exp (-((2 * n + 1 : ℝ) ^ 2 * c * z)))
    hu isOpen_Ioi isPreconnected_Ioi (fun n z _ => ?_) (fun n z hz => ?_)
    (by simp only [mem_Ioi]; linarith) (summable_Theta hy.le) (by simp only [mem_Ioi]; linarith)
  · have h2 := h.const_mul (8 / π ^ 2)
    refine HasDerivAt.congr_deriv (f := Theta) h2 ?_
    have hk : 8 / π ^ 2 * c = 1 := by rw [hc]; field_simp
    rw [tsum_mul_left]
    change 8 / π ^ 2 * (-c * oddSum y) = -oddSum y
    linear_combination (-oddSum y) * hk
  · have h1 : HasDerivAt (fun z : ℝ => -((2 * n + 1 : ℝ) ^ 2 * c * z))
        (-((2 * n + 1 : ℝ) ^ 2 * c)) z := by
      have := (hasDerivAt_id z).const_mul (-((2 * n + 1 : ℝ) ^ 2 * c))
      rw [mul_one] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
    convert (h1.exp.div_const ((2 * n + 1 : ℝ) ^ 2)) using 1
    have : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  · have hz : y / 2 < z := hz
    rw [norm_mul, norm_neg, norm_of_nonneg hc0.le, norm_of_nonneg (exp_nonneg _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hc0.le
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)

lemma sqrt_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => √(2 * y / π)) (1 / √(2 * π * y)) y := by
  have hpi := pi_pos
  have h1 : HasDerivAt (fun y : ℝ => 2 * y / π) (2 / π) y := by
    simpa using ((hasDerivAt_id y).const_mul 2).div_const π
  convert h1.sqrt (by positivity) using 1
  have : √(2 * π * y) = π * √(2 * y / π) := by
    rw [show 2 * π * y = π ^ 2 * (2 * y / π) by field_simp, sqrt_mul (by positivity),
      sqrt_sq hpi.le]
  rw [this]
  field_simp

/-- **Theorem `cts_window`, the expansion of `Θ`.** `Θ(y) = 1 - √(2y/π) + e(y)`,
`0 ≤ e(y) ≤ 2 √(2y/π) e^{-2/y}`, for all `y ≥ 0`. -/
theorem Theta_expansion {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Theta y - (1 - √(2 * y / π)) ∧
      Theta y - (1 - √(2 * y / π)) ≤ 2 * √(2 * y / π) * exp (-2 / y) := by
  have hpi := pi_pos
  set e : ℝ → ℝ := fun y => Theta y - (1 - √(2 * y / π)) with he
  set g : ℝ → ℝ := fun y => 2 * √(2 * y / π) * exp (-2 / y) with hg
  have ec : ContinuousOn e (Ici 0) := Theta_cont.sub (by fun_prop)
  have ed : ∀ y, 0 < y → HasDerivAt e (1 / √(2 * π * y) * rem y) y := by
    intro y hy
    have := (Theta_deriv hy).sub ((hasDerivAt_const y (1 : ℝ)).sub (sqrt_deriv hy))
    convert this using 1
    rw [oddSum_eq hy]; ring
  have e0 : e 0 = 0 := by simp [he, Theta_zero]
  have g0 : g 0 = 0 := by simp [hg]
  have gd : ∀ y, 0 < y → HasDerivAt g (2 * (1 / √(2 * π * y)) * exp (-2 / y) +
      2 * √(2 * y / π) * (exp (-2 / y) * (2 / y ^ 2))) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => -2 / y) (2 / y ^ 2) y := by
      have := (hasDerivAt_inv hy.ne').const_mul (-2 : ℝ)
      simp only [← div_eq_mul_inv] at this
      convert this using 1; field_simp
    exact ((sqrt_deriv hy).const_mul 2).mul h1.exp
  have gc : ContinuousOn g (Ici 0) := by
    intro y hy
    rcases (show (0 : ℝ) ≤ y from hy).eq_or_lt with rfl | hy
    · rw [ContinuousWithinAt, g0]
      have hb : Tendsto (fun y : ℝ => 2 * √(2 * y / π)) (𝓝[≥] 0) (𝓝 0) := by
        have : ContinuousAt (fun y : ℝ => 2 * √(2 * y / π)) 0 := by fun_prop
        have h := this.tendsto
        simp only [mul_zero, zero_div, sqrt_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hb
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : 0 ≤ y := hy
      refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
      rw [neg_div]; exact neg_nonpos.2 (by positivity)
    · exact (gd y hy).continuousAt.continuousWithinAt
  have m1 : MonotoneOn e (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ec ?_ ?_
    · rw [interior_Ici]; exact fun y hy => (ed y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro y hy
      rw [(ed y hy).deriv]; exact mul_nonneg (by positivity) (rem_bounds hy).1
  have m2 : MonotoneOn (g - e) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (gc.sub ec) ?_ ?_
    · rw [interior_Ici]
      exact fun y hy => ((gd y hy).sub (ed y hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro y hy
      have hy : 0 < y := hy
      rw [((gd y hy).sub (ed y hy)).deriv]
      have h1 := (rem_bounds hy).2
      rw [← neg_div] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / √(2 * π * y))
      have h3 : 0 ≤ 2 * √(2 * y / π) * (exp (-2 / y) * (2 / y ^ 2)) := by positivity
      linarith
  have r1 := m1 self_mem_Ici (show y ∈ Ici 0 from hy) hy
  have r2 := m2 self_mem_Ici (show y ∈ Ici 0 from hy) hy
  rw [e0] at r1
  simp only [Pi.sub_apply, e0, g0, sub_zero] at r2
  exact ⟨r1, by linarith⟩

lemma Theta_pos {y : ℝ} (hy : 0 ≤ y) : 0 < Theta y := by
  have hpi := pi_pos
  exact mul_pos (by positivity) ((summable_Theta hy).tsum_pos (fun n => by positivity) 0
    (by positivity))

lemma Theta_anti {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) : Theta z ≤ Theta y := by
  refine mul_le_mul_of_nonneg_left ((summable_Theta (hy.trans hyz)).tsum_le_tsum (fun n => ?_)
    (summable_Theta hy)) (by positivity)
  refine div_le_div_of_nonneg_right (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_left hyz (by positivity)

lemma Theta_le_one {y : ℝ} (hy : 0 ≤ y) : Theta y ≤ 1 := Theta_zero ▸ Theta_anti le_rfl hy

/-! ### B. A product `∏ (1 - y_i x)` determines the multiset `{y_i}` -/

open Polynomial in
/-- `∏_i (1 - y_i X)`. -/
noncomputable def countPoly (s : Multiset ℝ) : ℝ[X] := (s.map fun y => 1 - C y * X).prod

lemma countPoly_eval (s : Multiset ℝ) (x : ℝ) :
    (countPoly s).eval x = (s.map fun y => 1 - y * x).prod := by
  rw [countPoly, Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun y _ => by simp

open Polynomial in
lemma countPoly_roots {s : Multiset ℝ} (hs : ∀ y ∈ s, 0 < y) :
    (countPoly s).roots = s.map fun y => y⁻¹ := by
  have h1 : ∀ y ∈ s, (1 - C y * X : ℝ[X]) = C (-y) * (X - C y⁻¹) := by
    intro y hy
    have : C y * C y⁻¹ = (1 : ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ (hs y hy).ne', C_1]
    rw [C_neg]; linear_combination (-1 : ℝ[X]) * this
  have h2 : (0 : ℝ[X]) ∉ s.map fun y => 1 - C y * X := by
    intro h
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h
    have := congrArg (Polynomial.eval 0) hy
    simp at this
  rw [countPoly, roots_multiset_prod _ h2, Multiset.bind_map]
  have h3 : ∀ y ∈ s, (1 - C y * X : ℝ[X]).roots = {y⁻¹} := by
    intro y hy
    rw [h1 y hy, roots_C_mul _ (neg_ne_zero.2 (hs y hy).ne'), roots_X_sub_C]
  rw [Multiset.bind_congr h3, Multiset.bind_singleton]

lemma countPoly_inj {s t : Multiset ℝ} (hs : ∀ y ∈ s, 0 < y) (ht : ∀ y ∈ t, 0 < y)
    (h : countPoly s = countPoly t) : s = t := by
  have := congrArg Polynomial.roots h
  rw [countPoly_roots hs, countPoly_roots ht] at this
  exact Multiset.map_injective inv_injective this

/-- **Algebraic core of `cts_reveal` (iii).** If `∏ (1 - y_i x) = ∏ (1 - z_j x)` at infinitely many
`x`, all `y_i, z_j > 0`, then the number of factors and the multisets agree. -/
theorem product_determines {s t : Multiset ℝ} (hs : ∀ y ∈ s, 0 < y) (ht : ∀ y ∈ t, 0 < y)
    {A : Set ℝ} (hA : A.Infinite)
    (h : ∀ x ∈ A, (s.map fun y => 1 - y * x).prod = (t.map fun y => 1 - y * x).prod) :
    s.card = t.card ∧ s = t := by
  have : s = t := countPoly_inj hs ht (Polynomial.eq_of_infinite_eval_eq _ _
    (hA.mono fun x hx => by
      change (countPoly s).eval x = (countPoly t).eval x
      rw [countPoly_eval, countPoly_eval, h x hx]))
  exact ⟨by rw [this], this⟩

/-! ### C. The idle-time curve determines the units -/

/-- `I(r) = ∏_i Θ(y_i² r)`. -/
noncomputable def idle (s : Multiset ℝ) (r : ℝ) : ℝ := (s.map fun y => Theta (y ^ 2 * r)).prod

/-- Smaller than every power of `x` as `x ↓ 0`. -/
def Tiny (f : ℝ → ℝ) : Prop := ∀ N : ℕ, Tendsto (fun x => f x / x ^ N) (𝓝[>] 0) (𝓝 0)

lemma tiny_exp {c : ℝ} (hc : 0 < c) : Tiny fun x => exp (-(c / x ^ 2)) := by
  intro N
  have h1 : Tendsto (fun x : ℝ => c / x ^ 2) (𝓝[>] 0) atTop := by
    have : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_pow (M := ℝ) 2).tendsto 0
        rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact pow_pos (show (0 : ℝ) < x from hx) 2
    exact ((tendsto_inv_nhdsGT_zero.comp this).const_mul_atTop hc).congr fun x => by
      simp [div_eq_mul_inv]
  have h2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h1
  have h3 := h2.const_mul (1 / c ^ N)
  rw [mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    have hx0 := hx.1
    simp only [Function.comp]
    have e : 1 / c ^ N * ((c / x ^ 2) ^ N * exp (-(c / x ^ 2))) =
        exp (-(c / x ^ 2)) / (x ^ 2) ^ N := by
      rw [div_pow]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_left (exp_nonneg _) (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hx.2]) N

lemma tiny_factor {y : ℝ} (hy : 0 < y) :
    Tiny fun x => Theta (y ^ 2 * (π * x ^ 2 / 2)) - (1 - y * x) := by
  have hpi := pi_pos
  intro N
  have h := (tiny_exp (by positivity : 0 < 4 / (π * y ^ 2)) N).const_mul (2 * y)
  rw [mul_zero] at h
  have hx : ∀ x : ℝ, 0 < x → √(2 * (y ^ 2 * (π * x ^ 2 / 2)) / π) = y * x := by
    intro x hx
    rw [show 2 * (y ^ 2 * (π * x ^ 2 / 2)) / π = (y * x) ^ 2 by field_simp, sqrt_sq (by positivity)]
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with x hx0
    have hx0 : 0 < x := hx0
    have := (Theta_expansion (y := y ^ 2 * (π * x ^ 2 / 2)) (by positivity)).1
    rw [hx x hx0] at this
    exact div_nonneg this (by positivity)
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx1
    have hx0 := hx1.1
    have := (Theta_expansion (y := y ^ 2 * (π * x ^ 2 / 2)) (by positivity)).2
    rw [hx x hx0, show -2 / (y ^ 2 * (π * x ^ 2 / 2)) = -(4 / (π * y ^ 2) / x ^ 2) by
      field_simp; norm_num] at this
    rw [← mul_div_assoc (2 * y)]
    refine div_le_div_of_nonneg_right (this.trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)
    nlinarith [hx1.2]

/-- `I(r) = ∏ (1 - y_i x)`, `x = √(2r/π)`, up to terms smaller than every power of `x`. -/
theorem idle_expansion {s : Multiset ℝ} (hs : ∀ y ∈ s, 0 < y) :
    Tiny fun x => idle s (π * x ^ 2 / 2) - (s.map fun y => 1 - y * x).prod := by
  have hpi := pi_pos
  induction s using Multiset.induction with
  | empty => intro N; simp [idle]
  | cons a s ih =>
    have ih := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    have ha := tiny_factor (hs a (Multiset.mem_cons_self a s))
    intro N
    have hb : Tendsto (fun x : ℝ => (s.map fun y => 1 - y * x).prod) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun x : ℝ => (countPoly s).eval x := (countPoly s).continuous
      simp_rw [countPoly_eval] at hc
      have := hc.tendsto 0
      simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hA : Tendsto (fun x : ℝ => Theta (a ^ 2 * (π * x ^ 2 / 2))) (𝓝[>] 0) (𝓝 1) := by
      have h1 := ha 0
      have h2 : Tendsto (fun x : ℝ => 1 - a * x) (𝓝[>] 0) (𝓝 1) := by
        have : ContinuousAt (fun x : ℝ => 1 - a * x) 0 := by fun_prop
        have := this.tendsto
        simp only [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := h1.add h2
      rw [zero_add] at this
      exact this.congr fun x => by simp
    have h := (hA.mul (ih N)).add ((ha N).mul hb)
    rw [mul_zero, zero_mul, add_zero] at h
    refine h.congr fun x => ?_
    simp only [idle, Multiset.map_cons, Multiset.prod_cons]
    ring

/-- A polynomial smaller than every power at `0+` vanishes. -/
lemma poly_tiny {p : Polynomial ℝ} (h : Tiny fun x => p.eval x) : p = 0 := by
  by_contra hp
  obtain ⟨q, hq, hq0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  set m := p.rootMultiplicity 0
  rw [Polynomial.C_0, sub_zero] at hq hq0
  have h1 : Tendsto (fun x : ℝ => q.eval x) (𝓝[>] 0) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => q.eval x) (𝓝[>] 0) (𝓝 0) := by
    refine (h m).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x ≠ 0 := ne_of_gt hx
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      mul_div_cancel_left₀ _ (pow_ne_zero m hx)]
  have h3 := tendsto_nhds_unique h1 h2
  exact hq0 (Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero, h3]))

/-- **Theorem `cts_reveal` (iii).** The function `r ↦ ∏_i Θ(y_i² r)`, on any interval `(0, δ)`,
determines the number `n` of units and the multiset `{y_i}`. -/
theorem idle_determines {s t : Multiset ℝ} (hs : ∀ y ∈ s, 0 < y) (ht : ∀ y ∈ t, 0 < y) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ r ∈ Ioo 0 δ, idle s r = idle t r) : s.card = t.card ∧ s = t := by
  have hpi := pi_pos
  have key : countPoly s - countPoly t = 0 := by
    refine poly_tiny fun N => ?_
    have h1 := (idle_expansion ht N).sub (idle_expansion hs N)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    have hc : ContinuousAt (fun x : ℝ => π * x ^ 2 / 2) 0 := by fun_prop
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), π * x ^ 2 / 2 < δ :=
      (hc.eventually (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hx0
    have hx0 : 0 < x := hx0
    rw [Polynomial.eval_sub, countPoly_eval, countPoly_eval, h _ ⟨by positivity, hx⟩]
    ring
  have : s = t := countPoly_inj hs ht (sub_eq_zero.1 key)
  exact ⟨by rw [this], this⟩

/-! ### D. Volume does not count units; classes by volatility -/

lemma band_pos {τ σ b : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hb : 0 < b) : 0 < band τ σ b :=
  rpow_pos_of_pos (by positivity) _

lemma band_cube {τ σ b : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hb : 0 < b) :
    band τ σ b ^ 3 = 3 * τ * σ ^ 2 / (2 * b) := by
  rw [band, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

/-- `V(τ) = ∑_i σ_i²/(2 h_i(τ))` for units `(σ_i, b_i)`. -/
noncomputable def volumeCurve (s : Multiset (ℝ × ℝ)) (τ : ℝ) : ℝ :=
  (s.map fun p => p.1 ^ 2 / (2 * band τ p.1 p.2)).sum

lemma unit_volume {τ σ b : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hb : 0 < b) :
    σ ^ 2 / (2 * band τ σ b) =
      1 / 2 * (2 / 3 : ℝ) ^ (1 / 3 : ℝ) * τ ^ (-(1 / 3) : ℝ) * (b * σ ^ 4) ^ (1 / 3 : ℝ) := by
  have hB := band_pos hτ hσ hb
  have e : σ ^ 2 / band τ σ b = (2 / 3 * τ⁻¹ * (b * σ ^ 4)) ^ (1 / 3 : ℝ) := by
    have h1 : 0 ≤ σ ^ 2 / band τ σ b := by positivity
    rw [show σ ^ 2 / band τ σ b = ((σ ^ 2 / band τ σ b) ^ 3) ^ (1 / 3 : ℝ) by
      rw [← rpow_natCast (σ ^ 2 / band τ σ b) 3, ← rpow_mul h1]; norm_num]
    congr 1
    rw [div_pow, band_cube hτ hσ hb]
    field_simp
  rw [rpow_neg hτ.le, ← inv_rpow hτ.le, mul_assoc, mul_assoc,
    ← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity),
    ← mul_assoc (2 / 3 : ℝ), ← e]
  field_simp

/-- **Theorem `cts_reveal` (i), formula.** The volume curve is one number times `τ^{-1/3}`. -/
theorem volumeCurve_eq {s : Multiset (ℝ × ℝ)} (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) {τ : ℝ}
    (hτ : 0 < τ) : volumeCurve s τ = 1 / 2 * (2 / 3 : ℝ) ^ (1 / 3 : ℝ) *
      (s.map fun p => (p.2 * p.1 ^ 4) ^ (1 / 3 : ℝ)).sum * τ ^ (-(1 / 3) : ℝ) := by
  rw [volumeCurve, Multiset.map_congr rfl fun p hp => unit_volume hτ (hs p hp).1 (hs p hp).2,
    Multiset.sum_map_mul_left]
  ring

/-- **Theorem `cts_reveal` (i), non-identification.** One unit `(σ, b)` and `n` units `(σ, b/n³)`
have the same volume at every rate, and are different populations when `n ≠ 1`. -/
theorem volume_does_not_count {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    (∀ τ, 0 < τ → volumeCurve {(σ, b)} τ = volumeCurve (Multiset.replicate n (σ, b / n ^ 3)) τ) ∧
      (n ≠ 1 → ({(σ, b)} : Multiset (ℝ × ℝ)) ≠ Multiset.replicate n (σ, b / n ^ 3)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro τ hτ
    rw [volumeCurve_eq (by simp [hσ, hb]) hτ, volumeCurve_eq (fun p hp => by
      rw [Multiset.eq_of_mem_replicate hp]; exact ⟨hσ, by positivity⟩) hτ]
    have : (b / n ^ 3 * σ ^ 4) ^ (1 / 3 : ℝ) = (b * σ ^ 4) ^ (1 / 3 : ℝ) / n := by
      rw [show b / (n : ℝ) ^ 3 * σ ^ 4 = b * σ ^ 4 / n ^ 3 by ring,
        div_rpow (by positivity) (by positivity)]
      congr 1
      rw [← rpow_natCast, ← rpow_mul hn'.le]; norm_num
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, this]
    rw [mul_div_cancel₀ _ hn'.ne']
  · intro h1 h
    have := congrArg Multiset.card h
    simp at this; exact h1 this.symm

/-- `y = σ/h(τ)`. -/
noncomputable def speed (τ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / band τ p.1 p.2

lemma speed_inj {τ : ℝ} (hτ : 0 < τ) {p q : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2)
    (hq : 0 < q.1 ∧ 0 < q.2) (h1 : p.1 = q.1) (h : speed τ p = speed τ q) : p = q := by
  have hb := band_pos hτ hp.1 hp.2
  have hb' := band_pos hτ hq.1 hq.2
  have e : band τ p.1 p.2 = band τ q.1 q.2 := by
    rw [speed, speed, div_eq_div_iff hb.ne' hb'.ne', ← h1] at h
    rw [← h1]; exact (mul_left_cancel₀ hp.1.ne' h).symm
  have e3 := congrArg (· ^ 3) e
  simp only [band_cube hτ hp.1 hp.2, band_cube hτ hq.1 hq.2] at e3
  have h1q := hq.1; have h2 := hp.2; have h2q := hq.2
  rw [h1, div_eq_div_iff (by positivity) (by positivity)] at e3
  have : (3 * τ * q.1 ^ 2 * 2) * q.2 = (3 * τ * q.1 ^ 2 * 2) * p.2 := by linarith
  exact Prod.ext h1 (mul_left_cancel₀ (by positivity) this).symm

/-- **Theorem `cts_reveal` (iii), last sentence, given (ii).** At one known rate `τ`, if for every
volatility `σ` the idle-time curves of the units of volatility `σ` agree, the two populations
`{(σ_i, b_i)}` agree. -/
theorem classes_determine {s t : Multiset (ℝ × ℝ)} (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2)
    (ht : ∀ p ∈ t, 0 < p.1 ∧ 0 < p.2) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ σ r, 0 < r → idle ((s.filter fun p => p.1 = σ).map (speed τ)) r =
      idle ((t.filter fun p => p.1 = σ).map (speed τ)) r) : s = t := by
  have hpos : ∀ u : Multiset (ℝ × ℝ), (∀ p ∈ u, 0 < p.1 ∧ 0 < p.2) → ∀ σ,
      ∀ y ∈ (u.filter fun p => p.1 = σ).map (speed τ), 0 < y := by
    intro u hu σ y hy
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
    have := hu p (Multiset.mem_of_mem_filter hp)
    exact div_pos this.1 (band_pos hτ this.1 this.2)
  have key : ∀ σ, (s.filter fun p => p.1 = σ) = t.filter fun p => p.1 = σ := by
    intro σ
    have h1 := (idle_determines (hpos s hs σ) (hpos t ht σ) one_pos fun r hr => h σ r hr.1).2
    -- `speed τ` is injective on the class: undo it with a left inverse
    set A : Set (ℝ × ℝ) := {p | p.1 = σ ∧ 0 < p.1 ∧ 0 < p.2}
    have hinj : InjOn (speed τ) A := fun p hp q hq e =>
      speed_inj hτ hp.2 hq.2 (hp.1.trans hq.1.symm) e
    have undo : ∀ u : Multiset (ℝ × ℝ), (∀ p ∈ u, 0 < p.1 ∧ 0 < p.2) →
        ((u.filter fun p => p.1 = σ).map (speed τ)).map (Function.invFunOn (speed τ) A) =
          u.filter fun p => p.1 = σ := by
      intro u hu
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (u.filter fun p => p.1 = σ)]
      refine Multiset.map_congr rfl fun p hp => ?_
      have hp' := Multiset.mem_filter.1 hp
      exact hinj.leftInvOn_invFunOn ⟨hp'.2, hu p hp'.1⟩
    rw [← undo s hs, ← undo t ht, h1]
  ext p
  have := congrArg (Multiset.count p) (key p.1)
  rwa [Multiset.count_filter_of_pos (p := fun q : ℝ × ℝ => q.1 = p.1) rfl,
    Multiset.count_filter_of_pos (p := fun q : ℝ × ℝ => q.1 = p.1) rfl] at this

/-! ### E. Independent books: product rule for the idle event and for the netting atom -/

section atoms
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Independent books are all idle in a window with the product of the probabilities. -/
theorem idle_product {κ : Type*} (I : Finset κ) {E : κ → Set Ω} (hE : iIndepSet E P) :
    P (⋂ i ∈ I, E i) = ∏ i ∈ I, P (E i) := hE.meas_biInter I

/-- Two independent flows whose laws have no atom off zero: neither has the sum, and the atoms at zero
multiply. -/
lemma atom_add {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P)
    (aX : ∀ c, c ≠ 0 → P {ω | X ω = c} = 0) (aY : ∀ c, c ≠ 0 → P {ω | Y ω = c} = 0) :
    (∀ c, c ≠ 0 → P {ω | X ω + Y ω = c} = 0) ∧
      P {ω | X ω + Y ω = 0} = P {ω | X ω = 0} * P {ω | Y ω = 0} := by
  -- off a null set, a sum equal to `c` forces one of the flows to be zero
  have key : ∀ c, P {ω | X ω + Y ω = c} = P ({ω | X ω = 0} ∩ {ω | Y ω = c}) +
      P {ω | X ω ≠ 0 ∧ X ω + Y ω = c} := by
    intro c
    rw [← measure_inter_add_sdiff _ (hX (measurableSet_singleton (0 : ℝ)))]
    congr 2
    · ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨a, b⟩; exact ⟨b, by rw [b, zero_add] at a; exact a⟩
      · rintro ⟨a, b⟩; exact ⟨by rw [a, zero_add]; exact b, a⟩
    · ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, ne_eq, and_comm]
  have null : ∀ c, P {ω | X ω ≠ 0 ∧ X ω + Y ω = c} = 0 := by
    intro c
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 + p.2 = c} :=
      ((measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst).inter
        (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const)
    have e : {ω | X ω ≠ 0 ∧ X ω + Y ω = c} =
        (fun ω => (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 + p.2 = c} := rfl
    rw [e, ← Measure.map_apply (hX.prodMk hY) hS,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h,
      Measure.prod_apply_symm hS]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
    by_cases hc : c - y = 0
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro x ⟨h1, h2⟩
      exact h1 (by simp only at h2; linarith)
    · refine measure_mono_null (t := {c - y}) ?_ ?_
      · rintro x ⟨-, h2⟩
        simp only [mem_singleton_iff]; simp only at h2; linarith
      · rw [Measure.map_apply hX (measurableSet_singleton _)]
        exact aX _ hc
  have ind : ∀ c, P ({ω | X ω = 0} ∩ {ω | Y ω = c}) = P {ω | X ω = 0} * P {ω | Y ω = c} := fun c =>
    h.measure_inter_preimage_eq_mul {0} {c} (measurableSet_singleton _) (measurableSet_singleton _)
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [key, null, add_zero, ind, aY c hc, mul_zero]
  · rw [key, null, add_zero, ind]

/-- **Theorem `cts_window` (ii), product rule.** If the period flows `D i` of the books are
independent and none has an atom off zero, the netting atom of the firm is the product of the atoms of
the books, and its flow has no other atom. -/
theorem netting_atom_product {κ : Type*} {D : κ → Ω → ℝ} (hm : ∀ i, Measurable (D i))
    (hD : iIndepFun D P) (ha : ∀ i c, c ≠ 0 → P {ω | D i ω = c} = 0) (I : Finset κ) :
    P {ω | ∑ i ∈ I, D i ω = 0} = ∏ i ∈ I, P {ω | D i ω = 0} ∧
      ∀ c, c ≠ 0 → P {ω | ∑ i ∈ I, D i ω = c} = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun c hc => ?_⟩
    simp [hc.symm]
  | insert i I hi ih =>
    have hind : IndepFun (D i) (fun ω => ∑ j ∈ I, D j ω) P := by
      have := (hD.indepFun_finsetSum_of_notMem hm hi).symm
      simpa only [Finset.sum_fn] using this
    have h := atom_add (hm i) (Finset.measurable_sum I fun j _ => hm j) hind (ha i) ih.2
    simp_rw [Finset.sum_insert hi]
    refine ⟨?_, h.1⟩
    rw [h.2, ih.1, Finset.prod_insert hi]

end atoms

/-! ### F. The locking rate under period billing -/

section rate

lemma one_sub_sum_le (s : Multiset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (h : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1) :
    (0 ≤ (s.map f).prod ∧ (s.map f).prod ≤ 1) ∧
      1 - (s.map fun p => 1 - f p).sum ≤ (s.map f).prod ∧
      (s.map f).prod ≤ exp (-(s.map fun p => 1 - f p).sum) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
    obtain ⟨a0, a1⟩ := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨⟨mul_nonneg a0 h0, by nlinarith⟩, by nlinarith, ?_⟩
    rw [neg_add, exp_add]
    refine mul_le_mul ?_ h3 h0 (exp_nonneg _)
    linarith [add_one_le_exp (-(1 - f a))]

/-- `y(τ)³ = 2bσ/(3τ)`. -/
lemma speed_cube {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    0 < speed τ p ∧ speed τ p ^ 3 = 2 * p.2 * p.1 / (3 * τ) := by
  refine ⟨div_pos hp.1 (band_pos hτ hp.1 hp.2), ?_⟩
  have h1 := hp.1; have h2 := hp.2
  rw [speed, div_pow, band_cube hτ hp.1 hp.2]
  field_simp

lemma speed_compare {τ ρ : ℝ} (hτ : 0 < τ) (h : τ ≤ ρ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    speed ρ p ≤ speed τ p ∧ τ / ρ * speed τ p ≤ speed ρ p := by
  have hρ := hτ.trans_le h
  obtain ⟨a0, a3⟩ := speed_cube hτ hp
  obtain ⟨b0, b3⟩ := speed_cube hρ hp
  have e : speed ρ p ^ 3 = τ / ρ * speed τ p ^ 3 := by rw [a3, b3]; field_simp
  have hq1 : τ / ρ ≤ 1 := (div_le_one hρ).2 h
  have hq0 : 0 < τ / ρ := div_pos hτ hρ
  constructor
  · refine le_of_pow_le_pow_left₀ three_ne_zero a0.le ?_
    rw [e]; exact mul_le_of_le_one_left (by positivity) hq1
  · refine le_of_pow_le_pow_left₀ three_ne_zero b0.le ?_
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (τ / ρ) ^ 3 ≤ (τ / ρ) ^ 1 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
      _ = _ := pow_one _

/-- The netting atom of a period of length `Δ` when the books `(σ_i, b_i)` use their optimal bands at
the rate `τ`: `∏_i Θ(σ_i² Δ/h_i(τ)²)`. -/
noncomputable def atom (s : Multiset (ℝ × ℝ)) (Δ τ : ℝ) : ℝ := idle (s.map (speed τ)) Δ

variable {s : Multiset (ℝ × ℝ)} {Δ : ℝ}

lemma atom_eq (τ : ℝ) : atom s Δ τ = (s.map fun p => Theta (speed τ p ^ 2 * Δ)).prod := by
  rw [atom, idle, Multiset.map_map]; rfl

lemma atom_pos (hΔ : 0 ≤ Δ) (τ : ℝ) : 0 < atom s Δ τ := by
  rw [atom_eq]
  refine Multiset.prod_induction (0 < ·) _ (fun a b => mul_pos) one_pos fun a ha => ?_
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 ha
  exact Theta_pos (by positivity)

lemma atom_bounds (hΔ : 0 ≤ Δ) (τ : ℝ) :
    atom s Δ τ ≤ 1 ∧
      1 - (s.map fun p => 1 - Theta (speed τ p ^ 2 * Δ)).sum ≤ atom s Δ τ ∧
      atom s Δ τ ≤ exp (-(s.map fun p => 1 - Theta (speed τ p ^ 2 * Δ)).sum) := by
  have h := one_sub_sum_le s (fun p => Theta (speed τ p ^ 2 * Δ)) fun p _ =>
    ⟨(Theta_pos (by positivity)).le, Theta_le_one (by positivity)⟩
  rw [atom_eq]; exact ⟨h.1.2, h.2⟩

lemma atom_mono (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (hΔ : 0 ≤ Δ) {τ ρ : ℝ} (hτ : 0 < τ)
    (h : τ ≤ ρ) : atom s Δ τ ≤ atom s Δ ρ := by
  rw [atom_eq, atom_eq]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun p _ => (Theta_pos (by positivity)).le)
    fun p hp => Theta_anti (by positivity) ?_
  have h0 := (speed_cube (hτ.trans_le h) (hs p hp)).1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le (speed_compare hτ h (hs p hp)).1 2) hΔ

lemma level_strictMono (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (hΔ : 0 ≤ Δ) {τ ρ : ℝ} (hτ : 0 < τ)
    (h : τ < ρ) : τ * atom s Δ τ < ρ * atom s Δ ρ :=
  mul_lt_mul h (atom_mono hs hΔ hτ h.le) (atom_pos hΔ τ) (hτ.trans h).le

lemma atom_cont (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (hΔ : 0 ≤ Δ) :
    ContinuousOn (atom s Δ) (Ioi 0) := by
  have h1 : ∀ p ∈ s, ContinuousOn (fun τ => Theta (speed τ p ^ 2 * Δ)) (Ioi 0) := by
    intro p hp
    have hb : Continuous fun τ => band τ p.1 p.2 := by
      unfold V77ContinuousNetting.band
      exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
    have hsp : ContinuousOn (fun τ => speed τ p) (Ioi 0) :=
      continuousOn_const.div hb.continuousOn fun τ hτ => (band_pos hτ (hs p hp).1 (hs p hp).2).ne'
    exact Theta_cont.comp ((hsp.pow 2).mul continuousOn_const) fun τ _ => by
      simp only [mem_Ici]; positivity
  have h2 : atom s Δ = fun τ => (s.map fun p => Theta (speed τ p ^ 2 * Δ)).prod := by
    ext τ; exact atom_eq τ
  rw [h2]
  exact continuousOn_multiset_prod s h1

/-- **Theorem `cts_window` (iii), existence and uniqueness.** For `ḡ > 0` the equation
`τ ∏_i Θ(σ_i²Δ/h_i(τ)²) = ḡ` has exactly one root `τ_N > 0`. -/
theorem tauN_exists_unique (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (hΔ : 0 ≤ Δ) {g : ℝ} (hg : 0 < g) :
    ∃! τ, 0 < τ ∧ τ * atom s Δ τ = g := by
  have ha := atom_pos (s := s) hΔ g
  have h1 : g ≤ g / atom s Δ g :=
    (le_div_iff₀ ha).2 (mul_le_of_le_one_right hg.le (atom_bounds hΔ g).1)
  have hsub : Icc g (g / atom s Δ g) ⊆ Ioi 0 := fun τ hτ => hg.trans_le hτ.1
  have hc : ContinuousOn (fun τ => τ * atom s Δ τ) (Icc g (g / atom s Δ g)) :=
    continuousOn_id.mul ((atom_cont hs hΔ).mono hsub)
  have h2 : g ∈ Icc (g * atom s Δ g) (g / atom s Δ g * atom s Δ (g / atom s Δ g)) := by
    refine ⟨mul_le_of_le_one_right hg.le (atom_bounds hΔ g).1, ?_⟩
    calc g = g / atom s Δ g * atom s Δ g := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (atom_mono hs hΔ hg h1) (by positivity)
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc h1 hc h2
  refine ⟨τ, ⟨hsub hτ, e⟩, fun ρ hρ => ?_⟩
  rcases lt_trichotomy ρ τ with h | h | h
  · exact absurd (hρ.2.trans e.symm) (level_strictMono hs hΔ hρ.1 h).ne
  · exact h
  · exact absurd (hρ.2.trans e.symm) (level_strictMono hs hΔ (hsub hτ) h).ne'

/-- **Theorem `cts_window` (iii), the threshold.** Dormant strategies `k` with unit profits `G k ≤ ḡ`,
one of them equal to `ḡ`, each locked iff `G k ≤ τ · atom`, are all locked iff `τ ≥ τ_N`. -/
theorem all_locked_iff (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (hΔ : 0 ≤ Δ) {g tN : ℝ} (hN : 0 < tN)
    (e : tN * atom s Δ tN = g) {κ : Type*} {G : κ → ℝ} (hG : ∀ k, G k ≤ g) (hex : ∃ k, G k = g)
    {τ : ℝ} (hτ : 0 < τ) : (∀ k, G k ≤ τ * atom s Δ τ) ↔ tN ≤ τ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hex
    by_contra hc
    have := level_strictMono hs hΔ hτ (not_le.1 hc)
    linarith [h k]
  · intro h k
    refine (hG k).trans ?_
    rcases h.eq_or_lt with rfl | h
    · exact e.ge
    · rw [← e]; exact (level_strictMono hs hΔ hN h).le

/-- **Theorem `cts_window` (iii), the expansion.**
`τ_N = ḡ (1 + √(2Δ/π) ∑_i σ_i/h_i(ḡ)) + O(Δ)` as `Δ ↓ 0`, with explicit constants. -/
theorem tauN_expansion (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) {g : ℝ} (hg : 0 < g) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ Δ, 0 < Δ → Δ ≤ δ → ∀ t, 0 < t → t * atom s Δ t = g →
      |t - g * (1 + √(2 * Δ / π) * (s.map fun p => p.1 / band g p.1 p.2).sum)| ≤ C * Δ := by
  have hpi := pi_pos
  set A := (s.map fun p => speed g p).sum with hA
  set B := (s.map fun p => speed g p ^ 3).sum with hB
  have hA0 : 0 ≤ A := Multiset.sum_nonneg fun a ha => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
    exact (speed_cube hg (hs p hp)).1.le
  have hB0 : 0 ≤ B := Multiset.sum_nonneg fun a ha => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
    exact pow_nonneg (speed_cube hg (hs p hp)).1.le 3
  refine ⟨g * (2 * A ^ 2 + B), min 1 (1 / (4 * A ^ 2 + 1)), by positivity, ?_⟩
  intro Δ hΔ hδ t ht e
  change |t - g * (1 + √(2 * Δ / π) * A)| ≤ _
  set x := √(2 * Δ / π) with hx
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hx2 : x ^ 2 ≤ Δ := by
    rw [hx, sq_sqrt (by positivity), div_le_iff₀ hpi]; nlinarith [two_le_pi]
  have hΔ1 : Δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := by nlinarith
  have hxA : x * A ≤ 1 / 2 := by
    have h1 : Δ * (4 * A ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hδ.trans (min_le_right _ _))
    have h2 : (x * A) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hx2 (sq_nonneg A)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h2
  obtain ⟨a1, a2, a3⟩ := atom_bounds (s := s) hΔ.le t
  have ha := atom_pos (s := s) hΔ.le t
  set a := atom s Δ t
  set Q := (s.map fun p => 1 - Theta (speed t p ^ 2 * Δ)).sum with hQ
  have hgt : g ≤ t := by rw [← e]; exact mul_le_of_le_one_right ht.le a1
  have hroot : ∀ p ∈ s, √(2 * (speed t p ^ 2 * Δ) / π) = speed t p * x := by
    intro p hp
    rw [show 2 * (speed t p ^ 2 * Δ) / π = speed t p ^ 2 * (2 * Δ / π) by ring,
      sqrt_mul (by positivity), sqrt_sq (speed_cube ht (hs p hp)).1.le]
  -- `Q ≤ xA`, hence `a ≥ 1 - xA`
  have hQle : Q ≤ x * A := by
    rw [hQ, hA, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun p hp => ?_
    have h1 := (Theta_expansion (y := speed t p ^ 2 * Δ) (by positivity)).1
    rw [hroot p hp] at h1
    have h2 := mul_le_mul_of_nonneg_right (speed_compare hg hgt (hs p hp)).1 hx0
    linarith
  have ha' : 1 - x * A ≤ a := by linarith
  have hratio : g / t = a := by rw [← e]; field_simp
  -- `Q ≥ xA(1 - xA) - ΔB`
  have hQge : x * A * (1 - x * A) - Δ * B ≤ Q := by
    have h1 : (s.map fun p => x * (1 - x * A) * speed g p - Δ * speed g p ^ 3).sum ≤ Q := by
      refine Multiset.sum_map_le_sum_map _ _ fun p hp => ?_
      have hy0 := (speed_cube ht (hs p hp)).1
      have hy0' := (speed_cube hg (hs p hp)).1
      obtain ⟨c1, c2⟩ := speed_compare hg hgt (hs p hp)
      rw [hratio] at c2
      have h2 := (Theta_expansion (y := speed t p ^ 2 * Δ) (by positivity)).2
      rw [hroot p hp] at h2
      set y := speed t p
      set z := speed g p
      have hu : 0 < y ^ 2 * Δ := by positivity
      have h3 : 2 * exp (-2 / (y ^ 2 * Δ)) ≤ y ^ 2 * Δ := by
        have h4 : 2 / (y ^ 2 * Δ) ≤ exp (2 / (y ^ 2 * Δ)) :=
          (by linarith : 2 / (y ^ 2 * Δ) ≤ 2 / (y ^ 2 * Δ) + 1).trans (add_one_le_exp _)
        rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        calc (2 : ℝ) = y ^ 2 * Δ * (2 / (y ^ 2 * Δ)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 hu.le
      have h5 : 2 * (y * x) * exp (-2 / (y ^ 2 * Δ)) ≤ Δ * z ^ 3 := by
        calc 2 * (y * x) * exp (-2 / (y ^ 2 * Δ)) = (y * x) * (2 * exp (-2 / (y ^ 2 * Δ))) := by ring
          _ ≤ (y * x) * (y ^ 2 * Δ) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = x * (Δ * y ^ 3) := by ring
          _ ≤ 1 * (Δ * y ^ 3) := mul_le_mul_of_nonneg_right hx1 (by positivity)
          _ ≤ Δ * z ^ 3 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le c1 3) hΔ.le
      have h6 : x * (1 - x * A) * z ≤ y * x := by
        have h7 : (1 - x * A) * z ≤ y := (mul_le_mul_of_nonneg_right ha' hy0'.le).trans c2
        nlinarith [mul_le_mul_of_nonneg_left h7 hx0]
      linarith
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left] at h1
    linarith
  rw [abs_le]
  constructor
  · -- lower bound: `t ≥ g e^Q ≥ g (1 + Q)`
    have h1 : g * (1 + Q) ≤ t := by
      have h2 : a * exp Q ≤ 1 := by
        calc a * exp Q ≤ exp (-Q) * exp Q := mul_le_mul_of_nonneg_right a3 (exp_nonneg _)
          _ = 1 := by rw [← exp_add]; simp
      calc g * (1 + Q) ≤ g * exp Q :=
            mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp Q]) hg.le
        _ = t * (a * exp Q) := by rw [← e]; ring
        _ ≤ t := mul_le_of_le_one_right ht.le h2
    have h3 : g * (x * A * (1 - x * A) - Δ * B) ≤ g * Q := mul_le_mul_of_nonneg_left hQge hg.le
    have h4 : g * (x ^ 2 * A ^ 2) ≤ g * (Δ * A ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx2 (sq_nonneg A)) hg.le
    have h5 : 0 ≤ g * (Δ * A ^ 2) := by positivity
    nlinarith
  · -- upper bound: `t ≤ g/(1 - xA) ≤ g (1 + xA + 2x²A²)`
    have h1 : t * (1 - x * A) ≤ g := by
      rw [← e]; exact mul_le_mul_of_nonneg_left ha' ht.le
    have hz0 : 0 ≤ x * A := mul_nonneg hx0 hA0
    have h2 : 1 ≤ (1 - x * A) * (1 + x * A + 2 * (x * A) ^ 2) := by nlinarith [sq_nonneg (x * A)]
    have h3 : t ≤ g * (1 + x * A + 2 * (x * A) ^ 2) := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * ((1 - x * A) * (1 + x * A + 2 * (x * A) ^ 2)) := mul_le_mul_of_nonneg_left h2 ht.le
        _ = t * (1 - x * A) * (1 + x * A + 2 * (x * A) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : g * (x ^ 2 * A ^ 2) ≤ g * (Δ * A ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx2 (sq_nonneg A)) hg.le
    have h5 : 0 ≤ g * (Δ * B) := by positivity
    nlinarith

/-- For identical books the atom is `Θ^M`; it falls exponentially in the number of books. -/
theorem identical_books (y Δ : ℝ) (M : ℕ) (hy : 0 < y) (hΔ : 0 < Δ) :
    idle (Multiset.replicate M y) Δ = Theta (y ^ 2 * Δ) ^ M ∧ Theta (y ^ 2 * Δ) < 1 := by
  refine ⟨by simp [idle], ?_⟩
  have h0 : 0 < y ^ 2 * Δ := by positivity
  have hanti : StrictAntiOn Theta (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) Theta_cont fun z hz => ?_
    rw [interior_Ici] at hz
    have hz : 0 < z := hz
    rw [(Theta_deriv hz).deriv, neg_neg_iff_pos]
    refine Summable.tsum_pos ?_ (fun n => exp_nonneg _) 0 (exp_pos _)
    refine (odd_even (by positivity : 0 < π ^ 2 / 8 * z)).1.congr fun n => ?_
    congr 1; ring
  rw [← Theta_zero]
  exact hanti self_mem_Ici h0.le h0

end rate

end V77IdleCount

#print axioms V77IdleCount.Theta_expansion
#print axioms V77IdleCount.product_determines
#print axioms V77IdleCount.idle_expansion
#print axioms V77IdleCount.idle_determines
#print axioms V77IdleCount.volumeCurve_eq
#print axioms V77IdleCount.volume_does_not_count
#print axioms V77IdleCount.classes_determine
#print axioms V77IdleCount.idle_product
#print axioms V77IdleCount.netting_atom_product
#print axioms V77IdleCount.identical_books
#print axioms V77IdleCount.tauN_exists_unique
#print axioms V77IdleCount.all_locked_iff
#print axioms V77IdleCount.tauN_expansion
