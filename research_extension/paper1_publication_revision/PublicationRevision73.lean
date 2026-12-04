import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Paper 1, revision 73: Proposition S5.2 (`prop:tagged`), a finite-sample bound for the tagged estimator

Online Supplement, Proposition `prop:tagged`: with class-tagged flow reported with noise,
`ũ_t = r ũ_{t-1} + w x_t + e_t`, `e_t = ε_t - r ε_{t-1}`, and the just-identified instrumental-variables estimator
of `(r, w)` with instruments `(x_{t-1}, x_t)` has an error that does not depend on the spacing of the groups'
memory rates. The paper proves a limiting normal law from the ergodic theorem and a martingale central limit
theorem; neither limit theorem is in Lean. This file proves a bound that holds at every sample size.

The price path `x_0, …, x_T` is fixed: the reporting noise is independent of the price path, so the bound is the
conditional statement given the path. The noise has `E[ε_s ε_t] = σ_f² 1{s = t}` (independent centred noise with
variance `σ_f²` is a special case; no Gaussian assumption). The estimator solves the two normal equations
`∑ Z_t (ũ_t, x_{t+1}) β = ∑ Z_t ũ_{t+1}`, `Z_t = (x_t, x_{t+1})`, `t = 0, …, T-1`.

* `lin_second_moment`, `lin_tail`: `E[(∑ c_t ε_t)²] = σ_f² ∑ c_t²`, and Chebyshev's bound.
* `iv_solves_normal_equations`: `ivRate`, `ivWeight` solve the normal equations when their determinant is nonzero.
* `iv_error_algebra`: the error of the estimator in terms of four linear statistics of the noise.
* `prop_tagged_finite_sample`: with `M = ∑_{t<T} (x_t² + x_{t+1}²)`, `D̄` the determinant of the instrument matrix
  without reporting noise, and any `λ > 0` with `4 σ_f² M ≤ η λ²` and `4 λ M ≤ |D̄|`: with probability at least
  `1 - η` the determinant is nonzero, `|r̂ - r| ≤ 4 (1 + |r|) λ M / |D̄|` and
  `|ŵ - w| ≤ 2 (1 + |r|) λ (|A₁₁| + |A₂₁| + 2λ) / |D̄|`.
* `prop_tagged_finite_sample_explicit`: the same with `λ = 2 σ_f (M/η)^{1/2}`.

With `M`, `A₁₁`, `A₂₁` of order `T` and `D̄` of order `T²` both errors are of order `(η T)^{-1/2}`. No quantity in
the bound involves another group's memory rate except through the price path.
-/

namespace Paper1Revision73

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Linear statistics of the reporting noise -/

/-- The square of a linear statistic of the noise is integrable. -/
theorem lin_sq_integrable (P : Measure Ω) (ε : ℕ → Ω → ℝ) (hL2 : ∀ t, MemLp (ε t) 2 P) (c : ℕ → ℝ) (n : ℕ) :
    Integrable (fun ω => (∑ t ∈ range n, c t * ε t ω) ^ 2) P := by
  have e : (fun ω => (∑ t ∈ range n, c t * ε t ω) ^ 2) =
      fun ω => ∑ s ∈ range n, ∑ t ∈ range n, (c s * c t) * (ε s ω * ε t ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    ((hL2 s).integrable_mul (hL2 t)).const_mul _

/-- **Second moment of a linear statistic**: `E[(∑_{t<n} c_t ε_t)²] = σ_f² ∑_{t<n} c_t²`. -/
theorem lin_second_moment (P : Measure Ω) (ε : ℕ → Ω → ℝ) (σf2 : ℝ) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (∑ t ∈ range n, c t * ε t ω) ^ 2 ∂P = σf2 * ∑ t ∈ range n, c t ^ 2 := by
  have e : (fun ω => (∑ t ∈ range n, c t * ε t ω) ^ 2) =
      fun ω => ∑ s ∈ range n, ∑ t ∈ range n, (c s * c t) * (ε s ω * ε t ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have hint : ∀ s t, Integrable (fun ω => (c s * c t) * (ε s ω * ε t ω)) P := fun s t =>
    ((hL2 s).integrable_mul (hL2 t)).const_mul _
  rw [e, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hint s t]
  have h1 : ∀ s ∈ range n, ∫ ω, ∑ t ∈ range n, (c s * c t) * (ε s ω * ε t ω) ∂P = σf2 * c s ^ 2 := by
    intro s hs
    rw [integral_finsetSum _ fun t _ => hint s t]
    have h2 : ∀ t ∈ range n, ∫ ω, (c s * c t) * (ε s ω * ε t ω) ∂P = if s = t then c s * c t * σf2 else 0 := by
      intro t _
      rw [integral_const_mul, horth]
      by_cases hst : s = t <;> simp [hst]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
    simp only [hs, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl h1, Finset.mul_sum]

/-- **Chebyshev's bound for a linear statistic**: `P(|∑ c_t ε_t| ≥ λ) ≤ σ_f² ∑ c_t² / λ²`. -/
theorem lin_tail (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf2 : ℝ)
    (hL2 : ∀ t, MemLp (ε t) 2 P) (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0)
    (c : ℕ → ℝ) (n : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    P.real {ω | lam ≤ |∑ t ∈ range n, c t * ε t ω|} ≤ σf2 * (∑ t ∈ range n, c t ^ 2) / lam ^ 2 := by
  have hsub : {ω | lam ≤ |∑ t ∈ range n, c t * ε t ω|} ⊆
      {ω | lam ^ 2 ≤ (∑ t ∈ range n, c t * ε t ω) ^ 2} := by
    intro ω hω
    have h1 : lam ≤ |∑ t ∈ range n, c t * ε t ω| := hω
    have h2 := pow_le_pow_left₀ hlam.le h1 2
    rwa [sq_abs] at h2
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun ω => sq_nonneg (∑ t ∈ range n, c t * ε t ω))
    (lin_sq_integrable P ε hL2 c n) (lam ^ 2)
  rw [lin_second_moment P ε σf2 hL2 horth c n] at hm
  have h3 := measureReal_mono (μ := P) hsub
  rw [le_div_iff₀ (by positivity)]
  calc P.real {ω | lam ≤ |∑ t ∈ range n, c t * ε t ω|} * lam ^ 2
      ≤ P.real {ω | lam ^ 2 ≤ (∑ t ∈ range n, c t * ε t ω) ^ 2} * lam ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = lam ^ 2 * P.real {ω | lam ^ 2 ≤ (∑ t ∈ range n, c t * ε t ω) ^ 2} := by ring
    _ ≤ σf2 * ∑ t ∈ range n, c t ^ 2 := hm

/-! ### The estimator -/

/-- `∑_{t<T} x_t²`. -/
def m0 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t ^ 2

/-- `∑_{t<T} x_t x_{t+1}`. -/
def s12 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t * x (t + 1)

/-- `∑_{t<T} x_{t+1}²`. -/
def s22 (x : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x (t + 1) ^ 2

/-- `∑_{t<T} x_t u_t`, with the true flow `u`. -/
def a11 (x u : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x t * u t

/-- `∑_{t<T} x_{t+1} u_t`. -/
def a21 (x u : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, x (t + 1) * u t

/-- The determinant of the instrument matrix without reporting noise. -/
def dbar (x u : ℕ → ℝ) (T : ℕ) : ℝ := a11 x u T * s22 x T - s12 x T * a21 x u T

/-- `∑ x_t ũ_t`, with the reported flow `ũ_t = u_t + ε_t`. -/
def ivS11 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, x t * (u t + ε t ω)

/-- `∑ x_{t+1} ũ_t`. -/
def ivS21 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, x (t + 1) * (u t + ε t ω)

/-- `∑ x_t ũ_{t+1}`. -/
def ivH1 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range T, x t * (u (t + 1) + ε (t + 1) ω)

/-- `∑ x_{t+1} ũ_{t+1}`. -/
def ivH2 (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range T, x (t + 1) * (u (t + 1) + ε (t + 1) ω)

/-- The determinant of the sample instrument matrix `∑ Z_t (ũ_t, x_{t+1})`. -/
def ivDet (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ivS11 x u ε T ω * s22 x T - s12 x T * ivS21 x u ε T ω

/-- The instrumental-variables estimate of the memory rate `r`. -/
def ivRate (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (ivH1 x u ε T ω * s22 x T - s12 x T * ivH2 x u ε T ω) / ivDet x u ε T ω

/-- The instrumental-variables estimate of the weight `w`. -/
def ivWeight (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (ivS11 x u ε T ω * ivH2 x u ε T ω - ivS21 x u ε T ω * ivH1 x u ε T ω) / ivDet x u ε T ω

/-- The estimates solve the two normal equations `∑ Z_t (ũ_t, x_{t+1}) β = ∑ Z_t ũ_{t+1}`. -/
theorem iv_solves_normal_equations (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω)
    (hdet : ivDet x u ε T ω ≠ 0) :
    ivS11 x u ε T ω * ivRate x u ε T ω + s12 x T * ivWeight x u ε T ω = ivH1 x u ε T ω ∧
      ivS21 x u ε T ω * ivRate x u ε T ω + s22 x T * ivWeight x u ε T ω = ivH2 x u ε T ω := by
  unfold ivRate ivWeight
  obtain ⟨d, hd⟩ : ∃ d, d = ivDet x u ε T ω := ⟨_, rfl⟩
  rw [← hd] at hdet ⊢
  have hd' : d = ivS11 x u ε T ω * s22 x T - s12 x T * ivS21 x u ε T ω := hd
  constructor
  · field_simp
    rw [hd']; ring
  · field_simp
    rw [hd']; ring

theorem ivS11_eq (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ivS11 x u ε T ω = a11 x u T + ∑ t ∈ range T, x t * ε t ω := by
  unfold ivS11 a11
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem ivS21_eq (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ivS21 x u ε T ω = a21 x u T + ∑ t ∈ range T, x (t + 1) * ε t ω := by
  unfold ivS21 a21
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem ivH1_eq (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (r w : ℝ)
    (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (ω : Ω) :
    ivH1 x u ε T ω = r * a11 x u T + w * s12 x T + ∑ t ∈ range T, x t * ε (t + 1) ω := by
  unfold ivH1 a11 s12
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [hu t]; ring

theorem ivH2_eq (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (r w : ℝ)
    (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (ω : Ω) :
    ivH2 x u ε T ω = r * a21 x u T + w * s22 x T + ∑ t ∈ range T, x (t + 1) * ε (t + 1) ω := by
  unfold ivH2 a21 s22
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [hu t]; ring

theorem abs_s12_le (x : ℕ → ℝ) (T : ℕ) : |s12 x T| ≤ m0 x T + s22 x T := by
  unfold s12 m0 s22
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (x t - x (t + 1)), sq_nonneg (x t + x (t + 1)), sq_nonneg (x t), sq_nonneg (x (t + 1))]

/-! ### The error in terms of four noise statistics -/

/-- **The algebra of the estimation error.** `n₁ = ∑ x_t ε_t`, `n₂ = ∑ x_{t+1} ε_t`, `p₁ = ∑ x_t ε_{t+1}`,
`p₂ = ∑ x_{t+1} ε_{t+1}`, each at most `λ` in absolute value, and `4 λ M ≤ |D̄|`. Then the sample determinant is
nonzero and the two errors obey the stated bounds. -/
theorem iv_error_algebra (a11 a21 s12 s22 M n1 n2 p1 p2 r w lam : ℝ)
    (hs22 : 0 ≤ s22) (hs22M : s22 ≤ M) (hs12 : |s12| ≤ M) (hlam : 0 < lam)
    (hn1 : |n1| ≤ lam) (hn2 : |n2| ≤ lam) (hp1 : |p1| ≤ lam) (hp2 : |p2| ≤ lam)
    (hD0 : a11 * s22 - s12 * a21 ≠ 0) (hD : 4 * lam * M ≤ |a11 * s22 - s12 * a21|) :
    (a11 + n1) * s22 - s12 * (a21 + n2) ≠ 0 ∧
    |((r * a11 + w * s12 + p1) * s22 - s12 * (r * a21 + w * s22 + p2)) /
        ((a11 + n1) * s22 - s12 * (a21 + n2)) - r| ≤
      4 * (1 + |r|) * lam * M / |a11 * s22 - s12 * a21| ∧
    |((a11 + n1) * (r * a21 + w * s22 + p2) - (a21 + n2) * (r * a11 + w * s12 + p1)) /
        ((a11 + n1) * s22 - s12 * (a21 + n2)) - w| ≤
      2 * (1 + |r|) * lam * (|a11| + |a21| + 2 * lam) / |a11 * s22 - s12 * a21| := by
  obtain ⟨Dbar, hDbar⟩ : ∃ D, D = a11 * s22 - s12 * a21 := ⟨_, rfl⟩
  obtain ⟨det, hdet⟩ : ∃ d, d = (a11 + n1) * s22 - s12 * (a21 + n2) := ⟨_, rfl⟩
  rw [← hDbar] at hD0 hD ⊢
  rw [← hdet]
  have hM0 : 0 ≤ M := hs22.trans hs22M
  have hDpos : 0 < |Dbar| := abs_pos.mpr hD0
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have habs_mul : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun a b A B ha hb => by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hsub : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    have h := abs_add_le a (-b)
    rwa [abs_neg, ← sub_eq_add_neg] at h
  have hs22abs : |s22| ≤ M := by rw [abs_of_nonneg hs22]; exact hs22M
  have hpert : |n1 * s22 - s12 * n2| ≤ 2 * lam * M := by
    have h1 := habs_mul n1 s22 lam M hn1 hs22abs
    have h2 := habs_mul s12 n2 M lam hs12 hn2
    have h3 := hsub (n1 * s22) (s12 * n2)
    linarith
  have hDle : |Dbar| ≤ 2 * |det| := by
    have h1 : Dbar = det - (n1 * s22 - s12 * n2) := by rw [hdet, hDbar]; ring
    have h2 : |Dbar| ≤ |det| + |n1 * s22 - s12 * n2| := by
      rw [h1]; exact hsub _ _
    linarith
  have hdetpos : 0 < |det| := by linarith
  have hdet0 : det ≠ 0 := abs_pos.mp hdetpos
  have hG1 : |p1 - r * n1| ≤ (1 + |r|) * lam := by
    have h1 := habs_mul r n1 |r| lam le_rfl hn1
    have h2 := hsub p1 (r * n1)
    linarith
  have hG2 : |p2 - r * n2| ≤ (1 + |r|) * lam := by
    have h1 := habs_mul r n2 |r| lam le_rfl hn2
    have h2 := hsub p2 (r * n2)
    linarith
  refine ⟨hdet0, ?_, ?_⟩
  · have hnum : ((r * a11 + w * s12 + p1) * s22 - s12 * (r * a21 + w * s22 + p2)) / det - r =
        ((p1 - r * n1) * s22 - s12 * (p2 - r * n2)) / det := by
      field_simp
      rw [hdet]; ring
    have hnumle : |(p1 - r * n1) * s22 - s12 * (p2 - r * n2)| ≤ 2 * ((1 + |r|) * lam) * M := by
      have h1 := habs_mul (p1 - r * n1) s22 _ M hG1 hs22abs
      have h2 := habs_mul s12 (p2 - r * n2) M _ hs12 hG2
      have h3 := hsub ((p1 - r * n1) * s22) (s12 * (p2 - r * n2))
      linarith
    rw [hnum, abs_div, div_le_div_iff₀ hdetpos hDpos]
    calc |(p1 - r * n1) * s22 - s12 * (p2 - r * n2)| * |Dbar|
        ≤ (2 * ((1 + |r|) * lam) * M) * (2 * |det|) :=
          mul_le_mul hnumle hDle (abs_nonneg _) (by positivity)
      _ = 4 * (1 + |r|) * lam * M * |det| := by ring
  · have hnum : ((a11 + n1) * (r * a21 + w * s22 + p2) - (a21 + n2) * (r * a11 + w * s12 + p1)) / det - w =
        ((a11 + n1) * (p2 - r * n2) - (a21 + n2) * (p1 - r * n1)) / det := by
      field_simp
      rw [hdet]; ring
    have hS11 : |a11 + n1| ≤ |a11| + lam := (abs_add_le _ _).trans (by linarith)
    have hS21 : |a21 + n2| ≤ |a21| + lam := (abs_add_le _ _).trans (by linarith)
    have hnumle : |(a11 + n1) * (p2 - r * n2) - (a21 + n2) * (p1 - r * n1)| ≤
        (|a11| + |a21| + 2 * lam) * ((1 + |r|) * lam) := by
      have h1 := habs_mul (a11 + n1) (p2 - r * n2) _ _ hS11 hG2
      have h2 := habs_mul (a21 + n2) (p1 - r * n1) _ _ hS21 hG1
      have h3 := hsub ((a11 + n1) * (p2 - r * n2)) ((a21 + n2) * (p1 - r * n1))
      have e : (|a11| + lam) * ((1 + |r|) * lam) + (|a21| + lam) * ((1 + |r|) * lam) =
          (|a11| + |a21| + 2 * lam) * ((1 + |r|) * lam) := by ring
      linarith
    rw [hnum, abs_div, div_le_div_iff₀ hdetpos hDpos]
    calc |(a11 + n1) * (p2 - r * n2) - (a21 + n2) * (p1 - r * n1)| * |Dbar|
        ≤ ((|a11| + |a21| + 2 * lam) * ((1 + |r|) * lam)) * (2 * |det|) :=
          mul_le_mul hnumle hDle (abs_nonneg _) (by positivity)
      _ = 2 * (1 + |r|) * lam * (|a11| + |a21| + 2 * lam) * |det| := by ring

/-! ### The finite-sample bound -/

/-- **Proposition `prop:tagged`, finite-sample form.** A fixed price path `x`, the true flow
`u_{t+1} = r u_t + w x_{t+1}`, reported with noise `ε` that has `E[ε_s ε_t] = σ_f² 1{s = t}`. Let
`M = ∑_{t<T} (x_t² + x_{t+1}²)` and `D̄` the determinant of the instrument matrix without reporting noise. For any
`λ > 0` with `4 σ_f² M ≤ η λ²` and `4 λ M ≤ |D̄|`, outside an event of probability at most `η` the sample
determinant is nonzero, `|r̂ - r| ≤ 4 (1 + |r|) λ M / |D̄|` and
`|ŵ - w| ≤ 2 (1 + |r|) λ (|A₁₁| + |A₂₁| + 2λ) / |D̄|`. -/
theorem prop_tagged_finite_sample (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf2 : ℝ)
    (hL2 : ∀ t, MemLp (ε t) 2 P) (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf2 else 0)
    (x u : ℕ → ℝ) (r w : ℝ) (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (T : ℕ)
    (η lam : ℝ) (hlam : 0 < lam) (hlamdef : 4 * σf2 * (m0 x T + s22 x T) ≤ η * lam ^ 2)
    (hD0 : dbar x u T ≠ 0) (hD : 4 * lam * (m0 x T + s22 x T) ≤ |dbar x u T|) :
    P.real {ω | ¬ (ivDet x u ε T ω ≠ 0 ∧
        |ivRate x u ε T ω - r| ≤ 4 * (1 + |r|) * lam * (m0 x T + s22 x T) / |dbar x u T| ∧
        |ivWeight x u ε T ω - w| ≤
          2 * (1 + |r|) * lam * (|a11 x u T| + |a21 x u T| + 2 * lam) / |dbar x u T|)} ≤ η := by
  have hL2' : ∀ t, MemLp (ε (t + 1)) 2 P := fun t => hL2 (t + 1)
  have horth' : ∀ s t, ∫ ω, ε (s + 1) ω * ε (t + 1) ω ∂P = if s = t then σf2 else 0 := fun s t => by
    rw [horth]
    simp only [Nat.add_right_cancel_iff]
  have hm0 : 0 ≤ m0 x T := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hs22 : 0 ≤ s22 x T := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hσ : 0 ≤ σf2 := by
    have h := horth 0 0
    simp only [↓reduceIte] at h
    rw [← h]
    exact integral_nonneg fun ω => mul_self_nonneg _
  have hq : ∀ q : ℝ, q ≤ m0 x T + s22 x T → σf2 * q / lam ^ 2 ≤ η / 4 := fun q hqM => by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hqM hσ
    linarith
  have t1 : P.real {ω | lam ≤ |∑ t ∈ range T, x t * ε t ω|} ≤ η / 4 :=
    (lin_tail P ε σf2 hL2 horth x T lam hlam).trans (hq (m0 x T) (by linarith))
  have t2 : P.real {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε t ω|} ≤ η / 4 :=
    (lin_tail P ε σf2 hL2 horth (fun t => x (t + 1)) T lam hlam).trans (hq (s22 x T) (by linarith))
  have t3 : P.real {ω | lam ≤ |∑ t ∈ range T, x t * ε (t + 1) ω|} ≤ η / 4 :=
    (lin_tail P (fun t => ε (t + 1)) σf2 hL2' horth' x T lam hlam).trans (hq (m0 x T) (by linarith))
  have t4 : P.real {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε (t + 1) ω|} ≤ η / 4 :=
    (lin_tail P (fun t => ε (t + 1)) σf2 hL2' horth' (fun t => x (t + 1)) T lam hlam).trans
      (hq (s22 x T) (by linarith))
  have hbad : P.real ({ω | lam ≤ |∑ t ∈ range T, x t * ε t ω|} ∪
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε t ω|} ∪ {ω | lam ≤ |∑ t ∈ range T, x t * ε (t + 1) ω|} ∪
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε (t + 1) ω|}) ≤ η := by
    have u1 := measureReal_union_le (μ := P) ({ω | lam ≤ |∑ t ∈ range T, x t * ε t ω|} ∪
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε t ω|} ∪ {ω | lam ≤ |∑ t ∈ range T, x t * ε (t + 1) ω|})
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε (t + 1) ω|}
    have u2 := measureReal_union_le (μ := P) ({ω | lam ≤ |∑ t ∈ range T, x t * ε t ω|} ∪
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε t ω|}) {ω | lam ≤ |∑ t ∈ range T, x t * ε (t + 1) ω|}
    have u3 := measureReal_union_le (μ := P) {ω | lam ≤ |∑ t ∈ range T, x t * ε t ω|}
      {ω | lam ≤ |∑ t ∈ range T, x (t + 1) * ε t ω|}
    linarith
  refine (measureReal_mono ?_).trans hbad
  intro ω hω
  by_contra hB
  apply hω
  have h1 : |∑ t ∈ range T, x t * ε t ω| ≤ lam := by
    by_contra h
    exact hB (Or.inl (Or.inl (Or.inl (not_le.mp h).le)))
  have h2 : |∑ t ∈ range T, x (t + 1) * ε t ω| ≤ lam := by
    by_contra h
    exact hB (Or.inl (Or.inl (Or.inr (not_le.mp h).le)))
  have h3 : |∑ t ∈ range T, x t * ε (t + 1) ω| ≤ lam := by
    by_contra h
    exact hB (Or.inl (Or.inr (not_le.mp h).le))
  have h4 : |∑ t ∈ range T, x (t + 1) * ε (t + 1) ω| ≤ lam := by
    by_contra h
    exact hB (Or.inr (not_le.mp h).le)
  have key := iv_error_algebra (a11 x u T) (a21 x u T) (s12 x T) (s22 x T) (m0 x T + s22 x T)
    (∑ t ∈ range T, x t * ε t ω) (∑ t ∈ range T, x (t + 1) * ε t ω) (∑ t ∈ range T, x t * ε (t + 1) ω)
    (∑ t ∈ range T, x (t + 1) * ε (t + 1) ω) r w lam hs22 (by linarith) (abs_s12_le x T) hlam h1 h2 h3 h4 hD0 hD
  unfold ivRate ivWeight ivDet
  rw [ivS11_eq, ivS21_eq, ivH1_eq x u ε T r w hu, ivH2_eq x u ε T r w hu]
  exact key

/-- **Proposition `prop:tagged`, finite-sample form with the explicit threshold** `λ = 2 σ_f (M/η)^{1/2}`: if
`8 σ_f (M/η)^{1/2} M ≤ |D̄|`, then outside an event of probability at most `η` the estimator is defined,
`|r̂ - r| ≤ 8 (1 + |r|) σ_f (M/η)^{1/2} M / |D̄|` and
`|ŵ - w| ≤ 4 (1 + |r|) σ_f (M/η)^{1/2} (|A₁₁| + |A₂₁| + 4 σ_f (M/η)^{1/2}) / |D̄|`. -/
theorem prop_tagged_finite_sample_explicit (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf : ℝ)
    (hσf : 0 < σf) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (horth : ∀ s t, ∫ ω, ε s ω * ε t ω ∂P = if s = t then σf ^ 2 else 0)
    (x u : ℕ → ℝ) (r w : ℝ) (hu : ∀ t, u (t + 1) = r * u t + w * x (t + 1)) (T : ℕ) (η : ℝ) (hη : 0 < η)
    (hD0 : dbar x u T ≠ 0)
    (hD : 8 * σf * Real.sqrt ((m0 x T + s22 x T) / η) * (m0 x T + s22 x T) ≤ |dbar x u T|) :
    P.real {ω | ¬ (ivDet x u ε T ω ≠ 0 ∧
        |ivRate x u ε T ω - r| ≤
          8 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) * (m0 x T + s22 x T) / |dbar x u T| ∧
        |ivWeight x u ε T ω - w| ≤
          4 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) *
            (|a11 x u T| + |a21 x u T| + 4 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) / |dbar x u T|)} ≤ η := by
  have hm0 : 0 ≤ m0 x T := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hs22 : 0 ≤ s22 x T := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hMpos : 0 < m0 x T + s22 x T := by
    by_contra hM
    have hM' : m0 x T + s22 x T ≤ 0 := not_lt.mp hM
    have hs0 : s22 x T = 0 := by linarith
    have hs12 : s12 x T = 0 := abs_eq_zero.mp (le_antisymm ((abs_s12_le x T).trans hM') (abs_nonneg _))
    exact hD0 (by unfold dbar; rw [hs0, hs12]; ring)
  have hsq : Real.sqrt ((m0 x T + s22 x T) / η) ^ 2 = (m0 x T + s22 x T) / η :=
    Real.sq_sqrt (by positivity)
  have hsqpos : 0 < Real.sqrt ((m0 x T + s22 x T) / η) := Real.sqrt_pos.mpr (by positivity)
  have h := prop_tagged_finite_sample P ε (σf ^ 2) hL2 horth x u r w hu T η
    (2 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) (by positivity)
    (by
      rw [mul_pow, mul_pow, hsq]
      have e : η * (2 ^ 2 * σf ^ 2 * ((m0 x T + s22 x T) / η)) = 4 * σf ^ 2 * (m0 x T + s22 x T) := by
        field_simp; ring
      rw [e])
    hD0 (by linarith)
  refine (measureReal_mono ?_).trans h
  intro ω hω hgood
  apply hω
  obtain ⟨g1, g2, g3⟩ := hgood
  refine ⟨g1, ?_, ?_⟩
  · calc |ivRate x u ε T ω - r|
        ≤ 4 * (1 + |r|) * (2 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) * (m0 x T + s22 x T) / |dbar x u T| := g2
      _ = 8 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) * (m0 x T + s22 x T) / |dbar x u T| := by ring
  · calc |ivWeight x u ε T ω - w|
        ≤ 2 * (1 + |r|) * (2 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) *
            (|a11 x u T| + |a21 x u T| + 2 * (2 * σf * Real.sqrt ((m0 x T + s22 x T) / η))) / |dbar x u T| := g3
      _ = 4 * (1 + |r|) * σf * Real.sqrt ((m0 x T + s22 x T) / η) *
            (|a11 x u T| + |a21 x u T| + 4 * σf * Real.sqrt ((m0 x T + s22 x T) / η)) / |dbar x u T| := by ring

end

end Paper1Revision73
