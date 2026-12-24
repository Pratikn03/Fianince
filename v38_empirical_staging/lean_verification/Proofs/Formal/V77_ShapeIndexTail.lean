import Mathlib
import Proofs.Formal.V77_ShapeIndexFull

/-!
# V77_ShapeIndexTail: Completion of `S-prop:shape_index(iv)`

Completes the remaining steps of `S-prop:shape_index(iv)` from
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex`
(lines 4476–4541), building on `Proofs.Formal.V77_ShapeIndex` and
`Proofs.Formal.V77_ShapeIndexFull`:

1. **Parseval `L¹` tail (`eq:shape_L1`)**:
   - `C²` regularity of `charFunInt p` and `ψ_n(t) = (2 cos t - 2) χ(t)^n`,
   - pointwise bound `‖ψ_n''(t)‖ ≤ C (1 + n t² + n² t⁴) exp(-c' n t²)` for `n ≥ 3`, `|t| ≤ π`,
   - `L²` bound `∫_{-π}^π ‖ψ_n''(t)‖² dt ≤ C₂ / √n`,
   - Parseval's identity on `AddCircle (2π)` (`tsum_sq_fourierCoeff`) giving
     `∑' y : ℤ, y⁴ (Δ²μ_n(y))² ≤ C₂ / (2π √n)`,
   - Cauchy–Schwarz tail bound and combination with `llt_second_diff` (`eq:shape_llt`) to prove
     `σ_n ∑' y : ℤ, (σ_n + |y|) |Δ²μ_n(y) - σ_n⁻³ φ''(y / σ_n)| → 0` (`shape_L1`).
2. **Step 2 upper bound (`prop_shape_index_iv_upper`)**:
   - `limsup_{n → ∞} σ_n ι_n(𝒳) ≤ 2 φ(1)` for any `𝒳 ⊆ ℝ` with `0 ∉ 𝒳` and `±1 ∈ 𝒳`.
3. **Step 3 lower bound (`shape_star`) & full `S-prop:shape_index(iv)` (`prop_shape_index_iv`)**:
   - Small lots (`1 ≤ j ≤ η σ_n`): uniform Riemann-sum convergence of `σ_n Δ²G_n(k)` to
     `h(k/σ_n)` and telescoping via `small_lots_telescope`.
   - Middle lots (`η σ_n ≤ j ≤ 4 σ_n`): uniform convergence `G_n(j)/σ_n → g(j/σ_n)` via
     `llt_lattice_uniform` and finite second moment `E[(U_n/σ_n)²] = 1`, plus strict
     monotonicity of `g(ζ) = E[T₀(Z + ζ)]` on `[0, ∞)`.
   - Large lots (`j ≥ 4 σ_n`): via `large_lots_bound`.
   - Combined `σ_n ι_n(𝒳) → 2 φ(1)`, `ι_n(𝒳) / p_n → 2 e^{-1/2}`, and threshold charges
     `τ_n |n| 1_{|n| ≥ σ_n}` locking `𝒳 = ℤ \ {0}` at `τ_n = g σ_n (1 + o(1)) / (2 φ(1))`.

## Status & Differences from printed statements
- **`S-prop:shape_index(iv)`**: `FULL`.
  - Hypotheses match the printed statement: `p : ℤ → ℝ` with `0 ≤ p k`, `HasSum p 1`,
    mean `0`, variance `σ² > 0`, maximal span `1`, and (for the lower bound and ratio)
    symmetry `p(-k) = p k` and `𝒳 = {x : ℝ | ∃ j : ℤ, j ≠ 0 ∧ x = (j : ℝ)}`.
  - For the middle-lots uniform convergence `G_n(j)/σ_n - g(j/σ_n) → 0`, we use the
    uniform lattice local limit theorem (`llt_lattice_uniform`) together with the second-moment
    tail bound `E[(U_n/σ_n)²] = 1` instead of abstract weak convergence + Skorokhod/Prokhorov.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace V77ShapeIndexTail

open V77ShapeIndex V77ShapeIndexFull

/-! ## Section 1: Parseval `L¹` tail (`eq:shape_L1`) -/

section ParsevalTail

private lemma norm_cexp_I_mul_mul_int (t : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))‖ = 1 := by
  have h : Complex.I * (t : ℂ) * (k : ℂ) = (((t * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- First-moment summability from finite second moment. -/
lemma summable_abs_mul_of_hasSum_sq {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {v : ℝ} (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) v) :
    Summable (fun k : ℤ => |(k : ℝ)| * p k) := by
  refine (hp_sum.summable.add hvar.summable).of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (hp_nn k)) (fun k => ?_)
  have h1 : |(k : ℝ)| ≤ 1 + (k : ℝ) ^ 2 := by
    have : 0 ≤ (|(k : ℝ)| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (k : ℝ)]
  calc |(k : ℝ)| * p k ≤ (1 + (k : ℝ) ^ 2) * p k :=
        mul_le_mul_of_nonneg_right h1 (hp_nn k)
    _ = p k + (k : ℝ) ^ 2 * p k := by ring

/-- First derivative of `charFunInt p`. -/
noncomputable def charFunIntDeriv1 (p : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, (Complex.I * (k : ℂ)) * (p k : ℂ) * Complex.exp (Complex.I * t * k)

/-- Second derivative of `charFunInt p`. -/
noncomputable def charFunIntDeriv2 (p : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, (-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * t * k)

lemma charFunIntDeriv1_continuous {p : ℤ → ℝ}
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|)) :
    Continuous (charFunIntDeriv1 p) := by
  refine continuous_tsum (fun k => by fun_prop) hp1 (fun k t => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]

lemma charFunIntDeriv2_continuous {p : ℤ → ℝ}
    (hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|)) :
    Continuous (charFunIntDeriv2 p) := by
  refine continuous_tsum (fun k => by fun_prop) hp2 (fun k t => ?_)
  rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one, sq_abs]

lemma charFunIntDeriv1_periodic (p : ℤ → ℝ) :
    Function.Periodic (charFunIntDeriv1 p) (2 * Real.pi) := by
  intro t
  dsimp [charFunIntDeriv1]
  refine tsum_congr fun k => ?_
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) := by
    have : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
        Complex.I * (t : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

lemma charFunIntDeriv2_periodic (p : ℤ → ℝ) :
    Function.Periodic (charFunIntDeriv2 p) (2 * Real.pi) := by
  intro t
  dsimp [charFunIntDeriv2]
  refine tsum_congr fun k => ?_
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) := by
    have : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
        Complex.I * (t : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

lemma charFunInt_hasDerivAt {p : ℤ → ℝ}
    (hp0 : Summable (fun k : ℤ => |p k|))
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|)) (t : ℝ) :
    HasDerivAt (charFunInt p) (charFunIntDeriv1 p t) t := by
  have hterm : ∀ k : ℤ, ∀ x : ℝ,
      HasDerivAt (fun s : ℝ => (p k : ℂ) * Complex.exp (Complex.I * s * k))
        ((Complex.I * (k : ℂ)) * (p k : ℂ) * Complex.exp (Complex.I * x * k)) x := by
    intro k x
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) * (k : ℂ)) (Complex.I * (k : ℂ)) x := by
      simpa [mul_assoc] using ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).mul_const (k : ℂ)
    convert h1.cexp.const_mul (p k : ℂ) using 1
    ring
  have hbound : ∀ k : ℤ, ∀ x : ℝ,
      ‖(Complex.I * (k : ℂ)) * (p k : ℂ) * Complex.exp (Complex.I * x * k)‖ ≤
        |(k : ℝ)| * |p k| := by
    intro k x
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]
  have hs0 : Summable (fun k : ℤ => (p k : ℂ) * Complex.exp (Complex.I * t * k)) :=
    summable_charFunInt_term hp0 t
  exact hasDerivAt_tsum hp1 hterm hbound hs0 t

lemma charFunIntDeriv1_hasDerivAt {p : ℤ → ℝ}
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|))
    (hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|)) (t : ℝ) :
    HasDerivAt (charFunIntDeriv1 p) (charFunIntDeriv2 p t) t := by
  have hterm : ∀ k : ℤ, ∀ x : ℝ,
      HasDerivAt (fun s : ℝ => (Complex.I * (k : ℂ)) * (p k : ℂ) * Complex.exp (Complex.I * s * k))
        ((-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * x * k)) x := by
    intro k x
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) * (k : ℂ)) (Complex.I * (k : ℂ)) x := by
      simpa [mul_assoc] using ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).mul_const (k : ℂ)
    have h2 := h1.cexp.const_mul ((Complex.I * (k : ℂ)) * (p k : ℂ))
    convert h2 using 1
    rw [mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, ← mul_assoc,
      show Complex.I * (k : ℂ) * (p k : ℂ) * (Complex.I * (k : ℂ)) =
        (Complex.I ^ 2) * (k : ℂ) ^ 2 * (p k : ℂ) by ring,
      Complex.I_sq]
    ring
  have hbound : ∀ k : ℤ, ∀ x : ℝ,
      ‖(-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * x * k)‖ ≤
        (k : ℝ) ^ 2 * |p k| := by
    intro k x
    rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one, sq_abs]
  have hs0 : Summable (fun k : ℤ => (Complex.I * (k : ℂ)) * (p k : ℂ) * Complex.exp (Complex.I * t * k)) := by
    refine Summable.of_norm (hp1.congr fun k => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_mul_int, mul_one]
  exact hasDerivAt_tsum hp2 hterm hbound hs0 t

lemma charFunIntDeriv1_zero {p : ℤ → ℝ}
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0) :
    charFunIntDeriv1 p 0 = 0 := by
  dsimp [charFunIntDeriv1]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [show (fun k : ℤ => Complex.I * (k : ℂ) * (p k : ℂ)) =
      fun k : ℤ => Complex.I * (((k : ℝ) * p k : ℝ) : ℂ) by ext k; push_cast; ring]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, hmean.tsum_eq, Complex.ofReal_zero, mul_zero]

lemma charFunIntDeriv2_norm_le {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    {σ : ℝ} (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (t : ℝ) :
    ‖charFunIntDeriv2 p t‖ ≤ σ ^ 2 := by
  dsimp [charFunIntDeriv2]
  have hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * p k) := hvar.summable
  have hterm : Summable (fun k : ℤ => ‖(-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * t * k)‖) := by
    refine hp2.congr fun k => ?_
    rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn k),
      norm_cexp_I_mul_mul_int, mul_one, sq_abs]
  calc ‖∑' k : ℤ, (-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * t * k)‖
      ≤ ∑' k : ℤ, ‖(-(k : ℂ) ^ 2) * (p k : ℂ) * Complex.exp (Complex.I * t * k)‖ :=
        norm_tsum_le_tsum_norm hterm
    _ = ∑' k : ℤ, (k : ℝ) ^ 2 * p k := by
        refine tsum_congr fun k => ?_
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_intCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn k),
          norm_cexp_I_mul_mul_int, mul_one, sq_abs]
    _ = σ ^ 2 := hvar.tsum_eq

lemma charFunIntDeriv1_norm_le {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (t : ℝ) :
    ‖charFunIntDeriv1 p t‖ ≤ σ ^ 2 * |t| := by
  have hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|) :=
    (summable_abs_mul_of_hasSum_sq hp_nn hp_sum hvar).congr fun k => by
      rw [abs_of_nonneg (hp_nn k)]
  have hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|) :=
    hvar.summable.congr fun k => by rw [abs_of_nonneg (hp_nn k)]
  have hftc : charFunIntDeriv1 p t = ∫ u in (0 : ℝ)..t, charFunIntDeriv2 p u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => charFunIntDeriv1_hasDerivAt hp1 hp2 u)
      ((charFunIntDeriv2_continuous hp2).intervalIntegrable 0 t)
    rw [charFunIntDeriv1_zero hmean, sub_zero] at h
    exact h.symm
  rw [hftc]
  calc ‖∫ u in (0 : ℝ)..t, charFunIntDeriv2 p u‖
      ≤ |∫ u in (0 : ℝ)..t, ‖charFunIntDeriv2 p u‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ ≤ |∫ u in (0 : ℝ)..t, (σ ^ 2 : ℝ)| := by
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)),
            abs_of_nonneg (intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _))]
          exact intervalIntegral.integral_mono_on ht
            ((charFunIntDeriv2_continuous hp2).norm.intervalIntegrable 0 t)
            (continuous_const.intervalIntegrable 0 t)
            (fun u _ => charFunIntDeriv2_norm_le hp_nn hvar u)
        · have htl : t ≤ 0 := le_of_not_ge ht
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (f := fun _ : ℝ => σ ^ 2),
            abs_neg, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg htl (fun _ _ => norm_nonneg _)),
            abs_of_nonneg (intervalIntegral.integral_nonneg htl (fun _ _ => sq_nonneg _))]
          exact intervalIntegral.integral_mono_on htl
            ((charFunIntDeriv2_continuous hp2).norm.intervalIntegrable t 0)
            (continuous_const.intervalIntegrable t 0)
            (fun u _ => charFunIntDeriv2_norm_le hp_nn hvar u)
    _ = σ ^ 2 * |t| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_mul,
          abs_of_nonneg (sq_nonneg σ), mul_comm]

/-- `ψ_n(t) = (2 cos t - 2) χ(t)^n`. -/
noncomputable def psiN (p : ℤ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((2 * Real.cos t - 2 : ℝ) : ℂ) * charFunInt p t ^ n

/-- First derivative of `ψ_n`. -/
noncomputable def psiNDeriv1 (p : ℤ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((-2 * Real.sin t : ℝ) : ℂ) * charFunInt p t ^ n +
    ((2 * Real.cos t - 2 : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t)

/-- Second derivative of `ψ_n` (for `n ≥ 2`). -/
noncomputable def psiNDeriv2 (p : ℤ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n +
    2 * ((-2 * Real.sin t : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t) +
    ((2 * Real.cos t - 2 : ℝ) : ℂ) *
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2 +
        (n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t)

lemma psiN_periodic (p : ℤ → ℝ) (n : ℕ) :
    Function.Periodic (psiN p n) (2 * Real.pi) := by
  intro t
  dsimp [psiN]
  rw [Real.cos_add_two_pi, charFunInt_periodic]

lemma psiNDeriv1_periodic (p : ℤ → ℝ) (n : ℕ) :
    Function.Periodic (psiNDeriv1 p n) (2 * Real.pi) := by
  intro t
  dsimp [psiNDeriv1]
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi, charFunInt_periodic, charFunIntDeriv1_periodic]

lemma psiNDeriv2_periodic (p : ℤ → ℝ) (n : ℕ) :
    Function.Periodic (psiNDeriv2 p n) (2 * Real.pi) := by
  intro t
  dsimp [psiNDeriv2]
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi, charFunInt_periodic,
    charFunIntDeriv1_periodic, charFunIntDeriv2_periodic]

lemma psiNDeriv2_continuous {p : ℤ → ℝ}
    (hp0 : Summable (fun k : ℤ => |p k|))
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|))
    (hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|)) (n : ℕ) :
    Continuous (psiNDeriv2 p n) := by
  have h0 := charFunInt_continuous hp0
  have h1 := charFunIntDeriv1_continuous hp1
  have h2 := charFunIntDeriv2_continuous hp2
  unfold psiNDeriv2
  fun_prop

lemma psiN_hasDerivAt {p : ℤ → ℝ}
    (hp0 : Summable (fun k : ℤ => |p k|))
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|))
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (psiN p n) (psiNDeriv1 p n t) t := by
  have hw : HasDerivAt (fun s : ℝ => ((2 * Real.cos s - 2 : ℝ) : ℂ))
      ((-2 * Real.sin t : ℝ) : ℂ) t := by
    have h := (((Real.hasDerivAt_cos t).const_mul 2).sub_const 2).ofReal_comp
    convert h using 1
    push_cast; ring
  have hpow : HasDerivAt (fun s : ℝ => charFunInt p s ^ n)
      ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t) t := by
    convert (charFunInt_hasDerivAt hp0 hp1 t).pow n using 1
  exact hw.mul hpow

lemma psiNDeriv1_hasDerivAt {p : ℤ → ℝ}
    (hp0 : Summable (fun k : ℤ => |p k|))
    (hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|))
    (hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|))
    {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (psiNDeriv1 p n) (psiNDeriv2 p n t) t := by
  have hw1 : HasDerivAt (fun s : ℝ => ((-2 * Real.sin s : ℝ) : ℂ))
      ((-2 * Real.cos t : ℝ) : ℂ) t := by
    have h := ((Real.hasDerivAt_sin t).const_mul (-2)).ofReal_comp
    convert h using 1
  have hw : HasDerivAt (fun s : ℝ => ((2 * Real.cos s - 2 : ℝ) : ℂ))
      ((-2 * Real.sin t : ℝ) : ℂ) t := by
    have h := (((Real.hasDerivAt_cos t).const_mul 2).sub_const 2).ofReal_comp
    convert h using 1
    push_cast; ring
  have hpow : HasDerivAt (fun s : ℝ => charFunInt p s ^ n)
      ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t) t := by
    convert (charFunInt_hasDerivAt hp0 hp1 t).pow n using 1
  have hpow1 : HasDerivAt (fun s : ℝ => charFunInt p s ^ (n - 1))
      (((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t) t := by
    have h := (charFunInt_hasDerivAt hp0 hp1 t).pow (n - 1)
    rw [show n - 1 - 1 = n - 2 by omega] at h
    exact h
  have hd1 : HasDerivAt (fun s : ℝ => charFunIntDeriv1 p s) (charFunIntDeriv2 p t) t :=
    charFunIntDeriv1_hasDerivAt hp1 hp2 t
  have hprod : HasDerivAt (fun s : ℝ => (n : ℂ) * charFunInt p s ^ (n - 1) * charFunIntDeriv1 p s)
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2 +
        (n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t) t := by
    have h := (hpow1.const_mul (n : ℂ)).mul hd1
    convert h using 1; ring
  have htot := (hw1.mul hpow).add (hw.mul hprod)
  have hfn1 : ((fun s : ℝ => ((-2 * Real.sin s : ℝ) : ℂ)) * (fun s : ℝ => charFunInt p s ^ n) +
      (fun s : ℝ => ((2 * Real.cos s - 2 : ℝ) : ℂ)) *
        (fun s : ℝ => (n : ℂ) * charFunInt p s ^ (n - 1) * charFunIntDeriv1 p s)) =
      psiNDeriv1 p n := by
    ext s; rfl
  rw [hfn1] at htot
  convert htot using 1
  dsimp [psiNDeriv2]; ring

/-- Pointwise bound on `‖ψ_n''(t)‖` on `[-π, π]` for `n ≥ 3`. -/
lemma psiNDeriv2_norm_le {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ n : ℕ, 3 ≤ n → ∀ t ∈ Icc (-Real.pi) Real.pi,
      ‖psiNDeriv2 p n t‖ ≤ C * (1 + (n : ℝ) * t ^ 2 + (n : ℝ) ^ 2 * t ^ 4) *
        Real.exp (-c' * (n : ℝ) * t ^ 2) := by
  obtain ⟨c, hc_pos, hc_bd⟩ := charFunInt_norm_exp_bound hp_nn hp_sum hσ hmean hvar hspan
  refine ⟨2 + 5 * σ ^ 2 + σ ^ 4, c / 3, by positivity, by positivity, fun n hn t ht => ?_⟩
  have hchi : ‖charFunInt p t‖ ≤ Real.exp (-c * t ^ 2) := hc_bd t ht
  have hd1 : ‖charFunIntDeriv1 p t‖ ≤ σ ^ 2 * |t| :=
    charFunIntDeriv1_norm_le hp_nn hp_sum hmean hvar t
  have hd2 : ‖charFunIntDeriv2 p t‖ ≤ σ ^ 2 := charFunIntDeriv2_norm_le hp_nn hvar t
  have hw0 : |2 * Real.cos t - 2| ≤ t ^ 2 := abs_two_cos_sub_two_le_sq t
  have hw1 : |-2 * Real.sin t| ≤ 2 * |t| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
  have hw2 : |-2 * Real.cos t| ≤ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one t]
  have hpow_le : ∀ m : ℕ, n - 2 ≤ m → ‖charFunInt p t‖ ^ m ≤ Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
    intro m hm
    calc ‖charFunInt p t‖ ^ m
        ≤ (Real.exp (-c * t ^ 2)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hchi m
      _ = Real.exp ((m : ℝ) * (-c * t ^ 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          have hm1 : (n : ℝ) / 3 ≤ (m : ℝ) := by
            have h1 : (n : ℝ) ≤ 3 * ((n - 2 : ℕ) : ℝ) := by
              have : n ≤ 3 * (n - 2) := by omega
              exact_mod_cast this
            have h2 : ((n - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hct2 : 0 ≤ c * t ^ 2 := mul_nonneg hc_pos.le (sq_nonneg t)
          nlinarith
  have hE1 : ‖((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n‖ ≤
      2 * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul hw2 (hpow_le n (by omega)) (by positivity) (by positivity)
  have hE2 : ‖2 * ((-2 * Real.sin t : ℝ) : ℂ) *
      ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t)‖ ≤
      4 * σ ^ 2 * ((n : ℝ) * t ^ 2) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
    calc 2 * |-2 * Real.sin t| * ((n : ℝ) * ‖charFunInt p t‖ ^ (n - 1) * ‖charFunIntDeriv1 p t‖)
        ≤ 2 * (2 * |t|) * ((n : ℝ) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) * (σ ^ 2 * |t|)) := by
          gcongr
          exact hpow_le (n - 1) (by omega)
      _ = 4 * σ ^ 2 * ((n : ℝ) * t ^ 2) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
          rw [← sq_abs t]; ring
  have hE3 : ‖((2 * Real.cos t - 2 : ℝ) : ℂ) *
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2)‖ ≤
      σ ^ 4 * ((n : ℝ) ^ 2 * t ^ 4) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow]
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc |2 * Real.cos t - 2| *
          ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ‖charFunInt p t‖ ^ (n - 2) * ‖charFunIntDeriv1 p t‖ ^ 2)
        ≤ t ^ 2 * ((n : ℝ) * (n : ℝ) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) * (σ ^ 2 * |t|) ^ 2) := by
          gcongr
          exact hpow_le (n - 2) le_rfl
      _ = σ ^ 4 * ((n : ℝ) ^ 2 * t ^ 4) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
          rw [mul_pow, sq_abs]; ring
  have hE4 : ‖((2 * Real.cos t - 2 : ℝ) : ℂ) *
      ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t)‖ ≤
      σ ^ 2 * ((n : ℝ) * t ^ 2) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, norm_pow]
    calc |2 * Real.cos t - 2| * ((n : ℝ) * ‖charFunInt p t‖ ^ (n - 1) * ‖charFunIntDeriv2 p t‖)
        ≤ t ^ 2 * ((n : ℝ) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) * σ ^ 2) := by
          gcongr
          exact hpow_le (n - 1) (by omega)
      _ = σ ^ 2 * ((n : ℝ) * t ^ 2) * Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by ring
  dsimp [psiNDeriv2]
  have hsplit : ((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n +
      2 * ((-2 * Real.sin t : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t) +
      ((2 * Real.cos t - 2 : ℝ) : ℂ) *
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2 +
          (n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t) =
      (((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n +
      2 * ((-2 * Real.sin t : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t)) +
      (((2 * Real.cos t - 2 : ℝ) : ℂ) *
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2) +
      ((2 * Real.cos t - 2 : ℝ) : ℂ) *
        ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t)) := by ring
  rw [hsplit]
  calc ‖(((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n +
        2 * ((-2 * Real.sin t : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t)) +
        (((2 * Real.cos t - 2 : ℝ) : ℂ) *
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2) +
        ((2 * Real.cos t - 2 : ℝ) : ℂ) *
          ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t))‖
      ≤ (‖((-2 * Real.cos t : ℝ) : ℂ) * charFunInt p t ^ n‖ +
        ‖2 * ((-2 * Real.sin t : ℝ) : ℂ) * ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv1 p t)‖) +
        (‖((2 * Real.cos t - 2 : ℝ) : ℂ) *
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * charFunInt p t ^ (n - 2) * charFunIntDeriv1 p t ^ 2)‖ +
        ‖((2 * Real.cos t - 2 : ℝ) : ℂ) *
          ((n : ℂ) * charFunInt p t ^ (n - 1) * charFunIntDeriv2 p t)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (2 + 5 * σ ^ 2 * ((n : ℝ) * t ^ 2) + σ ^ 4 * ((n : ℝ) ^ 2 * t ^ 4)) *
          Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
          linarith
    _ ≤ (2 + 5 * σ ^ 2 + σ ^ 4) * (1 + (n : ℝ) * t ^ 2 + (n : ℝ) ^ 2 * t ^ 4) *
          Real.exp (-(c / 3) * (n : ℝ) * t ^ 2) := by
          have hnt2 : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
          have hnt4 : 0 ≤ (n : ℝ) ^ 2 * t ^ 4 := by positivity
          have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
          have hσ4 : 0 ≤ σ ^ 4 := pow_nonneg hσ.le 4
          gcongr
          nlinarith

/-- `L²` bound on `ψ_n''` over `[-π, π]`: `∫_{-π}^π ‖ψ_n''(t)‖² dt ≤ C₂ / √n` for `n ≥ 3`. -/
lemma psiNDeriv2_l2_le {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 3 ≤ n →
      ∫ t in (-Real.pi)..Real.pi, ‖psiNDeriv2 p n t‖ ^ 2 ≤ C₂ / Real.sqrt n := by
  obtain ⟨C, c', hC, hc', hpt⟩ := psiNDeriv2_norm_le hp_nn hp_sum hσ hmean hvar hspan
  have hp0 : Summable (fun k : ℤ => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|) :=
    (summable_abs_mul_of_hasSum_sq hp_nn hp_sum hvar).congr fun k => by
      rw [abs_of_nonneg (hp_nn k)]
  have hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|) :=
    hvar.summable.congr fun k => by rw [abs_of_nonneg (hp_nn k)]
  let J : ℝ := 3 * C ^ 2 * ((∫ s : ℝ, (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2)) + 1)
  have hi0 : Integrable (fun s : ℝ => |s| ^ 0 * Real.exp (-(2 * c') * s ^ 2)) volume :=
    integrable_pow_abs_mul_exp_neg_sq (by linarith) 0
  have hi4 : Integrable (fun s : ℝ => |s| ^ 4 * Real.exp (-(2 * c') * s ^ 2)) volume :=
    integrable_pow_abs_mul_exp_neg_sq (by linarith) 4
  have hi8 : Integrable (fun s : ℝ => |s| ^ 8 * Real.exp (-(2 * c') * s ^ 2)) volume :=
    integrable_pow_abs_mul_exp_neg_sq (by linarith) 8
  have hJ_int : Integrable (fun s : ℝ => (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2)) volume := by
    have hfn : (fun s : ℝ => (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2)) =
        fun s => (|s| ^ 0 * Real.exp (-(2 * c') * s ^ 2) + |s| ^ 4 * Real.exp (-(2 * c') * s ^ 2)) +
          |s| ^ 8 * Real.exp (-(2 * c') * s ^ 2) := by
      ext s; simp; ring
    rw [hfn]
    exact (hi0.add hi4).add hi8
  have hJ_pos : 0 < J := by
    have hnn : 0 ≤ ∫ s : ℝ, (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2) :=
      integral_nonneg fun s => by positivity
    have hpos : 0 < (∫ s : ℝ, (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2)) + 1 := by
      linarith
    dsimp [J]
    exact mul_pos (by positivity) hpos
  refine ⟨J, hJ_pos, fun n hn => ?_⟩
  have hsq_n : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpt2 : ∀ t ∈ Icc (-Real.pi) Real.pi,
      ‖psiNDeriv2 p n t‖ ^ 2 ≤
        3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
          Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) := by
    intro t ht
    have h1 := hpt n hn t ht
    have hsq : ‖psiNDeriv2 p n t‖ ^ 2 ≤
        (C * (1 + (n : ℝ) * t ^ 2 + (n : ℝ) ^ 2 * t ^ 4) *
          Real.exp (-c' * (n : ℝ) * t ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (1 + (n : ℝ) * t ^ 2 + (n : ℝ) ^ 2 * t ^ 4) ^ 2 ≤
        3 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) := by
      set u : ℝ := (n : ℝ) * t ^ 2
      have hu2 : ((n : ℝ) ^ 2 * t ^ 4) = u ^ 2 := by dsimp [u]; ring
      rw [hu2]
      have hsub : 0 ≤ (1 - u) ^ 2 + (1 - u ^ 2) ^ 2 + (u - u ^ 2) ^ 2 := by positivity
      linarith
    have hexp2 : (Real.exp (-c' * (n : ℝ) * t ^ 2)) ^ 2 =
        Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ‖psiNDeriv2 p n t‖ ^ 2
        ≤ C ^ 2 * (1 + (n : ℝ) * t ^ 2 + (n : ℝ) ^ 2 * t ^ 4) ^ 2 *
            (Real.exp (-c' * (n : ℝ) * t ^ 2)) ^ 2 := by
            convert hsq using 1; ring
      _ ≤ C ^ 2 * (3 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4)) *
            Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) := by
            rw [hexp2]
            gcongr
      _ = 3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
            Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) := by ring
  have hint_l2 : IntervalIntegrable (fun t : ℝ => ‖psiNDeriv2 p n t‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((psiNDeriv2_continuous hp0 hp1 hp2 n).norm.pow 2).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun t : ℝ =>
      3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
        Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  calc ∫ t in (-Real.pi)..Real.pi, ‖psiNDeriv2 p n t‖ ^ 2
      ≤ ∫ t in (-Real.pi)..Real.pi,
          3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
            Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) :=
        intervalIntegral.integral_mono_on hle_pi hint_l2 hint_rhs hpt2
    _ = (Real.sqrt n)⁻¹ * ∫ s in (-(Real.pi * Real.sqrt n))..(Real.pi * Real.sqrt n),
          3 * C ^ 2 * (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2) := by
        have hcv := intervalIntegral.integral_comp_div (f := fun t : ℝ =>
          3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
            Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)))
          hsq_n.ne' (a := -(Real.pi * Real.sqrt n)) (b := Real.pi * Real.sqrt n)
        simp only [neg_div, mul_div_cancel_right₀ _ hsq_n.ne', smul_eq_mul] at hcv
        have hcv' : ∫ t in (-Real.pi)..Real.pi,
            3 * C ^ 2 * (1 + ((n : ℝ) * t ^ 2) ^ 2 + ((n : ℝ) * t ^ 2) ^ 4) *
              Real.exp (-(2 * c') * ((n : ℝ) * t ^ 2)) =
            (Real.sqrt n)⁻¹ * ∫ s in (-(Real.pi * Real.sqrt n))..(Real.pi * Real.sqrt n),
              3 * C ^ 2 * (1 + ((n : ℝ) * (s / Real.sqrt n) ^ 2) ^ 2 +
                ((n : ℝ) * (s / Real.sqrt n) ^ 2) ^ 4) *
                Real.exp (-(2 * c') * ((n : ℝ) * (s / Real.sqrt n) ^ 2)) := by
          rw [hcv, ← mul_assoc, inv_mul_cancel₀ hsq_n.ne', one_mul]
        rw [hcv']
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega : 0 < n)).ne'
        have h1 : (n : ℝ) * (s / Real.sqrt n) ^ 2 = s ^ 2 := by
          rw [div_pow, hsqn]; field_simp [hn_ne]
        rw [h1, show (s ^ 2) ^ 2 = |s| ^ 4 by rw [← sq_abs s]; ring,
          show (s ^ 2) ^ 4 = |s| ^ 8 by rw [← sq_abs s]; ring]
    _ = (Real.sqrt n)⁻¹ * (3 * C ^ 2 * ∫ s in (-(Real.pi * Real.sqrt n))..(Real.pi * Real.sqrt n),
          (1 + |s| ^ 4 + |s| ^ 8) * Real.exp (-(2 * c') * s ^ 2)) := by
        congr 1
        rw [← intervalIntegral.integral_const_mul (3 * C ^ 2)]
        refine intervalIntegral.integral_congr fun s _ => by ring
    _ ≤ (Real.sqrt n)⁻¹ * J := by
        gcongr
        dsimp [J]
        have hle1 := setIntegral_le_integral hJ_int
          (Eventually.of_forall fun s => by positivity)
          (s := Ioc (-(Real.pi * Real.sqrt n)) (Real.pi * Real.sqrt n))
        rw [intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hsq_n])]
        exact mul_le_mul_of_nonneg_left (hle1.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = J / Real.sqrt n := by rw [div_eq_mul_inv, mul_comm]

/-- Integration by parts twice for `d2 (convPow p n) y` against `ψ_n''`:
for `n ≥ 2` and `y : ℤ`,
`-(y : ℂ)^2 * (d2 (convPow p n) y : ℂ) = (2π)⁻¹ * ∫ t in -π..π, ψ_n''(t) exp(-i t y)`. -/
lemma fourier_inversion_d2_ibp2 {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    (-(y : ℂ) ^ 2) * (d2 (convPow p n) y : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, psiNDeriv2 p n t * Complex.exp (-Complex.I * t * y) := by
  have hp0 : Summable (fun k : ℤ => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|) :=
    (summable_abs_mul_of_hasSum_sq hp_nn hp_sum hvar).congr fun k => by
      rw [abs_of_nonneg (hp_nn k)]
  have hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|) :=
    hvar.summable.congr fun k => by rw [abs_of_nonneg (hp_nn k)]
  have hq_abs : Summable (fun k => |convPow p n k|) :=
    (convPow_hasSum hp_nn hp_sum n).summable.congr fun k =>
      (abs_of_nonneg (convPow_nonneg hp_nn n k)).symm
  have hinv := fourier_inversion_d2 hq_abs y
  simp_rw [charFunInt_convPow hp_nn hp_sum n] at hinv
  have hpsi_eq : (d2 (convPow p n) y : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t in (-Real.pi)..Real.pi, psiN p n t * Complex.exp (-Complex.I * t * y) := by
    simpa [psiN] using hinv
  rw [hpsi_eq]
  have hpi_ne : ((2 * Real.pi)⁻¹ : ℂ) ≠ 0 := by
    exact inv_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  rw [mul_left_comm]
  congr 1
  have hderiv_e : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * s * y))
      ((-Complex.I * y) * Complex.exp (-Complex.I * t * y)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) * (y : ℂ)) (-Complex.I * y) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).mul_const (y : ℂ)
    convert h1.cexp using 1; ring
  have hcont_psi : Continuous (psiN p n) := by
    have := charFunInt_continuous hp0
    unfold psiN; fun_prop
  have hcont_d1 : Continuous (psiNDeriv1 p n) := by
    have := charFunInt_continuous hp0
    have := charFunIntDeriv1_continuous hp1
    unfold psiNDeriv1; fun_prop
  have hcont_d2 : Continuous (psiNDeriv2 p n) := psiNDeriv2_continuous hp0 hp1 hp2 n
  -- First integration by parts
  have hibp1 : ∫ t in (-Real.pi)..Real.pi, psiNDeriv1 p n t * Complex.exp (-Complex.I * t * y) =
      (Complex.I * y) * ∫ t in (-Real.pi)..Real.pi, psiN p n t * Complex.exp (-Complex.I * t * y) := by
    have hprod : ∀ t ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => psiN p n s * Complex.exp (-Complex.I * s * y))
          (psiNDeriv1 p n t * Complex.exp (-Complex.I * t * y) +
            psiN p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y))) t := fun t _ =>
      (psiN_hasDerivAt hp0 hp1 (by omega) t).mul (hderiv_e t)
    have hint1 : IntervalIntegrable (fun t : ℝ => psiNDeriv1 p n t * Complex.exp (-Complex.I * t * y))
        volume (-Real.pi) Real.pi := (hcont_d1.mul (by fun_prop)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ => psiN p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y)))
        volume (-Real.pi) Real.pi := (hcont_psi.mul (by fun_prop)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
    have hper : psiN p n Real.pi * Complex.exp (-Complex.I * (Real.pi : ℂ) * y) -
        psiN p n (-Real.pi) * Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ) * y) = 0 := by
      have h1 : psiN p n Real.pi = psiN p n (-Real.pi) := by
        have hp := psiN_periodic p n (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
        exact hp
      have h2 : Complex.exp (-Complex.I * (Real.pi : ℂ) * y) =
          Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ) * y) := by
        have : -Complex.I * (Real.pi : ℂ) * y =
            -Complex.I * ((-Real.pi : ℝ) : ℂ) * y + ((-y : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2, sub_self]
    rw [hper, intervalIntegral.integral_add hint1 hint2] at hftc
    have h2 : ∫ t in (-Real.pi)..Real.pi, psiN p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y)) =
        (-Complex.I * y) * ∫ t in (-Real.pi)..Real.pi, psiN p n t * Complex.exp (-Complex.I * t * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [h2] at hftc
    have h3 := eq_neg_of_add_eq_zero_left hftc
    rw [h3]; ring
  -- Second integration by parts
  have hibp2 : ∫ t in (-Real.pi)..Real.pi, psiNDeriv2 p n t * Complex.exp (-Complex.I * t * y) =
      (Complex.I * y) * ∫ t in (-Real.pi)..Real.pi, psiNDeriv1 p n t * Complex.exp (-Complex.I * t * y) := by
    have hprod : ∀ t ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => psiNDeriv1 p n s * Complex.exp (-Complex.I * s * y))
          (psiNDeriv2 p n t * Complex.exp (-Complex.I * t * y) +
            psiNDeriv1 p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y))) t := fun t _ =>
      (psiNDeriv1_hasDerivAt hp0 hp1 hp2 hn t).mul (hderiv_e t)
    have hint1 : IntervalIntegrable (fun t : ℝ => psiNDeriv2 p n t * Complex.exp (-Complex.I * t * y))
        volume (-Real.pi) Real.pi := (hcont_d2.mul (by fun_prop)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ => psiNDeriv1 p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y)))
        volume (-Real.pi) Real.pi := (hcont_d1.mul (by fun_prop)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
    have hper : psiNDeriv1 p n Real.pi * Complex.exp (-Complex.I * (Real.pi : ℂ) * y) -
        psiNDeriv1 p n (-Real.pi) * Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ) * y) = 0 := by
      have h1 : psiNDeriv1 p n Real.pi = psiNDeriv1 p n (-Real.pi) := by
        have hp := psiNDeriv1_periodic p n (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
        exact hp
      have h2 : Complex.exp (-Complex.I * (Real.pi : ℂ) * y) =
          Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ) * y) := by
        have : -Complex.I * (Real.pi : ℂ) * y =
            -Complex.I * ((-Real.pi : ℝ) : ℂ) * y + ((-y : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1, h2, sub_self]
    rw [hper, intervalIntegral.integral_add hint1 hint2] at hftc
    have h2 : ∫ t in (-Real.pi)..Real.pi, psiNDeriv1 p n t * ((-Complex.I * y) * Complex.exp (-Complex.I * t * y)) =
        (-Complex.I * y) * ∫ t in (-Real.pi)..Real.pi, psiNDeriv1 p n t * Complex.exp (-Complex.I * t * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [h2] at hftc
    have h3 := eq_neg_of_add_eq_zero_left hftc
    rw [h3]; ring
  rw [hibp2, hibp1, ← mul_assoc]
  have hi2 : (Complex.I * (y : ℂ)) * (Complex.I * (y : ℂ)) = -(y : ℂ) ^ 2 := by
    calc (Complex.I * (y : ℂ)) * (Complex.I * (y : ℂ)) = Complex.I ^ 2 * (y : ℂ) ^ 2 := by ring
      _ = -(y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hi2]

/-- Parseval bound on the fourth moment of `Δ²μ_n`:
`∑' y : ℤ, y⁴ (Δ²μ_n(y))² ≤ C₃ / √n` for `n ≥ 3`. -/
lemma d2_fourth_moment_le {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ n : ℕ, 3 ≤ n →
      Summable (fun y : ℤ => (y : ℝ) ^ 4 * d2 (convPow p n) y ^ 2) ∧
      ∑' y : ℤ, (y : ℝ) ^ 4 * d2 (convPow p n) y ^ 2 ≤ C₃ / Real.sqrt n := by
  obtain ⟨C₂, hC₂, hl2⟩ := psiNDeriv2_l2_le hp_nn hp_sum hσ hmean hvar hspan
  have hp0 : Summable (fun k : ℤ => |p k|) :=
    hp_sum.summable.congr fun k => (abs_of_nonneg (hp_nn k)).symm
  have hp1 : Summable (fun k : ℤ => |(k : ℝ)| * |p k|) :=
    (summable_abs_mul_of_hasSum_sq hp_nn hp_sum hvar).congr fun k => by
      rw [abs_of_nonneg (hp_nn k)]
  have hp2 : Summable (fun k : ℤ => (k : ℝ) ^ 2 * |p k|) :=
    hvar.summable.congr fun k => by rw [abs_of_nonneg (hp_nn k)]
  refine ⟨C₂ / (2 * Real.pi), div_pos hC₂ (by positivity), fun n hn => ?_⟩
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let fC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨(psiNDeriv2_periodic p n).lift,
      continuous_coinduced_dom.2 (psiNDeriv2_continuous hp0 hp1 hp2 n)⟩
  let fLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ fC
  have hparseval := hasSum_sq_fourierCoeff fLp
  have hcoeff_eq : ∀ y : ℤ,
      ‖fourierCoeff (fLp : AddCircle (2 * Real.pi) → ℂ) y‖ ^ 2 =
        (y : ℝ) ^ 4 * d2 (convPow p n) y ^ 2 := by
    intro y
    have hae : (fLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] fC :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2 * Real.pi)) fC
    have hfc_eq : fourierCoeff (fLp : AddCircle (2 * Real.pi) → ℂ) y = fourierCoeff fC y := by
      dsimp [fourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [hfc_eq, fourierCoeff_eq_intervalIntegral fC y (-Real.pi)]
    have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hpi_eq]
    have hint_eq : ∫ x in (-Real.pi)..Real.pi, (fourier (-y) (x : AddCircle (2 * Real.pi))) • fC (x : AddCircle (2 * Real.pi)) =
        ∫ x in (-Real.pi)..Real.pi, psiNDeriv2 p n x * Complex.exp (-Complex.I * x * y) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hf1 : fC (x : AddCircle (2 * Real.pi)) = psiNDeriv2 p n x := rfl
      have hf2 : (fourier (-y) (x : AddCircle (2 * Real.pi)) : ℂ) = Complex.exp (-Complex.I * x * y) := by
        rw [fourier_coe_apply]
        congr 1
        have hpi2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        push_cast; field_simp [hpi2]
      rw [hf1, smul_eq_mul, hf2, mul_comm]
    rw [hint_eq]
    have hibp := (fourier_inversion_d2_ibp2 hp_nn hp_sum hvar (le_trans (by norm_num) hn) y).symm
    have hsmul : (1 / (2 * Real.pi) : ℝ) •
        ∫ x in (-Real.pi)..Real.pi, psiNDeriv2 p n x * Complex.exp (-Complex.I * x * y) =
        ((2 * Real.pi)⁻¹ : ℂ) *
          ∫ x in (-Real.pi)..Real.pi, psiNDeriv2 p n x * Complex.exp (-Complex.I * x * y) := by
      rw [Complex.real_smul, one_div]; push_cast; rfl
    rw [hsmul, hibp, norm_mul, norm_neg, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, ← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num]
    rw [show |d2 (convPow p n) y| ^ 2 = d2 (convPow p n) y ^ 2 from sq_abs _,
      show |(y : ℝ)| ^ 4 = ((y : ℝ) ^ 2) ^ 2 by rw [← sq_abs (y : ℝ)]; ring]
    ring
  have hrhs_eq : ∫ t : AddCircle (2 * Real.pi), ‖fLp t‖ ^ 2 ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, ‖psiNDeriv2 p n t‖ ^ 2 := by
    have hae : (fLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] fC :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2 * Real.pi)) fC
    have h1 : ∫ t : AddCircle (2 * Real.pi), ‖fLp t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (2 * Real.pi), ‖fC t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [h1, AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (fun t => ‖fC t‖ ^ 2)]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    rfl
  simp_rw [hcoeff_eq] at hparseval
  rw [hrhs_eq] at hparseval
  refine ⟨hparseval.summable, ?_⟩
  rw [hparseval.tsum_eq]
  have hl2n := hl2 n hn
  calc (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, ‖psiNDeriv2 p n t‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * (C₂ / Real.sqrt n) := by gcongr
    _ = C₂ / (2 * Real.pi) / Real.sqrt n := by ring

/-- Tail sum of `y⁻²` for `|y| > R` with `R ≥ 2`: `∑_{|y| > R} y⁻² ≤ 4 / R`. -/
private lemma tsum_inv_sq_tail_le {R : ℝ} (hR : 2 ≤ R) :
    Summable (fun y : ℤ => if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) ∧
    ∑' y : ℤ, (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) ≤ 4 / R := by
  have hsum_nat : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
    simpa [Real.rpow_two] using (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2))
  have hsum_int : Summable (fun y : ℤ => ((y : ℝ) ^ 2)⁻¹) := by
    have hpos : Summable (fun m : ℕ => (((m : ℤ) : ℝ) ^ 2)⁻¹) := hsum_nat
    have hneg : Summable (fun m : ℕ => (((-(m : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) := by
      refine hsum_nat.congr fun m => ?_
      simp
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hpos, hneg⟩
  have htail_sum : Summable (fun y : ℤ => if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) :=
    hsum_int.of_nonneg_of_le (fun y => by split_ifs <;> positivity)
      (fun y => by split_ifs <;> [exact le_rfl; positivity])
  refine ⟨htail_sum, ?_⟩
  let K : ℕ := Nat.floor R
  have hK_ge2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hR)
  have hKR : R < (K : ℝ) + 1 := Nat.lt_floor_add_one R
  have hR_le_2K : R ≤ 2 * (K : ℝ) := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    linarith
  have hnat_bound : ∑' m : ℕ, (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / R := by
    have htele : ∀ N : ℕ, K + 1 ≤ N →
        ∑ m ∈ Finset.Ico (K + 1) N, ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (K : ℝ) := by
      intro N hKN
      have hterm : ∀ m ∈ Finset.Ico (K + 1) N,
          ((m : ℝ) ^ 2)⁻¹ ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
        intro m hm
        simp only [Finset.mem_Ico] at hm
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have hpos1 : 0 < (m : ℝ) - 1 := by linarith
        have hpos2 : 0 < (m : ℝ) := by linarith
        rw [one_div, one_div, inv_sub_inv hpos1.ne' hpos2.ne']
        have hsub : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
        rw [hsub, one_div, inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
      have hsum_le : ∀ M : ℕ, K + 1 ≤ M →
          ∑ m ∈ Finset.Ico (K + 1) M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
            1 / (K : ℝ) - 1 / ((M : ℝ) - 1) := by
        intro M hKM
        induction M, hKM using Nat.le_induction with
        | base =>
          simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right, sub_self]
        | succ M hKM ih =>
          rw [Finset.sum_Ico_succ_top hKM, ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (le_trans (by omega : 2 ≤ K + 1) hKM))).ne'
          have hM1_ne : (M : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by omega : 2 ≤ K + 1) hKM)
            linarith
          have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) hK_ge2)).ne'
          field_simp [hM_ne, hM1_ne, hK_ne]; ring
      have hN1 : 0 ≤ 1 / ((N : ℝ) - 1) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by omega : 2 ≤ K + 1) hKN)
        exact div_nonneg zero_le_one (by linarith)
      exact (Finset.sum_le_sum hterm).trans (by linarith [hsum_le N hKN])
    have hs_nat : Summable (fun m : ℕ => if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) :=
      hsum_nat.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hts : ∑' m : ℕ, (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 1 / (K : ℝ) := by
      refine hs_nat.tsum_le_of_sum_le fun (s : Finset ℕ) => ?_
      let N : ℕ := max (K + 1) (s.sup id + 1)
      have hsub : s.filter (fun m : ℕ => R < (m : ℝ)) ⊆ Finset.Ico (K + 1) N := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
        have hm_gt : K + 1 ≤ m := by
          by_contra hlt; push Not at hlt
          have h1 : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.1 hlt)
          have h2 : (K : ℝ) ≤ R := Nat.floor_le (by linarith)
          linarith [hm.2]
        have hm_lt : m < N := lt_of_le_of_lt (Finset.le_sup (f := id) hm.1)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
        exact ⟨hm_gt, hm_lt⟩
      calc ∑ m ∈ s, (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0)
          = ∑ m ∈ s.filter (fun m : ℕ => R < (m : ℝ)), ((m : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_filter]
        _ ≤ ∑ m ∈ Finset.Ico (K + 1) N, ((m : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 / (K : ℝ) := htele N (le_max_left _ _)
    calc ∑' m : ℕ, (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0)
        ≤ 1 / (K : ℝ) := hts
      _ ≤ 2 / R := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) hK_ge2)
          rw [div_le_div_iff₀ hK_pos (by linarith)]
          linarith
  refine htail_sum.tsum_le_of_sum_le fun s => ?_
  have hs_nat : Summable (fun m : ℕ => if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) :=
    hsum_nat.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity])
  have hsplit_s : s = s.filter (fun y : ℤ => 0 ≤ y) ∪ s.filter (fun y : ℤ => y < 0) := by
    ext y; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      rcases le_or_gt 0 y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj : Disjoint (s.filter (fun y : ℤ => 0 ≤ y)) (s.filter (fun y : ℤ => y < 0)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2; omega
  rw [hsplit_s, Finset.sum_union hdisj]
  have hpos_le : ∑ y ∈ s.filter (fun y : ℤ => 0 ≤ y),
      (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / R := by
    have hinj : ∀ y ∈ s.filter (fun y : ℤ => 0 ≤ y),
        (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) =
          (if R < (y.toNat : ℝ) then ((y.toNat : ℝ) ^ 2)⁻¹ else 0) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      have hy_eq : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy.2
      rw [hy_eq, abs_of_nonneg (by exact_mod_cast hy.2)]
    rw [Finset.sum_congr rfl hinj]
    have hsum_im : ∑ y ∈ s.filter (fun y : ℤ => 0 ≤ y),
        (if R < (y.toNat : ℝ) then ((y.toNat : ℝ) ^ 2)⁻¹ else 0) =
        ∑ m ∈ (s.filter (fun y : ℤ => 0 ≤ y)).image Int.toNat,
          (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) := by
      refine (Finset.sum_image (f := fun m : ℕ => if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0)
        (g := Int.toNat) (fun a ha b hb hab => ?_)).symm
      obtain ⟨_, ha0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨_, hb0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      omega
    rw [hsum_im]
    exact (hs_nat.sum_le_tsum _ (fun _ _ => by positivity)).trans hnat_bound
  have hneg_le : ∑ y ∈ s.filter (fun y : ℤ => y < 0),
      (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / R := by
    have hinj : ∀ y ∈ s.filter (fun y : ℤ => y < 0),
        (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) =
          (if R < ((-y).toNat : ℝ) then (((-y).toNat : ℝ) ^ 2)⁻¹ else 0) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      have hy_eq : ((-y).toNat : ℝ) = -(y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hy_eq, abs_of_neg (by exact_mod_cast hy.2)]
      simp [neg_sq]
    rw [Finset.sum_congr rfl hinj]
    have hsum_im : ∑ y ∈ s.filter (fun y : ℤ => y < 0),
        (if R < ((-y).toNat : ℝ) then (((-y).toNat : ℝ) ^ 2)⁻¹ else 0) =
        ∑ m ∈ (s.filter (fun y : ℤ => y < 0)).image (fun y : ℤ => (-y).toNat),
          (if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0) := by
      refine (Finset.sum_image (f := fun m : ℕ => if R < (m : ℝ) then ((m : ℝ) ^ 2)⁻¹ else 0)
        (g := fun y : ℤ => (-y).toNat) (fun a ha b hb hab => ?_)).symm
      obtain ⟨_, ha0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨_, hb0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      dsimp only at hab
      have ha' : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hb' : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      omega
    rw [hsum_im]
    exact (hs_nat.sum_le_tsum _ (fun _ _ => by positivity)).trans hnat_bound
  calc ∑ y ∈ s.filter (fun y : ℤ => 0 ≤ y), (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) +
        ∑ y ∈ s.filter (fun y : ℤ => y < 0), (if R < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0)
      ≤ 2 / R + 2 / R := add_le_add hpos_le hneg_le
    _ = 4 / R := by ring

/-- Cauchy–Schwarz inequality for `tsum` of nonnegative sequences. -/
private lemma tsum_mul_le_sqrt_mul_sqrt {f g : ℤ → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hf2 : Summable (fun y => f y ^ 2)) (hg2 : Summable (fun y => g y ^ 2)) :
    Summable (fun y => f y * g y) ∧
      ∑' y : ℤ, f y * g y ≤ Real.sqrt (∑' y : ℤ, f y ^ 2) * Real.sqrt (∑' y : ℤ, g y ^ 2) := by
  have hsum : Summable (fun y => f y * g y) := by
    refine ((hf2.add hg2).div_const 2).of_nonneg_of_le (fun y => mul_nonneg (hf y) (hg y)) (fun y => ?_)
    have h : 0 ≤ (f y - g y) ^ 2 := sq_nonneg _
    linarith
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s => ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h1 : ∑ y ∈ s, f y ^ 2 ≤ ∑' y : ℤ, f y ^ 2 :=
    hf2.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have h2 : ∑ y ∈ s, g y ^ 2 ≤ ∑' y : ℤ, g y ^ 2 :=
    hg2.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hsq : (∑ y ∈ s, f y * g y) ^ 2 ≤ (∑' y : ℤ, f y ^ 2) * (∑' y : ℤ, g y ^ 2) :=
    hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
  have hle : ∑ y ∈ s, f y * g y ≤ Real.sqrt ((∑' y : ℤ, f y ^ 2) * (∑' y : ℤ, g y ^ 2)) :=
    Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)] at hle

/-- Cauchy–Schwarz tail bound for `∑_{|y| > A σ_n} |y| |Δ²μ_n(y)|`:
for `n ≥ 3`, `A ≥ 1`, `A * σ_n ≥ 2`, the tail sum is at most `C' / √A / √n`. -/
lemma d2_tail_bound {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 3 ≤ n → ∀ A : ℝ, 1 ≤ A → 2 ≤ A * sigmaN σ n →
      Summable (fun y : ℤ => if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) ∧
      ∑' y : ℤ, (if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) ≤
        C' / Real.sqrt A / Real.sqrt n := by
  obtain ⟨C₃, hC₃, h4⟩ := d2_fourth_moment_le hp_nn hp_sum hσ hmean hvar hspan
  refine ⟨2 * Real.sqrt (C₃ / σ), by positivity, fun n hn A hA hR => ?_⟩
  have hsig : 0 < sigmaN σ n := sigmaN_pos hσ (by omega)
  obtain ⟨ht_sum, ht_le⟩ := tsum_inv_sq_tail_le hR
  obtain ⟨h4_sum, h4_le⟩ := h4 n hn
  let f : ℤ → ℝ := fun y => if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)|⁻¹ else 0
  let g : ℤ → ℝ := fun y => (y : ℝ) ^ 2 * |d2 (convPow p n) y|
  have hf2 : Summable (fun y => f y ^ 2) := by
    refine ht_sum.congr fun y => ?_
    dsimp [f]; split_ifs
    · rw [inv_pow, sq_abs]
    · simp
  have hg2 : Summable (fun y => g y ^ 2) := by
    refine h4_sum.congr fun y => ?_
    dsimp [g]; rw [mul_pow, sq_abs]; ring
  obtain ⟨hfg_sum, hfg_le⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun y => by dsimp [f]; split_ifs <;> positivity)
    (fun y => by dsimp [g]; positivity) hf2 hg2
  have heq : (fun y : ℤ => if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) =
      fun y => f y * g y := by
    ext y; dsimp [f, g]
    split_ifs with hy
    · have hy_ne : |(y : ℝ)| ≠ 0 := by linarith
      rw [← sq_abs (y : ℝ)]
      field_simp [hy_ne]
    · simp
  rw [heq]
  refine ⟨hfg_sum, hfg_le.trans ?_⟩
  have hf2_le : ∑' y : ℤ, f y ^ 2 ≤ 4 / (A * sigmaN σ n) := by
    have : (fun y : ℤ => f y ^ 2) = fun y : ℤ => if A * sigmaN σ n < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0 := by
      ext y; dsimp [f]; split_ifs
      · rw [inv_pow, sq_abs]
      · simp
    rw [this]; exact ht_le
  have hg2_le : ∑' y : ℤ, g y ^ 2 ≤ C₃ / Real.sqrt n := by
    have : (fun y : ℤ => g y ^ 2) = fun y : ℤ => (y : ℝ) ^ 4 * d2 (convPow p n) y ^ 2 := by
      ext y; dsimp [g]; rw [mul_pow, sq_abs]; ring
    rw [this]; exact h4_le
  have hsqrt_f : Real.sqrt (∑' y : ℤ, f y ^ 2) ≤ 2 / Real.sqrt (A * sigmaN σ n) := by
    calc Real.sqrt (∑' y : ℤ, f y ^ 2) ≤ Real.sqrt (4 / (A * sigmaN σ n)) := Real.sqrt_le_sqrt hf2_le
      _ = Real.sqrt (2 ^ 2) / Real.sqrt (A * sigmaN σ n) := by
          rw [Real.sqrt_div (by norm_num)]; norm_num
      _ = 2 / Real.sqrt (A * sigmaN σ n) := by rw [Real.sqrt_sq (by norm_num)]
  have hsqrt_g : Real.sqrt (∑' y : ℤ, g y ^ 2) ≤ Real.sqrt C₃ / Real.sqrt (Real.sqrt n) := by
    calc Real.sqrt (∑' y : ℤ, g y ^ 2) ≤ Real.sqrt (C₃ / Real.sqrt n) := Real.sqrt_le_sqrt hg2_le
      _ = Real.sqrt C₃ / Real.sqrt (Real.sqrt n) := Real.sqrt_div hC₃.le _
  have hsig_eq : Real.sqrt (A * sigmaN σ n) = Real.sqrt A * Real.sqrt σ * Real.sqrt (Real.sqrt n) := by
    rw [Real.sqrt_mul (by linarith), sigmaN, Real.sqrt_mul hσ.le]; ring
  calc Real.sqrt (∑' y : ℤ, f y ^ 2) * Real.sqrt (∑' y : ℤ, g y ^ 2)
      ≤ (2 / Real.sqrt (A * sigmaN σ n)) * (Real.sqrt C₃ / Real.sqrt (Real.sqrt n)) :=
        mul_le_mul hsqrt_f hsqrt_g (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * Real.sqrt (C₃ / σ) / Real.sqrt A / Real.sqrt n := by
        rw [hsig_eq, Real.sqrt_div hC₃.le]
        have h1 : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
          Real.mul_self_sqrt (Real.sqrt_nonneg n)
        have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
        have hσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
        have hsn_ne : Real.sqrt (Real.sqrt n) ≠ 0 :=
          (Real.sqrt_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega : 0 < n)))).ne'
        have h1' : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n := by
          rw [sq]; exact h1
        field_simp [hA_ne, hσ_ne, hsn_ne]
        rw [h1']

/-- Elementary tail bound for `φ''(z) = (z² - 1) φ(z)`:
for `|z| ≥ 1`, `|z| * |(z² - 1) φ(z)| ≤ 384 / |z|^5`. -/
private lemma abs_mul_phi_pp_le {z : ℝ} (hz : 1 ≤ |z|) :
    |z| * |((z ^ 2 - 1) * stdNormalPDF z)| ≤ 384 / |z| ^ 5 := by
  have hz2 : 1 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith
  have hpp : |((z ^ 2 - 1) * stdNormalPDF z)| ≤ z ^ 2 * stdNormalPDF z := by
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos (stdNormalPDF_pos z)]
    exact mul_le_mul_of_nonneg_right (by linarith) (stdNormalPDF_pos z).le
  have hexp : Real.exp (-z ^ 2 / 2) ≤ 384 / |z| ^ 8 := by
    have hpos : 0 ≤ z ^ 2 / 2 := by positivity
    have hpow4 := Real.pow_div_factorial_le_exp (z ^ 2 / 2) hpos 4
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hfac] at hpow4
    have hexp_pos : 0 < Real.exp (z ^ 2 / 2) := Real.exp_pos _
    have hinv : Real.exp (-z ^ 2 / 2) = (Real.exp (z ^ 2 / 2))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hinv]
    calc (Real.exp (z ^ 2 / 2))⁻¹
        ≤ ((z ^ 2 / 2) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) hpow4
      _ = 384 / z ^ 8 := by ring
      _ = 384 / |z| ^ 8 := by
          rw [show z ^ 8 = (z ^ 2) ^ 4 by ring, ← sq_abs z]; ring
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hpdf : stdNormalPDF z ≤ 384 / |z| ^ 8 := by
    dsimp [stdNormalPDF]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
        ≤ 1 * (384 / |z| ^ 8) := by
          apply mul_le_mul
          · exact inv_le_one_of_one_le₀ hpi
          · exact hexp
          · exact (Real.exp_pos _).le
          · norm_num
      _ = 384 / |z| ^ 8 := one_mul _
  calc |z| * |((z ^ 2 - 1) * stdNormalPDF z)|
      ≤ |z| * (z ^ 2 * stdNormalPDF z) := by gcongr
    _ ≤ |z| * (z ^ 2 * (384 / |z| ^ 8)) := by gcongr
    _ = 384 / |z| ^ 5 := by
        rw [← sq_abs z]
        have hz0 : |z| ≠ 0 := by linarith
        field_simp [hz0]

/-- Tail bound for `φ''(y / σ_n) / σ_n³`: for `A ≥ 1` and `A * σ_n ≥ 2`,
`∑_{|y| > A σ_n} |y| |φ''(y / σ_n)| / σ_n³ ≤ 1536 / (A^4 * σ_n)`. -/
lemma phi_pp_tail_bound {s : ℝ} (hs : 0 < s) {A : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ A * s) :
    Summable (fun y : ℤ =>
      if A * s < |(y : ℝ)| then |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3 else 0) ∧
    ∑' y : ℤ, (if A * s < |(y : ℝ)| then
      |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3 else 0) ≤
      1536 / (A ^ 4 * s) := by
  obtain ⟨ht_sum, ht_le⟩ := tsum_inv_sq_tail_le hR
  have hpt : ∀ y : ℤ,
      (if A * s < |(y : ℝ)| then
        |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3 else 0) ≤
        (384 * s ^ 3 / (A * s) ^ 3) * (if A * s < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) := by
    intro y
    split_ifs with hy
    · have hz : 1 ≤ |(y : ℝ) / s| := by
        rw [abs_div, abs_of_pos hs, one_le_div hs]
        exact le_trans (by nlinarith) hy.le
      have h1 := abs_mul_phi_pp_le hz
      rw [abs_div, abs_of_pos hs] at h1
      have h2 : |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| ≤
          384 * s ^ 6 / |(y : ℝ)| ^ 6 := by
        have hy_pos : 0 < |(y : ℝ)| := by linarith
        calc |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)|
            = (|(y : ℝ)| / s * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)|) / (|(y : ℝ)| / s) := by
              field_simp [hy_pos.ne', hs.ne']
          _ ≤ (384 / (|(y : ℝ)| / s) ^ 5) / (|(y : ℝ)| / s) := by
              gcongr
          _ = 384 * s ^ 6 / |(y : ℝ)| ^ 6 := by
              field_simp [hy_pos.ne', hs.ne']
      have hy3 : (A * s) ^ 3 ≤ |(y : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) hy.le 3
      have hy_pos : 0 < |(y : ℝ)| := by linarith
      rw [← sq_abs (y : ℝ)]
      calc |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3
          ≤ |(y : ℝ)| * (384 * s ^ 6 / |(y : ℝ)| ^ 6) / s ^ 3 := by gcongr
        _ = 384 * s ^ 3 / |(y : ℝ)| ^ 3 * (|(y : ℝ)| ^ 2)⁻¹ := by
            field_simp [hy_pos.ne', hs.ne']
        _ ≤ 384 * s ^ 3 / (A * s) ^ 3 * (|(y : ℝ)| ^ 2)⁻¹ := by
            gcongr
    · simp
  have hsum : Summable (fun y : ℤ => if A * s < |(y : ℝ)| then
      |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3 else 0) :=
    (ht_sum.mul_left _).of_nonneg_of_le (fun y => by split_ifs <;> positivity) hpt
  refine ⟨hsum, ?_⟩
  calc ∑' y : ℤ, (if A * s < |(y : ℝ)| then
        |(y : ℝ)| * |(((y : ℝ) / s) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / s)| / s ^ 3 else 0)
      ≤ ∑' y : ℤ, (384 * s ^ 3 / (A * s) ^ 3) * (if A * s < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) :=
        hsum.tsum_le_tsum hpt (ht_sum.mul_left _)
    _ = (384 * s ^ 3 / (A * s) ^ 3) * ∑' y : ℤ, (if A * s < |(y : ℝ)| then ((y : ℝ) ^ 2)⁻¹ else 0) :=
        tsum_mul_left
    _ ≤ (384 * s ^ 3 / (A * s) ^ 3) * (4 / (A * s)) := by gcongr
    _ = 1536 / (A ^ 4 * s) := by
        have hA_ne : A ≠ 0 := by linarith
        have hs_ne : s ≠ 0 := hs.ne'
        field_simp [hA_ne, hs_ne]; ring

/-- **`eq:shape_L1`**: Parseval `L¹` tail theorem:
`σ_n ∑' y : ℤ, (σ_n + |y|) * |Δ²μ_n(y) - σ_n⁻³ φ''(y / σ_n)| → 0` as `n → ∞`. -/
theorem shape_L1 {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    (∀ᶠ n : ℕ in atTop, Summable (fun y : ℤ =>
      (sigmaN σ n + |(y : ℝ)|) *
        |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|)) ∧
    Tendsto (fun n : ℕ => sigmaN σ n * ∑' y : ℤ,
      (sigmaN σ n + |(y : ℝ)|) *
        |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|)
      atTop (𝓝 0) := by
  obtain ⟨C', hC', htail_d2⟩ := d2_tail_bound hp_nn hp_sum hσ hmean hvar hspan
  have hsig_top : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  have hsum_ev : ∀ᶠ n : ℕ in atTop, Summable (fun y : ℤ =>
      (sigmaN σ n + |(y : ℝ)|) *
        |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) := by
    filter_upwards [Filter.eventually_ge_atTop 3, hsig_top.eventually_ge_atTop 2] with n hn hsig2
    have hsig : 0 < sigmaN σ n := by linarith
    obtain ⟨hs1, _⟩ := htail_d2 n hn 1 le_rfl (by linarith)
    obtain ⟨hs2, _⟩ := phi_pp_tail_bound hsig le_rfl (by linarith)
    let K : Finset ℤ := Finset.Icc (-Nat.ceil (sigmaN σ n) : ℤ) (Nat.ceil (sigmaN σ n) : ℤ)
    have htail_sum : Summable (fun y : ℤ =>
        if sigmaN σ n < |(y : ℝ)| then
          2 * (|(y : ℝ)| * |d2 (convPow p n) y| +
            |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3)
        else 0) := by
      refine ((hs1.add hs2).mul_left 2).congr fun y => ?_
      simp only [one_mul]
      split_ifs <;> ring
    have hfin_sum : Summable (fun y : ℤ =>
        if |(y : ℝ)| ≤ sigmaN σ n then
          (sigmaN σ n + |(y : ℝ)|) *
            |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|
        else 0) := by
      refine summable_of_ne_finset_zero (s := K) fun y hy => ?_
      have hnot : ¬ (|(y : ℝ)| ≤ sigmaN σ n) := by
        intro hle
        apply hy
        simp only [K, Finset.mem_Icc]
        have hc : sigmaN σ n ≤ (Nat.ceil (sigmaN σ n) : ℝ) := Nat.le_ceil _
        have h1 : -(Nat.ceil (sigmaN σ n) : ℝ) ≤ (y : ℝ) := by linarith [abs_le.1 hle]
        have h2 : (y : ℝ) ≤ (Nat.ceil (sigmaN σ n) : ℝ) := by linarith [abs_le.1 hle]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simp [hnot]
    refine (hfin_sum.add htail_sum).of_nonneg_of_le (fun y => by positivity) (fun y => ?_)
    by_cases hle : |(y : ℝ)| ≤ sigmaN σ n
    · have hnot : ¬ (sigmaN σ n < |(y : ℝ)|) := not_lt.2 hle
      simp only [hle, ↓reduceIte, hnot, add_zero]
      exact le_rfl
    · have hlt : sigmaN σ n < |(y : ℝ)| := lt_of_not_ge hle
      simp only [hle, ↓reduceIte, hlt, zero_add]
      have h1 : sigmaN σ n + |(y : ℝ)| ≤ 2 * |(y : ℝ)| := by linarith
      have h2 : |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| ≤
          |d2 (convPow p n) y| + |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 := by
        have hdiv : |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| =
            |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 := by
          rw [abs_div, abs_of_pos (pow_pos hsig 3)]
        rw [← hdiv]
        exact abs_sub _ _
      calc (sigmaN σ n + |(y : ℝ)|) *
            |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|
          ≤ (2 * |(y : ℝ)|) *
              (|d2 (convPow p n) y| + |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * (|(y : ℝ)| * |d2 (convPow p n) y| +
              |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3) := by ring
  refine ⟨hsum_ev, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `A ≥ 1` large enough so `2 * σ * C' / √A < δ / 4` and `2 * 1536 / A^4 < δ / 4`.
  let A : ℝ := max 1 (max ((8 * σ * C' / δ) ^ 2 + 1) ((12288 / δ) + 1))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_d2 : 2 * σ * C' / Real.sqrt A < δ / 4 := by
    have h1 : (8 * σ * C' / δ) ^ 2 < A :=
      lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : 8 * σ * C' / δ < Real.sqrt A := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * σ * C' / δ)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.2 (by linarith)
    rw [div_lt_div_iff₀ hsqA (by norm_num)]
    have h3 : 8 * σ * C' < Real.sqrt A * δ := (div_lt_iff₀ hδ).1 h2
    linarith
  have hA_phi : 2 * 1536 / A ^ 4 < δ / 4 := by
    have h1 : 12288 / δ < A :=
      lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 12288 / δ < A ^ 4 := by
      have hA2 : A ≤ A ^ 2 := by nlinarith
      have hA4 : A ^ 2 ≤ A ^ 4 := by nlinarith
      linarith
    have hA4_pos : 0 < A ^ 4 := by positivity
    rw [div_lt_div_iff₀ hA4_pos (by norm_num)]
    have h3 : 12288 < A ^ 4 * δ := (div_lt_iff₀ hδ).1 h2
    rw [mul_comm] at h3
    linarith
  -- Choose `ε > 0` small enough for the finite box `|y| ≤ A σ_n`.
  let ε : ℝ := δ / (6 * A * (A + 1) + 1)
  have hε : 0 < ε := by positivity
  have hllt := llt_second_diff hp_nn hp_sum hσ hmean hvar hspan ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hsum_ev.and (hllt.and (hsig_top.eventually_ge_atTop 2 |>.and (Filter.eventually_ge_atTop 3))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsum_n, hllt_n, hsig2, hn3⟩ := hN n hn
  have hsig : 0 < sigmaN σ n := by linarith
  have hR : 2 ≤ A * sigmaN σ n := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsig.le (tsum_nonneg fun _ => by positivity))]
  -- Split `tsum` into `|y| ≤ A σ_n` and `|y| > A σ_n`.
  let S : Finset ℤ := Finset.Icc (-Nat.floor (A * sigmaN σ n) : ℤ) (Nat.floor (A * sigmaN σ n) : ℤ)
  have hS_iff : ∀ y : ℤ, y ∈ S ↔ |(y : ℝ)| ≤ A * sigmaN σ n := by
    intro y
    simp only [S, Finset.mem_Icc, abs_le]
    have h1 : (y : ℝ) ≤ A * sigmaN σ n ↔ y ≤ (Nat.floor (A * sigmaN σ n) : ℤ) := by
      exact ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
        fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    have h2 : -(A * sigmaN σ n) ≤ (y : ℝ) ↔ -(Nat.floor (A * sigmaN σ n) : ℤ) ≤ y := by
      rw [neg_le, neg_le (a := (Nat.floor (A * sigmaN σ n) : ℤ))]
      exact ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
        fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    exact ⟨fun ⟨a, b⟩ => ⟨h2.2 a, h1.2 b⟩, fun ⟨a, b⟩ => ⟨h2.1 a, h1.1 b⟩⟩
  let g : ℤ → ℝ := fun y => (sigmaN σ n + |(y : ℝ)|) *
    |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|
  have hsplit := hsum_n.sum_add_tsum_compl (s := S)
  have hfin_bound : sigmaN σ n * ∑ y ∈ S, g y < δ / 2 := by
    have hcard : (S.card : ℝ) ≤ 3 * A * sigmaN σ n := by
      have hc : S.card = 2 * Nat.floor (A * sigmaN σ n) + 1 := by
        simp [S, Int.card_Icc]; omega
      have hfl : (Nat.floor (A * sigmaN σ n) : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
      rw [hc]; push_cast; linarith
    have hterm_le : ∀ y ∈ S, sigmaN σ n * g y ≤ (A + 1) * ε / sigmaN σ n := by
      intro y hy
      have hy_le : |(y : ℝ)| ≤ A * sigmaN σ n := (hS_iff y).1 hy
      have hdiff : |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| <
          ε / sigmaN σ n ^ 3 := by
        have h1 := hllt_n y
        have h2 : |sigmaN σ n ^ 3 * d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| =
            sigmaN σ n ^ 3 * |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| := by
          nth_rw 2 [← abs_of_pos (pow_pos hsig 3)]
          rw [← abs_mul]
          congr 1; field_simp [hsig.ne']
        rw [h2] at h1
        exact (lt_div_iff₀' (pow_pos hsig 3)).2 h1
      calc sigmaN σ n * g y
          ≤ sigmaN σ n * ((sigmaN σ n + A * sigmaN σ n) * (ε / sigmaN σ n ^ 3)) := by
            dsimp [g]; gcongr
        _ = (A + 1) * ε / sigmaN σ n := by
            field_simp [hsig.ne']; ring
    calc sigmaN σ n * ∑ y ∈ S, g y
        = ∑ y ∈ S, sigmaN σ n * g y := Finset.mul_sum _ _ _
      _ ≤ ∑ _y ∈ S, (A + 1) * ε / sigmaN σ n := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * ((A + 1) * ε / sigmaN σ n) := by simp
      _ ≤ (3 * A * sigmaN σ n) * ((A + 1) * ε / sigmaN σ n) := by gcongr
      _ = 3 * A * (A + 1) * ε := by field_simp [hsig.ne']
      _ < δ / 2 := by
          dsimp [ε]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  obtain ⟨hs1, hle1⟩ := htail_d2 n hn3 A hA1 hR
  obtain ⟨hs2, hle2⟩ := phi_pp_tail_bound hsig hA1 hR
  have htail_bound : sigmaN σ n * ∑' y : {y : ℤ // y ∉ S}, g y.1 < δ / 2 := by
    have hcompl_eq : ∑' y : {y : ℤ // y ∉ S}, g y.1 =
        ∑' y : ℤ, if y ∉ S then g y else 0 := by
      have h1 : (∑' y : {y : ℤ // y ∉ S}, g y.1) = ∑' y : (Sᶜ : Set ℤ), g y.1 := rfl
      rw [h1, tsum_subtype (Sᶜ) g]
      refine tsum_congr fun y => ?_
      simp [Set.indicator]
    rw [hcompl_eq]
    have hpt : ∀ y : ℤ, (if y ∉ S then g y else 0) ≤
        2 * ((if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) +
          (if A * sigmaN σ n < |(y : ℝ)| then
            |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 else 0)) := by
      intro y
      by_cases hy : y ∈ S
      · simp [hy]; positivity
      · have hlt : A * sigmaN σ n < |(y : ℝ)| := lt_of_not_ge (fun h => hy ((hS_iff y).2 h))
        simp only [hy, not_false_eq_true, ↓reduceIte, hlt]
        dsimp [g]
        have h1 : sigmaN σ n + |(y : ℝ)| ≤ 2 * |(y : ℝ)| := by nlinarith
        have h2 : |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| ≤
            |d2 (convPow p n) y| + |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 := by
          have hdiv : |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| =
              |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 := by
            rw [abs_div, abs_of_pos (pow_pos hsig 3)]
          rw [← hdiv]; exact abs_sub _ _
        calc (sigmaN σ n + |(y : ℝ)|) *
              |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|
            ≤ (2 * |(y : ℝ)|) *
                (|d2 (convPow p n) y| + |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 2 * (|(y : ℝ)| * |d2 (convPow p n) y| +
                |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3) := by ring
    have hs_if : Summable (fun y : ℤ => if y ∉ S then g y else 0) :=
      ((hs1.add hs2).mul_left 2).of_nonneg_of_le (fun y => by split_ifs <;> positivity) hpt
    have hle_sum : ∑' y : ℤ, (if y ∉ S then g y else 0) ≤
        2 * (C' / Real.sqrt A / Real.sqrt n + 1536 / (A ^ 4 * sigmaN σ n)) := by
      calc ∑' y : ℤ, (if y ∉ S then g y else 0)
          ≤ ∑' y : ℤ, 2 * ((if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) +
              (if A * sigmaN σ n < |(y : ℝ)| then
                |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 else 0)) :=
            hs_if.tsum_le_tsum hpt ((hs1.add hs2).mul_left 2)
        _ = 2 * (∑' y : ℤ, (if A * sigmaN σ n < |(y : ℝ)| then |(y : ℝ)| * |d2 (convPow p n) y| else 0) +
              ∑' y : ℤ, (if A * sigmaN σ n < |(y : ℝ)| then
                |(y : ℝ)| * |((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n)| / sigmaN σ n ^ 3 else 0)) := by
            rw [tsum_mul_left, hs1.tsum_add hs2]
        _ ≤ 2 * (C' / Real.sqrt A / Real.sqrt n + 1536 / (A ^ 4 * sigmaN σ n)) :=
            mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (by norm_num)
    calc sigmaN σ n * ∑' y : ℤ, (if y ∉ S then g y else 0)
        ≤ sigmaN σ n * (2 * (C' / Real.sqrt A / Real.sqrt n + 1536 / (A ^ 4 * sigmaN σ n))) :=
          mul_le_mul_of_nonneg_left hle_sum hsig.le
      _ = 2 * σ * C' / Real.sqrt A + 2 * 1536 / A ^ 4 := by
          dsimp [sigmaN]
          have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega : 0 < n))).ne'
          field_simp [hσ.ne', hsn_ne]
      _ < δ / 4 + δ / 4 := add_lt_add hA_d2 hA_phi
      _ = δ / 2 := by ring
  rw [← hsplit, mul_add]
  have hfin' : sigmaN σ n * ∑ x ∈ S, g x < δ / 2 := hfin_bound
  have htail' : sigmaN σ n * ∑' x : ↑(S : Set ℤ)ᶜ, g x.1 < δ / 2 := htail_bound
  linarith

end ParsevalTail

/-! ## Section 2: Step 2 limsup (`S-prop:shape_index(iv)` upper bound) -/

section Step2Upper

/-- First and second moments of `convPow p n`: `E[U_n] = 0` and `E[U_n²] = n σ²`. -/
lemma convPow_moments {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) :
    ∀ n : ℕ,
      HasSum (fun y : ℤ => (y : ℝ) * convPow p n y) 0 ∧
      HasSum (fun y : ℤ => (y : ℝ) ^ 2 * convPow p n y) ((n : ℝ) * σ ^ 2) := by
  intro n
  induction n with
  | zero =>
    have h0 : (fun y : ℤ => (y : ℝ) * convPow p 0 y) = 0 := funext fun y => by
      dsimp [convPow]; split_ifs with hy <;> simp [hy]
    have h0' : (fun y : ℤ => (y : ℝ) ^ 2 * convPow p 0 y) = 0 := funext fun y => by
      dsimp [convPow]; split_ifs with hy <;> simp [hy]
    simp only [Nat.cast_zero, zero_mul]
    exact ⟨h0 ▸ hasSum_zero, h0' ▸ hasSum_zero⟩
  | succ n ih =>
    obtain ⟨ih_mean, ih_var⟩ := ih
    have hq_nn : ∀ y, 0 ≤ convPow p n y := convPow_nonneg hp_nn n
    have hq_sum : HasSum (convPow p n) 1 := convPow_hasSum hp_nn hp_sum n
    have hp1 : Summable (fun k : ℤ => |(k : ℝ)| * p k) :=
      summable_abs_mul_of_hasSum_sq hp_nn hp_sum hvar
    have hq1 : Summable (fun j : ℤ => |(j : ℝ)| * convPow p n j) :=
      summable_abs_mul_of_hasSum_sq hq_nn hq_sum ih_var
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun x => (x.1, x.2 + x.1)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    -- Mean of `convPow p (n + 1)`
    have hprod_m : Summable (fun x : ℤ × ℤ => |(x.1 : ℝ) + (x.2 : ℝ)| * (p x.1 * convPow p n x.2)) := by
      have h1 : Summable (fun x : ℤ × ℤ => (|(x.1 : ℝ)| * p x.1) * convPow p n x.2) :=
        Summable.mul_of_nonneg hp1 hq_sum.summable (fun k => mul_nonneg (abs_nonneg _) (hp_nn k)) (fun k => hq_nn k)
      have h2 : Summable (fun x : ℤ × ℤ => p x.1 * (|(x.2 : ℝ)| * convPow p n x.2)) :=
        Summable.mul_of_nonneg hp_sum.summable hq1 (fun k => hp_nn k) (fun k => mul_nonneg (abs_nonneg _) (hq_nn k))
      refine (h1.add h2).of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (mul_nonneg (hp_nn x.1) (hq_nn x.2))) (fun x => ?_)
      have htri : |(x.1 : ℝ) + (x.2 : ℝ)| ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := abs_add_le _ _
      calc |(x.1 : ℝ) + (x.2 : ℝ)| * (p x.1 * convPow p n x.2)
          ≤ (|(x.1 : ℝ)| + |(x.2 : ℝ)|) * (p x.1 * convPow p n x.2) :=
            mul_le_mul_of_nonneg_right htri (mul_nonneg (hp_nn _) (hq_nn _))
        _ = (|(x.1 : ℝ)| * p x.1) * convPow p n x.2 + p x.1 * (|(x.2 : ℝ)| * convPow p n x.2) := by ring
    have hprod_m' : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) + (x.2 : ℝ)) * (p x.1 * convPow p n x.2)) :=
      Summable.of_norm (hprod_m.congr fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hp_nn _) (hq_nn _))])
    have he_m : Summable (fun x : ℤ × ℤ => (x.2 : ℝ) * (p x.1 * convPow p n (x.2 - x.1))) :=
      (e.summable_iff (f := fun x : ℤ × ℤ => (x.2 : ℝ) * (p x.1 * convPow p n (x.2 - x.1)))).1
        (hprod_m'.congr fun x => by dsimp [e]; push_cast; ring)
    have hmean_succ : HasSum (fun y : ℤ => (y : ℝ) * convPow p (n + 1) y) 0 := by
      have hswap : Summable (fun y : ℤ => ∑' k : ℤ, (y : ℝ) * (p k * convPow p n (y - k))) :=
        he_m.prod_symm.prod
      have hsum_eq : ∑' y : ℤ, (y : ℝ) * convPow p (n + 1) y =
          ∑' x : ℤ × ℤ, ((x.1 : ℝ) + (x.2 : ℝ)) * (p x.1 * convPow p n x.2) := by
        have h1 : ∀ y : ℤ, (y : ℝ) * convPow p (n + 1) y =
            ∑' k : ℤ, (y : ℝ) * (p k * convPow p n (y - k)) := fun y => by
          dsimp [convPow, conv]; rw [tsum_mul_left]
        simp_rw [h1]
        have h_prod : ∑' y : ℤ, ∑' k : ℤ, (y : ℝ) * (p k * convPow p n (y - k)) =
            ∑' b : ℤ × ℤ, (b.1 : ℝ) * (p b.2 * convPow p n (b.1 - b.2)) :=
          he_m.prod_symm.tsum_prod.symm
        rw [h_prod]
        have hsw : ∑' x : ℤ × ℤ, (x.2 : ℝ) * (p x.1 * convPow p n (x.2 - x.1)) =
            ∑' b : ℤ × ℤ, (b.1 : ℝ) * (p b.2 * convPow p n (b.1 - b.2)) :=
          (Equiv.prodComm ℤ ℤ).tsum_eq (fun b : ℤ × ℤ => (b.1 : ℝ) * (p b.2 * convPow p n (b.1 - b.2)))
        rw [← hsw, ← e.tsum_eq (fun x : ℤ × ℤ => (x.2 : ℝ) * (p x.1 * convPow p n (x.2 - x.1)))]
        refine tsum_congr fun x => ?_
        dsimp [e]; push_cast; ring
      have hrhs : ∑' x : ℤ × ℤ, ((x.1 : ℝ) + (x.2 : ℝ)) * (p x.1 * convPow p n x.2) = 0 := by
        have h1 : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) * p x.1) * convPow p n x.2) :=
          Summable.of_norm ((Summable.mul_of_nonneg hp1 hq_sum.summable
            (fun k => mul_nonneg (abs_nonneg _) (hp_nn k)) (fun k => hq_nn k)).congr fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn _), abs_of_nonneg (hq_nn _)])
        have h2 : Summable (fun x : ℤ × ℤ => p x.1 * ((x.2 : ℝ) * convPow p n x.2)) :=
          Summable.of_norm ((Summable.mul_of_nonneg hp_sum.summable hq1
            (fun k => hp_nn k) (fun k => mul_nonneg (abs_nonneg _) (hq_nn k))).congr fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn _), abs_of_nonneg (hq_nn _)])
        have hfn : (fun x : ℤ × ℤ => ((x.1 : ℝ) + (x.2 : ℝ)) * (p x.1 * convPow p n x.2)) =
            fun x => ((x.1 : ℝ) * p x.1) * convPow p n x.2 + p x.1 * ((x.2 : ℝ) * convPow p n x.2) := by
          ext x; ring
        have h1p : ∑' x : ℤ × ℤ, ((x.1 : ℝ) * p x.1) * convPow p n x.2 = 0 := by
          rw [h1.tsum_prod]
          simp_rw [tsum_mul_left, hq_sum.tsum_eq, mul_one, hmean.tsum_eq]
        have h2p : ∑' x : ℤ × ℤ, p x.1 * ((x.2 : ℝ) * convPow p n x.2) = 0 := by
          rw [h2.tsum_prod]
          simp_rw [tsum_mul_left, ih_mean.tsum_eq, mul_zero, tsum_zero]
        rw [hfn, h1.tsum_add h2, h1p, h2p, add_zero]
      have hsumm : Summable (fun y : ℤ => (y : ℝ) * convPow p (n + 1) y) :=
        hswap.congr fun y => by dsimp [convPow, conv]; rw [tsum_mul_left]
      exact (hsum_eq.trans hrhs) ▸ hsumm.hasSum
    -- Variance of `convPow p (n + 1)`
    have hprod_v : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 * (p x.1 * convPow p n x.2)) := by
      have h1 : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) ^ 2 * p x.1) * convPow p n x.2) :=
        Summable.mul_of_nonneg (f := fun k : ℤ => (k : ℝ) ^ 2 * p k) (g := convPow p n)
          hvar.summable hq_sum.summable
          (fun k => mul_nonneg (sq_nonneg _) (hp_nn k)) (fun k => hq_nn k)
      have h2 : Summable (fun x : ℤ × ℤ => p x.1 * ((x.2 : ℝ) ^ 2 * convPow p n x.2)) :=
        Summable.mul_of_nonneg (f := p) (g := fun k : ℤ => (k : ℝ) ^ 2 * convPow p n k)
          hp_sum.summable ih_var.summable
          (fun k => hp_nn k) (fun k => mul_nonneg (sq_nonneg _) (hq_nn k))
      refine ((h1.add h2).mul_left 2).of_nonneg_of_le
        (fun x => mul_nonneg (sq_nonneg _) (mul_nonneg (hp_nn x.1) (hq_nn x.2))) (fun x => ?_)
      have hsq : ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 ≤ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) := by
        have : 0 ≤ ((x.1 : ℝ) - (x.2 : ℝ)) ^ 2 := sq_nonneg _
        linarith
      calc ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 * (p x.1 * convPow p n x.2)
          ≤ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (p x.1 * convPow p n x.2) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (hp_nn _) (hq_nn _))
        _ = 2 * (((x.1 : ℝ) ^ 2 * p x.1) * convPow p n x.2 + p x.1 * ((x.2 : ℝ) ^ 2 * convPow p n x.2)) := by ring
    have he_v : Summable (fun x : ℤ × ℤ => (x.2 : ℝ) ^ 2 * (p x.1 * convPow p n (x.2 - x.1))) :=
      (e.summable_iff (f := fun x : ℤ × ℤ => (x.2 : ℝ) ^ 2 * (p x.1 * convPow p n (x.2 - x.1)))).1
        (hprod_v.congr fun x => by dsimp [e]; push_cast; ring)
    have hvar_succ : HasSum (fun y : ℤ => (y : ℝ) ^ 2 * convPow p (n + 1) y) (((n + 1 : ℕ) : ℝ) * σ ^ 2) := by
      have hswap : Summable (fun y : ℤ => ∑' k : ℤ, (y : ℝ) ^ 2 * (p k * convPow p n (y - k))) :=
        he_v.prod_symm.prod
      have hsum_eq : ∑' y : ℤ, (y : ℝ) ^ 2 * convPow p (n + 1) y =
          ∑' x : ℤ × ℤ, ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 * (p x.1 * convPow p n x.2) := by
        have h1 : ∀ y : ℤ, (y : ℝ) ^ 2 * convPow p (n + 1) y =
            ∑' k : ℤ, (y : ℝ) ^ 2 * (p k * convPow p n (y - k)) := fun y => by
          dsimp [convPow, conv]; rw [tsum_mul_left]
        simp_rw [h1]
        have h_prod : ∑' y : ℤ, ∑' k : ℤ, (y : ℝ) ^ 2 * (p k * convPow p n (y - k)) =
            ∑' b : ℤ × ℤ, (b.1 : ℝ) ^ 2 * (p b.2 * convPow p n (b.1 - b.2)) :=
          he_v.prod_symm.tsum_prod.symm
        rw [h_prod]
        have hsw : ∑' x : ℤ × ℤ, (x.2 : ℝ) ^ 2 * (p x.1 * convPow p n (x.2 - x.1)) =
            ∑' b : ℤ × ℤ, (b.1 : ℝ) ^ 2 * (p b.2 * convPow p n (b.1 - b.2)) :=
          (Equiv.prodComm ℤ ℤ).tsum_eq (fun b : ℤ × ℤ => (b.1 : ℝ) ^ 2 * (p b.2 * convPow p n (b.1 - b.2)))
        rw [← hsw, ← e.tsum_eq (fun x : ℤ × ℤ => (x.2 : ℝ) ^ 2 * (p x.1 * convPow p n (x.2 - x.1)))]
        refine tsum_congr fun x => ?_
        dsimp [e]; push_cast; ring
      have hrhs : ∑' x : ℤ × ℤ, ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 * (p x.1 * convPow p n x.2) =
          ((n + 1 : ℕ) : ℝ) * σ ^ 2 := by
        have h1 : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) ^ 2 * p x.1) * convPow p n x.2) :=
          Summable.mul_of_nonneg (f := fun k : ℤ => (k : ℝ) ^ 2 * p k) (g := convPow p n)
            hvar.summable hq_sum.summable
            (fun k => mul_nonneg (sq_nonneg _) (hp_nn k)) (fun k => hq_nn k)
        have h2 : Summable (fun x : ℤ × ℤ => p x.1 * ((x.2 : ℝ) ^ 2 * convPow p n x.2)) :=
          Summable.mul_of_nonneg (f := p) (g := fun k : ℤ => (k : ℝ) ^ 2 * convPow p n k)
            hp_sum.summable ih_var.summable
            (fun k => hp_nn k) (fun k => mul_nonneg (sq_nonneg _) (hq_nn k))
        have h3' : Summable (fun x : ℤ × ℤ => ((x.1 : ℝ) * p x.1) * ((x.2 : ℝ) * convPow p n x.2)) :=
          Summable.of_norm ((Summable.mul_of_nonneg hp1 hq1
            (fun k => mul_nonneg (abs_nonneg _) (hp_nn k))
            (fun k => mul_nonneg (abs_nonneg _) (hq_nn k))).congr fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hp_nn _), abs_of_nonneg (hq_nn _)])
        have h3 : Summable (fun x : ℤ × ℤ => 2 * (((x.1 : ℝ) * p x.1) * ((x.2 : ℝ) * convPow p n x.2))) :=
          h3'.mul_left 2
        have hfn : (fun x : ℤ × ℤ => ((x.1 : ℝ) + (x.2 : ℝ)) ^ 2 * (p x.1 * convPow p n x.2)) =
            fun x => (((x.1 : ℝ) ^ 2 * p x.1) * convPow p n x.2 + p x.1 * ((x.2 : ℝ) ^ 2 * convPow p n x.2)) +
              2 * (((x.1 : ℝ) * p x.1) * ((x.2 : ℝ) * convPow p n x.2)) := by
          ext x; ring
        have h1p : ∑' x : ℤ × ℤ, ((x.1 : ℝ) ^ 2 * p x.1) * convPow p n x.2 = σ ^ 2 := by
          rw [h1.tsum_prod]
          simp_rw [tsum_mul_left, hq_sum.tsum_eq, mul_one, hvar.tsum_eq]
        have h2p : ∑' x : ℤ × ℤ, p x.1 * ((x.2 : ℝ) ^ 2 * convPow p n x.2) = (n : ℝ) * σ ^ 2 := by
          rw [h2.tsum_prod]
          simp_rw [tsum_mul_left, ih_var.tsum_eq, tsum_mul_right, hp_sum.tsum_eq, one_mul]
        have h3p : ∑' x : ℤ × ℤ, ((x.1 : ℝ) * p x.1) * ((x.2 : ℝ) * convPow p n x.2) = 0 := by
          rw [h3'.tsum_prod]
          simp_rw [tsum_mul_left, ih_mean.tsum_eq, mul_zero, tsum_zero]
        rw [hfn, (h1.add h2).tsum_add h3, h1.tsum_add h2, tsum_mul_left, h1p, h2p, h3p]
        push_cast; ring
      have hsumm : Summable (fun y : ℤ => (y : ℝ) ^ 2 * convPow p (n + 1) y) :=
        hswap.congr fun y => by dsimp [convPow, conv]; rw [tsum_mul_left]
      exact (hsum_eq.trans hrhs) ▸ hsumm.hasSum
    exact ⟨hmean_succ, hvar_succ⟩

lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]
      linarith [le_max_left b 0, le_abs_self (a - b)]
    · rw [max_eq_right (le_of_not_ge ha)]
      linarith [le_max_right b 0, abs_nonneg (a - b)]
  · by_cases hb : 0 ≤ b
    · rw [max_eq_left hb]
      linarith [le_max_left a 0, neg_le_abs (a - b)]
    · rw [max_eq_right (le_of_not_ge hb)]
      linarith [le_max_right a 0, abs_nonneg (a - b)]

/-- Riemann-sum convergence for `z ↦ |z| * max ((z² - 1) φ(z)) 0`:
`(1 / (2 σ_n)) ∑' y : ℤ, |y / σ_n| * max (((y / σ_n)² - 1) φ(y / σ_n)) 0 → 2 φ(1)`. -/
lemma riemann_sum_phi_pp_pos {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => (1 / (2 * sigmaN σ n)) * ∑' y : ℤ,
      |(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0)
      atTop (𝓝 (2 * stdNormalPDF 1)) := by
  let F : ℝ → ℝ := fun z => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0
  have hF_nn : ∀ z : ℝ, 0 ≤ F z := fun z => mul_nonneg (abs_nonneg z) (le_max_right _ _)
  have hF_cont : Continuous F := by
    dsimp [F, stdNormalPDF]
    fun_prop
  have hF_int : Integrable F volume := by
    have h1 : Integrable (fun z : ℝ => 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2))) volume := by
      have hi0 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 0
      have hi3 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 3
      have hfn : (fun z : ℝ => 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2))) =
          fun z => 2 * (|z| ^ 0 * Real.exp (-(1 / 2) * z ^ 2) + |z| ^ 3 * Real.exp (-(1 / 2) * z ^ 2)) := by
        ext z; simp; ring
      rw [hfn]; exact (hi0.add hi3).const_mul 2
    refine h1.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn z)]
    dsimp [F]
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
    have hmax : max ((z ^ 2 - 1) * stdNormalPDF z) 0 ≤ (z ^ 2 + 1) * Real.exp (-z ^ 2 / 2) := by
      refine max_le ?_ (by positivity)
      dsimp [stdNormalPDF]
      calc (z ^ 2 - 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
          ≤ (z ^ 2 + 1) * (1 * Real.exp (-z ^ 2 / 2)) := by
            apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = (z ^ 2 + 1) * Real.exp (-z ^ 2 / 2) := by ring
    have hle : |z| ≤ 1 + |z| ^ 3 := by
      by_cases hz : |z| ≤ 1
      · linarith [pow_nonneg (abs_nonneg z) 3]
      · push Not at hz
        have h1z : |z| ≤ |z| ^ 2 := by nlinarith
        have h2z : |z| ^ 2 ≤ |z| ^ 3 := by nlinarith
        linarith
    calc |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0
        ≤ |z| * ((z ^ 2 + 1) * Real.exp (-z ^ 2 / 2)) := by gcongr
      _ = (|z| ^ 3 + |z|) * Real.exp (-z ^ 2 / 2) := by
          rw [← mul_assoc, show |z| * (z ^ 2 + 1) = |z| ^ 3 + |z| by rw [← sq_abs z]; ring]
      _ ≤ 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2)) := by
          have : |z| ^ 3 + |z| ≤ 2 * (1 + |z| ^ 3) := by linarith
          calc (|z| ^ 3 + |z|) * Real.exp (-z ^ 2 / 2)
              ≤ (2 * (1 + |z| ^ 3)) * Real.exp (-z ^ 2 / 2) := by gcongr
            _ = 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2)) := by ring
  have hF_lim : ∫ z : ℝ, F z = 4 * stdNormalPDF 1 := by
    have h := integral_pos_part_phi_pp
    change (1 / 2 : ℝ) * ∫ z : ℝ, F z = 2 * stdNormalPDF 1 at h
    linarith
  have hsum_main : Tendsto (fun n : ℕ => (sigmaN σ n)⁻¹ * ∑' y : ℤ, F ((y : ℝ) / sigmaN σ n))
      atTop (𝓝 (∫ z : ℝ, F z)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hF_int_tend : Tendsto (fun R : ℝ => ∫ z in (-R)..R, F z) atTop (𝓝 (∫ z : ℝ, F z)) :=
      intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id
    obtain ⟨A₀, hA₀⟩ := Metric.tendsto_atTop.1 hF_int_tend (δ / 4) (by linarith)
    let A : ℝ := max 1 (max A₀ ((12288 / δ) + 1))
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA_int : |(∫ z in (-A)..A, F z) - (∫ z : ℝ, F z)| < δ / 4 := by
      have h := hA₀ A (le_trans (le_max_left _ _) (le_max_right _ _))
      rwa [Real.dist_eq] at h
    have hA_tail : 1536 / A ^ 4 < δ / 8 := by
      have h1 : 12288 / δ < A :=
        lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hA2 : A ≤ A ^ 2 := by nlinarith
      have hA4 : A ^ 2 ≤ A ^ 4 := by nlinarith
      have h2 : 12288 / δ < A ^ 4 := by linarith
      have h3 : 12288 < A ^ 4 * δ := (div_lt_iff₀ hδ).1 h2
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have huc : UniformContinuousOn F (Icc (-(A + 1)) (A + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
    obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / (8 * (A + 1))) (by positivity)
    obtain ⟨M_bd, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := F) (s := Icc (-(A + 1)) (A + 1)) hF_cont.continuousOn
    have hM_nn : 0 ≤ M_bd := (hF_nn 0).trans (by
      have h0 := hM_bd 0 ⟨by linarith, by linarith⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (hF_nn 0)] at h0)
    have hsig_top : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
    let S_bd : ℝ := max 2 (max (2 / r) (64 * (M_bd + 1) / δ))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsig_top.eventually_ge_atTop S_bd)
    refine ⟨N, fun n hn => ?_⟩
    have hsig_ge : S_bd ≤ sigmaN σ n := hN n hn
    have hsig2 : 2 ≤ sigmaN σ n := le_trans (le_max_left _ _) hsig_ge
    have hsig : 0 < sigmaN σ n := by linarith
    have hinv_r : (sigmaN σ n)⁻¹ < r := by
      have h1 : 2 / r ≤ sigmaN σ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsig_ge
      have h2 : 2 ≤ sigmaN σ n * r := (div_le_iff₀ hr_pos).1 h1
      rw [inv_lt_iff_one_lt_mul₀ hsig]; linarith
    have hinv_M : (M_bd + 1) / sigmaN σ n < δ / 32 := by
      have h1 : 64 * (M_bd + 1) / δ ≤ sigmaN σ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsig_ge
      have h2 : 64 * (M_bd + 1) ≤ sigmaN σ n * δ := (div_le_iff₀ hδ).1 h1
      rw [div_lt_div_iff₀ hsig (by norm_num)]
      have h3 : (M_bd + 1) * 32 < 64 * (M_bd + 1) := by linarith
      linarith [mul_comm (sigmaN σ n) δ]
    have hR : 2 ≤ A * sigmaN σ n := by nlinarith
    obtain ⟨hs_tail, hle_tail⟩ := phi_pp_tail_bound hsig hA1 hR
    have hF_sum : Summable (fun y : ℤ => F ((y : ℝ) / sigmaN σ n)) := by
      let S_box : Finset ℤ := Finset.Icc (-Nat.floor (A * sigmaN σ n) : ℤ) (Nat.floor (A * sigmaN σ n) : ℤ)
      have htail_F : Summable (fun y : ℤ =>
          if A * sigmaN σ n < |(y : ℝ)| then F ((y : ℝ) / sigmaN σ n) else 0) := by
        refine (hs_tail.mul_left (sigmaN σ n ^ 2)).of_nonneg_of_le (fun y => by split_ifs <;> [exact hF_nn _; exact le_rfl]) (fun y => ?_)
        split_ifs with hy
        · dsimp [F]
          have h1 : |((y : ℝ) / sigmaN σ n)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 ≤
              |(y : ℝ)| / sigmaN σ n * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| := by
            rw [abs_div, abs_of_pos hsig]
            exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (by positivity)
          calc |((y : ℝ) / sigmaN σ n)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0
              ≤ |(y : ℝ)| / sigmaN σ n * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| := h1
            _ = sigmaN σ n ^ 2 * (|(y : ℝ)| * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3) := by
                field_simp [hsig.ne']
        · simp
      have hfin_F : Summable (fun y : ℤ =>
          if |(y : ℝ)| ≤ A * sigmaN σ n then F ((y : ℝ) / sigmaN σ n) else 0) := by
        refine summable_of_ne_finset_zero (s := S_box) fun y hy => ?_
        have hnot : ¬ (|(y : ℝ)| ≤ A * sigmaN σ n) := by
          intro hle; apply hy; simp only [S_box, Finset.mem_Icc]
          have hfl : y ≤ (Nat.floor (A * sigmaN σ n) : ℤ) := by
            have hlt : (y : ℝ) < ((Nat.floor (A * sigmaN σ n) : ℤ) + 1 : ℤ) := by
              push_cast; exact lt_of_le_of_lt (abs_le.1 hle).2 (Nat.lt_floor_add_one _)
            exact Int.le_of_lt_add_one (by exact_mod_cast hlt)
          have hfl' : -(Nat.floor (A * sigmaN σ n) : ℤ) ≤ y := by
            rw [neg_le]
            have hlt : ((-y : ℤ) : ℝ) < ((Nat.floor (A * sigmaN σ n) : ℤ) + 1 : ℤ) := by
              push_cast; exact lt_of_le_of_lt (neg_le.1 (abs_le.1 hle).1) (Nat.lt_floor_add_one _)
            exact Int.le_of_lt_add_one (by exact_mod_cast hlt)
          exact ⟨hfl', hfl⟩
        simp [hnot]
      refine (hfin_F.add htail_F).of_nonneg_of_le (fun y => hF_nn _) (fun y => ?_)
      by_cases hle : |(y : ℝ)| ≤ A * sigmaN σ n
      · simp [hle, not_lt.2 hle]
      · simp [hle, lt_of_not_ge hle]
    let K : ℕ := Nat.floor (A * sigmaN σ n)
    let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hS_iff : ∀ y : ℤ, y ∈ S ↔ |(y : ℝ)| ≤ A * sigmaN σ n := by
      intro y; simp only [S, Finset.mem_Icc, abs_le]
      have h1 : (y : ℝ) ≤ A * sigmaN σ n ↔ y ≤ (K : ℤ) :=
        ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
         fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
      have h2 : -(A * sigmaN σ n) ≤ (y : ℝ) ↔ -(K : ℤ) ≤ y := by
        rw [neg_le, neg_le (a := (K : ℤ))]
        exact ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
          fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
      exact ⟨fun ⟨a, b⟩ => ⟨h2.2 a, h1.2 b⟩, fun ⟨a, b⟩ => ⟨h2.1 a, h1.1 b⟩⟩
    -- Tail of sum `≤ 1536 / A^4 < δ / 8`
    have htail_sum_le : (sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y : ℝ) / sigmaN σ n) < δ / 8 := by
      have hcompl_eq : ∑' y : {y : ℤ // y ∉ S}, F ((y : ℝ) / sigmaN σ n) =
          ∑' y : ℤ, if y ∉ S then F ((y : ℝ) / sigmaN σ n) else 0 := by
        have h1 : (∑' y : {y : ℤ // y ∉ S}, F ((y : ℝ) / sigmaN σ n)) =
            ∑' y : ({y : ℤ | y ∉ S} : Set ℤ), F ((y.1 : ℝ) / sigmaN σ n) := rfl
        rw [h1, tsum_subtype ({y : ℤ | y ∉ S} : Set ℤ) (fun y => F ((y : ℝ) / sigmaN σ n))]
        refine tsum_congr fun y => by simp [Set.indicator]
      rw [hcompl_eq]
      have hpt : ∀ y : ℤ, (if y ∉ S then F ((y : ℝ) / sigmaN σ n) else 0) ≤
          sigmaN σ n ^ 2 * (if A * sigmaN σ n < |(y : ℝ)| then
            |(y : ℝ)| * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3 else 0) := by
        intro y
        by_cases hy : y ∈ S
        · simp [hy]; positivity
        · have hlt : A * sigmaN σ n < |(y : ℝ)| := lt_of_not_ge (fun h => hy ((hS_iff y).2 h))
          simp only [hy, not_false_eq_true, ↓reduceIte, hlt]
          dsimp [F]
          calc |((y : ℝ) / sigmaN σ n)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0
              ≤ (|(y : ℝ)| / sigmaN σ n) * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| := by
                rw [abs_div, abs_of_pos hsig]
                exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (by positivity)
            _ = sigmaN σ n ^ 2 * (|(y : ℝ)| * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3) := by
                field_simp [hsig.ne']
      have hs_if : Summable (fun y : ℤ => if y ∉ S then F ((y : ℝ) / sigmaN σ n) else 0) :=
        Summable.of_nonneg_of_le
          (fun y => by by_cases hy : y ∈ S <;> simp [hy, hF_nn]) hpt
          (hs_tail.mul_left (sigmaN σ n ^ 2))
      calc (sigmaN σ n)⁻¹ * ∑' y : ℤ, (if y ∉ S then F ((y : ℝ) / sigmaN σ n) else 0)
          ≤ (sigmaN σ n)⁻¹ * (sigmaN σ n ^ 2 * ∑' y : ℤ, (if A * sigmaN σ n < |(y : ℝ)| then
              |(y : ℝ)| * |(((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3 else 0)) := by
            gcongr
            rw [← tsum_mul_left]
            exact hs_if.tsum_le_tsum hpt (hs_tail.mul_left _)
        _ ≤ (sigmaN σ n)⁻¹ * (sigmaN σ n ^ 2 * (1536 / (A ^ 4 * sigmaN σ n))) := by gcongr
        _ = 1536 / A ^ 4 := by field_simp [hsig.ne']
        _ < δ / 8 := hA_tail
    -- Riemann sum on `[-K/σ_n, K/σ_n]` vs `∫_{-A}^A F`
    let S_riem : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
    have hriem_eq : ∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z =
        ∑ y ∈ S_riem, ∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
          (F ((y : ℝ) / sigmaN σ n) - F z) := by
      have hint_sum : ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z =
          ∑ y ∈ S_riem, ∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n), F z := by
        have hIco : S_riem = Finset.image (fun m : ℕ => -(K : ℤ) + (m : ℤ)) (Finset.range (2 * K)) := by
          ext y; simp only [S_riem, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨(y + (K : ℤ)).toNat, by omega, ?_⟩
            have := Int.toNat_of_nonneg (by omega : 0 ≤ y + (K : ℤ))
            omega
          · rintro ⟨m, hm, rfl⟩; omega
        rw [hIco, Finset.sum_image (fun a _ b _ hab => by omega)]
        have htele_int : ∀ M : ℕ,
            ∑ m ∈ Finset.range M,
              ∫ z in (((-(K : ℤ) + (m : ℤ) : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (m : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n), F z =
            ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (M : ℤ) : ℤ) : ℝ) / sigmaN σ n), F z := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hF_cont.intervalIntegrable ((-(K : ℤ) : ℝ) / sigmaN σ n)
                (((-(K : ℤ) + (M : ℤ) : ℤ) : ℝ) / sigmaN σ n))
              (hF_cont.intervalIntegrable (((-(K : ℤ) + (M : ℤ) : ℤ) : ℝ) / sigmaN σ n)
                (((-(K : ℤ) + (M : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n))
            convert hadd using 2 <;> push_cast <;> ring
        convert (htele_int (2 * K)).symm using 2
        push_cast; ring
      rw [hint_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hlen : (((y + 1 : ℤ) : ℝ) / sigmaN σ n) - ((y : ℝ) / sigmaN σ n) = (sigmaN σ n)⁻¹ := by
        push_cast; ring
      have hc : (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) =
          ∫ _z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n), F ((y : ℝ) / sigmaN σ n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [hc, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _)]
    have hriem_bound : |∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z| < δ / 4 := by
      rw [hriem_eq]
      have hterm : ∀ y ∈ S_riem,
          |∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
            (F ((y : ℝ) / sigmaN σ n) - F z)| ≤
            (sigmaN σ n)⁻¹ * (δ / (8 * (A + 1))) := by
        intro y hy
        simp only [S_riem, Finset.mem_Ico] at hy
        have hle_end : (y : ℝ) / sigmaN σ n ≤ ((y + 1 : ℤ) : ℝ) / sigmaN σ n := by
          apply div_le_div_of_nonneg_right _ hsig.le
          exact_mod_cast (by omega : y ≤ y + 1)
        have hK_le : (K : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
        have hy_mem : (y : ℝ) / sigmaN σ n ∈ Icc (-(A + 1)) (A + 1) := by
          have h1 : -(A * sigmaN σ n) ≤ (y : ℝ) := by
            have : -(K : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy.1
            linarith
          have h2 : (y : ℝ) ≤ A * sigmaN σ n := by
            have : (y : ℝ) ≤ (K : ℝ) := by exact_mod_cast hy.2.le
            linarith
          exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
        have hbd_int : ∀ z ∈ Icc ((y : ℝ) / sigmaN σ n) (((y + 1 : ℤ) : ℝ) / sigmaN σ n),
            |F ((y : ℝ) / sigmaN σ n) - F z| ≤ δ / (8 * (A + 1)) := by
          intro z hz
          have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) := by
            have h1 : z ≤ ((K + 1 : ℤ) : ℝ) / sigmaN σ n := by
              refine hz.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : y + 1 ≤ K + 1)) hsig.le)
            have h2 : ((K + 1 : ℤ) : ℝ) / sigmaN σ n ≤ A + 1 := by
              rw [div_le_iff₀ hsig]; push_cast; linarith
            exact ⟨le_trans hy_mem.1 hz.1, le_trans h1 h2⟩
          have hdist : dist ((y : ℝ) / sigmaN σ n) z < r := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hz.1), neg_sub]
            calc z - (y : ℝ) / sigmaN σ n
                ≤ ((y + 1 : ℤ) : ℝ) / sigmaN σ n - (y : ℝ) / sigmaN σ n := by linarith [hz.2]
              _ = (sigmaN σ n)⁻¹ := by push_cast; ring
              _ < r := hinv_r
          exact (hr _ hy_mem _ hz_mem hdist).le
        calc |∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
              (F ((y : ℝ) / sigmaN σ n) - F z)|
            ≤ ∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
                |F ((y : ℝ) / sigmaN σ n) - F z| :=
              intervalIntegral.abs_integral_le_integral_abs hle_end
          _ ≤ ∫ _z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
                (δ / (8 * (A + 1))) :=
              intervalIntegral.integral_mono_on hle_end
                ((continuous_const.sub hF_cont).abs.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) hbd_int
          _ = (sigmaN σ n)⁻¹ * (δ / (8 * (A + 1))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              congr 1; push_cast; ring
      have hcard : (S_riem.card : ℝ) ≤ 2 * A * sigmaN σ n := by
        have hc : S_riem.card = 2 * K := by simp only [S_riem, Int.card_Ico]; omega
        have hfl : (K : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
        rw [hc]; push_cast; linarith
      calc |∑ y ∈ S_riem, ∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
            (F ((y : ℝ) / sigmaN σ n) - F z)|
          ≤ ∑ y ∈ S_riem, |∫ z in ((y : ℝ) / sigmaN σ n)..(((y + 1 : ℤ) : ℝ) / sigmaN σ n),
              (F ((y : ℝ) / sigmaN σ n) - F z)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ S_riem, (sigmaN σ n)⁻¹ * (δ / (8 * (A + 1))) := Finset.sum_le_sum hterm
        _ = (S_riem.card : ℝ) * ((sigmaN σ n)⁻¹ * (δ / (8 * (A + 1)))) := by simp
        _ ≤ (2 * A * sigmaN σ n) * ((sigmaN σ n)⁻¹ * (δ / (8 * (A + 1)))) := by gcongr
        _ = A / (A + 1) * (δ / 4) := by field_simp [hsig.ne']; ring
        _ < 1 * (δ / 4) := by
            gcongr; rw [div_lt_one (by linarith)]; linarith
        _ = δ / 4 := one_mul _
    -- Extra boundary term `y = K` in `S = insert K S_riem`
    have hS_eq : S = insert (K : ℤ) S_riem := by
      ext y; simp only [S, S_riem, Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hK_nmem : (K : ℤ) ∉ S_riem := by simp only [S_riem, Finset.mem_Ico]; omega
    have hK_bd : (sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n) < δ / 32 := by
      have hK_mem : (K : ℝ) / sigmaN σ n ∈ Icc (-(A + 1)) (A + 1) := by
        have hfl : (K : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
        exact ⟨by rw [le_div_iff₀ hsig]; nlinarith, by rw [div_le_iff₀ hsig]; linarith⟩
      have hFK : F ((K : ℝ) / sigmaN σ n) ≤ M_bd := by
        have h1 := hM_bd ((K : ℝ) / sigmaN σ n) hK_mem
        rwa [Real.norm_eq_abs, abs_of_nonneg (hF_nn _)] at h1
      calc (sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n)
          ≤ (sigmaN σ n)⁻¹ * M_bd := by gcongr
        _ < (M_bd + 1) / sigmaN σ n := by
            rw [inv_mul_eq_div, div_lt_div_iff₀ hsig hsig]; linarith
        _ < δ / 32 := hinv_M
    -- Boundary integrals between `±A` and `±K/σ_n`
    have hbd_int_diff : |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z) -
        (∫ z in (-A)..A, F z)| < δ / 16 := by
      have hK_le : (K : ℝ) / sigmaN σ n ≤ A := by
        rw [div_le_iff₀ hsig]; exact Nat.floor_le (by positivity)
      have hA_le : A < ((K : ℝ) + 1) / sigmaN σ n := by
        rw [lt_div_iff₀ hsig]; exact Nat.lt_floor_add_one _
      have h1 : (∫ z in (-A)..A, F z) -
          (∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z) =
          (∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), F z) +
          (∫ z in ((K : ℝ) / sigmaN σ n)..A, F z) := by
        have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hF_cont.intervalIntegrable (-A) ((-(K : ℤ) : ℝ) / sigmaN σ n))
          (hF_cont.intervalIntegrable ((-(K : ℤ) : ℝ) / sigmaN σ n) ((K : ℝ) / sigmaN σ n))
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hF_cont.intervalIntegrable (-A) ((K : ℝ) / sigmaN σ n))
          (hF_cont.intervalIntegrable ((K : ℝ) / sigmaN σ n) A)
        linarith
      rw [abs_sub_comm, h1]
      have hleft_le : |∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), F z| ≤ (M_bd + 1) / sigmaN σ n := by
        have hle1 : -A ≤ (-(K : ℤ) : ℝ) / sigmaN σ n := by
          rw [le_div_iff₀ hsig]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ A * sigmaN σ n)]
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle1 (fun _ _ => hF_nn _))]
        calc ∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), F z
            ≤ ∫ _z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), M_bd :=
              intervalIntegral.integral_mono_on hle1 (hF_cont.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun z hz => by
                  have hk0 : (-(K : ℤ) : ℝ) / sigmaN σ n ≤ 0 :=
                    div_nonpos_of_nonpos_of_nonneg (by simp) hsig.le
                  have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) :=
                    ⟨by linarith [hz.1], by linarith [hz.2, hk0]⟩
                  have hmb := hM_bd z hz_mem
                  rwa [Real.norm_eq_abs, abs_of_nonneg (hF_nn _)] at hmb
          _ = (((-(K : ℤ) : ℝ) / sigmaN σ n) - (-A)) * M_bd := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (sigmaN σ n)⁻¹ * M_bd := by
              gcongr
              rw [sub_neg_eq_add, div_add', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
              · push_cast; linarith [Nat.lt_floor_add_one (A * sigmaN σ n)]
              · exact hsig.ne'
          _ ≤ (M_bd + 1) / sigmaN σ n := by
              rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hsig.le
      have hright_le : |∫ z in ((K : ℝ) / sigmaN σ n)..A, F z| ≤ (M_bd + 1) / sigmaN σ n := by
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hK_le (fun _ _ => hF_nn _))]
        calc ∫ z in ((K : ℝ) / sigmaN σ n)..A, F z
            ≤ ∫ _z in ((K : ℝ) / sigmaN σ n)..A, M_bd :=
              intervalIntegral.integral_mono_on hK_le (hF_cont.intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun z hz => by
                  have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) :=
                    ⟨by linarith [hz.1, show 0 ≤ (K : ℝ) / sigmaN σ n by positivity], by linarith [hz.2]⟩
                  have hmb := hM_bd z hz_mem
                  rwa [Real.norm_eq_abs, abs_of_nonneg (hF_nn _)] at hmb
          _ = (A - (K : ℝ) / sigmaN σ n) * M_bd := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (sigmaN σ n)⁻¹ * M_bd := by
              gcongr
              rw [sub_div', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
              · linarith [Nat.lt_floor_add_one (A * sigmaN σ n)]
              · exact hsig.ne'
          _ ≤ (M_bd + 1) / sigmaN σ n := by
              rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hsig.le
      calc |(∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), F z) + (∫ z in ((K : ℝ) / sigmaN σ n)..A, F z)|
          ≤ |∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), F z| + |∫ z in ((K : ℝ) / sigmaN σ n)..A, F z| :=
            abs_add_le _ _
        _ ≤ (M_bd + 1) / sigmaN σ n + (M_bd + 1) / sigmaN σ n := add_le_add hleft_le hright_le
        _ < δ / 32 + δ / 32 := add_lt_add hinv_M hinv_M
        _ = δ / 16 := by ring
    -- Combine all pieces
    have hsplit_F := hF_sum.sum_add_tsum_compl (s := S)
    have hS_ins : ∑ y ∈ S, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) =
        (sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n) +
        ∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) := by
      rw [hS_eq, Finset.sum_insert hK_nmem]; push_cast; rfl
    have hcompl_sub : (∑' x : ↑((S : Set ℤ)ᶜ), F ((x.1 : ℝ) / sigmaN σ n)) =
        ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n) := rfl
    rw [Real.dist_eq, ← hsplit_F, hcompl_sub, mul_add, Finset.mul_sum, hS_ins]
    have htri : |(sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n) +
        ∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) +
        (sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n) -
        ∫ z : ℝ, F z| ≤
        |(sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n)| +
        |∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) -
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z| +
        |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z) - (∫ z in (-A)..A, F z)| +
        |(∫ z in (-A)..A, F z) - (∫ z : ℝ, F z)| +
        |(sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n)| := by
      let a1 := (sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n)
      let a2 := ∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z
      let a3 := (∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), F z) - (∫ z in (-A)..A, F z)
      let a4 := (∫ z in (-A)..A, F z) - (∫ z : ℝ, F z)
      let a5 := (sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n)
      have h1 : (sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n) +
          ∑ y ∈ S_riem, (sigmaN σ n)⁻¹ * F ((y : ℝ) / sigmaN σ n) +
          (sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n) -
          ∫ z : ℝ, F z = a1 + a2 + a3 + a4 + a5 := by
        dsimp [a1, a2, a3, a4, a5]; ring
      rw [h1]
      linarith [abs_add_le (a1 + a2 + a3 + a4) a5, abs_add_le (a1 + a2 + a3) a4,
        abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
    have hK_abs : |(sigmaN σ n)⁻¹ * F ((K : ℝ) / sigmaN σ n)| < δ / 32 := by
      rwa [abs_of_nonneg (mul_nonneg (by positivity) (hF_nn _))]
    have htail_abs : |(sigmaN σ n)⁻¹ * ∑' y : {y : ℤ // y ∉ S}, F ((y.1 : ℝ) / sigmaN σ n)| < δ / 8 := by
      rwa [abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => hF_nn _))]
    have hA_int' : |(∫ z in (-A)..A, F z) - (∫ z : ℝ, F z)| < δ / 4 := hA_int
    have h_riem' := hriem_bound
    linarith [htri, hK_abs, h_riem', hbd_int_diff, hA_int', htail_abs]
  have hhalf := hsum_main.const_mul (1 / 2 : ℝ)
  have hlim_eq : (1 / 2 : ℝ) * ∫ z : ℝ, F z = 2 * stdNormalPDF 1 := by linarith
  rw [hlim_eq] at hhalf
  refine hhalf.congr fun n => ?_
  dsimp [F]; ring

/-- **Step 2 (`S-prop:shape_index(iv)` upper bound)**:
If `U_n` is the sum of `n` i.i.d. integer steps with mean `0`, variance `σ² ∈ (0, ∞)` and
maximal span `1`, and `0 ∉ 𝒳`, `±1 ∈ 𝒳`, then `limsup_{n → ∞} σ_n ι_n(𝒳) ≤ 2 φ(1)`. -/
theorem prop_shape_index_iv_upper {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳 < 2 * stdNormalPDF 1 + ε := by
  intro ε hε
  obtain ⟨hsum_L1, hL1⟩ := shape_L1 hp_nn hp_sum hσ hmean hvar hspan
  have hriem := riemann_sum_phi_pp_pos hσ
  have hsig_pos : ∀ᶠ n : ℕ in atTop, 0 < sigmaN σ n :=
    (Filter.eventually_ge_atTop 1).mono fun n hn => sigmaN_pos hσ hn
  filter_upwards [hsum_L1, hL1.eventually (gt_mem_nhds hε),
    hriem.eventually (gt_mem_nhds (by linarith : 2 * stdNormalPDF 1 < 2 * stdNormalPDF 1 + ε / 2)),
    hsig_pos] with n hn_sum hn_L1 hn_riem hsig
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n y) :=
    summable_abs_mul_of_hasSum_sq hnn (convPow_hasSum hp_nn hp_sum n)
      (convPow_moments hp_nn hp_sum hmean hvar n).2
  have hiii := prop_shape_index_iii_upper hnn hsum habs h0 h1 hm1
  -- Bound `(1/2) σ_n ∑' y, |y| (Δ²μ_n(y))_+` using `shape_L1` + `riemann_sum_phi_pp_pos`
  have hs_d2 : Summable (fun y : ℤ => d2 (convPow p n) y) :=
    ((((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum).add
      ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)).sub (hsum.mul_left 2)).congr
      fun y => by
        change d2 (convPow p n) y = convPow p n (y + 1) + convPow p n (y - 1) - 2 * convPow p n y
        rfl
  have hs_abs_d2 : Summable (fun y : ℤ => |(y : ℝ)| * d2 (convPow p n) y) := by
    have h1 : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n (y + 1)) := by
      have := ((Equiv.addRight (1 : ℤ)).summable_iff.2 habs).add
        ((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum)
      refine this.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hnn _)) (fun y => ?_)
      have htri : |(y : ℝ)| ≤ |((y + 1 : ℤ) : ℝ)| + 1 := by
        have this : |(y : ℝ) - 0| ≤ |(y : ℝ) - ((y : ℝ) + 1)| + |((y : ℝ) + 1) - 0| := abs_sub_le _ _ _
        rw [sub_zero, sub_zero, show (y : ℝ) - ((y : ℝ) + 1) = -1 by ring, abs_neg, abs_one] at this
        push_cast
        linarith [this]
      calc |(y : ℝ)| * convPow p n (y + 1)
          ≤ (|((y + 1 : ℤ) : ℝ)| + 1) * convPow p n (y + 1) :=
            mul_le_mul_of_nonneg_right htri (hnn _)
        _ = |((y + 1 : ℤ) : ℝ)| * convPow p n (y + 1) + convPow p n (y + 1) := by ring
    have h2 : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n (y - 1)) := by
      have := ((Equiv.subRight (1 : ℤ)).summable_iff.2 habs).add
        ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)
      refine this.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hnn _)) (fun y => ?_)
      have htri : |(y : ℝ)| ≤ |((y - 1 : ℤ) : ℝ)| + 1 := by
        have := abs_add_le ((y - 1 : ℤ) : ℝ) (1 : ℝ)
        push_cast at this ⊢
        rw [sub_add_cancel, abs_one] at this
        linarith
      calc |(y : ℝ)| * convPow p n (y - 1)
          ≤ (|((y - 1 : ℤ) : ℝ)| + 1) * convPow p n (y - 1) :=
            mul_le_mul_of_nonneg_right htri (hnn _)
        _ = |((y - 1 : ℤ) : ℝ)| * convPow p n (y - 1) + convPow p n (y - 1) := by ring
    exact ((h1.add h2).sub (habs.mul_left 2)).congr fun y => by dsimp [d2]; ring
  have hs_pos_d2 : Summable (fun y : ℤ => |(y : ℝ)| * max (d2 (convPow p n) y) 0) :=
    (Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (le_max_right _ _))
      (fun y => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
      (by simpa [abs_mul] using hs_abs_d2.abs))
  have hs_phi : Summable (fun y : ℤ =>
      |(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0) := by
    have h1 : Summable (fun y : ℤ => |(y : ℝ)| *
        |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) :=
      hn_sum.of_nonneg_of_le (fun _ => by positivity) (fun y => by
        refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsig.le) (abs_nonneg _))
    refine ((hs_pos_d2.add h1).mul_left (sigmaN σ n ^ 2)).of_nonneg_of_le (fun _ => by positivity) (fun y => ?_)
    have hmax : max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 / sigmaN σ n ^ 3 ≤
        max (d2 (convPow p n) y) 0 +
          |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| := by
      have hdiv : max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 / sigmaN σ n ^ 3 =
          max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 := by
        rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.2 (pow_pos hsig 3).le), zero_mul, ← div_eq_mul_inv]
      rw [hdiv]
      have hsub := abs_max_zero_sub_max_zero_le
        ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3)
        (d2 (convPow p n) y)
      rw [abs_sub_comm ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3)] at hsub
      linarith [le_abs_self (max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 -
        max (d2 (convPow p n) y) 0)]
    calc |(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0
        = sigmaN σ n ^ 2 * (|(y : ℝ)| * (max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 / sigmaN σ n ^ 3)) := by
          rw [abs_div, abs_of_pos hsig]; field_simp [hsig.ne']
      _ ≤ sigmaN σ n ^ 2 * (|(y : ℝ)| * (max (d2 (convPow p n) y) 0 +
            |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|)) := by
          gcongr
      _ = sigmaN σ n ^ 2 * (|(y : ℝ)| * max (d2 (convPow p n) y) 0 +
            |(y : ℝ)| * |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) := by
          ring
  have hs_phi_scaled : Summable (fun y : ℤ =>
      |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0) := by
    refine (hs_phi.mul_left ((sigmaN σ n ^ 2)⁻¹)).congr fun y => ?_
    rw [abs_div, abs_of_pos hsig,
      div_eq_mul_inv ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n))]
    have hmax0 : max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) * (sigmaN σ n ^ 3)⁻¹) 0 =
        max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 * (sigmaN σ n ^ 3)⁻¹ := by
      rw [max_mul_of_nonneg _ _ (inv_nonneg.2 (pow_pos hsig 3).le), zero_mul]
    rw [hmax0]
    field_simp [hsig.ne']
  have hs_err : Summable (fun y : ℤ => |(y : ℝ)| *
      |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) :=
    hn_sum.of_nonneg_of_le (fun _ => by positivity) (fun y =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsig.le) (abs_nonneg _))
  have hpt_le : ∀ y : ℤ, |(y : ℝ)| * max (d2 (convPow p n) y) 0 ≤
      |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 +
      |(y : ℝ)| * |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| := by
    intro y
    have hsub := abs_max_zero_sub_max_zero_le (d2 (convPow p n) y)
      ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3)
    have hle : max (d2 (convPow p n) y) 0 ≤
        max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 +
          |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| := by
          linarith [le_abs_self (max (d2 (convPow p n) y) 0 -
        max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0)]
    calc |(y : ℝ)| * max (d2 (convPow p n) y) 0
        ≤ |(y : ℝ)| * (max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 +
            |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = _ := by ring
  have htsum_le : ∑' y : ℤ, |(y : ℝ)| * max (d2 (convPow p n) y) 0 ≤
      ∑' y : ℤ, |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 +
      ∑' y : ℤ, |(y : ℝ)| * |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| := by
    rw [← hs_phi_scaled.tsum_add hs_err]
    exact hs_pos_d2.tsum_le_tsum hpt_le (hs_phi_scaled.add hs_err)
  have hphi_eq : (1 / 2 : ℝ) * sigmaN σ n *
      ∑' y : ℤ, |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 =
      (1 / (2 * sigmaN σ n)) * ∑' y : ℤ,
        |(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 := by
    have hfn : (fun y : ℤ => |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0) =
        fun y : ℤ => (sigmaN σ n ^ 2)⁻¹ * (|(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0) := by
      ext y
      rw [abs_div, abs_of_pos hsig,
        div_eq_mul_inv ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)),
        ← zero_mul ((sigmaN σ n ^ 3)⁻¹),
        ← max_mul_of_nonneg _ _ (inv_nonneg.2 (pow_pos hsig 3).le),
        zero_mul]
      field_simp [hsig.ne']
    rw [hfn, tsum_mul_left]
    field_simp [hsig.ne']
  have herr_le : sigmaN σ n * ∑' y : ℤ, |(y : ℝ)| *
      |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| < ε := by
    calc sigmaN σ n * ∑' y : ℤ, |(y : ℝ)| *
          |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|
        ≤ sigmaN σ n * ∑' y : ℤ, (sigmaN σ n + |(y : ℝ)|) *
            |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3| :=
          mul_le_mul_of_nonneg_left
            (hs_err.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsig.le) (abs_nonneg _)) hn_sum)
            hsig.le
      _ < ε := hn_L1
  letI : IsFiniteMeasure (intMeasure (convPow p n)) := intMeasure_isFinite hnn hsum
  calc sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳
      ≤ sigmaN σ n * ((1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (d2 (convPow p n) y) 0) :=
        mul_le_mul_of_nonneg_left hiii hsig.le
    _ = (1 / 2 : ℝ) * sigmaN σ n * ∑' y : ℤ, |(y : ℝ)| * max (d2 (convPow p n) y) 0 := by ring
    _ ≤ (1 / 2 : ℝ) * sigmaN σ n *
          (∑' y : ℤ, |(y : ℝ)| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3) 0 +
           ∑' y : ℤ, |(y : ℝ)| * |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) := by
        gcongr
    _ = (1 / (2 * sigmaN σ n)) * ∑' y : ℤ,
          |(y : ℝ) / sigmaN σ n| * max ((((y : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((y : ℝ) / sigmaN σ n)) 0 +
        (1 / 2 : ℝ) * (sigmaN σ n * ∑' y : ℤ, |(y : ℝ)| *
          |d2 (convPow p n) y - ((y / sigmaN σ n) ^ 2 - 1) * stdNormalPDF (y / sigmaN σ n) / sigmaN σ n ^ 3|) := by
        rw [← hphi_eq]; ring
    _ < (2 * stdNormalPDF 1 + ε / 2) + (1 / 2 : ℝ) * ε := by linarith
    _ = 2 * stdNormalPDF 1 + ε := by ring

/-- `limsup` form of Step 2 (`S-prop:shape_index(iv)` upper bound). -/
theorem prop_shape_index_iv_limsup {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    Filter.limsup (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳) atTop ≤ 2 * stdNormalPDF 1 := by
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hnn := convPow_nonneg hp_nn n
    have hsum := (convPow_hasSum hp_nn hp_sum n).summable
    letI : IsFiniteMeasure (intMeasure (convPow p n)) := intMeasure_isFinite hnn hsum
    have hsig : 0 ≤ sigmaN σ n := (sigmaN_pos hσ hn).le
    have hidx : 0 ≤ netIndex (intMeasure (convPow p n)) 𝒳 :=
      shapeIndex_nonneg _ _ (netM_pos h0) (fun y => abs_nonneg y)
    exact mul_nonneg hsig hidx
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳) :=
    ⟨2 * stdNormalPDF 1 + 1,
      (prop_shape_index_iv_upper hp_nn hp_sum hσ hmean hvar hspan h0 h1 hm1 1 zero_lt_one).mono
        fun n hn => hn.le⟩
  exact (Filter.limsup_le_iff hcb hbd).2 fun b hb =>
    prop_shape_index_iv_upper hp_nn hp_sum hσ hmean hvar hspan h0 h1 hm1
      (b - 2 * stdNormalPDF 1) (sub_pos.2 hb) |>.mono fun n hn => by linarith

end Step2Upper

/-! ## Section 3: Step 3 lower bound (`shape_star`) & full `S-prop:shape_index(iv)` -/

section Step3Lower

/-- Symmetry of `p` is preserved by `convPow`. -/
lemma convPow_even {p : ℤ → ℝ} (hsym : ∀ k : ℤ, p (-k) = p k) :
    ∀ (n : ℕ) (y : ℤ), convPow p n (-y) = convPow p n y
  | 0, y => by
    dsimp [convPow]
    simp [neg_eq_zero]
  | n + 1, y => by
    dsimp [convPow, conv]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp [Equiv.neg]
    rw [hsym k, show -y - -k = -(y - k) by ring, convPow_even hsym n (y - k)]

/-- Scaled threshold charge `T₀(z) = |z| 1_{|z| ≥ 1}`. -/
noncomputable def T0 (z : ℝ) : ℝ :=
  if 1 ≤ |z| then |z| else 0

lemma T0_nonneg (z : ℝ) : 0 ≤ T0 z := by
  dsimp [T0]; split_ifs <;> positivity

lemma T0_le_abs (z : ℝ) : T0 z ≤ |z| := by
  dsimp [T0]; split_ifs <;> [exact le_rfl; exact abs_nonneg z]

lemma T0_even (z : ℝ) : T0 (-z) = T0 z := by
  simp [T0]

/-- Expected threshold charge `G_n(j) = E[T_n(U_n + j)]` where `T_n(y) = |y| 1_{|y| ≥ σ_n}`. -/
noncomputable def Gn (p : ℤ → ℝ) (σ : ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∑' y : ℤ, (if sigmaN σ n ≤ |(y : ℝ)| then |(y : ℝ)| else 0) * convPow p n (y - j)

lemma Gn_even {p : ℤ → ℝ} (hsym : ∀ k : ℤ, p (-k) = p k) (σ : ℝ) (n : ℕ) (j : ℤ) :
    Gn p σ n (-j) = Gn p σ n j := by
  dsimp [Gn]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun y => ?_
  dsimp [Equiv.neg]
  have h1 : |((-y : ℤ) : ℝ)| = |(y : ℝ)| := by push_cast; rw [abs_neg]
  have h2 : convPow p n (-y - -j) = convPow p n (y - j) := by
    rw [show -y - -j = -(y - j) by ring]
    exact convPow_even hsym n (y - j)
  simp only [h1, h2]

lemma summable_Gn_term {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (n : ℕ) (j : ℤ) :
    Summable (fun y : ℤ =>
      (if sigmaN σ n ≤ |(y : ℝ)| then |(y : ℝ)| else 0) * convPow p n (y - j)) := by
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n y) :=
    summable_abs_mul_of_hasSum_sq hnn (convPow_hasSum hp_nn hp_sum n)
      (convPow_moments hp_nn hp_sum hmean hvar n).2
  have hshift : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n (y - j)) := by
    have h1 := ((Equiv.subRight j).summable_iff.2 habs).add
      (((Equiv.subRight j).summable_iff.2 hsum).mul_left |(j : ℝ)|)
    refine h1.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hnn _)) (fun y => ?_)
    have htri : |(y : ℝ)| ≤ |((y - j : ℤ) : ℝ)| + |(j : ℝ)| := by
      have := abs_add_le ((y - j : ℤ) : ℝ) (j : ℝ)
      push_cast at this ⊢
      rw [sub_add_cancel] at this
      exact this
    calc |(y : ℝ)| * convPow p n (y - j)
        ≤ (|((y - j : ℤ) : ℝ)| + |(j : ℝ)|) * convPow p n (y - j) :=
          mul_le_mul_of_nonneg_right htri (hnn _)
      _ = |((y - j : ℤ) : ℝ)| * convPow p n (y - j) + |(j : ℝ)| * convPow p n (y - j) := by ring
  refine hshift.of_nonneg_of_le (fun y => mul_nonneg (by split_ifs <;> positivity) (hnn _)) (fun y => ?_)
  exact mul_le_mul_of_nonneg_right (by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hnn _)

lemma Gn_eq_integral {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (n : ℕ) (j : ℤ) :
    Gn p σ n j =
      ∫ y, (if sigmaN σ n ≤ |y| then |y| else 0) ∂(netP (intMeasure (convPow p n)) (j : ℝ)) := by
  let T : ℝ → ℝ := fun y => if sigmaN σ n ≤ |y| then |y| else 0
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const
  rw [net_integral_P hT_meas (j : ℝ)]
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n y) :=
    summable_abs_mul_of_hasSum_sq hnn (convPow_hasSum hp_nn hp_sum n)
      (convPow_moments hp_nn hp_sum hmean hvar n).2
  have hint_T : Integrable (fun u : ℝ => T (u + (j : ℝ))) (intMeasure (convPow p n)) := by
    haveI : IsFiniteMeasure (intMeasure (convPow p n)) := intMeasure_isFinite hnn hsum
    have h1 : Integrable (fun u : ℝ => |u + (j : ℝ)|) (intMeasure (convPow p n)) := by
      have h3 : Integrable (fun u : ℝ => |u| + |(j : ℝ)|) (intMeasure (convPow p n)) :=
        (intMeasure_abs_int hnn habs).add (integrable_const _)
      exact h3.mono' (continuous_abs.comp (continuous_add_const _)).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_add_le u (j : ℝ))
    exact h1.mono' (hT_meas.comp (measurable_id.add_const _)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [T]; split_ifs <;> positivity)]
        dsimp [T]; split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  rw [intMeasure_integral hnn hint_T]
  rw [← (Equiv.subRight j).tsum_eq]
  refine tsum_congr fun y => ?_
  dsimp [Equiv.subRight, T]
  push_cast
  rw [sub_add_cancel, mul_comm]

/-- Second difference of `G_n` expressed as a sum against `Δ²μ_n(u)`. -/
lemma d2_Gn_eq {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2)) (n : ℕ) (k : ℤ) :
    d2 (Gn p σ n) k =
      ∑' u : ℤ, (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) *
        d2 (convPow p n) u := by
  have hs1 := summable_Gn_term hp_nn hp_sum hmean hvar n (k + 1)
  have hs2 := summable_Gn_term hp_nn hp_sum hmean hvar n (k - 1)
  have hs0 := summable_Gn_term hp_nn hp_sum hmean hvar n k
  dsimp [d2, Gn]
  rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub (hs0.mul_left 2)]
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun u => ?_
  change (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) * convPow p n (u + k - (k + 1)) +
    (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) * convPow p n (u + k - (k - 1)) -
    2 * ((if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) * convPow p n (u + k - k)) = _
  have h1 : u + k - (k + 1) = u - 1 := by ring
  have h2 : u + k - (k - 1) = u + 1 := by ring
  have h3 : u + k - k = u := by ring
  rw [h1, h2, h3]
  ring

/-- Limiting kernel for small lots: `h(ζ) = ∫ z, T₀(z + ζ) φ''(z) dz`. -/
noncomputable def hSmallFunc (ζ : ℝ) : ℝ :=
  ∫ z : ℝ, T0 (z + ζ) * ((z ^ 2 - 1) * stdNormalPDF z)

lemma phi_pp_integrable :
    Integrable (fun z : ℝ => (1 + |z|) * |((z ^ 2 - 1) * stdNormalPDF z)|) volume := by
  have h1 : Integrable (fun z : ℝ => 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2))) volume := by
    have hi0 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 0
    have hi3 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 3
    have hfn : (fun z : ℝ => 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2))) =
        fun z => 2 * (|z| ^ 0 * Real.exp (-(1 / 2) * z ^ 2) + |z| ^ 3 * Real.exp (-(1 / 2) * z ^ 2)) := by
      ext z; simp; ring
    rw [hfn]; exact (hi0.add hi3).const_mul 2
  refine h1.mono' (by dsimp [stdNormalPDF]; fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
  have hpp : |((z ^ 2 - 1) * stdNormalPDF z)| ≤ (z ^ 2 + 1) * Real.exp (-z ^ 2 / 2) := by
    rw [abs_mul, abs_of_pos (stdNormalPDF_pos z)]
    dsimp [stdNormalPDF]
    calc |z ^ 2 - 1| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
        ≤ (z ^ 2 + 1) * (1 * Real.exp (-z ^ 2 / 2)) := by
          apply mul_le_mul
          · exact (abs_sub (z ^ 2) 1).trans (by rw [abs_sq, abs_one])
          · exact mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
          · positivity
          · positivity
      _ = (z ^ 2 + 1) * Real.exp (-z ^ 2 / 2) := by ring
  have hz3 : (1 + |z|) * (z ^ 2 + 1) ≤ 2 * (1 + |z| ^ 3) := by
    have hprod : 0 ≤ (1 - |z|) * (1 - |z| ^ 2) := by
      by_cases hz : |z| ≤ 1
      · exact mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 (by nlinarith [abs_nonneg z]))
      · push Not at hz
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hz.le) (sub_nonpos.2 (by nlinarith [abs_nonneg z]))
    rw [show (1 + |z|) * (z ^ 2 + 1) = 1 + |z| + |z| ^ 2 + |z| ^ 3 by rw [← sq_abs z]; ring]
    nlinarith [sq_abs z]
  calc (1 + |z|) * |((z ^ 2 - 1) * stdNormalPDF z)|
      ≤ (1 + |z|) * ((z ^ 2 + 1) * Real.exp (-z ^ 2 / 2)) := by gcongr
    _ = ((1 + |z|) * (z ^ 2 + 1)) * Real.exp (-z ^ 2 / 2) := by ring
    _ ≤ (2 * (1 + |z| ^ 3)) * Real.exp (-z ^ 2 / 2) := by gcongr
    _ = 2 * ((1 + |z| ^ 3) * Real.exp (-z ^ 2 / 2)) := by ring

lemma hSmallFunc_zero : hSmallFunc 0 = 4 * stdNormalPDF 1 := by
  have heq : (fun z : ℝ => T0 (z + 0) * ((z ^ 2 - 1) * stdNormalPDF z)) =
      fun z : ℝ => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 := by
    ext z
    rw [add_zero]
    dsimp [T0]
    by_cases hz : 1 ≤ |z|
    · have hz2 : 0 ≤ (z ^ 2 - 1) * stdNormalPDF z := by
        rw [← sq_abs z]
        exact mul_nonneg (by nlinarith) (stdNormalPDF_pos z).le
      simp [hz, max_eq_left hz2]
    · have hz2 : (z ^ 2 - 1) * stdNormalPDF z ≤ 0 := by
        rw [← sq_abs z]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [abs_nonneg z]) (stdNormalPDF_pos z).le
      simp [hz, max_eq_right hz2]
  dsimp [hSmallFunc]
  rw [heq]
  have h := integral_pos_part_phi_pp
  linarith

lemma hSmallFunc_continuousAt_zero : ContinuousAt hSmallFunc 0 := by
  refine continuousAt_of_dominated
    (F := fun (ζ : ℝ) (z : ℝ) => T0 (z + ζ) * ((z ^ 2 - 1) * stdNormalPDF z))
    (bound := fun z => (1 + |z|) * |((z ^ 2 - 1) * stdNormalPDF z)|) ?_ ?_ phi_pp_integrable ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun ζ _ => ?_
    have hT : Measurable (fun z : ℝ => T0 (z + ζ)) := by
      have : Measurable T0 := Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        continuous_abs.measurable measurable_const
      exact this.comp (measurable_id.add_const _)
    exact (hT.mul (by dsimp [stdNormalPDF]; fun_prop : Continuous _).measurable).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun ζ hζ => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hζ
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |T0 (z + ζ)| ≤ 1 + |z| := by
      rw [abs_of_nonneg (T0_nonneg _)]
      have h2 := (T0_le_abs (z + ζ)).trans (abs_add_le z ζ)
      linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · have hae : ∀ᵐ z : ℝ ∂volume, z ≠ 1 ∧ z ≠ -1 := by
      have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := compl_mem_ae_iff.2 (measure_singleton _)
      have h2 : ∀ᵐ z : ℝ ∂volume, z ≠ (-1 : ℝ) := compl_mem_ae_iff.2 (measure_singleton _)
      exact h1.and h2
    filter_upwards [hae] with z hz
    have hT_cont : ContinuousAt (fun ζ : ℝ => T0 (z + ζ)) 0 := by
      by_cases hz1 : 1 < |z|
      · have hopen : IsOpen {ζ : ℝ | 1 < |z + ζ|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_const.add continuous_id))
        have hmem : (0 : ℝ) ∈ {ζ : ℝ | 1 < |z + ζ|} := by simpa using hz1
        have heq : (fun ζ : ℝ => T0 (z + ζ)) =ᶠ[𝓝 0] fun ζ : ℝ => |z + ζ| := by
          filter_upwards [hopen.mem_nhds hmem] with ζ hζ
          dsimp [T0]; simp [hζ.le]
        exact (ContinuousAt.congr (continuous_abs.comp (continuous_const.add continuous_id)).continuousAt heq.symm)
      · have hz_lt : |z| < 1 := lt_of_le_of_ne (le_of_not_gt hz1) (fun h => by
          rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.1 h with h1 | h1
          · exact hz.1 h1
          · exact hz.2 h1)
        have hopen : IsOpen {ζ : ℝ | |z + ζ| < 1} :=
          isOpen_lt (continuous_abs.comp (continuous_const.add continuous_id)) continuous_const
        have hmem : (0 : ℝ) ∈ {ζ : ℝ | |z + ζ| < 1} := by simpa using hz_lt
        have heq : (fun ζ : ℝ => T0 (z + ζ)) =ᶠ[𝓝 0] fun _ : ℝ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with ζ hζ
          dsimp [T0]; simp [not_le.2 hζ]
        exact ContinuousAt.congr continuousAt_const heq.symm
    exact hT_cont.mul continuousAt_const

set_option maxHeartbeats 600000 in
/-- Uniform Riemann-sum convergence for small lots:
uniformly in `|k| ≤ σ_n`,
`(σ_n)⁻¹ ∑' u : ℤ, T₀((u + k) / σ_n) φ''(u / σ_n) - hSmallFunc (k / σ_n) → 0`. -/
lemma riemann_sum_small_lots {σ : ℝ} (hσ : 0 < σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ sigmaN σ n →
      |(sigmaN σ n)⁻¹ * ∑' u : ℤ,
        T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) *
          ((((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
        hSmallFunc ((k : ℝ) / sigmaN σ n)| < ε := by
  intro ε hε
  let ψ : ℝ → ℝ := fun z => (z ^ 2 - 1) * stdNormalPDF z
  have hψ_cont : Continuous ψ := by dsimp [ψ, stdNormalPDF]; fun_prop
  -- Choose `A ≥ 1` so tail sum `≤ 2 * 1536 / A^4 < ε / 8` and tail integral `≤ 384 / A^4 < ε / 8`.
  let A : ℝ := max 1 ((24576 / ε) + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_tail : 2 * 1536 / A ^ 4 < ε / 8 := by
    have h1 : 24576 / ε < A := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hA2 : A ≤ A ^ 2 := by nlinarith
    have hA4 : A ^ 2 ≤ A ^ 4 := by nlinarith
    have h2 : 24576 / ε < A ^ 4 := by linarith
    have h3 : 24576 < A ^ 4 * ε := (div_lt_iff₀ hε).1 h2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA_int_tail : ∀ ζ ∈ Icc (-1 : ℝ) 1,
      |(∫ z : ℝ, T0 (z + ζ) * ψ z) - (∫ z in (-A)..A, T0 (z + ζ) * ψ z)| ≤ 384 / A ^ 4 := by
    intro ζ hζ
    have hζ1 : |ζ| ≤ 1 := abs_le.2 hζ
    have hint_F : Integrable (fun z : ℝ => T0 (z + ζ) * ψ z) volume := by
      have hT : Measurable (fun z : ℝ => T0 (z + ζ)) :=
        (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
          continuous_abs.measurable measurable_const).comp (measurable_id.add_const _)
      refine phi_pp_integrable.mono' (hT.mul hψ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T0_nonneg _)]
      have h1 : T0 (z + ζ) ≤ 1 + |z| := (T0_le_abs _).trans (by linarith [abs_add_le z ζ])
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have htail_bd : ∀ z : ℝ, A ≤ |z| → |T0 (z + ζ) * ψ z| ≤ 768 * (|z| ^ 5)⁻¹ := by
      intro z hz
      have hz1 : 1 ≤ |z| := le_trans hA1 hz
      have h1 : T0 (z + ζ) ≤ 2 * |z| := by
        calc T0 (z + ζ) ≤ |z + ζ| := T0_le_abs _
          _ ≤ |z| + |ζ| := abs_add_le _ _
          _ ≤ |z| + 1 := by linarith
          _ ≤ 2 * |z| := by linarith
      rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
      calc T0 (z + ζ) * |ψ z| ≤ (2 * |z|) * |ψ z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = 2 * (|z| * |ψ z|) := by ring
        _ ≤ 2 * (384 / |z| ^ 5) := by gcongr; exact abs_mul_phi_pp_le hz1
        _ = 768 * (|z| ^ 5)⁻¹ := by ring
    have hG_deriv : ∀ z ∈ Ici A, HasDerivAt (fun z : ℝ => -(192 / z ^ 4)) (768 * (z ^ 5)⁻¹) z := by
      intro z hz
      have hz0 : z ≠ 0 := by linarith [mem_Ici.1 hz]
      have h := ((hasDerivAt_pow 4 z).inv (pow_ne_zero 4 hz0)).const_mul (-192 : ℝ)
      have hfn : (fun w : ℝ => -(192 / w ^ 4)) = fun w => (-192 : ℝ) * (w ^ 4)⁻¹ := by
        ext w; ring
      rw [hfn]
      convert h using 1
      field_simp [hz0]; ring
    have hG_lim : Tendsto (fun z : ℝ => -(192 / z ^ 4)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun z : ℝ => 192 / z ^ 4) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
      simpa only [neg_zero] using hlim.neg
    have hint_G : IntegrableOn (fun z : ℝ => 768 * (z ^ 5)⁻¹) (Ioi A) :=
      integrableOn_Ioi_deriv_of_nonneg' hG_deriv
        (fun z hz => by
          have hz0 : 0 ≤ z := by linarith [mem_Ioi.1 hz, hA1]
          exact mul_nonneg (by norm_num) (inv_nonneg.2 (pow_nonneg hz0 5))) hG_lim
    have hval : ∫ z in Ioi A, 768 * (z ^ 5)⁻¹ = 192 / A ^ 4 := by
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv
        (fun z hz => by
          have hz0 : 0 ≤ z := by linarith [mem_Ioi.1 hz, hA1]
          exact mul_nonneg (by norm_num) (inv_nonneg.2 (pow_nonneg hz0 5))) hG_lim
      rw [h]; ring
    have hIoi : ∫ z in Ioi A, |T0 (z + ζ) * ψ z| ≤ 192 / A ^ 4 := by
      rw [← hval]
      refine setIntegral_mono_on hint_F.abs.integrableOn hint_G measurableSet_Ioi fun z hz => ?_
      have h1 := htail_bd z (le_trans (mem_Ioi.1 hz).le (le_abs_self z))
      rwa [abs_of_pos (a := z) (by linarith [mem_Ioi.1 hz])] at h1
    have hIio : ∫ z in Iio (-A), |T0 (z + ζ) * ψ z| ≤ 192 / A ^ 4 := by
      have hneg_eq : ∫ z in Iio (-A), |T0 (z + ζ) * ψ z| =
          ∫ z in Ioi A, |T0 (-z + ζ) * ψ (-z)| := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_neg_eq_self]
        congr 1; ext z
        by_cases hz : A < z <;> simp [Set.indicator, hz, neg_lt_neg_iff]
      rw [hneg_eq, ← hval]
      refine setIntegral_mono_on ?_ hint_G measurableSet_Ioi fun z hz => ?_
      · have hc := hint_F.abs.integrableOn (s := Iio (-A))
        have hset : -Iio (-A) = Ioi A := by ext z; simp [mem_Iio, mem_Ioi]
        have hc' := hc.comp_neg
        rw [hset] at hc'
        exact hc'
      · have hzA : A ≤ |-z| := by rw [abs_neg, abs_of_pos (by linarith [mem_Ioi.1 hz])]; exact (mem_Ioi.1 hz).le
        have h1 := htail_bd (-z) hzA
        rwa [abs_neg, abs_of_pos (a := z) (by linarith [mem_Ioi.1 hz])] at h1
    have hdiff_eq : (∫ z : ℝ, T0 (z + ζ) * ψ z) - (∫ z in (-A)..A, T0 (z + ζ) * ψ z) =
        ∫ z in (Iio (-A) ∪ Ioi A), T0 (z + ζ) * ψ z := by
      have hIoc : ∫ z in (-A)..A, T0 (z + ζ) * ψ z = ∫ z in Ioc (-A) A, T0 (z + ζ) * ψ z :=
        intervalIntegral.integral_of_le (by linarith)
      have hadd := integral_add_compl (s := Ioc (-A) A) measurableSet_Ioc hint_F
      have hcompl_ae : (Ioc (-A) A)ᶜ =ᵐ[volume] (Iio (-A) ∪ Ioi A) := by
        rw [Set.compl_Ioc]
        exact Iio_ae_eq_Iic.symm.union EventuallyEq.rfl
      have hcompl_eq : ∫ z in (Ioc (-A) A)ᶜ, T0 (z + ζ) * ψ z =
          ∫ z in (Iio (-A) ∪ Ioi A), T0 (z + ζ) * ψ z :=
        setIntegral_congr_set hcompl_ae
      rw [hIoc, ← hadd, hcompl_eq]
      ring
    rw [hdiff_eq]
    calc |∫ z in (Iio (-A) ∪ Ioi A), T0 (z + ζ) * ψ z|
        ≤ ∫ z in (Iio (-A) ∪ Ioi A), |T0 (z + ζ) * ψ z| := abs_integral_le_integral_abs
      _ = (∫ z in Iio (-A), |T0 (z + ζ) * ψ z|) + (∫ z in Ioi A, |T0 (z + ζ) * ψ z|) :=
          setIntegral_union ((Set.disjoint_left (s := Iio (-A)) (t := Ioi A)).2 fun z h1 h2 => by
            linarith [mem_Iio.1 h1, mem_Ioi.1 h2])
            measurableSet_Ioi hint_F.abs.integrableOn hint_F.abs.integrableOn
      _ ≤ 192 / A ^ 4 + 192 / A ^ 4 := add_le_add hIio hIoi
      _ = 384 / A ^ 4 := by ring
  -- Uniform continuity and bound for `ψ` on `[-(A+1), A+1]`
  have huc_ψ : UniformContinuousOn ψ (Icc (-(A + 1)) (A + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.1 huc_ψ (ε / (16 * (A + 1) * (A + 2))) (by positivity)
  obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := ψ) (s := Icc (-(A + 1)) (A + 1)) hψ_cont.continuousOn
  have hM_nn : 0 ≤ M_ψ := (abs_nonneg _).trans (by
    have h0 := hM_ψ 0 ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using h0)
  have hsig_top : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  let S_bd : ℝ := max 2 (max (2 / r) (max (256 * (A + 2) * (M_ψ + 1) / ε) (64 * A * (M_ψ + 1) / ε)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsig_top.eventually_ge_atTop S_bd)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn k hk => ?_⟩
  have hsig_ge : S_bd ≤ sigmaN σ n := hN n hn
  have hsig2 : 2 ≤ sigmaN σ n := le_trans (le_max_left _ _) hsig_ge
  have hsig : 0 < sigmaN σ n := by linarith
  have hinv_r : (sigmaN σ n)⁻¹ < r := by
    have h1 : 2 / r ≤ sigmaN σ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsig_ge
    have h2 : 2 ≤ sigmaN σ n * r := (div_le_iff₀ hr_pos).1 h1
    rw [inv_lt_iff_one_lt_mul₀ hsig]; linarith
  have hinv_M1 : (A + 2) * (M_ψ + 1) / sigmaN σ n < ε / 128 := by
    have h1 : 256 * (A + 2) * (M_ψ + 1) / ε ≤ sigmaN σ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsig_ge
    have h2 : 256 * (A + 2) * (M_ψ + 1) ≤ sigmaN σ n * ε := (div_le_iff₀ hε).1 h1
    rw [div_lt_div_iff₀ hsig (by norm_num)]
    have h3 : (A + 2) * (M_ψ + 1) * 128 < 256 * (A + 2) * (M_ψ + 1) := by nlinarith
    linarith [mul_comm (sigmaN σ n) ε]
  have hinv_M2 : A * (M_ψ + 1) / sigmaN σ n < ε / 32 := by
    have h1 : 64 * A * (M_ψ + 1) / ε ≤ sigmaN σ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsig_ge
    have h2 : 64 * A * (M_ψ + 1) ≤ sigmaN σ n * ε := (div_le_iff₀ hε).1 h1
    rw [div_lt_div_iff₀ hsig (by norm_num)]
    have h3 : A * (M_ψ + 1) * 32 < 64 * A * (M_ψ + 1) := by nlinarith
    linarith [mul_comm (sigmaN σ n) ε]
  let ζ : ℝ := (k : ℝ) / sigmaN σ n
  have hζ_mem : ζ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hsig, div_le_one hsig]; exact hk
  have hζ1 : |ζ| ≤ 1 := abs_le.2 hζ_mem
  have hR : 2 ≤ A * sigmaN σ n := by nlinarith
  obtain ⟨hs_tail, hle_tail⟩ := phi_pp_tail_bound hsig hA1 hR
  -- Summability of the discrete sum
  have hF_sum : Summable (fun u : ℤ => T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) := by
    let S_box : Finset ℤ := Finset.Icc (-Nat.floor (A * sigmaN σ n) : ℤ) (Nat.floor (A * sigmaN σ n) : ℤ)
    have htail_F : Summable (fun u : ℤ =>
        if A * sigmaN σ n < |(u : ℝ)| then |T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)| else 0) := by
      refine (hs_tail.mul_left (2 * sigmaN σ n ^ 2)).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun u => ?_)
      split_ifs with hu
      · have hu1 : sigmaN σ n ≤ |(u : ℝ)| := le_trans (by nlinarith) hu.le
        have hT : T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) ≤ 2 * |(u : ℝ)| / sigmaN σ n := by
          calc T0 (((u + k : ℤ) : ℝ) / sigmaN σ n)
              ≤ |((u + k : ℤ) : ℝ) / sigmaN σ n| := T0_le_abs _
            _ ≤ (|(u : ℝ)| + |(k : ℝ)|) / sigmaN σ n := by
                rw [abs_div, abs_of_pos hsig]
                exact div_le_div_of_nonneg_right (by push_cast; exact abs_add_le _ _) hsig.le
            _ ≤ (|(u : ℝ)| + sigmaN σ n) / sigmaN σ n := by gcongr
            _ ≤ 2 * |(u : ℝ)| / sigmaN σ n := by gcongr; linarith
        rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
        calc T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * |ψ ((u : ℝ) / sigmaN σ n)|
            ≤ (2 * |(u : ℝ)| / sigmaN σ n) * |ψ ((u : ℝ) / sigmaN σ n)| := by gcongr
          _ = 2 * sigmaN σ n ^ 2 * (|(u : ℝ)| * |ψ ((u : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3) := by
              field_simp [hsig.ne']
      · simp
    have hfin_F : Summable (fun u : ℤ =>
        if |(u : ℝ)| ≤ A * sigmaN σ n then |T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)| else 0) := by
      refine summable_of_ne_finset_zero (s := S_box) fun u hu => ?_
      have hnot : ¬ (|(u : ℝ)| ≤ A * sigmaN σ n) := by
        intro hle; apply hu; simp only [S_box, Finset.mem_Icc]
        have hfl : u ≤ (Nat.floor (A * sigmaN σ n) : ℤ) := by
          have hlt : (u : ℝ) < ((Nat.floor (A * sigmaN σ n) : ℤ) + 1 : ℤ) := by
            push_cast; exact lt_of_le_of_lt (abs_le.1 hle).2 (Nat.lt_floor_add_one _)
          exact Int.le_of_lt_add_one (by exact_mod_cast hlt)
        have hfl' : -(Nat.floor (A * sigmaN σ n) : ℤ) ≤ u := by
          rw [neg_le]
          have hlt : ((-u : ℤ) : ℝ) < ((Nat.floor (A * sigmaN σ n) : ℤ) + 1 : ℤ) := by
            push_cast; exact lt_of_le_of_lt (neg_le.1 (abs_le.1 hle).1) (Nat.lt_floor_add_one _)
          exact Int.le_of_lt_add_one (by exact_mod_cast hlt)
        exact ⟨hfl', hfl⟩
      simp [hnot]
    refine Summable.of_norm ((hfin_F.add htail_F).of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_))
    rw [Real.norm_eq_abs]
    by_cases hle : |(u : ℝ)| ≤ A * sigmaN σ n
    · simp [hle, not_lt.2 hle]
    · simp [hle, lt_of_not_ge hle]
  let K : ℕ := Nat.floor (A * sigmaN σ n)
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_iff : ∀ u : ℤ, u ∈ S ↔ |(u : ℝ)| ≤ A * sigmaN σ n := by
    intro u; simp only [S, Finset.mem_Icc, abs_le]
    have h1 : (u : ℝ) ≤ A * sigmaN σ n ↔ u ≤ (K : ℤ) :=
      ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
       fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    have h2 : -(A * sigmaN σ n) ≤ (u : ℝ) ↔ -(K : ℤ) ≤ u := by
      rw [neg_le, neg_le (a := (K : ℤ))]
      exact ⟨fun h => Int.le_of_lt_add_one (by exact_mod_cast lt_of_le_of_lt h (Nat.lt_floor_add_one _)),
        fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    exact ⟨fun ⟨a, b⟩ => ⟨h2.2 a, h1.2 b⟩, fun ⟨a, b⟩ => ⟨h2.1 a, h1.1 b⟩⟩
  -- Tail of discrete sum `< ε / 8`
  have htail_sum_bd : |(sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
      T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)| < ε / 8 := by
    have hcompl_eq : ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n) =
        ∑' u : ℤ, if u ∉ S then T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n) else 0 := by
      have h1 : (∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)) =
          ∑' u : (Sᶜ : Set ℤ), T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n) := rfl
      rw [h1, tsum_subtype (Sᶜ) (fun u => T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n))]
      exact tsum_congr fun u => by simp [Set.indicator]
    rw [hcompl_eq, abs_mul, abs_of_pos (inv_pos.2 hsig)]
    have hpt : ∀ u : ℤ, |if u ∉ S then T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n) else 0| ≤
        2 * sigmaN σ n ^ 2 * (if A * sigmaN σ n < |(u : ℝ)| then
          |(u : ℝ)| * |ψ ((u : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3 else 0) := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu]; positivity
      · have hlt : A * sigmaN σ n < |(u : ℝ)| := lt_of_not_ge (fun h => hu ((hS_iff u).2 h))
        simp only [hu, not_false_eq_true, ↓reduceIte, hlt, abs_mul, abs_of_nonneg (T0_nonneg _)]
        have hu1 : sigmaN σ n ≤ |(u : ℝ)| := le_trans (by nlinarith) hlt.le
        have hT : T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) ≤ 2 * |(u : ℝ)| / sigmaN σ n := by
          calc T0 (((u + k : ℤ) : ℝ) / sigmaN σ n)
              ≤ |((u + k : ℤ) : ℝ) / sigmaN σ n| := T0_le_abs _
            _ ≤ (|(u : ℝ)| + |(k : ℝ)|) / sigmaN σ n := by
                rw [abs_div, abs_of_pos hsig]
                exact div_le_div_of_nonneg_right (by push_cast; exact abs_add_le _ _) hsig.le
            _ ≤ (|(u : ℝ)| + sigmaN σ n) / sigmaN σ n := by gcongr
            _ ≤ 2 * |(u : ℝ)| / sigmaN σ n := by gcongr; linarith
        calc T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * |ψ ((u : ℝ) / sigmaN σ n)|
            ≤ (2 * |(u : ℝ)| / sigmaN σ n) * |ψ ((u : ℝ) / sigmaN σ n)| := by gcongr
          _ = 2 * sigmaN σ n ^ 2 * (|(u : ℝ)| * |ψ ((u : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3) := by
              field_simp [hsig.ne']
    have hs_if : Summable (fun u : ℤ =>
        if u ∉ S then T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n) else 0) :=
      Summable.of_norm ((hs_tail.mul_left (2 * sigmaN σ n ^ 2)).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun u => by
          rw [Real.norm_eq_abs]
          exact hpt u))
    calc (sigmaN σ n)⁻¹ * |∑' u : ℤ, if u ∉ S then T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n) else 0|
        ≤ (sigmaN σ n)⁻¹ * ∑' u : ℤ, |if u ∉ S then T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n) else 0| := by
          have hle := norm_tsum_le_tsum_norm hs_if.norm
          simp only [Real.norm_eq_abs] at hle
          exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hsig.le)
      _ ≤ (sigmaN σ n)⁻¹ * (2 * sigmaN σ n ^ 2 * ∑' u : ℤ, if A * sigmaN σ n < |(u : ℝ)| then
            |(u : ℝ)| * |ψ ((u : ℝ) / sigmaN σ n)| / sigmaN σ n ^ 3 else 0) := by
          gcongr
          rw [← tsum_mul_left]
          exact hs_if.abs.tsum_le_tsum hpt (hs_tail.mul_left _)
      _ ≤ (sigmaN σ n)⁻¹ * (2 * sigmaN σ n ^ 2 * (1536 / (A ^ 4 * sigmaN σ n))) := by gcongr
      _ = 2 * 1536 / A ^ 4 := by field_simp [hsig.ne']
      _ < ε / 8 := hA_tail
  -- Riemann sum on `S_riem = Ico (-K) K`
  let S_riem : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
  have hT_int_loc : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ => T0 (z + ζ) * ψ z) volume a b := by
    intro a b
    have hT_meas : Measurable (fun z : ℝ => T0 (z + ζ)) :=
      (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        continuous_abs.measurable measurable_const).comp (measurable_id.add_const _)
    refine IntervalIntegrable.mono_fun ((hψ_cont.abs.const_mul (max |a| |b| + 1)).intervalIntegrable a b)
      (hT_meas.mul hψ_cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
    have hz' := Set.uIoc_subset_uIcc hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T0_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (a := (max |a| |b| + 1) * |ψ z|)
        (mul_nonneg (by linarith [abs_nonneg a, le_max_left |a| |b|]) (abs_nonneg _))]
    have h1 : T0 (z + ζ) ≤ |z| + 1 := (T0_le_abs _).trans (by linarith [abs_add_le z ζ])
    have h2 : |z| ≤ max |a| |b| := by
      rw [Set.mem_uIcc] at hz'
      rcases hz' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact abs_le.2 ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans (neg_abs_le a) h1'),
          le_trans h2' (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
      · exact abs_le.2 ⟨le_trans (neg_le_neg (le_max_right |a| |b|)) (le_trans (neg_abs_le b) h1'),
          le_trans h2' (le_trans (le_abs_self a) (le_max_left |a| |b|))⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hint_sum : ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z =
      ∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z := by
    have hIco : S_riem = Finset.image (fun m : ℕ => -(K : ℤ) + (m : ℤ)) (Finset.range (2 * K)) := by
      ext u; simp only [S_riem, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨(u + (K : ℤ)).toNat, by omega, ?_⟩
        have := Int.toNat_of_nonneg (by omega : 0 ≤ u + (K : ℤ))
        omega
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIco, Finset.sum_image (fun a _ b _ hab => by omega)]
    have htele_int : ∀ M : ℕ,
        ∑ m ∈ Finset.range M,
          ∫ z in (((-(K : ℤ) + (m : ℤ) : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (m : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n),
            T0 (z + ζ) * ψ z =
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (M : ℤ) : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (a := (-(K : ℤ) : ℝ) / sigmaN σ n)
          (b := (((-(K : ℤ) + (M : ℤ) : ℤ) : ℝ) / sigmaN σ n))
          (c := (((-(K : ℤ) + (M : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n))
          (hT_int_loc _ _) (hT_int_loc _ _)
        convert hadd using 2 <;> push_cast <;> ring
    convert (htele_int (2 * K)).symm using 2
    push_cast; ring
  have hriem_eq : ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
      ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z =
      ∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
        (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z) := by
    rw [hint_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hlen : (((u + 1 : ℤ) : ℝ) / sigmaN σ n) - ((u : ℝ) / sigmaN σ n) = (sigmaN σ n)⁻¹ := by
      push_cast; ring
    have hc : (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) =
        ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      congr 2; dsimp [ζ]; push_cast; ring
    rw [hc, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hT_int_loc _ _)]
  -- Split `S_riem` into bad intervals (at most 4 containing `±1 - ζ`) and good intervals
  let bad : Finset ℤ := S_riem.filter fun u : ℤ =>
    (((u : ℝ) / sigmaN σ n ≤ 1 - ζ ∧ 1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n) ∨
     ((u : ℝ) / sigmaN σ n ≤ -1 - ζ ∧ -1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n))
  have hbad_card : bad.card ≤ 4 := by
    let p1 : ℤ := Nat.floor ((1 - ζ) * sigmaN σ n) -- wait: `1 - ζ` could be negative, use `Int.floor`
    let q1 : ℤ := Int.floor ((1 - ζ) * sigmaN σ n)
    let q2 : ℤ := Int.floor ((-1 - ζ) * sigmaN σ n)
    have hsub : bad ⊆ {q1 - 1, q1, q2 - 1, q2} := by
      intro u hu
      simp only [bad, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : (u : ℝ) ≤ (1 - ζ) * sigmaN σ n := (div_le_iff₀ hsig).1 h1
        have hb : (1 - ζ) * sigmaN σ n ≤ (u : ℝ) + 1 := by
          have := (le_div_iff₀ hsig).1 h2; push_cast at this; exact this
        have hq : u ≤ q1 ∧ q1 ≤ u + 1 :=
          ⟨Int.le_floor.2 ha, Int.floor_le_iff.2 (by push_cast; linarith)⟩
        omega
      · have ha : (u : ℝ) ≤ (-1 - ζ) * sigmaN σ n := (div_le_iff₀ hsig).1 h1
        have hb : (-1 - ζ) * sigmaN σ n ≤ (u : ℝ) + 1 := by
          have := (le_div_iff₀ hsig).1 h2; push_cast at this; exact this
        have hq : u ≤ q2 ∧ q2 ≤ u + 1 :=
          ⟨Int.le_floor.2 ha, Int.floor_le_iff.2 (by push_cast; linarith)⟩
        omega
    exact (Finset.card_le_card hsub).trans
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))))
  have hriem_bound : |∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
      ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z| < ε / 4 := by
    rw [hriem_eq]
    have hK_le : (K : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
    have hterm_bad : ∀ u ∈ bad,
        |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)| ≤
          2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹ := by
      intro u hu
      have huS : u ∈ S_riem := (Finset.mem_filter.1 hu).1
      simp only [S_riem, Finset.mem_Ico] at huS
      have hle_end : (u : ℝ) / sigmaN σ n ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u ≤ u + 1)) hsig.le
      have hu_mem : (u : ℝ) / sigmaN σ n ∈ Icc (-(A + 1)) (A + 1) := by
        have h1 : -(K : ℝ) ≤ (u : ℝ) := by exact_mod_cast huS.1
        have h2 : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huS.2.le
        exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
      have hbd_int : ∀ z ∈ Icc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z| ≤
            2 * (A + 2) * M_ψ := by
        intro z hz
        have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) := by
          have h1 : z ≤ ((K + 1 : ℤ) : ℝ) / sigmaN σ n :=
            hz.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u + 1 ≤ K + 1)) hsig.le)
          have h2 : ((K + 1 : ℤ) : ℝ) / sigmaN σ n ≤ A + 1 := by
            rw [div_le_iff₀ hsig]; push_cast; linarith
          exact ⟨le_trans hu_mem.1 hz.1, le_trans h1 h2⟩
        have hψu : |ψ ((u : ℝ) / sigmaN σ n)| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hu_mem
        have hψz : |ψ z| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hz_mem
        have hTu : T0 ((u : ℝ) / sigmaN σ n + ζ) ≤ A + 2 := by
          have h1 := (T0_le_abs ((u : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((u : ℝ) / sigmaN σ n) ζ)
          have h2 : |(u : ℝ) / sigmaN σ n| ≤ A + 1 := abs_le.2 hu_mem
          linarith
        have hTz : T0 (z + ζ) ≤ A + 2 := by
          have h1 := (T0_le_abs (z + ζ)).trans (abs_add_le z ζ)
          have h2 : |z| ≤ A + 1 := abs_le.2 hz_mem
          linarith
        calc |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z|
            ≤ |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n)| + |T0 (z + ζ) * ψ z| := abs_sub _ _
          _ = T0 ((u : ℝ) / sigmaN σ n + ζ) * |ψ ((u : ℝ) / sigmaN σ n)| + T0 (z + ζ) * |ψ z| := by
              rw [abs_mul (T0 ((u : ℝ) / sigmaN σ n + ζ)), abs_of_nonneg (T0_nonneg _),
                abs_mul (T0 (z + ζ)), abs_of_nonneg (T0_nonneg _)]
          _ ≤ (A + 2) * M_ψ + (A + 2) * M_ψ := add_le_add
              (mul_le_mul hTu hψu (abs_nonneg _) (by positivity))
              (mul_le_mul hTz hψz (abs_nonneg _) (by positivity))
          _ = 2 * (A + 2) * M_ψ := by ring
      calc |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)|
          ≤ ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z| :=
            intervalIntegral.abs_integral_le_integral_abs hle_end
        _ ≤ ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n), (2 * (A + 2) * M_ψ) :=
            intervalIntegral.integral_mono_on hle_end
              ((continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)).sub
                (hT_int_loc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n))).abs
              (continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)) hbd_int
        _ = 2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹ := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show (((u + 1 : ℤ) : ℝ) / sigmaN σ n) - ((u : ℝ) / sigmaN σ n) = (sigmaN σ n)⁻¹ by push_cast; ring,
              mul_comm]
    have hT0_good : ∀ a b : ℝ, a ≤ b → ¬ (a ≤ 1 ∧ 1 ≤ b) → ¬ (a ≤ -1 ∧ -1 ≤ b) →
        |T0 a - T0 b| ≤ b - a := by
      intro a b hab h1 hm1
      rcases lt_or_ge b (-1) with hb_m1 | hb_m1
      · have ha_m1 : a < -1 := lt_of_le_of_lt hab hb_m1
        have hTa : T0 a = -a := by dsimp [T0]; rw [if_pos (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
        have hTb : T0 b = -b := by dsimp [T0]; rw [if_pos (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
        rw [hTa, hTb, show -a - -b = b - a by ring, abs_of_nonneg (sub_nonneg.2 hab)]
      · have ha_gt_m1 : -1 < a := by
          by_contra hle; push Not at hle; exact hm1 ⟨hle, hb_m1⟩
        rcases lt_or_ge b 1 with hb_1 | hb_1
        · have hTa : T0 a = 0 := by dsimp [T0]; rw [if_neg (not_le.2 (by rw [abs_lt]; constructor <;> linarith))]
          have hTb : T0 b = 0 := by dsimp [T0]; rw [if_neg (not_le.2 (by rw [abs_lt]; constructor <;> linarith))]
          rw [hTa, hTb, sub_self, abs_zero]; linarith
        · have ha_gt_1 : 1 < a := by
            by_contra hle; push Not at hle; exact h1 ⟨hle, hb_1⟩
          have hTa : T0 a = a := by dsimp [T0]; rw [if_pos (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
          have hTb : T0 b = b := by dsimp [T0]; rw [if_pos (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
          rw [hTa, hTb, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    have hterm_good : ∀ u ∈ S_riem \ bad,
        |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)| ≤
          (sigmaN σ n)⁻¹ * (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹) := by
      intro u hu
      have huS : u ∈ S_riem := (Finset.mem_sdiff.1 hu).1
      have hu_nb : u ∉ bad := (Finset.mem_sdiff.1 hu).2
      simp only [bad, Finset.mem_filter, huS, true_and, not_or] at hu_nb
      simp only [S_riem, Finset.mem_Ico] at huS
      have hle_end : (u : ℝ) / sigmaN σ n ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u ≤ u + 1)) hsig.le
      have hu_mem : (u : ℝ) / sigmaN σ n ∈ Icc (-(A + 1)) (A + 1) := by
        have h1 : -(K : ℝ) ≤ (u : ℝ) := by exact_mod_cast huS.1
        have h2 : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huS.2.le
        exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
      have hbd_int : ∀ z ∈ Icc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z| ≤
            ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹ := by
        intro z hz
        have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) := by
          have h1 : z ≤ ((K + 1 : ℤ) : ℝ) / sigmaN σ n :=
            hz.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u + 1 ≤ K + 1)) hsig.le)
          have h2 : ((K + 1 : ℤ) : ℝ) / sigmaN σ n ≤ A + 1 := by
            rw [div_le_iff₀ hsig]; push_cast; linarith
          exact ⟨le_trans hu_mem.1 hz.1, le_trans h1 h2⟩
        have hdist : dist ((u : ℝ) / sigmaN σ n) z < r := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hz.1), neg_sub]
          calc z - (u : ℝ) / sigmaN σ n
              ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n - (u : ℝ) / sigmaN σ n := by linarith [hz.2]
            _ = (sigmaN σ n)⁻¹ := by push_cast; ring
            _ < r := hinv_r
        have hψ_diff : |ψ ((u : ℝ) / sigmaN σ n) - ψ z| ≤ ε / (16 * (A + 1) * (A + 2)) :=
          (hr _ hu_mem _ hz_mem hdist).le
        have hTu : T0 ((u : ℝ) / sigmaN σ n + ζ) ≤ A + 2 := by
          have h1 := (T0_le_abs ((u : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((u : ℝ) / sigmaN σ n) ζ)
          have h2 : |(u : ℝ) / sigmaN σ n| ≤ A + 1 := abs_le.2 hu_mem
          linarith
        have hψz : |ψ z| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hz_mem
        have hT_diff : |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)| ≤ (sigmaN σ n)⁻¹ := by
          have hnot1 : ¬ ((u : ℝ) / sigmaN σ n + ζ ≤ 1 ∧ 1 ≤ z + ζ) := by
            rintro ⟨ha, hb⟩
            apply hu_nb.1
            exact ⟨by linarith, by linarith [hz.2]⟩
          have hnotm1 : ¬ ((u : ℝ) / sigmaN σ n + ζ ≤ -1 ∧ -1 ≤ z + ζ) := by
            rintro ⟨ha, hb⟩
            apply hu_nb.2
            exact ⟨by linarith, by linarith [hz.2]⟩
          have h1 := hT0_good ((u : ℝ) / sigmaN σ n + ζ) (z + ζ) (by linarith [hz.1]) hnot1 hnotm1
          calc |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)|
              ≤ (z + ζ) - ((u : ℝ) / sigmaN σ n + ζ) := h1
            _ = z - (u : ℝ) / sigmaN σ n := by ring
            _ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n - (u : ℝ) / sigmaN σ n := by linarith [hz.2]
            _ = (sigmaN σ n)⁻¹ := by push_cast; ring
        have hsplit_t : T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z =
            T0 ((u : ℝ) / sigmaN σ n + ζ) * (ψ ((u : ℝ) / sigmaN σ n) - ψ z) +
              (T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)) * ψ z := by ring
        rw [hsplit_t]
        calc |T0 ((u : ℝ) / sigmaN σ n + ζ) * (ψ ((u : ℝ) / sigmaN σ n) - ψ z) +
              (T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)) * ψ z|
            ≤ T0 ((u : ℝ) / sigmaN σ n + ζ) * |ψ ((u : ℝ) / sigmaN σ n) - ψ z| +
                |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)| * |ψ z| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
              · rw [abs_mul]
          _ ≤ (A + 2) * (ε / (16 * (A + 1) * (A + 2))) + (sigmaN σ n)⁻¹ * M_ψ := by
              gcongr
          _ = ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹ := by
              have hA2 : A + 2 ≠ 0 := by linarith
              field_simp [hA2]
      calc |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)|
          ≤ ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              |T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z| :=
            intervalIntegral.abs_integral_le_integral_abs hle_end
        _ ≤ ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹) :=
            intervalIntegral.integral_mono_on hle_end
              ((continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)).sub
                (hT_int_loc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n))).abs
              (continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)) hbd_int
        _ = (sigmaN σ n)⁻¹ * (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            congr 1; push_cast; ring
    have hsplit_riem : S_riem = (S_riem \ bad) ∪ bad := by
      ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hu; by_cases hb : u ∈ bad <;> [exact Or.inr hb; exact Or.inl ⟨hu, hb⟩]
      · rintro (⟨hu, _⟩ | hb)
        · exact hu
        · exact (Finset.mem_filter.1 hb).1
    have hdisj_riem : Disjoint (S_riem \ bad) bad := Finset.sdiff_disjoint
    have hcard_good : ((S_riem \ bad).card : ℝ) ≤ 2 * A * sigmaN σ n := by
      have h1 : (S_riem \ bad).card ≤ S_riem.card := Finset.card_le_card Finset.sdiff_subset
      have hc : S_riem.card = 2 * K := by simp only [S_riem, Int.card_Ico]; omega
      have h2 : ((S_riem \ bad).card : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (h1.trans_eq hc)
      push_cast at h2; linarith
    have hbad_sum_bd : ∑ u ∈ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
        (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)| < ε / 16 := by
      calc ∑ u ∈ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)|
          ≤ ∑ _u ∈ bad, 2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹ := Finset.sum_le_sum hterm_bad
        _ = (bad.card : ℝ) * (2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹) := by
            have hbc : (bad.card : ℝ) ≤ 4 := by exact_mod_cast hbad_card
            have hpos : 0 ≤ 2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹ :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hA1])) hM_nn) (inv_nonneg.2 hsig.le)
            exact mul_le_mul_of_nonneg_right hbc hpos
        _ ≤ 8 * ((A + 2) * (M_ψ + 1) / sigmaN σ n) := by
            have h1 : 4 * (2 * (A + 2) * M_ψ * (sigmaN σ n)⁻¹) = 8 * ((A + 2) * M_ψ / sigmaN σ n) := by
              rw [inv_eq_one_div]; ring
            rw [h1]
            have h2 : (A + 2) * M_ψ ≤ (A + 2) * (M_ψ + 1) := by gcongr; linarith
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hsig.le) (by norm_num)
        _ < 8 * (ε / 128) := mul_lt_mul_of_pos_left hinv_M1 (by norm_num)
        _ = ε / 16 := by ring
    have hgood_sum_bd : ∑ u ∈ S_riem \ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
        (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)| < 3 * ε / 16 := by
      calc ∑ u ∈ S_riem \ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)|
          ≤ ∑ _u ∈ S_riem \ bad, (sigmaN σ n)⁻¹ * (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹) :=
            Finset.sum_le_sum hterm_good
        _ = ((S_riem \ bad).card : ℝ) * ((sigmaN σ n)⁻¹ * (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * A * sigmaN σ n) * ((sigmaN σ n)⁻¹ * (ε / (16 * (A + 1)) + M_ψ * (sigmaN σ n)⁻¹)) :=
            mul_le_mul_of_nonneg_right hcard_good (by positivity)
        _ = (A / (A + 1)) * (ε / 8) + 2 * (A * M_ψ / sigmaN σ n) := by
            have hA1' : A + 1 ≠ 0 := by linarith
            field_simp [hsig.ne', hA1']; ring
        _ < 1 * (ε / 8) + 2 * (ε / 32) := by
            apply add_lt_add_of_le_of_lt
            · gcongr; exact (div_le_one (by linarith)).2 (by linarith)
            · have h1 : A * M_ψ / sigmaN σ n ≤ A * (M_ψ + 1) / sigmaN σ n := by
                gcongr; linarith
              linarith
        _ = 3 * ε / 16 := by ring
    calc |∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)|
        ≤ ∑ u ∈ S_riem, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * ψ ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * ψ z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ S_riem \ bad, _ + ∑ u ∈ bad, _ := by
          nth_rw 1 [hsplit_riem]
          exact Finset.sum_union hdisj_riem
      _ < 3 * ε / 16 + ε / 16 := add_lt_add hgood_sum_bd hbad_sum_bd
      _ = ε / 4 := by ring
  -- Extra term `u = K` and boundary integrals between `±K/σ_n` and `±A`
  have hS_eq : S = insert (K : ℤ) S_riem := by
    ext u; simp only [S, S_riem, Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hK_nmem : (K : ℤ) ∉ S_riem := by simp only [S_riem, Finset.mem_Ico]; omega
  have hK_bd : |(sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n))| < ε / 128 := by
    have hK_mem : (K : ℝ) / sigmaN σ n ∈ Icc (-(A + 1)) (A + 1) := by
      have hfl : (K : ℝ) ≤ A * sigmaN σ n := Nat.floor_le (by positivity)
      exact ⟨by rw [le_div_iff₀ hsig]; linarith [show 0 ≤ (K : ℝ) by positivity, show 0 ≤ (A + 1) * sigmaN σ n by positivity],
        by rw [div_le_iff₀ hsig]; linarith⟩
    have hTK : T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) ≤ A + 2 := by
      have h1 : (((K + k : ℤ) : ℝ) / sigmaN σ n) = (K : ℝ) / sigmaN σ n + ζ := by
        dsimp [ζ]; push_cast; ring
      rw [h1]
      have h2 := (T0_le_abs ((K : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((K : ℝ) / sigmaN σ n) ζ)
      have h3 : |(K : ℝ) / sigmaN σ n| ≤ A + 1 := abs_le.2 hK_mem
      linarith
    have hψK : |ψ ((K : ℝ) / sigmaN σ n)| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hK_mem
    rw [abs_mul, abs_of_pos (inv_pos.2 hsig), abs_mul, abs_of_nonneg (T0_nonneg _)]
    calc (sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * |ψ ((K : ℝ) / sigmaN σ n)|)
        ≤ (sigmaN σ n)⁻¹ * ((A + 2) * M_ψ) := by gcongr
      _ < (A + 2) * (M_ψ + 1) / sigmaN σ n := by
          rw [inv_mul_eq_div, div_lt_div_iff₀ hsig hsig]; nlinarith
      _ < ε / 128 := hinv_M1
  have hbd_int_diff : |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
      (∫ z in (-A)..A, T0 (z + ζ) * ψ z)| < ε / 64 := by
    have hK_le : (K : ℝ) / sigmaN σ n ≤ A := by
      rw [div_le_iff₀ hsig]; exact Nat.floor_le (by positivity)
    have h1 : (∫ z in (-A)..A, T0 (z + ζ) * ψ z) -
        (∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) =
        (∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) +
        (∫ z in ((K : ℝ) / sigmaN σ n)..A, T0 (z + ζ) * ψ z) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hT_int_loc (-A) ((-(K : ℤ) : ℝ) / sigmaN σ n))
        (hT_int_loc ((-(K : ℤ) : ℝ) / sigmaN σ n) ((K : ℝ) / sigmaN σ n))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hT_int_loc (-A) ((K : ℝ) / sigmaN σ n)) (hT_int_loc ((K : ℝ) / sigmaN σ n) A)
      rw [← ha2, ← ha1]; ring
    rw [abs_sub_comm, h1]
    have hleft_le : |∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z| ≤ (A + 2) * (M_ψ + 1) / sigmaN σ n := by
      have hle1 : -A ≤ (-(K : ℤ) : ℝ) / sigmaN σ n := by
        rw [le_div_iff₀ hsig]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ A * sigmaN σ n)]
      have hbd : ∀ z ∈ Icc (-A) ((-(K : ℤ) : ℝ) / sigmaN σ n), |T0 (z + ζ) * ψ z| ≤ (A + 2) * M_ψ := by
        intro z hz
        have hk0 : (-(K : ℤ) : ℝ) / sigmaN σ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) hsig.le
        have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) := ⟨by linarith [hz.1], by linarith [hz.2, hk0]⟩
        have hTz : T0 (z + ζ) ≤ A + 2 :=
          (T0_le_abs _).trans ((abs_add_le _ _).trans (by linarith [abs_le.2 hz_mem]))
        have hψz : |ψ z| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hz_mem
        rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
        exact mul_le_mul hTz hψz (abs_nonneg _) (by positivity)
      calc |∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z|
          ≤ ∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), |T0 (z + ζ) * ψ z| :=
            intervalIntegral.abs_integral_le_integral_abs hle1
        _ ≤ ∫ _z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), (A + 2) * M_ψ :=
            intervalIntegral.integral_mono_on hle1 (hT_int_loc _ _).abs (continuous_const.intervalIntegrable _ _) hbd
        _ = (((-(K : ℤ) : ℝ) / sigmaN σ n) - (-A)) * ((A + 2) * M_ψ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (sigmaN σ n)⁻¹ * ((A + 2) * M_ψ) := by
            gcongr
            rw [sub_neg_eq_add, div_add', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
            · push_cast; linarith [Nat.lt_floor_add_one (A * sigmaN σ n)]
            · exact hsig.ne'
        _ ≤ (A + 2) * (M_ψ + 1) / sigmaN σ n := by
            rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by gcongr; linarith) hsig.le
    have hright_le : |∫ z in ((K : ℝ) / sigmaN σ n)..A, T0 (z + ζ) * ψ z| ≤ (A + 2) * (M_ψ + 1) / sigmaN σ n := by
      have hbd : ∀ z ∈ Icc ((K : ℝ) / sigmaN σ n) A, |T0 (z + ζ) * ψ z| ≤ (A + 2) * M_ψ := by
        intro z hz
        have hz_mem : z ∈ Icc (-(A + 1)) (A + 1) :=
          ⟨by linarith [hz.1, show 0 ≤ (K : ℝ) / sigmaN σ n by positivity], by linarith [hz.2]⟩
        have hTz : T0 (z + ζ) ≤ A + 2 :=
          (T0_le_abs _).trans ((abs_add_le _ _).trans (by linarith [abs_le.2 hz_mem]))
        have hψz : |ψ z| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ _ hz_mem
        rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
        exact mul_le_mul hTz hψz (abs_nonneg _) (by positivity)
      calc |∫ z in ((K : ℝ) / sigmaN σ n)..A, T0 (z + ζ) * ψ z|
          ≤ ∫ z in ((K : ℝ) / sigmaN σ n)..A, |T0 (z + ζ) * ψ z| :=
            intervalIntegral.abs_integral_le_integral_abs hK_le
        _ ≤ ∫ _z in ((K : ℝ) / sigmaN σ n)..A, (A + 2) * M_ψ :=
            intervalIntegral.integral_mono_on hK_le (hT_int_loc _ _).abs (continuous_const.intervalIntegrable _ _) hbd
        _ = (A - (K : ℝ) / sigmaN σ n) * ((A + 2) * M_ψ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (sigmaN σ n)⁻¹ * ((A + 2) * M_ψ) := by
            gcongr
            rw [sub_div', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
            · linarith [Nat.lt_floor_add_one (A * sigmaN σ n)]
            · exact hsig.ne'
        _ ≤ (A + 2) * (M_ψ + 1) / sigmaN σ n := by
            rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by gcongr; linarith) hsig.le
    calc |(∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) +
          (∫ z in ((K : ℝ) / sigmaN σ n)..A, T0 (z + ζ) * ψ z)|
        ≤ |∫ z in (-A)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z| +
          |∫ z in ((K : ℝ) / sigmaN σ n)..A, T0 (z + ζ) * ψ z| := abs_add_le _ _
      _ ≤ (A + 2) * (M_ψ + 1) / sigmaN σ n + (A + 2) * (M_ψ + 1) / sigmaN σ n := add_le_add hleft_le hright_le
      _ < ε / 128 + ε / 128 := add_lt_add hinv_M1 hinv_M1
      _ = ε / 64 := by ring
  -- Combine all 5 pieces
  have hsplit_F := hF_sum.sum_add_tsum_compl (s := S)
  have hS_ins : ∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) =
      (sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n)) +
      ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) := by
    rw [hS_eq, Finset.sum_insert hK_nmem]; push_cast; rfl
  have hcompl_sub : (∑' u : ↑((S : Set ℤ)ᶜ), T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)) =
      ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n) := rfl
  rw [← hsplit_F, hcompl_sub, mul_add, Finset.mul_sum, hS_ins]
  have htri : |(sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n)) +
      ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) +
      (sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n) -
      hSmallFunc ζ| ≤
      |(sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n))| +
      |∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z| +
      |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
        (∫ z in (-A)..A, T0 (z + ζ) * ψ z)| +
      |(∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ| +
      |(sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
        T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)| := by
    have h1 : (sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n)) +
        ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) +
        (sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n) -
        hSmallFunc ζ =
        ((sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n))) +
        ((∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) +
        (((∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
          (∫ z in (-A)..A, T0 (z + ζ) * ψ z)) +
        (((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ) +
        ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
          T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n))))) := by ring
    rw [h1]
    have htri_step1 : |((sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n)) +
        ((∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) +
        (((∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
          (∫ z in (-A)..A, T0 (z + ζ) * ψ z)) +
        (((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ) +
        ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
          T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n))))))| ≤
        |(sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n))| +
        |∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z| +
        |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
          (∫ z in (-A)..A, T0 (z + ζ) * ψ z)| +
        |(∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ| +
        |(sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
          T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)| := by
      linarith [abs_add_le ((sigmaN σ n)⁻¹ * (T0 (((K + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((K : ℝ) / sigmaN σ n)))
          ((∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
            ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) +
          (((∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
            (∫ z in (-A)..A, T0 (z + ζ) * ψ z)) +
          (((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ) +
          ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
            T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n))))),
        abs_add_le (∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u : ℝ) / sigmaN σ n)) -
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z)
          (((∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
            (∫ z in (-A)..A, T0 (z + ζ) * ψ z)) +
          (((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ) +
          ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
            T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n)))),
        abs_add_le ((∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * ψ z) -
          (∫ z in (-A)..A, T0 (z + ζ) * ψ z))
          (((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ) +
          ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
            T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n))),
        abs_add_le ((∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ)
          ((sigmaN σ n)⁻¹ * ∑' u : {u : ℤ // u ∉ S},
            T0 (((u.1 + k : ℤ) : ℝ) / sigmaN σ n) * ψ ((u.1 : ℝ) / sigmaN σ n))]
    exact htri_step1
  have hA_int_bd : |(∫ z in (-A)..A, T0 (z + ζ) * ψ z) - hSmallFunc ζ| < ε / 8 := by
    rw [abs_sub_comm]
    have hle : 384 / A ^ 4 ≤ 2 * 1536 / A ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (by linarith [hA1]) 4)
    exact (hA_int_tail ζ hζ_mem).trans_lt (by linarith [hA_tail, hle])
  have htail_abs := htail_sum_bd
  linarith [htri, hK_bd, hriem_bound, hbd_int_diff, hA_int_bd, htail_abs]

/-- **Step 3, Small lots**: for any `ε ∈ (0, φ(1))`, there exist `η ∈ (0, 1]` and `N₀`
such that for all `n ≥ N₀` and `1 ≤ j ≤ η σ_n`,
`G_n(j) - G_n(0) ≥ (2 φ(1) - ε) j / σ_n`. -/
lemma small_lots_lower {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hsym : ∀ k : ℤ, p (-k) = p k)
    {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < stdNormalPDF 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      1 ≤ j → (j : ℝ) ≤ η * sigmaN σ n →
      (2 * stdNormalPDF 1 - ε) * (j : ℝ) / sigmaN σ n ≤ Gn p σ n j - Gn p σ n 0 := by
  have hcont := hSmallFunc_continuousAt_zero
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hcont ε hε
  let η : ℝ := min 1 (η₀ / 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hη₀_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_lt : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos)
  refine ⟨η, hη_pos, hη_le1, ?_⟩
  obtain ⟨hsum_L1, hL1⟩ := shape_L1 hp_nn hp_sum hσ hmean hvar hspan
  have hriem := riemann_sum_small_lots hσ (ε / 2) (half_pos hε)
  have hsig_pos : ∀ᶠ n : ℕ in atTop, 0 < sigmaN σ n :=
    (Filter.eventually_ge_atTop 1).mono fun n hn => sigmaN_pos hσ hn
  filter_upwards [hsum_L1, hL1.eventually (gt_mem_nhds (half_pos hε)), hriem, hsig_pos] with
    n hn_sum hn_L1 hn_riem hsig
  have ha_nn : 0 ≤ (4 * stdNormalPDF 1 - 2 * ε) / sigmaN σ n := by
    have : 0 < 4 * stdNormalPDF 1 - 2 * ε := by linarith
    positivity
  have hd2_ge : ∀ k : ℕ, (k : ℝ) < η * sigmaN σ n →
      (4 * stdNormalPDF 1 - 2 * ε) / sigmaN σ n ≤ d2 (Gn p σ n) (k : ℤ) := by
    intro k hk
    have hk_le : |((k : ℤ) : ℝ)| ≤ sigmaN σ n := by
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg k)]
      have h1 : η * sigmaN σ n ≤ sigmaN σ n := by nlinarith
      linarith
    have hζ_lt : |(k : ℝ) / sigmaN σ n| < η₀ := by
      rw [abs_div, abs_of_pos hsig, abs_of_nonneg (Nat.cast_nonneg k), div_lt_iff₀ hsig]
      exact hk.trans_le (mul_le_mul_of_nonneg_right hη_lt.le hsig.le)
    have hh_ge : 4 * stdNormalPDF 1 - ε < hSmallFunc ((k : ℝ) / sigmaN σ n) := by
      have hd := hη₀ (by rwa [Real.dist_eq, sub_zero])
      rw [Real.dist_eq, hSmallFunc_zero] at hd
      linarith [abs_lt.1 hd]
    have hr := hn_riem (k : ℤ) hk_le
    have herr : |sigmaN σ n * d2 (Gn p σ n) (k : ℤ) -
        (sigmaN σ n)⁻¹ * ∑' u : ℤ, T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) *
          ((((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n))| < ε / 2 := by
      rw [d2_Gn_eq hp_nn hp_sum hmean hvar n (k : ℤ)]
      let f_d2 : ℤ → ℝ := fun u =>
        (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) * d2 (convPow p n) u
      let f_phi : ℤ → ℝ := fun u =>
        (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) *
          ((((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3)
      have h_bd : ∀ u : ℤ, (if sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| then |((u + k : ℤ) : ℝ)| else 0) ≤
          sigmaN σ n + |(u : ℝ)| := by
        intro u
        split_ifs
        · have htri : |((u + k : ℤ) : ℝ)| ≤ |(u : ℝ)| + |((k : ℤ) : ℝ)| := by
            push_cast; exact abs_add_le _ _
          linarith
        · positivity
      have hs_diff : Summable (fun u : ℤ => |f_d2 u - f_phi u|) := by
        refine hn_sum.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_)
        dsimp [f_d2, f_phi]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by split_ifs <;> positivity)]
        exact mul_le_mul_of_nonneg_right (h_bd u) (abs_nonneg _)
      have hs_d2 : Summable f_d2 := by
        have h1 := summable_Gn_term hp_nn hp_sum hmean hvar n ((k : ℤ) + 1)
        have h2 := summable_Gn_term hp_nn hp_sum hmean hvar n ((k : ℤ) - 1)
        have h0 := summable_Gn_term hp_nn hp_sum hmean hvar n (k : ℤ)
        let ek : ℤ ≃ ℤ := ⟨fun u => u + (k : ℤ), fun u => u - (k : ℤ), fun u => by ring, fun u => by ring⟩
        have h1' : Summable (fun u : ℤ =>
            (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              convPow p n (u - 1)) :=
          (ek.summable_iff.2 h1).congr fun u => by
            dsimp [Function.comp, ek]
            rw [show u + (k : ℤ) - ((k : ℤ) + 1) = u - 1 by ring]
        have h2' : Summable (fun u : ℤ =>
            (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              convPow p n (u + 1)) :=
          (ek.summable_iff.2 h2).congr fun u => by
            dsimp [Function.comp, ek]
            rw [show u + (k : ℤ) - ((k : ℤ) - 1) = u + 1 by ring]
        have h0' : Summable (fun u : ℤ =>
            (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              convPow p n u) :=
          (ek.summable_iff.2 h0).congr fun u => by
            dsimp [Function.comp, ek]
            rw [show u + (k : ℤ) - (k : ℤ) = u by ring]
        exact ((h2'.add h1').sub (h0'.mul_left 2)).congr fun u => by
          change (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
            convPow p n (u + 1) +
            (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              convPow p n (u - 1) -
            2 * ((if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              convPow p n u) =
            (if sigmaN σ n ≤ |((u + (k : ℤ) : ℤ) : ℝ)| then |((u + (k : ℤ) : ℤ) : ℝ)| else 0) *
              (convPow p n (u + 1) + convPow p n (u - 1) - 2 * convPow p n u)
          ring
      have hs_phi : Summable f_phi := by
        have hsub : Summable (fun u : ℤ => f_d2 u - f_phi u) := Summable.of_norm hs_diff
        exact (hs_d2.sub hsub).congr fun u => by ring
      have hphi_eq : (sigmaN σ n)⁻¹ * ∑' u : ℤ, T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) *
          ((((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) =
          sigmaN σ n * ∑' u : ℤ, f_phi u := by
        have hfn : (fun u : ℤ => T0 (((u + k : ℤ) : ℝ) / sigmaN σ n) *
            ((((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n))) =
            fun u : ℤ => sigmaN σ n ^ 2 * f_phi u := by
          ext u; dsimp [f_phi, T0]
          have hcond : 1 ≤ |((u + k : ℤ) : ℝ) / sigmaN σ n| ↔ sigmaN σ n ≤ |((u + k : ℤ) : ℝ)| := by
            rw [abs_div, abs_of_pos hsig, one_le_div hsig]
          simp only [hcond]
          split_ifs
          · rw [abs_div, abs_of_pos hsig]; field_simp [hsig.ne']
          · simp
        rw [hfn, tsum_mul_left, ← mul_assoc, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hsig.ne']
      rw [hphi_eq, ← mul_sub, abs_mul, abs_of_pos hsig, ← hs_d2.tsum_sub hs_phi]
      have hnorm_tsum : |∑' u : ℤ, (f_d2 u - f_phi u)| ≤ ∑' u : ℤ, |f_d2 u - f_phi u| := by
        have hsn : Summable (fun u : ℤ => ‖f_d2 u - f_phi u‖) := by
          simpa only [Real.norm_eq_abs] using hs_diff
        have hle := norm_tsum_le_tsum_norm hsn
        simpa only [Real.norm_eq_abs] using hle
      calc sigmaN σ n * |∑' u : ℤ, (f_d2 u - f_phi u)|
          ≤ sigmaN σ n * ∑' u : ℤ, |f_d2 u - f_phi u| := mul_le_mul_of_nonneg_left hnorm_tsum hsig.le
        _ ≤ sigmaN σ n * ∑' u : ℤ, (sigmaN σ n + |(u : ℝ)|) *
              |d2 (convPow p n) u - (((u : ℝ) / sigmaN σ n) ^ 2 - 1) * stdNormalPDF ((u : ℝ) / sigmaN σ n) / sigmaN σ n ^ 3| :=
            mul_le_mul_of_nonneg_left
              (hs_diff.tsum_le_tsum (fun u => by
                dsimp [f_d2, f_phi]
                rw [← mul_sub, abs_mul, abs_of_nonneg (by split_ifs <;> positivity)]
                exact mul_le_mul_of_nonneg_right (h_bd u) (abs_nonneg _)) hn_sum)
              hsig.le
        _ < ε / 2 := hn_L1
    have hsig_d2 : 4 * stdNormalPDF 1 - 2 * ε ≤ sigmaN σ n * d2 (Gn p σ n) (k : ℤ) := by
      push_cast at hr herr
      linarith [abs_lt.1 hr, abs_lt.1 herr]
    rw [div_le_iff₀ hsig]
    linarith
  intro j hj1 hj_le
  let M : ℕ := Nat.ceil (η * sigmaN σ n)
  have hjM : j ≤ M := by exact_mod_cast hj_le.trans (Nat.le_ceil _)
  have htele := small_lots_telescope (G := Gn p σ n) (a := (4 * stdNormalPDF 1 - 2 * ε) / sigmaN σ n)
    (M := M) (Gn_even hsym σ n) ha_nn (fun k hk => by
      have hk_lt : (k : ℝ) < η * sigmaN σ n := by
        by_contra hge; push Not at hge
        have : M ≤ k := Nat.ceil_le.2 hge
        omega
      exact hd2_ge k hk_lt) j hj1 hjM
  calc (2 * stdNormalPDF 1 - ε) * (j : ℝ) / sigmaN σ n
      = (1 / 2 : ℝ) * ((4 * stdNormalPDF 1 - 2 * ε) / sigmaN σ n) * (j : ℝ) := by ring
    _ ≤ Gn p σ n (j : ℤ) - Gn p σ n 0 := htele

/-- Limiting kernel for middle lots: `g(ζ) = ∫ z, T₀(z + ζ) φ(z) dz`. -/
noncomputable def gMidFunc (ζ : ℝ) : ℝ :=
  ∫ z : ℝ, T0 (z + ζ) * stdNormalPDF z

lemma stdNormalPDF_integrable_abs_mul :
    Integrable (fun z : ℝ => (1 + |z|) * stdNormalPDF z) volume := by
  have hi0 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hi1 := integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1
  have h1 : Integrable (fun z : ℝ => (1 + |z|) * Real.exp (-z ^ 2 / 2)) volume := by
    have hfn : (fun z : ℝ => (1 + |z|) * Real.exp (-z ^ 2 / 2)) =
        fun z => |z| ^ 0 * Real.exp (-(1 / 2) * z ^ 2) + |z| ^ 1 * Real.exp (-(1 / 2) * z ^ 2) := by
      ext z; simp; ring
    rw [hfn]; exact hi0.add hi1
  have hfn2 : (fun z : ℝ => (1 + |z|) * stdNormalPDF z) =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * ((1 + |z|) * Real.exp (-z ^ 2 / 2)) := by
    ext z; unfold stdNormalPDF; ring
  rw [hfn2]
  exact h1.const_mul _

lemma gMidFunc_integrable (ζ : ℝ) :
    Integrable (fun z : ℝ => T0 (z + ζ) * stdNormalPDF z) volume := by
  have hT_meas : Measurable (fun z : ℝ => T0 (z + ζ)) :=
    (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const).comp (measurable_id.add_const _)
  have hφ_cont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  refine (stdNormalPDF_integrable_abs_mul.const_mul (max 1 |ζ|)).mono'
    (hT_meas.mul hφ_cont.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T0_nonneg _), abs_of_pos (stdNormalPDF_pos z)]
  have h1 : T0 (z + ζ) ≤ max 1 |ζ| * (1 + |z|) := by
    have h2 : T0 (z + ζ) ≤ |z| + |ζ| := (T0_le_abs _).trans (abs_add_le z ζ)
    have h3 : 1 ≤ max 1 |ζ| := le_max_left _ _
    have h4 : |ζ| ≤ max 1 |ζ| := le_max_right _ _
    calc T0 (z + ζ) ≤ |z| + |ζ| := h2
      _ = 1 * |z| + |ζ| * 1 := by ring
      _ ≤ max 1 |ζ| * |z| + max 1 |ζ| * 1 := add_le_add
          (mul_le_mul_of_nonneg_right h3 (abs_nonneg z))
          (mul_le_mul_of_nonneg_right h4 zero_le_one)
      _ = max 1 |ζ| * (1 + |z|) := by ring
  calc T0 (z + ζ) * stdNormalPDF z
      ≤ (max 1 |ζ| * (1 + |z|)) * stdNormalPDF z :=
        mul_le_mul_of_nonneg_right h1 (stdNormalPDF_pos z).le
    _ = max 1 |ζ| * ((1 + |z|) * stdNormalPDF z) := by ring

lemma gMidFunc_continuous : Continuous gMidFunc := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  refine continuousAt_of_dominated (bound := fun z => (1 + |ζ₀| + |z|) * stdNormalPDF z)
    (F := fun ζ z => T0 (z + ζ) * stdNormalPDF z) (?_ : ∀ᶠ ζ in 𝓝 ζ₀, _) ?_ ?_ ?_
  · refine Eventually.of_forall fun ζ => ?_
    have hT_meas : Measurable (fun z : ℝ => T0 (z + ζ)) :=
      (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        continuous_abs.measurable measurable_const).comp (measurable_id.add_const _)
    have hφ_cont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
    exact (hT_meas.mul hφ_cont.measurable).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ zero_lt_one) fun ζ hζ => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hζ
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (T0_nonneg _), abs_of_pos (stdNormalPDF_pos z)]
    have h1 : T0 (z + ζ) ≤ 1 + |ζ₀| + |z| := by
      have h2 := (T0_le_abs (z + ζ)).trans (abs_add_le z ζ)
      have h3 : |ζ| ≤ |ζ₀| + 1 := by
        have := abs_add_le (ζ - ζ₀) ζ₀
        rw [sub_add_cancel] at this
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right h1 (stdNormalPDF_pos z).le
  · have hdom : Integrable (fun z : ℝ => (1 + |ζ₀|) * ((1 + |z|) * stdNormalPDF z)) volume :=
      stdNormalPDF_integrable_abs_mul.const_mul _
    refine hdom.mono' (by unfold stdNormalPDF; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 : 0 ≤ (1 + |ζ₀| + |z|) * stdNormalPDF z :=
      mul_nonneg (by positivity) (stdNormalPDF_pos z).le
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    have h12 : 1 + |ζ₀| + |z| ≤ (1 + |ζ₀|) * (1 + |z|) := by nlinarith [abs_nonneg ζ₀, abs_nonneg z]
    have hle : (1 + |ζ₀| + |z|) * stdNormalPDF z ≤ (1 + |ζ₀|) * ((1 + |z|) * stdNormalPDF z) :=
      (mul_le_mul_of_nonneg_right h12 (stdNormalPDF_pos z).le).trans_eq (by ring)
    exact hle
  · have hae : ∀ᵐ z : ℝ ∂volume, z + ζ₀ ≠ 1 ∧ z + ζ₀ ≠ -1 := by
      have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ 1 - ζ₀ := compl_mem_ae_iff.2 (measure_singleton _)
      have h2 : ∀ᵐ z : ℝ ∂volume, z ≠ -1 - ζ₀ := compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨fun h => hz1 (by linarith), fun h => hz2 (by linarith)⟩
    filter_upwards [hae] with z ⟨hz1, hz2⟩
    have hT_cont : ContinuousAt (fun ζ : ℝ => T0 (z + ζ)) ζ₀ := by
      rcases lt_or_gt_of_ne hz1 with h1 | h1
      · rcases lt_or_gt_of_ne hz2 with h2 | h2
        · have hev : ∀ᶠ ζ in 𝓝 ζ₀, z + ζ < -1 :=
            (continuous_const.add continuous_id).continuousAt.eventually (Iio_mem_nhds h2)
          have heq : (fun ζ => T0 (z + ζ)) =ᶠ[𝓝 ζ₀] fun ζ => -(z + ζ) := by
            filter_upwards [hev] with ζ hζ
            simp only [T0, abs_of_neg (by linarith : z + ζ < 0), show 1 ≤ -(z + ζ) by linarith, ↓reduceIte]
          exact ContinuousAt.congr (continuous_const.add continuous_id).continuousAt.neg heq.symm
        · have hev1 : ∀ᶠ ζ in 𝓝 ζ₀, z + ζ < 1 :=
            (continuous_const.add continuous_id).continuousAt.eventually (Iio_mem_nhds h1)
          have hev2 : ∀ᶠ ζ in 𝓝 ζ₀, -1 < z + ζ :=
            (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds h2)
          have heq : (fun ζ => T0 (z + ζ)) =ᶠ[𝓝 ζ₀] fun _ => 0 := by
            filter_upwards [hev1, hev2] with ζ hζ1 hζ2
            have : |z + ζ| < 1 := abs_lt.2 ⟨hζ2, hζ1⟩
            dsimp [T0]; simp [not_le.2 this]
          exact ContinuousAt.congr continuousAt_const heq.symm
      · have hev : ∀ᶠ ζ in 𝓝 ζ₀, 1 < z + ζ :=
          (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds h1)
        have heq : (fun ζ => T0 (z + ζ)) =ᶠ[𝓝 ζ₀] fun ζ => z + ζ := by
          filter_upwards [hev] with ζ hζ
          simp only [T0, abs_of_pos (by linarith : 0 < z + ζ), show 1 ≤ z + ζ by linarith, ↓reduceIte]
        exact ContinuousAt.congr (continuous_const.add continuous_id).continuousAt heq.symm
    exact hT_cont.mul continuousAt_const

/-- For `r > 0` and `ζ > 0`, `∫_{-r - ζ}^{r - ζ} φ(z) dz < ∫_{-r}^{r} φ(z) dz`. -/
lemma stdNormalPDF_interval_strictAnti {r ζ : ℝ} (hr : 0 < r) (hζ : 0 < ζ) :
    ∫ z in (-r - ζ)..(r - ζ), stdNormalPDF z < ∫ z in (-r)..r, stdNormalPDF z := by
  let F : ℝ → ℝ := fun t => ∫ z in (-r - t)..(r - t), stdNormalPDF z
  have hφ_cont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt F (stdNormalPDF (r + t) - stdNormalPDF (r - t)) t := by
    intro t
    have hF_eq : ∀ s : ℝ, F s = (∫ z in (0 : ℝ)..(r - s), stdNormalPDF z) -
        ∫ z in (0 : ℝ)..(-r - s), stdNormalPDF z := by
      intro s
      dsimp [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hφ_cont.intervalIntegrable 0 (-r - s)) (hφ_cont.intervalIntegrable (-r - s) (r - s))
      linarith
    have hd1 : HasDerivAt (fun s => ∫ z in (0 : ℝ)..(r - s), stdNormalPDF z)
        (stdNormalPDF (r - t) * (-1)) t :=
      (intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 (r - t))
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 (r - t)))
        hφ_cont.continuousAt).comp t ((hasDerivAt_id t).const_sub r)
    have hd2 : HasDerivAt (fun s => ∫ z in (0 : ℝ)..(-r - s), stdNormalPDF z)
        (stdNormalPDF (-r - t) * (-1)) t :=
      (intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 (-r - t))
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 (-r - t)))
        hφ_cont.continuousAt).comp t ((hasDerivAt_id t).const_sub (-r))
    have hneg : stdNormalPDF (-r - t) = stdNormalPDF (r + t) := by
      unfold stdNormalPDF; congr 1; ring_nf
    have hd_sub : HasDerivAt (fun s => (∫ z in (0 : ℝ)..(r - s), stdNormalPDF z) -
        ∫ z in (0 : ℝ)..(-r - s), stdNormalPDF z) (stdNormalPDF (r + t) - stdNormalPDF (r - t)) t := by
      convert hd1.sub hd2 using 1
      rw [hneg]; ring
    exact hd_sub.congr_of_eventuallyEq (Eventually.of_forall hF_eq)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => stdNormalPDF (r + t) - stdNormalPDF (r - t))
    hζ (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
  have hc_pos : 0 < c := hc.1
  have hexp : Real.exp (-(r + c) ^ 2 / 2) < Real.exp (-(r - c) ^ 2 / 2) := by
    rw [Real.exp_lt_exp]; nlinarith
  have hneg_deriv : stdNormalPDF (r + c) - stdNormalPDF (r - c) < 0 := by
    unfold stdNormalPDF
    have hpi : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  have hsub_neg : (F ζ - F 0) / (ζ - 0) < 0 := hslope ▸ hneg_deriv
  rw [sub_zero, div_neg_iff] at hsub_neg
  rcases hsub_neg with ⟨_, h1⟩ | ⟨h2, _⟩
  · exact absurd hζ (not_lt.2 h1.le)
  · dsimp [F] at h2; simp only [sub_zero] at h2; linarith

/-- Strict positivity of the middle-lots shift gain: `g(ζ) > g(0)` for all `ζ > 0`. -/
lemma gMidFunc_strict_gt_zero {ζ : ℝ} (hζ : 0 < ζ) : gMidFunc 0 < gMidFunc ζ := by
  have hφ_cont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hφ_int : Integrable stdNormalPDF volume := by
    refine stdNormalPDF_integrable_abs_mul.mono' hφ_cont.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 : 0 ≤ (1 + |z|) * stdNormalPDF z := mul_nonneg (by positivity) (stdNormalPDF_pos z).le
    simpa only [Real.norm_eq_abs, abs_of_pos (stdNormalPDF_pos z), abs_of_nonneg h1] using
      le_mul_of_one_le_left (stdNormalPDF_pos z).le (by linarith [abs_nonneg z])
  -- Layer-cake decomposition in `ℝ≥0∞`: `T0 w = 1_{|w| ≥ 1} + ∫_{r > 1} 1_{|w| > r} dr`
  have hT0_cake : ∀ w : ℝ, ENNReal.ofReal (T0 w) =
      (if 1 ≤ |w| then 1 else 0) + ∫⁻ r in Ioi (1 : ℝ), (if r < |w| then 1 else 0) := by
    intro w
    by_cases hw : 1 ≤ |w|
    · have hmeas : MeasurableSet (Ioo (1 : ℝ) |w|) := measurableSet_Ioo
      have hint : ∫⁻ r in Ioi (1 : ℝ), (if r < |w| then (1 : ENNReal) else 0) =
          ENNReal.ofReal (|w| - 1) := by
        have hfn : (fun r : ℝ => if r < |w| then (1 : ENNReal) else 0) =
            (Iio |w|).indicator (fun _ => 1) := by
          ext r; by_cases hr : r < |w| <;> simp [Set.indicator, hr]
        rw [hfn, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio |w| ∩ Ioi (1 : ℝ) = Ioo 1 |w| by ext r; simp [and_comm],
          setLIntegral_one, Real.volume_Ioo]
      rw [T0, if_pos hw, if_pos hw, hint, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hw)]
      congr 1; ring
    · push Not at hw
      have hzero : ∫⁻ r in Ioi (1 : ℝ), (if r < |w| then (1 : ENNReal) else 0) = 0 := by
        have hsub : (fun r : ℝ => if r < |w| then (1 : ENNReal) else 0) =ᵐ[volume.restrict (Ioi (1 : ℝ))] 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hnot : ¬ r < |w| := by linarith [mem_Ioi.1 hr]
          simp [hnot]
        rw [lintegral_congr_ae hsub]; simp
      simp only [T0, not_le.2 hw, ↓reduceIte, hzero, add_zero, ENNReal.ofReal_zero]
  -- Express `ENNReal.ofReal (gMidFunc s)` via Tonelli
  have hg_cake : ∀ s : ℝ, ENNReal.ofReal (gMidFunc s) =
      (∫⁻ z : ℝ, (if 1 ≤ |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) +
      ∫⁻ r in Ioi (1 : ℝ), ∫⁻ z : ℝ, (if r < |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) := by
    intro s
    have hnn : ∀ z : ℝ, 0 ≤ T0 (z + s) * stdNormalPDF z :=
      fun z => mul_nonneg (T0_nonneg _) (stdNormalPDF_pos z).le
    rw [gMidFunc, ofReal_integral_eq_lintegral_ofReal (gMidFunc_integrable s) (Eventually.of_forall hnn)]
    have hfn : (fun z : ℝ => ENNReal.ofReal (T0 (z + s) * stdNormalPDF z)) =
        fun z => (if 1 ≤ |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) +
          ∫⁻ r in Ioi (1 : ℝ), (if r < |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) := by
      ext z
      rw [ENNReal.ofReal_mul (T0_nonneg _), hT0_cake (z + s), add_mul]
      congr 1
      exact (lintegral_mul_const _ (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)).symm
    rw [hfn, lintegral_add_left]
    · congr 1
      have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (1 : ℝ)))
        (f := fun z r => (if r < |z + s| then (1 : ENNReal) else 0) * ENNReal.ofReal (stdNormalPDF z))
        ?_
      · exact hswap
      · have hm1 : Measurable (fun p : ℝ × ℝ => if p.2 < |p.1 + s| then (1 : ENNReal) else 0) :=
          Measurable.ite (measurableSet_lt measurable_snd (continuous_abs.measurable.comp (measurable_fst.add_const _)))
            measurable_const measurable_const
        have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (stdNormalPDF p.1)) :=
          ENNReal.continuous_ofReal.measurable.comp (hφ_cont.measurable.comp measurable_fst)
        exact (hm1.mul hm2).aemeasurable
    · exact (Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.add_const _)))
        measurable_const measurable_const).mul (ENNReal.continuous_ofReal.measurable.comp hφ_cont.measurable)
  -- Compare each `r`-slice using `stdNormalPDF_interval_strictAnti`
  have hslice_eq : ∀ (r s : ℝ), 0 < r →
      (∫⁻ z : ℝ, (if r < |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) =
      ENNReal.ofReal ((∫ z : ℝ, stdNormalPDF z) - ∫ z in (-r - s)..(r - s), stdNormalPDF z) := by
    intro r s hr
    have hint1 : Integrable (fun z : ℝ => if r < |z + s| then stdNormalPDF z else 0) volume :=
      hφ_int.mono' ((Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.add_const _)))
        hφ_cont.measurable measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          by_cases h : r < |z + s| <;> simp [h, abs_of_pos (stdNormalPDF_pos z), (stdNormalPDF_pos z).le])
    have hint2 : Integrable (fun z : ℝ => if |z + s| ≤ r then stdNormalPDF z else 0) volume :=
      hφ_int.mono' ((Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_id.add_const _)) measurable_const)
        hφ_cont.measurable measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          by_cases h : |z + s| ≤ r <;> simp [h, abs_of_pos (stdNormalPDF_pos z), (stdNormalPDF_pos z).le])
    have hsplit : (fun z : ℝ => stdNormalPDF z) =
        fun z => (if r < |z + s| then stdNormalPDF z else 0) + (if |z + s| ≤ r then stdNormalPDF z else 0) := by
      ext z; by_cases h : r < |z + s| <;> simp [h, not_lt.1, not_le.1]
    have hsum : ∫ z : ℝ, stdNormalPDF z =
        (∫ z : ℝ, if r < |z + s| then stdNormalPDF z else 0) +
          ∫ z : ℝ, if |z + s| ≤ r then stdNormalPDF z else 0 := by
      conv_lhs => rw [hsplit]
      exact integral_add hint1 hint2
    have hind : ∫ z : ℝ, (if |z + s| ≤ r then stdNormalPDF z else 0) =
        ∫ z in (-r - s)..(r - s), stdNormalPDF z := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ z : ℝ ∂volume, z ≠ -r - s := compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [hne] with z hz
      by_cases h1 : |z + s| ≤ r
      · have hle := abs_le.1 h1
        have hlt : -r - s < z := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        simp [h1, Set.indicator, hlt, show z ≤ r - s by linarith]
      · simp only [h1, ↓reduceIte, Set.indicator, mem_Ioc]
        rw [if_neg]
        rintro ⟨ha, hb⟩
        exact h1 (abs_le.2 ⟨by linarith, by linarith⟩)
    have heq_real : (∫ z : ℝ, if r < |z + s| then stdNormalPDF z else 0) =
        (∫ z : ℝ, stdNormalPDF z) - ∫ z in (-r - s)..(r - s), stdNormalPDF z := by
      rw [← hind, hsum]; ring
    rw [← heq_real, ofReal_integral_eq_lintegral_ofReal hint1
      (Eventually.of_forall fun z => by by_cases h : r < |z + s| <;> simp [h, (stdNormalPDF_pos z).le])]
    congr 1; ext z; by_cases h : r < |z + s| <;> simp [h]
  have h1_strict : (∫⁻ z : ℝ, (if (1 : ℝ) ≤ |z + 0| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) <
      ∫⁻ z : ℝ, (if (1 : ℝ) ≤ |z + ζ| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) := by
    have h_ae : ∀ s : ℝ, (∫⁻ z : ℝ, (if (1 : ℝ) ≤ |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) =
        ∫⁻ z : ℝ, (if (1 : ℝ) < |z + s| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) := by
      intro s
      refine lintegral_congr_ae ?_
      have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ 1 - s := compl_mem_ae_iff.2 (measure_singleton _)
      have h2 : ∀ᵐ z : ℝ ∂volume, z ≠ -1 - s := compl_mem_ae_iff.2 (measure_singleton _)
      filter_upwards [h1, h2] with z hz1 hz2
      have hne1 : |z + s| ≠ 1 := by
        intro h; rcases eq_or_eq_neg_of_abs_eq h with ha | ha <;> [exact hz1 (by linarith); exact hz2 (by linarith)]
      have hiff : (1 : ℝ) ≤ |z + s| ↔ (1 : ℝ) < |z + s| := ⟨fun h => lt_of_le_of_ne h hne1.symm, le_of_lt⟩
      simp [hiff]
    rw [h_ae 0, h_ae ζ, hslice_eq 1 0 zero_lt_one, hslice_eq 1 ζ zero_lt_one]
    have hlt := stdNormalPDF_interval_strictAnti (r := 1) zero_lt_one hζ
    have hnn0 : 0 ≤ (∫ z : ℝ, stdNormalPDF z) - ∫ z in (-1 - 0)..(1 - 0), stdNormalPDF z := by
      have hIoc : ∫ z in (-1 - 0)..(1 - 0), stdNormalPDF z = ∫ z in Ioc (-1 - 0) (1 - 0), stdNormalPDF z :=
        intervalIntegral.integral_of_le (by norm_num)
      rw [hIoc, sub_nonneg]
      exact setIntegral_le_integral hφ_int (Eventually.of_forall fun z => (stdNormalPDF_pos z).le)
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn0]
    simpa using hlt
  have h2_le : (∫⁻ r in Ioi (1 : ℝ), ∫⁻ z : ℝ, (if r < |z + 0| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) ≤
      ∫⁻ r in Ioi (1 : ℝ), ∫⁻ z : ℝ, (if r < |z + ζ| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z) := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := lt_trans zero_lt_one (mem_Ioi.1 hr)
    rw [hslice_eq r 0 hr0, hslice_eq r ζ hr0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt := stdNormalPDF_interval_strictAnti hr0 hζ
    have hlt' : ∫ z in (-r - ζ)..(r - ζ), stdNormalPDF z ≤ ∫ z in (-r - 0)..(r - 0), stdNormalPDF z := by
      simpa only [sub_zero] using hlt.le
    exact sub_le_sub_left hlt' (∫ z : ℝ, stdNormalPDF z)
  have hfin : (∫⁻ r in Ioi (1 : ℝ), ∫⁻ z : ℝ, (if r < |z + 0| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) ≠ ⊤ := by
    have hle : (∫⁻ r in Ioi (1 : ℝ), ∫⁻ z : ℝ, (if r < |z + 0| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)) ≤
        ENNReal.ofReal (gMidFunc 0) := by
      rw [hg_cake 0]; exact le_add_self
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hlt_enn : ENNReal.ofReal (gMidFunc 0) < ENNReal.ofReal (gMidFunc ζ) := by
    rw [hg_cake 0, hg_cake ζ]
    exact lt_of_lt_of_le (ENNReal.add_lt_add_right hfin h1_strict)
      (add_le_add_right h2_le (∫⁻ z : ℝ, (if (1 : ℝ) ≤ |z + ζ| then 1 else 0) * ENNReal.ofReal (stdNormalPDF z)))
  have hg_pos : 0 < gMidFunc ζ :=
    ENNReal.ofReal_pos.1 (lt_of_le_of_lt (zero_le : 0 ≤ ENNReal.ofReal (gMidFunc 0)) hlt_enn)
  exact (ENNReal.ofReal_lt_ofReal_iff hg_pos).1 hlt_enn

set_option maxHeartbeats 600000 in
/-- **Step 3, Middle-lots uniform CLT**:
uniformly over `0 ≤ j ≤ 4 σ_n`, `G_n(j) / σ_n - g(j / σ_n) → 0`. -/
lemma middle_lots_unif_limit {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    {σ : ℝ} (hσ : 0 < σ) (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, 0 ≤ j → (j : ℝ) ≤ 4 * sigmaN σ n →
      |Gn p σ n j / sigmaN σ n - gMidFunc ((j : ℝ) / sigmaN σ n)| < ε := by
  intro ε hε
  have hφ_cont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
  have hdom_int : Integrable (fun z : ℝ => (|z| + 4) * stdNormalPDF z) volume := by
    refine (stdNormalPDF_integrable_abs_mul.const_mul 4).mono'
      (by unfold stdNormalPDF; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 : 0 ≤ (|z| + 4) * stdNormalPDF z := mul_nonneg (by positivity) (stdNormalPDF_pos z).le
    have h2 : 0 ≤ 4 * ((1 + |z|) * stdNormalPDF z) :=
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) (stdNormalPDF_pos z).le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2] using by
      nlinarith [abs_nonneg z, stdNormalPDF_pos z]
  have hdom_tend : Tendsto (fun R : ℝ => ∫ z in (-R)..R, (|z| + 4) * stdNormalPDF z)
      atTop (𝓝 (∫ z : ℝ, (|z| + 4) * stdNormalPDF z)) :=
    intervalIntegral_tendsto_integral hdom_int tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hdom_tend (ε / 4) (by linarith)
  let M : ℝ := max 4 (max M₀ (16 / ε + 1))
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM_markov : 2 / M < ε / 4 := by
    have h1 : 16 / ε < M := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 16 < M * ε := (div_lt_iff₀ hε).1 h1
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith [mul_comm M ε]
  have hM_int_tail : ∀ ζ ∈ Icc (0 : ℝ) 4,
      |(∫ z : ℝ, T0 (z + ζ) * stdNormalPDF z) - (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z)| < ε / 4 := by
    intro ζ hζ
    have hζ_mem : 0 ≤ ζ ∧ ζ ≤ 4 := hζ
    have hF_int := gMidFunc_integrable ζ
    have hIoc : ∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z = ∫ z in Ioc (-M) M, T0 (z + ζ) * stdNormalPDF z :=
      intervalIntegral.integral_of_le (by linarith)
    have hadd := integral_add_compl (s := Ioc (-M) M) measurableSet_Ioc hF_int
    have hIoc_dom : ∫ z in (-M)..M, (|z| + 4) * stdNormalPDF z = ∫ z in Ioc (-M) M, (|z| + 4) * stdNormalPDF z :=
      intervalIntegral.integral_of_le (by linarith)
    have hadd_dom := integral_add_compl (s := Ioc (-M) M) measurableSet_Ioc hdom_int
    have hM0_bd : |(∫ z in (-M)..M, (|z| + 4) * stdNormalPDF z) - ∫ z : ℝ, (|z| + 4) * stdNormalPDF z| < ε / 4 := by
      have h := hM₀ M (le_trans (le_max_left _ _) (le_max_right _ _))
      rwa [Real.dist_eq] at h
    have hcompl_dom : ∫ z in (Ioc (-M) M)ᶜ, (|z| + 4) * stdNormalPDF z < ε / 4 := by
      have hnn_c : 0 ≤ ∫ z in (Ioc (-M) M)ᶜ, (|z| + 4) * stdNormalPDF z :=
        setIntegral_nonneg measurableSet_Ioc.compl fun z _ => mul_nonneg (by positivity) (stdNormalPDF_pos z).le
      have heq_c : ∫ z in (Ioc (-M) M)ᶜ, (|z| + 4) * stdNormalPDF z =
          (∫ z : ℝ, (|z| + 4) * stdNormalPDF z) - ∫ z in (-M)..M, (|z| + 4) * stdNormalPDF z := by
        linarith
      rw [heq_c]
      linarith [abs_lt.1 hM0_bd]
    have hcompl_F : |∫ z in (Ioc (-M) M)ᶜ, T0 (z + ζ) * stdNormalPDF z| ≤
        ∫ z in (Ioc (-M) M)ᶜ, (|z| + 4) * stdNormalPDF z := by
      calc |∫ z in (Ioc (-M) M)ᶜ, T0 (z + ζ) * stdNormalPDF z|
          ≤ ∫ z in (Ioc (-M) M)ᶜ, |T0 (z + ζ) * stdNormalPDF z| := abs_integral_le_integral_abs
        _ ≤ ∫ z in (Ioc (-M) M)ᶜ, (|z| + 4) * stdNormalPDF z := by
            refine setIntegral_mono_on hF_int.abs.integrableOn hdom_int.integrableOn measurableSet_Ioc.compl fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (T0_nonneg _), abs_of_pos (stdNormalPDF_pos z)]
            have hT : T0 (z + ζ) ≤ |z| + 4 := by
              have h1 := (T0_le_abs (z + ζ)).trans (abs_add_le z ζ)
              rw [abs_of_nonneg hζ_mem.1] at h1; linarith
            exact mul_le_mul_of_nonneg_right hT (stdNormalPDF_pos z).le
    have hdiff : (∫ z : ℝ, T0 (z + ζ) * stdNormalPDF z) - (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z) =
        ∫ z in (Ioc (-M) M)ᶜ, T0 (z + ζ) * stdNormalPDF z := by linarith
    rw [hdiff]
    linarith
  have huc_φ : UniformContinuousOn stdNormalPDF (Icc (-(M + 1)) (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.1 huc_φ (ε / (32 * (M + 1) * (M + 5))) (by positivity)
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := stdNormalPDF) (s := Icc (-(M + 1)) (M + 1)) hφ_cont.continuousOn
  have hM_φ_nn : 0 ≤ M_φ := (abs_nonneg _).trans (by
    have h0 := hM_φ 0 ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using h0)
  let δ₁ : ℝ := ε / (8 * (2 * M + 1) * (M + 5))
  have hδ₁ : 0 < δ₁ := by positivity
  have hllt := llt_lattice_uniform hp_nn hp_sum hσ hmean hvar hspan δ₁ hδ₁
  have hsig_top : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  let S_bd : ℝ := max 2 (max (2 / r) (max (256 * (M + 5) * (M_φ + 1) / ε) (128 * M * (M_φ + 1) / ε)))
  have hev_sig := hsig_top.eventually_ge_atTop S_bd
  filter_upwards [hllt, hev_sig] with n hn_llt hsig_ge j hj0 hj_le
  have hsig2 : 2 ≤ sigmaN σ n := le_trans (le_max_left _ _) hsig_ge
  have hsig : 0 < sigmaN σ n := by linarith
  have hinv_r : (sigmaN σ n)⁻¹ < r := by
    have h1 : 2 / r ≤ sigmaN σ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsig_ge
    have h2 : 2 ≤ sigmaN σ n * r := (div_le_iff₀ hr_pos).1 h1
    rw [inv_lt_iff_one_lt_mul₀ hsig]; linarith
  have hinv_M1 : (M + 5) * (M_φ + 1) / sigmaN σ n < ε / 128 := by
    have h1 : 256 * (M + 5) * (M_φ + 1) / ε ≤ sigmaN σ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsig_ge
    have h2 : 256 * (M + 5) * (M_φ + 1) ≤ sigmaN σ n * ε := (div_le_iff₀ hε).1 h1
    rw [div_lt_div_iff₀ hsig (by norm_num)]
    have h3 : (M + 5) * (M_φ + 1) * 128 < 256 * (M + 5) * (M_φ + 1) := by nlinarith
    linarith [mul_comm (sigmaN σ n) ε]
  have hinv_M2 : M * (M_φ + 1) / sigmaN σ n < ε / 64 := by
    have h1 : 128 * M * (M_φ + 1) / ε ≤ sigmaN σ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsig_ge
    have h2 : 128 * M * (M_φ + 1) ≤ sigmaN σ n * ε := (div_le_iff₀ hε).1 h1
    rw [div_lt_div_iff₀ hsig (by norm_num)]
    have h3 : M * (M_φ + 1) * 64 < 128 * M * (M_φ + 1) := by nlinarith
    linarith [mul_comm (sigmaN σ n) ε]
  let ζ : ℝ := (j : ℝ) / sigmaN σ n
  have hζ_mem : ζ ∈ Icc (0 : ℝ) 4 := ⟨by positivity, (div_le_iff₀ hsig).2 hj_le⟩
  let K : ℕ := Nat.floor (M * sigmaN σ n)
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_iff : ∀ u : ℤ, u ∈ S ↔ |(u : ℝ)| ≤ M * sigmaN σ n := by
    intro u; simp only [S, Finset.mem_Icc, abs_le]
    have h1 : (u : ℝ) ≤ M * sigmaN σ n ↔ u ≤ (K : ℤ) :=
      ⟨fun h => Int.le_of_lt_add_one (by
        have hlt : (u : ℝ) < ((K : ℤ) + 1 : ℤ) := by push_cast; exact lt_of_le_of_lt h (Nat.lt_floor_add_one _)
        exact_mod_cast hlt),
       fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    have h2 : -(M * sigmaN σ n) ≤ (u : ℝ) ↔ -(K : ℤ) ≤ u := by
      rw [neg_le, neg_le (a := (K : ℤ))]
      exact ⟨fun h => Int.le_of_lt_add_one (by
        have hlt : ((-u : ℤ) : ℝ) < ((K : ℤ) + 1 : ℤ) := by push_cast; exact lt_of_le_of_lt h (Nat.lt_floor_add_one _)
        exact_mod_cast hlt),
        fun h => le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))⟩
    exact ⟨fun ⟨a, b⟩ => ⟨h2.2 a, h1.2 b⟩, fun ⟨a, b⟩ => ⟨h2.1 a, h1.1 b⟩⟩
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  have hvar_n : HasSum (fun y : ℤ => (y : ℝ) ^ 2 * convPow p n y) (sigmaN σ n ^ 2) := by
    have hv := (convPow_moments hp_nn hp_sum hmean hvar n).2
    rwa [show (n : ℝ) * σ ^ 2 = sigmaN σ n ^ 2 by
      rw [sigmaN, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring] at hv
  have hs_Gn : Summable (fun y : ℤ => T0 (((y + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n y) := by
    have h1 := summable_Gn_term hp_nn hp_sum hmean hvar n j
    let ej : ℤ ≃ ℤ := ⟨fun u => u + j, fun u => u - j, fun u => by ring, fun u => by ring⟩
    refine ((ej.summable_iff.2 h1).mul_left (sigmaN σ n)⁻¹).congr fun u => ?_
    dsimp [Function.comp, ej, T0]
    have hcond : 1 ≤ |((u + j : ℤ) : ℝ) / sigmaN σ n| ↔ sigmaN σ n ≤ |((u + j : ℤ) : ℝ)| := by
      rw [abs_div, abs_of_pos hsig, one_le_div hsig]
    simp only [hcond]
    split_ifs
    · rw [abs_div, abs_of_pos hsig, show u + j - j = u by ring]; ring
    · simp
  have hGn_eq : Gn p σ n j / sigmaN σ n =
      ∑' u : ℤ, T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u := by
    dsimp [Gn]
    rw [← (Equiv.addRight j).tsum_eq, div_eq_mul_inv, mul_comm, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    dsimp [T0]
    have hcond : 1 ≤ |((u + j : ℤ) : ℝ) / sigmaN σ n| ↔ sigmaN σ n ≤ |((u + j : ℤ) : ℝ)| := by
      rw [abs_div, abs_of_pos hsig, one_le_div hsig]
    rw [add_sub_cancel_right]
    push_cast
    by_cases h : sigmaN σ n ≤ |(u : ℝ) + j|
    · rw [if_pos h, if_pos (by rwa [abs_div, abs_of_pos hsig, one_le_div hsig]), abs_div, abs_of_pos hsig]
      field_simp [hsig.ne']
    · rw [if_neg h, if_neg (by rw [abs_div, abs_of_pos hsig, one_le_div hsig]; exact h)]
      simp
  -- 1. Markov tail of `G_n(j) / σ_n` outside `S`: `< ε / 4`
  have htail_Gn : ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1 < ε / 4 := by
    have hcompl : (∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1) =
        ∑' u : ℤ, if u ∉ S then T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u else 0 := by
      have h1 : (∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1) =
          ∑' u : ({u : ℤ | u ∉ S} : Set ℤ), T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1 := rfl
      rw [h1, tsum_subtype ({u : ℤ | u ∉ S} : Set ℤ) (fun u => T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u)]
      refine tsum_congr fun u => by simp [Set.indicator]
    rw [hcompl]
    have hpt : ∀ u : ℤ, (if u ∉ S then T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u else 0) ≤
        (2 / (M * sigmaN σ n ^ 2)) * ((u : ℝ) ^ 2 * convPow p n u) := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu]; exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hnn u))
      · have hM0 : 0 < M := by linarith [hM4]
        have hlt : M * sigmaN σ n < |(u : ℝ)| := lt_of_not_ge (fun h => hu ((hS_iff u).2 h))
        simp only [hu, not_false_eq_true, ↓reduceIte]
        have hT : T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) ≤ 2 * |(u : ℝ)| / sigmaN σ n := by
          calc T0 (((u + j : ℤ) : ℝ) / sigmaN σ n)
              ≤ |((u + j : ℤ) : ℝ) / sigmaN σ n| := T0_le_abs _
            _ ≤ (|(u : ℝ)| + |(j : ℝ)|) / sigmaN σ n := by
                rw [abs_div, abs_of_pos hsig]
                exact div_le_div_of_nonneg_right (by push_cast; exact abs_add_le _ _) hsig.le
            _ ≤ (|(u : ℝ)| + 4 * sigmaN σ n) / sigmaN σ n := by
                gcongr; rw [abs_of_nonneg (Int.cast_nonneg hj0)]; exact hj_le
            _ ≤ 2 * |(u : ℝ)| / sigmaN σ n := by gcongr; nlinarith [hM4, hsig]
        have h1 : |(u : ℝ)| / sigmaN σ n ≤ (u : ℝ) ^ 2 / (M * sigmaN σ n ^ 2) := by
          rw [div_le_div_iff₀ hsig (by positivity)]
          have hsq : M * sigmaN σ n ^ 2 ≤ |(u : ℝ)| * sigmaN σ n := by nlinarith [hlt, hsig]
          calc |(u : ℝ)| * (M * sigmaN σ n ^ 2)
              ≤ |(u : ℝ)| * (|(u : ℝ)| * sigmaN σ n) := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
            _ = (u : ℝ) ^ 2 * sigmaN σ n := by rw [← sq_abs (u : ℝ)]; ring
        calc T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u
            ≤ (2 * |(u : ℝ)| / sigmaN σ n) * convPow p n u := mul_le_mul_of_nonneg_right hT (hnn u)
          _ = 2 * (|(u : ℝ)| / sigmaN σ n) * convPow p n u := by ring
          _ ≤ (2 * ((u : ℝ) ^ 2 / (M * sigmaN σ n ^ 2))) * convPow p n u :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hnn u)
          _ = (2 / (M * sigmaN σ n ^ 2)) * ((u : ℝ) ^ 2 * convPow p n u) := by ring
    have hs_if : Summable (fun u : ℤ => if u ∉ S then T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u else 0) :=
      (hvar_n.summable.mul_left _).of_nonneg_of_le
        (fun u => by by_cases hu : u ∈ S <;> simp [hu, mul_nonneg (T0_nonneg _) (hnn _)]) hpt
    calc ∑' u : ℤ, (if u ∉ S then T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u else 0)
        ≤ ∑' u : ℤ, (2 / (M * sigmaN σ n ^ 2)) * ((u : ℝ) ^ 2 * convPow p n u) :=
          hs_if.tsum_le_tsum hpt (hvar_n.summable.mul_left _)
      _ = (2 / (M * sigmaN σ n ^ 2)) * sigmaN σ n ^ 2 := by rw [tsum_mul_left, hvar_n.tsum_eq]
      _ = 2 / M := by field_simp [hsig.ne']
      _ < ε / 4 := hM_markov
  -- 2. LLT replacement on `S`: `< ε / 4`
  have hllt_S : |∑ u ∈ S, T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
      ∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n))| < ε / 4 := by
    have hcard_S : (S.card : ℝ) ≤ 2 * M * sigmaN σ n + 1 := by
      have hc : S.card = 2 * K + 1 := by simp only [S, Int.card_Icc]; omega
      have hfl : (K : ℝ) ≤ M * sigmaN σ n := Nat.floor_le (by positivity)
      have h1 : (S.card : ℝ) = (2 * K + 1 : ℕ) := by exact_mod_cast hc
      push_cast at h1; linarith
    have hterm_llt : ∀ u ∈ S,
        |T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
          (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n))| ≤
          (M + 4) * δ₁ * (sigmaN σ n)⁻¹ := by
      intro u hu
      have huM := (hS_iff u).1 hu
      have hTu : T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) ≤ M + 4 := by
        calc T0 (((u + j : ℤ) : ℝ) / sigmaN σ n)
            ≤ |((u + j : ℤ) : ℝ) / sigmaN σ n| := T0_le_abs _
          _ ≤ (|(u : ℝ)| + |(j : ℝ)|) / sigmaN σ n := by
              rw [abs_div, abs_of_pos hsig]
              exact div_le_div_of_nonneg_right (by push_cast; exact abs_add_le _ _) hsig.le
          _ ≤ (M * sigmaN σ n + 4 * sigmaN σ n) / sigmaN σ n := by
              gcongr; rw [abs_of_nonneg (Int.cast_nonneg hj0)]; exact hj_le
          _ = M + 4 := by field_simp [hsig.ne']
      have hdiff_eq : T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
          (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) =
          T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * (sigmaN σ n)⁻¹ *
            (sigmaN σ n * convPow p n u - stdNormalPDF ((u : ℝ) / sigmaN σ n)) := by
        field_simp [hsig.ne']
      rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (T0_nonneg _), abs_of_pos (inv_pos.2 hsig)]
      calc T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * (sigmaN σ n)⁻¹ *
            |sigmaN σ n * convPow p n u - stdNormalPDF ((u : ℝ) / sigmaN σ n)|
          ≤ (M + 4) * (sigmaN σ n)⁻¹ * δ₁ := by
            gcongr; exact (hn_llt u).le
        _ = (M + 4) * δ₁ * (sigmaN σ n)⁻¹ := by ring
    rw [← Finset.sum_sub_distrib]
    calc |∑ u ∈ S, (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
          (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)))|
        ≤ ∑ u ∈ S, |T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
            (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ S, (M + 4) * δ₁ * (sigmaN σ n)⁻¹ := Finset.sum_le_sum hterm_llt
      _ = (S.card : ℝ) * ((M + 4) * δ₁ * (sigmaN σ n)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M * sigmaN σ n + 1) * ((M + 4) * δ₁ * (sigmaN σ n)⁻¹) := by gcongr
      _ ≤ (2 * M + 1) * (M + 4) * δ₁ := by
          have h1 : (2 * M * sigmaN σ n + 1) * (sigmaN σ n)⁻¹ ≤ 2 * M + 1 := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hsig.ne', mul_one]
            linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ sigmaN σ n)]
          calc (2 * M * sigmaN σ n + 1) * ((M + 4) * δ₁ * (sigmaN σ n)⁻¹)
              = ((2 * M * sigmaN σ n + 1) * (sigmaN σ n)⁻¹) * ((M + 4) * δ₁) := by ring
            _ ≤ (2 * M + 1) * ((M + 4) * δ₁) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (2 * M + 1) * (M + 4) * δ₁ := by ring
      _ < ε / 4 := by
          have hpos1 : 0 < 2 * M + 1 := by linarith
          have hpos2 : 0 < M + 5 := by linarith
          calc (2 * M + 1) * (M + 4) * δ₁
              = ((M + 4) / (M + 5)) * (ε / 8) := by
                dsimp [δ₁]; field_simp [hpos1.ne', hpos2.ne']
            _ < 1 * (ε / 8) := by
                gcongr; rw [div_lt_one hpos2]; linarith
            _ < ε / 4 := by linarith
  -- 3. Riemann sum of `T0(z + ζ) φ(z)` on `[-M, M]`: `< ε / 4`
  let S_riem : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
  have hS_eq : S = insert (K : ℤ) S_riem := by
    ext u; simp only [S, S_riem, Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hK_nmem : (K : ℤ) ∉ S_riem := by simp only [S_riem, Finset.mem_Ico]; omega
  have hT_int_loc : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ => T0 (z + ζ) * stdNormalPDF z) volume a b := by
    intro a b
    have hT_meas : Measurable (fun z : ℝ => T0 (z + ζ)) :=
      (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        continuous_abs.measurable measurable_const).comp (measurable_id.add_const _)
    exact (gMidFunc_integrable ζ).intervalIntegrable
  have hriem_M : |∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
      ∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z| < ε / 4 := by
    have hint_sum : ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z =
        ∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z := by
      have hIco : S_riem = Finset.image (fun m : ℕ => -(K : ℤ) + (m : ℤ)) (Finset.range (2 * K)) := by
        ext u; simp only [S_riem, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(u + (K : ℤ)).toNat, by omega, ?_⟩
          have := Int.toNat_of_nonneg (by omega : 0 ≤ u + (K : ℤ))
          omega
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hIco, Finset.sum_image (fun a _ b _ hab => by omega)]
      have htele_int : ∀ N₀ : ℕ,
          ∑ m ∈ Finset.range N₀,
            ∫ z in (((-(K : ℤ) + (m : ℤ) : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (m : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n),
              T0 (z + ζ) * stdNormalPDF z =
          ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..(((-(K : ℤ) + (N₀ : ℤ) : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z := by
        intro N₀
        induction N₀ with
        | zero => simp
        | succ N₀ ih =>
          rw [Finset.sum_range_succ, ih]
          have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (a := (-(K : ℤ) : ℝ) / sigmaN σ n)
            (b := (((-(K : ℤ) + (N₀ : ℤ) : ℤ) : ℝ) / sigmaN σ n))
            (c := (((-(K : ℤ) + (N₀ : ℤ) + 1 : ℤ) : ℝ) / sigmaN σ n))
            (hT_int_loc _ _) (hT_int_loc _ _)
          convert hadd using 2 <;> push_cast <;> ring
      convert (htele_int (2 * K)).symm using 2
      push_cast; ring
    have hriem_eq : ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z =
        ∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z) := by
      rw [hint_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hlen : (((u + 1 : ℤ) : ℝ) / sigmaN σ n) - ((u : ℝ) / sigmaN σ n) = (sigmaN σ n)⁻¹ := by
        push_cast; ring
      have hc : (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) =
          ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        congr 2; dsimp [ζ]; push_cast; ring
      rw [hc, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hT_int_loc _ _)]
    let bad : Finset ℤ := S_riem.filter fun u : ℤ =>
      (((u : ℝ) / sigmaN σ n ≤ 1 - ζ ∧ 1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n) ∨
       ((u : ℝ) / sigmaN σ n ≤ -1 - ζ ∧ -1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n))
    have hbad_card : bad.card ≤ 4 := by
      let q1 : ℤ := Int.floor ((1 - ζ) * sigmaN σ n)
      let q2 : ℤ := Int.floor ((-1 - ζ) * sigmaN σ n)
      have hsub : bad ⊆ {q1 - 1, q1, q2 - 1, q2} := by
        intro u hu
        simp only [bad, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : (u : ℝ) ≤ (1 - ζ) * sigmaN σ n := (div_le_iff₀ hsig).1 h1
          have hb : (1 - ζ) * sigmaN σ n ≤ (u : ℝ) + 1 := by
            have := (le_div_iff₀ hsig).1 h2; push_cast at this; exact this
          have hq : u ≤ q1 ∧ q1 ≤ u + 1 :=
            ⟨Int.le_floor.2 ha, Int.floor_le_iff.2 (by push_cast; linarith)⟩
          omega
        · have ha : (u : ℝ) ≤ (-1 - ζ) * sigmaN σ n := (div_le_iff₀ hsig).1 h1
          have hb : (-1 - ζ) * sigmaN σ n ≤ (u : ℝ) + 1 := by
            have := (le_div_iff₀ hsig).1 h2; push_cast at this; exact this
          have hq : u ≤ q2 ∧ q2 ≤ u + 1 :=
            ⟨Int.le_floor.2 ha, Int.floor_le_iff.2 (by push_cast; linarith)⟩
          omega
      exact (Finset.card_le_card hsub).trans
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))))
    have hK_le : (K : ℝ) ≤ M * sigmaN σ n := Nat.floor_le (by positivity)
    have hterm_bad : ∀ u ∈ bad,
        |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)| ≤
          2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹ := by
      intro u hu
      have huS : -(K : ℤ) ≤ u ∧ u < (K : ℤ) := by
        simpa [bad, S_riem] using (Finset.mem_filter.1 hu).1
      have hle_end : (u : ℝ) / sigmaN σ n ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n := by
        apply div_le_div_of_nonneg_right _ hsig.le
        exact_mod_cast (by omega : u ≤ u + 1)
      have hu_mem : (u : ℝ) / sigmaN σ n ∈ Icc (-(M + 1)) (M + 1) := by
        have h1 : -(M * sigmaN σ n) ≤ (u : ℝ) := by
          have : -(K : ℝ) ≤ (u : ℝ) := by exact_mod_cast huS.1
          linarith
        have h2 : (u : ℝ) ≤ M * sigmaN σ n := by
          have : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huS.2.le
          linarith
        exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
      have hbd_int : ∀ z ∈ Icc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z| ≤
            2 * (M + 5) * M_φ := by
        intro z hz
        have hz_mem : z ∈ Icc (-(M + 1)) (M + 1) := by
          have h1 : z ≤ ((K + 1 : ℤ) : ℝ) / sigmaN σ n :=
            hz.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u + 1 ≤ K + 1)) hsig.le)
          have h2 : ((K + 1 : ℤ) : ℝ) / sigmaN σ n ≤ M + 1 := by
            rw [div_le_iff₀ hsig]; push_cast; linarith
          exact ⟨le_trans hu_mem.1 hz.1, le_trans h1 h2⟩
        have hφu : |stdNormalPDF ((u : ℝ) / sigmaN σ n)| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hu_mem
        have hφz : |stdNormalPDF z| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hz_mem
        have hTu : T0 ((u : ℝ) / sigmaN σ n + ζ) ≤ M + 5 := by
          have h1 := (T0_le_abs ((u : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((u : ℝ) / sigmaN σ n) ζ)
          have h2 : |(u : ℝ) / sigmaN σ n| ≤ M + 1 := abs_le.2 hu_mem
          have h3 : |ζ| ≤ 4 := abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩
          linarith
        have hTz : T0 (z + ζ) ≤ M + 5 := by
          have h1 := (T0_le_abs (z + ζ)).trans (abs_add_le z ζ)
          have h2 : |z| ≤ M + 1 := abs_le.2 hz_mem
          have h3 : |ζ| ≤ 4 := abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩
          linarith
        calc |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z|
            ≤ |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n)| + |T0 (z + ζ) * stdNormalPDF z| :=
              abs_sub _ _
          _ = T0 ((u : ℝ) / sigmaN σ n + ζ) * |stdNormalPDF ((u : ℝ) / sigmaN σ n)| + T0 (z + ζ) * |stdNormalPDF z| := by
              rw [abs_mul (T0 ((u : ℝ) / sigmaN σ n + ζ)), abs_of_nonneg (T0_nonneg _),
                abs_mul (T0 (z + ζ)), abs_of_nonneg (T0_nonneg _)]
          _ ≤ (M + 5) * M_φ + (M + 5) * M_φ := add_le_add
              (mul_le_mul hTu hφu (abs_nonneg _) (by positivity))
              (mul_le_mul hTz hφz (abs_nonneg _) (by positivity))
          _ = 2 * (M + 5) * M_φ := by ring
      calc |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)|
          ≤ ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z| :=
            intervalIntegral.abs_integral_le_integral_abs hle_end
        _ ≤ ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n), (2 * (M + 5) * M_φ) :=
            intervalIntegral.integral_mono_on hle_end
              ((continuous_const.intervalIntegrable _ _).sub (hT_int_loc _ _)).abs
              (continuous_const.intervalIntegrable _ _) hbd_int
        _ = 2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹ := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show (((u + 1 : ℤ) : ℝ) / sigmaN σ n) - ((u : ℝ) / sigmaN σ n) = (sigmaN σ n)⁻¹ by push_cast; ring,
              mul_comm]
    have hT0_good : ∀ a b : ℝ, a ≤ b → ¬ (a ≤ 1 ∧ 1 ≤ b) → ¬ (a ≤ -1 ∧ -1 ≤ b) →
        |T0 a - T0 b| ≤ b - a := by
      intro a b hab h1 hm1
      rcases lt_or_ge b (-1) with hb_m1 | hb_m1
      · have ha_m1 : a < -1 := lt_of_le_of_lt hab hb_m1
        have hTa : T0 a = -a := by
          simp only [T0, abs_of_neg (by linarith : a < 0), show 1 ≤ -a by linarith, ↓reduceIte]
        have hTb : T0 b = -b := by
          simp only [T0, abs_of_neg (by linarith : b < 0), show 1 ≤ -b by linarith, ↓reduceIte]
        rw [hTa, hTb, show -a - -b = b - a by ring, abs_of_nonneg (sub_nonneg.2 hab)]
      · have ha_gt_m1 : -1 < a := by
          by_contra hle; push Not at hle; exact hm1 ⟨hle, hb_m1⟩
        rcases lt_or_ge b 1 with hb_1 | hb_1
        · have hTa : T0 a = 0 := by
            simp only [T0, not_le.2 (abs_lt.2 ⟨ha_gt_m1, by linarith⟩), ↓reduceIte]
          have hTb : T0 b = 0 := by
            simp only [T0, not_le.2 (abs_lt.2 ⟨by linarith, hb_1⟩), ↓reduceIte]
          rw [hTa, hTb, sub_self, abs_zero]; linarith
        · have ha_gt_1 : 1 < a := by
            by_contra hle; push Not at hle; exact h1 ⟨hle, hb_1⟩
          have hTa : T0 a = a := by
            simp only [T0, abs_of_pos (by linarith : 0 < a), show 1 ≤ a by linarith, ↓reduceIte]
          have hTb : T0 b = b := by
            simp only [T0, abs_of_pos (by linarith : 0 < b), show 1 ≤ b by linarith, ↓reduceIte]
          rw [hTa, hTb, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    have hterm_good : ∀ u ∈ S_riem \ bad,
        |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)| ≤
          (sigmaN σ n)⁻¹ * (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹) := by
      intro u hu
      have hu_nb : ¬ ((u : ℝ) / sigmaN σ n ≤ 1 - ζ ∧ 1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n) ∧
          ¬ ((u : ℝ) / sigmaN σ n ≤ -1 - ζ ∧ -1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n) := by
        have hmem := Finset.mem_sdiff.1 hu
        have hnf : ¬ (((u : ℝ) / sigmaN σ n ≤ 1 - ζ ∧ 1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n) ∨
            ((u : ℝ) / sigmaN σ n ≤ -1 - ζ ∧ -1 - ζ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n)) :=
          fun h => hmem.2 (Finset.mem_filter.2 ⟨hmem.1, h⟩)
        exact not_or.1 hnf
      have huS : -(K : ℤ) ≤ u ∧ u < (K : ℤ) := by
        simpa [S_riem] using (Finset.mem_sdiff.1 hu).1
      have hle_end : (u : ℝ) / sigmaN σ n ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n := by
        apply div_le_div_of_nonneg_right _ hsig.le
        exact_mod_cast (by omega : u ≤ u + 1)
      have hu_mem : (u : ℝ) / sigmaN σ n ∈ Icc (-(M + 1)) (M + 1) := by
        have h1 : -(M * sigmaN σ n) ≤ (u : ℝ) := by
          have : -(K : ℝ) ≤ (u : ℝ) := by exact_mod_cast huS.1
          linarith
        have h2 : (u : ℝ) ≤ M * sigmaN σ n := by
          have : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huS.2.le
          linarith
        exact ⟨by rw [le_div_iff₀ hsig]; linarith, by rw [div_le_iff₀ hsig]; linarith⟩
      have hbd_int : ∀ z ∈ Icc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n),
          |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z| ≤
            ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹ := by
        intro z hz
        have hz_mem : z ∈ Icc (-(M + 1)) (M + 1) := by
          have h1 : z ≤ ((K + 1 : ℤ) : ℝ) / sigmaN σ n :=
            hz.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u + 1 ≤ K + 1)) hsig.le)
          have h2 : ((K + 1 : ℤ) : ℝ) / sigmaN σ n ≤ M + 1 := by
            rw [div_le_iff₀ hsig]; push_cast; linarith
          exact ⟨le_trans hu_mem.1 hz.1, le_trans h1 h2⟩
        have hdist : dist ((u : ℝ) / sigmaN σ n) z < r := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hz.1), neg_sub]
          calc z - (u : ℝ) / sigmaN σ n
              ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n - (u : ℝ) / sigmaN σ n := by linarith [hz.2]
            _ = (sigmaN σ n)⁻¹ := by push_cast; ring
            _ < r := hinv_r
        have hφ_diff : |stdNormalPDF ((u : ℝ) / sigmaN σ n) - stdNormalPDF z| ≤ ε / (32 * (M + 1) * (M + 5)) :=
          (hr _ hu_mem _ hz_mem hdist).le
        have hTu : T0 ((u : ℝ) / sigmaN σ n + ζ) ≤ M + 5 := by
          have h1 := (T0_le_abs ((u : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((u : ℝ) / sigmaN σ n) ζ)
          have h2 : |(u : ℝ) / sigmaN σ n| ≤ M + 1 := abs_le.2 hu_mem
          have h3 : |ζ| ≤ 4 := abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩
          linarith
        have hφz : |stdNormalPDF z| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hz_mem
        have hT_diff : |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)| ≤ (sigmaN σ n)⁻¹ := by
          have hnot1 : ¬ ((u : ℝ) / sigmaN σ n + ζ ≤ 1 ∧ 1 ≤ z + ζ) := by
            rintro ⟨ha, hb⟩; apply hu_nb.1; exact ⟨by linarith, by linarith [hz.2]⟩
          have hnotm1 : ¬ ((u : ℝ) / sigmaN σ n + ζ ≤ -1 ∧ -1 ≤ z + ζ) := by
            rintro ⟨ha, hb⟩; apply hu_nb.2; exact ⟨by linarith, by linarith [hz.2]⟩
          have h1 := hT0_good ((u : ℝ) / sigmaN σ n + ζ) (z + ζ) (by linarith [hz.1]) hnot1 hnotm1
          calc |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)|
              ≤ (z + ζ) - ((u : ℝ) / sigmaN σ n + ζ) := h1
            _ = z - (u : ℝ) / sigmaN σ n := by ring
            _ ≤ ((u + 1 : ℤ) : ℝ) / sigmaN σ n - (u : ℝ) / sigmaN σ n := by linarith [hz.2]
            _ = (sigmaN σ n)⁻¹ := by push_cast; ring
        have hsplit_t : T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z =
            T0 ((u : ℝ) / sigmaN σ n + ζ) * (stdNormalPDF ((u : ℝ) / sigmaN σ n) - stdNormalPDF z) +
              (T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)) * stdNormalPDF z := by ring
        rw [hsplit_t]
        calc |T0 ((u : ℝ) / sigmaN σ n + ζ) * (stdNormalPDF ((u : ℝ) / sigmaN σ n) - stdNormalPDF z) +
              (T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)) * stdNormalPDF z|
            ≤ T0 ((u : ℝ) / sigmaN σ n + ζ) * |stdNormalPDF ((u : ℝ) / sigmaN σ n) - stdNormalPDF z| +
                |T0 ((u : ℝ) / sigmaN σ n + ζ) - T0 (z + ζ)| * |stdNormalPDF z| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
              · rw [abs_mul]
          _ ≤ (M + 5) * (ε / (32 * (M + 1) * (M + 5))) + (sigmaN σ n)⁻¹ * M_φ := by gcongr
          _ = ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹ := by
              have hM5 : M + 5 ≠ 0 := by linarith
              field_simp [hM5]
      calc |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)|
          ≤ ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              |T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z| :=
            intervalIntegral.abs_integral_le_integral_abs hle_end
        _ ≤ ∫ _z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹) :=
            intervalIntegral.integral_mono_on hle_end
              ((continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)).sub
                (hT_int_loc ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n))).abs
              (continuous_const.intervalIntegrable ((u : ℝ) / sigmaN σ n) (((u + 1 : ℤ) : ℝ) / sigmaN σ n)) hbd_int
        _ = (sigmaN σ n)⁻¹ * (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            congr 1; push_cast; ring
    have hsplit_riem : S_riem = (S_riem \ bad) ∪ bad := by
      ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hu; by_cases hb : u ∈ bad <;> [exact Or.inr hb; exact Or.inl ⟨hu, hb⟩]
      · rintro (⟨hu, _⟩ | hb)
        · exact hu
        · exact (Finset.mem_filter.1 hb).1
    have hdisj_riem : Disjoint (S_riem \ bad) bad := Finset.sdiff_disjoint
    have hcard_good : ((S_riem \ bad).card : ℝ) ≤ 2 * M * sigmaN σ n := by
      have h1 : (S_riem \ bad).card ≤ S_riem.card := Finset.card_le_card Finset.sdiff_subset
      have hc : S_riem.card = 2 * K := by simp only [S_riem, Int.card_Ico]; omega
      have h2 : ((S_riem \ bad).card : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (h1.trans_eq hc)
      push_cast at h2; linarith
    have hbad_sum_bd : ∑ u ∈ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
        (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)| < ε / 16 := by
      have hbc : (bad.card : ℝ) ≤ 4 := by exact_mod_cast hbad_card
      have hpos : 0 ≤ 2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM4])) hM_φ_nn) (inv_nonneg.2 hsig.le)
      calc ∑ u ∈ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)|
          ≤ ∑ _u ∈ bad, 2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹ := Finset.sum_le_sum hterm_bad
        _ = (bad.card : ℝ) * (2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹) := mul_le_mul_of_nonneg_right hbc hpos
        _ ≤ 8 * ((M + 5) * (M_φ + 1) / sigmaN σ n) := by
            have h1 : 4 * (2 * (M + 5) * M_φ * (sigmaN σ n)⁻¹) = 8 * ((M + 5) * M_φ / sigmaN σ n) := by
              rw [inv_eq_one_div]; ring
            rw [h1]
            have h2 : (M + 5) * M_φ ≤ (M + 5) * (M_φ + 1) := by gcongr; linarith
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hsig.le) (by norm_num)
        _ < 8 * (ε / 128) := mul_lt_mul_of_pos_left hinv_M1 (by norm_num)
        _ = ε / 16 := by ring
    have hgood_sum_bd : ∑ u ∈ S_riem \ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
        (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)| < 3 * ε / 32 := by
      calc ∑ u ∈ S_riem \ bad, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)|
          ≤ ∑ _u ∈ S_riem \ bad, (sigmaN σ n)⁻¹ * (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹) :=
            Finset.sum_le_sum hterm_good
        _ = ((S_riem \ bad).card : ℝ) * ((sigmaN σ n)⁻¹ * (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * M * sigmaN σ n) * ((sigmaN σ n)⁻¹ * (ε / (32 * (M + 1)) + M_φ * (sigmaN σ n)⁻¹)) :=
            mul_le_mul_of_nonneg_right hcard_good (by positivity)
        _ = (M / (M + 1)) * (ε / 16) + 2 * (M * M_φ / sigmaN σ n) := by
            have hM1' : M + 1 ≠ 0 := by linarith
            field_simp [hsig.ne', hM1']; ring
        _ < 1 * (ε / 16) + 2 * (ε / 64) := by
            apply add_lt_add_of_le_of_lt
            · gcongr; exact (div_le_one (by linarith)).2 (by linarith)
            · have h1 : M * M_φ / sigmaN σ n ≤ M * (M_φ + 1) / sigmaN σ n := by gcongr; linarith
              linarith
        _ = 3 * ε / 32 := by ring
    have hriem_bound : |∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
        ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z| < 5 * ε / 32 := by
      rw [hriem_eq]
      calc |∑ u ∈ S_riem, ∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
            (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)|
          ≤ ∑ u ∈ S_riem, |∫ z in ((u : ℝ) / sigmaN σ n)..(((u + 1 : ℤ) : ℝ) / sigmaN σ n),
              (T0 ((u : ℝ) / sigmaN σ n + ζ) * stdNormalPDF ((u : ℝ) / sigmaN σ n) - T0 (z + ζ) * stdNormalPDF z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ S_riem \ bad, _ + ∑ u ∈ bad, _ := by
            nth_rw 1 [hsplit_riem]; exact Finset.sum_union hdisj_riem
        _ < 3 * ε / 32 + ε / 16 := add_lt_add hgood_sum_bd hbad_sum_bd
        _ = 5 * ε / 32 := by ring
    have hK_bd : |(sigmaN σ n)⁻¹ * (T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((K : ℝ) / sigmaN σ n))| < ε / 128 := by
      have hK_mem : (K : ℝ) / sigmaN σ n ∈ Icc (-(M + 1)) (M + 1) :=
        ⟨by rw [le_div_iff₀ hsig]; linarith [show 0 ≤ (K : ℝ) by positivity, show 0 ≤ (M + 1) * sigmaN σ n by positivity],
         by rw [div_le_iff₀ hsig]; linarith⟩
      have hTK : T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) ≤ M + 5 := by
        have h1 : (((K + j : ℤ) : ℝ) / sigmaN σ n) = (K : ℝ) / sigmaN σ n + ζ := by
          dsimp [ζ]; push_cast; ring
        rw [h1]
        have h2 := (T0_le_abs ((K : ℝ) / sigmaN σ n + ζ)).trans (abs_add_le ((K : ℝ) / sigmaN σ n) ζ)
        have h3 : |(K : ℝ) / sigmaN σ n| ≤ M + 1 := abs_le.2 hK_mem
        have h4 : |ζ| ≤ 4 := abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩
        linarith
      have hφK : |stdNormalPDF ((K : ℝ) / sigmaN σ n)| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hK_mem
      rw [abs_mul, abs_of_pos (inv_pos.2 hsig), abs_mul, abs_of_nonneg (T0_nonneg _)]
      calc (sigmaN σ n)⁻¹ * (T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) * |stdNormalPDF ((K : ℝ) / sigmaN σ n)|)
          ≤ (sigmaN σ n)⁻¹ * ((M + 5) * M_φ) := by gcongr
        _ < (M + 5) * (M_φ + 1) / sigmaN σ n := by
            rw [inv_mul_eq_div, div_lt_div_iff₀ hsig hsig]; nlinarith
        _ < ε / 128 := hinv_M1
    have hbd_int_diff : |(∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z) -
        (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z)| < ε / 64 := by
      have h1 : (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z) -
          (∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z) =
          (∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z) +
          (∫ z in ((K : ℝ) / sigmaN σ n)..M, T0 (z + ζ) * stdNormalPDF z) := by
        have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hT_int_loc (-M) ((-(K : ℤ) : ℝ) / sigmaN σ n))
          (hT_int_loc ((-(K : ℤ) : ℝ) / sigmaN σ n) ((K : ℝ) / sigmaN σ n))
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hT_int_loc (-M) ((K : ℝ) / sigmaN σ n)) (hT_int_loc ((K : ℝ) / sigmaN σ n) M)
        linarith
      rw [abs_sub_comm, h1]
      have hleft_le : |∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z| ≤ (M + 5) * (M_φ + 1) / sigmaN σ n := by
        have hle1 : -M ≤ (-(K : ℤ) : ℝ) / sigmaN σ n := by
          rw [le_div_iff₀ hsig]; push_cast; linarith
        have hbd : ∀ z ∈ Icc (-M) ((-(K : ℤ) : ℝ) / sigmaN σ n), |T0 (z + ζ) * stdNormalPDF z| ≤ (M + 5) * M_φ := by
          intro z hz
          have hk0 : (-(K : ℤ) : ℝ) / sigmaN σ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) hsig.le
          have hz_mem : z ∈ Icc (-(M + 1)) (M + 1) := ⟨by linarith [hz.1], by linarith [hz.2, hk0]⟩
          have hTz : T0 (z + ζ) ≤ M + 5 :=
            (T0_le_abs (z + ζ)).trans ((abs_add_le z ζ).trans (by linarith [abs_le.2 hz_mem, abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩]))
          have hφz : |stdNormalPDF z| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hz_mem
          rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
          exact mul_le_mul hTz hφz (abs_nonneg _) (by positivity)
        calc |∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z|
            ≤ ∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), |T0 (z + ζ) * stdNormalPDF z| :=
              intervalIntegral.abs_integral_le_integral_abs hle1
          _ ≤ ∫ _z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), (M + 5) * M_φ :=
              intervalIntegral.integral_mono_on hle1 (hT_int_loc _ _).abs (continuous_const.intervalIntegrable _ _) hbd
          _ = (((-(K : ℤ) : ℝ) / sigmaN σ n) - (-M)) * ((M + 5) * M_φ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (sigmaN σ n)⁻¹ * ((M + 5) * M_φ) := by
              gcongr
              rw [sub_neg_eq_add, div_add', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
              · push_cast; linarith [Nat.lt_floor_add_one (M * sigmaN σ n)]
              · exact hsig.ne'
          _ ≤ (M + 5) * (M_φ + 1) / sigmaN σ n := by
              rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by gcongr; linarith) hsig.le
      have hright_le : |∫ z in ((K : ℝ) / sigmaN σ n)..M, T0 (z + ζ) * stdNormalPDF z| ≤ (M + 5) * (M_φ + 1) / sigmaN σ n := by
        have hK_le' : (K : ℝ) / sigmaN σ n ≤ M := (div_le_iff₀ hsig).2 hK_le
        have hbd : ∀ z ∈ Icc ((K : ℝ) / sigmaN σ n) M, |T0 (z + ζ) * stdNormalPDF z| ≤ (M + 5) * M_φ := by
          intro z hz
          have hz_mem : z ∈ Icc (-(M + 1)) (M + 1) :=
            ⟨by linarith [hz.1, show 0 ≤ (K : ℝ) / sigmaN σ n by positivity], by linarith [hz.2]⟩
          have hTz : T0 (z + ζ) ≤ M + 5 :=
            (T0_le_abs (z + ζ)).trans ((abs_add_le z ζ).trans (by linarith [abs_le.2 hz_mem, abs_le.2 ⟨by linarith [hζ_mem.1], hζ_mem.2⟩]))
          have hφz : |stdNormalPDF z| ≤ M_φ := by simpa [Real.norm_eq_abs] using hM_φ _ hz_mem
          rw [abs_mul, abs_of_nonneg (T0_nonneg _)]
          exact mul_le_mul hTz hφz (abs_nonneg _) (by positivity)
        calc |∫ z in ((K : ℝ) / sigmaN σ n)..M, T0 (z + ζ) * stdNormalPDF z|
            ≤ ∫ z in ((K : ℝ) / sigmaN σ n)..M, |T0 (z + ζ) * stdNormalPDF z| :=
              intervalIntegral.abs_integral_le_integral_abs hK_le'
          _ ≤ ∫ _z in ((K : ℝ) / sigmaN σ n)..M, (M + 5) * M_φ :=
              intervalIntegral.integral_mono_on hK_le' (hT_int_loc _ _).abs (continuous_const.intervalIntegrable _ _) hbd
          _ = (M - (K : ℝ) / sigmaN σ n) * ((M + 5) * M_φ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (sigmaN σ n)⁻¹ * ((M + 5) * M_φ) := by
              gcongr
              rw [sub_div', div_le_iff₀ hsig, inv_mul_cancel₀ hsig.ne']
              · linarith [Nat.lt_floor_add_one (M * sigmaN σ n)]
              · exact hsig.ne'
          _ ≤ (M + 5) * (M_φ + 1) / sigmaN σ n := by
              rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by gcongr; linarith) hsig.le
      calc |(∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z) +
            (∫ z in ((K : ℝ) / sigmaN σ n)..M, T0 (z + ζ) * stdNormalPDF z)|
          ≤ |∫ z in (-M)..((-(K : ℤ) : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z| +
            |∫ z in ((K : ℝ) / sigmaN σ n)..M, T0 (z + ζ) * stdNormalPDF z| := abs_add_le _ _
        _ ≤ (M + 5) * (M_φ + 1) / sigmaN σ n + (M + 5) * (M_φ + 1) / sigmaN σ n := add_le_add hleft_le hright_le
        _ < ε / 128 + ε / 128 := add_lt_add hinv_M1 hinv_M1
        _ = ε / 64 := by ring
    have hS_ins : ∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) =
        (sigmaN σ n)⁻¹ * (T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((K : ℝ) / sigmaN σ n)) +
        ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) := by
      rw [hS_eq, Finset.sum_insert hK_nmem]; push_cast; rfl
    rw [hS_ins]
    let b1 := (sigmaN σ n)⁻¹ * (T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((K : ℝ) / sigmaN σ n))
    let b2 := ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
      ∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z
    let b3 := (∫ z in ((-(K : ℤ) : ℝ) / sigmaN σ n)..((K : ℝ) / sigmaN σ n), T0 (z + ζ) * stdNormalPDF z) -
      (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z)
    have htri' : |b1 + b2 + b3| ≤ |b1| + |b2| + |b3| := by
      linarith [abs_add_le (b1 + b2) b3, abs_add_le b1 b2]
    have hsum_eq' : (sigmaN σ n)⁻¹ * (T0 (((K + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((K : ℝ) / sigmaN σ n)) +
        ∑ u ∈ S_riem, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
        ∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z = b1 + b2 + b3 := by
      dsimp [b1, b2, b3]; ring
    rw [hsum_eq']
    linarith [htri', hK_bd, hriem_bound, hbd_int_diff]
  -- 4. Combine all 4 pieces
  have hsplit_Gn := hs_Gn.sum_add_tsum_compl (s := S)
  have hcompl_sub : (∑' u : ↑((S : Set ℤ)ᶜ), T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1) =
      ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1 := rfl
  rw [hGn_eq, ← hsplit_Gn, hcompl_sub]
  have htail_abs : |∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1| < ε / 4 := by
    rwa [abs_of_nonneg (tsum_nonneg fun u => mul_nonneg (T0_nonneg _) (hnn _))]
  have hM_tail := hM_int_tail ζ hζ_mem
  let d1 := ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1
  let d2 := ∑ u ∈ S, T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u -
    ∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n))
  let d3 := ∑ u ∈ S, (sigmaN σ n)⁻¹ * (T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * stdNormalPDF ((u : ℝ) / sigmaN σ n)) -
    ∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z
  let d4 := (∫ z in (-M)..M, T0 (z + ζ) * stdNormalPDF z) - gMidFunc ζ
  have hd_eq : ∑ u ∈ S, T0 (((u + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u +
      ∑' u : {u : ℤ // u ∉ S}, T0 (((u.1 + j : ℤ) : ℝ) / sigmaN σ n) * convPow p n u.1 - gMidFunc ζ =
      d1 + d2 + d3 + d4 := by
    dsimp [d1, d2, d3, d4]; ring
  have htri_all : |d1 + d2 + d3 + d4| ≤ |d1| + |d2| + |d3| + |d4| := by
    linarith [abs_add_le (d1 + d2 + d3) d4, abs_add_le (d1 + d2) d3, abs_add_le d1 d2]
  have hd4_lt : |d4| < ε / 4 := by
    dsimp [d4, gMidFunc]
    rwa [abs_sub_comm]
  rw [hd_eq]
  linarith [htri_all, htail_abs, hllt_S, hriem_M, hd4_lt]

/-- **Step 3, Middle lots**: for any `η ∈ (0, 4]`, there exist `c_mid > 0` and `N₁`
such that for all `n ≥ N₁` and all `j : ℤ` with `η σ_n ≤ |j| ≤ 4 σ_n`,
`G_n(j) - G_n(0) ≥ c_mid * |j|`. -/
lemma middle_lots_lower {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hsym : ∀ k : ℤ, p (-k) = p k) {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 4) :
    ∃ c_mid > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ,
      η * sigmaN σ n ≤ |(j : ℝ)| → |(j : ℝ)| ≤ 4 * sigmaN σ n →
        c_mid * |(j : ℝ)| ≤ Gn p σ n j - Gn p σ n 0 := by
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ := isCompact_Icc.exists_isMinOn (⟨η, ⟨le_rfl, hη4⟩⟩ : (Icc η 4).Nonempty)
    gMidFunc_continuous.continuousOn
  let δ₀ : ℝ := gMidFunc ζ₀ - gMidFunc 0
  have hδ₀ : 0 < δ₀ := by
    have hζ₀_pos : 0 < ζ₀ := lt_of_lt_of_le hη hζ₀_mem.1
    exact sub_pos.2 (gMidFunc_strict_gt_zero hζ₀_pos)
  refine ⟨δ₀ / 8, by positivity, ?_⟩
  have hmid := middle_lots_unif_limit hp_nn hp_sum hσ hmean hvar hspan (δ₀ / 4) (by positivity)
  have hsig_pos : ∀ᶠ n : ℕ in atTop, 0 < sigmaN σ n :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => sigmaN_pos hσ hn⟩
  filter_upwards [hmid, hsig_pos] with n hn hsig j hj_lo hj_hi
  wlog hj0 : 0 ≤ j generalizing j
  · push Not at hj0
    have hneg := this (-j) (by rw [Int.cast_neg, abs_neg]; exact hj_lo)
      (by rw [Int.cast_neg, abs_neg]; exact hj_hi) (by omega)
    rw [Gn_even hsym σ n j, Int.cast_neg, abs_neg] at hneg
    exact hneg
  have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Int.cast_nonneg hj0)
  rw [hj_abs] at hj_lo hj_hi ⊢
  have hj_div : (j : ℝ) / sigmaN σ n ∈ Icc η 4 :=
    ⟨(le_div_iff₀ hsig).2 hj_lo, (div_le_iff₀ hsig).2 hj_hi⟩
  have hgap : δ₀ ≤ gMidFunc ((j : ℝ) / sigmaN σ n) - gMidFunc 0 := by
    have hle : gMidFunc ζ₀ ≤ gMidFunc ((j : ℝ) / sigmaN σ n) := hζ₀_min hj_div
    dsimp [δ₀]; linarith
  have hj_err := hn j hj0 hj_hi
  have h0_err := hn (0 : ℤ) le_rfl (by simp; positivity : ((0 : ℤ) : ℝ) ≤ 4 * sigmaN σ n)
  simp only [Int.cast_zero, zero_div] at h0_err
  have hGn_diff : (δ₀ / 2) * sigmaN σ n ≤ Gn p σ n j - Gn p σ n 0 := by
    have h1 : δ₀ / 2 ≤ Gn p σ n j / sigmaN σ n - Gn p σ n 0 / sigmaN σ n := by
      linarith [abs_lt.1 hj_err, abs_lt.1 h0_err]
    have h2 : (Gn p σ n j - Gn p σ n 0) / sigmaN σ n = Gn p σ n j / sigmaN σ n - Gn p σ n 0 / sigmaN σ n := by
      ring
    rw [← h2, le_div_iff₀ hsig] at h1
    linarith
  calc (δ₀ / 8) * (j : ℝ) ≤ (δ₀ / 8) * (4 * sigmaN σ n) := by gcongr
    _ = (δ₀ / 2) * sigmaN σ n := by ring
    _ ≤ Gn p σ n j - Gn p σ n 0 := hGn_diff

/-- **Step 3, Large lots**: for all `n ≥ 1` and all `j : ℤ` with `|j| ≥ 4 σ_n`,
`G_n(j) - G_n(0) ≥ (1 / 2) |j|`. -/
lemma large_lots_lower {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hsym : ∀ k : ℤ, p (-k) = p k) {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : 4 * sigmaN σ n ≤ |(j : ℝ)|) :
    (1 / 2 : ℝ) * |(j : ℝ)| ≤ Gn p σ n j - Gn p σ n 0 := by
  wlog hj0 : 0 ≤ j
  · push Not at hj0
    have hneg := this hp_nn hp_sum hsym hσ hmean hvar hn (j := -j)
      (by rw [Int.cast_neg, abs_neg]; exact hj) (by omega)
    rw [Gn_even hsym σ n j, Int.cast_neg, abs_neg] at hneg
    exact hneg
  have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Int.cast_nonneg hj0)
  rw [hj_abs] at hj ⊢
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  letI : IsFiniteMeasure (intMeasure (convPow p n)) := intMeasure_isFinite hnn hsum
  haveI : IsProbabilityMeasure (intMeasure (convPow p n)) := by
    refine ⟨?_⟩
    simp only [intMeasure, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, (convPow_hasSum hp_nn hp_sum n).tsum_eq,
      ENNReal.ofReal_one]
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n y) :=
    summable_abs_mul_of_hasSum_sq hnn (convPow_hasSum hp_nn hp_sum n)
      (convPow_moments hp_nn hp_sum hmean hvar n).2
  have hU1 : Integrable (id : ℝ → ℝ) (intMeasure (convPow p n)) := by
    refine (intMeasure_abs_int hnn habs).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun y => by simp)
  have hU2 : Integrable (fun y : ℝ => (id y) ^ 2) (intMeasure (convPow p n)) := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, intMeasure, lintegral_sum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, id_eq]
    have hterm : (fun y : ℤ => ENNReal.ofReal (convPow p n y) * ‖(y : ℝ) ^ 2‖ₑ) =
        fun y : ℤ => ENNReal.ofReal ((y : ℝ) ^ 2 * convPow p n y) := by
      funext y; rw [Real.enorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_mul (hnn y), mul_comm]
    rw [tsum_congr fun y => congrFun hterm y,
      ← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (sq_nonneg _) (hnn y))
        (convPow_moments hp_nn hp_sum hmean hvar n).2.summable]
    exact ENNReal.ofReal_lt_top
  have hm_int : ∫ y : ℝ, id y ∂(intMeasure (convPow p n)) = 0 := by
    rw [intMeasure_integral hnn hU1]
    simp_rw [id_eq, mul_comm (convPow p n _)]
    exact (convPow_moments hp_nn hp_sum hmean hvar n).1.tsum_eq
  have hv_int : ∫ y : ℝ, (id y) ^ 2 ∂(intMeasure (convPow p n)) = sigmaN σ n ^ 2 := by
    rw [intMeasure_integral hnn hU2]
    simp_rw [id_eq, mul_comm (convPow p n _)]
    rw [(convPow_moments hp_nn hp_sum hmean hvar n).2.tsum_eq,
      show (n : ℝ) * σ ^ 2 = sigmaN σ n ^ 2 by
        rw [sigmaN, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring]
  have hlb := large_lots_bound (P := intMeasure (convPow p n)) (U := id)
    measurable_id hU1 hU2 hm_int (sigmaN_pos hσ hn) hv_int hj
  have hGn_j := Gn_eq_integral hp_nn hp_sum hmean hvar n j
  have hGn_0 := Gn_eq_integral hp_nn hp_sum hmean hvar n 0
  simp only [Int.cast_zero] at hGn_0
  have hnet_j : ∫ y, (if sigmaN σ n ≤ |y| then |y| else 0) ∂(netP (intMeasure (convPow p n)) (j : ℝ)) =
      ∫ y, (if sigmaN σ n ≤ |y + (j : ℝ)| then |y + (j : ℝ)| else 0) ∂(intMeasure (convPow p n)) := by
    refine net_integral_P ?_ (j : ℝ)
    exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const
  have hnet_0 : ∫ y, (if sigmaN σ n ≤ |y| then |y| else 0) ∂(netP (intMeasure (convPow p n)) (0 : ℝ)) =
      ∫ y, (if sigmaN σ n ≤ |y| then |y| else 0) ∂(intMeasure (convPow p n)) := by
    rw [net_integral_P (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const) 0]
    simp
  rw [hGn_j, hGn_0, hnet_j, hnet_0]
  simp only [id_eq] at hlb
  linarith

/-- **`eq:shape_star` (Step 3 lower bound)**:
For any `ε ∈ (0, 2 φ(1))` and any integer-supported `𝒳 ⊆ ℤ \ {0}` (in particular `𝒳 = ℤ \ {0}`),
for all sufficiently large `n`, the threshold charge `T_n(y) = τ_n |y| 1_{|y| ≥ σ_n}` with
`τ_n = σ_n / (2 φ(1) - ε)` is under `τ_n |y|` and locks `𝒳`, giving `σ_n ι_n(𝒳) ≥ 2 φ(1) - ε`. -/
theorem shape_star {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hsym : ∀ k : ℤ, p (-k) = p k) {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_int : ∀ x ∈ 𝒳, ∃ j : ℤ, x = (j : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ε < 2 * stdNormalPDF 1 →
      ∀ᶠ n : ℕ in atTop,
        letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
          intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
        2 * stdNormalPDF 1 - ε ≤ sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳 := by
  intro ε hε hε_lt
  obtain ⟨η, hη_pos, hη_le1, hev_small⟩ :=
    small_lots_lower hp_nn hp_sum hsym hσ hmean hvar hspan
      (ε := min (ε / 2) (stdNormalPDF 1 / 2))
      (lt_min (by linarith) (by linarith [stdNormalPDF_pos 1]))
      (by linarith [min_le_right (ε / 2) (stdNormalPDF 1 / 2), stdNormalPDF_pos 1])
  obtain ⟨c_mid, hc_mid, hev_mid⟩ :=
    middle_lots_lower hp_nn hp_sum hsym hσ hmean hvar hspan hη_pos (le_trans hη_le1 (by norm_num))
  let δ_min : ℝ := min c_mid (1 / 2)
  have hδ_min : 0 < δ_min := lt_min hc_mid (by norm_num)
  have hsig_top : Tendsto (fun n : ℕ => sigmaN σ n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  have hev_sig : ∀ᶠ n : ℕ in atTop, (2 * stdNormalPDF 1 - ε) / δ_min ≤ sigmaN σ n :=
    hsig_top.eventually_ge_atTop _
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_atTop.2 ⟨1, fun _ h => h⟩
  filter_upwards [hev_small, hev_mid, hev_sig, hev_n1] with n hn_small hn_mid hn_sig hn1
  have hsig : 0 < sigmaN σ n := sigmaN_pos hσ hn1
  have hnn := convPow_nonneg hp_nn n
  have hsum := (convPow_hasSum hp_nn hp_sum n).summable
  letI : IsFiniteMeasure (intMeasure (convPow p n)) := intMeasure_isFinite hnn hsum
  haveI : Nonempty 𝒳 := h𝒳_ne.to_subtype
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP (intMeasure (convPow p n)) x.1) :=
    fun _ => inferInstanceAs (IsFiniteMeasure ((intMeasure (convPow p n)).map _))
  let τ : ℝ := sigmaN σ n / (2 * stdNormalPDF 1 - ε)
  have hτ_pos : 0 < τ := div_pos hsig (sub_pos.2 hε_lt)
  let T : ℝ → ℝ := fun y => if sigmaN σ n ≤ |y| then τ * |y| else 0
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      (measurable_const.mul continuous_abs.measurable) measurable_const
  have hcharge : chargeUnder abs τ T := by
    refine ⟨hT_meas, fun y => ⟨?_, ?_⟩⟩
    · dsimp [T]; split_ifs <;> positivity
    · dsimp [T]; split_ifs <;> [exact le_rfl; exact mul_nonneg hτ_pos.le (abs_nonneg y)]
  have hT_base_meas : Measurable (fun y : ℝ => if sigmaN σ n ≤ |y| then |y| else 0) :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * convPow p n y) :=
    summable_abs_mul_of_hasSum_sq hnn (convPow_hasSum hp_nn hp_sum n)
      (convPow_moments hp_nn hp_sum hmean hvar n).2
  have hlock : locks (fun x : 𝒳 => netP (intMeasure (convPow p n)) x.1)
      (fun x : 𝒳 => netQ (intMeasure (convPow p n)) x.1) netM 1 T := by
    intro x
    obtain ⟨j, hj_eq⟩ := h𝒳_int x.1 x.2
    have hj_ne : j ≠ 0 := by intro h; subst h; exact h0 (by simpa [hj_eq] using x.2)
    have hGn_diff : (2 * stdNormalPDF 1 - ε) / sigmaN σ n * |(j : ℝ)| ≤ Gn p σ n j - Gn p σ n 0 := by
      by_cases h1 : |(j : ℝ)| ≤ η * sigmaN σ n
      · have hj_nat : 1 ≤ j.natAbs := Int.natAbs_pos.2 hj_ne
        have hj_nat_le : (j.natAbs : ℝ) ≤ η * sigmaN σ n := by
          have : (j.natAbs : ℝ) = |(j : ℝ)| := by
            rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
          linarith
        have hsm := hn_small j.natAbs hj_nat hj_nat_le
        have hGn_abs : Gn p σ n (j.natAbs : ℤ) = Gn p σ n j := by
          rcases le_or_gt 0 j with hj0 | hj0
          · congr 1; omega
          · rw [← Gn_even hsym σ n j]; congr 1; omega
        have h_nat_real : (j.natAbs : ℝ) = |(j : ℝ)| := by
          rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
        rw [hGn_abs, h_nat_real] at hsm
        calc (2 * stdNormalPDF 1 - ε) / sigmaN σ n * |(j : ℝ)|
            = (2 * stdNormalPDF 1 - ε) * |(j : ℝ)| / sigmaN σ n := by ring
          _ ≤ (2 * stdNormalPDF 1 - min (ε / 2) (stdNormalPDF 1 / 2)) * |(j : ℝ)| / sigmaN σ n := by
              gcongr; linarith [min_le_left (ε / 2) (stdNormalPDF 1 / 2)]
          _ ≤ Gn p σ n j - Gn p σ n 0 := hsm
      · push Not at h1
        have hdelta : (2 * stdNormalPDF 1 - ε) / sigmaN σ n ≤ δ_min := by
          rw [div_le_iff₀ hsig]; rw [div_le_iff₀ hδ_min] at hn_sig; linarith
        by_cases h2 : |(j : ℝ)| ≤ 4 * sigmaN σ n
        · have hmd := hn_mid j h1.le h2
          calc (2 * stdNormalPDF 1 - ε) / sigmaN σ n * |(j : ℝ)|
              ≤ δ_min * |(j : ℝ)| := by gcongr
            _ ≤ c_mid * |(j : ℝ)| := by gcongr; exact min_le_left _ _
            _ ≤ Gn p σ n j - Gn p σ n 0 := hmd
        · push Not at h2
          have hlg := large_lots_lower hp_nn hp_sum hsym hσ hmean hvar hn1 h2.le
          calc (2 * stdNormalPDF 1 - ε) / sigmaN σ n * |(j : ℝ)|
              ≤ δ_min * |(j : ℝ)| := by gcongr
            _ ≤ (1 / 2 : ℝ) * |(j : ℝ)| := by gcongr; exact min_le_right _ _
            _ ≤ Gn p σ n j - Gn p σ n 0 := hlg
    have hT_eq : ∀ y : ℝ, T y = τ * (if sigmaN σ n ≤ |y| then |y| else 0) := by
      intro y; dsimp [T]; split_ifs <;> ring
    have hInt_j : ∫ y, T y ∂(netP (intMeasure (convPow p n)) x.1) = τ * Gn p σ n j := by
      simp_rw [hT_eq]
      rw [integral_const_mul, hj_eq, Gn_eq_integral hp_nn hp_sum hmean hvar n j]
    have hInt_0 : ∫ y, T y ∂(netQ (intMeasure (convPow p n)) x.1) = τ * Gn p σ n 0 := by
      simp_rw [hT_eq]
      rw [integral_const_mul]
      congr 1
      have hnetQ : netQ (intMeasure (convPow p n)) x.1 = netP (intMeasure (convPow p n)) ((0 : ℤ) : ℝ) := by
        rw [Int.cast_zero, netP, netQ, show (fun y : ℝ => y + (0 : ℝ)) = id from funext add_zero, Measure.map_id]
      rw [hnetQ, ← Gn_eq_integral hp_nn hp_sum hmean hvar n 0]
    change 1 * |x.1| ≤ ∫ y, T y ∂(netP (intMeasure (convPow p n)) x.1) -
        ∫ y, T y ∂(netQ (intMeasure (convPow p n)) x.1)
    rw [one_mul, hInt_j, hInt_0, ← mul_sub, hj_eq]
    calc |(j : ℝ)|
        = τ * ((2 * stdNormalPDF 1 - ε) / sigmaN σ n * |(j : ℝ)|) := by
          dsimp [τ]; field_simp [hsig.ne', (sub_pos.2 hε_lt).ne']
      _ ≤ τ * (Gn p σ n j - Gn p σ n 0) := mul_le_mul_of_nonneg_left hGn_diff hτ_pos.le
  have hlem := lem_lock_see_a (fun x : 𝒳 => netP (intMeasure (convPow p n)) x.1)
    (fun x : 𝒳 => netQ (intMeasure (convPow p n)) x.1)
    (netM_pos h0) (fun y => abs_nonneg y)
    (fun x => net_abs_int_P (intMeasure_abs_int hnn habs) x.1)
    (fun _ => intMeasure_abs_int hnn habs)
    hτ_pos.le hcharge hlock
  have h1 : (2 * stdNormalPDF 1 - ε) * 1 ≤ (2 * stdNormalPDF 1 - ε) * (τ * netIndex (intMeasure (convPow p n)) 𝒳) :=
    mul_le_mul_of_nonneg_left hlem (sub_pos.2 hε_lt).le
  have h2 : (2 * stdNormalPDF 1 - ε) * (τ * netIndex (intMeasure (convPow p n)) 𝒳) =
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳 := by
    dsimp [τ]; field_simp [(sub_pos.2 hε_lt).ne']
  linarith

/-- **Full `S-prop:shape_index(iv)`**:
If `U_n` is the sum of `n` i.i.d. symmetric integer steps with mean `0`, variance `σ² ∈ (0, ∞)`,
and maximal span `1`, and `𝒳 ⊆ ℤ \ {0}` contains `±1`, then:
1. `σ_n ι_n(𝒳) → 2 φ(1)`,
2. `ι_n(𝒳) / p_n → 2 exp(-1/2)` (where `p_n = P(U_n = 0)`). -/
theorem prop_shape_index_iv {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hsym : ∀ k : ℤ, p (-k) = p k) {σ : ℝ} (hσ : 0 < σ)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * p k) 0)
    (hvar : HasSum (fun k : ℤ => (k : ℝ) ^ 2 * p k) (σ ^ 2))
    (hspan : ∀ (a : ℤ) (d : ℕ), 2 ≤ d → ¬ ∀ k : ℤ, 0 < p k → (d : ℤ) ∣ (k - a))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳)
    (h𝒳_int : ∀ x ∈ 𝒳, ∃ j : ℤ, x = (j : ℝ)) :
    Tendsto (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳) atTop (𝓝 (2 * stdNormalPDF 1)) ∧
    Tendsto (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      netIndex (intMeasure (convPow p n)) 𝒳 / convPow p n 0) atTop (𝓝 (2 * Real.exp (-1 / 2))) := by
  have hasymp : Tendsto (fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      sigmaN σ n * netIndex (intMeasure (convPow p n)) 𝒳) atTop (𝓝 (2 * stdNormalPDF 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < min (ε / 2) (stdNormalPDF 1 / 2) := lt_min (by linarith) (by linarith [stdNormalPDF_pos 1])
    have hup := prop_shape_index_iv_upper hp_nn hp_sum hσ hmean hvar hspan h0 h1 hm1
      (min (ε / 2) (stdNormalPDF 1 / 2)) hε'
    have hlo := shape_star hp_nn hp_sum hsym hσ hmean hvar hspan h0 ⟨1, h1⟩ h𝒳_int
      (min (ε / 2) (stdNormalPDF 1 / 2)) hε'
      (by linarith [min_le_right (ε / 2) (stdNormalPDF 1 / 2), stdNormalPDF_pos 1])
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hup.and hlo)
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hu, hl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (stdNormalPDF 1 / 2)]
  refine ⟨hasymp, ?_⟩
  convert prop_shape_index_iv_ratio_of_asymp hp_nn hp_sum hσ hmean hvar hspan
    (ι := fun n : ℕ =>
      letI : IsFiniteMeasure (intMeasure (convPow p n)) :=
        intMeasure_isFinite (convPow_nonneg hp_nn n) (convPow_hasSum hp_nn hp_sum n).summable
      netIndex (intMeasure (convPow p n)) 𝒳) hasymp using 2
  norm_num

end Step3Lower

end V77ShapeIndexTail
