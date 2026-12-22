import Proofs.Formal.V77_KyleNash

/-!
# V77: the linear Kyle equilibrium with `N` traders and the steps around it (Technical Appendix, `sec:kyle_local`)

Setting: `V, U` independent standard normals, `N` symmetric informed desks, aggregate strategy `Q = N x`, order flow
`y = Q(V) + U`. `λ₀ = √N/(N+1)` (`lam0`), `Q₀(v) = √N v`.

* `linear_pricing`, `linear_equilibrium_iff`, `foc_linear`, `potential_linear`: at zero fee, `x₀(v) = v/√N` with price `λ₀ y`
  is an equilibrium (best response over all real orders) and the only one among symmetric linear strategies.
* `domination`: a maximizer of the aggregate potential is a best response, for every fee `z ≥ 0` and monotone `p̄`.
* `Lop_He`: the operator `𝓛` of `eq:ky_L` (`Lop`) on Hermite polynomials, `(I+𝓛) He_n = d_n He_n + b_n He_{n-2}`.
* `dn_lower` (key inequality), `dn_gap`, `dn_gap_odd`, `dn_tendsto`, `linearized_kernel` (`L²(γ)` coefficients),
  `linearized_bijective` (polynomials).
* `apriori_absorb`, `isolation_of_apriori`: absorption step and last step of `thm:kyle_iso` (i).
* `cov2_eq`, `cov_truncation_le`, `pair_bound`, `psi_bound`, `psi_slope`: covariance inequalities used for `thm:kyle_bound`.
* `cells_short`, `no_blowup_of_claim`: the paragraph "The claim suffices" of `thm:kyle_bound`.

Not covered: the nonlinear estimates of `lem:ky_nonlin`, hence `thm:kyle_iso` itself; `thm:kyle_small`; the Claim inside the
proof of `thm:kyle_bound` (it is a hypothesis of `no_blowup_of_claim`), hence `thm:kyle_bound` itself.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace V77KyleLocal

section Spectrum
open Polynomial

noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1

/-! ## 1. Gaussian integrals of polynomials -/

lemma poly_integrable (P : ℝ[X]) (m : ℝ) (v : ℝ≥0) : Integrable (fun x => P.eval x) (gaussianReal m v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    refine Integrable.const_mul ?_ a
    have h : MemLp id (n : ℝ≥0) (gaussianReal m v) := memLp_id_gaussianReal _
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have := h.integrable_norm_pow (p := n) (by omega)
      refine this.mono (by fun_prop) (ae_of_all _ fun x => ?_)
      simp

/-- The normal density. -/
noncomputable def phi (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma integral_gam (f : ℝ → ℝ) : ∫ x, f x ∂gam = ∫ x, f x * phi x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [gaussianPDFReal, phi]; ring

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by simp; ring)
  exact ((h.exp).const_mul _).congr_deriv (by unfold phi; ring)

lemma poly_phi_integrable (P : ℝ[X]) : Integrable (fun x => P.eval x * phi x) := by
  have h := poly_integrable P 0 1
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [toReal_gaussianPDF, gaussianPDFReal, phi]

/-- **Stein's identity** for polynomials. -/
theorem stein_poly (P : ℝ[X]) : ∫ x, x * P.eval x ∂gam = ∫ x, (derivative P).eval x ∂gam := by
  rw [integral_gam, integral_gam]
  have h1 : Integrable ((fun x => P.eval x) * fun x => -x * phi x) :=
    (poly_phi_integrable (-(X * P))).congr (ae_of_all _ fun x => by simp; ring)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => P.eval x) (v := phi) (u' := fun x => (derivative P).eval x) (v' := fun x => -x * phi x)
    (fun x _ => P.hasDerivAt x) (fun x _ => phi_deriv x) h1 (poly_phi_integrable (derivative P))
    (poly_phi_integrable P)
  have e : ∫ x, x * P.eval x * phi x = -∫ x, P.eval x * (-x * phi x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [e, h, neg_neg]

/-- Gaussian smoothing `T P (x) = E P(ρ x + τ U)`. -/
noncomputable def sm (ρ τ : ℝ) (P : ℝ[X]) (x : ℝ) : ℝ := ∫ u, P.eval (ρ * x + τ * u) ∂gam

lemma sm_integrable (c τ : ℝ) (P : ℝ[X]) : Integrable (fun u => P.eval (c + τ * u)) gam :=
  (poly_integrable (P.comp (C c + C τ * X)) 0 1).congr (ae_of_all _ fun u => by simp)

lemma stein_shift (c τ : ℝ) (P : ℝ[X]) :
    ∫ u, u * P.eval (c + τ * u) ∂gam = τ * ∫ u, (derivative P).eval (c + τ * u) ∂gam := by
  have h := stein_poly (P.comp (C c + C τ * X))
  simp only [derivative_comp, eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add,
    derivative_C, derivative_mul, zero_mul, derivative_X, mul_one, zero_add] at h
  rw [h, integral_const_mul]

lemma stein_shift2 (c τ : ℝ) (P : ℝ[X]) :
    ∫ u, u ^ 2 * P.eval (c + τ * u) ∂gam
      = ∫ u, P.eval (c + τ * u) ∂gam + τ ^ 2 * ∫ u, (derivative (derivative P)).eval (c + τ * u) ∂gam := by
  have h := stein_poly (X * P.comp (C c + C τ * X))
  simp only [derivative_comp, eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add,
    derivative_C, derivative_mul, zero_mul, derivative_X, mul_one, zero_add, one_mul] at h
  have e : ∀ u : ℝ, u ^ 2 * P.eval (c + τ * u) = u * (u * P.eval (c + τ * u)) := fun u => by ring
  simp_rw [e]
  rw [h]
  have i2 : Integrable (fun u => u * (τ * (derivative P).eval (c + τ * u))) gam :=
    (poly_integrable (X * (C τ * (derivative P).comp (C c + C τ * X))) 0 1).congr
      (ae_of_all _ fun u => by simp)
  rw [integral_add (sm_integrable c τ P) i2]
  congr 1
  have e2 : ∀ u : ℝ, u * (τ * (derivative P).eval (c + τ * u)) = τ * (u * (derivative P).eval (c + τ * u)) :=
    fun u => by ring
  simp_rw [e2]
  rw [integral_const_mul, stein_shift]; ring

/-! ## 2. Hermite polynomials -/

/-- Probabilists' Hermite polynomial with real coefficients. -/
noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma He_zero : He 0 = 1 := by simp [He]
lemma He_one : He 1 = X := by simp [He]
lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  simp [He, hermite_succ, derivative_map]

lemma He_deriv_succ (n : ℕ) : derivative (He (n + 1)) = C ((n : ℝ) + 1) * He n := by
  induction n with
  | zero => rw [zero_add, He_one, He_zero]; simp
  | succ k ih =>
    rw [He_succ (k + 1), derivative_sub, derivative_mul, ih, derivative_X, derivative_mul, derivative_C,
      zero_mul, zero_add, He_succ k]
    push_cast
    simp only [C_add, C_1]
    ring

lemma He_deriv (n : ℕ) : derivative (He n) = C (n : ℝ) * He (n - 1) := by
  cases n with
  | zero => simp [He_zero]
  | succ k => rw [He_deriv_succ]; push_cast; simp

/-- Three-term recurrence. -/
lemma He_three (n : ℕ) (x : ℝ) : (He (n + 2)).eval x = x * (He (n + 1)).eval x - (n + 1) * (He n).eval x := by
  rw [He_succ (n + 1), He_deriv_succ]; simp

/-- **Mehler smoothing**: `E He_n(ρ x + τ U) = ρⁿ He_n(x)` when `ρ² + τ² = 1`. -/
theorem sm_He {ρ τ : ℝ} (h : ρ ^ 2 + τ ^ 2 = 1) (x : ℝ) :
    ∀ n, ∫ u, (He n).eval (ρ * x + τ * u) ∂gam = ρ ^ n * (He n).eval x := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [He_zero]
  | one =>
    have i : Integrable (fun u : ℝ => τ * u) gam := (poly_integrable (C τ * X) 0 1).congr (ae_of_all _ fun u => by simp)
    have h0 : ∫ u : ℝ, u ∂gam = 0 := integral_id_gaussianReal
    have h1 : ∫ u : ℝ, τ * u ∂gam = 0 := by rw [integral_const_mul, h0, mul_zero]
    simp only [He_one, eval_X, pow_one]
    rw [integral_add (integrable_const _) i, h1]; simp
  | more n h0 h1 =>
    simp_rw [He_three]
    have i1 := sm_integrable (ρ * x) τ (He (n + 1))
    have i0 := sm_integrable (ρ * x) τ (He n)
    have i2 : Integrable (fun u => u * (He (n + 1)).eval (ρ * x + τ * u)) gam :=
      (poly_integrable (X * (He (n + 1)).comp (C (ρ * x) + C τ * X)) 0 1).congr (ae_of_all _ fun u => by simp)
    have e : ∀ u : ℝ, (ρ * x + τ * u) * (He (n + 1)).eval (ρ * x + τ * u) - (n + 1) * (He n).eval (ρ * x + τ * u)
        = ρ * x * (He (n + 1)).eval (ρ * x + τ * u) + (τ * (u * (He (n + 1)).eval (ρ * x + τ * u))
          - (n + 1) * (He n).eval (ρ * x + τ * u)) := fun u => by ring
    simp_rw [e]
    have i3 : Integrable (fun u => τ * (u * (He (n + 1)).eval (ρ * x + τ * u))
          - (n + 1) * (He n).eval (ρ * x + τ * u)) gam := (i2.const_mul τ).sub (i0.const_mul _)
    rw [integral_add (i1.const_mul _) i3, integral_sub (i2.const_mul τ) (i0.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, stein_shift, He_deriv_succ]
    simp only [eval_mul, eval_C]
    rw [integral_const_mul, h0, h1]
    have : τ ^ 2 = 1 - ρ ^ 2 := by linarith
    linear_combination (((n : ℝ) + 1) * (ρ ^ n * eval x (He n))) * this

/-! ## 3. The linearized operator at the linear equilibrium -/

/-- `λ₀ = √N/(N+1)`. -/
noncomputable def lam0 (N : ℝ) : ℝ := √N / (N + 1)

/-- First-order change of the price at order flow `y` when `Q = √N (id + h)`; under the linear strategy the law
of `V` given `Y = y` is `N(λ₀ y, 1/(N+1))` (`bayes_kernel`). -/
noncomputable def p1 (N : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  √N * ∫ x, (x - lam0 N * y) * (y - √N * x) * h x ∂(gaussianReal (lam0 N * y) (Real.toNNReal (1 / (N + 1))))

/-- The operator `𝓛` of the paper. -/
noncomputable def Lop (N : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u, (1 + s * u / √N) * p1 N h (√N * s + u) ∂gam

/-- `d_n(N) = 1 + (n² - N²)/(N(N+1)) (N/(N+1))ⁿ`. -/
noncomputable def dn (N : ℝ) (n : ℕ) : ℝ := 1 + ((n : ℝ) ^ 2 - N ^ 2) / (N * (N + 1)) * (N / (N + 1)) ^ n
/-- `b_n(N) = n(n-1)(n-N)/(N(N+1)) (N/(N+1))ⁿ`. -/
noncomputable def bn (N : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - N) / (N * (N + 1)) * (N / (N + 1)) ^ n

/-- **Bayes at the linear equilibrium**, density form: `φ(v) φ(y - √N v)` is the density of `N(0, N+1)` at `y` times
the density of `N(λ₀ y, 1/(N+1))` at `v`. -/
theorem bayes_kernel {N : ℝ} (hN : 0 < N) (v y : ℝ) :
    gaussianPDFReal 0 1 v * gaussianPDFReal (√N * v) 1 y
      = gaussianPDFReal 0 (Real.toNNReal (N + 1)) y
        * gaussianPDFReal (lam0 N * y) (Real.toNNReal (1 / (N + 1))) v := by
  have h1 : (0 : ℝ) < N + 1 := by linarith
  have hs : √N ^ 2 = N := Real.sq_sqrt hN.le
  unfold gaussianPDFReal lam0
  rw [Real.coe_toNNReal _ h1.le, Real.coe_toNNReal _ (by positivity)]
  have e1 : (√(2 * Real.pi * (N + 1)))⁻¹ * (√(2 * Real.pi * (1 / (N + 1))))⁻¹
      = (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; push_cast; field_simp
  have e2 : Real.exp (-(v - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (-(y - √N * v) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      = Real.exp (-(y - 0) ^ 2 / (2 * (N + 1)))
        * Real.exp (-(v - √N / (N + 1) * y) ^ 2 / (2 * (1 / (N + 1)))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; field_simp
    linear_combination (y ^ 2 - (N + 1) * v ^ 2) * hs
  linear_combination (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * e2
    - Real.exp (-(y - 0) ^ 2 / (2 * (N + 1))) * Real.exp (-(v - √N / (N + 1) * y) ^ 2 / (2 * (1 / (N + 1)))) * e1

section
variable {N : ℝ}

/-- `ρ = √(N/(N+1))`, `τ = 1/√(N+1)`. -/
lemma rho_tau (hN : 0 < N) : ∃ ρ τ : ℝ, 0 < ρ ∧ 0 < τ ∧ ρ ^ 2 + τ ^ 2 = 1 ∧ √N = ρ / τ ∧ lam0 N = ρ * τ ∧
    τ ^ 2 = 1 / (N + 1) ∧ ρ ^ 2 = N / (N + 1) := by
  have h1 : (0 : ℝ) < N + 1 := by linarith
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.sqrt_pos.2 hN
  have h4 : √(N + 1) ^ 2 = N + 1 := Real.sq_sqrt h1.le
  have h5 : √N ^ 2 = N := Real.sq_sqrt hN.le
  refine ⟨√N / √(N + 1), 1 / √(N + 1), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, h4, h5]; field_simp
  · field_simp
  · unfold lam0; rw [div_mul_div_comm, ← sq, h4, mul_one]
  · rw [div_pow, h4, one_pow]
  · rw [div_pow, h4, h5]

/-- Conditional expectation in standardized form. -/
lemma p1_std {ρ τ : ℝ} (hτ : 0 < τ) (h1 : ρ ^ 2 + τ ^ 2 = 1) (h2 : √N = ρ / τ) (h3 : lam0 N = ρ * τ)
    (h4 : τ ^ 2 = 1 / (N + 1)) (P : ℝ[X]) (y : ℝ) :
    p1 N (fun x => P.eval x) y = ρ * ∫ u, u * (τ * (τ * y) - ρ * u) * P.eval (ρ * (τ * y) + τ * u) ∂gam := by
  have hl : gaussianReal (lam0 N * y) (Real.toNNReal (1 / (N + 1))) = gam.map (fun u => ρ * (τ * y) + τ * u) := by
    have e : (fun u => ρ * (τ * y) + τ * u) = (fun x => ρ * (τ * y) + x) ∘ fun u => τ * u := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add,
      h3, ← h4]
    congr 1
    · ring
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg τ)]
  unfold p1
  rw [hl, integral_map (by fun_prop) (by
    have := P.continuous; fun_prop), h2, h3, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  field_simp
  linear_combination (-(u * P.eval (τ * (ρ * y + u)) * y)) * h1

/-- **`p₁^{[He_n]}` is diagonal**: `(n-N)/(N+1) (N/(N+1))^{n/2} He_n(y/√(N+1))`, written with `ρ = √(N/(N+1))`,
`τ = 1/√(N+1)`. -/
lemma p1_He {ρ τ : ℝ} (hτ : 0 < τ) (h1 : ρ ^ 2 + τ ^ 2 = 1) (h2 : √N = ρ / τ) (h3 : lam0 N = ρ * τ)
    (h4 : τ ^ 2 = 1 / (N + 1)) (n : ℕ) (y : ℝ) :
    p1 N (fun x => (He n).eval x) y = (n * τ ^ 2 - ρ ^ 2) * ρ ^ n * (He n).eval (τ * y) := by
  rw [p1_std hτ h1 h2 h3 h4]
  set x := τ * y
  have i1 : Integrable (fun u => u * (He n).eval (ρ * x + τ * u)) gam :=
    (poly_integrable (X * (He n).comp (C (ρ * x) + C τ * X)) 0 1).congr (ae_of_all _ fun u => by simp)
  have i2 : Integrable (fun u => u ^ 2 * (He n).eval (ρ * x + τ * u)) gam :=
    (poly_integrable (X ^ 2 * (He n).comp (C (ρ * x) + C τ * X)) 0 1).congr (ae_of_all _ fun u => by simp)
  have e : ∀ u : ℝ, u * (τ * x - ρ * u) * (He n).eval (ρ * x + τ * u)
      = τ * x * (u * (He n).eval (ρ * x + τ * u)) - ρ * (u ^ 2 * (He n).eval (ρ * x + τ * u)) := fun u => by ring
  simp_rw [e]
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    stein_shift, stein_shift2, sm_He h1]
  match n with
  | 0 => simp [He_zero]; ring
  | 1 =>
    simp only [He_one, derivative_X, derivative_one, eval_one, eval_zero, eval_X]; simp; ring
  | k + 2 =>
    rw [He_deriv_succ, derivative_mul, derivative_C, zero_mul, zero_add, He_deriv_succ]
    simp only [eval_mul, eval_C]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, sm_He h1, sm_He h1, He_three]
    push_cast; ring

/-- **Upper-bidiagonal form**: `(I + 𝓛) He_n = d_n He_n + b_n He_{n-2}` for every real `N > 0`. -/
theorem Lop_He (hN : 0 < N) (n : ℕ) (s : ℝ) :
    (He n).eval s + Lop N (fun x => (He n).eval x) s = dn N n * (He n).eval s + bn N n * (He (n - 2)).eval s := by
  obtain ⟨ρ, τ, hρ, hτ, h1, h2, h3, h4, h5⟩ := rho_tau hN
  have hN1 : (0 : ℝ) < N + 1 := by linarith
  have i0 := sm_integrable (ρ * s) τ (He n)
  have i1 : Integrable (fun u => u * (He n).eval (ρ * s + τ * u)) gam :=
    (poly_integrable (X * (He n).comp (C (ρ * s) + C τ * X)) 0 1).congr (ae_of_all _ fun u => by simp)
  have hL : Lop N (fun x => (He n).eval x) s
      = (n * τ ^ 2 - ρ ^ 2) * ρ ^ n * (ρ ^ n * (He n).eval s
          + s * τ / ρ * (τ * ∫ u, (derivative (He n)).eval (ρ * s + τ * u) ∂gam)) := by
    unfold Lop
    simp_rw [p1_He hτ h1 h2 h3 h4]
    have e : ∀ u : ℝ, (1 + s * u / √N) * ((n * τ ^ 2 - ρ ^ 2) * ρ ^ n * (He n).eval (τ * (√N * s + u)))
        = (n * τ ^ 2 - ρ ^ 2) * ρ ^ n * ((He n).eval (ρ * s + τ * u)
          + s * τ / ρ * (u * (He n).eval (ρ * s + τ * u))) := by
      intro u
      have : τ * (√N * s + u) = ρ * s + τ * u := by rw [h2]; field_simp
      rw [this, h2]; field_simp
    simp_rw [e]
    rw [integral_const_mul, integral_add i0 (i1.const_mul _), integral_const_mul, stein_shift, sm_He h1]
  have hr : N / (N + 1) = ρ ^ 2 := h5.symm
  have hNt : N * τ ^ 2 = ρ ^ 2 := by rw [h4, h5]; ring
  have hN2 : N = ρ ^ 2 / τ ^ 2 := by field_simp; linarith
  have hN3 : N + 1 = 1 / τ ^ 2 := by rw [h4]; field_simp
  rw [hL, dn, bn, hr, hN3, hN2]
  match n with
  | 0 => simp [He_zero]; field_simp
  | 1 => simp [He_one]; field_simp; ring
  | k + 2 =>
    rw [He_deriv_succ]
    simp only [eval_mul, eval_C, Nat.add_sub_cancel]
    rw [integral_const_mul, sm_He h1]
    have h6 : s * (He (k + 1)).eval s = (He (k + 2)).eval s + (k + 1) * (He k).eval s := by
      rw [He_three]; ring
    have h7 : s * τ / ρ * (τ * (((k + 1 : ℕ) : ℝ) + 1) * (ρ ^ (k + 1) * (He (k + 1)).eval s))
        = τ ^ 2 / ρ * (((k + 1 : ℕ) : ℝ) + 1) * ρ ^ (k + 1) * ((He (k + 2)).eval s + (k + 1) * (He k).eval s) := by
      rw [← h6]; ring
    have h8 : s * τ / ρ * (τ * ((((k + 1 : ℕ) : ℝ) + 1) * (ρ ^ (k + 1) * (He (k + 1)).eval s)))
        = s * τ / ρ * (τ * (((k + 1 : ℕ) : ℝ) + 1) * (ρ ^ (k + 1) * (He (k + 1)).eval s)) := by ring
    rw [h8, h7]
    push_cast
    field_simp
    ring
end

section
variable {N : ℝ}

/-! ## 4. The spectrum -/

/-- **Key inequality** (`lem:fredholm_invertibility` (ii)): `d_n(N) ≥ min {(n+1)/(N+1), 1}`, for every real `N > 0`. -/
theorem dn_lower (hN : 0 < N) (n : ℕ) : min (((n : ℝ) + 1) / (N + 1)) 1 ≤ dn N n := by
  have h1 : (0 : ℝ) < N + 1 := by linarith
  have hr : 0 < (N / (N + 1)) ^ n := by positivity
  unfold dn
  rcases le_total N n with h | h
  · refine (min_le_right _ _).trans ?_
    have : 0 ≤ ((n : ℝ) ^ 2 - N ^ 2) / (N * (N + 1)) * (N / (N + 1)) ^ n :=
      mul_nonneg (div_nonneg (by nlinarith) (by positivity)) hr.le
    linarith
  · refine (min_le_left _ _).trans ?_
    have hb := one_add_mul_le_pow (a := 1 / N) (by have : 0 < 1 / N := by positivity
                                                   linarith) n
    have hinv : (N / (N + 1)) ^ n * (1 + 1 / N) ^ n = 1 := by
      rw [← mul_pow, show N / (N + 1) * (1 + 1 / N) = 1 by field_simp, one_pow]
    have h2 : (N / (N + 1)) ^ n * (N + n) ≤ N := by
      have h3 := mul_le_mul_of_nonneg_left hb hr.le
      rw [hinv] at h3
      calc _ = N * ((N / (N + 1)) ^ n * (1 + n * (1 / N))) := by field_simp
        _ ≤ N * 1 := by gcongr
        _ = N := mul_one N
    have h4 : 1 + ((n : ℝ) ^ 2 - N ^ 2) / (N * (N + 1)) * (N / (N + 1)) ^ n - ((n : ℝ) + 1) / (N + 1)
        = (N - n) * (N - (N / (N + 1)) ^ n * (N + n)) / (N * (N + 1)) := by field_simp; ring
    have h5 : 0 ≤ (N - n) * (N - (N / (N + 1)) ^ n * (N + n)) / (N * (N + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

/-- Uniform gap: `d_n(N) ≥ 1/(N+1) > 0` for every `n`. -/
theorem dn_gap (hN : 0 < N) (n : ℕ) : 1 / (N + 1) ≤ dn N n := by
  refine le_trans (le_min ?_ ?_) (dn_lower hN n)
  · gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [div_le_one (by linarith)]; linarith

/-- On `n ≥ 1` (in particular on odd strategies) the smallest eigenvalue is `d_1 = 2/(N+1)`. -/
theorem dn_gap_odd (hN : 1 ≤ N) : dn N 1 = 2 / (N + 1) ∧ ∀ n : ℕ, 1 ≤ n → 2 / (N + 1) ≤ dn N n := by
  have h0 : (0 : ℝ) < N + 1 := by linarith
  have h00 : N ≠ 0 := by linarith
  refine ⟨by unfold dn; push_cast; field_simp; ring, fun n hn => ?_⟩
  refine le_trans (le_min ?_ ?_) (dn_lower (by linarith) n)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    gcongr; linarith
  · rw [div_le_one h0]; linarith

lemma pow_poly_tendsto (hN : 0 < N) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * (N / (N + 1)) ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_const_mul_const_pow_of_abs_lt_one k ?_
  rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith

/-- The eigenvalues of `𝓛` tend to zero. -/
theorem dn_tendsto (hN : 0 < N) : Tendsto (dn N) atTop (𝓝 1) := by
  have h2 := pow_poly_tendsto hN 2
  have h0 := pow_poly_tendsto hN 0
  have h := ((h2.sub (h0.const_mul (N ^ 2))).const_mul (1 / (N * (N + 1)))).const_add 1
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun n => ?_
  have h1 : N + 1 ≠ 0 := by linarith
  unfold dn; field_simp

/-- The off-diagonal coefficient in the orthonormal basis `He_n/√n!`. -/
noncomputable def bt (N : ℝ) (n : ℕ) : ℝ :=
  √((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) - N) / (N * (N + 1)) * (N / (N + 1)) ^ n

lemma bt_tendsto (hN : 0 < N) : Tendsto (bt N) atTop (𝓝 0) := by
  have h2 := pow_poly_tendsto hN 2
  have h1 := pow_poly_tendsto hN 1
  have h := (h2.add (h1.const_mul N)).const_mul (1 / (N * (N + 1)))
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero_norm (fun n => ?_) h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : √((n : ℝ) * ((n : ℝ) - 1)) ≤ n := by
    rw [Real.sqrt_le_left hn]; nlinarith
  have h4 : |(n : ℝ) - N| ≤ n + N := abs_le.2 ⟨by linarith, by linarith⟩
  unfold bt
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by positivity : 0 < N * (N + 1)), abs_of_pos (by positivity : 0 < (N / (N + 1)) ^ n)]
  calc _ ≤ (n : ℝ) * (n + N) / (N * (N + 1)) * (N / (N + 1)) ^ n := by gcongr
    _ = _ := by ring

/-- An upper-bidiagonal system with step two, diagonal bounded below and off-diagonal vanishing at infinity, has
no bounded non-zero null vector. -/
lemma bidiag_kernel {a d e : ℕ → ℝ} {B c0 : ℝ} (hc : 0 < c0) (hd : ∀ n, c0 ≤ d n) (he : Tendsto e atTop (𝓝 0))
    (hB : ∀ n, |a n| ≤ B) (h : ∀ n, d n * a n + e (n + 2) * a (n + 2) = 0) : ∀ n, a n = 0 := by
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.1 he) (c0 / 2) (by positivity)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have step : ∀ n, n0 ≤ n → |a n| ≤ 1 / 2 * |a (n + 2)| := by
    intro n hn
    have h1 := hn0 (n + 2) (by omega)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : d n * a n = -(e (n + 2) * a (n + 2)) := by linarith [h n]
    have h3 : d n * |a n| = |e (n + 2)| * |a (n + 2)| := by
      rw [← abs_mul, ← abs_neg (e (n + 2) * a (n + 2)), ← h2, abs_mul, abs_of_pos (hc.trans_le (hd n))]
    have h4 : c0 * |a n| ≤ d n * |a n| := mul_le_mul_of_nonneg_right (hd n) (abs_nonneg _)
    have h5 : |e (n + 2)| * |a (n + 2)| ≤ c0 / 2 * |a (n + 2)| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
    have h6 : c0 * |a n| ≤ c0 * (1 / 2 * |a (n + 2)|) := by linarith
    exact le_of_mul_le_mul_left h6 hc
  have iter : ∀ k n, n0 ≤ n → |a n| ≤ (1 / 2) ^ k * B := by
    intro k; induction k with
    | zero => intro n _; simpa using hB n
    | succ k ih =>
      intro n hn
      have := ih (n + 2) (by omega)
      calc _ ≤ 1 / 2 * |a (n + 2)| := step n hn
        _ ≤ 1 / 2 * ((1 / 2) ^ k * B) := by gcongr
        _ = _ := by ring
  have tail : ∀ n, n0 ≤ n → a n = 0 := by
    intro n hn
    have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * B) atTop (𝓝 (0 * B)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const B
    rw [zero_mul] at ht
    exact abs_nonpos_iff.1 (ge_of_tendsto' ht fun k => iter k n hn)
  have down : ∀ j n, n0 ≤ n + 2 * j → a n = 0 := by
    intro j; induction j with
    | zero => intro n hn; exact tail n (by omega)
    | succ j ih =>
      intro n hn
      have h1 := h n
      rw [ih (n + 2) (by omega), mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hc.trans_le (hd n)).ne'
  exact fun n => down n0 n (by omega)

/-- **Trivial kernel, `L²(γ)` coefficient form.** If `Σ n! c_n² < ∞` (that is, `Σ c_n He_n ∈ L²(γ)`) and the
bidiagonal null equations `d_n c_n + b_{n+2} c_{n+2} = 0` hold, then `c = 0`. -/
theorem linearized_kernel (hN : 0 < N) {c : ℕ → ℝ} (hc : Summable fun n => (n.factorial : ℝ) * c n ^ 2)
    (h : ∀ n, dn N n * c n + bn N (n + 2) * c (n + 2) = 0) : ∀ n, c n = 0 := by
  have hf : ∀ n : ℕ, (0 : ℝ) < n.factorial := fun n => by exact_mod_cast n.factorial_pos
  have key := bidiag_kernel (a := fun n => √(n.factorial : ℝ) * c n) (d := dn N) (e := bt N)
    (B := √(∑' n, (n.factorial : ℝ) * c n ^ 2)) (by positivity : 0 < 1 / (N + 1)) (dn_gap hN) (bt_tendsto hN)
    (fun n => ?_) (fun n => ?_)
  · intro n
    exact (mul_eq_zero.1 (key n)).resolve_left (Real.sqrt_pos.2 (hf n)).ne'
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, mul_pow, Real.sq_sqrt (hf n).le]
    exact hc.le_tsum n (fun m _ => mul_nonneg (hf m).le (sq_nonneg _))
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : √((n + 2).factorial : ℝ) = √(((n : ℝ) + 2) * ((n : ℝ) + 1)) * √(n.factorial : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have e2 : bt N (n + 2) * √((n + 2).factorial : ℝ) = √(n.factorial : ℝ) * bn N (n + 2) := by
      rw [e1]; unfold bt bn
      have h3 : ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) = ((n : ℝ) + 2) * ((n : ℝ) + 1) := by push_cast; ring
      have h4 : √(((n : ℝ) + 2) * ((n : ℝ) + 1)) * √(((n : ℝ) + 2) * ((n : ℝ) + 1)) = ((n : ℝ) + 2) * ((n : ℝ) + 1) :=
        Real.mul_self_sqrt (by positivity)
      rw [h3]
      linear_combination (((n + 2 : ℕ) : ℝ) - N) / (N * (N + 1)) * (N / (N + 1)) ^ (n + 2) * √(n.factorial : ℝ) * h4
    linear_combination √(n.factorial : ℝ) * h n + c (n + 2) * e2

/-! ## 5. `I + 𝓛` is a bijection of the polynomials -/

lemma He_degree (n : ℕ) : (He n).degree = n := by
  unfold He
  rw [degree_map_eq_of_injective (RingHom.injective_int _), degree_hermite]

/-- The Hermite sequence as a graded sequence. -/
noncomputable def HeSeq : Polynomial.Sequence ℝ := ⟨He, He_degree⟩

/-- The Hermite basis of `ℝ[X]`. -/
noncomputable def HeB : Module.Basis ℕ ℝ ℝ[X] :=
  Module.Basis.mk (v := He) HeSeq.linearIndependent (by
    have := HeSeq.span fun i => isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 (HeSeq.ne_zero i))
    exact this.ge)

lemma HeB_apply (n : ℕ) : HeB n = He n := Module.Basis.mk_apply _ _ _

/-- `I + 𝓛` on polynomials, defined by its values on the Hermite basis. -/
noncomputable def Apoly (N : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  HeB.constr ℝ fun n => C (dn N n) * He n + C (bn N n) * He (n - 2)

lemma Apoly_He (N : ℝ) (n : ℕ) : Apoly N (He n) = C (dn N n) * He n + C (bn N n) * He (n - 2) := by
  rw [← HeB_apply n, Apoly, Module.Basis.constr_basis, HeB_apply]

lemma p1_integrable (N : ℝ) (P : ℝ[X]) (y m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (x - lam0 N * y) * (y - √N * x) * P.eval x) (gaussianReal m v) :=
  (poly_integrable ((X - C (lam0 N * y)) * (C y - C (√N) * X) * P) m v).congr (ae_of_all _ fun u => by simp)

lemma p1_add (N : ℝ) (P Q : ℝ[X]) (y : ℝ) :
    p1 N (fun x => (P + Q).eval x) y = p1 N (fun x => P.eval x) y + p1 N (fun x => Q.eval x) y := by
  unfold p1
  rw [← mul_add, ← integral_add (p1_integrable N P y _ _) (p1_integrable N Q y _ _)]
  congr 2; funext x; simp only [eval_add]; ring

lemma p1_smul (N a : ℝ) (P : ℝ[X]) (y : ℝ) :
    p1 N (fun x => (a • P).eval x) y = a * p1 N (fun x => P.eval x) y := by
  unfold p1
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext x; simp only [eval_smul, smul_eq_mul]; ring

/-- The formula for `Apoly` really is `h + 𝓛 h`, for every polynomial `h`. -/
theorem Apoly_eval (hN : 0 < N) (P : ℝ[X]) (s : ℝ) :
    (Apoly N P).eval s = P.eval s + Lop N (fun x => P.eval x) s := by
  have main : (∃ R : ℝ[X], ∀ y, p1 N (fun x => P.eval x) y = R.eval y) ∧
      ∀ s, (Apoly N P).eval s = P.eval s + Lop N (fun x => P.eval x) s := by
    have hP : P ∈ Submodule.span ℝ (Set.range He) := by
      have h1 : Submodule.span ℝ (Set.range He) = ⊤ :=
        HeSeq.span fun i => isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 (HeSeq.ne_zero i))
      rw [h1]; trivial
    have iL : ∀ (R : ℝ[X]) (s : ℝ), Integrable (fun u => (1 + s * u / √N) * R.eval (√N * s + u)) gam := by
      intro R s
      exact (poly_integrable ((1 + C (s / √N) * X) * R.comp (C (√N * s) + X)) 0 1).congr
        (ae_of_all _ fun u => by simp only [eval_mul, eval_add, eval_one, eval_C, eval_X, eval_comp]; ring)
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨ρ, τ, hρ, hτ, h1, h2, h3, h4, h5⟩ := rho_tau hN
      refine ⟨⟨C ((n * τ ^ 2 - ρ ^ 2) * ρ ^ n) * (He n).comp (C τ * X), fun y => ?_⟩, fun s => ?_⟩
      · rw [p1_He hτ h1 h2 h3 h4]; simp
      · rw [Lop_He hN, Apoly_He]; simp
    | zero =>
      have : ∀ y, p1 N (fun x => (0 : ℝ[X]).eval x) y = 0 := fun y => by unfold p1; simp
      exact ⟨⟨0, fun y => by rw [this]; simp⟩, fun s => by unfold Lop; simp_rw [this]; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨R1, h1⟩, g1⟩ := hx
      obtain ⟨⟨R2, h2⟩, g2⟩ := hy
      refine ⟨⟨R1 + R2, fun t => by rw [p1_add, h1, h2, eval_add]⟩, fun s => ?_⟩
      rw [map_add, eval_add, g1, g2, eval_add]
      unfold Lop
      simp_rw [p1_add, h1, h2, mul_add]
      rw [integral_add (iL R1 s) (iL R2 s)]; ring
    | smul a x _ hx =>
      obtain ⟨⟨R1, h1⟩, g1⟩ := hx
      refine ⟨⟨a • R1, fun t => by rw [p1_smul, h1, eval_smul, smul_eq_mul]⟩, fun s => ?_⟩
      rw [map_smul, eval_smul, g1, eval_smul]
      unfold Lop
      simp_rw [p1_smul, h1]
      have e : ∀ u : ℝ, (1 + s * u / √N) * (a * R1.eval (√N * s + u)) = a * ((1 + s * u / √N) * R1.eval (√N * s + u)) :=
        fun u => by ring
      simp_rw [e]
      rw [integral_const_mul]; simp; ring
  exact main.2 s

/-- **The linearized equilibrium equation has exactly one polynomial solution** for every polynomial right-hand side:
`h + 𝓛 h = g`. In particular the only null solution is `h = 0`. -/
theorem linearized_bijective (hN : 0 < N) (g : ℝ[X]) :
    ∃! f : ℝ[X], ∀ s, f.eval s + Lop N (fun x => f.eval x) s = g.eval s := by
  have hiff : ∀ f : ℝ[X], (∀ s, f.eval s + Lop N (fun x => f.eval x) s = g.eval s) ↔ Apoly N f = g := by
    intro f
    simp_rw [← Apoly_eval hN]
    exact ⟨fun h => Polynomial.funext h, fun h s => by rw [h]⟩
  have hdpos : ∀ n, 0 < dn N n := fun n => lt_of_lt_of_le (by positivity) (dn_gap hN n)
  have hsurj : Function.Surjective (Apoly N) := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← (HeSeq.span fun i => isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 (HeSeq.ne_zero i))), Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    change He n ∈ LinearMap.range (Apoly N)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : He n = Apoly N (C (1 / dn N n) * He n) - C (bn N n / dn N n) * He (n - 2) := by
        rw [← smul_eq_C_mul, map_smul, Apoly_He, smul_eq_C_mul, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
          one_div_mul_cancel (hdpos n).ne', C_1, one_mul, one_div_mul_eq_div]
        ring
      by_cases hn : n < 2
      · have hb : bn N n = 0 := by
          unfold bn; interval_cases n <;> simp
        rw [h1, hb]; simp
      · rw [h1]
        refine Submodule.sub_mem _ ⟨_, rfl⟩ ?_
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (ih (n - 2) (by omega))
  have hinj : Function.Injective (Apoly N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hcoord : ∀ k, HeB.repr (Apoly N f) k = dn N k * HeB.repr f k + bn N (k + 2) * HeB.repr f (k + 2) := by
      intro k
      have : ∀ f : ℝ[X], ((HeB.coord k).comp (Apoly N)) f
          = (dn N k • HeB.coord k + bn N (k + 2) • HeB.coord (k + 2)) f := by
        intro f
        congr 1
        refine HeB.ext fun n => ?_
        have hr : ∀ i j : ℕ, HeB.repr (He i) j = if i = j then 1 else 0 := fun i j => by
          rw [← HeB_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [LinearMap.comp_apply, HeB_apply, Apoly_He, Module.Basis.coord_apply, LinearMap.add_apply,
          LinearMap.smul_apply, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, hr]
        by_cases h1 : n = k
        · subst h1
          by_cases h2 : n < 2
          · have hb : bn N n = 0 := by unfold bn; interval_cases n <;> simp
            simp [hb]
          · simp [show n - 2 ≠ n by omega]
        · by_cases h2 : n = k + 2
          · subst h2; simp
          · by_cases h3 : n < 2
            · have hb : bn N n = 0 := by unfold bn; interval_cases n <;> simp
              simp [hb, h1, h2]
            · simp [h1, h2, show n - 2 ≠ k by omega]
      exact this f
    have hz := linearized_kernel hN (c := fun n => HeB.repr f n)
      (summable_of_hasFiniteSupport ((HeB.repr f).hasFiniteSupport.subset fun n hn => by
        simp only [Function.mem_support] at hn ⊢
        intro h0; exact hn (by rw [h0]; simp)))
      (fun n => by have := hcoord n; rw [hf] at this; simpa using this.symm)
    apply HeB.repr.injective
    rw [map_zero]; ext n; exact hz n
  obtain ⟨f, hf⟩ := hsurj g
  exact ⟨f, (hiff f).2 hf, fun f' hf' => hinj (((hiff f').1 hf').trans hf.symm)⟩
end

end Spectrum

/-! ## 6. The linear equilibrium at zero fee -/

/-- Expected payoff at value `v` of a desk that trades `t` when the other `N-1` desks trade `β v` and the price is
`λ y`. -/
noncomputable def pay (N lam β v t : ℝ) : ℝ := ∫ u, t * (v - lam * (t + (N - 1) * (β * v) + u)) ∂gam

lemma pay_eq (N lam β v t : ℝ) : pay N lam β v t = t * (v - lam * (t + (N - 1) * (β * v))) := by
  have hid : ∫ u : ℝ, u ∂gam = 0 := integral_id_gaussianReal
  have hi : Integrable (fun u : ℝ => u) gam := (poly_integrable Polynomial.X 0 1).congr (ae_of_all _ fun u => by simp)
  unfold pay
  have e : ∀ u : ℝ, t * (v - lam * (t + (N - 1) * (β * v) + u))
      = t * (v - lam * (t + (N - 1) * (β * v))) - t * lam * u := fun u => by ring
  simp_rw [e]
  have h0 : ∫ u : ℝ, t * lam * u ∂gam = 0 := by rw [integral_const_mul, hid, mul_zero]
  rw [integral_sub (integrable_const _) (hi.const_mul _), h0]; simp

/-- A symmetric linear equilibrium at zero fee: the price `λ y` is the regression (= Bayes, `linear_pricing`) price for
`y = N β v + u`, and `β v` is a best response, among all real orders, at every `v`. -/
def IsLinEq (N lam β : ℝ) : Prop :=
  lam = N * β / ((N * β) ^ 2 + 1) ∧ ∀ v t, pay N lam β v t ≤ pay N lam β v (β * v)

/-- **Bayes pricing** for any linear symmetric strategy: `E[v | y] = Nβ/((Nβ)²+1) y`. -/
theorem linear_pricing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v u : Ω → ℝ}
    (hvm : Measurable v) (hum : Measurable u) (hv : HasGaussianLaw v P) (hu : HasGaussianLaw u P)
    (hind : IndepFun v u P) (hv0 : ∫ ω, v ω ∂P = 0) (hu0 : ∫ ω, u ω ∂P = 0) (hv1 : variance v P = 1)
    (hu1 : variance u P = 1) (N β : ℝ) :
    P[v | MeasurableSpace.comap (fun ω => N * β * v ω + u ω) inferInstance]
      =ᵐ[P] fun ω => N * β / ((N * β) ^ 2 + 1) * (N * β * v ω + u ω) := by
  have h := V77Kyle.kyle_bayes hvm hum hv hu hind hv0 hu0 (N * β) (by rw [hv1, hu1]; positivity)
  rw [hv1, hu1] at h
  simpa using h

/-- **Existence and uniqueness within linear strategies**, for every `N ≥ 1`: the only symmetric linear equilibrium is
`x₀(v) = v/√N`, `p₀(y) = λ₀ y`, `λ₀ = √N/(N+1)`. No sign restriction on `λ` or `β` is assumed. -/
theorem linear_equilibrium_iff {N : ℝ} (hN : 1 ≤ N) (lam β : ℝ) :
    IsLinEq N lam β ↔ lam = lam0 N ∧ β = 1 / √N := by
  have hN0 : 0 < N := by linarith
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsp : 0 < √N := Real.sqrt_pos.2 hN0
  unfold IsLinEq
  simp_rw [pay_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : 0 < (N * β) ^ 2 + 1 := by positivity
    rw [eq_div_iff hpos.ne'] at h1
    set g := 1 - lam * ((N + 1) * β) with hg
    have key : ∀ e : ℝ, e * g ≤ lam * e ^ 2 := by
      intro e; have := h2 1 (β + e); rw [hg]; nlinarith
    have hg0 : g = 0 := by
      have h3 := key (g / (|lam| + 1))
      have h4 : 0 < |lam| + 1 := by positivity
      have h5 : g / (|lam| + 1) * g = g ^ 2 / (|lam| + 1) := by ring
      have h6 : lam * (g / (|lam| + 1)) ^ 2 = lam * g ^ 2 / (|lam| + 1) ^ 2 := by rw [div_pow]; ring
      rw [h5, h6, div_le_div_iff₀ h4 (by positivity)] at h3
      have h7 : g ^ 2 * (|lam| + 1) ≤ lam * g ^ 2 :=
        le_of_mul_le_mul_right (by nlinarith) h4
      have h8 : lam * g ^ 2 ≤ |lam| * g ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg g))
    have hl0 : 0 ≤ lam := by have := key 1; rw [hg0] at this; linarith
    have hlb : lam * ((N + 1) * β) = 1 := by linarith
    have hb2 : N * β ^ 2 = 1 := by linear_combination -((N + 1) * β) * h1 + ((N * β) ^ 2 + 1) * hlb
    have hb0 : 0 < β := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg hl0 (mul_nonneg (by linarith : (0 : ℝ) ≤ N + 1) (neg_nonneg.2 hc))]
    have hb : β = 1 / √N := by
      rw [eq_div_iff hsp.ne']
      have : (β * √N) ^ 2 = 1 := by rw [mul_pow, hsq]; linarith
      exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 this
    refine ⟨?_, hb⟩
    rw [hb] at hlb
    unfold lam0
    rw [eq_div_iff (by linarith)]
    field_simp at hlb; linarith
  · rintro ⟨rfl, rfl⟩
    unfold lam0
    have h3 : N + 1 ≠ 0 := by linarith
    refine ⟨?_, fun v t => ?_⟩
    · have : (N * (1 / √N)) ^ 2 = N := by rw [mul_pow, div_pow, hsq]; field_simp
      rw [this]; field_simp; linarith
    · have : 1 / √N * v * (v - √N / (N + 1) * (1 / √N * v + (N - 1) * (1 / √N * v)))
          - t * (v - √N / (N + 1) * (t + (N - 1) * (1 / √N * v))) = √N / (N + 1) * (t - v / √N) ^ 2 := by
        field_simp
        ring
      have h4 : 0 ≤ √N / (N + 1) * (t - v / √N) ^ 2 := by positivity
      linarith

/-- `F_{Q₀}(X) = p̄₀(X) + X p̄₀'(X)/N = X/√N`, so `Q₀(v) = √N v` solves the first-order condition at `z = 0`. -/
theorem foc_linear {N : ℝ} (hN : 0 < N) :
    (∀ X, ∫ u, lam0 N * (X + u) ∂gam = lam0 N * X) ∧
    (∀ X, lam0 N * X + 1 / N * X * lam0 N = X / √N) ∧
    ∀ v, lam0 N * (√N * v) + 1 / N * (√N * v) * lam0 N = v := by
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hsp : 0 < √N := Real.sqrt_pos.2 hN
  have h3 : N + 1 ≠ 0 := by linarith
  have hid : ∫ u : ℝ, u ∂gam = 0 := integral_id_gaussianReal
  have hi : Integrable (fun u : ℝ => u) gam := (poly_integrable Polynomial.X 0 1).congr (ae_of_all _ fun u => by simp)
  have h2 : ∀ X, lam0 N * X + 1 / N * X * lam0 N = X / √N := by
    intro X; unfold lam0; field_simp; linear_combination X * hsq
  refine ⟨fun X => ?_, h2, fun v => by rw [h2]; field_simp⟩
  rw [integral_const_mul, integral_add (integrable_const _) hi, hid]; simp

/-! ## 7. The aggregate potential and domination -/

/-- `Φ(v,q) = q v - z|q| - q p̄(q)/N - (N-1)/N ∫₀^q p̄`. -/
noncomputable def Phi (N z : ℝ) (pb : ℝ → ℝ) (v q : ℝ) : ℝ :=
  q * v - z * |q| - 1 / N * q * pb q - (N - 1) / N * ∫ t in (0 : ℝ)..q, pb t

/-- With the linear price the potential is an exact square, maximized only at `Q₀(v) = √N v`. -/
theorem potential_linear {N : ℝ} (hN : 0 < N) (v q : ℝ) :
    Phi N 0 (fun X => lam0 N * X) v q = √N / 2 * v ^ 2 - (q - √N * v) ^ 2 / (2 * √N) := by
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hsp : 0 < √N := Real.sqrt_pos.2 hN
  have h3 : N + 1 ≠ 0 := by linarith
  unfold Phi lam0
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp
  linear_combination (-(q ^ 2 * (N + 1))) * hsq

lemma mono_int_le {pb : ℝ → ℝ} (h : Monotone pb) (a b : ℝ) : ∫ t in a..b, pb t ≤ (b - a) * pb b := by
  have hc : ∫ _ in a..b, pb b = (b - a) * pb b := by simp
  rw [← hc]
  rcases le_total a b with hab | hab
  · exact intervalIntegral.integral_mono_on hab h.intervalIntegrable intervalIntegrable_const fun x hx => h hx.2
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm b a]
    exact neg_le_neg (intervalIntegral.integral_mono_on hab intervalIntegrable_const h.intervalIntegrable
      fun x hx => h hx.1)

/-- **Domination lemma, any fee `z ≥ 0`.** If `N x` maximizes the aggregate potential at `v`, with `x ≥ 0` and `p̄`
nondecreasing, then `x` is a best response of one desk against `(N-1) x` among all real orders. Only monotonicity
of `p̄` is used: no derivative, no concavity, and no positivity of `z`. -/
theorem domination {N z v x : ℝ} (hN : 1 ≤ N) (hz : 0 ≤ z) (hx : 0 ≤ x) {pb : ℝ → ℝ} (hp : Monotone pb)
    (hmax : ∀ q, Phi N z pb v q ≤ Phi N z pb v (N * x)) (t : ℝ) :
    t * (v - pb (t + (N - 1) * x)) - z * |t| ≤ x * (v - pb (N * x)) - z * |x| := by
  have hN0 : 0 < N := by linarith
  -- the comparison when `|·|` causes no loss
  have core : ∀ t, |t + (N - 1) * x| - |t| = |N * x| - |x| →
      t * (v - pb (t + (N - 1) * x)) - z * |t| ≤ x * (v - pb (N * x)) - z * |x| := by
    intro t ht
    have h1 := hmax (t + (N - 1) * x)
    have h2 := mono_int_le hp (N * x) (t + (N - 1) * x)
    have h3 : ∫ s in (0 : ℝ)..(t + (N - 1) * x), pb s
        = (∫ s in (0 : ℝ)..(N * x), pb s) + ∫ s in (N * x)..(t + (N - 1) * x), pb s :=
      (intervalIntegral.integral_add_adjacent_intervals hp.intervalIntegrable hp.intervalIntegrable).symm
    unfold Phi at h1
    rw [h3] at h1
    have h4 : 0 ≤ (N - 1) / N := div_nonneg (by linarith) hN0.le
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have e1 : 1 / N * (t + (N - 1) * x) * pb (t + (N - 1) * x) + (N - 1) / N * ((t + (N - 1) * x - N * x) * pb (t + (N - 1) * x))
        = t * pb (t + (N - 1) * x) + (N - 1) / N * (x * pb (t + (N - 1) * x)) * 0 := by field_simp; ring
    have e2 : 1 / N * (N * x) * pb (N * x) = x * pb (N * x) := by field_simp
    have e3 : z * |t + (N - 1) * x| - z * |t| = z * |N * x| - z * |x| := by rw [← mul_sub, ht, mul_sub]
    nlinarith
  have hNx : |N * x| = N * x := abs_of_nonneg (by positivity)
  rcases le_or_gt 0 t with ht | ht
  · refine core t ?_
    rw [hNx, abs_of_nonneg hx, abs_of_nonneg ht, abs_of_nonneg (add_nonneg ht (mul_nonneg (by linarith) hx))]; ring
  · rcases hx.eq_or_lt with h0 | h0
    · refine core t ?_; rw [← h0]; simp
    · -- deviation to zero shows `v - p̄(Nx) ≥ z ≥ 0`
      have h1 := core 0 (by rw [hNx, abs_of_nonneg hx, zero_add, abs_of_nonneg (mul_nonneg (by linarith) hx)]; simp; ring)
      rw [abs_of_nonneg hx] at h1 ⊢
      simp only [zero_mul, abs_zero, mul_zero, sub_zero] at h1
      have h2 : 0 ≤ v - pb (N * x) := by
        by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg h0 hc, mul_nonneg hz h0.le]
      have h3 : pb (t + (N - 1) * x) ≤ pb (N * x) := hp (by linarith)
      have h4 : t * (v - pb (t + (N - 1) * x)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.le (by linarith)
      have h5 : 0 ≤ z * |t| := by positivity
      linarith

/-! ## 8. From the a priori estimate to isolation -/

/-- Absorption step of `lem:ky_apriori`: if `T h = g - K(h)`, `‖f‖ ≤ M ‖T f‖`, `‖K(h)‖ ≤ δ‖h‖ + ε` and `M δ ≤ 1/2`, then
`‖h‖ ≤ 2 M (‖g‖ + ε)`. -/
theorem apriori_absorb {E : Type*} [NormedAddCommGroup E] {T : E → E} {h g k : E} {M δ ε : ℝ} (hM : 0 ≤ M)
    (hT : ‖h‖ ≤ M * ‖T h‖) (heq : T h = g - k) (hk : ‖k‖ ≤ δ * ‖h‖ + ε) (hδ : M * δ ≤ 1 / 2) :
    ‖h‖ ≤ 2 * M * (‖g‖ + ε) := by
  have h1 : ‖T h‖ ≤ ‖g‖ + (δ * ‖h‖ + ε) := by rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hM
  have h3 := mul_le_mul_of_nonneg_right hδ (norm_nonneg h)
  nlinarith

/-- Last step of `thm:kyle_iso` (i): if on every large core `|v| < R` the perturbation satisfies the a priori estimate
`|h(v)| ≤ K e^{-cR²} e^{αv²}`, then `h = 0` almost everywhere. -/
theorem isolation_of_apriori {h : ℝ → ℝ} {K c α R0 : ℝ} (hc : 0 < c) (μ : Measure ℝ)
    (hap : ∀ R, R0 ≤ R → ∀ᵐ v ∂μ, |v| < R → |h v| ≤ K * Real.exp (-c * R ^ 2) * Real.exp (α * v ^ 2)) :
    h =ᵐ[μ] 0 := by
  obtain ⟨n0, hn0⟩ := exists_nat_ge R0
  have h1 : ∀ᵐ v ∂μ, ∀ n : ℕ, |v| < ((n0 + n : ℕ) : ℝ) →
      |h v| ≤ K * Real.exp (-c * ((n0 + n : ℕ) : ℝ) ^ 2) * Real.exp (α * v ^ 2) := by
    rw [ae_all_iff]; intro n
    exact hap _ (hn0.trans (by exact_mod_cast Nat.le_add_right n0 n))
  filter_upwards [h1] with v hv
  have ht : Tendsto (fun n : ℕ => K * Real.exp (-c * ((n0 + n : ℕ) : ℝ) ^ 2) * Real.exp (α * v ^ 2)) atTop
      (𝓝 (K * 0 * Real.exp (α * v ^ 2))) := by
    refine (Tendsto.const_mul K ?_).mul_const _
    have h2 : Tendsto (fun n : ℕ => ((n0 + n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n0) tendsto_id)
    have h3 := ((tendsto_pow_atTop two_ne_zero).comp h2).const_mul_atTop hc
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).congr fun n => by simp
  rw [mul_zero, zero_mul] at ht
  refine abs_nonpos_iff.1 (ge_of_tendsto ht ?_)
  obtain ⟨n1, hn1⟩ := exists_nat_gt |v|
  filter_upwards [eventually_ge_atTop n1] with n hn
  exact hv n (hn1.trans_le (by exact_mod_cast hn.trans (Nat.le_add_left n n0)))

/-! ## 9. Covariances of monotone functions (energy bound, pair bounds) -/

/-- `Cov_μ(f,g)` as the symmetrized double integral `½ ∬ (f x - f y)(g x - g y)`. -/
noncomputable def cov2 (μ : Measure ℝ) (f g : ℝ → ℝ) : ℝ :=
  1 / 2 * ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ)

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma cov2_integrable {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : ℝ × ℝ => (f p.1 - f p.2) * (g p.1 - g p.2)) (μ.prod μ) := by
  have f1 : MemLp (fun p : ℝ × ℝ => f p.1) 2 (μ.prod μ) := hf.comp_fst μ
  have f2 : MemLp (fun p : ℝ × ℝ => f p.2) 2 (μ.prod μ) := hf.comp_snd μ
  have g1 : MemLp (fun p : ℝ × ℝ => g p.1) 2 (μ.prod μ) := hg.comp_fst μ
  have g2 : MemLp (fun p : ℝ × ℝ => g p.2) 2 (μ.prod μ) := hg.comp_snd μ
  exact (f1.sub f2).integrable_mul (g1.sub g2)

/-- The symmetrized form is the covariance. -/
theorem cov2_eq {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov2 μ f g = ∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have if' : Integrable f μ := hf.integrable (by norm_num)
  have ig' : Integrable g μ := hg.integrable (by norm_num)
  have ifg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have i1 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.1) (μ.prod μ) := ifg.comp_fst μ
  have i2 : Integrable (fun p : ℝ × ℝ => f p.2 * g p.2) (μ.prod μ) := ifg.comp_snd μ
  have i3 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (μ.prod μ) := if'.mul_prod ig'
  have i4 : Integrable (fun p : ℝ × ℝ => g p.1 * f p.2) (μ.prod μ) := ig'.mul_prod if'
  have e : ∀ p : ℝ × ℝ, (f p.1 - f p.2) * (g p.1 - g p.2)
      = (f p.1 * g p.1 + f p.2 * g p.2) - (f p.1 * g p.2 + g p.1 * f p.2) := fun p => by ring
  have i12 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.1 + f p.2 * g p.2) (μ.prod μ) := i1.add i2
  have i34 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2 + g p.1 * f p.2) (μ.prod μ) := i3.add i4
  have e1 : ∫ p : ℝ × ℝ, f p.1 * g p.1 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_fun_fst (fun x => f x * g x)]; simp
  have e2 : ∫ p : ℝ × ℝ, f p.2 * g p.2 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_fun_snd (fun x => f x * g x)]; simp
  unfold cov2
  simp_rw [e]
  rw [integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4, e1, e2,
    integral_prod_mul f g, integral_prod_mul g f]
  ring

/-- **Core of the energy bound** (`lem:ky_energy`): truncating by a nondecreasing 1-Lipschitz `k` can only lower the
conditional covariance with `V`. -/
theorem cov_truncation_le {Q k : ℝ → ℝ} (hQ : Monotone Q) (hk : ∀ a b, a ≤ b → k b - k a ≤ b - a)
    (h2 : MemLp Q 2 μ) (hk2 : MemLp (fun x => k (Q x)) 2 μ) (hid : MemLp (fun x : ℝ => x) 2 μ) :
    cov2 μ (fun x => k (Q x)) (fun x => x) ≤ cov2 μ Q (fun x => x) := by
  unfold cov2
  refine mul_le_mul_of_nonneg_left (integral_mono (cov2_integrable hk2 hid) (cov2_integrable h2 hid) fun p => ?_)
    (by norm_num)
  simp only
  rcases le_total p.1 p.2 with h | h
  · have := hk _ _ (hQ h); nlinarith
  · have := hk _ _ (hQ h); nlinarith

/-- **Pair bound.** If `x - y ≥ g₁ > 0` and `Q x - Q y ≥ g₂ ≥ 0` for `x ∈ B`, `y ∈ A`, then
`μ(A) μ(B) g₁ g₂ ≤ Cov(V,Q)`. This is the inequality used for two and for three neighbouring cells. -/
theorem pair_bound {Q : ℝ → ℝ} (hQ : Monotone Q) (h2 : MemLp Q 2 μ) (hid : MemLp (fun x : ℝ => x) 2 μ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {g₁ g₂ : ℝ} (hg1 : 0 < g₁) (hg2 : 0 ≤ g₂)
    (h : ∀ x ∈ B, ∀ y ∈ A, g₁ ≤ x - y ∧ g₂ ≤ Q x - Q y) :
    μ.real A * μ.real B * (g₁ * g₂) ≤ cov2 μ (fun x => x) Q := by
  have hint := cov2_integrable hid h2
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
    intro p
    rcases le_total p.1 p.2 with h | h
    · have := hQ h; nlinarith
    · have := hQ h; nlinarith
  have m1 : MeasurableSet (B ×ˢ A) := hB.prod hA
  have m2 : MeasurableSet (A ×ˢ B) := hA.prod hB
  have key : ∀ p : ℝ × ℝ, (B ×ˢ A).indicator (fun _ => g₁ * g₂) p + (A ×ˢ B).indicator (fun _ => g₁ * g₂) p
      ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
    intro p
    by_cases c1 : p ∈ B ×ˢ A <;> by_cases c2 : p ∈ A ×ˢ B
    · have := (h p.1 c1.1 p.1 c2.1).1; linarith
    · rw [indicator_of_mem c1, indicator_of_notMem c2, add_zero]
      obtain ⟨a, b⟩ := h _ c1.1 _ c1.2
      exact mul_le_mul a b hg2 (by linarith)
    · rw [indicator_of_notMem c1, indicator_of_mem c2, zero_add]
      obtain ⟨a, b⟩ := h _ c2.2 _ c2.1
      have : (p.1 - p.2) * (Q p.1 - Q p.2) = (p.2 - p.1) * (Q p.2 - Q p.1) := by ring
      rw [this]; exact mul_le_mul a b hg2 (by linarith)
    · rw [indicator_of_notMem c1, indicator_of_notMem c2, add_zero]; exact hnn p
  have i1 : Integrable ((B ×ˢ A).indicator fun _ : ℝ × ℝ => g₁ * g₂) (μ.prod μ) := (integrable_const _).indicator m1
  have i2 : Integrable ((A ×ˢ B).indicator fun _ : ℝ × ℝ => g₁ * g₂) (μ.prod μ) := (integrable_const _).indicator m2
  have h3 := integral_mono (i1.add i2) hint key
  rw [integral_add' i1 i2, integral_indicator_const _ m1, integral_indicator_const _ m2,
    measureReal_prod_prod, measureReal_prod_prod] at h3
  simp only [smul_eq_mul] at h3
  unfold cov2; nlinarith

/-- **Tail pair bound.** If `Q` rises by at least one from `{v < a}` to `{v ≥ c}`, `a ≤ c`, then
`μ(V ≥ c) · E(a - V)₊ ≤ Cov(V,Q)`. -/
theorem psi_bound {Q : ℝ → ℝ} (hQ : Monotone Q) (h2 : MemLp Q 2 μ) (hid : MemLp (fun x : ℝ => x) 2 μ) {a c : ℝ}
    (hac : a ≤ c) (h : ∀ x y, c ≤ x → y < a → 1 ≤ Q x - Q y) :
    μ.real (Ici c) * ∫ y, max (a - y) 0 ∂μ ≤ cov2 μ (fun x => x) Q := by
  have hint := cov2_integrable hid h2
  have hi : Integrable (fun x : ℝ => x) μ := hid.integrable (by norm_num)
  have hpsi : Integrable (fun y : ℝ => max (a - y) 0) μ := ((integrable_const a).sub hi).pos_part
  have hI : Integrable ((Ici c).indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator measurableSet_Ici
  have e0 : ∫ x, (Ici c).indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real (Ici c) := by
    rw [integral_indicator_const _ measurableSet_Ici]; simp
  have a1 : Integrable (fun p : ℝ × ℝ => (Ici c).indicator (fun _ => (1 : ℝ)) p.1 * max (a - p.2) 0) (μ.prod μ) :=
    hI.mul_prod hpsi
  have a2 : Integrable (fun p : ℝ × ℝ => max (a - p.1) 0 * (Ici c).indicator (fun _ => (1 : ℝ)) p.2) (μ.prod μ) :=
    hpsi.mul_prod hI
  have half : ∀ x y : ℝ, (Ici c).indicator (fun _ => (1 : ℝ)) x * max (a - y) 0 ≤ max ((x - y) * (Q x - Q y)) 0 := by
    intro x y
    by_cases hx : x ∈ Ici c
    · rw [indicator_of_mem hx, one_mul]
      rcases lt_or_ge y a with hy | hy
      · have h3 := h x y hx hy
        have hx' : c ≤ x := hx
        rw [max_eq_left (by linarith)]
        refine le_max_of_le_left ?_
        nlinarith
      · rw [max_eq_right (by linarith)]; exact le_max_right _ _
    · rw [indicator_of_notMem hx, zero_mul]; exact le_max_right _ _
  have key : ∀ p : ℝ × ℝ, (Ici c).indicator (fun _ => (1 : ℝ)) p.1 * max (a - p.2) 0
      + max (a - p.1) 0 * (Ici c).indicator (fun _ => (1 : ℝ)) p.2 ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
    intro p
    have hnn : 0 ≤ (p.1 - p.2) * (Q p.1 - Q p.2) := by
      rcases le_total p.1 p.2 with h | h
      · have := hQ h; nlinarith
      · have := hQ h; nlinarith
    rcases le_or_gt c p.1 with hx | hx
    · have z1 : max (a - p.1) 0 = 0 := max_eq_right (by linarith)
      have := half p.1 p.2
      rw [z1, zero_mul, add_zero]; rwa [max_eq_left hnn] at this
    · have z1 : (Ici c).indicator (fun _ => (1 : ℝ)) p.1 = 0 := indicator_of_notMem (by simpa using hx) _
      have := half p.2 p.1
      rw [z1, zero_mul, zero_add, mul_comm]
      have e : (p.2 - p.1) * (Q p.2 - Q p.1) = (p.1 - p.2) * (Q p.1 - Q p.2) := by ring
      rwa [e, max_eq_left hnn] at this
  have h3 := integral_mono (a1.add a2) hint key
  rw [integral_add' a1 a2, integral_prod_mul ((Ici c).indicator fun _ => (1 : ℝ)) (fun y : ℝ => max (a - y) 0),
    integral_prod_mul (fun y : ℝ => max (a - y) 0) ((Ici c).indicator fun _ => (1 : ℝ)), e0] at h3
  unfold cov2; nlinarith

/-- `Cov((a-V)₊, Q) + Cov(V,Q) ≥ 0`, because `v + (a-v)₊ = max(v,a)` is nondecreasing (`p' + ψ' ≥ 0` in the paper). -/
theorem psi_slope {Q : ℝ → ℝ} (hQ : Monotone Q) (h2 : MemLp Q 2 μ) (hid : MemLp (fun x : ℝ => x) 2 μ) (a : ℝ) :
    0 ≤ cov2 μ (fun x => max (a - x) 0) Q + cov2 μ (fun x => x) Q := by
  have hpsi : MemLp (fun x : ℝ => max (a - x) 0) 2 μ := ((memLp_const a).sub hid).pos_part
  unfold cov2
  rw [← mul_add, ← integral_add (cov2_integrable hpsi h2) (cov2_integrable hid h2)]
  refine mul_nonneg (by norm_num) (integral_nonneg fun p => ?_)
  have e : ∀ x : ℝ, x + max (a - x) 0 = max x a := fun x => by
    rcases le_total a x with h | h
    · rw [max_eq_right (by linarith), max_eq_left h, add_zero]
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have e2 : (max (a - p.1) 0 - max (a - p.2) 0) * (Q p.1 - Q p.2) + (p.1 - p.2) * (Q p.1 - Q p.2)
      = (max p.1 a - max p.2 a) * (Q p.1 - Q p.2) := by rw [← e, ← e]; ring
  simp only [Pi.zero_apply]
  rw [e2]
  rcases le_total p.1 p.2 with h | h
  · have := hQ h; have := max_le_max_right a h; nlinarith
  · have := hQ h; have := max_le_max_right a h; nlinarith
end

/-! ## 10. The cell argument of `thm:kyle_bound` -/

/-- A cell is *good* when `h_i ≥ i^{-1/24} β_i` and `h_i ≥ i^{-2}`. -/
def Good (h β : ℕ → ℝ) (i : ℕ) : Prop := (i : ℝ) ^ (-(1 / 24) : ℝ) * β i ≤ h i ∧ (i : ℝ) ^ (-2 : ℝ) ≤ h i

/-- **Counting step.** Uniformly in the cells: if `Σ β_i ≤ C` and the good cells satisfy the energy inequality
`Σ κ i^{3/2} h_i² ≤ E`, then the cells of index `≥ m₀(C,κ,E)` have total length below one. -/
theorem cells_short {C κ E : ℝ} (hκ : 0 < κ) (hE : 0 ≤ E) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (I : Finset ℕ) (h β : ℕ → ℝ), (∀ i ∈ I, m₀ ≤ i) → (∀ i, 0 ≤ h i) → (∀ i, 0 ≤ β i) →
      ∑ i ∈ I, β i ≤ C → (∀ G ⊆ I, (∀ i ∈ G, Good h β i) → ∑ i ∈ G, κ * (i : ℝ) ^ (3 / 2 : ℝ) * h i ^ 2 ≤ E) →
      ∑ i ∈ I, h i < 1 := by
  have s1 : Summable fun i : ℕ => (i : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  have s2 : Summable fun i : ℕ => (i : ℝ) ^ (-(3 / 2) : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
  obtain ⟨t1, ht1⟩ := summable_iff_vanishing_norm.1 s1 (1 / 8) (by norm_num)
  have hEk : 0 < 1 / (8 * ((E + 1) / κ)) := by positivity
  obtain ⟨t2, ht2⟩ := summable_iff_vanishing_norm.1 s2 _ hEk
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 24) : ℝ) * C) atTop (𝓝 (0 * C)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp tendsto_natCast_atTop_atTop).mul_const C
  rw [zero_mul] at ht
  obtain ⟨n3, hn3⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨max (max (t1.sup id + 1) (t2.sup id + 1)) (max n3 1), by simp, ?_⟩
  intro I h β hI hh hβ hsum hgood
  set m := max (max (t1.sup id + 1) (t2.sup id + 1)) (max n3 1) with hm
  have hm1 : 1 ≤ m := by simp [hm]
  have hdis : ∀ t : Finset ℕ, t.sup id + 1 ≤ m → ∀ G ⊆ I, Disjoint G t := by
    intro t ht G hG
    rw [Finset.disjoint_left]
    intro i hi hit
    have h1 := hI i (hG hi)
    have h2 : i ≤ t.sup id := Finset.le_sup (f := id) hit
    omega
  classical
  set G := I.filter fun i => Good h β i with hGdef
  have hGI : G ⊆ I := Finset.filter_subset _ _
  have hpos : ∀ i ∈ I, (0 : ℝ) < i := fun i hi => by exact_mod_cast hm1.trans (hI i hi)
  have pt : ∀ i ∈ I, h i ≤ ((m : ℝ) ^ (-(1 / 24) : ℝ) * β i + (i : ℝ) ^ (-2 : ℝ))
      + (if Good h β i then κ / (4 * (E + 1)) * ((i : ℝ) ^ (3 / 2 : ℝ) * h i ^ 2)
        + (E + 1) / κ * (i : ℝ) ^ (-(3 / 2) : ℝ) else 0) := by
    intro i hi
    have hi0 := hpos i hi
    have b1 : 0 ≤ (m : ℝ) ^ (-(1 / 24) : ℝ) * β i := mul_nonneg (by positivity) (hβ i)
    have b2 : 0 ≤ (i : ℝ) ^ (-2 : ℝ) := by positivity
    by_cases hg : Good h β i
    · rw [ite_eq_left hg]
      have hp : (i : ℝ) ^ (3 / 2 : ℝ) * (i : ℝ) ^ (-(3 / 2) : ℝ) = 1 := by
        rw [← Real.rpow_add hi0]; norm_num
      set a := (i : ℝ) ^ (3 / 2 : ℝ)
      set b := (i : ℝ) ^ (-(3 / 2) : ℝ)
      have ha : 0 < a := by positivity
      have hE1 : 0 < E + 1 := by linarith
      have hid : κ / (4 * (E + 1)) * (a * h i ^ 2) + (E + 1) / κ * b - h i
          = κ / (4 * (E + 1)) * a * (h i - 2 * (E + 1) / κ * b) ^ 2 := by
        have hb : b = 1 / a := by field_simp; linarith
        rw [hb]; field_simp; ring
      have : 0 ≤ κ / (4 * (E + 1)) * a * (h i - 2 * (E + 1) / κ * b) ^ 2 := by positivity
      linarith
    · rw [ite_eq_right hg, add_zero]
      unfold Good at hg
      rw [not_and_or, not_le, not_le] at hg
      rcases hg with hg | hg
      · have : (i : ℝ) ^ (-(1 / 24) : ℝ) ≤ (m : ℝ) ^ (-(1 / 24) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm1) (by exact_mod_cast hI i hi) (by norm_num)
        have := mul_le_mul_of_nonneg_right this (hβ i); linarith
      · linarith
  have h1 := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have c1 : (m : ℝ) ^ (-(1 / 24) : ℝ) * ∑ i ∈ I, β i < 1 / 8 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_lt (hn3 m (by simp [hm]))
  have c2 : ∑ i ∈ I, (i : ℝ) ^ (-2 : ℝ) < 1 / 8 :=
    (le_abs_self _).trans_lt (ht1 I (hdis t1 (by simp [hm]) I subset_rfl))
  have c3 : ∑ i ∈ G, (i : ℝ) ^ (-(3 / 2) : ℝ) < 1 / (8 * ((E + 1) / κ)) :=
    (le_abs_self _).trans_lt (ht2 G (hdis t2 (by simp [hm]) G hGI))
  have c4 : ∑ i ∈ G, (i : ℝ) ^ (3 / 2 : ℝ) * h i ^ 2 ≤ E / κ := by
    have := hgood G hGI fun i hi => (Finset.mem_filter.1 hi).2
    rw [le_div_iff₀ hκ, Finset.sum_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) this
  have hE1 : 0 < E + 1 := by linarith
  have c5 : κ / (4 * (E + 1)) * ∑ i ∈ G, (i : ℝ) ^ (3 / 2 : ℝ) * h i ^ 2 ≤ 1 / 4 := by
    calc _ ≤ κ / (4 * (E + 1)) * (E / κ) := by gcongr
      _ = E / (4 * (E + 1)) := by field_simp
      _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have c6 : (E + 1) / κ * ∑ i ∈ G, (i : ℝ) ^ (-(3 / 2) : ℝ) < 1 / 8 := by
    calc _ < (E + 1) / κ * (1 / (8 * ((E + 1) / κ))) := by gcongr
      _ = _ := by field_simp
  linarith

/-- Length of the cell `{v ∈ [0,b] : i ≤ Q(v) < i+1}`. -/
noncomputable def cellLen (Q : ℝ → ℝ) (b : ℝ) (i : ℕ) : ℝ :=
  volume.real (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1))

/-- **"The claim suffices"**, for actual strategies. Fix `v₀ ≥ 0`, `b = v₀ + 1` constants `C, E` and an index `i₀`. There is `M₀`
`≥ i₀` such that `Q(v₀) < M₀` for every nondecreasing `Q`, every nonnegative slope function `s` (`= p̄'`) with
`∫₀ᵇ φ Q² s(Q) ≤ E`, and every `β ≥ 0` with `Σ β_i ≤ C`, provided the printed Claim holds: on every good cell
`i ≥ M₀`, `s(q) ≥ i^{-1/2} h_i` for `q ∈ [i,i+1)`. No condition is put on the jumps of `Q`. -/
theorem no_blowup_of_claim {v₀ C E : ℝ} (hv : 0 ≤ v₀) (hE : 0 ≤ E) (i₀ : ℕ) :
    ∃ M₀ : ℕ, i₀ ≤ M₀ ∧ ∀ (Q s : ℝ → ℝ) (β : ℕ → ℝ), Monotone Q → (∀ q, 0 ≤ s q) → (∀ i, 0 ≤ β i) →
      (∀ I : Finset ℕ, ∑ i ∈ I, β i ≤ C) →
      IntegrableOn (fun v => phi v * (Q v ^ 2 * s (Q v))) (Icc 0 (v₀ + 1)) →
      ∫ v in Icc 0 (v₀ + 1), phi v * (Q v ^ 2 * s (Q v)) ≤ E →
      (∀ i : ℕ, M₀ ≤ i → Good (cellLen Q (v₀ + 1)) β i →
        ∀ q ∈ Ico (i : ℝ) (i + 1), (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q (v₀ + 1) i ≤ s q) →
      Q v₀ < M₀ := by
  set b := v₀ + 1 with hb
  have hph : ∀ v, 0 < phi v := fun v => by unfold phi; positivity
  obtain ⟨m0, hm1', hm'⟩ := cells_short (C := C) (hph b) hE
  set m := max m0 i₀ with hmdef
  have hm1 : 1 ≤ m := hm1'.trans (le_max_left _ _)
  have hm := fun (I : Finset ℕ) (h β : ℕ → ℝ) (hI : ∀ i ∈ I, m ≤ i) =>
    hm' I h β fun i hi => (le_max_left _ _).trans (hI i hi)
  refine ⟨m, le_max_right _ _, fun Q s β hQ hs hβ hsum hint hen hclaim => ?_⟩
  by_contra hcon
  push Not at hcon
  have hmeas : ∀ i : ℕ, MeasurableSet (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1)) := fun i =>
    measurableSet_Icc.inter (hQ.measurable measurableSet_Ico)
  have hfin : ∀ i : ℕ, volume (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1)) ≠ ⊤ := fun i =>
    measure_ne_top_of_subset inter_subset_left (by simp)
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ => Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1)) := by
    intro i j hij
    refine Disjoint.mono inter_subset_right inter_subset_right (Disjoint.preimage Q ?_)
    rw [Set.disjoint_left]
    intro x hx hy
    have h1 : (i : ℝ) < j + 1 := hx.1.trans_lt hy.2
    have h2 : (j : ℝ) < i + 1 := hy.1.trans_lt hx.2
    have h3 : i < j + 1 := by exact_mod_cast h1
    have h4 : j < i + 1 := by exact_mod_cast h2
    omega
  set I := Finset.Icc m ⌊Q b⌋₊ with hI
  -- the cells with index at least `m` cover `(v₀, b]`
  have hcover : Ioc v₀ b ⊆ ⋃ i ∈ I, (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1)) := by
    intro v hv'
    have h1 : (m : ℝ) ≤ Q v := hcon.trans (hQ hv'.1.le)
    have h0 : 0 ≤ Q v := le_trans (Nat.cast_nonneg m) h1
    simp only [mem_iUnion]
    refine ⟨⌊Q v⌋₊, ?_, ⟨by linarith [hv'.1], hv'.2⟩, Nat.floor_le h0, Nat.lt_floor_add_one _⟩
    rw [hI, Finset.mem_Icc]
    exact ⟨Nat.le_floor h1, Nat.floor_le_floor (hQ hv'.2)⟩
  have hone : 1 ≤ ∑ i ∈ I, cellLen Q b i := by
    have h1 : volume.real (Ioc v₀ b) ≤ volume.real (⋃ i ∈ I, (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1))) :=
      measureReal_mono hcover (measure_ne_top_of_subset (iUnion₂_subset fun i _ => inter_subset_left)
        (by simp : volume (Icc 0 b) ≠ ⊤))
    have h2 : volume.real (Ioc v₀ b) = 1 := by rw [Real.volume_real_Ioc]; simp [hb]
    rw [h2] at h1
    exact h1.trans (measureReal_biUnion_finset_le _ _)
  refine absurd (hm I (cellLen Q b) β (fun i hi => (Finset.mem_Icc.1 hi).1) (fun i => measureReal_nonneg) hβ
    (hsum I) ?_) (not_lt.2 hone)
  -- energy inequality on good cells
  intro G hG hgood
  have hf0 : ∀ v, 0 ≤ phi v * (Q v ^ 2 * s (Q v)) := fun v =>
    mul_nonneg (hph v).le (mul_nonneg (sq_nonneg _) (hs _))
  have hsub : (⋃ i ∈ G, (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1))) ⊆ Icc 0 b :=
    iUnion₂_subset fun i _ => inter_subset_left
  have e1 : ∑ i ∈ G, ∫ v in Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1), phi v * (Q v ^ 2 * s (Q v))
      = ∫ v in ⋃ i ∈ G, (Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1)), phi v * (Q v ^ 2 * s (Q v)) :=
    (integral_biUnion_finset G (fun i _ => hmeas i) (fun i _ j _ hij => hdisj hij)
      (fun i _ => hint.mono_set inter_subset_left)).symm
  have e2 := setIntegral_mono_set hint (ae_of_all _ hf0) hsub.eventuallyLE
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((e1.trans_le e2).trans hen)
  have him : m ≤ i := (Finset.mem_Icc.1 (hG hi)).1
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hm1.trans him
  have hcl := hclaim i him (hgood i hi)
  have hlen : 0 ≤ cellLen Q b i := measureReal_nonneg
  have hpow : (i : ℝ) ^ (3 / 2 : ℝ) = (i : ℝ) ^ 2 * (i : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hi0]; norm_num
  calc phi b * (i : ℝ) ^ (3 / 2 : ℝ) * cellLen Q b i ^ 2
      = ∫ _ in Icc 0 b ∩ Q ⁻¹' Ico (i : ℝ) (i + 1),
          phi b * ((i : ℝ) ^ 2 * ((i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i)) := by
        rw [setIntegral_const, smul_eq_mul, hpow]; unfold cellLen; ring
    _ ≤ _ := by
        refine setIntegral_mono_on (integrableOn_const (hfin i)) (hint.mono_set inter_subset_left) (hmeas i) ?_
        intro v hv'
        have h1 : phi b ≤ phi v := by
          unfold phi
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have := pow_le_pow_left₀ hv'.1.1 hv'.1.2 2; linarith
        have h2 : (i : ℝ) ^ 2 ≤ Q v ^ 2 := pow_le_pow_left₀ hi0.le hv'.2.1 2
        have h3 := hcl (Q v) hv'.2
        have h4 : 0 ≤ (i : ℝ) ^ (-(1 / 2) : ℝ) * cellLen Q b i := by positivity
        exact mul_le_mul h1 (mul_le_mul h2 h3 h4 (sq_nonneg _)) (by positivity) (hph v).le

end V77KyleLocal

#print axioms V77KyleLocal.linear_pricing
#print axioms V77KyleLocal.linear_equilibrium_iff
#print axioms V77KyleLocal.foc_linear
#print axioms V77KyleLocal.potential_linear
#print axioms V77KyleLocal.domination
#print axioms V77KyleLocal.bayes_kernel
#print axioms V77KyleLocal.Lop_He
#print axioms V77KyleLocal.dn_lower
#print axioms V77KyleLocal.dn_gap
#print axioms V77KyleLocal.dn_gap_odd
#print axioms V77KyleLocal.dn_tendsto
#print axioms V77KyleLocal.linearized_kernel
#print axioms V77KyleLocal.Apoly_eval
#print axioms V77KyleLocal.linearized_bijective
#print axioms V77KyleLocal.apriori_absorb
#print axioms V77KyleLocal.isolation_of_apriori
#print axioms V77KyleLocal.cov2_eq
#print axioms V77KyleLocal.cov_truncation_le
#print axioms V77KyleLocal.pair_bound
#print axioms V77KyleLocal.psi_bound
#print axioms V77KyleLocal.psi_slope
#print axioms V77KyleLocal.cells_short
#print axioms V77KyleLocal.no_blowup_of_claim
