import Proofs.Formal.V77_KinkGroups
set_option linter.all false

/-!
# thm:conservation_law, the passive sample-size display eq:conservation_sample_barrier

The market is `x_t = a x_{t-1} + κ ψ(Q_t) + ε_t`, `Q_t = Σ_{m≥0} k_m x_{t-1-m}`, started from rest,
`ε_t` iid `N(0,σ²)`, with one deadband map `ψ` on POOLED flow.

* `conservation_sample_barrier`: for every `K ≥ 2` there is an explicit `C > 0`, depending only on
  `(K, r_c, W, r̄)`, such that every test on `n` prices with total error at most `½` between the
  Gauss and Radau markets needs
  `n ≥ C κ⁻² ‖h_x‖₂⁻² σ²_max θ⁻² e^{θ²/(2σ²_max)} (Δη)^{-(4K-2)}` when `θ ≥ σ_max √(2 ln 4)`.
* `pooled_barrier`: the non-asymptotic bound for any two nonnegative kernels.
* Pieces of S-thm:nonlinear_ar_kinked_rigorous used on the way, from rest: `flow_tail` (part (ii),
  the bound by `π̄(θ)`), `kl_pool` (part (iii), first display, every `θ ≥ 0`), `kernel_gap` (part
  (iii), the bound on `‖Δk‖₁`).
* `lip_mgf`, `tens`: the sharp Gaussian concentration inequality for functions with one Lipschitz
  constant per coordinate, which Mathlib lacks.  One-dimensional case by a covariance comparison and
  Gaussian integration by parts, then tensorization.

DIFFERENCES FROM PRINT.
* `Ω(·)` is an explicit constant: `C = (log(4/3)/4) ((1-r̄)/(2W))² (1-r_c)^{4K-2}`.
* The printed step "Pinsker: `n d_KL ≥ ½`" is replaced by `KL ≥ log(4/3)` (Le Cam and Jensen), which
  changes the constant only.
* The deadband map is any member of the printed class `𝒟_θ` (`Dead`); `dead_soft` puts the soft
  threshold in it.
* Kernels are nonnegative, which holds for the two markets of the corollary because their weights
  are positive.  S-thm:nonlinear_ar_kinked_rigorous also allows signed weights and the stationary
  start; those, and its parts (i) and (iv), are not proved here.
* `‖h_x‖₂`, `h_Q = k¹ * h_x` and `σ_max` are defined by the scalar recursion `hx`, equivalent to the
  printed `(M^j b)₀`; that matrix identity is not proved.
* The test is a measurable set of price records (no extra randomization).
-/

namespace V77Cons
open MeasureTheory ProbabilityTheory Finset V77Seq
open scoped ENNReal NNReal

/-! ## Sharp sub-Gaussian bound for a Lipschitz function of one Gaussian -/

/-- For `1`-Lipschitz `u`: `|e^{λu(y)} - e^{λu(x)}| ≤ ∫_x^y λ e^{λu}`, `x ≤ y`, `λ ≥ 0`. -/
lemma exp_diff {u : ℝ → ℝ} (hu : ∀ x y, |u x - u y| ≤ |x - y|) (huc : Continuous u) {l : ℝ}
    (hl : 0 ≤ l) {x y : ℝ} (hxy : x ≤ y) :
    |Real.exp (l * u y) - Real.exp (l * u x)| ≤ ∫ t in x..y, l * Real.exp (l * u t) := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume x y :=
    fun f hf => hf.intervalIntegrable _ _
  have hxy' := abs_le.1 (hu y x)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hxy'
  rw [abs_le]
  constructor
  · -- compare with the ray descending from `x`
    have h1 : ∫ t in x..y, l * Real.exp (l * (u x - (t - x))) =
        Real.exp (l * u x) - Real.exp (l * (u x - (y - x))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -Real.exp (l * (u x - (t - x)))) (fun t _ => ?_) (hint _ (by fun_prop))]
      · simp; ring
      · have h := (((((hasDerivAt_id' t).sub_const x).const_sub (u x)).const_mul l).exp).fun_neg
        refine h.congr_deriv ?_; ring
    have h2 : ∫ t in x..y, l * Real.exp (l * (u x - (t - x))) ≤
        ∫ t in x..y, l * Real.exp (l * u t) := by
      refine intervalIntegral.integral_mono_on hxy (hint _ (by fun_prop)) (hint _ (by fun_prop))
        fun t ht => ?_
      have := abs_le.1 (hu t x)
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at this
      gcongr; linarith
    have h3 : Real.exp (l * (u x - (y - x))) ≤ Real.exp (l * u y) := by gcongr; linarith
    linarith
  · have h1 : ∫ t in x..y, l * Real.exp (l * (u y - (y - t))) =
        Real.exp (l * u y) - Real.exp (l * (u y - (y - x))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.exp (l * (u y - (y - t)))) (fun t _ => ?_) (hint _ (by fun_prop))]
      · simp
      · have h := ((((hasDerivAt_id' t).const_sub y).const_sub (u y)).const_mul l).exp
        refine h.congr_deriv ?_; ring
    have h2 : ∫ t in x..y, l * Real.exp (l * (u y - (y - t))) ≤
        ∫ t in x..y, l * Real.exp (l * u t) := by
      refine intervalIntegral.integral_mono_on hxy (hint _ (by fun_prop)) (hint _ (by fun_prop))
        fun t ht => ?_
      have := abs_le.1 (hu y t)
      rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at this
      gcongr; linarith
    have h3 : Real.exp (l * (u y - (y - x))) ≤ Real.exp (l * u x) := by gcongr; linarith
    linarith

section one
variable {v : ℝ≥0}

lemma lip_growth {u : ℝ → ℝ} (hu : ∀ x y, |u x - u y| ≤ |x - y|) (l x : ℝ) :
    Real.exp (l * u x) ≤ Real.exp (|l| * |u 0|) * (Real.exp (|l| * x) + Real.exp (-|l| * x)) := by
  have h1 : l * u x ≤ |l| * |u 0| + |l| * |x| := by
    have h := hu x 0
    rw [sub_zero] at h
    have h2 : |u x| ≤ |u 0| + |x| := by
      have := abs_add_le (u x - u 0) (u 0); rw [sub_add_cancel] at this; linarith
    calc l * u x ≤ |l * u x| := le_abs_self _
      _ = |l| * |u x| := abs_mul _ _
      _ ≤ |l| * (|u 0| + |x|) := by gcongr
      _ = _ := by ring
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_nonneg (-|l| * x)]
  · rw [mul_neg, ← neg_mul]; linarith [Real.exp_nonneg (|l| * x)]

lemma lip_exp_int {u : ℝ → ℝ} (hu : ∀ x y, |u x - u y| ≤ |x - y|) (huc : Continuous u) (l : ℝ) :
    Integrable (fun x => Real.exp (l * u x)) (gaussianReal 0 v) := by
  refine Integrable.mono' (((integrable_exp_mul_gaussianReal |l|).add
    (integrable_exp_mul_gaussianReal (-|l|))).const_mul (Real.exp (|l| * |u 0|)))
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact lip_growth hu l x

/-- Gaussian integration by parts for `G(x) = ∫₀ˣ λ e^{λu}`. -/
lemma stein (hv : v ≠ 0) {g : ℝ → ℝ} (hgc : Continuous g) (hg : Integrable g (gaussianReal 0 v))
    (hxG : Integrable (fun x => x * ∫ t in (0:ℝ)..x, g t) (gaussianReal 0 v))
    (hG : Integrable (fun x => ∫ t in (0:ℝ)..x, g t) (gaussianReal 0 v)) :
    ∫ x, x * (∫ t in (0:ℝ)..x, g t) ∂(gaussianReal 0 v) = v * ∫ x, g x ∂(gaussianReal 0 v) := by
  have hv0 : (0 : ℝ) < v := by positivity
  set p := gaussianPDFReal 0 v
  have hp : ∀ x, HasDerivAt p (-(x / v) * p x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * v)) (-(x / v)) x := by
      have := ((((hasDerivAt_id' x).sub_const 0).fun_pow 2).fun_neg).div_const (2 * (v : ℝ))
      refine this.congr_deriv ?_
      push_cast; field_simp; simp
    have := (h1.exp).const_mul (√(2 * Real.pi * v))⁻¹
    refine this.congr_deriv ?_
    simp only [p, gaussianPDFReal]; ring
  have key : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 v) ↔ Integrable (fun x => p x * f x) := by
    intro f
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul]; rfl
  have int : ∀ f : ℝ → ℝ, ∫ x, f x ∂(gaussianReal 0 v) = ∫ x, p x * f x := fun f => by
    rw [integral_gaussianReal_eq_integral_smul hv]; rfl
  set G := fun x => ∫ t in (0:ℝ)..x, g t
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x => hgc.deriv_integral _ 0 x ▸
    (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := G) (v := p) (u' := g)
    (v' := fun x => -(x / v) * p x) (fun x _ => hGd x) (fun x _ => hp x)
    (by
      have := ((key _).1 hxG).const_mul (-(1 / (v : ℝ)))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      refine ((key _).1 hg).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      refine ((key _).1 hG).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
  rw [int, int]
  have e1 : ∫ x, G x * (-(x / v) * p x) = -(1 / (v : ℝ)) * ∫ x, p x * (x * G x) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x, g x * p x = ∫ x, p x * g x := by congr 1; funext x; ring
  rw [e1, e2] at h
  show ∫ x, p x * (x * G x) = _
  generalize ∫ x, p x * (x * G x) = Z at *
  generalize ∫ x, p x * g x = Y at *
  field_simp at h
  linarith

/-- **Sharp exponential moment**: for `1`-Lipschitz `u` with `E u = 0`, `E e^{λu} ≤ e^{vλ²/2}`,
`λ ≥ 0`. -/
lemma lip_mgf_nonneg {u : ℝ → ℝ} (hu : ∀ x y, |u x - u y| ≤ |x - y|) (h0 : ∫ x, u x ∂(gaussianReal 0 v) = 0)
    {l : ℝ} (hl : 0 ≤ l) : mgf u (gaussianReal 0 v) l ≤ Real.exp (v * l ^ 2 / 2) := by
  have huc : Continuous u := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at *; exact (hu y x).trans_lt hy
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var] at *
    rw [integral_dirac] at h0
    simp [mgf, h0]
  set γ := gaussianReal 0 v
  have hexp := fun l => lip_exp_int (v := v) hu huc l
  have hset : integrableExpSet u γ = Set.univ := Set.eq_univ_of_forall fun l => hexp l
  have hderiv : ∀ l, HasDerivAt (mgf u γ) (∫ x, u x * Real.exp (l * u x) ∂γ) l := fun l =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; trivial)
  have hpos : ∀ l, 0 < mgf u γ l := fun l => mgf_pos (hexp l)
  -- the differential inequality
  have key : ∀ l, 0 ≤ l → ∫ x, u x * Real.exp (l * u x) ∂γ ≤ v * l * mgf u γ l := by
    intro l hl
    set E := fun x => Real.exp (l * u x)
    set g := fun x => l * E x
    set G := fun x => ∫ t in (0:ℝ)..x, g t
    have hEc : Continuous E := by simp only [E]; fun_prop
    have hgc : Continuous g := by simp only [g]; fun_prop
    have hGc : Continuous G := intervalIntegral.continuous_primitive
      (fun a b => hgc.intervalIntegrable _ _) 0
    have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg hl (Real.exp_nonneg _)
    have hsub : ∀ x y, G y - G x = ∫ t in x..y, g t := fun x y =>
      intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
    -- growth of `G`
    set C := l * Real.exp (|l| * |u 0|)
    have hC : 0 ≤ C := by positivity
    have hGb : ∀ x, |G x| ≤ 2 * C * (Real.exp ((|l| + 1) * x) + Real.exp (-(|l| + 1) * x)) := by
      intro x
      have h1 : ∀ t ∈ Set.uIoc 0 x, ‖g t‖ ≤ 2 * C * Real.exp (|l| * |x|) := fun t ht => by
        rw [Real.norm_of_nonneg (hg0 t)]
        have h2 : |t| ≤ |x| := by
          rcases Set.mem_uIoc.1 ht with h | h
          · rw [abs_of_pos h.1, abs_of_pos (h.1.trans_le h.2)]; exact h.2
          · rw [abs_of_nonpos h.2, abs_of_neg (h.1.trans_le h.2)]; linarith [h.1]
        have h3 := lip_growth hu l t
        have h4 : Real.exp (|l| * t) + Real.exp (-|l| * t) ≤ 2 * Real.exp (|l| * |x|) := by
          have a1 : Real.exp (|l| * t) ≤ Real.exp (|l| * |x|) := by
            gcongr; exact (le_abs_self t).trans h2
          have a2 : Real.exp (-|l| * t) ≤ Real.exp (|l| * |x|) := by
            rw [neg_mul, ← mul_neg]; gcongr; exact (neg_le_abs t).trans h2
          linarith
        calc g t ≤ l * (Real.exp (|l| * |u 0|) * (2 * Real.exp (|l| * |x|))) := by
              simp only [g, E]; gcongr; exact h3.trans (by gcongr)
          _ = _ := by simp only [C]; ring
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [sub_zero, Real.norm_eq_abs] at h2
      refine h2.trans ?_
      have h3 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
      have h4 : Real.exp (|l| * |x|) * |x| ≤ Real.exp ((|l| + 1) * |x|) := by
        rw [add_mul, one_mul, Real.exp_add]; gcongr
      have h5 : Real.exp ((|l| + 1) * |x|) ≤ Real.exp ((|l| + 1) * x) + Real.exp (-(|l| + 1) * x) := by
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.exp_nonneg (-(|l| + 1) * x)]
        · rw [mul_neg, ← neg_mul]; linarith [Real.exp_nonneg ((|l| + 1) * x)]
      calc _ = 2 * C * (Real.exp (|l| * |x|) * |x|) := by ring
        _ ≤ _ := by gcongr; exact h4.trans h5
    have hL2 : ∀ c : ℝ, MemLp (fun x : ℝ => Real.exp (c * x)) 2 γ := fun c => by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (2 * c)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hGL : MemLp G 2 γ := by
      refine MemLp.mono' (((hL2 (|l| + 1)).add (hL2 (-(|l| + 1)))).const_mul (2 * C))
        hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; exact hGb x
    have hxL : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal' 2 (by norm_num)
    have hEL : MemLp E 2 γ := by
      rw [memLp_two_iff_integrable_sq hEc.aestronglyMeasurable]
      refine (hexp (2 * l)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have huL : MemLp u 2 γ := by
      refine MemLp.mono' ((memLp_const |u 0|).add hxL.abs) huc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have h := hu x 0; rw [sub_zero] at h
      have := abs_add_le (u x - u 0) (u 0); rw [sub_add_cancel] at this
      rw [Real.norm_eq_abs]; show |u x| ≤ |u 0| + |x|; linarith
    have huE : Integrable (fun x => u x * E x) γ := huL.integrable_mul hEL
    have hxG : Integrable (fun x => x * G x) γ := hxL.integrable_mul hGL
    have hu1 := huL.integrable one_le_two
    have hE1 := hEL.integrable one_le_two
    have hx1 := hxL.integrable one_le_two
    have hG1 := hGL.integrable one_le_two
    -- both covariances as double integrals
    have cov : ∀ f k : ℝ → ℝ, Integrable f γ → Integrable k γ → Integrable (fun x => f x * k x) γ →
        ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (k p.1 - k p.2) ∂(γ.prod γ) =
          2 * (∫ x, f x * k x ∂γ - (∫ x, f x ∂γ) * ∫ x, k x ∂γ) ∧
        Integrable (fun p : ℝ × ℝ => (f p.1 - f p.2) * (k p.1 - k p.2)) (γ.prod γ) := by
      intro f k hf hk hfk
      have i1 : Integrable (fun p : ℝ × ℝ => f p.1 * k p.1) (γ.prod γ) := hfk.comp_fst γ
      have i2 : Integrable (fun p : ℝ × ℝ => f p.2 * k p.2) (γ.prod γ) := hfk.comp_snd γ
      have i3 : Integrable (fun p : ℝ × ℝ => f p.1 * k p.2) (γ.prod γ) := hf.mul_prod hk
      have i4 : Integrable (fun p : ℝ × ℝ => k p.1 * f p.2) (γ.prod γ) := hk.mul_prod hf
      have e : (fun p : ℝ × ℝ => (f p.1 - f p.2) * (k p.1 - k p.2)) =
          fun p => (f p.1 * k p.1 + f p.2 * k p.2) - (f p.1 * k p.2 + k p.1 * f p.2) := by
        funext p; ring
      have i12 : Integrable (fun p : ℝ × ℝ => f p.1 * k p.1 + f p.2 * k p.2) (γ.prod γ) := i1.add i2
      have i34 : Integrable (fun p : ℝ × ℝ => f p.1 * k p.2 + k p.1 * f p.2) (γ.prod γ) := i3.add i4
      rw [e]
      refine ⟨?_, i12.sub i34⟩
      rw [integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4,
        integral_prod_mul, integral_prod_mul,
        integral_fun_fst (f := fun x => f x * k x), integral_fun_snd (f := fun x => f x * k x)]
      simp; ring
    obtain ⟨c1, d1⟩ := cov u E hu1 hE1 huE
    obtain ⟨c2, d2⟩ := cov (fun x => x) G hx1 hG1 hxG
    have hle : ∫ p : ℝ × ℝ, (u p.1 - u p.2) * (E p.1 - E p.2) ∂(γ.prod γ) ≤
        ∫ p : ℝ × ℝ, (p.1 - p.2) * (G p.1 - G p.2) ∂(γ.prod γ) := by
      refine integral_mono d1 d2 fun p => ?_
      have gen : ∀ x y : ℝ, x ≤ y → (u y - u x) * (E y - E x) ≤ (y - x) * (G y - G x) := by
        intro x y hxy
        have h1 := exp_diff hu huc hl hxy
        have h2 := hu y x
        rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h2
        rw [hsub]
        calc _ ≤ |(u y - u x) * (E y - E x)| := le_abs_self _
          _ = |u y - u x| * |E y - E x| := abs_mul _ _
          _ ≤ _ := mul_le_mul h2 h1 (abs_nonneg _) (sub_nonneg.2 hxy)
      rcases le_total p.2 p.1 with h | h
      · exact gen _ _ h
      · have := gen _ _ h
        simp only at this ⊢; linarith
    have hs := stein hv hgc (hE1.const_mul l) hxG hG1
    have hx0 : ∫ x : ℝ, x ∂γ = 0 := integral_id_gaussianReal
    rw [c1, c2, h0, hx0, hs, integral_const_mul] at hle
    have : mgf u γ l = ∫ x, E x ∂γ := rfl
    rw [this]; linarith
  -- integrate it
  set φ := fun l => mgf u γ l * Real.exp (-(v * l ^ 2 / 2))
  have hφ : ∀ l, HasDerivAt φ ((∫ x, u x * Real.exp (l * u x) ∂γ - v * l * mgf u γ l) *
      Real.exp (-(v * l ^ 2 / 2))) l := fun l => by
    have h1 : HasDerivAt (fun l : ℝ => -((v : ℝ) * l ^ 2 / 2)) (-(v * l)) l := by
      refine ((((hasDerivAt_pow 2 l).const_mul (v : ℝ)).div_const 2).fun_neg).congr_deriv ?_
      push_cast; ring
    refine ((hderiv l).fun_mul h1.exp).congr_deriv ?_; ring
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hφ x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hφ x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [key x (le_of_lt hx)]) (Real.exp_nonneg _)
  have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hl) hl
  have h2 : φ 0 = 1 := by simp [φ, mgf]
  rw [h2] at h1
  simp only [φ] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h1
  exact h1

/-- The same for a `c`-Lipschitz function and any `λ`. -/
lemma lip_mgf {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x y, |f x - f y| ≤ c * |x - y|) (l : ℝ) :
    Integrable (fun x => Real.exp (l * f x)) (gaussianReal 0 v) ∧ Integrable f (gaussianReal 0 v) ∧
    ∫ x, Real.exp (l * f x) ∂(gaussianReal 0 v) ≤
      Real.exp (l * ∫ x, f x ∂(gaussianReal 0 v)) * Real.exp (v * (l * c) ^ 2 / 2) := by
  have hfc : Continuous f := by
    have : LipschitzWith ⟨c, hc⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]; exact hf x y
    exact this.continuous
  have hint : Integrable f (gaussianReal 0 v) := by
    have hx : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
    refine Integrable.mono' ((integrable_const |f 0|).add (hx.abs.const_mul c))
      hfc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h := hf x 0; rw [sub_zero] at h
    have := abs_add_le (f x - f 0) (f 0); rw [sub_add_cancel] at this
    rw [Real.norm_eq_abs]; show |f x| ≤ |f 0| + c * |x|; linarith
  set M := ∫ x, f x ∂(gaussianReal 0 v)
  rcases hc.eq_or_lt with rfl | hc
  · have hconst : ∀ x, f x = f 0 := fun x => by
      have := hf x 0; rw [zero_mul] at this
      linarith [abs_nonpos_iff.1 this]
    have hM : M = f 0 := by simp only [M]; simp [hconst]
    refine ⟨?_, hint, ?_⟩
    · simp only [hconst]; exact integrable_const _
    · rw [hM]; simp [hconst]
  -- `l f - l M = (|l| c) u`, `u` one-Lipschitz and centered
  set sg : ℝ := if 0 ≤ l then 1 else -1
  have hsg : l = sg * |l| := by
    simp only [sg]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hsg1 : |sg| = 1 := by simp only [sg]; split_ifs <;> simp
  set u := fun x => sg * (f x - M) / c
  have hu : ∀ x y, |u x - u y| ≤ |x - y| := fun x y => by
    have : u x - u y = sg * (f x - f y) / c := by simp only [u]; ring
    rw [this, abs_div, abs_mul, hsg1, one_mul, abs_of_pos hc, div_le_iff₀ hc, mul_comm]
    exact hf x y
  have hu0 : ∫ x, u x ∂(gaussianReal 0 v) = 0 := by
    simp only [u]
    rw [integral_div, integral_const_mul, integral_sub hint (integrable_const _)]
    simp [M]
  have hexp : ∀ x, Real.exp (l * f x) = Real.exp (l * M) * Real.exp ((|l| * c) * u x) := fun x => by
    rw [← Real.exp_add]; congr 1; simp only [u]; field_simp
    linear_combination (f x - M) * hsg
  have h := lip_mgf_nonneg (v := v) hu hu0 (l := |l| * c) (by positivity)
  have huc : Continuous u := by simp only [u]; fun_prop
  refine ⟨?_, hint, ?_⟩
  · simp only [hexp]; exact (lip_exp_int hu huc _).const_mul _
  · simp only [hexp]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (Real.exp_nonneg _)
    rw [mul_pow, mul_pow, sq_abs]
end one
end V77Cons

namespace V77Cons
open MeasureTheory ProbabilityTheory Finset V77Seq
open scoped ENNReal NNReal

/-! ## Noise records and tensorization -/

/-- Law of `n` independent `N(0,v)`. -/
noncomputable def nz (v : ℝ≥0) : ∀ n, Measure (Hist Unit n)
  | 0 => Measure.dirac ()
  | n + 1 => (nz v n).prod (gaussianReal 0 v)

instance nz_prob (v : ℝ≥0) : ∀ n, IsProbabilityMeasure (nz v n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | n + 1 => by
    have := nz_prob v n
    exact inferInstanceAs (IsProbabilityMeasure ((nz v n).prod (gaussianReal 0 v)))

/-- Entry of age `i` of a record (`0` is the latest); `0` before the start: the record starts from
rest. -/
def back : ∀ n, Hist Unit n → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, p, 0 => p.2
  | n + 1, p, i + 1 => back n p.1 i

lemma back_meas : ∀ n i, Measurable fun h : Hist Unit n => back n h i
  | 0, _ => measurable_const
  | n + 1, 0 => (measurable_snd : Measurable (Prod.snd : Hist Unit n × ℝ → ℝ))
  | n + 1, i + 1 => (back_meas n i).comp (measurable_fst : Measurable (Prod.fst : Hist Unit n × ℝ → _))

lemma back_zero : ∀ n (h : Hist Unit n) i, n ≤ i → back n h i = 0
  | 0, _, _, _ => rfl
  | n + 1, h, 0, hi => by omega
  | n + 1, h, i + 1, hi => back_zero n h.1 i (by omega)

/-- **Sharp concentration on the noise space**, with one Lipschitz constant per date. -/
lemma tens (v : ℝ≥0) : ∀ n (c : ℕ → ℝ) (f : Hist Unit n → ℝ), (∀ i, 0 ≤ c i) → Measurable f →
    (∀ e e', |f e - f e'| ≤ ∑ i ∈ range n, c i * |back n e i - back n e' i|) →
    ∀ l : ℝ, Integrable (fun e => Real.exp (l * f e)) (nz v n) ∧
      ∫ e, Real.exp (l * f e) ∂(nz v n) ≤
        Real.exp (l * ∫ e, f e ∂(nz v n)) * Real.exp (v * l ^ 2 * (∑ i ∈ range n, c i ^ 2) / 2) := by
  intro n
  induction n with
  | zero =>
    intro c f _ hf _ l
    have h1 : ∀ e : Unit, f e = f () := fun e => rfl
    refine ⟨?_, ?_⟩
    · exact Integrable.of_bound (hf.const_mul l).exp.aestronglyMeasurable (Real.exp (l * f ()))
        (Filter.Eventually.of_forall fun e => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact le_rfl)
    · have e1 : ∫ e, Real.exp (l * f e) ∂(nz v 0) = Real.exp (l * f ()) := by
        show ∫ e : Unit, Real.exp (l * f e) ∂(Measure.dirac ()) = _
        rw [integral_dirac]
      have e2 : ∫ e, f e ∂(nz v 0) = f () := by
        exact integral_dirac (α := Unit) (fun e => f e) ()
      rw [e1, e2]; simp
  | succ n ih =>
    intro c f hc hf hL l
    have hf' : Measurable (fun p : Hist Unit n × ℝ => f p) := hf
    have hsec : ∀ h : Hist Unit n, ∀ x y : ℝ, |f (h, x) - f (h, y)| ≤ c 0 * |x - y| := fun h x y => by
      have := hL (h, x) (h, y)
      rw [sum_range_succ'] at this
      simpa [back] using this
    have h1 := fun h : Hist Unit n => fun l => lip_mgf (v := v) (f := fun y => f (h, y)) (hc 0) (hsec h) l
    set F : Hist Unit n → ℝ := fun h => ∫ y, f (h, y) ∂(gaussianReal 0 v)
    have hFm : Measurable F := (hf'.stronglyMeasurable.integral_prod_right').measurable
    have hFL : ∀ e e', |F e - F e'| ≤ ∑ i ∈ range n, c (i + 1) * |back n e i - back n e' i| :=
      fun e e' => by
        have hd : F e - F e' = ∫ y, (f (e, y) - f (e', y)) ∂(gaussianReal 0 v) :=
          (integral_sub (h1 e 0).2.1 (h1 e' 0).2.1).symm
        rw [hd]
        have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 v)
          (f := fun y => f (e, y) - f (e', y))
          (C := ∑ i ∈ range n, c (i + 1) * |back n e i - back n e' i|)
          (Filter.Eventually.of_forall fun y => by
            have := hL (e, y) (e', y)
            rw [sum_range_succ'] at this
            simpa [back] using this)
        simpa using this
    have ihl := fun l => ih (fun i => c (i + 1)) F (fun i => hc _) hFm hFL l
    have hexpm : ∀ l : ℝ, Measurable fun p : Hist Unit n × ℝ => Real.exp (l * f p) :=
      fun l => (hf'.const_mul l).exp
    have hint : ∀ l : ℝ, Integrable (fun p : Hist Unit n × ℝ => Real.exp (l * f p))
        ((nz v n).prod (gaussianReal 0 v)) := fun l => by
      rw [integrable_prod_iff (hexpm l).aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun h => (h1 h l).1, ?_⟩
      refine Integrable.mono' ((ihl l).1.mul_const (Real.exp (v * (l * c 0) ^ 2 / 2)))
        ((hexpm l).stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      simp only [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (h1 h l).2.2
    have hfint : Integrable (fun p : Hist Unit n × ℝ => f p) ((nz v n).prod (gaussianReal 0 v)) := by
      refine Integrable.mono' ((hint 1).add (hint (-1))) hf'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      show |f p| ≤ Real.exp (1 * f p) + Real.exp (-1 * f p)
      have a1 := Real.add_one_le_exp (1 * f p)
      have a2 := Real.add_one_le_exp (-1 * f p)
      have b1 := Real.exp_pos (1 * f p)
      have b2 := Real.exp_pos (-1 * f p)
      rw [abs_le]; constructor <;> linarith
    refine ⟨hint l, ?_⟩
    have e1 : ∫ p, f p ∂(nz v (n + 1)) = ∫ h, F h ∂(nz v n) := integral_prod _ hfint
    have e2 : ∫ p, Real.exp (l * f p) ∂(nz v (n + 1)) =
      ∫ h, ∫ y, Real.exp (l * f (h, y)) ∂(gaussianReal 0 v) ∂(nz v n) := integral_prod _ (hint l)
    rw [e1, e2]
    calc _ ≤ ∫ h, Real.exp (l * F h) * Real.exp (v * (l * c 0) ^ 2 / 2) ∂(nz v n) :=
          integral_mono (hint l).integral_prod_left ((ihl l).1.mul_const _) fun h => (h1 h l).2.2
      _ = (∫ h, Real.exp (l * F h) ∂(nz v n)) * Real.exp (v * (l * c 0) ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (ihl l).2 (Real.exp_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add, sum_range_succ']
          congr 2; ring

/-- Two-sided tail. -/
lemma tens_tail (v : ℝ≥0) (n : ℕ) {c : ℕ → ℝ} {f : Hist Unit n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hf : Measurable f) (hL : ∀ e e', |f e - f e'| ≤ ∑ i ∈ range n, c i * |back n e i - back n e' i|)
    (h0 : ∫ e, f e ∂(nz v n) = 0) {V : ℝ} (hV : 0 < V) (hcV : v * ∑ i ∈ range n, c i ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    (nz v n).real {e | t ≤ |f e|} ≤ 2 * Real.exp (-t ^ 2 / (2 * V)) := by
  have hm := fun l => tens v n c f hc hf hL l
  have hmgf : ∀ l : ℝ, mgf f (nz v n) l ≤ Real.exp (V * l ^ 2 / 2) := fun l => by
    refine (hm l).2.trans ?_
    rw [h0, mul_zero, Real.exp_zero, one_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hcV (sq_nonneg l)
    linarith
  have hl : 0 ≤ t / V := by positivity
  have e : -(t / V) * t + V * (t / V) ^ 2 / 2 = -t ^ 2 / (2 * V) := by field_simp; ring
  have b1 := measure_ge_le_exp_mul_mgf (X := f) (μ := nz v n) t hl (hm _).1
  have b2 := measure_le_le_exp_mul_mgf (X := f) (μ := nz v n) (-t) (neg_nonpos.2 hl) (hm _).1
  have c1 : (nz v n).real {e | t ≤ f e} ≤ Real.exp (-t ^ 2 / (2 * V)) := by
    refine b1.trans ((mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_nonneg _)).trans (le_of_eq ?_))
    rw [← Real.exp_add, e]
  have c2 : (nz v n).real {e | f e ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * V)) := by
    refine b2.trans ((mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_nonneg _)).trans (le_of_eq ?_))
    rw [← Real.exp_add, ← e]; congr 1; ring
  have hsub : {e | t ≤ |f e|} ⊆ {e | t ≤ f e} ∪ {e | f e ≤ -t} := fun x hx => by
    rcases le_abs.1 (show t ≤ |f x| from hx) with h | h
    · exact Or.inl h
    · exact Or.inr (show f x ≤ -t by linarith)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add c1 c2
    _ = _ := by ring

/-- `E[Z² 1_A] ≤ 2s² p (1 + log(2/p))` for a sub-Gaussian tail with proxy `s²` and `P(A) ≤ p`. -/
lemma trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (hp2 : p ≤ 2)
    (ht : ∀ t, 0 ≤ t → P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * s ^ 2)))
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P.real A ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (A.indicator (fun ω => Z ω ^ 2) ω) ∂P ≤
      ENNReal.ofReal (2 * s ^ 2 * p * (1 + Real.log (2 / p))) := by
  set v₀ := 2 * s ^ 2 * Real.log (2 / p)
  have hv0 : 0 ≤ v₀ := mul_nonneg (by positivity) (Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith))
  have hpt : ∀ ω, ENNReal.ofReal (A.indicator (fun ω => Z ω ^ 2) ω) ≤
      A.indicator (fun _ => ENNReal.ofReal v₀) ω + ENNReal.ofReal (max (Z ω ^ 2 - v₀) 0) := fun ω => by
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h]
      rw [← ENNReal.ofReal_add hv0 (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (Z ω ^ 2 - v₀) 0])
    · simp only [Set.indicator_of_notMem h, ENNReal.ofReal_zero]; exact zero_le
  have hint2 : ∫⁻ ω, ENNReal.ofReal (max (Z ω ^ 2 - v₀) 0) ∂P ≤ ENNReal.ofReal (2 * s ^ 2 * p) := by
    rw [lintegral_eq_lintegral_meas_lt P (f := fun ω => max (Z ω ^ 2 - v₀) 0)
      (Filter.Eventually.of_forall fun ω => le_max_right _ _) (by fun_prop)]
    have hb : ∀ y ∈ Set.Ioi (0 : ℝ), P {ω | y < max (Z ω ^ 2 - v₀) 0} ≤
        ENNReal.ofReal (p * Real.exp (-(1 / (2 * s ^ 2)) * y)) := fun y hy => by
      have hy0 : 0 < y := hy
      have hsub : {ω | y < max (Z ω ^ 2 - v₀) 0} ⊆ {ω | √(y + v₀) ≤ |Z ω|} := fun ω hω => by
        have h1 : y < Z ω ^ 2 - v₀ := by
          rcases lt_max_iff.1 (show y < max _ _ from hω) with h | h
          · exact h
          · linarith
        show √(y + v₀) ≤ |Z ω|
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have h1 := (measureReal_mono hsub (measure_ne_top P _)).trans (ht _ (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (by linarith)] at h1
      have h2 : 2 * Real.exp (-(y + v₀) / (2 * s ^ 2)) = p * Real.exp (-(1 / (2 * s ^ 2)) * y) := by
        have : -(y + v₀) / (2 * s ^ 2) = -(1 / (2 * s ^ 2)) * y + -Real.log (2 / p) := by
          simp only [v₀]; field_simp; ring
        rw [this, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      rw [h2] at h1
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h1
    refine (setLIntegral_mono (by fun_prop) hb).trans ?_
    have hc : -(1 / (2 * s ^ 2)) < 0 := by rw [neg_lt_zero]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hc 0).const_mul p)
      (Filter.Eventually.of_forall fun y => by positivity), integral_const_mul,
      integral_exp_mul_Ioi hc]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_zero, Real.exp_zero]; field_simp
  calc _ ≤ ∫⁻ ω, (A.indicator (fun _ => ENNReal.ofReal v₀) ω +
        ENNReal.ofReal (max (Z ω ^ 2 - v₀) 0)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal v₀ * P A + ∫⁻ ω, ENNReal.ofReal (max (Z ω ^ 2 - v₀) 0) ∂P := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_indicator_const hA]
    _ ≤ ENNReal.ofReal v₀ * ENNReal.ofReal p + ENNReal.ofReal (2 * s ^ 2 * p) := by
        gcongr
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hPA
    _ = _ := by
        rw [← ENNReal.ofReal_mul hv0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; simp only [v₀]; ring

/-! ## The pooled thresholded market from rest -/

/-- Pooled flow of a kernel: `Q = Σ_m k_m x_{t-1-m}`. -/
def Q (k : ℕ → ℝ) (n : ℕ) (h : Hist Unit n) : ℝ := ∑ i ∈ range n, k i * back n h i

/-- Conditional mean of the next price: `a x_{t-1} + κ ψ(Q)`. -/
def mm (a κ : ℝ) (ψ : ℝ → ℝ) (k : ℕ → ℝ) (n : ℕ) (h : Hist Unit n) : ℝ :=
  a * back n h 0 + κ * ψ (Q k n h)

/-- Prices from noise. -/
def path (m : ∀ n, Hist Unit n → ℝ) : ∀ n, Hist Unit n → Hist Unit n
  | 0 => id
  | n + 1 => fun p => (path m n p.1, m n (path m n p.1) + p.2)

lemma path_meas {m : ∀ n, Hist Unit n → ℝ} (hm : ∀ n, Measurable (m n)) : ∀ n, Measurable (path m n)
  | 0 => measurable_id
  | n + 1 => by
    have hf : Measurable (Prod.fst : Hist Unit n × ℝ → Hist Unit n) := measurable_fst
    have hs : Measurable (Prod.snd : Hist Unit n × ℝ → ℝ) := measurable_snd
    have h1 := (path_meas hm n).comp hf
    exact h1.prodMk (((hm n).comp h1).add hs)

/-- The record's law is the image of the noise law. -/
lemma law_eq_map {m : ∀ n, Hist Unit n → ℝ} (hm : ∀ n, Measurable (m n)) (v : ℝ≥0) :
    ∀ n, law (Measure.dirac ()) v m n = (nz v n).map (path m n)
  | 0 => (Measure.map_id).symm
  | n + 1 => by
    have ih := law_eq_map hm v n
    have := law_prob (ρ := Measure.dirac ()) (v := v) hm n
    show ((law _ v m n).prod (gaussianReal 0 v)).map _ = ((nz v n).prod (gaussianReal 0 v)).map _
    rw [ih]
    have h := Measure.map_prod_map (nz v n) (gaussianReal 0 v) (path_meas hm n) measurable_id
    rw [Measure.map_id] at h
    rw [h]
    exact Measure.map_map (meas_step hm n) ((path_meas hm n).prodMap measurable_id)

lemma Q_meas (k : ℕ → ℝ) (n : ℕ) : Measurable (Q k n) :=
  Finset.measurable_sum _ fun i _ => (back_meas n i).const_mul _

/-- Impulse response of the linear comparison system: `h₀ = 1`,
`h_{l+1} = a h_l + κ Σ_{m ≤ l} k_m h_{l-m}`. -/
noncomputable def hx (a κ : ℝ) (k : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => a * hx a κ k l + κ * ∑ m : Fin (l + 1), k m * hx a κ k (l - m)
decreasing_by all_goals omega

/-- `(A * h)_l`. -/
noncomputable def conv (A h : ℕ → ℝ) (l : ℕ) : ℝ := ∑ m ∈ range (l + 1), A m * h (l - m)

lemma hx_succ (a κ : ℝ) (k : ℕ → ℝ) (l : ℕ) :
    hx a κ k (l + 1) = a * hx a κ k l + κ * conv k (hx a κ k) l := by
  rw [hx, conv, Finset.sum_range]

section model
variable {a κ θ : ℝ} {ψ : ℝ → ℝ} {k : ℕ → ℝ}

lemma hx_nonneg (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hk : ∀ i, 0 ≤ k i) : ∀ l, 0 ≤ hx a κ k l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases l with _ | l
    · rw [hx]; exact zero_le_one
    · rw [hx_succ]
      exact add_nonneg (mul_nonneg ha (ih l (by omega))) (mul_nonneg hκ
        (sum_nonneg fun m _ => mul_nonneg (hk m) (ih _ (by omega))))

lemma conv_nonneg {A h : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hh : ∀ i, 0 ≤ h i) (l : ℕ) : 0 ≤ conv A h l :=
  sum_nonneg fun m _ => mul_nonneg (hA m) (hh _)

lemma conv_flip (A h E : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, A m * ∑ j ∈ range (n - m), h j * E (m + j) =
      ∑ l ∈ range n, conv A h l * E l := by
  have := Finset.sum_range_diag_flip n fun m j => A m * (h j * E (m + j))
  simp only [mul_sum]
  rw [← this]
  refine sum_congr rfl fun l _ => ?_
  rw [conv, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [show m + (l - m) = l by have := mem_range.1 hm; omega]; ring

/-- Comparison of two noise paths. -/
lemma lipX (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hk : ∀ i, 0 ≤ k i) (hψ : ∀ x y, |ψ x - ψ y| ≤ |x - y|) :
    ∀ n (e e' : Hist Unit n) i, |back n (path (mm a κ ψ k) n e) i - back n (path (mm a κ ψ k) n e') i| ≤
      ∑ j ∈ range (n - i), hx a κ k j * |back n e (i + j) - back n e' (i + j)| := by
  intro n
  induction n with
  | zero => intro e e' i; simp [back]
  | succ n ih =>
    intro e e' i
    rcases i with _ | i
    · set X := path (mm a κ ψ k) n e.1
      set X' := path (mm a κ ψ k) n e'.1
      set E := fun l => |back n e.1 l - back n e'.1 l|
      have h0 := ih e.1 e'.1 0
      simp only [zero_add, Nat.sub_zero] at h0
      have hQ : |Q k n X - Q k n X'| ≤ ∑ l ∈ range n, conv k (hx a κ k) l * E l := by
        rw [← conv_flip]
        unfold Q
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hk m)]
        exact mul_le_mul_of_nonneg_left (ih e.1 e'.1 m) (hk m)
      show |(mm a κ ψ k n X + e.2) - (mm a κ ψ k n X' + e'.2)| ≤ _
      rw [Nat.sub_zero, sum_range_succ']
      have hr : ∀ j ∈ range n, hx a κ k (j + 1) *
          |back (n + 1) e (0 + (j + 1)) - back (n + 1) e' (0 + (j + 1))| =
          a * (hx a κ k j * E j) + κ * (conv k (hx a κ k) j * E j) := fun j _ => by
        rw [zero_add, hx_succ]
        show _ * |back n e.1 j - back n e'.1 j| = _
        simp only [E]; ring
      rw [sum_congr rfl hr, sum_add_distrib, ← mul_sum, ← mul_sum]
      have h00 : hx a κ k 0 * |back (n + 1) e (0 + 0) - back (n + 1) e' (0 + 0)| = |e.2 - e'.2| := by
        rw [hx, one_mul]; rfl
      rw [h00]
      have hd : (mm a κ ψ k n X + e.2) - (mm a κ ψ k n X' + e'.2) = a * (back n X 0 - back n X' 0) +
          κ * (ψ (Q k n X) - ψ (Q k n X')) + (e.2 - e'.2) := by unfold mm; ring
      rw [hd]
      refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 ha)
        (mul_le_mul_of_nonneg_left ((hψ _ _).trans hQ) hκ)
    · have h := ih e.1 e'.1 i
      show |back n (path (mm a κ ψ k) n e.1) i - back n (path (mm a κ ψ k) n e'.1) i| ≤ _
      rw [show n + 1 - (i + 1) = n - i by omega]
      refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [show i + 1 + j = (i + j) + 1 by omega]; rfl

/-- Any pooled flow along the path is Lipschitz with constants `|k'| * h`. -/
lemma lipQ (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hk : ∀ i, 0 ≤ k i) (hψ : ∀ x y, |ψ x - ψ y| ≤ |x - y|)
    (k' : ℕ → ℝ) (n : ℕ) (e e' : Hist Unit n) :
    |Q k' n (path (mm a κ ψ k) n e) - Q k' n (path (mm a κ ψ k) n e')| ≤
      ∑ l ∈ range n, conv (fun i => |k' i|) (hx a κ k) l * |back n e l - back n e' l| := by
  rw [← conv_flip _ _ (fun l => |back n e l - back n e' l|)]
  unfold Q
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (lipX ha hκ hk hψ n e e' m) (abs_nonneg _)

/-! ### Symmetry -/

def ng : ∀ n, Hist Unit n → Hist Unit n
  | 0 => id
  | n + 1 => fun p => (ng n p.1, -p.2)

lemma ng_meas : ∀ n, Measurable (ng n)
  | 0 => measurable_id
  | n + 1 => ((ng_meas n).comp (measurable_fst : Measurable (Prod.fst : Hist Unit n × ℝ → _))).prodMk
      (measurable_snd : Measurable (Prod.snd : Hist Unit n × ℝ → ℝ)).neg

lemma back_ng : ∀ n (h : Hist Unit n) i, back n (ng n h) i = -back n h i
  | 0, _, _ => by simp [back]
  | n + 1, h, 0 => rfl
  | n + 1, h, i + 1 => back_ng n h.1 i

lemma nz_ng (v : ℝ≥0) : ∀ n, (nz v n).map (ng n) = nz v n
  | 0 => Measure.map_id
  | n + 1 => by
    have h := Measure.map_prod_map (nz v n) (gaussianReal 0 v) (ng_meas n) measurable_neg
    rw [nz_ng v n, gaussianReal_map_neg, neg_zero] at h
    exact h.symm

lemma Q_ng (k : ℕ → ℝ) (n : ℕ) (h : Hist Unit n) : Q k n (ng n h) = -Q k n h := by
  unfold Q; simp only [back_ng, mul_neg, sum_neg_distrib]

lemma path_ng (hodd : ∀ x, ψ (-x) = -ψ x) : ∀ n (e : Hist Unit n),
    path (mm a κ ψ k) n (ng n e) = ng n (path (mm a κ ψ k) n e)
  | 0, _ => rfl
  | n + 1, e => by
    have ih := path_ng hodd n e.1
    show (path (mm a κ ψ k) n (ng n e.1), mm a κ ψ k n (path (mm a κ ψ k) n (ng n e.1)) + -e.2) =
      (ng n (path (mm a κ ψ k) n e.1), -(mm a κ ψ k n (path (mm a κ ψ k) n e.1) + e.2))
    rw [ih]
    congr 1
    unfold mm; rw [back_ng, Q_ng, hodd]; ring

lemma mm_meas (hψc : Measurable ψ) (n : ℕ) : Measurable (mm a κ ψ k n) :=
  ((back_meas n 0).const_mul a).add ((hψc.comp (Q_meas k n)).const_mul κ)

lemma Q_mean (hψc : Measurable ψ) (hodd : ∀ x, ψ (-x) = -ψ x) (v : ℝ≥0) (k' : ℕ → ℝ) (n : ℕ) :
    ∫ e, Q k' n (path (mm a κ ψ k) n e) ∂(nz v n) = 0 := by
  have hm : Measurable fun e => Q k' n (path (mm a κ ψ k) n e) :=
    (Q_meas k' n).comp (path_meas (mm_meas hψc) n)
  have h : ∫ e, Q k' n (path (mm a κ ψ k) n e) ∂(nz v n) =
      ∫ e, Q k' n (path (mm a κ ψ k) n (ng n e)) ∂(nz v n) := by
    conv_lhs => rw [← nz_ng v n]
    exact integral_map (ng_meas n).aemeasurable hm.aestronglyMeasurable
  simp only [path_ng hodd, Q_ng, integral_neg] at h
  linarith

/-! ### Norms -/

/-- Young's inequality, `ℓ¹ * ℓ²`. -/
lemma young {A h : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) (hh : ∀ i, 0 ≤ h i) (sA : Summable A)
    (sh : Summable fun i => h i ^ 2) (n : ℕ) :
    ∑ l ∈ range n, conv A h l ^ 2 ≤ (∑' i, A i) ^ 2 * ∑' i, h i ^ 2 := by
  have hT : 0 ≤ ∑' i, A i := tsum_nonneg hA
  have h1 : ∀ l, conv A h l ^ 2 ≤ (∑' i, A i) * conv A (fun i => h i ^ 2) l := fun l => by
    have h2 : conv A h l ^ 2 ≤ (∑ m ∈ range (l + 1), A m) * conv A (fun i => h i ^ 2) l := by
      unfold conv
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => hA i)
        (fun i _ => mul_nonneg (hA i) (sq_nonneg _)) fun i _ => by ring
    refine h2.trans (mul_le_mul_of_nonneg_right (sA.sum_le_tsum _ fun i _ => hA i)
      (conv_nonneg hA (fun i => sq_nonneg _) l))
  have h3 : ∑ l ∈ range n, conv A (fun i => h i ^ 2) l ≤ (∑' i, A i) * ∑' i, h i ^ 2 := by
    have := conv_flip A (fun i => h i ^ 2) (fun _ => 1) n
    simp only [mul_one] at this
    rw [← this]
    calc _ ≤ ∑ m ∈ range n, A m * ∑' i, h i ^ 2 := sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (sh.sum_le_tsum _ fun i _ => sq_nonneg _) (hA m)
      _ = (∑ m ∈ range n, A m) * ∑' i, h i ^ 2 := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sA.sum_le_tsum _ fun i _ => hA i)
          (tsum_nonneg fun i => sq_nonneg _)
  calc _ ≤ ∑ l ∈ range n, (∑' i, A i) * conv A (fun i => h i ^ 2) l := sum_le_sum fun l _ => h1 l
    _ = (∑' i, A i) * ∑ l ∈ range n, conv A (fun i => h i ^ 2) l := by rw [mul_sum]
    _ ≤ _ := by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hT

/-- The impulse response is summable, and square summable, under the stability condition. -/
lemma hx_summable (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hk : ∀ i, 0 ≤ k i) (sk : Summable k)
    (hS : a + κ * ∑' i, k i < 1) : Summable (hx a κ k) ∧ Summable fun i => hx a κ k i ^ 2 := by
  set S := a + κ * ∑' i, k i
  have h0 := hx_nonneg ha hκ hk
  have hS1 : 0 < 1 - S := by linarith
  have hS0 : 0 ≤ S := add_nonneg ha (mul_nonneg hκ (tsum_nonneg hk))
  have hb : ∀ n, ∑ l ∈ range n, hx a κ k l ≤ 1 / (1 - S) := fun n => by
    induction n with
    | zero => rw [range_zero, sum_empty]; positivity
    | succ n ih =>
      rw [sum_range_succ', hx]
      simp only [hx_succ, sum_add_distrib, ← mul_sum]
      have hc : ∑ l ∈ range n, conv k (hx a κ k) l ≤ (∑' i, k i) * ∑ l ∈ range n, hx a κ k l := by
        have := conv_flip k (hx a κ k) (fun _ => 1) n
        simp only [mul_one] at this
        rw [← this]
        calc _ ≤ ∑ m ∈ range n, k m * ∑ l ∈ range n, hx a κ k l := sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
                (range_mono (Nat.sub_le _ _)) fun i _ _ => h0 i) (hk m)
          _ = (∑ m ∈ range n, k m) * ∑ l ∈ range n, hx a κ k l := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (sk.sum_le_tsum _ fun i _ => hk i)
              (sum_nonneg fun i _ => h0 i)
      have h1 : a * ∑ l ∈ range n, hx a κ k l + κ * ∑ l ∈ range n, conv k (hx a κ k) l ≤
          S * ∑ l ∈ range n, hx a κ k l := by
        have := mul_le_mul_of_nonneg_left hc hκ
        simp only [S]; nlinarith
      have h2 := mul_le_mul_of_nonneg_left ih hS0
      have h3 : S * (1 / (1 - S)) + 1 = 1 / (1 - S) := by field_simp; ring
      linarith
  have s1 := summable_of_sum_range_le h0 hb
  refine ⟨s1, Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (s1.mul_left (1 / (1 - S)))⟩
  have h1 : hx a κ k i ≤ 1 / (1 - S) :=
    (single_le_sum (fun j _ => h0 j) (mem_range.2 (Nat.lt_succ_self i))).trans (hb (i + 1))
  rw [sq]; exact mul_le_mul_of_nonneg_right h1 (h0 i)
end model
end V77Cons

namespace V77Cons
open MeasureTheory ProbabilityTheory Finset V77Seq
open scoped ENNReal NNReal

/-! ## Chain rule for the log-likelihood ratio, and the error bound -/

section chain
variable {U : Type} [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ] {v : ℝ≥0}
  {m m' : ∀ n, Hist U n → ℝ}

/-- `E_m[log-likelihood ratio] = Σ_i E_m[(m_i - m'_i)²]/(2v)`. -/
lemma kl_sum (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n))
    (hL : ∀ n, MemLp (fun h => m n h - m' n h) 2 (law ρ v m n)) (n : ℕ) :
    Integrable (llrS v m m' n) (law ρ v m n) ∧ ∫ h, llrS v m m' n h ∂(law ρ v m n) =
      ∑ i ∈ range n, (∫ h, (m i h - m' i h) ^ 2 ∂(law ρ v m i)) / (2 * v) := by
  have hv0 : (0 : ℝ) < v := by positivity
  induction n with
  | zero =>
    have := law_prob (ρ := ρ) (v := v) hm 0
    exact ⟨integrable_const (0 : ℝ), by simp [llrS]⟩
  | succ n ih =>
    have := law_prob (ρ := ρ) (v := v) hm n
    have hM : Measurable fun p : Hist U n × ℝ => llrS v m m' (n + 1) p := llr_meas hm hm' (n + 1)
    have hstep := meas_step hm n
    set μ := (law ρ v m n).prod (gaussianReal 0 v)
    have hx1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
    have hd1 := (hL n).integrable one_le_two
    have hd2 := (hL n).integrable_sq
    have e : ∀ p : Hist U n × ℝ, llrS v m m' (n + 1) (p.1, m n p.1 + p.2) = llrS v m m' n p.1 +
        ((m n p.1 - m' n p.1) ^ 2 / (2 * v) + (m n p.1 - m' n p.1) * p.2 / v) := fun p => by
      show llrS v m m' n p.1 + (m n p.1 - m' n p.1) *
        (2 * (m n p.1 + p.2) - m n p.1 - m' n p.1) / (2 * v) = _
      field_simp; ring
    have i1 : Integrable (fun p : Hist U n × ℝ => llrS v m m' n p.1) μ := ih.1.comp_fst _
    have i2 : Integrable (fun p : Hist U n × ℝ => (m n p.1 - m' n p.1) ^ 2 / (2 * v)) μ :=
      (hd2.div_const _).comp_fst _
    have i3 : Integrable (fun p : Hist U n × ℝ => (m n p.1 - m' n p.1) * p.2 / v) μ :=
      (hd1.mul_prod hx1).div_const _
    have i23 : Integrable (fun p : Hist U n × ℝ => (m n p.1 - m' n p.1) ^ 2 / (2 * v) +
      (m n p.1 - m' n p.1) * p.2 / v) μ := i2.add i3
    constructor
    · show Integrable _ (μ.map _)
      refine (integrable_map_measure hM.aestronglyMeasurable hstep.aemeasurable).2 ?_
      exact (i1.add i23).congr (Filter.Eventually.of_forall fun p => (e p).symm)
    · have h1 : ∫ h, llrS v m m' (n + 1) h ∂(law ρ v m (n + 1)) =
          ∫ p, llrS v m m' (n + 1) (p.1, m n p.1 + p.2) ∂μ :=
        integral_map hstep.aemeasurable hM.aestronglyMeasurable
      rw [h1]
      simp only [e]
      have j1 : ∫ p : Hist U n × ℝ, llrS v m m' n p.1 ∂μ = ∫ h, llrS v m m' n h ∂(law ρ v m n) := by
        have := integral_fun_fst (μ := law ρ v m n) (ν := gaussianReal 0 v) (f := llrS v m m' n)
        simpa using this
      have j2 : ∫ p : Hist U n × ℝ, (m n p.1 - m' n p.1) ^ 2 / (2 * v) ∂μ =
          (∫ h, (m n h - m' n h) ^ 2 ∂(law ρ v m n)) / (2 * v) := by
        have := integral_fun_fst (μ := law ρ v m n) (ν := gaussianReal 0 v)
          (f := fun h => (m n h - m' n h) ^ 2 / (2 * v))
        rw [probReal_univ, one_smul, integral_div (2 * (v : ℝ)) fun h => (m n h - m' n h) ^ 2] at this
        exact this
      have j3 : ∫ p : Hist U n × ℝ, (m n p.1 - m' n p.1) * p.2 / v ∂μ = 0 := by
        rw [integral_div, integral_prod_mul (fun h => m n h - m' n h) (fun x : ℝ => x),
          integral_id_gaussianReal]
        simp
      rw [integral_add i1 i23, integral_add i2 i3, j1, j2, j3, ih.2, sum_range_succ, add_zero]

/-- Jensen: the affinity is at least `exp (-KL/2)`. -/
lemma aff_kl (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) (n : ℕ)
    (hi : Integrable (llrS v m m' n) (law ρ v m n)) :
    ENNReal.ofReal (Real.exp (-(∫ h, llrS v m m' n h ∂(law ρ v m n)) / 2)) ≤
      ∫⁻ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ∂(law ρ v m' n) := by
  have := law_prob (ρ := ρ) (v := v) hm n
  have hL := llr_meas (v := v) hm hm' n
  set KL := ∫ h, llrS v m m' n h ∂(law ρ v m n)
  have h1 : ∫⁻ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ∂(law ρ v m' n) =
      ∫⁻ h, ENNReal.ofReal (Real.exp (-llrS v m m' n h / 2)) ∂(law ρ v m n) := by
    have hneg : Measurable fun h => ENNReal.ofReal (Real.exp (-llrS v m m' n h / 2)) :=
      (hL.neg.div_const 2).exp.ennreal_ofReal
    rw [change hv hm hm' n _ hneg]
    refine lintegral_congr fun h => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  rw [h1]
  by_cases he : Integrable (fun h => Real.exp (-llrS v m m' n h / 2)) (law ρ v m n)
  · rw [← ofReal_integral_eq_lintegral_ofReal he (Filter.Eventually.of_forall fun h => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlin : Integrable (fun h => Real.exp (-KL / 2) * (1 + (KL / 2 - llrS v m m' n h / 2)))
        (law ρ v m n) :=
      ((integrable_const _).add ((integrable_const _).sub (hi.div_const 2))).const_mul _
    calc Real.exp (-KL / 2) = ∫ h, Real.exp (-KL / 2) * (1 + (KL / 2 - llrS v m m' n h / 2))
          ∂(law ρ v m n) := by
          have i2 : Integrable (fun h => KL / 2 - llrS v m m' n h / 2) (law ρ v m n) :=
            (integrable_const _).sub (hi.div_const 2)
          rw [integral_const_mul, integral_add (integrable_const _) i2,
            integral_sub (integrable_const _) (hi.div_const 2)]
          simp [KL]
          rw [integral_div]; ring
      _ ≤ _ := integral_mono hlin he fun h => by
          have h2 := Real.add_one_le_exp (KL / 2 - llrS v m m' n h / 2)
          have h3 : Real.exp (-llrS v m m' n h / 2) =
              Real.exp (-KL / 2) * Real.exp (KL / 2 - llrS v m m' n h / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          show _ ≤ Real.exp (-llrS v m m' n h / 2)
          rw [h3]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  · have : ∫⁻ h, ENNReal.ofReal (Real.exp (-llrS v m m' n h / 2)) ∂(law ρ v m n) = ∞ := by
      by_contra hne
      exact he ((lintegral_ofReal_ne_top_iff_integrable
        (hL.neg.div_const 2).exp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => (Real.exp_pos _).le)).1 hne)
    rw [this]; exact le_top

/-- Total error at most `½` forces `KL ≥ log(4/3)`. -/
lemma kl_needed (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) (n : ℕ)
    (hi : Integrable (llrS v m m' n) (law ρ v m n)) {E : Set (Hist U n)} (hE : MeasurableSet E)
    (herr : (law ρ v m n).real E + (law ρ v m' n).real Eᶜ ≤ 1 / 2) :
    Real.log (4 / 3) ≤ ∫ h, llrS v m m' n h ∂(law ρ v m n) := by
  have h := le_cam (ρ := ρ) hv hm hm' n (Real.exp_nonneg _) (aff_kl hv hm hm' n hi) hE
  set s := (law ρ v m n).real E + (law ρ v m' n).real Eᶜ
  have h1 : Real.exp (-(∫ h, llrS v m m' n h ∂(law ρ v m n)) / 2) ^ 2 ≤ 3 / 4 := by nlinarith
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by norm_num)] at h1
  have h2 : Real.log (3 / 4) = -Real.log (4 / 3) := by rw [← Real.log_inv]; norm_num
  rw [h2] at h1; push_cast at h1; linarith
end chain

/-! ## The pooled barrier -/

/-- The class `𝒟_θ`: odd, `1`-Lipschitz, zero on `[-θ, θ]`. -/
structure Dead (θ : ℝ) (ψ : ℝ → ℝ) : Prop where
  odd : ∀ x, ψ (-x) = -ψ x
  lip : ∀ x y, |ψ x - ψ y| ≤ |x - y|
  zero : ∀ x, |x| ≤ θ → ψ x = 0

lemma Dead.cont {θ : ℝ} {ψ : ℝ → ℝ} (h : Dead θ ψ) : Continuous ψ := by
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at *; exact (h.lip y x).trans_lt hy

/-- Soft thresholding is in the class. -/
lemma dead_soft {θ : ℝ} (hθ : 0 ≤ θ) : Dead θ (fun x => V77KinkCurve.resp x θ θ) := by
  refine ⟨fun x => by unfold V77KinkCurve.resp; rw [neg_neg]; ring, fun x y => ?_, fun x hx => ?_⟩
  · unfold V77KinkCurve.resp
    rcases max_cases (x - θ) 0 with a | a <;> rcases max_cases (-x - θ) 0 with b | b <;>
      rcases max_cases (y - θ) 0 with c | c <;> rcases max_cases (-y - θ) 0 with d | d <;>
      rw [a.1, b.1, c.1, d.1, abs_le] <;> rcases abs_cases (x - y) with e | e <;> rw [e.1] <;>
      constructor <;> linarith [a.2, b.2, c.2, d.2, e.2]
  · have := abs_le.1 hx
    unfold V77KinkCurve.resp
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

/-- `σ²_{max,dom} = σ² max(‖h_Q‖₂², ‖k²‖₁² ‖h_x‖₂²)`, `h_Q = k¹ * h_x`. -/
noncomputable def σmax2 (a κ σ : ℝ) (k₁ k₂ : ℕ → ℝ) : ℝ :=
  σ ^ 2 * max (∑' l, conv k₁ (hx a κ k₁) l ^ 2) ((∑' i, k₂ i) ^ 2 * ∑' l, hx a κ k₁ l ^ 2)

/-- `π̄(θ) = min(1, 4 e^{-θ²/(2σ²_max)})`. -/
noncomputable def πbar (S θ : ℝ) : ℝ := min 1 (4 * Real.exp (-θ ^ 2 / (2 * S)))

section barrier
variable {a κ σ θ G : ℝ} {ψ : ℝ → ℝ} {k₁ k₂ : ℕ → ℝ}

lemma σmax2_pos (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hk₁ : ∀ i, 0 ≤ k₁ i) (s₁ : Summable k₁)
    (hS : a + κ * ∑' i, k₁ i < 1) (h0 : 0 < k₁ 0) :
    Summable (fun l => conv k₁ (hx a κ k₁) l ^ 2) ∧ 0 < σmax2 a κ σ k₁ k₂ := by
  have hh := hx_nonneg ha hκ.le hk₁
  have hs := (hx_summable ha hκ.le hk₁ s₁ hS).2
  have sc : Summable (fun l => conv k₁ (hx a κ k₁) l ^ 2) :=
    summable_of_sum_range_le (fun l => sq_nonneg _) (young hk₁ hh s₁ hs)
  refine ⟨sc, mul_pos (by positivity) (lt_max_of_lt_left ?_)⟩
  have h1 : 0 < conv k₁ (hx a κ k₁) 0 ^ 2 := by
    have : conv k₁ (hx a κ k₁) 0 = k₁ 0 := by simp [conv, hx]
    rw [this]; positivity
  exact h1.trans_le (sc.le_tsum 0 fun l _ => sq_nonneg _)

/-- **S-thm:nonlinear_ar_kinked_rigorous (ii), tail**, from rest, nonnegative weights. -/
theorem flow_tail (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hk₁ : ∀ i, 0 ≤ k₁ i)
    (hk₂ : ∀ i, 0 ≤ k₂ i) (s₁ : Summable k₁) (s₂ : Summable k₂) (hS : a + κ * ∑' i, k₁ i < 1)
    (h0 : 0 < k₁ 0) (hψ : Dead θ ψ) (hθ : 0 ≤ θ) (n : ℕ) :
    (nz (σ ^ 2).toNNReal n).real {e | θ < max |Q k₁ n (path (mm a κ ψ k₁) n e)|
      |Q k₂ n (path (mm a κ ψ k₁) n e)|} ≤ πbar (σmax2 a κ σ k₁ k₂) θ := by
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hh := hx_nonneg ha hκ.le hk₁
  have hs := (hx_summable ha hκ.le hk₁ s₁ hS).2
  obtain ⟨sc, hV⟩ := σmax2_pos (k₂ := k₂) ha hκ hσ hk₁ s₁ hS h0
  have hpm := path_meas (mm_meas (a := a) (κ := κ) (k := k₁) hψ.cont.measurable)
  have one : ∀ k' : ℕ → ℝ, (∀ i, 0 ≤ k' i) →
      (σ ^ 2 * ∑ l ∈ range n, conv k' (hx a κ k₁) l ^ 2 ≤ σmax2 a κ σ k₁ k₂) →
      (nz (σ ^ 2).toNNReal n).real {e | θ ≤ |Q k' n (path (mm a κ ψ k₁) n e)|} ≤
        2 * Real.exp (-θ ^ 2 / (2 * σmax2 a κ σ k₁ k₂)) := fun k' hk' hb => by
    have habs : (fun i => |k' i|) = k' := funext fun i => abs_of_nonneg (hk' i)
    refine tens_tail _ n (c := conv k' (hx a κ k₁)) (conv_nonneg hk' hh) ((Q_meas k' n).comp (hpm n))
      (fun e e' => ?_) (Q_mean hψ.cont.measurable hψ.odd _ k' n) hV (by rw [hvv]; exact hb) hθ
    have := lipQ ha hκ.le hk₁ hψ.lip k' n e e'
    rwa [habs] at this
  have b1 := one k₁ hk₁ (mul_le_mul_of_nonneg_left
    ((sc.sum_le_tsum _ fun l _ => sq_nonneg _).trans (le_max_left _ _)) (by positivity))
  have b2 := one k₂ hk₂ (mul_le_mul_of_nonneg_left
    ((young hk₂ hh s₂ hs n).trans (le_max_right _ _)) (by positivity))
  refine le_min measureReal_le_one ?_
  have hsub : {e | θ < max |Q k₁ n (path (mm a κ ψ k₁) n e)| |Q k₂ n (path (mm a κ ψ k₁) n e)|} ⊆
      {e | θ ≤ |Q k₁ n (path (mm a κ ψ k₁) n e)|} ∪ {e | θ ≤ |Q k₂ n (path (mm a κ ψ k₁) n e)|} :=
    fun e he => by
      rcases lt_max_iff.1 (show θ < max _ _ from he) with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by ring

/-- **S-thm:nonlinear_ar_kinked_rigorous (iii)**: per-period divergence, every `θ ≥ 0`.  `G` is any
positive bound on `‖Δk‖₁`. -/
theorem kl_pool (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hk₁ : ∀ i, 0 ≤ k₁ i)
    (hk₂ : ∀ i, 0 ≤ k₂ i) (s₁ : Summable k₁) (s₂ : Summable k₂) (hS : a + κ * ∑' i, k₁ i < 1)
    (h0 : 0 < k₁ 0) (hψ : Dead θ ψ) (hθ : 0 ≤ θ) (hG : 0 < G) (hΔ : ∑' i, |k₁ i - k₂ i| ≤ G) (n : ℕ) :
    MemLp (fun h => mm a κ ψ k₁ n h - mm a κ ψ k₂ n h) 2
      (law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₁) n) ∧
    (∫ h, (mm a κ ψ k₁ n h - mm a κ ψ k₂ n h) ^ 2
      ∂(law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₁) n)) / (2 * σ ^ 2) ≤
      κ ^ 2 * G ^ 2 * (∑' l, hx a κ k₁ l ^ 2) * (πbar (σmax2 a κ σ k₁ k₂) θ *
        (1 + Real.log (2 / πbar (σmax2 a κ σ k₁ k₂) θ))) := by
  set S := σmax2 a κ σ k₁ k₂
  set H := ∑' l, hx a κ k₁ l ^ 2
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hh := hx_nonneg ha hκ.le hk₁
  have hs := (hx_summable ha hκ.le hk₁ s₁ hS).2
  have hH : 0 < H := by
    have h1 : (0 : ℝ) < hx a κ k₁ 0 ^ 2 := by rw [hx]; norm_num
    exact h1.trans_le (hs.le_tsum 0 fun l _ => sq_nonneg _)
  have hmeas : ∀ k n, Measurable (mm a κ ψ k n) := fun k => mm_meas hψ.cont.measurable
  have hpm := path_meas (hmeas k₁)
  set ν := nz (σ ^ 2).toNNReal n
  set X := path (mm a κ ψ k₁) n
  set p := πbar S θ
  have hp : 0 < p := lt_min one_pos (by positivity)
  have hp1 : p ≤ 1 := min_le_left _ _
  set Z := fun e => Q (fun i => k₁ i - k₂ i) n (X e)
  have hZm : Measurable Z := (Q_meas _ n).comp (hpm n)
  set s := √(σ ^ 2 * (G ^ 2 * H))
  have hs2 : s ^ 2 = σ ^ 2 * (G ^ 2 * H) := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hdiff : ∀ h, Q (fun i => k₁ i - k₂ i) n h = Q k₁ n h - Q k₂ n h := fun h => by
    unfold Q; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have sΔ : Summable fun i => |k₁ i - k₂ i| := (s₁.sub s₂).abs
  have htail : ∀ t, 0 ≤ t → ν.real {e | t ≤ |Z e|} ≤ 2 * Real.exp (-t ^ 2 / (2 * s ^ 2)) :=
    fun t ht => by
      refine tens_tail _ n (conv_nonneg (fun i => abs_nonneg _) hh) hZm
        (fun e e' => lipQ ha hκ.le hk₁ hψ.lip _ n e e') (Q_mean hψ.cont.measurable hψ.odd _ _ n)
        (by positivity) ?_ ht
      rw [hvv, hs2]
      refine mul_le_mul_of_nonneg_left ((young (fun i => abs_nonneg _) hh sΔ hs n).trans ?_)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tsum_nonneg fun i => abs_nonneg _) hΔ 2) hH.le
  set A := {e | θ < max |Q k₁ n (X e)| |Q k₂ n (X e)|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((((Q_meas k₁ n).comp (hpm n)).abs).max (((Q_meas k₂ n).comp (hpm n)).abs))
  have hPA : ν.real A ≤ p := flow_tail ha hκ hσ hk₁ hk₂ s₁ s₂ hS h0 hψ hθ n
  have htr := trunc hZm hs0 hp (hp1.trans one_le_two) htail hA hPA
  set d := fun e => mm a κ ψ k₁ n (X e) - mm a κ ψ k₂ n (X e)
  have hdm : Measurable d := ((hmeas k₁ n).comp (hpm n)).sub ((hmeas k₂ n).comp (hpm n))
  have hpt : ∀ e, d e ^ 2 ≤ κ ^ 2 * A.indicator (fun e => Z e ^ 2) e := fun e => by
    have hd : d e = κ * (ψ (Q k₁ n (X e)) - ψ (Q k₂ n (X e))) := by simp only [d, mm]; ring
    rw [hd, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
    by_cases he : e ∈ A
    · rw [Set.indicator_of_mem he]
      simp only [Z]
      rw [hdiff, ← sq_abs, ← sq_abs (Q k₁ n (X e) - _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ.lip _ _) 2
    · rw [Set.indicator_of_notMem he]
      have h1 : max |Q k₁ n (X e)| |Q k₂ n (X e)| ≤ θ := not_lt.1 he
      rw [hψ.zero _ ((le_max_left _ _).trans h1), hψ.zero _ ((le_max_right _ _).trans h1)]; simp
  set B := 2 * s ^ 2 * p * (1 + Real.log (2 / p))
  have hB : 0 ≤ B := by
    have : 0 ≤ Real.log (2 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
    positivity
  have hlin : ∫⁻ e, ENNReal.ofReal (d e ^ 2) ∂ν ≤ ENNReal.ofReal (κ ^ 2 * B) := by
    calc _ ≤ ∫⁻ e, ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal (A.indicator (fun e => Z e ^ 2) e) ∂ν :=
          lintegral_mono fun e => by
            rw [← ENNReal.ofReal_mul (sq_nonneg κ)]; exact ENNReal.ofReal_le_ofReal (hpt e)
      _ = ENNReal.ofReal (κ ^ 2) * ∫⁻ e, ENNReal.ofReal (A.indicator (fun e => Z e ^ 2) e) ∂ν :=
          lintegral_const_mul _ (((hZm.pow_const 2).indicator hA).ennreal_ofReal)
      _ ≤ ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal B := by gcongr
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg κ)).symm
  have hd2 : Integrable (fun e => d e ^ 2) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hdm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun e => sq_nonneg _)).1 (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  have hmap := law_eq_map (hmeas k₁) (σ ^ 2).toNNReal n
  have hfm : Measurable fun h => mm a κ ψ k₁ n h - mm a κ ψ k₂ n h := (hmeas k₁ n).sub (hmeas k₂ n)
  constructor
  · rw [hmap, memLp_map_measure_iff hfm.aestronglyMeasurable (hpm n).aemeasurable]
    exact (memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).2 hd2
  · rw [hmap, integral_map (hpm n).aemeasurable (hfm.pow_const 2).aestronglyMeasurable]
    have h1 : ∫ e, d e ^ 2 ∂ν ≤ κ ^ 2 * B := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun e => sq_nonneg _)
        (hdm.pow_const 2).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    simp only [B, hs2]; ring

/-- **The pooled sample-size barrier, non-asymptotic, for general kernels.** -/
theorem pooled_barrier (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hk₁ : ∀ i, 0 ≤ k₁ i)
    (hk₂ : ∀ i, 0 ≤ k₂ i) (s₁ : Summable k₁) (s₂ : Summable k₂) (hS : a + κ * ∑' i, k₁ i < 1)
    (h0 : 0 < k₁ 0) (hψ : Dead θ ψ) (hθ : 0 ≤ θ)
    (hθ2 : 2 * Real.log 4 * σmax2 a κ σ k₁ k₂ ≤ θ ^ 2)
    (hG : 0 < G) (hΔ : ∑' i, |k₁ i - k₂ i| ≤ G) (n : ℕ) {E : Set (Hist Unit n)}
    (hE : MeasurableSet E)
    (herr : (law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₁) n).real E +
      (law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₂) n).real Eᶜ ≤ 1 / 2) :
    Real.log (4 / 3) ≤ n * (4 * κ ^ 2 * G ^ 2 * (∑' l, hx a κ k₁ l ^ 2) *
      (θ ^ 2 / σmax2 a κ σ k₁ k₂) * Real.exp (-θ ^ 2 / (2 * σmax2 a κ σ k₁ k₂))) := by
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have h0 : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hvv, h] at h0; simp at h0
  have hV := (σmax2_pos (k₂ := k₂) ha hκ hσ hk₁ s₁ hS h0).2
  have hkl := fun i => kl_pool ha hκ hσ hk₁ hk₂ s₁ s₂ hS h0 hψ hθ hG hΔ i
  have hmeas : ∀ k n, Measurable (mm a κ ψ k n) := fun k => mm_meas hψ.cont.measurable
  obtain ⟨hi, hsum⟩ := kl_sum (ρ := Measure.dirac ()) hv (hmeas k₁) (hmeas k₂) (fun i => (hkl i).1) n
  have hneed := kl_needed (ρ := Measure.dirac ()) hv (hmeas k₁) (hmeas k₂) n hi hE herr
  rw [hsum, hvv] at hneed
  refine hneed.trans ((sum_le_sum fun i _ => (hkl i).2).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  set S := σmax2 a κ σ k₁ k₂
  set H := ∑' l, hx a κ k₁ l ^ 2
  have hH : 0 ≤ H := tsum_nonneg fun l => sq_nonneg _
  -- `π̄ = 4 e^{-θ²/(2S)}` here
  have hx1 : Real.log 4 ≤ θ ^ 2 / (2 * S) := by rw [le_div_iff₀ (by positivity)]; linarith
  have he : 4 * Real.exp (-θ ^ 2 / (2 * S)) ≤ 1 := by
    rw [neg_div, Real.exp_neg]
    have : (4 : ℝ) ≤ Real.exp (θ ^ 2 / (2 * S)) := by
      rw [← Real.log_le_iff_le_exp (by norm_num)]; exact hx1
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact this
  have hpi : πbar S θ = 4 * Real.exp (-θ ^ 2 / (2 * S)) := min_eq_right he
  have hlog : 1 + Real.log (2 / πbar S θ) ≤ θ ^ 2 / S := by
    have e1 : 2 / πbar S θ = Real.exp (θ ^ 2 / (2 * S)) / 2 := by
      rw [hpi, neg_div, Real.exp_neg]; field_simp; norm_num
    rw [e1, Real.log_div (Real.exp_ne_zero _) two_ne_zero, Real.log_exp]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_gt_d9
    have : θ ^ 2 / S = 2 * (θ ^ 2 / (2 * S)) := by field_simp
    rw [this]; rw [h4] at hx1; linarith
  calc _ ≤ κ ^ 2 * G ^ 2 * H * (4 * Real.exp (-θ ^ 2 / (2 * S)) * (θ ^ 2 / S)) := by
        rw [← hpi]
        have : 0 ≤ πbar S θ := le_min zero_le_one (by positivity)
        gcongr
    _ = _ := by ring
end barrier

/-! ## The Gauss--Radau pair -/

/-- `Σ_{j ≥ n} C(m,j) r^{m-j} δ^j`, by Pascal's rule. -/
def rem (r δ : ℝ) : ℕ → ℕ → ℝ
  | 0, m => (r + δ) ^ m
  | _ + 1, 0 => 0
  | n + 1, m + 1 => r * rem r δ (n + 1) m + δ * rem r δ n m

lemma rem_nonneg {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) : ∀ n m, 0 ≤ rem r δ n m
  | 0, m => by rw [rem]; positivity
  | _ + 1, 0 => by rw [rem]
  | n + 1, m + 1 => by
    rw [rem]
    exact add_nonneg (mul_nonneg hr (rem_nonneg hr hδ (n + 1) m)) (mul_nonneg hδ (rem_nonneg hr hδ n m))

open Polynomial in
/-- `(r + δt)^m` is a polynomial of degree `< n` in `t` up to `rem r δ n m`, `|t| ≤ 1`. -/
lemma taylor {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) : ∀ n m, ∃ T : ℝ[X], T.natDegree ≤ n - 1 ∧
    ∀ t : ℝ, |t| ≤ 1 → |(r + δ * t) ^ m - T.eval t| ≤ rem r δ n m
  | 0, m => ⟨0, by simp, fun t ht => by
      rw [eval_zero, sub_zero, abs_pow, rem]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) m
      rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg hδ]
      nlinarith⟩
  | n + 1, 0 => ⟨1, by simp, fun t _ => by simp [rem]⟩
  | n + 1, m + 1 => by
    obtain ⟨T₁, d₁, h₁⟩ := taylor hr hδ (n + 1) m
    obtain ⟨T₀, d₀, h₀⟩ := taylor hr hδ n m
    rcases n with _ | n
    · -- degree bound `0`: use the constant part only
      refine ⟨C r * T₁, (natDegree_C_mul_le _ _).trans d₁, fun t ht => ?_⟩
      have a₁ := h₁ t ht
      have a₂ : |(r + δ * t) ^ m| ≤ rem r δ 0 m := by
        rw [abs_pow, rem]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) m
        rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg hδ]
        nlinarith
      rw [eval_mul, eval_C, rem]
      have e : (r + δ * t) ^ (m + 1) - r * T₁.eval t =
          r * ((r + δ * t) ^ m - T₁.eval t) + δ * (t * (r + δ * t) ^ m) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left a₁ hr
      · rw [abs_mul, abs_of_nonneg hδ, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ hδ
        exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans a₂
    · refine ⟨C r * T₁ + C δ * (X * T₀), ?_, fun t ht => ?_⟩
      · refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans d₁)
          ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
        have := natDegree_X_le (R := ℝ); omega
      · have a₁ := h₁ t ht
        have a₀ := h₀ t ht
        rw [rem]
        have e : (r + δ * t) ^ (m + 1) - (C r * T₁ + C δ * (X * T₀)).eval t =
            r * ((r + δ * t) ^ m - T₁.eval t) + δ * (t * ((r + δ * t) ^ m - T₀.eval t)) := by
          simp only [eval_add, eval_mul, eval_C, eval_X]; ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left a₁ hr
        · rw [abs_mul, abs_of_nonneg hδ, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ hδ
          exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans a₀

lemma rem_sum {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (h1 : r + δ < 1) : ∀ n M,
    ∑ m ∈ range M, rem r δ n m ≤ (δ / (1 - r)) ^ n * (1 / (1 - r - δ)) := by
  have hq : 0 < 1 - r - δ := by linarith
  have hr1 : 0 < 1 - r := by linarith
  intro n
  induction n with
  | zero =>
    intro M
    rw [pow_zero, one_mul]
    simp only [rem]
    have hs := summable_geometric_of_lt_one (by linarith : 0 ≤ r + δ) h1
    refine (hs.sum_le_tsum _ fun i _ => by positivity).trans (le_of_eq ?_)
    rw [tsum_geometric_of_lt_one (by linarith) h1, one_div]; congr 1; ring
  | succ n ih =>
    intro M
    rcases M with _ | M
    · simp; positivity
    · have hmono : ∑ m ∈ range M, rem r δ (n + 1) m ≤ ∑ m ∈ range (M + 1), rem r δ (n + 1) m :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M)) fun i _ _ => rem_nonneg hr hδ _ _
      have e : ∑ m ∈ range (M + 1), rem r δ (n + 1) m =
          r * ∑ m ∈ range M, rem r δ (n + 1) m + δ * ∑ m ∈ range M, rem r δ n m := by
        rw [sum_range_succ']; simp only [rem]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_zero]
      have h2 : (1 - r) * ∑ m ∈ range (M + 1), rem r δ (n + 1) m ≤
          δ * ((δ / (1 - r)) ^ n * (1 / (1 - r - δ))) := by
        have := mul_le_mul_of_nonneg_left hmono hr
        have := mul_le_mul_of_nonneg_left (ih M) hδ
        linarith
      rw [pow_succ]
      rw [← le_div_iff₀' hr1] at h2
      refine h2.trans (le_of_eq ?_); field_simp

/-- Kernel `k_m = Σᵢ W ωᵢ (r_c + Δη tᵢ)^m` of the affine image of a rule. -/
noncomputable def ker {K : ℕ} (W rc Δ : ℝ) (w t : Fin K → ℝ) (m : ℕ) : ℝ :=
  ∑ i, W * w i * (rc + Δ * t i) ^ m

section pair
open V77Quad
variable {K : ℕ} {W rc Δ : ℝ}

lemma ker_nonneg (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hrc : Δ ≤ rc) {w t : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) : 0 ≤ ker W rc Δ w t m := by
  refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg hW (hw i)) (pow_nonneg ?_ m)
  nlinarith [(ht i).1]

lemma ker_summable (hΔ : 0 ≤ Δ) (hrc : Δ ≤ rc) (h1 : rc + Δ < 1) {w t : Fin K → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) : Summable (ker W rc Δ w t) := by
  refine summable_sum fun i _ => (summable_geometric_of_lt_one ?_ ?_).mul_left _
  · nlinarith [(ht i).1]
  · nlinarith [(ht i).2]

/-- Total feedback of either market is at most `W/(1 - r_c - Δη)`. -/
lemma ker_tsum (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hrc : Δ ≤ rc) (h1 : rc + Δ < 1) {w t : Fin K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑' m, ker W rc Δ w t m ≤ W / (1 - rc - Δ) := by
  have hr0 : ∀ i, 0 ≤ rc + Δ * t i := fun i => by nlinarith [(ht i).1]
  have hr1 : ∀ i, rc + Δ * t i ≤ rc + Δ := fun i => by nlinarith [(ht i).2]
  have hg := fun i => summable_geometric_of_lt_one (hr0 i) ((hr1 i).trans_lt h1)
  unfold ker
  rw [Summable.tsum_finsetSum fun i _ => (hg i).mul_left _]
  calc _ = ∑ i, W * w i * (1 - (rc + Δ * t i))⁻¹ := sum_congr rfl fun i _ => by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (hr0 i) ((hr1 i).trans_lt h1)]
    _ ≤ ∑ i, W * w i * (1 - rc - Δ)⁻¹ := sum_le_sum fun i _ => by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW (hw i))
        exact inv_anti₀ (by linarith) (by linarith [hr1 i])
    _ = _ := by rw [← sum_mul, ← mul_sum, hs, mul_one, div_eq_mul_inv]

/-- **`‖Δk‖₁ ≤ (2W/(1-r_c-Δη)) (Δη/(1-r_c))^{2K-1}`** for the Gauss and Radau markets. -/
theorem kernel_gap (hK : 2 ≤ K) (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hrc : Δ ≤ rc) (h1 : rc + Δ < 1)
    (R : Gauss K) (R' : Radau K) :
    ∑' m, |ker W rc Δ R.w R.t m - ker W rc Δ R'.w R'.t m| ≤
      2 * W / (1 - rc - Δ) * (Δ / (1 - rc)) ^ (2 * K - 1) := by
  have hr : 0 ≤ rc := hΔ.trans hrc
  have hpt : ∀ m, |ker W rc Δ R.w R.t m - ker W rc Δ R'.w R'.t m| ≤
      2 * W * rem rc Δ (2 * K - 1) m := fun m => by
    obtain ⟨T, hT, hTe⟩ := taylor hr hΔ (2 * K - 1) m
    have g1 := R.exact' T (by omega)
    have g2 := R'.exact' T (by omega)
    have part : ∀ {w t : Fin K → ℝ}, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) → ∑ i, w i * T.eval (t i) = avg T →
        |ker W rc Δ w t m - W * avg T| ≤ W * rem rc Δ (2 * K - 1) m := by
      intro w t hw hs ht he
      have : ker W rc Δ w t m - W * avg T =
          W * ∑ i, w i * ((rc + Δ * t i) ^ m - T.eval (t i)) := by
        unfold ker
        rw [← he, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this, abs_mul, abs_of_nonneg hW]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hW
      calc _ ≤ ∑ i, w i * rem rc Δ (2 * K - 1) m := sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hw i)]
            exact mul_le_mul_of_nonneg_left (hTe _ (abs_le.2 (ht i))) (hw i)
        _ = _ := by rw [← sum_mul, hs, one_mul]
    have b1 := part (fun i => (R.w_pos hK (by omega) i).le) R.w_sum R.mem g1
    have b2 := part (fun i => (R'.toRule.w_pos hK le_rfl i).le) R'.toRule.w_sum R'.mem g2
    have := abs_sub_le (ker W rc Δ R.w R.t m) (W * avg T) (ker W rc Δ R'.w R'.t m)
    rw [abs_sub_comm (W * avg T)] at this
    linarith
  refine Real.tsum_le_of_sum_range_le (fun m => abs_nonneg _) fun M => ?_
  calc _ ≤ ∑ m ∈ range M, 2 * W * rem rc Δ (2 * K - 1) m := sum_le_sum fun m _ => hpt m
    _ = 2 * W * ∑ m ∈ range M, rem rc Δ (2 * K - 1) m := by rw [mul_sum]
    _ ≤ 2 * W * ((Δ / (1 - rc)) ^ (2 * K - 1) * (1 / (1 - rc - Δ))) :=
        mul_le_mul_of_nonneg_left (rem_sum hr hΔ h1 _ M) (by positivity)
    _ = _ := by ring

/-- **eq:conservation_sample_barrier.**  `K ≥ 2`, `M₁`, `M₂` the affine images of the Gauss and left
Radau rules, total weight `W`, memory rates in `[r_c - Δη, r_c + Δη] ⊂ [0, r̄]`, `r̄ < 1`.  There is
`C > 0` depending only on `(K, r_c, W, r̄)` such that for every stable market, every pooled deadband
map in `𝒟_θ` with `θ ≥ σ_max √(2 ln 4)`, and every test on `n` prices recorded from rest with total
error at most `½`, `n` is at least `C` times the printed expression. -/
theorem conservation_sample_barrier (K : ℕ) (hK : 2 ≤ K) {W rc rbar : ℝ} (hW : 0 < W) (hrc : 0 < rc)
    (hrbar : rbar < 1) (hle : rc ≤ rbar) : ∃ C : ℝ, 0 < C ∧
    ∀ (R : Gauss K) (R' : Radau K) (Δ a κ σ θ : ℝ) (ψ : ℝ → ℝ), 0 < Δ → Δ < rc → rc + Δ ≤ rbar →
      0 ≤ a → 0 < κ → 0 < σ → a + κ * W / (1 - rc - Δ) < 1 → Dead θ ψ →
      let k₁ := ker W rc Δ R.w R.t
      let k₂ := ker W rc Δ R'.w R'.t
      let S := σmax2 a κ σ k₁ k₂
      √S * √(2 * Real.log 4) ≤ θ →
      ∀ (n : ℕ) (E : Set (Hist Unit n)), MeasurableSet E →
        (law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₁) n).real E +
          (law (Measure.dirac ()) (σ ^ 2).toNNReal (mm a κ ψ k₂) n).real Eᶜ ≤ 1 / 2 →
        C * ((κ ^ 2)⁻¹ * (∑' l, hx a κ k₁ l ^ 2)⁻¹ * S * (θ ^ 2)⁻¹ * Real.exp (θ ^ 2 / (2 * S)) *
          (Δ ^ (4 * K - 2))⁻¹) ≤ n := by
  have hr1 : 0 < 1 - rbar := by linarith
  have hr2 : 0 < 1 - rc := by linarith
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨Real.log (4 / 3) / 4 * ((1 - rbar) / (2 * W)) ^ 2 * (1 - rc) ^ (4 * K - 2), by positivity, ?_⟩
  intro R R' Δ a κ σ θ ψ hΔ hΔrc hΔr ha hκ hσ hS hψ k₁ k₂ S hθ n E hE herr
  have h1 : rc + Δ < 1 := by linarith
  have hw1 := fun i => (R.w_pos hK (by omega) i).le
  have hw2 := fun i => (R'.toRule.w_pos hK le_rfl i).le
  have hk₁ := ker_nonneg hW.le hΔ.le hΔrc.le hw1 R.mem
  have hk₂ := ker_nonneg hW.le hΔ.le hΔrc.le hw2 R'.mem
  have s₁ : Summable k₁ := ker_summable hΔ.le hΔrc.le h1 R.mem
  have s₂ : Summable k₂ := ker_summable hΔ.le hΔrc.le h1 R'.mem
  have hS' : a + κ * ∑' i, k₁ i < 1 := by
    have := mul_le_mul_of_nonneg_left (ker_tsum hW.le hΔ.le hΔrc.le h1 hw1 R.w_sum R.mem) hκ.le
    rw [← mul_div_assoc] at this; linarith
  have h0 : 0 < k₁ 0 := by
    have : k₁ 0 = W := by
      simp only [k₁, ker, pow_zero, mul_one]; rw [← mul_sum, R.w_sum, mul_one]
    rw [this]; exact hW
  have hSp : 0 < S := (σmax2_pos (k₂ := k₂) ha hκ hσ hk₁ s₁ hS' h0).2
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hθ2 : 2 * Real.log 4 * S ≤ θ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hθ 2
    rw [mul_pow, Real.sq_sqrt hSp.le, Real.sq_sqrt (by positivity)] at this; linarith
  set G := 2 * W / (1 - rbar) * (Δ / (1 - rc)) ^ (2 * K - 1)
  have hG : 0 < G := by positivity
  have hgap : ∑' i, |k₁ i - k₂ i| ≤ G := by
    refine (kernel_gap hK hW.le hΔ.le hΔrc.le h1 R R').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hr1 (by linarith)
  have key := pooled_barrier ha hκ hσ hk₁ hk₂ s₁ s₂ hS' h0 hψ hθ0.le hθ2 hG hgap n hE herr
  change Real.log (4 / 3) ≤ n * (4 * κ ^ 2 * G ^ 2 * _ * (θ ^ 2 / S) * Real.exp (-θ ^ 2 / (2 * S))) at key
  set H := ∑' l, hx a κ k₁ l ^ 2
  have hH : 0 < H := by
    have h2 : (0 : ℝ) < hx a κ k₁ 0 ^ 2 := by rw [hx]; norm_num
    exact h2.trans_le ((hx_summable ha hκ.le hk₁ s₁ hS').2.le_tsum 0 fun l _ => sq_nonneg _)
  have hG2 : G ^ 2 = (2 * W / (1 - rbar)) ^ 2 * (Δ ^ (4 * K - 2) / (1 - rc) ^ (4 * K - 2)) := by
    simp only [G]
    rw [mul_pow, ← pow_mul, show (2 * K - 1) * 2 = 4 * K - 2 by omega, div_pow Δ]
  rw [hG2, neg_div, Real.exp_neg] at key
  have hexp := Real.exp_pos (θ ^ 2 / (2 * S))
  have hΔp : 0 < Δ ^ (4 * K - 2) := by positivity
  have hrp : 0 < (1 - rc) ^ (4 * K - 2) := by positivity
  generalize Real.exp (θ ^ 2 / (2 * S)) = e at *
  generalize Δ ^ (4 * K - 2) = D at *
  generalize (1 - rc) ^ (4 * K - 2) = P at *
  have e1 : (n : ℝ) * (4 * κ ^ 2 * ((2 * W / (1 - rbar)) ^ 2 * (D / P)) * H * (θ ^ 2 / S) * e⁻¹) =
      n / (((1 - rbar) / (2 * W)) ^ 2 * P / 4 * ((κ ^ 2)⁻¹ * H⁻¹ * S * (θ ^ 2)⁻¹ * e * D⁻¹)) := by
    field_simp
  rw [e1, le_div_iff₀ (by positivity)] at key
  refine le_trans (le_of_eq ?_) key
  ring
end pair
end V77Cons

