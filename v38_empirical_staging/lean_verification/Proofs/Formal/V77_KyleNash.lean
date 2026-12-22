import Mathlib

/-!
# `thm:kyle_nash_endogenous` (i)–(iii) (Online Supplement)

One period, `N` informed desks, value `v`, noise `u` independent of `v`, linear price `p = λ y`,
`y = N β v + u`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace V77Kyle

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional expected profit of a desk that sees `v = v0` and trades `x` when the other desks' flow is `X`,
under the quadratic fee `c x²/2`. (`u` is independent of `v`, so its conditional law is its law.) -/
noncomputable def deskObj (P : Measure Ω) (u : Ω → ℝ) (lam c v0 X x : ℝ) : ℝ :=
  ∫ ω, (v0 - lam * (x + X + u ω)) * x ∂P - c / 2 * x ^ 2

lemma deskObj_eq {u : Ω → ℝ} (hu : Integrable u P) (hu0 : ∫ ω, u ω ∂P = 0) (lam c v0 X x : ℝ) :
    deskObj P u lam c v0 X x = (v0 - lam * X) * x - (lam + c / 2) * x ^ 2 := by
  unfold deskObj
  have e : (fun ω => (v0 - lam * (x + X + u ω)) * x)
      = fun ω => (v0 - lam * (x + X)) * x - lam * x * u ω := by funext ω; ring
  have h0 : ∫ ω, lam * x * u ω ∂P = 0 := by rw [integral_const_mul, hu0, mul_zero]
  rw [e, integral_sub (integrable_const _) (hu.const_mul _), h0]
  simp; ring

/-- **(i), desk problem.** For `λ > 0`, `c ≥ 0`: the objective is strictly concave with second derivative
`-(2λ + c)`, its unique maximizer is `(v0 - λX)/(2λ + c)`, and the symmetric linear strategy `x = β v`
(others trade `(N-1) β v`) is a best response at every `v0` iff `((N+1)λ + c) β = 1`. The solution
`β = 1/((N+1)λ + c)` is strictly positive. -/
theorem kyle_i_desk {u : Ω → ℝ} (hu : Integrable u P) (hu0 : ∫ ω, u ω ∂P = 0) {lam c : ℝ}
    (hl : 0 < lam) (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    (∀ v0 X, StrictConcaveOn ℝ univ (deskObj P u lam c v0 X)) ∧
    (∀ v0 X x, iteratedDeriv 2 (deskObj P u lam c v0 X) x = -(2 * lam + c)) ∧ -(2 * lam + c) < 0 ∧
    (∀ v0 X x, (∀ y, deskObj P u lam c v0 X y ≤ deskObj P u lam c v0 X x) ↔
      x = (v0 - lam * X) / (2 * lam + c)) ∧
    (∀ β, (∀ v0 y, deskObj P u lam c v0 ((N - 1) * (β * v0)) y
        ≤ deskObj P u lam c v0 ((N - 1) * (β * v0)) (β * v0)) ↔ ((N + 1) * lam + c) * β = 1) ∧
    0 < 1 / ((N + 1) * lam + c) := by
  have hk : 0 < 2 * lam + c := by linarith
  have hmax : ∀ v0 X x, (∀ y, deskObj P u lam c v0 X y ≤ deskObj P u lam c v0 X x) ↔
      x = (v0 - lam * X) / (2 * lam + c) := by
    intro v0 X x
    simp only [deskObj_eq hu hu0]
    set A := v0 - lam * X
    have hid : ∀ y, (A * (A / (2 * lam + c)) - (lam + c / 2) * (A / (2 * lam + c)) ^ 2)
        - (A * y - (lam + c / 2) * y ^ 2) = (lam + c / 2) * (y - A / (2 * lam + c)) ^ 2 := by
      intro y; field_simp; ring
    constructor
    · intro h
      have h1 := h (A / (2 * lam + c))
      have h2 := hid x
      have h3 : (x - A / (2 * lam + c)) ^ 2 ≤ 0 := by
        by_contra hcon; push Not at hcon
        have := mul_pos (by linarith : 0 < lam + c / 2) hcon
        linarith
      have h4 : x - A / (2 * lam + c) = 0 :=
        (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
      linarith
    · rintro rfl y
      have := hid y
      have h2 : 0 ≤ (lam + c / 2) * (y - A / (2 * lam + c)) ^ 2 := by positivity
      linarith
  have hfun : ∀ v0 X, deskObj P u lam c v0 X
      = fun x => (v0 - lam * X) * x - (lam + c / 2) * x ^ 2 := fun v0 X =>
    funext fun x => deskObj_eq hu hu0 lam c v0 X x
  refine ⟨fun v0 X => ?_, fun v0 X x => ?_, by linarith, hmax, fun β => ?_, by positivity⟩
  · rw [hfun]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    have : 0 < (lam + c / 2) * (a * b * (x - y) ^ 2) := by
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hxy); positivity
    simp only [smul_eq_mul]
    subst hb'
    nlinarith
  · rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun x => (v0 - lam * X) * x - (lam + c / 2) * x ^ 2)
        = fun x => (v0 - lam * X) - (2 * lam + c) * x := by
      funext y
      have h := ((hasDerivAt_id y).const_mul (v0 - lam * X)).sub
        ((hasDerivAt_pow 2 y).const_mul (lam + c / 2))
      exact HasDerivAt.deriv (h.congr_deriv (by simp; ring))
    rw [h1]
    have h2 := ((hasDerivAt_id x).const_mul (2 * lam + c)).const_sub (v0 - lam * X)
    exact HasDerivAt.deriv (h2.congr_deriv (by simp))
  · simp only [hmax]
    constructor
    · intro h
      have h1 := h 1
      rw [eq_div_iff hk.ne'] at h1
      linarith
    · intro h v0
      rw [eq_div_iff hk.ne']
      linear_combination v0 * h

/-- **Market-maker zero profit.** With `y = N β v + u`, `v, u` independent, mean zero, square-integrable, the
regression slope `E[v y]/E[y²]` is `Nβσ_v²/(N²β²σ_v² + σ_u²)`. -/
theorem kyle_slope {v u : Ω → ℝ} (hv : MemLp v 2 P) (hu : MemLp u 2 P) (hind : IndepFun v u P)
    (hv0 : ∫ ω, v ω ∂P = 0) (hu0 : ∫ ω, u ω ∂P = 0) (b : ℝ) :
    ∫ ω, v ω * (b * v ω + u ω) ∂P = b * variance v P ∧
    ∫ ω, (b * v ω + u ω) ^ 2 ∂P = b ^ 2 * variance v P + variance u P := by
  have hvv : variance v P = ∫ ω, v ω ^ 2 ∂P := variance_of_integral_eq_zero hv.aemeasurable hv0
  have huu : variance u P = ∫ ω, u ω ^ 2 ∂P := variance_of_integral_eq_zero hu.aemeasurable hu0
  have hvu : ∫ ω, v ω * u ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hv.aestronglyMeasurable hu.aestronglyMeasurable, hv0,
      zero_mul]
  have i1 := hv.integrable_sq
  have i2 := hu.integrable_sq
  have i3 : Integrable (fun ω => v ω * u ω) P := hv.integrable_mul hu
  constructor
  · have e : (fun ω => v ω * (b * v ω + u ω)) = fun ω => b * v ω ^ 2 + v ω * u ω := by
      funext ω; ring
    rw [e, integral_add (i1.const_mul b) i3, integral_const_mul, hvu, hvv, add_zero]
  · have e : (fun ω => (b * v ω + u ω) ^ 2)
        = fun ω => b ^ 2 * v ω ^ 2 + (2 * b * (v ω * u ω) + u ω ^ 2) := by funext ω; ring
    have i4 : Integrable (fun ω => 2 * b * (v ω * u ω) + u ω ^ 2) P := (i3.const_mul _).add i2
    rw [e, integral_add (i1.const_mul _) i4,
      integral_add (i3.const_mul _) i2, integral_const_mul, integral_const_mul, hvu, hvv, huu]
    ring

/-- **Global Bayesian optimality under Gaussian `(v, u)`.** `E[v | y] = λ y` a.s. with
`λ = bσ_v²/(b²σ_v² + σ_u²)`, `y = b v + u`: linear pricing is exact zero-profit pricing. -/
theorem kyle_bayes {v u : Ω → ℝ} (hvm : Measurable v) (hum : Measurable u)
    (hv : HasGaussianLaw v P) (hu : HasGaussianLaw u P)
    (hind : IndepFun v u P) (hv0 : ∫ ω, v ω ∂P = 0) (hu0 : ∫ ω, u ω ∂P = 0) (b : ℝ)
    (hpos : 0 < b ^ 2 * variance v P + variance u P) :
    P[v | MeasurableSpace.comap (fun ω => b * v ω + u ω) inferInstance]
      =ᵐ[P] fun ω => b * variance v P / (b ^ 2 * variance v P + variance u P) * (b * v ω + u ω) := by
  set y : Ω → ℝ := fun ω => b * v ω + u ω with hy
  set l := b * variance v P / (b ^ 2 * variance v P + variance u P) with hl
  have hym : Measurable y := (hvm.const_mul b).add hum
  have hv2 := hv.memLp_two
  have hu2 := hu.memLp_two
  have hy2 : MemLp y 2 P := (hv2.const_mul b).add hu2
  obtain ⟨s1, s2⟩ := kyle_slope hv2 hu2 hind hv0 hu0 b
  have hyint : ∫ ω, y ω ∂P = 0 := by
    rw [hy, integral_add ((hv2.integrable (by norm_num)).const_mul b) (hu2.integrable (by norm_num)),
      integral_const_mul, hv0, hu0]; simp
  set e : Ω → ℝ := fun ω => v ω - l * y ω with he
  have hem : Measurable e := hvm.sub (hym.const_mul l)
  have he2 : MemLp e 2 P := hv2.sub (hy2.const_mul l)
  have heint : ∫ ω, e ω ∂P = 0 := by
    rw [he, integral_sub (hv2.integrable (by norm_num)) ((hy2.integrable (by norm_num)).const_mul l),
      integral_const_mul, hv0, hyint]; simp
  -- `(e, y)` is jointly Gaussian and uncorrelated
  have hpair : HasGaussianLaw (fun ω => (v ω, u ω)) P := hind.hasGaussianLaw hv hu
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((1 - l * b) • ContinuousLinearMap.fst ℝ ℝ ℝ - l • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hey : HasGaussianLaw (fun ω => (e ω, y ω)) P := by
    have h := hpair.map_fun L
    have e1 : (fun ω => L (v ω, u ω)) = fun ω => (e ω, y ω) := by
      funext ω
      simp only [L, he, hy, ContinuousLinearMap.prod_apply, Prod.mk.injEq]
      constructor <;> simp <;> ring
    rwa [e1] at h
  have hcov : cov[e, y; P] = 0 := by
    rw [covariance_eq_sub he2 hy2, heint, zero_mul, sub_zero]
    have e1 : (e * y) = fun ω => v ω * (b * v ω + u ω) - l * (b * v ω + u ω) ^ 2 := by
      funext ω; simp only [Pi.mul_apply, he, hy]; ring
    have i5 : Integrable (fun ω => v ω * (b * v ω + u ω)) P := hv2.integrable_mul hy2
    have i6 : Integrable (fun ω => l * (b * v ω + u ω) ^ 2) P := hy2.integrable_sq.const_mul l
    rw [e1, integral_sub i5 i6, integral_const_mul, s1, s2, hl, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hIe : IndepFun e y P := hey.indepFun_of_covariance_eq_zero hcov
  have hmle : MeasurableSpace.comap y inferInstance ≤ mΩ := hym.comap_le
  have hyM : StronglyMeasurable[MeasurableSpace.comap y inferInstance] y := (comap_measurable y).stronglyMeasurable
  have h1 : P[e | MeasurableSpace.comap y inferInstance] =ᵐ[P] fun _ => P[e] :=
    condExp_indep_eq hem.comap_le hmle (comap_measurable e).stronglyMeasurable hIe
  have h2 : P[fun ω => l * y ω | MeasurableSpace.comap y inferInstance] = fun ω => l * y ω :=
    condExp_of_stronglyMeasurable hmle (hyM.const_mul l) ((hy2.integrable (by norm_num)).const_mul l)
  have h3 : v = e + fun ω => l * y ω := by funext ω; simp [he]
  have h4 := condExp_add (he2.integrable (by norm_num)) ((hy2.integrable (by norm_num)).const_mul l)
    (MeasurableSpace.comap y inferInstance)
    (μ := P)
  rw [← h3, h2] at h4
  filter_upwards [h4, h1] with ω h5 h6
  rw [h5, Pi.add_apply, h6, heint, zero_add]

/-- **(i), equilibrium equation.** With `β = 1/((N+1)λ+c)`, zero profit is equivalent to the cleared-denominator
equation. -/
theorem kyle_i_equation {lam c sv su : ℝ} {N : ℕ} (hsu : 0 < su) (hsv : 0 < sv)
    (hD : 0 < (N + 1) * lam + c) :
    lam = N * (1 / ((N + 1) * lam + c)) * sv
        / (N ^ 2 * (1 / ((N + 1) * lam + c)) ^ 2 * sv + su) ↔
      lam * (N ^ 2 * sv + ((N + 1) * lam + c) ^ 2 * su) = N * ((N + 1) * lam + c) * sv := by
  set D := (N + 1) * lam + c
  have h1 : 0 < N ^ 2 * (1 / D) ^ 2 * sv + su := by positivity
  rw [eq_div_iff h1.ne']
  have e : N ^ 2 * (1 / D) ^ 2 * sv + su = (N ^ 2 * sv + D ^ 2 * su) / D ^ 2 := by field_simp
  rw [e, mul_div_assoc', div_eq_iff (by positivity)]
  constructor <;> intro h
  · rw [h]; field_simp
  · rw [h]; field_simp

/-- The equilibrium equation of part (i). -/
def KyleEq (N : ℕ) (sv su c lam : ℝ) : Prop :=
  lam * (N ^ 2 * sv + ((N + 1) * lam + c) ^ 2 * su) = N * ((N + 1) * lam + c) * sv

lemma kyle_param {N : ℕ} {sv su c lam : ℝ} (hsu : 0 < su) (hsv : 0 < sv) (hN : 1 ≤ N) :
    KyleEq N sv su c lam ↔
      ((N + 1) * lam + c) * (((N + 1) * lam + c) ^ 2 * su - N * sv)
        = c * (((N + 1) * lam + c) ^ 2 * su + N ^ 2 * sv) := by
  unfold KyleEq
  have hN' : (0 : ℝ) < N + 1 := by positivity
  constructor
  · intro h; linear_combination ((N : ℝ) + 1) * h
  · intro h
    refine mul_left_cancel₀ hN'.ne' ?_
    linear_combination h

/-- Strict comparison: a larger total slope `D = (N+1)λ + c` corresponds to a larger fee. -/
lemma kyle_strict {N : ℕ} {sv su c c' D D' : ℝ} (hsu : 0 < su) (hsv : 0 < sv) (hN : 1 ≤ N)
    (hD : 0 < D) (hD' : 0 < D') (hc : 0 ≤ c)
    (h : D * (D ^ 2 * su - N * sv) = c * (D ^ 2 * su + N ^ 2 * sv))
    (h' : D' * (D' ^ 2 * su - N * sv) = c' * (D' ^ 2 * su + N ^ 2 * sv)) (hlt : D < D') : c < c' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have a1 : 0 < D ^ 2 * su + N ^ 2 * sv := by positivity
  have a2 : 0 < D' ^ 2 * su + N ^ 2 * sv := by positivity
  have b1 : 0 ≤ D ^ 2 * su - N * sv := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_neg_of_pos_of_neg hD hcon, mul_nonneg hc a1.le]
  have hsq : D ^ 2 * su < D' ^ 2 * su := by
    have := pow_lt_pow_left₀ hlt hD.le two_ne_zero; gcongr
  -- `r(D) = (D²su - N sv)/(D²su + N²sv)` is increasing
  have hr : (D ^ 2 * su - N * sv) * (D' ^ 2 * su + N ^ 2 * sv)
      < (D' ^ 2 * su - N * sv) * (D ^ 2 * su + N ^ 2 * sv) := by
    have h0 : 0 < (N ^ 2 * sv + N * sv) * (D' ^ 2 * su - D ^ 2 * su) :=
      mul_pos (by positivity) (by linarith)
    nlinarith
  have b2 : 0 < D' ^ 2 * su - N * sv := by linarith
  have e1 : c * ((D ^ 2 * su + N ^ 2 * sv) * (D' ^ 2 * su + N ^ 2 * sv))
      = D * ((D ^ 2 * su - N * sv) * (D' ^ 2 * su + N ^ 2 * sv)) := by linear_combination -(D' ^ 2 * su + N ^ 2 * sv) * h
  have e2 : c' * ((D ^ 2 * su + N ^ 2 * sv) * (D' ^ 2 * su + N ^ 2 * sv))
      = D' * ((D' ^ 2 * su - N * sv) * (D ^ 2 * su + N ^ 2 * sv)) := by linear_combination -(D ^ 2 * su + N ^ 2 * sv) * h'
  have h3 : D * ((D ^ 2 * su - N * sv) * (D' ^ 2 * su + N ^ 2 * sv))
      < D' * ((D' ^ 2 * su - N * sv) * (D ^ 2 * su + N ^ 2 * sv)) := by
    calc _ < D * ((D' ^ 2 * su - N * sv) * (D ^ 2 * su + N ^ 2 * sv)) := by gcongr
      _ < _ := by have := mul_pos b2 a1; gcongr
  rw [← e1, ← e2] at h3
  exact lt_of_mul_lt_mul_right h3 (by positivity)

/-- **(i), existence, uniqueness, comparative statics.** For every `N ≥ 1`, `c ≥ 0` the equilibrium equation has a
unique positive root `λ*(c)`, and `β*(c) = 1/((N+1)λ*(c)+c) > 0` is strictly decreasing in `c`. -/
theorem kyle_i_equilibrium {N : ℕ} {sv su : ℝ} (hsu : 0 < su) (hsv : 0 < sv) (hN : 1 ≤ N) :
    (∀ c, 0 ≤ c → ∃! lam, 0 < lam ∧ KyleEq N sv su c lam) ∧
    (∀ c c' lam lam', 0 ≤ c → c < c' → 0 < lam → 0 < lam' → KyleEq N sv su c lam →
      KyleEq N sv su c' lam' →
      0 < 1 / ((N + 1) * lam' + c') ∧ 1 / ((N + 1) * lam' + c') < 1 / ((N + 1) * lam + c)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun c hc => ?_, fun c c' lam lam' hc hcc hl hl' h h' => ?_⟩
  · -- existence through the slope `D`
    set K := N * sv / su with hK
    have hK0 : 0 < K := by positivity
    set D0 := √K with hD0
    have hD0p : 0 < D0 := Real.sqrt_pos.2 hK0
    have hD0sq : D0 ^ 2 * su = N * sv := by
      rw [hD0, Real.sq_sqrt hK0.le, hK]; field_simp
    set f : ℝ → ℝ := fun D => D * (D ^ 2 * su - N * sv) - c * (D ^ 2 * su + N ^ 2 * sv) with hf
    have hf0 : f D0 ≤ 0 := by
      simp only [hf]; rw [hD0sq]
      have : 0 ≤ c * (N * sv + N ^ 2 * sv) := by positivity
      linarith
    set t := 1 + (N + 1) * K with ht
    have ht1 : 1 ≤ t := by have : 0 ≤ ((N : ℝ) + 1) * K := by positivity
                           linarith
    set D1 := c + t with hD1
    have hD1t : t ≤ D1 := by linarith
    have hKt : (N + 1) * K ≤ t := by linarith
    have hsuK : su * K = N * sv := by rw [hK]; field_simp
    have hD01 : D0 ≤ D1 := by
      refine le_trans ?_ hD1t
      rw [hD0, Real.sqrt_le_left (by linarith)]
      nlinarith
    have hf1 : 0 ≤ f D1 := by
      have e : f D1 = D1 ^ 2 * su * t - N * sv * (D1 + c * N) := by
        simp only [hf]; rw [show t = D1 - c by linarith]; ring
      rw [e]
      have h1 : D1 + c * N ≤ D1 * (N + 1) := by nlinarith
      have h2 : N * sv * (D1 + c * N) ≤ N * sv * (D1 * (N + 1)) := by gcongr
      have h3 : N * sv * (D1 * (N + 1)) = D1 * su * ((N + 1) * K) := by rw [← hsuK]; ring
      have h4 : D1 * su * ((N + 1) * K) ≤ D1 * su * t := by
        have : 0 ≤ D1 := by linarith
        gcongr
      have h5 : D1 * su * t ≤ D1 ^ 2 * su * t := by
        have hD1' : 1 ≤ D1 := by linarith
        have h6 : D1 ≤ D1 ^ 2 := by nlinarith
        gcongr
      linarith
    have hfc : ContinuousOn f (Icc D0 D1) := by
      simp only [hf]; fun_prop
    obtain ⟨D, hD, hfD⟩ := intermediate_value_Icc hD01 hfc ⟨hf0, hf1⟩
    have hDp : 0 < D := hD0p.trans_le hD.1
    have hfD' : D * (D ^ 2 * su - N * sv) = c * (D ^ 2 * su + N ^ 2 * sv) := by
      simp only [hf] at hfD; linarith
    have hDc : c < D := by
      have a1 : 0 < D ^ 2 * su + N ^ 2 * sv := by positivity
      by_contra hcon; push Not at hcon
      have h1 : D * (D ^ 2 * su + N ^ 2 * sv) ≤ c * (D ^ 2 * su + N ^ 2 * sv) := by gcongr
      have h2 : 0 < D * (N * sv + N ^ 2 * sv) := by positivity
      nlinarith
    have eD : (N + 1) * ((D - c) / (N + 1)) + c = D := by field_simp; ring
    refine ⟨(D - c) / (N + 1), ⟨div_pos (by linarith) (by positivity), ?_⟩, ?_⟩
    · rw [kyle_param hsu hsv hN, eD]; exact hfD'
    · rintro lam ⟨hl, h⟩
      rw [kyle_param hsu hsv hN] at h
      have hDl : 0 < (N + 1) * lam + c := by positivity
      have : (N + 1) * lam + c = D := by
        rcases lt_trichotomy ((N + 1) * lam + c) D with hlt | heq | hlt
        · exact absurd (kyle_strict hsu hsv hN hDl hDp hc h hfD' hlt) (lt_irrefl _)
        · exact heq
        · exact absurd (kyle_strict hsu hsv hN hDp hDl hc hfD' h hlt) (lt_irrefl _)
      rw [eq_div_iff (by positivity)]; linarith
  · rw [kyle_param hsu hsv hN] at h h'
    have hD : 0 < (N + 1) * lam + c := by positivity
    have hc' : 0 < c' := hc.trans_lt hcc
    have hD' : 0 < (N + 1) * lam' + c' := by positivity
    refine ⟨by positivity, one_div_lt_one_div_of_lt hD ?_⟩
    by_contra hcon; push Not at hcon
    rcases hcon.eq_or_lt with heq | hlt
    · rw [heq] at h'
      have a1 : 0 < ((N + 1) * lam + c) ^ 2 * su + N ^ 2 * sv := by positivity
      exact hcc.ne (mul_right_cancel₀ a1.ne' (h.symm.trans h'))
    · exact absurd (kyle_strict hsu hsv hN hD' hD hc'.le h' h hlt) (not_lt.2 hcc.le)

/-- **(ii), desk side.** `|v| ≤ v̄`, `τ ≥ v̄`, `λ ≥ 0`: the net payoff `v x - λx² - τ|x|` is `≤ 0` for all `x`, `< 0` for
`x ≠ 0` when `τ > v̄`; so `x = 0` is a best response, unique when `τ > v̄`. -/
theorem kyle_ii_desk {vbar τ lam v0 : ℝ} (hv : |v0| ≤ vbar) (hτ : vbar ≤ τ) (hl : 0 ≤ lam) :
    (∀ x, v0 * x - lam * x ^ 2 - τ * |x| ≤ 0) ∧
    (vbar < τ → ∀ x, x ≠ 0 → v0 * x - lam * x ^ 2 - τ * |x| < 0) ∧
    IsMaxOn (fun x => v0 * x - lam * x ^ 2 - τ * |x|) univ 0 ∧
    (vbar < τ → ∀ x, IsMaxOn (fun x => v0 * x - lam * x ^ 2 - τ * |x|) univ x → x = 0) := by
  have h0 : ∀ x, v0 * x ≤ vbar * |x| := fun x =>
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h1 : ∀ x, v0 * x - lam * x ^ 2 - τ * |x| ≤ 0 := fun x => by
    have := mul_le_mul_of_nonneg_right hτ (abs_nonneg x)
    have h2 : 0 ≤ lam * x ^ 2 := by positivity
    linarith [h0 x]
  have h2 : vbar < τ → ∀ x, x ≠ 0 → v0 * x - lam * x ^ 2 - τ * |x| < 0 := fun h x hx => by
    have := mul_lt_mul_of_pos_right h (abs_pos.2 hx)
    have h2 : 0 ≤ lam * x ^ 2 := by positivity
    linarith [h0 x]
  refine ⟨h1, h2, fun x _ => by simpa using h1 x, fun h x hx => ?_⟩
  by_contra hne
  have := hx (mem_univ 0)
  simp only [mem_setOf_eq] at this
  have h3 := h2 h x hne
  simp at this
  linarith

/-- **(ii), market side.** With `β = 0` order flow is `y = u`, the zero-profit slope `E[v y]/E[y²]` is `0`, the
price `p = 0·y` reveals nothing: `E[v | p] = E v = 0` and `Var(v | p) = σ_v²`. Together with
`kyle_ii_desk` this is the exact zero-impact equilibrium `(β*, λ*) = (0, 0)`. -/
theorem kyle_ii_market {v u : Ω → ℝ} (hv : MemLp v 2 P) (hu : MemLp u 2 P) (hind : IndepFun v u P)
    (hv0 : ∫ ω, v ω ∂P = 0) (hu0 : ∫ ω, u ω ∂P = 0) (N : ℕ) :
    (∫ ω, v ω * (N * 0 * v ω + u ω) ∂P) / ∫ ω, (N * 0 * v ω + u ω) ^ 2 ∂P = 0 ∧
    P[v | MeasurableSpace.comap (fun ω => (0 : ℝ) * u ω) inferInstance] = (fun _ => 0) ∧
    Var[v; P | MeasurableSpace.comap (fun ω => (0 : ℝ) * u ω) inferInstance]
      = fun _ => variance v P := by
  have hbot : MeasurableSpace.comap (fun ω => (0 : ℝ) * u ω) inferInstance = ⊥ := by
    simp only [zero_mul]; exact MeasurableSpace.comap_const _
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, -⟩ := kyle_slope hv hu hind hv0 hu0 (N * 0)
    rw [h1]; simp
  · rw [hbot, condExp_bot, hv0]
  · rw [hbot, condVar_bot hv.aemeasurable]

/-- **(iii).** At `N = 1`, `σ_u² = 1`: `(λ,β) = (1/2, 1)` for `c = 0, σ_v² = 1`; `(1/2, 1/2)` for `c = 1, σ_v² = 4/3`; in each
case the root is the unique positive one. (The kink equilibrium `(0,0)` is `kyle_ii_market`.) -/
theorem kyle_iii :
    (KyleEq 1 1 1 0 (1 / 2) ∧ 1 / (((1 : ℕ) + 1) * (1 / 2 : ℝ) + 0) = 1 ∧
      ∀ lam, 0 < lam → KyleEq 1 1 1 0 lam → lam = 1 / 2) ∧
    (KyleEq 1 (4 / 3) 1 1 (1 / 2) ∧ 1 / (((1 : ℕ) + 1) * (1 / 2 : ℝ) + 1) = 1 / 2 ∧
      ∀ lam, 0 < lam → KyleEq 1 (4 / 3) 1 1 lam → lam = 1 / 2) := by
  have k1 : KyleEq 1 1 1 0 (1 / 2) := by unfold KyleEq; norm_num
  have k2 : KyleEq 1 (4 / 3) 1 1 (1 / 2) := by unfold KyleEq; norm_num
  refine ⟨⟨k1, by norm_num, fun lam hl h => ?_⟩, ⟨k2, by norm_num, fun lam hl h => ?_⟩⟩
  · exact ((kyle_i_equilibrium one_pos one_pos le_rfl).1 0 le_rfl).unique ⟨hl, h⟩ ⟨by norm_num, k1⟩
  · exact ((kyle_i_equilibrium one_pos (by norm_num) le_rfl).1 1 zero_le_one).unique ⟨hl, h⟩
      ⟨by norm_num, k2⟩

end V77Kyle
