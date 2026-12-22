import Mathlib

/-!
# Class `𝔏`: `lem:h1_potential`, `prop:h1_identity`, `prop:h1_floor`

`V` is any real inner product space; the paper's `L` (mean-zero square-integrable functions of the
public state) is the instance `meanZeroL2` at the end of the file, where `W_x = Var(p - F)` is
proved to be `λ² (‖m‖² + σ_η²)`. Nothing about the law of `z` is used.

An economy has `n` sleeves with signals `s k`, exposures `w k ≥ 0`, costs `C k`, drift `μF`, exogenous
predictable flow `b` and impact `λ > 0`. `IsEq` is the paper's KKT definition of equilibrium, with
one-sided derivatives `C'_-`, `C'_+` as `derivWithin`.
Convexity of `C k` is only required on `[0, ∞)`, plus existence of a right derivative at `0`.
-/

open Set Filter Topology
open scoped InnerProductSpace

namespace V77ClassL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

/-- Primitives of the linear price-taking class. -/
structure Econ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type*) where
  μF : V
  b : V
  lam : ℝ
  lam_pos : 0 < lam
  s : ι → V
  C : ι → ℝ → ℝ
  C_zero : ∀ k, C k 0 = 0
  C_convex : ∀ k, ConvexOn ℝ (Ici 0) (C k)
  C_diff0 : ∀ k, DifferentiableWithinAt ℝ (C k) (Ioi 0) 0

namespace Econ
variable (E : Econ V ι)

/-- Aggregate sleeve flow `v = Σ w_k s_k`. -/
def v (w : ι → ℝ) : V := ∑ k, w k • E.s k
/-- Predictable flow `m = b + v`. -/
def m (w : ι → ℝ) : V := E.b + E.v w
/-- Predicted return `ρ = μF - λ m`. -/
def ρ (w : ι → ℝ) : V := E.μF - E.lam • E.m w
/-- Marginal gross profit `g_k = ⟪s_k, ρ⟫`. -/
def g (w : ι → ℝ) (k : ι) : ℝ := ⟪E.s k, E.ρ w⟫_ℝ
/-- Right marginal cost. -/
noncomputable def CR (k : ι) (x : ℝ) : ℝ := derivWithin (E.C k) (Ioi x) x
/-- Left marginal cost. -/
noncomputable def CL (k : ι) (x : ℝ) : ℝ := derivWithin (E.C k) (Iio x) x

/-- KKT equilibrium. -/
def IsEq (w : ι → ℝ) : Prop :=
  ∀ k, 0 ≤ w k ∧ E.g w k ≤ E.CR k (w k) ∧ (0 < w k → E.CL k (w k) ≤ E.g w k)

/-- The potential `Ψ`. -/
noncomputable def Ψ (w : ι → ℝ) : ℝ :=
  ∑ k, E.C k (w k) + E.lam / 2 * ‖E.v w‖ ^ 2 - ⟪E.μF - E.lam • E.b, E.v w⟫_ℝ

lemma v_sub (w w' : ι → ℝ) : E.v w' - E.v w = ∑ k, (w' k - w k) • E.s k := by
  unfold v; rw [← Finset.sum_sub_distrib]; simp_rw [sub_smul]

/-- Exact second-order expansion of the potential. -/
lemma Ψ_diff (w w' : ι → ℝ) :
    E.Ψ w' - E.Ψ w = ∑ k, (E.C k (w' k) - E.C k (w k) - (w' k - w k) * E.g w k)
      + E.lam / 2 * ‖E.v w' - E.v w‖ ^ 2 := by
  have h1 : ∑ k, (w' k - w k) * E.g w k = ⟪E.v w' - E.v w, E.ρ w⟫_ℝ := by
    rw [v_sub, sum_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]; rfl
  rw [Finset.sum_sub_distrib, h1, Finset.sum_sub_distrib]
  unfold Ψ ρ m
  set x := E.v w
  set y := E.v w'
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_right,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, smul_add]
  rw [real_inner_comm x y, real_inner_comm E.b y, real_inner_comm E.b x,
    real_inner_comm E.μF y, real_inner_comm E.μF x]
  ring

lemma CR_hasDeriv (k : ι) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (E.C k) (E.CR k x) (Ioi x) x := by
  rcases hx.eq_or_lt with rfl | h
  · exact (E.C_diff0 k).hasDerivWithinAt
  · exact (E.C_convex k).hasDerivWithinAt_rightDeriv_of_mem_interior (by simpa using h)

lemma CL_hasDeriv (k : ι) {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (E.C k) (E.CL k x) (Iio x) x :=
  (E.C_convex k).hasDerivWithinAt_leftDeriv_of_mem_interior (by simpa using hx)

/-- Subgradient inequality to the right. -/
lemma CR_le (k : ι) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    E.CR k x * (y - x) ≤ E.C k y - E.C k x := by
  have hd := E.CR_hasDeriv k hx
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have : E.CR k x ≤ slope (E.C k) x y := by
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hxy] with z hz
    exact (E.C_convex k).slope_mono (mem_Ici.2 hx)
      ⟨mem_Ici.2 (hx.trans hz.1.le), hz.1.ne'⟩ ⟨mem_Ici.2 (hx.trans hxy.le), hxy.ne'⟩ hz.2.le
  rwa [slope_def_field, le_div_iff₀ (by linarith)] at this

/-- Subgradient inequality to the left. -/
lemma CL_ge (k : ι) {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    E.CL k x * (y - x) ≤ E.C k y - E.C k x := by
  have hx : 0 < x := hy.trans_lt hyx
  have hd := E.CL_hasDeriv k hx
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have : slope (E.C k) x y ≤ E.CL k x := by
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT hyx] with z hz
    exact (E.C_convex k).slope_mono (mem_Ici.2 hx.le)
      ⟨mem_Ici.2 hy, hyx.ne⟩ ⟨mem_Ici.2 (hy.trans hz.1.le), hz.2.ne⟩ hz.1.le
  rw [slope_def_field, div_le_iff_of_neg (by linarith)] at this
  linarith

/-- At an equilibrium each sleeve's cost lies above its marginal-profit line. -/
lemma cost_support {w : ι → ℝ} (h : E.IsEq w) (k : ι) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ E.C k y - E.C k (w k) - (y - w k) * E.g w k := by
  obtain ⟨h0, h1, h2⟩ := h k
  rcases lt_trichotomy (w k) y with hlt | rfl | hlt
  · have := E.CR_le k h0 hlt
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hlt.le)]
  · simp
  · have := E.CL_ge k hy hlt
    have h3 := h2 (hy.trans_lt hlt)
    nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hlt.le)]

/-- Growth of the potential away from an equilibrium. -/
lemma Ψ_growth {w w' : ι → ℝ} (h : E.IsEq w) (hw' : ∀ k, 0 ≤ w' k) :
    E.lam / 2 * ‖E.v w' - E.v w‖ ^ 2 ≤ E.Ψ w' - E.Ψ w := by
  rw [Ψ_diff]
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => E.cost_support h k (hw' k)
  linarith

/-- **`lem:h1_potential`, characterization.** `w` is an equilibrium iff it minimizes `Ψ` over the
nonnegative orthant. -/
theorem isEq_iff_isMin (w : ι → ℝ) :
    E.IsEq w ↔ (∀ k, 0 ≤ w k) ∧ ∀ w', (∀ k, 0 ≤ w' k) → E.Ψ w ≤ E.Ψ w' := by
  classical
  constructor
  · intro h
    refine ⟨fun k => (h k).1, fun w' hw' => ?_⟩
    have := E.Ψ_growth h hw'
    have h2 : 0 ≤ E.lam / 2 * ‖E.v w' - E.v w‖ ^ 2 := by have := E.lam_pos; positivity
    linarith
  · rintro ⟨h0, hmin⟩ k
    -- one-coordinate deviation
    have key : ∀ y, 0 ≤ y → 0 ≤ E.C k y - E.C k (w k) - (y - w k) * E.g w k
        + E.lam / 2 * ((y - w k) ^ 2 * ‖E.s k‖ ^ 2) := by
      intro y hy
      have h1 := hmin (Function.update w k y) (fun j => by
        by_cases hj : j = k
        · subst hj; simpa using hy
        · simpa [hj] using h0 j)
      have h2 := E.Ψ_diff w (Function.update w k y)
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), v_sub,
        Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h2
      simp only [Function.update_self, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
      linarith
    have hq : ∀ F : Filter ℝ, F ≤ 𝓝 (w k) →
        Tendsto (fun y => E.g w k - E.lam / 2 * ((y - w k) * ‖E.s k‖ ^ 2)) F (𝓝 (E.g w k)) := by
      intro F hF
      have : Continuous fun y : ℝ => E.g w k - E.lam / 2 * ((y - w k) * ‖E.s k‖ ^ 2) := by
        fun_prop
      have h := this.tendsto (w k)
      simp only [sub_self, zero_mul, mul_zero, sub_zero] at h
      exact h.mono_left hF
    refine ⟨h0 k, ?_, fun hpos => ?_⟩
    · have hd := E.CR_hasDeriv k (h0 k)
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
      refine le_of_tendsto_of_tendsto (hq _ nhdsWithin_le_nhds) hd ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : w k < y)
      have h1 := key y ((h0 k).trans hy.le)
      rw [slope_def_field, le_div_iff₀ (by linarith)]
      nlinarith
    · have hd := E.CL_hasDeriv k hpos
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
      refine le_of_tendsto_of_tendsto hd (hq _ nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
      have h1 := key y hy.1.le
      rw [slope_def_field, div_le_iff_of_neg (by linarith [hy.2])]
      nlinarith

/-- **`lem:h1_potential`, uniqueness of `m`.** All equilibria share the same predictable flow. -/
theorem m_unique {w w' : ι → ℝ} (h : E.IsEq w) (h' : E.IsEq w') : E.m w = E.m w' := by
  have h1 := E.Ψ_growth h fun k => (h' k).1
  have h2 := ((E.isEq_iff_isMin w').1 h').2 w fun k => (h k).1
  have h3 : ‖E.v w' - E.v w‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos (half_pos E.lam_pos) hc
    linarith
  have h4 : ‖E.v w' - E.v w‖ = 0 := by
    have := sq_nonneg ‖E.v w' - E.v w‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 this)
  unfold m; rw [sub_eq_zero.1 (norm_eq_zero.1 h4)]

/-- `Ψ` is convex on the orthant and strictly convex in `v`: a midpoint gap. -/
theorem Ψ_midpoint (w w' : ι → ℝ) (h : ∀ k, 0 ≤ w k) (h' : ∀ k, 0 ≤ w' k) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hac : a + c = 1) :
    E.Ψ (fun k => a * w k + c * w' k) + E.lam / 2 * (a * c) * ‖E.v w' - E.v w‖ ^ 2
      ≤ a * E.Ψ w + c * E.Ψ w' := by
  have hv : E.v (fun k => a * w k + c * w' k) = a • E.v w + c • E.v w' := by
    unfold v
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [add_smul, mul_smul, mul_smul]
  have h1 : ∑ k, E.C k (a * w k + c * w' k) ≤ a * ∑ k, E.C k (w k) + c * ∑ k, E.C k (w' k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [smul_eq_mul] using (E.C_convex k).2 (mem_Ici.2 (h k)) (mem_Ici.2 (h' k)) ha hc hac
  have ec : c = 1 - a := by linarith
  unfold Ψ
  rw [hv]
  set x := E.v w
  set y := E.v w'
  have e2 : ‖a • x + c • y‖ ^ 2 + a * c * ‖y - x‖ ^ 2 = a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_right,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x y, ec]; ring
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e3 : E.lam / 2 * ‖a • x + c • y‖ ^ 2 + E.lam / 2 * (a * c) * ‖y - x‖ ^ 2
      = a * (E.lam / 2 * ‖x‖ ^ 2) + c * (E.lam / 2 * ‖y‖ ^ 2) := by
    linear_combination (E.lam / 2) * e2
  linarith

/-! ### Existence for linear-plus-quadratic costs -/

/-- Sleeves with `C_k(w) = θ_k w + ½ γ_k w²` on `[0,∞)`, `θ_k, γ_k ≥ 0`: an equilibrium exists.
The paper quotes the Frank–Wolfe theorem; here existence is proved directly, by induction over
faces of the orthant. -/
theorem exists_eq_of_quadratic (θ γ : ι → ℝ) (hθ : ∀ k, 0 ≤ θ k) (hγ : ∀ k, 0 ≤ γ k)
    (hC : ∀ k x, 0 ≤ x → E.C k x = θ k * x + γ k / 2 * x ^ 2) : ∃ w, E.IsEq w := by
  classical
  -- work on faces
  have face : ∀ A : Finset ι, ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k ∉ A, w k = 0) ∧
      ∀ w' : ι → ℝ, (∀ k, 0 ≤ w' k) → (∀ k ∉ A, w' k = 0) → E.Ψ w ≤ E.Ψ w' := by
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      by_cases hdep : ∃ c : ι → ℝ, (∀ k ∉ A, c k = 0) ∧ (∃ j, 0 < c j) ∧ E.v c = 0 ∧
          (∀ k, γ k * c k = 0) ∧ ∑ k, θ k * c k = 0
      · -- a direction along which `Ψ` is constant
        obtain ⟨c, hcA, ⟨j0, hj0⟩, hcv, hcγ, hcθ⟩ := hdep
        have hj0A : j0 ∈ A := by by_contra h; rw [hcA j0 h] at hj0; exact lt_irrefl _ hj0
        have hsub : ∀ j ∈ A, A.erase j ⊂ A := fun j hj => Finset.erase_ssubset hj
        have hex : ∀ j : ι, ∃ w : ι → ℝ, j ∈ A → (∀ k, 0 ≤ w k) ∧ (∀ k ∉ A.erase j, w k = 0) ∧
            ∀ w' : ι → ℝ, (∀ k, 0 ≤ w' k) → (∀ k ∉ A.erase j, w' k = 0) → E.Ψ w ≤ E.Ψ w' := by
          intro j
          by_cases hj : j ∈ A
          · obtain ⟨w, hw⟩ := ih _ (hsub j hj); exact ⟨w, fun _ => hw⟩
          · exact ⟨0, fun h => absurd h hj⟩
        choose W hW using hex
        obtain ⟨j, hjA, hj⟩ := A.exists_min_image (fun j => E.Ψ (W j)) ⟨j0, hj0A⟩
        refine ⟨W j, (hW j hjA).1, fun k hk => (hW j hjA).2.1 k
          (fun h => hk (Finset.mem_of_mem_erase h)), fun w' hw' hw'A => ?_⟩
        -- slide `w'` along `-c`
        obtain ⟨i, hiS, hi⟩ := (Finset.univ.filter fun k => 0 < c k).exists_min_image
          (fun k => w' k / c k) ⟨j0, by simpa using hj0⟩
        have hci : 0 < c i := by simpa using hiS
        have hiA : i ∈ A := by by_contra h; rw [hcA i h] at hci; exact lt_irrefl _ hci
        set t := w' i / c i with ht
        have ht0 : 0 ≤ t := div_nonneg (hw' i) hci.le
        set w'' : ι → ℝ := fun k => w' k - t * c k with hw''
        have hpos : ∀ k, 0 ≤ w'' k := by
          intro k
          rcases lt_or_ge 0 (c k) with hk | hk
          · have := hi k (by simpa using hk)
            rw [le_div_iff₀ hk] at this
            show 0 ≤ w' k - t * c k; linarith
          · show 0 ≤ w' k - t * c k
            nlinarith [hw' k, mul_nonneg ht0 (neg_nonneg.2 hk)]
        have hzero : ∀ k ∉ A.erase i, w'' k = 0 := by
          intro k hk
          rw [Finset.mem_erase, not_and_or, not_not] at hk
          rcases hk with rfl | hk
          · show w' k - w' k / c k * c k = 0
            rw [div_mul_cancel₀ _ hci.ne', sub_self]
          · show w' k - t * c k = 0
            rw [hw'A k hk, hcA k hk]; ring
        have hv : E.v w'' = E.v w' := by
          have : E.v w'' = E.v w' - t • E.v c := by
            unfold v
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by rw [← mul_smul, ← sub_smul]
          rw [this, hcv, smul_zero, sub_zero]
        have hcost : ∑ k, E.C k (w'' k) = ∑ k, E.C k (w' k) := by
          have : ∑ k, E.C k (w'' k) = ∑ k, (E.C k (w' k) - t * (θ k * c k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hC k _ (hpos k), hC k _ (hw' k)]
            show θ k * (w' k - t * c k) + γ k / 2 * (w' k - t * c k) ^ 2 = _
            linear_combination (-(t * w' k) + t ^ 2 * c k / 2) * hcγ k
          rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hcθ, mul_zero, sub_zero]
        have hΨ : E.Ψ w'' = E.Ψ w' := by unfold Ψ; rw [hv, hcost]
        rw [← hΨ]
        exact (hj i hiA).trans ((hW i hiA).2.2 w'' hpos hzero)
      · -- injective case: coercive
        push Not at hdep
        let T : (ι → ℝ) →ₗ[ℝ] V × (ι → ℝ) × ℝ × (ι → ℝ) :=
          { toFun := fun c => (E.v c, fun k => γ k * c k, ∑ k, θ k * c k,
              fun k => if k ∈ A then 0 else c k)
            map_add' := by
              intro c d
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
              · show E.v (c + d) = E.v c + E.v d
                unfold v; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => add_smul _ _ _
              · funext k; exact mul_add _ _ _
              · show ∑ k, θ k * (c k + d k) = _ + _
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
              · funext k
                show (if k ∈ A then 0 else c k + d k) = (if k ∈ A then 0 else c k) + _
                split_ifs <;> simp [*]
            map_smul' := by
              intro r c
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
              · show E.v (r • c) = r • E.v c
                unfold v; rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
              · funext k
                show γ k * (r * c k) = r * (γ k * c k); ring
              · show ∑ k, θ k * (r * c k) = r * ∑ k, θ k * c k
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
              · funext k
                show (if k ∈ A then 0 else r * c k) = r * (if k ∈ A then 0 else c k)
                split_ifs <;> simp }
        have hker : LinearMap.ker T = ⊥ := by
          have key : ∀ c, T c = 0 → ∀ j, c j ≤ 0 := by
            intro c hc j
            by_contra hj; push Not at hj
            have h1 : E.v c = 0 := congrArg Prod.fst hc
            have h2 : (fun k => γ k * c k) = 0 := congrArg (fun x => x.2.1) hc
            have h3 : ∑ k, θ k * c k = 0 := congrArg (fun x => x.2.2.1) hc
            have h4 : (fun k => if k ∈ A then 0 else c k) = 0 := congrArg (fun x => x.2.2.2) hc
            exact hdep c (fun k hk => by simpa [hk] using congrFun h4 k) ⟨j, hj⟩ h1
              (fun k => congrFun h2 k) h3
          rw [LinearMap.ker_eq_bot']
          intro c hc
          funext j
          refine le_antisymm (key c hc j) ?_
          have := key (-c) (by rw [map_neg, hc, neg_zero]) j
          simpa using this
        obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hker
        -- explicit potential
        set a : V := E.μF - E.lam • E.b with ha
        let Φ : (ι → ℝ) → ℝ := fun w => ∑ k, (θ k * w k + γ k / 2 * w k ^ 2)
          + E.lam / 2 * ‖E.v w‖ ^ 2 - ⟪a, E.v w⟫_ℝ
        have hΦ : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → E.Ψ w = Φ w := fun w hw => by
          show ∑ k, E.C k (w k) + _ - _ = _
          rw [Finset.sum_congr rfl fun k _ => hC k _ (hw k)]
        have hvc : Continuous E.v := by unfold v; fun_prop
        have hΦc : Continuous Φ := by
          refine Continuous.sub (Continuous.add (by fun_prop) ?_) ?_
          · exact continuous_const.mul (hvc.norm.pow 2)
          · exact Continuous.inner continuous_const hvc
        have hv0 : E.v 0 = 0 := by unfold v; simp
        have hΦ0 : Φ 0 = 0 := by simp [Φ, hv0]
        let S : Set (ι → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ (∀ k ∉ A, w k = 0) ∧ Φ w ≤ 0}
        have hSc : IsClosed S := by
          refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_le hΦc continuous_const))
          · show IsClosed {w : ι → ℝ | ∀ k, 0 ≤ w k}
            simp only [setOf_forall]
            exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
          · show IsClosed {w : ι → ℝ | ∀ k ∉ A, w k = 0}
            simp only [setOf_forall]
            exact isClosed_iInter fun k => isClosed_iInter fun _ =>
              isClosed_eq (continuous_apply k) continuous_const
        have hl := E.lam_pos
        set R := 2 * ‖a‖ / E.lam with hR
        have hR0 : 0 ≤ R := by positivity
        set Mm := ‖a‖ * R with hMm
        have hM0 : 0 ≤ Mm := by positivity
        set Bd := R + ∑ k, (2 * γ k * Mm + 1) + Mm with hBd
        have hsum0 : 0 ≤ ∑ k, (2 * γ k * Mm + 1) :=
          Finset.sum_nonneg fun k _ => by have := hγ k; positivity
        have hSb : ∀ w ∈ S, ‖w‖ ≤ K * Bd := by
          rintro w ⟨hw0, hwA, hwΦ⟩
          have hθw : 0 ≤ ∑ k, θ k * w k := Finset.sum_nonneg fun k _ => mul_nonneg (hθ k) (hw0 k)
          have hγw : ∀ k, 0 ≤ γ k / 2 * w k ^ 2 := fun k => by have := hγ k; positivity
          have hγs : 0 ≤ ∑ k, γ k / 2 * w k ^ 2 := Finset.sum_nonneg fun k _ => hγw k
          have hin := real_inner_le_norm a (E.v w)
          have hΦw : ∑ k, θ k * w k + ∑ k, γ k / 2 * w k ^ 2 + E.lam / 2 * ‖E.v w‖ ^ 2
              - ⟪a, E.v w⟫_ℝ ≤ 0 := by
            have := hwΦ; simp only [Φ, Finset.sum_add_distrib] at this; exact this
          have hvR : ‖E.v w‖ ≤ R := by
            rw [hR, le_div_iff₀ hl]
            by_contra hc; push Not at hc
            have hvpos : 0 < ‖E.v w‖ := by
              by_contra h0
              have : ‖E.v w‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
              rw [this] at hc; nlinarith [norm_nonneg a]
            nlinarith
          have hPQ : ∑ k, θ k * w k + ∑ k, γ k / 2 * w k ^ 2 ≤ Mm := by
            have := mul_le_mul_of_nonneg_left hvR (norm_nonneg a)
            have h2 : 0 ≤ E.lam / 2 * ‖E.v w‖ ^ 2 := by positivity
            linarith
          have hγk : ∀ k, ‖γ k * w k‖ ≤ ∑ k, (2 * γ k * Mm + 1) := by
            intro k
            have h1 : γ k / 2 * w k ^ 2 ≤ Mm := by
              have := Finset.single_le_sum (fun i _ => hγw i) (Finset.mem_univ k)
              linarith
            have h2 : ‖γ k * w k‖ ≤ 2 * γ k * Mm + 1 := by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hγ k) (hw0 k))]
              nlinarith [mul_le_mul_of_nonneg_left h1 (hγ k), sq_nonneg (γ k * w k - 1),
                mul_nonneg (hγ k) (hw0 k)]
            exact h2.trans (Finset.single_le_sum
              (f := fun k => 2 * γ k * Mm + 1)
              (fun i _ => by have := hγ i; positivity) (Finset.mem_univ k))
          have hTw : ‖T w‖ ≤ Bd := by
            have hB0 : 0 ≤ Bd := by positivity
            refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩
            · show ‖E.v w‖ ≤ Bd; linarith
            · refine (pi_norm_le_iff_of_nonneg hB0).2 fun k => ?_
              show ‖γ k * w k‖ ≤ Bd
              linarith [hγk k]
            · show ‖∑ k, θ k * w k‖ ≤ Bd
              rw [Real.norm_eq_abs, abs_of_nonneg hθw]; linarith
            · refine (pi_norm_le_iff_of_nonneg hB0).2 fun k => ?_
              show ‖(if k ∈ A then 0 else w k)‖ ≤ Bd
              split_ifs with hk
              · simpa using hB0
              · rw [hwA k hk]; simpa using hB0
          have h1 := hK.le_mul_dist w 0
          rw [map_zero, dist_zero_right, dist_zero_right] at h1
          exact h1.trans (by gcongr)
        have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSc
          ((isBounded_iff_forall_norm_le).2 ⟨_, hSb⟩)
        have h0S : (0 : ι → ℝ) ∈ S := ⟨fun _ => le_rfl, fun _ _ => rfl, hΦ0.le⟩
        obtain ⟨w, hwS, hw⟩ := hcomp.exists_isMinOn ⟨0, h0S⟩ hΦc.continuousOn
        refine ⟨w, hwS.1, hwS.2.1, fun w' h1 h2 => ?_⟩
        rw [hΦ w hwS.1, hΦ w' h1]
        by_cases h3 : Φ w' ≤ 0
        · exact hw ⟨h1, h2, h3⟩
        · push Not at h3
          exact hwS.2.2.trans h3.le
  obtain ⟨w, h0, -, hmin⟩ := face Finset.univ
  exact ⟨w, (E.isEq_iff_isMin w).2 ⟨h0, fun w' hw' => hmin w' hw' (by simp)⟩⟩

/-! ## Breach identity and floor -/

/-- Marginal costs are nonnegative on `[0,∞)` when the marginal cost at `0` is. (Gross: `C ≥ 0 = C 0`;
netted against independent flow: `C'_+(0) = E[τ'(u0)] E[s] = 0`.) -/
lemma CL_nonneg (k : ι) (h0 : 0 ≤ E.CR k 0) {x : ℝ} (hx : 0 < x) : 0 ≤ E.CL k x := by
  have h1 := E.CR_le k le_rfl hx
  have h2 := E.CL_ge k le_rfl hx
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg h0 hx.le, mul_pos_of_neg_of_neg hc (neg_lt_zero.2 hx)]

/-- At an active, differentiable equilibrium point the marginal profit equals marginal cost. -/
theorem g_eq_MC {w : ι → ℝ} (h : E.IsEq w) (k : ι) (hw : 0 < w k)
    (hd : DifferentiableAt ℝ (E.C k) (w k)) : E.g w k = deriv (E.C k) (w k) := by
  obtain ⟨-, h1, h2⟩ := h k
  have e1 : E.CR k (w k) = deriv (E.C k) (w k) :=
    (hd.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi _)
  have e2 : E.CL k (w k) = deriv (E.C k) (w k) :=
    (hd.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio _)
  rw [e1] at h1
  exact le_antisymm h1 (e2 ▸ h2 hw)

end Econ

/-- Quadratic outcome `W(m) = c ‖m - m*‖² + W₀`. -/
noncomputable def Wq (c W0 : ℝ) (mstar m : V) : ℝ := c * ‖m - mstar‖ ^ 2 + W0

/-- **`prop:h1_identity`, eq. (h1_identity).** For any exposures, any rule and any costs:
`W(B) - W(A) = (2c/λ)[w₂ᴮ(e₂ - g₂ᴮ) - (w₁ᴬ - w₁ᴮ)(e₁ - g₁ᴮ)] - c‖Δm‖²`. -/
theorem breach_identity (μF b s1 s2 mstar : V) (lam c W0 w1A w1B w2B : ℝ) (hlam : lam ≠ 0) :
    let mA := b + w1A • s1
    let mB := b + w1B • s1 + w2B • s2
    let ρB := μF - lam • mB
    let ρstar := μF - lam • mstar
    Wq c W0 mstar mB - Wq c W0 mstar mA =
      2 * c / lam * (w2B * (⟪s2, ρstar⟫_ℝ - ⟪s2, ρB⟫_ℝ)
        - (w1A - w1B) * (⟪s1, ρstar⟫_ℝ - ⟪s1, ρB⟫_ℝ)) - c * ‖mB - mA‖ ^ 2 := by
  intro mA mB ρB ρstar
  have hk : ∀ s : V, ⟪s, ρstar⟫_ℝ - ⟪s, ρB⟫_ℝ = lam * ⟪s, mB - mstar⟫_ℝ := by
    intro s
    simp only [ρstar, ρB, inner_sub_right, real_inner_smul_right]; ring
  rw [hk, hk]
  have hΔ : mB - mA = (w1B - w1A) • s1 + w2B • s2 := by
    simp only [mA, mB, sub_smul]; abel
  have e1 : ‖mB - mstar‖ ^ 2 - ‖mA - mstar‖ ^ 2
      = 2 * ⟪mB - mA, mB - mstar⟫_ℝ - ‖mB - mA‖ ^ 2 := by
    have : mA - mstar = (mB - mstar) - (mB - mA) := by abel
    rw [this, norm_sub_sq_real (mB - mstar) (mB - mA), real_inner_comm]; ring
  have e2 : ⟪mB - mA, mB - mstar⟫_ℝ
      = (w1B - w1A) * ⟪s1, mB - mstar⟫_ℝ + w2B * ⟪s2, mB - mstar⟫_ℝ := by
    rw [hΔ, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold Wq
  rw [e2] at e1
  field_simp
  linear_combination c * e1

/-- `W_ρ(m) = ‖μF - λ m‖²` (return predictability). -/
noncomputable def Wρ (μF : V) (lam : ℝ) (m : V) : ℝ := ‖μF - lam • m‖ ^ 2

/-- `W_x(m) = λ²(‖m‖² + σ²)` (pricing-error variance; see `variance_eq_Wx`). -/
noncomputable def Wx (lam σ2 : ℝ) (m : V) : ℝ := lam ^ 2 * (‖m‖ ^ 2 + σ2)

lemma Wρ_eq (μF m : V) {lam : ℝ} (h : lam ≠ 0) : Wρ μF lam m = Wq (lam ^ 2) 0 (lam⁻¹ • μF) m := by
  have : μF - lam • m = (-lam) • (m - lam⁻¹ • μF) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ h, neg_smul, neg_smul, one_smul]; abel
  unfold Wρ Wq
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

lemma Wx_eq (lam σ2 : ℝ) (m : V) : Wx lam σ2 m = Wq (lam ^ 2) (lam ^ 2 * σ2) 0 m := by
  unfold Wx Wq; rw [sub_zero]; ring

/-- **`prop:h1_identity` (i).** For `W_ρ`: the identity with `e_k = 0`; and if the incumbent does not
retreat or has zero marginal cost at `B` (marginal costs nonnegative, `w₂ᴮ ≥ 0`), awakening weakly lowers
`W_ρ`, strictly if `Δm ≠ 0`; hence no breach at any rule with `W_ρ(A) ≤ W̄`. -/
theorem identity_i (μF b s1 s2 : V) {lam w1A w1B w2B : ℝ} (hlam : 0 < lam) :
    let mA := b + w1A • s1
    let mB := b + w1B • s1 + w2B • s2
    let MC1 := ⟪s1, μF - lam • mB⟫_ℝ
    let MC2 := ⟪s2, μF - lam • mB⟫_ℝ
    Wρ μF lam mB - Wρ μF lam mA =
      2 * lam * ((w1A - w1B) * MC1 - w2B * MC2) - lam ^ 2 * ‖mB - mA‖ ^ 2 ∧
    (0 ≤ w2B → 0 ≤ MC1 → 0 ≤ MC2 → (w1A ≤ w1B ∨ MC1 = 0) →
      Wρ μF lam mB ≤ Wρ μF lam mA ∧ (mB - mA ≠ 0 → Wρ μF lam mB < Wρ μF lam mA) ∧
      ∀ Wbar, Wρ μF lam mA ≤ Wbar → ¬ Wbar < Wρ μF lam mB) := by
  intro mA mB MC1 MC2
  have key : Wρ μF lam mB - Wρ μF lam mA =
      2 * lam * ((w1A - w1B) * MC1 - w2B * MC2) - lam ^ 2 * ‖mB - mA‖ ^ 2 := by
    rw [Wρ_eq _ _ hlam.ne', Wρ_eq _ _ hlam.ne']
    have h := breach_identity μF b s1 s2 (lam⁻¹ • μF) lam (lam ^ 2) 0 w1A w1B w2B hlam.ne'
    simp only at h
    rw [h]
    have e0 : μF - lam • (lam⁻¹ • μF) = 0 := by
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, sub_self]
    rw [e0, inner_zero_right, inner_zero_right]
    show 2 * lam ^ 2 / lam * (w2B * (0 - MC2) - (w1A - w1B) * (0 - MC1)) - _ = _
    have : 2 * lam ^ 2 / lam = 2 * lam := by field_simp
    rw [this]; ring
  refine ⟨key, fun hw hM1 hM2 hor => ?_⟩
  have h1 : (w1A - w1B) * MC1 ≤ 0 := by
    rcases hor with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hM1
    · rw [h, mul_zero]
  have h2 : 2 * lam * ((w1A - w1B) * MC1 - w2B * MC2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mul_nonneg hw hM2])
  have h3 : 0 ≤ lam ^ 2 * ‖mB - mA‖ ^ 2 := by positivity
  refine ⟨by linarith, fun hne => ?_, fun Wbar hA hB => by linarith⟩
  have : 0 < lam ^ 2 * ‖mB - mA‖ ^ 2 := by
    have := norm_pos_iff.2 hne; positivity
  linarith

/-- **`prop:h1_identity` (ii).** For `W_x`, with `ι_k = ⟪s_k, μF⟫`. -/
theorem identity_ii (μF b s1 s2 : V) {lam σ2 w1A w1B w2B : ℝ} (hlam : 0 < lam) :
    let mA := b + w1A • s1
    let mB := b + w1B • s1 + w2B • s2
    Wx lam σ2 mB - Wx lam σ2 mA =
      2 * lam * (w2B * (⟪s2, μF⟫_ℝ - ⟪s2, μF - lam • mB⟫_ℝ)
        - (w1A - w1B) * (⟪s1, μF⟫_ℝ - ⟪s1, μF - lam • mB⟫_ℝ)) - lam ^ 2 * ‖mB - mA‖ ^ 2 := by
  intro mA mB
  rw [Wx_eq, Wx_eq]
  have h := breach_identity μF b s1 s2 0 lam (lam ^ 2) (lam ^ 2 * σ2) w1A w1B w2B hlam.ne'
  simp only [smul_zero, sub_zero] at h
  simp only [mA, mB]
  rw [h]
  have : 2 * lam ^ 2 / lam = 2 * lam := by field_simp
  rw [this]

/-- The identity at an equilibrium of the economy: the twin economy has sleeves `Fin 2` (incumbent `0`,
twin `1`), both active with differentiable costs, and `g_kᴮ = C_k'(w_kᴮ)`. -/
theorem identity_at_equilibrium (E : Econ V (Fin 2)) {wB : Fin 2 → ℝ} (h : E.IsEq wB) (w1A : ℝ)
    (hact : ∀ k, 0 < wB k) (hd : ∀ k, DifferentiableAt ℝ (E.C k) (wB k)) (c W0 : ℝ) (mstar : V) :
    Wq c W0 mstar (E.m wB) - Wq c W0 mstar (E.b + w1A • E.s 0) =
      2 * c / E.lam * (wB 1 * (⟪E.s 1, E.μF - E.lam • mstar⟫_ℝ - deriv (E.C 1) (wB 1))
        - (w1A - wB 0) * (⟪E.s 0, E.μF - E.lam • mstar⟫_ℝ - deriv (E.C 0) (wB 0)))
        - c * ‖E.m wB - (E.b + w1A • E.s 0)‖ ^ 2 := by
  have em : E.m wB = E.b + wB 0 • E.s 0 + wB 1 • E.s 1 := by
    unfold Econ.m Econ.v; rw [Fin.sum_univ_two, add_assoc]
  rw [← E.g_eq_MC h 0 (hact 0) (hd 0), ← E.g_eq_MC h 1 (hact 1) (hd 1)]
  unfold Econ.g Econ.ρ
  rw [em]
  exact breach_identity E.μF E.b (E.s 0) (E.s 1) mstar E.lam c W0 w1A (wB 0) (wB 1) E.lam_pos.ne'

/-- **`prop:h1_floor` (Cauchy–Schwarz breach floor).** The population has sleeves `κ`, a nonempty finite set `J` of
which trade the same signal `s₂ ≠ 0`; the other signals, all fees and all responses are arbitrary.
At any equilibrium, with `μ_B` the smallest right marginal cost among the copycats,
`W_x ≥ λ² σ² + (ι₂ - μ_B)₊² / ‖s₂‖²`. -/
theorem breach_floor {κ : Type*} [Fintype κ] (E : Econ V κ) {w : κ → ℝ} (h : E.IsEq w)
    (J : Finset κ) (hJ : J.Nonempty) (s2 : V) (hs2 : s2 ≠ 0) (hs : ∀ j ∈ J, E.s j = s2) (σ2 : ℝ) :
    E.lam ^ 2 * σ2 + max (⟪s2, E.μF⟫_ℝ - J.inf' hJ fun j => E.CR j (w j)) 0 ^ 2 / ‖s2‖ ^ 2
      ≤ Wx E.lam σ2 (E.m w) := by
  set μB := J.inf' hJ fun j => E.CR j (w j)
  have hg : ⟪s2, E.ρ w⟫_ℝ ≤ μB := by
    refine Finset.le_inf' hJ _ fun j hj => ?_
    have := (h j).2.1
    unfold Econ.g at this; rwa [hs j hj] at this
  have h1 : ⟪s2, E.μF⟫_ℝ - μB ≤ E.lam * (‖s2‖ * ‖E.m w‖) := by
    have h2 : ⟪s2, E.ρ w⟫_ℝ = ⟪s2, E.μF⟫_ℝ - E.lam * ⟪s2, E.m w⟫_ℝ := by
      unfold Econ.ρ; rw [inner_sub_right, real_inner_smul_right]
    have h3 := mul_le_mul_of_nonneg_left (real_inner_le_norm s2 (E.m w)) E.lam_pos.le
    linarith
  have hl := E.lam_pos
  have h4 : max (⟪s2, E.μF⟫_ℝ - μB) 0 ≤ E.lam * (‖s2‖ * ‖E.m w‖) := max_le h1 (by positivity)
  have hn : 0 < ‖s2‖ := norm_pos_iff.2 hs2
  have h5 := pow_le_pow_left₀ (le_max_right _ _) h4 2
  have h6 : max (⟪s2, E.μF⟫_ℝ - μB) 0 ^ 2 / ‖s2‖ ^ 2 ≤ E.lam ^ 2 * ‖E.m w‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h5
      _ = _ := by ring
  unfold Wx
  linarith

/-! ## The `L²` instance -/

section L2
open MeasureTheory ProbabilityTheory
variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

/-- The paper's `L`: mean-zero functions of the public state with finite second moment. -/
noncomputable def meanZeroL2 : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {u | ∫ z, u z ∂P = 0}
  zero_mem' := by
    show ∫ z, (0 : Lp ℝ 2 P) z ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]; simp
  add_mem' := by
    intro u v hu hv
    show ∫ z, (u + v) z ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_add u v)]
    simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp u).integrable (by norm_num)) ((Lp.memLp v).integrable (by norm_num)),
      show ∫ z, u z ∂P = 0 from hu, show ∫ z, v z ∂P = 0 from hv, add_zero]
  smul_mem' := by
    intro r u hu
    show ∫ z, (r • u) z ∂P = 0
    rw [integral_congr_ae (Lp.coeFn_smul r u)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, u z ∂P = 0 from hu, mul_zero]

/-- The inner product is `E[u(z) v(z)]`. -/
theorem inner_eq_expectation (u v : meanZeroL2 P) :
    ⟪u, v⟫_ℝ = ∫ z, (u : Lp ℝ 2 P) z * (v : Lp ℝ 2 P) z ∂P := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [mul_comm]

/-- **`W_x = Var(p_t - F_t)`.** With `p - F = λ Q`, `Q = m(z) + η`, `m ∈ L`, `η` square-integrable and
independent of the state, `Var(λ (m(z) + η)) = λ² (‖m‖² + Var η)`. -/
theorem variance_eq_Wx {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {z : Ω → Z} (hz : Measurable z) (hlaw : Pr.map z = P) {η : Ω → ℝ} (hη : MemLp η 2 Pr)
    (hind : IndepFun z η Pr) (lam : ℝ) (m : meanZeroL2 P) :
    variance (fun ω => lam * ((m : Lp ℝ 2 P) (z ω) + η ω)) Pr = Wx lam (variance η Pr) m := by
  have hsm := (Lp.stronglyMeasurable (m : Lp ℝ 2 P)).measurable
  have hmem : MemLp (fun ω => (m : Lp ℝ 2 P) (z ω)) 2 Pr :=
    (Lp.memLp (m : Lp ℝ 2 P)).comp_measurePreserving ⟨hz, hlaw⟩
  have hint : ∀ f : Z → ℝ, Measurable f → ∫ ω, f (z ω) ∂Pr = ∫ x, f x ∂P := by
    intro f hf
    rw [← hlaw, integral_map hz.aemeasurable hf.aestronglyMeasurable]
  rw [variance_const_mul]
  have hI : IndepFun (fun ω => (m : Lp ℝ 2 P) (z ω)) η Pr := hind.comp hsm measurable_id
  have h1 := hI.variance_add hmem hη
  have e : (fun ω => (m : Lp ℝ 2 P) (z ω) + η ω) = (fun ω => (m : Lp ℝ 2 P) (z ω)) + η := rfl
  rw [e, h1]
  have hmean : ∫ ω, (m : Lp ℝ 2 P) (z ω) ∂Pr = 0 := by
    rw [hint _ hsm]; exact m.2
  have hvar : variance (fun ω => (m : Lp ℝ 2 P) (z ω)) Pr = ‖m‖ ^ 2 := by
    rw [variance_of_integral_eq_zero hmem.aemeasurable hmean, ← real_inner_self_eq_norm_sq,
      inner_eq_expectation]
    rw [← hint (fun x => (m : Lp ℝ 2 P) x * (m : Lp ℝ 2 P) x) (hsm.mul hsm)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [sq])
  rw [hvar]; rfl
end L2

end V77ClassL
