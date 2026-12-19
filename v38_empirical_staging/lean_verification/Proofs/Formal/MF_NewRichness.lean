import Mathlib

/-!
# Richness from primitive conditions (Supplement, Proposition `prop:fp_richness`,
# Corollary `cor:fp_efficient`)

* Part (i) (condition (R)) is formalized on a general probability space, starting from the linear
  representation eq. (`eq:fp_linear`): `g(s; P_τ) = E[s ρ_τ]`, `g(s; P₀) = E[s ρ̃₀]`.
* Part (ii) (the Motzkin-type alternative for (H2)) and Corollary `cor:fp_efficient` are
  formalized on a FINITE probability space `Fin n` with strictly positive weights `p`, where the
  public σ-algebra `H` is the full power set (so every signal is bounded and `H`-measurable and
  "a.s." means "at every atom"). The general `L¹` version is not formalized.
* The Motzkin step itself is proved from scratch (Gordan's alternative via a minimum-norm point of
  a compact convex hull, then Motzkin for the specific 3-row system) in any real inner product space.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MFNewRichness

/-! ## Gordan and Motzkin alternatives in a real inner product space -/

section Alternatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational inequality at a minimum-norm point of a convex set. -/
lemma inner_nonneg_of_min {C : Set E} (hC : Convex ℝ C) {c x : E} (hc : c ∈ C) (hx : x ∈ C)
    (hmin : ∀ y ∈ C, ‖c‖ ≤ ‖y‖) : 0 ≤ inner ℝ c (x - c) := by
  by_contra hneg
  push Not at hneg
  set a := inner ℝ c (x - c)
  set b := ‖x - c‖ ^ 2
  have hb : 0 ≤ b := by positivity
  set t := min 1 (-a / (b + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t * (b + 1) ≤ -a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmem : c + t • (x - c) ∈ C := by
    have := hC hc hx (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
    convert this using 1
    rw [smul_sub, sub_smul, one_smul]; abel
  have h := hmin _ hmem
  have hsq : ‖c‖ ^ 2 ≤ ‖c + t • (x - c)‖ ^ 2 := by gcongr
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
    mul_pow] at hsq
  nlinarith

/-- **Gordan's alternative** for a finite family `v₀, …, v_{k-1}` in a real inner product space:
either some `x` has `⟪x, vᵢ⟫ > 0` for all `i`, or `0` is a convex combination of the `vᵢ`. -/
theorem gordan {k : ℕ} (v : Fin k → E) :
    (∃ x : E, ∀ i, 0 < inner ℝ x (v i)) ∨
      ∃ y : Fin k → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∑ i, y i • v i = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; left; exact ⟨0, fun i => i.elim0⟩
  let L : (Fin k → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i : (Fin k → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)
  have hL : ∀ y, L y = ∑ i, y i • v i := by
    intro y; simp [L, LinearMap.sum_apply]
  set C := L '' stdSimplex ℝ (Fin k)
  have hCc : IsCompact C := (isCompact_stdSimplex ℝ (Fin k)).image L.continuous_of_finiteDimensional
  have hCconv : Convex ℝ C := (convex_stdSimplex ℝ (Fin k)).linear_image L
  have hne : C.Nonempty := ⟨_, ⟨_, single_mem_stdSimplex ℝ ⟨0, hk⟩, rfl⟩⟩
  obtain ⟨c, hcC, hcmin⟩ := hCc.exists_isMinOn hne continuous_norm.continuousOn
  have hmin : ∀ y ∈ C, ‖c‖ ≤ ‖y‖ := fun y hy => isMinOn_iff.mp hcmin y hy
  obtain ⟨y, hy, rfl⟩ := hcC
  by_cases h0 : L y = 0
  · right; exact ⟨y, hy.1, hy.2, by rw [← hL]; exact h0⟩
  · left
    refine ⟨L y, fun i => ?_⟩
    have hvi : v i ∈ C := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by
      rw [hL]; simp [Pi.single_apply]⟩
    have := inner_nonneg_of_min hCconv ⟨y, hy, rfl⟩ hvi hmin
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at this
    have : 0 < ‖L y‖ := norm_pos_iff.mpr h0
    nlinarith

/-- **Motzkin's transposition theorem for the system (`eq:fp_system`)** in a real inner product
space: `⟪x,a⟫ ≤ 0, ⟪x,u⟫ > 0, ⟪x,v⟫ > 0` is solvable iff there are no `z, y₁, y₂ ≥ 0` with
`y₁ + y₂ > 0` and `y₁ u + y₂ v = z a`. -/
theorem motzkin3 (a u v : E) :
    (∃ x : E, inner ℝ x a ≤ 0 ∧ 0 < inner ℝ x u ∧ 0 < inner ℝ x v) ↔
      ¬ ∃ z y1 y2 : ℝ, 0 ≤ z ∧ 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 < y1 + y2 ∧ y1 • u + y2 • v = z • a := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩ ⟨z, y1, y2, hz, hy1, hy2, hy, heq⟩
    have := congrArg (fun w => inner ℝ x w) heq
    simp only [inner_add_right, inner_smul_right] at this
    have hpos : 0 < y1 * inner ℝ x u + y2 * inner ℝ x v := by
      rcases lt_or_eq_of_le hy1 with h | h
      · nlinarith [mul_pos h h1, mul_nonneg hy2 h2.le]
      · have : 0 < y2 := by rw [← h] at hy; linarith
        rw [← h]; nlinarith [mul_pos this h2]
    have := mul_nonpos_of_nonneg_of_nonpos hz h0
    linarith
  · intro hno
    rcases gordan ![u, v, -a] with ⟨x, hx⟩ | ⟨y, hy0, hy1, hy⟩
    · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inner_neg_right] at h0 h1 h2
      exact ⟨x, by linarith, h0, h1⟩
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_neg] at hy hy1
      by_cases hpos : 0 < y 0 + y 1
      · exfalso; apply hno
        refine ⟨y 2, y 0, y 1, hy0 2, hy0 0, hy0 1, hpos, ?_⟩
        rw [← sub_eq_add_neg, sub_eq_zero] at hy; exact hy
      · have hy00 : y 0 = 0 := by linarith [hy0 0, hy0 1]
        have hy01 : y 1 = 0 := by linarith [hy0 0, hy0 1]
        have hy2 : y 2 = 1 := by linarith
        have ha : a = 0 := by
          rw [hy00, hy01, hy2] at hy; simpa using hy
        rcases gordan ![u, v] with ⟨x, hx⟩ | ⟨y', hy'0, hy'1, hy'⟩
        · have h0 := hx 0; have h1 := hx 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
          exact ⟨x, by rw [ha, inner_zero_right], h0, h1⟩
        · exfalso; apply hno
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] at hy' hy'1
          exact ⟨0, y' 0, y' 1, le_refl _, hy'0 0, hy'0 1, by linarith, by rw [hy', zero_smul]⟩

end Alternatives

/-! ## Proposition `prop:fp_richness` (ii) on a finite probability space -/

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E[s X]` on the finite space `ι` with weights `p`. -/
def ex (p s X : ι → ℝ) : ℝ := ∑ i, p i * s i * X i

lemma ex_sub (p s X Y : ι → ℝ) : ex p s X - ex p s Y = ex p s (X - Y) := by
  simp only [ex, ← Finset.sum_sub_distrib, Pi.sub_apply]; congr 1; funext i; ring

lemma inner_toLp (x : EuclideanSpace ℝ (ι)) (X : ι → ℝ) :
    inner ℝ x (WithLp.toLp 2 X) = ∑ i, x i * X i := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Proposition `prop:fp_richness` (ii), the alternative (finite-space version).**

On a finite `Ω = ι` with weights `p i > 0` and `H` = all subsets (so every signal is bounded and
`H`-measurable), with `ρ̃₀ = ρ0`, `ρ_τ = ρ`, `η` given vectors, the system (`eq:fp_system`)
`E[s ρ̃₀] ≤ 0, E[s ρ_τ] > 0, E[s ρ_τ] - E[s η] > 0` has a solution `s` iff there are NO
`λ₀, λ₁, λ₂ ≥ 0` with `λ₁ + λ₂ > 0` and `(λ₁+λ₂) ρ_τ - λ₂ η = λ₀ ρ̃₀` (eq. `eq:fp_certificate`,
"a.s." = at every atom since all weights are positive).

Scope (PARTIAL): finite probability space with full public σ-algebra only; the derivation of
the linear representation eq. (`eq:fp_linear`) from (P1)-(P3) is not formalized (the vectors
`ρ0, ρ, η` are its output). The class-bound clause is `fp_richness_ii_class_bound_finite`. -/
theorem fp_richness_ii_finite (p : ι → ℝ) (hp : ∀ i, 0 < p i) (ρ0 ρ η : ι → ℝ) :
    (∃ s : ι → ℝ, ex p s ρ0 ≤ 0 ∧ 0 < ex p s ρ ∧ ex p s η < ex p s ρ) ↔
      ¬ ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 < l1 + l2 ∧
        ∀ i, (l1 + l2) * ρ i - l2 * η i = l0 * ρ0 i := by
  have key := motzkin3 (WithLp.toLp 2 ρ0 : EuclideanSpace ℝ (ι)) (WithLp.toLp 2 ρ)
    (WithLp.toLp 2 (ρ - η))
  have hsol : (∃ s : ι → ℝ, ex p s ρ0 ≤ 0 ∧ 0 < ex p s ρ ∧ ex p s η < ex p s ρ) ↔
      ∃ x : EuclideanSpace ℝ (ι), inner ℝ x (WithLp.toLp 2 ρ0) ≤ 0 ∧
        0 < inner ℝ x (WithLp.toLp 2 ρ) ∧ 0 < inner ℝ x (WithLp.toLp 2 (ρ - η)) := by
    constructor
    · rintro ⟨s, h0, h1, h2⟩
      refine ⟨WithLp.toLp 2 (fun i => p i * s i), ?_, ?_, ?_⟩ <;>
        simp only [inner_toLp, PiLp.toLp_apply]
      · exact h0
      · exact h1
      · have := ex_sub p s ρ η; unfold ex at this h2; simp only [Pi.sub_apply] at this ⊢
        linarith
    · rintro ⟨x, h0, h1, h2⟩
      have hx : ∀ i, p i * (x i / p i) = x i := fun i => by field_simp [(hp i).ne']
      refine ⟨fun i => x i / p i, ?_, ?_, ?_⟩
      · simp only [ex, hx]; rw [inner_toLp] at h0; exact h0
      · simp only [ex, hx]; rw [inner_toLp] at h1; exact h1
      · have := ex_sub p (fun i => x i / p i) ρ η
        simp only [ex, hx] at this ⊢; rw [inner_toLp] at h2; linarith
  have hcert : (∃ z y1 y2 : ℝ, 0 ≤ z ∧ 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 < y1 + y2 ∧
        y1 • (WithLp.toLp 2 ρ : EuclideanSpace ℝ (ι)) + y2 • WithLp.toLp 2 (ρ - η)
          = z • WithLp.toLp 2 ρ0) ↔
      ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 < l1 + l2 ∧
        ∀ i, (l1 + l2) * ρ i - l2 * η i = l0 * ρ0 i := by
    constructor
    · rintro ⟨z, y1, y2, hz, h1, h2, h12, heq⟩
      refine ⟨z, y1, y2, hz, h1, h2, h12, fun i => ?_⟩
      have := congrArg (fun w : EuclideanSpace ℝ (ι) => w i) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Pi.sub_apply,
        smul_eq_mul] at this
      linarith
    · rintro ⟨l0, l1, l2, h0, h1, h2, h12, heq⟩
      refine ⟨l0, l1, l2, h0, h1, h2, h12, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Pi.sub_apply, smul_eq_mul]
      linarith [heq i]
  rw [hsol, key, hcert]

/-- **Corollary `cor:fp_efficient` (a), finite-space version.** At a first-order efficient
baseline (`ρ̃₀ = 0`, so the weak row `E[s ρ̃₀] ≤ 0` holds for every `s`), the netted (H2) system
`E[s ρ_τ] > 0, E[s ρ_τ] > E[s η]` is solvable iff `ρ_τ ≠ θ η` for every `θ ∈ [0,1]`. -/
theorem cor_fp_efficient_a_finite (p : ι → ℝ) (hp : ∀ i, 0 < p i) (ρ η : ι → ℝ) :
    (∃ s : ι → ℝ, 0 < ex p s ρ ∧ ex p s η < ex p s ρ) ↔
      ¬ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ i, ρ i = θ * η i := by
  have h := fp_richness_ii_finite p hp 0 ρ η
  have h0 : ∀ s, ex p s 0 = 0 := fun s => by simp [ex]
  have hl : (∃ s : ι → ℝ, 0 < ex p s ρ ∧ ex p s η < ex p s ρ) ↔
      (∃ s : ι → ℝ, ex p s 0 ≤ 0 ∧ 0 < ex p s ρ ∧ ex p s η < ex p s ρ) := by
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨s, by rw [h0], h1, h2⟩
    · rintro ⟨s, -, h1, h2⟩; exact ⟨s, h1, h2⟩
  rw [hl, h]
  apply not_congr
  constructor
  · rintro ⟨l0, l1, l2, -, h1, h2, h12, heq⟩
    refine ⟨l2 / (l1 + l2), div_nonneg h2 h12.le, (div_le_one h12).mpr (by linarith), fun i => ?_⟩
    have := heq i
    simp only [Pi.zero_apply, mul_zero] at this
    field_simp; linarith
  · rintro ⟨θ, h0', h1', heq⟩
    refine ⟨0, 1 - θ, θ, le_refl _, by linarith, h0', by linarith, fun i => ?_⟩
    simp only [Pi.zero_apply, mul_zero]; rw [heq i]; ring

/-- **Corollary `cor:fp_efficient` (b), finite-space version.** Under gross assessment
(`η = 0`) at an efficient baseline, (H2)'s system is solvable iff `ρ_τ ≠ 0` at some atom,
i.e. `P_τ(ρ_τ ≠ 0) > 0`. -/
theorem cor_fp_efficient_b_finite (p : ι → ℝ) (hp : ∀ i, 0 < p i) (ρ : ι → ℝ) :
    (∃ s : ι → ℝ, 0 < ex p s ρ ∧ ex p s 0 < ex p s ρ) ↔ ∃ i, ρ i ≠ 0 := by
  rw [cor_fp_efficient_a_finite p hp ρ 0]
  constructor
  · intro h; by_contra hc; push Not at hc
    exact h ⟨0, le_refl _, zero_le_one, fun i => by simp [hc i]⟩
  · rintro ⟨i, hi⟩ ⟨θ, -, -, heq⟩
    exact hi (by simpa using heq i)

/-- **Proposition `prop:fp_richness` (ii), the class bound (finite-space version).**
If the public σ-algebra has four disjoint events of positive probability (here: at least `4` atoms)
and `s` solves (`eq:fp_system`), then some `s'` solves it AND satisfies the class bound
`0 < E[s' ρ_τ] / E|s'| ≤ ḡ` (stated multiplicatively, with `E|s'| > 0`). -/
theorem fp_richness_ii_class_bound_finite (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hn : 4 ≤ Fintype.card ι)
    (ρ0 ρ η : ι → ℝ) (gbar : ℝ) (hg : 0 < gbar) (s : ι → ℝ)
    (hs : ex p s ρ0 ≤ 0 ∧ 0 < ex p s ρ ∧ ex p s η < ex p s ρ) :
    ∃ s' : ι → ℝ, (ex p s' ρ0 ≤ 0 ∧ 0 < ex p s' ρ ∧ ex p s' η < ex p s' ρ) ∧
      0 < ∑ i, p i * |s' i| ∧ ex p s' ρ ≤ gbar * ∑ i, p i * |s' i| := by
  -- a nonzero kernel vector of `T s = (E[s ρ̃₀], E[s ρ_τ], E[s η])`
  let M : Matrix (Fin 3) (ι) ℝ := fun j i => p i * (![ρ0, ρ, η] j) i
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
  obtain ⟨z, hzker, hz0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hTz : ∀ j, ∑ i, p i * (![ρ0, ρ, η] j) i * z i = 0 := by
    intro j
    have := congrFun (LinearMap.mem_ker.mp hzker) j
    rw [Matrix.mulVecLin_apply] at this
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at this
    exact this
  have hexz : ∀ X ∈ ({ρ0, ρ, η} : Set (ι → ℝ)), ex p z X = 0 := by
    intro X hX
    rcases hX with rfl | rfl | rfl
    · have := hTz 0; simp only [ex]; rw [← this]; congr 1; funext i; simp; ring
    · have := hTz 1; simp only [ex]; rw [← this]; congr 1; funext i; simp; ring
    · have := hTz 2; simp only [ex]; rw [← this]; congr 1; funext i; simp; ring
  have hzpos : 0 < ∑ i, p i * |z i| := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz0 (funext h)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (abs_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hp i) (abs_pos.mpr hi)⟩
  set Es := ∑ i, p i * |s i|
  set Ez := ∑ i, p i * |z i|
  have hEs : 0 ≤ Es := Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (abs_nonneg _)
  set lam := (Es + ex p s ρ / gbar) / Ez
  have hlam : 0 ≤ lam := div_nonneg (by have := div_pos hs.2.1 hg; linarith) hzpos.le
  have hexs' : ∀ X ∈ ({ρ0, ρ, η} : Set (ι → ℝ)), ex p (s + lam • z) X = ex p s X := by
    intro X hX
    have := hexz X hX
    simp only [ex, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    have e : ∑ i, p i * (s i + lam * z i) * X i
        = ∑ i, p i * s i * X i + lam * ∑ i, p i * z i * X i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; funext i; ring
    rw [e, this, mul_zero, add_zero]
  have hE' : ex p s ρ / gbar ≤ ∑ i, p i * |(s + lam • z) i| := by
    have hlow : ∀ i, p i * (lam * |z i| - |s i|) ≤ p i * |(s + lam • z) i| := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := abs_sub_abs_le_abs_sub (lam * z i) (-(s i))
      rw [abs_mul, abs_of_nonneg hlam, abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlow i
    have : ∑ i, p i * (lam * |z i| - |s i|) = lam * Ez - Es := by
      simp only [Ez, Es, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; funext i; ring
    rw [this] at hsum
    have : lam * Ez = Es + ex p s ρ / gbar := by
      simp only [lam]; field_simp
    linarith
  refine ⟨s + lam • z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hexs' ρ0 (by simp)]; exact hs.1
  · rw [hexs' ρ (by simp)]; exact hs.2.1
  · rw [hexs' ρ (by simp), hexs' η (by simp)]; exact hs.2.2
  · exact lt_of_lt_of_le (div_pos hs.2.1 hg) hE'
  · rw [hexs' ρ (by simp)]
    have := (div_le_iff₀' hg).mp hE'
    linarith

/-- **Proposition `prop:fp_atom` (iii), existence of an awakening conditioning twin
(finite-space version).** On a finite space with weights `p > 0` and full public σ-algebra,
let `G ⊆ Ω` (`G = {u₀ ≠ 0}`). If the certificate fails on `G` — there are no `λ₀, λ₁, λ₂ ≥ 0`,
`λ₁ + λ₂ > 0`, with `(λ₁+λ₂) ρ_τ - λ₂ η = λ₀ ρ̃₀` on `G` (`η = τ'(u₀)`) — then there is a signal
`s` vanishing off `G` (a conditioning twin) with `E[s ρ̃₀] ≤ 0` (dormant at baseline),
`g = E[s ρ_τ] > 0` and `g > E[s η] = M(s)` (it awakens; `M(s) = E[τ'(u₀) s]` for conditioning
twins is `MFNewAtom.fp_atom_iii_conditioning_marginal`).

Gap: the class-bound (dilution with four disjoint events inside `G`) is not formalized for the
`G`-restricted system; the general `L¹` version is not formalized. -/
theorem fp_atom_iii_existence_finite (p : ι → ℝ) (hp : ∀ i, 0 < p i) (G : Set ι)
    [DecidablePred (· ∈ G)] (ρ0 ρ η : ι → ℝ)
    (hno : ¬ ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 < l1 + l2 ∧
        ∀ i ∈ G, (l1 + l2) * ρ i - l2 * η i = l0 * ρ0 i) :
    ∃ s : ι → ℝ, (∀ i, i ∉ G → s i = 0) ∧
      ex p s ρ0 ≤ 0 ∧ 0 < ex p s ρ ∧ ex p s η < ex p s ρ := by
  let cut : (ι → ℝ) → ι → ℝ := fun X i => if i ∈ G then X i else 0
  have hex : ∀ s X, ex p (cut s) X = ex p s (cut X) := by
    intro s X; simp only [ex, cut]; congr 1; funext i; split_ifs <;> ring
  obtain ⟨s, h0, h1, h2⟩ := (fp_richness_ii_finite p hp (cut ρ0) (cut ρ) (cut η)).mpr (by
    rintro ⟨l0, l1, l2, hl0, hl1, hl2, hl12, heq⟩
    exact hno ⟨l0, l1, l2, hl0, hl1, hl2, hl12, fun i hi => by
      have := heq i; simp only [cut, hi, if_true] at this; exact this⟩)
  refine ⟨cut s, fun i hi => by simp [cut, hi], ?_, ?_, ?_⟩
  · rw [hex]; exact h0
  · rw [hex]; exact h1
  · rw [hex, hex]; exact h2

end Finite

/-! ## Proposition `prop:fp_richness` (i): condition (R), general probability space -/

/-- **Proposition `prop:fp_richness` (i), exact twins (condition (R)).**

On a probability space, with predicted unit return `ρ = ρ_τ` integrable and the linear
representation eq. (`eq:fp_linear`) (`g(s; P_τ) = E[s ρ_τ]`, `g(s; P₀) = E[s ρ̃₀]`), a
first-order efficient baseline (`ρ̃₀ = 0` a.s.), a sign `σ ∈ {+1, -1}` and `ḡ > 0` with
`P(σρ > ḡ) > 0` and `P(σρ < 0) > 0`, there is a bounded measurable signal `s` with `σ s ≥ 0`,
`μ = E|s| > 0`, `g(s; P_τ) = E[s ρ] = ḡ μ` and `g(s; P₀) = E[s ρ̃₀] = 0` (dormant at baseline):
the twin required by (R) for sign `σ`.

Gap: the paper's hypothesis `0 < ḡ < g* = min(ess sup ρ, ess sup(-ρ))` is replaced by its
consequences `P(σρ > ḡ) > 0` and `P(σρ < 0) > 0` for the given `σ` (for `ḡ > 0`, `ḡ < g*` gives
these for both signs; that ess-sup step is not formalized). Admissibility (P2), `E_{P₀}|s| > 0`
via (P3), `H`-measurability (here: measurability w.r.t. the ambient σ-algebra, which plays the
role of `H`) and finiteness of fee moments are not modelled. -/
theorem fp_richness_i_twin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ ρ0 : Ω → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ P)
    (heff : ∀ᵐ ω ∂P, ρ0 ω = 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (gbar : ℝ) (hg : 0 < gbar)
    (hA1 : 0 < P {ω | gbar < σ * ρ ω}) (hA2 : 0 < P {ω | σ * ρ ω < 0}) :
    ∃ s : Ω → ℝ, Measurable s ∧ (∀ ω, |s ω| ≤ 1) ∧ (∀ ω, 0 ≤ σ * s ω) ∧
      0 < ∫ ω, |s ω| ∂P ∧ ∫ ω, s ω * ρ ω ∂P = gbar * ∫ ω, |s ω| ∂P ∧
      ∫ ω, s ω * ρ0 ω ∂P = 0 := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set A1 := {ω | gbar < σ * ρ ω}
  set A2 := {ω | σ * ρ ω < 0}
  have hm1 : MeasurableSet A1 := measurableSet_lt measurable_const (hρ.const_mul σ)
  have hm2 : MeasurableSet A2 := measurableSet_lt (hρ.const_mul σ) measurable_const
  set P1 := P.real A1
  set P2 := P.real A2
  have hP1 : 0 < P1 := ENNReal.toReal_pos hA1.ne' (measure_ne_top _ _)
  have hP2 : 0 < P2 := ENNReal.toReal_pos hA2.ne' (measure_ne_top _ _)
  have hσρ : Integrable (fun ω => σ * ρ ω) P := hρi.const_mul σ
  set I1 := ∫ ω in A1, σ * ρ ω ∂P
  set I2 := ∫ ω in A2, σ * ρ ω ∂P
  have hI1 : gbar * P1 < I1 := by
    have hpos : 0 < ∫ ω in A1, (σ * ρ ω - gbar) ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun ω => σ * ρ ω - gbar) ∩ A1 = A1 := by
          ext ω; simp only [mem_inter_iff, Function.mem_support, A1, mem_setOf_eq]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by linarith, h⟩
        rw [this]; exact hA1
      · exact (ae_restrict_mem hm1).mono fun ω hω => by
          simp only [A1, mem_setOf_eq] at hω; simp only [Pi.zero_apply]; linarith
      · exact (hσρ.sub (integrable_const gbar)).integrableOn
    rw [integral_sub hσρ.integrableOn (integrable_const gbar), setIntegral_const,
      smul_eq_mul] at hpos
    simp only [P1]; linarith
  have hI2 : I2 < 0 := by
    have hpos : 0 < ∫ ω in A2, -(σ * ρ ω) ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun ω => -(σ * ρ ω)) ∩ A2 = A2 := by
          ext ω; simp only [mem_inter_iff, Function.mem_support, A2, mem_setOf_eq]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by linarith, h⟩
        rw [this]; exact hA2
      · exact (ae_restrict_mem hm2).mono fun ω hω => by
          simp only [A2, mem_setOf_eq] at hω; simp only [Pi.zero_apply]; linarith
      · exact hσρ.neg.integrableOn
    rw [integral_neg] at hpos; linarith
  -- intermediate value theorem
  let r : ℝ → ℝ := fun l => (l * I1 + (1 - l) * I2) / (l * P1 + (1 - l) * P2)
  have hden : ∀ l ∈ Icc (0:ℝ) 1, 0 < l * P1 + (1 - l) * P2 := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h | h
    · rw [← h]; simp [hP2]
    · nlinarith [mul_pos h hP1, mul_nonneg (sub_nonneg.mpr hl.2) hP2.le]
  have hcont : ContinuousOn r (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => (hden l hl).ne'
  have hr0 : r 0 = I2 / P2 := by simp [r]
  have hr1 : r 1 = I1 / P1 := by simp [r]
  have hmem : gbar ∈ Icc (r 0) (r 1) := by
    rw [hr0, hr1]
    constructor
    · have : I2 / P2 < 0 := div_neg_of_neg_of_pos hI2 hP2
      linarith
    · rw [le_div_iff₀ hP1]; linarith
  obtain ⟨l, hl, hrl⟩ := intermediate_value_Icc zero_le_one hcont hmem
  -- the twin
  let s : Ω → ℝ := fun ω => σ * (l * A1.indicator 1 ω + (1 - l) * A2.indicator 1 ω)
  have hl0 : 0 ≤ l := hl.1
  have hl1 : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  have hind1 : ∀ ω, 0 ≤ A1.indicator (1 : Ω → ℝ) ω ∧ A1.indicator (1 : Ω → ℝ) ω ≤ 1 := by
    intro ω; by_cases h : ω ∈ A1 <;> simp [Set.indicator, h]
  have hind2 : ∀ ω, 0 ≤ A2.indicator (1 : Ω → ℝ) ω ∧ A2.indicator (1 : Ω → ℝ) ω ≤ 1 := by
    intro ω; by_cases h : ω ∈ A2 <;> simp [Set.indicator, h]
  have hinner : ∀ ω, 0 ≤ l * A1.indicator (1 : Ω → ℝ) ω + (1 - l) * A2.indicator 1 ω := by
    intro ω; nlinarith [hind1 ω, hind2 ω]
  have habs : ∀ ω, |s ω| = l * A1.indicator (1 : Ω → ℝ) ω + (1 - l) * A2.indicator 1 ω := by
    intro ω; simp only [s]; rw [abs_mul, hσabs, one_mul, abs_of_nonneg (hinner ω)]
  have hsm : Measurable s :=
    measurable_const.mul ((measurable_const.mul (measurable_one.indicator hm1)).add
      (measurable_const.mul (measurable_one.indicator hm2)))
  have hμ : ∫ ω, |s ω| ∂P = l * P1 + (1 - l) * P2 := by
    simp_rw [habs]
    have i1 : Integrable (fun ω => l * A1.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1:ℝ)).indicator hm1).const_mul l
    have i2 : Integrable (fun ω => (1 - l) * A2.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1:ℝ)).indicator hm2).const_mul (1 - l)
    rw [integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_indicator_one hm1,
      integral_indicator_one hm2]
  have hsρ : ∫ ω, s ω * ρ ω ∂P = l * I1 + (1 - l) * I2 := by
    have hpt : ∀ ω, s ω * ρ ω = l * A1.indicator (fun ω => σ * ρ ω) ω
        + (1 - l) * A2.indicator (fun ω => σ * ρ ω) ω := by
      intro ω; simp only [s]
      by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ A2 <;> simp [Set.indicator, h1, h2] <;> ring
    simp_rw [hpt]
    rw [integral_add ((hσρ.indicator hm1).const_mul l) ((hσρ.indicator hm2).const_mul (1 - l)),
      integral_const_mul, integral_const_mul, integral_indicator hm1, integral_indicator hm2]
  refine ⟨s, hsm, fun ω => ?_, fun ω => ?_, ?_, ?_, ?_⟩
  · rw [habs]; nlinarith [hind1 ω, hind2 ω]
  · simp only [s]; rw [← mul_assoc, hσσ, one_mul]; exact hinner ω
  · rw [hμ]; exact hden l hl
  · rw [hsρ, hμ, ← hrl]
    simp only [r]; field_simp [(hden l hl).ne']
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [heff] with ω h; simp [h]

/-- **Proposition `prop:fp_richness` (i), necessity at `ḡ ≤ g*` (final step).** If, for every
level `0 < c < ḡ`, locking the level-`c` twins of both signs forces `c ≤ τ'_+(0)` and
`c ≤ -τ'_-(0)` (Main Theorem 2.6's monotone-convergence formula: the twin with `s ≥ 0` has
marginal fee `τ'_+(0) μ`, the one with `s ≤ 0` has `-τ'_-(0) μ`), then
`[-ḡ, ḡ] ⊆ [τ'_-(0), τ'_+(0)] = ∂_C τ(0)`. Only this limiting step `c ↑ ḡ` and the inclusion are
proved here; the per-level lock implications are the hypothesis `hlock`. -/
theorem fp_richness_i_necessity (dplus dminus gbar : ℝ)
    (hlock : ∀ c, 0 < c → c < gbar → c ≤ dplus ∧ c ≤ -dminus) (hg : 0 < gbar) :
    Icc (-gbar) gbar ⊆ Icc dminus dplus := by
  have h1 : gbar ≤ dplus := by
    refine le_of_forall_lt fun c hc => ?_
    by_cases hc0 : 0 < c
    · exact lt_of_lt_of_le (lt_add_of_pos_right c (by linarith : (0:ℝ) < (gbar - c) / 2)) (hlock _ (by linarith) (by linarith)).1 |> fun h => by linarith
    · have := (hlock (gbar / 2) (by linarith) (by linarith)).1; linarith
  have h2 : gbar ≤ -dminus := by
    refine le_of_forall_lt fun c hc => ?_
    by_cases hc0 : 0 < c
    · have := (hlock ((c + gbar) / 2) (by linarith) (by linarith)).2; linarith
    · have := (hlock (gbar / 2) (by linarith) (by linarith)).2; linarith
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end MFNewRichness

#print axioms MFNewRichness.gordan
#print axioms MFNewRichness.motzkin3
#print axioms MFNewRichness.fp_richness_ii_finite
#print axioms MFNewRichness.cor_fp_efficient_a_finite
#print axioms MFNewRichness.cor_fp_efficient_b_finite
#print axioms MFNewRichness.fp_richness_ii_class_bound_finite
#print axioms MFNewRichness.fp_atom_iii_existence_finite
#print axioms MFNewRichness.fp_richness_i_twin
#print axioms MFNewRichness.fp_richness_i_necessity
