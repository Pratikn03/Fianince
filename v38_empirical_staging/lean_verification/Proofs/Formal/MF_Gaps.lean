import Mathlib

/-!
# MF_Gaps: algebraic and finite steps of main-text results not previously in Lean

Paper: `Paper1_Elevated_Adaptive_AI_Main.tex` (v38 staging) and its Online Supplement.

Contents (each block has its own docstrings stating which paper result it formalizes and the gaps):

1. **Jury criterion for real monic quadratics, over `ℂ`** (`jury_quadratic_iff`):
   all complex roots of `z^2 - b z + c` lie in the open unit disk iff `|c| < 1 ∧ |b| < 1 + c`.
2. **Lemma `lem:adapt_schur`, end to end** (`lem_adapt_schur_full`, `adaptH_charpoly`,
   `lem_adapt_schur_phiMin_root`, `lem_adapt_schur_phiMax_unit_circle`).
3. **Proposition `prop:cara_return_ema`(ii), the `K = 1` Schur iff** (`cara_K1_schur_iff`) for the
   `2 × 2` transition matrix stated in the Online Supplement proof, and `B_max ≥ 1/2`.
4. **Calm-branch Schur stability for every `K`** (`calm_branch_charpoly_no_root_outside`) for the
   closed-loop characteristic polynomial written in the Online Supplement, and its `K = 2` cubic
   instance used in Theorem `thm:unified_coevolution`(i) (`unified_K2_cubic_schur`).
5. **The budget `S = a + κ ∑ w_i/(1 - r_i)`**: monotonicity in weights and memories, uniform cut
   versus targeted halt (Proposition `n:target`(i), the cut/halt decision rules), uniform stability.
6. **The two-market example** of the Introduction / Figure 1 and Online Supplement Section
   "Intervention loss: proof and a two-class construction": moments, the budgets
   `0.5007 / 0.5006`, post-halt `0.3945 (0.395) / 0.3455 (0.345)`, uniform cut `0.3669 (0.367)`,
   label swap `0.455`, and the `Δ ↓ 0` limits and eventual positive decision margin.

Definition used throughout: a real square matrix `A` is *Schur stable* when every complex root
`z` of `det(z I - A)` (i.e. every eigenvalue of `A` over `ℂ`) satisfies `‖z‖ < 1`.
-/

open Complex Finset Filter Topology

namespace MFGaps

/-! ## 1. Jury criterion for real monic quadratics -/

/-- Real-root version: two reals both lie in `(-1, 1)` iff their product and sum satisfy the
Jury conditions. -/
theorem real_pair_in_unit_iff (x y : ℝ) :
    (|x| < 1 ∧ |y| < 1) ↔ (|x * y| < 1 ∧ |x + y| < 1 + x * y) := by
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
    obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      have h1 : 0 ≤ |x| := abs_nonneg x
      have h2 : 0 ≤ |y| := abs_nonneg y
      nlinarith
    · rw [abs_lt]
      constructor <;> nlinarith
  · rintro ⟨hc, hb⟩
    obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
    obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
    -- (1 - x)(1 - y) > 0 and (1 + x)(1 + y) > 0
    have hA : 0 < (1 - x) * (1 - y) := by nlinarith
    have hB : 0 < (1 + x) * (1 + y) := by nlinarith
    have key : ∀ u v : ℝ, u * v < 1 → 0 < (1 - u) * (1 - v) → 0 < (1 + u) * (1 + v) → |u| < 1 := by
      intro u v huv h1 h2
      rw [abs_lt]
      constructor
      · by_contra h
        push Not at h
        -- u ≤ -1
        rcases lt_or_eq_of_le h with h' | h'
        · have : 1 + v < 0 := by
            by_contra hv; push Not at hv; nlinarith
          nlinarith
        · subst h'; nlinarith
      · by_contra h
        push Not at h
        rcases lt_or_eq_of_le h with h' | h'
        · have : 1 - v < 0 := by
            by_contra hv; push Not at hv; nlinarith
          nlinarith
        · subst h'; nlinarith
    refine ⟨key x y hc2 hA hB, key y x (by linarith [mul_comm x y]) (by linarith [mul_comm (1 - x) (1 - y)])
      (by linarith [mul_comm (1 + x) (1 + y)])⟩

/-- If `q(z) = (z - z₁)(z - z₂)` for all `z`, the roots of `q` are in the unit disk iff `z₁, z₂` are. -/
theorem roots_in_disk_of_factor (q : ℂ → ℂ) (z₁ z₂ : ℂ) (hq : ∀ z, q z = (z - z₁) * (z - z₂)) :
    (∀ z, q z = 0 → ‖z‖ < 1) ↔ (‖z₁‖ < 1 ∧ ‖z₂‖ < 1) := by
  constructor
  · intro h
    exact ⟨h z₁ (by rw [hq]; ring), h z₂ (by rw [hq]; ring)⟩
  · rintro ⟨h1, h2⟩ z hz
    rw [hq] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rw [sub_eq_zero.mp h]; exact h1
    · rw [sub_eq_zero.mp h]; exact h2

/-- **Jury criterion, degree 2.** For real `b, c`, every complex root of `z^2 - b z + c` lies in the
open unit disk iff `|c| < 1` and `|b| < 1 + c`. This is the Schur-stability test for a real `2 × 2`
companion matrix (trace `b`, determinant `c`). Fully proved (both directions, both the real-root and
complex-root cases). -/
theorem jury_quadratic_iff (b c : ℝ) :
    (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔ (|c| < 1 ∧ |b| < 1 + c) := by
  by_cases hd : 0 ≤ b ^ 2 - 4 * c
  · -- real roots
    set s := Real.sqrt (b ^ 2 - 4 * c) with hs
    have hs2 : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hd
    set x := (b + s) / 2
    set y := (b - s) / 2
    have hsum : x + y = b := by simp only [x, y]; ring
    have hprod : x * y = c := by simp only [x, y]; nlinarith [hs2]
    have hfac : ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = (z - (x : ℂ)) * (z - (y : ℂ)) := by
      intro z
      rw [← hsum, ← hprod]
      push_cast
      ring
    rw [roots_in_disk_of_factor _ _ _ hfac, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, real_pair_in_unit_iff, hsum, hprod]
  · -- complex-conjugate roots
    push Not at hd
    set t := Real.sqrt (4 * c - b ^ 2) with ht
    have ht2 : t ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
    set z₁ : ℂ := ⟨b / 2, t / 2⟩
    set z₂ : ℂ := ⟨b / 2, -(t / 2)⟩
    have hfac : ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = (z - z₁) * (z - z₂) := by
      intro z
      apply Complex.ext
      · simp only [z₁, z₂, sub_re, add_re, mul_re, sub_im, pow_two, ofReal_re, ofReal_im]
        nlinarith [ht2]
      · simp only [z₁, z₂, sub_re, add_im, mul_im, sub_im, pow_two, ofReal_re, ofReal_im]
        ring
    have hn : ∀ w : ℂ, w.re = b / 2 → w.im ^ 2 = t ^ 2 / 4 → (‖w‖ < 1 ↔ c < 1) := by
      intro w hre him
      have hsq : ‖w‖ ^ 2 = c := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre]
        nlinarith [ht2, him]
      constructor
      · intro h
        have := norm_nonneg w
        nlinarith
      · intro h
        by_contra h'
        push Not at h'
        nlinarith
    rw [roots_in_disk_of_factor _ _ _ hfac, hn z₁ rfl (by simp [z₁]; ring),
      hn z₂ rfl (by simp [z₂]; ring)]
    have hc0 : 0 < c := by nlinarith [sq_nonneg b]
    constructor
    · rintro ⟨h, -⟩
      refine ⟨abs_lt.mpr ⟨by linarith, h⟩, ?_⟩
      have h1 : b ^ 2 < (1 + c) ^ 2 := by nlinarith [sq_nonneg (1 - c)]
      exact abs_lt_of_sq_lt_sq' h1 (by linarith) |> fun h => abs_lt.mpr h
    · rintro ⟨h, -⟩
      exact ⟨(abs_lt.mp h).2, (abs_lt.mp h).2⟩

/-! ## 2. Lemma `lem:adapt_schur` end to end -/

/-- A real square matrix is *Schur stable* when every complex root of `det(z I - A)` (every
eigenvalue of `A` over `ℂ`) has modulus `< 1`. -/
def SchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (fun x : ℝ => (x : ℂ))).det = 0 → ‖z‖ < 1

/-- The state matrix `H(Φ)` of equation `eq:adapt_ss` (Main Section 6), state
`Z_t = [ΔF_t, x_t, y_{t+1}]`. -/
def adaptH (ρF a r Φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ρF, 0, 0; 0, a, Φ; ρF, a - 1, r + Φ]

/-- `Φ_min(a,r) = -(1+a)(1+r)/2` (equation `eq:adapt_bounds`). -/
noncomputable def phiMin (a r : ℝ) : ℝ := -((1 + a) * (1 + r)) / 2
/-- `Φ_max(a,r) = 1 - a r` (equation `eq:adapt_bounds`). -/
def phiMax (a r : ℝ) : ℝ := 1 - a * r

/-- **Lemma `lem:adapt_schur`, characteristic polynomial.**
`det(λ I - H(Φ)) = (λ - ρ_F)(λ^2 - (a + r + Φ)λ + (a r + Φ))`, over `ℂ`. -/
theorem adaptH_charpoly (ρF a r Φ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (adaptH ρF a r Φ).map (fun x : ℝ => (x : ℂ))).det =
      (z - ρF) * (z ^ 2 - ((a + r + Φ : ℝ) : ℂ) * z + ((a * r + Φ : ℝ) : ℂ)) := by
  simp [adaptH, Matrix.det_fin_three]
  ring

/-- **Lemma `lem:adapt_schur` (Main Section 6), full statement.** For `a ∈ (0,1)`, `r ∈ [0,1)`,
`ρ_F ∈ (0,1)`, the matrix `H(Φ)` is Schur stable (every eigenvalue over `ℂ` in the open unit disk)
iff `Φ_min(a,r) < Φ < Φ_max(a,r)`.

Status: FULL. The paper's `H(Φ)` is taken verbatim from `eq:adapt_ss`; the derivation of that
state-space form from the trading model is the paper's modelling step and is not formalized. -/
theorem lem_adapt_schur_full (ρF a r Φ : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 < ρF) (hρ1 : ρF < 1) :
    SchurStable (adaptH ρF a r Φ) ↔ (phiMin a r < Φ ∧ Φ < phiMax a r) := by
  have hρ : ‖(ρF : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have step : SchurStable (adaptH ρF a r Φ) ↔
      (∀ z : ℂ, z ^ 2 - ((a + r + Φ : ℝ) : ℂ) * z + ((a * r + Φ : ℝ) : ℂ) = 0 → ‖z‖ < 1) := by
    unfold SchurStable
    simp only [adaptH_charpoly]
    constructor
    · intro h z hz
      exact h z (by rw [hz, mul_zero])
    · intro h z hz
      rcases mul_eq_zero.mp hz with h1 | h1
      · rw [sub_eq_zero.mp h1]; exact hρ
      · exact h z h1
  rw [step, jury_quadratic_iff]
  unfold phiMin phiMax
  constructor
  · rintro ⟨hc, hb⟩
    obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
    obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hprod : 0 < (1 - a) * (1 - r) := mul_pos (by linarith) (by linarith)
    refine ⟨abs_lt.mpr ⟨by nlinarith, by linarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- **Lemma `lem:adapt_schur`, boundary `Φ = Φ_min`:** `-1` is an eigenvalue (a real eigenvalue
crosses `-1`). -/
theorem lem_adapt_schur_phiMin_root (ρF a r : ℝ) :
    ((-1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (adaptH ρF a r (phiMin a r)).map (fun x : ℝ => (x : ℂ))).det = 0 := by
  rw [adaptH_charpoly]
  unfold phiMin
  push_cast
  ring

/-- **Lemma `lem:adapt_schur`, boundary `Φ = Φ_max`:** every root `z` of the quadratic factor has
`‖z‖ = 1`, nonzero imaginary part (a complex-conjugate pair on the unit circle), and real part
`cos φ = (1 + a + r - a r)/2 = 1 - (1-a)(1-r)/2 ∈ (1/2, 1)`. -/
theorem lem_adapt_schur_phiMax_unit_circle (a r : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (_hr0 : 0 ≤ r)
    (hr1 : r < 1) (z : ℂ)
    (hz : z ^ 2 - ((a + r + phiMax a r : ℝ) : ℂ) * z + ((a * r + phiMax a r : ℝ) : ℂ) = 0) :
    ‖z‖ = 1 ∧ z.im ≠ 0 ∧ z.re = (1 + a + r - a * r) / 2 ∧
      (1 + a + r - a * r) / 2 = 1 - (1 - a) * (1 - r) / 2 ∧
      1 / 2 < (1 + a + r - a * r) / 2 ∧ (1 + a + r - a * r) / 2 < 1 := by
  unfold phiMax at hz
  set b : ℝ := 1 + a + r - a * r with hb
  have hb' : a + r + (1 - a * r) = b := by rw [hb]; ring
  have hc' : a * r + (1 - a * r) = 1 := by ring
  rw [hb', hc'] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_two, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_re, sub_im,
    add_im, mul_im, zero_im] at hre him
  have hprod : 0 < (1 - a) * (1 - r) := mul_pos (by linarith) (by linarith)
  have hb1 : b < 2 := by rw [hb]; nlinarith
  have hb0 : 1 < b := by rw [hb]; nlinarith
  -- imaginary part: 2 re im - b im = 0
  have him' : z.im * (2 * z.re - b) = 0 := by linarith
  have hy : z.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    -- re^2 - b re + 1 = 0 with b < 2 has no real solution
    nlinarith [sq_nonneg (z.re - b / 2)]
  have hx : z.re = b / 2 := by
    rcases mul_eq_zero.mp him' with h | h
    · exact absurd h hy
    · linarith
  have hn2 : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hx] at hre ⊢
    nlinarith
  refine ⟨?_, hy, hx, by ring, by linarith, by linarith⟩
  have := norm_nonneg z
  nlinarith

/-! ## 3. Proposition `prop:cara_return_ema`(ii): the `K = 1` Schur iff -/

/-- The `2 × 2` transition matrix for `[I_t, ỹ_{t+1}]` written in the Online Supplement proof of
Proposition `prop:cara_return_ema`(ii): `[[ā, -w], [κ(1-ā)/(1-B_M), r]]`. -/
noncomputable def caraK1Matrix (abar r w κ BM : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![abar, -w; κ * (1 - abar) / (1 - BM), r]

/-- `B_max(ā, r) = (1 - ā r)/(2 - ā - r)`. -/
noncomputable def Bmax (abar r : ℝ) : ℝ := (1 - abar * r) / (2 - abar - r)

/-- **Proposition `prop:cara_return_ema`(ii), `K = 1` Schur iff.** With `ā, r ∈ [0,1)`, `w ≥ 0`,
and `B_M = κ w/(1 - r) ∈ [0, 1)`, the transition matrix is Schur stable iff `B_M < B_max(ā, r)`.

Status: the iff is FULL for the transition matrix as stated in the Supplement proof; the derivation
of that matrix from the equilibrium recursion (inventory law of motion and pricing rule) is not
formalized. The hypothesis `w ≥ 0` of the paper is not needed for this matrix statement once
`0 ≤ B_M` is assumed. -/
theorem cara_K1_schur_iff (abar r w κ : ℝ) (ha0 : 0 ≤ abar) (ha1 : abar < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (_hw : 0 ≤ w) (hB0 : 0 ≤ κ * w / (1 - r)) (hB1 : κ * w / (1 - r) < 1) :
    SchurStable (caraK1Matrix abar r w κ (κ * w / (1 - r))) ↔ κ * w / (1 - r) < Bmax abar r := by
  set B := κ * w / (1 - r) with hBdef
  have hr' : 0 < 1 - r := by linarith
  have h1B : 0 < 1 - B := by linarith
  have hwk : w * κ = B * (1 - r) := by rw [hBdef]; field_simp
  set c : ℝ := abar * r + B * (1 - abar) * (1 - r) / (1 - B) with hc
  have hpoly : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (caraK1Matrix abar r w κ B).map (fun x : ℝ => (x : ℂ))).det =
      z ^ 2 - ((abar + r : ℝ) : ℂ) * z + (c : ℂ) := by
    intro z
    have hcw : (c : ℂ) = (abar : ℂ) * r + (w : ℂ) * (κ * (1 - abar) / (1 - B)) := by
      rw [hc]
      have h1B' : (1 - B : ℂ) ≠ 0 := by exact_mod_cast h1B.ne'
      have : ((w * κ : ℝ) : ℂ) = ((B * (1 - r) : ℝ) : ℂ) := by rw [hwk]
      push_cast at this ⊢
      field_simp
      linear_combination ((abar : ℂ) - 1) * this
    simp [caraK1Matrix, Matrix.det_fin_two, hcw]
    ring
  have step : SchurStable (caraK1Matrix abar r w κ B) ↔
      (∀ z : ℂ, z ^ 2 - ((abar + r : ℝ) : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) := by
    unfold SchurStable
    simp only [hpoly]
  rw [step, jury_quadratic_iff]
  have hden : 0 < 2 - abar - r := by linarith
  have hc0 : 0 ≤ c := by
    rw [hc]; have : 0 ≤ B * (1 - abar) * (1 - r) / (1 - B) := by
      apply div_nonneg _ h1B.le; apply mul_nonneg (mul_nonneg hB0 (by linarith)) hr'.le
    nlinarith
  -- c < 1 ↔ B < Bmax
  have hkey : c < 1 ↔ B < Bmax abar r := by
    unfold Bmax
    rw [hc, lt_div_iff₀ hden]
    have e : abar * r + B * (1 - abar) * (1 - r) / (1 - B) < 1 ↔
        B * (1 - abar) * (1 - r) < (1 - abar * r) * (1 - B) := by
      have : 1 - (abar * r + B * (1 - abar) * (1 - r) / (1 - B)) =
          ((1 - abar * r) * (1 - B) - B * (1 - abar) * (1 - r)) / (1 - B) := by
        field_simp; ring
      rw [← sub_pos, this, div_pos_iff_of_pos_right h1B, sub_pos]
    rw [e]
    constructor <;> intro h <;> nlinarith
  rw [← hkey]
  constructor
  · rintro ⟨h, -⟩; exact (abs_lt.mp h).2
  · intro h
    refine ⟨abs_lt.mpr ⟨by linarith, h⟩, abs_lt.mpr ⟨by nlinarith, ?_⟩⟩
    -- abar + r < 1 + c  ⇐  (1 - abar)(1 - r) > 0
    have : 0 < (1 - abar) * (1 - r) := mul_pos (by linarith) hr'
    have hcge : abar * r ≤ c := by
      rw [hc]; have : 0 ≤ B * (1 - abar) * (1 - r) / (1 - B) := by
        apply div_nonneg _ h1B.le; apply mul_nonneg (mul_nonneg hB0 (by linarith)) hr'.le
      linarith
    nlinarith

/-- **Proposition `prop:cara_return_ema`(ii):** `B_max(ā, r) - 1/2 = (ā(1-r) + r(1-ā))/(2(2-ā-r)) ≥ 0`,
and `B_max(ā, r) < 1`, for `ā, r ∈ [0,1)`. Hence any calm-branch `B_M < 1/2` is below `B_max`. -/
theorem Bmax_half_le (abar r : ℝ) (ha0 : 0 ≤ abar) (ha1 : abar < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Bmax abar r - 1 / 2 = (abar * (1 - r) + r * (1 - abar)) / (2 * (2 - abar - r)) ∧
      1 / 2 ≤ Bmax abar r ∧ Bmax abar r < 1 := by
  have hden : 0 < 2 - abar - r := by linarith
  unfold Bmax
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_lt_one hden]; nlinarith

/-! ## 4. Calm-branch Schur stability for every `K`, and the `K = 2` cubic -/

/-- Key estimate: for `‖z‖ ≥ 1` and `x ∈ [0, 1)`, `‖z - x‖ ≥ 1 - x > 0`. -/
theorem norm_sub_real_ge (z : ℂ) (x : ℝ) (hz : 1 ≤ ‖z‖) (hx0 : 0 ≤ x) :
    1 - x ≤ ‖z - (x : ℂ)‖ := by
  have h := norm_sub_norm_le z (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h
  linarith

/-- **Divided characteristic equation is nonzero outside the open disk.** With `ā ∈ [0,1)`,
`r_i ∈ [0,1)`, `β_i ≥ 0`, `B = ∑ β_i < 1/2`, for every `z` with `‖z‖ ≥ 1`:
`(1 - B)(z - ā) + (1 - ā) ∑ β_i (1 - r_i)/(z - r_i) ≠ 0`. This is the triangle-inequality step of
the Online Supplement proof of Proposition `prop:cara_return_ema`(ii) ("the rational perturbation
has modulus `≤ B_M/(1 - B_M) < 1` on `|z| ≥ 1`"). -/
theorem calm_branch_bracket_ne_zero {K : ℕ} (abar : ℝ) (r β : Fin K → ℝ) (ha0 : 0 ≤ abar)
    (ha1 : abar < 1) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hβ : ∀ i, 0 ≤ β i)
    (hB : ∑ i, β i < 1 / 2) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((1 - ∑ i, β i : ℝ) : ℂ) * (z - abar) +
      ((1 - abar : ℝ) : ℂ) * ∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i) ≠ 0 := by
  set B := ∑ i, β i with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => hβ i)
  have hza : 1 - abar ≤ ‖z - (abar : ℂ)‖ := norm_sub_real_ge z abar hz ha0
  have hterm : ∀ i, ‖(β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i)‖ ≤ β i := by
    intro i
    have hzr : 1 - r i ≤ ‖z - (r i : ℂ)‖ := norm_sub_real_ge z (r i) hz (hr0 i)
    have hpos : 0 < ‖z - (r i : ℂ)‖ := by linarith [hr1 i]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hβ i), abs_of_nonneg (by linarith [hr1 i] : (0:ℝ) ≤ 1 - r i),
      div_le_iff₀ hpos]
    have := hβ i
    nlinarith
  have hsum : ‖∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i)‖ ≤ B :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hterm i))
  intro h0
  have heq : ((1 - B : ℝ) : ℂ) * (z - abar) =
      -(((1 - abar : ℝ) : ℂ) * ∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i)) := by
    linear_combination h0
  have hn := congrArg norm heq
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 1 - B),
    abs_of_pos (by linarith : (0:ℝ) < 1 - abar)] at hn
  have h1 : (1 - B) * (1 - abar) ≤ (1 - B) * ‖z - (abar : ℂ)‖ :=
    mul_le_mul_of_nonneg_left hza (by linarith)
  have h2 : (1 - abar) * ‖∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i)‖ ≤ (1 - abar) * B :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  nlinarith

/-- **Calm-branch Schur stability for every `K` (polynomial form).** Proposition
`prop:cara_return_ema`(ii), last sentence, and the calm-branch claim of Theorem
`thm:unified_coevolution`(i): for `ā ∈ [0,1)`, memories `r_i ∈ [0,1)`, nonnegative
`β_i` with `B_M = ∑ β_i < 1/2`, the closed-loop characteristic polynomial written in the Online
Supplement,
`(1 - B_M)(z - ā)∏_i (z - r_i) + (1 - ā) ∑_i β_i (1 - r_i) ∏_{j ≠ i} (z - r_j)`,
has no root with `‖z‖ ≥ 1` (all roots strictly inside the unit disk).

Gap: the identification of this polynomial with `det(z I - A)` for the paper's `(K+1)`-dimensional
state matrix is taken from the Supplement and not formalized. -/
theorem calm_branch_charpoly_no_root_outside {K : ℕ} (abar : ℝ) (r β : Fin K → ℝ)
    (ha0 : 0 ≤ abar) (ha1 : abar < 1) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hβ : ∀ i, 0 ≤ β i) (hB : ∑ i, β i < 1 / 2) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((1 - ∑ i, β i : ℝ) : ℂ) * (z - abar) * ∏ i, (z - r i) +
      ((1 - abar : ℝ) : ℂ) * ∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (z - r j) ≠ 0 := by
  have hne : ∀ i, z - (r i : ℂ) ≠ 0 := by
    intro i h
    have := norm_sub_real_ge z (r i) hz (hr0 i)
    rw [h, norm_zero] at this
    linarith [hr1 i]
  have hP : ∏ i, (z - (r i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have herase : ∀ i, ∏ j ∈ Finset.univ.erase i, (z - (r j : ℂ)) =
      (∏ j, (z - (r j : ℂ))) / (z - r i) := by
    intro i
    rw [eq_div_iff (hne i), mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun j => z - (r j : ℂ)) (Finset.mem_univ i)
  have hrw : ((1 - ∑ i, β i : ℝ) : ℂ) * (z - abar) * ∏ i, (z - r i) +
      ((1 - abar : ℝ) : ℂ) * ∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (z - r j) =
      (∏ i, (z - (r i : ℂ))) * (((1 - ∑ i, β i : ℝ) : ℂ) * (z - abar) +
        ((1 - abar : ℝ) : ℂ) * ∑ i, (β i : ℂ) * ((1 - r i : ℝ) : ℂ) / (z - r i)) := by
    simp_rw [herase]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      field_simp
  rw [hrw]
  exact mul_ne_zero hP (calm_branch_bracket_ne_zero abar r β ha0 ha1 hr0 hr1 hβ hB z hz)

/-- **Theorem `thm:unified_coevolution`(i), `K = 2` cubic: strict Schur stability on the calm
branch.** For `ā ∈ [0,1)`, `0 ≤ r₁, r₂ < 1`, `β₁, β₂ ≥ 0`, `B_M = β₁ + β₂ < 1/2`, every complex
root of
`(1-B_M)(λ-ā)(λ-r₁)(λ-r₂) + β₁(1-r₁)(1-ā)(λ-r₂) + β₂(1-r₂)(1-ā)(λ-r₁)`
lies strictly inside the unit disk. (The paper's additional ordering `r₁ < r₂` is not needed.)
The DC/Nyquist identities of the same item are `LQG_DREE.multihorizon_k2_dc_identity` and
`LQG_DREE.multihorizon_k2_nyquist_strict_neg` (CurrentProofs/LQG_Dynamic_REE_Theorems.lean). -/
theorem unified_K2_cubic_schur (abar r₁ r₂ β₁ β₂ : ℝ) (ha0 : 0 ≤ abar) (ha1 : abar < 1)
    (hr10 : 0 ≤ r₁) (hr11 : r₁ < 1) (hr20 : 0 ≤ r₂) (hr21 : r₂ < 1) (hβ1 : 0 ≤ β₁) (hβ2 : 0 ≤ β₂)
    (hB : β₁ + β₂ < 1 / 2) (z : ℂ)
    (hz : ((1 - (β₁ + β₂) : ℝ) : ℂ) * (z - abar) * (z - r₁) * (z - r₂) +
      (β₁ : ℂ) * (1 - r₁) * (1 - abar) * (z - r₂) + (β₂ : ℂ) * (1 - r₂) * (1 - abar) * (z - r₁) = 0) :
    ‖z‖ < 1 := by
  by_contra hcon
  have hz1 : 1 ≤ ‖z‖ := le_of_not_gt hcon
  have key := calm_branch_charpoly_no_root_outside abar ![r₁, r₂] ![β₁, β₂] ha0 ha1
    (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_two] using hB) z hz1
  apply key
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, e0, e1, Finset.prod_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast at hz ⊢
  linear_combination hz

/-! ## 5. The feedback budget `S = a + κ ∑ w_i/(1 - r_i)`: cut versus halt -/

/-- Feedback budget (equation `eq:budget`): `S = a + κ ∑_i w_i/(1 - r_i)`. -/
noncomputable def budget {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : ℝ := a + κ * ∑ i, w i / (1 - r i)

/-- Activity of group `i`: `q_i = w_i/(1 - r_i)`. -/
noncomputable def activity {K : ℕ} (w r : Fin K → ℝ) (i : Fin K) : ℝ := w i / (1 - r i)

/-- **Proposition `n:target`(i), algebra of the uniform cut.** Scaling every weight by `θ` gives the
budget `a + θ (S - a)`. -/
theorem budget_uniform_cut {K : ℕ} (a κ θ : ℝ) (w r : Fin K → ℝ) :
    budget a κ (fun i => θ * w i) r = a + θ * (budget a κ w r - a) := by
  unfold budget
  simp only [add_sub_cancel_left, mul_div_assoc, ← Finset.mul_sum]
  ring

/-- **Proposition `n:target`(i), full statement for finite populations.** The uniform cut by `θ`
meets the ceiling `s̄` iff `a + θ(S - a) ≤ s̄`; for `S > a` this is `θ ≤ (s̄ - a)/(S - a)`; and two
populations with the same budget `S` (in particular the same kernel) get the same decision for every
`θ` and `s̄`. Status: FULL (the paper's statement is exactly this algebra). -/
theorem uniform_cut_decision {K L : ℕ} (a κ θ sbar : ℝ) (w r : Fin K → ℝ) (w' r' : Fin L → ℝ) :
    (budget a κ (fun i => θ * w i) r ≤ sbar ↔ a + θ * (budget a κ w r - a) ≤ sbar) ∧
    (a < budget a κ w r →
      (budget a κ (fun i => θ * w i) r ≤ sbar ↔ θ ≤ (sbar - a) / (budget a κ w r - a))) ∧
    (budget a κ w r = budget a κ w' r' →
      (budget a κ (fun i => θ * w i) r ≤ sbar ↔ budget a κ (fun i => θ * w' i) r' ≤ sbar)) := by
  refine ⟨by rw [budget_uniform_cut], fun h => ?_, fun h => ?_⟩
  · rw [budget_uniform_cut, le_div_iff₀ (by linarith)]
    constructor <;> intro h' <;> linarith
  · rw [budget_uniform_cut, budget_uniform_cut, h]

/-- The cut budget is monotone in `θ` when `S ≥ a`. -/
theorem uniform_cut_mono {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (hS : a ≤ budget a κ w r)
    {θ θ' : ℝ} (h : θ ≤ θ') :
    budget a κ (fun i => θ * w i) r ≤ budget a κ (fun i => θ' * w i) r := by
  rw [budget_uniform_cut, budget_uniform_cut]
  nlinarith

/-- `S ≥ a` for nonnegative weights, memories below one and `κ ≥ 0`. -/
theorem budget_ge_a {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i < 1) : a ≤ budget a κ w r := by
  unfold budget
  have : 0 ≤ ∑ i, w i / (1 - r i) :=
    Finset.sum_nonneg (fun i _ => div_nonneg (hw i) (by linarith [hr i]))
  nlinarith

/-- Changing only group `j`'s weight changes the budget by `κ (w'_j - w_j)/(1 - r_j)`. -/
theorem budget_change_weight {K : ℕ} (a κ : ℝ) (w w' r : Fin K → ℝ) (j : Fin K)
    (hsame : ∀ i, i ≠ j → w' i = w i) :
    budget a κ w' r - budget a κ w r = κ * ((w' j - w j) / (1 - r j)) := by
  unfold budget
  have : ∑ i, w' i / (1 - r i) - ∑ i, w i / (1 - r i) = (w' j - w j) / (1 - r j) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · ring
    · intro i _ hij; rw [hsame i hij]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  linear_combination κ * this

/-- **Budget monotonicity in weights:** raising one group's weight strictly raises `S`
(`κ > 0`, `r_j < 1`). -/
theorem budget_strictMono_weight {K : ℕ} (a κ : ℝ) (w w' r : Fin K → ℝ) (j : Fin K) (hκ : 0 < κ)
    (hr : r j < 1) (hsame : ∀ i, i ≠ j → w' i = w i) (hlt : w j < w' j) :
    budget a κ w r < budget a κ w' r := by
  have h := budget_change_weight a κ w w' r j hsame
  have : 0 < κ * ((w' j - w j) / (1 - r j)) :=
    mul_pos hκ (div_pos (by linarith) (by linarith))
  linarith

/-- **Budget monotonicity in memories:** lengthening one positive-weight group's memory
(`r_j < r'_j < 1`) strictly raises `S` (`κ > 0`). -/
theorem budget_strictMono_rate {K : ℕ} (a κ : ℝ) (w r r' : Fin K → ℝ) (j : Fin K) (hκ : 0 < κ)
    (hw : 0 < w j) (hsame : ∀ i, i ≠ j → r' i = r i) (hlt : r j < r' j) (hr1 : r' j < 1) :
    budget a κ w r < budget a κ w r' := by
  unfold budget
  have hd : ∑ i, w i / (1 - r' i) - ∑ i, w i / (1 - r i) = w j / (1 - r' j) - w j / (1 - r j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · intro i _ hij; rw [hsame i hij]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpos : 0 < w j / (1 - r' j) - w j / (1 - r j) := by
    rw [sub_pos]
    exact div_lt_div_of_pos_left hw (by linarith) (by linarith)
  nlinarith

/-- **Targeted halt.** Halting group `j` (setting its weight to `0`) gives `S - κ q_j`; it meets
`s̄` iff `κ q_j ≥ S - s̄`; and halting a group of largest activity gives the lowest post-halt budget
among single-group halts (`κ ≥ 0`). -/
theorem targeted_halt {K : ℕ} (a κ sbar : ℝ) (w r : Fin K → ℝ) (j : Fin K) :
    budget a κ (Function.update w j 0) r = budget a κ w r - κ * activity w r j ∧
    (budget a κ (Function.update w j 0) r ≤ sbar ↔ budget a κ w r - sbar ≤ κ * activity w r j) := by
  have h := budget_change_weight a κ w (Function.update w j 0) r j
    (fun i hij => Function.update_of_ne hij _ _)
  simp only [Function.update_self, zero_sub, neg_div] at h
  have e : budget a κ (Function.update w j 0) r = budget a κ w r - κ * activity w r j := by
    unfold activity; linarith
  refine ⟨e, ?_⟩
  rw [e]; constructor <;> intro h' <;> linarith

/-- Halting a largest-activity group yields the minimal post-halt budget (`κ ≥ 0`). -/
theorem largest_halt_minimal {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (j : Fin K) (hκ : 0 ≤ κ)
    (hmax : ∀ i, activity w r i ≤ activity w r j) (i : Fin K) :
    budget a κ (Function.update w j 0) r ≤ budget a κ (Function.update w i 0) r := by
  rw [(targeted_halt a κ 0 w r j).1, (targeted_halt a κ 0 w r i).1]
  nlinarith [hmax i]

/-- **Uniform stability bound** (the condition `a + κW/(1 - r_c - Δη) < 1` of Theorem `n:cost`):
with `w_i ≥ 0`, `∑ w_i = W`, `r_i ≤ r_max < 1`, `κ ≥ 0`, the budget is at most `a + κ W/(1 - r_max)`,
so that bound below one forces `S < 1`. -/
theorem uniform_stability {K : ℕ} (a κ W rmax : ℝ) (w r : Fin K → ℝ) (hκ : 0 ≤ κ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = W) (hr : ∀ i, r i ≤ rmax) (hrmax : rmax < 1) :
    budget a κ w r ≤ a + κ * W / (1 - rmax) ∧
      (a + κ * W / (1 - rmax) < 1 → budget a κ w r < 1) := by
  have hle : ∑ i, w i / (1 - r i) ≤ W / (1 - rmax) := by
    rw [← hW, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_left (hw i) (by linarith) (by linarith [hr i])
  have h1 : budget a κ w r ≤ a + κ * W / (1 - rmax) := by
    unfold budget
    rw [mul_div_assoc]
    nlinarith
  exact ⟨h1, fun h => lt_of_le_of_lt h1 h⟩

/-! ## 6. The two-market example (Introduction, Figure 1; Supplement two-class construction) -/

/-- Economy 0 weights `(W/2, W/2)`. -/
noncomputable def ex0w (W : ℝ) : Fin 2 → ℝ := ![W / 2, W / 2]
/-- Economy 0 memories `r_c ∓ Δ/√3`. -/
noncomputable def ex0r (rc Δ : ℝ) : Fin 2 → ℝ := ![rc - Δ / Real.sqrt 3, rc + Δ / Real.sqrt 3]
/-- Economy 1 weights `(W/4, 3W/4)`. -/
noncomputable def ex1w (W : ℝ) : Fin 2 → ℝ := ![W / 4, 3 * W / 4]
/-- Economy 1 memories `(r_c - Δ, r_c + Δ/3)`. -/
noncomputable def ex1r (rc Δ : ℝ) : Fin 2 → ℝ := ![rc - Δ, rc + Δ / 3]

/-- **Moments agree through order two** (Supplement: "Their moments agree through order two"),
for all `W, r_c, Δ`. -/
theorem ex_moments_match (W rc Δ : ℝ) (j : ℕ) (hj : j ≤ 2) :
    ∑ i, ex0w W i * ex0r rc Δ i ^ j = ∑ i, ex1w W i * ex1r rc Δ i ^ j := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ≠ 0 := by positivity
  interval_cases j <;> simp [ex0w, ex0r, ex1w, ex1r, Fin.sum_univ_two]
  · ring
  · ring
  · field_simp
    linear_combination (-8 * W * Δ ^ 2) * h3

/-- Economy 0 budget in closed form: with `u = 1 - r_c` and `d = Δ/√3`,
`S₀ = a + κ (W/2)(1/(u + d) + 1/(u - d))`. -/
theorem ex0_budget_closed (a κ W rc Δ : ℝ) :
    budget a κ (ex0w W) (ex0r rc Δ) =
      a + κ * (W / 2 / (1 - rc + Δ / Real.sqrt 3) + W / 2 / (1 - rc - Δ / Real.sqrt 3)) := by
  simp only [budget, ex0w, ex0r, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

theorem sqrt3_bounds : (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.732051 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The two-market example, numbers** (`a = 0.3`, `κ = 0.5`, `W = 0.2`, `r_c = 0.5`, `Δ = 0.05`):
* activities: the larger-memory class is the largest group in each economy;
* budgets `S₀ = 1497/2990 ≈ 0.50067` (reported `0.5007`) and `S₁ = 1597/3190 ≈ 0.50063`
  (reported `0.5006`), both below `1`;
* post-halt budgets: economy 0 `∈ (0.39454, 0.39455)` (reported `0.3945`, Intro `0.395`), a breach of
  the ceiling `0.375`; economy 1 `19/55 ≈ 0.34545` (reported `0.3455` / `0.345`), compliant;
* uniform cut to one third: `1097/2990 ≈ 0.36689` and `3511/9570 ≈ 0.36688` (reported `0.3669` /
  `0.367`), both compliant;
* label swap in economy 1 (halting the other class): `66/145 ≈ 0.45517` (reported `0.455`).
Status: FULL for every number listed (the roundings are the stated interval memberships). -/
theorem two_market_example :
    let a : ℝ := 3 / 10
    let κ : ℝ := 1 / 2
    let W : ℝ := 1 / 5
    let rc : ℝ := 1 / 2
    let Δ : ℝ := 1 / 20
    -- largest groups
    activity (ex0w W) (ex0r rc Δ) 0 < activity (ex0w W) (ex0r rc Δ) 1 ∧
    activity (ex1w W) (ex1r rc Δ) 0 < activity (ex1w W) (ex1r rc Δ) 1 ∧
    -- pre-intervention budgets
    budget a κ (ex0w W) (ex0r rc Δ) = 1497 / 2990 ∧
    budget a κ (ex1w W) (ex1r rc Δ) = 1597 / 3190 ∧
    (0.50065 : ℝ) ≤ 1497 / 2990 ∧ (1497 / 2990 : ℝ) < 0.50075 ∧
    (0.50055 : ℝ) ≤ 1597 / 3190 ∧ (1597 / 3190 : ℝ) < 0.50065 ∧
    -- halting the largest group
    (0.39454 : ℝ) < budget a κ (Function.update (ex0w W) 1 0) (ex0r rc Δ) ∧
    budget a κ (Function.update (ex0w W) 1 0) (ex0r rc Δ) < 0.39455 ∧
    budget a κ (Function.update (ex1w W) 1 0) (ex1r rc Δ) = 19 / 55 ∧
    (0.34545 : ℝ) < 19 / 55 ∧ (19 / 55 : ℝ) < 0.34546 ∧
    (3 / 8 : ℝ) < budget a κ (Function.update (ex0w W) 1 0) (ex0r rc Δ) ∧
    (19 / 55 : ℝ) < 3 / 8 ∧
    -- uniform cut to one third
    budget a κ (fun i => (1 / 3) * ex0w W i) (ex0r rc Δ) = 1097 / 2990 ∧
    budget a κ (fun i => (1 / 3) * ex1w W i) (ex1r rc Δ) = 3511 / 9570 ∧
    (0.36685 : ℝ) ≤ 1097 / 2990 ∧ (1097 / 2990 : ℝ) < 0.36695 ∧
    (0.36685 : ℝ) ≤ 3511 / 9570 ∧ (3511 / 9570 : ℝ) < 0.36695 ∧
    (1097 / 2990 : ℝ) < 3 / 8 ∧ (3511 / 9570 : ℝ) < 3 / 8 ∧
    -- label swap in economy 1
    budget a κ (Function.update (ex1w W) 0 0) (ex1r rc Δ) = 66 / 145 ∧
    (0.4545 : ℝ) ≤ 66 / 145 ∧ (66 / 145 : ℝ) < 0.4555 := by
  intro a κ W rc Δ
  obtain ⟨hs1, hs2⟩ := sqrt3_bounds
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  -- economy 0 activities: q₀ = (1/10)/(1/2 + d), q₁ = (1/10)/(1/2 - d), d = (1/20)/√3
  set d : ℝ := 1 / 20 / Real.sqrt 3 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < 1 / 30 := by
    rw [hd, div_lt_iff₀ hs0]; nlinarith
  have hd2 : d ^ 2 = 1 / 1200 := by rw [hd, div_pow, h3]; norm_num
  have hu1 : 0 < 1 - (1 / 2 - d) := by linarith
  have hu2 : 0 < 1 - (1 / 2 + d) := by linarith
  have e0r : ex0r rc Δ = ![1 / 2 - d, 1 / 2 + d] := by simp [ex0r, rc, Δ, d]
  have e0w : ex0w W = ![1 / 10, 1 / 10] := by
    ext i; fin_cases i <;> simp [ex0w, W] <;> norm_num
  have e1r : ex1r rc Δ = ![9 / 20, 31 / 60] := by
    ext i; fin_cases i <;> simp [ex1r, rc, Δ] <;> norm_num
  have e1w : ex1w W = ![1 / 20, 3 / 20] := by
    ext i; fin_cases i <;> simp [ex1w, W] <;> norm_num
  -- post-halt budget of economy 0: a + κ (1/10)/(1/2 + d)
  have hhalt0 : budget a κ (Function.update (ex0w W) 1 0) (ex0r rc Δ) =
      3 / 10 + 1 / 2 * ((1 / 10) / (1 / 2 + d)) := by
    rw [e0w, e0r]
    simp [budget, Fin.sum_univ_two, a, κ]
    ring_nf
  have hsq : (1:ℝ) / 20 / Real.sqrt 3 = Real.sqrt 3 / 60 := by
    field_simp; linear_combination (-20 : ℝ) * h3
  have hx_lo : (0.5288675 : ℝ) < 1 / 2 + d := by rw [hd, hsq]; linarith
  have hx_hi : 1 / 2 + d < (0.52886752 : ℝ) := by rw [hd, hsq]; linarith
  have hxpos : 0 < 1 / 2 + d := by linarith
  have hq_lo : (0.18908 : ℝ) < (1 / 10) / (1 / 2 + d) := by
    rw [lt_div_iff₀ hxpos]; nlinarith
  have hq_hi : (1 / 10) / (1 / 2 + d) < (0.18910 : ℝ) := by
    rw [div_lt_iff₀ hxpos]; nlinarith
  have hH0lo : (0.39454 : ℝ) < 3 / 10 + 1 / 2 * ((1 / 10) / (1 / 2 + d)) := by linarith
  have hH0hi : 3 / 10 + 1 / 2 * ((1 / 10) / (1 / 2 + d)) < (0.39455 : ℝ) := by linarith
  have hne1 : (1 - (1 / 2 - d) : ℝ) ≠ 0 := hu1.ne'
  have hne2 : (1 - (1 / 2 + d) : ℝ) ≠ 0 := hu2.ne'
  have hkey1 : (1 / 10 : ℝ) / (1 - (1 / 2 - d)) + 1 / 10 / (1 - (1 / 2 + d)) = 120 / 299 := by
    rw [div_add_div _ _ hne1 hne2, div_eq_iff (mul_ne_zero hne1 hne2)]
    linear_combination (120 / 299 : ℝ) * hd2
  have hkey3 : (1 / 3 * (1 / 10) : ℝ) / (1 - (1 / 2 - d)) + 1 / 3 * (1 / 10) / (1 - (1 / 2 + d)) =
      40 / 299 := by
    rw [div_add_div _ _ hne1 hne2, div_eq_iff (mul_ne_zero hne1 hne2)]
    linear_combination (40 / 299 : ℝ) * hd2
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  · rw [e0w, e0r]; simp only [activity, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_lt_div_of_pos_left (by norm_num) hu2 (by linarith)
  · rw [e1w, e1r]; simp only [activity, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [e0w, e0r]
    simp only [budget, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, κ]
    rw [hkey1]; norm_num
  · rw [e1w, e1r]; simp only [budget, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, κ]
    norm_num
  · rw [hhalt0]; exact hH0lo
  · rw [hhalt0]; exact hH0hi
  · rw [e1w, e1r]; simp [budget, Fin.sum_univ_two, a, κ]; norm_num
  · rw [hhalt0]; linarith
  · rw [e0w, e0r]
    simp only [budget, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, κ]
    rw [hkey3]; norm_num
  · rw [e1w, e1r]; simp only [budget, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, κ]
    norm_num
  · rw [e1w, e1r]; simp [budget, Fin.sum_univ_two, a, κ]; norm_num

/-- **Two-class construction for general parameters.** For `κ, W > 0`, `Δ > 0` and
`r_c + Δ < 1`: the class at the larger memory is the largest group in each economy, and halting it
leaves `H₀(Δ) = a + κ (W/2)/(1 - r_c + Δ/√3)` and `H₁(Δ) = a + κ (W/4)/(1 - r_c + Δ)` (the functions
used in `two_class_limits`). -/
theorem ex_halt_closed (a κ W rc Δ : ℝ) (hW : 0 < W) (hΔ : 0 < Δ) (hrc : rc + Δ < 1) :
    activity (ex0w W) (ex0r rc Δ) 0 < activity (ex0w W) (ex0r rc Δ) 1 ∧
    activity (ex1w W) (ex1r rc Δ) 0 < activity (ex1w W) (ex1r rc Δ) 1 ∧
    budget a κ (Function.update (ex0w W) 1 0) (ex0r rc Δ) =
      a + κ * (W / 2 / (1 - rc + Δ / Real.sqrt 3)) ∧
    budget a κ (Function.update (ex1w W) 1 0) (ex1r rc Δ) = a + κ * (W / 4 / (1 - rc + Δ)) := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hs1 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hd0 : 0 < Δ / Real.sqrt 3 := div_pos hΔ hs0
  have hd1 : Δ / Real.sqrt 3 < Δ := by
    rw [div_lt_iff₀ hs0]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [activity, ex0w, ex0r, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  · simp only [activity, ex1w, ex1r, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [budget, ex0w, ex0r, Fin.sum_univ_two, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, add_zero]
    ring_nf
  · simp only [budget, ex1w, ex1r, Fin.sum_univ_two, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, add_zero]
    ring_nf

/-- **Supplement two-class construction, `Δ ↓ 0`.** With `u = 1 - r_c > 0`, `κ > 0`, `W > 0`:
the post-halt budgets (halting the largest group) are
`H₀(Δ) = a + κ (W/2)/(u + Δ/√3)` and `H₁(Δ) = a + κ (W/4)/(u + Δ)`; they converge to
`a + κW/(2u)` and `a + κW/(4u)` as `Δ → 0`; the fixed ceiling `a + 3κW/(8u)` lies strictly between
the limits; and the decision margin is positive explicitly for every `Δ ∈ [0, u/√3)`:
`H₁(Δ) < a + 3κW/(8u) < H₀(Δ)`. (The paper says "for all sufficiently small positive `Δ`"; the
explicit range is a strengthening.) The statement that the public response difference starts at
order `Δ³` is not formalized here (see `p1_persistence_gap` / `p1_prop_target_every_K` in the
research_extension project for the general-`K` analogue). -/
theorem two_class_limits (a κ W u : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hu : 0 < u) :
    Tendsto (fun Δ : ℝ => a + κ * (W / 2 / (u + Δ / Real.sqrt 3))) (𝓝 0)
      (𝓝 (a + κ * W / (2 * u))) ∧
    Tendsto (fun Δ : ℝ => a + κ * (W / 4 / (u + Δ))) (𝓝 0) (𝓝 (a + κ * W / (4 * u))) ∧
    a + κ * W / (4 * u) < a + 3 * κ * W / (8 * u) ∧
    a + 3 * κ * W / (8 * u) < a + κ * W / (2 * u) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → Δ < u / Real.sqrt 3 →
      a + κ * (W / 4 / (u + Δ)) < a + 3 * κ * W / (8 * u) ∧
      a + 3 * κ * W / (8 * u) < a + κ * (W / 2 / (u + Δ / Real.sqrt 3))) := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun Δ : ℝ => a + κ * (W / 2 / (u + Δ / Real.sqrt 3))) 0 := by
      apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div continuousAt_const
      · exact (continuousAt_const.add (continuousAt_id.div_const _))
      · simp; exact hu.ne'
    have := hc.tendsto
    convert this using 2
    simp; field_simp
  · have hc : ContinuousAt (fun Δ : ℝ => a + κ * (W / 4 / (u + Δ))) 0 := by
      apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div continuousAt_const
      · exact (continuousAt_const.add continuousAt_id)
      · simp; exact hu.ne'
    have := hc.tendsto
    convert this using 2
    simp; field_simp
  · have : κ * W / (4 * u) < 3 * κ * W / (8 * u) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hκ hW]
    linarith
  · have : 3 * κ * W / (8 * u) < κ * W / (2 * u) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos (mul_pos hκ hW) hu]
    linarith
  · intro Δ hΔ0 hΔ
    have hkw : 0 < κ * W := mul_pos hκ hW
    have hd : Δ / Real.sqrt 3 < u / 3 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [div_lt_iff₀ hs0]
      rw [lt_div_iff₀ hs0] at hΔ
      nlinarith
    have hd0 : 0 ≤ Δ / Real.sqrt 3 := div_nonneg hΔ0 hs0.le
    constructor
    · have : κ * (W / 4 / (u + Δ)) < 3 * κ * W / (8 * u) := by
        rw [show κ * (W / 4 / (u + Δ)) = κ * W / (4 * (u + Δ)) by field_simp]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hkw hu, mul_nonneg hkw.le hΔ0]
      linarith
    · have : 3 * κ * W / (8 * u) < κ * (W / 2 / (u + Δ / Real.sqrt 3)) := by
        rw [show κ * (W / 2 / (u + Δ / Real.sqrt 3)) = κ * W / (2 * (u + Δ / Real.sqrt 3)) by
          field_simp]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hkw hu, mul_pos hkw (by linarith : (0:ℝ) < u / 3 - Δ / Real.sqrt 3)]
      linarith

/-- **Panel B arithmetic (Supplement).** Verified first-class contributions `κ w₁ = 0.05` (economy 0)
and `0.025` (economy 1); their difference over `τ = 0.01` is `2.5`; and
`(2 · 1.645 / 2.31e-3)^2 ∈ (2.02 · 10^6, 2.04 · 10^6)` (reported `2.03 · 10^6`). The Gaussian-tail
values `Φ(-1.25) = 0.106`, `Φ(-1.25√2) = 0.039`, and the norm `‖d‖/τ = 2.31e-3` of the first 30
impulse-response coordinates are numerical and NOT checked here. -/
theorem panelB_arith :
    (1 / 2 : ℝ) * ((1 / 5) / 2) = 0.05 ∧ (1 / 2 : ℝ) * ((1 / 5) / 4) = 0.025 ∧
    ((0.05 : ℝ) - 0.025) / 0.01 = 2.5 ∧
    (2.02e6 : ℝ) < (2 * 1.645 / 2.31e-3) ^ 2 ∧ (2 * 1.645 / 2.31e-3 : ℝ) ^ 2 < 2.04e6 := by
  norm_num

end MFGaps

#print axioms MFGaps.jury_quadratic_iff
#print axioms MFGaps.lem_adapt_schur_full
#print axioms MFGaps.lem_adapt_schur_phiMin_root
#print axioms MFGaps.lem_adapt_schur_phiMax_unit_circle
#print axioms MFGaps.cara_K1_schur_iff
#print axioms MFGaps.Bmax_half_le
#print axioms MFGaps.calm_branch_charpoly_no_root_outside
#print axioms MFGaps.unified_K2_cubic_schur
#print axioms MFGaps.uniform_cut_decision
#print axioms MFGaps.uniform_cut_mono
#print axioms MFGaps.budget_strictMono_weight
#print axioms MFGaps.budget_strictMono_rate
#print axioms MFGaps.targeted_halt
#print axioms MFGaps.largest_halt_minimal
#print axioms MFGaps.uniform_stability
#print axioms MFGaps.ex_moments_match
#print axioms MFGaps.two_market_example
#print axioms MFGaps.ex_halt_closed
#print axioms MFGaps.two_class_limits
#print axioms MFGaps.panelB_arith
