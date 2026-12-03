import PublicationRevision55a
import PublicationRevision59

/-!
# Paper 1, revision 66: Theorem S8.1 (`thm:fragility`), existence in (i) and the branch

Online Supplement, Theorem `thm:fragility`. Revision 55a proves parts (ii)–(iii) for a given maximizer `D_crit` of
`Ψ(D) = (1 - D)/(κ_-(D) S_M(D))` on `(D_*, 1)` and for a given differentiable branch. This file proves that both
exist, and part (i).

Write `D_min = ā + 2 A σ_F σ_ξ` and `D_* = max(D_min, max_i r_i)`; the hypothesis `Λ_0 > 0` of the theorem is
`D_min < 1` (`CurrentMM.p1_fragility_discriminant_pos_iff` at `D = 1`).

* `fragPsi_maximizer`: `Ψ` has a maximizer `D_crit` in the open interval `(D_*, 1)`. If `D_* = max_i r_i`, `Ψ → 0` at
  both ends. If `D_* = D_min > max_i r_i`, `Ψ` is continuous on `[D_min, 1]` and `Ψ(D_min + h) > Ψ(D_min)` for an
  explicit small `h` (the square root in `κ_-` makes `κ_-` fall like `√h`).
* `lambda_crit_bounds`: `0 < λ_crit = Ψ(D_crit) < 1/(κ_-(1) S_M(1))`.
* `equilibrium_exists_below`: for `0 ≤ λ < λ_crit` there is `D ∈ (D_crit, 1]` with `F_-(D; λ) = 0`; with
  `κ = κ_-(D)` and `V = σ_F² + κ² σ_ξ²/D²` the triple solves the system of Theorem 5.1 for the weights `λ w_i`, and
  the state dynamics are Schur stable.
* `no_equilibrium_above`: for `λ > λ_crit` the system has no real solution `(κ, D, V)` with `D ∈ (D_*, 1]`.
* `thm_S8_1_i`: the four statements together.
* `branch_exists_of_FD_ne_zero`: at any point of the branch with `F_D ≠ 0` there is a differentiable function
  `D(·)` through it that solves `F_-(D(μ); μ) = 0` for `μ` near `λ` (inverse function theorem for `Ψ`).
* `thm_S8_1_branch`: near the fold every `D ∈ (D_crit, D_crit + δ)` lies on such a branch, with `λ = Ψ(D) < λ_crit`.
* `thm_S8_1_branch_asymptotics`: the asymptotics of Revision 55a hold along these branches, with no branch assumed.
* `fold_sensitivity_of_deriv_ne_zero`: any quantity `v(D)` with `v'` continuous and nonzero at `D_crit` has
  `|dv/dλ|` of order `(λ_crit - λ)^{-1/2}` along the branch.
-/

namespace Paper1Revision66

open Set Filter Topology Finset CurrentMM Paper1Revision55a

/-- `Ψ(D) = (1 - D)/(κ_-(D) S_M(D))`: the feedback intensity at which `D` solves `F_-(D; λ) = 0`. -/
noncomputable def fragPsi {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  (1 - x) / fragG A sF sXi abar w r x

theorem continuous_kappaMinus (A sF sXi abar : ℝ) : Continuous (p1_kappaMinus A sF sXi abar) := by
  unfold p1_kappaMinus p1_fragilityDisc
  fun_prop

theorem fragDisc_factor (A sF sXi abar x : ℝ) :
    p1_fragilityDisc A sF sXi abar x =
      (x - abar - 2 * A * sF * sXi) * (x - abar + 2 * A * sF * sXi) := by
  unfold p1_fragilityDisc; ring

/-- `κ_-` is positive on `[D_min, ∞)`, the left end included. -/
theorem kappaMinus_pos_of_le (A sF sXi abar x : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hab0 : 0 ≤ abar) (hx : abar + 2 * A * sF * sXi ≤ x) : 0 < p1_kappaMinus A sF sXi abar x := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hu : 0 < x - abar := by linarith
  have hlt : p1_fragilityDisc A sF sXi abar x < (x - abar) ^ 2 := by
    unfold p1_fragilityDisc
    have : 0 < 4 * A ^ 2 * sF ^ 2 * sXi ^ 2 := by positivity
    linarith
  have hs : Real.sqrt (p1_fragilityDisc A sF sXi abar x) < x - abar := (Real.sqrt_lt' hu).mpr hlt
  unfold p1_kappaMinus
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

/-- `κ_-` is decreasing on `[D_min, 1]`. -/
theorem kappaMinus_antitoneOn (A sF sXi abar : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hab0 : 0 ≤ abar) :
    AntitoneOn (p1_kappaMinus A sF sXi abar) (Icc (abar + 2 * A * sF * sXi) 1) := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hd : ∀ x ∈ interior (Icc (abar + 2 * A * sF * sXi) 1),
      HasDerivAt (p1_kappaMinus A sF sXi abar) (p1_kappaMinusDeriv A sF sXi abar x) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi
      ((p1_fragility_discriminant_pos_iff A sF sXi abar x hA hsF hsXi (by linarith [hx.1])).mpr hx.1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_kappaMinus A sF sXi abar).continuousOn
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  rw [(hd x hx).deriv]
  rw [interior_Icc] at hx
  exact (p1_fragility_kappaMinus_deriv_signs A sF sXi abar x hA hsF hsXi hab0 hx.1).2.1.le

theorem SM_pos {K : ℕ} (hK : 0 < K) (w r : Fin K → ℝ) (x : ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, r i < x) :
    0 < ∑ i, w i / (x - r i) :=
  sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hx i))) ⟨⟨0, hK⟩, mem_univ _⟩

theorem SM_antitone {K : ℕ} (w r : Fin K → ℝ) (x y : ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, r i < x)
    (hxy : x ≤ y) : ∑ i, w i / (y - r i) ≤ ∑ i, w i / (x - r i) :=
  sum_le_sum (fun i _ => div_le_div_of_nonneg_left (hw i).le (sub_pos.mpr (hx i)) (by linarith))

theorem fragG_pos_of_le {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) : 0 < fragG A sF sXi abar w r x :=
  mul_pos (kappaMinus_pos_of_le A sF sXi abar x hA hsF hsXi hab0 hDmin) (SM_pos hK w r x hw hx)

theorem continuousAt_fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, r i < x) :
    ContinuousAt (fragG A sF sXi abar w r) x := by
  show ContinuousAt (fun x => p1_kappaMinus A sF sXi abar x * ∑ i, w i / (x - r i)) x
  exact (continuous_kappaMinus A sF sXi abar).continuousAt.mul (hasDerivAt_SM w r x hx).continuousAt

theorem continuousAt_fragPsi {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) :
    ContinuousAt (fragPsi A sF sXi abar w r) x := by
  show ContinuousAt (fun x => (1 - x) / fragG A sF sXi abar w r x) x
  exact (continuousAt_const.sub continuousAt_id).div (continuousAt_fragG A sF sXi abar w r x hx)
    (fragG_pos_of_le hK A sF sXi abar w r x hA hsF hsXi hab0 hw hx hDmin).ne'

theorem fragPsi_one {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) : fragPsi A sF sXi abar w r 1 = 0 := by
  simp [fragPsi]

theorem fragPsi_pos {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi ≤ x) (hx1 : x < 1) :
    0 < fragPsi A sF sXi abar w r x :=
  div_pos (by linarith) (fragG_pos_of_le hK A sF sXi abar w r x hA hsF hsXi hab0 hw hx hDmin)

/-- **At `D_min`, `Ψ` increases.** If every rate is below `D_min < 1`, some `D ∈ (D_min, 1)` has
`Ψ(D) > Ψ(D_min)`. -/
theorem fragPsi_increases_at_Dmin {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDmin1 : abar + 2 * A * sF * sXi < 1) (hr : ∀ i, r i < abar + 2 * A * sF * sXi) :
    ∃ D1, abar + 2 * A * sF * sXi < D1 ∧ D1 < 1 ∧
      fragPsi A sF sXi abar w r (abar + 2 * A * sF * sXi) < fragPsi A sF sXi abar w r D1 := by
  set c := 2 * A * sF * sXi with hcdef
  have hc : 0 < c := by positivity
  set Dm := abar + c with hDm
  have hDm0 : 0 < Dm := by linarith
  set u := 1 - Dm with hu
  have hu0 : 0 < u := by linarith
  have hden : 0 < 2 * c * (Dm + u) := by positivity
  set t := min 1 (u * Dm / (2 * c * (Dm + u))) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (mul_pos hu0 hDm0) hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ u * Dm / (2 * c * (Dm + u)) := min_le_right _ _
  have hct : c * t * (Dm + u) < u * Dm := by
    have h1 : t * (2 * c * (Dm + u)) ≤ u * Dm := (le_div_iff₀ hden).mp ht2
    have h2 : 0 < u * Dm := mul_pos hu0 hDm0
    nlinarith
  set h := c * t ^ 2 / 2 with hh
  have hh0 : 0 < h := by positivity
  have htt : t ^ 2 ≤ t := by nlinarith
  have hhu : h < u := by
    have h1 : c * t * Dm < u * Dm := by nlinarith [mul_pos (mul_pos hc ht0) hu0]
    have h2 : c * t < u := lt_of_mul_lt_mul_right h1 hDm0.le
    have h3 : c * t ^ 2 ≤ c * t := mul_le_mul_of_nonneg_left htt hc.le
    rw [hh]; linarith
  have hD1 : Dm + h < 1 := by linarith
  have hrD1 : ∀ i, r i < Dm + h := fun i => by linarith [hr i]
  -- the square root at D_m + h
  have hdisc : (c * t) ^ 2 ≤ p1_fragilityDisc A sF sXi abar (Dm + h) := by
    rw [fragDisc_factor]
    have e : (Dm + h - abar - 2 * A * sF * sXi) * (Dm + h - abar + 2 * A * sF * sXi) = h * (2 * c + h) := by
      rw [hDm]; ring
    rw [e]
    have : (c * t) ^ 2 = h * (2 * c) := by rw [hh]; ring
    nlinarith
  have hsq : c * t ≤ Real.sqrt (p1_fragilityDisc A sF sXi abar (Dm + h)) := by
    calc c * t = Real.sqrt ((c * t) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hdisc
  have hdenA : 0 < 2 * A * sXi ^ 2 := by positivity
  have hκ1 : p1_kappaMinus A sF sXi abar (Dm + h) ≤ (Dm + h) * (c + h - c * t) / (2 * A * sXi ^ 2) := by
    unfold p1_kappaMinus
    apply div_le_div_of_nonneg_right _ hdenA.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : Dm + h - abar = c + h := by rw [hDm]; ring
    linarith
  have hκm : p1_kappaMinus A sF sXi abar Dm = Dm * c / (2 * A * sXi ^ 2) := by
    have h0 : p1_fragilityDisc A sF sXi abar Dm = 0 := by
      rw [fragDisc_factor, hDm]; ring
    unfold p1_kappaMinus
    rw [h0, Real.sqrt_zero, hDm]; ring
  have hκ1pos : 0 < p1_kappaMinus A sF sXi abar (Dm + h) :=
    kappaMinus_pos_of_le A sF sXi abar _ hA hsF hsXi hab0 (by linarith)
  set S0 := ∑ i, w i / (Dm - r i) with hS0
  have hS0pos : 0 < S0 := SM_pos hK w r Dm hw hr
  have hS1 : ∑ i, w i / (Dm + h - r i) ≤ S0 := SM_antitone w r Dm (Dm + h) hw hr (by linarith)
  have hS1pos : 0 < ∑ i, w i / (Dm + h - r i) := SM_pos hK w r _ hw hrD1
  have hg1 : fragG A sF sXi abar w r (Dm + h) ≤ (Dm + h) * (c + h - c * t) / (2 * A * sXi ^ 2) * S0 :=
    mul_le_mul hκ1 hS1 hS1pos.le (hκ1pos.le.trans hκ1)
  have hgm : fragG A sF sXi abar w r Dm = Dm * c / (2 * A * sXi ^ 2) * S0 := by
    show p1_kappaMinus A sF sXi abar Dm * ∑ i, w i / (Dm - r i) = _
    rw [hκm]
  have hgmpos : 0 < fragG A sF sXi abar w r Dm :=
    fragG_pos_of_le hK A sF sXi abar w r Dm hA hsF hsXi hab0 hw hr le_rfl
  have hg1pos : 0 < fragG A sF sXi abar w r (Dm + h) :=
    fragG_pos_of_le hK A sF sXi abar w r _ hA hsF hsXi hab0 hw hrD1 (by linarith)
  -- the polynomial inequality
  have hkey : u * (Dm + h) * (c + h - c * t) < (u - h) * Dm * c := by
    have e : (u - h) * Dm * c - u * (Dm + h) * (c + h - c * t) =
        c * t * (u * Dm * (1 - t / 2) - t / 2 * (c * (Dm + u)) + u * c * t ^ 2 / 2 * (1 - t / 2)) := by
      rw [hh]; ring
    have a1 : u * Dm / 2 ≤ u * Dm * (1 - t / 2) := by nlinarith [mul_pos hu0 hDm0]
    have a2 : t / 2 * (c * (Dm + u)) < u * Dm / 2 := by
      have : t / 2 * (c * (Dm + u)) = c * t * (Dm + u) / 2 := by ring
      linarith
    have a3 : 0 ≤ u * c * t ^ 2 / 2 * (1 - t / 2) := mul_nonneg (by positivity) (by linarith)
    have := mul_pos (mul_pos hc ht0)
      (by linarith : 0 < u * Dm * (1 - t / 2) - t / 2 * (c * (Dm + u)) + u * c * t ^ 2 / 2 * (1 - t / 2))
    linarith
  refine ⟨Dm + h, by linarith, hD1, ?_⟩
  unfold fragPsi
  rw [div_lt_div_iff₀ hgmpos hg1pos]
  have hSA : 0 < S0 / (2 * A * sXi ^ 2) := div_pos hS0pos hdenA
  calc (1 - Dm) * fragG A sF sXi abar w r (Dm + h)
      ≤ u * ((Dm + h) * (c + h - c * t) / (2 * A * sXi ^ 2) * S0) := mul_le_mul_of_nonneg_left hg1 hu0.le
    _ = u * (Dm + h) * (c + h - c * t) * (S0 / (2 * A * sXi ^ 2)) := by ring
    _ < (u - h) * Dm * c * (S0 / (2 * A * sXi ^ 2)) := mul_lt_mul_of_pos_right hkey hSA
    _ = (1 - (Dm + h)) * fragG A sF sXi abar w r Dm := by rw [hgm, hu]; ring

/-- **The maximizer exists** (Theorem S8.1(i), the definition of `λ_crit`). `Ψ` has a maximizer over `(D_*, 1)`
inside the open interval, where `D_* = max(D_min, max_i r_i)`. -/
theorem fragPsi_maximizer {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDmin1 : abar + 2 * A * sF * sXi < 1) (hr1 : ∀ i, r i < 1)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDstar3 : Dstar = abar + 2 * A * sF * sXi ∨ ∃ j, Dstar = r j) :
    ∃ Dc ∈ Ioo Dstar 1, ∀ D ∈ Ioo Dstar 1,
      fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hDs1 : Dstar < 1 := by
    rcases hDstar3 with h | ⟨j, h⟩
    · rw [h]; exact hDmin1
    · rw [h]; exact hr1 j
  by_cases hex : ∃ j, Dstar = r j
  · -- `D_*` is a rate: `Ψ → 0` at `D_*`
    obtain ⟨j, hj⟩ := hex
    have hin : ∀ x, Dstar < x → (∀ i, r i < x) ∧ abar + 2 * A * sF * sXi ≤ x := fun x hx =>
      ⟨fun i => lt_of_le_of_lt (hDstar2 i) hx, by linarith⟩
    set D0 := (Dstar + 1) / 2 with hD0
    have hD0a : Dstar < D0 := by rw [hD0]; linarith
    have hD0b : D0 < 1 := by rw [hD0]; linarith
    set P0 := fragPsi A sF sXi abar w r D0 with hP0
    have hP0pos : 0 < P0 :=
      fragPsi_pos hK A sF sXi abar w r D0 hA hsF hsXi hab0 hw (hin D0 hD0a).1 (hin D0 hD0a).2 hD0b
    set k1 := p1_kappaMinus A sF sXi abar 1 with hk1
    have hk1pos : 0 < k1 := kappaMinus_pos_of_le A sF sXi abar 1 hA hsF hsXi hab0 hDmin1.le
    have hanti := kappaMinus_antitoneOn A sF sXi abar hA hsF hsXi hab0
    set a := min D0 (Dstar + P0 * k1 * w j) with ha
    have haS : Dstar < a := lt_min hD0a (by have := mul_pos (mul_pos hP0pos hk1pos) (hw j); linarith)
    have haD0 : a ≤ D0 := min_le_left _ _
    have hlow : ∀ x, Dstar < x → x ≤ a → fragPsi A sF sXi abar w r x ≤ P0 := by
      intro x hx hxa
      have hx1 : x ≤ 1 := by linarith
      have hgx := fragG_pos_of_le hK A sF sXi abar w r x hA hsF hsXi hab0 hw (hin x hx).1 (hin x hx).2
      have hκx : k1 ≤ p1_kappaMinus A sF sXi abar x :=
        hanti ⟨(hin x hx).2, hx1⟩ ⟨hDmin1.le, le_rfl⟩ hx1
      have hxr : 0 < x - r j := by rw [← hj]; linarith
      have hSx : w j / (x - r j) ≤ ∑ i, w i / (x - r i) :=
        single_le_sum (f := fun i => w i / (x - r i))
          (fun i _ => (div_pos (hw i) (sub_pos.mpr ((hin x hx).1 i))).le) (mem_univ j)
      have hgl : k1 * (w j / (x - r j)) ≤ fragG A sF sXi abar w r x :=
        mul_le_mul hκx hSx (div_pos (hw j) hxr).le (hk1pos.le.trans hκx)
      have hxle : x - r j ≤ P0 * k1 * w j := by
        have := min_le_right D0 (Dstar + P0 * k1 * w j)
        rw [← hj]; linarith
      have h1 : 1 ≤ P0 * (k1 * (w j / (x - r j))) := by
        have : P0 * (k1 * (w j / (x - r j))) = P0 * k1 * w j / (x - r j) := by ring
        rw [this, le_div_iff₀ hxr]; linarith
      unfold fragPsi
      rw [div_le_iff₀ hgx]
      have h2 : P0 * (k1 * (w j / (x - r j))) ≤ P0 * fragG A sF sXi abar w r x :=
        mul_le_mul_of_nonneg_left hgl hP0pos.le
      have hx0 : 0 ≤ x := by linarith [(hin x hx).2]
      linarith
    have hcont : ContinuousOn (fragPsi A sF sXi abar w r) (Icc a 1) := fun x hx =>
      (continuousAt_fragPsi hK A sF sXi abar w r x hA hsF hsXi hab0 hw (hin x (by linarith [hx.1])).1
        (hin x (by linarith [hx.1])).2).continuousWithinAt
    obtain ⟨Dc, hDc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont
    have hD0mem : D0 ∈ Icc a 1 := ⟨haD0, hD0b.le⟩
    have hDcP : P0 ≤ fragPsi A sF sXi abar w r Dc := hmax hD0mem
    have hDc1 : Dc ≠ 1 := fun h => by
      rw [h, fragPsi_one] at hDcP; linarith
    refine ⟨Dc, ⟨by linarith [hDc.1], lt_of_le_of_ne hDc.2 hDc1⟩, fun D hD => ?_⟩
    by_cases hDa : D ≤ a
    · exact (hlow D hD.1 hDa).trans hDcP
    · exact hmax ⟨(not_le.mp hDa).le, hD.2.le⟩
  · -- `D_* = D_min` above every rate: `Ψ` is continuous on `[D_min, 1]` and increases at `D_min`
    have hDs : Dstar = abar + 2 * A * sF * sXi := by
      rcases hDstar3 with h | h
      · exact h
      · exact absurd h hex
    have hr : ∀ i, r i < abar + 2 * A * sF * sXi := fun i => by
      rw [← hDs]
      exact lt_of_le_of_ne (hDstar2 i) (fun h => hex ⟨i, h.symm⟩)
    obtain ⟨D1, hD1a, hD1b, hD1⟩ :=
      fragPsi_increases_at_Dmin hK A sF sXi abar w r hA hsF hsXi hab0 hw hDmin1 hr
    have hcont : ContinuousOn (fragPsi A sF sXi abar w r) (Icc (abar + 2 * A * sF * sXi) 1) := fun x hx =>
      (continuousAt_fragPsi hK A sF sXi abar w r x hA hsF hsXi hab0 hw
        (fun i => lt_of_lt_of_le (hr i) hx.1) hx.1).continuousWithinAt
    obtain ⟨Dc, hDc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hDmin1.le) hcont
    have h1 : fragPsi A sF sXi abar w r D1 ≤ fragPsi A sF sXi abar w r Dc := hmax ⟨hD1a.le, hD1b.le⟩
    have hmpos : 0 < fragPsi A sF sXi abar w r (abar + 2 * A * sF * sXi) :=
      fragPsi_pos hK A sF sXi abar w r _ hA hsF hsXi hab0 hw hr le_rfl hDmin1
    have hDc1 : Dc ≠ 1 := fun h => by
      rw [h, fragPsi_one] at h1; linarith
    have hDcm : Dc ≠ abar + 2 * A * sF * sXi := fun h => by
      rw [h] at h1; linarith
    rw [hDs]
    exact ⟨Dc, ⟨lt_of_le_of_ne hDc.1 (Ne.symm hDcm), lt_of_le_of_ne hDc.2 hDc1⟩,
      fun D hD => hmax ⟨hD.1.le, hD.2.le⟩⟩

/-- **The threshold is positive and below `1/(κ_-(1) S_M(1))`.** -/
theorem lambda_crit_bounds {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1) :
    0 < fragPsi A sF sXi abar w r Dc ∧
    fragPsi A sF sXi abar w r Dc <
      1 / (p1_kappaMinus A sF sXi abar 1 * ∑ i, w i / (1 - r i)) := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hDr : ∀ i, r i < Dc := fun i => lt_of_le_of_lt (hDstar2 i) hDc.1
  have hDmin : abar + 2 * A * sF * sXi ≤ Dc := by linarith [hDc.1]
  have hr1 : ∀ i, r i < 1 := fun i => lt_trans (hDr i) hDc.2
  have hgc := fragG_pos_of_le hK A sF sXi abar w r Dc hA hsF hsXi hab0 hw hDr hDmin
  have hg1 : 0 < fragG A sF sXi abar w r 1 :=
    fragG_pos_of_le hK A sF sXi abar w r 1 hA hsF hsXi hab0 hw hr1 (by linarith [hDc.2])
  have hκ : p1_kappaMinus A sF sXi abar 1 ≤ p1_kappaMinus A sF sXi abar Dc :=
    kappaMinus_antitoneOn A sF sXi abar hA hsF hsXi hab0 ⟨hDmin, hDc.2.le⟩
      ⟨by linarith [hDc.2], le_rfl⟩ hDc.2.le
  have hS := SM_antitone w r Dc 1 hw hDr hDc.2.le
  have hle : fragG A sF sXi abar w r 1 ≤ fragG A sF sXi abar w r Dc :=
    mul_le_mul hκ hS (SM_pos hK w r 1 hw hr1).le
      ((kappaMinus_pos_of_le A sF sXi abar 1 hA hsF hsXi hab0 (by linarith [hDc.2])).le.trans hκ)
  refine ⟨div_pos (by linarith [hDc.2]) hgc, ?_⟩
  show (1 - Dc) / fragG A sF sXi abar w r Dc < 1 / fragG A sF sXi abar w r 1
  calc (1 - Dc) / fragG A sF sXi abar w r Dc < 1 / fragG A sF sXi abar w r Dc :=
        div_lt_div_of_pos_right (by linarith [hDc.1]) hgc
    _ ≤ 1 / fragG A sF sXi abar w r 1 := one_div_le_one_div_of_le hg1 hle

/-- **Below the threshold an equilibrium exists on the principal branch, and it is stable.** For `0 ≤ λ < λ_crit`
there is `D ∈ (D_crit, 1]` with `F_-(D; λ) = 0`. With `κ = κ_-(D) > 0` and `V = σ_F² + κ² σ_ξ²/D²`, the triple
solves the system of Theorem 5.1 for the weights `λ w_i`, and every eigenvalue of the state transition lies in the
open unit disk. -/
theorem equilibrium_exists_below {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < fragPsi A sF sXi abar w r Dc) :
    ∃ D ∈ Ioc Dc 1,
      D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
      0 < p1_kappaMinus A sF sXi abar D ∧
      D = 1 - p1_kappaMinus A sF sXi abar D * ∑ i, lam * w i / (D - r i) ∧
      p1_kappaMinus A sF sXi abar D * (D - abar) =
        A * (sF ^ 2 + p1_kappaMinus A sF sXi abar D ^ 2 * sXi ^ 2 / D ^ 2) * D ∧
      ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
        Paper1Revision59.inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar (fun i => lam * w i) r z =
          ζ • z) → ‖ζ‖ < 1 := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hin : ∀ x ∈ Icc Dc 1, (∀ i, r i < x) ∧ abar + 2 * A * sF * sXi < x := fun x hx =>
    ⟨fun i => lt_of_le_of_lt (hDstar2 i) (lt_of_lt_of_le hDc.1 hx.1), by linarith [hDc.1, hx.1]⟩
  have hcont : ContinuousOn (fragPsi A sF sXi abar w r) (Icc Dc 1) := fun x hx =>
    (continuousAt_fragPsi hK A sF sXi abar w r x hA hsF hsXi hab0 hw (hin x hx).1
      (hin x hx).2.le).continuousWithinAt
  have hmem : lam ∈ Icc (fragPsi A sF sXi abar w r 1) (fragPsi A sF sXi abar w r Dc) := by
    rw [fragPsi_one]; exact ⟨hlam0, hlam.le⟩
  obtain ⟨D, hD, hΨ⟩ := intermediate_value_Icc' hDc.2.le hcont hmem
  have hDne : D ≠ Dc := fun h => by rw [h] at hΨ; linarith
  have hDr := (hin D hD).1
  have hDmin := (hin D hD).2
  have habD : abar < D := by linarith
  have hD0 : 0 < D := by linarith
  have hg := fragG_pos_of_le hK A sF sXi abar w r D hA hsF hsXi hab0 hw hDr hDmin.le
  have hF : D - 1 + lam * fragG A sF sXi abar w r D = 0 := by
    have : lam * fragG A sF sXi abar w r D = 1 - D := by
      rw [← hΨ]; unfold fragPsi; exact div_mul_cancel₀ _ hg.ne'
    linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar D :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar D hA hsF hsXi habD).mpr hDmin
  obtain ⟨hκpos, -, hquad, -, -⟩ :=
    p1_fragility_quadratic_roots_ordered A sF sXi abar D hA hsF hsXi hab0 habD hdisc
  set κ := p1_kappaMinus A sF sXi abar D with hκ
  have hsum : ∑ i, lam * w i / (D - r i) = lam * ∑ i, w i / (D - r i) := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  have heq1 : D = 1 - κ * ∑ i, lam * w i / (D - r i) := by
    rw [hsum]
    have : κ * (lam * ∑ i, w i / (D - r i)) = lam * fragG A sF sXi abar w r D := by
      unfold fragG; ring
    linarith
  have heq2 : κ * (D - abar) = A * (sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2) * D := by
    have h2 : κ * (D - abar) * D = A * sF ^ 2 * D ^ 2 + A * sXi ^ 2 * κ ^ 2 := by linarith [hquad]
    have h3 : A * (sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2) * D = (A * sF ^ 2 * D ^ 2 + A * sXi ^ 2 * κ ^ 2) / D := by
      field_simp
    rw [h3, ← h2]; field_simp
  refine ⟨D, ⟨lt_of_le_of_ne hD.1 (Ne.symm hDne), hD.2⟩, hF, hκpos, heq1, heq2, ?_⟩
  rcases hlam0.eq_or_lt with h0 | hpos
  · -- no feedback: weights zero
    have hD1 : D = 1 := by rw [← h0] at hF; linarith
    refine Paper1Revision59.inventory_schur_stable_of_abs κ D abar (fun i => lam * w i) r hκpos hab0 habD
      (by linarith) hr0 (fun i => lt_of_lt_of_le (hDr i) hD.2) (fun i => (hDr i).ne') heq1 ?_
    simp [← h0]
  · exact Paper1Revision59.inventory_equilibrium_schur_stable κ D abar (fun i => lam * w i) r hκpos hab0 habD
      hr0 hDr (fun i => mul_pos hpos (hw i)) heq1

/-- **Above the threshold no real equilibrium exists on `(D_*, 1]`.** -/
theorem no_equilibrium_above {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar) (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc)
    (lam : ℝ) (hlam : fragPsi A sF sXi abar w r Dc < lam) (D κ V : ℝ) (hD : D ∈ Ioc Dstar 1)
    (h1 : D = 1 - κ * ∑ i, lam * w i / (D - r i)) (h2 : κ * (D - abar) = A * V * D)
    (h3 : V = sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2) : False := by
  have hc : 0 < 2 * A * sF * sXi := by positivity
  have hDr : ∀ i, r i < D := fun i => lt_of_le_of_lt (hDstar2 i) hD.1
  have hDmin : abar + 2 * A * sF * sXi < D := by linarith [hD.1]
  have habD : abar < D := by linarith
  have hD0 : 0 < D := by linarith
  have hlc := (lambda_crit_bounds hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc).1
  have hlam0 : 0 < lam := lt_trans hlc hlam
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar D :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar D hA hsF hsXi habD).mpr hDmin
  obtain ⟨hkm, hlt, -, -, hprod⟩ :=
    p1_fragility_quadratic_roots_ordered A sF sXi abar D hA hsF hsXi hab0 habD hdisc
  set km := p1_kappaMinus A sF sXi abar D with hkmdef
  set kp := p1_kappaPlus A sF sXi abar D with hkpdef
  have hquad : A * sXi ^ 2 * κ ^ 2 - D * (D - abar) * κ + A * sF ^ 2 * D ^ 2 = 0 := by
    have e : A * V * D * D = A * sF ^ 2 * D ^ 2 + A * sXi ^ 2 * κ ^ 2 := by
      rw [h3]; field_simp
    have : κ * (D - abar) * D = A * V * D * D := by rw [h2]
    linarith
  have hAs : 0 < A * sXi ^ 2 := by positivity
  have e1 : A * sXi ^ 2 * (km + kp) = D * (D - abar) := by
    rw [hkmdef, hkpdef]; unfold p1_kappaMinus p1_kappaPlus; field_simp; ring
  have e2 : A * sXi ^ 2 * (km * kp) = A * sF ^ 2 * D ^ 2 := by
    rw [hprod]; field_simp
  have hfac : A * sXi ^ 2 * ((κ - km) * (κ - kp)) = 0 := by
    have : A * sXi ^ 2 * ((κ - km) * (κ - kp)) =
        A * sXi ^ 2 * κ ^ 2 - D * (D - abar) * κ + A * sF ^ 2 * D ^ 2 := by
      linear_combination (-κ) * e1 + e2
    rw [this, hquad]
  have hκ : km ≤ κ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hAs.ne') with h | h
    · linarith [sub_eq_zero.mp h]
    · linarith [sub_eq_zero.mp h]
  have hS := SM_pos hK w r D hw hDr
  have hsum : ∑ i, lam * w i / (D - r i) = lam * ∑ i, w i / (D - r i) := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  rw [hsum] at h1
  have hge : lam * fragG A sF sXi abar w r D ≤ κ * (lam * ∑ i, w i / (D - r i)) := by
    have : lam * fragG A sF sXi abar w r D = km * (lam * ∑ i, w i / (D - r i)) := by
      unfold fragG; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hκ (mul_pos hlam0 hS).le
  have hg := fragG_pos_of_le hK A sF sXi abar w r D hA hsF hsXi hab0 hw hDr hDmin.le
  rcases hD.2.eq_or_lt with hD1 | hD1
  · have := mul_pos hlam0 hg
    linarith
  · have hΨ : fragPsi A sF sXi abar w r D < lam := lt_of_le_of_lt (hmax D ⟨hD.1, hD1⟩) hlam
    unfold fragPsi at hΨ
    rw [div_lt_iff₀ hg] at hΨ
    linarith

/-- **Theorem S8.1(i).** With `D_* = max(D_min, max_i r_i)` and `D_min < 1`: there is `D_crit ∈ (D_*, 1)` that
maximizes `Ψ` over `(D_*, 1)`; `λ_crit = Ψ(D_crit)` lies in `(0, 1/(κ_-(1) S_M(1)))`; for every `0 ≤ λ < λ_crit` a
stable equilibrium exists on the principal branch; for every `λ > λ_crit` no real equilibrium exists on `(D_*, 1]`. -/
theorem thm_S8_1_i {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hDmin1 : abar + 2 * A * sF * sXi < 1)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDstar3 : Dstar = abar + 2 * A * sF * sXi ∨ ∃ j, Dstar = r j) :
    ∃ Dc ∈ Ioo Dstar 1,
      (∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) ∧
      0 < fragPsi A sF sXi abar w r Dc ∧
      fragPsi A sF sXi abar w r Dc < 1 / (p1_kappaMinus A sF sXi abar 1 * ∑ i, w i / (1 - r i)) ∧
      (∀ lam, 0 ≤ lam → lam < fragPsi A sF sXi abar w r Dc →
        ∃ D ∈ Ioc Dc 1,
          D - 1 + lam * fragG A sF sXi abar w r D = 0 ∧
          0 < p1_kappaMinus A sF sXi abar D ∧
          D = 1 - p1_kappaMinus A sF sXi abar D * ∑ i, lam * w i / (D - r i) ∧
          p1_kappaMinus A sF sXi abar D * (D - abar) =
            A * (sF ^ 2 + p1_kappaMinus A sF sXi abar D ^ 2 * sXi ^ 2 / D ^ 2) * D ∧
          ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
            Paper1Revision59.inventoryTransC (p1_kappaMinus A sF sXi abar D) D abar (fun i => lam * w i) r z =
              ζ • z) → ‖ζ‖ < 1) ∧
      (∀ lam, fragPsi A sF sXi abar w r Dc < lam → ∀ D κ V : ℝ, D ∈ Ioc Dstar 1 →
        D = 1 - κ * ∑ i, lam * w i / (D - r i) → κ * (D - abar) = A * V * D →
        V = sF ^ 2 + κ ^ 2 * sXi ^ 2 / D ^ 2 → False) := by
  obtain ⟨Dc, hDc, hmax⟩ := fragPsi_maximizer hK A sF sXi abar Dstar w r hA hsF hsXi hab0 hw hDmin1 hr1
    hDstar1 hDstar2 hDstar3
  obtain ⟨hl0, hl1⟩ := lambda_crit_bounds hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc
  exact ⟨Dc, hDc, hmax, hl0, hl1,
    fun lam h0 h => equilibrium_exists_below hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hr0 hDstar1
      hDstar2 hDc lam h0 h,
    fun lam h D κ V hD h1 h2 h3 => no_equilibrium_above hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw
      hDstar1 hDstar2 hDc hmax lam h D κ V hD h1 h2 h3⟩

/-- **The branch exists and is differentiable wherever `F_D ≠ 0`.** At `D` above `D_*` with
`1 + Ψ(D) g'(D) ≠ 0`, there is a function `D(·)`, differentiable at `λ = Ψ(D)`, with `D(λ) = D` and
`F_-(D(μ); μ) = 0` for every `μ` near `λ`. -/
theorem branch_exists_of_FD_ne_zero {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (D : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDr : ∀ i, r i < D) (hDmin : abar + 2 * A * sF * sXi < D)
    (hFD : 1 + fragPsi A sF sXi abar w r D * fragG' A sF sXi abar w r D ≠ 0) :
    ∃ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
      HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
      ∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D), Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0 := by
  set g := fragG A sF sXi abar w r with hgdef
  set g' := fragG' A sF sXi abar w r with hg'def
  have hnb : ∀ᶠ y in 𝓝 D, (∀ i, r i < y) ∧ abar + 2 * A * sF * sXi < y :=
    (eventually_all.mpr (fun i => lt_mem_nhds (hDr i))).and (lt_mem_nhds hDmin)
  have hgpos : ∀ y, (∀ i, r i < y) ∧ abar + 2 * A * sF * sXi < y → 0 < g y := fun y hy =>
    fragG_pos_of_le hK A sF sXi abar w r y hA hsF hsXi hab0 hw hy.1 hy.2.le
  have hder : ∀ᶠ y in 𝓝 D, HasDerivAt (fragPsi A sF sXi abar w r)
      (((-1) * g y - (1 - y) * g' y) / g y ^ 2) y := by
    filter_upwards [hnb] with y hy
    show HasDerivAt (fun x => (1 - x) / g x) _ y
    exact (((hasDerivAt_id' y).const_sub 1).congr_deriv (by ring)).fun_div
      (hasDerivAt_fragG A sF sXi abar w r y hA hsF hsXi hy.1 hy.2) (hgpos y hy).ne'
  have hgD : 0 < g D := hgpos D ⟨hDr, hDmin⟩
  have hgc : ContinuousAt g D := (hasDerivAt_fragG A sF sXi abar w r D hA hsF hsXi hDr hDmin).continuousAt
  have hg'c : ContinuousAt g' D :=
    (hasDerivAt_fragG' A sF sXi abar w r D hA hsF hsXi hDr hDmin).continuousAt
  have hcont : ContinuousAt (fun y => ((-1) * g y - (1 - y) * g' y) / g y ^ 2) D :=
    ((continuousAt_const.mul hgc).sub ((continuousAt_const.sub continuousAt_id).mul hg'c)).div
      (hgc.pow 2) (pow_ne_zero 2 hgD.ne')
  have hstrict := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hder hcont
  have hval : ((-1) * g D - (1 - D) * g' D) / g D ^ 2 =
      -(1 + fragPsi A sF sXi abar w r D * g' D) / g D := by
    unfold fragPsi
    rw [← hgdef]
    field_simp
    ring
  have hne : ((-1) * g D - (1 - D) * g' D) / g D ^ 2 ≠ 0 := by
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hFD) hgD.ne'
  have hinv := hstrict.to_localInverse hne
  have himg : hstrict.localInverse _ _ _ hne (fragPsi A sF sXi abar w r D) = D :=
    (hstrict.eventually_left_inverse hne).self_of_nhds
  refine ⟨hstrict.localInverse _ _ _ hne, _, himg, hinv.hasDerivAt, ?_⟩
  have htend : Tendsto (hstrict.localInverse _ _ _ hne) (𝓝 (fragPsi A sF sXi abar w r D)) (𝓝 D) := by
    have := hinv.hasDerivAt.continuousAt
    rw [ContinuousAt, himg] at this
    exact this
  filter_upwards [hstrict.eventually_right_inverse hne, htend.eventually hnb] with μ hμ hμnb
  have hgμ := hgpos _ hμnb
  have : μ * g (hstrict.localInverse _ _ _ hne μ) = 1 - hstrict.localInverse _ _ _ hne μ := by
    have hΨeq : ∀ y, fragPsi A sF sXi abar w r y = (1 - y) / g y := fun y => rfl
    have h := hμ
    rw [hΨeq] at h
    nth_rewrite 1 [← h]
    exact div_mul_cancel₀ _ hgμ.ne'
  linarith

/-- **Theorem S8.1, the branch at the fold.** For a maximizer `D_crit` of `Ψ` over `(D_*, 1)` there is `δ > 0`
such that every `D ∈ (D_crit, D_crit + δ)` solves `F_-(D; λ) = 0` at `λ = Ψ(D) < λ_crit` and lies on a
differentiable branch. -/
theorem thm_S8_1_branch {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, Dc < D → D < Dc + δ →
      fragPsi A sF sXi abar w r D < fragPsi A sF sXi abar w r Dc ∧
      D - 1 + fragPsi A sF sXi abar w r D * fragG A sF sXi abar w r D = 0 ∧
      ∃ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
        HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
        ∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D), Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0 := by
  have hDr : ∀ i, r i < Dc := fun i => lt_of_le_of_lt (hDstar2 i) hDc.1
  have hDmin : abar + 2 * A * sF * sXi < Dc := lt_of_le_of_lt hDstar1 hDc.1
  obtain ⟨hlc, hf0, hf1, hFDD, -⟩ :=
    thm_S8_1_ii_iii hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc hmax
  obtain ⟨δ1, c1, c2, c3, c6, hδ1, -, -, -, -, hall⟩ :=
    fragility_fold_sqrt hK A sF sXi abar Dc _ w r hA hsF hsXi hab0 hw hDr hDmin hlc hf0 hf1
  have hmem : ∀ x ∈ Icc Dc (Dc + 1), (∀ i, r i < x) ∧ abar + 2 * A * sF * sXi < x := fun x hx =>
    ⟨fun i => lt_of_lt_of_le (hDr i) hx.1, lt_of_lt_of_le hDmin hx.1⟩
  obtain ⟨δ2, hδ2, -, hbr⟩ := fold_branch_exists
    (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r) (fragG'' A sF sXi abar w r) Dc _ 1 one_pos
    (fun x hx => hasDerivAt_fragG A sF sXi abar w r x hA hsF hsXi (hmem x hx).1 (hmem x hx).2)
    (fun x hx => hasDerivAt_fragG' A sF sXi abar w r x hA hsF hsXi (hmem x hx).1 (hmem x hx).2)
    (continuousAt_fragG'' A sF sXi abar w r Dc hA hsF hsXi hDr hDmin)
    (fragG_pos hK A sF sXi abar w r Dc hA hsF hsXi hab0 hw hDr hDmin) hf0 hf1 hFDD
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun D hD1 hD2 => ?_⟩
  obtain ⟨-, hF, hlt⟩ := hbr D hD1 (lt_of_lt_of_le hD2 (by gcongr; exact min_le_right _ _))
  have hFD := (hall D _ hF hlt hD1 (lt_of_lt_of_le hD2 (by gcongr; exact min_le_left _ _))).2.2.1
  exact ⟨hlt, hF, branch_exists_of_FD_ne_zero hK A sF sXi abar w r D hA hsF hsXi hab0 hw
    (fun i => lt_trans (hDr i) hD1) (lt_trans hDmin hD1) hFD.ne'⟩

/-- **Theorem S8.1(ii)–(iii) along branches that exist.** There are `δ` and positive constants such that every
`D ∈ (D_crit, D_crit + δ)` lies on a differentiable branch `D(·)` through `λ = Ψ(D) < λ_crit`, with
`D - D_crit` of order `√(λ_crit - λ)`, and `-dD/dλ`, `dκ/dλ` and `dV/dλ` of order `(λ_crit - λ)^{-1/2}`. -/
theorem thm_S8_1_branch_asymptotics {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1, fragPsi A sF sXi abar w r D ≤ fragPsi A sF sXi abar w r Dc) :
    ∃ δ c1 c2 c3 c4 c5 c6 c7 c8 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧ 0 < c6 ∧
      0 < c7 ∧ 0 < c8 ∧
      ∀ D : ℝ, Dc < D → D < Dc + δ →
        fragPsi A sF sXi abar w r D < fragPsi A sF sXi abar w r Dc ∧
        c1 * Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ D - Dc ∧
        D - Dc ≤ c2 * Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
        ∃ (Dfun : ℝ → ℝ) (D' κ' V' : ℝ), Dfun (fragPsi A sF sXi abar w r D) = D ∧
          HasDerivAt Dfun D' (fragPsi A sF sXi abar w r D) ∧
          (∀ᶠ μ in 𝓝 (fragPsi A sF sXi abar w r D),
            Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) ∧
          HasDerivAt (fun μ => p1_kappaMinus A sF sXi abar (Dfun μ)) κ' (fragPsi A sF sXi abar w r D) ∧
          HasDerivAt (fun μ => sF ^ 2 + (p1_kappaMinus A sF sXi abar (Dfun μ) / Dfun μ) ^ 2 * sXi ^ 2) V'
            (fragPsi A sF sXi abar w r D) ∧
          c3 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ -D' ∧
          -D' ≤ c6 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
          c4 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ κ' ∧
          κ' ≤ c7 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ∧
          c5 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) ≤ V' ∧
          V' ≤ c8 / Real.sqrt (fragPsi A sF sXi abar w r Dc - fragPsi A sF sXi abar w r D) := by
  obtain ⟨-, -, -, -, -, -, δ1, c1, c2, c3, c4, c5, e1, e2, c6, c7, c8, hδ1, hc1, hc2, hc3, hc4, hc5, -, -,
    hc6, hc7, hc8, hall⟩ :=
    thm_S8_1_ii_iii hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc hmax
  obtain ⟨δ2, hδ2, hbr⟩ :=
    thm_S8_1_branch hK A sF sXi abar Dstar Dc w r hA hsF hsXi hab0 hw hDstar1 hDstar2 hDc hmax
  refine ⟨min δ1 δ2, c1, c2, c3, c4, c5, c6, c7, c8, lt_min hδ1 hδ2, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    fun D hD1 hD2 => ?_⟩
  obtain ⟨hlt, hF, Dfun, D', hDf, hDd, hev⟩ :=
    hbr D hD1 (lt_of_lt_of_le hD2 (by gcongr; exact min_le_right _ _))
  obtain ⟨h1, h2, -, -, hrest⟩ :=
    hall D _ hF hlt hD1 (lt_of_lt_of_le hD2 (by gcongr; exact min_le_left _ _))
  obtain ⟨h3, h6, hκd, h4, h7, hVd, h5, h8⟩ := hrest Dfun D' hDf hDd hev
  exact ⟨hlt, h1, h2, Dfun, D', _, _, hDf, hDd, hev, hκd, hVd, h3, h6, h4, h7, h5, h8⟩

/-- **Sensitivity of any smooth function of `D` at the fold.** Let `v` have derivative `v'` near `D_crit`, with
`v'` continuous and nonzero at `D_crit`. Then there is `δ > 0` such that, along any differentiable branch through
`D` within `δ` of `D_crit` whose slope satisfies `c₃/s ≤ -D' ≤ c₆/s`, the quantity `v(D(λ))` has derivative
`v'(D) D'` with `(|v'(D_crit)|/2)(c₃/s) ≤ |v'(D) D'| ≤ (3|v'(D_crit)|/2)(c₆/s)`. With `s = √(λ_crit - λ)` this is
the rate `(λ_crit - λ)^{-1/2}`. -/
theorem fold_sensitivity_of_deriv_ne_zero (v v' : ℝ → ℝ) (Dc : ℝ) (hv'c : ContinuousAt v' Dc)
    (hv'0 : v' Dc ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, |D - Dc| < δ → HasDerivAt v (v' D) D →
      ∀ (Dfun : ℝ → ℝ) (D' lam s c3 c6 : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
        0 ≤ c3 → 0 < s → c3 / s ≤ -D' → -D' ≤ c6 / s →
        HasDerivAt (fun μ => v (Dfun μ)) (v' D * D') lam ∧
        |v' Dc| / 2 * (c3 / s) ≤ |v' D * D'| ∧ |v' D * D'| ≤ 3 * |v' Dc| / 2 * (c6 / s) := by
  obtain ⟨δ, hδ, hb⟩ := local_pos_bounds (fun x => |v' x|) Dc hv'c.abs (abs_pos.mpr hv'0)
  refine ⟨δ, hδ, fun D hD hv Dfun D' lam s c3 c6 hDf hDd hc3 hs h3 h6 => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb D hD
  have h0 : 0 ≤ c3 / s := div_nonneg hc3 hs.le
  have hD'abs : |D'| = -D' := by rw [← abs_neg]; exact abs_of_nonneg (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · subst hDf
    exact hv.comp lam hDd
  · rw [abs_mul, hD'abs]
    exact mul_le_mul hlo h3 h0 (abs_nonneg _)
  · rw [abs_mul, hD'abs]
    exact mul_le_mul hhi h6 (by linarith) (by positivity)

end Paper1Revision66
