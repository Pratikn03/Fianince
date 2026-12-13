import PublicationRevision67
import PublicationRevision88

/-!
# Paper 1, revision 95c, part 1: Theorem S8.1 (`thm:fragility`), the global statements

Revisions 55a, 66 and 67 prove the threshold, existence below it, nonexistence above it, and the asymptotics along
some local branch. This file proves what was on paper: `F_-(·; λ)` is strictly convex and has at most two roots on
the admissible interval, `ρ` has one local maximum, and the largest root is a continuous, strictly decreasing branch
`D(·)` on `[0, λ_crit]` with `D(0) = 1` and `D(λ_crit) = D_crit`. Parts (ii) and (iii) are then stated for that branch.
-/

namespace Paper1Revision95C

open Filter Topology Set CurrentMM Paper1Revision55a Paper1Revision66 Paper1Revision67 Paper1Revision88

/-! ### A strictly convex function and the ratio `(1 - x)/g(x)` -/

section Abstract

variable {a Dc : ℝ} {g : ℝ → ℝ}

/-- The ratio `(1 - x)/g x`. -/
noncomputable def ratio (g : ℝ → ℝ) (x : ℝ) : ℝ := (1-x)/g x

theorem root_iff (hpos : ∀ x ∈ Ioc a 1, 0 < g x) {x lam : ℝ} (hx : x ∈ Ioc a 1) :
    x-1+lam*g x = 0 ↔ ratio g x = lam := by
  have := hpos x hx
  unfold ratio
  rw [div_eq_iff this.ne']
  constructor <;> intro h <;> linarith

/-- The ratio is strictly quasi-concave. -/
theorem ratio_between (hg : StrictConvexOn ℝ (Ioc a 1) g) (hpos : ∀ x ∈ Ioc a 1, 0 < g x) {x m y : ℝ}
    (hx : x ∈ Ioc a 1) (hy : y ∈ Ioc a 1) (h1 : x < m) (h2 : m < y) :
    min (ratio g x) (ratio g y) < ratio g m := by
  have hm : m ∈ Ioc a 1 := ⟨hx.1.trans h1, h2.le.trans hy.2⟩
  have gx := hpos x hx
  have gy := hpos y hy
  have gm := hpos m hm
  set l := min (ratio g x) (ratio g y) with hl
  have lx : l*g x ≤ 1-x := (le_div_iff₀ gx).mp (min_le_left _ _)
  have ly : l*g y ≤ 1-y := (le_div_iff₀ gy).mp (min_le_right _ _)
  have l0 : 0 ≤ l := le_min (div_nonneg (by linarith [hx.2]) gx.le) (div_nonneg (by linarith [hy.2]) gy.le)
  unfold ratio
  rw [lt_div_iff₀ gm]
  rcases l0.eq_or_lt with h0 | h0
  · rw [← h0]; linarith [hy.2]
  · have hd : 0 < y-x := by linarith
    have hc := hg.2 hx hy (h1.trans h2).ne (div_pos (sub_pos.mpr h2) hd) (div_pos (sub_pos.mpr h1) hd)
      (by field_simp; ring)
    have e : ((y-m)/(y-x)) • x + ((m-x)/(y-x)) • y = m := by simp only [smul_eq_mul]; field_simp; ring
    rw [e] at hc
    simp only [smul_eq_mul] at hc
    have h3 := mul_lt_mul_of_pos_left hc h0
    have h4 := mul_le_mul_of_nonneg_left lx (div_pos (sub_pos.mpr h2) hd).le
    have h5 := mul_le_mul_of_nonneg_left ly (div_pos (sub_pos.mpr h1) hd).le
    have h6 : (y-m)/(y-x)*(1-x)+(m-x)/(y-x)*(1-y) = 1-m := by field_simp; ring
    nlinarith

variable (hg : StrictConvexOn ℝ (Ioc a 1) g) (hpos : ∀ x ∈ Ioc a 1, 0 < g x) (hDc : Dc ∈ Ioo a 1)
  (hmax : ∀ x ∈ Ioo a 1, ratio g x ≤ ratio g Dc)

include hg hpos hDc hmax

theorem ratio_lt_max {x : ℝ} (hx : x ∈ Ioc a 1) (hne : x ≠ Dc) : ratio g x < ratio g Dc := by
  have hD : Dc ∈ Ioc a 1 := ⟨hDc.1, hDc.2.le⟩
  have key : ∀ m ∈ Ioo a 1, min (ratio g x) (ratio g Dc) < ratio g m → ratio g x < ratio g Dc := fun m hm h => by
    rcases min_lt_iff.mp h with h | h
    · exact h.trans_le (hmax m hm)
    · exact absurd (hmax m hm) (not_le.mpr h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key ((x+Dc)/2) ⟨by linarith [hx.1], by linarith [hDc.2]⟩
      (ratio_between hg hpos hx hD (by linarith) (by linarith))
  · exact key ((x+Dc)/2) ⟨by linarith [hx.1, hDc.1], by linarith [hDc.2, hx.2]⟩
      (by rw [min_comm]; exact ratio_between hg hpos hD hx (by linarith) (by linarith))

theorem ratio_strictMonoOn : StrictMonoOn (ratio g) (Ioc a Dc) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioc a 1 := ⟨hx.1, hx.2.trans hDc.2.le⟩
  rcases hy.2.eq_or_lt with h | h
  · rw [h]; exact ratio_lt_max hg hpos hDc hmax hx' (by rw [← h]; exact hxy.ne)
  · have h1 := ratio_between hg hpos hx' ⟨hDc.1, hDc.2.le⟩ hxy h
    rwa [min_eq_left (ratio_lt_max hg hpos hDc hmax hx' (hxy.trans h).ne).le] at h1

theorem ratio_strictAntiOn : StrictAntiOn (ratio g) (Icc Dc 1) := by
  intro x hx y hy hxy
  have hy' : y ∈ Ioc a 1 := ⟨hDc.1.trans_le hy.1, hy.2⟩
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]; exact ratio_lt_max hg hpos hDc hmax hy' (by rw [h]; exact hxy.ne')
  · have h1 := ratio_between hg hpos ⟨hDc.1, hDc.2.le⟩ hy' h hxy
    rwa [min_eq_right (ratio_lt_max hg hpos hDc hmax hy' (h.trans hxy).ne').le] at h1

/-- On the whole interval the only local maximum of the ratio is `Dc`. -/
theorem ratio_localMax_iff {x : ℝ} (hx : x ∈ Ioc a 1) : IsLocalMaxOn (ratio g) (Ioc a 1) x ↔ x = Dc := by
  constructor
  · intro h
    by_contra hne
    have h' : ∀ᶠ z in 𝓝 x, z ∈ Ioc a 1 → ratio g z ≤ ratio g x := eventually_nhdsWithin_iff.mp h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h'
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have hz : x < min Dc (x+ε/2) := lt_min h1 (by linarith)
      have h2 := ratio_strictMonoOn hg hpos hDc hmax ⟨hx.1, h1.le⟩ ⟨hx.1.trans hz, min_le_left _ _⟩ hz
      refine absurd (hball (y := min Dc (x+ε/2)) ?_ ⟨hx.1.trans hz, (min_le_left _ _).trans hDc.2.le⟩) (not_le.mpr h2)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz)]
      linarith [min_le_right Dc (x+ε/2)]
    · have hz : max Dc (x-ε/2) < x := max_lt h1 (by linarith)
      have h2 := ratio_strictAntiOn hg hpos hDc hmax ⟨le_max_left _ _, hz.le.trans hx.2⟩ ⟨h1.le, hx.2⟩ hz
      refine absurd (hball (y := max Dc (x-ε/2)) ?_ ⟨hDc.1.trans_le (le_max_left _ _), hz.le.trans hx.2⟩)
        (not_le.mpr h2)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz)]
      linarith [le_max_right Dc (x-ε/2)]
  · rintro rfl
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    rcases eq_or_ne z x with rfl | hne
    · exact le_rfl
    · exact (ratio_lt_max hg hpos hDc hmax hz hne).le

/-- The largest root as a function of `λ`: continuous, strictly decreasing, from `1` at `λ = 0` to `Dc`. -/
theorem principal_exists (hcont : ContinuousOn (ratio g) (Ioc a 1)) :
    ∃ Dp : ℝ → ℝ, Dp 0 = 1 ∧ Dp (ratio g Dc) = Dc ∧ ContinuousOn Dp (Icc 0 (ratio g Dc)) ∧
      StrictAntiOn Dp (Icc 0 (ratio g Dc)) ∧
      ∀ l ∈ Icc 0 (ratio g Dc), Dp l ∈ Icc Dc 1 ∧ IsGreatest {x ∈ Ioc a 1 | x-1+l*g x = 0} (Dp l) := by
  have hsub : Icc Dc 1 ⊆ Ioc a 1 := fun x hx => ⟨hDc.1.trans_le hx.1, hx.2⟩
  have hA := ratio_strictAntiOn hg hpos hDc hmax
  have h1 : ratio g 1 = 0 := by simp [ratio]
  have hc := hcont.mono hsub
  have himg : ratio g '' Icc Dc 1 = Icc 0 (ratio g Dc) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h1 ▸ hA.antitoneOn hx ⟨hDc.2.le, le_rfl⟩ hx.2, hA.antitoneOn ⟨le_rfl, hDc.2.le⟩ hx hx.1⟩
    · rw [← h1]; exact intermediate_value_Icc' hDc.2.le hc
  set Dp := Function.invFunOn (ratio g) (Icc Dc 1) with hDp
  have hmem : ∀ l ∈ Icc 0 (ratio g Dc), Dp l ∈ Icc Dc 1 ∧ ratio g (Dp l) = l := fun l hl => by
    rw [← himg] at hl
    exact ⟨Function.invFunOn_mem hl, Function.invFunOn_eq hl⟩
  have hleft : ∀ x ∈ Icc Dc 1, Dp (ratio g x) = x := fun x hx => hA.injOn.leftInvOn_invFunOn hx
  refine ⟨Dp, by rw [← h1]; exact hleft 1 ⟨hDc.2.le, le_rfl⟩, hleft Dc ⟨le_rfl, hDc.2.le⟩, ?_, ?_, fun l hl => ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨ratio g '' (t ∩ Icc Dc 1), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed
    · ext l
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨⟨Dp l, ⟨h2, (hmem l h3).1⟩, (hmem l h3).2⟩, h3⟩
      · rintro ⟨⟨x, ⟨h2, h3⟩, rfl⟩, h4⟩
        exact ⟨by rw [mem_preimage, hleft x h3]; exact h2, h4⟩
  · intro l hl m hm hlm
    by_contra hcon
    have := hA.antitoneOn (hmem l hl).1 (hmem m hm).1 (not_lt.mp hcon)
    rw [(hmem l hl).2, (hmem m hm).2] at this
    linarith
  · obtain ⟨h2, h3⟩ := hmem l hl
    refine ⟨h2, ⟨hsub h2, (root_iff hpos (hsub h2)).mpr h3⟩, fun x hx => ?_⟩
    have hx2 := (root_iff hpos hx.1).mp hx.2
    by_contra hcon
    have hlt := not_le.mp hcon
    have := hA h2 ⟨h2.1.trans hlt.le, hx.1.2⟩ hlt
    rw [h3, hx2] at this
    exact lt_irrefl _ this

end Abstract

/-! ### The paper's `F_-`, `ρ` and the principal branch -/

/-- `D_min = ā + 2Aσ_Fσ_ξ`. -/
noncomputable def Dmin (A sF sXi abar : ℝ) : ℝ := abar+2*A*sF*sXi

/-- The open lower end `max(D_min, max_i r_i)` of the admissible interval. -/
noncomputable def Dlow {K : ℕ} (A sF sXi abar : ℝ) (r : Fin K → ℝ) : ℝ := max (Dmin A sF sXi abar) (⨆ i, r i)

/-- The admissible interval `(max(D_min, max_i r_i), 1]`. -/
def Adm {K : ℕ} (A sF sXi abar : ℝ) (r : Fin K → ℝ) : Set ℝ := Ioc (Dlow A sF sXi abar r) 1

/-- `F_-(D; λ) = D - 1 + λ κ_-(D) S_M(D)`. -/
noncomputable def Fminus {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (lam D : ℝ) : ℝ :=
  D-1+lam*fragG A sF sXi abar w r D

/-- `ρ(D) = (1 - D)/(κ_-(D) S_M(D))`. -/
noncomputable def rho {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (D : ℝ) : ℝ := fragPsi A sF sXi abar w r D

/-- `D_crit`: a point of the open admissible interval at which `ρ` is largest. -/
def IsCrit {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (Dc : ℝ) : Prop :=
  Dc ∈ Ioo (Dlow A sF sXi abar r) 1 ∧ IsMaxOn (rho A sF sXi abar w r) (Adm A sF sXi abar r) Dc

/-- The principal branch: the largest root of `F_-(·; λ)` on the admissible interval. -/
noncomputable def principal {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (lam : ℝ) : ℝ :=
  sSup {D ∈ Adm A sF sXi abar r | Fminus A sF sXi abar w r lam D = 0}

/-- The hypotheses printed in Theorem S8.1 and the standing range `[0, 1)` of the memory rates. -/
structure FragilityData {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) : Prop where
  K0 : 0 < K
  A0 : 0 < A
  F0 : 0 < sF
  X0 : 0 < sXi
  a0 : 0 ≤ abar
  a1 : abar < 1
  w0 : ∀ i, 0 < w i
  r0 : ∀ i, 0 ≤ r i
  r1 : ∀ i, r i < 1
  disc : 0 < (1-abar)^2-4*A^2*sF^2*sXi^2

/-- The parameters of the figure below Theorem S8.1 meet the hypotheses. -/
theorem fragility_example : FragilityData (1/2) (1/4) (35/100) (3/10) (fun _ : Fin 1 => 1) (fun _ => 1/2) :=
  ⟨one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩

section Application

variable {K : ℕ} {A sF sXi abar : ℝ} {w r : Fin K → ℝ} {Dc : ℝ}

namespace FragilityData

variable (h : FragilityData A sF sXi abar w r)
include h

theorem c0 : 0 < 2*A*sF*sXi := by have := h.A0; have := h.F0; have := h.X0; positivity

theorem dmin_lt : abar+2*A*sF*sXi < 1 := by
  have h1 := h.disc
  have h2 := h.a1
  have h3 := h.c0
  nlinarith [show (1-abar)^2-4*A^2*sF^2*sXi^2 = (1-abar-2*A*sF*sXi)*(1-abar+2*A*sF*sXi) by ring]

omit h in
theorem low1 (_h : FragilityData A sF sXi abar w r) : abar+2*A*sF*sXi ≤ Dlow A sF sXi abar r := le_max_left _ _

omit h in
theorem low2 (_h : FragilityData A sF sXi abar w r) (i : Fin K) : r i ≤ Dlow A sF sXi abar r :=
  (le_ciSup (Set.finite_range r).bddAbove i).trans (le_max_right _ _)

theorem low3 : Dlow A sF sXi abar r = abar+2*A*sF*sXi ∨ ∃ j, Dlow A sF sXi abar r = r j := by
  have : Nonempty (Fin K) := ⟨⟨0, h.K0⟩⟩
  rcases max_choice (Dmin A sF sXi abar) (⨆ i, r i) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := r)
    exact Or.inr ⟨j, h1.trans hj.symm⟩

theorem rate_lt {D : ℝ} (hD : Dlow A sF sXi abar r < D) (i : Fin K) : r i < D := (h.low2 i).trans_lt hD

theorem min_lt {D : ℝ} (hD : Dlow A sF sXi abar r < D) : abar+2*A*sF*sXi < D := h.low1.trans_lt hD

theorem gpos {D : ℝ} (hD : D ∈ Adm A sF sXi abar r) : 0 < fragG A sF sXi abar w r D :=
  fragG_pos h.K0 A sF sXi abar w r D h.A0 h.F0 h.X0 h.a0 h.w0 (h.rate_lt hD.1) (h.min_lt hD.1)

theorem gder {D : ℝ} (hD : Dlow A sF sXi abar r < D) :
    HasDerivAt (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r D) D :=
  hasDerivAt_fragG A sF sXi abar w r D h.A0 h.F0 h.X0 (h.rate_lt hD) (h.min_lt hD)

/-- `κ_-(D) S_M(D)` is strictly convex on the admissible interval. -/
theorem g_convex : StrictConvexOn ℝ (Adm A sF sXi abar r) (fragG A sF sXi abar w r) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioc _ _)
    (fun x hx => (h.gder hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  have hx : x ∈ Ioo (Dlow A sF sXi abar r) 1 := by rw [← interior_Ioc]; exact hx
  have h1 : deriv (fragG A sF sXi abar w r) =ᶠ[𝓝 x] fragG' A sF sXi abar w r := by
    filter_upwards [lt_mem_nhds hx.1] with y hy using (h.gder hy).deriv
  have h2 : HasDerivAt (fragG' A sF sXi abar w r) (fragG'' A sF sXi abar w r x) x :=
    hasDerivAt_fragG' A sF sXi abar w r x h.A0 h.F0 h.X0 (h.rate_lt hx.1) (h.min_lt hx.1)
  have h3 : deriv^[2] (fragG A sF sXi abar w r) x = fragG'' A sF sXi abar w r x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h1.deriv_eq, h2.deriv]
  rw [h3]
  have h4 := fragFDD_pos h.K0 A sF sXi abar 1 w r x h.A0 h.F0 h.X0 h.a0 one_pos h.w0 (h.rate_lt hx.1)
    (h.min_lt hx.1)
  rwa [one_mul] at h4

theorem rho_cont : ContinuousOn (rho A sF sXi abar w r) (Adm A sF sXi abar r) := fun x hx =>
  (continuousAt_fragPsi h.K0 A sF sXi abar w r x h.A0 h.F0 h.X0 h.a0 h.w0 (h.rate_lt hx.1)
    (h.min_lt hx.1).le).continuousWithinAt

theorem crit_exists : ∃ Dc, IsCrit A sF sXi abar w r Dc := by
  obtain ⟨Dc, hDc, hm⟩ := fragPsi_maximizer h.K0 A sF sXi abar (Dlow A sF sXi abar r) w r h.A0 h.F0 h.X0 h.a0 h.w0
    h.dmin_lt h.r1 h.low1 h.low2 h.low3
  refine ⟨Dc, hDc, fun D hD => ?_⟩
  rcases hD.2.eq_or_lt with h1 | h1
  · have := fragPsi_pos h.K0 A sF sXi abar w r Dc h.A0 h.F0 h.X0 h.a0 h.w0 (h.rate_lt hDc.1) (h.min_lt hDc.1).le hDc.2
    rw [h1]; show fragPsi A sF sXi abar w r 1 ≤ fragPsi A sF sXi abar w r Dc
    rw [fragPsi_one]; exact this.le
  · exact hm D ⟨hD.1, h1⟩

omit h in
theorem max' (_h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) : ∀ x ∈ Ioo (Dlow A sF sXi abar
    r) 1,
    ratio (fragG A sF sXi abar w r) x ≤ ratio (fragG A sF sXi abar w r) Dc := fun _ hx => hc.2 ⟨hx.1, hx.2.le⟩

/-- **The principal branch on `[0, λ_crit]`.** -/
theorem principal_spec (hc : IsCrit A sF sXi abar w r Dc) :
    principal A sF sXi abar w r 0 = 1 ∧ principal A sF sXi abar w r (rho A sF sXi abar w r Dc) = Dc ∧
    ContinuousOn (principal A sF sXi abar w r) (Icc 0 (rho A sF sXi abar w r Dc)) ∧
    StrictAntiOn (principal A sF sXi abar w r) (Icc 0 (rho A sF sXi abar w r Dc)) ∧
    ∀ l ∈ Icc 0 (rho A sF sXi abar w r Dc), principal A sF sXi abar w r l ∈ Icc Dc 1 ∧
      IsGreatest {D ∈ Adm A sF sXi abar r | Fminus A sF sXi abar w r l D = 0} (principal A sF sXi abar w r l) := by
  obtain ⟨Dp, h1, h2, h3, h4, h5⟩ := principal_exists h.g_convex (fun _ hx => h.gpos hx) hc.1 (h.max' hc) h.rho_cont
  have hl0 : 0 ≤ rho A sF sXi abar w r Dc :=
    (fragPsi_pos h.K0 A sF sXi abar w r Dc h.A0 h.F0 h.X0 h.a0 h.w0 (h.rate_lt hc.1.1) (h.min_lt hc.1.1).le hc.1.2).le
  have he : EqOn (principal A sF sXi abar w r) Dp (Icc 0 (rho A sF sXi abar w r Dc)) := fun l hl =>
    (h5 l hl).2.csSup_eq
  refine ⟨(he ⟨le_rfl, hl0⟩).trans h1, (he ⟨hl0, le_rfl⟩).trans h2, h3.congr he, h4.congr he.symm, fun l hl => ?_⟩
  rw [he hl]; exact h5 l hl

theorem crit_pos (hc : IsCrit A sF sXi abar w r Dc) : 0 < rho A sF sXi abar w r Dc :=
  fragPsi_pos h.K0 A sF sXi abar w r Dc h.A0 h.F0 h.X0 h.a0 h.w0 (h.rate_lt hc.1.1) (h.min_lt hc.1.1).le hc.1.2

/-- Every root of `F_-(·; λ)` in the admissible interval, for `λ ≥ 0`, is a stable linear equilibrium with weights
`λ w_i`, `κ = κ_-(D)` and `V = σ_F² + κ²σ_ξ²/D²`. -/
theorem equilibrium_of_root {lam D : ℝ} (hl : 0 ≤ lam) (hD : D ∈ Adm A sF sXi abar r)
    (hF : Fminus A sF sXi abar w r lam D = 0) :
    InventoryEq abar A sF sXi (p1_kappaMinus A sF sXi abar D) D
      (sF^2+p1_kappaMinus A sF sXi abar D^2*sXi^2/D^2) (fun i => lam*w i) r := by
  have hDr := h.rate_lt hD.1
  have hDm := h.min_lt hD.1
  have hc0 := h.c0
  have habD : abar < D := by linarith
  have hD0 : 0 < D := h.a0.trans_lt habD
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar D :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar D h.A0 h.F0 h.X0 habD).mpr hDm
  obtain ⟨hκ, -, hquad, -, -⟩ :=
    p1_fragility_quadratic_roots_ordered A sF sXi abar D h.A0 h.F0 h.X0 h.a0 habD hdisc
  set κ := p1_kappaMinus A sF sXi abar D with hκd
  have hsum : ∑ i, lam*w i/(D-r i) = lam*∑ i, w i/(D-r i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have heq1 : D = 1-κ*∑ i, lam*w i/(D-r i) := by
    have h1 : κ*(lam*∑ i, w i/(D-r i)) = lam*fragG A sF sXi abar w r D := by unfold fragG; ring
    unfold Fminus at hF
    rw [hsum]; linarith
  have heq2 : κ*(D-abar) = A*(sF^2+κ^2*sXi^2/D^2)*D := by
    have h2 : κ*(D-abar)*D = A*sF^2*D^2+A*sXi^2*κ^2 := by linarith [hquad]
    have h3 : A*(sF^2+κ^2*sXi^2/D^2)*D = (A*sF^2*D^2+A*sXi^2*κ^2)/D := by field_simp
    rw [h3, ← h2]; field_simp
  refine ⟨hD0.ne', fun i => (hDr i).ne', heq1, heq2, rfl, ?_⟩
  rcases hl.eq_or_lt with h0 | hpos
  · have hD1 : D = 1 := by unfold Fminus at hF; rw [← h0] at hF; linarith
    refine Paper1Revision59.inventory_schur_stable_of_abs κ D abar (fun i => lam*w i) r hκ h.a0 habD
      (by linarith) h.r0 h.r1 (fun i => (hDr i).ne') heq1 ?_
    simp [← h0]
  · exact Paper1Revision59.inventory_equilibrium_schur_stable κ D abar (fun i => lam*w i) r hκ h.a0 habD
      h.r0 hDr (fun i => mul_pos hpos (h.w0 i)) heq1

end FragilityData

/-- **Theorem S8.1(i).** There is a unique `D_crit` in the open admissible interval at which `ρ` is largest. With
`λ_crit = ρ(D_crit)`: `0 < λ_crit < 1/(κ_-S_M(1))`; for `0 ≤ λ < λ_crit` the largest root `D(λ)` lies in
`(D_crit, 1]` and is a stable linear equilibrium; for `λ > λ_crit` the equilibrium system has no real solution, on
either impact root, with `D` in the admissible interval; `F_-(·; λ)` is strictly convex for every `λ > 0` and has at
most two roots for every `λ ≥ 0`; `ρ` has one local maximum, at `D_crit`; and the largest root is a continuous strictly
decreasing function of `λ` on `[0, λ_crit]` with `D(0) = 1` and `D(λ_crit) = D_crit`. -/
theorem supp_S8_1_i (h : FragilityData A sF sXi abar w r) :
    ∃! Dc, IsCrit A sF sXi abar w r Dc ∧
      0 < rho A sF sXi abar w r Dc ∧
      rho A sF sXi abar w r Dc < (p1_kappaMinus A sF sXi abar 1*∑ i, w i/(1-r i))⁻¹ ∧
      (∀ lam, 0 ≤ lam → lam < rho A sF sXi abar w r Dc → principal A sF sXi abar w r lam ∈ Ioc Dc 1 ∧
        InventoryEq abar A sF sXi (p1_kappaMinus A sF sXi abar (principal A sF sXi abar w r lam))
          (principal A sF sXi abar w r lam)
          (sF^2+p1_kappaMinus A sF sXi abar (principal A sF sXi abar w r lam)^2*sXi^2/
            principal A sF sXi abar w r lam^2) (fun i => lam*w i) r) ∧
      (∀ lam, rho A sF sXi abar w r Dc < lam → ¬ ∃ κ D V : ℝ, D ∈ Adm A sF sXi abar r ∧
        D = 1-κ*∑ i, lam*w i/(D-r i) ∧ κ*(D-abar) = A*V*D ∧ V = sF^2+κ^2*sXi^2/D^2) ∧
      (∀ lam, 0 < lam → StrictConvexOn ℝ (Adm A sF sXi abar r) (Fminus A sF sXi abar w r lam)) ∧
      (∀ lam, 0 ≤ lam → ∀ x ∈ Adm A sF sXi abar r, ∀ y ∈ Adm A sF sXi abar r, ∀ z ∈ Adm A sF sXi abar r,
        Fminus A sF sXi abar w r lam x = 0 → Fminus A sF sXi abar w r lam y = 0 →
        Fminus A sF sXi abar w r lam z = 0 → x = y ∨ y = z ∨ x = z) ∧
      (∀ x ∈ Adm A sF sXi abar r, IsLocalMaxOn (rho A sF sXi abar w r) (Adm A sF sXi abar r) x ↔ x = Dc) ∧
      StrictMonoOn (rho A sF sXi abar w r) (Ioc (Dlow A sF sXi abar r) Dc) ∧
      StrictAntiOn (rho A sF sXi abar w r) (Icc Dc 1) ∧
      (principal A sF sXi abar w r 0 = 1 ∧ principal A sF sXi abar w r (rho A sF sXi abar w r Dc) = Dc ∧
        ContinuousOn (principal A sF sXi abar w r) (Icc 0 (rho A sF sXi abar w r Dc)) ∧
        StrictAntiOn (principal A sF sXi abar w r) (Icc 0 (rho A sF sXi abar w r Dc)) ∧
        ∀ l ∈ Icc 0 (rho A sF sXi abar w r Dc),
          IsGreatest {D ∈ Adm A sF sXi abar r | Fminus A sF sXi abar w r l D = 0}
            (principal A sF sXi abar w r l)) := by
  obtain ⟨Dc, hc⟩ := h.crit_exists
  have hpos : ∀ x ∈ Adm A sF sXi abar r, 0 < fragG A sF sXi abar w r x := fun _ hx => h.gpos hx
  obtain ⟨p1, p2, p3, p4, p5⟩ := h.principal_spec hc
  have hb := lambda_crit_bounds h.K0 A sF sXi abar (Dlow A sF sXi abar r) Dc w r h.A0 h.F0 h.X0 h.a0 h.w0 h.low1
    h.low2 hc.1
  refine ⟨Dc, ⟨hc, hb.1, by rw [← one_div]; exact hb.2, fun lam h0 h1 => ?_, fun lam hl => ?_, fun lam hl => ?_, ?_, ?_,
    ratio_strictMonoOn h.g_convex hpos hc.1 (h.max' hc), ratio_strictAntiOn h.g_convex hpos hc.1 (h.max' hc),
    p1, p2, p3, p4, fun l hl => (p5 l hl).2⟩, fun D hD => ?_⟩
  · have h2 := p5 lam ⟨h0, h1.le⟩
    refine ⟨⟨lt_of_le_of_ne h2.1.1 fun he => ?_, h2.1.2⟩, h.equilibrium_of_root h0 h2.2.1.1 h2.2.1.2⟩
    have h3 := (root_iff hpos h2.2.1.1).mp h2.2.1.2
    rw [← he] at h3
    exact h1.ne h3.symm
  · rintro ⟨κ, D, V, hD, e1, e2, e3⟩
    exact no_equilibrium_above h.K0 A sF sXi abar (Dlow A sF sXi abar r) Dc w r h.A0 h.F0 h.X0 h.a0 h.w0 h.low1 h.low2
      hc.1 (h.max' hc) lam hl D κ V hD e1 e2 e3
  · refine ⟨convex_Ioc _ _, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have h1 := mul_lt_mul_of_pos_left (h.g_convex.2 hx hy hxy hs ht hst) hl
    simp only [Fminus, smul_eq_mul] at h1 ⊢
    have h2 : s*(x-1)+t*(y-1) = s*x+t*y-1 := by linear_combination (-1:ℝ)*hst
    nlinarith
  · intro lam _ x hx y hy z hz ex ey ez
    have rx := (root_iff hpos hx).mp ex
    have ry := (root_iff hpos hy).mp ey
    have rz := (root_iff hpos hz).mp ez
    have key : ∀ {a b c : ℝ}, a ∈ Adm A sF sXi abar r → c ∈ Adm A sF sXi abar r → a < b → b < c →
        ratio (fragG A sF sXi abar w r) a = lam → ratio (fragG A sF sXi abar w r) b = lam →
        ratio (fragG A sF sXi abar w r) c = lam → False := fun ha hc h1 h2 e1 e2 e3 => by
      have := ratio_between h.g_convex hpos ha hc h1 h2
      rw [e1, e2, e3, min_self] at this
      exact lt_irrefl _ this
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨n1, n2, n3⟩ := hne
    rcases lt_or_gt_of_ne n1 with a1 | a1 <;> rcases lt_or_gt_of_ne n2 with a2 | a2 <;>
      rcases lt_or_gt_of_ne n3 with a3 | a3
    · exact key hx hz a1 a2 rx ry rz
    · linarith
    · exact key hx hy a3 a2 rx rz ry
    · exact key hz hy a3 a1 rz rx ry
    · exact key hy hz a1 a3 ry rx rz
    · exact key hy hx a2 a3 ry rz rx
    · linarith
    · exact key hz hx a2 a1 rz ry rx
  · exact fun x hx => ratio_localMax_iff h.g_convex hpos hc.1 (h.max' hc) hx
  · exact ((ratio_localMax_iff h.g_convex hpos hc.1 (h.max' hc) ⟨hD.1.1.1, hD.1.1.2.le⟩).mp
      (hD.1.2.filter_mono inf_le_right))

/-- At `λ = 0` the function `F_-(D; 0) = D - 1` is affine, so the printed strict convexity needs `λ > 0`. -/
theorem supp_S8_1_i_zero_not_convex (h : FragilityData A sF sXi abar w r) :
    ¬ StrictConvexOn ℝ (Adm A sF sXi abar r) (Fminus A sF sXi abar w r 0) := by
  obtain ⟨Dc, hc⟩ := h.crit_exists
  intro hs
  have := hs.2 (⟨hc.1.1, hc.1.2.le⟩ : Dc ∈ Adm A sF sXi abar r) (⟨hc.1.1.trans hc.1.2,
      le_rfl⟩ : (1:ℝ) ∈ Adm A sF sXi abar r) hc.1.2.ne
    one_half_pos one_half_pos (by norm_num)
  simp only [Fminus, smul_eq_mul] at this
  linarith

/-- Above `D_crit` the derivative of `F_-` in `D` is positive at the root, for every `λ < λ_crit`. -/
theorem FD_pos (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) {D : ℝ} (h1 : Dc < D)
    (h2 : D ≤ 1) : 0 < 1+rho A sF sXi abar w r D*fragG' A sF sXi abar w r D := by
  have hDa : D ∈ Adm A sF sXi abar r := ⟨hc.1.1.trans h1, h2⟩
  have hca : Dc ∈ Adm A sF sXi abar r := ⟨hc.1.1, hc.1.2.le⟩
  have hg := h.gpos hDa
  have hgc := h.gpos hca
  have h3 := h.g_convex.convexOn.slope_le_of_hasDerivAt hca hDa h1 (h.gder hDa.1)
  have h4 : rho A sF sXi abar w r D < rho A sF sXi abar w r Dc :=
    ratio_lt_max h.g_convex (fun _ hx => h.gpos hx) hc.1 (h.max' hc) hDa h1.ne'
  have h5 : 0 ≤ rho A sF sXi abar w r D := div_nonneg (by linarith) hg.le
  have e1 : rho A sF sXi abar w r D*fragG A sF sXi abar w r D = 1-D := div_mul_cancel₀ _ hg.ne'
  have e2 : rho A sF sXi abar w r Dc*fragG A sF sXi abar w r Dc = 1-Dc := div_mul_cancel₀ _ hgc.ne'
  have h6 := mul_lt_mul_of_pos_right h4 hgc
  have h7 := mul_le_mul_of_nonneg_left h3 h5
  rw [slope_def_field, mul_div_assoc', mul_sub, e1] at h7
  have hd : 0 < D-Dc := sub_pos.mpr h1
  have h8 : -1 < (1-D-rho A sF sXi abar w r D*fragG A sF sXi abar w r Dc)/(D-Dc) := by
    rw [lt_div_iff₀ hd]; linarith
  linarith

/-- The derivative of the principal branch at `λ`. -/
noncomputable def principal' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (lam : ℝ) : ℝ :=
  -fragG A sF sXi abar w r (principal A sF sXi abar w r lam)/
    (1+lam*fragG' A sF sXi abar w r (principal A sF sXi abar w r lam))

/-- **The principal branch is differentiable on the whole interval `(0, λ_crit)`**, with a negative derivative. -/
theorem principal_hasDerivAt (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) {lam : ℝ}
    (hl : lam ∈ Ioo 0 (rho A sF sXi abar w r Dc)) :
    HasDerivAt (principal A sF sXi abar w r) (principal' A sF sXi abar w r lam) lam ∧
      principal' A sF sXi abar w r lam < 0 ∧ principal A sF sXi abar w r lam ∈ Ioo Dc 1 ∧
      rho A sF sXi abar w r (principal A sF sXi abar w r lam) = lam := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := h.principal_spec hc
  have hl' : lam ∈ Icc 0 (rho A sF sXi abar w r Dc) := ⟨hl.1.le, hl.2.le⟩
  have hr (m : ℝ) (hm : m ∈ Icc 0 (rho A sF sXi abar w r Dc)) :
      rho A sF sXi abar w r (principal A sF sXi abar w r m) = m :=
    (root_iff (fun _ hx => h.gpos hx) (p5 m hm).2.1.1).mp (p5 m hm).2.1.2
  set D := principal A sF sXi abar w r lam with hD
  have hD1 : Dc < D := by
    have := p4 hl' ⟨h.crit_pos hc |>.le, le_rfl⟩ hl.2; rwa [p2] at this
  have hD2 : D < 1 := by
    have := p4 ⟨le_rfl, (h.crit_pos hc).le⟩ hl' hl.1; rwa [p1] at this
  have hDa : D ∈ Adm A sF sXi abar r := ⟨hc.1.1.trans hD1, hD2.le⟩
  have hg := h.gpos hDa
  have hF := FD_pos h hc hD1 hD2.le
  rw [hr lam hl'] at hF
  have hder : HasDerivAt (rho A sF sXi abar w r) (-(1+lam*fragG' A sF sXi abar w r D)/fragG A sF sXi abar w r D) D := by
    have h1 : HasDerivAt (fun x => (1-x)/fragG A sF sXi abar w r x)
        (((-1)*fragG A sF sXi abar w r D-(1-D)*fragG' A sF sXi abar w r D)/fragG A sF sXi abar w r D^2) D :=
      (((hasDerivAt_id' D).const_sub 1).congr_deriv (by ring)).fun_div (h.gder hDa.1) hg.ne'
    refine h1.congr_deriv ?_
    have e1 : 1-D = lam*fragG A sF sXi abar w r D := by
      rw [← div_eq_iff hg.ne']; exact hr lam hl'
    rw [e1]; field_simp; ring
  have hne : -(1+lam*fragG' A sF sXi abar w r D)/fragG A sF sXi abar w r D ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hF.ne') hg.ne'
  have hcont : ContinuousAt (principal A sF sXi abar w r) lam := p3.continuousAt (Icc_mem_nhds hl.1 hl.2)
  have h2 := HasDerivAt.of_local_left_inverse hcont hder hne
    (by filter_upwards [Icc_mem_nhds hl.1 hl.2] with m hm using hr m hm)
  have e : (-(1+lam*fragG' A sF sXi abar w r D)/fragG A sF sXi abar w r D)⁻¹ = principal' A sF sXi abar w r lam := by
    unfold principal'
    rw [← hD, inv_div, div_neg, neg_div]
  rw [e] at h2
  exact ⟨h2, div_neg_of_neg_of_pos (neg_neg_of_pos hg) hF, ⟨hD1, hD2⟩, hr lam hl'⟩

/-- The principal branch tends to `D_crit` from above as `λ ↑ λ_crit`. -/
theorem principal_tendsto (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) :
    Tendsto (principal A sF sXi abar w r) (𝓝[<] (rho A sF sXi abar w r Dc)) (𝓝 Dc) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := h.principal_spec hc
  have h1 : ContinuousWithinAt (principal A sF sXi abar w r) (Icc 0 (rho A sF sXi abar w r Dc))
    (rho A sF sXi abar w r Dc) := p3 _ ⟨(h.crit_pos hc).le, le_rfl⟩
  rw [ContinuousWithinAt, p2] at h1
  refine h1.mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsLT (h.crit_pos hc)]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

theorem near_crit (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc), lam ∈ Ioo 0 (rho A sF sXi abar w r Dc) ∧
      principal A sF sXi abar w r lam < Dc+δ := by
  filter_upwards [Ioo_mem_nhdsLT (h.crit_pos hc), (principal_tendsto h hc).eventually (gt_mem_nhds
      (lt_add_of_pos_right Dc hδ))]
    with lam h1 h2 using ⟨h1, h2⟩

/-- `κ(λ) = κ_-(D(λ))`. -/
noncomputable def kappaP {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (lam : ℝ) : ℝ :=
  p1_kappaMinus A sF sXi abar (principal A sF sXi abar w r lam)

/-- `V(λ) = σ_F² + κ(λ)²σ_ξ²/D(λ)²`. -/
noncomputable def varP {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (lam : ℝ) : ℝ :=
  sF^2+(kappaP A sF sXi abar w r lam/principal A sF sXi abar w r lam)^2*sXi^2

theorem div_sqrt_atTop {c l : ℝ} (hc : 0 < c) : Tendsto (fun m => c/Real.sqrt (l-m)) (𝓝[<] l) atTop := by
  refine Tendsto.const_mul_atTop hc ?_ |>.congr fun m => (div_eq_mul_inv _ _).symm
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have : Tendsto (fun m : ℝ => Real.sqrt (l-m)) (𝓝 l) (𝓝 (Real.sqrt (l-l))) := by
      have hh : Continuous fun m : ℝ => Real.sqrt (l-m) := by fun_prop
      exact hh.tendsto l
    rw [sub_self, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact Real.sqrt_pos.mpr (sub_pos.mpr hm)

/-- **Theorem S8.1(ii).** `∂_{DD}F_- > 0` on the admissible interval, and as `λ ↑ λ_crit` the principal branch
satisfies `D(λ) - D_crit ≍ √(λ_crit - λ)` and the effective depth `D/κ` falls to its value at the threshold with the
same order. -/
theorem supp_S8_1_ii (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) :
    (∀ lam, 0 < lam → ∀ D ∈ Adm A sF sXi abar r, ∃ F' : ℝ → ℝ,
      (∀ᶠ x in 𝓝 D, HasDerivAt (Fminus A sF sXi abar w r lam) (F' x) x) ∧
      ∃ F'' : ℝ, 0 < F'' ∧ HasDerivAt F' F'' D) ∧
    ∃ c1 c2 e1 e2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < e1 ∧ 0 < e2 ∧
      ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
        c1*Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ principal A sF sXi abar w r lam-Dc ∧
        principal A sF sXi abar w r lam-Dc ≤ c2*Real.sqrt (rho A sF sXi abar w r Dc-lam) ∧
        e1*Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤
          principal A sF sXi abar w r lam/kappaP A sF sXi abar w r lam-Dc/p1_kappaMinus A sF sXi abar Dc ∧
        principal A sF sXi abar w r lam/kappaP A sF sXi abar w r lam-Dc/p1_kappaMinus A sF sXi abar Dc ≤
          e2*Real.sqrt (rho A sF sXi abar w r Dc-lam) := by
  refine ⟨fun lam hl D hD => ⟨fun x => 1+lam*fragG' A sF sXi abar w r x, ?_, lam*fragG'' A sF sXi abar w r D,
    fragFDD_pos h.K0 A sF sXi abar lam w r D h.A0 h.F0 h.X0 h.a0 hl h.w0 (h.rate_lt hD.1) (h.min_lt hD.1), ?_⟩, ?_⟩
  · filter_upwards [lt_mem_nhds hD.1] with x hx
    exact ((hasDerivAt_id' x).sub_const 1).add ((h.gder hx).const_mul lam)
  · exact ((hasDerivAt_fragG' A sF sXi abar w r D h.A0 h.F0 h.X0 (h.rate_lt hD.1)
      (h.min_lt hD.1)).const_mul lam).const_add 1
  · obtain ⟨-, -, -, -, -, -, δ, c1, c2, c3, c4, c5, e1, e2, c6, c7, c8, hδ, hc1, hc2, -, -, -, he1, he2, -, -, -,
      hall⟩ :=
      thm_S8_1_ii_iii h.K0 A sF sXi abar (Dlow A sF sXi abar r) Dc w r h.A0 h.F0 h.X0 h.a0 h.w0 h.low1 h.low2 hc.1
        (h.max' hc)
    refine ⟨c1, c2, e1, e2, hc1, hc2, he1, he2, ?_⟩
    filter_upwards [near_crit h hc hδ] with lam ⟨hl, hn⟩
    have h1 := ((h.principal_spec hc).2.2.2.2 lam ⟨hl.1.le, hl.2.le⟩).2.1.2
    obtain ⟨a1, a2, a3, a4, -⟩ := hall _ lam h1 hl.2 (principal_hasDerivAt h hc hl).2.2.1.1 hn
    exact ⟨a1, a2, a3, a4⟩

/-- **Theorem S8.1(iii), the finite values at the threshold and the diverging sensitivities of `κ` and `V`.** At
`λ_crit` there is a stable linear equilibrium with `D = D_crit`; its conditional variance is below `2σ_F²`, its
effective budget is below one and its impulse response of inventory is square summable. Along the principal branch
`κ(λ)` and `V(λ)` are differentiable and their derivatives are of exact order `(λ_crit - λ)^{-1/2}` and tend to `+∞`.
-/
theorem supp_S8_1_iii (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) :
    InventoryEq abar A sF sXi (p1_kappaMinus A sF sXi abar Dc) Dc (sF^2+p1_kappaMinus A sF sXi abar Dc^2*sXi^2/Dc^2)
      (fun i => rho A sF sXi abar w r Dc*w i) r ∧
    sF^2+p1_kappaMinus A sF sXi abar Dc^2*sXi^2/Dc^2 < 2*sF^2 ∧
    loopBudget (abar/Dc) (p1_kappaMinus A sF sXi abar Dc/Dc)
      (fun i => rho A sF sXi abar w r Dc*w i*(Dc-abar)/(Dc-r i)) r < 1 ∧
    Summable (fun n : ℕ => ‖((Paper1Revision59.inventoryTransC (p1_kappaMinus A sF sXi abar Dc) Dc abar
      (fun i => rho A sF sXi abar w r Dc*w i) r)^[n]
      (shockVec (p1_kappaMinus A sF sXi abar Dc) Dc (fun i => rho A sF sXi abar w r Dc*w i))) none‖^2) ∧
    (∃ c4 c5 c7 c8 : ℝ, 0 < c4 ∧ 0 < c5 ∧ 0 < c7 ∧ 0 < c8 ∧
      ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
        DifferentiableAt ℝ (kappaP A sF sXi abar w r) lam ∧ DifferentiableAt ℝ (varP A sF sXi abar w r) lam ∧
        c4/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ deriv (kappaP A sF sXi abar w r) lam ∧
        deriv (kappaP A sF sXi abar w r) lam ≤ c7/Real.sqrt (rho A sF sXi abar w r Dc-lam) ∧
        c5/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ deriv (varP A sF sXi abar w r) lam ∧
        deriv (varP A sF sXi abar w r) lam ≤ c8/Real.sqrt (rho A sF sXi abar w r Dc-lam)) ∧
    Tendsto (deriv (kappaP A sF sXi abar w r)) (𝓝[<] (rho A sF sXi abar w r Dc)) atTop ∧
    Tendsto (deriv (varP A sF sXi abar w r)) (𝓝[<] (rho A sF sXi abar w r Dc)) atTop := by
  obtain ⟨-, h0, -, -, hV, hS, δ, c1, c2, c3, c4, c5, e1, e2, c6, c7, c8, hδ, -, -, -, hc4, hc5, -, -, -, hc7, hc8,
    hall⟩ := thm_S8_1_ii_iii h.K0 A sF sXi abar (Dlow A sF sXi abar r) Dc w r h.A0 h.F0 h.X0 h.a0 h.w0 h.low1 h.low2
      hc.1 (h.max' hc)
  have hev : ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
        DifferentiableAt ℝ (kappaP A sF sXi abar w r) lam ∧ DifferentiableAt ℝ (varP A sF sXi abar w r) lam ∧
        c4/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ deriv (kappaP A sF sXi abar w r) lam ∧
        deriv (kappaP A sF sXi abar w r) lam ≤ c7/Real.sqrt (rho A sF sXi abar w r Dc-lam) ∧
        c5/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ deriv (varP A sF sXi abar w r) lam ∧
        deriv (varP A sF sXi abar w r) lam ≤ c8/Real.sqrt (rho A sF sXi abar w r Dc-lam) := by
    filter_upwards [near_crit h hc hδ] with lam ⟨hl, hn⟩
    obtain ⟨d1, d2, d3, d4⟩ := principal_hasDerivAt h hc hl
    have hsp := (h.principal_spec hc).2.2.2.2
    have h1 := (hsp lam ⟨hl.1.le, hl.2.le⟩).2.1.2
    obtain ⟨-, -, -, -, hb⟩ := hall _ lam h1 hl.2 d3.1 hn
    obtain ⟨-, -, b3, b4, b5, b6, b7, b8⟩ := hb _ _ rfl d1 (by
      filter_upwards [Icc_mem_nhds hl.1 hl.2] with m hm using (hsp m hm).2.1.2)
    have e1 : deriv (kappaP A sF sXi abar w r) lam = _ := b3.deriv
    have e2 : deriv (varP A sF sXi abar w r) lam = _ := b6.deriv
    exact ⟨b3.differentiableAt, b6.differentiableAt, by rw [e1]; exact b4, by rw [e1]; exact b5, by rw [e2]; exact b7,
      by rw [e2]; exact b8⟩
  have hDa : Dc ∈ Adm A sF sXi abar r := ⟨hc.1.1, hc.1.2.le⟩
  have heq := h.equilibrium_of_root (h.crit_pos hc).le hDa h0
  refine ⟨heq, by rw [div_pow] at hV; convert hV using 2; ring, ?_,
    impulse_summable_of_schur _ Dc abar _ r heq.stable _ _, ⟨c4, c5, c7, c8, hc4, hc5, hc7, hc8, hev⟩, ?_, ?_⟩
  · refine lt_of_eq_of_lt ?_ hS
    unfold loopBudget
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    show rho A sF sXi abar w r Dc*w i*(Dc-abar)/(Dc-r i)/(1-r i) =
      (Dc-abar)*(rho A sF sXi abar w r Dc*w i/(Dc-r i))/(1-r i)
    ring
  · exact tendsto_atTop_mono' _ (hev.mono fun _ hh => hh.2.2.1) (div_sqrt_atTop hc4)
  · exact tendsto_atTop_mono' _ (hev.mono fun _ hh => hh.2.2.2.2.1) (div_sqrt_atTop hc5)

/-- **Theorem S8.1(iii), the conditional claim.** Let `v(D)` be any quantity of the economy on the curve
`λ = ρ(D)` that is differentiable near `D_crit` with a derivative that is continuous and nonzero at `D_crit`. Along the
principal branch `|dv/dλ|` is of exact order `(λ_crit - λ)^{-1/2}` and tends to `+∞`. -/
theorem sensitivity_along_branch (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc)
    (v v' : ℝ → ℝ) (hv : ∀ᶠ D in 𝓝 Dc, HasDerivAt v (v' D) D) (hcont : ContinuousAt v' Dc) (hne : v' Dc ≠ 0) :
    (∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
      DifferentiableAt ℝ (fun m => v (principal A sF sXi abar w r m)) lam ∧
      b1/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤ |deriv (fun m => v (principal A sF sXi abar w r m)) lam| ∧
      |deriv (fun m => v (principal A sF sXi abar w r m)) lam| ≤ b2/Real.sqrt (rho A sF sXi abar w r Dc-lam)) ∧
    Tendsto (fun lam => |deriv (fun m => v (principal A sF sXi abar w r m)) lam|)
      (𝓝[<] (rho A sF sXi abar w r Dc)) atTop := by
  obtain ⟨-, -, -, -, -, -, δ, c1, c2, c3, c4, c5, e1, e2, c6, c7, c8, hδ, -, -, hc3, -, -, -, -, hc6, -, -,
    hall⟩ := thm_S8_1_ii_iii h.K0 A sF sXi abar (Dlow A sF sXi abar r) Dc w r h.A0 h.F0 h.X0 h.a0 h.w0 h.low1 h.low2
      hc.1 (h.max' hc)
  obtain ⟨η, hη, hs⟩ := fold_sensitivity_of_deriv_ne_zero v v' Dc hcont hne
  obtain ⟨ζ, hζ, hv⟩ := Metric.eventually_nhds_iff.mp hv
  have hv0 : 0 < |v' Dc| := abs_pos.mpr hne
  have hev : ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
      DifferentiableAt ℝ (fun m => v (principal A sF sXi abar w r m)) lam ∧
      |v' Dc|/2*c3/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤
        |deriv (fun m => v (principal A sF sXi abar w r m)) lam| ∧
      |deriv (fun m => v (principal A sF sXi abar w r m)) lam| ≤
        3*|v' Dc|/2*c6/Real.sqrt (rho A sF sXi abar w r Dc-lam) := by
    filter_upwards [near_crit h hc (lt_min hδ (lt_min hη hζ))] with lam ⟨hl, hn⟩
    obtain ⟨d1, d2, d3, d4⟩ := principal_hasDerivAt h hc hl
    have hsp := (h.principal_spec hc).2.2.2.2
    have h1 := (hsp lam ⟨hl.1.le, hl.2.le⟩).2.1.2
    have m1 := min_le_left δ (min η ζ)
    have m2 := (min_le_right δ (min η ζ)).trans (min_le_left _ _)
    have m3 := (min_le_right δ (min η ζ)).trans (min_le_right _ _)
    obtain ⟨-, -, -, -, hb⟩ := hall _ lam h1 hl.2 d3.1 (by linarith)
    obtain ⟨b1, b2, -⟩ := hb _ _ rfl d1 (by
      filter_upwards [Icc_mem_nhds hl.1 hl.2] with m hm using (hsp m hm).2.1.2)
    have ha : |principal A sF sXi abar w r lam-Dc| = principal A sF sXi abar w r lam-Dc :=
      abs_of_pos (sub_pos.mpr d3.1)
    obtain ⟨g1, g2, g3⟩ := hs _ (by rw [ha]; linarith) (hv (by rw [Real.dist_eq, ha]; linarith)) _ _ lam _ c3 c6 rfl
      d1 hc3.le (Real.sqrt_pos.mpr (sub_pos.mpr hl.2)) b1 b2
    rw [g1.deriv]
    exact ⟨g1.differentiableAt, by rw [mul_div_assoc]; exact g2, by rw [mul_div_assoc]; exact g3⟩
  exact ⟨⟨_, _, by positivity, by positivity, hev⟩,
    tendsto_atTop_mono' _ (hev.mono fun _ hh => hh.2.1) (div_sqrt_atTop (by positivity))⟩

end Application

end Paper1Revision95C
