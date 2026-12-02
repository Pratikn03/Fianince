import CurrentProofs.Paper1EquilibriumAndMinimalityClosure
import CurrentProofs.Paper1EquilibriumExtras

/-!
# Revision 55a: Supplement Theorem S8.1 (`thm:fragility`), parts (ii)–(iii) — the fold from `F_DD > 0`

`CurrentMM.p1_fragility_sqrt_fold_asymptotics` proves the square-root fold asymptotics from three hypotheses
(`htaylor_lo`, `htaylor_hi`, `hFD_ub`: two-sided quadratic bounds on `λ_crit - λ` in `D - D_crit` and a bound on
`F_D`). This file proves those hypotheses from the fold conditions and `F_DD > 0` (second-order Taylor formula with
Lagrange remainder, `taylor2_lagrange`), for a general `F(D; λ) = D - 1 + λ g(D)` (`fold_quadratic_bounds`,
`fold_sqrt_asymptotics`, with no sign assumption on `g'`), and then for the paper's `g = κ_- · S_M`
(`fragG`; `fragility_fold_sqrt`, `thm_S8_1_ii_iii`). See `PublicationRevision55a_CORRESPONDENCE.md`.
-/

namespace Paper1Revision55a

open Set Filter Topology Finset CurrentMM

/-- Second-order Taylor formula with Lagrange remainder. -/
theorem taylor2_lagrange (φ φ' φ'' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Icc a b, HasDerivAt φ' (φ'' x) x) :
    ∃ ξ ∈ Ioo a b, φ b = φ a + φ' a * (b - a) + φ'' ξ / 2 * (b - a) ^ 2 := by
  have hRc : ContinuousOn (fun t => φ t - φ a - φ' a * (t - a)) (Icc a b) := by
    intro x hx
    exact (((hφ x hx).continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hR' : ∀ x ∈ Ioo a b, HasDerivAt (fun t => φ t - φ a - φ' a * (t - a)) (φ' x - φ' a) x := by
    intro x hx
    have h1 := ((hφ x (Ioo_subset_Icc_self hx)).sub_const (φ a)).fun_sub
      (((hasDerivAt_id' x).sub_const a).const_mul (φ' a))
    simpa using h1
  have hGc : ContinuousOn (fun t : ℝ => (t - a) ^ 2) (Icc a b) := by fun_prop
  have hG' : ∀ x ∈ Ioo a b, HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (x - a)) x := by
    intro x _
    exact (((hasDerivAt_id' x).sub_const a).pow 2).congr_deriv (by ring)
  obtain ⟨η, hη, hc⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => φ t - φ a - φ' a * (t - a)) (fun x => φ' x - φ' a) hab hRc hR'
    (fun t : ℝ => (t - a) ^ 2) (fun x => 2 * (x - a)) hGc hG'
  have hηa : a < η := hη.1
  have hc' : (b - a) ^ 2 * (φ' η - φ' a) = (φ b - φ a - φ' a * (b - a)) * (2 * (η - a)) := by
    simpa using hc
  have hφ'c : ContinuousOn φ' (Icc a η) := by
    intro x hx
    exact (hφ' x ⟨hx.1, hx.2.trans hη.2.le⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope φ' φ'' hηa hφ'c
    (fun x hx => hφ' x ⟨hx.1.le, hx.2.le.trans hη.2.le⟩)
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans hη.2⟩, ?_⟩
  have hne : η - a ≠ 0 := (sub_pos.mpr hηa).ne'
  have hm' : φ' η - φ' a = φ'' ξ * (η - a) := by
    rw [hm]; field_simp
  rw [hm'] at hc'
  have key : (η - a) * ((b - a) ^ 2 * φ'' ξ - 2 * (φ b - φ a - φ' a * (b - a))) = 0 := by
    linear_combination hc'
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hne
  · linear_combination (-1 / 2 : ℝ) * h


/-- The arithmetic core at one branch point. -/
theorem fold_branch_arith {lc lam D Dc gD g'D A B m2 M2a gmin gmax G1 : ℝ}
    (hm2 : 0 < m2) (hgmin : 0 < gmin) (hG1 : 0 < G1)
    (hdD : 0 < D - Dc) (hdl : 0 < lc - lam)
    (hkey : (lc - lam) * gD = A / 2 * (D - Dc) ^ 2)
    (hA1 : m2 ≤ A) (hA2 : A ≤ M2a) (hB1 : m2 ≤ B) (hB2 : B ≤ M2a)
    (hg1 : gmin ≤ gD) (hg2 : gD ≤ gmax) (hg' : |g'D| ≤ G1)
    (hδ4 : (D - Dc) * (G1 * M2a) ≤ m2 * gmin) :
    m2 / 2 * (D - Dc) ^ 2 ≤ (lc - lam) * gmax ∧
    (lc - lam) * gmin ≤ (M2a + m2 / 2) / 2 * (D - Dc) ^ 2 ∧
    m2 / 2 * (D - Dc) ≤ B * (D - Dc) - (lc - lam) * g'D ∧
    B * (D - Dc) - (lc - lam) * g'D ≤ (M2a + m2 / 2) * (D - Dc) := by
  have hsq : 0 ≤ (D - Dc) ^ 2 := sq_nonneg _
  have e1 : m2 / 2 * (D - Dc) ^ 2 ≤ A / 2 * (D - Dc) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have e2 : (lc - lam) * gD ≤ (lc - lam) * gmax := mul_le_mul_of_nonneg_left hg2 hdl.le
  have e3 : A / 2 * (D - Dc) ^ 2 ≤ M2a / 2 * (D - Dc) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have e4 : (lc - lam) * gmin ≤ (lc - lam) * gD := mul_le_mul_of_nonneg_left hg1 hdl.le
  have e5 : M2a / 2 * (D - Dc) ^ 2 ≤ (M2a + m2 / 2) / 2 * (D - Dc) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  -- the correction term
  have habs : |(lc - lam) * g'D| ≤ (lc - lam) * G1 := by
    rw [abs_mul, abs_of_pos hdl]; exact mul_le_mul_of_nonneg_left hg' hdl.le
  have f1 : (lc - lam) * gmin * G1 ≤ M2a / 2 * (D - Dc) ^ 2 * G1 :=
    mul_le_mul_of_nonneg_right (by linarith) hG1.le
  have f2 : M2a / 2 * (D - Dc) ^ 2 * G1 = (D - Dc) * ((D - Dc) * (G1 * M2a)) / 2 := by ring
  have f3 : (D - Dc) * ((D - Dc) * (G1 * M2a)) ≤ (D - Dc) * (m2 * gmin) :=
    mul_le_mul_of_nonneg_left hδ4 hdD.le
  have f4 : (lc - lam) * G1 * gmin ≤ m2 / 2 * (D - Dc) * gmin := by nlinarith
  have hcorr : (lc - lam) * G1 ≤ m2 / 2 * (D - Dc) := le_of_mul_le_mul_right f4 hgmin
  rw [abs_le] at habs
  have g1 : m2 * (D - Dc) ≤ B * (D - Dc) := mul_le_mul_of_nonneg_right hB1 hdD.le
  have g2 : B * (D - Dc) ≤ M2a * (D - Dc) := mul_le_mul_of_nonneg_right hB2 hdD.le
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem fold_quadratic_bounds (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ m2 M2 gmin gmax : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ 0 < m2 ∧ m2 ≤ M2 ∧ 0 < gmin ∧ gmin ≤ gmax ∧
      ∀ D lam : ℝ, D - 1 + lam * g D = 0 → lam < lc → Dc < D → D < Dc + δ →
        m2 / 2 * (D - Dc) ^ 2 ≤ (lc - lam) * gmax ∧
        (lc - lam) * gmin ≤ M2 / 2 * (D - Dc) ^ 2 ∧
        gmin ≤ g D ∧ g D ≤ gmax ∧
        m2 / 2 * (D - Dc) ≤ 1 + lam * g' D ∧ 1 + lam * g' D ≤ M2 * (D - Dc) := by
  have hDcmem : Dc ∈ Icc Dc (Dc + ρ0) := ⟨le_refl _, by linarith⟩
  have hgc : ContinuousAt g Dc := (hg Dc hDcmem).continuousAt
  have hg'c : ContinuousAt g' Dc := (hg' Dc hDcmem).continuousAt
  have hFc : ContinuousAt (fun x => lc * g'' x) Dc := continuousAt_const.mul hg''c
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hFc (lc * g'' Dc / 2) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hgc (g Dc / 2) (by linarith)
  obtain ⟨δ3, hδ3, h3⟩ := Metric.continuousAt_iff.mp hg'c 1 one_pos
  obtain ⟨m2, hm2⟩ : ∃ m2 : ℝ, m2 = lc * g'' Dc / 2 := ⟨_, rfl⟩
  obtain ⟨M2a, hM2a⟩ : ∃ M2a : ℝ, M2a = 3 * (lc * g'' Dc) / 2 := ⟨_, rfl⟩
  obtain ⟨gmin, hgmin⟩ : ∃ gmin : ℝ, gmin = g Dc / 2 := ⟨_, rfl⟩
  obtain ⟨gmax, hgmax⟩ : ∃ gmax : ℝ, gmax = 3 * g Dc / 2 := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ, G1 = |g' Dc| + 1 := ⟨_, rfl⟩
  have hm2pos : 0 < m2 := by rw [hm2]; linarith
  have hM2apos : 0 < M2a := by rw [hM2a]; linarith
  have hgminpos : 0 < gmin := by rw [hgmin]; linarith
  have hG1pos : 0 < G1 := by rw [hG1]; positivity
  obtain ⟨δ4, hδ4⟩ : ∃ δ4 : ℝ, δ4 = m2 * gmin / (G1 * M2a) := ⟨_, rfl⟩
  have hδ4pos : 0 < δ4 := by rw [hδ4]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min ρ0 δ1) (min δ2 (min δ3 δ4)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min hρ0 hδ1) (lt_min hδ2 (lt_min hδ3 hδ4pos))
  have hδρ : δ ≤ ρ0 := by rw [hδ]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ1' : δ ≤ δ1 := by rw [hδ]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ2' : δ ≤ δ2 := by rw [hδ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3' : δ ≤ δ3 := by
    rw [hδ]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4' : δ ≤ δ4 := by
    rw [hδ]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdist : ∀ x, Dc ≤ x → x < Dc + δ → ∀ ε, δ ≤ ε → dist x Dc < ε := by
    intro x hx1 hx2 ε hε
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hb2 : ∀ x, Dc ≤ x → x < Dc + δ → m2 ≤ lc * g'' x ∧ lc * g'' x ≤ M2a := by
    intro x hx1 hx2
    have := h1 (hdist x hx1 hx2 δ1 hδ1')
    rw [Real.dist_eq, abs_lt] at this
    rw [hm2, hM2a]; constructor <;> linarith
  have hbg : ∀ x, Dc ≤ x → x < Dc + δ → gmin ≤ g x ∧ g x ≤ gmax := by
    intro x hx1 hx2
    have := h2 (hdist x hx1 hx2 δ2 hδ2')
    rw [Real.dist_eq, abs_lt] at this
    rw [hgmin, hgmax]; constructor <;> linarith
  have hbg' : ∀ x, Dc ≤ x → x < Dc + δ → |g' x| ≤ G1 := by
    intro x hx1 hx2
    have := h3 (hdist x hx1 hx2 δ3 hδ3')
    rw [Real.dist_eq] at this
    have h4 : |g' x| ≤ |g' x - g' Dc| + |g' Dc| := by
      have := abs_add_le (g' x - g' Dc) (g' Dc); simpa using this
    rw [hG1]; linarith
  refine ⟨δ, m2, M2a + m2 / 2, gmin, gmax, hδpos, hδρ, hm2pos, by linarith, hgminpos,
    by rw [hgmin, hgmax]; linarith, ?_⟩
  intro D lam hroot hlam hDgt hDlt
  have hdD : 0 < D - Dc := sub_pos.mpr hDgt
  have hdl : 0 < lc - lam := sub_pos.mpr hlam
  have hsub : Icc Dc D ⊆ Icc Dc (Dc + ρ0) := Icc_subset_Icc_right (by linarith)
  have hφ : ∀ x ∈ Icc Dc D, HasDerivAt (fun t => t - 1 + lc * g t) (1 + lc * g' x) x := by
    intro x hx
    exact ((hasDerivAt_id' x).sub_const 1).fun_add ((hg x (hsub hx)).const_mul lc)
  have hφ' : ∀ x ∈ Icc Dc D, HasDerivAt (fun t => 1 + lc * g' t) (lc * g'' x) x := by
    intro x hx
    exact ((hg' x (hsub hx)).const_mul lc).const_add 1
  obtain ⟨ξ, hξ, hT⟩ := taylor2_lagrange (fun t => t - 1 + lc * g t) (fun t => 1 + lc * g' t)
    (fun t => lc * g'' t) Dc D hDgt hφ hφ'
  have hkey : (lc - lam) * g D = lc * g'' ξ / 2 * (D - Dc) ^ 2 := by
    have hroot' : D - 1 + lc * g D = (lc - lam) * g D := by linear_combination hroot
    rw [← hroot', hT, hF, hFD]; ring
  have hφ'cont : ContinuousOn (fun t => 1 + lc * g' t) (Icc Dc D) := fun x hx =>
    (hφ' x hx).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, hM⟩ := exists_hasDerivAt_eq_slope (fun t => 1 + lc * g' t) (fun t => lc * g'' t)
    hDgt hφ'cont (fun x hx => hφ' x (Ioo_subset_Icc_self hx))
  have hFDc : 1 + lc * g' D = lc * g'' ζ * (D - Dc) := by
    rw [hM, hFD]; field_simp; ring
  obtain ⟨hξlo, hξhi⟩ := hb2 ξ hξ.1.le (by linarith [hξ.2])
  obtain ⟨hζlo, hζhi⟩ := hb2 ζ hζ.1.le (by linarith [hζ.2])
  obtain ⟨hgDlo, hgDhi⟩ := hbg D hDgt.le hDlt
  have hg'D := hbg' D hDgt.le hDlt
  have hδ4D : (D - Dc) * (G1 * M2a) ≤ m2 * gmin := by
    have hDδ : D - Dc ≤ δ4 := by linarith
    rw [hδ4] at hDδ
    rwa [le_div_iff₀ (by positivity)] at hDδ
  obtain ⟨r1, r2, r3, r4⟩ := fold_branch_arith hm2pos hgminpos hG1pos hdD hdl hkey hξlo hξhi hζlo hζhi
    hgDlo hgDhi hg'D hδ4D
  have hFDsplit : 1 + lam * g' D = lc * g'' ζ * (D - Dc) - (lc - lam) * g' D := by
    rw [← hFDc]; ring
  refine ⟨r1, r2, hgDlo, hgDhi, ?_, ?_⟩
  · rw [hFDsplit]; exact r3
  · rw [hFDsplit]; exact r4


/-- `g(D) = κ_-(D) S_M(D)`, so that the paper's `F_-(D; λ) = D - 1 + λ g(D)`. -/
noncomputable def fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinus A sF sXi abar x * ∑ i, w i / (x - r i)

/-- `g'(D) = κ_-'(D) S_M(D) + κ_-(D) S_M'(D)`. -/
noncomputable def fragG' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinusDeriv A sF sXi abar x * ∑ i, w i / (x - r i) +
    p1_kappaMinus A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2)

/-- `g''(D) = κ_-''(D) S_M(D) + 2 κ_-'(D) S_M'(D) + κ_-(D) S_M''(D)`. -/
noncomputable def fragG'' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ) : ℝ :=
  p1_kappaMinusSecondDeriv A sF sXi abar x * ∑ i, w i / (x - r i) +
    2 * p1_kappaMinusDeriv A sF sXi abar x * (-∑ i, w i / (x - r i) ^ 2) +
    p1_kappaMinus A sF sXi abar x * ∑ i, 2 * w i / (x - r i) ^ 3

theorem hasDerivAt_SM {K : ℕ} (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, r i < x) :
    HasDerivAt (fun y => ∑ i, w i / (y - r i)) (-∑ i, w i / (x - r i) ^ 2) x := by
  have hterm : ∀ i : Fin K, HasDerivAt (fun y => w i / (y - r i)) (-(w i / (x - r i) ^ 2)) x := by
    intro i
    have hne : x - r i ≠ 0 := (sub_pos.mpr (hx i)).ne'
    have h := (((hasDerivAt_id x).sub_const (r i)).inv hne).const_mul (w i)
    have h' : HasDerivAt (fun y => w i / (y - r i)) (w i * (-1 / (x - r i) ^ 2)) x := by
      simpa [div_eq_mul_inv] using h
    exact h'.congr_deriv (by ring)
  have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)
  exact hs.congr_deriv (by simp [sum_neg_distrib])

theorem hasDerivAt_SM' {K : ℕ} (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, r i < x) :
    HasDerivAt (fun y => -∑ i, w i / (y - r i) ^ 2) (∑ i, 2 * w i / (x - r i) ^ 3) x := by
  have hterm : ∀ i : Fin K, HasDerivAt (fun y => w i / (y - r i) ^ 2) (-(2 * w i / (x - r i) ^ 3)) x := by
    intro i
    have hne : x - r i ≠ 0 := (sub_pos.mpr (hx i)).ne'
    have hsq : HasDerivAt (fun y => (y - r i) ^ 2) (2 * (x - r i)) x :=
      (((hasDerivAt_id' x).sub_const (r i)).pow 2).congr_deriv (by ring)
    have h := (hsq.inv (pow_ne_zero 2 hne)).const_mul (w i)
    have h' : HasDerivAt (fun y => w i / (y - r i) ^ 2)
        (w i * (-(2 * (x - r i)) / ((x - r i) ^ 2) ^ 2)) x := by
      simpa [div_eq_mul_inv] using h
    exact h'.congr_deriv (by field_simp [hne])
  have hs := (HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)).fun_neg
  exact hs.congr_deriv (by simp [sum_neg_distrib])

theorem continuousAt_SM'' {K : ℕ} (w r : Fin K → ℝ) (x : ℝ) (hx : ∀ i, r i < x) :
    ContinuousAt (fun y => ∑ i, 2 * w i / (y - r i) ^ 3) x := by
  have hterm : ∀ i ∈ (univ : Finset (Fin K)), ContinuousAt (fun y => 2 * w i / (y - r i) ^ 3) x := by
    intro i _
    have hne : (x - r i) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_pos.mpr (hx i)).ne'
    exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 3) hne
  exact tendsto_finsetSum univ hterm

theorem continuousAt_kappaMinusSecondDeriv (A sF sXi abar x : ℝ) (hA : 0 < A) (hsXi : 0 < sXi)
    (hdisc : 0 < p1_fragilityDisc A sF sXi abar x) :
    ContinuousAt (p1_kappaMinusSecondDeriv A sF sXi abar) x := by
  have hdc : Continuous (p1_fragilityDisc A sF sXi abar) := by
    unfold p1_fragilityDisc; fun_prop
  have hs : Continuous (fun y => Real.sqrt (p1_fragilityDisc A sF sXi abar y)) :=
    Real.continuous_sqrt.comp hdc
  have hspos : 0 < Real.sqrt (p1_fragilityDisc A sF sXi abar x) := Real.sqrt_pos.mpr hdisc
  show ContinuousAt (fun y => (abar * (4 * A ^ 2 * sF ^ 2 * sXi ^ 2) +
      ((y - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar y)) ^ 2 *
        ((y - abar) + 2 * Real.sqrt (p1_fragilityDisc A sF sXi abar y))) /
      (2 * A * sXi ^ 2 * Real.sqrt (p1_fragilityDisc A sF sXi abar y) ^ 3)) x
  have hnum : Continuous (fun y => abar * (4 * A ^ 2 * sF ^ 2 * sXi ^ 2) +
      ((y - abar) - Real.sqrt (p1_fragilityDisc A sF sXi abar y)) ^ 2 *
        ((y - abar) + 2 * Real.sqrt (p1_fragilityDisc A sF sXi abar y))) := by fun_prop
  have hden : Continuous (fun y => 2 * A * sXi ^ 2 * Real.sqrt (p1_fragilityDisc A sF sXi abar y) ^ 3) := by
    fun_prop
  exact hnum.continuousAt.div hden.continuousAt (by positivity)


/-- **The general fold theorem.** `F(D; λ) = D - 1 + λ g(D)`, with a fold at `(D_c, λ_c)` (`F = 0`, `F_D = 0`),
`F_DD(D_c; λ_c) = λ_c g''(D_c) > 0`, `g` twice differentiable on `[D_c, D_c + ρ₀]` with `g''` continuous at `D_c`,
and `g(D_c) > 0`. No sign is assumed for `g'`. Then there are `δ > 0` and positive constants such that every
branch point `(D, λ)` with `F(D; λ) = 0`, `λ < λ_c`, `D_c < D < D_c + δ` satisfies
`c₁ √(λ_c - λ) ≤ D - D_c ≤ c₂ √(λ_c - λ)`, `F_D(D; λ) > 0`, and every differentiable local branch `D(·)` through
it has `c₃ (λ_c - λ)^{-1/2} ≤ -D'(λ) ≤ c₆ (λ_c - λ)^{-1/2}`. -/
theorem fold_sqrt_asymptotics (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * g D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        0 < 1 + lam * g' D ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * g (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam) := by
  obtain ⟨δ, m2, M2, gmin, gmax, hδ, hδρ, hm2, hmM, hgmin, hgg, hall⟩ :=
    fold_quadratic_bounds g g' g'' Dc lc ρ0 hρ0 hg hg' hg''c hgpos hF hFD hFDD
  have hM2 : 0 < M2 := lt_of_lt_of_le hm2 hmM
  have hgmax : 0 < gmax := lt_of_lt_of_le hgmin hgg
  have hc1 : 0 < Real.sqrt (2 * gmin / M2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨δ, Real.sqrt (2 * gmin / M2), Real.sqrt (2 * gmax / m2),
    gmin / (M2 * Real.sqrt (2 * gmax / m2)), 2 * gmax / (m2 * Real.sqrt (2 * gmin / M2)),
    hδ, hδρ, hc1, Real.sqrt_pos.mpr (by positivity), by positivity, by positivity, ?_⟩
  intro D lam hroot hlam hDgt hDlt
  obtain ⟨t1, t2, t3, t4, t5', t6⟩ := hall D lam hroot hlam hDgt hDlt
  have hdD : 0 < D - Dc := sub_pos.mpr hDgt
  have t5 : 0 < 1 + lam * g' D := lt_of_lt_of_le (by positivity) t5'
  have hFDne : (1 + lam * g' D) ≠ 0 := t5.ne'
  have base := p1_fragility_sqrt_fold_asymptotics Dc lc lam D gmin gmax m2 M2 hgmin hgg hm2 hmM hlam
    hDgt t1 t2 (1 + lam * g' D) (-gmin / (1 + lam * g' D)) t5 t6
    (by rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ hFDne]; simp)
  refine ⟨base.1, base.2.1, t5, ?_⟩
  intro Dfun D' hDl hDer hev
  have hgD : HasDerivAt g (g' (Dfun lam)) (Dfun lam) := by
    rw [hDl]; exact hg D ⟨hDgt.le, by linarith⟩
  have hcomp : HasDerivAt (fun μ => g (Dfun μ)) (g' (Dfun lam) * D') lam := hgD.comp lam hDer
  have hΦ : HasDerivAt (fun μ => Dfun μ - 1 + μ * g (Dfun μ))
      (D' + (1 * g (Dfun lam) + lam * (g' (Dfun lam) * D'))) lam :=
    (hDer.sub_const 1).fun_add ((hasDerivAt_id' lam).fun_mul hcomp)
  have h0 : HasDerivAt (fun μ => Dfun μ - 1 + μ * g (Dfun μ)) 0 lam :=
    (hasDerivAt_const lam (0 : ℝ)).congr_of_eventuallyEq hev
  have hid := hΦ.unique h0
  rw [hDl] at hid
  have himp : (1 + lam * g' D) * D' + gmin ≤ 0 := by nlinarith
  have hlow := (p1_fragility_sqrt_fold_asymptotics Dc lc lam D gmin gmax m2 M2 hgmin hgg hm2 hmM hlam
    hDgt t1 t2 (1 + lam * g' D) D' t5 t6 himp).2.2
  refine ⟨hlow, ?_⟩
  have hs : 0 < Real.sqrt (lc - lam) := Real.sqrt_pos.mpr (sub_pos.mpr hlam)
  have hD'0 : 0 ≤ -D' := le_trans (by positivity) hlow
  have hprod : (1 + lam * g' D) * (-D') = g D := by linear_combination -hid
  have h1 : m2 / 2 * (Real.sqrt (2 * gmin / M2) * Real.sqrt (lc - lam)) ≤ 1 + lam * g' D :=
    le_trans (mul_le_mul_of_nonneg_left base.1 (by positivity)) t5'
  have h2 : m2 / 2 * (Real.sqrt (2 * gmin / M2) * Real.sqrt (lc - lam)) * (-D') ≤ gmax := by
    calc _ ≤ (1 + lam * g' D) * (-D') := mul_le_mul_of_nonneg_right h1 hD'0
      _ = g D := hprod
      _ ≤ gmax := t4
  rw [le_div_iff₀ hs, le_div_iff₀ (by positivity)]
  linarith

theorem hasDerivAt_fragG {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    HasDerivAt (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r x) x := by
  have habx : abar < x := by have : 0 < 2 * A * sF * sXi := by positivity
                             linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar x :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar x hA hsF hsXi habx).mpr hDmin
  exact (p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi hdisc).fun_mul (hasDerivAt_SM w r x hx)

theorem hasDerivAt_fragG' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    HasDerivAt (fragG' A sF sXi abar w r) (fragG'' A sF sXi abar w r x) x := by
  have habx : abar < x := by have : 0 < 2 * A * sF * sXi := by positivity
                             linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar x :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar x hA hsF hsXi habx).mpr hDmin
  have hp1 := (p1_hasDerivAt_kappaMinusDeriv A sF sXi abar x hA hsXi hdisc).fun_mul (hasDerivAt_SM w r x hx)
  have hp2 := (p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi hdisc).fun_mul (hasDerivAt_SM' w r x hx)
  exact (hp1.fun_add hp2).congr_deriv (by unfold fragG''; ring)

theorem continuousAt_fragG'' {K : ℕ} (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    ContinuousAt (fragG'' A sF sXi abar w r) x := by
  have habx : abar < x := by have : 0 < 2 * A * sF * sXi := by positivity
                             linarith
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar x :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar x hA hsF hsXi habx).mpr hDmin
  have c0 := (p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi hdisc).continuousAt
  have c1 := (p1_hasDerivAt_kappaMinusDeriv A sF sXi abar x hA hsXi hdisc).continuousAt
  have c2 := continuousAt_kappaMinusSecondDeriv A sF sXi abar x hA hsXi hdisc
  have s0 := (hasDerivAt_SM w r x hx).continuousAt
  have s1 := (hasDerivAt_SM' w r x hx).continuousAt
  have s2 := continuousAt_SM'' w r x hx
  exact ((c2.mul s0).add ((continuousAt_const.mul c1).mul s1)).add (c0.mul s2)

theorem fragG_pos {K : ℕ} (hK : 0 < K) (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    0 < fragG A sF sXi abar w r x := by
  have hk := (p1_fragility_kappaMinus_deriv_signs A sF sXi abar x hA hsF hsXi hab0 hDmin).1
  have hS : 0 < ∑ i, w i / (x - r i) :=
    sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hx i))) ⟨⟨0, hK⟩, mem_univ _⟩
  exact mul_pos hk hS

theorem fragFDD_pos {K : ℕ} (hK : 0 < K) (A sF sXi abar lam : ℝ) (w r : Fin K → ℝ) (x : ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hlam : 0 < lam)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, r i < x) (hDmin : abar + 2 * A * sF * sXi < x) :
    0 < lam * fragG'' A sF sXi abar w r x := by
  have h := (p1_fragility_FDD_pos_all_K hK A sF sXi abar lam x w r hA hsF hsXi hab0 hlam hw hx hDmin).2.2
  exact h

/-- **Theorem S8.1(ii), square-root fold asymptotics for the paper's `F_-`.** -/
theorem fragility_fold_sqrt {K : ℕ} (hK : 0 < K) (A sF sXi abar Dc lc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar)
    (hw : ∀ i, 0 < w i) (hDr : ∀ i, r i < Dc) (hDmin : abar + 2 * A * sF * sXi < Dc) (hlc : 0 < lc)
    (hfold0 : Dc - 1 + lc * fragG A sF sXi abar w r Dc = 0)
    (hfold1 : 1 + lc * fragG' A sF sXi abar w r Dc = 0) :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * fragG A sF sXi abar w r D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        0 < 1 + lam * fragG' A sF sXi abar w r D ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam) := by
  have hmem : ∀ x ∈ Icc Dc (Dc + 1), (∀ i, r i < x) ∧ abar + 2 * A * sF * sXi < x := fun x hx =>
    ⟨fun i => lt_of_lt_of_le (hDr i) hx.1, lt_of_lt_of_le hDmin hx.1⟩
  obtain ⟨δ, c1, c2, c3, c6, hδ, _, hc1, hc2, hc3, hc6, hall⟩ := fold_sqrt_asymptotics
    (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r) (fragG'' A sF sXi abar w r) Dc lc 1 one_pos
    (fun x hx => hasDerivAt_fragG A sF sXi abar w r x hA hsF hsXi (hmem x hx).1 (hmem x hx).2)
    (fun x hx => hasDerivAt_fragG' A sF sXi abar w r x hA hsF hsXi (hmem x hx).1 (hmem x hx).2)
    (continuousAt_fragG'' A sF sXi abar w r Dc hA hsF hsXi hDr hDmin)
    (fragG_pos hK A sF sXi abar w r Dc hA hsF hsXi hab0 hw hDr hDmin) hfold0 hfold1
    (fragFDD_pos hK A sF sXi abar lc w r Dc hA hsF hsXi hab0 hlc hw hDr hDmin)
  exact ⟨δ, c1, c2, c3, c6, hδ, hc1, hc2, hc3, hc6, hall⟩

/-- Local two-sided bound from continuity at a point where the value is positive. -/
theorem local_pos_bounds (f : ℝ → ℝ) (x0 : ℝ) (hc : ContinuousAt f x0) (hpos : 0 < f x0) :
    ∃ δ > 0, ∀ x, |x - x0| < δ → f x0 / 2 ≤ f x ∧ f x ≤ 3 * f x0 / 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (f x0 / 2) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h (by rw [Real.dist_eq]; exact hx)
  rw [Real.dist_eq, abs_lt] at this
  constructor <;> linarith

/-- **The fold equations from the definition of `λ_crit`.** If `D_c` is a local maximizer of
`Ψ(D) = (1 - D)/g(D)` and `λ_c = Ψ(D_c)`, then `F(D_c; λ_c) = 0` and `F_D(D_c; λ_c) = 0`. -/
theorem fold_of_local_max (g g' : ℝ → ℝ) (Dc : ℝ) (hg : HasDerivAt g (g' Dc) Dc) (hgpos : 0 < g Dc)
    (hmax : IsLocalMax (fun D => (1 - D) / g D) Dc) :
    Dc - 1 + (1 - Dc) / g Dc * g Dc = 0 ∧ 1 + (1 - Dc) / g Dc * g' Dc = 0 := by
  have hne : g Dc ≠ 0 := hgpos.ne'
  have hΨ : HasDerivAt (fun D => (1 - D) / g D) (((-1) * g Dc - (1 - Dc) * g' Dc) / g Dc ^ 2) Dc :=
    (((hasDerivAt_id' Dc).const_sub 1).congr_deriv (by ring)).fun_div hg hne
  have h0 := hmax.hasDerivAt_eq_zero hΨ
  have hnum : (-1) * g Dc - (1 - Dc) * g' Dc = 0 := by
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hne)
  constructor
  · field_simp; ring
  · field_simp; linear_combination (-1 : ℝ) * hnum

/-- Arithmetic: lower bound on `dV/dλ` along the branch. -/
theorem Vd_lower (κ κ' D D' sXi k B X : ℝ) (hk : 0 < k) (hκ : k / 2 ≤ κ) (hκ' : κ' ≤ 0)
    (hD : 0 < D) (hDB : D ≤ B) (hX : 0 ≤ X) (hD' : X ≤ -D') :
    2 * sXi ^ 2 * (k ^ 2 / 4) / B ^ 3 * X ≤
      2 * (κ / D) * ((κ' * D' * D - κ * D') / D ^ 2) * sXi ^ 2 := by
  have hB : 0 < B := lt_of_lt_of_le hD hDB
  have hκpos : 0 < κ := by linarith
  have e1 : 2 * (κ / D) * ((κ' * D' * D - κ * D') / D ^ 2) * sXi ^ 2 =
      2 * sXi ^ 2 * (κ * (κ - κ' * D) / D ^ 3) * (-D') := by
    field_simp; ring
  rw [e1]
  have h1 : κ ^ 2 ≤ κ * (κ - κ' * D) := by
    have := mul_nonneg (mul_nonneg hκpos.le (neg_nonneg.mpr hκ')) hD.le
    nlinarith [this]
  have h2 : k ^ 2 / 4 ≤ κ ^ 2 := by nlinarith
  have h3 : D ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hD.le hDB 3
  have h4 : (k ^ 2 / 4) / B ^ 3 ≤ κ * (κ - κ' * D) / D ^ 3 :=
    div_le_div₀ (by nlinarith) (by linarith) (by positivity) h3
  have h5 : 0 ≤ (k ^ 2 / 4) / B ^ 3 := by positivity
  have hs : 0 ≤ 2 * sXi ^ 2 := by positivity
  calc 2 * sXi ^ 2 * (k ^ 2 / 4) / B ^ 3 * X = 2 * sXi ^ 2 * ((k ^ 2 / 4) / B ^ 3) * X := by ring
    _ ≤ 2 * sXi ^ 2 * (κ * (κ - κ' * D) / D ^ 3) * (-D') := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h4 hs) hD' hX
      exact mul_nonneg hs (le_trans h5 h4)

/-- Arithmetic: bounds on the derivative of the effective depth `D/κ_-(D)`. -/
theorem depth_deriv_bounds (κ κ' ζ k kp B : ℝ) (hk : 0 < k) (hκ1 : k / 2 ≤ κ) (hκ2 : κ ≤ 3 * k / 2)
    (hκ'1 : 0 ≤ -κ') (hκ'2 : -κ' ≤ 3 * kp / 2) (hζ : 0 < ζ) (hζB : ζ ≤ B) :
    2 / (3 * k) ≤ (1 * κ - ζ * κ') / κ ^ 2 ∧ (1 * κ - ζ * κ') / κ ^ 2 ≤ (2 * k + 6 * kp * B) / k ^ 2 := by
  have hκpos : 0 < κ := by linarith
  have hkp : 0 ≤ kp := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ -(ζ * κ') := by nlinarith
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : κ * k ^ 2 ≤ 2 * k * κ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : k ≤ 2 * κ) (mul_nonneg hk.le hκpos.le)
      nlinarith [this]
    have a2 : ζ * (-κ') ≤ B * (3 * kp / 2) := mul_le_mul hζB hκ'2 hκ'1 (by linarith)
    have a3 : k ^ 2 / 4 ≤ κ ^ 2 := by nlinarith
    have a4 : B * (3 * kp / 2) * k ^ 2 ≤ 6 * kp * B * κ ^ 2 := by
      have hB0 : 0 ≤ B := by linarith
      nlinarith [mul_nonneg hB0 hkp]
    nlinarith [mul_le_mul_of_nonneg_right a2 (sq_nonneg k)]

/-- Arithmetic: upper bound on `dV/dλ` along the branch. -/
theorem Vd_upper (κ κ' D D' sXi k kp B Dc Y : ℝ) (hk : 0 < k) (hκ1 : k / 2 ≤ κ) (hκ2 : κ ≤ 3 * k / 2)
    (hκ'1 : 0 ≤ -κ') (hκ'2 : -κ' ≤ 3 * kp / 2) (hDc : 0 < Dc) (hD : Dc ≤ D) (hDB : D ≤ B)
    (hY : 0 ≤ -D') (hD' : -D' ≤ Y) :
    2 * (κ / D) * ((κ' * D' * D - κ * D') / D ^ 2) * sXi ^ 2 ≤
      2 * sXi ^ 2 * ((3 * k / 2) * (3 * k / 2 + 3 * kp / 2 * B) / Dc ^ 3) * Y := by
  have hDpos : 0 < D := lt_of_lt_of_le hDc hD
  have hκpos : 0 < κ := by linarith
  have hkp : 0 ≤ kp := by linarith
  have e1 : 2 * (κ / D) * ((κ' * D' * D - κ * D') / D ^ 2) * sXi ^ 2 =
      2 * sXi ^ 2 * (κ * (κ - κ' * D) / D ^ 3) * (-D') := by
    field_simp; ring
  rw [e1]
  have a1 : -κ' * D ≤ 3 * kp / 2 * B := mul_le_mul hκ'2 hDB hDpos.le (by linarith)
  have a0 : 0 ≤ -κ' * D := mul_nonneg hκ'1 hDpos.le
  have a2 : κ - κ' * D ≤ 3 * k / 2 + 3 * kp / 2 * B := by linarith
  have a3 : κ * (κ - κ' * D) ≤ (3 * k / 2) * (3 * k / 2 + 3 * kp / 2 * B) :=
    mul_le_mul hκ2 a2 (by linarith) (by linarith)
  have a4 : Dc ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ hDc.le hD 3
  have a5 : 0 ≤ κ * (κ - κ' * D) := mul_nonneg hκpos.le (by linarith)
  have a6 : κ * (κ - κ' * D) / D ^ 3 ≤ (3 * k / 2) * (3 * k / 2 + 3 * kp / 2 * B) / Dc ^ 3 :=
    div_le_div₀ (le_trans a5 a3) a3 (by positivity) a4
  have hs : 0 ≤ 2 * sXi ^ 2 := by positivity
  have a7 : 0 ≤ κ * (κ - κ' * D) / D ^ 3 := div_nonneg a5 (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left a6 hs) hD' hY
    (mul_nonneg hs (le_trans a7 a6))

/-- **Theorem S8.1(ii)–(iii).** -/
theorem thm_S8_1_ii_iii {K : ℕ} (hK : 0 < K) (A sF sXi abar Dstar Dc : ℝ) (w r : Fin K → ℝ)
    (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi) (hab0 : 0 ≤ abar) (hw : ∀ i, 0 < w i)
    (hDstar1 : abar + 2 * A * sF * sXi ≤ Dstar) (hDstar2 : ∀ i, r i ≤ Dstar)
    (hDc : Dc ∈ Ioo Dstar 1)
    (hmax : ∀ D ∈ Ioo Dstar 1,
      (1 - D) / fragG A sF sXi abar w r D ≤ (1 - Dc) / fragG A sF sXi abar w r Dc) :
    let lc := (1 - Dc) / fragG A sF sXi abar w r Dc
    0 < lc ∧
    Dc - 1 + lc * fragG A sF sXi abar w r Dc = 0 ∧ 1 + lc * fragG' A sF sXi abar w r Dc = 0 ∧
    0 < lc * fragG'' A sF sXi abar w r Dc ∧
    sF ^ 2 + (p1_kappaMinus A sF sXi abar Dc / Dc) ^ 2 * sXi ^ 2 < 2 * sF ^ 2 ∧
    abar / Dc + p1_kappaMinus A sF sXi abar Dc / Dc *
      ∑ i, (Dc - abar) * (lc * w i / (Dc - r i)) / (1 - r i) < 1 ∧
    ∃ δ c1 c2 c3 c4 c5 e1 e2 c6 c7 c8 : ℝ, 0 < δ ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧
      0 < e1 ∧ 0 < e2 ∧ 0 < c6 ∧ 0 < c7 ∧ 0 < c8 ∧
      ∀ D lam : ℝ, D - 1 + lam * fragG A sF sXi abar w r D = 0 → lam < lc → Dc < D → D < Dc + δ →
        c1 * Real.sqrt (lc - lam) ≤ D - Dc ∧ D - Dc ≤ c2 * Real.sqrt (lc - lam) ∧
        e1 * Real.sqrt (lc - lam) ≤
          D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc ∧
        D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc ≤
          e2 * Real.sqrt (lc - lam) ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * fragG A sF sXi abar w r (Dfun μ) = 0) →
          c3 / Real.sqrt (lc - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (lc - lam) ∧
          HasDerivAt (fun μ => p1_kappaMinus A sF sXi abar (Dfun μ))
            (p1_kappaMinusDeriv A sF sXi abar D * D') lam ∧
          c4 / Real.sqrt (lc - lam) ≤ p1_kappaMinusDeriv A sF sXi abar D * D' ∧
          p1_kappaMinusDeriv A sF sXi abar D * D' ≤ c7 / Real.sqrt (lc - lam) ∧
          HasDerivAt (fun μ => sF ^ 2 + (p1_kappaMinus A sF sXi abar (Dfun μ) / Dfun μ) ^ 2 * sXi ^ 2)
            (2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2) lam ∧
          c5 / Real.sqrt (lc - lam) ≤
            2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2 ∧
          2 * (p1_kappaMinus A sF sXi abar D / D) *
              ((p1_kappaMinusDeriv A sF sXi abar D * D' * D - p1_kappaMinus A sF sXi abar D * D') / D ^ 2) *
              sXi ^ 2 ≤ c8 / Real.sqrt (lc - lam) := by
  intro lc
  have hDr : ∀ i, r i < Dc := fun i => lt_of_le_of_lt (hDstar2 i) hDc.1
  have hDmin : abar + 2 * A * sF * sXi < Dc := lt_of_le_of_lt hDstar1 hDc.1
  have h2pos : 0 < 2 * A * sF * sXi := by positivity
  have habDc : abar < Dc := by linarith
  have hDcpos : 0 < Dc := by linarith
  have hgpos := fragG_pos hK A sF sXi abar w r Dc hA hsF hsXi hab0 hw hDr hDmin
  have hlc : 0 < lc := div_pos (by linarith [hDc.2]) hgpos
  have hgder := hasDerivAt_fragG A sF sXi abar w r Dc hA hsF hsXi hDr hDmin
  have hloc : IsLocalMax (fun D => (1 - D) / fragG A sF sXi abar w r D) Dc :=
    Filter.eventually_of_mem (Ioo_mem_nhds hDc.1 hDc.2) hmax
  obtain ⟨hf0, hf1⟩ := fold_of_local_max (fragG A sF sXi abar w r) (fragG' A sF sXi abar w r) Dc
    hgder hgpos hloc
  have hFDD := fragFDD_pos hK A sF sXi abar lc w r Dc hA hsF hsXi hab0 hlc hw hDr hDmin
  have hdisc : 0 < p1_fragilityDisc A sF sXi abar Dc :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar Dc hA hsF hsXi habDc).mpr hDmin
  obtain ⟨hk, hkp', _⟩ := p1_fragility_kappaMinus_deriv_signs A sF sXi abar Dc hA hsF hsXi hab0 hDmin
  have hV := p1_fragility_vieta_variance_bound A sF sXi abar Dc hA hsF hsXi hab0 habDc hDcpos hdisc
  have hSstar : abar / Dc + p1_kappaMinus A sF sXi abar Dc / Dc *
      ∑ i, (Dc - abar) * (lc * w i / (Dc - r i)) / (1 - r i) < 1 := by
    have hsum : ∑ i, lc * w i / (Dc - r i) = lc * ∑ i, w i / (Dc - r i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have hg : p1_kappaMinus A sF sXi abar Dc * ∑ i, w i / (Dc - r i) = fragG A sF sXi abar w r Dc := rfl
    have hf0' : Dc - 1 + lc * fragG A sF sXi abar w r Dc = 0 := hf0
    have heq : p1_kappaMinus A sF sXi abar Dc * ∑ i, lc * w i / (Dc - r i) = 1 - Dc := by
      rw [hsum, mul_left_comm, hg]; linarith [hf0']
    have hst := p1_eq_stability_K (p1_kappaMinus A sF sXi abar Dc) Dc r
      (fun i => lc * w i / (Dc - r i)) hk hDc.2 hDr
      (fun i => div_pos (mul_pos hlc (hw i)) (sub_pos.mpr (hDr i))) heq
    exact (p1_eq_effective_stability_iff (p1_kappaMinus A sF sXi abar Dc) Dc abar r
      (fun i => lc * w i / (Dc - r i)) hDcpos habDc
      (fun i => (sub_pos.mpr (lt_trans (hDr i) hDc.2)).ne')).mpr hst
  refine ⟨hlc, hf0, hf1, hFDD, hV, hSstar, ?_⟩
  obtain ⟨δ0, c1, c2, c3, c6, hδ0, hc1, hc2, hc3, hc6, hall⟩ :=
    fragility_fold_sqrt hK A sF sXi abar Dc lc w r hA hsF hsXi hab0 hw hDr hDmin hlc hf0 hf1
  obtain ⟨k, hkdef⟩ : ∃ k, k = p1_kappaMinus A sF sXi abar Dc := ⟨_, rfl⟩
  obtain ⟨kp, hkpdef⟩ : ∃ kp, kp = -p1_kappaMinusDeriv A sF sXi abar Dc := ⟨_, rfl⟩
  have hkpos : 0 < k := by rw [hkdef]; exact hk
  have hkppos : 0 < kp := by rw [hkpdef]; linarith
  have hck : ContinuousAt (p1_kappaMinus A sF sXi abar) Dc :=
    (p1_hasDerivAt_kappaMinus A sF sXi abar Dc hA hsXi hdisc).continuousAt
  have hck' : ContinuousAt (fun x => -p1_kappaMinusDeriv A sF sXi abar x) Dc :=
    (p1_hasDerivAt_kappaMinusDeriv A sF sXi abar Dc hA hsXi hdisc).continuousAt.neg
  obtain ⟨δk, hδk, hbk⟩ := local_pos_bounds _ Dc hck hk
  obtain ⟨δk', hδk', hbk'⟩ := local_pos_bounds _ Dc hck' (by linarith)
  rw [← hkdef] at hbk
  rw [← hkpdef] at hbk'
  refine ⟨min (min δ0 1) (min δk δk'), c1, c2, c3, kp / 2 * c3,
    2 * sXi ^ 2 * (k ^ 2 / 4) / (Dc + 1) ^ 3 * c3, 2 / (3 * k) * c1,
    (2 * k + 6 * kp * (Dc + 1)) / k ^ 2 * c2, c6, 3 * kp / 2 * c6,
    2 * sXi ^ 2 * ((3 * k / 2) * (3 * k / 2 + 3 * kp / 2 * (Dc + 1)) / Dc ^ 3) * c6,
    lt_min (lt_min hδ0 one_pos) (lt_min hδk hδk'), hc1, hc2, hc3, by positivity, by positivity,
    by positivity, by positivity, hc6, by positivity, by positivity, ?_⟩
  intro D lam hroot hlam hDgt hDlt
  have hDlt0 : D < Dc + δ0 := by
    have := min_le_left (min δ0 1) (min δk δk'); have := min_le_left δ0 1; linarith
  have hDlt1 : D < Dc + 1 := by
    have := min_le_left (min δ0 1) (min δk δk'); have := min_le_right δ0 1; linarith
  have hnear : ∀ x, Dc ≤ x → x ≤ D →
      (k / 2 ≤ p1_kappaMinus A sF sXi abar x ∧ p1_kappaMinus A sF sXi abar x ≤ 3 * k / 2) ∧
      (kp / 2 ≤ -p1_kappaMinusDeriv A sF sXi abar x ∧ -p1_kappaMinusDeriv A sF sXi abar x ≤ 3 * kp / 2) := by
    intro x hx1 hx2
    have hxa : |x - Dc| < δk := by
      rw [abs_of_nonneg (by linarith)]
      have := min_le_right (min δ0 1) (min δk δk'); have := min_le_left δk δk'; linarith
    have hxb : |x - Dc| < δk' := by
      rw [abs_of_nonneg (by linarith)]
      have := min_le_right (min δ0 1) (min δk δk'); have := min_le_right δk δk'; linarith
    exact ⟨hbk x hxa, hbk' x hxb⟩
  have hbranch : ∀ x, Dc ≤ x → (∀ i, r i < x) ∧ abar + 2 * A * sF * sXi < x := fun x hx =>
    ⟨fun i => lt_of_lt_of_le (hDr i) hx, lt_of_lt_of_le hDmin hx⟩
  have hdiscx : ∀ x, Dc ≤ x → 0 < p1_fragilityDisc A sF sXi abar x := fun x hx =>
    (p1_fragility_discriminant_pos_iff A sF sXi abar x hA hsF hsXi (by linarith)).mpr (hbranch x hx).2
  obtain ⟨b1, b2, _, bder⟩ := hall D lam hroot hlam hDgt hDlt0
  have hsq0 : 0 ≤ Real.sqrt (lc - lam) := Real.sqrt_nonneg _
  -- effective depth `D / κ_-(D)`
  have hψ : ∀ x ∈ Icc Dc D, HasDerivAt (fun y => y / p1_kappaMinus A sF sXi abar y)
      ((1 * p1_kappaMinus A sF sXi abar x - x * p1_kappaMinusDeriv A sF sXi abar x) /
        p1_kappaMinus A sF sXi abar x ^ 2) x := by
    intro x hx
    have hkx := (hnear x hx.1 hx.2).1.1
    exact (hasDerivAt_id' x).fun_div (p1_hasDerivAt_kappaMinus A sF sXi abar x hA hsXi (hdiscx x hx.1))
      (by linarith)
  have hψc : ContinuousOn (fun y => y / p1_kappaMinus A sF sXi abar y) (Icc Dc D) := fun x hx =>
    (hψ x hx).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, hMζ⟩ := exists_hasDerivAt_eq_slope (fun y => y / p1_kappaMinus A sF sXi abar y)
    (fun x => (1 * p1_kappaMinus A sF sXi abar x - x * p1_kappaMinusDeriv A sF sXi abar x) /
        p1_kappaMinus A sF sXi abar x ^ 2) hDgt hψc (fun x hx => hψ x (Ioo_subset_Icc_self hx))
  obtain ⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩ := hnear ζ hζ.1.le hζ.2.le
  obtain ⟨dlo, dhi⟩ := depth_deriv_bounds (p1_kappaMinus A sF sXi abar ζ)
    (p1_kappaMinusDeriv A sF sXi abar ζ) ζ k kp (Dc + 1) hkpos z1 z2 (by linarith) z4
    (by linarith [hζ.1]) (by linarith [hζ.2])
  have hdD : 0 < D - Dc := sub_pos.mpr hDgt
  have hdiff : D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc =
      (1 * p1_kappaMinus A sF sXi abar ζ - ζ * p1_kappaMinusDeriv A sF sXi abar ζ) /
        p1_kappaMinus A sF sXi abar ζ ^ 2 * (D - Dc) := by
    rw [hMζ]; field_simp
  have hE1 : 2 / (3 * k) * c1 * Real.sqrt (lc - lam) ≤
      D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc := by
    rw [hdiff]
    calc 2 / (3 * k) * c1 * Real.sqrt (lc - lam) = 2 / (3 * k) * (c1 * Real.sqrt (lc - lam)) := by ring
      _ ≤ 2 / (3 * k) * (D - Dc) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right dlo hdD.le
  have hE2 : D / p1_kappaMinus A sF sXi abar D - Dc / p1_kappaMinus A sF sXi abar Dc ≤
      (2 * k + 6 * kp * (Dc + 1)) / k ^ 2 * c2 * Real.sqrt (lc - lam) := by
    rw [hdiff]
    have hpos : 0 ≤ (2 * k + 6 * kp * (Dc + 1)) / k ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      have : 0 ≤ Dc + 1 := by linarith
      positivity
    calc _ ≤ (2 * k + 6 * kp * (Dc + 1)) / k ^ 2 * (D - Dc) := mul_le_mul_of_nonneg_right dhi hdD.le
      _ ≤ (2 * k + 6 * kp * (Dc + 1)) / k ^ 2 * (c2 * Real.sqrt (lc - lam)) :=
          mul_le_mul_of_nonneg_left b2 hpos
      _ = _ := by ring
  refine ⟨b1, b2, hE1, hE2, ?_⟩
  intro Dfun D' hDl hDer hev
  obtain ⟨hD3, hD6⟩ := bder Dfun D' hDl hDer hev
  have hc3s : 0 ≤ c3 / Real.sqrt (lc - lam) := div_nonneg hc3.le hsq0
  have hD'0 : 0 ≤ -D' := le_trans hc3s hD3
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := hnear D hDgt.le le_rfl
  have hkD : HasDerivAt (p1_kappaMinus A sF sXi abar) (p1_kappaMinusDeriv A sF sXi abar (Dfun lam))
      (Dfun lam) := by
    rw [hDl]; exact p1_hasDerivAt_kappaMinus A sF sXi abar D hA hsXi (hdiscx D hDgt.le)
  have hκc : HasDerivAt (fun μ => p1_kappaMinus A sF sXi abar (Dfun μ))
      (p1_kappaMinusDeriv A sF sXi abar D * D') lam := by
    have := hkD.comp lam hDer
    rw [hDl] at this; exact this
  have hDpos : 0 < D := by linarith
  have hDne : Dfun lam ≠ 0 := by rw [hDl]; exact hDpos.ne'
  have hq := hκc.fun_div hDer hDne
  have hVd := ((hq.fun_pow 2).mul_const (sXi ^ 2)).const_add (sF ^ 2)
  refine ⟨hD3, hD6, hκc, ?_, ?_, ?_, ?_, ?_⟩
  · have : kp / 2 * (c3 / Real.sqrt (lc - lam)) ≤ p1_kappaMinusDeriv A sF sXi abar D * D' := by
      have h := mul_le_mul y3 hD3 hc3s (by linarith)
      linarith
    calc kp / 2 * c3 / Real.sqrt (lc - lam) = kp / 2 * (c3 / Real.sqrt (lc - lam)) := by ring
      _ ≤ _ := this
  · have h := mul_le_mul y4 hD6 hD'0 (by linarith)
    calc p1_kappaMinusDeriv A sF sXi abar D * D' = -p1_kappaMinusDeriv A sF sXi abar D * -D' := by ring
      _ ≤ 3 * kp / 2 * (c6 / Real.sqrt (lc - lam)) := h
      _ = _ := by ring
  · refine hVd.congr_deriv ?_
    rw [hDl]; push_cast; ring
  · have := Vd_lower (p1_kappaMinus A sF sXi abar D) (p1_kappaMinusDeriv A sF sXi abar D) D D' sXi k
      (Dc + 1) (c3 / Real.sqrt (lc - lam)) hkpos y1 (by linarith) hDpos hDlt1.le hc3s hD3
    calc 2 * sXi ^ 2 * (k ^ 2 / 4) / (Dc + 1) ^ 3 * c3 / Real.sqrt (lc - lam) =
        2 * sXi ^ 2 * (k ^ 2 / 4) / (Dc + 1) ^ 3 * (c3 / Real.sqrt (lc - lam)) := by ring
      _ ≤ _ := this

  · have := Vd_upper (p1_kappaMinus A sF sXi abar D) (p1_kappaMinusDeriv A sF sXi abar D) D D' sXi k kp
      (Dc + 1) Dc (c6 / Real.sqrt (lc - lam)) hkpos y1 y2 (by linarith) y4 hDcpos hDgt.le hDlt1.le hD'0 hD6
    calc _ ≤ _ := this
      _ = _ := by ring

/-- **Non-vacuity of the branch.** Under the hypotheses of `fold_sqrt_asymptotics`, every `D` slightly above `D_c`
is a branch point: with `λ = (1 - D)/g(D)` one has `F(D; λ) = 0` and `λ < λ_c`. -/
theorem fold_branch_exists (g g' g'' : ℝ → ℝ) (Dc lc ρ0 : ℝ) (hρ0 : 0 < ρ0)
    (hg : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc Dc (Dc + ρ0), HasDerivAt g' (g'' x) x)
    (hg''c : ContinuousAt g'' Dc)
    (hgpos : 0 < g Dc)
    (hF : Dc - 1 + lc * g Dc = 0)
    (hFD : 1 + lc * g' Dc = 0)
    (hFDD : 0 < lc * g'' Dc) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ0 ∧ ∀ D : ℝ, Dc < D → D < Dc + δ →
      0 < g D ∧ D - 1 + (1 - D) / g D * g D = 0 ∧ (1 - D) / g D < lc := by
  have hDcmem : Dc ∈ Icc Dc (Dc + ρ0) := ⟨le_refl _, by linarith⟩
  have hgc : ContinuousAt g Dc := (hg Dc hDcmem).continuousAt
  have hFc : ContinuousAt (fun x => lc * g'' x) Dc := continuousAt_const.mul hg''c
  obtain ⟨δ1, hδ1, h1⟩ := local_pos_bounds _ Dc hFc hFDD
  obtain ⟨δ2, hδ2, h2⟩ := local_pos_bounds _ Dc hgc hgpos
  refine ⟨min ρ0 (min δ1 δ2), lt_min hρ0 (lt_min hδ1 hδ2), min_le_left _ _, ?_⟩
  intro D hDgt hDlt
  have hDρ : D < Dc + ρ0 := by have := min_le_left ρ0 (min δ1 δ2); linarith
  have hD1 : D < Dc + δ1 := by
    have := min_le_right ρ0 (min δ1 δ2); have := min_le_left δ1 δ2; linarith
  have hD2 : D < Dc + δ2 := by
    have := min_le_right ρ0 (min δ1 δ2); have := min_le_right δ1 δ2; linarith
  have hgD : 0 < g D := by
    have := (h2 D (by rw [abs_of_pos (sub_pos.mpr hDgt)]; linarith)).1
    linarith
  have hsub : Icc Dc D ⊆ Icc Dc (Dc + ρ0) := Icc_subset_Icc_right hDρ.le
  have hφ : ∀ x ∈ Icc Dc D, HasDerivAt (fun t => t - 1 + lc * g t) (1 + lc * g' x) x := by
    intro x hx
    exact ((hasDerivAt_id' x).sub_const 1).fun_add ((hg x (hsub hx)).const_mul lc)
  have hφ' : ∀ x ∈ Icc Dc D, HasDerivAt (fun t => 1 + lc * g' t) (lc * g'' x) x := by
    intro x hx
    exact ((hg' x (hsub hx)).const_mul lc).const_add 1
  obtain ⟨ξ, hξ, hT⟩ := taylor2_lagrange (fun t => t - 1 + lc * g t) (fun t => 1 + lc * g' t)
    (fun t => lc * g'' t) Dc D hDgt hφ hφ'
  have hξpos : 0 < lc * g'' ξ := by
    have := (h1 ξ (by rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2])).1
    linarith
  have hpos : 0 < D - 1 + lc * g D := by
    have e : D - 1 + lc * g D = lc * g'' ξ / 2 * (D - Dc) ^ 2 := by
      rw [hT, hF, hFD]; ring
    rw [e]
    have : 0 < (D - Dc) ^ 2 := pow_pos (sub_pos.mpr hDgt) 2
    positivity
  refine ⟨hgD, ?_, ?_⟩
  · field_simp; ring
  · rw [div_lt_iff₀ hgD]; linarith


/-- **The hypotheses of the general fold theorem are satisfiable.** `g(D) = 1 - D + D²` has a fold at
`(D_c, λ_c) = (0, 1)` with `F_DD = 2 > 0`, so the conclusion of `fold_sqrt_asymptotics` holds for it. -/
theorem fold_example :
    ∃ δ c1 c2 c3 c6 : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c6 ∧
      ∀ D lam : ℝ, D - 1 + lam * (1 - D + D ^ 2) = 0 → lam < 1 → 0 < D → D < 0 + δ →
        c1 * Real.sqrt (1 - lam) ≤ D - 0 ∧ D - 0 ≤ c2 * Real.sqrt (1 - lam) ∧
        0 < 1 + lam * (-1 + 2 * D) ∧
        ∀ (Dfun : ℝ → ℝ) (D' : ℝ), Dfun lam = D → HasDerivAt Dfun D' lam →
          (∀ᶠ μ in 𝓝 lam, Dfun μ - 1 + μ * (1 - Dfun μ + Dfun μ ^ 2) = 0) →
          c3 / Real.sqrt (1 - lam) ≤ -D' ∧ -D' ≤ c6 / Real.sqrt (1 - lam) := by
  refine fold_sqrt_asymptotics (fun D => 1 - D + D ^ 2) (fun D => -1 + 2 * D) (fun _ => 2) 0 1 1 one_pos
    (fun x _ => ?_) (fun x _ => ?_) continuousAt_const (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  · have h := ((hasDerivAt_id' x).const_sub 1).fun_add ((hasDerivAt_id' x).pow 2)
    exact h.congr_deriv (by simp)
  · have h := ((hasDerivAt_id' x).const_mul 2).const_add (-1)
    exact h.congr_deriv (by ring)

end Paper1Revision55a
