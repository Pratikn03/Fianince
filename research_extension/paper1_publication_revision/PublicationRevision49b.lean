import PublicationRevision42
import PublicationRevision49a
import Mathlib

/-!
# Revision 49b: the Gaussian powers in the size `α`, and uniqueness of the group's minimizer

Paper 1, online supplement, Proposition `prop:endogenous_supervisor`.  For the one-sided power
`P1 α s = Φ(s - z_α)` and the two-sided normal power `P2 α s = Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`
of `PublicationRevision42`, on `[α_min, ᾱ] ⊂ (0, 1/2)`:

* `oneSided_alphaRegular`, `twoSided_alphaRegular`: the size-regularity used by the existence
  theorem `PublicationRevision49a.exists_mixed_equilibrium`;
* `oneSided_mono_alpha`, `twoSided_mono_alpha` and `oneSided_lip_alpha`, `twoSided_lip_alpha`:
  the power is nondecreasing and Lipschitz in `α` (used by the counterexample);
* `oneSided_unique`, `twoSided_unique` and the `∃!` forms: for all large `N`, uniformly in
  `α ∈ [α_min, ᾱ]`, the group's global minimizer on `[0, d₀]` is unique, so the Revision 42
  asymptotics hold for *the* minimizer.
-/

open Filter Set
open scoped Topology

namespace Paper1Revision49

open Paper1Revision42

/-! ## Increments of `Φ` -/

theorem Phi_sub_ge {a b m : ℝ} (hab : a ≤ b) (hm : ∀ x ∈ Icc a b, m ≤ stdPDF x) :
    m * (b - a) ≤ Phi b - Phi a := by
  rw [Phi_sub a b]
  have h := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (continuous_stdPDF.intervalIntegrable a b) hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem Phi_sub_le {a b M : ℝ} (hab : a ≤ b) (hM : ∀ x ∈ Icc a b, stdPDF x ≤ M) :
    Phi b - Phi a ≤ M * (b - a) := by
  rw [Phi_sub a b]
  have h := intervalIntegral.integral_mono_on hab (continuous_stdPDF.intervalIntegrable a b)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b) hM
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem stdPDF_le_inv {x : ℝ} (hx : 0 < x) : stdPDF x ≤ 1 / x := by
  have h := abs_mul_stdPDF_le_one x
  rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (stdPDF_pos x)] at h
  rw [le_div_iff₀ hx]; linarith

/-- For `s ≥ S₀ + 1/η` with `η > 0`, `φ(s - S₀) ≤ η`. -/
theorem stdPDF_shift_le {S₀ η s : ℝ} (hη : 0 < η) (hs : S₀ + 1 / η ≤ s) :
    stdPDF (s - S₀) ≤ η := by
  have hpos : 0 < s - S₀ := by have : 0 < 1 / η := by positivity
                               linarith
  have h1 := stdPDF_le_inv hpos
  have h2 : 1 / (s - S₀) ≤ η := by
    rw [div_le_iff₀ hpos]
    have : 1 / η * η = 1 := by field_simp
    nlinarith
  linarith

/-! ## Quantile gaps -/

/-- `φ(z_{α_min}) (z_{α_min} - z_α) ≤ α - α_min`. -/
theorem zq_gap {αmin α : ℝ} (hαmin : 0 < αmin) (hα : αmin ≤ α) (hα1 : α < 1 / 2) :
    stdPDF (zq αmin) * (zq αmin - zq α) ≤ α - αmin := by
  have hz : 0 < zq α := zq_pos (by linarith) hα1
  have hzz : zq α ≤ zq αmin := zq_antitone hαmin hα (by linarith)
  have h := Phi_sub_ge (a := -zq αmin) (b := -zq α) (m := stdPDF (zq αmin)) (by linarith)
    (fun x hx => by
      apply stdPDF_le_of_abs_le
      rw [abs_of_pos (hz.trans_le hzz), abs_le]
      constructor <;> linarith [hx.1, hx.2])
  rw [Phi_neg_zq hαmin (by linarith), Phi_neg_zq (by linarith) (by linarith),
    show -zq α - -zq αmin = zq αmin - zq α by ring] at h
  exact h

/-- `2 φ(z_{α_min/2}) (z_{α_min/2} - z_{α/2}) ≤ α - α_min`. -/
theorem zq_gap_half {αmin α : ℝ} (hαmin : 0 < αmin) (hα : αmin ≤ α) (hα1 : α < 1 / 2) :
    2 * stdPDF (zq (αmin / 2)) * (zq (αmin / 2) - zq (α / 2)) ≤ α - αmin := by
  have := zq_gap (αmin := αmin / 2) (α := α / 2) (by linarith) (by linarith) (by linarith)
  linarith

/-! ## The one-sided power in the size -/

section OneSided

variable {αmin α s : ℝ}

theorem oneSided_premium_increment (hα : 0 < α) (hα1 : α < 1) (hαmin : 0 < αmin)
    (hαmin1 : αmin < 1) (hzz : zq α ≤ zq αmin) (hs : 0 ≤ s) :
    (P1 α s - α) - (P1 αmin s - αmin) ≤ s * (zq αmin - zq α) := by
  have hg : ∀ t, HasDerivAt (fun t => Phi (t - zq α) - Phi (t - zq αmin))
      (stdPDF (t - zq α) - stdPDF (t - zq αmin)) t := by
    intro t
    have h1 := (Phi_hasDerivAt (t - zq α)).comp t ((hasDerivAt_id' t).sub_const (zq α))
    have h2 := (Phi_hasDerivAt (t - zq αmin)).comp t ((hasDerivAt_id' t).sub_const (zq αmin))
    have h := h1.sub h2
    rw [mul_one, mul_one] at h
    exact h
  have hb : ∀ t, |stdPDF (t - zq α) - stdPDF (t - zq αmin)| ≤ zq αmin - zq α := by
    intro t
    have := stdPDF_lipschitz (t - zq αmin) (t - zq α)
    rwa [show t - zq α - (t - zq αmin) = zq αmin - zq α by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ zq αmin - zq α by linarith)] at this
  have h := abs_sub_le_of_deriv_bound hg hb 0 s
  rw [sub_zero, abs_of_nonneg hs] at h
  have hl : Phi (-zq α) = α := Phi_neg_zq hα hα1
  have hlm : Phi (-zq αmin) = αmin := Phi_neg_zq hαmin hαmin1
  simp only [zero_sub] at h
  have := le_abs_self (Phi (s - zq α) - Phi (s - zq αmin) - (Phi (-zq α) - Phi (-zq αmin)))
  simp only [P1]
  nlinarith

theorem oneSided_power_increment_large (hzz : zq α ≤ zq αmin) (hs : zq αmin ≤ s) :
    P1 α s - P1 αmin s ≤ stdPDF (s - zq αmin) * (zq αmin - zq α) := by
  have h := Phi_sub_le (a := s - zq αmin) (b := s - zq α) (M := stdPDF (s - zq αmin))
    (by linarith) (fun x hx => by
      apply stdPDF_le_of_abs_le
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s - zq αmin by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ x by linarith [hx.1])]
      exact hx.1)
  rw [show s - zq α - (s - zq αmin) = zq αmin - zq α by ring] at h
  exact h

end OneSided

/-- **The one-sided power is regular in the size** on `[α_min, ᾱ] ⊂ (0, 1/2)`. -/
theorem oneSided_alphaRegular {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    AlphaRegular αmin αbar P1 where
  small ε hε := by
    have hφ := stdPDF_pos (zq αmin)
    refine ⟨ε * stdPDF (zq αmin), by positivity, fun α hα s hs hsσ => ?_⟩
    have hα1 : α < 1 / 2 := hα.2.trans_lt hαbar
    have hzz : zq α ≤ zq αmin := zq_antitone hαmin hα.1 (by linarith)
    have h1 := oneSided_premium_increment (by linarith [hα.1]) (by linarith) hαmin
      (by linarith [hα.1]) hzz hs
    have h2 := zq_gap hαmin hα.1 hα1
    have h3 : s * (zq αmin - zq α) ≤ ε * stdPDF (zq αmin) * (zq αmin - zq α) :=
      mul_le_mul_of_nonneg_right hsσ (by linarith)
    have h4 : ε * stdPDF (zq αmin) * (zq αmin - zq α) ≤ ε * (α - αmin) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  large ε hε := by
    have hφ := stdPDF_pos (zq αmin)
    refine ⟨zq αmin + 1 / (ε * stdPDF (zq αmin)), fun α hα s hs => ?_⟩
    have hα1 : α < 1 / 2 := hα.2.trans_lt hαbar
    have hzz : zq α ≤ zq αmin := zq_antitone hαmin hα.1 (by linarith)
    have hpos : 0 < 1 / (ε * stdPDF (zq αmin)) := by positivity
    have h1 := oneSided_power_increment_large hzz (show zq αmin ≤ s by linarith)
    have h2 := stdPDF_shift_le (by positivity) hs
    have h3 := zq_gap hαmin hα.1 hα1
    have h4 : stdPDF (s - zq αmin) * (zq αmin - zq α) ≤
        ε * stdPDF (zq αmin) * (zq αmin - zq α) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * stdPDF (zq αmin) * (zq αmin - zq α) ≤ ε * (α - αmin) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hε.le
    linarith

/-- The one-sided power is nondecreasing in the size. -/
theorem oneSided_mono_alpha {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P1 αmin s ≤ P1 α s := by
  intro α hα s _
  have hzz : zq α ≤ zq αmin := zq_antitone hαmin hα.1 (by linarith [hα.2])
  exact Phi_strictMono.monotone (by linarith)

/-- The one-sided power is `1/φ(z_{α_min})`-Lipschitz in the size. -/
theorem oneSided_lip_alpha {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s →
      P1 α s - P1 αmin s ≤ 1 / stdPDF (zq αmin) * (α - αmin) := by
  intro α hα s _
  have hφ := stdPDF_pos (zq αmin)
  have hα1 : α < 1 / 2 := hα.2.trans_lt hαbar
  have hzz : zq α ≤ zq αmin := zq_antitone hαmin hα.1 (by linarith)
  have h1 := Phi_lipschitz (s - zq αmin) (s - zq α)
  rw [show s - zq α - (s - zq αmin) = zq αmin - zq α by ring,
    abs_of_nonneg (show (0 : ℝ) ≤ zq αmin - zq α by linarith)] at h1
  have h2 := zq_gap hαmin hα.1 hα1
  have h3 : zq αmin - zq α ≤ 1 / stdPDF (zq αmin) * (α - αmin) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hφ]; linarith
  simp only [P1]
  linarith [le_abs_self (Phi (s - zq α) - Phi (s - zq αmin))]

/-! ## The two-sided power in the size -/

section TwoSided

variable {w wm s : ℝ}

theorem twoSided_premium_increment (hww : w ≤ wm) (hs : 0 ≤ s) :
    (T2 w s - T2 w 0) - (T2 wm s - T2 wm 0) ≤ s * (2 * (wm - w)) := by
  have hg : ∀ t, HasDerivAt (fun t => T2 w t - T2 wm t)
      ((stdPDF (t - w) - stdPDF (t + w)) - (stdPDF (t - wm) - stdPDF (t + wm))) t :=
    fun t => (T2_hasDerivAt w t).sub (T2_hasDerivAt wm t)
  have hb : ∀ t, |(stdPDF (t - w) - stdPDF (t + w)) - (stdPDF (t - wm) - stdPDF (t + wm))| ≤
      2 * (wm - w) := by
    intro t
    have e1 := stdPDF_lipschitz (t - wm) (t - w)
    have e2 := stdPDF_lipschitz (t + wm) (t + w)
    rw [show t - w - (t - wm) = wm - w by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ wm - w by linarith)] at e1
    rw [show t + w - (t + wm) = -(wm - w) by ring, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ wm - w by linarith)] at e2
    calc |(stdPDF (t - w) - stdPDF (t + w)) - (stdPDF (t - wm) - stdPDF (t + wm))|
        = |(stdPDF (t - w) - stdPDF (t - wm)) - (stdPDF (t + w) - stdPDF (t + wm))| := by
          congr 1; ring
      _ ≤ |stdPDF (t - w) - stdPDF (t - wm)| + |stdPDF (t + w) - stdPDF (t + wm)| := abs_sub _ _
      _ ≤ 2 * (wm - w) := by linarith
  have h := abs_sub_le_of_deriv_bound hg hb 0 s
  rw [sub_zero, abs_of_nonneg hs] at h
  have := le_abs_self (T2 w s - T2 wm s - (T2 w 0 - T2 wm 0))
  nlinarith

theorem twoSided_power_increment_large (hw : 0 < w) (hww : w ≤ wm) (hs : wm ≤ s) :
    T2 w s - T2 wm s ≤ 2 * stdPDF (s - wm) * (wm - w) := by
  have h1 := Phi_sub_le (a := s - wm) (b := s - w) (M := stdPDF (s - wm)) (by linarith)
    (fun x hx => by
      apply stdPDF_le_of_abs_le
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s - wm by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ x by linarith [hx.1])]
      exact hx.1)
  have h2 := Phi_sub_le (a := -s - wm) (b := -s - w) (M := stdPDF (s - wm)) (by linarith)
    (fun x hx => by
      apply stdPDF_le_of_abs_le
      rw [abs_of_nonneg (show (0 : ℝ) ≤ s - wm by linarith),
        abs_of_neg (show x < 0 by linarith [hx.2])]
      linarith [hx.2])
  rw [show s - w - (s - wm) = wm - w by ring] at h1
  rw [show -s - w - (-s - wm) = wm - w by ring] at h2
  simp only [T2]
  linarith

theorem twoSided_power_increment (hww : w ≤ wm) :
    T2 w s - T2 wm s ≤ 2 * (wm - w) := by
  have h1 := Phi_lipschitz (s - wm) (s - w)
  have h2 := Phi_lipschitz (-s - wm) (-s - w)
  rw [show s - w - (s - wm) = wm - w by ring, abs_of_nonneg (show (0 : ℝ) ≤ wm - w by linarith)]
    at h1
  rw [show -s - w - (-s - wm) = wm - w by ring,
    abs_of_nonneg (show (0 : ℝ) ≤ wm - w by linarith)] at h2
  simp only [T2]
  linarith [le_abs_self (Phi (s - w) - Phi (s - wm)), le_abs_self (Phi (-s - w) - Phi (-s - wm))]

end TwoSided

theorem zq_half_mem {αmin αbar α : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2)
    (hα : α ∈ Icc αmin αbar) : 0 < zq (α / 2) ∧ zq (α / 2) ≤ zq (αmin / 2) :=
  ⟨zq_pos (by linarith [hα.1]) (by linarith [hα.2]),
    zq_antitone (by linarith) (by linarith [hα.1]) (by linarith [hα.2])⟩

/-- **The two-sided normal power is regular in the size** on `[α_min, ᾱ] ⊂ (0, 1/2)`. -/
theorem twoSided_alphaRegular {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    AlphaRegular αmin αbar P2 where
  small ε hε := by
    have hφ := stdPDF_pos (zq (αmin / 2))
    refine ⟨ε * stdPDF (zq (αmin / 2)), by positivity, fun α hα s hs hsσ => ?_⟩
    obtain ⟨hw, hww⟩ := zq_half_mem hαmin hαbar hα
    have hl := twoSided_level (hαmin.trans_le hα.1) (by linarith [hα.2])
    have hlm := twoSided_level hαmin (by linarith [hα.1, hα.2])
    have h1 := twoSided_premium_increment hww hs
    have h2 := zq_gap_half hαmin hα.1 (hα.2.trans_lt hαbar)
    simp only [P2] at hl hlm ⊢
    have h3 : s * (2 * (zq (αmin / 2) - zq (α / 2))) ≤
        ε * stdPDF (zq (αmin / 2)) * (2 * (zq (αmin / 2) - zq (α / 2))) :=
      mul_le_mul_of_nonneg_right hsσ (by linarith)
    have h4 : ε * stdPDF (zq (αmin / 2)) * (2 * (zq (αmin / 2) - zq (α / 2))) ≤
        ε * (α - αmin) := by
      have : ε * stdPDF (zq (αmin / 2)) * (2 * (zq (αmin / 2) - zq (α / 2))) =
          ε * (2 * stdPDF (zq (αmin / 2)) * (zq (αmin / 2) - zq (α / 2))) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2 hε.le
    rw [hl, hlm] at h1
    linarith
  large ε hε := by
    have hφ := stdPDF_pos (zq (αmin / 2))
    refine ⟨zq (αmin / 2) + 1 / (ε * stdPDF (zq (αmin / 2))), fun α hα s hs => ?_⟩
    obtain ⟨hw, hww⟩ := zq_half_mem hαmin hαbar hα
    have hpos : 0 < 1 / (ε * stdPDF (zq (αmin / 2))) := by positivity
    have h1 := twoSided_power_increment_large hw hww (show zq (αmin / 2) ≤ s by linarith)
    have h2 := stdPDF_shift_le (by positivity) hs
    have h3 := zq_gap_half hαmin hα.1 (hα.2.trans_lt hαbar)
    have h4 : 2 * stdPDF (s - zq (αmin / 2)) * (zq (αmin / 2) - zq (α / 2)) ≤
        2 * (ε * stdPDF (zq (αmin / 2))) * (zq (αmin / 2) - zq (α / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have h5 : 2 * (ε * stdPDF (zq (αmin / 2))) * (zq (αmin / 2) - zq (α / 2)) ≤
        ε * (α - αmin) := by
      have : 2 * (ε * stdPDF (zq (αmin / 2))) * (zq (αmin / 2) - zq (α / 2)) =
          ε * (2 * stdPDF (zq (αmin / 2)) * (zq (αmin / 2) - zq (α / 2))) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h3 hε.le
    simp only [P2]
    linarith

/-- The two-sided power is nondecreasing in the size. -/
theorem twoSided_mono_alpha {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P2 αmin s ≤ P2 α s := by
  intro α hα s _
  obtain ⟨_, hww⟩ := zq_half_mem hαmin hαbar hα
  simp only [P2, T2]
  have h1 := Phi_strictMono.monotone (show s - zq (αmin / 2) ≤ s - zq (α / 2) by linarith)
  have h2 := Phi_strictMono.monotone (show -s - zq (αmin / 2) ≤ -s - zq (α / 2) by linarith)
  linarith

/-- The two-sided power is `1/φ(z_{α_min/2})`-Lipschitz in the size. -/
theorem twoSided_lip_alpha {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s →
      P2 α s - P2 αmin s ≤ 1 / stdPDF (zq (αmin / 2)) * (α - αmin) := by
  intro α hα s _
  have hφ := stdPDF_pos (zq (αmin / 2))
  obtain ⟨_, hww⟩ := zq_half_mem hαmin hαbar hα
  have h1 := twoSided_power_increment (s := s) hww
  have h2 := zq_gap_half hαmin hα.1 (hα.2.trans_lt hαbar)
  have h3 : 2 * (zq (αmin / 2) - zq (α / 2)) ≤ 1 / stdPDF (zq (αmin / 2)) * (α - αmin) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hφ]; linarith
  simp only [P2]
  linarith

/-! ## Uniqueness of the group's minimizer -/

/-- Two interior critical points `x < y` of `k (d₀ - d)² + L Q(a d^{n/2})` cannot both satisfy
the first-order condition when the factor `D(snr)` multiplying the marginal detection is
nondecreasing between them. -/
theorem foc_strict {k L d₀ a n x y Dx Dy : ℝ} (hk : 0 < k) (hL : 0 < L) (ha : 0 ≤ a)
    (hn : 2 < n) (hx : 0 < x) (hxy : x < y) (hD0 : 0 ≤ Dx) (hD : Dx ≤ Dy)
    (fx : L * Dx * (a * (n / 2 * x ^ (n / 2 - 1))) = 2 * k * (d₀ - x))
    (fy : L * Dy * (a * (n / 2 * y ^ (n / 2 - 1))) = 2 * k * (d₀ - y)) : False := by
  have hpow : x ^ (n / 2 - 1) ≤ y ^ (n / 2 - 1) := Real.rpow_le_rpow hx.le hxy.le (by linarith)
  have hxq : 0 ≤ x ^ (n / 2 - 1) := Real.rpow_nonneg hx.le _
  have hle : L * Dx * (a * (n / 2 * x ^ (n / 2 - 1))) ≤ L * Dy * (a * (n / 2 * y ^ (n / 2 - 1))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hD hL.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith)) ha)
      (mul_nonneg ha (mul_nonneg (by linarith) hxq)) (mul_nonneg hL.le (hD0.trans hD))
  have := mul_pos hk (sub_pos.mpr hxy)
  nlinarith

/-- **Uniqueness, one-sided test.** For all large `N`, uniformly over `α ∈ [α_min, ᾱ]`, the group
has at most one global minimizer. -/
theorem oneSided_unique {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d d',
      IsBestResponse (P1 α) k L d₀ c n N d → IsBestResponse (P1 α) k L d₀ c n N d' → d = d' := by
  have hF := oneSided_powerFamily hαmin hαbar
  have hA : ∀ α ∈ Icc αmin αbar, α ≤ αbar := fun α h => h.2
  have hzbar : 0 < zq αbar := zq_pos (by linarith) hαbar
  filter_upwards [eventually_interior hF hA hk hL hd₀ hc hn hstake,
    uniform_snr_small hF hA hk.le hL hd₀.le hc (by linarith : (0 : ℝ) < n) hstake hzbar]
    with N hint hsmall
  intro α hα
  have key : ∀ x y, IsBestResponse (P1 α) k L d₀ c n N x →
      IsBestResponse (P1 α) k L d₀ c n N y → x < y → False := by
    intro x y hx hy hxy
    obtain ⟨hx0, hxd⟩ := hint α hα x hx
    obtain ⟨hy0, hyd⟩ := hint α hα y hy
    have fx := oneSided_foc hc.le hx0 hxd hx
    have fy := oneSided_foc hc.le hy0 hyd hy
    have hz : zq αbar ≤ zq α := zq_antitone (by linarith [hα.1]) hα.2 (by linarith)
    have hsx := hsmall α hα x hx
    have hsy := hsmall α hα y hy
    have hsxy : snr c n N x ≤ snr c n N y := snr_mono N hc.le (by linarith) hx0.le hxy.le
    have hφ : stdPDF (snr c n N x - zq α) ≤ stdPDF (snr c n N y - zq α) := by
      apply stdPDF_le_of_abs_le
      rw [abs_of_neg (show snr c n N y - zq α < 0 by linarith),
        abs_of_neg (show snr c n N x - zq α < 0 by linarith)]
      linarith
    exact foc_strict hk hL (Real.sqrt_nonneg _) hn hx0 hxy (stdPDF_pos _).le hφ fx fy
  intro d d' hd hd'
  rcases lt_trichotomy d d' with h | h | h
  · exact (key d d' hd hd' h).elim
  · exact h
  · exact (key d' d hd' hd h).elim

/-- The two-sided marginal factor `φ(s - w) - φ(s + w)` is nondecreasing on `[0, w]`. -/
theorem twoSided_factor_mono {w : ℝ} (hw : 0 < w) :
    MonotoneOn (fun s => stdPDF (s - w) - stdPDF (s + w)) (Icc 0 w) := by
  have hd : ∀ s, HasDerivAt (fun s => stdPDF (s - w) - stdPDF (s + w))
      (-(s - w) * stdPDF (s - w) - -(s + w) * stdPDF (s + w)) s := by
    intro s
    have h1 := (stdPDF_hasDerivAt (s - w)).comp s ((hasDerivAt_id' s).sub_const w)
    have h2 := (stdPDF_hasDerivAt (s + w)).comp s ((hasDerivAt_id' s).add_const w)
    have h := h1.sub h2
    rw [mul_one, mul_one] at h
    exact h
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
  · exact (continuous_stdPDF.comp (continuous_id.sub continuous_const)).sub
      (continuous_stdPDF.comp (continuous_id.add continuous_const)) |>.continuousOn
  · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have h1 := stdPDF_pos (s - w)
    have h2 := stdPDF_pos (s + w)
    have : 0 ≤ (w - s) * stdPDF (s - w) := mul_nonneg (by linarith [hs.2]) h1.le
    have : 0 ≤ (s + w) * stdPDF (s + w) := mul_nonneg (by linarith [hs.1]) h2.le
    nlinarith

theorem twoSided_factor_nonneg {w s : ℝ} (hw : 0 < w) (hs : 0 ≤ s) :
    0 ≤ stdPDF (s - w) - stdPDF (s + w) := by
  have : stdPDF (s + w) ≤ stdPDF (s - w) := by
    apply stdPDF_le_of_abs_le
    rw [abs_of_pos (show (0 : ℝ) < s + w by linarith), abs_le]
    constructor <;> linarith
  linarith

/-- **Uniqueness, two-sided normal test.** For all large `N`, uniformly over `α ∈ [α_min, ᾱ]`,
the group has at most one global minimizer. -/
theorem twoSided_unique {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d d',
      IsBestResponse (P2 α) k L d₀ c n N d → IsBestResponse (P2 α) k L d₀ c n N d' → d = d' := by
  have hF := twoSided_powerFamily hαmin hαα hαbar
  have hA : ∀ α ∈ Icc αmin αbar, α ≤ αbar := fun α h => h.2
  have hzbar : 0 < zq (αbar / 2) := zq_pos (by linarith) (by linarith)
  filter_upwards [eventually_interior hF hA hk hL hd₀ hc hn hstake,
    uniform_snr_small hF hA hk.le hL hd₀.le hc (by linarith : (0 : ℝ) < n) hstake hzbar]
    with N hint hsmall
  intro α hα
  have hw : 0 < zq (α / 2) := zq_pos (by linarith [hα.1]) (by linarith [hα.2])
  have hz : zq (αbar / 2) ≤ zq (α / 2) :=
    zq_antitone (by linarith [hα.1]) (by linarith [hα.2]) (by linarith)
  have key : ∀ x y, IsBestResponse (P2 α) k L d₀ c n N x →
      IsBestResponse (P2 α) k L d₀ c n N y → x < y → False := by
    intro x y hx hy hxy
    obtain ⟨hx0, hxd⟩ := hint α hα x hx
    obtain ⟨hy0, hyd⟩ := hint α hα y hy
    have fx := twoSided_foc hc.le hx0 hxd hx
    have fy := twoSided_foc hc.le hy0 hyd hy
    have hsx := hsmall α hα x hx
    have hsy := hsmall α hα y hy
    have hsxy : snr c n N x ≤ snr c n N y := snr_mono N hc.le (by linarith) hx0.le hxy.le
    have hmono := twoSided_factor_mono hw
      ⟨snr_nonneg c n N x, by linarith⟩ ⟨snr_nonneg c n N y, by linarith⟩ hsxy
    exact foc_strict hk hL (Real.sqrt_nonneg _) hn hx0 hxy
      (twoSided_factor_nonneg hw (snr_nonneg c n N x)) hmono fx fy
  intro d d' hd hd'
  rcases lt_trichotomy d d' with h | h | h
  · exact (key d d' hd hd' h).elim
  · exact h
  · exact (key d' d hd' hd h).elim

/-- **The** minimizer, one-sided test: for all large `N`, uniformly over `α ∈ [α_min, ᾱ]`, the
group's cost has exactly one global minimizer on `[0, d₀]`. -/
theorem oneSided_existsUnique {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃! d, IsBestResponse (P1 α) k L d₀ c n N d := by
  filter_upwards [oneSided_unique hαmin hαα hαbar hk hL hd₀ hc hn hstake] with N hN α hα
  obtain ⟨d, hd⟩ := oneSided_exists_bestResponse hαmin hαbar hd₀.le (by linarith) hα N
  exact ⟨d, hd, fun d' hd' => hN α hα d' d hd' hd⟩

/-- **The** minimizer, two-sided normal test. -/
theorem twoSided_existsUnique {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃! d, IsBestResponse (P2 α) k L d₀ c n N d := by
  filter_upwards [twoSided_unique hαmin hαα hαbar hk hL hd₀ hc hn hstake] with N hN α hα
  obtain ⟨d, hd⟩ := twoSided_exists_bestResponse hαmin hαα hαbar hd₀.le (by linarith) hα N
  exact ⟨d, hd, fun d' hd' => hN α hα d' d hd' hd⟩

/-- **Proposition `prop:endogenous_supervisor`(i) for the minimizer (one-sided).** For all large
`N`, uniformly over `α ∈ [α_min, ᾱ]`, the group's global minimizer is unique, interior, and obeys
the Revision 42 asymptotics. -/
theorem oneSided_theMinimizer {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃ d, IsBestResponse (P1 α) k L d₀ c n N d ∧
      (∀ d', IsBestResponse (P1 α) k L d₀ c n N d' → d' = d) ∧
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε := by
  filter_upwards [oneSided_existsUnique hαmin hαα hαbar hk hL hd₀ hc hn hstake,
    oneSided_crowding_asymptotics hαmin hαbar hk hL hd₀ hc hn hstake hε] with N hu ha α hα
  obtain ⟨d, hd, huniq⟩ := hu α hα
  exact ⟨d, hd, huniq, ha α hα d hd⟩

/-- **Proposition `prop:endogenous_supervisor`(i) for the minimizer (two-sided normal test).** -/
theorem twoSided_theMinimizer {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃ d, IsBestResponse (P2 α) k L d₀ c n N d ∧
      (∀ d', IsBestResponse (P2 α) k L d₀ c n N d' → d' = d) ∧
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε := by
  filter_upwards [twoSided_existsUnique hαmin hαα hαbar hk hL hd₀ hc hn hstake,
    twoSided_crowding_asymptotics hαmin hαα hαbar hk hL hd₀ hc hn hstake hε] with N hu ha α hα
  obtain ⟨d, hd, huniq⟩ := hu α hα
  exact ⟨d, hd, huniq, ha α hα d hd⟩

end Paper1Revision49
