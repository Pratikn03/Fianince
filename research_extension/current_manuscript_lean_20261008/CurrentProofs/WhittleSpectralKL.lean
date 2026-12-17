import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Whittle Spectral KL Divergence and Local Fisher Lower Bound

Classical analytic properties of the Whittle spectral Kullback-Leibler integrand
`f1 / f0 - 1 - log (f1 / f0)`, AR(1) spectral density positivity, and the local
quadratic Fisher lower bound.
-/

namespace WhittleSpectralKL

noncomputable def whittleIntegrand (f1 f0 : ℝ) : ℝ :=
  f1 / f0 - 1 - Real.log (f1 / f0)

theorem whittleIntegrand_nonneg {f1 f0 : ℝ} (hf1 : 0 < f1) (hf0 : 0 < f0) :
    0 ≤ whittleIntegrand f1 f0 := by
  unfold whittleIntegrand
  have hdiv : 0 < f1 / f0 := div_pos hf1 hf0
  linarith [Real.log_le_sub_one_of_pos hdiv]

theorem whittleIntegrand_eq_zero_iff {f1 f0 : ℝ} (hf1 : 0 < f1) (hf0 : 0 < f0) :
    whittleIntegrand f1 f0 = 0 ↔ f1 = f0 := by
  unfold whittleIntegrand
  have hdiv : 0 < f1 / f0 := div_pos hf1 hf0
  constructor
  · intro h
    have hlog : Real.log (f1 / f0) = f1 / f0 - 1 := by linarith
    by_contra hne
    have hdiv_ne : f1 / f0 ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hf0.ne').mp h1)
    have hy : f1 / f0 - 1 ≠ 0 := sub_ne_zero.mpr hdiv_ne
    have hexp := Real.add_one_lt_exp hy
    have hre : f1 / f0 - 1 + 1 = f1 / f0 := by ring
    rw [hre, ← hlog, Real.exp_log hdiv] at hexp
    exact lt_irrefl _ hexp
  · intro h
    subst h
    rw [div_self hf0.ne', Real.log_one]
    ring

theorem ar1_spectral_density_pos {a σ2 c : ℝ}
    (ha : |a| < 1) (hσ2 : 0 < σ2) (hc : |c| ≤ 1) :
    0 < σ2 / (1 + a ^ 2 - 2 * a * c) := by
  have hac : a * c ≤ |a| := by
    calc
      a * c ≤ |a * c| := le_abs_self (a * c)
      _ = |a| * |c| := abs_mul a c
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg a)
      _ = |a| := mul_one |a|
  have hsq : (1 - |a|) ^ 2 ≤ 1 + a ^ 2 - 2 * a * c := by
    have ha2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    linarith [ha2]
  have h1a : 0 < 1 - |a| := sub_pos.mpr ha
  have hden : 0 < 1 + a ^ 2 - 2 * a * c := lt_of_lt_of_le (sq_pos_of_pos h1a) hsq
  exact div_pos hσ2 hden

private theorem whittle_ratio_quadratic_lower {r M : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hrM : r ≤ M) :
    (r - 1) ^ 2 / (2 * M ^ 2) ≤ r - 1 - Real.log r := by
  let g : ℝ → ℝ := fun t => t - 1 - Real.log t - (t - 1) ^ 2 / (2 * M ^ 2)
  have hM0 : M ≠ 0 := by linarith
  have hM2 : 0 < M ^ 2 := by positivity
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (1 - 1 / t - (t - 1) / M ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / (2 * M ^ 2)) ((t - 1) / M ^ 2) t := by
      have hp := (((hasDerivAt_id t).sub_const 1).pow 2).div_const (2 * M ^ 2)
      convert hp using 1
      · simp only [id_eq]; rfl
      · norm_num
        ring
    exact (h1.sub h2).sub h3
  have hg1 : g 1 = 0 := by
    simp [g]
  rcases le_total r 1 with hr1 | h1r
  · have hcont : ContinuousOn g (Set.Icc r 1) := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hr ht.1)
      exact (((continuousAt_id.sub continuousAt_const).sub
        (Real.continuousAt_log ht0)).sub
        (((continuousAt_id.sub continuousAt_const).pow 2).div_const _)).continuousWithinAt
    have hanti : AntitoneOn g (Set.Icc r 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r 1) hcont
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := lt_trans hr ht.1
        exact (hderiv t htpos).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := lt_trans hr ht.1
        have hM2t : 0 ≤ M ^ 2 - t := by
          have : M ≤ M ^ 2 := by nlinarith
          linarith [ht.2]
        have ht1 : t - 1 ≤ 0 := by linarith [ht.2]
        have hfac : 1 - 1 / t - (t - 1) / M ^ 2 = (t - 1) * (M ^ 2 - t) / (t * M ^ 2) := by
          field_simp
        rw [hfac]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht1 hM2t)
          (mul_nonneg htpos.le hM2.le)
    have hge := hanti (Set.left_mem_Icc.mpr hr1) (Set.right_mem_Icc.mpr hr1) hr1
    rw [hg1] at hge
    dsimp [g] at hge
    linarith
  · have hcont : ContinuousOn g (Set.Icc 1 r) := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
      exact (((continuousAt_id.sub continuousAt_const).sub
        (Real.continuousAt_log ht0)).sub
        (((continuousAt_id.sub continuousAt_const).pow 2).div_const _)).continuousWithinAt
    have hmono : MonotoneOn g (Set.Icc 1 r) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 r) hcont
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := lt_trans zero_lt_one ht.1
        exact (hderiv t htpos).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htpos : 0 < t := lt_trans zero_lt_one ht.1
        have hM2t : 0 ≤ M ^ 2 - t := by
          have : M ≤ M ^ 2 := by nlinarith
          linarith [ht.2, hrM]
        have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
        have hfac : 1 - 1 / t - (t - 1) / M ^ 2 = (t - 1) * (M ^ 2 - t) / (t * M ^ 2) := by
          field_simp
        rw [hfac]
        exact div_nonneg (mul_nonneg ht1 hM2t) (mul_nonneg htpos.le hM2.le)
    have hge := hmono (Set.left_mem_Icc.mpr h1r) (Set.right_mem_Icc.mpr h1r) h1r
    rw [hg1] at hge
    dsimp [g] at hge
    linarith

theorem whittle_fisher_quadratic_lower {f1 f0 M : ℝ}
    (hf1 : 0 < f1) (hf0 : 0 < f0) (hM : 1 ≤ M) (hbound : f1 ≤ M * f0) :
    (f1 - f0) ^ 2 / (2 * M ^ 2 * f0 ^ 2) ≤ whittleIntegrand f1 f0 := by
  have hr : 0 < f1 / f0 := div_pos hf1 hf0
  have hrM : f1 / f0 ≤ M := (div_le_iff₀ hf0).mpr hbound
  have h := whittle_ratio_quadratic_lower hr hM hrM
  have hrew : (f1 / f0 - 1) ^ 2 / (2 * M ^ 2) = (f1 - f0) ^ 2 / (2 * M ^ 2 * f0 ^ 2) := by
    field_simp
  rw [hrew] at h
  exact h

end WhittleSpectralKL
