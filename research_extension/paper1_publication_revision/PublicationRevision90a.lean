import PublicationRevision88
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Paper 1, Revision 90a: moment-matched measures on a small window

`Q_A` and `Q_B` are finite measures on a window `[lo, hi]` with the same integrals of all polynomials of degree at
most `n`; `g` is a fixed function, analytic on a compact interval `X`.

* `matched_integral_gap`: Taylor's theorem for the difference of two integrals.
* `quotient_derivative_bound`, `power_derivative_bound`: bounds for the derivatives of `g(r)/(z-r)` and of
  `r^m g(r)/(z-r)` that are uniform in the window, in `z` and (for the second) summable in `m`.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology Nat

namespace Paper1Revision90

/-- The two measures give the same integral to every polynomial of degree at most `n`. -/
def MatchedTo (n : ℕ) (QA QB : Measure ℝ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∫ r, p.eval r ∂QA = ∫ r, p.eval r ∂QB

theorem restrict_window {Q : Measure ℝ} {I : Set ℝ} (hQ : Q Iᶜ = 0) : Q.restrict I = Q :=
  Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])

/-- Continuous functions on the window are integrable. -/
theorem integrable_window {Q : Measure ℝ} [IsFiniteMeasure Q] {lo hi : ℝ} (hQ : Q (Icc lo hi)ᶜ = 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) : Integrable f Q := by
  rw [← restrict_window hQ]
  exact hf.integrableOn_compact isCompact_Icc

/-- **Taylor's theorem for matched measures.** -/
theorem matched_integral_gap {QA QB : Measure ℝ} [IsFiniteMeasure QA] [IsFiniteMeasure QB] {lo hi C : ℝ} {n : ℕ}
    (hlh : lo ≤ hi) (hA : QA (Icc lo hi)ᶜ = 0) (hB : QB (Icc lo hi)ᶜ = 0) (hm : MatchedTo n QA QB) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1) f (Icc lo hi))
    (hC : ∀ u ∈ Icc lo hi, ‖iteratedDerivWithin (n+1) f (Icc lo hi) u‖ ≤ C) :
    |∫ r, f r ∂QA-∫ r, f r ∂QB| ≤ (QA.real univ+QB.real univ)*(C*(hi-lo)^(n+1)/n !) := by
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (n+1), Polynomial.C ((k ! : ℝ)⁻¹*iteratedDerivWithin k f (Icc lo hi) lo)*
    (Polynomial.X-Polynomial.C lo)^k
  have hdeg : p.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    have := Finset.mem_range.mp hk; omega
  have hp (x : ℝ) : p.eval x = taylorWithinEval f n (Icc lo hi) lo x := by
    rw [taylor_within_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      smul_eq_mul]
    ring
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC lo ⟨le_rfl, hlh⟩)
  have hrem (x : ℝ) (hx : x ∈ Icc lo hi) : ‖f x-p.eval x‖ ≤ C*(hi-lo)^(n+1)/n ! := by
    rw [hp]
    refine (taylor_mean_remainder_bound hlh hf hx hC).trans ?_
    gcongr
    · linarith [hx.1]
    · exact hx.2
  have hcf : ContinuousOn f (Icc lo hi) := hf.continuousOn
  have one (Q : Measure ℝ) [IsFiniteMeasure Q] (hQ : Q (Icc lo hi)ᶜ = 0) :
      |∫ r, f r ∂Q-∫ r, p.eval r ∂Q| ≤ Q.real univ*(C*(hi-lo)^(n+1)/n !) := by
    rw [← integral_sub (integrable_window hQ hcf) (integrable_window hQ p.continuous.continuousOn)]
    have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun r => f r-p.eval r) (C := C*(hi-lo)^(n+1)/n !)
      (by
        have : ∀ᵐ r ∂Q, r ∈ Icc lo hi := by rwa [ae_iff]
        filter_upwards [this] with r hr using hrem r hr)
    rw [Real.norm_eq_abs] at h
    linarith
  have e : ∫ r, f r ∂QA-∫ r, f r ∂QB =
      (∫ r, f r ∂QA-∫ r, p.eval r ∂QA)-(∫ r, f r ∂QB-∫ r, p.eval r ∂QB) := by rw [hm p hdeg]; ring
  rw [e, add_mul]
  exact (abs_sub _ _).trans (add_le_add (one QA hA) (one QB hB))

/-- Derivatives of `u ↦ 1/(z-u)` on a window to the left of `z`. -/
theorem iteratedDerivWithin_resolvent {lo hi z : ℝ} (hlh : lo < hi) (hz : hi < z) (k : ℕ) :
    ∀ u ∈ Icc lo hi, iteratedDerivWithin k (fun u => (z-u)⁻¹) (Icc lo hi) u = k !*((z-u)^(k+1))⁻¹ := by
  induction k with
  | zero => intro u _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro u hu
    have hne : z-u ≠ 0 := by linarith [hu.2]
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih u hu)]
    have h1 : HasDerivAt (fun u : ℝ => (k !:ℝ)*((z-u)^(k+1))⁻¹) ((k+1)!*((z-u)^(k+1+1))⁻¹) u := by
      have h2 := ((((hasDerivAt_id u).const_sub z).pow (k+1)).inv (pow_ne_zero _ hne)).const_mul (k !:ℝ)
      refine h2.congr_deriv ?_
      simp only [id, Pi.pow_apply, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlh u hu)

/-- Leibniz's rule as a bound. -/
theorem leibniz_bound {f h : ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {n : ℕ} (hf : ContDiffOn ℝ n f I)
    (hh : ContDiffOn ℝ n h I) {F H : ℕ → ℝ} {u : ℝ} (hu : u ∈ I)
    (hF : ∀ k ≤ n, ‖iteratedDerivWithin k f I u‖ ≤ F k) (hH : ∀ k ≤ n, ‖iteratedDerivWithin k h I u‖ ≤ H k) :
    ‖iteratedDerivWithin n (fun x => f x*h x) I u‖ ≤
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*F k*H (n-k) := by
  have h1 := norm_iteratedFDerivWithin_mul_le (n := n) hf hh hI hu le_rfl
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h1
  refine h1.trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hF0 : 0 ≤ F k := (norm_nonneg _).trans (hF k hk')
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF k hk') (by positivity)) (hH _ (Nat.sub_le _ _)) (norm_nonneg _)
    (by positivity)

/-- The derivatives of a function analytic on a compact interval are bounded there, and on any window inside it the
within-window derivatives are the ordinary ones. -/
theorem analytic_derivative_bounds {g : ℝ → ℝ} {α β : ℝ} (hg : AnalyticOnNhd ℝ g (Icc α β)) :
    ∃ G : ℕ → ℝ, (∀ k, 0 ≤ G k) ∧ ∀ lo hi, lo < hi → Icc lo hi ⊆ Icc α β → ∀ k, ∀ u ∈ Icc lo hi,
      ‖iteratedDerivWithin k g (Icc lo hi) u‖ ≤ G k := by
  have hb (k : ℕ) : ∃ G, 0 ≤ G ∧ ∀ u ∈ Icc α β, ‖iteratedDeriv k g u‖ ≤ G := by
    have hc : ContinuousOn (iteratedDeriv k g) (Icc α β) := by
      rw [iteratedDeriv_eq_iterate]; exact (hg.iterated_deriv k).continuousOn
    obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max G 0, le_max_right _ _, fun u hu => (hG u hu).trans (le_max_left _ _)⟩
  choose G hG0 hG using hb
  refine ⟨G, hG0, fun lo hi hlh hsub k u hu => ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlh) (hg u (hsub hu)).contDiffAt hu]
  exact hG k u (hsub hu)

theorem contDiffOn_window {g : ℝ → ℝ} {α β lo hi : ℝ} (hg : AnalyticOnNhd ℝ g (Icc α β))
    (hsub : Icc lo hi ⊆ Icc α β) (n : ℕ) : ContDiffOn ℝ n g (Icc lo hi) :=
  fun u hu => (hg u (hsub hu)).contDiffAt.contDiffWithinAt

theorem contDiffOn_resolvent {lo hi z : ℝ} (hz : hi < z) (n : ℕ) :
    ContDiffOn ℝ n (fun u => (z-u)⁻¹) (Icc lo hi) :=
  (contDiffOn_const.sub contDiffOn_id).inv fun u hu => by
    have := hu.2; simp only [id]; intro h; linarith

/-- **The derivatives of `g(r)/(z-r)` are bounded uniformly in the window and in `z`** with `z - r ≥ μ`. -/
theorem quotient_derivative_bound {g : ℝ → ℝ} {α β μ : ℝ} (hg : AnalyticOnNhd ℝ g (Icc α β)) (hμ : 0 < μ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ lo hi z, lo < hi → Icc lo hi ⊆ Icc α β → hi+μ ≤ z → ∀ u ∈ Icc lo hi,
      ‖iteratedDerivWithin n (fun u => g u*(z-u)⁻¹) (Icc lo hi) u‖ ≤ C := by
  obtain ⟨G, hG0, hG⟩ := analytic_derivative_bounds hg
  refine ⟨∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*G k*((n-k)!*(μ^(n-k+1))⁻¹),
    Finset.sum_nonneg fun k _ => by have := hG0 k; positivity, fun lo hi z hlh hsub hz u hu => ?_⟩
  refine leibniz_bound (H := fun k => k !*(μ^(k+1))⁻¹) (uniqueDiffOn_Icc hlh) (contDiffOn_window hg hsub n)
    (contDiffOn_resolvent (by linarith) n) hu (fun k _ => hG lo hi hlh hsub k u hu) fun k _ => ?_
  have hzu : μ ≤ z-u := by linarith [hu.2]
  rw [iteratedDerivWithin_resolvent hlh (by linarith) k u hu, Real.norm_of_nonneg (by
    have : 0 < z-u := hμ.trans_le hzu
    positivity)]
  gcongr

end Paper1Revision90
