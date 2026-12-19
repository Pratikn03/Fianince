import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CurrentProofs.UnifiedCARAAdaptiveEquilibrium

/-!
# CertifyBench: Executable & Kernel-Verified Certificate Checker

Machine-checked rational (`ℚ`) and real (`ℝ`) certificate verifier for `CertifyBench`,
establishing 8 zero-placeholder theorems:
  1. `cert_huber_deadband_sound`: Huber-L1 kinked-fee dormancy lock (`W2* = 0`).
  2. `cert_ccid_partition_invariance`: CCID equivalence-class partition preserves the
     exact merged kernel `∑ g, (∑ i ∈ g, w i) * r g ^ m`.
  3. `cert_fold_safety_sound`: Rational liquidity-fold certificate guarantees
     `Lambda_ret ≥ delta_Lam > 0` and `B_M < 1`.
  4. `cert_audit_ic_sound`: Falsification-proof audit IC certificate over `ℚ`.
  5. `cert_static_ceiling_sound`: Robust static ceiling certificate under `|S - S_hat| ≤ eps_S`.
  6. `cert_adaptive_policy_dominance`: Combining Huber-L1 dormancy lock (`W2 = 0`) with
     the adaptive ceiling `a + theta * (S1 - a) ≤ s_bar` preserves `W2 = 0` and `Lambda_ret > 0`.
  7. `certifyBenchPass_decidable`: Executable `Bool` certificate checker over `ℚ` returning
     `true` iff all three CertifyBench safety certificates hold.
  8. `certifyBenchPass_sound`: Soundness theorem linking `certifyBenchPass (...) = true`
     to `(Lambda_ret ≥ delta_Lam ∧ deadband_holds ∧ audit_ic_holds)`.
-/

namespace BenchmarkCertificateChecker

open UnifiedCARAAdaptive

/-- Rational CARA quadratic coefficient `C2(a_bar, A_eff, sxi2, S)`. -/
def caraC2Q (a_bar A_eff sxi2 S : ℚ) : ℚ :=
  A_eff * sxi2 + (1 - a_bar) * S

/-- Rational CARA liquidity-fold discriminant `Lambda_ret`. -/
def caraLambdaQ (a_bar A_eff sxi2 V_news S : ℚ) : ℚ :=
  (1 - a_bar) ^ 2 - 4 * caraC2Q a_bar A_eff sxi2 S * (A_eff * V_news)

/-- Rational slow-desk Huber-L1 penalized profit objective on `w2 ≥ 0`. -/
def slowHuberObjQ (C2 c_quad V2 E_abs_y2 tau_lin w2 : ℚ) : ℚ :=
  w2 * C2 - (c_quad / 2) * w2 ^ 2 * V2 - tau_lin * w2 * E_abs_y2

/-- 1. Huber-L1 deadband soundness (over `ℚ`):
    if `0 ≤ tau_lin` and `|C2| ≤ tau_lin * E_abs_y2`, then for all `w2 ≥ 0`
    with `c_quad > 0` and `V2 ≥ 0`, the penalized objective is `≤ 0` (locking `W2* = 0`). -/
theorem cert_huber_deadband_sound
    (C2 c_quad V2 E_abs_y2 tau_lin w2 : ℚ)
    (_htau : 0 ≤ tau_lin)
    (hdead : |C2| ≤ tau_lin * E_abs_y2)
    (hc : 0 < c_quad)
    (hV2 : 0 ≤ V2)
    (hw2 : 0 ≤ w2) :
    slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤ 0 := by
  unfold slowHuberObjQ
  have hC2_le : C2 ≤ tau_lin * E_abs_y2 := le_trans (le_abs_self C2) hdead
  have hlin : w2 * C2 - tau_lin * w2 * E_abs_y2 ≤ 0 := by
    have hmul : w2 * (C2 - tau_lin * E_abs_y2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw2 (sub_nonpos.mpr hC2_le)
    linarith
  have hquad : 0 ≤ (c_quad / 2) * w2 ^ 2 * V2 := by positivity
  linarith

/-- 2. CCID partition invariance:
    partitioning accounts `I` into CCID equivalence classes `G` via `ccid : ι → γ`
    preserves the exact merged kernel `∑ g ∈ G, (∑ i ∈ I with ccid i = g, w i) * r g ^ m`. -/
theorem cert_ccid_partition_invariance
    {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (I : Finset ι) (G : Finset γ) (ccid : ι → γ)
    (hmaps : ∀ i ∈ I, ccid i ∈ G)
    (w : ι → ℚ) (r : γ → ℚ) (m : ℕ) :
    ∑ i ∈ I, w i * (r (ccid i)) ^ m =
      ∑ g ∈ G, (∑ i ∈ I with ccid i = g, w i) * (r g) ^ m := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := G) (g := ccid) hmaps
    (fun i => w i * (r (ccid i)) ^ m)]
  refine Finset.sum_congr rfl ?_
  intro g _hg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [hi.2]

/-- 3. Fold safety soundness (over `ℚ` with real `B_M < 1` link):
    if `(1 - a_bar)^2 - 4 * (A_eff * sxi2 + (1 - a_bar) * S) * (A_eff * V_news) ≥ delta_Lam > 0`,
    then `Lambda_ret ≥ delta_Lam > 0` and `feedbackBM < 1`. -/
theorem cert_fold_safety_sound
    (a_bar A_eff sxi2 V_news S delta_Lam : ℚ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hsxi : 0 < sxi2) (hS : 0 ≤ S)
    (hdelta_pos : 0 < delta_Lam)
    (hLam : delta_Lam ≤ caraLambdaQ a_bar A_eff sxi2 V_news S) :
    caraLambdaQ a_bar A_eff sxi2 V_news S ≥ delta_Lam ∧
      0 < delta_Lam ∧
      feedbackBM (a_bar : ℝ) (A_eff : ℝ) (sxi2 : ℝ) (V_news : ℝ) (S : ℝ) < 1 := by
  refine ⟨hLam, hdelta_pos, ?_⟩
  unfold feedbackBM kappaMinus caraC2
  have haR : (a_bar : ℝ) < 1 := by exact_mod_cast ha
  have hAR : (0 : ℝ) < (A_eff : ℝ) := by exact_mod_cast hA
  have hsxiR : (0 : ℝ) < (sxi2 : ℝ) := by exact_mod_cast hsxi
  have hSR : (0 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have h1ma : 0 < 1 - (a_bar : ℝ) := sub_pos.mpr haR
  have hc2_pos : 0 < (A_eff : ℝ) * (sxi2 : ℝ) + (1 - (a_bar : ℝ)) * (S : ℝ) := by positivity
  have hsqrt_nonneg :
      0 ≤ Real.sqrt (caraLambda (a_bar : ℝ) (A_eff : ℝ) (sxi2 : ℝ) (V_news : ℝ) (S : ℝ)) :=
    Real.sqrt_nonneg _
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
  nlinarith [mul_pos hAR hsxiR]

/-- 4. Audit incentive-compatibility soundness (over `ℚ`):
    if `pi_audit * (F_fine + c_R) ≥ g_route` with `0 ≤ pi_audit ≤ 1`,
    then truthful reporting weakly dominates relabeling. -/
theorem cert_audit_ic_sound
    (U_truth pi_audit F_fine c_R g_route : ℚ)
    (_hpi0 : 0 ≤ pi_audit) (_hpi1 : pi_audit ≤ 1)
    (hic : g_route ≤ pi_audit * (F_fine + c_R)) :
    U_truth + g_route - pi_audit * (F_fine + c_R) ≤ U_truth := by
  linarith

/-- 5. Static ceiling soundness (over `ℚ`):
    if `a + theta * (S_hat + eps_S - a) ≤ s_bar` with `0 ≤ theta ≤ 1` and `|S - S_hat| ≤ eps_S`,
    then `a + theta * (S - a) ≤ s_bar`. -/
theorem cert_static_ceiling_sound
    (a theta S S_hat eps_S s_bar : ℚ)
    (htheta0 : 0 ≤ theta) (_htheta1 : theta ≤ 1)
    (herr : |S - S_hat| ≤ eps_S)
    (hceil : a + theta * (S_hat + eps_S - a) ≤ s_bar) :
    a + theta * (S - a) ≤ s_bar := by
  have hS_le : S - S_hat ≤ eps_S := le_trans (le_abs_self (S - S_hat)) herr
  have hdiff : S - a ≤ S_hat + eps_S - a := by linarith
  have hmul : theta * (S - a) ≤ theta * (S_hat + eps_S - a) :=
    mul_le_mul_of_nonneg_left hdiff htheta0
  linarith

/-- 6. Adaptive policy dominance (over `ℚ`):
    combining Huber-L1 dormancy lock (`W2 = 0`) with `a + theta * (S1 - a) ≤ s_bar`
    preserves both `W2 = 0` (slow-desk objective `≤ 0` for all `w2 ≥ 0`) and `Lambda_ret > 0`. -/
theorem cert_adaptive_policy_dominance
    (a_bar A_eff sxi2 V_news a theta S1 s_bar : ℚ)
    (C2 c_quad V2 E_abs_y2 tau_lin W2 : ℚ)
    (ha : a_bar < 1) (hA : 0 ≤ A_eff) (hV : 0 ≤ V_news)
    (_htau : 0 ≤ tau_lin)
    (hdead : |C2| ≤ tau_lin * E_abs_y2)
    (hc : 0 < c_quad) (hV2 : 0 ≤ V2)
    (hW2_lock : W2 = 0)
    (hceil : a + theta * (S1 - a) ≤ s_bar)
    (hsbar : 0 < caraLambdaQ a_bar A_eff sxi2 V_news s_bar) :
    W2 = 0 ∧
      (∀ w2 : ℚ, 0 ≤ w2 → slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤ 0) ∧
      0 < caraLambdaQ a_bar A_eff sxi2 V_news (a + theta * (S1 - a) + W2) := by
  refine ⟨hW2_lock, ?_, ?_⟩
  · intro w2 hw2
    exact cert_huber_deadband_sound C2 c_quad V2 E_abs_y2 tau_lin w2 _htau hdead hc hV2 hw2
  · rw [hW2_lock, add_zero]
    unfold caraLambdaQ caraC2Q at hsbar ⊢
    have h1ma : 0 ≤ 1 - a_bar := sub_nonneg.mpr ha.le
    have hAV : 0 ≤ A_eff * V_news := mul_nonneg hA hV
    have hS_diff : 0 ≤ s_bar - (a + theta * (S1 - a)) := sub_nonneg.mpr hceil
    have hprod : 0 ≤ 4 * ((1 - a_bar) * (s_bar - (a + theta * (S1 - a)))) * (A_eff * V_news) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h1ma hS_diff)) hAV
    linarith

/-- Executable rational certificate checker `certifyBenchPass` over `ℚ`. -/
def certifyBenchPass
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ) : Bool :=
  decide (0 < delta_Lam ∧ delta_Lam ≤ caraLambdaQ a_bar A_eff sxi2 V_news S) &&
  decide (0 ≤ tau_lin ∧ abs_C2 ≤ tau_lin * E_abs_y2) &&
  decide (0 ≤ pi_audit ∧ pi_audit ≤ 1 ∧ g_route ≤ pi_audit * (F_fine + c_R))

/-- 7. Decidability / exact specification of `certifyBenchPass`:
    returns `true` iff all three CertifyBench safety certificates hold. -/
theorem certifyBenchPass_decidable
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ) :
    certifyBenchPass a_bar A_eff sxi2 V_news S delta_Lam
      tau_lin abs_C2 E_abs_y2 pi_audit F_fine c_R g_route = true ↔
      ((0 < delta_Lam ∧ delta_Lam ≤ caraLambdaQ a_bar A_eff sxi2 V_news S) ∧
       (0 ≤ tau_lin ∧ abs_C2 ≤ tau_lin * E_abs_y2) ∧
       (0 ≤ pi_audit ∧ pi_audit ≤ 1 ∧ g_route ≤ pi_audit * (F_fine + c_R))) := by
  unfold certifyBenchPass
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- 8. Soundness of `certifyBenchPass`:
    if `certifyBenchPass (...) = true`, then `Lambda_ret ≥ delta_Lam > 0`,
    the Huber-L1 deadband locks `W2* = 0` for any `|C2| ≤ abs_C2`,
    and the falsification-proof audit IC condition holds for all `U_truth`. -/
theorem certifyBenchPass_sound
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ)
    (hpass : certifyBenchPass a_bar A_eff sxi2 V_news S delta_Lam
      tau_lin abs_C2 E_abs_y2 pi_audit F_fine c_R g_route = true) :
    (caraLambdaQ a_bar A_eff sxi2 V_news S ≥ delta_Lam ∧ 0 < delta_Lam) ∧
    (∀ C2 c_quad V2 w2 : ℚ, |C2| ≤ abs_C2 → 0 < c_quad → 0 ≤ V2 → 0 ≤ w2 →
      slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤ 0) ∧
    (∀ U_truth : ℚ, U_truth + g_route - pi_audit * (F_fine + c_R) ≤ U_truth) := by
  rw [certifyBenchPass_decidable] at hpass
  rcases hpass with ⟨⟨hdelta, hLam⟩, ⟨htau, hdead⟩, ⟨hpi0, hpi1, hic⟩⟩
  refine ⟨⟨hLam, hdelta⟩, ?_, ?_⟩
  · intro C2 c_quad V2 w2 hC2 hc hV2 hw2
    exact cert_huber_deadband_sound C2 c_quad V2 E_abs_y2 tau_lin w2
      htau (le_trans hC2 hdead) hc hV2 hw2
  · intro U_truth
    exact cert_audit_ic_sound U_truth pi_audit F_fine c_R g_route hpi0 hpi1 hic

end BenchmarkCertificateChecker
