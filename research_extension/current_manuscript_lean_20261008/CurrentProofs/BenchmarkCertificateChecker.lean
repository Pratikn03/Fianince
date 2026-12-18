import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CurrentProofs.UnifiedCARAAdaptiveEquilibrium

/-!
# CertifyBench: Executable & Kernel-Verified Certificate Checker

Machine-checked rational (`ℚ`) and real (`ℝ`) certificate verifier for `CertifyBench`,
establishing 9 zero-placeholder, non-vacuous theorems with full economic positivity guards:
  1. `cert_huber_deadband_sound`: Huber-L1 kinked-fee dormancy bound (`slowHuberObjQ ≤ 0`).
  2. `cert_huber_unique_zero_argmax`: Under `|C2| ≤ tau_lin * E_abs_y2`, `0 < c_quad`,
     and `0 < V2`, `W2 = 0` is the unique maximizer of `slowHuberObjQ` on `w2 ≥ 0`.
  3. `cert_ccid_partition_invariance`: CCID equivalence-class partition preserves the
     exact merged kernel `∑ g, (∑ i ∈ g, w i) * r g ^ m`.
  4. `cert_fold_safety_sound`: Rational liquidity-fold certificate guarantees
     `Lambda_ret ≥ delta_Lam > 0` and `B_M < 1`.
  5. `cert_audit_ic_sound`: Falsification-proof audit IC certificate over `ℚ`
     (with `0 < F_fine + c_R` implying `g_route / (F_fine + c_R) ≤ pi_audit`).
  6. `cert_static_ceiling_sound`: Robust static ceiling certificate under `|S - S_hat| ≤ eps_S`.
  7. `cert_adaptive_policy_dominance`: Derives `W2 = 0` from slow-desk optimality under
     the Huber-L1 deadband (never assuming `W2 = 0` as a hypothesis!) and proves that
     combining the deadband with `a + theta * (S1 - a) ≤ s_bar` guarantees `Lambda_ret > 0`.
  8. `certifyBenchPass_decidable`: Executable `Bool` certificate checker over `ℚ` with
     complete physical/economic positivity and domain guards.
  9. `certifyBenchPass_sound`: End-to-end soundness theorem proving fold safety + `B_M < 1`,
     normalized Huber-L1 kink threshold + unique `W2 = 0` optimality, and normalized
     falsification-proof audit threshold + truthful reporting dominance directly from
     `certifyBenchPass (...) = true`.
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
    with `c_quad > 0` and `V2 ≥ 0`, the penalized objective is `≤ 0`. -/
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

/-- 2. Unique zero maximizer `W2 = 0` under Huber-L1 deadband (over `ℚ`):
    if `|C2| ≤ tau_lin * E_abs_y2`, `0 < c_quad`, `0 < V2`, `0 ≤ W2`, and `W2`
    maximizes `slowHuberObjQ` over all `w2 ≥ 0`, then `W2 = 0`. -/
theorem cert_huber_unique_zero_argmax
    (C2 c_quad V2 E_abs_y2 tau_lin W2 : ℚ)
    (hdead : |C2| ≤ tau_lin * E_abs_y2)
    (hc : 0 < c_quad)
    (hV2 : 0 < V2)
    (hW2_nn : 0 ≤ W2)
    (hW2_opt : ∀ w2 : ℚ, 0 ≤ w2 →
      slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤
        slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin W2) :
    W2 = 0 := by
  have h0 := hW2_opt 0 le_rfl
  unfold slowHuberObjQ at h0
  have hC2_le : C2 ≤ tau_lin * E_abs_y2 := le_trans (le_abs_self C2) hdead
  have hlin : W2 * (C2 - tau_lin * E_abs_y2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hW2_nn (sub_nonpos.mpr hC2_le)
  have hquad_nonpos : ((c_quad / 2) * V2) * W2 ^ 2 ≤ 0 := by linarith
  have hcoef_pos : 0 < (c_quad / 2) * V2 := by positivity
  have hsq_nonpos : W2 ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hquad_nonpos hcoef_pos
  have hsq_zero : W2 ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg W2)
  exact sq_eq_zero_iff.mp hsq_zero

/-- 3. CCID partition invariance:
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

/-- 4. Fold safety soundness (over `ℚ` with real `B_M < 1` link):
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

/-- 5. Audit incentive-compatibility soundness (over `ℚ`):
    if `pi_audit * (F_fine + c_R) ≥ g_route` with `0 < F_fine + c_R` and `0 ≤ pi_audit ≤ 1`,
    then `g_route / (F_fine + c_R) ≤ pi_audit` and truthful reporting dominates relabeling. -/
theorem cert_audit_ic_sound
    (U_truth pi_audit F_fine c_R g_route : ℚ)
    (_hpi0 : 0 ≤ pi_audit) (_hpi1 : pi_audit ≤ 1)
    (hFc : 0 < F_fine + c_R)
    (hic : g_route ≤ pi_audit * (F_fine + c_R)) :
    g_route / (F_fine + c_R) ≤ pi_audit ∧
      U_truth + g_route - pi_audit * (F_fine + c_R) ≤ U_truth := by
  refine ⟨(div_le_iff₀ hFc).mpr hic, by linarith⟩

/-- 6. Static ceiling soundness (over `ℚ`):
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

/-- 7. Non-vacuous adaptive policy dominance (over `ℚ`):
    when `W2 ≥ 0` is any optimal slow-desk weight maximizing `slowHuberObjQ` under
    `|C2| ≤ tau_lin * E_abs_y2` (`0 < c_quad`, `0 < V2`), `W2 = 0` is derived from
    optimality (not assumed!), and combining this deadband with the fast-desk ceiling
    `a + theta * (S1 - a) ≤ s_bar` guarantees `caraLambdaQ > 0` at the post-policy
    total budget `a + theta * (S1 - a) + W2 / (1 - r2)`. -/
theorem cert_adaptive_policy_dominance
    (a_bar A_eff sxi2 V_news a theta S1 s_bar r2 : ℚ)
    (C2 c_quad V2 E_abs_y2 tau_lin W2 : ℚ)
    (ha : a_bar < 1) (hA : 0 < A_eff) (hV : 0 < V_news) (_hr2 : r2 < 1)
    (htau : 0 ≤ tau_lin)
    (hdead : |C2| ≤ tau_lin * E_abs_y2)
    (hc : 0 < c_quad) (hV2 : 0 < V2)
    (hW2_nn : 0 ≤ W2)
    (hW2_opt : ∀ w2 : ℚ, 0 ≤ w2 →
      slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤
        slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin W2)
    (hceil : a + theta * (S1 - a) ≤ s_bar)
    (hsbar : 0 < caraLambdaQ a_bar A_eff sxi2 V_news s_bar) :
    W2 = 0 ∧
      (∀ w2 : ℚ, 0 ≤ w2 → slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤ 0) ∧
      0 < caraLambdaQ a_bar A_eff sxi2 V_news (a + theta * (S1 - a) + W2 / (1 - r2)) := by
  have hW2_zero : W2 = 0 :=
    cert_huber_unique_zero_argmax C2 c_quad V2 E_abs_y2 tau_lin W2 hdead hc hV2 hW2_nn hW2_opt
  refine ⟨hW2_zero, ?_, ?_⟩
  · intro w2 hw2
    exact cert_huber_deadband_sound C2 c_quad V2 E_abs_y2 tau_lin w2 htau hdead hc hV2.le hw2
  · rw [hW2_zero, zero_div, add_zero]
    unfold caraLambdaQ caraC2Q at hsbar ⊢
    have h1ma : 0 ≤ 1 - a_bar := sub_nonneg.mpr ha.le
    have hAV : 0 ≤ A_eff * V_news := mul_nonneg hA.le hV.le
    have hS_diff : 0 ≤ s_bar - (a + theta * (S1 - a)) := sub_nonneg.mpr hceil
    have hprod : 0 ≤ 4 * ((1 - a_bar) * (s_bar - (a + theta * (S1 - a)))) * (A_eff * V_news) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h1ma hS_diff)) hAV
    linarith

/-- Executable rational certificate checker `certifyBenchPass` over `ℚ` with full
    economic and physical domain/positivity guards. -/
def certifyBenchPass
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ) : Bool :=
  decide (0 ≤ a_bar ∧ a_bar < 1 ∧ 0 < A_eff ∧ 0 < sxi2 ∧ 0 < V_news ∧ 0 ≤ S ∧
    0 < delta_Lam ∧ delta_Lam ≤ caraLambdaQ a_bar A_eff sxi2 V_news S) &&
  decide (0 ≤ abs_C2 ∧ 0 < E_abs_y2 ∧ 0 ≤ tau_lin ∧ abs_C2 ≤ tau_lin * E_abs_y2) &&
  decide (0 ≤ g_route ∧ 0 ≤ F_fine ∧ 0 ≤ c_R ∧ 0 < F_fine + c_R ∧
    0 ≤ pi_audit ∧ pi_audit ≤ 1 ∧ g_route ≤ pi_audit * (F_fine + c_R))

/-- 8. Decidability / exact specification of `certifyBenchPass`:
    returns `true` iff all domain positivity guards and all three CertifyBench
    safety certificates hold. -/
theorem certifyBenchPass_decidable
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ) :
    certifyBenchPass a_bar A_eff sxi2 V_news S delta_Lam
      tau_lin abs_C2 E_abs_y2 pi_audit F_fine c_R g_route = true ↔
      ((0 ≤ a_bar ∧ a_bar < 1 ∧ 0 < A_eff ∧ 0 < sxi2 ∧ 0 < V_news ∧ 0 ≤ S ∧
        0 < delta_Lam ∧ delta_Lam ≤ caraLambdaQ a_bar A_eff sxi2 V_news S) ∧
       (0 ≤ abs_C2 ∧ 0 < E_abs_y2 ∧ 0 ≤ tau_lin ∧ abs_C2 ≤ tau_lin * E_abs_y2) ∧
       (0 ≤ g_route ∧ 0 ≤ F_fine ∧ 0 ≤ c_R ∧ 0 < F_fine + c_R ∧
        0 ≤ pi_audit ∧ pi_audit ≤ 1 ∧ g_route ≤ pi_audit * (F_fine + c_R))) := by
  unfold certifyBenchPass
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- 9. End-to-end soundness of `certifyBenchPass`:
    if `certifyBenchPass (...) = true` (with zero extra external hypotheses), then:
    (i) `Lambda_ret ≥ delta_Lam > 0` and real equilibrium feedback contraction `feedbackBM < 1`;
    (ii) normalized kink threshold `abs_C2 / E_abs_y2 ≤ tau_lin` holds and uniquely locks any
         optimal slow-desk weight `W2 ≥ 0` to `W2 = 0` for all `|C2| ≤ abs_C2`, `c_quad > 0`, `V2 > 0`;
    (iii) normalized audit threshold `g_route / (F_fine + c_R) ≤ pi_audit` holds and truthful
          reporting dominates relabeling for all `U_truth`. -/
theorem certifyBenchPass_sound
    (a_bar A_eff sxi2 V_news S delta_Lam
     tau_lin abs_C2 E_abs_y2
     pi_audit F_fine c_R g_route : ℚ)
    (hpass : certifyBenchPass a_bar A_eff sxi2 V_news S delta_Lam
      tau_lin abs_C2 E_abs_y2 pi_audit F_fine c_R g_route = true) :
    (caraLambdaQ a_bar A_eff sxi2 V_news S ≥ delta_Lam ∧
      0 < delta_Lam ∧
      feedbackBM (a_bar : ℝ) (A_eff : ℝ) (sxi2 : ℝ) (V_news : ℝ) (S : ℝ) < 1) ∧
    (abs_C2 / E_abs_y2 ≤ tau_lin ∧
      ∀ C2 c_quad V2 W2 : ℚ, |C2| ≤ abs_C2 → 0 < c_quad → 0 < V2 → 0 ≤ W2 →
        (∀ w2 : ℚ, 0 ≤ w2 →
          slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin w2 ≤
            slowHuberObjQ C2 c_quad V2 E_abs_y2 tau_lin W2) →
        W2 = 0) ∧
    (g_route / (F_fine + c_R) ≤ pi_audit ∧
      ∀ U_truth : ℚ, U_truth + g_route - pi_audit * (F_fine + c_R) ≤ U_truth) := by
  rw [certifyBenchPass_decidable] at hpass
  rcases hpass with
    ⟨⟨_ha0, ha1, hA, hsxi, _hV, hS, hdelta, hLam⟩,
     ⟨_habsC2, hEy, _htau, hdead⟩,
     ⟨_hg, _hF, _hcR, hFc, hpi0, hpi1, hic⟩⟩
  refine ⟨cert_fold_safety_sound a_bar A_eff sxi2 V_news S delta_Lam ha1 hA hsxi hS hdelta hLam,
    ?_, ?_⟩
  · refine ⟨(div_le_iff₀ hEy).mpr hdead, ?_⟩
    intro C2 c_quad V2 W2 hC2 hc hV2 hW2_nn hW2_opt
    exact cert_huber_unique_zero_argmax C2 c_quad V2 E_abs_y2 tau_lin W2
      (le_trans hC2 hdead) hc hV2 hW2_nn hW2_opt
  · refine ⟨(div_le_iff₀ hFc).mpr hic, ?_⟩
    intro U_truth
    exact (cert_audit_ic_sound U_truth pi_audit F_fine c_R g_route hpi0 hpi1 hFc hic).2

end BenchmarkCertificateChecker
