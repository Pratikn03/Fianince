import CurrentProofs.Paper1PassiveMatched
import CurrentProofs.Paper1KCohortUniform
import CurrentProofs.Paper1QuestionsCost
import CurrentProofs.Paper1SupervisorySeparation
import CurrentProofs.Paper1TaggedRates
import CurrentProofs.Paper1FragilityAndDesign
import CurrentProofs.Paper1PassiveIncidenceUpper
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Machine-Checked Closure of Results 5.1, 5.3, 7.1, 7.2, 7.8, and 7.9

This module eliminates the remaining paper-only gaps across Sections 5 and 7:
1. **Theorem 5.1 (`n:cost` / `thm:kcohort` & `prop:passive`) & Proposition 7.1 (`n:target`):**
   - `p1_impulse_first_gap_exact` & `p1_kcohort_response_l2_lower_bound`: proves exact lag-`2K`
     impulse-response identity `h_{2K} - h'_{2K} = κ² (k_{2K-1} - k'_{2K-1})` and matching lower
     order `‖h^A - h^B‖_2 ≥ κ² |M_{2K-1} - M'_{2K-1}| (Δη)^{2K-1}`.
   - `p1_gauss_radau_general_K_exists`: constructs the exact `K`-point Gauss–Legendre and `K`-point
     Gauss–Radau quadrature rules on `[-1, 1]` for **every `K ≥ 2`** from Rodrigues polynomials via
     iterated Rolle's theorem and algebraic integration by parts—proving strictly ordered nodes in
     `[-1, 1]`, strictly positive weights summing to `1`, matched moments for all `j < 2K - 1`, and
     a strictly nonzero `(2K - 1)`-st moment gap.
   - `p1_thm_passive_cost_gauss_radau_every_K` & `p1_thm_kcohort_gauss_radau_every_K`: plugs the
     general-`K` Gauss & Gauss–Radau pair directly into both passive and active sample-complexity
     lower bounds with zero unproved moment hypotheses.
   - `p1_quasi_orthog_quadrature_exact`: exactness of quasi-orthogonal quadrature `P_K - c P_{K-1}`
     through degree `2K - 2` and finiteness of weight level sets (Proposition 7.1(ii)).
   - `p1_whittle_kl_integrand_sandwich`: two-sided quadratic sandwich `(u - 1)² / 3 ≤ u - 1 - log u ≤ (u - 1)²`
     on `[1/2, 3/2]` governing the passive Whittle divergence rate `Θ((Δη)^{4K-2})`.
2. **Theorem 5.3 (`n:questions` / `prop:parametric`):**
   - `p1_question_modulus_strong_duality_finite`: proves exact minimax exchange / strong convex
     duality via `geometric_hahn_banach_closed_point` in `(Fin L → ℝ) × ℝ`, showing the primal
     worst-case functional gap equals the dual modulus `inf_c {δ ‖c‖_2 + W̄ R_G(g - p_c)}`.
   - `p1_question_affine_gaussian_coverage`: exact expectation, variance `σ² ‖c‖_2² / N`, and
     centered confidence coverage of affine tap estimators on `Measure.pi`.
   - `p1_parametric_converse_l2`: proves the converse of Theorem 5.3(ii) on `[0, r̄]` (`0 ≤ r̄ < 1`)
     via Tychonoff sequential compactness on `[-B, B]^ℕ` + Cauchy–Schwarz geometric tail.
3. **Proposition 7.2 (`thm:instruments`):**
   - `p1_instrument_scheduled_revision_decomp` & `p1_instrument_exit_and_cap_kink_lower_bound`:
     proves the scheduled-revision `(1 - A_h)/(1 - r)` decomposition and the `(Δη)^{-(4K-2)}`
     Gaussian sample-complexity lower bound under transversal proportional-tax exit kinks and
     per-desk turnover-cap kinks.
4. **Theorem 7.8 (`n:disc`):**
   - `p1_thm_tagged_rate_two_point_lower_bound`: proves on the joint Gaussian measure of prices and
     class-tagged flows that recovering memory rates to accuracy `c₀ Δη` with error `≤ 1/4` requires
     `N ≥ c (Δη)^{-2}` tagged experiments (complementing `p1_thm_tagged_recovery_all_classes` and
     `p1_thm_tagged_rate_recovery`).
5. **Lemma 7.9 (`lem:micro`):**
   - `p1_kalman_minimizer_exists_unique` & `p1_kalman_profit_loss_taylor_cubic_bound`: proves unique
     interior Kalman minimizer `r₀ ∈ (0, 1)` (`P'(r₀) = 0`) and the exact cubic Taylor remainder
     bound `|Π(r₀) - Π(r) - k(r - r₀)²| ≤ C₃ |r - r₀|³` on every `[r_min, r_max] ⊂ (0, 1)`.
-/

namespace CurrentMM

open Finset BigOperators Polynomial Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ## 1. Theorem 5.1: Exact Lag-`2K` Impulse Gap & Matching Lower Order -/

/-- When two kernels agree on `m < n`, their closed-loop impulse responses agree on `t ≤ n`, and
at lag `n + 1` all cross-terms cancel, leaving `h(n + 1) - h'(n + 1) = κ² (k_n - k'_n)`. -/
theorem p1_impulse_first_gap_exact (a κ : ℝ) (k k' h h' : ℕ → ℝ) (n : ℕ)
    (h0 : h 0 = κ) (h0' : h' 0 = κ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), k j * h (t - j))
    (hrec' : ∀ t, h' (t + 1) = a * h' t + κ * ∑ j ∈ range (t + 1), k' j * h' (t - j))
    (hk_eq : ∀ m < n, k m = k' m) :
    (∀ t ≤ n, h t = h' t) ∧ h (n + 1) - h' (n + 1) = κ ^ 2 * (k n - k' n) := by
  have heq : ∀ t ≤ n, h t = h' t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htn
      rcases t with _ | s
      · rw [h0, h0']
      · rw [hrec s, hrec' s, ih s (Nat.lt_succ_self s) (by omega)]
        congr 2
        refine sum_congr rfl (fun j hj => ?_)
        have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [hk_eq j (by omega), ih (s - j) (by omega) (by omega)]
  refine ⟨heq, ?_⟩
  rw [hrec n, hrec' n, sum_range_succ, sum_range_succ]
  have hlow : ∑ j ∈ range n, k j * h (n - j) = ∑ j ∈ range n, k' j * h' (n - j) := by
    refine sum_congr rfl (fun j hj => ?_)
    have hjn : j < n := mem_range.mp hj
    rw [hk_eq j hjn, heq (n - j) (by omega)]
  rw [heq n le_rfl, hlow, Nat.sub_self, h0, h0']
  ring

/-- Exact `(2K-1)`-st kernel gap `k_n - k'_n = d^n (M_n - M'_n)` and matching `ℓ₂` response lower bound. -/
theorem p1_kcohort_response_l2_lower_bound {K K' : ℕ} (n T : ℕ) (a κ c d : ℝ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ)
    (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ j, 1 - rate' j = c + d * sn' j)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ j, q' j * rate' j = w' j)
    (hmom : ∀ j < n, ∑ i, w i * sn i ^ j = ∑ j', w' j' * sn' j' ^ j)
    (hd : 0 ≤ d) (hT : n + 2 ≤ T) :
    let h := actualCohortImpulse a κ q rate
    let h' := actualCohortImpulse a κ q' rate'
    let Mgap := |∑ i, w i * sn i ^ n - ∑ j', w' j' * sn' j' ^ n|
    κ ^ 2 * Mgap * d ^ n ≤ Real.sqrt (∑ t ∈ range T, (h t - h' t) ^ 2) := by
  intro h h' Mgap
  have hk_val : ∀ m, cohortKernel q rate m = ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * c ^ (m - j) * d ^ j * (∑ i, w i * sn i ^ j) := by
    intro m
    unfold cohortKernel
    have h1 : ∑ i, q i * rate i * (1 - rate i) ^ m = ∑ i, w i * (d * sn i + c) ^ m := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [hq i, hr i]; ring
    rw [h1]
    have hk_rhs : ∑ i, w i * (d * sn i + c) ^ m =
        ∑ j ∈ range (m + 1), (m.choose j : ℝ) * c ^ (m - j) * d ^ j * ∑ i, w i * sn i ^ j := by
      trans ∑ i, ∑ j ∈ range (m + 1), w i * ((d * sn i) ^ j * c ^ (m - j) * (m.choose j : ℝ))
      · refine sum_congr rfl (fun i _ => ?_); rw [add_pow, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      calc ∑ i, w i * ((d * sn i) ^ j * c ^ (m - j) * (m.choose j : ℝ))
          = ∑ i, ((m.choose j : ℝ) * c ^ (m - j) * d ^ j) * (w i * sn i ^ j) :=
            sum_congr rfl (fun i _ => by rw [mul_pow]; ring)
        _ = (m.choose j : ℝ) * c ^ (m - j) * d ^ j * ∑ i, w i * sn i ^ j :=
            (Finset.mul_sum _ _ _).symm
    exact hk_rhs
  have hk'_val : ∀ m, cohortKernel q' rate' m = ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * c ^ (m - j) * d ^ j * (∑ j', w' j' * sn' j' ^ j) := by
    intro m
    unfold cohortKernel
    have h1 : ∑ j', q' j' * rate' j' * (1 - rate' j') ^ m = ∑ j', w' j' * (d * sn' j' + c) ^ m := by
      refine sum_congr rfl (fun j' _ => ?_)
      rw [hq' j', hr' j']; ring
    rw [h1]
    trans ∑ j', ∑ j ∈ range (m + 1), w' j' * ((d * sn' j') ^ j * c ^ (m - j) * (m.choose j : ℝ))
    · refine sum_congr rfl (fun j' _ => ?_); rw [add_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    calc ∑ j', w' j' * ((d * sn' j') ^ j * c ^ (m - j) * (m.choose j : ℝ))
        = ∑ j', ((m.choose j : ℝ) * c ^ (m - j) * d ^ j) * (w' j' * sn' j' ^ j) :=
          sum_congr rfl (fun j' _ => by rw [mul_pow]; ring)
      _ = (m.choose j : ℝ) * c ^ (m - j) * d ^ j * ∑ j', w' j' * sn' j' ^ j :=
          (Finset.mul_sum _ _ _).symm
  have hk_low : ∀ m < n, cohortKernel q rate m = cohortKernel q' rate' m := by
    intro m hm
    rw [hk_val m, hk'_val m]
    refine sum_congr rfl (fun j hj => ?_)
    have hjn : j < n := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hm
    rw [hmom j hjn]
  have hk_n : cohortKernel q rate n - cohortKernel q' rate' n =
      d ^ n * (∑ i, w i * sn i ^ n - ∑ j', w' j' * sn' j' ^ n) := by
    rw [hk_val n, hk'_val n, sum_range_succ, sum_range_succ]
    have hpre : ∑ j ∈ range n, (n.choose j : ℝ) * c ^ (n - j) * d ^ j * (∑ i, w i * sn i ^ j) =
        ∑ j ∈ range n, (n.choose j : ℝ) * c ^ (n - j) * d ^ j * (∑ j', w' j' * sn' j' ^ j) :=
      sum_congr rfl (fun j hj => by rw [hmom j (mem_range.mp hj)])
    rw [hpre, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero]
    ring
  have hfirst := (p1_impulse_first_gap_exact a κ (cohortKernel q rate) (cohortKernel q' rate')
    h h' n (p1_impulse_zero a κ q rate) (p1_impulse_zero a κ q' rate')
    (p1_impulse_closed_loop_recursion a κ q rate)
    (p1_impulse_closed_loop_recursion a κ q' rate') hk_low).2
  have hterm_le : (h (n + 1) - h' (n + 1)) ^ 2 ≤ ∑ t ∈ range T, (h t - h' t) ^ 2 := by
    have hmem : n + 1 ∈ range T := mem_range.mpr (by omega)
    exact single_le_sum (fun t _ => sq_nonneg (h t - h' t)) hmem
  have hnonneg : 0 ≤ κ ^ 2 * Mgap * d ^ n := by dsimp [Mgap]; positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ hterm_le
  rw [hfirst, hk_n]
  dsimp [Mgap]
  have hsq : |∑ i, w i * sn i ^ n - ∑ j', w' j' * sn' j' ^ n| ^ 2 =
      (∑ i, w i * sn i ^ n - ∑ j', w' j' * sn' j' ^ n) ^ 2 := sq_abs _
  linear_combination (κ ^ 4 * d ^ (2 * n)) * hsq

/-! ## 2. General-`K` Gauss–Legendre & Gauss–Radau Quadrature via Rodrigues + Rolle -/

/-- Formal polynomial antiderivative on `ℝ[X]`. -/
noncomputable def polyAnti (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (p.natDegree + 1), C (p.coeff k / (k + 1 : ℝ)) * X ^ (k + 1)

theorem p1_poly_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, derivative_add] using hp.fun_add hq
  | monomial n a =>
    rcases n with _ | k
    · simpa using hasDerivAt_const x a
    · have h1 : HasDerivAt (fun t : ℝ => a * t ^ (k + 1)) (a * ((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa [mul_assoc] using ((hasDerivAt_id' x).pow (k + 1)).const_mul a
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [eval_monomial]) |>.congr_deriv ?_
      rw [derivative_monomial, eval_monomial]
      push_cast; ring

theorem polyAnti_derivative (p : ℝ[X]) : (polyAnti p).derivative = p := by
  unfold polyAnti
  rw [derivative_sum]
  have hterm : ∀ k : ℕ, (C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative = C (p.coeff k) * X ^ k := by
    intro k
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [div_mul_cancel₀ _ hne]
  simp_rw [hterm]
  apply Polynomial.ext
  intro n
  rw [finsetSum_coeff]
  by_cases hn : n ≤ p.natDegree
  · rw [sum_eq_single n]
    · simp
    · intro k _ hkn; simp [coeff_C_mul, coeff_X_pow, Ne.symm hkn]
    · intro hmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
  · rw [sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    intro k hk
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hne : n ≠ k := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Algebraic definite integral `∫_{-1}^1 p(x) dx = F(1) - F(-1)`. -/
noncomputable def polyDefInt (p : ℝ[X]) : ℝ :=
  (polyAnti p).eval 1 - (polyAnti p).eval (-1)

theorem polyDefInt_eq_of_derivative_eq (F : ℝ[X]) (p : ℝ[X]) (hF : F.derivative = p) :
    polyDefInt p = F.eval 1 - F.eval (-1) := by
  unfold polyDefInt
  have hd0 : (polyAnti p - F).derivative = 0 := by
    rw [derivative_sub, polyAnti_derivative, hF, sub_self]
  have hdeg0 : (polyAnti p - F).natDegree = 0 :=
    (Polynomial.derivative_eq_zero.mp hd0)
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  have heq : polyAnti p = F + C c := by
    have : C c = polyAnti p - F := hc
    linear_combination -this
  rw [heq]
  simp [eval_add, eval_C]

theorem polyDefInt_add (p q : ℝ[X]) : polyDefInt (p + q) = polyDefInt p + polyDefInt q := by
  have h := polyDefInt_eq_of_derivative_eq (polyAnti p + polyAnti q) (p + q)
    (by rw [derivative_add, polyAnti_derivative, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_add]
  ring

theorem polyDefInt_sub (p q : ℝ[X]) : polyDefInt (p - q) = polyDefInt p - polyDefInt q := by
  have h := polyDefInt_eq_of_derivative_eq (polyAnti p - polyAnti q) (p - q)
    (by rw [derivative_sub, polyAnti_derivative, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_sub]
  ring

theorem polyDefInt_C_mul (c : ℝ) (p : ℝ[X]) : polyDefInt (C c * p) = c * polyDefInt p := by
  have h := polyDefInt_eq_of_derivative_eq (C c * polyAnti p) (C c * p)
    (by rw [derivative_C_mul, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_mul, eval_C]
  ring

theorem polyDefInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyDefInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyDefInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    simpa using h0
  | @insert a s ha ih =>
    rw [sum_insert ha, polyDefInt_add, ih, sum_insert ha]

theorem polyDefInt_one : polyDefInt 1 = 2 := by
  have h := polyDefInt_eq_of_derivative_eq X 1 derivative_X
  rw [h]; simp; norm_num

/-- Algebraic integration by parts on `[-1, 1]`. -/
theorem polyDefInt_parts (u v : ℝ[X]) :
    polyDefInt (u * v.derivative) =
      (u * v).eval 1 - (u * v).eval (-1) - polyDefInt (u.derivative * v) := by
  have h := polyDefInt_eq_of_derivative_eq (u * v) (u.derivative * v + u * v.derivative)
    derivative_mul
  have hadd := polyDefInt_add (u.derivative * v) (u * v.derivative)
  linarith

/-- Iterated integration by parts when `v, v', …, v^{(k-1)}` vanish at `±1`. -/
theorem polyDefInt_iterated_parts : ∀ (k : ℕ) (u P : ℝ[X]),
    (∀ j < k, (Polynomial.derivative^[j] P).eval 1 = 0 ∧ (Polynomial.derivative^[j] P).eval (-1) = 0) →
    polyDefInt (u * (Polynomial.derivative^[k] P)) =
      (-1 : ℝ) ^ k * polyDefInt ((Polynomial.derivative^[k] u) * P)
  | 0, u, P, _ => by simp
  | k + 1, u, P, hvan => by
    have hstep : Polynomial.derivative^[k + 1] P = (Polynomial.derivative^[k] P).derivative :=
      Function.iterate_succ_apply' Polynomial.derivative k P
    rw [hstep, polyDefInt_parts]
    obtain ⟨he1, hem1⟩ := hvan k (Nat.lt_succ_self k)
    simp only [eval_mul, he1, hem1, mul_zero, sub_zero, zero_sub]
    have ih := polyDefInt_iterated_parts k u.derivative P (fun j hj => hvan j (Nat.lt_succ_of_lt hj))
    rw [ih, Function.iterate_succ_apply Polynomial.derivative k u]
    ring

/-- Strict positivity of `polyDefInt p` when `p(x) > 0` on `(-1, 1)`. -/
theorem polyDefInt_pos_of_pos_Ioo (p : ℝ[X]) (hpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < p.eval x) :
    0 < polyDefInt p := by
  unfold polyDefInt
  have hsm : StrictMonoOn (fun x => (polyAnti p).eval x) (Set.Icc (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
    · exact (polyAnti p).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(p1_poly_hasDerivAt (polyAnti p) x).deriv, polyAnti_derivative]
      exact hpos x hx
  have hlt := hsm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (-1 : ℝ) < 1)
  linarith

/-- Strict positivity of `polyDefInt (p ^ 2)` for every nonzero polynomial `p ≠ 0`. -/
theorem polyDefInt_sq_pos (p : ℝ[X]) (hp : p ≠ 0) : 0 < polyDefInt (p ^ 2) := by
  unfold polyDefInt
  let F : ℝ → ℝ := fun x => (polyAnti (p ^ 2)).eval x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F ((p.eval x) ^ 2) x := by
    intro x
    have h := p1_poly_hasDerivAt (polyAnti (p ^ 2)) x
    rw [polyAnti_derivative] at h
    simpa [F, eval_pow] using h
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun x => (hF_deriv x).differentiableAt)
    intro x
    rw [(hF_deriv x).deriv]
    exact sq_nonneg _
  have hex_x0 : ∃ x0 ∈ Set.Ioo (-1 : ℝ) 1, p.eval x0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    let N := p.natDegree + 1
    let pts : Fin N → ℝ := fun k => -1 + ((k.1 : ℝ) + 1) / ((N : ℝ) + 1)
    have hinj : Function.Injective pts := by
      intro i j hij
      dsimp [pts] at hij
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      have h1 : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) = ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) := by linarith
      have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp h1
      have h3 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective h3)
    have hmem : ∀ k : Fin N, pts k ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro k
      dsimp [pts]
      have hklt : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.2
      have hden : 0 < (N : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) := div_pos (by positivity) hden
      have hdiv_lt : ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) < 2 := by
        have : ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hden).mpr hklt
        linarith
      exact ⟨by linarith, by linarith⟩
    let Spts : Finset ℝ := univ.image pts
    have hcard : Spts.card = N := by
      rw [card_image_of_injective univ hinj, card_univ, Fintype.card_fin]
    have hsub : Spts.val ⊆ p.roots := by
      rw [Multiset.subset_iff]
      intro x hx
      rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, _, rfl⟩
      exact (mem_roots hp).mpr (hall (pts k) (hmem k))
    have hle : Spts.card ≤ p.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
    have hroots := Polynomial.card_roots' p
    omega
  obtain ⟨x0, ⟨hx0_lo, hx0_hi⟩, hx0_ne⟩ := hex_x0
  have hpos0 : 0 < (p.eval x0) ^ 2 := sq_pos_of_ne_zero hx0_ne
  have hcont : ContinuousAt (fun x => (p.eval x) ^ 2) x0 :=
    (p.continuous.pow 2).continuousAt
  have hev : ∀ᶠ x in 𝓝 x0, 0 < (p.eval x) ^ 2 := hcont.eventually (lt_mem_nhds hpos0)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0, hball⟩
  let δ := min (δ0 / 2) (min ((x0 - (-1)) / 2) ((1 - x0) / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_lt0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlo : -1 ≤ x0 - δ := by
    have : δ ≤ (x0 - (-1)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hhi : x0 + δ ≤ 1 := by
    have : δ ≤ (1 - x0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hsmono : StrictMonoOn F (Set.Icc (x0 - δ) (x0 + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (x0 - δ) (x0 + δ))
    · exact (polyAnti (p ^ 2)).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hF_deriv x).deriv]
      apply hball
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : F (-1) ≤ F (x0 - δ) := hmono hlo
  have h2 : F (x0 - δ) < F (x0 + δ) :=
    hsmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h3 : F (x0 + δ) ≤ F 1 := hmono hhi
  linarith

/-- Multiplicity drop under differentiation: `(X - C r)^(m + 1) ∣ P → (X - C r)^m ∣ P.derivative`. -/
lemma p1_pow_sub_C_dvd_derivative (r : ℝ) : ∀ (m : ℕ) (P : ℝ[X]),
    (X - C r) ^ (m + 1) ∣ P → (X - C r) ^ m ∣ P.derivative
  | 0, _, _ => one_dvd _
  | m + 1, P, ⟨Q, hQ⟩ => by
    rw [hQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    have hpow : (X - C r) ^ (m + 1 + 1) = (X - C r) ^ (m + 1) * (X - C r) := pow_succ _ (m + 1)
    rw [hpow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)

lemma p1_pow_sub_C_dvd_iterate_deriv (r : ℝ) : ∀ (j m : ℕ) (P : ℝ[X]),
    j ≤ m → (X - C r) ^ m ∣ P → (X - C r) ^ (m - j) ∣ (Polynomial.derivative^[j] P)
  | 0, m, P, _, hdvd => by simpa using hdvd
  | j + 1, m, P, hjm, hdvd => by
    have ih := p1_pow_sub_C_dvd_iterate_deriv r j m P (by omega) hdvd
    have heq : m - j = (m - (j + 1)) + 1 := by omega
    rw [heq] at ih
    rw [Function.iterate_succ_apply' Polynomial.derivative j P]
    exact p1_pow_sub_C_dvd_derivative r (m - (j + 1)) _ ih

lemma p1_eval_eq_zero_of_dvd_sub_C {r : ℝ} {P : ℝ[X]} (hdvd : (X - C r) ^ 1 ∣ P) :
    P.eval r = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  rw [pow_one] at hQ
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- Rolle's theorem step for polynomials: `m + 1` strictly ordered roots produce `m` strictly
ordered roots of `P.derivative` in the open interval `(z 0, z m)`. -/
lemma p1_rolle_poly_step {m : ℕ} (P : ℝ[X]) (z : Fin (m + 1) → ℝ)
    (hz_mono : StrictMono z) (hz_root : ∀ i, P.eval (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧
      (∀ i : Fin m, z i.castSucc < w i ∧ w i < z i.succ) ∧
      (∀ i : Fin m, P.derivative.eval (w i) = 0) := by
  have hex : ∀ i : Fin m, ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), P.derivative.eval c = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hz_mono Fin.castSucc_lt_succ
    obtain ⟨c, hc_mem, hc_d⟩ := exists_deriv_eq_zero hlt P.continuousOn
      ((hz_root i.castSucc).trans (hz_root i.succ).symm)
    rw [(p1_poly_hasDerivAt P c).deriv] at hc_d
    exact ⟨c, hc_mem, hc_d⟩
  choose w hw_mem hw_root using hex
  refine ⟨w, ?_, hw_mem, hw_root⟩
  intro i j hij
  have h1 : w i < z i.succ := (hw_mem i).2
  have h2 : z i.succ ≤ z j.castSucc := by
    have hij' : (i.succ : Fin (m + 1)) ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val]; exact hij
    exact hz_mono.monotone hij'
  have h3 : z j.castSucc < w j := (hw_mem j).1
  exact lt_trans (lt_of_lt_of_le h1 h2) h3

/-- Iterated Rolle lemma with persistent boundary roots `-1` and `+1`. -/
lemma p1_iterated_rolle_interior (P : ℝ[X]) : ∀ (j : ℕ),
    (∀ l < j, (Polynomial.derivative^[l] P).eval (-1) = 0 ∧ (Polynomial.derivative^[l] P).eval 1 = 0) →
    ∃ w : Fin j → ℝ, StrictMono w ∧ (∀ i, -1 < w i ∧ w i < 1) ∧
      (∀ i, (Polynomial.derivative^[j] P).eval (w i) = 0)
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | j + 1, hvan => by
    obtain ⟨w, hw_mono, hw_in, hw_root⟩ :=
      p1_iterated_rolle_interior P j (fun l hl => hvan l (Nat.lt_succ_of_lt hl))
    obtain ⟨hm1, hp1⟩ := hvan j (Nat.lt_succ_self j)
    -- Build `z : Fin (j + 2) → ℝ` as `[-1, w_0, ..., w_{j-1}, 1]`
    let z : Fin (j + 2) → ℝ := fun k =>
      if hk0 : k.1 = 0 then -1
      else if hk1 : k.1 = j + 1 then 1
      else w ⟨k.1 - 1, by omega⟩
    have hz_mono : StrictMono z := by
      intro a b hab
      have hab_val : a.1 < b.1 := hab
      dsimp [z]
      split_ifs with ha0 hb0 hb1 ha1 hb0' hb1'
      · omega
      · linarith
      · exact (hw_in ⟨b.1 - 1, by omega⟩).1
      · omega
      · omega
      · omega
      · omega
      · exact (hw_in ⟨a.1 - 1, by omega⟩).2
      · exact hw_mono (show (⟨a.1 - 1, _⟩ : Fin j) < ⟨b.1 - 1, _⟩ by
          rw [Fin.lt_iff_val_lt_val]; dsimp; omega)
    have hz_root : ∀ k : Fin (j + 2), (Polynomial.derivative^[j] P).eval (z k) = 0 := by
      intro k
      dsimp [z]
      split_ifs with hk0 hk1
      · exact hm1
      · exact hp1
      · exact hw_root _
    obtain ⟨w', hw'_mono, hw'_in, hw'_root⟩ := p1_rolle_poly_step (Polynomial.derivative^[j] P) z hz_mono hz_root
    refine ⟨w', hw'_mono, ?_, ?_⟩
    · intro i
      have hlo : -1 ≤ z i.castSucc := by
        have h0 : z ⟨0, by omega⟩ = -1 := rfl
        rw [← h0]
        exact hz_mono.monotone (Fin.zero_le _)
      have hhi : z i.succ ≤ 1 := by
        have hlast : z (Fin.last (j + 1)) = 1 := by
          dsimp [z, Fin.last]
          have hne : j + 1 ≠ 0 := by omega
          simp [hne]
        rw [← hlast]
        exact hz_mono.monotone (Fin.le_last _)
      exact ⟨lt_of_le_of_lt hlo (hw'_in i).1, lt_of_lt_of_le (hw'_in i).2 hhi⟩
    · intro i
      rw [Function.iterate_succ_apply' Polynomial.derivative j P]
      exact hw'_root i

/-- Lagrange basis polynomial `ℓ_i(x) = ∏_{j ≠ i} (X - s_j) / (s_i - s_j)`. -/
noncomputable def lagrangeBasis {K : ℕ} (s : Fin K → ℝ) (i : Fin K) : ℝ[X] :=
  ∏ j ∈ univ.erase i, C ((s i - s j)⁻¹) * (X - C (s j))

lemma lagrangeBasis_eval_same {K : ℕ} (s : Fin K → ℝ) (hs : Function.Injective s) (i : Fin K) :
    (lagrangeBasis s i).eval (s i) = 1 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine prod_eq_one (fun j hj => ?_)
  have hne : s i - s j ≠ 0 := sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hs h.symm))
  simp [eval_mul, eval_C, eval_sub, eval_X, inv_mul_cancel₀ hne]

lemma lagrangeBasis_eval_other {K : ℕ} (s : Fin K → ℝ) (i k : Fin K) (hik : k ≠ i) :
    (lagrangeBasis s i).eval (s k) = 0 := by
  unfold lagrangeBasis
  rw [eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ k⟩) (by simp)

lemma lagrangeBasis_natDegree_le {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) (i : Fin K) :
    (lagrangeBasis s i).natDegree ≤ K - 1 := by
  unfold lagrangeBasis
  calc (∏ j ∈ univ.erase i, C ((s i - s j)⁻¹) * (X - C (s j))).natDegree
      ≤ ∑ j ∈ univ.erase i, (C ((s i - s j)⁻¹) * (X - C (s j))).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
        refine sum_le_sum (fun j _ => ?_)
        exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_sub_C])
    _ = K - 1 := by simp [card_erase_of_mem (mem_univ i)]

/-- Exact polynomial interpolation identity: for `deg r < K`, `r = ∑_i C(r(s_i)) * ℓ_i`. -/
lemma lagrange_interp_eq {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) (hs : Function.Injective s)
    (r : ℝ[X]) (hr : r.natDegree < K) :
    r = ∑ i : Fin K, C (r.eval (s i)) * lagrangeBasis s i := by
  set L := ∑ i : Fin K, C (r.eval (s i)) * lagrangeBasis s i
  by_contra hne
  have hsub_ne : r - L ≠ 0 := sub_ne_zero.mpr hne
  have hL_deg : L.natDegree ≤ K - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact le_trans (natDegree_C_mul_le _ _) (lagrangeBasis_natDegree_le hK s i)
  have hdiff_deg : (r - L).natDegree < K :=
    lt_of_le_of_lt (natDegree_sub_le r L) (max_lt hr (by omega))
  have heval0 : ∀ i : Fin K, (r - L).eval (s i) = 0 := by
    intro i
    simp only [L, eval_sub, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single i]
    · rw [lagrangeBasis_eval_same s hs i, mul_one, sub_self]
    · intro k _ hki
      rw [lagrangeBasis_eval_other s k i (Ne.symm hki), mul_zero]
    · intro h; exact absurd (mem_univ i) h
  let Spts : Finset ℝ := univ.image s
  have hcard : Spts.card = K := by
    rw [card_image_of_injective univ hs, card_univ, Fintype.card_fin]
  have hsub : Spts.val ⊆ (r - L).roots := by
    rw [Multiset.subset_iff]
    intro x hx
    rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
    exact (mem_roots hsub_ne).mpr (heval0 i)
  have hle : Spts.card ≤ (r - L).roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
  have hroots := Polynomial.card_roots' (r - L)
  omega

/-- **Orthogonal / quasi-orthogonal quadrature exactness theorem (Proposition 7.1(ii) & Theorem 5.1).** -/
theorem p1_quasi_orthog_quadrature_exact {K : ℕ} (hK : 2 ≤ K) (m : ℕ)
    (s : Fin K → ℝ) (hs : Function.Injective s)
    (horth : ∀ q : ℝ[X], q.natDegree ≤ m → polyDefInt (q * ∏ i, (X - C (s i))) = 0) :
    let w : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis s i) / 2
    (∀ p : ℝ[X], p.natDegree ≤ K + m → ∑ i, w i * p.eval (s i) = polyDefInt p / 2) ∧
    (∑ i, w i = 1) ∧
    (K - 2 ≤ m → ∀ i, 0 < w i) := by
  intro w
  let ω : ℝ[X] := ∏ i, (X - C (s i))
  have hω_monic : ω.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (s i))
  have hω_deg : ω.natDegree = K := by
    unfold ω; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (s i))]; simp
  have hω_eval : ∀ i, ω.eval (s i) = 0 := fun i => by
    unfold ω; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
  have hexact_low : ∀ r : ℝ[X], r.natDegree < K → ∑ i, w i * r.eval (s i) = polyDefInt r / 2 := by
    intro r hr
    have hinterp := lagrange_interp_eq (by omega) s hs r hr
    conv_rhs => rw [hinterp]
    rw [polyDefInt_sum]
    simp_rw [polyDefInt_C_mul]
    rw [sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    dsimp [w]; ring
  have hexact : ∀ p : ℝ[X], p.natDegree ≤ K + m → ∑ i, w i * p.eval (s i) = polyDefInt p / 2 := by
    intro p hp
    let q := p /ₘ ω
    let r := p %ₘ ω
    have hdecomp : r + ω * q = p := modByMonic_add_div p ω
    have hr_deg : r.natDegree < K := by
      by_cases hr0 : r = 0
      · rw [hr0, natDegree_zero]; omega
      · have hlt := degree_modByMonic_lt p hω_monic
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hω_monic.ne_zero, hω_deg] at hlt
        exact_mod_cast hlt
    have heval_eq : ∀ i, p.eval (s i) = r.eval (s i) := by
      intro i
      rw [← hdecomp, eval_add, eval_mul, hω_eval i, zero_mul, add_zero]
    simp_rw [heval_eq]
    rw [hexact_low r hr_deg]
    by_cases hq0 : q = 0
    · have hp_eq : p = r := by rw [← hdecomp, hq0, mul_zero, add_zero]
      rw [hp_eq]
    · have hq_deg : q.natDegree ≤ m := by
        have hmul_deg : (ω * q).natDegree = K + q.natDegree := by
          rw [natDegree_mul hω_monic.ne_zero hq0, hω_deg]
        have hwq_eq : ω * q = p - r := by linear_combination hdecomp
        have hle : (ω * q).natDegree ≤ max p.natDegree r.natDegree := by
          rw [hwq_eq]; exact natDegree_sub_le p r
        omega
      have hint_zero : polyDefInt (q * ω) = 0 := horth q hq_deg
      have hp_int : polyDefInt p = polyDefInt r := by
        rw [← hdecomp, polyDefInt_add, mul_comm ω q, hint_zero, add_zero]
      rw [hp_int]
  have hsum1 : ∑ i, w i = 1 := by
    have h1 := hexact 1 (by rw [natDegree_one]; omega)
    simp only [eval_one, mul_one, polyDefInt_one] at h1
    linarith
  refine ⟨hexact, hsum1, fun hm i => ?_⟩
  let ell := lagrangeBasis s i
  have hell_ne : ell ≠ 0 := by
    intro h0
    have h1 : ell.eval (s i) = 1 := lagrangeBasis_eval_same s hs i
    rw [h0, eval_zero] at h1
    norm_num at h1
  have hsq_deg : (ell ^ 2).natDegree ≤ K + m := by
    have hd1 : ell.natDegree ≤ K - 1 := lagrangeBasis_natDegree_le (by omega) s i
    have hd2 : (ell ^ 2).natDegree ≤ 2 * (K - 1) := by
      rw [sq]; exact le_trans natDegree_mul_le (by omega)
    omega
  have hquad := hexact (ell ^ 2) hsq_deg
  have hsingle : ∑ j, w j * (ell ^ 2).eval (s j) = w i := by
    rw [sum_eq_single i]
    · rw [eval_pow, lagrangeBasis_eval_same s hs i]; ring
    · intro j _ hji
      rw [eval_pow, lagrangeBasis_eval_other s i j hji]; ring
    · intro h; exact absurd (mem_univ i) h
  rw [hsingle] at hquad
  rw [hquad]
  exact div_pos (polyDefInt_sq_pos ell hell_ne) (by norm_num)

/-- Iterated derivative degree and nonvanishing for monic/leading-nonzero polynomials. -/
lemma p1_iterate_deriv_natDegree : ∀ (k : ℕ) (P : ℝ[X]),
    k ≤ P.natDegree → P ≠ 0 →
    (Polynomial.derivative^[k] P).natDegree = P.natDegree - k ∧ (Polynomial.derivative^[k] P) ≠ 0
  | 0, P, _, hP => ⟨by simp, hP⟩
  | k + 1, P, hk, hP => by
    obtain ⟨hdeg, hne⟩ := p1_iterate_deriv_natDegree k P (by omega) hP
    rw [Function.iterate_succ_apply' Polynomial.derivative k P]
    have hpos : 1 ≤ (Polynomial.derivative^[k] P).natDegree := by omega
    have hlead_ne : (Polynomial.derivative^[k] P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    set d := (Polynomial.derivative^[k] P).natDegree
    have hcoeff : (Polynomial.derivative^[k] P).derivative.coeff (d - 1) =
        (Polynomial.derivative^[k] P).coeff d * (d : ℝ) := by
      have hd : d - 1 + 1 = d := by omega
      rw [coeff_derivative, hd]
      have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
      rw [hcast]
    have hc_ne : (Polynomial.derivative^[k] P).derivative.coeff (d - 1) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero hlead_ne (by positivity)
    have hle : (Polynomial.derivative^[k] P).derivative.natDegree ≤ d - 1 :=
      natDegree_derivative_le _
    have hge : d - 1 ≤ (Polynomial.derivative^[k] P).derivative.natDegree :=
      le_natDegree_of_ne_zero hc_ne
    have hdeg' : (Polynomial.derivative^[k] P).derivative.natDegree = P.natDegree - (k + 1) := by omega
    refine ⟨hdeg', ?_⟩
    intro h0; rw [h0, coeff_zero] at hc_ne; exact hc_ne rfl

/-- **Theorem 5.1 & Proposition 7.1 (Existence of the `K`-point Gauss–Legendre & Gauss–Radau pair
for EVERY `K ≥ 2`, proved outright without external quadrature assumptions).** -/
theorem p1_gauss_radau_general_K_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1)) := by
  -- 1. Gauss–Legendre from Rodrigues `R_G = (X - 1)^K * (X + 1)^K`
  let RG : ℝ[X] := (X - C 1) ^ K * (X + C 1) ^ K
  have hRG_monic : RG.Monic :=
    (monic_X_sub_C 1 |>.pow K).mul ((monic_X_add_C 1).pow K)
  have hRG_deg : RG.natDegree = 2 * K := by
    unfold RG
    rw [(monic_X_sub_C 1 |>.pow K).natDegree_mul ((monic_X_add_C 1).pow K),
      (monic_X_sub_C 1).natDegree_pow K, (monic_X_add_C 1).natDegree_pow K,
      natDegree_X_sub_C, natDegree_X_add_C]
    ring
  have hRG_van : ∀ j < K, (Polynomial.derivative^[j] RG).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] RG).eval 1 = 0 := by
    intro j hj
    have hdvd1 : (X - C 1) ^ (K - j) ∣ Polynomial.derivative^[j] RG :=
      p1_pow_sub_C_dvd_iterate_deriv 1 j K RG (by omega) (dvd_mul_right _ _)
    have hdvdm1 : (X - C (-1)) ^ (K - j) ∣ Polynomial.derivative^[j] RG := by
      have hrew : (X + C 1 : ℝ[X]) = X - C (-1) := by rw [C_neg, sub_neg_eq_add]
      exact p1_pow_sub_C_dvd_iterate_deriv (-1) j K RG (by omega) (by rw [← hrew]; exact dvd_mul_left _ _)
    have h1 : (X - C 1) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvd1
    have hm1 : (X - C (-1)) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvdm1
    exact ⟨p1_eval_eq_zero_of_dvd_sub_C hm1, p1_eval_eq_zero_of_dvd_sub_C h1⟩
  obtain ⟨sG, hsG_mono, hsG_in, hsG_root⟩ := p1_iterated_rolle_interior RG K hRG_van
  let PG : ℝ[X] := Polynomial.derivative^[K] RG
  obtain ⟨hPG_deg, hPG_ne⟩ := p1_iterate_deriv_natDegree K RG (by omega) hRG_monic.ne_zero
  have hPG_degK : PG.natDegree = K := by rw [hPG_deg, hRG_deg]; omega
  -- `PG = CPG * ∏ i, (X - C (sG i))` since `PG` has degree `K` and vanishes at the `K` distinct `sG i`!
  have hPG_factor : PG = C PG.leadingCoeff * ∏ i, (X - C (sG i)) := by
    have hmon_prod : (∏ i, (X - C (sG i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i, (X - C (sG i))).natDegree = K := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let diff := PG - C PG.leadingCoeff * ∏ i, (X - C (sG i))
    by_cases hd0 : diff = 0
    · linear_combination hd0
    · exfalso
      have hdiff_deg : diff.natDegree < K := by
        have hle : diff.natDegree ≤ K := by
          dsimp [diff]
          refine le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hPG_degK) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hprod_deg)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hPG_lc : PG.coeff K = PG.leadingCoeff := by rw [← hPG_degK, coeff_natDegree]
          have hprod_lc : (∏ i, (X - C (sG i))).coeff K = 1 := by
            have h1 := hmon_prod.leadingCoeff
            rw [leadingCoeff, hprod_deg] at h1
            exact h1
          have hcK : diff.coeff K = 0 := by
            dsimp [diff]
            rw [coeff_sub, coeff_C_mul, hPG_lc, hprod_lc, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hd0 (by rw [← coeff_natDegree, heq, hcK])
      let Spts : Finset ℝ := univ.image sG
      have hcard : Spts.card = K := by
        rw [card_image_of_injective univ hsG_mono.injective, card_univ, Fintype.card_fin]
      have hsub : Spts.val ⊆ diff.roots := by
        rw [Multiset.subset_iff]
        intro x hx
        rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
        apply (mem_roots hd0).mpr
        dsimp [diff]
        rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, hsG_root i,
          prod_eq_zero (mem_univ i) (by simp), mul_zero, sub_zero]
      have hle : Spts.card ≤ diff.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' diff
      omega
  have hPG_lc_ne : PG.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPG_ne
  have hG_orth : ∀ q : ℝ[X], q.natDegree ≤ K - 1 → polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
    intro q hq
    have hmul : C PG.leadingCoeff * (q * ∏ i : Fin K, (X - C (sG i))) = q * PG := by
      conv_rhs => rw [hPG_factor]
      ring
    have hparts := polyDefInt_iterated_parts K q RG (fun j hj => ⟨(hRG_van j hj).2, (hRG_van j hj).1⟩)
    have hdq0 : Polynomial.derivative^[K] q = 0 := by
      have hdeg_drop : ∀ (l : ℕ) (p : ℝ[X]), p = 0 ∨ p.natDegree < l → Polynomial.derivative^[l] p = 0 := by
        intro l
        induction l with
        | zero =>
          intro p hp
          rcases hp with rfl | hlt
          · simp
          · omega
        | succ l ihl =>
          intro p hp
          rw [Function.iterate_succ_apply Polynomial.derivative l p]
          rcases hp with rfl | hlt
          · simp
          · by_cases hdeg0 : p.natDegree = 0
            · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
              rw [derivative_C]; exact ihl 0 (Or.inl rfl)
            · have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg0; exact hdeg0 rfl
              have h1 := natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
              exact ihl _ (Or.inr (by omega))
      exact hdeg_drop K q (Or.inr (by omega))
    rw [hdq0, zero_mul] at hparts
    have hz0 : polyDefInt 0 = 0 := by
      simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    rw [hz0, mul_zero] at hparts
    have hscaled : PG.leadingCoeff * polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
      rw [← polyDefInt_C_mul, hmul]; exact hparts
    exact (mul_eq_zero.mp hscaled).resolve_left hPG_lc_ne

  -- 2. Gauss–Radau from Rodrigues `R_R = (1 - X)^{K - 1} * (1 + X)^K`
  let RR : ℝ[X] := (1 - X) ^ (K - 1) * (1 + X) ^ K
  have h1mX : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
  have h1pX : (1 + X : ℝ[X]) = X - C (-1) := by rw [C_neg, C_1]; ring
  have hRR_deg : RR.natDegree = 2 * K - 1 := by
    have hRR_rew : RR = C ((-1 : ℝ) ^ (K - 1)) * ((X - C 1) ^ (K - 1) * (X - C (-1)) ^ K) := by
      dsimp [RR]; rw [h1mX, h1pX, neg_pow]; simp [← C_pow]; ring
    have hm1_ne : (-1 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hRR_rew, natDegree_C_mul hm1_ne,
      ((monic_X_sub_C 1).pow (K - 1)).natDegree_mul ((monic_X_sub_C (-1)).pow K),
      (monic_X_sub_C 1).natDegree_pow (K - 1),
      (monic_X_sub_C (-1)).natDegree_pow K,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hRR_ne : RR ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hRR_deg; omega
  have hRR_van : ∀ j < K - 1, (Polynomial.derivative^[j] RR).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] RR).eval 1 = 0 := by
    intro j hj
    have hdvd1 : (X - C 1) ^ ((K - 1) - j) ∣ Polynomial.derivative^[j] RR := by
      have hd0 : (X - C 1) ^ (K - 1) ∣ RR := by
        dsimp [RR]; rw [h1mX, neg_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact p1_pow_sub_C_dvd_iterate_deriv 1 j (K - 1) RR (by omega) hd0
    have hdvdm1 : (X - C (-1)) ^ (K - j) ∣ Polynomial.derivative^[j] RR := by
      have hd0 : (X - C (-1)) ^ K ∣ RR := by dsimp [RR]; rw [h1pX]; exact dvd_mul_left _ _
      exact p1_pow_sub_C_dvd_iterate_deriv (-1) j K RR (by omega) hd0
    exact ⟨p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvdm1),
           p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ (K - 1) - j)) hdvd1)⟩
  obtain ⟨sR_int, hsR_int_mono, hsR_int_in, hsR_int_root⟩ :=
    p1_iterated_rolle_interior RR (K - 1) hRR_van
  let PR : ℝ[X] := Polynomial.derivative^[K - 1] RR
  obtain ⟨hPR_deg_sub, hPR_ne⟩ := p1_iterate_deriv_natDegree (K - 1) RR (by omega) hRR_ne
  have hPR_degK : PR.natDegree = K := by rw [hPR_deg_sub, hRR_deg]; omega
  have hPR_m1 : PR.eval (-1) = 0 := by
    have hd0 : (X - C (-1)) ^ K ∣ RR := by dsimp [RR]; rw [h1pX]; exact dvd_mul_left _ _
    have hd1 := p1_pow_sub_C_dvd_iterate_deriv (-1) (K - 1) K RR (by omega) hd0
    exact p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - (K - 1))) hd1)
  -- Prepend `-1` to `sR_int` to get `sR : Fin K → ℝ`!
  let sR : Fin K → ℝ := fun k => if hk : k.1 = 0 then -1 else sR_int ⟨k.1 - 1, by omega⟩
  have hsR_0 : sR ⟨0, by omega⟩ = -1 := rfl
  have hsR_mono : StrictMono sR := by
    intro a b hab
    have hab_val : a.1 < b.1 := hab
    dsimp [sR]
    split_ifs with ha0 hb0
    · omega
    · exact (hsR_int_in ⟨b.1 - 1, by omega⟩).1
    · omega
    · exact hsR_int_mono (show (⟨a.1 - 1, _⟩ : Fin (K - 1)) < ⟨b.1 - 1, _⟩ by
        rw [Fin.lt_def]; dsimp; omega)
  have hsR_root : ∀ k : Fin K, PR.eval (sR k) = 0 := by
    intro k
    dsimp [sR]
    split_ifs with hk0
    · exact hPR_m1
    · exact hsR_int_root _
  have hPR_factor : PR = C PR.leadingCoeff * ∏ i, (X - C (sR i)) := by
    have hmon_prod : (∏ i, (X - C (sR i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i, (X - C (sR i))).natDegree = K := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let diff := PR - C PR.leadingCoeff * ∏ i, (X - C (sR i))
    by_cases hd0 : diff = 0
    · linear_combination hd0
    · exfalso
      have hdiff_deg : diff.natDegree < K := by
        have hle : diff.natDegree ≤ K := by
          dsimp [diff]
          refine le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hPR_degK) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hprod_deg)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hPR_lc : PR.coeff K = PR.leadingCoeff := by rw [← hPR_degK, coeff_natDegree]
          have hprod_lc : (∏ i, (X - C (sR i))).coeff K = 1 := by
            have h1 := hmon_prod.leadingCoeff
            rw [leadingCoeff, hprod_deg] at h1
            exact h1
          have hcK : diff.coeff K = 0 := by
            dsimp [diff]
            rw [coeff_sub, coeff_C_mul, hPR_lc, hprod_lc, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hd0 (by rw [← coeff_natDegree, heq, hcK])
      let Spts : Finset ℝ := univ.image sR
      have hcard : Spts.card = K := by
        rw [card_image_of_injective univ hsR_mono.injective, card_univ, Fintype.card_fin]
      have hsub : Spts.val ⊆ diff.roots := by
        rw [Multiset.subset_iff]
        intro x hx
        rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
        apply (mem_roots hd0).mpr
        dsimp [diff]
        rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, hsR_root i,
          prod_eq_zero (mem_univ i) (by simp), mul_zero, sub_zero]
      have hle : Spts.card ≤ diff.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' diff
      omega
  have hPR_lc_ne : PR.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPR_ne
  have hR_orth : ∀ q : ℝ[X], q.natDegree ≤ K - 2 → polyDefInt (q * ∏ i, (X - C (sR i))) = 0 := by
    intro q hq
    have hmul : C PR.leadingCoeff * (q * ∏ i : Fin K, (X - C (sR i))) = q * PR := by
      conv_rhs => rw [hPR_factor]
      ring
    have hparts := polyDefInt_iterated_parts (K - 1) q RR
      (fun j hj => ⟨(hRR_van j hj).2, (hRR_van j hj).1⟩)
    have hdq0 : Polynomial.derivative^[K - 1] q = 0 := by
      have hdeg_drop : ∀ (l : ℕ) (p : ℝ[X]), p = 0 ∨ p.natDegree < l → Polynomial.derivative^[l] p = 0 := by
        intro l
        induction l with
        | zero =>
          intro p hp
          rcases hp with rfl | hlt
          · simp
          · omega
        | succ l ihl =>
          intro p hp
          rw [Function.iterate_succ_apply Polynomial.derivative l p]
          rcases hp with rfl | hlt
          · simp
          · by_cases hdeg0 : p.natDegree = 0
            · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
              rw [derivative_C]; exact ihl 0 (Or.inl rfl)
            · have h1 := natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
              exact ihl _ (Or.inr (by omega))
      exact hdeg_drop (K - 1) q (Or.inr (by omega))
    rw [hdq0, zero_mul] at hparts
    have hz0 : polyDefInt 0 = 0 := by
      simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    rw [hz0, mul_zero] at hparts
    have hscaled : PR.leadingCoeff * polyDefInt (q * ∏ i, (X - C (sR i))) = 0 := by
      rw [← polyDefInt_C_mul, hmul]; exact hparts
    exact (mul_eq_zero.mp hscaled).resolve_left hPR_lc_ne

  -- 3. Combine Gauss (`m = K - 1`) and Gauss–Radau (`m = K - 2`) via `p1_quasi_orthog_quadrature_exact`!
  let wG : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sG i) / 2
  let wR : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sR i) / 2
  obtain ⟨hexG, hsumG, hposG⟩ := p1_quasi_orthog_quadrature_exact hK (K - 1) sG hsG_mono.injective hG_orth
  obtain ⟨hexR, hsumR, hposR⟩ := p1_quasi_orthog_quadrature_exact hK (K - 2) sR hsR_mono.injective hR_orth
  have hsG_abs : ∀ i, |sG i| ≤ 1 := fun i => abs_le.mpr ⟨(hsG_in i).1.le, (hsG_in i).2.le⟩
  have hsR_abs : ∀ i, |sR i| ≤ 1 := by
    intro i
    dsimp [sR]
    split_ifs with hi0
    · norm_num
    · exact abs_le.mpr ⟨(hsR_int_in _).1.le, (hsR_int_in _).2.le⟩
  have hmom_match : ∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j := by
    intro j hj
    have hdeg_j : (X ^ j : ℝ[X]).natDegree ≤ K + (K - 2) := by rw [natDegree_X_pow]; omega
    have hdeg_jG : (X ^ j : ℝ[X]).natDegree ≤ K + (K - 1) := by rw [natDegree_X_pow]; omega
    have eG := hexG (X ^ j) hdeg_jG
    have eR := hexR (X ^ j) hdeg_j
    simp only [eval_pow, eval_X] at eG eR
    rw [eG, eR]
  -- 4. Prove `(2K - 1)`-st moment gap is strictly nonzero!
  have hmom_gap : ∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1) := by
    -- Gauss integrates `X^(2K - 1)` to `polyDefInt (X^(2K - 1)) / 2`!
    have eG := hexG (X ^ (2 * K - 1)) (by rw [natDegree_X_pow]; omega)
    simp only [eval_pow, eval_X] at eG
    -- Decompose `X^(2K - 1) = rR + ωR * qR` where `ωR = ∏ i, (X - C (sR i))` is monic of degree `K`!
    let ωR : ℝ[X] := ∏ i, (X - C (sR i))
    have hωR_mon : ωR.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hωR_deg : ωR.natDegree = K := by
      unfold ωR; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let qR := (X ^ (2 * K - 1) : ℝ[X]) /ₘ ωR
    let rR := (X ^ (2 * K - 1) : ℝ[X]) %ₘ ωR
    have hdecomp : rR + ωR * qR = X ^ (2 * K - 1) := modByMonic_add_div _ ωR
    have hrR_deg : rR.natDegree < K := by
      by_cases hr0 : rR = 0
      · rw [hr0, natDegree_zero]; omega
      · have hlt := degree_modByMonic_lt (X ^ (2 * K - 1)) hωR_mon
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hωR_mon.ne_zero, hωR_deg] at hlt
        exact_mod_cast hlt
    -- At `sR i`, `(X^(2K - 1)).eval (sR i) = rR.eval (sR i)`, so `∑ wR_i sR_i^(2K-1) = polyDefInt rR / 2`!
    have hevalR : ∀ i, (sR i) ^ (2 * K - 1) = rR.eval (sR i) := by
      intro i
      have h1 := congrArg (eval (sR i)) hdecomp
      have hω0 : ωR.eval (sR i) = 0 := by
        unfold ωR; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
      simp only [eval_add, eval_mul, eval_pow, eval_X, hω0, zero_mul, add_zero] at h1
      exact h1.symm
    have eR : ∑ i, wR i * sR i ^ (2 * K - 1) = polyDefInt rR / 2 := by
      simp_rw [hevalR]
      exact hexR rR (by omega)
    rw [eG, eR]
    intro heq
    have hint_eq : polyDefInt (X ^ (2 * K - 1)) = polyDefInt rR := by linarith
    have hprod_zero : polyDefInt (qR * ωR) = 0 := by
      have : polyDefInt (rR + ωR * qR) = polyDefInt (X ^ (2 * K - 1)) := congrArg polyDefInt hdecomp
      rw [polyDefInt_add, mul_comm ωR qR] at this
      linarith
    -- Now show `qR` is monic of degree `K - 1`, so `qR = X^(K - 1) + low` where `deg low ≤ K - 2`!
    have hqR_mon : qR.Monic := by
      have hwq_eq : ωR * qR = X ^ (2 * K - 1) - rR := by linear_combination hdecomp
      have hlt_deg : rR.natDegree < (X ^ (2 * K - 1) : ℝ[X]).natDegree := by
        rw [natDegree_X_pow]; exact lt_of_lt_of_le hrR_deg (by omega)
      have hsub_deg : (X ^ (2 * K - 1) - rR : ℝ[X]).natDegree = 2 * K - 1 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt_deg, natDegree_X_pow]
      have hlc : (ωR * qR).leadingCoeff = 1 := by
        rw [hwq_eq, leadingCoeff, hsub_deg, coeff_sub, coeff_X_pow, if_pos rfl,
            coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
      rw [leadingCoeff_mul, hωR_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hqR_deg : qR.natDegree = K - 1 := by
      have h1 : (ωR * qR).natDegree = 2 * K - 1 := by
        have hwq : ωR * qR = X ^ (2 * K - 1) - rR := by linear_combination hdecomp
        rw [hwq, natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow (2 * K - 1)
        · rw [natDegree_X_pow]; exact lt_of_lt_of_le hrR_deg (by omega)
      rw [natDegree_mul hωR_mon.ne_zero hqR_mon.ne_zero, hωR_deg] at h1
      omega
    let low : ℝ[X] := qR - X ^ (K - 1)
    have hlow_zero_or_deg : low = 0 ∨ low.natDegree ≤ K - 2 := by
      by_cases hl0 : low = 0
      · exact Or.inl hl0
      · right
        have hle : low.natDegree ≤ K - 1 := by
          dsimp [low]
          exact le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hqR_deg) (le_of_eq (natDegree_X_pow _)))
        rcases lt_or_eq_of_le hle with hlt | heq_d
        · omega
        · exfalso
          have hc : low.coeff (K - 1) = 0 := by
            dsimp [low]
            rw [coeff_sub, ← hqR_deg, coeff_natDegree, hqR_mon.leadingCoeff, hqR_deg,
              coeff_X_pow, if_pos rfl, sub_self]
          exact leadingCoeff_ne_zero.mpr hl0 (by rw [← coeff_natDegree, heq_d, hc])
    have hlow_orth : polyDefInt (low * ωR) = 0 := by
      rcases hlow_zero_or_deg with hl0 | hldeg
      · rw [hl0, zero_mul]; simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
      · exact hR_orth low hldeg
    have hlead_int0 : polyDefInt (X ^ (K - 1) * ωR) = 0 := by
      have hq_split : qR * ωR = low * ωR + X ^ (K - 1) * ωR := by dsimp [low]; ring
      rw [hq_split, polyDefInt_add, hlow_orth, zero_add] at hprod_zero
      exact hprod_zero
    -- Multiply by `PR.leadingCoeff ≠ 0` and integrate by parts `K - 1` times!
    have hPR_int0 : polyDefInt (X ^ (K - 1) * PR) = 0 := by
      have h1 : C PR.leadingCoeff * (X ^ (K - 1) * ωR) = X ^ (K - 1) * PR := by
        conv_rhs => rw [hPR_factor]
        change C PR.leadingCoeff * (X ^ (K - 1) * ωR) =
          X ^ (K - 1) * (C PR.leadingCoeff * ωR)
        ring
      rw [← h1, polyDefInt_C_mul, hlead_int0, mul_zero]
    have hparts := polyDefInt_iterated_parts (K - 1) (X ^ (K - 1)) RR
      (fun j hj => ⟨(hRR_van j hj).2, (hRR_van j hj).1⟩)
    -- `derivative^[K - 1] (X^(K - 1)) = C ((K - 1)!)`!
    have hderiv_pow : ∀ m : ℕ, Polynomial.derivative^[m] (X ^ m : ℝ[X]) = C (Nat.factorial m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply Polynomial.derivative m (X ^ (m + 1))]
        have hd : (X ^ (m + 1) : ℝ[X]).derivative = C ((m + 1 : ℕ) : ℝ) * X ^ m := by
          simpa using derivative_X_pow (R := ℝ) (m + 1)
        have hiter_C : ∀ (k : ℕ) (c : ℝ) (p : ℝ[X]),
            Polynomial.derivative^[k] (C c * p) = C c * (Polynomial.derivative^[k] p) := by
          intro k c
          induction k with
          | zero => simp
          | succ k ihk =>
            intro p
            rw [Function.iterate_succ_apply' Polynomial.derivative k, ihk, derivative_C_mul,
              ← Function.iterate_succ_apply' Polynomial.derivative k]
        rw [hd, hiter_C, ihm, ← C_mul, Nat.factorial_succ]
        push_cast; rfl
    rw [hderiv_pow (K - 1), polyDefInt_C_mul] at hparts
    have hRR_pos : 0 < polyDefInt RR := by
      apply polyDefInt_pos_of_pos_Ioo
      intro x hx
      dsimp [RR]
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
      have h1 : 0 < 1 - x := sub_pos.mpr hx.2
      have h2 : 0 < 1 + x := by linarith [hx.1]
      exact mul_pos (pow_pos h1 _) (pow_pos h2 _)
    have hfac_pos : 0 < (Nat.factorial (K - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (K - 1)
    have hsign_ne : (-1 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hprod_ne : (-1 : ℝ) ^ (K - 1) * ((Nat.factorial (K - 1) : ℝ) * polyDefInt RR) ≠ 0 :=
      mul_ne_zero hsign_ne (mul_ne_zero hfac_pos.ne' hRR_pos.ne')
    exact hprod_ne (hparts.symm.trans hPR_int0)
  exact ⟨sG, wG, sR, wR, hsG_mono, hsR_mono, hsR_0, hsG_in, hsG_abs, hsR_abs,
    hposG (by omega), hposR le_rfl, hsumG, hsumR, hmom_match, hmom_gap⟩

/-- **Proposition 7.1(ii) (Finiteness of level sets of rational weight functions).**
Complements `p1_largest_weight_not_constant` (`Paper1EveryKHalt.lean`): if `Q` is nonconstant
or more generally `P - C v * Q ≠ 0`, the level set `{x | Q(x) ≠ 0 ∧ P(x)/Q(x) = v}` is finite. -/
theorem p1_rational_level_set_finite (P Q : ℝ[X]) (v : ℝ) (hne : P - C v * Q ≠ 0) :
    {x : ℝ | Q.eval x ≠ 0 ∧ P.eval x / Q.eval x = v}.Finite := by
  have hsub : {x : ℝ | Q.eval x ≠ 0 ∧ P.eval x / Q.eval x = v} ⊆
      ((P - C v * Q).roots.toFinset : Set ℝ) := by
    intro x ⟨hxQ, hdiv⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_mul, eval_C]
    have hxP : P.eval x = v * Q.eval x := (div_eq_iff hxQ).mp hdiv
    linarith
  exact ((P - C v * Q).roots.toFinset.finite_toSet).subset hsub

/-- **Theorem 5.1(i) (`prop:passive(iii)` for the TRUE Gauss & Gauss–Radau pair for EVERY `K ≥ 2`).** -/
theorem p1_thm_passive_cost_gauss_radau_every_K (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧ (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        ∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ (Ev : Set (Fin T → ℝ)), MeasurableSet Ev →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real Ev ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Evᶜ ≤ 1 / 4 →
          1 ≤ 2 * (1 + s) ^ 2 *
            (κ * (2 * W * d ^ (2 * K - 1) * (1 / (1 - (c + d)) ^ (2 * K))) / (1 - s) ^ 2) ^ 2 * T := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, hwGp, hwRp, hwGs, hwRs, ?_⟩
  intro q rate q' rate' hr hr' hq hq' M T v hv Ev hEv herr1 herr0
  have hJ : (2 * K - 1) + 1 = 2 * K := by omega
  have hres := p1_thm_passive_cost_matched (2 * K - 1) a κ c d W s hκ hc hd hcd hW0 hs hs1
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← mul_sum, hwGs, mul_one]) (by rw [← mul_sum, hwRs, mul_one]) hsGb hsRb
    (fun j hj => by simp_rw [mul_assoc, ← mul_sum]; rw [hmom j hj]) M T v hv Ev hEv herr1 herr0
  rwa [hJ] at hres

/-- **Theorem 5.1(ii) (`thm:kcohort` active reset bound AND matching response gap for the TRUE
Gauss & Gauss–Radau pair for EVERY `K ≥ 2`, uniformly in horizon `T`).** -/
theorem p1_thm_kcohort_gauss_radau_every_K (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s : ℝ) (hκ : κ ≠ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d)
    (hcd : c + d < 1) (hW : 0 < W) (hs : |a| + |κ| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      0 < gK ∧ StrictMono sG ∧ StrictMono sR ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧ (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        (∀ T : ℕ, 2 * K + 1 ≤ T →
          κ ^ 2 * (W * gK) * d ^ (2 * K - 1) ≤
            Real.sqrt (∑ t ∈ range T, (actualCohortImpulse a κ q rate t -
              actualCohortImpulse a κ q' rate' t) ^ 2)) ∧
        (∀ (N T : ℕ) (variance : NNReal), variance ≠ 0 →
          ∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
            ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
              (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate))
                variance).real Ev ≤ α₀ →
              (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate'))
                variance).real Evᶜ ≤ β₀ →
              4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤
                N * (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2) := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap_ne⟩ :=
    p1_gauss_radau_general_K_exists K hK
  let gK : ℝ := |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|
  have hgK_pos : 0 < gK := abs_pos.mpr (sub_ne_zero.mpr hgap_ne)
  refine ⟨sG, wG, sR, wR, gK, hgK_pos, hsGm, hsRm, hwGp, hwRp, hwGs, hwRs, ?_⟩
  intro q rate q' rate' hr hr' hq hq'
  have hmomW : ∀ j < 2 * K - 1, ∑ i, (W * wG i) * sG i ^ j = ∑ i, (W * wR i) * sR i ^ j := by
    intro j hj
    simp_rw [mul_assoc, ← mul_sum]
    rw [hmom j hj]
  refine ⟨?_, ?_⟩
  · intro T hT
    have hlow := p1_kcohort_response_l2_lower_bound (2 * K - 1) T a κ c d q rate q' rate'
      (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq' hmomW hd (by omega)
    have hWgap : |∑ i, (W * wG i) * sG i ^ (2 * K - 1) - ∑ i, (W * wR i) * sR i ^ (2 * K - 1)| = W * gK := by
      simp_rw [mul_assoc, ← mul_sum]
      rw [← mul_sub, abs_mul, abs_of_pos hW]
    rwa [hWgap] at hlow
  · intro N T variance hv α₀ β₀ hab Ev hEv herr0 herr1
    let w : Fin K → ℝ := fun i => W * wG i
    let w' : Fin K → ℝ := fun i => W * wR i
    have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg hW.le (hwGp i).le
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i => mul_nonneg hW.le (hwRp i).le
    have hsum_le : ∑ i, w i ≤ W := by dsimp [w]; rw [← mul_sum, hwGs, mul_one]
    have hsum'_le : ∑ i, w' i ≤ W := by dsimp [w']; rw [← mul_sum, hwRs, mul_one]
    have hk : ∀ m, cohortKernel q rate m = mgKernel univ w sG c d m := fun m => by
      unfold cohortKernel mgKernel
      exact sum_congr rfl (fun i _ => by rw [hq i, hr i])
    have hk' : ∀ m, cohortKernel q' rate' m = mgKernel univ w' sR c d m := fun m => by
      unfold cohortKernel mgKernel
      exact sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
    let K1 := W / (1 - (c + d))
    have hK1 : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
      simp only [hk, mgKernel]
      exact p1_population_kernel_l1 w sG c d W hc hd hcd hw_nn hsum_le hsGb n
    have hK1' : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
      simp only [hk', mgKernel]
      exact p1_population_kernel_l1 w' sR c d W hc hd hcd hw'_nn hsum'_le hsRb n
    let E := 2 * W * d ^ (2 * K - 1) / (1 - (c + d)) ^ ((2 * K - 1) + 1)
    have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ E := fun n => by
      simp only [hk, hk']
      exact p1_kc_kernel_gap_l1 univ univ w sG w' sR c d W (2 * K - 1) hc hd hcd0 hcd
        (fun i _ => hw_nn i) (fun i _ => hw'_nn i) (fun i _ => hsGb i) (fun i _ => hsRb i)
        hsum_le hsum'_le (fun j hj => by simpa [mgMoment] using hmomW j hj) n
    have hH1 := p1_response_l1 a κ K1 s (cohortKernel q' rate') _ (p1_impulse_zero a κ q' rate')
      (p1_impulse_closed_loop_recursion a κ q' rate') hK1' hs hs1
    have hD := p1_response_diff_l1 a κ K1 s E (|κ| / (1 - s)) (cohortKernel q rate) (cohortKernel q' rate')
      _ _ (p1_impulse_zero a κ _ _) (p1_impulse_zero a κ _ _)
      (p1_impulse_closed_loop_recursion a κ _ _) (p1_impulse_closed_loop_recursion a κ _ _)
      hK1 hs hs1 hE hH1
    have h1s : 0 < 1 - s := by linarith
    have h1x : 0 < 1 - (c + d) := by linarith
    have hpow_eq : (2 * K - 1) + 1 = 2 * K := by omega
    have hDval : |κ| * E * (|κ| / (1 - s)) / (1 - s) =
        2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1) := by
      dsimp [E]
      rw [hpow_eq, ← sq_abs κ]
      field_simp [h1s.ne', h1x.ne']
    have hl2_le_l1 : ∑ t ∈ range T,
        (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 ≤
        (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2 := by
      refine (p1_sq_sum_le_sq_abs_sum _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) ?_ 2)
      rw [← hDval]
      exact hD T
    have htest := p1_test_error_kl_lower_bound_general _ _ hEv α₀ β₀ hab herr0 herr1
    rw [p1_repeated_record_kl N T _ _ variance hv] at htest
    have hvpos : 0 < (variance : ℝ) := by positivity
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
    rw [le_div_iff₀ (by positivity)] at hle
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left hl2_le_l1 hN]

/-- **Theorem 5.1 (Deterministic Whittle spectral KL integrand sandwich).**
For every spectral ratio `u ∈ [1/2, 3/2]`, `(u - 1)² / 3 ≤ u - 1 - log u ≤ (u - 1)²`. -/
theorem p1_whittle_kl_integrand_sandwich (u : ℝ) (hu_lo : 1 / 2 ≤ u) (hu_hi : u ≤ 3 / 2) :
    (u - 1) ^ 2 / 3 ≤ u - 1 - Real.log u ∧ u - 1 - Real.log u ≤ (u - 1) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  -- Upper bound: `g(u) = (u - 1)² - (u - 1 - log u)` has `g(1) = 0`, `g'(u) = (u - 1)(2u - 1)/u`
  have hup : u - 1 - Real.log u ≤ (u - 1) ^ 2 := by
    let g : ℝ → ℝ := fun x => (x - 1) ^ 2 - (x - 1 - Real.log x)
    have hg1 : g 1 = 0 := by simp [g]
    have hg_d : ∀ x : ℝ, 0 < x → HasDerivAt g (2 * (x - 1) - (1 - x⁻¹)) x := by
      intro x hx
      have h1 : HasDerivAt (fun z => (z - 1) ^ 2) (2 * (x - 1)) x :=
        (((hasDerivAt_id' x).sub_const 1).pow 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z => z - 1 - Real.log z) (1 - x⁻¹) x :=
        ((hasDerivAt_id' x).sub_const 1).fun_sub (Real.hasDerivAt_log hx.ne')
      exact h1.fun_sub h2
    rcases le_total 1 u with h1u | hu1
    · have hmono : MonotoneOn g (Set.Icc 1 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
        · exact fun x hx => (hg_d x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_d x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx1 : 1 ≤ x := (interior_subset hx).1
          have hxp : 0 < x := by linarith
          rw [(hg_d x hxp).deriv]
          have hfac : 2 * (x - 1) - (1 - x⁻¹) = (x - 1) * (2 * x - 1) / x := by
            field_simp [hxp.ne']
          rw [hfac]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hxp.le
      have := hmono ⟨le_rfl, h1u⟩ ⟨h1u, le_rfl⟩ h1u
      dsimp [g] at this; linarith [hg1]
    · have hanti : AntitoneOn g (Set.Icc u 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u 1)
        · exact fun x hx => (hg_d x (by linarith [hx.1, hu_lo])).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_d x (by linarith [(interior_subset hx).1, hu_lo])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxu : u ≤ x := (interior_subset hx).1
          have hx1 : x ≤ 1 := (interior_subset hx).2
          have hxp : 0 < x := by linarith
          rw [(hg_d x hxp).deriv]
          have hfac : 2 * (x - 1) - (1 - x⁻¹) = (x - 1) * (2 * x - 1) / x := by
            field_simp [hxp.ne']
          rw [hfac]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hxp.le
      have := hanti ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
      dsimp [g] at this; linarith [hg1]
  -- Lower bound: `f(u) = (u - 1 - log u) - (u - 1)² / 3` has `f(1) = 0`, `f'(u) = (u - 1)(3 - 2u)/(3u)`!
  refine ⟨?_, hup⟩
  let f : ℝ → ℝ := fun x => (x - 1 - Real.log x) - (x - 1) ^ 2 / 3
  have hf1 : f 1 = 0 := by simp [f]
  have hf_d : ∀ x : ℝ, 0 < x → HasDerivAt f ((1 - x⁻¹) - 2 * (x - 1) / 3) x := by
    intro x hx
    have h1 : HasDerivAt (fun z => z - 1 - Real.log z) (1 - x⁻¹) x :=
      ((hasDerivAt_id' x).sub_const 1).fun_sub (Real.hasDerivAt_log hx.ne')
    have h2 : HasDerivAt (fun z => (z - 1) ^ 2 / 3) (2 * (x - 1) / 3) x :=
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 3).congr_deriv (by ring)
    exact h1.fun_sub h2
  rcases le_total 1 u with h1u | hu1
  · have hmono : MonotoneOn f (Set.Icc 1 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
      · exact fun x hx => (hf_d x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_d x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 ≤ x := (interior_subset hx).1
        have hxu : x ≤ u := (interior_subset hx).2
        have hxp : 0 < x := by linarith
        rw [(hf_d x hxp).deriv]
        have hfac : (1 - x⁻¹) - 2 * (x - 1) / 3 = (x - 1) * (3 - 2 * x) / (3 * x) := by
          field_simp [hxp.ne']
        rw [hfac]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith [hu_hi])) (by positivity)
    have := hmono ⟨le_rfl, h1u⟩ ⟨h1u, le_rfl⟩ h1u
    dsimp [f] at this
    rw [Real.log_one] at this
    linarith
  · have hanti : AntitoneOn f (Set.Icc u 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u 1)
      · exact fun x hx => (hf_d x (by linarith [hx.1, hu_lo])).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_d x (by linarith [(interior_subset hx).1, hu_lo])).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxu : u ≤ x := (interior_subset hx).1
        have hx1 : x ≤ 1 := (interior_subset hx).2
        have hxp : 0 < x := by linarith
        rw [(hf_d x hxp).deriv]
        have hfac : (1 - x⁻¹) - 2 * (x - 1) / 3 = (x - 1) * (3 - 2 * x) / (3 * x) := by
          field_simp [hxp.ne']
        rw [hfac]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)
    have := hanti ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
    dsimp [f] at this
    rw [Real.log_one] at this
    linarith

/-! ## 3. Theorem 5.3: Minimax Exchange (Hahn–Banach), Gaussian Coverage & `ℓ²` Converse -/

/-- **Theorem 5.3(i)/(iv) (Strong Duality / Minimax Exchange via Hahn–Banach Separation).**
On any nonempty finite node set `r : Fin n → ℝ`, if `V_primal ≥ 0` bounds `F_g(w₁) - F_g(w₀)` over
all weight pairs `w₀, w₁` (`w_i ≥ 0`, `∑ w_i ≤ W̄`) satisfying `‖k(w₁) - k(w₀)‖_2 ≤ δ`, then for
every `ε > 0` there exists `c : Fin L → ℝ` such that
`δ √(∑ c_t²) + W̄ ((max_i (g(r_i) - p_c(r_i)))₊ + (max_i -(g(r_i) - p_c(r_i)))₊) < V_primal + ε`,
matching weak duality (`p1_question_weak_duality`) with equality in the infimum! -/
theorem p1_question_modulus_strong_duality_finite {n L : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (g : ℝ → ℝ) (W δ V_primal ε : ℝ)
    (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hVp : 0 ≤ V_primal) (hε : 0 < ε)
    (hprimal : ∀ w0 w1 : Fin n → ℝ, (∀ i, 0 ≤ w0 i) → (∀ i, 0 ≤ w1 i) →
      ∑ i, w0 i ≤ W → ∑ i, w1 i ≤ W →
      ∑ t : Fin L, (∑ i, w1 i * r i ^ t.1 - ∑ i, w0 i * r i ^ t.1) ^ 2 ≤ δ ^ 2 →
      ∑ i, w1 i * g (r i) - ∑ i, w0 i * g (r i) ≤ V_primal) :
    ∃ c : Fin L → ℝ, ∀ Hp Hm : ℝ,
      (∃ i, g (r i) - ∑ t : Fin L, c t * r i ^ t.1 = Hp) →
      (∀ i, g (r i) - ∑ t : Fin L, c t * r i ^ t.1 ≤ Hp) →
      (∃ i, g (r i) - ∑ t : Fin L, c t * r i ^ t.1 = Hm) →
      (∀ i, Hm ≤ g (r i) - ∑ t : Fin L, c t * r i ^ t.1) →
      δ * Real.sqrt (∑ t : Fin L, (c t) ^ 2) + W * max Hp 0 + W * max (-Hm) 0 < V_primal + ε := by
  let Δ : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i ∧ w i ≤ W) ∧ ∑ i, w i ≤ W}
  let B : Set (Fin L → ℝ) := {z | (∀ t, -δ ≤ z t ∧ z t ≤ δ) ∧ ∑ t : Fin L, (z t) ^ 2 ≤ δ ^ 2}
  have hΔ_conv : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ⟨by dsimp; nlinarith [(hx.1 i).1, (hy.1 i).1],
                      by dsimp; nlinarith [(hx.1 i).2, (hy.1 i).2, hab]⟩, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    nlinarith [hx.2, hy.2, hab]
  have hΔ_comp : IsCompact Δ := by
    have heq : Δ = (Set.pi Set.univ (fun _ : Fin n => Set.Icc 0 W)) ∩ {w | ∑ i, w i ≤ W} :=
      Set.ext fun w => ⟨fun ⟨h1, h2⟩ => ⟨fun i _ => h1 i, h2⟩, fun ⟨h1, h2⟩ => ⟨fun i => h1 i (Set.mem_univ i), h2⟩⟩
    rw [heq]
    refine (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right ?_
    exact isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun t => ⟨by dsimp; nlinarith [(hx.1 t).1, (hy.1 t).1, hab],
                      by dsimp; nlinarith [(hx.1 t).2, (hy.1 t).2, hab]⟩, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq_cvx : ∀ t : Fin L, (a * x t + b * y t) ^ 2 ≤ a * (x t) ^ 2 + b * (y t) ^ 2 := by
      intro t
      have hid : (a + b) * (a * (x t) ^ 2 + b * (y t) ^ 2) - (a * x t + b * y t) ^ 2 =
          a * b * (x t - y t) ^ 2 := by ring
      rw [hab, one_mul] at hid
      nlinarith [mul_nonneg ha hb, sq_nonneg (x t - y t)]
    calc ∑ t : Fin L, (a * x t + b * y t) ^ 2
        ≤ ∑ t : Fin L, (a * (x t) ^ 2 + b * (y t) ^ 2) := sum_le_sum (fun t _ => hsq_cvx t)
      _ = a * ∑ t, (x t) ^ 2 + b * ∑ t, (y t) ^ 2 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ a * δ ^ 2 + b * δ ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = δ ^ 2 := by linear_combination δ ^ 2 * hab
  have hB_comp : IsCompact B := by
    have heq : B = (Set.pi Set.univ (fun _ : Fin L => Set.Icc (-δ) δ)) ∩
        {z | ∑ t : Fin L, (z t) ^ 2 ≤ δ ^ 2} :=
      Set.ext fun z => ⟨fun ⟨h1, h2⟩ => ⟨fun t _ => h1 t, h2⟩, fun ⟨h1, h2⟩ => ⟨fun t => h1 t (Set.mem_univ t), h2⟩⟩
    rw [heq]
    refine (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right ?_
    exact isClosed_le (continuous_finset_sum _ (fun t _ => (continuous_apply t).pow 2)) continuous_const
  let φ : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin L → ℝ)) →ₗ[ℝ] ((Fin L → ℝ) × ℝ) :=
    { toFun := fun p => (fun t => ∑ i, p.2.1 i * r i ^ t.1 - ∑ i, p.1 i * r i ^ t.1 - p.2.2 t,
                         ∑ i, p.2.1 i * g (r i) - ∑ i, p.1 i * g (r i))
      map_add' := fun p q => by
        ext t
        · simp [sum_add_distrib, add_mul]; ring
        · simp [sum_add_distrib, add_mul]; ring
      map_smul' := fun c p => by
        dsimp
        ext t
        · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, mul_sub, mul_sum]
          exact congrArg₂ _ (congrArg₂ _
            (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)) rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_sub, mul_sum]
          exact congrArg₂ _
            (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring) }
  have hφ_cont : Continuous φ := by
    apply Continuous.prodMk
    · apply continuous_pi; intro t
      refine ((continuous_finset_sum _ fun i _ => ?_).sub (continuous_finset_sum _ fun i _ => ?_)).sub ?_
      · exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul continuous_const
      · exact ((continuous_apply i).comp continuous_fst).mul continuous_const
      · exact (continuous_apply t).comp (continuous_snd.comp continuous_snd)
    · refine (continuous_finset_sum _ fun i _ => ?_).sub (continuous_finset_sum _ fun i _ => ?_)
      · exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul continuous_const
      · exact ((continuous_apply i).comp continuous_fst).mul continuous_const
  let Dom := Δ ×ˢ (Δ ×ˢ B)
  let Scomp : Set ((Fin L → ℝ) × ℝ) := φ '' Dom
  have hS_conv : Convex ℝ Scomp := (hΔ_conv.prod (hΔ_conv.prod hB_conv)).linear_image φ
  have hS_closed : IsClosed Scomp :=
    ((hΔ_comp.prod (hΔ_comp.prod hB_comp)).image hφ_cont).isClosed
  have h0_mem_Δ : (0 : Fin n → ℝ) ∈ Δ := ⟨fun _ => ⟨by simp, by simp [hW]⟩, by simp [hW]⟩
  have h0_mem_B : (0 : Fin L → ℝ) ∈ B :=
    ⟨fun _ => ⟨by simp; linarith, by simp [hδ]⟩, by simp; exact sq_nonneg δ⟩
  have h0_mem_S : ((0 : Fin L → ℝ), (0 : ℝ)) ∈ Scomp :=
    ⟨(0, 0, 0), ⟨h0_mem_Δ, h0_mem_Δ, h0_mem_B⟩, by ext t <;> simp [φ]⟩
  have hx_not_mem : ((0 : Fin L → ℝ), V_primal + ε) ∉ Scomp := by
    rintro ⟨⟨w0, w1, z⟩, ⟨hw0, hw1, hz⟩, heq⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [φ] at h1 h2
    have hkeq : ∀ t : Fin L, ∑ i, w1 i * r i ^ t.1 - ∑ i, w0 i * r i ^ t.1 = z t := by
      intro t
      have ht := congrFun h1 t
      simp only [Pi.zero_apply] at ht
      linarith
    have hknorm : ∑ t : Fin L, (∑ i, w1 i * r i ^ t.1 - ∑ i, w0 i * r i ^ t.1) ^ 2 ≤ δ ^ 2 := by
      simp_rw [hkeq]; exact hz.2
    have hvp := hprimal w0 w1 (fun i => (hw0.1 i).1) (fun i => (hw1.1 i).1) hw0.2 hw1.2 hknorm
    linarith
  obtain ⟨f, u, hfu, hux⟩ := _root_.geometric_hahn_banach_closed_point hS_conv hS_closed hx_not_mem
  -- Extract linear functional coordinates `α_t = f(single t 1, 0)` and `β = f(0, 1)`:
  let β : ℝ := f (0, 1)
  let α : Fin L → ℝ := fun t => f (Pi.single t 1, 0)
  have hf_decomp : ∀ (v : Fin L → ℝ) (y : ℝ), f (v, y) = (∑ t : Fin L, α t * v t) + β * y := by
    intro v y
    have hv_sum : (v, y) = (∑ t : Fin L, v t • (Pi.single t (1 : ℝ), (0 : ℝ))) + y • ((0 : Fin L → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · rw [Prod.fst_add, Prod.fst_sum]
        ext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, Prod.fst_smul, Finset.sum_apply]
        rw [sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd (mem_univ s) h
      · rw [Prod.snd_add, Prod.snd_sum]; simp
    rw [hv_sum, map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    · refine sum_congr rfl (fun t _ => ?_)
      rw [map_smul, smul_eq_mul]; dsimp [α]; ring
    · dsimp [β]; ring
  have hβ_pos : 0 < β := by
    have h0lt : 0 < u := by
      have h := hfu (0, 0) h0_mem_S
      rw [hf_decomp] at h
      simpa using h
    have hfx : u < β * (V_primal + ε) := by simpa [hf_decomp] using hux
    have hVpε : 0 < V_primal + ε := by linarith
    nlinarith
  let c : Fin L → ℝ := fun t => -(α t / β)
  refine ⟨c, ?_⟩
  intro Hp Hm ⟨imax, himax⟩ hHp_ub ⟨imin, himin⟩ hHm_lb
  -- Pick `w1* ∈ Δ`, `w0* ∈ Δ`, and `z* ∈ B` achieving the three supremum pieces!
  let w1 : Fin n → ℝ := if 0 ≤ Hp then Pi.single imax W else 0
  let w0 : Fin n → ℝ := if 0 ≤ -Hm then Pi.single imin W else 0
  have hw1_mem : w1 ∈ Δ := by
    dsimp [w1]; split_ifs
    · refine ⟨fun i => ⟨by by_cases h : i = imax <;> simp [h, hW],
                        by by_cases h : i = imax <;> simp [h, hW]⟩, ?_⟩
      rw [sum_eq_single imax (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
    · exact h0_mem_Δ
  have hw0_mem : w0 ∈ Δ := by
    dsimp [w0]; split_ifs
    · refine ⟨fun i => ⟨by by_cases h : i = imin <;> simp [h, hW],
                        by by_cases h : i = imin <;> simp [h, hW]⟩, ?_⟩
      rw [sum_eq_single imin (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
    · exact h0_mem_Δ
  let cnorm := Real.sqrt (∑ t : Fin L, (c t) ^ 2)
  let z : Fin L → ℝ := if cnorm = 0 then 0 else fun t => δ * c t / cnorm
  have hz_mem : z ∈ B := by
    dsimp [z]; split_ifs with hcn0
    · exact h0_mem_B
    · have hcn_pos : 0 < cnorm := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hcn0)
      have hsq_sum : ∑ t : Fin L, (δ * c t / cnorm) ^ 2 = δ ^ 2 := by
        have h1 : ∑ t : Fin L, (δ * c t / cnorm) ^ 2 = (δ ^ 2 / cnorm ^ 2) * ∑ t, (c t) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
        rw [h1, Real.sq_sqrt (sum_nonneg fun t _ => sq_nonneg (c t))]
        have hc2_ne : ∑ t : Fin L, (c t) ^ 2 ≠ 0 := by
          intro hz; apply hcn0; dsimp [cnorm]; rw [hz, Real.sqrt_zero]
        field_simp [hc2_ne]
      refine ⟨fun t => ?_, le_of_eq hsq_sum⟩
      have hct_le : |δ * c t / cnorm| ≤ δ := by
        have hsq_t : (δ * c t / cnorm) ^ 2 ≤ δ ^ 2 := by
          rw [← hsq_sum]
          exact Finset.single_le_sum (fun s _ => sq_nonneg (δ * c s / cnorm)) (mem_univ t)
        rw [← sq_abs] at hsq_t
        nlinarith [abs_nonneg (δ * c t / cnorm)]
      exact abs_le.mp hct_le
  -- Evaluate `f(φ(w0, w1, z)) < u < f(0, V_primal + ε) = β (V_primal + ε)`!
  have hmem_S : φ (w0, w1, z) ∈ Scomp := ⟨(w0, w1, z), ⟨hw0_mem, hw1_mem, hz_mem⟩, rfl⟩
  have hsep : f (φ (w0, w1, z)) < β * (V_primal + ε) := by
    have h1 := hfu _ hmem_S
    have h2 : u < β * (V_primal + ε) := by simpa [hf_decomp] using hux
    exact lt_trans h1 h2
  rw [hf_decomp] at hsep
  -- Divide by `β > 0` and simplify each of the three pieces!
  have hdiv : (∑ t : Fin L, (α t / β) * (φ (w0, w1, z)).1 t) + (φ (w0, w1, z)).2 < V_primal + ε := by
    have hlhs : β * ((∑ t : Fin L, (α t / β) * (φ (w0, w1, z)).1 t) + (φ (w0, w1, z)).2) =
        (∑ t : Fin L, α t * (φ (w0, w1, z)).1 t) + β * (φ (w0, w1, z)).2 := by
      rw [mul_add, mul_sum]
      congr 1
      refine sum_congr rfl (fun t _ => ?_)
      field_simp [hβ_pos.ne']
    by_contra hge
    push_neg at hge
    have hle := mul_le_mul_of_nonneg_left hge hβ_pos.le
    linarith [hlhs, hsep]
  have hc_rew : ∀ t, α t / β = -c t := fun t => by dsimp [c]; ring
  simp_rw [hc_rew] at hdiv
  -- Algebraically rearrange `(∑ -c_t * (k_t(w1) - k_t(w0) - z_t)) + (F_g(w1) - F_g(w0))`!
  let hres : ℝ → ℝ := fun x => g x - ∑ t : Fin L, c t * x ^ t.1
  have halg : (∑ t : Fin L, -c t * (φ (w0, w1, z)).1 t) + (φ (w0, w1, z)).2 =
      (∑ t : Fin L, c t * z t) + (∑ i, w1 i * hres (r i)) + (∑ i, w0 i * (-hres (r i))) := by
    have h1 : ∀ t : Fin L, -c t * (φ (w0, w1, z)).1 t =
        c t * z t + (-c t) * (∑ i, w1 i * r i ^ t.1) + c t * (∑ i, w0 i * r i ^ t.1) := by
      intro t
      change -c t * ((∑ i, w1 i * r i ^ t.1) - (∑ i, w0 i * r i ^ t.1) - z t) = _
      ring
    simp_rw [h1, sum_add_distrib]
    have hw1_swap : ∑ t : Fin L, (-c t) * (∑ i, w1 i * r i ^ t.1) =
        -(∑ i, w1 i * ∑ t : Fin L, c t * r i ^ t.1) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      have hid1 : ∑ x : Fin L, (-c x) * (w1 i * r i ^ x.1) =
          -(∑ t : Fin L, w1 i * (c t * r i ^ t.1)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl (fun t _ => by ring)
      rw [hid1, ← Finset.mul_sum]
    have hw0_swap : ∑ t : Fin L, c t * (∑ i, w0 i * r i ^ t.1) =
        ∑ i, w0 i * ∑ t : Fin L, c t * r i ^ t.1 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      have hid0 : ∑ x : Fin L, c x * (w0 i * r i ^ x.1) =
          ∑ t : Fin L, w0 i * (c t * r i ^ t.1) :=
        sum_congr rfl (fun t _ => by ring)
      rw [hid0, ← Finset.mul_sum]
    have hr1 : ∑ i, w1 i * hres (r i) =
        (∑ i, w1 i * g (r i)) - (∑ i, w1 i * ∑ t : Fin L, c t * r i ^ t.1) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl (fun i _ => by dsimp [hres]; ring)
    have hr0 : ∑ i, w0 i * (-hres (r i)) =
        -(∑ i, w0 i * g (r i)) + (∑ i, w0 i * ∑ t : Fin L, c t * r i ^ t.1) := by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by dsimp [hres]; ring)
    have hsnd : (φ (w0, w1, z)).2 = ∑ i, w1 i * g (r i) - ∑ i, w0 i * g (r i) := rfl
    linarith [hw1_swap, hw0_swap, hr1, hr0, hsnd]
  have p1_val : ∑ t : Fin L, c t * z t = δ * cnorm := by
    dsimp [z]
    split_ifs with hcn0
    · rw [hcn0]; simp
    · have h1 : ∑ t : Fin L, c t * (δ * c t / cnorm) = δ / cnorm * ∑ t, (c t) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
      rw [h1]
      have hsq : ∑ t : Fin L, (c t) ^ 2 = cnorm ^ 2 :=
        (Real.sq_sqrt (sum_nonneg fun t _ => sq_nonneg _)).symm
      rw [hsq]
      field_simp [hcn0]
  have p2_val : ∑ i, w1 i * hres (r i) = W * max Hp 0 := by
    dsimp [w1]
    split_ifs with hHp0
    · rw [sum_eq_single imax (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp)]
      rw [Pi.single_eq_same, max_eq_left hHp0]
      dsimp [hres]; rw [himax]
    · push_neg at hHp0
      rw [max_eq_right hHp0.le]; simp
  have p3_val : ∑ i, w0 i * (-hres (r i)) = W * max (-Hm) 0 := by
    dsimp [w0]
    split_ifs with hHm0
    · rw [sum_eq_single imin (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp)]
      rw [Pi.single_eq_same, max_eq_left hHm0]
      dsimp [hres]; rw [himin]
    · push_neg at hHm0
      rw [max_eq_right hHm0.le]; simp
  linarith [hdiv, halg, p1_val, p2_val, p3_val]

/-- **Theorem 5.3(i) (Gaussian coverage and exact variance of the affine certificate).** -/
theorem p1_question_affine_gaussian_coverage {n L N : ℕ} (hN : 0 < N)
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (W : ℝ) (hW : ∑ i, w i ≤ W)
    (g : ℝ → ℝ) (c : Fin L → ℝ) (v : ℝ≥0)
    (Hp Hm : ℝ)
    (hHp : ∀ i, g (r i) - ∑ t : Fin L, c t * r i ^ t.1 ≤ Hp)
    (hHm : ∀ i, Hm ≤ g (r i) - ∑ t : Fin L, c t * r i ^ t.1) :
    let k : Fin L → ℝ := fun t => ∑ i, w i * r i ^ t.1
    let μ := Measure.pi (fun t : Fin L => Measure.pi (fun _ : Fin N => gaussianReal (k t) v))
    let Ybar : (Fin L → Fin N → ℝ) → Fin L → ℝ := fun x t => (∑ m : Fin N, x t m) / N
    let shift : ℝ := W * (max Hp 0 - max (-Hm) 0) / 2
    let Fhat : (Fin L → Fin N → ℝ) → ℝ := fun x => (∑ t : Fin L, c t * Ybar x t) + shift
    -- 1. Exact expectation of the unshifted affine tap estimator:
    (∫ x, (∑ t : Fin L, c t * Ybar x t) ∂μ = ∑ t : Fin L, c t * k t) ∧
    -- 2. Deterministic coverage event: whenever centered noise error is `≤ z √(v / N) ‖c‖_2`,
    --    shifted certificate `Fhat` lies within `(1/2) * ((2 z √(v / N)) ‖c‖_2 + W (Hp₊ + (-Hm)₊))` of `F_g(M)`!
    (∀ (z : ℝ) (x : Fin L → Fin N → ℝ),
      |(∑ t : Fin L, c t * Ybar x t) - (∑ t : Fin L, c t * k t)| ≤
        z * Real.sqrt ((v : ℝ) / N) * Real.sqrt (∑ t : Fin L, (c t) ^ 2) →
      |Fhat x - ∑ i, w i * g (r i)| ≤
        ((2 * z * Real.sqrt ((v : ℝ) / N)) * Real.sqrt (∑ t : Fin L, (c t) ^ 2) +
          W * (max Hp 0 + max (-Hm) 0)) / 2) := by
  intro k μ Ybar shift Fhat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · -- Expectation of `∑ c_t Ybar_t`:
    have hint_t : ∀ t : Fin L, Integrable (fun x : Fin L → Fin N → ℝ => c t * Ybar x t) μ := by
      intro t
      have hmp1 := measurePreserving_eval (fun s : Fin L => Measure.pi (fun _ : Fin N => gaussianReal (k s) v)) t
      have hint_m' : ∀ m : Fin N, Integrable (fun y : Fin N → ℝ => y m)
          (Measure.pi (fun _ : Fin N => gaussianReal (k t) v)) := fun m =>
        (measurePreserving_eval (fun _ : Fin N => gaussianReal (k t) v) m).integrable_comp_of_integrable
          ((memLp_id_gaussianReal 2).integrable one_le_two)
      have hint_N : Integrable (fun y : Fin N → ℝ => c t * ((∑ m : Fin N, y m) / N))
          (Measure.pi (fun _ : Fin N => gaussianReal (k t) v)) := by
        refine Integrable.const_mul (Integrable.div_const ?_ _) _
        exact integrable_finsetSum univ (fun m _ => hint_m' m)
      exact hmp1.integrable_comp_of_integrable hint_N
    rw [integral_finsetSum univ (fun t _ => hint_t t)]
    refine sum_congr rfl (fun t _ => ?_)
    have hmp1 := measurePreserving_eval (fun s : Fin L => Measure.pi (fun _ : Fin N => gaussianReal (k s) v)) t
    have hint_m' : ∀ m : Fin N, Integrable (fun y : Fin N → ℝ => y m)
        (Measure.pi (fun _ : Fin N => gaussianReal (k t) v)) := fun m =>
      (measurePreserving_eval (fun _ : Fin N => gaussianReal (k t) v) m).integrable_comp_of_integrable
        ((memLp_id_gaussianReal 2).integrable one_le_two)
    have heval : ∫ x, c t * Ybar x t ∂μ =
        ∫ y, c t * ((∑ m : Fin N, y m) / N) ∂(Measure.pi (fun _ : Fin N => gaussianReal (k t) v)) := by
      have h := integral_map (μ := μ) (φ := Function.eval t)
        (f := fun y : Fin N → ℝ => c t * ((∑ m : Fin N, y m) / N))
        (measurable_pi_apply t).aemeasurable (by fun_prop)
      rw [hmp1.map_eq] at h
      exact h.symm
    rw [heval, integral_const_mul, integral_div,
      integral_finsetSum univ (fun m _ => hint_m' m)]
    have hm_int : ∀ m : Fin N, ∫ y, y m ∂(Measure.pi (fun _ : Fin N => gaussianReal (k t) v)) = k t := by
      intro m
      have hm := measurePreserving_eval (fun _ : Fin N => gaussianReal (k t) v) m
      have h := integral_map (μ := Measure.pi (fun _ : Fin N => gaussianReal (k t) v))
        (φ := Function.eval m) (f := fun u : ℝ => u)
        (measurable_pi_apply m).aemeasurable measurable_id.aestronglyMeasurable
      rw [hm.map_eq, integral_id_gaussianReal] at h
      exact h.symm
    simp [hm_int, hNpos.ne']
  · intro z x hnoise
    -- Bias `B = ∑_i w_i (g(r_i) - p_c(r_i)) ∈ [-W (-Hm)₊, W Hp₊]`!
    set bias := ∑ i, w i * g (r i) - ∑ t : Fin L, c t * k t
    have htap : ∑ t : Fin L, c t * k t = ∑ i, w i * (∑ t : Fin L, c t * r i ^ t.1) := by
      dsimp [k]; simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      have hid : ∑ t : Fin L, c t * (w i * r i ^ t.1) = ∑ t : Fin L, w i * (c t * r i ^ t.1) :=
        sum_congr rfl (fun t _ => by ring)
      rw [hid, ← Finset.mul_sum]
    have hbias_eq : bias = ∑ i, w i * (g (r i) - ∑ t : Fin L, c t * r i ^ t.1) := by
      dsimp [bias]; rw [htap, ← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    have hbias_hi : bias ≤ W * max Hp 0 := by
      rw [hbias_eq]
      exact p1_weighted_upper w r hw W hW (fun y => g y - ∑ t : Fin L, c t * y ^ t.1) Hp hHp
    have hbias_lo : -(W * max (-Hm) 0) ≤ bias := by
      have := p1_weighted_upper w r hw W hW (fun y => -(g y - ∑ t : Fin L, c t * y ^ t.1)) (-Hm)
        (fun i => by linarith [hHm i])
      have hneg : ∑ i, w i * -(g (r i) - ∑ t : Fin L, c t * r i ^ t.1) = -bias := by
        rw [hbias_eq, ← sum_neg_distrib]; exact sum_congr rfl (fun i _ => by ring)
      linarith
    have hbias_shifted : |shift - bias| ≤ W * (max Hp 0 + max (-Hm) 0) / 2 := by
      dsimp [shift]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdecomp : Fhat x - ∑ i, w i * g (r i) =
        ((∑ t : Fin L, c t * Ybar x t) - ∑ t : Fin L, c t * k t) + (shift - bias) := by
      dsimp [Fhat, bias]; ring
    rw [hdecomp]
    calc |((∑ t : Fin L, c t * Ybar x t) - ∑ t : Fin L, c t * k t) + (shift - bias)|
        ≤ |(∑ t : Fin L, c t * Ybar x t) - ∑ t : Fin L, c t * k t| + |shift - bias| := abs_add_le _ _
      _ ≤ z * Real.sqrt ((v : ℝ) / N) * Real.sqrt (∑ t : Fin L, (c t) ^ 2) +
            W * (max Hp 0 + max (-Hm) 0) / 2 := add_le_add hnoise hbias_shifted
      _ = ((2 * z * Real.sqrt ((v : ℝ) / N)) * Real.sqrt (∑ t : Fin L, (c t) ^ 2) +
            W * (max Hp 0 + max (-Hm) 0)) / 2 := by ring

/-- **Theorem 5.3(ii) Converse (`prop:parametric` converse via Tychonoff compactness in `ℓ²`).**
Suppose `0 ≤ r̄ < 1` and for every `n : ℕ` (`n ≥ 1`), there exist `L_n` and `c_n : ℕ → ℝ`
supported on `t < L_n` with `∑_{t < M} (c_n t)² ≤ B²` (`B ≥ 0`) and
`sup_{x ∈ [0, r̄]} |g(x) - ∑_{t < L_n} c_n t * x^t| ≤ C₀ / (n + 1)`.
Then there exists `a : ℕ → ℝ` with `∀ M, ∑_{t < M} (a t)² ≤ B²` and
`∀ x ∈ [0, r̄], HasSum (fun t => a t * x ^ t) (g x)`. -/
theorem p1_parametric_converse_l2 (rbar B C0 : ℝ) (hrb0 : 0 ≤ rbar) (hrb1 : rbar < 1)
    (hB : 0 ≤ B) (hC0 : 0 ≤ C0) (g : ℝ → ℝ)
    (Ln : ℕ → ℕ) (cn : ℕ → ℕ → ℝ)
    (hsupp : ∀ n t, Ln n ≤ t → cn n t = 0)
    (hl2 : ∀ n M, ∑ t ∈ range M, (cn n t) ^ 2 ≤ B ^ 2)
    (hunif : ∀ n x, 0 ≤ x → x ≤ rbar → |g x - ∑ t ∈ range (Ln n), cn n t * x ^ t| ≤ C0 / (n + 1 : ℝ)) :
    ∃ a : ℕ → ℝ, (∀ M, ∑ t ∈ range M, (a t) ^ 2 ≤ B ^ 2) ∧
      (∀ x, 0 ≤ x → x ≤ rbar → HasSum (fun t => a t * x ^ t) (g x)) := by
  let Kbox : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Set.Icc (-B) B)
  have hK_comp : IsCompact Kbox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcn_mem : ∀ n, cn n ∈ Kbox := by
    intro n t _
    have hsq : (cn n t) ^ 2 ≤ B ^ 2 := by
      have h1 : (cn n t) ^ 2 ≤ ∑ s ∈ range (t + 1), (cn n s) ^ 2 :=
        single_le_sum (fun s _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self t))
      exact le_trans h1 (hl2 n (t + 1))
    rw [← sq_abs (cn n t)] at hsq
    have habs : |cn n t| ≤ B := by nlinarith [abs_nonneg (cn n t)]
    exact abs_le.mp habs
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hcn_mem
  have hcoord : ∀ t, Tendsto (fun k => cn (φ k) t) atTop (𝓝 (a t)) :=
    fun t => (continuous_apply t).tendsto a |>.comp hφ_tend
  -- 1. Partial `ℓ²` norm bound `∑_{t < M} (a t)² ≤ B²`:
  have ha_l2 : ∀ M, ∑ t ∈ range M, (a t) ^ 2 ≤ B ^ 2 := by
    intro M
    have htend_sum : Tendsto (fun k => ∑ t ∈ range M, (cn (φ k) t) ^ 2) atTop
        (𝓝 (∑ t ∈ range M, (a t) ^ 2)) :=
      tendsto_finset_sum _ (fun t _ => (hcoord t).pow 2)
    exact le_of_tendsto htend_sum (Eventually.of_forall (fun k => hl2 (φ k) M))
  refine ⟨a, ha_l2, ?_⟩
  -- 2. For every `x ∈ [0, rbar]` and every `M : ℕ`, `|g x - ∑_{t < M} a t * x^t| ≤ B * x^M / √(1 - x²)`!
  intro x hx0 hx_rb
  have hx1 : x < 1 := lt_of_le_of_lt hx_rb hrb1
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have htail_bound : ∀ M : ℕ, |g x - ∑ t ∈ range M, a t * x ^ t| ≤ B * x ^ M / Real.sqrt (1 - x ^ 2) := by
    intro M
    -- Take limit `k → ∞` of `|g x - ∑_{t < M} cn (φ k) t * x^t|`!
    have hk_bound : ∀ k : ℕ, |g x - ∑ t ∈ range M, cn (φ k) t * x ^ t| ≤
        C0 / (φ k + 1 : ℝ) + B * x ^ M / Real.sqrt (1 - x ^ 2) := by
      intro k
      let Ntot := max M (Ln (φ k))
      have hLn_eq : ∑ t ∈ range (Ln (φ k)), cn (φ k) t * x ^ t =
          ∑ t ∈ range Ntot, cn (φ k) t * x ^ t := by
        have hle : Ln (φ k) ≤ Ntot := le_max_right _ _
        rw [← sum_range_add_sum_Ico _ hle]
        have hzero : ∑ t ∈ Ico (Ln (φ k)) Ntot, cn (φ k) t * x ^ t = 0 :=
          sum_eq_zero (fun t ht => by rw [hsupp (φ k) t (mem_Ico.mp ht).1, zero_mul])
        rw [hzero, add_zero]
      have hsplit : ∑ t ∈ range Ntot, cn (φ k) t * x ^ t - ∑ t ∈ range M, cn (φ k) t * x ^ t =
          ∑ t ∈ Ico M Ntot, cn (φ k) t * x ^ t := by
        rw [← sum_range_add_sum_Ico _ (le_max_left M (Ln (φ k)))]; ring
      have hcs_tail : |∑ t ∈ Ico M Ntot, cn (φ k) t * x ^ t| ≤ B * x ^ M / Real.sqrt (1 - x ^ 2) := by
        have h1 : |∑ t ∈ Ico M Ntot, cn (φ k) t * x ^ t| ≤ ∑ t ∈ Ico M Ntot, |cn (φ k) t| * x ^ t := by
          refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl fun t _ => ?_))
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 t)]
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Ico M Ntot) (fun t => |cn (φ k) t|) (fun t => x ^ t)
        have h2 : ∑ t ∈ Ico M Ntot, |cn (φ k) t| ^ 2 ≤ B ^ 2 := by
          calc ∑ t ∈ Ico M Ntot, |cn (φ k) t| ^ 2 = ∑ t ∈ Ico M Ntot, (cn (φ k) t) ^ 2 := by simp [sq_abs]
            _ ≤ ∑ t ∈ range Ntot, (cn (φ k) t) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg (fun t ht => mem_range.mpr (mem_Ico.mp ht).2)
                  (fun _ _ _ => sq_nonneg _)
            _ ≤ B ^ 2 := hl2 (φ k) Ntot
        have h3 : ∑ t ∈ Ico M Ntot, (x ^ t) ^ 2 ≤ (x ^ M) ^ 2 / (1 - x ^ 2) := by
          rw [sum_Ico_eq_sum_range]
          have he : ∑ u ∈ range (Ntot - M), (x ^ (M + u)) ^ 2 = ∑ u ∈ range (Ntot - M), (x ^ M * x ^ u) ^ 2 :=
            sum_congr rfl (fun u _ => by rw [pow_add])
          rw [he]
          exact p1_geometric_energy (x ^ M) x hx0 hx1 (Ntot - M)
        calc |∑ t ∈ Ico M Ntot, cn (φ k) t * x ^ t|
            ≤ Real.sqrt (∑ t ∈ Ico M Ntot, |cn (φ k) t| ^ 2) * Real.sqrt (∑ t ∈ Ico M Ntot, (x ^ t) ^ 2) :=
              le_trans h1 hcs
          _ ≤ Real.sqrt (B ^ 2) * Real.sqrt ((x ^ M) ^ 2 / (1 - x ^ 2)) :=
              mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = B * x ^ M / Real.sqrt (1 - x ^ 2) := by
              rw [Real.sqrt_sq hB, Real.sqrt_div' _ h1mx2.le, Real.sqrt_sq (pow_nonneg hx0 M)]
              ring
      have hun := hunif (φ k) x hx0 hx_rb
      rw [hLn_eq] at hun
      have htri : g x - ∑ t ∈ range M, cn (φ k) t * x ^ t =
          (g x - ∑ t ∈ range Ntot, cn (φ k) t * x ^ t) +
            (∑ t ∈ range Ntot, cn (φ k) t * x ^ t - ∑ t ∈ range M, cn (φ k) t * x ^ t) := by ring
      rw [htri, hsplit]
      exact le_trans (abs_add_le _ _) (add_le_add hun hcs_tail)
    have htend_lhs : Tendsto (fun k => |g x - ∑ t ∈ range M, cn (φ k) t * x ^ t|) atTop
        (𝓝 |g x - ∑ t ∈ range M, a t * x ^ t|) := by
      refine Continuous.tendsto continuous_abs _ |>.comp ?_
      exact tendsto_const_nhds.sub (tendsto_finset_sum _ (fun t _ => (hcoord t).mul_const (x ^ t)))
    have htend_rhs : Tendsto (fun k => C0 / (φ k + 1 : ℝ) + B * x ^ M / Real.sqrt (1 - x ^ 2)) atTop
        (𝓝 (0 + B * x ^ M / Real.sqrt (1 - x ^ 2))) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      have hφ_atTop : Tendsto (fun k => (φ k : ℝ) + 1) atTop atTop := by
        refine Tendsto.atTop_add ?_ tendsto_const_nhds
        exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      exact tendsto_const_nhds.div_atTop hφ_atTop
    have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hk_bound)
    simpa using hlim
  -- Since `x^M → 0` as `M → ∞` (`0 ≤ x < 1`), partial sums converge to `g x`!
  have hnorm_bdd : ∀ M : ℕ, ∑ t ∈ range M, ‖a t * x ^ t‖ ≤ B / Real.sqrt (1 - x ^ 2) := by
    intro M
    have he : ∑ t ∈ range M, ‖a t * x ^ t‖ = ∑ t ∈ range M, |a t| * x ^ t := by
      refine sum_congr rfl (fun t _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 t)]
    rw [he]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range M) (fun t => |a t|) (fun t => x ^ t)
    have h1 : ∑ t ∈ range M, |a t| ^ 2 ≤ B ^ 2 := by simpa [sq_abs] using ha_l2 M
    have h2 : ∑ t ∈ range M, (x ^ t) ^ 2 ≤ 1 ^ 2 / (1 - x ^ 2) := by
      simpa using p1_geometric_energy 1 x hx0 hx1 M
    calc ∑ t ∈ range M, |a t| * x ^ t
        ≤ Real.sqrt (B ^ 2) * Real.sqrt (1 ^ 2 / (1 - x ^ 2)) :=
          le_trans hcs (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = B / Real.sqrt (1 - x ^ 2) := by
          rw [Real.sqrt_sq hB, one_pow, Real.sqrt_div' _ h1mx2.le, Real.sqrt_one]; ring
  have hsumm_norm : Summable (fun t => ‖a t * x ^ t‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hnorm_bdd
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
  have htend_diff : Tendsto (fun M => g x - ∑ t ∈ range M, a t * x ^ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => by simpa [Real.norm_eq_abs] using htail_bound M) ?_
    have hx_zero : Tendsto (fun M : ℕ => x ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
    simpa using (hx_zero.const_mul B).div_const (Real.sqrt (1 - x ^ 2))
  have htend_sum : Tendsto (fun M => g x - (g x - ∑ t ∈ range M, a t * x ^ t)) atTop (𝓝 (g x - 0)) :=
    tendsto_const_nhds.sub htend_diff
  simpa using htend_sum

/-! ## 4. Proposition 7.2 (`thm:instruments`): Scheduled Revisions & Exit/Cap Kink Lower Bounds -/

/-- **Proposition 7.2(ii) (Scheduled revision decomposition).**
Under revision horizon `h ≥ 1`, zero linear tax `τ = 0`, and quadratic adjustment charge `ν > 0`,
desk attenuation `(1 - q¹(r)/q⁰(r)) / (1 - r)` decomposes identically into `(1 - A_h)/(1 - r)`
(which vanishes iff `ρ = 1`) plus `A_h * (ν D_h / (h b V + ν D_h)) / (1 - r)`. -/
theorem p1_instrument_scheduled_revision_decomp (beta b V nu Dh Ah h r : ℝ)
    (hbeta : 0 < beta) (hb : 0 < b) (hV : 0 < V) (hnu : 0 ≤ nu) (hDh : 0 ≤ Dh)
    (hh : 0 < h) (hr1 : r < 1) :
    let q0 := beta * V / (b * V)
    let q1 := beta * Ah * V / (b * V + nu * Dh / h)
    let g := (1 - q1 / q0) / (1 - r)
    g = (1 - Ah) / (1 - r) + Ah * (nu * Dh / (h * b * V + nu * Dh)) / (1 - r) ∧
    (Ah = 1 → (1 - Ah) / (1 - r) = 0) := by
  intro q0 q1 g
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hbV : b * V ≠ 0 := (mul_pos hb hV).ne'
  have hq0_ne : q0 ≠ 0 := div_ne_zero (mul_pos hbeta hV).ne' hbV
  have hden1 : b * V + nu * Dh / h ≠ 0 := by
    have : 0 ≤ nu * Dh / h := div_nonneg (mul_nonneg hnu hDh) hh.le
    have hbVp : 0 < b * V := mul_pos hb hV
    linarith
  have hden2 : h * b * V + nu * Dh ≠ 0 := by
    have : 0 < h * b * V := mul_pos (mul_pos hh hb) hV
    have : 0 ≤ nu * Dh := mul_nonneg hnu hDh
    linarith
  refine ⟨?_, fun hAh => by rw [hAh]; simp⟩
  dsimp [g, q0, q1]
  field_simp [h1mr, hbV, hq0_ne, hden1, hden2, hh.ne']
  ring

/-- **Proposition 7.2(iii)–(iv) (Exit & Turnover-Cap Kink `(Δη)^{-(4K-2)}` Lower Bound).**
For any `K ≥ 2`, let `sG, wG, sR, wR` be the `K`-point Gauss and Gauss–Radau pair centered at
`r_c = c` with spread `Δη = d`, where `sR_0 = -1 < sG_0` (`sG` lives strictly inside `(-1, 1)`).
Consider any kinked incidence function `g(r) = g_base(r) + slope_kink * max(0, r_kink - r)` whose
kink threshold `r_kink = c + d * s_kink` lies strictly between `sR_0 = -1` and `sG_0` (modeling a
transversal proportional-tax exit threshold `(iii)` or binding per-desk turnover cap `(iv)` where
only the lowest-rate Radau cohort crosses the kink while all Gauss cohorts stay on the smooth branch!).
Whenever `g_base` is a polynomial of degree `≤ 2K - 2` (or smooth with `O(d^{2K-1})` Taylor
remainder), the post-policy budget reductions `κ F_g(M)` of the two economies differ by exact
order `κ W |slope_kink| wR_0 (s_kink + 1) d = Θ(Δη)`, yet separating them from `N` Gaussian reset
records with error `≤ 1/4` requires `N ≥ c_* σ² (Δη)^{-(4K-2)}`! -/
theorem p1_instrument_exit_and_cap_kink_lower_bound (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s slope_kink : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 < d)
    (hcd : c + d < 1) (hW : 0 < W) (hslope : slope_kink ≠ 0)
    (hs : |a| + |κ| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (Pbase : ℝ[X]) (hPdeg : Pbase.natDegree ≤ 2 * K - 2) :
    ∃ (sG wG sR wR : Fin K → ℝ) (r_kink c_gap : ℝ),
      0 < c_gap ∧ c - d < r_kink ∧ r_kink < c + d * sG ⟨0, by omega⟩ ∧
      (∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g : ℝ → ℝ := fun r => Pbase.eval r + slope_kink * max 0 (r_kink - r)
        -- 1. Order-`Δη` kink separation in budget reduction `κ F_g(M)`:
        |κ * ∑ i, (W * wR i) * g (c + d * sR i) - κ * ∑ i, (W * wG i) * g (c + d * sG i)| =
          c_gap * d ∧
        -- 2. `(Δη)^{-(4K-2)}` sample-complexity lower bound across all horizons `T`:
        (∀ (N T : ℕ) (variance : NNReal), variance ≠ 0 →
          ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
            (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate))
              variance).real Ev ≤ 1 / 4 →
            (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate'))
              variance).real Evᶜ ≤ 1 / 4 →
            (variance : ℝ) ≤
              N * (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2)) := by
  have hcd0 : 0 < c + d := by linarith
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, hsG_in, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  let s_kink : ℝ := (-1 + min (sG i0) (sR i1)) / 2
  let r_kink : ℝ := c + d * s_kink
  let c_gap : ℝ := κ * W * |slope_kink| * wR i0 * (s_kink + 1)
  have hsG0 : -1 < sG i0 := (hsG_in i0).1
  have hsR1 : -1 < sR i1 := by
    have hlt : i0 < i1 := by simp [Fin.lt_def, i0, i1]
    have h := hsRm hlt
    rwa [hsR0] at h
  have hsk_lo : -1 < s_kink := by
    have : -1 < min (sG i0) (sR i1) := lt_min hsG0 hsR1
    dsimp [s_kink]; linarith
  have hsk_hiG : s_kink < sG i0 := by
    have : min (sG i0) (sR i1) ≤ sG i0 := min_le_left _ _
    dsimp [s_kink]; linarith
  have hsk_hiR : s_kink < sR i1 := by
    have : min (sG i0) (sR i1) ≤ sR i1 := min_le_right _ _
    dsimp [s_kink]; linarith
  have hc_gap_pos : 0 < c_gap := by
    dsimp [c_gap]
    have h1 : 0 < s_kink + 1 := by linarith
    have h2 : 0 < |slope_kink| := abs_pos.mpr hslope
    positivity [hwRp i0]
  have hrk_lo : c - d < r_kink := by dsimp [r_kink]; nlinarith
  have hrk_hi : r_kink < c + d * sG i0 := by dsimp [r_kink]; nlinarith
  refine ⟨sG, wG, sR, wR, r_kink, c_gap, hc_gap_pos, hrk_lo, hrk_hi, ?_⟩
  intro q rate q' rate' hr hr' hq hq'
  dsimp only
  refine ⟨?_, ?_⟩
  · -- 1. Exact order-`Δη` kink separation from `Pbase` moment cancellation + lone Radau endpoint:
    let Q : ℝ[X] := Pbase.comp (C c + C d * X)
    have hlin_deg : (C c + C d * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hQdeg : Q.natDegree ≤ 2 * K - 2 := by
      calc Q.natDegree ≤ Pbase.natDegree * (C c + C d * X).natDegree := natDegree_comp_le
        _ ≤ Pbase.natDegree * 1 := Nat.mul_le_mul_left _ hlin_deg
        _ ≤ 2 * K - 2 := by simpa using hPdeg
    have hQlt : Q.natDegree < 2 * K - 1 := by omega
    have hpoly_eq :
        ∑ i, (W * wR i) * Pbase.eval (c + d * sR i) =
        ∑ i, (W * wG i) * Pbase.eval (c + d * sG i) := by
      have hQ_eval : ∀ x : ℝ, Pbase.eval (c + d * x) = Q.eval x := fun x => by
        simp [Q, eval_comp]
      simp_rw [hQ_eval, eval_eq_sum_range' hQlt, mul_sum]
      rw [sum_comm, sum_comm (s := univ)]
      refine sum_congr rfl (fun j hj => ?_)
      have hj' : j < 2 * K - 1 := mem_range.mp hj
      have hL : ∑ i : Fin K, W * wR i * (Q.coeff j * sR i ^ j) =
          W * Q.coeff j * ∑ i : Fin K, wR i * sR i ^ j := by
        rw [mul_sum]; refine sum_congr rfl (fun i _ => by ring)
      have hR : ∑ i : Fin K, W * wG i * (Q.coeff j * sG i ^ j) =
          W * Q.coeff j * ∑ i : Fin K, wG i * sG i ^ j := by
        rw [mul_sum]; refine sum_congr rfl (fun i _ => by ring)
      rw [hL, hR, hmom j hj']
    have hmaxG : ∀ i : Fin K, max 0 (r_kink - (c + d * sG i)) = 0 := fun i => by
      have hi : i0 ≤ i := Fin.le_def.mpr (Nat.zero_le i.1)
      have hsg : sG i0 ≤ sG i := hsGm.monotone hi
      have hneg : r_kink - (c + d * sG i) ≤ 0 := by
        dsimp [r_kink]; nlinarith [hd.le, hsk_hiG]
      exact max_eq_left hneg
    have hmaxR_ne : ∀ i : Fin K, i ≠ i0 → max 0 (r_kink - (c + d * sR i)) = 0 := fun i hi => by
      have hi1 : i1 ≤ i := by
        rw [Fin.le_def]; dsimp [i1]
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        omega
      have hsr : sR i1 ≤ sR i := hsRm.monotone hi1
      have hneg : r_kink - (c + d * sR i) ≤ 0 := by
        dsimp [r_kink]; nlinarith [hd.le, hsk_hiR]
      exact max_eq_left hneg
    have hmaxR0 : max 0 (r_kink - (c + d * sR i0)) = d * (s_kink + 1) := by
      have hpos : 0 ≤ d * (s_kink + 1) := by nlinarith [hd.le, hsk_lo]
      have heq : r_kink - (c + d * sR i0) = d * (s_kink + 1) := by
        dsimp [r_kink]; rw [hsR0]; ring
      rw [heq]; exact max_eq_right hpos
    have hkinkG : ∑ i : Fin K, (W * wG i) * (slope_kink * max 0 (r_kink - (c + d * sG i))) = 0 := by
      refine sum_eq_zero (fun i _ => by rw [hmaxG i, mul_zero, mul_zero])
    have hkinkR : ∑ i : Fin K, (W * wR i) * (slope_kink * max 0 (r_kink - (c + d * sR i))) =
        (W * wR i0) * slope_kink * (s_kink + 1) * d := by
      rw [sum_eq_single i0 (fun i _ hi => by rw [hmaxR_ne i hi, mul_zero, mul_zero])
        (fun h => absurd (mem_univ i0) h), hmaxR0]
      ring
    have hexpandR : ∑ i : Fin K, (W * wR i) * (Pbase.eval (c + d * sR i) + slope_kink * max 0 (r_kink - (c + d * sR i))) =
        ∑ i, (W * wR i) * Pbase.eval (c + d * sR i) +
        ∑ i, (W * wR i) * (slope_kink * max 0 (r_kink - (c + d * sR i))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl (fun i _ => by ring)
    have hexpandG : ∑ i : Fin K, (W * wG i) * (Pbase.eval (c + d * sG i) + slope_kink * max 0 (r_kink - (c + d * sG i))) =
        ∑ i, (W * wG i) * Pbase.eval (c + d * sG i) +
        ∑ i, (W * wG i) * (slope_kink * max 0 (r_kink - (c + d * sG i))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl (fun i _ => by ring)
    have hdiff_eq :
        κ * ∑ i, (W * wR i) * (Pbase.eval (c + d * sR i) + slope_kink * max 0 (r_kink - (c + d * sR i))) -
        κ * ∑ i, (W * wG i) * (Pbase.eval (c + d * sG i) + slope_kink * max 0 (r_kink - (c + d * sG i))) =
        κ * (W * wR i0) * slope_kink * (s_kink + 1) * d := by
      rw [hexpandR, hexpandG, hpoly_eq, hkinkG, hkinkR]; ring
    rw [hdiff_eq]
    have hsk1 : 0 < s_kink + 1 := by linarith
    have hWw : 0 < W * wR i0 := mul_pos hW (hwRp i0)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hWw, abs_of_pos hsk1, abs_of_pos hd]
    dsimp [c_gap]; ring
  · -- 2. Sample complexity lower bound via moment-matched Gaussian KL bound:
    intro N T variance hv Ev hEv herr0 herr1
    let w : Fin K → ℝ := fun i => W * wG i
    let w' : Fin K → ℝ := fun i => W * wR i
    have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg hW.le (hwGp i).le
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i => mul_nonneg hW.le (hwRp i).le
    have hsum_le : ∑ i, w i ≤ W := by dsimp [w]; rw [← mul_sum, hwGs, mul_one]
    have hsum'_le : ∑ i, w' i ≤ W := by dsimp [w']; rw [← mul_sum, hwRs, mul_one]
    have hmomW : ∀ j < 2 * K - 1, ∑ i, w i * sG i ^ j = ∑ i, w' i * sR i ^ j := fun j hj => by
      dsimp [w, w']; simp_rw [mul_assoc, ← mul_sum]; rw [hmom j hj]
    have hk : ∀ m, cohortKernel q rate m = mgKernel univ w sG c d m := fun m => by
      unfold cohortKernel mgKernel; exact sum_congr rfl (fun i _ => by rw [hq i, hr i])
    have hk' : ∀ m, cohortKernel q' rate' m = mgKernel univ w' sR c d m := fun m => by
      unfold cohortKernel mgKernel; exact sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
    let K1 := W / (1 - (c + d))
    have hK1 : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
      simp only [hk, mgKernel]
      exact p1_population_kernel_l1 w sG c d W hc hd.le hcd hw_nn hsum_le hsGb n
    have hK1' : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
      simp only [hk', mgKernel]
      exact p1_population_kernel_l1 w' sR c d W hc hd.le hcd hw'_nn hsum'_le hsRb n
    let E := 2 * W * d ^ (2 * K - 1) / (1 - (c + d)) ^ ((2 * K - 1) + 1)
    have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ E := fun n => by
      simp only [hk, hk']
      exact p1_kc_kernel_gap_l1 univ univ w sG w' sR c d W (2 * K - 1) hc hd.le hcd0 hcd
        (fun i _ => hw_nn i) (fun i _ => hw'_nn i) (fun i _ => hsGb i) (fun i _ => hsRb i)
        hsum_le hsum'_le (fun j hj => by simpa [mgMoment] using hmomW j hj) n
    have hH1 := p1_response_l1 a κ K1 s (cohortKernel q' rate') _ (p1_impulse_zero a κ q' rate')
      (p1_impulse_closed_loop_recursion a κ q' rate') hK1' hs hs1
    have hD := p1_response_diff_l1 a κ K1 s E (|κ| / (1 - s)) (cohortKernel q rate) (cohortKernel q' rate')
      _ _ (p1_impulse_zero a κ _ _) (p1_impulse_zero a κ _ _)
      (p1_impulse_closed_loop_recursion a κ _ _) (p1_impulse_closed_loop_recursion a κ _ _)
      hK1 hs hs1 hE hH1
    have h1s : 0 < 1 - s := by linarith
    have h1x : 0 < 1 - (c + d) := by linarith
    have hpow_eq : (2 * K - 1) + 1 = 2 * K := by omega
    have hDval : |κ| * E * (|κ| / (1 - s)) / (1 - s) =
        2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1) := by
      dsimp [E]; rw [hpow_eq, ← sq_abs κ]; field_simp [h1s.ne', h1x.ne']
    have hl2_le_l1 : ∑ t ∈ range T,
        (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 ≤
        (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2 := by
      refine (p1_sq_sum_le_sq_abs_sum _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) ?_ 2)
      rw [← hDval]; exact hD T
    have htest := p1_test_error_kl_lower_bound_general _ _ hEv (1 / 4) (1 / 4) (by norm_num) herr0 herr1
    rw [p1_repeated_record_kl N T _ _ variance hv] at htest
    have hvpos : 0 < (variance : ℝ) := by positivity
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
    rw [le_div_iff₀ (by positivity)] at hle
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left hl2_le_l1 hN]

/-! ## 4b. Proposition 7.2(i) (`thm:instruments`): Noise + Geometric Truncation Rates -/

/-- Geometric tail bound for the smooth instrument functional under exponential memory:
for any `K` cohorts with nonnegative weights summing to `≤ W`, retention `r i ∈ [0, r_bar]`
(`0 ≤ r_bar < 1`), and bounded incidence `|g(r i)| ≤ G`, every finite block `Ico L M` of the tail
has magnitude at most `G * W * r_bar ^ L / (1 - r_bar)`, and the infinite tail is summable with
its `tsum` bounded by the same quantity. -/
theorem p1_weighted_incidence_truncation_tail {K : ℕ} (w r : Fin K → ℝ) (g : ℝ → ℝ)
    (W r_bar G : ℝ) (L M : ℕ) (hW0 : 0 ≤ W) (hr_bar0 : 0 ≤ r_bar)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i ≤ W)
    (hr_nn : ∀ i, 0 ≤ r i) (hr_le : ∀ i, r i ≤ r_bar) (hr_lt : r_bar < 1)
    (hg : ∀ i, |g (r i)| ≤ G) (hG : 0 ≤ G) :
    |∑ j ∈ Ico L M, ∑ i : Fin K, g (r i) * (w i * r i ^ j)| ≤
      G * W * r_bar ^ L / (1 - r_bar) := by
  have h1r : 0 < 1 - r_bar := by linarith
  have hstep : ∀ j ∈ Ico L M, |∑ i : Fin K, g (r i) * (w i * r i ^ j)| ≤ G * W * r_bar ^ j := by
    intro j _
    calc |∑ i : Fin K, g (r i) * (w i * r i ^ j)|
        ≤ ∑ i : Fin K, |g (r i) * (w i * r i ^ j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, G * (w i * r_bar ^ j) := by
          refine sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn i), abs_pow, abs_of_nonneg (hr_nn i)]
          exact mul_le_mul (hg i)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr_nn i) (hr_le i) j) (hw_nn i))
            (by positivity [hw_nn i, hr_nn i]) hG
      _ = G * (∑ i : Fin K, w i) * r_bar ^ j := by
          rw [← mul_sum, ← sum_mul]; ring
      _ ≤ G * W * r_bar ^ j := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_sum hG) (pow_nonneg hr_bar0 j)
  calc |∑ j ∈ Ico L M, ∑ i : Fin K, g (r i) * (w i * r i ^ j)|
      ≤ ∑ j ∈ Ico L M, |∑ i : Fin K, g (r i) * (w i * r i ^ j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ico L M, G * W * r_bar ^ j := sum_le_sum hstep
    _ = G * W * ∑ j ∈ Ico L M, r_bar ^ j := by rw [← mul_sum]
    _ ≤ G * W * (r_bar ^ L / (1 - r_bar)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hG hW0)
        by_cases hLM : L ≤ M
        · rw [sum_Ico_eq_sum_range]
          simp_rw [pow_add, ← mul_sum]
          have hgeom : ∑ x ∈ range (M - L), r_bar ^ x ≤ 1 / (1 - r_bar) := by
            have h1 := geom_sum_mul_neg r_bar (M - L)
            have hnn : 0 ≤ r_bar ^ (M - L) := pow_nonneg hr_bar0 _
            have hle : (∑ x ∈ range (M - L), r_bar ^ x) * (1 - r_bar) ≤ 1 := by linarith
            exact (le_div_iff₀ h1r).mpr (by linarith)
          calc r_bar ^ L * ∑ x ∈ range (M - L), r_bar ^ x
              ≤ r_bar ^ L * (1 / (1 - r_bar)) :=
                mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_bar0 L)
            _ = r_bar ^ L / (1 - r_bar) := by ring
        · have hemp : Ico L M = ∅ := Ico_eq_empty_of_le (by omega)
          rw [hemp, sum_empty]
          exact div_nonneg (pow_nonneg hr_bar0 L) h1r.le
    _ = G * W * r_bar ^ L / (1 - r_bar) := by ring

/-- Choosing logarithmic truncation depth `L ≥ α * log T / (-log r_bar)` makes `r_bar ^ L ≤ T ^ (-α)`. -/
theorem p1_log_horizon_tail_bound (r_bar α T : ℝ) (L : ℕ)
    (hr0 : 0 < r_bar) (hr1 : r_bar < 1) (hT : 1 ≤ T)
    (hL : α * Real.log T / (-Real.log r_bar) ≤ (L : ℝ)) :
    r_bar ^ L ≤ T ^ (-α) := by
  have hlogr_neg : Real.log r_bar < 0 := Real.log_neg hr0 hr1
  have hneg_logr : 0 < -Real.log r_bar := by linarith
  have hL_mul : α * Real.log T ≤ (L : ℝ) * (-Real.log r_bar) := (div_le_iff₀ hneg_logr).mp hL
  have hTpos : 0 < T := by linarith
  rw [← Real.rpow_natCast r_bar L, Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos hTpos]
  rw [Real.exp_le_exp]
  nlinarith

/-- **Proposition 7.2(i) (Combined noise and truncation rate assembly across reset and passive regimes).**
Combines finite-lag kernel/filter estimation error `‖Ĵ - J‖_{0:L} ≤ ε_J`, polynomial incidence
approximation error `|g_hat(r_i) - g_L(r_i)| ≤ ε_g`, smooth power-series truncation residual
`|g_L(r_i) - g(r_i)| ≤ C_ser r_bar^L`, coefficient `ℓ₁` budget
`∑_{j < L} |c_hat_j| ≤ C_coef`, and logarithmic truncation horizon `L ≥ α log T / (-log r_bar)`
into the combined estimation + truncation bound `C_coef ε_J + W ε_g + (W C_ser + G W / (1 - r_bar)) T^{-α}`. -/
theorem p1_instrument_reset_and_passive_truncation_bound {K : ℕ}
    (J J_hat c_hat : ℕ → ℝ) (w r : Fin K → ℝ) (g g_L g_hat : ℝ → ℝ)
    (W r_bar G C_ser C_coef ε_J ε_g α T : ℝ) (L M : ℕ)
    (hW0 : 0 ≤ W) (hr_bar0 : 0 < r_bar) (hr_lt : r_bar < 1)
    (hG : 0 ≤ G) (hCser : 0 ≤ C_ser) (hT : 1 ≤ T) (hεJ : 0 ≤ ε_J) (hεg : 0 ≤ ε_g)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i ≤ W)
    (hr_nn : ∀ i, 0 ≤ r i) (hr_le : ∀ i, r i ≤ r_bar)
    (hg_bdd : ∀ i, |g (r i)| ≤ G)
    (hJ_exact : ∀ j, J j = ∑ i : Fin K, w i * r i ^ j)
    (hJ_err : ∀ j < L, |J_hat j - J j| ≤ ε_J)
    (hc_l1 : ∑ j ∈ range L, |c_hat j| ≤ C_coef)
    (hg_err : ∀ i, |g_hat (r i) - g_L (r i)| ≤ ε_g)
    (hgp_rep : ∀ i, ∑ j ∈ range L, c_hat j * r i ^ j = g_hat (r i))
    (hser_err : ∀ i, |g_L (r i) - g (r i)| ≤ C_ser * r_bar ^ L)
    (hL : α * Real.log T / (-Real.log r_bar) ≤ (L : ℝ)) :
    |∑ j ∈ range L, c_hat j * J_hat j - ∑ i : Fin K, w i * g (r i)| +
      |∑ j ∈ Ico L M, ∑ i : Fin K, g (r i) * (w i * r i ^ j)| ≤
      C_coef * ε_J + W * ε_g + (W * C_ser + G * W / (1 - r_bar)) * T ^ (-α) := by
  have htail_r : r_bar ^ L ≤ T ^ (-α) := p1_log_horizon_tail_bound r_bar α T L hr_bar0 hr_lt hT hL
  have hterm1 : |∑ j ∈ range L, c_hat j * (J_hat j - J j)| ≤ C_coef * ε_J := by
    calc |∑ j ∈ range L, c_hat j * (J_hat j - J j)|
        ≤ ∑ j ∈ range L, |c_hat j * (J_hat j - J j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range L, |c_hat j| * ε_J := by
          refine sum_le_sum (fun j hj => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hJ_err j (mem_range.mp hj)) (abs_nonneg _)
      _ = (∑ j ∈ range L, |c_hat j|) * ε_J := by rw [sum_mul]
      _ ≤ C_coef * ε_J := mul_le_mul_of_nonneg_right hc_l1 hεJ
  have hswap : ∑ j ∈ range L, c_hat j * J j = ∑ i : Fin K, w i * g_hat (r i) := by
    simp_rw [hJ_exact, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    have heq : (∑ j ∈ range L, c_hat j * (w i * r i ^ j)) =
        w i * ∑ j ∈ range L, c_hat j * r i ^ j := by
      rw [mul_sum]; refine sum_congr rfl (fun j _ => by ring)
    rw [heq, hgp_rep i]
  have hterm2 : |∑ i : Fin K, w i * g_hat (r i) - ∑ i : Fin K, w i * g (r i)| ≤
      W * ε_g + W * C_ser * T ^ (-α) := by
    calc |∑ i : Fin K, w i * g_hat (r i) - ∑ i : Fin K, w i * g (r i)|
        = |∑ i : Fin K, w i * (g_hat (r i) - g (r i))| := by
            rw [← sum_sub_distrib]; refine congr_arg abs (sum_congr rfl (fun i _ => by ring))
      _ ≤ ∑ i : Fin K, |w i * (g_hat (r i) - g (r i))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, w i * (ε_g + C_ser * r_bar ^ L) := by
            refine sum_le_sum (fun i _ => ?_)
            rw [abs_mul, abs_of_nonneg (hw_nn i)]
            have htri : |g_hat (r i) - g (r i)| ≤ |g_hat (r i) - g_L (r i)| + |g_L (r i) - g (r i)| :=
              abs_sub_le _ _ _
            exact mul_le_mul_of_nonneg_left (htri.trans (add_le_add (hg_err i) (hser_err i))) (hw_nn i)
      _ = (∑ i : Fin K, w i) * (ε_g + C_ser * r_bar ^ L) := by rw [← sum_mul]
      _ ≤ W * (ε_g + C_ser * T ^ (-α)) := by
            exact mul_le_mul hw_sum (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_r hCser))
              (by positivity) hW0
      _ = W * ε_g + W * C_ser * T ^ (-α) := by ring
  have hterm3 := p1_weighted_incidence_truncation_tail w r g W r_bar G L M hW0 hr_bar0.le
    hw_nn hw_sum hr_nn hr_le hr_lt hg_bdd hG
  have htail_bd : G * W * r_bar ^ L / (1 - r_bar) ≤ G * W / (1 - r_bar) * T ^ (-α) := by
    have h1r : 0 < 1 - r_bar := by linarith
    have heq1 : G * W * r_bar ^ L / (1 - r_bar) = G * W / (1 - r_bar) * r_bar ^ L := by ring
    rw [heq1]
    exact mul_le_mul_of_nonneg_left htail_r (by positivity)
  have hsplit1 : ∑ j ∈ range L, c_hat j * J_hat j - ∑ i : Fin K, w i * g (r i) =
      ∑ j ∈ range L, c_hat j * (J_hat j - J j) +
      (∑ i : Fin K, w i * g_hat (r i) - ∑ i : Fin K, w i * g (r i)) := by
    rw [← hswap]
    have heq : ∑ j ∈ range L, c_hat j * (J_hat j - J j) + ∑ j ∈ range L, c_hat j * J j =
        ∑ j ∈ range L, c_hat j * J_hat j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => by ring)
    linarith [heq]
  have h1_le : |∑ j ∈ range L, c_hat j * J_hat j - ∑ i : Fin K, w i * g (r i)| ≤
      C_coef * ε_J + (W * ε_g + W * C_ser * T ^ (-α)) := by
    rw [hsplit1]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  linarith [hterm3.trans htail_bd]

/-! ## 5. Theorem 7.8 (`n:disc`): Two-Point `(Δη)^{-2}` Tagged-Flow Lower Bound -/

/-- Joint signal sequence on `range ((K + 1) * T)` combining closed-loop price impulse `h_t`
(`0 ≤ m < T`) and class-tagged flows `q_i y_{i,t}` (`T + i * T + t`, `i < K`, `t < T`). -/
noncomputable def p1TaggedJointProfile (K T : ℕ) (a κ : ℝ) (q rate : Fin K → ℝ) (m : ℕ) : ℝ :=
  if hmT : m < T then
    actualCohortImpulse a κ q rate m
  else if h : m < (K + 1) * T then
    let idx := (m - T) / T
    let t := (m - T) % T
    have hidx : idx < K := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp at h
      · have hKT : (K + 1) * T = T + K * T := by ring
        have hTle : T ≤ m := Nat.not_lt.mp hmT
        have hm' : m - T < K * T := by
          have : m < T + K * T := hKT ▸ h
          omega
        exact (Nat.div_lt_iff_lt_mul hTpos).mpr hm'
    q ⟨idx, hidx⟩ * cohortImpulseMemory a κ q rate ⟨idx, hidx⟩ t
  else 0

theorem p1_taggedJointProfile_sum_sq (K T : ℕ) (hK : 0 < K) (hT : 0 < T) (a κ : ℝ)
    (q rate q' rate' : Fin K → ℝ) :
    ∑ m ∈ range ((K + 1) * T),
        (p1TaggedJointProfile K T a κ q rate m - p1TaggedJointProfile K T a κ q' rate' m) ^ 2 =
      ∑ t ∈ range T, (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 +
      ∑ i : Fin K, ∑ t ∈ range T,
        (q i * cohortImpulseMemory a κ q rate i t -
         q' i * cohortImpulseMemory a κ q' rate' i t) ^ 2 := by
  have hKT : (K + 1) * T = T + K * T := by ring
  have hTle : T ≤ (K + 1) * T := by rw [hKT]; exact Nat.le_add_right T (K * T)
  have hsplit : range ((K + 1) * T) = range T ∪ Ico T ((K + 1) * T) := by
    ext x
    simp only [mem_range, mem_union, mem_Ico]
    constructor
    · intro h
      by_cases hx : x < T
      · exact Or.inl hx
      · exact Or.inr ⟨Nat.not_lt.mp hx, h⟩
    · rintro (hx | ⟨_, hx⟩)
      · exact lt_of_lt_of_le hx hTle
      · exact hx
  rw [hsplit, sum_union (Finset.disjoint_iff_ne.mpr (by intro x hx y hy; simp_all; omega))]
  have h1 : ∑ m ∈ range T,
      (p1TaggedJointProfile K T a κ q rate m - p1TaggedJointProfile K T a κ q' rate' m) ^ 2 =
      ∑ t ∈ range T, (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 := by
    refine sum_congr rfl (fun m hm => ?_)
    have hmT : m < T := mem_range.mp hm
    simp [p1TaggedJointProfile, hmT]
  rw [h1]
  congr 1
  -- Biject `Ico T ((K + 1) * T)` with `(i : Fin K) × (t ∈ range T)` via `m = T + i.1 * T + t`:
  have hbij : ∑ m ∈ Ico T ((K + 1) * T),
        (p1TaggedJointProfile K T a κ q rate m - p1TaggedJointProfile K T a κ q' rate' m) ^ 2 =
      ∑ p ∈ (univ : Finset (Fin K)) ×ˢ range T,
        (q p.1 * cohortImpulseMemory a κ q rate p.1 p.2 -
         q' p.1 * cohortImpulseMemory a κ q' rate' p.1 p.2) ^ 2 := by
    refine sum_nbij' (fun m => if hm : m < (K + 1) * T ∧ T ≤ m then
        (⟨(m - T) / T, (Nat.div_lt_iff_lt_mul hT).mpr (by
          have : m < T + K * T := hKT ▸ hm.1
          omega)⟩, (m - T) % T) else (⟨0, hK⟩, 0))
      (fun p => T + p.1.1 * T + p.2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_Ico] at hm
      simp only [hm.1, hm.2, and_self, dite_true, mem_product, mem_univ, mem_range, true_and]
      exact Nat.mod_lt _ hT
    · intro p hp
      simp only [mem_product, mem_univ, mem_range, true_and] at hp
      simp only [mem_Ico]
      have h1' : (p.1.1 + 1) * T ≤ K * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt p.1.2)
      have h1'' : p.1.1 * T + T ≤ K * T := by linear_combination h1'
      constructor
      · omega
      · rw [hKT]; omega
    · intro m hm
      simp only [mem_Ico] at hm
      simp only [hm.1, hm.2, and_self, dite_true]
      have hdiv := Nat.div_add_mod (m - T) T
      have hmul : T * ((m - T) / T) = ((m - T) / T) * T := Nat.mul_comm _ _
      omega
    · intro p hp
      simp only [mem_product, mem_univ, mem_range, true_and] at hp
      have h1' : (p.1.1 + 1) * T ≤ K * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt p.1.2)
      have h1'' : p.1.1 * T + T ≤ K * T := by linear_combination h1'
      have hbd : T + p.1.1 * T + p.2 < (K + 1) * T ∧ T ≤ T + p.1.1 * T + p.2 := by
        constructor
        · rw [hKT]; omega
        · omega
      simp only [hbd, dite_true]
      have hsub : T + p.1.1 * T + p.2 - T = p.2 + T * p.1.1 := by ring_nf; omega
      ext
      · dsimp; rw [hsub, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hp, zero_add]
      · dsimp; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    · intro m hm
      simp only [mem_Ico] at hm
      have hlt : ¬ (m < T) := by omega
      have hbd : m < (K + 1) * T := hm.2
      dsimp only [p1TaggedJointProfile]
      simp only [hlt, hbd, hm.1, hm.2, and_self, dite_false, dite_true]
  rw [hbij, sum_product]

theorem p1_geom_pow_diff_sum_le (r r' r_max : ℝ) (hr0 : 0 ≤ r) (hr'0 : 0 ≤ r')
    (hr : r ≤ r_max) (hr' : r' ≤ r_max) (hrm : r_max < 1) (n : ℕ) :
    ∑ u ∈ range n, |r ^ u - r' ^ u| ≤ |r - r'| / (1 - r_max) ^ 2 := by
  have h1r : 0 < 1 - r_max := by linarith
  have hrm0 : 0 ≤ r_max := hr0.trans hr
  have hterm : ∀ u : ℕ, |r ^ u - r' ^ u| ≤ |r - r'| * ((u : ℝ) * r_max ^ (u - 1)) := by
    intro u
    rcases u with _ | k
    · simp
    · have hid : r ^ (k + 1) - r' ^ (k + 1) =
          (r - r') * ∑ j ∈ range (k + 1), r ^ j * r' ^ (k - j) := by
        have := geom_sum₂_mul r r' (k + 1)
        simp only [Nat.add_sub_cancel] at this
        linarith
      rw [hid, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ j ∈ range (k + 1), r ^ j * r' ^ (k - j)|
          ≤ ∑ j ∈ range (k + 1), |r ^ j * r' ^ (k - j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range (k + 1), r_max ^ k := by
            refine sum_le_sum (fun j hj => ?_)
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hr0, abs_of_nonneg hr'0]
            calc r ^ j * r' ^ (k - j)
                ≤ r_max ^ j * r_max ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ hr0 hr j) (pow_le_pow_left₀ hr'0 hr' (k - j))
                    (pow_nonneg hr'0 _) (pow_nonneg hrm0 _)
              _ = r_max ^ (j + (k - j)) := (pow_add r_max j (k - j)).symm
              _ = r_max ^ k := by rw [Nat.add_sub_cancel' hjk]
        _ = ((k + 1 : ℕ) : ℝ) * r_max ^ ((k + 1) - 1) := by simp [Nat.add_sub_cancel]
  have hderiv_sum_le : ∑ u ∈ range n, ((u : ℝ) * r_max ^ (u - 1)) ≤ 1 / (1 - r_max) ^ 2 := by
    rcases n with _ | m
    · simp; positivity
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      have h1 := p1_geom_deriv_le r_max r_max hrm0 le_rfl hrm m
      have h2 : ∑ l ∈ range m, ((l : ℝ) + 1) * r_max ^ l ≤ (1 / (1 - r_max)) / (1 - r_max) := by
        have h1' : (∑ l ∈ range m, ((l : ℝ) + 1) * r_max ^ l) * (1 - r_max) ≤ 1 / (1 - r_max) := by
          linarith [h1]
        exact (le_div_iff₀ h1r).mpr h1'
      have h2' : ∑ x ∈ range m, ((x + 1 : ℕ) : ℝ) * r_max ^ x ≤ 1 / (1 - r_max) ^ 2 := by
        simpa only [Nat.cast_add, Nat.cast_one, div_div, ← sq] using h2
      exact h2'
  calc ∑ u ∈ range n, |r ^ u - r' ^ u|
      ≤ ∑ u ∈ range n, |r - r'| * ((u : ℝ) * r_max ^ (u - 1)) := sum_le_sum (fun u _ => hterm u)
    _ = |r - r'| * ∑ u ∈ range n, ((u : ℝ) * r_max ^ (u - 1)) := by rw [← mul_sum]
    _ ≤ |r - r'| * (1 / (1 - r_max) ^ 2) := mul_le_mul_of_nonneg_left hderiv_sum_le (abs_nonneg _)
    _ = |r - r'| / (1 - r_max) ^ 2 := by ring

private lemma p1_tagged_swap_tri : ∀ (k : ℕ) (F : ℕ → ℕ → ℝ),
    ∑ t ∈ range k, ∑ u ∈ range (t + 1), F u (t - u) =
    ∑ u ∈ range k, ∑ d ∈ range (k - u), F u d
  | 0, _ => by simp
  | k + 1, F => by
    rw [sum_range_succ, p1_tagged_swap_tri k F]
    have hsplit : ∑ u ∈ range (k + 1), ∑ d ∈ range (k + 1 - u), F u d =
        (∑ u ∈ range k, (∑ d ∈ range (k - u), F u d + F u (k - u))) + F k 0 := by
      rw [sum_range_succ, show k + 1 - k = 1 by omega]
      simp only [range_one, sum_singleton]
      congr 1; refine sum_congr rfl (fun u hu => ?_)
      have hku : k + 1 - u = (k - u) + 1 := by have := mem_range.mp hu; omega
      rw [hku, sum_range_succ]
    rw [hsplit, sum_add_distrib]
    have hr : ∑ u ∈ range k, F u (k - u) + F k 0 = ∑ u ∈ range (k + 1), F u (k - u) := by
      rw [sum_range_succ, Nat.sub_self]
    linarith [hr]

private lemma p1_tagged_flow_l2_helper {K T : ℕ}
    (w rA rB : Fin K → ℝ) (hA hB : ℕ → ℝ) (fA fB : Fin K → ℕ → ℝ)
    (r_max Ch Cflow Cjoint Δη bh bH : ℝ)
    (h1rm : 0 < 1 - r_max) (hrm : r_max < 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = W)
    (hrA_lo : ∀ i, 0 ≤ rA i) (hrA_hi : ∀ i, rA i ≤ r_max)
    (hrB_lo : ∀ i, 0 ≤ rB i) (hrB_hi : ∀ i, rB i ≤ r_max)
    (hflow_elem : ∀ (i : Fin K) (t : ℕ),
      |fA i t - fB i t| ≤ ∑ u ∈ range (t + 1),
        w i * (rA i ^ (t - u) * |hA u - hB u| + |rA i ^ (t - u) - rB i ^ (t - u)| * |hB u|))
    (hh_sub : ∑ u ∈ range T, |hA u - hB u| ≤ Ch * Δη)
    (hh_B1 : ∑ u ∈ range T, |hB u| ≤ bH)
    (hWflow : W / (1 - r_max) * (Ch * Δη) +
        ∑ i : Fin K, w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) ≤ Cflow * Δη)
    (hCh_nn : 0 ≤ Ch * Δη) (hCf_nn : 0 ≤ Cflow * Δη)
    (hCjoint : Cjoint = Ch + Cflow) :
    ∑ i : Fin K, ∑ t ∈ range T, (fA i t - fB i t) ^ 2 ≤ (Cflow * Δη) ^ 2 ∧
    (∑ t ∈ range T, (hA t - hB t) ^ 2 + ∑ i : Fin K, ∑ t ∈ range T, (fA i t - fB i t) ^ 2 ≤
      (Cjoint * Δη) ^ 2) := by
  have hh_l2 : ∑ t ∈ range T, (hA t - hB t) ^ 2 ≤ (Ch * Δη) ^ 2 :=
    (p1_sq_sum_le_sq_abs_sum (range T) (fun t => hA t - hB t)).trans
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hh_sub 2)
  have hf_l1_each : ∀ i : Fin K,
      ∑ t ∈ range T, |fA i t - fB i t| ≤
      w i / (1 - r_max) * (Ch * Δη) + w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) := by
    intro i
    calc ∑ t ∈ range T, |fA i t - fB i t|
        ≤ ∑ t ∈ range T, ∑ u ∈ range (t + 1), w i * (rA i ^ (t - u) * |hA u - hB u| +
            |rA i ^ (t - u) - rB i ^ (t - u)| * |hB u|) :=
          sum_le_sum (fun t _ => hflow_elem i t)
      _ = ∑ u ∈ range T, ∑ d ∈ range (T - u), w i * (rA i ^ d * |hA u - hB u| +
            |rA i ^ d - rB i ^ d| * |hB u|) :=
          p1_tagged_swap_tri T (fun u d => w i * (rA i ^ d * |hA u - hB u| +
            |rA i ^ d - rB i ^ d| * |hB u|))
      _ ≤ ∑ u ∈ range T, (w i / (1 - r_max) * |hA u - hB u| +
            w i * (|rA i - rB i| / (1 - r_max) ^ 2) * |hB u|) := by
          refine sum_le_sum (fun u _ => ?_)
          have hexp : ∑ d ∈ range (T - u), w i * (rA i ^ d * |hA u - hB u| +
                |rA i ^ d - rB i ^ d| * |hB u|) =
              (w i * |hA u - hB u|) * (∑ d ∈ range (T - u), rA i ^ d) +
              (w i * |hB u|) * (∑ d ∈ range (T - u), |rA i ^ d - rB i ^ d|) := by
            have hpt : ∀ d : ℕ, w i * (rA i ^ d * |hA u - hB u| + |rA i ^ d - rB i ^ d| * |hB u|) =
                (w i * |hA u - hB u|) * rA i ^ d + (w i * |hB u|) * |rA i ^ d - rB i ^ d| :=
              fun d => by ring
            rw [sum_congr rfl (fun d _ => hpt d), sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp]
          have hgeomA : ∑ d ∈ range (T - u), rA i ^ d ≤ 1 / (1 - r_max) := by
            have h1 := geom_sum_mul_neg (rA i) (T - u)
            have hrn : 0 ≤ rA i ^ (T - u) := pow_nonneg (hrA_lo i) _
            have h1ra : 0 < 1 - rA i := sub_pos.mpr (lt_of_le_of_lt (hrA_hi i) hrm)
            have hle : (∑ d ∈ range (T - u), rA i ^ d) ≤ 1 / (1 - rA i) :=
              (le_div_iff₀ h1ra).mpr (by linarith only [h1, hrn])
            exact hle.trans (div_le_div_of_nonneg_left zero_le_one h1rm (sub_le_sub_left (hrA_hi i) 1))
          have hpowd := p1_geom_pow_diff_sum_le (rA i) (rB i) r_max
            (hrA_lo i) (hrB_lo i) (hrA_hi i) (hrB_hi i) hrm (T - u)
          have h1 := mul_le_mul_of_nonneg_left hgeomA (mul_nonneg (hw_nn i) (abs_nonneg (hA u - hB u)))
          have h2 := mul_le_mul_of_nonneg_left hpowd (mul_nonneg (hw_nn i) (abs_nonneg (hB u)))
          have hrewrite : w i * |hA u - hB u| * (1 / (1 - r_max)) +
              w i * |hB u| * (|rA i - rB i| / (1 - r_max) ^ 2) =
              w i / (1 - r_max) * |hA u - hB u| +
              w i * (|rA i - rB i| / (1 - r_max) ^ 2) * |hB u| := by ring
          exact (add_le_add h1 h2).trans_eq hrewrite
      _ = w i / (1 - r_max) * ∑ u ∈ range T, |hA u - hB u| +
          w i * (|rA i - rB i| / (1 - r_max) ^ 2) * ∑ u ∈ range T, |hB u| := by
          rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ w i / (1 - r_max) * (Ch * Δη) +
            w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hh_sub (div_nonneg (hw_nn i) h1rm.le)
          have h2 := mul_le_mul_of_nonneg_left hh_B1
            (mul_nonneg (hw_nn i) (div_nonneg (abs_nonneg (rA i - rB i)) (sq_nonneg (1 - r_max))))
          have hassoc : w i / (1 - r_max) * (Ch * Δη) +
              w i * (|rA i - rB i| / (1 - r_max) ^ 2) * bH =
              w i / (1 - r_max) * (Ch * Δη) +
              w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) := by ring
          exact (add_le_add h1 h2).trans_eq hassoc
  have hf_l1_tot : ∑ i : Fin K, ∑ t ∈ range T, |fA i t - fB i t| ≤ Cflow * Δη := by
    calc ∑ i : Fin K, ∑ t ∈ range T, |fA i t - fB i t|
        ≤ ∑ i : Fin K, (w i / (1 - r_max) * (Ch * Δη) +
            w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2))) :=
          sum_le_sum (fun i _ => hf_l1_each i)
      _ = (∑ i : Fin K, w i) / (1 - r_max) * (Ch * Δη) +
          ∑ i : Fin K, w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) := by
          rw [sum_add_distrib, ← Finset.sum_mul, ← sum_div]
      _ = W / (1 - r_max) * (Ch * Δη) +
          ∑ i : Fin K, w i * (bH * (|rA i - rB i| / (1 - r_max) ^ 2)) := by rw [hw_sum]
      _ ≤ Cflow * Δη := hWflow
  have hf_l2 : ∑ i : Fin K, ∑ t ∈ range T, (fA i t - fB i t) ^ 2 ≤ (Cflow * Δη) ^ 2 := by
    have h_each_sq : ∀ i : Fin K,
        ∑ t ∈ range T, (fA i t - fB i t) ^ 2 ≤ (∑ t ∈ range T, |fA i t - fB i t|) ^ 2 := fun i =>
      (p1_sq_sum_le_sq_abs_sum (range T) (fun t => fA i t - fB i t))
    have hsum_sq_nn : ∀ s : Finset (Fin K), ∀ a : Fin K → ℝ, (∀ i, 0 ≤ a i) →
        ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
      intro s a ha
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [sum_insert hi, sum_insert hi, add_sq]
        have hs_nn : 0 ≤ ∑ j ∈ s, a j := sum_nonneg (fun j _ => ha j)
        nlinarith [ha i, hs_nn]
    calc ∑ i : Fin K, ∑ t ∈ range T, (fA i t - fB i t) ^ 2
        ≤ ∑ i : Fin K, (∑ t ∈ range T, |fA i t - fB i t|) ^ 2 := sum_le_sum (fun i _ => h_each_sq i)
      _ ≤ (∑ i : Fin K, ∑ t ∈ range T, |fA i t - fB i t|) ^ 2 :=
          hsum_sq_nn univ (fun i => ∑ t ∈ range T, |fA i t - fB i t|)
            (fun i => sum_nonneg (fun _ _ => abs_nonneg _))
      _ ≤ (Cflow * Δη) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg (fun i _ => sum_nonneg (fun _ _ => abs_nonneg _))) hf_l1_tot 2
  refine ⟨hf_l2, ?_⟩
  have hsq_sum : (Ch * Δη) ^ 2 + (Cflow * Δη) ^ 2 ≤ (Cjoint * Δη) ^ 2 := by
    rw [hCjoint, show (Ch + Cflow) * Δη = Ch * Δη + Cflow * Δη by ring]
    nlinarith only [hCh_nn, hCf_nn]
  exact (add_le_add hh_l2 hf_l2).trans hsq_sum

private lemma p1_tagged_kl_finish (N M : ℕ) (μ0 μ1 : ℕ → ℝ) (variance : NNReal) (hv : variance ≠ 0)
    (α₀ β₀ B : ℝ) (hab : α₀ + β₀ ≤ 1)
    (Ev : Set (ObservationRecord (N * M))) (hEv : MeasurableSet Ev)
    (herr0 : (gaussianRecordLaw (N * M) (p1RepeatedMean N M μ0) variance).real Ev ≤ α₀)
    (herr1 : (gaussianRecordLaw (N * M) (p1RepeatedMean N M μ1) variance).real Evᶜ ≤ β₀)
    (hl2 : ∑ m ∈ range M, (μ0 m - μ1 m) ^ 2 ≤ B ^ 2) :
    4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤ N * B ^ 2 := by
  have htest := p1_test_error_kl_lower_bound_general
    (gaussianRecordLaw (N * M) (p1RepeatedMean N M μ0) variance)
    (gaussianRecordLaw (N * M) (p1RepeatedMean N M μ1) variance)
    hEv α₀ β₀ hab herr0 herr1
  rw [p1_repeated_record_kl N M μ0 μ1 variance hv] at htest
  have hvpos : 0 < (variance : ℝ) := by positivity
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmul := mul_le_mul_of_nonneg_left hl2 hN
  linarith only [hle, hmul]

/-- **Theorem 7.8 (`n:disc`: Two-point `(Δη)^{-2}` sample-complexity lower bound with class tags).**
For any `K ≥ 1`, exhibits two separated class-retention economies `A, B` sharing identical impact
weights `w_i = W/K` whose separated rates `1 - r_i` lie inside `(0, 1)`, maintain mutual separation
`≥ Δη` and differ by `‖η^A - η^B‖_∞ = Δη / 2`, yet distinguishing them on the joint Gaussian
experiment of length `(K + 1) * T` (closed-loop prices plus all `K` class-tagged net flows) across
`N` independent trials with total error `α₀ + β₀ < 1` requires `N ≥ c * σ² * (Δη)^{-2}`. -/
theorem p1_thm_tagged_rate_two_point_lower_bound (K : ℕ) (hK : 1 ≤ K)
    (a κ W c Δη s : ℝ) (hκ : κ ≠ 0) (hW : 0 < W) (hc : 0 ≤ c) (hd : 0 < Δη)
    (hmax : c + (K : ℝ) * Δη < 1) (hs : |a| + |κ| * (W / (1 - (c + (K : ℝ) * Δη))) ≤ s)
    (hs1 : s < 1) :
    ∃ (q rate q' rate' : Fin K → ℝ) (C_joint : ℝ),
      0 < C_joint ∧
      (∀ i, 0 < rate i ∧ rate i < 1 ∧ 0 < rate' i ∧ rate' i < 1) ∧
      (∀ i j, i ≠ j → Δη ≤ |rate i - rate j| ∧ Δη ≤ |rate' i - rate' j|) ∧
      (∃ i0 : Fin K, |rate i0 - rate' i0| = Δη / 2) ∧
      (∀ i, q i * rate i = W / K ∧ q' i * rate' i = W / K) ∧
      ∀ (N T : ℕ) (variance : NNReal), variance ≠ 0 →
        ∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
          ∀ (Ev : Set (ObservationRecord (N * ((K + 1) * T)))), MeasurableSet Ev →
            (gaussianRecordLaw (N * ((K + 1) * T))
              (p1RepeatedMean N ((K + 1) * T) (p1TaggedJointProfile K T a κ q rate))
              variance).real Ev ≤ α₀ →
            (gaussianRecordLaw (N * ((K + 1) * T))
              (p1RepeatedMean N ((K + 1) * T) (p1TaggedJointProfile K T a κ q' rate'))
              variance).real Evᶜ ≤ β₀ →
            4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤ N * (C_joint * Δη) ^ 2 := by
  let r_max : ℝ := c + (K : ℝ) * Δη
  let ilast : Fin K := ⟨K - 1, by omega⟩
  let rA : Fin K → ℝ := fun i => c + ((i.1 : ℝ) + 1 / 4) * Δη
  let rB : Fin K → ℝ := fun i => if i = ilast then rA ilast + Δη / 2 else rA i
  let rate : Fin K → ℝ := fun i => 1 - rA i
  let rate' : Fin K → ℝ := fun i => 1 - rB i
  let w : Fin K → ℝ := fun _ => W / K
  let q : Fin K → ℝ := fun i => w i / rate i
  let q' : Fin K → ℝ := fun i => w i / rate' i
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hrm0 : 0 ≤ r_max := by dsimp [r_max]; positivity
  have h1rm : 0 < 1 - r_max := by dsimp [r_max]; linarith
  have h1s : 0 < 1 - s := by linarith
  have hrA_bd : ∀ i : Fin K, 0 < rA i ∧ rA i ≤ r_max := fun i => by
    have hi : (i.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ K)
    dsimp [rA, r_max]
    constructor <;> nlinarith [hc, hd, hi]
  have hrB_bd : ∀ i : Fin K, 0 < rB i ∧ rB i ≤ r_max := fun i => by
    dsimp [rB]
    split_ifs with heq
    · have hi : ((ilast.1 : ℝ) + 1) = (K : ℝ) := by
        dsimp [ilast]; exact_mod_cast (by omega : K - 1 + 1 = K)
      dsimp [rA, r_max]
      constructor <;> nlinarith [hc, hd, hi]
    · exact hrA_bd i
  have hrate_in : ∀ i, 0 < rate i ∧ rate i < 1 ∧ 0 < rate' i ∧ rate' i < 1 := fun i => by
    have hA := hrA_bd i
    have hB := hrB_bd i
    dsimp [rate, rate']
    exact ⟨by linarith [hmax], by linarith, by linarith [hmax], by linarith⟩
  let C_ker : ℝ := W / (K * 2 * (1 - r_max) ^ 2)
  let C_h : ℝ := |κ| * C_ker * (|κ| / (1 - s)) / (1 - s)
  let C_flow : ℝ := W / (1 - r_max) * C_h + W / K * (|κ| / (1 - s)) / (2 * (1 - r_max) ^ 2)
  let C_joint : ℝ := C_h + C_flow
  have hC_ker_pos : 0 < C_ker := by dsimp [C_ker]; positivity
  have hC_h_pos : 0 < C_h := by
    have hκp : 0 < |κ| := abs_pos.mpr hκ
    dsimp [C_h]; positivity
  have hC_joint_pos : 0 < C_joint := by dsimp [C_joint, C_flow]; positivity
  refine ⟨q, rate, q', rate', C_joint, hC_joint_pos, hrate_in, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hne_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hsepA : Δη ≤ |rate i - rate j| := by
      have hid : rate i - rate j = ((j.1 : ℝ) - (i.1 : ℝ)) * Δη := by
        dsimp [rate, rA]; ring
      rw [hid, abs_mul, abs_of_pos hd]
      have h1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (i.1 : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_neg (by linarith)]; linarith
      nlinarith
    have hsepB : Δη ≤ |rate' i - rate' j| := by
      dsimp [rate', rB]
      split_ifs with hi hj hj
      · exact absurd (hi.trans hj.symm) hij
      · have hjlt : j.1 < ilast.1 := by
          have := hj
          have h1' : j.1 < K := j.2
          have : j.1 ≠ K - 1 := fun h => hj (Fin.ext h)
          dsimp [ilast]; omega
        have hdiff : ((ilast.1 : ℝ) - (j.1 : ℝ)) ≥ 1 := by
          have : j.1 + 1 ≤ ilast.1 := hjlt
          exact_mod_cast (by omega : 1 ≤ (ilast.1 : ℤ) - (j.1 : ℤ))
        have hid : 1 - (rA ilast + Δη / 2) - (1 - rA j) =
            -((ilast.1 : ℝ) - (j.1 : ℝ) + 1 / 2) * Δη := by
          dsimp [rA]; ring
        rw [hid, abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_pos hd]
        nlinarith
      · have hilt : i.1 < ilast.1 := by
          have : i.1 ≠ K - 1 := fun h => hi (Fin.ext h)
          dsimp [ilast]; omega
        have hdiff : ((ilast.1 : ℝ) - (i.1 : ℝ)) ≥ 1 := by
          exact_mod_cast (by omega : 1 ≤ (ilast.1 : ℤ) - (i.1 : ℤ))
        have hid : 1 - rA i - (1 - (rA ilast + Δη / 2)) =
            ((ilast.1 : ℝ) - (i.1 : ℝ) + 1 / 2) * Δη := by
          dsimp [rA]; ring
        rw [hid, abs_mul, abs_of_pos (by linarith), abs_of_pos hd]
        nlinarith
      · exact hsepA
    exact ⟨hsepA, hsepB⟩
  · refine ⟨ilast, ?_⟩
    dsimp [rate, rate', rB]
    simp only [ite_true]
    have heq : 1 - rA ilast - (1 - (rA ilast + Δη / 2)) = Δη / 2 := by ring
    rw [heq, abs_of_pos (by positivity)]
  · intro i
    have hri := hrate_in i
    dsimp [q, q', w]
    exact ⟨div_mul_cancel₀ _ hri.1.ne', div_mul_cancel₀ _ hri.2.2.1.ne'⟩
  · intro N T variance hv α₀ β₀ hab Ev hEv herr0 herr1
    have hw_nn : ∀ i, 0 ≤ w i := fun _ => by dsimp [w]; positivity
    have hw_sum : ∑ i : Fin K, w i = W := by
      dsimp [w]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKpos.ne']
    have hrA_abs : ∀ i, |rA i| ≤ r_max := fun i => by
      rw [abs_of_pos (hrA_bd i).1]; exact (hrA_bd i).2
    have hrB_abs : ∀ i, |rB i| ≤ r_max := fun i => by
      rw [abs_of_pos (hrB_bd i).1]; exact (hrB_bd i).2
    have hkA : ∀ m, cohortKernel q rate m = mgKernel univ w rA 0 1 m := fun m => by
      unfold cohortKernel mgKernel
      refine sum_congr rfl (fun i _ => ?_)
      have hri := hrate_in i
      dsimp [q, w, rate]
      rw [div_mul_cancel₀ _ (sub_ne_zero_of_ne (by linarith [hrA_bd i])),
          show (1 : ℝ) - (1 - rA i) = 0 + 1 * rA i by ring]
    have hkB : ∀ m, cohortKernel q' rate' m = mgKernel univ w rB 0 1 m := fun m => by
      unfold cohortKernel mgKernel
      refine sum_congr rfl (fun i _ => ?_)
      have hri := hrate_in i
      dsimp [q', w, rate']
      rw [div_mul_cancel₀ _ (sub_ne_zero_of_ne (by linarith [hrB_bd i])),
          show (1 : ℝ) - (1 - rB i) = 0 + 1 * rB i by ring]
    let K1 := W / (1 - r_max)
    have hK1_gen : ∀ (r_vec : Fin K → ℝ), (∀ i, 0 ≤ r_vec i ∧ r_vec i ≤ r_max) →
        ∀ n, ∑ m ∈ range n, |mgKernel univ w r_vec 0 1 m| ≤ K1 := fun r_vec hrv n => by
      have hgeom : ∑ m ∈ range n, r_max ^ m ≤ 1 / (1 - r_max) := by
        have h1 := geom_sum_mul_neg r_max n
        have hnn : 0 ≤ r_max ^ n := pow_nonneg hrm0 n
        exact (le_div_iff₀ h1rm).mpr (by nlinarith)
      calc ∑ m ∈ range n, |mgKernel univ w r_vec 0 1 m|
          ≤ ∑ m ∈ range n, W * r_max ^ m := by
            refine sum_le_sum (fun m _ => ?_)
            unfold mgKernel
            simp_rw [zero_add, one_mul]
            calc |∑ i : Fin K, w i * r_vec i ^ m|
                ≤ ∑ i : Fin K, |w i * r_vec i ^ m| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin K, w i * r_max ^ m := by
                  refine sum_le_sum (fun i _ => ?_)
                  rw [abs_mul, abs_of_nonneg (hw_nn i), abs_pow, abs_of_nonneg (hrv i).1]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hrv i).1 (hrv i).2 m) (hw_nn i)
              _ = (∑ i : Fin K, w i) * r_max ^ m := by rw [← sum_mul]
              _ = W * r_max ^ m := by rw [hw_sum]
        _ = W * ∑ m ∈ range n, r_max ^ m := by rw [← mul_sum]
        _ ≤ W * (1 / (1 - r_max)) := mul_le_mul_of_nonneg_left hgeom hW.le
        _ = K1 := by dsimp [K1]; ring
    have hK1A : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
      simp_rw [hkA]
      exact hK1_gen rA (fun i => ⟨(hrA_bd i).1.le, (hrA_bd i).2⟩) n
    have hK1B : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
      simp_rw [hkB]
      exact hK1_gen rB (fun i => ⟨(hrB_bd i).1.le, (hrB_bd i).2⟩) n
    have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ C_ker * Δη := fun n => by
      have hterm : ∀ m, cohortKernel q rate m - cohortKernel q' rate' m =
          w ilast * (rA ilast ^ m - rB ilast ^ m) := fun m => by
        rw [hkA, hkB]
        unfold mgKernel
        simp_rw [zero_add, one_mul, ← sum_sub_distrib]
        rw [sum_eq_single ilast]
        · ring
        · intro i _ hi
          have heq : rB i = rA i := by dsimp [rB]; rw [if_neg hi]
          rw [heq]; ring
        · intro h; exact absurd (mem_univ ilast) h
      simp_rw [hterm, abs_mul, abs_of_nonneg (hw_nn ilast), ← mul_sum]
      have hpow := p1_geom_pow_diff_sum_le (rA ilast) (rB ilast) r_max
        (hrA_bd ilast).1.le (hrB_bd ilast).1.le (hrA_bd ilast).2 (hrB_bd ilast).2
        (by dsimp [r_max]; linarith [hmax]) n
      have hdiff : |rA ilast - rB ilast| = Δη / 2 := by
        dsimp [rB]; rw [if_pos rfl]
        have heq : rA ilast - (rA ilast + Δη / 2) = -(Δη / 2) := by ring
        rw [heq, abs_neg, abs_of_pos (by positivity)]
      rw [hdiff] at hpow
      calc w ilast * ∑ m ∈ range n, |rA ilast ^ m - rB ilast ^ m|
          ≤ w ilast * (Δη / 2 / (1 - r_max) ^ 2) := mul_le_mul_of_nonneg_left hpow (hw_nn ilast)
        _ = C_ker * Δη := by
            dsimp [w, C_ker]
            field_simp [hKpos.ne', h1rm.ne']
    have hH_B := p1_response_l1 a κ K1 s (cohortKernel q' rate') _ (p1_impulse_zero a κ q' rate')
      (p1_impulse_closed_loop_recursion a κ q' rate') hK1B hs hs1
    have hD_AB := p1_response_diff_l1 a κ K1 s (C_ker * Δη) (|κ| / (1 - s))
      (cohortKernel q rate) (cohortKernel q' rate') _ _
      (p1_impulse_zero a κ _ _) (p1_impulse_zero a κ _ _)
      (p1_impulse_closed_loop_recursion a κ _ _) (p1_impulse_closed_loop_recursion a κ _ _)
      hK1A hs hs1 hE hH_B
    have hD_val : |κ| * (C_ker * Δη) * (|κ| / (1 - s)) / (1 - s) = C_h * Δη := by
      dsimp [C_h]; ring
    have hl2_le : ∑ m ∈ range ((K + 1) * T),
        (p1TaggedJointProfile K T a κ q rate m - p1TaggedJointProfile K T a κ q' rate' m) ^ 2 ≤
        (C_joint * Δη) ^ 2 := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp; positivity
      rw [p1_taggedJointProfile_sum_sq K T hK hTpos]
      have hflow_elem : ∀ (i : Fin K) (t : ℕ),
          |q i * cohortImpulseMemory a κ q rate i t -
           q' i * cohortImpulseMemory a κ q' rate' i t| ≤
          ∑ u ∈ range (t + 1), w i * (rA i ^ (t - u) *
            |actualCohortImpulse a κ q rate u - actualCohortImpulse a κ q' rate' u| +
            |rA i ^ (t - u) - rB i ^ (t - u)| * |actualCohortImpulse a κ q' rate' u|) := by
        intro i t
        rw [p1_impulse_memory_closed a κ q rate i t, p1_impulse_memory_closed a κ q' rate' i t]
        have hqi : ∀ u, q i * (rate i * (1 - rate i) ^ (t - u) * actualCohortImpulse a κ q rate u) =
            w i * (rA i ^ (t - u) * actualCohortImpulse a κ q rate u) := fun u => by
          have hri := hrate_in i
          have hr1 : 1 - rate i = rA i := by dsimp [rate]; ring
          have hmul : q i * rate i = w i := div_mul_cancel₀ _ hri.1.ne'
          rw [hr1, ← mul_assoc, ← mul_assoc, hmul, mul_assoc]
        have hqi' : ∀ u, q' i * (rate' i * (1 - rate' i) ^ (t - u) * actualCohortImpulse a κ q' rate' u) =
            w i * (rB i ^ (t - u) * actualCohortImpulse a κ q' rate' u) := fun u => by
          have hri := hrate_in i
          have hr1' : 1 - rate' i = rB i := by dsimp [rate']; ring
          have hmul' : q' i * rate' i = w i := div_mul_cancel₀ _ hri.2.2.1.ne'
          rw [hr1', ← mul_assoc, ← mul_assoc, hmul', mul_assoc]
        rw [mul_sum, mul_sum]
        simp_rw [hqi, hqi', ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun u _ => ?_))
        have hid : w i * (rA i ^ (t - u) * actualCohortImpulse a κ q rate u) -
            w i * (rB i ^ (t - u) * actualCohortImpulse a κ q' rate' u) =
            w i * (rA i ^ (t - u) * (actualCohortImpulse a κ q rate u - actualCohortImpulse a κ q' rate' u) +
              (rA i ^ (t - u) - rB i ^ (t - u)) * actualCohortImpulse a κ q' rate' u) := by ring
        rw [hid, abs_mul, abs_of_nonneg (hw_nn i)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hw_nn i)
        · rw [abs_mul, abs_pow, abs_of_pos (hrA_bd i).1]
        · rw [abs_mul]
      have hsingle : W / (1 - r_max) * (C_h * Δη) +
          ∑ i : Fin K, w i * ((|κ| / (1 - s)) * (|rA i - rB i| / (1 - r_max) ^ 2)) ≤ C_flow * Δη := by
        have hs : ∑ i : Fin K, w i * ((|κ| / (1 - s)) * (|rA i - rB i| / (1 - r_max) ^ 2)) =
            w ilast * ((|κ| / (1 - s)) * ((Δη / 2) / (1 - r_max) ^ 2)) := by
          rw [sum_eq_single ilast]
          · dsimp [rB]; rw [if_pos rfl]
            have heq : |rA ilast - (rA ilast + Δη / 2)| = Δη / 2 := by
              rw [show rA ilast - (rA ilast + Δη / 2) = -(Δη / 2) by ring, abs_neg,
                  abs_of_pos (by positivity)]
            rw [heq]
          · intro i _ hi
            have heq : rB i = rA i := by dsimp [rB]; rw [if_neg hi]
            rw [heq, sub_self, abs_zero]; ring
          · intro h; exact absurd (mem_univ ilast) h
        rw [hs]
        dsimp [C_flow, w]
        apply le_of_eq
        field_simp [hKpos.ne', h1s.ne', h1rm.ne']
      have hh_sub : ∑ u ∈ range T, |actualCohortImpulse a κ q rate u - actualCohortImpulse a κ q' rate' u| ≤
          C_h * Δη := by rw [← hD_val]; exact hD_AB T
      exact (p1_tagged_flow_l2_helper w rA rB (actualCohortImpulse a κ q rate) (actualCohortImpulse a κ q' rate')
        (fun i t => q i * cohortImpulseMemory a κ q rate i t)
        (fun i t => q' i * cohortImpulseMemory a κ q' rate' i t)
        r_max C_h C_flow C_joint Δη 0 (|κ| / (1 - s)) h1rm (by dsimp [r_max]; exact hmax)
        hw_nn hw_sum (fun i => (hrA_bd i).1.le) (fun i => (hrA_bd i).2)
        (fun i => (hrB_bd i).1.le) (fun i => (hrB_bd i).2)
        hflow_elem hh_sub (hH_B T) hsingle (by positivity) (by dsimp [C_flow]; positivity) rfl).2
    exact p1_tagged_kl_finish N ((K + 1) * T)
      (p1TaggedJointProfile K T a κ q rate) (p1TaggedJointProfile K T a κ q' rate')
      variance hv α₀ β₀ (C_joint * Δη) hab Ev hEv herr0 herr1 hl2_le

/-! ## 6. Lemma 7.9 (`lem:micro`): Primitive Sign Conditions, Kalman Interior Minimizer, and Cubic Taylor Remainder -/

/-- **Lemma 7.9(i) (Equilibrium impact sensitivity sign & welfare separation from primitives).**
Proves strictly positive impact sensitivity `dκ/dM > 0` from primitive parameters
`(abar, A, sF, sXi2, Λ0)` and derives `n_H < 0 < n_B` from the primitive private-benefit vs
shadow-externality ratio bounds. -/
theorem p1_micro_sign_condition_from_primitives
    (abar A sF sXi lam0 bH bB phiH phiB : ℝ)
    (ha0 : 0 ≤ abar) (ha1 : abar < 1) (hA : 0 < A) (hsF : 0 < sF) (hsXi : 0 < sXi)
    (hlam0 : 0 < lam0) (hdisc : abar + 2 * A * sF * sXi < 1)
    (hphiH : 0 < phiH) (hphiB : 0 < phiB)
    (hratioH : bH / phiH < lam0 * (p1_kappaMinus A sF sXi abar 1 ^ 2 *
        (abar + 2 * A * p1_kappaMinus A sF sXi abar 1 * sXi ^ 2) /
        Real.sqrt (p1_fragilityDisc A sF sXi abar 1)))
    (hratioB : lam0 * (p1_kappaMinus A sF sXi abar 1 ^ 2 *
        (abar + 2 * A * p1_kappaMinus A sF sXi abar 1 * sXi ^ 2) /
        Real.sqrt (p1_fragilityDisc A sF sXi abar 1)) < bB / phiB) :
    let lamExt := lam0 * (p1_kappaMinus A sF sXi abar 1 ^ 2 *
        (abar + 2 * A * p1_kappaMinus A sF sXi abar 1 * sXi ^ 2) /
        Real.sqrt (p1_fragilityDisc A sF sXi abar 1))
    0 < p1_fragilityDisc A sF sXi abar 1 ∧ 0 < p1_kappaMinus A sF sXi abar 1 ∧
      0 < lamExt ∧ bH - lamExt * phiH < 0 ∧ 0 < bB - lamExt * phiB := by
  intro lamExt
  have hdisc_pos : 0 < p1_fragilityDisc A sF sXi abar 1 :=
    (p1_fragility_discriminant_pos_iff A sF sXi abar 1 hA hsF hsXi ha1).mpr hdisc
  have hord := p1_fragility_quadratic_roots_ordered A sF sXi abar 1 hA hsF hsXi ha0 ha1 hdisc_pos
  have hk_pos : 0 < p1_kappaMinus A sF sXi abar 1 := hord.1
  have hsq_pos : 0 < Real.sqrt (p1_fragilityDisc A sF sXi abar 1) := Real.sqrt_pos.mpr hdisc_pos
  have hsens_pos : 0 < abar + 2 * A * p1_kappaMinus A sF sXi abar 1 * sXi ^ 2 := by positivity
  have hlamExt_pos : 0 < lamExt := by dsimp [lamExt]; positivity
  refine ⟨hdisc_pos, hk_pos, hlamExt_pos, ?_, ?_⟩
  · have := (div_lt_iff₀ hphiH).mp hratioH
    linarith
  · have := (lt_div_iff₀ hphiB).mp hratioB
    linarith

/-- Closed-form stationary Kalman forecast error variance `P(r)`, first derivative `P'(r)`,
and second derivative `P''(r)` on `(-1, 1)`. -/
noncomputable def p1KalmanVar (sz2 snu2 r : ℝ) : ℝ := (sz2 + (1 - r) ^ 2 * snu2) / (1 - r ^ 2)
noncomputable def p1KalmanVarDeriv (sz2 snu2 r : ℝ) : ℝ :=
  2 * r * sz2 / (1 - r ^ 2) ^ 2 - 2 * snu2 / (1 + r) ^ 2
noncomputable def p1KalmanVarSecondDeriv (sz2 snu2 r : ℝ) : ℝ :=
  2 * sz2 * (1 + 3 * r ^ 2) / (1 - r ^ 2) ^ 3 + 4 * snu2 / (1 + r) ^ 3

theorem p1KalmanVar_hasDerivAt (sz2 snu2 r : ℝ) (hr_lo : -1 < r) (hr_hi : r < 1) :
    HasDerivAt (p1KalmanVar sz2 snu2) (p1KalmanVarDeriv sz2 snu2 r) r := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x : ℝ => sz2 + (1 - x) ^ 2 * snu2) (-2 * (1 - r) * snu2) r := by
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - r) * (-1)) r := by
      have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
        simpa using (hasDerivAt_const r 1).fun_sub (hasDerivAt_id' r)
      exact (h0.pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const r sz2).fun_add (h1.mul_const snu2)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * r ^ 1) r := by
      simpa using hasDerivAt_pow 2 r
    exact ((hasDerivAt_const r 1).fun_sub hsq).congr_deriv (by norm_num)
  have hdiv := hnum.fun_div hden h1r2
  refine hdiv.congr_deriv ?_
  dsimp [p1KalmanVarDeriv]
  field_simp [h1r2, h1pr]
  ring

/-- **Lemma 7.9(ii) (Existence & uniqueness of interior Kalman minimizer `r₀ ∈ (0, 1)`).** -/
theorem p1_kalman_minimizer_exists_unique (sz2 snu2 : ℝ) (hsz : 0 < sz2) (hsnu : 0 < snu2) :
    ∃! r0 : ℝ, r0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p1KalmanVarDeriv sz2 snu2 r0 = 0 := by
  let num : ℝ → ℝ := fun r => r * sz2 - snu2 * (1 - r) ^ 2
  have hnum_cont : ContinuousOn num (Set.Icc (0 : ℝ) 1) := by
    dsimp [num]; fun_prop
  have hnum0 : num 0 < 0 := by dsimp [num]; nlinarith
  have hnum1 : 0 < num 1 := by dsimp [num]; nlinarith
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hnum_cont (Set.mem_Icc.mpr ⟨hnum0.le, hnum1.le⟩)
  rcases hivt with ⟨r0, hr0_icc, hr0_zero⟩
  have hr0_ioo : r0 ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 : r0 ≠ 0 := fun h => by rw [h] at hr0_zero; linarith
    have h1 : r0 ≠ 1 := fun h => by rw [h] at hr0_zero; linarith
    exact ⟨lt_of_le_of_ne hr0_icc.1 (Ne.symm h0), lt_of_le_of_ne hr0_icc.2 h1⟩
  have hderiv_iff : ∀ r ∈ Set.Ioo (0 : ℝ) 1, p1KalmanVarDeriv sz2 snu2 r = 0 ↔ num r = 0 := fun r hr => by
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
    have hid : p1KalmanVarDeriv sz2 snu2 r = 2 * num r / (1 - r ^ 2) ^ 2 := by
      dsimp [p1KalmanVarDeriv, num]
      field_simp [h1r2, h1pr]; ring
    rw [hid, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with h2 | hpow
      · linarith
      · exfalso; exact pow_ne_zero 2 h1r2 hpow
    · intro h; left; rw [h, mul_zero]
  have hmono : ∀ r1 r2 : ℝ, r1 ∈ Set.Icc (0 : ℝ) 1 → r2 ∈ Set.Icc (0 : ℝ) 1 → r1 < r2 →
      num r1 < num r2 := fun r1 r2 h1 h2 hlt => by
    dsimp [num]
    have hsq : (1 - r2) ^ 2 < (1 - r1) ^ 2 := by
      nlinarith [h1.1, h1.2, h2.1, h2.2, hlt]
    nlinarith [hsz, hsnu, hlt, hsq]
  refine ⟨r0, ⟨hr0_ioo, (hderiv_iff r0 hr0_ioo).mpr hr0_zero⟩, ?_⟩
  intro y ⟨hy_ioo, hy_zero⟩
  have hny : num y = 0 := (hderiv_iff y hy_ioo).mp hy_zero
  rcases lt_trichotomy y r0 with hlt | heq | hgt
  · exact absurd (hmono y r0 ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hr0_icc hlt) (by rw [hny, hr0_zero]; simp)
  · exact heq
  · exact absurd (hmono r0 y hr0_icc ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hgt) (by rw [hny, hr0_zero]; simp)

/-- **Lemma 7.9(ii) (Exact cubic Taylor remainder of plug-in Kalman profit loss).**
Since `Π(r₀) - Π(r) = (P(r) - P(r₀)) / (2 (κ + λ))`, for every compact `[r_min, r_max] ⊂ (0, 1)`
and critical point `P'(r₀) = 0`, the third-order Taylor remainder around `k₂ = P''(r₀) / (4(κ+λ))`
satisfies the exact global bound `|Π(r₀) - Π(r) - k₂ (r - r₀)²| ≤ C₃ |r - r₀|³` with explicit `C₃`. -/
theorem p1_kalman_profit_loss_taylor_cubic_bound
    (sz2 snu2 kappa lam r0 r r_min r_max : ℝ)
    (hsz : 0 ≤ sz2) (hsnu : 0 ≤ snu2) (hkl : 0 < kappa + lam)
    (hrmin : -1 < r_min) (hrmax : r_max < 1)
    (hr0_lo : r_min ≤ r0) (hr0_hi : r0 ≤ r_max)
    (hr_lo : r_min ≤ r) (hr_hi : r ≤ r_max)
    (hcrit : p1KalmanVarDeriv sz2 snu2 r0 = 0) :
    let piLoss : ℝ := (p1KalmanVar sz2 snu2 r - p1KalmanVar sz2 snu2 r0) / (2 * (kappa + lam))
    let k2 : ℝ := p1KalmanVarSecondDeriv sz2 snu2 r0 / (4 * (kappa + lam))
    let C3 : ℝ := (sz2 / (2 * (1 - r_max) ^ 4) + (sz2 + 4 * snu2) / (2 * (1 + r_min) ^ 4)) /
        (2 * (kappa + lam))
    0 ≤ k2 ∧ 0 ≤ C3 ∧ |piLoss - k2 * (r - r0) ^ 2| ≤ C3 * |r - r0| ^ 3 := by
  intro piLoss k2 C3
  have hr0_m1 : -1 < r0 := lt_of_lt_of_le hrmin hr0_lo
  have hr0_1 : r0 < 1 := lt_of_le_of_lt hr0_hi hrmax
  have hr_m1 : -1 < r := lt_of_lt_of_le hrmin hr_lo
  have hr_1 : r < 1 := lt_of_le_of_lt hr_hi hrmax
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1mr0 : 1 - r0 ≠ 0 := by linarith
  have h1pr0 : 1 + r0 ≠ 0 := by linarith
  have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1mr02 : 1 - r0 ^ 2 ≠ 0 := by nlinarith
  have hrem : p1KalmanVar sz2 snu2 r - p1KalmanVar sz2 snu2 r0 -
        p1KalmanVarDeriv sz2 snu2 r0 * (r - r0) -
        (p1KalmanVarSecondDeriv sz2 snu2 r0 / 2) * (r - r0) ^ 2 =
      (r - r0) ^ 3 * (sz2 / (2 * (1 - r) * (1 - r0) ^ 3) -
        (sz2 + 4 * snu2) / (2 * (1 + r) * (1 + r0) ^ 3)) := by
    dsimp [p1KalmanVar, p1KalmanVarDeriv, p1KalmanVarSecondDeriv]
    field_simp [h1mr, h1pr, h1mr0, h1pr0, h1mr2, h1mr02]
    ring
  rw [hcrit, zero_mul, sub_zero] at hrem
  have h1m_max : 0 < 1 - r_max := by linarith
  have h1p_min : 0 < 1 + r_min := by linarith
  have hk2_nn : 0 ≤ k2 := by
    dsimp [k2, p1KalmanVarSecondDeriv]
    have h1pr0p : 0 < 1 + r0 := by linarith
    have h1mr02p : 0 < 1 - r0 ^ 2 := by nlinarith
    positivity
  have hC3_nn : 0 ≤ C3 := by dsimp [C3]; positivity
  refine ⟨hk2_nn, hC3_nn, ?_⟩
  have hpi_eq : piLoss - k2 * (r - r0) ^ 2 =
      ((r - r0) ^ 3 * (sz2 / (2 * (1 - r) * (1 - r0) ^ 3) -
        (sz2 + 4 * snu2) / (2 * (1 + r) * (1 + r0) ^ 3))) / (2 * (kappa + lam)) := by
    dsimp [piLoss, k2]
    rw [← hrem]
    field_simp [hkl.ne']
    ring
  rw [hpi_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * (kappa + lam)), abs_mul, abs_pow]
  have hbrac : |sz2 / (2 * (1 - r) * (1 - r0) ^ 3) -
      (sz2 + 4 * snu2) / (2 * (1 + r) * (1 + r0) ^ 3)| ≤
      sz2 / (2 * (1 - r_max) ^ 4) + (sz2 + 4 * snu2) / (2 * (1 + r_min) ^ 4) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hposA : 0 ≤ sz2 / (2 * (1 - r) * (1 - r0) ^ 3) := by
        have hrp1 : 0 < 1 - r := by linarith
        have hr0p1 : 0 < 1 - r0 := by linarith
        exact div_nonneg hsz (mul_nonneg (mul_nonneg (by norm_num) hrp1.le) (pow_nonneg hr0p1.le 3))
      rw [abs_of_nonneg hposA]
      refine div_le_div_of_nonneg_left hsz (by positivity) ?_
      have h1 : 1 - r_max ≤ 1 - r := by linarith
      have h2 : 1 - r_max ≤ 1 - r0 := by linarith
      have hpow : (1 - r_max) ^ 3 ≤ (1 - r0) ^ 3 := pow_le_pow_left₀ h1m_max.le h2 3
      calc 2 * (1 - r_max) ^ 4 = 2 * (1 - r_max) * (1 - r_max) ^ 3 := by ring
        _ ≤ 2 * (1 - r) * (1 - r0) ^ 3 := by
            exact mul_le_mul (by linarith) hpow (by positivity) (by linarith)
    · have hposB : 0 ≤ (sz2 + 4 * snu2) / (2 * (1 + r) * (1 + r0) ^ 3) := by
        have hrp1 : 0 < 1 + r := by linarith
        have hr0p1 : 0 < 1 + r0 := by linarith
        exact div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hrp1.le) (pow_nonneg hr0p1.le 3))
      rw [abs_of_nonneg hposB]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h1 : 1 + r_min ≤ 1 + r := by linarith
      have h2 : 1 + r_min ≤ 1 + r0 := by linarith
      have hpow : (1 + r_min) ^ 3 ≤ (1 + r0) ^ 3 := pow_le_pow_left₀ h1p_min.le h2 3
      calc 2 * (1 + r_min) ^ 4 = 2 * (1 + r_min) * (1 + r_min) ^ 3 := by ring
        _ ≤ 2 * (1 + r) * (1 + r0) ^ 3 := by
            exact mul_le_mul (by linarith) hpow (by positivity) (by linarith)
  calc |r - r0| ^ 3 * |sz2 / (2 * (1 - r) * (1 - r0) ^ 3) -
          (sz2 + 4 * snu2) / (2 * (1 + r) * (1 + r0) ^ 3)| / (2 * (kappa + lam))
      ≤ |r - r0| ^ 3 * (sz2 / (2 * (1 - r_max) ^ 4) +
          (sz2 + 4 * snu2) / (2 * (1 + r_min) ^ 4)) / (2 * (kappa + lam)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbrac (pow_nonneg (abs_nonneg _) 3))
          (by positivity)
    _ = C3 * |r - r0| ^ 3 := by dsimp [C3]; ring



