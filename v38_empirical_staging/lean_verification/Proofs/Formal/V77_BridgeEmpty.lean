import Mathlib
import Proofs.Formal.V77_KinkBound

/-!
# Where momentum stays out (`S-bridge_prop_empty`)

Formalization of Proposition `bridge_prop_empty` ("Where momentum stays out") from
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` (lines 4088–4103).

This file proves both parts (i) and (ii):

* **Part (i)** (no fee, linear system with single exponential averages):
  - `kernel`, `impulse`: the feedback kernel $k_m = \sum_i q_i (1 - r_i) r_i^m$ and unit-shock
    impulse response $h_t$.
  - `stateMat`, `stateMat_isHermitian`, `stateMat_posSemidef`, `one_sub_stateMat_posDef`,
    `stateMat_eigenvalues_mem`: the symmetric matrix $M$ on `Option I` satisfies $0 \preceq M \prec I$.
  - `impulse_eq_stateMat_pow`: $h_t = \kappa (M^t)_{00}$.
  - `impulse_spectral`: $h_t = \kappa \sum_k p_k \lambda_k^t$ with $0 \le \lambda_k < 1$,
    $p_k \ge 0$, $\sum_k p_k = 1$.
  - `autocov`, `autocov_spectral`: $C_k = v \sum'_{j} h_j h_{j+k} = \sum_b \mu_b \lambda_b^k$ with
    $\mu_b \ge 0$ and $\mu_b = 0 \iff p_b = 0$.
  - `grossMarginalProfit`, `grossMarginalProfit_spectral`:
    $(1 - r_0) \sum'_m r_0^m (C_{m+2} - C_{m+1})
      = -(1 - r_0) \sum_b \mu_b \frac{\lambda_b (1 - \lambda_b)}{1 - r_0 \lambda_b}$.
  - `prop_empty_i`: gross marginal profit is $\le 0$, and equals $0$ iff $C_k = 0$ for all $k \ge 1$
    (equivalently $h_t = 0$ for all $t \ge 1$).

* **Part (ii)** (under the fee, no feedback unit active, independent bounded symmetric shocks):
  - `restMap`, `driftMap`: $A(x) = x - \kappa \sum_j \varphi_j \sigma_{d_j}(x)$ (odd, nondecreasing)
    and $g(x) = -\kappa \sum_j \varphi_j \sigma_{d_j}(x)$ (odd, nonincreasing).
  - `harris_1d`, `harris_pi`: Harris's inequality for bounded measurable coordinatewise
    nondecreasing / nonincreasing functions on a finite product of probability measures.
  - `pathX`, `pathY`: pricing error and momentum average paths from rest as functions of
    the shock vector `Fin n → ℝ`, proved odd, coordinatewise nondecreasing, continuous, and bounded
    on bounded shock supports.
  - `prop_empty_ii_from_rest`: from rest, for every date `t` and every `r₀ ∈ [0, 1)`,
    $\mathbb{E}[y^\circ_t (g(x_{t+1}) + \kappa w_{t+2})] \le 0$.
  - `driftMap_integral_nonpos`, `expected_gain_sign`, `prop_empty_ii_stationary`:
    for any integrable signal `s` and measurable `x` with `s x ≥ 0`, independent of symmetric
    integrable `w_{t+1}` and mean-zero integrable `w_{t+2}`,
    $\mathbb{E}[s (g(A(x) + \kappa w_{t+1}) + \kappa w_{t+2})] \le 0$.

Differences from print:
* In (i), the theorem starts from the unit-shock impulse response `impulse` and its
  autocovariance `autocov` and gross marginal profit `grossMarginalProfit` (the linear Wold
  expansion $x_t = \sum_{j \ge 0} h_j w_{t-j}$ of the stationary solution under uncorrelated
  mean-zero shocks with variance $v \in (0, \infty)$ and the martingale-fundamental step
  $\mathbb{E}[p^*_{t+1} - p^*_t \mid \mathcal{F}_t] = 0$ are not constructed as an $L^2$ stochastic
  process separately).
* In (ii), independence of shocks is modeled explicitly as a product measure (`Measure.pi` for
  from-rest and `ν.prod (μ₁.prod μ₂)` for the stationary law), boundedness of shocks is given as
  `∀ ω, |ω| ≤ wbar` a.e. (`∀ᵐ x ∂μ, |x| ≤ wbar`), and the martingale fundamental increment
  $p^*_{t+2} - p^*_{t+1}$ is dropped after noting its conditional mean is zero.
* In (ii) from-rest, `pathY` is initialized from rest (`y^\circ_{-1} = 0`, `x_0 = 0`).
* In (ii) stationary, `w_{t+1}` is assumed integrable (as well as symmetric) and `w_{t+2}` integrable
  with mean zero, and we assume integrability of `s`, `s * x` (and `s * g(A(x) + κ w_{t+1})` follows
  from linear growth of `g` if `s * x` is integrable).
-/

open Finset Filter Topology MeasureTheory V77KinkBound
open scoped Matrix BigOperators ENNReal

namespace V77BridgeEmpty

/-! ## Part (i): Linear no-fee system -/

section PartI

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]

/-- The feedback kernel $k_m = \sum_i q_i (1 - r_i) r_i^m$. -/
def kernel (q r : I → ℝ) (m : ℕ) : ℝ :=
  ∑ i, q i * (1 - r i) * (r i) ^ m

/-- The unit-shock impulse response $h_t$ of the linear no-fee system:
$h_0 = \kappa$ and $h_{t+1} = a h_t + \kappa \sum_{m=0}^{t} k_m h_{t-m}$
where $a = 1 - \kappa \sum_j \varphi_j$. -/
def impulse (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) : ℕ → ℝ
  | 0 => κ
  | t + 1 =>
    (1 - κ * ∑ j, φ j) * impulse κ φ q r t +
      κ * ∑ m ∈ Finset.range (t + 1), kernel q r m * impulse κ φ q r (t - m)

/-- Off-diagonal squared coupling $c_i = \kappa q_i (1 - r_i) r_i$.
When $r_i = 0$ this is $0$, so `Option I` handles all units uniformly. -/
def cCoeff (κ : ℝ) (q r : I → ℝ) (i : I) : ℝ :=
  κ * q i * (1 - r i) * r i

omit [DecidableEq I] in
lemma cCoeff_nonneg {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (i : I) :
    0 ≤ cCoeff κ q r i := by
  unfold cCoeff
  have h1 : 0 ≤ 1 - r i := by linarith [(hr i).2]
  have h2 := h.hκ.le
  have h3 := (h.hq i).le
  have h4 := (hr i).1
  positivity

/-- Symmetric state matrix $M$ on `Option I`:
$M_{0,0} = c = a + \kappa k_0$, $M_{0,i} = M_{i,0} = \sqrt{c_i}$,
$M_{i,i} = r_i$, and $0$ elsewhere. -/
noncomputable def stateMat (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) :
    Matrix (Option I) (Option I) ℝ
  | none, none => (1 - κ * ∑ j, φ j) + κ * kernel q r 0
  | none, some i => Real.sqrt (cCoeff κ q r i)
  | some i, none => Real.sqrt (cCoeff κ q r i)
  | some i, some j => if i = j then r i else 0

lemma stateMat_isHermitian (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) :
    (stateMat κ φ q r).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp only [stateMat, Matrix.conjTranspose_apply, star_trivial]
  rename_i i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Quadratic form of `stateMat`. -/
lemma stateMat_quad (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (z : Option I → ℝ) :
    dotProduct z ((stateMat κ φ q r).mulVec z) =
      ((1 - κ * ∑ j, φ j) + κ * kernel q r 0) * (z none) ^ 2 +
        2 * z none * ∑ i, Real.sqrt (cCoeff κ q r i) * z (some i) +
        ∑ i, r i * (z (some i)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, stateMat,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 :
      ∑ i : I, z (some i) * (Real.sqrt (cCoeff κ q r i) * z none) =
        ∑ i : I, z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 :
      ∑ i : I, z (some i) * (r i * z (some i)) =
        ∑ i : I, r i * (z (some i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have h3 :
      ∑ i : I, 2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) =
        2 * ∑ i : I, z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3]
  ring

/-- $M \succeq 0$: every quadratic form $z^\top M z \ge 0$, via completion of the square. -/
lemma stateMat_quad_nonneg {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (z : Option I → ℝ) :
    0 ≤ dotProduct z ((stateMat κ φ q r).mulVec z) := by
  rw [stateMat_quad]
  have hsq : ∀ i : I,
      0 ≤ κ * q i * (1 - r i) * (z none) ^ 2 +
        2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
        r i * (z (some i)) ^ 2 := by
    intro i
    have hci := cCoeff_nonneg h hr i
    by_cases hri : r i = 0
    · have hci0 : cCoeff κ q r i = 0 := by simp [cCoeff, hri]
      simp only [hri, hci0, Real.sqrt_zero, zero_mul, mul_zero, add_zero, sub_zero]
      have h2 := h.hκ.le
      have h3 := (h.hq i).le
      positivity
    · have hpos : 0 < r i := lt_of_le_of_ne (hr i).1 (Ne.symm hri)
      have hsqrt_sq : (Real.sqrt (cCoeff κ q r i)) ^ 2 = κ * q i * (1 - r i) * r i := by
        rw [Real.sq_sqrt hci]; rfl
      have hcomp :
          κ * q i * (1 - r i) * (z none) ^ 2 +
            2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
            r i * (z (some i)) ^ 2 =
          r i * (z (some i) + Real.sqrt (cCoeff κ q r i) / r i * z none) ^ 2 := by
        have hsq' : Real.sqrt (cCoeff κ q r i) ^ 2 = κ * q i * (1 - r i) * r i := hsqrt_sq
        have hstep :
            r i * (z (some i) + Real.sqrt (cCoeff κ q r i) / r i * z none) ^ 2 =
              r i * (z (some i)) ^ 2 +
                2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
                Real.sqrt (cCoeff κ q r i) ^ 2 / r i * (z none) ^ 2 := by
          field_simp [hri]; ring
        rw [hstep, hsq']
        field_simp [hri]
        ring
      rw [hcomp]
      exact mul_nonneg hpos.le (sq_nonneg _)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hsq i
  have hkernel0 : κ * kernel q r 0 = ∑ i : I, κ * q i * (1 - r i) := by
    simp [kernel, Finset.mul_sum, mul_assoc]
  have hrewrite :
      ((1 - κ * ∑ j, φ j) + κ * kernel q r 0) * (z none) ^ 2 +
        2 * z none * ∑ i, Real.sqrt (cCoeff κ q r i) * z (some i) +
        ∑ i, r i * (z (some i)) ^ 2 =
      (1 - κ * ∑ j, φ j) * (z none) ^ 2 +
        ∑ i : I, (κ * q i * (1 - r i) * (z none) ^ 2 +
          2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
          r i * (z (some i)) ^ 2) := by
    rw [hkernel0]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_mul, mul_assoc]
    ring
  rw [hrewrite]
  have ha0 : 0 ≤ (1 - κ * ∑ j, φ j) * (z none) ^ 2 := by
    exact mul_nonneg h.ha (sq_nonneg _)
  linarith

/-- $I - M \succ 0$: $z^\top (I - M) z > 0$ for all $z \ne 0$, via completion of the square. -/
lemma one_sub_stateMat_quad_pos {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) {z : Option I → ℝ} (hz : z ≠ 0) :
    0 < dotProduct z ((1 - stateMat κ φ q r).mulVec z) := by
  have hdot : dotProduct z ((1 - stateMat κ φ q r).mulVec z) =
      ((z none) ^ 2 + ∑ i, (z (some i)) ^ 2) - dotProduct z ((stateMat κ φ q r).mulVec z) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp [dotProduct, Fintype.sum_option, sq]
  rw [hdot, stateMat_quad]
  have hsq : ∀ i : I,
      0 ≤ κ * q i * r i * (z none) ^ 2 -
        2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
        (1 - r i) * (z (some i)) ^ 2 := by
    intro i
    have hci := cCoeff_nonneg h hr i
    have hpos : 0 < 1 - r i := by linarith [(hr i).2]
    have hne : 1 - r i ≠ 0 := hpos.ne'
    have hsqrt_sq : (Real.sqrt (cCoeff κ q r i)) ^ 2 = κ * q i * (1 - r i) * r i := by
      rw [Real.sq_sqrt hci]; rfl
    have hcomp :
        κ * q i * r i * (z none) ^ 2 -
          2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
          (1 - r i) * (z (some i)) ^ 2 =
        (1 - r i) * (z (some i) - Real.sqrt (cCoeff κ q r i) / (1 - r i) * z none) ^ 2 := by
      have hsq' : Real.sqrt (cCoeff κ q r i) ^ 2 = κ * q i * (1 - r i) * r i := hsqrt_sq
      have hstep :
          (1 - r i) * (z (some i) - Real.sqrt (cCoeff κ q r i) / (1 - r i) * z none) ^ 2 =
            (1 - r i) * (z (some i)) ^ 2 -
              2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
              Real.sqrt (cCoeff κ q r i) ^ 2 / (1 - r i) * (z none) ^ 2 := by
        field_simp [hne]; ring
      rw [hstep, hsq']
      field_simp [hne]
      ring
    rw [hcomp]
    positivity
  have hgap : 0 < κ * (∑ j, φ j - ∑ i, q i) := mul_pos h.hκ (by linarith [h.hlt])
  have hdecomp :
      ((z none) ^ 2 + ∑ i, (z (some i)) ^ 2) -
        (((1 - κ * ∑ j, φ j) + κ * kernel q r 0) * (z none) ^ 2 +
          2 * z none * ∑ i, Real.sqrt (cCoeff κ q r i) * z (some i) +
          ∑ i, r i * (z (some i)) ^ 2) =
      κ * (∑ j, φ j - ∑ i, q i) * (z none) ^ 2 +
        ∑ i : I, (κ * q i * r i * (z none) ^ 2 -
          2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
          (1 - r i) * (z (some i)) ^ 2) := by
    have hsum_q : κ * ∑ i, q i = ∑ i : I, (κ * q i * (1 - r i) + κ * q i * r i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hkernel0 : κ * kernel q r 0 = ∑ i : I, κ * q i * (1 - r i) := by
      simp [kernel, Finset.mul_sum, mul_assoc]
    have hqr : ∑ i : I, κ * (q i * (r i * (z none) ^ 2)) = (∑ i : I, κ * (q i * r i)) * (z none) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      hkernel0, mul_sub, hsum_q, sub_mul, add_mul, mul_assoc, one_mul]
    rw [hqr]
    ring
  rw [hdecomp]
  have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hsq i
  by_cases hz0 : z none = 0
  · have ⟨i, hi⟩ : ∃ i : I, z (some i) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz
      ext a
      cases a with
      | none => exact hz0
      | some i => exact hall i
    have hterm_pos : 0 < κ * q i * r i * (z none) ^ 2 -
        2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
        (1 - r i) * (z (some i)) ^ 2 := by
      simp only [hz0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, zero_add]
      exact mul_pos (by linarith [(hr i).2]) (sq_pos_of_ne_zero hi)
    have hsum_pos : 0 < ∑ i : I, (κ * q i * r i * (z none) ^ 2 -
        2 * z none * (Real.sqrt (cCoeff κ q r i) * z (some i)) +
        (1 - r i) * (z (some i)) ^ 2) :=
      Finset.sum_pos' (fun j _ => hsq j) ⟨i, Finset.mem_univ i, hterm_pos⟩
    simpa [hz0] using hsum_pos
  · have hfirst_pos : 0 < κ * (∑ j, φ j - ∑ i, q i) * (z none) ^ 2 :=
      mul_pos hgap (sq_pos_of_ne_zero hz0)
    linarith

/-- Every eigenvalue of `stateMat` lies in $[0, 1)$. -/
lemma stateMat_eigenvalues_mem {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (k : Option I) :
    0 ≤ (stateMat_isHermitian κ φ q r).eigenvalues k ∧
      (stateMat_isHermitian κ φ q r).eigenvalues k < 1 := by
  set hM := stateMat_isHermitian κ φ q r
  set v : Option I → ℝ := (hM.eigenvectorBasis k).ofLp
  have hv_norm : dotProduct v v = 1 := by
    have h1 := hM.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : ∑ a : Option I, (v a) ^ 2 = 1 := by
      have h2 := congrArg (fun x : ℝ => x ^ 2) h1
      simp only [one_pow] at h2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    simpa [dotProduct, sq] using hsq
  have hv_ne : v ≠ 0 := by
    intro h0
    simp [h0] at hv_norm
  have heig : (stateMat κ φ q r).mulVec v = hM.eigenvalues k • v := by
    exact hM.mulVec_eigenvectorBasis k
  have hquad : dotProduct v ((stateMat κ φ q r).mulVec v) = hM.eigenvalues k := by
    rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  constructor
  · rw [← hquad]
    exact stateMat_quad_nonneg h hr v
  · have hpos := one_sub_stateMat_quad_pos h hr hv_ne
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_norm, hquad] at hpos
    linarith

/-- State vector $u_t$ satisfying $u_{t+1} = M u_t$ with $u_0 = \kappa e_{\mathrm{none}}$. -/
noncomputable def stateVec (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (t : ℕ) : Option I → ℝ
  | none => impulse κ φ q r t
  | some i =>
    Real.sqrt (cCoeff κ q r i) *
      ∑ m ∈ Finset.range t, (r i) ^ m * impulse κ φ q r (t - 1 - m)

lemma stateVec_zero (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) :
    stateVec κ φ q r 0 = κ • Pi.single none 1 := by
  ext a
  cases a <;> simp [stateVec, impulse]

lemma stateMat_mulVec_stateVec {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (t : ℕ) :
    (stateMat κ φ q r).mulVec (stateVec κ φ q r t) = stateVec κ φ q r (t + 1) := by
  ext a
  cases a with
  | none =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, stateMat, stateVec, impulse]
    have hsqrt_sq : ∀ i : I,
        Real.sqrt (cCoeff κ q r i) * Real.sqrt (cCoeff κ q r i) =
          κ * q i * (1 - r i) * r i := fun i => by
      rw [Real.mul_self_sqrt (cCoeff_nonneg h hr i)]; rfl
    have hterm :
        ∑ i : I, Real.sqrt (cCoeff κ q r i) *
          (Real.sqrt (cCoeff κ q r i) *
            ∑ m ∈ Finset.range t, (r i) ^ m * impulse κ φ q r (t - 1 - m)) =
        κ * ∑ m ∈ Finset.range t, kernel q r (m + 1) * impulse κ φ q r (t - 1 - m) := by
      trans ∑ i : I, ∑ m ∈ Finset.range t,
          κ * (q i * (1 - r i) * (r i) ^ (m + 1) * impulse κ φ q r (t - 1 - m))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hsqrt_sq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      · rw [Finset.sum_comm]
        simp only [kernel, Finset.sum_mul, Finset.mul_sum]
    rw [hterm]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hcongr : ∑ m ∈ Finset.range t, kernel q r (m + 1) * impulse κ φ q r (t - 1 - m) =
        ∑ m ∈ Finset.range t, kernel q r (m + 1) * impulse κ φ q r (t - (m + 1)) :=
      Finset.sum_congr rfl fun m _ => by rw [show t - 1 - m = t - (m + 1) by omega]
    rw [hcongr]
    ring
  | some i =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, stateMat, stateVec,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel_right]
    have hsum :
        r i * (Real.sqrt (cCoeff κ q r i) *
          ∑ m ∈ Finset.range t, (r i) ^ m * impulse κ φ q r (t - 1 - m)) =
        Real.sqrt (cCoeff κ q r i) *
          ∑ m ∈ Finset.range t, (r i) ^ (m + 1) * impulse κ φ q r (t - (m + 1)) := by
      rw [← mul_assoc, mul_comm (r i), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show t - 1 - m = t - (m + 1) by omega]
      ring
    rw [hsum]
    simp only [show ∀ x, r i ^ (x + 1) = r i * r i ^ x by intro x; ring]
    ring

lemma stateVec_eq_pow {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (t : ℕ) :
    stateVec κ φ q r t = ((stateMat κ φ q r) ^ t).mulVec (κ • Pi.single none 1) := by
  induction t with
  | zero => simp [stateVec_zero]
  | succ t ih =>
    rw [← stateMat_mulVec_stateVec h hr t, ih, Matrix.mulVec_mulVec, pow_succ']

/-- $h_t = \kappa (M^t)_{00}$. -/
theorem impulse_eq_stateMat_pow {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (t : ℕ) :
    impulse κ φ q r t = κ * ((stateMat κ φ q r) ^ t) none none := by
  have h1 := congrFun (stateVec_eq_pow h hr t) none
  simp only [stateVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one] at h1
  exact h1

/-- Spectral representation of the impulse response:
$h_t = \kappa \sum_k p_k \lambda_k^t$ with $0 \le \lambda_k < 1$, $p_k \ge 0$, $\sum_k p_k = 1$. -/
theorem impulse_spectral {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    ∃ (lam p : Option I → ℝ),
      (∀ k, 0 ≤ lam k ∧ lam k < 1) ∧
      (∀ k, 0 ≤ p k) ∧
      (∑ k, p k = 1) ∧
      (∀ t : ℕ, impulse κ φ q r t = κ * ∑ k, p k * (lam k) ^ t) := by
  classical
  set hM := stateMat_isHermitian κ φ q r
  set U : Matrix (Option I) (Option I) ℝ := (hM.eigenvectorUnitary : Matrix (Option I) (Option I) ℝ)
  set lam : Option I → ℝ := hM.eigenvalues
  set p : Option I → ℝ := fun k => (U none k) ^ 2
  have hUU : U * Uᵀ = 1 := by
    have hmem := hM.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff] at hmem
    have h1 : (hM.eigenvectorUnitary : Matrix (Option I) (Option I) ℝ) *
        star (hM.eigenvectorUnitary : Matrix (Option I) (Option I) ℝ) = 1 := hmem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hspec : stateMat κ φ q r = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hM.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hU_inv : Uᵀ * U = 1 := by
    have hmem := hM.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff'] at hmem
    have h1 : star (hM.eigenvectorUnitary : Matrix (Option I) (Option I) ℝ) *
        (hM.eigenvectorUnitary : Matrix (Option I) (Option I) ℝ) = 1 := hmem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hpow : ∀ t : ℕ, (stateMat κ φ q r) ^ t = U * Matrix.diagonal (fun k => (lam k) ^ t) * Uᵀ := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUU]
    | succ t ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun k => (lam k) ^ t) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
          = U * Matrix.diagonal (fun k => (lam k) ^ t) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => (lam k) ^ t) * Matrix.diagonal lam) * Uᵀ := by
              rw [hU_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (lam k) ^ (t + 1)) * Uᵀ := by
              congr 1; congr 1
              rw [Matrix.diagonal_mul_diagonal]
              ext i j; simp [Matrix.diagonal_apply, pow_succ]
  have hp_sum : ∑ k : Option I, p k = 1 := by
    have h1 := congrFun (congrFun hUU none) none
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    simpa [p, sq] using h1
  refine ⟨lam, p, fun k => stateMat_eigenvalues_mem h hr k, fun k => sq_nonneg _, hp_sum, ?_⟩
  intro t
  rw [impulse_eq_stateMat_pow h hr t, hpow t]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [p, sq]
  ring

/-- Autocovariance $C_k = v \sum'_{j \ge 0} h_j h_{j+k}$. -/
noncomputable def autocov (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (v : ℝ) (k : ℕ) : ℝ :=
  v * ∑' j : ℕ, impulse κ φ q r j * impulse κ φ q r (j + k)

/-- Gross marginal profit of a momentum rule $y^\circ_t = r_0 y^\circ_{t-1} + (1 - r_0) x_t$:
$(1 - r_0) \sum'_{m \ge 0} r_0^m (C_{m+2} - C_{m+1})$. -/
noncomputable def grossMarginalProfit (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (v r₀ : ℝ) : ℝ :=
  (1 - r₀) * ∑' m : ℕ, r₀ ^ m * (autocov κ φ q r v (m + 2) - autocov κ φ q r v (m + 1))

/-- Spectral form of `autocov` from a spectral representation of `impulse`. -/
lemma autocov_eq_spectral {α : Type*} [Fintype α] {h : ℕ → ℝ} {lam p : α → ℝ} {κ v : ℝ}
    (hlam : ∀ k, 0 ≤ lam k ∧ lam k < 1)
    (hh : ∀ t, h t = κ * ∑ k, p k * (lam k) ^ t) (k : ℕ) :
    v * (∑' j : ℕ, h j * h (j + k)) =
      ∑ b : α, (v * κ ^ 2 * p b * ∑ a : α, p a / (1 - lam a * lam b)) * (lam b) ^ k := by
  have hprod : ∀ a b : α, 0 ≤ lam a * lam b ∧ lam a * lam b < 1 := fun a b =>
    ⟨mul_nonneg (hlam a).1 (hlam b).1, by nlinarith [(hlam a).1, (hlam a).2, (hlam b).1, (hlam b).2]⟩
  have hterm : ∀ j : ℕ, h j * h (j + k) =
      ∑ a : α, ∑ b : α, κ ^ 2 * p a * p b * (lam b) ^ k * (lam a * lam b) ^ j := by
    intro j
    rw [hh j, hh (j + k)]
    have h1 : (∑ a : α, p a * (lam a) ^ j) * (∑ b : α, p b * (lam b) ^ (j + k)) =
        ∑ a : α, ∑ b : α, p a * p b * (lam b) ^ k * (lam a * lam b) ^ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add, mul_pow]
      ring
    calc κ * (∑ a, p a * (lam a) ^ j) * (κ * ∑ b, p b * (lam b) ^ (j + k))
        = κ ^ 2 * ((∑ a, p a * (lam a) ^ j) * (∑ b, p b * (lam b) ^ (j + k))) := by ring
      _ = κ ^ 2 * ∑ a, ∑ b, p a * p b * (lam b) ^ k * (lam a * lam b) ^ j := by rw [h1]
      _ = ∑ a, ∑ b, κ ^ 2 * p a * p b * (lam b) ^ k * (lam a * lam b) ^ j := by
          simp only [Finset.mul_sum, mul_assoc]
  have hsum_ab : ∀ a b : α,
      Summable (fun j : ℕ => κ ^ 2 * p a * p b * (lam b) ^ k * (lam a * lam b) ^ j) :=
    fun a b => (summable_geometric_of_lt_one (hprod a b).1 (hprod a b).2).mul_left _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · simp_rw [Summable.tsum_finsetSum (f := fun b j => κ ^ 2 * p _ * p b * (lam b) ^ k * (lam _ * lam b) ^ j)
      (fun b _ => hsum_ab _ b)]
    have heval : ∀ a b : α,
        ∑' j : ℕ, κ ^ 2 * p a * p b * (lam b) ^ k * (lam a * lam b) ^ j =
          κ ^ 2 * p a * p b * (lam b) ^ k / (1 - lam a * lam b) := fun a b => by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (hprod a b).1 (hprod a b).2, div_eq_mul_inv]
    simp_rw [heval]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro a _
    exact summable_sum fun b _ => hsum_ab a b

/-- **Proposition `bridge_prop_empty` (i)**:
Without a fee, in the stationary solution with uncorrelated mean-zero shocks of variance
$v \in (0, \infty)$, every momentum rule $y^\circ_t = r_0 y^\circ_{t-1} + (1 - r_0) x_t$
with $r_0 \in [0, 1)$ has gross marginal profit $\le 0$, and it equals $0$ if and only if
$x$ is uncorrelated over time ($C_k = 0$ for all $k \ge 1$, equivalently $h_t = 0$ for all $t \ge 1$). -/
theorem prop_empty_i {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ} {v r₀ : ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (hv : 0 < v) (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) :
    grossMarginalProfit κ φ q r v r₀ ≤ 0 ∧
      (grossMarginalProfit κ φ q r v r₀ = 0 ↔
        ∀ k : ℕ, 1 ≤ k → autocov κ φ q r v k = 0) ∧
      ((∀ k : ℕ, 1 ≤ k → autocov κ φ q r v k = 0) ↔
        ∀ t : ℕ, 1 ≤ t → impulse κ φ q r t = 0) := by
  obtain ⟨lam, p, hlam, hp, hpsum, hh⟩ := impulse_spectral h hr
  set μ : Option I → ℝ := fun b =>
    v * κ ^ 2 * p b * ∑ a : Option I, p a / (1 - lam a * lam b)
  have hdenom_pos : ∀ a b : Option I, 0 < 1 - lam a * lam b := fun a b => by
    nlinarith [(hlam a).1, (hlam a).2, (hlam b).1, (hlam b).2]
  have hS_pos : ∀ b : Option I, 0 < ∑ a : Option I, p a / (1 - lam a * lam b) := fun b => by
    have ⟨a, ha⟩ : ∃ a : Option I, 0 < p a := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a : Option I, p a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (hp a)
      linarith
    exact Finset.sum_pos' (fun a' _ => div_nonneg (hp a') (hdenom_pos a' b).le)
      ⟨a, Finset.mem_univ a, div_pos ha (hdenom_pos a b)⟩
  have hμ_nn : ∀ b, 0 ≤ μ b := fun b =>
    mul_nonneg (mul_nonneg (mul_nonneg hv.le (sq_nonneg κ)) (hp b)) (hS_pos b).le
  have hμ_zero_iff : ∀ b, μ b = 0 ↔ p b = 0 := fun b => by
    have hcoeff_pos : 0 < v * κ ^ 2 * ∑ a : Option I, p a / (1 - lam a * lam b) :=
      mul_pos (mul_pos hv (sq_pos_of_pos h.hκ)) (hS_pos b)
    constructor
    · intro h0
      have hmul : (v * κ ^ 2 * ∑ a : Option I, p a / (1 - lam a * lam b)) * p b = 0 := by
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left hcoeff_pos.ne'
    · intro h0; simp [μ, h0]
  have hC : ∀ k : ℕ, autocov κ φ q r v k = ∑ b : Option I, μ b * (lam b) ^ k := fun k => by
    unfold autocov
    exact autocov_eq_spectral hlam hh k
  have hrl_lt : ∀ b, 0 ≤ r₀ * lam b ∧ r₀ * lam b < 1 := fun b =>
    ⟨mul_nonneg hr₀.1 (hlam b).1, by nlinarith [hr₀.1, hr₀.2, (hlam b).1, (hlam b).2]⟩
  have hgm : grossMarginalProfit κ φ q r v r₀ =
      -(1 - r₀) * ∑ b : Option I, μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b)) := by
    unfold grossMarginalProfit
    have hdiff : ∀ m : ℕ,
        r₀ ^ m * (autocov κ φ q r v (m + 2) - autocov κ φ q r v (m + 1)) =
          ∑ b : Option I, (-(μ b * lam b * (1 - lam b))) * (r₀ * lam b) ^ m := by
      intro m
      rw [hC (m + 2), hC (m + 1), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add, pow_add, mul_pow]
      ring
    simp_rw [hdiff]
    rw [Summable.tsum_finsetSum]
    · have heval : ∀ b : Option I,
          ∑' m : ℕ, (-(μ b * lam b * (1 - lam b))) * (r₀ * lam b) ^ m =
            -(μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b))) := fun b => by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (hrl_lt b).1 (hrl_lt b).2]
        ring
      simp_rw [heval, Finset.sum_neg_distrib]
      ring
    · intro b _
      exact (summable_geometric_of_lt_one (hrl_lt b).1 (hrl_lt b).2).mul_left _
  have hterm_nn : ∀ b : Option I, 0 ≤ μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b)) := fun b =>
    mul_nonneg (hμ_nn b) (div_nonneg (mul_nonneg (hlam b).1 (by linarith [(hlam b).2]))
      (by linarith [(hrl_lt b).2]))
  have hle : grossMarginalProfit κ φ q r v r₀ ≤ 0 := by
    rw [hgm]
    have h1 : 0 ≤ 1 - r₀ := by linarith [hr₀.2]
    have h2 : 0 ≤ ∑ b : Option I, μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b)) :=
      Finset.sum_nonneg fun b _ => hterm_nn b
    nlinarith
  have h1r0 : 0 < 1 - r₀ := by linarith [hr₀.2]
  have h_all_zero :
      (grossMarginalProfit κ φ q r v r₀ = 0) ↔
        ∀ b : Option I, p b = 0 ∨ lam b = 0 := by
    rw [hgm]
    constructor
    · intro h0 b
      have hsum0 : ∑ b' : Option I, μ b' * (lam b' * (1 - lam b') / (1 - r₀ * lam b')) = 0 := by
        nlinarith
      have hb0 : μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hterm_nn b').1 hsum0 b (Finset.mem_univ b)
      rcases mul_eq_zero.1 hb0 with hμ0 | hfrac0
      · exact Or.inl ((hμ_zero_iff b).1 hμ0)
      · have hnum0 : lam b * (1 - lam b) = 0 :=
          (div_eq_zero_iff.1 hfrac0).resolve_right (by linarith [(hrl_lt b).2])
        exact Or.inr ((mul_eq_zero.1 hnum0).resolve_right (by linarith [(hlam b).2]))
    · intro hall
      have hsum0 : ∑ b : Option I, μ b * (lam b * (1 - lam b) / (1 - r₀ * lam b)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rcases hall b with hp0 | hl0
        · simp [(hμ_zero_iff b).2 hp0]
        · simp [hl0]
      simp [hsum0]
  have h_C_iff :
      (∀ k : ℕ, 1 ≤ k → autocov κ φ q r v k = 0) ↔
        ∀ b : Option I, p b = 0 ∨ lam b = 0 := by
    constructor
    · intro hC0 b
      have hC2 := hC0 2 (by norm_num)
      rw [hC 2] at hC2
      have hb0 : μ b * (lam b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => mul_nonneg (hμ_nn b') (sq_nonneg _)).1
          hC2 b (Finset.mem_univ b)
      rcases mul_eq_zero.1 hb0 with hμ0 | hl2
      · exact Or.inl ((hμ_zero_iff b).1 hμ0)
      · exact Or.inr (sq_eq_zero_iff.1 hl2)
    · intro hall k hk
      rw [hC k]
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases hall b with hp0 | hl0
      · simp [(hμ_zero_iff b).2 hp0]
      · simp [hl0, zero_pow (Nat.one_le_iff_ne_zero.1 hk)]
  have h_h_iff :
      (∀ t : ℕ, 1 ≤ t → impulse κ φ q r t = 0) ↔
        ∀ b : Option I, p b = 0 ∨ lam b = 0 := by
    constructor
    · intro hh0 b
      have hh2 := hh0 2 (by norm_num)
      rw [hh 2] at hh2
      have hsum0 : ∑ b' : Option I, p b' * (lam b') ^ 2 = 0 :=
        (mul_eq_zero.1 hh2).resolve_left h.hκ.ne'
      have hb0 : p b * (lam b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => mul_nonneg (hp b') (sq_nonneg _)).1
          hsum0 b (Finset.mem_univ b)
      exact (mul_eq_zero.1 hb0).imp id sq_eq_zero_iff.1
    · intro hall t ht
      rw [hh t]
      have hsum0 : ∑ b : Option I, p b * (lam b) ^ t = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rcases hall b with hp0 | hl0
        · simp [hp0]
        · simp [hl0, zero_pow (Nat.one_le_iff_ne_zero.1 ht)]
      simp [hsum0]
  exact ⟨hle, h_all_zero.trans h_C_iff.symm, h_C_iff.trans h_h_iff.symm⟩

end PartI

/-! ## Part (ii): Under the fee, no feedback unit active -/

section PartII

/-! ### Harris's inequality on finite product probability spaces -/

/-- 1D Harris / Chebyshev inequality: if `f` is monotone and `h` is antitone, both integrable
(along with `f * h`) under a probability measure `μ`, then `∫ f * h ≤ (∫ f) * (∫ h)`. -/
theorem harris_1d {μ : Measure ℝ} [IsProbabilityMeasure μ] {f h : ℝ → ℝ}
    (hf_mono : Monotone f) (hh_anti : Antitone h)
    (hf_int : Integrable f μ) (hh_int : Integrable h μ)
    (hfh_int : Integrable (fun x => f x * h x) μ) :
    ∫ x, f x * h x ∂μ ≤ (∫ x, f x ∂μ) * (∫ x, h x ∂μ) := by
  have hpt : ∀ p : ℝ × ℝ, (f p.1 - f p.2) * (h p.1 - h p.2) ≤ 0 := fun p => by
    rcases le_total p.1 p.2 with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hf_mono hle)) (sub_nonneg.2 (hh_anti hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hf_mono hle)) (sub_nonpos.2 (hh_anti hle))
  have hi1 : Integrable (fun p : ℝ × ℝ => f p.1 * h p.1) (μ.prod μ) :=
    hfh_int.comp_fst μ
  have hi2 : Integrable (fun p : ℝ × ℝ => f p.2 * h p.2) (μ.prod μ) :=
    hfh_int.comp_snd μ
  have hi3 : Integrable (fun p : ℝ × ℝ => f p.1 * h p.2) (μ.prod μ) :=
    hf_int.mul_prod hh_int
  have hi4 : Integrable (fun p : ℝ × ℝ => f p.2 * h p.1) (μ.prod μ) :=
    hh_int.mul_prod hf_int |>.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
  have hint_nonpos : ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (h p.1 - h p.2) ∂(μ.prod μ) ≤ 0 :=
    integral_nonpos hpt
  have hexp : ∀ p : ℝ × ℝ, (f p.1 - f p.2) * (h p.1 - h p.2) =
      (f p.1 * h p.1 + f p.2 * h p.2) - (f p.1 * h p.2 + f p.2 * h p.1) := fun _ => by ring
  simp_rw [hexp] at hint_nonpos
  have hint_sub : ∫ p : ℝ × ℝ, ((f p.1 * h p.1 + f p.2 * h p.2) - (f p.1 * h p.2 + f p.2 * h p.1)) ∂(μ.prod μ) =
      (∫ p : ℝ × ℝ, (f p.1 * h p.1 + f p.2 * h p.2) ∂(μ.prod μ)) -
      (∫ p : ℝ × ℝ, (f p.1 * h p.2 + f p.2 * h p.1) ∂(μ.prod μ)) :=
    integral_sub (hi1.add hi2) (hi3.add hi4)
  have hint_add1 : ∫ p : ℝ × ℝ, (f p.1 * h p.1 + f p.2 * h p.2) ∂(μ.prod μ) =
      (∫ p : ℝ × ℝ, f p.1 * h p.1 ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, f p.2 * h p.2 ∂(μ.prod μ)) :=
    integral_add hi1 hi2
  have hint_add2 : ∫ p : ℝ × ℝ, (f p.1 * h p.2 + f p.2 * h p.1) ∂(μ.prod μ) =
      (∫ p : ℝ × ℝ, f p.1 * h p.2 ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, f p.2 * h p.1 ∂(μ.prod μ)) :=
    integral_add hi3 hi4
  rw [hint_sub, hint_add1, hint_add2] at hint_nonpos
  have e1 : ∫ p : ℝ × ℝ, f p.1 * h p.1 ∂(μ.prod μ) = ∫ x, f x * h x ∂μ := by
    rw [integral_prod _ hi1]; simp
  have e2 : ∫ p : ℝ × ℝ, f p.2 * h p.2 ∂(μ.prod μ) = ∫ x, f x * h x ∂μ := by
    rw [integral_prod _ hi2]; simp
  have e3 : ∫ p : ℝ × ℝ, f p.1 * h p.2 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ x, h x ∂μ) :=
    integral_prod_mul f h
  have e4 : ∫ p : ℝ × ℝ, f p.2 * h p.1 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ x, h x ∂μ) := by
    rw [show (fun p : ℝ × ℝ => f p.2 * h p.1) = (fun p => h p.1 * f p.2) by ext p; ring,
      integral_prod_mul h f, mul_comm]
  linarith

/-- Finite-dimensional Harris's inequality on `Measure.pi μ` for bounded measurable functions:
if `f` is coordinatewise nondecreasing and `h` is coordinatewise nonincreasing, then
`∫ f * h ≤ (∫ f) * (∫ h)`. -/
theorem harris_pi : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {f h : (Fin n → ℝ) → ℝ},
    Monotone f → Antitone h →
    Measurable f → Measurable h →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    (∃ D : ℝ, ∀ x, |h x| ≤ D) →
    ∫ x, f x * h x ∂(Measure.pi μ) ≤
      (∫ x, f x ∂(Measure.pi μ)) * (∫ x, h x ∂(Measure.pi μ))
  | 0, μ, _, f, h, _, _, _, _, _, _ => by
    have hconst : ∀ g : (Fin 0 → ℝ) → ℝ, g = fun _ => g (fun i => i.elim0) := by
      intro g; ext x; congr; ext i; exact i.elim0
    rw [hconst f, hconst h]
    simp [integral_const]
  | n + 1, μ, _, f, h, hf_mono, hh_anti, hf_meas, hh_meas, ⟨C, hC⟩, ⟨D, hD⟩ => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ))) :=
      measurePreserving_piFinSuccAbove μ 0
    set f' : ℝ × (Fin n → ℝ) → ℝ := fun p => f (e.symm p)
    set h' : ℝ × (Fin n → ℝ) → ℝ := fun p => h (e.symm p)
    have hf'_meas : Measurable f' := hf_meas.comp e.symm.measurable
    have hh'_meas : Measurable h' := hh_meas.comp e.symm.measurable
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    have hf'_bd : ∀ p, |f' p| ≤ C := fun p => hC _
    have hh'_bd : ∀ p, |h' p| ≤ D := fun p => hD _
    have hfh'_bd : ∀ p, |f' p * h' p| ≤ C * D := fun p => by
      rw [abs_mul]; exact mul_le_mul (hf'_bd p) (hh'_bd p) (abs_nonneg _) hC0
    have he_mono : Monotone e.symm := fun p q hpq => by
      intro i
      refine Fin.cases ?_ ?_ i
      · exact hpq.1
      · intro j; exact hpq.2 j
    have hf'_mono : Monotone f' := hf_mono.comp he_mono
    have hh'_anti : Antitone h' := hh_anti.comp_monotone he_mono
    set ν := Measure.pi (fun i : Fin n => μ i.succ)
    have hf'_int : Integrable f' ((μ 0).prod ν) :=
      Integrable.of_bound hf'_meas.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs] using hf'_bd p)
    have hh'_int : Integrable h' ((μ 0).prod ν) :=
      Integrable.of_bound hh'_meas.aestronglyMeasurable D (Filter.Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs] using hh'_bd p)
    have hfh'_int : Integrable (fun p => f' p * h' p) ((μ 0).prod ν) :=
      Integrable.of_bound (hf'_meas.mul hh'_meas).aestronglyMeasurable (C * D)
        (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hfh'_bd p)
    set F : ℝ → ℝ := fun w => ∫ y, f' (w, y) ∂ν
    set H : ℝ → ℝ := fun w => ∫ y, h' (w, y) ∂ν
    have hF_mono : Monotone F := fun w₁ w₂ hw =>
      integral_mono
        (Integrable.of_bound (hf'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf'_bd (w₁, y)))
        (Integrable.of_bound (hf'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf'_bd (w₂, y)))
        (fun y => hf'_mono ⟨hw, le_rfl⟩)
    have hH_anti : Antitone H := fun w₁ w₂ hw =>
      integral_mono
        (Integrable.of_bound (hh'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          D (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hh'_bd (w₂, y)))
        (Integrable.of_bound (hh'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          D (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hh'_bd (w₁, y)))
        (fun y => hh'_anti ⟨hw, le_rfl⟩)
    have hFH_pt : ∀ w : ℝ, ∫ y, f' (w, y) * h' (w, y) ∂ν ≤ F w * H w := fun w =>
      harris_pi (fun i : Fin n => μ i.succ)
        (f := fun y => f' (w, y)) (h := fun y => h' (w, y))
        (fun y₁ y₂ hy => hf'_mono ⟨le_rfl, hy⟩)
        (fun y₁ y₂ hy => hh'_anti ⟨le_rfl, hy⟩)
        (hf'_meas.comp (measurable_const.prodMk measurable_id))
        (hh'_meas.comp (measurable_const.prodMk measurable_id))
        ⟨C, fun y => hf'_bd (w, y)⟩
        ⟨D, fun y => hh'_bd (w, y)⟩
    have hF_bd : ∀ w, |F w| ≤ C := fun w => by
      have h1 := norm_integral_le_integral_norm (μ := ν) (f := fun y => f' (w, y))
      have h2 : ∫ y, ‖f' (w, y)‖ ∂ν ≤ ∫ _y, C ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const C) (Filter.Eventually.of_forall fun y => by
            simpa [Real.norm_eq_abs] using hf'_bd (w, y))
      simpa [Real.norm_eq_abs, integral_const] using h1.trans h2
    have hH_bd : ∀ w, |H w| ≤ D := fun w => by
      have h1 := norm_integral_le_integral_norm (μ := ν) (f := fun y => h' (w, y))
      have h2 : ∫ y, ‖h' (w, y)‖ ∂ν ≤ ∫ _y, D ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const D) (Filter.Eventually.of_forall fun y => by
            simpa [Real.norm_eq_abs] using hh'_bd (w, y))
      simpa [Real.norm_eq_abs, integral_const] using h1.trans h2
    have hF_sm : StronglyMeasurable F := hf'_meas.stronglyMeasurable.integral_prod_right'
    have hH_sm : StronglyMeasurable H := hh'_meas.stronglyMeasurable.integral_prod_right'
    have hF_int : Integrable F (μ 0) :=
      Integrable.of_bound hF_sm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hF_bd w)
    have hH_int : Integrable H (μ 0) :=
      Integrable.of_bound hH_sm.aestronglyMeasurable D
        (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hH_bd w)
    have hFH_int : Integrable (fun w => F w * H w) (μ 0) :=
      Integrable.of_bound (hF_sm.mul hH_sm).aestronglyMeasurable (C * D)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hF_bd w) (hH_bd w) (abs_nonneg _) hC0)
    have hstep1 : ∫ x, f x * h x ∂(Measure.pi μ) = ∫ p, f' p * h' p ∂((μ 0).prod ν) := by
      have := hmp.integral_comp' (g := fun p => f' p * h' p)
      simpa [f', h'] using this
    have hstep2 : ∫ x, f x ∂(Measure.pi μ) = ∫ w, F w ∂(μ 0) := by
      have := hmp.integral_comp' (g := f')
      rw [show (∫ x, f x ∂Measure.pi μ) = ∫ p, f' p ∂((μ 0).prod ν) by simpa [f'] using this,
        integral_prod _ hf'_int]
    have hstep3 : ∫ x, h x ∂(Measure.pi μ) = ∫ w, H w ∂(μ 0) := by
      have := hmp.integral_comp' (g := h')
      rw [show (∫ x, h x ∂Measure.pi μ) = ∫ p, h' p ∂((μ 0).prod ν) by simpa [h'] using this,
        integral_prod _ hh'_int]
    rw [hstep1, hstep2, hstep3, integral_prod _ hfh'_int]
    have hinner_int : Integrable (fun w => ∫ y, f' (w, y) * h' (w, y) ∂ν) (μ 0) :=
      hfh'_int.integral_prod_left
    exact (integral_mono hinner_int hFH_int hFH_pt).trans
      (harris_1d hF_mono hH_anti hF_int hH_int hFH_int)

/-! ### Dynamics under the fee with no feedback unit active -/

variable {J : Type*} [Fintype J]

/-- $A(x) = x - \kappa \sum_j \varphi_j \sigma_{d_j}(x)$. -/
noncomputable def restMap (κ : ℝ) (φ d : J → ℝ) (x : ℝ) : ℝ :=
  x - κ * ∑ j, φ j * soft (d j) x

/-- $g(x) = -\kappa \sum_j \varphi_j \sigma_{d_j}(x)$. -/
noncomputable def driftMap (κ : ℝ) (φ d : J → ℝ) (x : ℝ) : ℝ :=
  -κ * ∑ j, φ j * soft (d j) x

lemma restMap_odd (κ : ℝ) (φ d : J → ℝ) (x : ℝ) :
    restMap κ φ d (-x) = -restMap κ φ d x := by
  simp only [restMap, soft_odd, mul_neg, Finset.sum_neg_distrib]; ring

lemma driftMap_odd (κ : ℝ) (φ d : J → ℝ) (x : ℝ) :
    driftMap κ φ d (-x) = -driftMap κ φ d x := by
  simp only [driftMap, soft_odd, mul_neg, Finset.sum_neg_distrib]

lemma restMap_mono {κ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j) :
    Monotone (restMap κ φ d) :=
  A_mono h hd

lemma driftMap_anti {κ : ℝ} {φ d : J → ℝ}
    (hκ : 0 < κ) (hφ : ∀ j, 0 < φ j) (hd : ∀ j, 0 ≤ d j) :
    Antitone (driftMap κ φ d) := by
  intro x y hxy
  have h1 : ∑ j, φ j * soft (d j) x ≤ ∑ j, φ j * soft (d j) y :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (soft_mono (hd j) hxy) (hφ j).le
  show -κ * ∑ j, φ j * soft (d j) y ≤ -κ * ∑ j, φ j * soft (d j) x
  nlinarith

lemma restMap_continuous {κ : ℝ} {φ d : J → ℝ} (hd : ∀ j, 0 ≤ d j) :
    Continuous (restMap κ φ d) := by
  unfold restMap
  refine continuous_id.sub (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
  exact continuous_const.mul (soft_continuous (hd j))

lemma driftMap_continuous {κ : ℝ} {φ d : J → ℝ} (hd : ∀ j, 0 ≤ d j) :
    Continuous (driftMap κ φ d) := by
  unfold driftMap
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (soft_continuous (hd j))

lemma abs_driftMap_le {κ : ℝ} {φ d : J → ℝ}
    (hκ : 0 < κ) (hφ : ∀ j, 0 < φ j) (hd : ∀ j, 0 ≤ d j) (x : ℝ) :
    |driftMap κ φ d x| ≤ κ * (∑ j, φ j) * |x| := by
  unfold driftMap
  rw [abs_mul, abs_neg, abs_of_pos hκ]
  have hsum : |∑ j, φ j * soft (d j) x| ≤ (∑ j, φ j) * |x| := by
    calc |∑ j, φ j * soft (d j) x|
        ≤ ∑ j, |φ j * soft (d j) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, φ j * |x| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_pos (hφ j)]
          exact mul_le_mul_of_nonneg_left (abs_soft_le (hd j) x) (hφ j).le
      _ = (∑ j, φ j) * |x| := by rw [Finset.sum_mul]
  have := mul_le_mul_of_nonneg_left hsum hκ.le
  linarith

lemma abs_restMap_le {κ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j) (x : ℝ) :
    |restMap κ φ d x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h0 : restMap κ φ d 0 = 0 := by simp [restMap, soft]
    have hnn : 0 ≤ restMap κ φ d x := h0 ▸ restMap_mono h hd hx
    rw [abs_of_nonneg hnn, abs_of_nonneg hx]
    have hsum : 0 ≤ ∑ j, φ j * soft (d j) x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (h.hφ j).le
        (by
          have h0s : soft (d j) 0 = 0 := by simp [soft]
          rw [← h0s]; exact soft_mono (hd j) hx)
    unfold restMap
    nlinarith [h.hκ]
  · have h0 : restMap κ φ d 0 = 0 := by simp [restMap, soft]
    have hnn : 0 ≤ restMap κ φ d (-x) := h0 ▸ restMap_mono h hd (by linarith)
    rw [restMap_odd] at hnn
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
    have hsum : ∑ j, φ j * soft (d j) x ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (h.hφ j).le
        (by
          have h0s : soft (d j) 0 = 0 := by simp [soft]
          rw [← h0s]; exact soft_mono (hd j) hx)
    unfold restMap
    nlinarith [h.hκ]

/-- Symmetry of a real probability measure: `μ.map Neg.neg = μ`. -/
def IsSymmetric (μ : Measure ℝ) : Prop :=
  μ.map Neg.neg = μ

lemma integral_symm_eq {μ : Measure ℝ} (hμ : IsSymmetric μ) {f : ℝ → ℝ} :
    ∫ w, f (-w) ∂μ = ∫ w, f w ∂μ := by
  have hm : MeasurePreserving (MeasurableEquiv.neg ℝ) μ μ := ⟨(MeasurableEquiv.neg ℝ).measurable, hμ⟩
  simpa using hm.integral_comp' (g := f)

lemma integral_odd_eq_zero {μ : Measure ℝ} (hμ : IsSymmetric μ) {f : ℝ → ℝ}
    (hodd : ∀ w, f (-w) = -f w) : ∫ w, f w ∂μ = 0 := by
  have h1 : ∫ w, f (-w) ∂μ = ∫ w, f w ∂μ := integral_symm_eq hμ
  simp_rw [hodd, integral_neg] at h1
  linarith

/-- For $a \ge 0$ and symmetric integrable shock law $\mu$,
$\int g(a + \kappa w)\,d\mu(w) \le 0$. -/
lemma driftMap_integral_nonpos {κ : ℝ} {φ d : J → ℝ} {μ : Measure ℝ}
    (hκ : 0 < κ) (hφ : ∀ j, 0 < φ j) (hd : ∀ j, 0 ≤ d j)
    (hμ : IsSymmetric μ) (hint : Integrable (fun w : ℝ => driftMap κ φ d (a + κ * w)) μ)
    (ha : 0 ≤ a) :
    ∫ w, driftMap κ φ d (a + κ * w) ∂μ ≤ 0 := by
  have hsym : ∫ w, driftMap κ φ d (a + κ * w) ∂μ =
      ∫ w, driftMap κ φ d (a - κ * w) ∂μ := by
    have := integral_symm_eq hμ (f := fun w => driftMap κ φ d (a + κ * w))
    simpa [sub_eq_add_neg] using this.symm
  have hodd : ∀ w, driftMap κ φ d (a - κ * w) = -driftMap κ φ d (κ * w - a) := fun w => by
    have : a - κ * w = -(κ * w - a) := by ring
    rw [this, driftMap_odd]
  have hint2 : Integrable (fun w : ℝ => driftMap κ φ d (κ * w - a)) μ := by
    have h1 := ((⟨measurable_neg, hμ⟩ : MeasurePreserving Neg.neg μ μ).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hint
    refine h1.neg.congr (Filter.Eventually.of_forall fun w => ?_)
    show -driftMap κ φ d (a + κ * -w) = driftMap κ φ d (κ * w - a)
    rw [show a + κ * -w = -(κ * w - a) by ring, driftMap_odd, neg_neg]
  have hle : ∫ w, (driftMap κ φ d (a + κ * w) - driftMap κ φ d (κ * w - a)) ∂μ ≤ 0 :=
    integral_nonpos fun w => sub_nonpos.2 (driftMap_anti hκ hφ hd (by linarith))
  rw [integral_sub hint hint2] at hle
  have h2 : ∫ w, driftMap κ φ d (a - κ * w) ∂μ = -∫ w, driftMap κ φ d (κ * w - a) ∂μ := by
    simp_rw [hodd, integral_neg]
  linarith

/-- For any $x \in \mathbb{R}$, any $s$ with $s x \ge 0$, symmetric integrable $w_1$ and
mean-zero integrable $w_2$:
$s \cdot \mathbb{E}[g(A(x) + \kappa w_1) + \kappa w_2] \le 0$. -/
theorem expected_gain_sign {κ : ℝ} {φ d : J → ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hμ₁ : IsSymmetric μ₁) (hμ₁_int : Integrable id μ₁)
    (hμ₂_int : Integrable id μ₂) (hμ₂_zero : ∫ w, w ∂μ₂ = 0)
    {s x : ℝ} (hsx : 0 ≤ s * x) :
    s * ∫ p : ℝ × ℝ, (driftMap κ φ d (restMap κ φ d x + κ * p.1) + κ * p.2) ∂(μ₁.prod μ₂) ≤ 0 := by
  have hdg_int : ∀ a : ℝ, Integrable (fun w : ℝ => driftMap κ φ d (a + κ * w)) μ₁ := by
    intro a
    refine ((integrable_const (κ * (∑ j, φ j) * |a|)).add
      (hμ₁_int.norm.const_mul (κ * (∑ j, φ j) * κ))).mono
      ((driftMap_continuous hd).comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    have hbd := abs_driftMap_le h.hκ h.hφ hd (a + κ * w)
    have htri : |a + κ * w| ≤ |a| + κ * |w| := by
      calc |a + κ * w| ≤ |a| + |κ * w| := abs_add_le _ _
        _ = |a| + κ * |w| := by rw [abs_mul, abs_of_pos h.hκ]
    have hS_nn : 0 ≤ ∑ j, φ j := Finset.sum_nonneg fun j _ => (h.hφ j).le
    have hstep := mul_le_mul_of_nonneg_left htri (mul_nonneg h.hκ.le hS_nn)
    change |driftMap κ φ d (a + κ * w)| ≤ ‖(κ * ∑ j, φ j) * |a| + (κ * ∑ j, φ j) * κ * ‖id w‖‖
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg h.hκ.le hS_nn) (abs_nonneg a))
      (mul_nonneg (mul_nonneg (mul_nonneg h.hκ.le hS_nn) h.hκ.le) (norm_nonneg (id w))))]
    change |driftMap κ φ d (a + κ * w)| ≤ (κ * ∑ j, φ j) * |a| + (κ * ∑ j, φ j) * κ * |w|
    linarith [hbd, hstep]
  have heval : ∫ p : ℝ × ℝ, (driftMap κ φ d (restMap κ φ d x + κ * p.1) + κ * p.2) ∂(μ₁.prod μ₂) =
      ∫ w, driftMap κ φ d (restMap κ φ d x + κ * w) ∂μ₁ := by
    have hi1 : Integrable (fun p : ℝ × ℝ => driftMap κ φ d (restMap κ φ d x + κ * p.1)) (μ₁.prod μ₂) :=
      (hdg_int _).comp_fst μ₂
    have hi2 : Integrable (fun p : ℝ × ℝ => κ * p.2) (μ₁.prod μ₂) :=
      (hμ₂_int.const_mul κ).comp_snd μ₁
    rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod _ hi2]
    have hz : ∫ y : ℝ, κ * y ∂μ₂ = 0 := by rw [integral_const_mul, hμ₂_zero, mul_zero]
    simp [hz]
  rw [heval]
  set a := restMap κ φ d x
  have hA0 : restMap κ φ d 0 = 0 := by simp [restMap, soft]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hs : s ≤ 0 := by nlinarith
    have ha : a ≤ 0 := hA0 ▸ restMap_mono h hd hx.le
    have hneg : ∫ w, driftMap κ φ d (-a + κ * w) ∂μ₁ ≤ 0 :=
      driftMap_integral_nonpos h.hκ h.hφ hd hμ₁ (hdg_int (-a)) (by linarith)
    have hpos : 0 ≤ ∫ w, driftMap κ φ d (a + κ * w) ∂μ₁ := by
      have h1 : ∫ w, driftMap κ φ d (-a + κ * -w) ∂μ₁ = ∫ w, driftMap κ φ d (-a + κ * w) ∂μ₁ :=
        integral_symm_eq hμ₁ (f := fun w => driftMap κ φ d (-a + κ * w))
      have h2 : ∀ w, driftMap κ φ d (-a + κ * -w) = -driftMap κ φ d (a + κ * w) := fun w => by
        rw [show -a + κ * -w = -(a + κ * w) by ring, driftMap_odd]
      simp_rw [h2, integral_neg] at h1
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hs hpos
  · have ha0 : a = 0 := hA0
    have h0 : ∫ w, driftMap κ φ d (a + κ * w) ∂μ₁ = 0 := by
      rw [ha0]
      exact integral_odd_eq_zero hμ₁ fun w => by simp [driftMap_odd]
    simp [h0]
  · have hs : 0 ≤ s := by nlinarith
    have ha : 0 ≤ a := hA0 ▸ restMap_mono h hd hx.le
    exact mul_nonpos_of_nonneg_of_nonpos hs
      (driftMap_integral_nonpos h.hκ h.hφ hd hμ₁ (hdg_int a) ha)

/-- **Proposition `bridge_prop_empty` (ii), stationary law**:
If `(s, x)`, `w₁`, `w₂` are independent (modeled as `ν.prod (μ₁.prod μ₂)`), `s * x ≥ 0`,
`w₁` is symmetric and integrable, and `w₂` is integrable with mean zero, then the expected
gross marginal profit is at most zero. -/
theorem prop_empty_ii_stationary {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {κ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hμ₁ : IsSymmetric μ₁) (hμ₁_int : Integrable id μ₁)
    (hμ₂_int : Integrable id μ₂) (hμ₂_zero : ∫ w, w ∂μ₂ = 0)
    {s x : Ω → ℝ} (hsx : ∀ ω, 0 ≤ s ω * x ω)
    (hint : Integrable (fun q : Ω × (ℝ × ℝ) =>
      s q.1 * (driftMap κ φ d (restMap κ φ d (x q.1) + κ * q.2.1) + κ * q.2.2))
      (ν.prod (μ₁.prod μ₂))) :
    ∫ q : Ω × (ℝ × ℝ),
      s q.1 * (driftMap κ φ d (restMap κ φ d (x q.1) + κ * q.2.1) + κ * q.2.2)
      ∂(ν.prod (μ₁.prod μ₂)) ≤ 0 := by
  rw [integral_prod _ hint]
  refine integral_nonpos fun ω => ?_
  change ∫ y : ℝ × ℝ, s ω * (driftMap κ φ d (restMap κ φ d (x ω) + κ * y.1) + κ * y.2) ∂(μ₁.prod μ₂) ≤ 0
  rw [integral_const_mul]
  exact expected_gain_sign h hd hμ₁ hμ₁_int hμ₂_int hμ₂_zero (hsx ω)

/-! ### From rest: `x_t` and `y^\circ_t` as functions of the shock vector -/

/-- Pricing error $x_t$ from rest ($x_0 = 0$) as a function of the first `t` shocks
$w(0), \dots, w(t-1)$ (printed $w_1, \dots, w_t$). -/
noncomputable def pathX (κ : ℝ) (φ d : J → ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, w =>
    restMap κ φ d (pathX κ φ d n (fun i => w i.castSucc)) + κ * w (Fin.last n)

/-- Momentum average $y^\circ_t$ from rest ($y^\circ_0 = 0$, $x_0 = 0$), with
$y^\circ_t = r_0 y^\circ_{t-1} + (1 - r_0) x_t$, as a function of the first `t` shocks. -/
noncomputable def pathY (κ : ℝ) (φ d : J → ℝ) (r₀ : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, w =>
    r₀ * pathY κ φ d r₀ n (fun i => w i.castSucc) + (1 - r₀) * pathX κ φ d (n + 1) w

lemma pathX_odd (κ : ℝ) (φ d : J → ℝ) :
    ∀ (n : ℕ) (w : Fin n → ℝ), pathX κ φ d n (-w) = -pathX κ φ d n w
  | 0, _ => by simp [pathX]
  | n + 1, w => by
    simp only [pathX, Pi.neg_apply]
    rw [show (fun i : Fin n => -w i.castSucc) = -(fun i : Fin n => w i.castSucc) from rfl,
      pathX_odd κ φ d n, restMap_odd]
    ring

lemma pathY_odd (κ : ℝ) (φ d : J → ℝ) (r₀ : ℝ) :
    ∀ (n : ℕ) (w : Fin n → ℝ), pathY κ φ d r₀ n (-w) = -pathY κ φ d r₀ n w
  | 0, _ => by simp [pathY]
  | n + 1, w => by
    simp only [pathY]
    rw [show (fun i : Fin n => (-w) i.castSucc) = -(fun i : Fin n => w i.castSucc) from rfl,
      pathY_odd κ φ d r₀ n, pathX_odd κ φ d (n + 1)]
    ring

lemma pathX_mono {κ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j) :
    ∀ n : ℕ, Monotone (pathX κ φ d n)
  | 0, _, _, _ => le_rfl
  | n + 1, w₁, w₂, hw => by
    simp only [pathX]
    have h1 := restMap_mono h hd (pathX_mono h hd n (fun i => hw i.castSucc))
    have h2 := mul_le_mul_of_nonneg_left (hw (Fin.last n)) h.hκ.le
    linarith

lemma pathY_mono {κ : ℝ} {φ d : J → ℝ} {r₀ : ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j) (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) :
    ∀ n : ℕ, Monotone (pathY κ φ d r₀ n)
  | 0, _, _, _ => le_rfl
  | n + 1, w₁, w₂, hw => by
    simp only [pathY]
    have h1 := mul_le_mul_of_nonneg_left (pathY_mono h hd hr₀ n (fun i => hw i.castSucc)) hr₀.1
    have h2 := mul_le_mul_of_nonneg_left (pathX_mono h hd (n + 1) hw) (by linarith [hr₀.2] : 0 ≤ 1 - r₀)
    linarith

lemma pathX_continuous {κ : ℝ} {φ d : J → ℝ} (hd : ∀ j, 0 ≤ d j) :
    ∀ n : ℕ, Continuous (pathX κ φ d n)
  | 0 => continuous_const
  | n + 1 => by
    have hproj : Continuous (fun w : Fin (n + 1) → ℝ => fun i : Fin n => w i.castSucc) :=
      continuous_pi fun i => continuous_apply i.castSucc
    have h1 : Continuous (fun w : Fin (n + 1) → ℝ =>
        restMap κ φ d (pathX κ φ d n (fun i => w i.castSucc))) :=
      (restMap_continuous (κ := κ) (φ := φ) hd).comp ((pathX_continuous hd n).comp hproj)
    have h2 : Continuous (fun w : Fin (n + 1) → ℝ => κ * w (Fin.last n)) :=
      continuous_const.mul (continuous_apply (Fin.last n))
    exact h1.add h2

lemma pathY_continuous {κ : ℝ} {φ d : J → ℝ} {r₀ : ℝ} (hd : ∀ j, 0 ≤ d j) :
    ∀ n : ℕ, Continuous (pathY κ φ d r₀ n)
  | 0 => continuous_const
  | n + 1 => by
    have hproj : Continuous (fun w : Fin (n + 1) → ℝ => fun i : Fin n => w i.castSucc) :=
      continuous_pi fun i => continuous_apply i.castSucc
    have h1 : Continuous (fun w : Fin (n + 1) → ℝ =>
        r₀ * pathY κ φ d r₀ n (fun i => w i.castSucc)) :=
      continuous_const.mul ((pathY_continuous hd n).comp hproj)
    have h2 : Continuous (fun w : Fin (n + 1) → ℝ =>
        (1 - r₀) * pathX κ φ d (n + 1) w) :=
      continuous_const.mul (pathX_continuous hd (n + 1))
    exact h1.add h2

/-- Pathwise bound from rest: `|x_n(w)| ≤ n * κ * wbar` whenever `|w_i| ≤ wbar`. -/
lemma abs_pathX_le {κ : ℝ} {φ d : J → ℝ} {wbar : ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j) (hwbar : 0 ≤ wbar) :
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, |w i| ≤ wbar) → |pathX κ φ d n w| ≤ n * (κ * wbar)
  | 0, _, _ => by simp [pathX]
  | n + 1, w, hw => by
    simp only [pathX, Nat.cast_add, Nat.cast_one]
    have h1 := abs_add_le (restMap κ φ d (pathX κ φ d n (fun i => w i.castSucc))) (κ * w (Fin.last n))
    have h2 := abs_restMap_le h hd (pathX κ φ d n (fun i => w i.castSucc))
    have h3 := abs_pathX_le h hd hwbar n (fun i => w i.castSucc) (fun i => hw i.castSucc)
    have h4 : |κ * w (Fin.last n)| ≤ κ * wbar := by
      rw [abs_mul, abs_of_pos h.hκ]
      exact mul_le_mul_of_nonneg_left (hw (Fin.last n)) h.hκ.le
    linarith

/-- Pathwise bound from rest: `|y^\circ_n(w)| ≤ n * κ * wbar` whenever `|w_i| ≤ wbar`. -/
lemma abs_pathY_le {κ : ℝ} {φ d : J → ℝ} {r₀ wbar : ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (hwbar : 0 ≤ wbar) :
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, |w i| ≤ wbar) → |pathY κ φ d r₀ n w| ≤ n * (κ * wbar)
  | 0, _, _ => by simp [pathY]
  | n + 1, w, hw => by
    simp only [pathY, Nat.cast_add, Nat.cast_one]
    have h1r0 : 0 ≤ 1 - r₀ := by linarith [hr₀.2]
    have h1 := abs_add_le (r₀ * pathY κ φ d r₀ n (fun i => w i.castSucc))
      ((1 - r₀) * pathX κ φ d (n + 1) w)
    rw [abs_mul, abs_mul, abs_of_nonneg hr₀.1, abs_of_nonneg h1r0] at h1
    have h2 := abs_pathY_le h hd hr₀ hwbar n (fun i => w i.castSucc) (fun i => hw i.castSucc)
    have h3 := abs_pathX_le h hd hwbar (n + 1) w hw
    push_cast at h3
    have hkw : 0 ≤ κ * wbar := mul_nonneg h.hκ.le hwbar
    nlinarith [hr₀.1, hr₀.2, hkw]

/-- Clamp a vector coordinatewise to `[-wbar, wbar]`. -/
def clampVec {n : ℕ} (wbar : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (-wbar) (min wbar (w i))

lemma clampVec_mono {n : ℕ} (wbar : ℝ) : Monotone (clampVec (n := n) wbar) :=
  fun _ _ h i => max_le_max le_rfl (min_le_min le_rfl (h i))

lemma clampVec_continuous {n : ℕ} (wbar : ℝ) : Continuous (clampVec (n := n) wbar) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

lemma abs_clampVec_le {n : ℕ} {wbar : ℝ} (hwbar : 0 ≤ wbar) (w : Fin n → ℝ) (i : Fin n) :
    |clampVec wbar w i| ≤ wbar := by
  unfold clampVec
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampVec_eq_self {n : ℕ} {wbar : ℝ} {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ wbar) :
    clampVec wbar w = w := by
  ext i
  unfold clampVec
  rw [min_eq_right (abs_le.1 (hw i)).2, max_eq_right (abs_le.1 (hw i)).1]

/-- Symmetry of a finite product of symmetric probability measures:
`(Measure.pi μ).map Neg.neg = Measure.pi μ`. -/
lemma isSymmetric_pi {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, IsSymmetric (μ i)) :
    (Measure.pi μ).map Neg.neg = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
  have hpre : Neg.neg ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Neg.neg ⁻¹' s i := by
    ext w; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := congrArg (fun ν : Measure ℝ => ν (s i)) (hsym i)
  rw [Measure.map_apply measurable_neg (hs i)] at hi
  exact hi

/-- **Proposition `bridge_prop_empty` (ii), from rest**:
Under the fee with no active feedback unit, independent bounded symmetric shocks
$w_1, \dots, w_{t+1}$ and mean-zero integrable $w_{t+2}$, every momentum rule
$y^\circ_t = r_0 y^\circ_{t-1} + (1 - r_0) x_t$ ($r_0 \in [0, 1)$) started from rest has
gross marginal profit $\mathbb{E}[y^\circ_t (g(x_{t+1}) + \kappa w_{t+2})] \le 0$ at every date `t`. -/
theorem prop_empty_ii_from_rest {κ wbar r₀ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (hwbar : 0 ≤ wbar)
    (t : ℕ) (μ : Fin (t + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, IsSymmetric (μ i))
    (hbd : ∀ i, ∀ᵐ w ∂(μ i), |w| ≤ wbar)
    (μ_next : Measure ℝ) [IsProbabilityMeasure μ_next]
    (hnext_int : Integrable id μ_next) (_hnext_zero : ∫ w, w ∂μ_next = 0) :
    ∫ p : (Fin (t + 1) → ℝ) × ℝ,
      pathY κ φ d r₀ t (fun i => p.1 i.castSucc) *
        (driftMap κ φ d (pathX κ φ d (t + 1) p.1) + κ * p.2)
      ∂((Measure.pi μ).prod μ_next) ≤ 0 := by
  -- Define clamped (everywhere-bounded) versions agreeing a.e. with the true functions
  set f : (Fin (t + 1) → ℝ) → ℝ := fun w =>
    pathY κ φ d r₀ t (fun i => (clampVec wbar w) i.castSucc)
  set g : (Fin (t + 1) → ℝ) → ℝ := fun w =>
    driftMap κ φ d (pathX κ φ d (t + 1) (clampVec wbar w))
  have hae : ∀ᵐ w ∂(Measure.pi μ), ∀ i : Fin (t + 1), |w i| ≤ wbar := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hbd i)
  have hf_eq : ∀ᵐ w ∂(Measure.pi μ),
      pathY κ φ d r₀ t (fun i => w i.castSucc) = f w := by
    filter_upwards [hae] with w hw
    simp [f, clampVec_eq_self hw]
  have hg_eq : ∀ᵐ w ∂(Measure.pi μ),
      driftMap κ φ d (pathX κ φ d (t + 1) w) = g w := by
    filter_upwards [hae] with w hw
    simp [g, clampVec_eq_self hw]
  have hf_mono : Monotone f :=
    (pathY_mono h hd hr₀ t).comp fun w₁ w₂ hw i => clampVec_mono wbar hw i.castSucc
  have hg_anti : Antitone g :=
    (driftMap_anti h.hκ h.hφ hd).comp_monotone ((pathX_mono h hd (t + 1)).comp (clampVec_mono wbar))
  have hf_meas : Measurable f :=
    ((pathY_continuous hd t).comp
      ((continuous_pi fun i => continuous_apply i.castSucc).comp (clampVec_continuous wbar))).measurable
  have hg_meas : Measurable g :=
    ((driftMap_continuous hd).comp
      ((pathX_continuous hd (t + 1)).comp (clampVec_continuous wbar))).measurable
  set C : ℝ := (t : ℝ) * (κ * wbar)
  set D : ℝ := κ * (∑ j, φ j) * (((t + 1 : ℕ) : ℝ) * (κ * wbar))
  have hf_bd : ∀ w, |f w| ≤ C := fun w =>
    abs_pathY_le h hd hr₀ hwbar t _ (fun i => abs_clampVec_le hwbar w i.castSucc)
  have hg_bd : ∀ w, |g w| ≤ D := fun w => by
    have hS_nn : 0 ≤ ∑ j, φ j := Finset.sum_nonneg fun j _ => (h.hφ j).le
    exact (abs_driftMap_le h.hκ h.hφ hd _).trans
      (mul_le_mul_of_nonneg_left
        (abs_pathX_le h hd hwbar (t + 1) _ (abs_clampVec_le hwbar w))
        (mul_nonneg h.hκ.le hS_nn))
  have hpi_sym : (Measure.pi μ).map Neg.neg = Measure.pi μ := isSymmetric_pi μ hsym
  have hmp_neg : MeasurePreserving (MeasurableEquiv.neg (Fin (t + 1) → ℝ)) (Measure.pi μ) (Measure.pi μ) :=
    ⟨(MeasurableEquiv.neg (Fin (t + 1) → ℝ)).measurable, hpi_sym⟩
  have hf_zero : ∫ w, f w ∂(Measure.pi μ) = 0 := by
    have h1 : ∫ w, pathY κ φ d r₀ t (fun i => w i.castSucc) ∂(Measure.pi μ) = 0 := by
      have hsym_eq : ∫ w, pathY κ φ d r₀ t (fun i => (-w) i.castSucc) ∂(Measure.pi μ) =
          ∫ w, pathY κ φ d r₀ t (fun i => w i.castSucc) ∂(Measure.pi μ) :=
        hmp_neg.integral_comp' (g := fun w => pathY κ φ d r₀ t (fun i => w i.castSucc))
      have hodd : ∀ w : Fin (t + 1) → ℝ,
          pathY κ φ d r₀ t (fun i => (-w) i.castSucc) = -pathY κ φ d r₀ t (fun i => w i.castSucc) :=
        fun w => pathY_odd κ φ d r₀ t (fun i => w i.castSucc)
      simp_rw [hodd, integral_neg] at hsym_eq
      linarith
    rwa [integral_congr_ae hf_eq] at h1
  -- Reduce the product integral over (Measure.pi μ).prod μ_next to ∫ f * g ∂(Measure.pi μ)
  have hf_int : Integrable f (Measure.pi μ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hf_bd w)
  have hCD_nn : 0 ≤ C * D := mul_nonneg (mul_nonneg (Nat.cast_nonneg t) (mul_nonneg h.hκ.le hwbar))
    (mul_nonneg (mul_nonneg h.hκ.le (Finset.sum_nonneg fun j _ => (h.hφ j).le))
      (mul_nonneg (Nat.cast_nonneg (t + 1)) (mul_nonneg h.hκ.le hwbar)))
  have hfg_int : Integrable (fun w => f w * g w) (Measure.pi μ) :=
    Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable (C * D)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bd w) (hg_bd w) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg t) (mul_nonneg h.hκ.le hwbar)))
  have hae_prod : ∀ᵐ p ∂((Measure.pi μ).prod μ_next),
      pathY κ φ d r₀ t (fun i => p.1 i.castSucc) *
        (driftMap κ φ d (pathX κ φ d (t + 1) p.1) + κ * p.2) =
      f p.1 * g p.1 + f p.1 * (κ * p.2) := by
    have h1 := Measure.QuasiMeasurePreserving.ae (μa := (Measure.pi μ).prod μ_next)
      Measure.quasiMeasurePreserving_fst hf_eq
    have h2 := Measure.QuasiMeasurePreserving.ae (μa := (Measure.pi μ).prod μ_next)
      Measure.quasiMeasurePreserving_fst hg_eq
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]; ring
  rw [integral_congr_ae hae_prod]
  have hi1 : Integrable (fun p : (Fin (t + 1) → ℝ) × ℝ => f p.1 * g p.1)
      ((Measure.pi μ).prod μ_next) := hfg_int.comp_fst μ_next
  have hi2 : Integrable (fun p : (Fin (t + 1) → ℝ) × ℝ => f p.1 * (κ * p.2))
      ((Measure.pi μ).prod μ_next) := hf_int.mul_prod (hnext_int.const_mul κ)
  rw [integral_add hi1 hi2, integral_prod _ hi1, integral_prod_mul f (fun w => κ * w)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hf_zero, zero_mul, add_zero]
  have hh := harris_pi μ hf_mono hg_anti hf_meas hg_meas ⟨C, hf_bd⟩ ⟨D, hg_bd⟩
  rw [hf_zero, zero_mul] at hh
  exact hh

end PartII

end V77BridgeEmpty
