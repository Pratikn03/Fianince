import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# V77_OP2Bound1: Explicit Z_3(N) Elementary Bounds & Ratio-Map Jury Stability (Open Problem 2)

Machine-checked in Lean 4.34.1 + Mathlib with standard foundations only
(`propext`, `Classical.choice`, `Quot.sound`).

Formalizes the exact algebraic inequalities from `bound1_explicit_Z3.tex` and
the Jury stability criterion from `row11_all_k_induction.tex`:

1. **Ratio-map Jacobian trace, determinant, discriminant, and Jury stability:**
   - `ratioJacTr`, `ratioJacDet`, `ratioJacDisc`, `ratioJacDisc_eq`.
   - `juryQ`, `jury_q_def`, `jury_q_one_pos`, `jury_q_neg_one_pos`,
     `jury_q_zero_pos`, `jury_q_zero_lt_two_thirds`, `jury_q_zero_lt_one`.
   - `jury_real_roots_lt_one`: every real root of `juryQ ρ lam = 0` satisfies `|lam| < 1`.
   - `jury_complex_mod_sq_lt_one`: when `5 - 4 * ρ ^ 2 < 0`, any non-real conjugate root
     `a + b i` (`b ≠ 0`) satisfies `a ^ 2 + b ^ 2 = juryQ ρ 0 ∧ a ^ 2 + b ^ 2 < 1`.
   - `strict_lambda_gap`: strict ordering `0 < μ < lam2 < lam < 1`.

2. **Explicit `Z_3(N)` Elementary Bounds:**
   - `inv_log_bound`: for `ε > 0`, `u := max (2 / ε) (exp 1)`, `z ≥ u * log u`,
     `log z / z < ε`.
   - `sup_1pk_r_pow_exp`: for `α > 0` and `x ≥ 0`,
     `(1 + x) * exp (-α * x) ≤ max 1 (exp α / (exp 1 * α))`.
   - `sup_1pk_r_pow`: for `r > 1` and `k : ℕ`,
     `(1 + k) * r ^ (-k / 2) ≤ max 1 (2 * sqrt r / (exp 1 * log r))`.
   - `poly_gauss_bound`: for `t ≥ 0`, `t ^ 4 * exp (-t ^ 2 / 8) ≤ (16 / exp 1) ^ 2`.
   - `bernoulli_geom_dd`: for `x > 0` and `1 ≤ d`, `d * x ≤ (1 + x) ^ d - 1`.
   - `geom_tail_sum`: for `0 ≤ q < 1`, `∑' d : ℕ, q ^ (d + 1) = q / (1 - q)`.
-/

namespace V77OP2Bound1

/-! ## Section 1: Ratio-Map Jacobian & Jury Stability Criterion -/

/-- Trace of the ratio-map Jacobian as a function of `ρ`. -/
noncomputable def ratioJacTr (ρ : ℝ) : ℝ :=
  (2 * ρ + 3) / (ρ * (2 * ρ + 1))

/-- Determinant of the ratio-map Jacobian as a function of `ρ`. -/
noncomputable def ratioJacDet (ρ : ℝ) : ℝ :=
  (ρ + 1) / (ρ ^ 2 * (2 * ρ + 1))

/-- Discriminant `tr² - 4 det` of the ratio-map Jacobian. -/
noncomputable def ratioJacDisc (ρ : ℝ) : ℝ :=
  ratioJacTr ρ ^ 2 - 4 * ratioJacDet ρ

/-- Exact closed form of the Jacobian discriminant. -/
theorem ratioJacDisc_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ratioJacDisc ρ = (5 - 4 * ρ ^ 2) / (ρ ^ 2 * (2 * ρ + 1) ^ 2) := by
  unfold ratioJacDisc ratioJacTr ratioJacDet
  have h1 : ρ ≠ 0 := ne_of_gt hρ
  have h2 : 2 * ρ + 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Scaled characteristic polynomial `q(λ) = λ² - ((2ρ+3)/(2ρ+1)) λ + (ρ+1)/(2ρ+1)`. -/
noncomputable def juryQ (ρ lam : ℝ) : ℝ :=
  lam ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * lam + (ρ + 1) / (2 * ρ + 1)

theorem jury_q_def (ρ lam : ℝ) :
    juryQ ρ lam =
      lam ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * lam + (ρ + 1) / (2 * ρ + 1) :=
  rfl

/-- Exact value `q(1) = (ρ - 1) / (2ρ + 1)`. -/
theorem jury_q_one_eq {ρ : ℝ} (hρ : 1 < ρ) :
    juryQ ρ 1 = (ρ - 1) / (2 * ρ + 1) := by
  unfold juryQ
  have h2 : 2 * ρ + 1 ≠ 0 := by linarith
  field_simp [h2]
  ring

/-- Jury condition `q(1) > 0` for `ρ > 1`. -/
theorem jury_q_one_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < juryQ ρ 1 := by
  rw [jury_q_one_eq hρ]
  exact div_pos (by linarith) (by linarith)

/-- Jury condition `q(-1) > 0` for `ρ > 1`. -/
theorem jury_q_neg_one_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < juryQ ρ (-1) := by
  unfold juryQ
  have h2 : 2 * ρ + 1 ≠ 0 := by linarith
  have heq :
      (-1 : ℝ) ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * (-1) + (ρ + 1) / (2 * ρ + 1) =
        (5 * ρ + 5) / (2 * ρ + 1) := by
    field_simp [h2]
    ring
  rw [heq]
  exact div_pos (by linarith) (by linarith)

/-- Jury condition `q(0) > 0` for `ρ > 1`. -/
theorem jury_q_zero_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < juryQ ρ 0 := by
  unfold juryQ
  have : (0 : ℝ) ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * 0 + (ρ + 1) / (2 * ρ + 1) =
      (ρ + 1) / (2 * ρ + 1) := by ring
  rw [this]
  exact div_pos (by linarith) (by linarith)

/-- Sharp Jury constant bound `q(0) < 2/3` for `ρ > 1`. -/
theorem jury_q_zero_lt_two_thirds {ρ : ℝ} (hρ : 1 < ρ) : juryQ ρ 0 < 2 / 3 := by
  unfold juryQ
  have hpos : 0 < 2 * ρ + 1 := by linarith
  have : (0 : ℝ) ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * 0 + (ρ + 1) / (2 * ρ + 1) =
      (ρ + 1) / (2 * ρ + 1) := by ring
  rw [this, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Jury condition `q(0) < 1` for `ρ > 1`. -/
theorem jury_q_zero_lt_one {ρ : ℝ} (hρ : 1 < ρ) : juryQ ρ 0 < 1 := by
  linarith [jury_q_zero_lt_two_thirds hρ]

/-- Every real root of `juryQ ρ lam = 0` satisfies `|lam| < 1` when `ρ > 1`. -/
theorem jury_real_roots_lt_one {ρ lam : ℝ} (hρ : 1 < ρ) (hroot : juryQ ρ lam = 0) :
    |lam| < 1 := by
  have hpos : 0 < 2 * ρ + 1 := by linarith
  have hq1 : 0 < juryQ ρ 1 := jury_q_one_pos hρ
  have hqm1 : 0 < juryQ ρ (-1) := jury_q_neg_one_pos hρ
  have hb_pos : 0 < (2 * ρ + 3) / (2 * ρ + 1) := div_pos (by linarith) hpos
  have hb_lt2 : (2 * ρ + 3) / (2 * ρ + 1) < 2 := by
    rw [div_lt_iff₀ hpos]
    linarith
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have hdiff : juryQ ρ lam - juryQ ρ (-1) =
        (lam + 1) * (lam - 1 - (2 * ρ + 3) / (2 * ρ + 1)) := by
      unfold juryQ; ring
    have hprod : 0 ≤ (lam + 1) * (lam - 1 - (2 * ρ + 3) / (2 * ρ + 1)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · by_contra hge
    push Not at hge
    have hdiff : juryQ ρ lam - juryQ ρ 1 =
        (lam - 1) * (lam + 1 - (2 * ρ + 3) / (2 * ρ + 1)) := by
      unfold juryQ; ring
    have hprod : 0 ≤ (lam - 1) * (lam + 1 - (2 * ρ + 3) / (2 * ρ + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- For `ρ > 1` and negative discriminant `5 - 4 * ρ ^ 2 < 0`, any non-real conjugate
root `a + b i` (`b ≠ 0`) of `juryQ ρ` satisfies `|λ|² = juryQ ρ 0 < 1`. -/
theorem jury_complex_mod_sq_lt_one {ρ a b : ℝ} (hρ : 1 < ρ)
    (_hdisc : 5 - 4 * ρ ^ 2 < 0) (hb : b ≠ 0)
    (hre : a ^ 2 - b ^ 2 - ((2 * ρ + 3) / (2 * ρ + 1)) * a + (ρ + 1) / (2 * ρ + 1) = 0)
    (him : 2 * a * b - ((2 * ρ + 3) / (2 * ρ + 1)) * b = 0) :
    a ^ 2 + b ^ 2 = juryQ ρ 0 ∧ a ^ 2 + b ^ 2 < 1 := by
  have ha : 2 * a = (2 * ρ + 3) / (2 * ρ + 1) := by
    have : (2 * a - (2 * ρ + 3) / (2 * ρ + 1)) * b = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hb
    linarith
  have hmod : a ^ 2 + b ^ 2 = juryQ ρ 0 := by
    unfold juryQ
    have hsub : ((2 * ρ + 3) / (2 * ρ + 1)) * a = 2 * a ^ 2 := by
      rw [← ha]; ring
    linarith [hre, hsub]
  exact ⟨hmod, hmod.symm ▸ jury_q_zero_lt_one hρ⟩

/-- Strict eigenvalue gap `0 < μ < lam2 < lam < 1`. -/
theorem strict_lambda_gap {μ r_inv rho_m_inv_sqrt : ℝ}
    (hμ : 0 < μ) (hμr : μ < r_inv) (hr1 : r_inv < 1) (hρ1 : rho_m_inv_sqrt < 1) :
    let lam2 := (μ + r_inv) / 2
    let lam := max ((1 + lam2) / 2) rho_m_inv_sqrt
    0 < μ ∧ μ < lam2 ∧ lam2 < lam ∧ lam < 1 := by
  dsimp only
  refine ⟨hμ, by linarith, ?_, ?_⟩
  · exact lt_max_of_lt_left (by linarith)
  · exact max_lt (by linarith) hρ1

/-! ## Section 2: Explicit `Z_3(N)` Elementary Bounds -/

/-- Explicit threshold bound: for `ε > 0`, `u = max (2/ε) e`, and `z ≥ u log u`,
we have `log z / z < ε`. -/
theorem inv_log_bound {ε z : ℝ} (hε : 0 < ε)
    (hz : max (2 / ε) (Real.exp 1) * Real.log (max (2 / ε) (Real.exp 1)) ≤ z) :
    Real.log z / z < ε := by
  set u := max (2 / ε) (Real.exp 1)
  set Z := u * Real.log u
  have he_le_u : Real.exp 1 ≤ u := le_max_right _ _
  have h2e_le_u : 2 / ε ≤ u := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) he_le_u
  have hlog_u_ge1 : 1 ≤ Real.log u := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) he_le_u
  have hlog_u_pos : 0 < Real.log u := by linarith
  have hZ_ge_u : u ≤ Z := by
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * Real.log u := mul_le_mul_of_nonneg_left hlog_u_ge1 (le_of_lt hu_pos)
  have hZ_ge_e : Real.exp 1 ≤ Z := le_trans he_le_u hZ_ge_u
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 1) hZ_ge_e
  have hlog_Z_ge1 : 1 ≤ Real.log Z := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos 1) hZ_ge_e
  have hz_pos : 0 < z := lt_of_lt_of_le hZ_pos hz
  -- Monotonicity: log z / z ≤ log Z / Z since e ≤ Z ≤ z
  have hmono : Real.log z / z ≤ Real.log Z / Z := by
    rw [div_le_div_iff₀ hz_pos hZ_pos]
    have hlog_div : Real.log (z / Z) ≤ z / Z - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hz_pos hZ_pos)
    have hlog_sub : Real.log z - Real.log Z ≤ (z - Z) / Z := by
      have h1 : Real.log (z / Z) = Real.log z - Real.log Z :=
        Real.log_div (ne_of_gt hz_pos) (ne_of_gt hZ_pos)
      have h2 : z / Z - 1 = (z - Z) / Z := by field_simp [ne_of_gt hZ_pos]
      linarith
    have hmul : Z * (Real.log z - Real.log Z) ≤ z - Z := by
      have := mul_le_mul_of_nonneg_left hlog_sub (le_of_lt hZ_pos)
      have hcancel : Z * ((z - Z) / Z) = z - Z := mul_div_cancel₀ _ (ne_of_gt hZ_pos)
      linarith
    have hlin : z - Z ≤ (z - Z) * Real.log Z := by
      nlinarith [hz, hlog_Z_ge1]
    linarith
  -- At Z = u log u: log Z / Z < 2 / u ≤ ε
  have hat_Z : Real.log Z / Z < 2 / u := by
    have hlogZ : Real.log Z = Real.log u + Real.log (Real.log u) :=
      Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hlog_u_pos)
    have hloglog : Real.log (Real.log u) < Real.log u := by
      have := Real.log_le_sub_one_of_pos hlog_u_pos
      linarith
    have hnum : Real.log Z < 2 * Real.log u := by linarith
    calc Real.log Z / Z
        < (2 * Real.log u) / (u * Real.log u) :=
          div_lt_div_of_pos_right hnum hZ_pos
      _ = 2 / u := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hlog_u_pos]
  have h2u_le : 2 / u ≤ ε := by
    rw [div_le_iff₀ hu_pos]
    have := (div_le_iff₀ hε).mp h2e_le_u
    linarith
  exact lt_of_le_of_lt hmono (lt_of_lt_of_le hat_Z h2u_le)

/-- Elementary exponential supremum bound: for `α > 0` and `x ≥ 0`,
`(1 + x) * exp (-α * x) ≤ max 1 (exp α / (exp 1 * α))`. -/
theorem sup_1pk_r_pow_exp {α x : ℝ} (hα : 0 < α) (_hx : 0 ≤ x) :
    (1 + x) * Real.exp (-α * x) ≤ max 1 (Real.exp α / (Real.exp 1 * α)) := by
  have hbase : α * (1 + x) ≤ Real.exp (α * (1 + x) - 1) := by
    have := Real.add_one_le_exp (α * (1 + x) - 1)
    linarith
  have hsplit : Real.exp (α * (1 + x) - 1) =
      (Real.exp α / Real.exp 1) * Real.exp (α * x) := by
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit] at hbase
  have hbound : (1 + x) * Real.exp (-α * x) ≤ Real.exp α / (Real.exp 1 * α) := by
    have hexp_pos : 0 < Real.exp (-α * x) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hbase (le_of_lt hexp_pos)
    have hcancel : Real.exp (α * x) * Real.exp (-α * x) = 1 := by
      rw [← Real.exp_add]
      simp
    have hrhs : (Real.exp α / Real.exp 1) * Real.exp (α * x) * Real.exp (-α * x) =
        Real.exp α / Real.exp 1 := by
      rw [mul_assoc, hcancel, mul_one]
    rw [hrhs] at hmul
    have hdiv : (1 + x) * Real.exp (-α * x) ≤ (Real.exp α / Real.exp 1) / α := by
      rw [le_div_iff₀ hα]
      linarith
    have heq : (Real.exp α / Real.exp 1) / α = Real.exp α / (Real.exp 1 * α) := by
      rw [div_div]
    linarith
  exact le_trans hbound (le_max_right _ _)

/-- Explicit power-growth bound: for `r > 1` and `k : ℕ`,
`(1 + k) * r ^ (-k / 2) ≤ max 1 (2 * sqrt r / (exp 1 * log r))`. -/
theorem sup_1pk_r_pow {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (1 + (k : ℝ)) * r ^ (-(k : ℝ) / 2) ≤
      max 1 (2 * Real.sqrt r / (Real.exp 1 * Real.log r)) := by
  have hr_pos : 0 < r := by linarith
  have hlog_pos : 0 < Real.log r := Real.log_pos hr
  set α := Real.log r / 2
  have hα_pos : 0 < α := half_pos hlog_pos
  have hrpow : r ^ (-(k : ℝ) / 2) = Real.exp (-α * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hr_pos]
    congr 1
    simp only [α]
    ring
  have hconst : Real.exp α / (Real.exp 1 * α) =
      2 * Real.sqrt r / (Real.exp 1 * Real.log r) := by
    have hexp_α : Real.exp α = Real.sqrt r := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos]
      congr 1
      simp only [α]
      ring
    rw [hexp_α]
    simp only [α]
    have he_pos : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    field_simp [he_pos, ne_of_gt hlog_pos]
  rw [hrpow, ← hconst]
  exact sup_1pk_r_pow_exp hα_pos (Nat.cast_nonneg k)

/-- Polynomial-Gaussian bound: for all `t ≥ 0`,
`t ^ 4 * exp (-t ^ 2 / 8) ≤ (16 / exp 1) ^ 2`. -/
theorem poly_gauss_bound {t : ℝ} (_ht : 0 ≤ t) :
    t ^ 4 * Real.exp (-t ^ 2 / 8) ≤ (16 / Real.exp 1) ^ 2 := by
  set s := t ^ 2 / 16
  have hs_nn : 0 ≤ s := by positivity
  have h1 : s ≤ Real.exp (s - 1) := by
    have := Real.add_one_le_exp (s - 1)
    linarith
  have h2 : s * Real.exp (-s) ≤ 1 / Real.exp 1 := by
    have hexp_nn : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos (-s))
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_nn
    have hrhs : Real.exp (s - 1) * Real.exp (-s) = 1 / Real.exp 1 := by
      rw [← Real.exp_add]
      have : s - 1 + -s = -1 := by ring
      rw [this, Real.exp_neg, one_div]
    linarith
  have hsq : (s * Real.exp (-s)) ^ 2 ≤ (1 / Real.exp 1) ^ 2 := by
    have hnn : 0 ≤ s * Real.exp (-s) := mul_nonneg hs_nn (le_of_lt (Real.exp_pos _))
    exact pow_le_pow_left₀ hnn h2 2
  have hmul256 : 256 * (s * Real.exp (-s)) ^ 2 ≤ 256 * (1 / Real.exp 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hlhs : 256 * (s * Real.exp (-s)) ^ 2 = t ^ 4 * Real.exp (-t ^ 2 / 8) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hpow : (256 : ℝ) * s ^ 2 = t ^ 4 := by simp only [s]; ring
    have hexp : (2 : ℕ) * (-s) = -t ^ 2 / 8 := by simp only [s]; push_cast; ring
    rw [hexp, ← mul_assoc, hpow]
  have hrhs : (256 : ℝ) * (1 / Real.exp 1) ^ 2 = (16 / Real.exp 1) ^ 2 := by ring
  linarith

/-- Bernoulli inequality in difference form: for `x > 0` and `1 ≤ d`,
`(d : ℝ) * x ≤ (1 + x) ^ d - 1`. -/
theorem bernoulli_geom_dd {x : ℝ} (hx : 0 < x) {d : ℕ} (_hd : 1 ≤ d) :
    (d : ℝ) * x ≤ (1 + x) ^ d - 1 := by
  have h : 1 + (d : ℝ) * x ≤ (1 + x) ^ d := by
    clear _hd
    induction d with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hnx2 : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg hn (sq_nonneg x)
      linarith [hmul, hnx2]
  linarith

/-- Geometric tail sum: for `0 ≤ q < 1`, `∑' d : ℕ, q ^ (d + 1) = q / (1 - q)`. -/
theorem geom_tail_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' d : ℕ, q ^ (d + 1)) = q / (1 - q) := by
  have heq : (fun d : ℕ => q ^ (d + 1)) = (fun d : ℕ => q * q ^ d) := by
    ext d
    rw [pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

end V77OP2Bound1
