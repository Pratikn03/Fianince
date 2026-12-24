import Mathlib

/-!
# V77_KinIdentities: Formalization of `prop:kin_id` and `cor:kin_rev` (ii)

Labels covered:
- `T-prop:kin_id` (status: **FULL**):
  Two identities for every joint law of `(V, X)` with `V ~ N(0, 1)`, independent of `U ~ N(0, 1)`,
  with `p(y) = E[V | Y = y]` (`bayesP μ y`), `Y = X + U`, `q = E[p(Y)^2] = 1 - w`, `l = E[U p(Y)]`:
  1. `eq:kin_bes`: `w * (1 - w) - l^2 = E[(p(Y) - q V - l U)^2]`
  2. `eq:kin_id`: `l - l_0 = ((N - 1) / (2 √N)) * (w - w_0) - ((N + 1) / (2 √N)) * E[(p(Y) - λ_0 Y_0)^2]`
     for every `N ≥ 1`
  3. `eq:kin_one`: `1/2 - l = E[(p(Y) - (1/2)(V + U))^2]` (the `N = 1` case)
  4. Cauchy–Schwarz / Bessel bound: `l^2 ≤ w * (1 - w)` and `|l| ≤ √(w * (1 - w))`
  5. Equality case: for `l ≠ 0`, `|l| = √(w * (1 - w))` iff `∃ c d : ℝ, ∀ᵐ (v, x) ∂μ, x = c * v + d`
  6. Example `X = -V`: `l = -1/2` and `w = 1/2`.
- `T-cor:kin_rev` (ii) (status: **CORE** for the equilibrium link; **FULL** for the implication
  from `w > κ(z)` and the four numeric CDF bounds):
  - `cor_kin_rev_ii`: for `N ≥ 1`, if `κ(z) ≥ N/(N+1)`, `w > κ(z)`, `w ≤ 1`, and `l^2 ≤ w(1-w)`,
    then `|l| < l_0` (and hence `l < l_0`).
  - Numeric conditions proved rigorously from the standard normal CDF definition
    `normalCDF z = (gaussianReal 0 1).real (Iic z)` and `kappa z = 2 * normalCDF z - 1`:
    - `kappa_ge_two_thirds`: `z ≥ 0.968 → 2/3 ≤ κ(z)` (`N = 2`)
    - `kappa_ge_three_fourths`: `z ≥ 1.151 → 3/4 ≤ κ(z)` (`N = 3`)
    - `kappa_ge_five_sixths`: `z ≥ 1.383 → 5/6 ≤ κ(z)` (`N = 5`)
    - `kappa_ge_ten_elevenths`: `z ≥ 1.691 → 10/11 ≤ κ(z)` (`N = 10`)

## Public declarations
- Definitions: `gam`, `lam0`, `w0`, `q0`, `l0`, `bayesNum`, `bayesDen`, `bayesP`,
  `jointLaw`, `qVal`, `wVal`, `lVal`, `normalCDF`, `kappa`
- Abstract L² moment identities (`prop:kin_id`):
  `kin_expand`, `kin_bessel_of_orth`, `kin_loss_sq_le_of_orth`, `kin_abs_loss_le_of_orth`,
  `kin_id_of_orth`, `kin_one_of_orth`
- Joint-law Bayes posterior properties & `prop:kin_id`:
  `bayesDen_pos`, `bayesNum_cont`, `bayesDen_cont`, `bayesP_cont`,
  `bayesP_sq_int`, `bayesP_orth`, `kin_bessel`, `kin_loss_sq_le`, `kin_abs_loss_le`,
  `kin_w_mem_Icc`, `kin_id`, `kin_one`, `kin_eq_iff_affine`, `kin_example_neg_id`
- `cor:kin_rev` (ii) and normal CDF bounds:
  `kappa_mono`, `kappa_eq_integral`, `exp_neg_ge_taylor_even`, `kappa_ge_taylor`,
  `kappa_ge_two_thirds`, `kappa_ge_three_fourths`, `kappa_ge_five_sixths`, `kappa_ge_ten_elevenths`,
  `cor_kin_rev_ii`, `cor_kin_rev_ii_num`

## Differences from printed statement
1. In `T-prop:kin_id`, the underlying probability space for `(V, X)` is modeled concretely as a
   probability measure `μ : Measure (ℝ × ℝ)` with first marginal `μ.map Prod.fst = gaussianReal 0 1`,
   independent of `U ~ gaussianReal 0 1` via the product measure `μ.prod (gaussianReal 0 1)`.
   The posterior expectation `p(y) = E[V | Y = y]` is written concretely as the Bayes ratio
   `bayesP μ y = (∫ vx, vx.1 * exp (-(y - vx.2)^2 / 2) ∂μ) / (∫ vx, exp (-(y - vx.2)^2 / 2) ∂μ)`.
   This matches the printed proof's formula `E[V φ(y - X)] / E[φ(y - X)]` exactly (the constant
   `(√(2π))⁻¹` cancels).
2. In `T-prop:kin_id`, `eq:kin_id` is proved for all real `N ≥ 1` (hence also for all natural `N ≥ 1`).
3. In `T-cor:kin_rev` (ii), the paper invokes Theorem `thm:kfb_pure` to obtain `w > κ(z)` (and `w ≤ 1`
   from `w = 1 - E[p(Y)^2]`) for every equilibrium in pure strategies or with a common signal.
   Theorem `thm:kfb_pure` is not formalized in this file, so `w > κ(z)` and `w ≤ 1` (along with
   `l^2 ≤ w(1 - w)`, which follows from `kin_loss_sq_le`) are taken as hypotheses in
   `cor_kin_rev_ii` and `cor_kin_rev_ii_num`.
4. `cor_kin_rev_ii` proves the stronger conclusion `|l| < l0 N` (from which `l < l0 N` follows
   without needing the paper's remark `l > 0`).
5. The four decimal thresholds `0.968`, `1.151`, `1.383`, `1.691` are proved rigorously using the
   degree-15 alternating Taylor lower bound for `exp(-t^2/2)` and `Real.pi_lt_d6` (pure kernel
   proofs, no computational reflection or computer-assisted axioms).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace V77KinIdentities

/-- Standard normal distribution `N(0, 1)`. -/
noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1

/-- Linear-equilibrium Kyle lambda `λ₀ = √N / (N + 1)`. -/
noncomputable def lam0 (N : ℝ) : ℝ := √N / (N + 1)

/-- Linear-equilibrium pricing error `w₀ = 1 / (N + 1)`. -/
noncomputable def w0 (N : ℝ) : ℝ := 1 / (N + 1)

/-- Linear-equilibrium `q₀ = 1 - w₀ = N / (N + 1)`. -/
noncomputable def q0 (N : ℝ) : ℝ := N / (N + 1)

/-- Linear-equilibrium noise-trader loss `l₀ = √N / (N + 1)`. -/
noncomputable def l0 (N : ℝ) : ℝ := √N / (N + 1)

lemma l0_eq_lam0 (N : ℝ) : l0 N = lam0 N := rfl

lemma l0_sq {N : ℝ} (hN : 0 ≤ N) : l0 N ^ 2 = N / (N + 1) ^ 2 := by
  unfold l0
  rw [div_pow, sq_sqrt hN]

lemma l0_nonneg (N : ℝ) (hN : 0 ≤ N) : 0 ≤ l0 N := by
  unfold l0
  exact div_nonneg (sqrt_nonneg N) (by linarith)

/-! ### Part 1: Abstract `L²` moment identities (`prop:kin_id`) -/

section AbstractMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Expansion of `E[(p(Y) - α V - β U)²]` given `E[V²] = E[U²] = 1`, `E[UV] = 0`,
and Bayes orthogonality `E[V p(Y)] = E[p(Y)²]`. -/
theorem kin_expand {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P)
    (α β : ℝ) :
    let q := ∫ ω, PY ω ^ 2 ∂P
    let l := ∫ ω, U ω * PY ω ∂P
    ∫ ω, (PY ω - α * V ω - β * U ω) ^ 2 ∂P =
      q - 2 * α * q - 2 * β * l + α ^ 2 + β ^ 2 := by
  intro q l
  have hrew : (fun ω => (PY ω - α * V ω - β * U ω) ^ 2) =
      fun ω =>
        ((((PY ω ^ 2 + (-(2 * α)) * (V ω * PY ω)) + (-(2 * β)) * (U ω * PY ω)) +
          α ^ 2 * V ω ^ 2) + β ^ 2 * U ω ^ 2) + (2 * α * β) * (U ω * V ω) := by
    ext ω; ring
  rw [hrew]
  have h1 : Integrable (fun ω => PY ω ^ 2 + -(2 * α) * (V ω * PY ω)) P :=
    hPY2_int.add (hVP_int.const_mul (-(2 * α)))
  have h2 : Integrable (fun ω => (PY ω ^ 2 + -(2 * α) * (V ω * PY ω)) + -(2 * β) * (U ω * PY ω)) P :=
    h1.add (hUP_int.const_mul (-(2 * β)))
  have h3 : Integrable (fun ω => ((PY ω ^ 2 + -(2 * α) * (V ω * PY ω)) + -(2 * β) * (U ω * PY ω)) + α ^ 2 * V ω ^ 2) P :=
    h2.add (hV2_int.const_mul (α ^ 2))
  have h4 : Integrable (fun ω => (((PY ω ^ 2 + -(2 * α) * (V ω * PY ω)) + -(2 * β) * (U ω * PY ω)) + α ^ 2 * V ω ^ 2) + β ^ 2 * U ω ^ 2) P :=
    h3.add (hU2_int.const_mul (β ^ 2))
  have h5 := hUV_int.const_mul (2 * α * β)
  rw [integral_add h4 h5,
      integral_add h3 (hU2_int.const_mul (β ^ 2)),
      integral_add h2 (hV2_int.const_mul (α ^ 2)),
      integral_add h1 (hUP_int.const_mul (-(2 * β))),
      integral_add hPY2_int (hVP_int.const_mul (-(2 * α)))]
  simp only [integral_const_mul, hV2, hU2, hUV, hVP]
  change q + -(2 * α) * q + -(2 * β) * l + α ^ 2 * 1 + β ^ 2 * 1 + 2 * α * β * 0 = _
  ring

/-- `w = E[(V - p(Y))²] = 1 - E[p(Y)²] = 1 - q`. -/
lemma kin_w_eq_one_sub_q {V PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P) :
    ∫ ω, (V ω - PY ω) ^ 2 ∂P = 1 - ∫ ω, PY ω ^ 2 ∂P := by
  have hrew : (fun ω => (V ω - PY ω) ^ 2) =
      fun ω => (V ω ^ 2 + (-2 : ℝ) * (V ω * PY ω)) + PY ω ^ 2 := by
    ext ω; ring
  have h1 : Integrable (fun ω => V ω ^ 2 + (-2 : ℝ) * (V ω * PY ω)) P :=
    hV2_int.add (hVP_int.const_mul (-2))
  rw [hrew, integral_add h1 hPY2_int,
      integral_add hV2_int (hVP_int.const_mul (-2)), integral_const_mul, hV2, hVP]
  ring

/-- Identity `eq:kin_bes` in abstract `L²` form: `w(1-w) - l² = E[(p(Y) - qV - lU)²]`. -/
theorem kin_bessel_of_orth {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P) :
    let q := ∫ ω, PY ω ^ 2 ∂P
    let w := ∫ ω, (V ω - PY ω) ^ 2 ∂P
    let l := ∫ ω, U ω * PY ω ∂P
    w * (1 - w) - l ^ 2 = ∫ ω, (PY ω - q * V ω - l * U ω) ^ 2 ∂P := by
  intro q w l
  have hw : w = 1 - q := kin_w_eq_one_sub_q hV2_int hPY2_int hVP_int hV2 hVP
  have hexp := kin_expand hV2_int hU2_int hPY2_int hUV_int hVP_int hUP_int hV2 hU2 hUV hVP q l
  dsimp only at hexp
  rw [hexp, hw]
  ring

/-- `l² ≤ w(1 - w)` in abstract `L²` form. -/
theorem kin_loss_sq_le_of_orth {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P) :
    let w := ∫ ω, (V ω - PY ω) ^ 2 ∂P
    let l := ∫ ω, U ω * PY ω ∂P
    l ^ 2 ≤ w * (1 - w) := by
  intro w l
  have hbes := kin_bessel_of_orth hV2_int hU2_int hPY2_int hUV_int hVP_int hUP_int hV2 hU2 hUV hVP
  dsimp only at hbes
  have hnn : 0 ≤ ∫ ω, (PY ω - (∫ ω, PY ω ^ 2 ∂P) * V ω - l * U ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- `|l| ≤ √(w(1 - w))` in abstract `L²` form. -/
theorem kin_abs_loss_le_of_orth {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P) :
    let w := ∫ ω, (V ω - PY ω) ^ 2 ∂P
    let l := ∫ ω, U ω * PY ω ∂P
    |l| ≤ √(w * (1 - w)) := by
  intro w l
  have h := kin_loss_sq_le_of_orth hV2_int hU2_int hPY2_int hUV_int hVP_int hUP_int hV2 hU2 hUV hVP
  dsimp only at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- Identity `eq:kin_id` in abstract `L²` form, for every real `N ≥ 1`. -/
theorem kin_id_of_orth {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P)
    {N : ℝ} (hN : 1 ≤ N) :
    let w := ∫ ω, (V ω - PY ω) ^ 2 ∂P
    let l := ∫ ω, U ω * PY ω ∂P
    l - l0 N =
      (N - 1) / (2 * √N) * (w - w0 N) -
      (N + 1) / (2 * √N) * ∫ ω, (PY ω - lam0 N * (√N * V ω + U ω)) ^ 2 ∂P := by
  intro w l
  have hNpos : 0 < N := by linarith
  have hN1pos : 0 < N + 1 := by linarith
  have hspos : 0 < √N := Real.sqrt_pos.2 hNpos
  have hssq : √N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hw : w = 1 - ∫ ω, PY ω ^ 2 ∂P := kin_w_eq_one_sub_q hV2_int hPY2_int hVP_int hV2 hVP
  have hrew : (fun ω => (PY ω - lam0 N * (√N * V ω + U ω)) ^ 2) =
      fun ω => (PY ω - (N / (N + 1)) * V ω - lam0 N * U ω) ^ 2 := by
    ext ω
    unfold lam0
    have hmul : √N / (N + 1) * (√N * V ω + U ω) = N / (N + 1) * V ω + √N / (N + 1) * U ω := by
      have : √N * √N = N := by rw [← sq, hssq]
      field_simp
      rw [mul_add, ← mul_assoc, this]
    rw [hmul]; ring
  rw [hrew]
  have hexp := kin_expand hV2_int hU2_int hPY2_int hUV_int hVP_int hUP_int hV2 hU2 hUV hVP
    (N / (N + 1)) (lam0 N)
  dsimp only at hexp
  rw [hexp, hw]
  unfold l0 lam0 w0
  field_simp [hN1pos.ne', hspos.ne']
  nlinarith [hssq]

/-- Identity `eq:kin_one` in abstract `L²` form (`N = 1`). -/
theorem kin_one_of_orth {V U PY : Ω → ℝ}
    (hV2_int : Integrable (fun ω => V ω ^ 2) P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hPY2_int : Integrable (fun ω => PY ω ^ 2) P)
    (hUV_int : Integrable (fun ω => U ω * V ω) P)
    (hVP_int : Integrable (fun ω => V ω * PY ω) P)
    (hUP_int : Integrable (fun ω => U ω * PY ω) P)
    (hV2 : ∫ ω, V ω ^ 2 ∂P = 1)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (hUV : ∫ ω, U ω * V ω ∂P = 0)
    (hVP : ∫ ω, V ω * PY ω ∂P = ∫ ω, PY ω ^ 2 ∂P) :
    let l := ∫ ω, U ω * PY ω ∂P
    (1 : ℝ) / 2 - l = ∫ ω, (PY ω - (1 / 2 : ℝ) * (V ω + U ω)) ^ 2 ∂P := by
  intro l
  have h := kin_id_of_orth hV2_int hU2_int hPY2_int hUV_int hVP_int hUP_int hV2 hU2 hUV hVP
    (N := 1) le_rfl
  dsimp only at h
  unfold l0 lam0 at h
  norm_num at h
  have hrew : (fun ω => (PY ω - 1 / 2 * (V ω + U ω)) ^ 2) =
      fun ω => (PY ω - (1 / 2 : ℝ) * (V ω + U ω)) ^ 2 := rfl
  linarith

end AbstractMoments

/-! ### Part 2: General joint law `(V, X)` with `V ~ N(0, 1)` independent of `U ~ N(0, 1)` -/

section JointLaw

/-- Gaussian likelihood kernel `exp (-(y - x)² / 2)` (unnormalized; `(√(2π))⁻¹` cancels). -/
private noncomputable def gaussKer (y x : ℝ) : ℝ := Real.exp (-((y - x) ^ 2 / 2))

private lemma gaussKer_pos (y x : ℝ) : 0 < gaussKer y x := Real.exp_pos _

private lemma gaussKer_le_one (y x : ℝ) : gaussKer y x ≤ 1 := by
  unfold gaussKer
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - x)])

private lemma gaussKer_cont (x : ℝ) : Continuous fun y => gaussKer y x := by
  unfold gaussKer; fun_prop

private lemma gaussKer_meas : Measurable fun p : ℝ × ℝ => gaussKer p.1 p.2 := by
  unfold gaussKer; fun_prop

/-- Numerator of the Bayes posterior expectation `E[V | Y = y]`. -/
noncomputable def bayesNum (μ : Measure (ℝ × ℝ)) (y : ℝ) : ℝ :=
  ∫ vx, vx.1 * gaussKer y vx.2 ∂μ

/-- Denominator of the Bayes posterior expectation `E[V | Y = y]`. -/
noncomputable def bayesDen (μ : Measure (ℝ × ℝ)) (y : ℝ) : ℝ :=
  ∫ vx, gaussKer y vx.2 ∂μ

/-- Bayes posterior expectation `p(y) = E[V | Y = y]`. -/
noncomputable def bayesP (μ : Measure (ℝ × ℝ)) (y : ℝ) : ℝ :=
  bayesNum μ y / bayesDen μ y

/-- Joint law of `((V, X), U)` where `(V, X) ~ μ` and `U ~ N(0, 1)` independently. -/
noncomputable abbrev jointLaw (μ : Measure (ℝ × ℝ)) : Measure ((ℝ × ℝ) × ℝ) :=
  μ.prod gam

/-- `q = E[p(Y)²]`. -/
noncomputable def qVal (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ ω, bayesP μ (ω.1.2 + ω.2) ^ 2 ∂(jointLaw μ)

/-- `w = E[(V - p(Y))²]`. -/
noncomputable def wVal (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ ω, (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) ^ 2 ∂(jointLaw μ)

/-- `l = E[U p(Y)]`. -/
noncomputable def lVal (μ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ ω, ω.2 * bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ)

private lemma gam_int_sq : Integrable (fun v : ℝ => v ^ 2) gam := by
  have h : MemLp id 2 gam := memLp_id_gaussianReal 2
  exact h.integrable_sq

private lemma gam_int_id : Integrable (fun v : ℝ => v) gam := by
  have h : MemLp id 1 gam := memLp_id_gaussianReal 1
  exact (memLp_one_iff_integrable.1 h)

private lemma gam_int_abs : Integrable (fun v : ℝ => |v|) gam :=
  gam_int_id.abs

private lemma gam_integral_id : ∫ v : ℝ, v ∂gam = 0 := by
  simp

private lemma gam_integral_sq : ∫ v : ℝ, v ^ 2 ∂gam = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

private lemma fst_int_sq (μ : Measure (ℝ × ℝ)) (hV : μ.map Prod.fst = gam) :
    Integrable (fun vx : ℝ × ℝ => vx.1 ^ 2) μ := by
  have h := gam_int_sq
  rw [← hV] at h
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h

private lemma fst_int_abs (μ : Measure (ℝ × ℝ)) (hV : μ.map Prod.fst = gam) :
    Integrable (fun vx : ℝ × ℝ => |vx.1|) μ := by
  have h := gam_int_abs
  rw [← hV] at h
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h

private lemma fst_integral_id (μ : Measure (ℝ × ℝ)) (hV : μ.map Prod.fst = gam) :
    ∫ vx : ℝ × ℝ, vx.1 ∂μ = 0 := by
  have h := integral_map (μ := μ) (φ := Prod.fst) (f := id) (by fun_prop) (by fun_prop)
  rw [hV] at h
  change ∫ v : ℝ, v ∂gam = ∫ vx : ℝ × ℝ, vx.1 ∂μ at h
  rw [gam_integral_id] at h
  exact h.symm

private lemma fst_integral_sq (μ : Measure (ℝ × ℝ)) (hV : μ.map Prod.fst = gam) :
    ∫ vx : ℝ × ℝ, vx.1 ^ 2 ∂μ = 1 := by
  have h := integral_map (μ := μ) (φ := Prod.fst) (f := fun v : ℝ => v ^ 2) (by fun_prop) (by fun_prop)
  rw [hV, gam_integral_sq] at h
  exact h.symm

/-- `bayesDen μ y > 0` for every probability measure `μ` and every `y : ℝ`. -/
theorem bayesDen_pos (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (y : ℝ) :
    0 < bayesDen μ y := by
  unfold bayesDen
  have hint : Integrable (fun vx : ℝ × ℝ => gaussKer y vx.2) μ :=
    (integrable_const (1 : ℝ)).mono' (by unfold gaussKer; fun_prop)
      (Eventually.of_forall fun vx => by
        rw [Real.norm_of_nonneg (gaussKer_pos _ _).le]
        exact gaussKer_le_one _ _)
  rw [integral_pos_iff_support_of_nonneg (fun vx => (gaussKer_pos _ _).le) hint]
  have hsupp : Function.support (fun vx : ℝ × ℝ => gaussKer y vx.2) = Set.univ := by
    ext vx; simp [(gaussKer_pos y vx.2).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- `bayesDen μ` is continuous on `ℝ` (dominated convergence). -/
theorem bayesDen_cont (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    Continuous (bayesDen μ) := by
  unfold bayesDen
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro y; exact (by unfold gaussKer; fun_prop : Measurable _).aestronglyMeasurable
  · intro y; exact Eventually.of_forall fun vx => by
      rw [Real.norm_of_nonneg (gaussKer_pos _ _).le]
      exact gaussKer_le_one _ _
  · exact Eventually.of_forall fun vx => gaussKer_cont vx.2

/-- `bayesNum μ` is continuous on `ℝ` (dominated convergence). -/
theorem bayesNum_cont (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Continuous (bayesNum μ) := by
  unfold bayesNum
  refine continuous_of_dominated (bound := fun vx : ℝ × ℝ => |vx.1|) ?_ ?_ (fst_int_abs μ hV) ?_
  · intro y; exact (by unfold gaussKer; fun_prop : Measurable _).aestronglyMeasurable
  · intro y; exact Eventually.of_forall fun vx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKer_pos _ _).le]
      exact mul_le_of_le_one_right (abs_nonneg _) (gaussKer_le_one _ _)
  · exact Eventually.of_forall fun vx => continuous_const.mul (gaussKer_cont vx.2)

/-- `bayesP μ` is continuous on `ℝ`. -/
theorem bayesP_cont (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Continuous (bayesP μ) :=
  (bayesNum_cont μ hV).div (bayesDen_cont μ) (fun y => (bayesDen_pos μ y).ne')

/-- Shift identity for the standard normal measure `gam`. -/
private lemma gam_shift (x : ℝ) :
    gam.map (fun u => x + u) = volume.withDensity fun y =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer y x) := by
  rw [gaussianReal_map_const_add,
      gaussianReal_of_var_ne_zero (0 + x) one_ne_zero]
  congr 1; ext y
  unfold gaussianPDF gaussianPDFReal gaussKer
  congr 1
  simp only [NNReal.coe_one, zero_add, mul_one, neg_div]

/-- Integrability of `gaussKer y vx.2` against `μ`. -/
private lemma bayesDen_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (y : ℝ) :
    Integrable (fun vx : ℝ × ℝ => gaussKer y vx.2) μ :=
  (integrable_const (1 : ℝ)).mono' (by unfold gaussKer; fun_prop)
    (Eventually.of_forall fun vx => by
      rw [Real.norm_of_nonneg (gaussKer_pos _ _).le]
      exact gaussKer_le_one _ _)

/-- Integrability of `vx.1 * gaussKer y vx.2` against `μ`. -/
private lemma bayesNum_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (y : ℝ) :
    Integrable (fun vx : ℝ × ℝ => vx.1 * gaussKer y vx.2) μ :=
  (fst_int_abs μ hV).mono' (by unfold gaussKer; fun_prop)
    (Eventually.of_forall fun vx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKer_pos _ _).le]
      exact mul_le_of_le_one_right (abs_nonneg _) (gaussKer_le_one _ _))

/-- Integrability of `vx.1^2 * gaussKer y vx.2` against `μ`. -/
private lemma bayesSq_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (y : ℝ) :
    Integrable (fun vx : ℝ × ℝ => vx.1 ^ 2 * gaussKer y vx.2) μ :=
  (fst_int_sq μ hV).mono' (by unfold gaussKer; fun_prop)
    (Eventually.of_forall fun vx => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (gaussKer_pos _ _).le]
      exact mul_le_of_le_one_right (sq_nonneg _) (gaussKer_le_one _ _))

/-- Posterior centering: `∫ (v - p(y)) gaussKer(y, x) dμ = 0`. -/
private lemma bayesP_center (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (y : ℝ) :
    ∫ vx, (vx.1 - bayesP μ y) * gaussKer y vx.2 ∂μ = 0 := by
  have hrew : (fun vx : ℝ × ℝ => (vx.1 - bayesP μ y) * gaussKer y vx.2) =
      fun vx => vx.1 * gaussKer y vx.2 - bayesP μ y * gaussKer y vx.2 := by ext vx; ring
  rw [hrew, integral_sub (bayesNum_int μ hV y) ((bayesDen_int μ y).const_mul _),
      integral_const_mul]
  change bayesNum μ y - bayesP μ y * bayesDen μ y = 0
  unfold bayesP
  rw [div_mul_cancel₀ _ (bayesDen_pos μ y).ne', sub_self]

/-- Change of variables from `((V, X), U) ~ μ.prod gam` to `((V, X), Y) ~ (μ.prod volume)` with
density `(√(2π))⁻¹ * gaussKer y x`. -/
private lemma law_VXY (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    (jointLaw μ).map (fun ω => (ω.1, ω.1.2 + ω.2)) =
      (μ.prod (volume : Measure ℝ)).withDensity fun p =>
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2) := by
  have hT : Measurable fun ω : (ℝ × ℝ) × ℝ => (ω.1, ω.1.2 + ω.2) := by fun_prop
  have hw : Measurable fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2) := by
    unfold gaussKer; fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hmap : ∫⁻ a, F a ∂((jointLaw μ).map fun ω => (ω.1, ω.1.2 + ω.2)) =
      ∫⁻ ω, F (ω.1, ω.1.2 + ω.2) ∂(jointLaw μ) := lintegral_map hF hT
  have hwd : ∫⁻ a, F a ∂((μ.prod (volume : Measure ℝ)).withDensity fun p =>
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2)) =
      ∫⁻ a, ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer a.2 a.1.2) * F a ∂(μ.prod volume) :=
    lintegral_withDensity_eq_lintegral_mul _ hw hF
  rw [hmap, hwd,
      lintegral_prod (fun ω : (ℝ × ℝ) × ℝ => F (ω.1, ω.1.2 + ω.2)) (hF.comp hT).aemeasurable,
      lintegral_prod (fun a : (ℝ × ℝ) × ℝ => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer a.2 a.1.2) * F a)
        (hw.mul hF).aemeasurable]
  congr 1; ext vx
  have hFv : Measurable fun y => F (vx, y) := by fun_prop
  have h1 : ∫⁻ u, F (vx, vx.2 + u) ∂gam = ∫⁻ y, F (vx, y) ∂(gam.map fun u => vx.2 + u) := by
    rw [lintegral_map hFv (by fun_prop)]
  rw [h1, gam_shift, lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussKer; fun_prop) hFv]
  rfl

private lemma integrable_VXY (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Measurable F) :
    Integrable (fun ω => F (ω.1, ω.1.2 + ω.2)) (jointLaw μ) ↔
      Integrable (fun p => (√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2 * F p) (μ.prod volume) := by
  have hT : Measurable fun ω : (ℝ × ℝ) × ℝ => (ω.1, ω.1.2 + ω.2) := by fun_prop
  have hw : Measurable fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2) := by
    unfold gaussKer; fun_prop
  have h1 := integrable_map_measure (μ := jointLaw μ) (f := fun ω : (ℝ × ℝ) × ℝ => (ω.1, ω.1.2 + ω.2))
    (g := F) hF.aestronglyMeasurable hT.aemeasurable
  rw [law_VXY μ, integrable_withDensity_iff_integrable_smul' hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (gaussKer_pos _ _).le),
    smul_eq_mul] at h1
  exact h1.symm

private lemma integral_VXY (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Measurable F) :
    ∫ ω, F (ω.1, ω.1.2 + ω.2) ∂(jointLaw μ) =
      ∫ p, (√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2 * F p ∂(μ.prod volume) := by
  have hT : Measurable fun ω : (ℝ × ℝ) × ℝ => (ω.1, ω.1.2 + ω.2) := by fun_prop
  have hw : Measurable fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2) := by
    unfold gaussKer; fun_prop
  rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable, law_VXY μ,
      integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (gaussKer_pos _ _).le),
    smul_eq_mul]

/-- `p(Y) ∈ L²` under `jointLaw μ` (conditional Jensen). -/
theorem bayesP_sq_int (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Integrable (fun ω => bayesP μ (ω.1.2 + ω.2) ^ 2) (jointLaw μ) := by
  have hp : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  have hF : Measurable fun p : (ℝ × ℝ) × ℝ => bayesP μ p.2 ^ 2 := by fun_prop
  rw [integrable_VXY μ hF]
  have hV2_rho : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) (jointLaw μ) :=
    (fst_int_sq μ hV).comp_fst gam
  have hv : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      (√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2 * p.1.1 ^ 2) (μ.prod volume) :=
    (integrable_VXY μ (F := fun p => p.1.1 ^ 2) (by fun_prop)).1 hV2_rho
  have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      (√(2 * Real.pi))⁻¹ * gaussKer p.2 p.1.2 * bayesP μ p.2 ^ 2) (μ.prod volume) :=
    (by unfold gaussKer; fun_prop : Measurable _).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun y =>
      ((bayesDen_int μ y).const_mul (√(2 * Real.pi))⁻¹).mul_const (bayesP μ y ^ 2), ?_⟩
  refine hv.integral_prod_right.mono' hm.norm.prod_swap.integral_prod_right'
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun vx => norm_nonneg _)]
  have hc_nn : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.2 (sqrt_nonneg _)
  have e1 : ∀ vx : ℝ × ℝ,
      ‖(√(2 * Real.pi))⁻¹ * gaussKer y vx.2 * bayesP μ y ^ 2‖ =
        (√(2 * Real.pi))⁻¹ * (bayesP μ y ^ 2 * gaussKer y vx.2) := fun vx => by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc_nn (gaussKer_pos _ _).le) (sq_nonneg _))]
    ring
  simp only [e1, integral_const_mul]
  have e3 : (fun vx : ℝ × ℝ => (√(2 * Real.pi))⁻¹ * gaussKer y vx.2 * vx.1 ^ 2) =
      fun vx => (√(2 * Real.pi))⁻¹ * (vx.1 ^ 2 * gaussKer y vx.2) := by ext vx; ring
  rw [e3, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  have h0 : 0 ≤ ∫ vx, (vx.1 - bayesP μ y) ^ 2 * gaussKer y vx.2 ∂μ :=
    integral_nonneg fun vx => mul_nonneg (sq_nonneg _) (gaussKer_pos _ _).le
  have i0 := bayesSq_int μ hV y
  have i1 := bayesNum_int μ hV y
  have i2 := bayesDen_int μ y
  have i3 : Integrable (fun vx : ℝ × ℝ => (vx.1 - bayesP μ y) * gaussKer y vx.2) μ := by
    have : (fun vx : ℝ × ℝ => (vx.1 - bayesP μ y) * gaussKer y vx.2) =
        fun vx => vx.1 * gaussKer y vx.2 - bayesP μ y * gaussKer y vx.2 := by ext vx; ring
    rw [this]; exact i1.sub (i2.const_mul _)
  have e2 : (fun vx : ℝ × ℝ => (vx.1 - bayesP μ y) ^ 2 * gaussKer y vx.2) =
      fun vx => (vx.1 ^ 2 * gaussKer y vx.2 - bayesP μ y ^ 2 * gaussKer y vx.2) -
        2 * bayesP μ y * ((vx.1 - bayesP μ y) * gaussKer y vx.2) := by ext vx; ring
  have hsub_int : Integrable (fun vx : ℝ × ℝ =>
      vx.1 ^ 2 * gaussKer y vx.2 - bayesP μ y ^ 2 * gaussKer y vx.2) μ :=
    i0.sub (i2.const_mul (bayesP μ y ^ 2))
  have hsub2 : ∫ vx : ℝ × ℝ,
      ((vx.1 ^ 2 * gaussKer y vx.2 - bayesP μ y ^ 2 * gaussKer y vx.2) -
        2 * bayesP μ y * ((vx.1 - bayesP μ y) * gaussKer y vx.2)) ∂μ =
      (∫ vx, vx.1 ^ 2 * gaussKer y vx.2 ∂μ - bayesP μ y ^ 2 * ∫ vx, gaussKer y vx.2 ∂μ) -
        2 * bayesP μ y * ∫ vx, (vx.1 - bayesP μ y) * gaussKer y vx.2 ∂μ := by
    rw [integral_sub hsub_int (i3.const_mul (2 * bayesP μ y)),
        integral_sub i0 (i2.const_mul (bayesP μ y ^ 2)),
        integral_const_mul (bayesP μ y ^ 2), integral_const_mul (2 * bayesP μ y)]
  rw [e2, hsub2, bayesP_center μ hV y, mul_zero, sub_zero] at h0
  linarith

private lemma jointLaw_int_V2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) (jointLaw μ) :=
  (fst_int_sq μ hV).comp_fst gam

private lemma jointLaw_int_U2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (jointLaw μ) :=
  gam_int_sq.comp_snd μ

private lemma jointLaw_int_UV (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 * ω.1.1) (jointLaw μ) := by
  have h1 : Integrable (fun vx : ℝ × ℝ => |vx.1|) μ := fst_int_abs μ hV
  have h2 : Integrable (fun u : ℝ => |u|) gam := gam_int_abs
  exact (h1.mul_prod h2).mono' (by fun_prop) (Eventually.of_forall fun ω => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm])

private lemma jointLaw_int_VP (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) := by
  have h1 := jointLaw_int_V2 μ hV
  have h2 := bayesP_sq_int μ hV
  have hp : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  change |ω.1.1| * |bayesP μ (ω.1.2 + ω.2)| ≤ ω.1.1 ^ 2 + bayesP μ (ω.1.2 + ω.2) ^ 2
  nlinarith [sq_nonneg (|ω.1.1| - |bayesP μ (ω.1.2 + ω.2)|), sq_abs ω.1.1,
    sq_abs (bayesP μ (ω.1.2 + ω.2))]

private lemma jointLaw_int_UP (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.2 * bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) := by
  have h1 := jointLaw_int_U2 μ
  have h2 := bayesP_sq_int μ hV
  have hp : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  change |ω.2| * |bayesP μ (ω.1.2 + ω.2)| ≤ ω.2 ^ 2 + bayesP μ (ω.1.2 + ω.2) ^ 2
  nlinarith [sq_nonneg (|ω.2| - |bayesP μ (ω.1.2 + ω.2)|), sq_abs ω.2,
    sq_abs (bayesP μ (ω.1.2 + ω.2))]

private lemma jointLaw_integral_V2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    ∫ ω : (ℝ × ℝ) × ℝ, ω.1.1 ^ 2 ∂(jointLaw μ) = 1 := by
  have h := integral_prod (f := fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) (jointLaw_int_V2 μ hV)
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [h, fst_integral_sq μ hV]

private lemma jointLaw_integral_U2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    ∫ ω : (ℝ × ℝ) × ℝ, ω.2 ^ 2 ∂(jointLaw μ) = 1 := by
  have h := integral_prod (f := fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (jointLaw_int_U2 μ)
  simp only [gam_integral_sq, integral_const, probReal_univ, one_smul] at h
  exact h

private lemma jointLaw_integral_UV (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    ∫ ω : (ℝ × ℝ) × ℝ, ω.2 * ω.1.1 ∂(jointLaw μ) = 0 := by
  have h := integral_prod (f := fun ω : (ℝ × ℝ) × ℝ => ω.2 * ω.1.1) (jointLaw_int_UV μ hV)
  simp only [integral_mul_const, gam_integral_id, zero_mul, integral_zero] at h
  exact h

/-- Bayes orthogonality `E[V p(Y)] = E[p(Y)²]` for every joint law `μ`. -/
theorem bayesP_orth (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    ∫ ω, ω.1.1 * bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ) = qVal μ := by
  have hp : Measurable (bayesP μ) := (bayesP_cont μ hV).measurable
  have hsub_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
      (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * bayesP μ (ω.1.2 + ω.2)) (jointLaw μ) := by
    have : (fun ω : (ℝ × ℝ) × ℝ =>
        (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * bayesP μ (ω.1.2 + ω.2)) =
        fun ω => ω.1.1 * bayesP μ (ω.1.2 + ω.2) - bayesP μ (ω.1.2 + ω.2) ^ 2 := by
      ext ω; ring
    rw [this]; exact (jointLaw_int_VP μ hV).sub (bayesP_sq_int μ hV)
  have hF : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1 - bayesP μ p.2) * bayesP μ p.2 := by fun_prop
  have hi' := (integrable_VXY μ hF).1 hsub_int
  have hzero : ∫ ω, (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * bayesP μ (ω.1.2 + ω.2) ∂(jointLaw μ) = 0 := by
    rw [integral_VXY μ hF, integral_prod_symm _ hi']
    have hz : ∀ y, ∫ vx, (√(2 * Real.pi))⁻¹ * gaussKer y vx.2 *
        ((vx.1 - bayesP μ y) * bayesP μ y) ∂μ = 0 := by
      intro y
      have e : (fun vx : ℝ × ℝ => (√(2 * Real.pi))⁻¹ * gaussKer y vx.2 *
          ((vx.1 - bayesP μ y) * bayesP μ y)) =
          fun vx => ((√(2 * Real.pi))⁻¹ * bayesP μ y) * ((vx.1 - bayesP μ y) * gaussKer y vx.2) := by
        ext vx; ring
      rw [e, integral_const_mul, bayesP_center μ hV y, mul_zero]
    exact integral_eq_zero_of_ae (Eventually.of_forall hz)
  have e2 : (fun ω : (ℝ × ℝ) × ℝ =>
      (ω.1.1 - bayesP μ (ω.1.2 + ω.2)) * bayesP μ (ω.1.2 + ω.2)) =
      fun ω => ω.1.1 * bayesP μ (ω.1.2 + ω.2) - bayesP μ (ω.1.2 + ω.2) ^ 2 := by
    ext ω; ring
  rw [e2, integral_sub (jointLaw_int_VP μ hV) (bayesP_sq_int μ hV)] at hzero
  unfold qVal
  linarith

/-- **`T-prop:kin_id`, identity `eq:kin_bes`**: for every joint law `μ` with `V ~ N(0, 1)`,
`w(1 - w) - l² = E[(p(Y) - q V - l U)²]`. -/
theorem kin_bessel (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    wVal μ * (1 - wVal μ) - lVal μ ^ 2 =
      ∫ ω, (bayesP μ (ω.1.2 + ω.2) - qVal μ * ω.1.1 - lVal μ * ω.2) ^ 2 ∂(jointLaw μ) :=
  kin_bessel_of_orth
    (jointLaw_int_V2 μ hV) (jointLaw_int_U2 μ) (bayesP_sq_int μ hV)
    (jointLaw_int_UV μ hV) (jointLaw_int_VP μ hV) (jointLaw_int_UP μ hV)
    (jointLaw_integral_V2 μ hV) (jointLaw_integral_U2 μ) (jointLaw_integral_UV μ hV)
    (bayesP_orth μ hV)

/-- **`T-prop:kin_id`**: `l² ≤ w(1 - w)` for every joint law `μ` with `V ~ N(0, 1)`. -/
theorem kin_loss_sq_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    lVal μ ^ 2 ≤ wVal μ * (1 - wVal μ) :=
  kin_loss_sq_le_of_orth
    (jointLaw_int_V2 μ hV) (jointLaw_int_U2 μ) (bayesP_sq_int μ hV)
    (jointLaw_int_UV μ hV) (jointLaw_int_VP μ hV) (jointLaw_int_UP μ hV)
    (jointLaw_integral_V2 μ hV) (jointLaw_integral_U2 μ) (jointLaw_integral_UV μ hV)
    (bayesP_orth μ hV)

/-- **`T-prop:kin_id`**: `|l| ≤ √(w(1 - w))` for every joint law `μ` with `V ~ N(0, 1)`. -/
theorem kin_abs_loss_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    |lVal μ| ≤ √(wVal μ * (1 - wVal μ)) :=
  kin_abs_loss_le_of_orth
    (jointLaw_int_V2 μ hV) (jointLaw_int_U2 μ) (bayesP_sq_int μ hV)
    (jointLaw_int_UV μ hV) (jointLaw_int_VP μ hV) (jointLaw_int_UP μ hV)
    (jointLaw_integral_V2 μ hV) (jointLaw_integral_U2 μ) (jointLaw_integral_UV μ hV)
    (bayesP_orth μ hV)

/-- `0 ≤ w ≤ 1` for every joint law `μ` with `V ~ N(0, 1)`. -/
theorem kin_w_mem_Icc (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    wVal μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
  have hw := kin_w_eq_one_sub_q (jointLaw_int_V2 μ hV) (bayesP_sq_int μ hV)
    (jointLaw_int_VP μ hV) (jointLaw_integral_V2 μ hV) (bayesP_orth μ hV)
  have hq : 0 ≤ qVal μ := integral_nonneg fun ω => sq_nonneg _
  change wVal μ ≤ 1
  unfold wVal qVal at *
  linarith

/-- **`T-prop:kin_id`, identity `eq:kin_id`**: for every joint law `μ` with `V ~ N(0, 1)`
and every `N ≥ 1`. -/
theorem kin_id (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) {N : ℝ} (hN : 1 ≤ N) :
    lVal μ - l0 N =
      (N - 1) / (2 * √N) * (wVal μ - w0 N) -
      (N + 1) / (2 * √N) *
        ∫ ω, (bayesP μ (ω.1.2 + ω.2) - lam0 N * (√N * ω.1.1 + ω.2)) ^ 2 ∂(jointLaw μ) :=
  kin_id_of_orth
    (jointLaw_int_V2 μ hV) (jointLaw_int_U2 μ) (bayesP_sq_int μ hV)
    (jointLaw_int_UV μ hV) (jointLaw_int_VP μ hV) (jointLaw_int_UP μ hV)
    (jointLaw_integral_V2 μ hV) (jointLaw_integral_U2 μ) (jointLaw_integral_UV μ hV)
    (bayesP_orth μ hV) hN

/-- **`T-prop:kin_id`, identity `eq:kin_one`** (`N = 1`). -/
theorem kin_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) :
    (1 : ℝ) / 2 - lVal μ =
      ∫ ω, (bayesP μ (ω.1.2 + ω.2) - (1 / 2 : ℝ) * (ω.1.1 + ω.2)) ^ 2 ∂(jointLaw μ) :=
  kin_one_of_orth
    (jointLaw_int_V2 μ hV) (jointLaw_int_U2 μ) (bayesP_sq_int μ hV)
    (jointLaw_int_UV μ hV) (jointLaw_int_VP μ hV) (jointLaw_int_UP μ hV)
    (jointLaw_integral_V2 μ hV) (jointLaw_integral_U2 μ) (jointLaw_integral_UV μ hV)
    (bayesP_orth μ hV)

/-- Explicit Bayes posterior for an affine order `X = c * V + d` a.s. -/
private lemma bayesP_of_affine (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (c d : ℝ) (haff : ∀ᵐ vx ∂μ, vx.2 = c * vx.1 + d) (y : ℝ) :
    bayesP μ y = c / (1 + c ^ 2) * (y - d) := by
  have h1c : 0 < 1 + c ^ 2 := by positivity
  have hnum : bayesNum μ y = ∫ v : ℝ, v * gaussKer y (c * v + d) ∂gam := by
    unfold bayesNum
    rw [integral_congr_ae (haff.mono fun vx h => by rw [h])]
    have := integral_map (μ := μ) (φ := Prod.fst)
      (f := fun v : ℝ => v * gaussKer y (c * v + d)) (by fun_prop)
      (by unfold gaussKer; fun_prop)
    rw [hV] at this
    exact this.symm
  have hden : bayesDen μ y = ∫ v : ℝ, gaussKer y (c * v + d) ∂gam := by
    unfold bayesDen
    rw [integral_congr_ae (haff.mono fun vx h => by rw [h])]
    have := integral_map (μ := μ) (φ := Prod.fst)
      (f := fun v : ℝ => gaussKer y (c * v + d)) (by fun_prop)
      (by unfold gaussKer; fun_prop)
    rw [hV] at this
    exact this.symm
  set m : ℝ := c / (1 + c ^ 2) * (y - d) with hm
  set K : ℝ := Real.exp (-((y - d) ^ 2 / (2 * (1 + c ^ 2)))) with hK
  have hsq_id : ∀ v : ℝ,
      -((y - (c * v + d)) ^ 2 / 2) + -(v ^ 2 / 2) =
        -((y - d) ^ 2 / (2 * (1 + c ^ 2))) + -((1 + c ^ 2) * (v - m) ^ 2 / 2) := by
    intro v; rw [hm]; field_simp [h1c.ne']; ring
  have hcenter : ∫ v : ℝ, (v - m) * gaussKer y (c * v + d) ∂gam = 0 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hrew : (fun v : ℝ => gaussianPDFReal 0 1 v • ((v - m) * gaussKer y (c * v + d))) =
        fun v => ((√(2 * Real.pi))⁻¹ * K) *
          ((v - m) * Real.exp (-((1 + c ^ 2) * (v - m) ^ 2 / 2))) := by
      ext v
      unfold gaussianPDFReal gaussKer
      simp only [NNReal.coe_one, sub_zero, mul_one, smul_eq_mul]
      rw [hK]
      rw [neg_div]
      have : (√(2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2)) *
          ((v - m) * Real.exp (-((y - (c * v + d)) ^ 2 / 2))) =
          (√(2 * Real.pi))⁻¹ * (v - m) *
          Real.exp (-((y - (c * v + d)) ^ 2 / 2) + -(v ^ 2 / 2)) := by
        rw [Real.exp_add]; ring
      rw [this, hsq_id v, Real.exp_add]; ring
    rw [hrew, integral_const_mul]
    have hodd : ∫ v : ℝ, (v - m) * Real.exp (-((1 + c ^ 2) * (v - m) ^ 2 / 2)) = 0 := by
      rw [integral_sub_right_eq_self (f := fun t => t * Real.exp (-((1 + c ^ 2) * t ^ 2 / 2))) m]
      have hneg := integral_neg_eq_self (f := fun t : ℝ => t * Real.exp (-((1 + c ^ 2) * t ^ 2 / 2))) volume
      have : (fun t : ℝ => -t * Real.exp (-((1 + c ^ 2) * (-t) ^ 2 / 2))) =
          fun t => -(t * Real.exp (-((1 + c ^ 2) * t ^ 2 / 2))) := by
        ext t; simp
      rw [this, integral_neg] at hneg
      linarith
    rw [hodd, mul_zero]
  have hsub : ∫ v : ℝ, v * gaussKer y (c * v + d) ∂gam =
      m * ∫ v : ℝ, gaussKer y (c * v + d) ∂gam := by
    have i1 : Integrable (fun v : ℝ => v * gaussKer y (c * v + d)) gam :=
      gam_int_abs.mono' (by unfold gaussKer; fun_prop) (Eventually.of_forall fun v => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussKer_pos _ _).le]
        exact mul_le_of_le_one_right (abs_nonneg _) (gaussKer_le_one _ _))
    have i2 : Integrable (fun v : ℝ => gaussKer y (c * v + d)) gam :=
      (integrable_const (1 : ℝ)).mono' (by unfold gaussKer; fun_prop)
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (gaussKer_pos _ _).le]
          exact gaussKer_le_one _ _)
    have e : (fun v : ℝ => (v - m) * gaussKer y (c * v + d)) =
        fun v => v * gaussKer y (c * v + d) - m * gaussKer y (c * v + d) := by ext v; ring
    rw [e, integral_sub i1 (i2.const_mul m), integral_const_mul] at hcenter
    linarith
  have hdpos : 0 < bayesDen μ y := bayesDen_pos μ y
  unfold bayesP
  rw [hnum, hden, hsub, ← hden, mul_div_cancel_right₀ _ hdpos.ne']

/-- **`T-prop:kin_id`, equality case**: if `l ≠ 0`, then `|l| = √(w(1 - w))` if and only if
`X` is a.s. an affine function of `V`. -/
theorem kin_eq_iff_affine (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hV : μ.map Prod.fst = gam) (hl : lVal μ ≠ 0) :
    |lVal μ| = √(wVal μ * (1 - wVal μ)) ↔ ∃ c d : ℝ, ∀ᵐ vx ∂μ, vx.2 = c * vx.1 + d := by
  have h1c_nn : 0 ≤ wVal μ * (1 - wVal μ) := by
    have hw := kin_w_mem_Icc μ hV
    exact mul_nonneg hw.1 (by linarith [hw.2])
  constructor
  · intro heq
    have hsq : lVal μ ^ 2 = wVal μ * (1 - wVal μ) := by
      have := congrArg (· ^ 2) heq
      simpa [sq_abs, Real.sq_sqrt h1c_nn] using this
    have hbes := kin_bessel μ hV
    have hzero : ∫ ω, (bayesP μ (ω.1.2 + ω.2) - qVal μ * ω.1.1 - lVal μ * ω.2) ^ 2
        ∂(jointLaw μ) = 0 := by linarith
    have hp_cont := bayesP_cont μ hV
    have hp_meas : Measurable (bayesP μ) := hp_cont.measurable
    have hsq_int : Integrable (fun ω : (ℝ × ℝ) × ℝ =>
        (bayesP μ (ω.1.2 + ω.2) - qVal μ * ω.1.1 - lVal μ * ω.2) ^ 2) (jointLaw μ) := by
      have : (fun ω : (ℝ × ℝ) × ℝ =>
          (bayesP μ (ω.1.2 + ω.2) - qVal μ * ω.1.1 - lVal μ * ω.2) ^ 2) =
          fun ω =>
            ((((bayesP μ (ω.1.2 + ω.2) ^ 2 + (-(2 * qVal μ)) * (ω.1.1 * bayesP μ (ω.1.2 + ω.2))) +
              (-(2 * lVal μ)) * (ω.2 * bayesP μ (ω.1.2 + ω.2))) +
              qVal μ ^ 2 * ω.1.1 ^ 2) + lVal μ ^ 2 * ω.2 ^ 2) +
              (2 * qVal μ * lVal μ) * (ω.2 * ω.1.1) := by ext ω; ring
      rw [this]
      exact (((((bayesP_sq_int μ hV).add ((jointLaw_int_VP μ hV).const_mul _)).add
        ((jointLaw_int_UP μ hV).const_mul _)).add
        ((jointLaw_int_V2 μ hV).const_mul _)).add
        ((jointLaw_int_U2 μ).const_mul _)).add
        ((jointLaw_int_UV μ hV).const_mul _)
    have hae_sq : ∀ᵐ ω ∂(jointLaw μ),
        (bayesP μ (ω.1.2 + ω.2) - qVal μ * ω.1.1 - lVal μ * ω.2) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hsq_int).1 hzero
    have hae_eq : ∀ᵐ ω ∂(jointLaw μ),
        bayesP μ (ω.1.2 + ω.2) = qVal μ * ω.1.1 + lVal μ * ω.2 :=
      hae_sq.mono fun ω h => by nlinarith
    have hae_prod : ∀ᵐ vx ∂μ, ∀ᵐ u ∂gam,
        bayesP μ (vx.2 + u) = qVal μ * vx.1 + lVal μ * u :=
      (Measure.ae_prod_iff_ae_ae (by
        exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)))).1 hae_eq
    refine ⟨qVal μ / lVal μ, -bayesP μ 0 / lVal μ, hae_prod.mono fun vx hvx => ?_⟩
    have hvx_vol : ∀ᵐ u ∂(volume : Measure ℝ),
        bayesP μ (vx.2 + u) = qVal μ * vx.1 + lVal μ * u := by
      have hac : (volume : Measure ℝ) ≪ gam := by
        rw [show gam = gaussianReal 0 1 from rfl]
        exact (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      exact hac.ae_le hvx
    have hall : ∀ u : ℝ, bayesP μ (vx.2 + u) = qVal μ * vx.1 + lVal μ * u := by
      intro u
      by_contra hne
      have hopen : IsOpen {t : ℝ | bayesP μ (vx.2 + t) ≠ qVal μ * vx.1 + lVal μ * t} :=
        isOpen_ne_fun (hp_cont.comp (continuous_const.add continuous_id))
          (continuous_const.add (continuous_const.mul continuous_id))
      have hpos : 0 < (volume : Measure ℝ) {t : ℝ | bayesP μ (vx.2 + t) ≠ qVal μ * vx.1 + lVal μ * t} :=
        hopen.measure_pos volume ⟨u, hne⟩
      have hzero : (volume : Measure ℝ) {t : ℝ | bayesP μ (vx.2 + t) ≠ qVal μ * vx.1 + lVal μ * t} = 0 :=
        ae_iff.1 hvx_vol
      exact hpos.ne' hzero
    have h0 := hall (-vx.2)
    simp only [add_neg_cancel] at h0
    field_simp [hl]
    linarith
  · rintro ⟨c, d, haff⟩
    have hpf : ∀ y, bayesP μ y = c / (1 + c ^ 2) * (y - d) := bayesP_of_affine μ hV c d haff
    have h1c : 0 < 1 + c ^ 2 := by positivity
    have haff_prod : ∀ᵐ ω ∂(jointLaw μ), ω.1.2 = c * ω.1.1 + d :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst haff
    have hPY_ae : ∀ᵐ ω ∂(jointLaw μ),
        bayesP μ (ω.1.2 + ω.2) = c ^ 2 / (1 + c ^ 2) * ω.1.1 + c / (1 + c ^ 2) * ω.2 :=
      haff_prod.mono fun ω h => by
        rw [hpf, h]; field_simp [h1c.ne']; ring
    have hq_eq : qVal μ = c ^ 2 / (1 + c ^ 2) := by
      have hvp := bayesP_orth μ hV
      rw [← hvp, integral_congr_ae (hPY_ae.mono fun ω h => by rw [h])]
      have e : (fun ω : (ℝ × ℝ) × ℝ =>
          ω.1.1 * (c ^ 2 / (1 + c ^ 2) * ω.1.1 + c / (1 + c ^ 2) * ω.2)) =
          fun ω => c ^ 2 / (1 + c ^ 2) * ω.1.1 ^ 2 + c / (1 + c ^ 2) * (ω.2 * ω.1.1) := by
        ext ω; ring
      rw [e, integral_add ((jointLaw_int_V2 μ hV).const_mul _) ((jointLaw_int_UV μ hV).const_mul _),
          integral_const_mul, integral_const_mul, jointLaw_integral_V2 μ hV,
          jointLaw_integral_UV μ hV]
      ring
    have hl_eq : lVal μ = c / (1 + c ^ 2) := by
      unfold lVal
      rw [integral_congr_ae (hPY_ae.mono fun ω h => by rw [h])]
      have e : (fun ω : (ℝ × ℝ) × ℝ =>
          ω.2 * (c ^ 2 / (1 + c ^ 2) * ω.1.1 + c / (1 + c ^ 2) * ω.2)) =
          fun ω => c ^ 2 / (1 + c ^ 2) * (ω.2 * ω.1.1) + c / (1 + c ^ 2) * ω.2 ^ 2 := by
        ext ω; ring
      rw [e, integral_add ((jointLaw_int_UV μ hV).const_mul _) ((jointLaw_int_U2 μ).const_mul _),
          integral_const_mul, integral_const_mul, jointLaw_integral_UV μ hV,
          jointLaw_integral_U2 μ]
      ring
    have hw_eq : wVal μ = 1 / (1 + c ^ 2) := by
      have hw := kin_w_eq_one_sub_q (jointLaw_int_V2 μ hV) (bayesP_sq_int μ hV)
        (jointLaw_int_VP μ hV) (jointLaw_integral_V2 μ hV) (bayesP_orth μ hV)
      change wVal μ = 1 - qVal μ at hw
      rw [hw, hq_eq]; field_simp [h1c.ne']; ring
    have hbes0 : wVal μ * (1 - wVal μ) - lVal μ ^ 2 = 0 := by
      rw [hw_eq, hl_eq]; field_simp [h1c.ne']; ring
    have hsq : lVal μ ^ 2 = wVal μ * (1 - wVal μ) := by linarith
    rw [← Real.sqrt_sq_eq_abs, hsq]

/-- Example from `prop:kin_id`: for `X = -V`, `l = -1/2` and `w = 1/2`. -/
theorem kin_example_neg_id :
    let μ : Measure (ℝ × ℝ) := gam.map (fun v => (v, -v))
    lVal μ = -(1 / 2 : ℝ) ∧ wVal μ = (1 / 2 : ℝ) := by
  intro μ
  have : IsProbabilityMeasure μ := ⟨by
    change (gam.map fun v => (v, -v)) Set.univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hV : μ.map Prod.fst = gam := by
    change (gam.map (fun v => (v, -v))).map Prod.fst = gam
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have haff : ∀ᵐ vx ∂μ, vx.2 = (-1 : ℝ) * vx.1 + 0 := by
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact Eventually.of_forall fun v => by ring
  have hpf : ∀ y, bayesP μ y = -(1 / 2 : ℝ) * y := fun y => by
    have := bayesP_of_affine μ hV (-1) 0 haff y
    norm_num at this ⊢; exact this
  have haff_prod : ∀ᵐ ω ∂(jointLaw μ), ω.1.2 = -ω.1.1 := by
    have h1 : ∀ᵐ vx ∂μ, vx.2 = -vx.1 := haff.mono fun vx h => by linarith
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hPY_ae : ∀ᵐ ω ∂(jointLaw μ),
      bayesP μ (ω.1.2 + ω.2) = (1 / 2 : ℝ) * ω.1.1 - (1 / 2 : ℝ) * ω.2 :=
    haff_prod.mono fun ω h => by rw [hpf, h]; ring
  constructor
  · unfold lVal
    rw [integral_congr_ae (hPY_ae.mono fun ω h => by rw [h])]
    have e : (fun ω : (ℝ × ℝ) × ℝ => ω.2 * ((1 / 2 : ℝ) * ω.1.1 - (1 / 2 : ℝ) * ω.2)) =
        fun ω => (1 / 2 : ℝ) * (ω.2 * ω.1.1) - (1 / 2 : ℝ) * ω.2 ^ 2 := by ext ω; ring
    rw [e, integral_sub ((jointLaw_int_UV μ hV).const_mul _) ((jointLaw_int_U2 μ).const_mul _),
        integral_const_mul, integral_const_mul, jointLaw_integral_UV μ hV,
        jointLaw_integral_U2 μ]
    norm_num
  · have hw := kin_w_eq_one_sub_q (jointLaw_int_V2 μ hV) (bayesP_sq_int μ hV)
      (jointLaw_int_VP μ hV) (jointLaw_integral_V2 μ hV) (bayesP_orth μ hV)
    change wVal μ = 1 - qVal μ at hw
    have hq : qVal μ = 1 / 2 := by
      rw [← bayesP_orth μ hV, integral_congr_ae (hPY_ae.mono fun ω h => by rw [h])]
      have e : (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * ((1 / 2 : ℝ) * ω.1.1 - (1 / 2 : ℝ) * ω.2)) =
          fun ω => (1 / 2 : ℝ) * ω.1.1 ^ 2 - (1 / 2 : ℝ) * (ω.2 * ω.1.1) := by ext ω; ring
      rw [e, integral_sub ((jointLaw_int_V2 μ hV).const_mul _) ((jointLaw_int_UV μ hV).const_mul _),
          integral_const_mul, integral_const_mul, jointLaw_integral_V2 μ hV,
          jointLaw_integral_UV μ hV]
      norm_num
    rw [hw, hq]; norm_num

end JointLaw

/-! ### Part 3: `cor:kin_rev` (ii) and rigorous normal CDF bounds -/

section CorKinRev

/-- Standard normal CDF `Φ(z) = P(Z ≤ z)` for `Z ~ N(0, 1)`. -/
noncomputable def normalCDF (z : ℝ) : ℝ := gam.real (Set.Iic z)

/-- `κ(z) = 2Φ(z) - 1 = P(|Z| ≤ z)` for `z ≥ 0`. -/
noncomputable def kappa (z : ℝ) : ℝ := 2 * normalCDF z - 1

/-- `κ` is monotone nondecreasing on `ℝ`. -/
theorem kappa_mono : Monotone kappa := by
  intro a b hab
  unfold kappa normalCDF
  have h : gam.real (Set.Iic a) ≤ gam.real (Set.Iic b) :=
    measureReal_mono (Set.Iic_subset_Iic.2 hab)
  linarith

/-- For `z ≥ 0`, `κ(z) = √(2/π) ∫₀ᶻ exp(-t²/2) dt`. -/
theorem kappa_eq_integral {z : ℝ} (hz : 0 ≤ z) :
    kappa z = √(2 / Real.pi) * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
  have hprob : gam.real (Set.Iic 0) = 1 / 2 := by
    have hsym : gam.map Neg.neg = gam := by rw [gaussianReal_map_neg, neg_zero]
    have h1 : gam.real (Set.Ici 0) = gam.real (Set.Iic 0) := by
      have : (Neg.neg ⁻¹' Set.Iic (0 : ℝ)) = Set.Ici (0 : ℝ) := by ext t; simp
      rw [← this]
      unfold Measure.real
      rw [← Measure.map_apply (by fun_prop) measurableSet_Iic, hsym]
    have h2 : gam.real (Set.Iic 0 ∪ Set.Ici 0) = 1 := by
      rw [Set.Iic_union_Ici, probReal_univ]
    have h3 : gam.real (Set.Iic 0 ∩ Set.Ici 0) = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rw [Set.Iic_inter_Ici, Set.Icc_self]
      simp [Measure.real]
    have hu := measureReal_union_add_inter (μ := gam) (s := Set.Iic 0) (t := Set.Ici 0)
      measurableSet_Ici
    linarith
  have hdiff : normalCDF z - normalCDF 0 = gam.real (Set.Ioc 0 z) := by
    unfold normalCDF
    have hsub : Set.Iic (0 : ℝ) ⊆ Set.Iic z := Set.Iic_subset_Iic.2 hz
    have hset : Set.Iic z \ Set.Iic (0 : ℝ) = Set.Ioc 0 z := by ext t; simp
    rw [← hset, measureReal_sdiff hsub measurableSet_Iic]
  have hgam_ioc : gam.real (Set.Ioc 0 z) =
      (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le hz]
    unfold Measure.real
    rw [show gam = gaussianReal 0 1 from rfl,
        gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioc]
    have hnn : ∀ t : ℝ, 0 ≤ gaussianPDFReal 0 1 t := fun t => by
      unfold gaussianPDFReal; positivity
    have hpdf : (fun t : ℝ => gaussianPDF 0 1 t) =
        fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t) := rfl
    rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal
      (by
        exact (integrable_gaussianPDFReal 0 1).integrableOn)
      (Eventually.of_forall hnn)]
    rw [ENNReal.toReal_ofReal (integral_nonneg hnn)]
    have e : (fun t : ℝ => gaussianPDFReal 0 1 t) =
        fun t => (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
      ext t; unfold gaussianPDFReal; simp only [NNReal.coe_one, sub_zero, mul_one, neg_div]
    rw [e, integral_const_mul]
  have hconst : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.sqrt_pos.2 hpi |>.ne', Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2) |>.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold kappa
  have h0 : normalCDF 0 = 1 / 2 := hprob
  have : 2 * normalCDF z - 1 = 2 * (normalCDF z - normalCDF 0) := by linarith
  rw [this, hdiff, hgam_ioc, ← mul_assoc, hconst]

/-- Combined alternating Taylor bounds for `exp(-x)` (`x ≥ 0`):
even partial sums lie below `exp(-x)`, odd partial sums lie above `exp(-x)`. -/
private lemma exp_neg_taylor_bound : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
    (Even n → ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ) ≤ Real.exp (-x)) ∧
    (Odd n → Real.exp (-x) ≤ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact ⟨fun _ => by simp [Real.exp_pos (-x) |>.le], fun h => by simp at h⟩
  | succ n ih =>
    intro x hx
    set h : ℝ → ℝ := fun t =>
      Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ) with hh
    have h0 : h 0 = 0 := by
      simp [hh, Finset.sum_range_succ']
    have hder : ∀ t : ℝ, HasDerivAt h
        (-(Real.exp (-t) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t := by
      intro t
      have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (x := t)
        (A := fun k s => (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
        (A' := fun k => (-1 : ℝ) ^ k * (k * t ^ (k - 1)) / (k.factorial : ℝ))
        (fun k _ => ((hasDerivAt_pow k t).const_mul ((-1 : ℝ) ^ k)).div_const (k.factorial : ℝ))
      have hs' : HasDerivAt
          (fun s => ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t := by
        convert hs using 1
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
        rw [show -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) =
              ∑ k ∈ Finset.range n, -((-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) from
            (Finset.sum_neg_distrib (s := Finset.range n)
              (f := fun k => (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))).symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hk, hf]
      have h1 : HasDerivAt (fun s => Real.exp (-s) -
            ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ))
          (Real.exp (-t) * (-1) -
            -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ))) t :=
        ((hasDerivAt_id t).neg.exp).sub hs'
      rw [hh]
      convert h1 using 1
      ring
    constructor
    · intro hev
      have hodd : Odd n := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hev
      have hmono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hder t).deriv]
            have := (ih t (interior_subset ht)).2 hodd
            linarith)
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
      rw [h0] at this
      dsimp only [h] at this
      linarith
    · intro hodd
      have hev : Even n := by simpa [Nat.odd_add_one, Nat.not_odd_iff_even] using hodd
      have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hder t).deriv]
            have := (ih t (interior_subset ht)).1 hev
            linarith)
      have := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
      rw [h0] at this
      dsimp only [h] at this
      linarith

/-- Alternating Taylor polynomial lower bound for `exp(-x)` (`x ≥ 0`):
`∑_{k < 2m} (-1)^k x^k / k! ≤ exp(-x)`. -/
theorem exp_neg_ge_taylor_even (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ) ≤ Real.exp (-x) :=
  (exp_neg_taylor_bound (2 * m) x hx).1 ⟨m, by omega⟩

/-- Lower bound on `κ(z)` via the alternating Taylor series of `exp(-t²/2)` of `2m` terms. -/
theorem kappa_ge_taylor (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    √(2 / Real.pi) *
      ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) ≤
      kappa z := by
  rw [kappa_eq_integral hz]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hle : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (-(t ^ 2 / 2)) := by
    intro t _
    exact exp_neg_ge_taylor_even m (by positivity)
  have hint_l : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ)) volume 0 z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) volume 0 z :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hz hint_l hint_r (fun t ht =>
    exp_neg_ge_taylor_even m (by positivity))
  have heval : ∫ t in (0 : ℝ)..z,
      ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun t : ℝ => (-1 : ℝ) ^ k * (t ^ 2 / 2) ^ k / (k.factorial : ℝ)) =
        fun t => ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * t ^ (2 * k) := by
      ext t
      rw [div_pow, ← pow_mul]
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
    push_cast
    field_simp
  rw [heval] at hmono
  exact hmono

private lemma kappa_ge_of_taylor8 {z c : ℝ} (hz : 0 ≤ z) (_hc : 0 ≤ c)
    (hnum : (3141593 / 1000000 : ℝ) * c ^ 2 ≤
      2 * (∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2)
    (hs_nn : 0 ≤ ∑ k ∈ Finset.range 8,
      (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) :
    c ≤ kappa z := by
  have ht := kappa_ge_taylor 4 hz
  change √(2 / Real.pi) * (∑ k ∈ Finset.range 8, _) ≤ kappa z at ht
  have hpi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsq : c ^ 2 ≤ (√(2 / Real.pi) *
      ∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [sq_nonneg c]
  have hle : c ≤ √(2 / Real.pi) *
      ∑ k ∈ Finset.range 8,
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
    nlinarith [Real.sqrt_nonneg (2 / Real.pi), mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) hs_nn]
  linarith

/-- `T-cor:kin_rev` (ii) numeric bound for `N = 2`: `z ≥ 0.968 → 2/3 ≤ κ(z)`. -/
theorem kappa_ge_two_thirds {z : ℝ} (hz : (968 / 1000 : ℝ) ≤ z) : (2 : ℝ) / 3 ≤ kappa z := by
  refine le_trans ?_ (kappa_mono hz)
  refine kappa_ge_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

/-- `T-cor:kin_rev` (ii) numeric bound for `N = 3`: `z ≥ 1.151 → 3/4 ≤ κ(z)`. -/
theorem kappa_ge_three_fourths {z : ℝ} (hz : (1151 / 1000 : ℝ) ≤ z) : (3 : ℝ) / 4 ≤ kappa z := by
  refine le_trans ?_ (kappa_mono hz)
  refine kappa_ge_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

/-- `T-cor:kin_rev` (ii) numeric bound for `N = 5`: `z ≥ 1.383 → 5/6 ≤ κ(z)`. -/
theorem kappa_ge_five_sixths {z : ℝ} (hz : (1383 / 1000 : ℝ) ≤ z) : (5 : ℝ) / 6 ≤ kappa z := by
  refine le_trans ?_ (kappa_mono hz)
  refine kappa_ge_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

/-- `T-cor:kin_rev` (ii) numeric bound for `N = 10`: `z ≥ 1.691 → 10/11 ≤ κ(z)`. -/
theorem kappa_ge_ten_elevenths {z : ℝ} (hz : (1691 / 1000 : ℝ) ≤ z) : (10 : ℝ) / 11 ≤ kappa z := by
  refine le_trans ?_ (kappa_mono hz)
  refine kappa_ge_of_taylor8 (by norm_num) (by norm_num) ?_ ?_ <;>
    simp [Finset.sum_range_succ, Nat.factorial] <;> norm_num

/-- **`T-cor:kin_rev` (ii)**: if `N ≥ 1`, `κ(z) ≥ N/(N+1)`, `w > κ(z)`, `w ≤ 1`,
and `l² ≤ w(1 - w)`, then `|l| < l₀(N)` (and in particular `l < l₀(N)`). -/
theorem cor_kin_rev_ii {N w l z : ℝ} (hN : 1 ≤ N)
    (hk : N / (N + 1) ≤ kappa z) (hw_gt : kappa z < w) (hw_le : w ≤ 1)
    (hl_sq : l ^ 2 ≤ w * (1 - w)) :
    |l| < l0 N ∧ l < l0 N := by
  have hNpos : 0 < N := by linarith
  have hN1pos : 0 < N + 1 := by linarith
  have hw_gt_r : N / (N + 1) < w := lt_of_le_of_lt hk hw_gt
  have hhalf : (1 : ℝ) / 2 ≤ N / (N + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN1pos]; linarith
  have hprod_lt : w * (1 - w) < l0 N ^ 2 := by
    rw [l0_sq hNpos.le]
    have hq_eq : N / (N + 1) ^ 2 = (N / (N + 1)) * (1 - N / (N + 1)) := by
      field_simp [hN1pos.ne']; ring
    rw [hq_eq]
    have hdiff : (N / (N + 1)) * (1 - N / (N + 1)) - w * (1 - w) =
        (w - N / (N + 1)) * (w + N / (N + 1) - 1) := by ring
    have hpos : 0 < (w - N / (N + 1)) * (w + N / (N + 1) - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have habs : |l| < l0 N := by
    have hlt : l ^ 2 < l0 N ^ 2 := lt_of_le_of_lt hl_sq hprod_lt
    have hl0_nn : 0 ≤ l0 N := l0_nonneg N hNpos.le
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hl0_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg l) hlt
  exact ⟨habs, lt_of_le_of_lt (le_abs_self l) habs⟩

/-- Bundled numeric cases of `T-cor:kin_rev` (ii) for `N = 2, 3, 5, 10`. -/
theorem cor_kin_rev_ii_num {w l z : ℝ} (hw_le : w ≤ 1) (hl_sq : l ^ 2 ≤ w * (1 - w)) :
    ((968 / 1000 : ℝ) ≤ z → kappa z < w → l < l0 2) ∧
    ((1151 / 1000 : ℝ) ≤ z → kappa z < w → l < l0 3) ∧
    ((1383 / 1000 : ℝ) ≤ z → kappa z < w → l < l0 5) ∧
    ((1691 / 1000 : ℝ) ≤ z → kappa z < w → l < l0 10) := by
  refine ⟨fun hz hw => ?_, fun hz hw => ?_, fun hz hw => ?_, fun hz hw => ?_⟩
  · exact (cor_kin_rev_ii (N := 2) (by norm_num)
      (by norm_num; exact kappa_ge_two_thirds hz) hw hw_le hl_sq).2
  · exact (cor_kin_rev_ii (N := 3) (by norm_num)
      (by norm_num; exact kappa_ge_three_fourths hz) hw hw_le hl_sq).2
  · exact (cor_kin_rev_ii (N := 5) (by norm_num)
      (by norm_num; exact kappa_ge_five_sixths hz) hw hw_le hl_sq).2
  · exact (cor_kin_rev_ii (N := 10) (by norm_num)
      (by norm_num; exact kappa_ge_ten_elevenths hz) hw hw_le hl_sq).2

end CorKinRev

end V77KinIdentities
