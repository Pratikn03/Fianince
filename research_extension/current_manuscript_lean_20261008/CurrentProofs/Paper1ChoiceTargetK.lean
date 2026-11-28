import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

/-!
# Paper 1: when an audit trail is chosen (Supplement Proposition `prop:choice`) and the deterministic parts of the
supervisory separation for every `K` (Supplement Proposition `prop:targetK`(ii)–(iii))

**`prop:choice`.** With prices alone attribution takes `T_p(x) = c_p x^{−n}` periods (`n = 4K − 2`), with tags
`T_t(x) = c_t x^{−2}`, and attribution longer than the cycle `T̄` does not happen within it. The spacings at which the
two just fit are `x_t`, `x_p` (`c_t = T̄ x_t²`, `c_p = T̄ x_p^n`). The delay disclosure saves is
`G(x) = min(T̄, T_p(x)) − min(T̄, T_t(x))`. All three parts are proved here, for every natural `n ≥ 2`
(the paper has `n = 4K − 2 ≥ 6`): (i) the loss comparison; (ii) the shape of `G` (zero, then increasing, then
decreasing wherever positive, then negative), its maximum at `x_p`, and that its superlevel sets at positive levels are
intervals; (iii) non-emptiness exactly when `M > M*`, and widening in `M`.

**`prop:targetK`(ii)–(iii).** Two `K`-group economies with rates `r_c + Δη s_i` and merged weights `W ω_i`, the
rules `(s, ω)` having unit mass, nodes in `[−1, 1]` and equal moments of degree `< n` (`n = 2K − 1`). Proved here:
the exact remainder identity for `1/(d − e)`; the budget gap `|S¹ − S²| ≤ 2κW(Δη)^n/(d^n(d − Δη))` with
`d = 1 − r_c`; the largest groups within `WΔη/(d(d − Δη))` of `W v_j/d`; the post-halt budgets separated by an
explicit margin, so that every ceiling strictly between them is met in one economy and breached in the other, which
happens for all small enough spacings; and the record-length arithmetic of (iii). On paper only: Lemma `lem:everyK`
(the rules exist and have different largest weights; its counting step is `p1_largest_weight_not_constant`),
part (i) (the response bounds of Theorem `thm:kcohort`), and the Gaussian testing bound
`N ≥ (2Φ⁻¹(0.75)σ/‖h¹ − h²‖)²`, which this file takes as the starting inequality of the arithmetic.
-/

namespace CurrentMM

open Finset

/-! ## Proposition `prop:choice` -/

/-- The attribution delay saved by disclosure, `G(x) = min(T̄, c_p/x^n) − min(T̄, c_t/x²)`. -/
noncomputable def p1Gap (Tbar cp ct : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min Tbar (cp / x ^ n) - min Tbar (ct / x ^ 2)

/-- `c/x^n ≥ T̄` exactly when `x` is at most the spacing `x₀` with `c = T̄ x₀^n`. -/
theorem p1_time_ge_cycle_iff {Tbar x0 x : ℝ} {n : ℕ} (hT : 0 < Tbar) (hx0 : 0 < x0) (hx : 0 < x) (hn : n ≠ 0) :
    Tbar ≤ Tbar * x0 ^ n / x ^ n ↔ x ≤ x0 := by
  have hxn : 0 < x ^ n := pow_pos hx n
  rw [le_div_iff₀ hxn, mul_le_mul_iff_right₀ hT]
  exact pow_le_pow_iff_left₀ hx.le hx0.le hn

theorem p1_min_cycle_of_le {Tbar x0 x : ℝ} {n : ℕ} (hT : 0 < Tbar) (hx0 : 0 < x0) (hx : 0 < x) (hn : n ≠ 0)
    (h : x ≤ x0) : min Tbar (Tbar * x0 ^ n / x ^ n) = Tbar :=
  min_eq_left ((p1_time_ge_cycle_iff hT hx0 hx hn).2 h)

theorem p1_min_cycle_of_ge {Tbar x0 x : ℝ} {n : ℕ} (hT : 0 < Tbar) (hx0 : 0 < x0) (hx : 0 < x) (_hn : n ≠ 0)
    (h : x0 ≤ x) : min Tbar (Tbar * x0 ^ n / x ^ n) = Tbar * x0 ^ n / x ^ n := by
  apply min_eq_right
  have hxn : 0 < x ^ n := pow_pos hx n
  rw [div_le_iff₀ hxn, mul_le_mul_iff_right₀ hT]
  exact pow_le_pow_left₀ hx0.le h n

section Choice

variable {Tbar xt xp : ℝ} {n : ℕ}

/-- **(i) The loss comparison.** With `𝓛_price = Mℓ min(T̄, T_p)` and `𝓛_disc = F + Mc + Mℓ min(T̄, T_t)`, disclosure
is strictly preferred exactly when `F/M + c < ℓ G`. -/
theorem p1_choice_prefers_iff {M F c ℓ Tp Tt : ℝ} (hM : 0 < M) :
    F + M * c + M * ℓ * min Tbar Tt < M * ℓ * min Tbar Tp ↔
      F / M + c < ℓ * (min Tbar Tp - min Tbar Tt) := by
  rw [div_add' _ _ _ hM.ne', div_lt_iff₀ hM]
  constructor <;> intro h <;> nlinarith

/-- **(ii) `G` vanishes up to `x_t`.** -/
theorem p1_gap_eq_zero (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x)
    (hle : x ≤ xt) : p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n x = 0 := by
  unfold p1Gap
  rw [p1_min_cycle_of_le hT (hxt.trans htp) hx hn (hle.trans htp.le),
    p1_min_cycle_of_le hT hxt hx two_ne_zero hle, sub_self]

/-- **(ii) On `(x_t, x_p]`, `G = T̄ − c_t/x²`.** -/
theorem p1_gap_eq_mid (hT : 0 < Tbar) (hxt : 0 < xt) (hn : n ≠ 0) {x : ℝ} (hlt : xt < x)
    (hle : x ≤ xp) : p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n x = Tbar - Tbar * xt ^ 2 / x ^ 2 := by
  have hx : 0 < x := hxt.trans hlt
  unfold p1Gap
  rw [p1_min_cycle_of_le hT (hx.trans_le hle) hx hn hle, p1_min_cycle_of_ge hT hxt hx two_ne_zero hlt.le]

/-- **(ii) From `x_p` on, `G = c_p/x^n − c_t/x²`.** -/
theorem p1_gap_eq_high (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (hn : n ≠ 0) {x : ℝ}
    (hle : xp ≤ x) : p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n x =
      Tbar * xp ^ n / x ^ n - Tbar * xt ^ 2 / x ^ 2 := by
  have hx : 0 < x := (hxt.trans htp).trans_le hle
  unfold p1Gap
  rw [p1_min_cycle_of_ge hT (hxt.trans htp) hx hn hle,
    p1_min_cycle_of_ge hT hxt hx two_ne_zero (htp.le.trans hle)]

/-- **(ii) `G` increases on `(x_t, x_p]`.** -/
theorem p1_gap_mono_mid (hT : 0 < Tbar) (hxt : 0 < xt) (hn : n ≠ 0) {y z : ℝ} (hy : xt < y) (hyz : y ≤ z)
    (hz : z ≤ xp) : p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n y ≤
      p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n z := by
  rw [p1_gap_eq_mid hT hxt hn hy (hyz.trans hz), p1_gap_eq_mid hT hxt hn (hy.trans_le hyz) hz]
  have hy0 : 0 < y := hxt.trans hy
  have h1 : Tbar * xt ^ 2 / z ^ 2 ≤ Tbar * xt ^ 2 / y ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg hT.le (sq_nonneg _)) (pow_pos hy0 2) (pow_le_pow_left₀ hy0.le hyz 2)
  linarith

/-- The algebraic step: for `a > b > 0` and `n = m + 2`, `a^n − b^n ≥ b^m (a² − b²)`. -/
theorem p1_pow_sub_ge {a b : ℝ} (m : ℕ) (hb : 0 < b) (hab : b < a) :
    b ^ m * (a ^ 2 - b ^ 2) ≤ a ^ (m + 2) - b ^ (m + 2) := by
  have h1 : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb.le hab.le m
  have h2 : 0 ≤ a ^ 2 := sq_nonneg a
  have : b ^ m * a ^ 2 ≤ a ^ m * a ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  rw [pow_add, pow_add]
  linarith

/-- **(ii) Beyond `x_p`, `G` decreases wherever it is positive** (`n = m + 2 ≥ 2`). -/
theorem p1_gap_strictAnti_high (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) {y z : ℝ}
    (hy : xp ≤ y) (hyz : y < z)
    (hpos : 0 < p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) z) :
    p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) z <
      p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) y := by
  have hn : m + 2 ≠ 0 := by omega
  rw [p1_gap_eq_high hT hxt htp hn (hy.trans hyz.le)] at hpos ⊢
  rw [p1_gap_eq_high hT hxt htp hn hy]
  have hy0 : 0 < y := (hxt.trans htp).trans_le hy
  have hz0 : 0 < z := hy0.trans hyz
  set cp := Tbar * xp ^ (m + 2)
  set ct := Tbar * xt ^ 2
  have hcp : 0 < cp := mul_pos hT (pow_pos (hxt.trans htp) _)
  set a := y⁻¹
  set b := z⁻¹
  have hb : 0 < b := inv_pos.2 hz0
  have hab : b < a := inv_strictAnti₀ hy0 hyz
  have ey : ∀ k : ℕ, ∀ c : ℝ, c / y ^ k = c * a ^ k := fun k c => by rw [div_eq_mul_inv, inv_pow]
  have ez : ∀ k : ℕ, ∀ c : ℝ, c / z ^ k = c * b ^ k := fun k c => by rw [div_eq_mul_inv, inv_pow]
  rw [ey, ey]; rw [ez, ez] at hpos ⊢
  -- from G(z) > 0: c_p b^m > c_t
  have hb2 : 0 < b ^ 2 := by positivity
  have hk : ct < cp * b ^ m := by
    have e2 : cp * b ^ (m + 2) = cp * b ^ m * b ^ 2 := by ring
    have : ct * b ^ 2 < cp * b ^ m * b ^ 2 := by linarith
    exact lt_of_mul_lt_mul_right this hb2.le
  have hsq : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hstep := p1_pow_sub_ge m hb hab
  have h3 : ct * (a ^ 2 - b ^ 2) < cp * b ^ m * (a ^ 2 - b ^ 2) := mul_lt_mul_of_pos_right hk hsq
  have h4 : cp * (b ^ m * (a ^ 2 - b ^ 2)) ≤ cp * (a ^ (m + 2) - b ^ (m + 2)) :=
    mul_le_mul_of_nonneg_left hstep hcp.le
  nlinarith

/-- **(ii) The bracket.** Beyond `x_p`, `G(x) < 0` exactly when `c_p < c_t x^m` (`n = m + 2`), that is, for
`x > (c_p/c_t)^{1/(n − 2)}`. -/
theorem p1_gap_neg_iff (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) {x : ℝ} (hx : xp ≤ x) :
    p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) x < 0 ↔
      Tbar * xp ^ (m + 2) < Tbar * xt ^ 2 * x ^ m := by
  have hx0 : 0 < x := (hxt.trans htp).trans_le hx
  rw [p1_gap_eq_high hT hxt htp (by omega) hx]
  have hxm : 0 < x ^ (m + 2) := pow_pos hx0 _
  have hx0' := hx0.ne'
  have e : Tbar * xt ^ 2 / x ^ 2 = Tbar * xt ^ 2 * x ^ m / x ^ (m + 2) := by
    rw [pow_add]; field_simp
  rw [e, sub_neg, div_lt_div_iff_of_pos_right hxm]

/-- **(ii) The maximum is `G* = G(x_p) = T̄ − T_t(x_p) > 0`.** -/
theorem p1_gap_max (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) x ≤
      p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) xp := by
  have hn : m + 2 ≠ 0 := by omega
  rcases le_or_gt x xt with h1 | h1
  · rw [p1_gap_eq_zero hT hxt htp hn hx h1, p1_gap_eq_mid hT hxt hn htp le_rfl]
    have hxp : 0 < xp := hxt.trans htp
    have : Tbar * xt ^ 2 / xp ^ 2 < Tbar := by
      rw [div_lt_iff₀ (pow_pos (hxt.trans htp) 2)]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ htp hxt.le two_ne_zero) hT
    linarith
  rcases le_or_gt x xp with h2 | h2
  · exact p1_gap_mono_mid hT hxt hn h1 h2 le_rfl
  rcases le_or_gt (p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) x) 0 with h3 | h3
  · refine h3.trans ?_
    rw [p1_gap_eq_mid hT hxt hn htp le_rfl]
    have hxp : 0 < xp := hxt.trans htp
    have : Tbar * xt ^ 2 / xp ^ 2 < Tbar := by
      rw [div_lt_iff₀ (pow_pos (hxt.trans htp) 2)]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ htp hxt.le two_ne_zero) hT
    linarith
  · exact (p1_gap_strictAnti_high hT hxt htp m le_rfl h2 h3).le

theorem p1_gap_max_pos (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) :
    0 < p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) xp := by
  rw [p1_gap_eq_mid hT hxt (by omega) htp le_rfl]
  have : Tbar * xt ^ 2 / xp ^ 2 < Tbar := by
    rw [div_lt_iff₀ (pow_pos (hxt.trans htp) 2)]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ htp hxt.le two_ne_zero) hT
  linarith

/-- **(ii) The superlevel sets at positive levels are intervals inside `(x_t, ∞)`.** -/
theorem p1_gap_superlevel_interval (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) {lev y z w : ℝ}
    (hlev : 0 < lev) (hy : 0 < y) (hyz : y < z) (hzw : z < w)
    (hGy : lev ≤ p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) y)
    (hGw : lev ≤ p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) w) :
    lev ≤ p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) z := by
  have hn : m + 2 ≠ 0 := by omega
  have hyt : xt < y := by
    by_contra h
    rw [p1_gap_eq_zero hT hxt htp hn hy (le_of_not_gt h)] at hGy
    linarith
  rcases le_or_gt z xp with h | h
  · exact hGy.trans (p1_gap_mono_mid hT hxt hn hyt hyz.le h)
  · exact hGw.trans (p1_gap_strictAnti_high hT hxt htp m h.le hzw (hlev.trans_le hGw)).le

/-- **(ii) Disclosure is never chosen up to `x_t`.** -/
theorem p1_gap_superlevel_gt_xt (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (hn : n ≠ 0) {lev x : ℝ}
    (hlev : 0 < lev) (hx : 0 < x) (hG : lev ≤ p1Gap Tbar (Tbar * xp ^ n) (Tbar * xt ^ 2) n x) : xt < x := by
  by_contra h
  rw [p1_gap_eq_zero hT hxt htp hn hx (le_of_not_gt h)] at hG
  linarith

/-- **(iii) The band is non-empty exactly when the level is below `ℓ G*`.** -/
theorem p1_choice_nonempty_iff (hT : 0 < Tbar) (hxt : 0 < xt) (htp : xt < xp) (m : ℕ) {lev ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    (∃ x, 0 < x ∧ lev < ℓ * p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) x) ↔
      lev < ℓ * p1Gap Tbar (Tbar * xp ^ (m + 2)) (Tbar * xt ^ 2) (m + 2) xp := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact h.trans_le (mul_le_mul_of_nonneg_left (p1_gap_max hT hxt htp m hx) hℓ.le)
  · intro h
    exact ⟨xp, hxt.trans htp, h⟩

/-- **(iii) The threshold `M* = F/(ℓG* − c)`.** -/
theorem p1_choice_Mstar_iff {F c ℓ Gs M : ℝ} (hM : 0 < M) (hgap : c < ℓ * Gs) :
    F / M + c < ℓ * Gs ↔ F / (ℓ * Gs - c) < M := by
  have hd : 0 < ℓ * Gs - c := by linarith
  rw [div_lt_iff₀ hd, ← lt_sub_iff_add_lt, div_lt_iff₀ hM, mul_comm]

/-- **(iii) `M* = ∞` when `ℓG* ≤ c`.** -/
theorem p1_choice_never {F c ℓ Gs M : ℝ} (hF : 0 ≤ F) (hM : 0 < M) (hgap : ℓ * Gs ≤ c) :
    ¬ F / M + c < ℓ * Gs := by
  have : 0 ≤ F / M := div_nonneg hF hM.le
  linarith

/-- **(iii) The band widens as `M` grows.** -/
theorem p1_choice_widens {F c g M M' : ℝ} (hF : 0 ≤ F) (hM : 0 < M) (hMM : M ≤ M')
    (h : F / M + c < g) : F / M' + c < g := by
  have : F / M' ≤ F / M := div_le_div_of_nonneg_left hF hM hMM
  linarith

end Choice

/-! ## Proposition `prop:targetK`(ii)–(iii) -/

/-- The exact remainder identity `1/(d − e) = Σ_{k<n} e^k/d^{k+1} + e^n/(d^n (d − e))`. -/
theorem p1_inv_sub_expansion {d e : ℝ} (hd : d ≠ 0) (hde : d - e ≠ 0) (n : ℕ) :
    1 / (d - e) = ∑ k ∈ range n, e ^ k / d ^ (k + 1) + e ^ n / (d ^ n * (d - e)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    field_simp
    ring

section TargetK

variable {ι : Type*}

/-- The merged activity of a rule: `Σ_i ω_i/(d − Δ s_i)`. -/
noncomputable def p1Activity (t : Finset ι) (s ω : ι → ℝ) (d Δ : ℝ) : ℝ :=
  ∑ i ∈ t, ω i / (d - Δ * s i)

/-- The remainder of one rule is at most `Δ^n/(d^n (d − Δ))`. -/
theorem p1_activity_remainder_le (t : Finset ι) (s ω : ι → ℝ) {d Δ : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hΔd : Δ < d)
    (hs : ∀ i ∈ t, |s i| ≤ 1) (hω : ∀ i ∈ t, 0 ≤ ω i) (hmass : ∑ i ∈ t, ω i = 1) :
    |∑ i ∈ t, ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i)))| ≤ Δ ^ n / (d ^ n * (d - Δ)) := by
  have hd : 0 < d := hΔ.trans_lt hΔd
  have hbound : ∀ i ∈ t, |ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i)))| ≤ ω i * (Δ ^ n / (d ^ n * (d - Δ))) := by
    intro i hi
    have hsi := hs i hi
    have hlow : d - Δ ≤ d - Δ * s i := by
      have : Δ * s i ≤ Δ := by
        have := (abs_le.1 hsi).2; nlinarith
      linarith
    have hpos : 0 < d - Δ := by linarith
    rw [abs_mul, abs_of_nonneg (hω i hi), abs_div, abs_pow, abs_mul, abs_of_nonneg hΔ,
      abs_of_pos (mul_pos (pow_pos hd n) (hpos.trans_le hlow))]
    apply mul_le_mul_of_nonneg_left _ (hω i hi)
    have hnum : (Δ * |s i|) ^ n ≤ Δ ^ n := by
      rw [mul_pow]
      calc Δ ^ n * |s i| ^ n ≤ Δ ^ n * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hsi) (pow_nonneg hΔ n)
        _ = Δ ^ n := mul_one _
    calc (Δ * |s i|) ^ n / (d ^ n * (d - Δ * s i)) ≤ Δ ^ n / (d ^ n * (d - Δ * s i)) :=
          div_le_div_of_nonneg_right hnum (mul_pos (pow_pos hd n) (hpos.trans_le hlow)).le
      _ ≤ Δ ^ n / (d ^ n * (d - Δ)) :=
          div_le_div_of_nonneg_left (pow_nonneg hΔ n) (mul_pos (pow_pos hd n) hpos)
            (mul_le_mul_of_nonneg_left hlow (pow_nonneg hd.le n))
  calc |∑ i ∈ t, ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i)))|
      ≤ ∑ i ∈ t, |ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ t, ω i * (Δ ^ n / (d ^ n * (d - Δ))) := sum_le_sum hbound
    _ = Δ ^ n / (d ^ n * (d - Δ)) := by rw [← sum_mul, hmass, one_mul]

/-- The activity of one rule splits into its moments of degree `< n` and the remainder. -/
theorem p1_activity_split (t : Finset ι) (s ω : ι → ℝ) {d Δ : ℝ} (n : ℕ) (hd : d ≠ 0)
    (hden : ∀ i ∈ t, d - Δ * s i ≠ 0) :
    p1Activity t s ω d Δ = ∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * ∑ i ∈ t, ω i * s i ^ k +
      ∑ i ∈ t, ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i))) := by
  unfold p1Activity
  have : ∀ i ∈ t, ω i / (d - Δ * s i) = ∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * (ω i * s i ^ k) +
      ω i * ((Δ * s i) ^ n / (d ^ n * (d - Δ * s i))) := by
    intro i hi
    rw [div_eq_mul_one_div, p1_inv_sub_expansion hd (hden i hi) n, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  rw [sum_congr rfl this, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]

/-- **(ii) The budget gap.** Rules with unit mass, nodes in `[−1, 1]` and equal moments of degree `< n` give
`|S¹ − S²| ≤ 2κW Δ^n/(d^n (d − Δ))` for `S^j = a + κW Σ_i ω^j_i/(d − Δ s^j_i)`. -/
theorem p1_targetK_budget_gap {ι₁ ι₂ : Type*} (t₁ : Finset ι₁) (t₂ : Finset ι₂) (s₁ ω₁ : ι₁ → ℝ)
    (s₂ ω₂ : ι₂ → ℝ) {a κ W d Δ : ℝ} (n : ℕ) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hΔd : Δ < d)
    (hs₁ : ∀ i ∈ t₁, |s₁ i| ≤ 1) (hs₂ : ∀ i ∈ t₂, |s₂ i| ≤ 1)
    (hω₁ : ∀ i ∈ t₁, 0 ≤ ω₁ i) (hω₂ : ∀ i ∈ t₂, 0 ≤ ω₂ i)
    (hm₁ : ∑ i ∈ t₁, ω₁ i = 1) (hm₂ : ∑ i ∈ t₂, ω₂ i = 1)
    (hmom : ∀ k < n, ∑ i ∈ t₁, ω₁ i * s₁ i ^ k = ∑ i ∈ t₂, ω₂ i * s₂ i ^ k) :
    |(a + κ * W * p1Activity t₁ s₁ ω₁ d Δ) - (a + κ * W * p1Activity t₂ s₂ ω₂ d Δ)| ≤
      2 * κ * W * (Δ ^ n / (d ^ n * (d - Δ))) := by
  have hd : 0 < d := hΔ.trans_lt hΔd
  have hden₁ : ∀ i ∈ t₁, d - Δ * s₁ i ≠ 0 := fun i hi => by
    have : Δ * s₁ i ≤ Δ := by have := (abs_le.1 (hs₁ i hi)).2; nlinarith
    linarith
  have hden₂ : ∀ i ∈ t₂, d - Δ * s₂ i ≠ 0 := fun i hi => by
    have : Δ * s₂ i ≤ Δ := by have := (abs_le.1 (hs₂ i hi)).2; nlinarith
    linarith
  rw [p1_activity_split t₁ s₁ ω₁ n hd.ne' hden₁, p1_activity_split t₂ s₂ ω₂ n hd.ne' hden₂]
  have hfirst : ∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * ∑ i ∈ t₁, ω₁ i * s₁ i ^ k =
      ∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * ∑ i ∈ t₂, ω₂ i * s₂ i ^ k :=
    sum_congr rfl fun k hk => by rw [hmom k (mem_range.1 hk)]
  rw [hfirst]
  set R₁ := ∑ i ∈ t₁, ω₁ i * ((Δ * s₁ i) ^ n / (d ^ n * (d - Δ * s₁ i)))
  set R₂ := ∑ i ∈ t₂, ω₂ i * ((Δ * s₂ i) ^ n / (d ^ n * (d - Δ * s₂ i)))
  have h1 := p1_activity_remainder_le t₁ s₁ ω₁ n hΔ hΔd hs₁ hω₁ hm₁
  have h2 := p1_activity_remainder_le t₂ s₂ ω₂ n hΔ hΔd hs₂ hω₂ hm₂
  have e : (a + κ * W * (∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * ∑ i ∈ t₂, ω₂ i * s₂ i ^ k + R₁)) -
      (a + κ * W * (∑ k ∈ range n, Δ ^ k / d ^ (k + 1) * ∑ i ∈ t₂, ω₂ i * s₂ i ^ k + R₂)) =
      κ * W * (R₁ - R₂) := by ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hκ hW)]
  have : |R₁ - R₂| ≤ 2 * (Δ ^ n / (d ^ n * (d - Δ))) := by
    calc |R₁ - R₂| ≤ |R₁| + |R₂| := abs_sub _ _
      _ ≤ _ := by linarith
  calc κ * W * |R₁ - R₂| ≤ κ * W * (2 * (Δ ^ n / (d ^ n * (d - Δ)))) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hκ hW)
    _ = _ := by ring

/-- Each group's activity is within `WΔ/(d(d − Δ))` of `Wω_i/d`. -/
theorem p1_group_activity_close {s ω W d Δ : ℝ} (hW : 0 ≤ W) (hΔ : 0 ≤ Δ) (hΔd : Δ < d) (hs : |s| ≤ 1)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    |W * ω / (d - Δ * s) - W * ω / d| ≤ W * Δ / (d * (d - Δ)) := by
  have hd : 0 < d := hΔ.trans_lt hΔd
  have hlow : d - Δ ≤ d - Δ * s := by have := (abs_le.1 hs).2; nlinarith
  have hpos : 0 < d - Δ := by linarith
  have hden : 0 < d - Δ * s := hpos.trans_le hlow
  have e : W * ω / (d - Δ * s) - W * ω / d = W * ω * (Δ * s) / (d * (d - Δ * s)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hW, abs_of_nonneg hω0, abs_of_nonneg hΔ,
    abs_of_pos (mul_pos hd hden)]
  have hnum : W * ω * (Δ * |s|) ≤ W * Δ := by
    have : ω * |s| ≤ 1 := by
      calc ω * |s| ≤ 1 * 1 := mul_le_mul hω1 hs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith [mul_nonneg hW hΔ]
  calc W * ω * (Δ * |s|) / (d * (d - Δ * s)) ≤ W * Δ / (d * (d - Δ * s)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd hden).le
    _ ≤ W * Δ / (d * (d - Δ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hW hΔ) (mul_pos hd hpos) (mul_le_mul_of_nonneg_left hlow hd.le)

/-- Functions within `ε` of each other have largest values within `ε`. -/
theorem p1_sup'_close {τ : Type*} (t : Finset τ) (ht : t.Nonempty) (f g : τ → ℝ) {ε : ℝ}
    (h : ∀ i ∈ t, |f i - g i| ≤ ε) : |t.sup' ht f - t.sup' ht g| ≤ ε := by
  rw [abs_le]
  constructor
  · obtain ⟨j, hj, hgj⟩ := exists_mem_eq_sup' ht g
    have := (abs_le.1 (h j hj)).1
    have hf : f j ≤ t.sup' ht f := le_sup' f hj
    linarith
  · obtain ⟨j, hj, hfj⟩ := exists_mem_eq_sup' ht f
    have := (abs_le.1 (h j hj)).2
    have hg : g j ≤ t.sup' ht g := le_sup' g hj
    linarith

/-- Scaling by a nonnegative constant commutes with the largest value. -/
theorem p1_sup'_const_mul {τ : Type*} (t : Finset τ) (ht : t.Nonempty) (f : τ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    t.sup' ht (fun i => c * f i) = c * t.sup' ht f := by
  apply le_antisymm
  · exact sup'_le ht _ fun i hi => mul_le_mul_of_nonneg_left (le_sup' f hi) hc
  · obtain ⟨j, hj, hfj⟩ := exists_mem_eq_sup' ht f
    rw [hfj]
    exact le_sup' (fun i => c * f i) hj

/-- **(ii) The largest groups.** The largest activity `max_i W ω_i/(d − Δ s_i)` is within `WΔ/(d(d − Δ))` of
`W v/d`, where `v = max_i ω_i` is the largest weight. -/
theorem p1_targetK_largest_group (t : Finset ι) (ht : t.Nonempty) (s ω : ι → ℝ) {W d Δ : ℝ} (hW : 0 ≤ W)
    (hΔ : 0 ≤ Δ) (hΔd : Δ < d) (hs : ∀ i ∈ t, |s i| ≤ 1) (hω : ∀ i ∈ t, 0 ≤ ω i)
    (hmass : ∑ i ∈ t, ω i = 1) :
    |t.sup' ht (fun i => W * ω i / (d - Δ * s i)) - W * t.sup' ht ω / d| ≤ W * Δ / (d * (d - Δ)) := by
  have hd : 0 < d := hΔ.trans_lt hΔd
  have hω1 : ∀ i ∈ t, ω i ≤ 1 := fun i hi => by
    rw [← hmass]; exact single_le_sum hω hi
  have e : W * t.sup' ht ω / d = t.sup' ht (fun i => W / d * ω i) := by
    rw [p1_sup'_const_mul t ht ω (div_nonneg hW hd.le)]; ring
  rw [e]
  apply p1_sup'_close
  intro i hi
  have := p1_group_activity_close hW hΔ hΔd (hs i hi) (hω i hi) (hω1 i hi)
  calc |W * ω i / (d - Δ * s i) - W / d * ω i| = |W * ω i / (d - Δ * s i) - W * ω i / d| := by
        congr 2; ring
    _ ≤ _ := this

/-- The separation margin of `prop:targetK`(iii):
`(v₂ − v₁)/d − 2Δ/(d(d − Δ)) − 2Δ^n/(d^n(d − Δ))`. -/
noncomputable def p1TargetKMargin (v₁ v₂ d Δ : ℝ) (n : ℕ) : ℝ :=
  (v₂ - v₁) / d - 2 * (Δ / (d * (d - Δ))) - 2 * (Δ ^ n / (d ^ n * (d - Δ)))

/-- **(iii) The post-halt budgets are separated.** With `R^j = S^j − κ max_i q^j_i`,
`R¹ − R² ≥ κW · margin`; when the margin is positive, every ceiling strictly between `R²` and `R¹` is met by the halt
in economy 2 and breached in economy 1. -/
theorem p1_targetK_separation {ι₁ ι₂ : Type*} (t₁ : Finset ι₁) (t₂ : Finset ι₂) (h₁ : t₁.Nonempty)
    (h₂ : t₂.Nonempty) (s₁ ω₁ : ι₁ → ℝ) (s₂ ω₂ : ι₂ → ℝ) {a κ W d Δ : ℝ} (n : ℕ) (hκ : 0 ≤ κ) (hW : 0 ≤ W)
    (hΔ : 0 ≤ Δ) (hΔd : Δ < d) (hs₁ : ∀ i ∈ t₁, |s₁ i| ≤ 1) (hs₂ : ∀ i ∈ t₂, |s₂ i| ≤ 1)
    (hω₁ : ∀ i ∈ t₁, 0 ≤ ω₁ i) (hω₂ : ∀ i ∈ t₂, 0 ≤ ω₂ i)
    (hm₁ : ∑ i ∈ t₁, ω₁ i = 1) (hm₂ : ∑ i ∈ t₂, ω₂ i = 1)
    (hmom : ∀ k < n, ∑ i ∈ t₁, ω₁ i * s₁ i ^ k = ∑ i ∈ t₂, ω₂ i * s₂ i ^ k) :
    κ * W * p1TargetKMargin (t₁.sup' h₁ ω₁) (t₂.sup' h₂ ω₂) d Δ n ≤
      ((a + κ * W * p1Activity t₁ s₁ ω₁ d Δ) - κ * t₁.sup' h₁ (fun i => W * ω₁ i / (d - Δ * s₁ i))) -
      ((a + κ * W * p1Activity t₂ s₂ ω₂ d Δ) - κ * t₂.sup' h₂ (fun i => W * ω₂ i / (d - Δ * s₂ i))) := by
  have hd : 0 < d := hΔ.trans_lt hΔd
  have hS := p1_targetK_budget_gap (a := a) t₁ t₂ s₁ ω₁ s₂ ω₂ n hκ hW hΔ hΔd hs₁ hs₂ hω₁ hω₂ hm₁ hm₂ hmom
  have hg₁ := p1_targetK_largest_group t₁ h₁ s₁ ω₁ hW hΔ hΔd hs₁ hω₁ hm₁
  have hg₂ := p1_targetK_largest_group t₂ h₂ s₂ ω₂ hW hΔ hΔd hs₂ hω₂ hm₂
  set Q₁ := t₁.sup' h₁ (fun i => W * ω₁ i / (d - Δ * s₁ i))
  set Q₂ := t₂.sup' h₂ (fun i => W * ω₂ i / (d - Δ * s₂ i))
  set v₁ := t₁.sup' h₁ ω₁
  set v₂ := t₂.sup' h₂ ω₂
  set S₁ := a + κ * W * p1Activity t₁ s₁ ω₁ d Δ
  set S₂ := a + κ * W * p1Activity t₂ s₂ ω₂ d Δ
  set e := W * Δ / (d * (d - Δ))
  have hQ : W * v₂ / d - W * v₁ / d - 2 * e ≤ Q₂ - Q₁ := by
    have := (abs_le.1 hg₁).2; have := (abs_le.1 hg₂).1; linarith
  have hS' : -(2 * κ * W * (Δ ^ n / (d ^ n * (d - Δ)))) ≤ S₁ - S₂ := (abs_le.1 hS).1
  have hκQ : κ * (W * v₂ / d - W * v₁ / d - 2 * e) ≤ κ * (Q₂ - Q₁) := mul_le_mul_of_nonneg_left hQ hκ
  unfold p1TargetKMargin
  have ee : κ * W * ((v₂ - v₁) / d - 2 * (Δ / (d * (d - Δ))) - 2 * (Δ ^ n / (d ^ n * (d - Δ)))) =
      κ * (W * v₂ / d - W * v₁ / d - 2 * e) - 2 * κ * W * (Δ ^ n / (d ^ n * (d - Δ))) := by
    simp only [e]; ring
  rw [ee]
  linarith

/-- **(iii) A ceiling strictly between the post-halt budgets separates the decisions.** -/
theorem p1_targetK_ceiling {R₁ R₂ sbar : ℝ} (h₂ : R₂ < sbar) (h₁ : sbar < R₁) : R₂ ≤ sbar ∧ ¬ R₁ ≤ sbar :=
  ⟨h₂.le, not_le.2 h₁⟩

/-- **(iii) The margin is positive for all small enough spacings** when the largest weights differ (`v₁ < v₂`). -/
theorem p1_targetK_margin_eventually_pos {v₁ v₂ d : ℝ} (n : ℕ) (hn : n ≠ 0) (hd : 0 < d) (hv : v₁ < v₂) :
    ∃ δ > 0, ∀ Δ, 0 ≤ Δ → Δ < δ → 0 < p1TargetKMargin v₁ v₂ d Δ n := by
  have hcont : ContinuousAt (fun Δ : ℝ => p1TargetKMargin v₁ v₂ d Δ n) 0 := by
    unfold p1TargetKMargin
    have h1 : (d * (d - 0)) ≠ 0 := by simp [hd.ne']
    have h2 : (d ^ n * (d - 0)) ≠ 0 := by simp [hd.ne']
    apply ContinuousAt.sub
    apply ContinuousAt.sub continuousAt_const
    · exact (continuousAt_const.mul (continuousAt_id.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)) h1))
    · exact (continuousAt_const.mul ((continuousAt_id.pow n).div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)) h2))
  have h0 : p1TargetKMargin v₁ v₂ d 0 n = (v₂ - v₁) / d := by
    unfold p1TargetKMargin; simp [zero_pow hn]
  have hpos : 0 < p1TargetKMargin v₁ v₂ d 0 n := by rw [h0]; exact div_pos (by linarith) hd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos))
  exact ⟨δ, hδ, fun Δ h0 hlt => hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hlt)⟩

/-- **(iii) The record-length arithmetic.** If `N ≥ (2zσ/h)²` and the response gap is at most `C_U Δ^n`
(`n = 2K − 1`), then `N ≥ (2z/C_U)² σ² Δ^{−2n}`, that is `c σ² (Δη)^{−(4K−2)}`. -/
theorem p1_targetK_record_length {N z σ h CU Δ : ℝ} (n : ℕ) (hz : 0 < z) (hσ : 0 < σ) (hh : 0 < h)
    (hCU : 0 < CU) (hΔ : 0 < Δ) (hgap : h ≤ CU * Δ ^ n) (hN : (2 * z * σ / h) ^ 2 ≤ N) :
    (2 * z / CU) ^ 2 * σ ^ 2 / Δ ^ (2 * n) ≤ N := by
  refine le_trans ?_ hN
  have hΔn : 0 < Δ ^ n := pow_pos hΔ n
  have e : (2 * z / CU) ^ 2 * σ ^ 2 / Δ ^ (2 * n) = (2 * z * σ / (CU * Δ ^ n)) ^ 2 := by
    have := hCU.ne'; have := hΔn.ne'
    rw [pow_mul']; field_simp
  rw [e]
  have h2 : 0 < 2 * z * σ := mul_pos (mul_pos two_pos hz) hσ
  exact pow_le_pow_left₀ (div_pos h2 (mul_pos hCU hΔn)).le (div_le_div_of_nonneg_left h2.le hh hgap) 2

end TargetK

end CurrentMM
