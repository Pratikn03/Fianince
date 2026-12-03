import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Paper 1, revision 60: the disclosure game with relabeling (Proposition 7.6 / S-`n:relabel`)

Main text, Proposition 7.6 (`n:relabelmain`), and Online Supplement, Proposition `n:relabel`. A share `χ ∈ (0, 1)` of
feedback activity is harmful (class `H`, social value `-α < 0` per retained unit, private gain `b > 0`) and `1 - χ` is
benign (class `B`, social value `nB > 0`). Under class tags the supervisor sets retentions `θH ≤ θB` in `[0, 1]`, and
`H` traders route a share `z ∈ [0, 1]` through `B` labels at cost `c z² / 2` (`c` is the paper's `c_R`).

Revisions 3 to 5 prove the algebraic steps of the proof one by one. They do not define the game or its value, and
their header says that the case analysis assembling the optimal policy is not formalized. This file does that.

* `routing_best_response`: `zStar = min 1 (b (θB - θH) / c)` maximizes the trader's payoff (part (i)).
* `uniform_welfare_isGreatest`, `audit_welfare_isGreatest`: welfare is `max 0 m` without disclosure and `sB` under an
  audit trail.
* `tag_welfare_isGreatest`: over every policy `0 ≤ θH ≤ θB ≤ 1`, with traders best-responding, the largest welfare
  under class tags is `max 0 m + tagValue`. So `tagValue` is the paper's `V_C`, and `optPolicy` attains it.
* `tagValue_mnonneg_inner`, `tagValue_mnonneg_outer`, `tagValue_mneg_inner`, `tagValue_mneg_outer`: the four closed
  forms of part (ii).
* `opt_hiding_share_pos`, `opt_hiding_share_lt_one`, `hiding_share_mnonneg_inner`, `hiding_share_mneg_inner`: at the optimal
  policy the hiding share lies strictly in `(0, 1)`, with the stated values at interior optima.
* `hiding_share_interior_of_optimal`: the same at every optimal policy, not only at `optPolicy`.
* `tagValue_continuousOn`, `tagValue_strictMonoOn`, `tagValue_tendsto_zero`, `tagValue_tendsto_audit`,
  `tagValue_lt_audit`: `V_C` is continuous and strictly increasing in `c`, tends to `0` as `c → 0` and to `V_A` as
  `c → ∞`, and is below `V_A` for every `c > 0` (part (iii) of the supplement, part (ii) of the main text).
* `audit_dominates_iff`, `audit_dominates_zero_cost`, `audit_never_dominates`, `cutoff_existsUnique`: the record
  choice.
* `relabel_example`: the hypotheses are satisfiable.
-/

namespace Paper1Revision60

open Filter Topology Set

/-! ### The value of `d ↦ a d - d² / (2 g)` on `[0, 1]` -/

/-- The largest value of `a d - d² / (2 g)` over `d ∈ [0, 1]`, attained at `d = min 1 (a g)`. -/
noncomputable def phi (a g : ℝ) : ℝ := a * min 1 (a * g) - (min 1 (a * g)) ^ 2 / (2 * g)

theorem phi_inner {a g : ℝ} (hg : 0 < g) (h : a * g ≤ 1) : phi a g = a ^ 2 * g / 2 := by
  unfold phi
  rw [min_eq_right h]
  field_simp
  ring

theorem phi_outer {a g : ℝ} (h : 1 ≤ a * g) : phi a g = a - 1 / (2 * g) := by
  unfold phi
  rw [min_eq_left h]
  ring

theorem quad_le_phi {a g d : ℝ} (hg : 0 < g) (hd1 : d ≤ 1) :
    a * d - d ^ 2 / (2 * g) ≤ phi a g := by
  have h2g : (0 : ℝ) < 2 * g := by positivity
  rcases le_total (a * g) 1 with h | h
  · rw [phi_inner hg h]
    have key : a ^ 2 * g / 2 - (a * d - d ^ 2 / (2 * g)) = (d - a * g) ^ 2 / (2 * g) := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (d - a * g)) h2g.le
    linarith
  · rw [phi_outer h]
    have key : a - 1 / (2 * g) - (a * d - d ^ 2 / (2 * g)) = (1 - d) * (2 * (a * g) - 1 - d) / (2 * g) := by
      field_simp
      ring
    have hnum : 0 ≤ (1 - d) * (2 * (a * g) - 1 - d) := mul_nonneg (by linarith) (by linarith)
    have := div_nonneg hnum h2g.le
    linarith

theorem phi_nonneg {a g : ℝ} (hg : 0 < g) : 0 ≤ phi a g := by
  have := quad_le_phi (a := a) (d := 0) hg zero_le_one
  simpa using this

theorem phi_pos {a g : ℝ} (ha : 0 < a) (hg : 0 < g) : 0 < phi a g := by
  rcases le_total (a * g) 1 with h | h
  · rw [phi_inner hg h]
    positivity
  · rw [phi_outer h]
    have h2g : (0 : ℝ) < 2 * g := by positivity
    have key : a - 1 / (2 * g) = (2 * (a * g) - 1) / (2 * g) := by
      field_simp
    rw [key]
    exact div_pos (by linarith) h2g

theorem phi_le_inner {a g : ℝ} (hg : 0 < g) : phi a g ≤ a ^ 2 * g / 2 := by
  rcases le_total (a * g) 1 with h | h
  · rw [phi_inner hg h]
  · rw [phi_outer h]
    have h2g : (0 : ℝ) < 2 * g := by positivity
    have key : a ^ 2 * g / 2 - (a - 1 / (2 * g)) = (a * g - 1) ^ 2 / (2 * g) := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (a * g - 1)) h2g.le
    linarith

theorem phi_lt {a g : ℝ} (ha : 0 < a) (hg : 0 < g) : phi a g < a := by
  rcases le_total (a * g) 1 with h | h
  · rw [phi_inner hg h]
    have : a ^ 2 * g / 2 = a * (a * g) / 2 := by ring
    rw [this]
    nlinarith
  · rw [phi_outer h]
    have : 0 < 1 / (2 * g) := by positivity
    linarith

theorem phi_continuousOn (a : ℝ) : ContinuousOn (fun g => phi a g) (Ioi 0) := by
  have h1 : Continuous fun g : ℝ => min 1 (a * g) := continuous_const.min (continuous_const.mul continuous_id)
  have h2 : ContinuousOn (fun g : ℝ => a * min 1 (a * g)) (Ioi 0) := (continuous_const.mul h1).continuousOn
  have h3 : ContinuousOn (fun g : ℝ => (min 1 (a * g)) ^ 2 / (2 * g)) (Ioi 0) :=
    ((h1.pow 2).continuousOn).div ((continuous_const.mul continuous_id).continuousOn)
      (fun g hg => (mul_pos two_pos (mem_Ioi.mp hg)).ne')
  exact h2.sub h3

theorem phi_strictMonoOn {a : ℝ} (ha : 0 < a) : StrictMonoOn (fun g => phi a g) (Ioi 0) := by
  intro g1 hg1 g2 hg2 h
  have hg1' : 0 < g1 := mem_Ioi.mp hg1
  have hg2' : 0 < g2 := mem_Ioi.mp hg2
  set t := min 1 (a * g1) with ht
  have htpos : 0 < t := lt_min one_pos (mul_pos ha hg1')
  have ht1 : t ≤ 1 := min_le_left _ _
  have hle : a * t - t ^ 2 / (2 * g2) ≤ phi a g2 := quad_le_phi hg2' ht1
  have e : t ^ 2 / (2 * g1) - t ^ 2 / (2 * g2) = t ^ 2 * (g2 - g1) / (2 * g1 * g2) := by
    field_simp
  have hpos : 0 < t ^ 2 * (g2 - g1) / (2 * g1 * g2) :=
    div_pos (mul_pos (pow_pos htpos 2) (sub_pos.mpr h)) (by positivity)
  show a * t - t ^ 2 / (2 * g1) < phi a g2
  linarith

theorem phi_tendsto_zero (a : ℝ) : Tendsto (fun g => phi a g) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun g : ℝ => a ^ 2 * g / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun g : ℝ => a ^ 2 * g / 2 := by fun_prop
    have h0 : Tendsto (fun g : ℝ => a ^ 2 * g / 2) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with g hg using phi_nonneg (mem_Ioi.mp hg)
  · filter_upwards [self_mem_nhdsWithin] with g hg using phi_le_inner (mem_Ioi.mp hg)

theorem phi_tendsto_top {a : ℝ} (ha : 0 < a) : Tendsto (fun g => phi a g) atTop (𝓝 a) := by
  have h0 : Tendsto (fun g : ℝ => 1 / (2 * g)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h1 : Tendsto (fun g : ℝ => a - 1 / (2 * g)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / a)] with g hg
  have h : 1 ≤ a * g := by
    have := mul_le_mul_of_nonneg_left hg ha.le
    rwa [mul_one_div_cancel ha.ne'] at this
  exact (phi_outer h).symm

/-! ### The game -/

/-- Net social value of retaining a unit of all activity: `m = χ n_H + (1 - χ) n_B` with `n_H = -α`. -/
def mNet (χ α nB : ℝ) : ℝ := -(χ * α) + (1 - χ) * nB

/-- Social value of the benign class: `s_B = (1 - χ) n_B`. -/
def sBen (χ nB : ℝ) : ℝ := (1 - χ) * nB

/-- `g = c / (b (2 α + b))`. -/
noncomputable def gOf (α b c : ℝ) : ℝ := c / (b * (2 * α + b))

/-- The trader's payoff from routing a share `z` through `B` labels. -/
noncomputable def traderPayoff (b c θH θB z : ℝ) : ℝ := b * ((1 - z) * θH + z * θB) - c * z ^ 2 / 2

/-- The trader's best response. -/
noncomputable def zStar (b c θH θB : ℝ) : ℝ := min 1 (b * (θB - θH) / c)

/-- Social welfare under the label policy `(θH, θB)` when `H` traders route a share `z`: the retained harmful
activity costs `α` per unit, the retained benign activity is worth `n_B` per unit, and routing uses resources
`χ c z² / 2`. -/
noncomputable def welfare (χ α nB c θH θB z : ℝ) : ℝ :=
  -(χ * α) * ((1 - z) * θH + z * θB) + (1 - χ) * nB * θB - χ * c * z ^ 2 / 2

/-- Welfare under class tags when traders best-respond. -/
noncomputable def tagWelfare (χ α nB b c θH θB : ℝ) : ℝ := welfare χ α nB c θH θB (zStar b c θH θB)

/-- `α_H` when `m ≥ 0` and `s_B / χ` when `m < 0`: the slope of the concentrated objective at a zero label gap. -/
noncomputable def effA (χ α nB : ℝ) : ℝ := if 0 ≤ mNet χ α nB then α else sBen χ nB / χ

/-- **The value of class tags**, `V_C`: the welfare gain over the uniform cut. -/
noncomputable def tagValue (χ α nB b c : ℝ) : ℝ := χ * phi (effA χ α nB) (gOf α b c)

/-- The value of the audit trail, `V_A = s_B - max 0 m`. -/
def auditValue (χ α nB : ℝ) : ℝ := sBen χ nB - max 0 (mNet χ α nB)

/-- The optimal label policy `(θH, θB)` of part (ii). -/
noncomputable def optPolicy (χ α nB b c : ℝ) : ℝ × ℝ :=
  if 0 ≤ mNet χ α nB then (1 - min 1 (α * gOf α b c), 1) else (0, min 1 (sBen χ nB / χ * gOf α b c))

theorem effA_of_nonneg {χ α nB : ℝ} (hm : 0 ≤ mNet χ α nB) : effA χ α nB = α := by
  simp [effA, hm]

theorem effA_of_neg {χ α nB : ℝ} (hm : mNet χ α nB < 0) : effA χ α nB = sBen χ nB / χ := by
  simp [effA, not_le.mpr hm]

theorem optPolicy_of_nonneg {χ α nB b c : ℝ} (hm : 0 ≤ mNet χ α nB) :
    optPolicy χ α nB b c = (1 - min 1 (α * gOf α b c), 1) := by
  simp [optPolicy, hm]

theorem optPolicy_of_neg {χ α nB b c : ℝ} (hm : mNet χ α nB < 0) :
    optPolicy χ α nB b c = (0, min 1 (sBen χ nB / χ * gOf α b c)) := by
  simp [optPolicy, not_le.mpr hm]

/-- **Part (i), optimal hiding.** `zStar` lies in `[0, 1]` and maximizes the trader's payoff over `[0, 1]`. -/
theorem routing_best_response {b c θH θB : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : θH ≤ θB) :
    0 ≤ zStar b c θH θB ∧ zStar b c θH θB ≤ 1 ∧
      ∀ z, 0 ≤ z → z ≤ 1 → traderPayoff b c θH θB z ≤ traderPayoff b c θH θB (zStar b c θH θB) := by
  have hd : 0 ≤ b * (θB - θH) / c := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hθ)) hc.le
  refine ⟨le_min zero_le_one hd, min_le_left _ _, fun z hz0 hz1 => ?_⟩
  unfold zStar traderPayoff
  rcases le_total (b * (θB - θH) / c) 1 with h | h
  · rw [min_eq_right h]
    have key : b * ((1 - b * (θB - θH) / c) * θH + b * (θB - θH) / c * θB) - c * (b * (θB - θH) / c) ^ 2 / 2
        - (b * ((1 - z) * θH + z * θB) - c * z ^ 2 / 2) = c / 2 * (z - b * (θB - θH) / c) ^ 2 := by
      field_simp
      ring
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c / 2) (sq_nonneg (z - b * (θB - θH) / c))
    linarith
  · rw [min_eq_left h]
    have hbd : c ≤ b * (θB - θH) := by
      have := mul_le_mul_of_nonneg_right h hc.le
      rwa [one_mul, div_mul_cancel₀ _ hc.ne'] at this
    nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hbd), mul_nonneg (sub_nonneg.mpr hz1) hz0,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz1)) hc.le]

/-- Welfare without disclosure: the largest value of `m θ` over `θ ∈ [0, 1]` is `max 0 m`. -/
theorem uniform_welfare_isGreatest (m : ℝ) :
    IsGreatest {x | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = m * θ} (max 0 m) := by
  constructor
  · rcases le_total 0 m with h | h
    · exact ⟨1, zero_le_one, le_refl 1, by rw [max_eq_right h, mul_one]⟩
    · exact ⟨0, le_refl 0, zero_le_one, by rw [max_eq_left h, mul_zero]⟩
  · rintro x ⟨θ, h0, h1, rfl⟩
    rcases le_total 0 m with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

/-- Welfare under an audit trail (no routing, `z = 0`): the largest value is `s_B`, at `(θH, θB) = (0, 1)`. -/
theorem audit_welfare_isGreatest {χ α nB : ℝ} (c : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB) :
    IsGreatest {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = welfare χ α nB c θH θB 0} (sBen χ nB) := by
  constructor
  · exact ⟨0, 1, le_refl 0, zero_le_one, le_refl 1, by unfold welfare sBen; ring⟩
  · rintro x ⟨θH, θB, h0, h1, h2, rfl⟩
    unfold welfare sBen
    have h3 : 0 ≤ χ * α * θH := mul_nonneg (mul_pos hχ0 hα).le h0
    have h4 : (1 - χ) * nB * θB ≤ (1 - χ) * nB := by
      have : 0 ≤ (1 - χ) * nB := (mul_pos (sub_pos.mpr hχ1) hnB).le
      nlinarith
    nlinarith

theorem gOf_pos {α b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) : 0 < gOf α b c :=
  div_pos hc (mul_pos hb (by linarith))

/-- With an interior best response, welfare under tags is `m θB + χ (α d - d² / (2 g))`, `d = θB - θH`. -/
theorem tagWelfare_interior {χ α nB b c θH θB : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hlt : b * (θB - θH) < c) :
    tagWelfare χ α nB b c θH θB
      = mNet χ α nB * θB + χ * (α * (θB - θH) - (θB - θH) ^ 2 / (2 * gOf α b c)) := by
  have hz : zStar b c θH θB = b * (θB - θH) / c := by
    unfold zStar
    exact min_eq_right ((div_le_one hc).mpr hlt.le)
  have h2 : (0 : ℝ) < 2 * α + b := by linarith
  unfold tagWelfare welfare mNet gOf
  rw [hz]
  field_simp
  ring

theorem effA_pos {χ α nB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB) : 0 < effA χ α nB := by
  unfold effA
  split_ifs
  · exact hα
  · exact div_pos (mul_pos (sub_pos.mpr hχ1) hnB) hχ0

theorem tagValue_nonneg {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ tagValue χ α nB b c :=
  mul_nonneg hχ0.le (phi_nonneg (gOf_pos hα hb hc))

/-- **Upper bound of part (ii).** No label policy gives welfare above `max 0 m + V_C`. -/
theorem tagWelfare_le {χ α nB b c θH θB : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1) :
    tagWelfare χ α nB b c θH θB ≤ max 0 (mNet χ α nB) + tagValue χ α nB b c := by
  have hg := gOf_pos hα hb hc
  have hV := tagValue_nonneg (nB := nB) hχ0 hα hb hc
  have hθB0 : 0 ≤ θB := le_trans h0 h1
  have hmθ : mNet χ α nB * θB ≤ max 0 (mNet χ α nB) := by
    rcases le_total 0 (mNet χ α nB) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  rcases lt_or_ge (b * (θB - θH)) c with hlt | hge
  · rw [tagWelfare_interior hα hb hc hlt]
    have hd1 : θB - θH ≤ 1 := by linarith
    unfold tagValue effA
    split_ifs with hm
    · have := mul_le_mul_of_nonneg_left (quad_le_phi (a := α) hg hd1) hχ0.le
      linarith
    · have hm' : mNet χ α nB < 0 := not_le.mp hm
      rw [max_eq_left hm'.le, zero_add]
      have hq := mul_le_mul_of_nonneg_left (quad_le_phi (a := sBen χ nB / χ) hg hd1) hχ0.le
      have hstep : mNet χ α nB * θB + χ * (α * (θB - θH) - (θB - θH) ^ 2 / (2 * gOf α b c))
          ≤ χ * (sBen χ nB / χ * (θB - θH) - (θB - θH) ^ 2 / (2 * gOf α b c)) := by
        have e : χ * (sBen χ nB / χ * (θB - θH) - (θB - θH) ^ 2 / (2 * gOf α b c))
            - (mNet χ α nB * θB + χ * (α * (θB - θH) - (θB - θH) ^ 2 / (2 * gOf α b c)))
            = -(mNet χ α nB) * θH := by
          unfold mNet sBen
          field_simp
          ring
        have : 0 ≤ -(mNet χ α nB) * θH := mul_nonneg (by linarith) h0
        linarith
      linarith
  · have hz : zStar b c θH θB = 1 := by
      unfold zStar
      exact min_eq_left ((one_le_div hc).mpr hge)
    have hw : tagWelfare χ α nB b c θH θB = mNet χ α nB * θB - χ * c / 2 := by
      unfold tagWelfare welfare mNet
      rw [hz]
      ring
    rw [hw]
    have : 0 ≤ χ * c / 2 := by positivity
    linarith

theorem optPolicy_feasible {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    0 ≤ (optPolicy χ α nB b c).1 ∧ (optPolicy χ α nB b c).1 ≤ (optPolicy χ α nB b c).2 ∧
      (optPolicy χ α nB b c).2 ≤ 1 := by
  have hg := gOf_pos hα hb hc
  unfold optPolicy
  split_ifs
  · refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_, le_refl 1⟩
    have : 0 ≤ min 1 (α * gOf α b c) := le_min zero_le_one (mul_pos hα hg).le
    show 1 - min 1 (α * gOf α b c) ≤ 1
    linarith
  · have hpos : 0 ≤ sBen χ nB / χ * gOf α b c :=
      mul_nonneg (div_nonneg (mul_pos (sub_pos.mpr hχ1) hnB).le hχ0.le) hg.le
    exact ⟨le_refl 0, le_min zero_le_one hpos, min_le_left _ _⟩

/-- At the optimal policy the label gap is `min 1 (a g)` with `a = effA`, and `b` times it is below `c`. -/
theorem optPolicy_gap {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    (optPolicy χ α nB b c).2 - (optPolicy χ α nB b c).1 = min 1 (effA χ α nB * gOf α b c) ∧
      b * min 1 (effA χ α nB * gOf α b c) < c := by
  have hg := gOf_pos hα hb hc
  have h2 : (0 : ℝ) < 2 * α + b := by linarith
  have hαg : b * (α * gOf α b c) < c := by
    have e : b * (α * gOf α b c) = c * (α / (2 * α + b)) := by
      unfold gOf
      field_simp
    rw [e]
    have : α / (2 * α + b) < 1 := (div_lt_one h2).mpr (by linarith)
    nlinarith
  unfold optPolicy effA
  split_ifs with hm
  · refine ⟨by ring, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (α * gOf α b c)) hb.le
    linarith
  · have hm' : mNet χ α nB < 0 := not_le.mp hm
    refine ⟨by ring, ?_⟩
    have hsα : sBen χ nB / χ < α := by
      rw [div_lt_iff₀ hχ0]
      unfold mNet sBen at *
      linarith
    have h3 := mul_le_mul_of_nonneg_left (min_le_right 1 (sBen χ nB / χ * gOf α b c)) hb.le
    have h4 : b * (sBen χ nB / χ * gOf α b c) ≤ b * (α * gOf α b c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsα.le hg.le) hb.le
    linarith

/-- The optimal policy attains `max 0 m + V_C`. -/
theorem tagWelfare_optPolicy {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    tagWelfare χ α nB b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2
      = max 0 (mNet χ α nB) + tagValue χ α nB b c := by
  obtain ⟨hgap, hlt⟩ := optPolicy_gap (nB := nB) hχ0 hα hb hc
  have hlt' : b * ((optPolicy χ α nB b c).2 - (optPolicy χ α nB b c).1) < c := by rw [hgap]; exact hlt
  rw [tagWelfare_interior hα hb hc hlt', hgap]
  unfold tagValue phi
  by_cases hm : 0 ≤ mNet χ α nB
  · have h2 : (optPolicy χ α nB b c).2 = 1 := by rw [optPolicy_of_nonneg hm]
    have ha : effA χ α nB = α := effA_of_nonneg hm
    rw [h2, ha, max_eq_right hm]
    ring
  · have hm' : mNet χ α nB < 0 := not_le.mp hm
    have h2 : (optPolicy χ α nB b c).2 = min 1 (sBen χ nB / χ * gOf α b c) := by
      rw [optPolicy_of_neg hm']
    have ha : effA χ α nB = sBen χ nB / χ := effA_of_neg hm'
    rw [h2, ha, max_eq_left hm'.le]
    unfold mNet sBen
    field_simp
    ring

/-- **Part (ii), optimal policy and tag value.** Over all label policies with `0 ≤ θH ≤ θB ≤ 1`, with `H` traders
best-responding, the largest welfare under class tags is `max 0 m + V_C`; it is attained at `optPolicy`. -/
theorem tag_welfare_isGreatest {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    IsGreatest {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = tagWelfare χ α nB b c θH θB}
      (max 0 (mNet χ α nB) + tagValue χ α nB b c) := by
  constructor
  · obtain ⟨h0, h1, h2⟩ := optPolicy_feasible hχ0 hχ1 hα hnB hb hc
    exact ⟨_, _, h0, h1, h2, (tagWelfare_optPolicy hχ0 hα hb hc).symm⟩
  · rintro x ⟨θH, θB, h0, h1, h2, rfl⟩
    exact tagWelfare_le hχ0 hα hb hc h0 h1 h2

/-! ### The closed forms of part (ii) -/

theorem tagValue_mnonneg_inner {χ α nB b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : α * gOf α b c ≤ 1) :
    tagValue χ α nB b c = χ * α ^ 2 * gOf α b c / 2 := by
  unfold tagValue
  rw [effA_of_nonneg hm, phi_inner (gOf_pos hα hb hc) h]
  ring

theorem tagValue_mnonneg_outer {χ α nB b c : ℝ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : 1 ≤ α * gOf α b c) :
    tagValue χ α nB b c = χ * α - χ / (2 * gOf α b c) := by
  have := gOf_pos hα hb hc
  unfold tagValue
  rw [effA_of_nonneg hm, phi_outer h]
  ring

theorem tagValue_mneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : sBen χ nB * gOf α b c ≤ χ) :
    tagValue χ α nB b c = sBen χ nB ^ 2 * gOf α b c / (2 * χ) := by
  have h' : sBen χ nB / χ * gOf α b c ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hχ0]
    exact h
  unfold tagValue
  rw [effA_of_neg hm, phi_inner (gOf_pos hα hb hc) h']
  field_simp

theorem tagValue_mneg_outer {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : χ ≤ sBen χ nB * gOf α b c) :
    tagValue χ α nB b c = sBen χ nB - χ / (2 * gOf α b c) := by
  have hg := gOf_pos hα hb hc
  have h' : 1 ≤ sBen χ nB / χ * gOf α b c := by
    rw [div_mul_eq_mul_div, one_le_div hχ0]
    exact h
  unfold tagValue
  rw [effA_of_neg hm, phi_outer h']
  field_simp

/-! ### The hiding share at the optimal policy -/

/-- The hiding share at the optimal policy is `b min 1 (a g) / c`. -/
theorem hiding_share_eq {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2
      = b * min 1 (effA χ α nB * gOf α b c) / c := by
  obtain ⟨hgap, hlt⟩ := optPolicy_gap (nB := nB) hχ0 hα hb hc
  unfold zStar
  rw [hgap]
  exact min_eq_right ((div_le_one hc).mpr hlt.le)

theorem opt_hiding_share_pos {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    0 < zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 := by
  rw [hiding_share_eq hχ0 hα hb hc]
  have : 0 < min 1 (effA χ α nB * gOf α b c) :=
    lt_min one_pos (mul_pos (effA_pos hχ0 hχ1 hα hnB) (gOf_pos hα hb hc))
  positivity

theorem opt_hiding_share_lt_one {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 < 1 := by
  rw [hiding_share_eq hχ0 hα hb hc]
  exact (div_lt_one hc).mpr (optPolicy_gap (nB := nB) hχ0 hα hb hc).2

/-- At an interior optimum with `m ≥ 0` the hiding share is `α / (2 α + b)`, whatever the routing cost. -/
theorem hiding_share_mnonneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ mNet χ α nB) (h : α * gOf α b c ≤ 1) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 = α / (2 * α + b) := by
  have h2 : (0 : ℝ) < 2 * α + b := by linarith
  rw [hiding_share_eq hχ0 hα hb hc]
  rw [effA_of_nonneg hm, min_eq_right h]
  unfold gOf
  field_simp

/-- At an interior optimum with `m < 0` the hiding share is `s_B / (χ (2 α + b))`. -/
theorem hiding_share_mneg_inner {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hm : mNet χ α nB < 0) (h : sBen χ nB * gOf α b c ≤ χ) :
    zStar b c (optPolicy χ α nB b c).1 (optPolicy χ α nB b c).2 = sBen χ nB / (χ * (2 * α + b)) := by
  have h2 : (0 : ℝ) < 2 * α + b := by linarith
  have h' : sBen χ nB / χ * gOf α b c ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hχ0]
    exact h
  rw [hiding_share_eq hχ0 hα hb hc]
  rw [effA_of_neg hm, min_eq_right h']
  unfold gOf
  field_simp

/-! ### Part (iii): the value of tags as a function of the routing cost -/

theorem chi_effA_eq_audit {χ α nB : ℝ} (hχ0 : 0 < χ) : χ * effA χ α nB = auditValue χ α nB := by
  unfold effA auditValue
  split_ifs with hm
  · rw [max_eq_right hm]
    unfold mNet sBen
    ring
  · rw [max_eq_left (not_le.mp hm).le]
    field_simp
    ring

/-- `V_C < V_A` for every finite routing cost. -/
theorem tagValue_lt_audit {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : tagValue χ α nB b c < auditValue χ α nB := by
  rw [← chi_effA_eq_audit hχ0]
  exact mul_lt_mul_of_pos_left (phi_lt (effA_pos hχ0 hχ1 hα hnB) (gOf_pos hα hb hc)) hχ0

/-- `V_C > 0` for every routing cost. -/
theorem tagValue_pos {χ α nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : 0 < tagValue χ α nB b c :=
  mul_pos hχ0 (phi_pos (effA_pos hχ0 hχ1 hα hnB) (gOf_pos hα hb hc))

/-- **Every optimal policy has an interior hiding share.** Any feasible label policy that attains the largest welfare
under class tags, not only `optPolicy`, induces a hiding share strictly in `(0, 1)`: with no hiding the tags add
nothing, and with full hiding they only burn the routing cost. -/
theorem hiding_share_interior_of_optimal {χ α nB b c θH θB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α)
    (hnB : 0 < nB) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1)
    (hopt : tagWelfare χ α nB b c θH θB = max 0 (mNet χ α nB) + tagValue χ α nB b c) :
    0 < zStar b c θH θB ∧ zStar b c θH θB < 1 := by
  have hV := tagValue_pos hχ0 hχ1 hα hnB hb hc
  have hθB0 : 0 ≤ θB := h0.trans h1
  have hm : mNet χ α nB * θB ≤ max 0 (mNet χ α nB) := by
    rcases le_total 0 (mNet χ α nB) with hm | hm
    · rw [max_eq_right hm]
      have := mul_le_mul_of_nonneg_left h2 hm
      linarith
    · rw [max_eq_left hm]
      nlinarith [mul_nonneg (neg_nonneg.mpr hm) hθB0]
  have hd : 0 ≤ b * (θB - θH) / c := div_nonneg (mul_nonneg hb.le (by linarith)) hc.le
  constructor
  · by_contra hz
    have hz0 : zStar b c θH θB = 0 := le_antisymm (not_lt.mp hz) (le_min zero_le_one hd)
    have hθ : θB = θH := by
      have hmin : min 1 (b * (θB - θH) / c) = 0 := hz0
      rcases min_choice 1 (b * (θB - θH) / c) with h | h
      · rw [h] at hmin
        exact absurd hmin one_ne_zero
      · rw [h] at hmin
        have h3 : b * (θB - θH) = 0 := by
          rcases div_eq_zero_iff.mp hmin with h' | h'
          · exact h'
          · exact absurd h' hc.ne'
        have h4 : θB - θH = 0 := by
          rcases mul_eq_zero.mp h3 with h' | h'
          · exact absurd h' hb.ne'
          · exact h'
        linarith
    have hw : tagWelfare χ α nB b c θH θB = mNet χ α nB * θB := by
      unfold tagWelfare welfare
      rw [hz0, hθ]
      unfold mNet
      ring
    linarith
  · by_contra hz
    have hz1 : zStar b c θH θB = 1 := le_antisymm (min_le_left _ _) (not_lt.mp hz)
    have hw : tagWelfare χ α nB b c θH θB = mNet χ α nB * θB - χ * c / 2 := by
      unfold tagWelfare welfare
      rw [hz1]
      unfold mNet
      ring
    have hpos : 0 < χ * c / 2 := by positivity
    linarith

/-- `V_C` is continuous in the routing cost. -/
theorem tagValue_continuousOn {χ α nB b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ContinuousOn (fun c => tagValue χ α nB b c) (Ioi 0) := by
  have hK : (0 : ℝ) < b * (2 * α + b) := mul_pos hb (by linarith)
  have hg : ContinuousOn (fun c : ℝ => gOf α b c) (Ioi 0) :=
    (continuous_id.div_const (b * (2 * α + b))).continuousOn
  have hmaps : MapsTo (fun c : ℝ => gOf α b c) (Ioi 0) (Ioi 0) := fun c hc => div_pos (mem_Ioi.mp hc) hK
  exact continuousOn_const.mul ((phi_continuousOn (effA χ α nB)).comp hg hmaps)

/-- `V_C` is strictly increasing in the routing cost. -/
theorem tagValue_strictMonoOn {χ α nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) : StrictMonoOn (fun c => tagValue χ α nB b c) (Ioi 0) := by
  intro c1 hc1 c2 hc2 h
  have hK : (0 : ℝ) < b * (2 * α + b) := mul_pos hb (by linarith)
  have hg : gOf α b c1 < gOf α b c2 := div_lt_div_of_pos_right h hK
  exact mul_lt_mul_of_pos_left
    (phi_strictMonoOn (effA_pos hχ0 hχ1 hα hnB) (gOf_pos hα hb (mem_Ioi.mp hc1)) (gOf_pos hα hb (mem_Ioi.mp hc2)) hg)
    hχ0

/-- `V_C → 0` as the routing cost tends to zero. -/
theorem tagValue_tendsto_zero {χ α nB b : ℝ} (hχ0 : 0 < χ) (hα : 0 < α) (hb : 0 < b) :
    Tendsto (fun c => tagValue χ α nB b c) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun c : ℝ => χ * (effA χ α nB ^ 2 * gOf α b c / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun c : ℝ => χ * (effA χ α nB ^ 2 * (c / (b * (2 * α + b))) / 2) := by fun_prop
    have h0 : Tendsto (fun c : ℝ => χ * (effA χ α nB ^ 2 * (c / (b * (2 * α + b))) / 2)) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc using tagValue_nonneg hχ0 hα hb (mem_Ioi.mp hc)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact mul_le_mul_of_nonneg_left (phi_le_inner (gOf_pos hα hb (mem_Ioi.mp hc))) hχ0.le

/-- `V_C → V_A` as the routing cost tends to infinity. -/
theorem tagValue_tendsto_audit {χ α nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) : Tendsto (fun c => tagValue χ α nB b c) atTop (𝓝 (auditValue χ α nB)) := by
  have hK : (0 : ℝ) < b * (2 * α + b) := mul_pos hb (by linarith)
  have hg : Tendsto (fun c : ℝ => gOf α b c) atTop atTop := tendsto_id.atTop_div_const hK
  have h := ((phi_tendsto_top (effA_pos hχ0 hχ1 hα hnB)).comp hg).const_mul χ
  rw [chi_effA_eq_audit hχ0] at h
  exact h

/-- **Record choice.** Net of fixed costs `F_C ≤ F_A`, the audit trail gives strictly more welfare than class tags
exactly when `F_A - F_C < V_A - V_C`. -/
theorem audit_dominates_iff (χ α nB b c FA FC : ℝ) :
    max 0 (mNet χ α nB) + tagValue χ α nB b c - FC < max 0 (mNet χ α nB) + auditValue χ α nB - FA ↔
      FA - FC < auditValue χ α nB - tagValue χ α nB b c := by
  constructor <;> intro h <;> linarith

/-- At zero incremental cost the audit trail strictly dominates for every finite routing cost. -/
theorem audit_dominates_zero_cost {χ α nB b c F : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    max 0 (mNet χ α nB) + tagValue χ α nB b c - F < max 0 (mNet χ α nB) + auditValue χ α nB - F := by
  have := tagValue_lt_audit hχ0 hχ1 hα hnB hb hc
  linarith

/-- If the incremental cost is at least `V_A`, the audit trail never strictly dominates. -/
theorem audit_never_dominates {χ α nB b c FA FC : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (hF : auditValue χ α nB ≤ FA - FC) :
    ¬ (FA - FC < auditValue χ α nB - tagValue χ α nB b c) := by
  have := tagValue_pos hχ0 hχ1 hα hnB hb hc
  intro h
  linarith

/-- **The cutoff.** For an incremental cost `0 < Δ < V_A` there is exactly one routing cost `c > 0` at which the two
records give the same welfare, `V_A - V_C(c) = Δ`. -/
theorem cutoff_existsUnique {χ α nB b Δ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hα : 0 < α) (hnB : 0 < nB)
    (hb : 0 < b) (hΔ0 : 0 < Δ) (hΔ1 : Δ < auditValue χ α nB) :
    ∃! c : ℝ, 0 < c ∧ auditValue χ α nB - tagValue χ α nB b c = Δ := by
  set v := auditValue χ α nB - Δ with hv
  have hv0 : 0 < v := by linarith
  have hvA : v < auditValue χ α nB := by linarith
  have h0 := tagValue_tendsto_zero (nB := nB) hχ0 hα hb
  have htop := tagValue_tendsto_audit hχ0 hχ1 hα hnB hb
  obtain ⟨c1, hc1lt, hc1pos⟩ :=
    ((h0.eventually (eventually_lt_nhds hv0)).and self_mem_nhdsWithin).exists
  obtain ⟨c2, hc2gt, hc2⟩ :=
    ((htop.eventually (eventually_gt_nhds hvA)).and (eventually_gt_atTop c1)).exists
  have hc1pos' : 0 < c1 := mem_Ioi.mp hc1pos
  have hcont : ContinuousOn (fun c => tagValue χ α nB b c) (Icc c1 c2) :=
    (tagValue_continuousOn hα hb).mono (fun c hc => mem_Ioi.mpr (lt_of_lt_of_le hc1pos' hc.1))
  obtain ⟨c, hcmem, hceq⟩ := intermediate_value_Icc hc2.le hcont ⟨hc1lt.le, hc2gt.le⟩
  have hcpos : 0 < c := lt_of_lt_of_le hc1pos' hcmem.1
  have hceq' : tagValue χ α nB b c = v := hceq
  refine ⟨c, ⟨hcpos, by rw [hceq']; simp [hv]⟩, ?_⟩
  rintro c' ⟨hc'pos, hc'eq⟩
  have hc'v : tagValue χ α nB b c' = v := by rw [hv]; linarith
  exact (tagValue_strictMonoOn hχ0 hχ1 hα hnB hb).injOn (mem_Ioi.mpr hc'pos) (mem_Ioi.mpr hcpos)
    (by show tagValue χ α nB b c' = tagValue χ α nB b c; rw [hc'v, hceq'])

/-- The hypotheses are satisfiable, in both cases: with `χ = 1/2`, `α = 1`, `b = 1`, `c = 1`, the net value is
positive for `n_B = 2` and negative for `n_B = 1/2`, and in both the value of tags is positive and below `V_A`. -/
theorem relabel_example :
    (0 ≤ mNet (1 / 2) 1 2 ∧ 0 < tagValue (1 / 2) 1 2 1 1 ∧ tagValue (1 / 2) 1 2 1 1 < auditValue (1 / 2) 1 2) ∧
    (mNet (1 / 2) 1 (1 / 2) < 0 ∧ 0 < tagValue (1 / 2) 1 (1 / 2) 1 1
      ∧ tagValue (1 / 2) 1 (1 / 2) 1 1 < auditValue (1 / 2) 1 (1 / 2)) := by
  refine ⟨⟨by unfold mNet; norm_num, ?_, ?_⟩, ⟨by unfold mNet; norm_num, ?_, ?_⟩⟩
  · exact tagValue_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos one_pos
  · exact tagValue_lt_audit (by norm_num) (by norm_num) one_pos (by norm_num) one_pos one_pos
  · exact tagValue_pos (by norm_num) (by norm_num) one_pos (by norm_num) one_pos one_pos
  · exact tagValue_lt_audit (by norm_num) (by norm_num) one_pos (by norm_num) one_pos one_pos

end Paper1Revision60
