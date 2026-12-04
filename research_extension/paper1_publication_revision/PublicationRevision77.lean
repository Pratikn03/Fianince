import Mathlib.Tactic

/-!
# Paper 1, revision 77: audits with fines, and repeated surveillance (Technical Appendix, Section `app:enforcement`)

Two extensions of the strategic results of Main Section 7.

**Audits and fines (Proposition `prop:auditfine`).** In the disclosure game of Supplement Proposition `n:relabel` a
harmful trader routes a share `z ∈ [0, 1]` of its activity through the benign label. With label gap `d`, private
gain `b` per retained unit, routing cost `c z² / 2` and an expected fine `π` per routed unit (audit probability times
fine), its payoff from routing is `(b d - π) z - c z² / 2` up to a constant. Write `m = b d - π`.

* `audit_route_optimal`: the share `min 1 (max 0 (m / c))` maximizes `m z - c z² / 2` over `[0, 1]`.
* `audit_truthful_iff`: that share is zero exactly when `m ≤ 0`, that is, when `π ≥ b d`.
* `audit_truthful_strict`: when `m ≤ 0`, every positive share is strictly worse than none.
* `audit_welfare_le`, `audit_welfare_eq_iff`: welfare under class tags is at most the audit-trail value `sB`, with
  equality exactly at the policy `(θH, θB) = (0, 1)` with no routing.
* `audit_full_value_iff`: some policy attains the audit-trail value against the traders' best response if and only
  if the expected fine is at least the private gain, `b ≤ π`.
* `audit_beyond_gap`, `audit_beyond_gap_le`: welfare per harmful unit at a gap `π / b + e` beyond the deterred gap,
  and its bound by the deterred part plus the no-audit value at gap `e`.

**Repeated surveillance (Proposition `prop:repeated`).** The supervisor monitors in normal periods. After a normal
period without a rejection it applies for a number of periods a restriction that costs the group `B` per period,
then returns to normal. `δ` is the discount factor, `a` the discounted length of the restriction
(`a = ∑ t < T, δ ^ t`), `P` the probability of a rejection when the group separates, `L` the group's cost of an
inquiry, `Vn` and `Vp` the group's values at the start of a normal period and of a restriction.

* `stake_rearrange`: in a normal period the group faces the one-period problem with the inquiry cost `L` replaced by
  `L - δ (Vn - Vp)`.
* `punish_value`: the value of a restriction of `T` periods followed by a return to normal.
* `continuation_gap`: under any stationary behaviour with rejection probability `P` and one-period loss `l`,
  `(Vn - Vp) (1 + a δ (1 - P)) = a (B - l)`.
* `separation_threshold`: when the group separates in every normal period, `L ≤ δ (Vn - Vp)` if and only if
  `L ≤ δ a (B - L)`. The rejection probability `P` cancels.
* `grim_threshold`: for a permanent restriction (`a = 1 / (1 - δ)`) the condition is `L ≤ δ B`.
* `finite_threshold`: for `T` periods it is `L (1 - δ) ≤ δ (1 - δ ^ T) (B - L)`.
* `separate_of_nonpos_stake`: with a stake that is zero or negative and a detection probability that does not fall
  with the distance, the full distance is a best response.
* `crowd_of_pos_stake`: with a positive stake and a detection probability with a positive slope at the full
  distance, a slightly smaller distance is strictly better.
* `supervisor_value_pos_iff`: the supervisor's value of the rule is positive if and only if its normal-period payoff
  exceeds the expected discounted cost of restrictions triggered by error.
* `myopic_stake_bound`, `stake_stays_high`: if per-period losses are at most `M`, the continuation term is at most
  `δ M / (1 - δ)` in absolute value, so for a small discount factor the stakes of the static game stay high.

On paper only: the one-shot deviation principle that turns these one-period comparisons into optimality of a policy,
the closed form of the tag value below the threshold, the properties of the Gaussian test used for the slope
condition, the appeal to the static crowding result under high stakes, and every number of the section.
-/

namespace Paper1Revision77

open Finset

/-! ### Audits and fines -/

theorem audit_route_optimal (m c z : ℝ) (hc : 0 < c) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    m * z - c * z ^ 2 / 2 ≤ m * min 1 (max 0 (m / c)) - c * (min 1 (max 0 (m / c))) ^ 2 / 2 := by
  rcases le_total m 0 with hm | hm
  · have h0 : max 0 (m / c) = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hm hc.le)
    rw [h0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [mul_nonneg hz0 hc.le, mul_nonneg (mul_nonneg hz0 hz0) hc.le, mul_nonneg hz0 (neg_nonneg.mpr hm)]
  · have h2 : max 0 (m / c) = m / c := max_eq_right (div_nonneg hm hc.le)
    rcases le_total c m with hcm | hcm
    · have h1 : 1 ≤ m / c := by rw [le_div_iff₀ hc]; linarith
      rw [h2, min_eq_left h1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hcm), mul_nonneg (sub_nonneg.mpr hz1) hc.le,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz1)) hc.le]
    · have h1 : m / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
      rw [h2, min_eq_right h1]
      have h3 : m * (m / c) - c * (m / c) ^ 2 / 2 = m ^ 2 / (2 * c) := by
        field_simp
        ring
      rw [h3, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * z - m)]

theorem audit_truthful_iff (m c : ℝ) (hc : 0 < c) : min 1 (max 0 (m / c)) = 0 ↔ m ≤ 0 := by
  constructor
  · intro h
    by_contra hm
    have hm' : 0 < m := not_le.mp hm
    have hpos : 0 < m / c := div_pos hm' hc
    have h2 : max 0 (m / c) = m / c := max_eq_right hpos.le
    rw [h2] at h
    have h3 : 0 < min 1 (m / c) := lt_min one_pos hpos
    linarith
  · intro hm
    have h0 : max 0 (m / c) = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hm hc.le)
    rw [h0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem audit_truthful_strict (m c z : ℝ) (hc : 0 < c) (hm : m ≤ 0) (hz : 0 < z) :
    m * z - c * z ^ 2 / 2 < m * 0 - c * (0 : ℝ) ^ 2 / 2 := by
  have h1 : 0 < c * z ^ 2 := by positivity
  nlinarith [mul_nonneg hz.le (neg_nonneg.mpr hm)]

theorem audit_welfare_le (χ nH sB c θH θB z : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c)
    (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1) (hz0 : 0 ≤ z) :
    χ * nH * (θH + z * (θB - θH)) + sB * θB - χ * c * z ^ 2 / 2 ≤ sB := by
  have hA : 0 ≤ θH + z * (θB - θH) := add_nonneg h0 (mul_nonneg hz0 (sub_nonneg.mpr h1))
  have hA' : χ * nH * (θH + z * (θB - θH)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hχ.le hn.le) hA
  have hC : 0 ≤ χ * c * z ^ 2 := by positivity
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h2)]

theorem audit_welfare_eq_iff (χ nH sB c θH θB z : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c)
    (h0 : 0 ≤ θH) (h1 : θH ≤ θB) (h2 : θB ≤ 1) (hz0 : 0 ≤ z) :
    χ * nH * (θH + z * (θB - θH)) + sB * θB - χ * c * z ^ 2 / 2 = sB ↔ θB = 1 ∧ θH = 0 ∧ z = 0 := by
  constructor
  · intro h
    have hA : 0 ≤ θH + z * (θB - θH) := add_nonneg h0 (mul_nonneg hz0 (sub_nonneg.mpr h1))
    have hχn : χ * nH < 0 := mul_neg_of_pos_of_neg hχ hn
    have hA' : χ * nH * (θH + z * (θB - θH)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hχn.le hA
    have hB : 0 ≤ sB * (1 - θB) := mul_nonneg hs.le (sub_nonneg.mpr h2)
    have hC : 0 ≤ χ * c * z ^ 2 := by positivity
    have eA : χ * nH * (θH + z * (θB - θH)) = 0 := by linarith
    have eB : sB * (1 - θB) = 0 := by linarith
    have eC : χ * c * z ^ 2 = 0 := by linarith
    have hz : z = 0 := by
      have hχc : χ * c ≠ 0 := (mul_pos hχ hc).ne'
      have hz2 : z ^ 2 = 0 := by
        rcases mul_eq_zero.mp eC with h' | h'
        · exact absurd h' hχc
        · exact h'
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hz2
    have hθB : θB = 1 := by
      rcases mul_eq_zero.mp eB with h' | h'
      · exact absurd h' hs.ne'
      · linarith
    have hθH : θH = 0 := by
      rcases mul_eq_zero.mp eA with h' | h'
      · exact absurd h' hχn.ne
      · rw [hz] at h'
        linarith
    exact ⟨hθB, hθH, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

theorem audit_full_value_iff (χ nH sB b π c : ℝ) (hχ : 0 < χ) (hn : nH < 0) (hs : 0 < sB) (hc : 0 < c) :
    (∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧
      χ * nH * (θH + min 1 (max 0 ((b * (θB - θH) - π) / c)) * (θB - θH)) + sB * θB
        - χ * c * (min 1 (max 0 ((b * (θB - θH) - π) / c))) ^ 2 / 2 = sB) ↔ b ≤ π := by
  constructor
  · rintro ⟨θH, θB, h0, h1, h2, h⟩
    have hz0 : 0 ≤ min 1 (max 0 ((b * (θB - θH) - π) / c)) := le_min zero_le_one (le_max_left _ _)
    obtain ⟨hB, hH, hz⟩ := (audit_welfare_eq_iff χ nH sB c θH θB _ hχ hn hs hc h0 h1 h2 hz0).mp h
    have hm := (audit_truthful_iff (b * (θB - θH) - π) c hc).mp hz
    rw [hB, hH] at hm
    linarith
  · intro hb
    refine ⟨0, 1, le_refl 0, zero_le_one, le_refl 1, ?_⟩
    have hz : min 1 (max 0 ((b * (1 - 0) - π) / c)) = 0 :=
      (audit_truthful_iff (b * (1 - 0) - π) c hc).mpr (by linarith)
    rw [hz]
    ring

theorem audit_beyond_gap (α b c π e : ℝ) (hb : 0 < b) (hc : 0 < c) :
    α * (π / b + e) * (1 - b * e / c) - c * (b * e / c) ^ 2 / 2
      = α * π / b + α * (1 - π / c) * e - e ^ 2 * (b * (2 * α + b)) / (2 * c) := by
  field_simp
  ring

theorem audit_beyond_gap_le (α b c π e : ℝ) (hα : 0 ≤ α) (hb : 0 < b) (hc : 0 < c) (hπ : 0 ≤ π) (he : 0 ≤ e) :
    α * (π / b + e) * (1 - b * e / c) - c * (b * e / c) ^ 2 / 2
      ≤ α * π / b + (α * e - e ^ 2 * (b * (2 * α + b)) / (2 * c)) := by
  rw [audit_beyond_gap α b c π e hb hc]
  have h : 0 ≤ α * (π / c) * e := mul_nonneg (mul_nonneg hα (div_nonneg hπ hc.le)) he
  nlinarith

/-! ### Repeated surveillance -/

theorem stake_rearrange (L δ p k Vn Vp : ℝ) :
    -(L * p) - k + δ * (p * Vn + (1 - p) * Vp) = δ * Vp - ((L - δ * (Vn - Vp)) * p + k) := by
  ring

theorem punish_value (δ B Vn : ℝ) (T : ℕ) :
    (∑ t ∈ range T, δ ^ t * (-B)) + δ ^ T * Vn
      = -B * (∑ t ∈ range T, δ ^ t) + (1 - (1 - δ) * ∑ t ∈ range T, δ ^ t) * Vn := by
  have h : (1 - δ) * ∑ t ∈ range T, δ ^ t = 1 - δ ^ T := mul_neg_geom_sum δ T
  rw [h, ← Finset.sum_mul]
  ring

theorem continuation_gap (δ a B l P Vn Vp : ℝ)
    (hp : Vp = -B * a + (1 - (1 - δ) * a) * Vn) (hn : Vn = -l + δ * (P * Vn + (1 - P) * Vp)) :
    (Vn - Vp) * (1 + a * δ * (1 - P)) = a * (B - l) := by
  have h1 : Vn - Vp = B * a + (1 - δ) * a * Vn := by rw [hp]; ring
  have h2 : (1 - δ) * Vn = -l - δ * (1 - P) * (Vn - Vp) := by linear_combination hn
  linear_combination h1 + a * h2

theorem separation_threshold (δ a B L P Vn Vp : ℝ) (hδ0 : 0 < δ) (ha : 0 < a) (hP1 : P ≤ 1)
    (hp : Vp = -B * a + (1 - (1 - δ) * a) * Vn) (hn : Vn = -(L * P) + δ * (P * Vn + (1 - P) * Vp)) :
    L ≤ δ * (Vn - Vp) ↔ L ≤ δ * a * (B - L) := by
  have h1 : Vn - Vp = B * a + (1 - δ) * a * Vn := by rw [hp]; ring
  have h2 : (1 - δ) * Vn = -(L * P) - δ * (1 - P) * (Vn - Vp) := by linear_combination hn
  have h3 : (Vn - Vp) * (1 + a * δ * (1 - P)) = a * (B - L * P) := by linear_combination h1 + a * h2
  have hD : 0 < 1 + a * δ * (1 - P) := by
    have : 0 ≤ a * δ * (1 - P) := mul_nonneg (mul_pos ha hδ0).le (sub_nonneg.mpr hP1)
    linarith
  have h4 : δ * (Vn - Vp) * (1 + a * δ * (1 - P)) = δ * a * (B - L * P) := by linear_combination δ * h3
  constructor
  · intro h
    have h5 := mul_le_mul_of_nonneg_right h hD.le
    nlinarith
  · intro h
    have h5 : L * (1 + a * δ * (1 - P)) ≤ δ * (Vn - Vp) * (1 + a * δ * (1 - P)) := by nlinarith
    exact le_of_mul_le_mul_right h5 hD

theorem grim_threshold (δ B L : ℝ) (hδ1 : δ < 1) :
    L ≤ δ * (1 / (1 - δ)) * (B - L) ↔ L ≤ δ * B := by
  have h : 0 < 1 - δ := by linarith
  have e : δ * (1 / (1 - δ)) * (B - L) = δ * (B - L) / (1 - δ) := by
    field_simp
  rw [e, le_div_iff₀ h]
  constructor <;> intro h' <;> nlinarith

theorem finite_threshold (δ B L : ℝ) (T : ℕ) (hδ1 : δ < 1) :
    L ≤ δ * (∑ t ∈ range T, δ ^ t) * (B - L) ↔ L * (1 - δ) ≤ δ * (1 - δ ^ T) * (B - L) := by
  have h : 0 < 1 - δ := by linarith
  have hs : (1 - δ) * ∑ t ∈ range T, δ ^ t = 1 - δ ^ T := mul_neg_geom_sum δ T
  have e : δ * (1 - δ ^ T) * (B - L) = δ * (∑ t ∈ range T, δ ^ t) * (B - L) * (1 - δ) := by
    rw [← hs]
    ring
  rw [e]
  constructor
  · intro h'
    exact mul_le_mul_of_nonneg_right h' h.le
  · intro h'
    exact le_of_mul_le_mul_right h' h

theorem separate_of_nonpos_stake (Leff c δ0 δ : ℝ) (P : ℝ → ℝ) (hL : Leff ≤ 0) (hc : 0 ≤ c)
    (hmono : P δ ≤ P δ0) :
    Leff * P δ0 + c * (δ0 - δ0) ^ 2 ≤ Leff * P δ + c * (δ0 - δ) ^ 2 := by
  have h1 : 0 ≤ c * (δ0 - δ) ^ 2 := mul_nonneg hc (sq_nonneg _)
  have h2 : 0 ≤ (-Leff) * (P δ0 - P δ) := mul_nonneg (neg_nonneg.mpr hL) (sub_nonneg.mpr hmono)
  nlinarith

theorem crowd_of_pos_stake (Leff c δ0 m h : ℝ) (P : ℝ → ℝ) (hL : 0 < Leff)
    (hh0 : 0 < h) (hh : c * h < Leff * m) (hslope : m * h ≤ P δ0 - P (δ0 - h)) :
    Leff * P (δ0 - h) + c * (δ0 - (δ0 - h)) ^ 2 < Leff * P δ0 + c * (δ0 - δ0) ^ 2 := by
  have h1 : Leff * (m * h) ≤ Leff * (P δ0 - P (δ0 - h)) := mul_le_mul_of_nonneg_left hslope hL.le
  have h2 : c * h * h < Leff * m * h := mul_lt_mul_of_pos_right hh hh0
  nlinarith

theorem supervisor_value_pos_iff (δ a v K P Wn Wp : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) (hP1 : P ≤ 1)
    (hp : Wp = -K * a + (1 - (1 - δ) * a) * Wn) (hn : Wn = v + δ * (P * Wn + (1 - P) * Wp)) :
    0 < Wn ↔ δ * (1 - P) * K * a < v := by
  have h1 : Wn * ((1 - δ) * (1 + δ * (1 - P) * a)) = v - δ * (1 - P) * K * a := by
    rw [hp] at hn
    linear_combination hn
  have hD : 0 < (1 - δ) * (1 + δ * (1 - P) * a) := by
    have h0 : 0 ≤ δ * (1 - P) * a := mul_nonneg (mul_nonneg hδ0.le (sub_nonneg.mpr hP1)) ha.le
    have h2 : 0 < 1 - δ := by linarith
    exact mul_pos h2 (by linarith)
  constructor
  · intro h
    have := mul_pos h hD
    linarith
  · intro h
    have h3 : 0 < Wn * ((1 - δ) * (1 + δ * (1 - P) * a)) := by linarith
    exact (pos_iff_pos_of_mul_pos h3).mpr hD

theorem myopic_stake_bound (δ M Vn Vp : ℝ) (hδ0 : 0 ≤ δ)
    (hn : -(M / (1 - δ)) ≤ Vn ∧ Vn ≤ 0) (hp : -(M / (1 - δ)) ≤ Vp ∧ Vp ≤ 0) :
    |δ * (Vn - Vp)| ≤ δ * (M / (1 - δ)) := by
  rw [abs_le]
  constructor
  · have h : -(M / (1 - δ)) ≤ Vn - Vp := by linarith [hn.1, hp.2]
    nlinarith [mul_le_mul_of_nonneg_left h hδ0]
  · have h : Vn - Vp ≤ M / (1 - δ) := by linarith [hn.2, hp.1]
    nlinarith [mul_le_mul_of_nonneg_left h hδ0]

theorem stake_stays_high (L δΔ bound α k : ℝ) (hα : α < 1) (hΔ : |δΔ| ≤ bound)
    (hhigh : k < (L - bound) * (1 - α)) : k < (L - δΔ) * (1 - α) := by
  have h1 : δΔ ≤ bound := (abs_le.mp hΔ).2
  have h2 : 0 < 1 - α := by linarith
  have h3 : (L - bound) * (1 - α) ≤ (L - δΔ) * (1 - α) :=
    mul_le_mul_of_nonneg_right (by linarith) h2.le
  linarith

end Paper1Revision77
