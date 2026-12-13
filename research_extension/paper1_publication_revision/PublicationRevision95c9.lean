import Mathlib

/-!
# Paper 1, revision 95c, part 9: Proposition T19.1 (`prop:auditfine`)

Audits and fines in the relabeling game. The traders' best response, the value of class tags as the supremum of the
welfare gain over all policies, the closed forms and the optimal policies of part (iii) in both cases of the sign of
`n̄`, the threshold of part (ii) and the bounds and limits of part (iv). Revision 77 has part (i), the equality case
of the welfare bound and the algebra of the case `n̄ ≥ 0`; the rest was on paper.
-/

namespace Paper1Revision95C

open Filter Topology Set

/-- What a harmful trader earns from the routed share `z`: `b(θ_H + z d) - πz - cz²/2`. -/
noncomputable def routePay (b c π θH d z : ℝ) : ℝ := b*(θH+z*d)-π*z-c*z^2/2

/-- The printed routing rule `min{1, (b d - π)⁺/c}`. -/
noncomputable def route (b c π d : ℝ) : ℝ := min 1 (max 0 (b*d-π)/c)

/-- **Proposition T19.1(i).** For every `c > 0`, `route` is the unique best response in `[0,1]`, and not routing is the
unique best response exactly when `π ≥ b d`. -/
theorem appendix_T19_1_i (b c π θH d : ℝ) (hc : 0 < c) :
    (∀ z ∈ Icc (0:ℝ) 1, IsMaxOn (routePay b c π θH d) (Icc 0 1) z ↔ z = route b c π d) ∧
    route b c π d ∈ Icc (0:ℝ) 1 ∧
    ((∀ z ∈ Icc (0:ℝ) 1, IsMaxOn (routePay b c π θH d) (Icc 0 1) z ↔ z = 0) ↔ b*d ≤ π) := by
  set m := b*d-π with hm
  have hmem : route b c π d ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) hc.le), min_le_left _ _⟩
  -- the loss against the rule is at least `c(z - z*)²/2`
  have key (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      routePay b c π θH d z+c*(z-route b c π d)^2/2 ≤ routePay b c π θH d (route b c π d) := by
    have e : routePay b c π θH d (route b c π d)-routePay b c π θH d z-c*(z-route b c π d)^2/2 =
        (m-c*route b c π d)*(route b c π d-z) := by unfold routePay; rw [hm]; ring
    have h : 0 ≤ (m-c*route b c π d)*(route b c π d-z) := by
      unfold route
      rw [← hm]
      rcases le_total m 0 with h1 | h1
      · rw [max_eq_left h1, zero_div, min_eq_right zero_le_one]
        nlinarith [hz.1]
      · rw [max_eq_right h1]
        rcases le_total 1 (m/c) with h2 | h2
        · rw [min_eq_left h2]
          rw [le_div_iff₀ hc] at h2
          exact mul_nonneg (by linarith) (by linarith [hz.2])
        · rw [min_eq_right h2, mul_div_cancel₀ _ hc.ne', sub_self, zero_mul]
    linarith
  have hfirst (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : IsMaxOn (routePay b c π θH d) (Icc 0 1) z ↔ z = route b c π d := by
    constructor
    · intro h
      have h1 : routePay b c π θH d (route b c π d) ≤ routePay b c π θH d z := h hmem
      have h2 := key z hz
      have h3 : (z-route b c π d)^2 ≤ 0 := by
        by_contra hcon
        have := mul_pos hc (not_le.mp hcon)
        linarith
      have h4 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
      linarith
    · rintro rfl
      intro y hy
      show routePay b c π θH d y ≤ _
      have := key y hy
      have h5 : 0 ≤ c*(y-route b c π d)^2/2 := by positivity
      linarith
  have hzero : route b c π d = 0 ↔ b*d ≤ π := by
    unfold route
    constructor
    · intro h
      by_contra hcon
      have h1 : 0 < b*d-π := by linarith [not_le.mp hcon]
      have h2 : 0 < min 1 (max 0 (b*d-π)/c) := lt_min one_pos (div_pos (lt_max_of_lt_right h1) hc)
      linarith
    · intro h
      rw [max_eq_left (by linarith), zero_div, min_eq_right zero_le_one]
  refine ⟨hfirst, hmem, ?_⟩
  rw [← hzero]
  constructor
  · intro h
    exact (h _ hmem).mp ((hfirst _ hmem).mpr rfl)
  · intro h z hz
    rw [hfirst z hz, h]

/-- The parameters of the relabeling game: `χ ∈ (0,1)`, `n_H < 0 < n_B`, `b_H > 0`. -/
structure TagGame (χ nH nB b : ℝ) : Prop where
  χ0 : 0 < χ
  χ1 : χ < 1
  nH0 : nH < 0
  nB0 : 0 < nB
  b0 : 0 < b

/-- Welfare under retentions `θ_H`, `θ_B` when the harmful traders route by the rule. -/
noncomputable def tagWelfare (χ nH nB b c π : ℝ) (θ : ℝ × ℝ) : ℝ :=
  χ*nH*(θ.1+route b c π (θ.2-θ.1)*(θ.2-θ.1))+(1-χ)*nB*θ.2-χ*(c*route b c π (θ.2-θ.1)^2/2)

/-- The class-tag policies `0 ≤ θ_H ≤ θ_B ≤ 1`. -/
def TagPolicies : Set (ℝ × ℝ) := {θ | 0 ≤ θ.1 ∧ θ.1 ≤ θ.2 ∧ θ.2 ≤ 1}

/-- The welfare of the best uniform cut, `max{0, n̄}` with `n̄ = χn_H + (1-χ)n_B`. -/
noncomputable def cutValue (χ nH nB : ℝ) : ℝ := max 0 (χ*nH+(1-χ)*nB)

/-- `V_C(c, π)`: the welfare gain of the best class-tag policy over the uniform cut. -/
noncomputable def VC (χ nH nB b c π : ℝ) : ℝ := sSup (tagWelfare χ nH nB b c π '' TagPolicies)-cutValue χ nH nB

/-- `V_A = s_B - max{0, n̄}`, the value of an owner-linked audit trail. -/
noncomputable def VA (χ nH nB : ℝ) : ℝ := (1-χ)*nB-cutValue χ nH nB

/-- `g = c/{b(2α + b)}`, `α = -n_H`. -/
noncomputable def gPar (nH b c : ℝ) : ℝ := c/(b*(2*(-nH)+b))

/-- `e*` of part (iii) for `n̄ ≥ 0`. -/
noncomputable def eHigh (nH b c π : ℝ) : ℝ := min (1-π/b) (max 0 (-nH*gPar nH b c*(1-π/c)))

/-- `e*` of part (iii) for `n̄ < 0`. -/
noncomputable def eLow (χ nH nB b c π : ℝ) : ℝ :=
  min (1-π/b) (max 0 (gPar nH b c/χ*((1-χ)*nB-χ*(-nH)*π/c)))

/-- The printed value for `n̄ ≥ 0`. -/
noncomputable def vHigh (χ nH b c π : ℝ) : ℝ :=
  χ*(-nH*(π/b)+-nH*(1-π/c)*eHigh nH b c π-eHigh nH b c π^2/(2*gPar nH b c))

/-- The printed value for `n̄ < 0`. -/
noncomputable def vLow (χ nH nB b c π : ℝ) : ℝ :=
  (1-χ)*nB*(π/b)+((1-χ)*nB-χ*(-nH)*π/c)*eLow χ nH nB b c π-χ*eLow χ nH nB b c π^2/(2*gPar nH b c)

/-- A concave quadratic on `[0, m]` is largest at the projection of its vertex. -/
theorem quad_max {A g m e : ℝ} (hg : 0 < g) (hm : 0 ≤ m) (he : e ∈ Icc (0:ℝ) m) :
    A*e-e^2/(2*g) ≤ A*min m (max 0 (g*A))-(min m (max 0 (g*A)))^2/(2*g) := by
  set s := min m (max 0 (g*A)) with hs
  have e1 : A*s-s^2/(2*g)-(A*e-e^2/(2*g)) = ((g*A-s)*(s-e)*2+(s-e)^2)/(2*g) := by field_simp; ring
  have h : 0 ≤ (g*A-s)*(s-e) := by
    rcases le_total (g*A) 0 with h1 | h1
    · have : s = 0 := by rw [hs, max_eq_left h1, min_eq_right hm]
      rw [this]; nlinarith [he.1]
    · rw [max_eq_right h1] at hs
      rcases le_total m (g*A) with h2 | h2
      · rw [min_eq_left h2] at hs
        rw [hs]; exact mul_nonneg (by linarith) (by linarith [he.2])
      · rw [min_eq_right h2] at hs
        rw [hs, sub_self, zero_mul]
  have h2 : 0 ≤ ((g*A-s)*(s-e)*2+(s-e)^2)/(2*g) := div_nonneg (by nlinarith [sq_nonneg (s-e)]) (by positivity)
  linarith

section Game

variable {χ nH nB b c π : ℝ}

theorem route_low (hb : 0 < b) {d : ℝ} (h : d ≤ π/b) : route b c π d = 0 := by
  rw [le_div_iff₀ hb] at h
  unfold route
  rw [max_eq_left (by linarith), zero_div, min_eq_right zero_le_one]

theorem route_mid (hb : 0 < b) (hc : 0 < c) {e : ℝ} (h0 : 0 ≤ e) (h1 : b*e ≤ c) : route b c π (π/b+e) = b*e/c := by
  unfold route
  have e1 : b*(π/b+e)-π = b*e := by field_simp; ring
  rw [e1, max_eq_right (by positivity), min_eq_right ((div_le_one hc).mpr h1)]

theorem route_full (hb : 0 < b) (hc : 0 < c) {e : ℝ} (h1 : c ≤ b*e) : route b c π (π/b+e) = 1 := by
  unfold route
  have e1 : b*(π/b+e)-π = b*e := by field_simp; ring
  rw [e1, max_eq_right (by linarith), min_eq_left ((one_le_div hc).mpr h1)]

theorem gPar_pos (hG : TagGame χ nH nB b) (hc : 0 < c) : 0 < gPar nH b c := by
  have := hG.b0; have := hG.nH0
  unfold gPar
  have : 0 < 2*(-nH)+b := by linarith
  positivity

/-- `αg < c/b`: the routing constraint `z ≤ 1` is slack at the optimum. -/
theorem gPar_small (hG : TagGame χ nH nB b) (hc : 0 < c) : b*(-nH*gPar nH b c) < c := by
  have h1 := hG.b0; have h2 := hG.nH0
  unfold gPar
  have h3 : 0 < 2*(-nH)+b := by linarith
  rw [show b*(-nH*(c/(b*(2*(-nH)+b)))) = c*((-nH)/(2*(-nH)+b)) by field_simp]
  have h4 : (-nH)/(2*(-nH)+b) < 1 := (div_lt_one h3).mpr (by linarith)
  nlinarith

theorem d0_nonneg (hG : TagGame χ nH nB b) (hπ : 0 ≤ π) : 0 ≤ π/b := div_nonneg hπ hG.b0.le

theorem eHigh_mem (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) (hlt : π < b) :
    eHigh nH b c π ∈ Icc 0 (1-π/b) ∧ b*eHigh nH b c π < c := by
  have h1 : π/b < 1 := (div_lt_one hG.b0).mpr hlt
  have hg := gPar_pos hG hc
  have ha : 0 < -nH := by linarith [hG.nH0]
  refine ⟨⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  have h2 : eHigh nH b c π ≤ -nH*gPar nH b c := by
    refine (min_le_right _ _).trans (max_le (by positivity) ?_)
    exact mul_le_of_le_one_right (by positivity) (by linarith [div_nonneg hπ hc.le])
  exact (mul_le_mul_of_nonneg_left h2 hG.b0.le).trans_lt (gPar_small hG hc)

theorem eLow_mem (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) (hlt : π < b) (hn : χ*nH+(1-χ)*nB < 0) :
    eLow χ nH nB b c π ∈ Icc 0 (1-π/b) ∧ b*eLow χ nH nB b c π < c := by
  have h1 : π/b < 1 := (div_lt_one hG.b0).mpr hlt
  have hg := gPar_pos hG hc
  have hχ := hG.χ0
  have ha : 0 < -nH := by linarith [hG.nH0]
  refine ⟨⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  have h2 : eLow χ nH nB b c π ≤ -nH*gPar nH b c := by
    refine (min_le_right _ _).trans (max_le (by positivity) ?_)
    have h3 : 0 ≤ χ*(-nH)*π/c := by positivity
    have h4 : (1-χ)*nB-χ*(-nH)*π/c ≤ χ*(-nH) := by linarith
    calc gPar nH b c/χ*((1-χ)*nB-χ*(-nH)*π/c) ≤ gPar nH b c/χ*(χ*(-nH)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  exact (mul_le_mul_of_nonneg_left h2 hG.b0.le).trans_lt (gPar_small hG hc)

/-- Welfare at gap `π/b + e` when the routed share is `be/c`. -/
theorem welfare_mid (hG : TagGame χ nH nB b) (hc : 0 < c) {θH e : ℝ} (h0 : 0 ≤ e) (h1 : b*e ≤ c) :
    tagWelfare χ nH nB b c π (θH, θH+(π/b+e)) = (χ*nH+(1-χ)*nB)*θH+
      ((1-χ)*nB*(π/b)+((1-χ)*nB-χ*(-nH)*π/c)*e-χ*e^2/(2*gPar nH b c)) := by
  have hb := hG.b0
  have h3 : 2*(-nH)+b ≠ 0 := by linarith [hG.nH0]
  unfold tagWelfare
  simp only [add_sub_cancel_left]
  rw [route_mid hb hc h0 h1]
  unfold gPar
  field_simp
  ring

theorem welfare_low (hG : TagGame χ nH nB b) {θH d : ℝ} (h : d ≤ π/b) :
    tagWelfare χ nH nB b c π (θH, θH+d) = (χ*nH+(1-χ)*nB)*θH+(1-χ)*nB*d := by
  unfold tagWelfare
  simp only [add_sub_cancel_left]
  rw [route_low hG.b0 h]; ring

theorem welfare_full (hG : TagGame χ nH nB b) (hc : 0 < c) {θH e : ℝ} (h1 : c ≤ b*e) :
    tagWelfare χ nH nB b c π (θH, θH+(π/b+e)) =
      (χ*nH+(1-χ)*nB)*θH+((χ*nH+(1-χ)*nB)*(π/b+e)-χ*c/2) := by
  unfold tagWelfare
  simp only [add_sub_cancel_left]
  rw [route_full hG.b0 hc h1]; ring

theorem policy_gap {θ : ℝ × ℝ} (hθ : θ ∈ TagPolicies) : ∃ d, 0 ≤ d ∧ 0 ≤ θ.1 ∧ θ.1+d ≤ 1 ∧ θ = (θ.1, θ.1+d) :=
  ⟨θ.2-θ.1, by linarith [hθ.2.1], hθ.1, by linarith [hθ.2.2], by ext <;> simp⟩

/-- **Below the threshold, `n̄ ≥ 0`**: the policy `θ_B = 1`, gap `d₀ + e*` is optimal and its gain is the printed
value. -/
theorem high_greatest (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) (hlt : π < b) (hn : 0 ≤ χ*nH+(1-χ)*nB) :
    (1-(π/b+eHigh nH b c π), 1) ∈ TagPolicies ∧
    tagWelfare χ nH nB b c π (1-(π/b+eHigh nH b c π), 1) = cutValue χ nH nB+vHigh χ nH b c π ∧
    ∀ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ ≤ cutValue χ nH nB+vHigh χ nH b c π := by
  obtain ⟨⟨e0, e1⟩, e2⟩ := eHigh_mem hG hc hπ hlt
  have hd0 := d0_nonneg hG hπ
  have hχ := hG.χ0
  have hg := gPar_pos hG hc
  have ha : 0 < -nH := by linarith [hG.nH0]
  have hcut : cutValue χ nH nB = χ*nH+(1-χ)*nB := max_eq_right hn
  have hvm (e : ℝ) (he : e ∈ Icc (0:ℝ) (1-π/b)) : -nH*(1-π/c)*e-e^2/(2*gPar nH b c) ≤
      -nH*(1-π/c)*eHigh nH b c π-eHigh nH b c π^2/(2*gPar nH b c) := by
    have := quad_max (A := -nH*(1-π/c)) hg (by linarith [(div_lt_one hG.b0).mpr hlt]) he
    rwa [show gPar nH b c*(-nH*(1-π/c)) = -nH*gPar nH b c*(1-π/c) by ring] at this
  have h00 : 0 ≤ -nH*(1-π/c)*eHigh nH b c π-eHigh nH b c π^2/(2*gPar nH b c) := by
    have := hvm 0 ⟨le_rfl, by linarith⟩; simpa using this
  refine ⟨⟨by simp only; linarith, by simp only; linarith, le_rfl⟩, ?_, fun θ hθ => ?_⟩
  · have h := welfare_mid (π := π) hG hc (θH := 1-(π/b+eHigh nH b c π)) e0 e2.le
    rw [sub_add_cancel] at h
    rw [h, hcut]; unfold vHigh; ring
  · obtain ⟨d, hd, hH, h1, hθe⟩ := policy_gap hθ
    rw [hθe, hcut]
    have hbase : (χ*nH+(1-χ)*nB)*θ.1 ≤ (χ*nH+(1-χ)*nB)*(1-d) := mul_le_mul_of_nonneg_left (by linarith) hn
    rcases le_or_gt d (π/b) with h2 | h2
    · rw [welfare_low hG h2]
      have h3 : χ*(-nH)*d ≤ χ*(-nH)*(π/b) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 := mul_nonneg hχ.le h00
      unfold vHigh; nlinarith
    · obtain ⟨e, rfl⟩ : ∃ e, d = π/b+e := ⟨d-π/b, by ring⟩
      have he0 : 0 ≤ e := by linarith
      rcases le_total (b*e) c with h3 | h3
      · rw [welfare_mid hG hc he0 h3]
        have h4 := mul_le_mul_of_nonneg_left (hvm e ⟨he0, by linarith⟩) hχ.le
        have h5 : χ*(e^2/(2*gPar nH b c)) = χ*e^2/(2*gPar nH b c) := by ring
        have h6 : χ*(-nH*(1-π/c)*e) = χ*(-nH)*e-χ*(-nH)*π/c*e := by ring
        unfold vHigh; nlinarith
      · rw [welfare_full hG hc h3]
        have h4 := mul_nonneg hχ.le h00
        have h5 : 0 ≤ χ*(-nH)*(π/b) := by positivity
        have h6 : 0 < χ*c := by positivity
        unfold vHigh; nlinarith

/-- **Below the threshold, `n̄ < 0`**: the policy `θ_H = 0`, `θ_B = d₀ + e*` is optimal and its gain is the printed
value. -/
theorem low_greatest (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) (hlt : π < b) (hn : χ*nH+(1-χ)*nB < 0) :
    (0, π/b+eLow χ nH nB b c π) ∈ TagPolicies ∧
    tagWelfare χ nH nB b c π (0, π/b+eLow χ nH nB b c π) = cutValue χ nH nB+vLow χ nH nB b c π ∧
    ∀ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ ≤ cutValue χ nH nB+vLow χ nH nB b c π := by
  obtain ⟨⟨e0, e1⟩, e2⟩ := eLow_mem hG hc hπ hlt hn
  have hd0 := d0_nonneg hG hπ
  have hχ := hG.χ0
  have hg := gPar_pos hG hc
  have hs : 0 < (1-χ)*nB := mul_pos (by linarith [hG.χ1]) hG.nB0
  have hcut : cutValue χ nH nB = 0 := max_eq_left hn.le
  have hvm (e : ℝ) (he : e ∈ Icc (0:ℝ) (1-π/b)) : ((1-χ)*nB-χ*(-nH)*π/c)*e-χ*e^2/(2*gPar nH b c) ≤
      ((1-χ)*nB-χ*(-nH)*π/c)*eLow χ nH nB b c π-χ*eLow χ nH nB b c π^2/(2*gPar nH b c) := by
    have := quad_max (A := (1-χ)*nB-χ*(-nH)*π/c) (div_pos hg hχ) (by linarith [(div_lt_one hG.b0).mpr hlt]) he
    have e3 (y : ℝ) : y^2/(2*(gPar nH b c/χ)) = χ*y^2/(2*gPar nH b c) := by field_simp
    rw [e3, e3] at this
    exact this
  have h00 : 0 ≤ ((1-χ)*nB-χ*(-nH)*π/c)*eLow χ nH nB b c π-χ*eLow χ nH nB b c π^2/(2*gPar nH b c) := by
    have := hvm 0 ⟨le_rfl, by linarith⟩; simpa using this
  refine ⟨⟨le_rfl, by simp only; linarith, by simp only; linarith⟩, ?_, fun θ hθ => ?_⟩
  · have h := welfare_mid (π := π) hG hc (θH := 0) e0 e2.le
    rw [zero_add] at h
    rw [h, hcut]; unfold vLow; ring
  · obtain ⟨d, hd, hH, h1, hθe⟩ := policy_gap hθ
    rw [hθe, hcut]
    have hbase : (χ*nH+(1-χ)*nB)*θ.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn.le hH
    rcases le_or_gt d (π/b) with h2 | h2
    · rw [welfare_low hG h2]
      have h3 := mul_le_mul_of_nonneg_left h2 hs.le
      unfold vLow; linarith
    · obtain ⟨e, rfl⟩ : ∃ e, d = π/b+e := ⟨d-π/b, by ring⟩
      have he0 : 0 ≤ e := by linarith
      rcases le_total (b*e) c with h3 | h3
      · rw [welfare_mid hG hc he0 h3]
        have h4 := hvm e ⟨he0, by linarith⟩
        unfold vLow; linarith
      · rw [welfare_full hG hc h3]
        have h4 : (χ*nH+(1-χ)*nB)*(π/b+e) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn.le (by linarith)
        have h5 := mul_nonneg hs.le hd0
        have h6 : 0 < χ*c := by positivity
        unfold vLow; linarith

/-- At or above the threshold: `(0, 1)` is the only optimal policy, nothing is routed, and the welfare is `s_B`. -/
theorem above_greatest (hG : TagGame χ nH nB b) (_hc : 0 < c) (hle : b ≤ π) :
    ((0:ℝ), (1:ℝ)) ∈ TagPolicies ∧ route b c π (1-0) = 0 ∧ tagWelfare χ nH nB b c π (0, 1) = (1-χ)*nB ∧
    ∀ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ ≤ (1-χ)*nB ∧
      (tagWelfare χ nH nB b c π θ = (1-χ)*nB → θ = (0, 1)) := by
  have h1 : 1 ≤ π/b := (one_le_div hG.b0).mpr hle
  have hs : 0 < (1-χ)*nB := mul_pos (by linarith [hG.χ1]) hG.nB0
  have hχn : χ*nH < 0 := mul_neg_of_pos_of_neg hG.χ0 hG.nH0
  refine ⟨⟨le_rfl, zero_le_one, le_rfl⟩, route_low hG.b0 (by linarith), ?_, fun θ hθ => ?_⟩
  · have := welfare_low (c := c) (π := π) hG (θH := 0) (d := 1) h1
    rw [zero_add] at this; rw [this]; ring
  · obtain ⟨d, hd, hH, h2, hθe⟩ := policy_gap hθ
    have h3 : tagWelfare χ nH nB b c π θ = χ*nH*θ.1+(1-χ)*nB*(θ.1+d) := by
      rw [hθe, welfare_low hG (by linarith)]; ring
    have h4 : χ*nH*θ.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hχn.le hH
    have h5 : (1-χ)*nB*(θ.1+d) ≤ (1-χ)*nB := mul_le_of_le_one_right hs.le h2
    refine ⟨by rw [h3]; linarith, fun h => ?_⟩
    rw [h3] at h
    have h6 : θ.1 = 0 := by
      rcases hH.eq_or_lt with h7 | h7
      · exact h7.symm
      · have := mul_neg_of_neg_of_pos hχn h7; linarith
    have h8 : θ.1+d = 1 := by
      have h9 : (1-χ)*nB*(θ.1+d) = (1-χ)*nB := by linarith
      exact mul_left_cancel₀ hs.ne' (h9.trans (mul_one _).symm)
    rw [hθe]; rw [h8, h6]

/-- In every case the supremum in `V_C` is attained. -/
theorem VC_attained (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) :
    ∃ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ = cutValue χ nH nB+VC χ nH nB b c π ∧
      ∀ θ' ∈ TagPolicies, tagWelfare χ nH nB b c π θ' ≤ cutValue χ nH nB+VC χ nH nB b c π := by
  have key {θ : ℝ × ℝ} {v : ℝ} (h1 : θ ∈ TagPolicies) (h2 : tagWelfare χ nH nB b c π θ = v)
      (h3 : ∀ θ' ∈ TagPolicies, tagWelfare χ nH nB b c π θ' ≤ v) : ∃ θ ∈ TagPolicies,
      tagWelfare χ nH nB b c π θ = cutValue χ nH nB+VC χ nH nB b c π ∧
      ∀ θ' ∈ TagPolicies, tagWelfare χ nH nB b c π θ' ≤ cutValue χ nH nB+VC χ nH nB b c π := by
    have hg : IsGreatest (tagWelfare χ nH nB b c π '' TagPolicies) v :=
      ⟨⟨θ, h1, h2⟩, by rintro _ ⟨θ', h, rfl⟩; exact h3 θ' h⟩
    have e : cutValue χ nH nB+VC χ nH nB b c π = v := by unfold VC; rw [hg.csSup_eq]; ring
    rw [e]; exact ⟨θ, h1, h2, h3⟩
  rcases le_or_gt b π with h | h
  · obtain ⟨h1, -, h2, h3⟩ := above_greatest hG hc h
    exact key h1 h2 fun θ hθ => (h3 θ hθ).1
  · rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
    · obtain ⟨h1, h2, h3⟩ := high_greatest hG hc hπ h hn; exact key h1 h2 h3
    · obtain ⟨h1, h2, h3⟩ := low_greatest hG hc hπ h hn; exact key h1 h2 h3

theorem VC_eq {v : ℝ} (h1 : ∃ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ = cutValue χ nH nB+v)
    (h2 : ∀ θ ∈ TagPolicies, tagWelfare χ nH nB b c π θ ≤ cutValue χ nH nB+v) : VC χ nH nB b c π = v := by
  obtain ⟨θ, hθ, h3⟩ := h1
  have hg : IsGreatest (tagWelfare χ nH nB b c π '' TagPolicies) (cutValue χ nH nB+v) :=
    ⟨⟨θ, hθ, h3⟩, by rintro _ ⟨θ', h, rfl⟩; exact h2 θ' h⟩
  unfold VC; rw [hg.csSup_eq]; ring

/-- **Proposition T19.1(iii).** Let `0 ≤ π < b`. If `n̄ ≥ 0`, the policy `θ_B = 1` with label gap `d₀ + e*` is optimal
and `V_C` has the first printed form; if `n̄ < 0`, the policy `θ_H = 0`, `θ_B = d₀ + e*` is optimal and `V_C` has the
second. The routed share is `be*/c < 1` in both cases. -/
theorem appendix_T19_1_iii (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) (hlt : π < b) :
    (0 ≤ χ*nH+(1-χ)*nB →
      (1-(π/b+eHigh nH b c π), 1) ∈ TagPolicies ∧
      IsMaxOn (tagWelfare χ nH nB b c π) TagPolicies (1-(π/b+eHigh nH b c π), 1) ∧
      VC χ nH nB b c π = χ*(-nH*(π/b)+-nH*(1-π/c)*eHigh nH b c π-eHigh nH b c π^2/(2*gPar nH b c)) ∧
      route b c π (1-(1-(π/b+eHigh nH b c π))) = b*eHigh nH b c π/c ∧ b*eHigh nH b c π/c < 1) ∧
    (χ*nH+(1-χ)*nB < 0 →
      (0, π/b+eLow χ nH nB b c π) ∈ TagPolicies ∧
      IsMaxOn (tagWelfare χ nH nB b c π) TagPolicies (0, π/b+eLow χ nH nB b c π) ∧
      VC χ nH nB b c π = (1-χ)*nB*(π/b)+((1-χ)*nB-χ*(-nH)*π/c)*eLow χ nH nB b c π-
        χ*eLow χ nH nB b c π^2/(2*gPar nH b c) ∧
      route b c π (π/b+eLow χ nH nB b c π-0) = b*eLow χ nH nB b c π/c ∧ b*eLow χ nH nB b c π/c < 1) := by
  constructor <;> intro hn
  · obtain ⟨h1, h2, h3⟩ := high_greatest hG hc hπ hlt hn
    obtain ⟨⟨e0, -⟩, e2⟩ := eHigh_mem hG hc hπ hlt
    exact ⟨h1, fun θ hθ => (h3 θ hθ).trans h2.ge, VC_eq ⟨_, h1, h2⟩ h3,
      by rw [sub_sub_cancel]; exact route_mid hG.b0 hc e0 e2.le, (div_lt_one hc).mpr e2⟩
  · obtain ⟨h1, h2, h3⟩ := low_greatest hG hc hπ hlt hn
    obtain ⟨⟨e0, -⟩, e2⟩ := eLow_mem hG hc hπ hlt hn
    exact ⟨h1, fun θ hθ => (h3 θ hθ).trans h2.ge, VC_eq ⟨_, h1, h2⟩ h3,
      by rw [sub_zero]; exact route_mid hG.b0 hc e0 e2.le, (div_lt_one hc).mpr e2⟩

theorem VA_pos (hG : TagGame χ nH nB b) : 0 < VA χ nH nB := by
  have hs : 0 < (1-χ)*nB := mul_pos (by linarith [hG.χ1]) hG.nB0
  have hχn : χ*nH < 0 := mul_neg_of_pos_of_neg hG.χ0 hG.nH0
  unfold VA cutValue
  rcases max_cases 0 (χ*nH+(1-χ)*nB) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Proposition T19.1(ii).** `V_C(c, π) = V_A` if and only if `π ≥ b`; then `(0, 1)` is the only optimal policy and
nothing is routed. If `π < b`, `V_C(c, π) < V_A`. -/
theorem appendix_T19_1_ii (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) :
    (VC χ nH nB b c π = VA χ nH nB ↔ b ≤ π) ∧
    (b ≤ π → (∀ θ ∈ TagPolicies, IsMaxOn (tagWelfare χ nH nB b c π) TagPolicies θ ↔ θ = (0, 1)) ∧
      route b c π (1-0) = 0) ∧
    (π < b → VC χ nH nB b c π < VA χ nH nB) := by
  have habove (h : b ≤ π) : VC χ nH nB b c π = VA χ nH nB := by
    obtain ⟨h1, -, h2, h3⟩ := above_greatest hG hc h
    have e : cutValue χ nH nB+VA χ nH nB = (1-χ)*nB := by unfold VA; ring
    exact VC_eq ⟨_, h1, by rw [e]; exact h2⟩ fun θ hθ => by rw [e]; exact (h3 θ hθ).1
  have hbelow (h : π < b) : VC χ nH nB b c π < VA χ nH nB := by
    have hd1 : π/b < 1 := (div_lt_one hG.b0).mpr h
    have hg := gPar_pos hG hc
    have hχ := hG.χ0
    have ha : 0 < -nH := by linarith [hG.nH0]
    have hπc : 0 ≤ π/c := div_nonneg hπ hc.le
    obtain ⟨t1, t2⟩ := appendix_T19_1_iii hG hc hπ h
    rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
    · rw [(t1 hn).2.2.1]
      obtain ⟨⟨e0, e1⟩, -⟩ := eHigh_mem hG hc hπ h
      set e := eHigh nH b c π
      have hVA : VA χ nH nB = χ*(-nH) := by unfold VA cutValue; rw [max_eq_right hn]; ring
      rw [hVA]
      refine mul_lt_mul_of_pos_left ?_ hχ
      rcases e0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
          sub_zero]
        nlinarith
      · have h5 : 0 < e^2/(2*gPar nH b c) := by positivity
        have h6 : -nH*(1-π/c)*e ≤ -nH*e := by
          have : 0 ≤ -nH*(π/c)*e := by positivity
          nlinarith
        have h7 : -nH*(π/b)+-nH*e ≤ -nH := by nlinarith
        linarith
    · rw [(t2 hn).2.2.1]
      obtain ⟨⟨e0, e1⟩, -⟩ := eLow_mem hG hc hπ h hn
      set e := eLow χ nH nB b c π
      have hs : 0 < (1-χ)*nB := mul_pos (by linarith [hG.χ1]) hG.nB0
      have hVA : VA χ nH nB = (1-χ)*nB := by unfold VA cutValue; rw [max_eq_left hn.le]; ring
      rw [hVA]
      rcases e0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
          sub_zero]
        nlinarith
      · have h5 : 0 < χ*e^2/(2*gPar nH b c) := by positivity
        have h6 : 0 ≤ χ*(-nH)*π/c*e := by positivity
        have h7 : (1-χ)*nB*(π/b)+(1-χ)*nB*e ≤ (1-χ)*nB := by nlinarith
        linarith
  refine ⟨⟨fun h => ?_, habove⟩, fun h => ⟨fun θ hθ => ?_, (above_greatest hG hc h).2.1⟩, hbelow⟩
  · by_contra hcon
    exact (hbelow (not_le.mp hcon)).ne h
  · obtain ⟨h1, -, h2, h3⟩ := above_greatest (nB := nB) hG hc h
    constructor
    · intro hm
      exact (h3 θ hθ).2 (le_antisymm (h3 θ hθ).1 (h2 ▸ hm h1))
    · rintro rfl
      intro θ' hθ'
      show tagWelfare χ nH nB b c π θ' ≤ _
      rw [h2]; exact (h3 θ' hθ').1

theorem route_anti (hc : 0 < c) {π' d : ℝ} (h : π ≤ π') : route b c π' d ≤ route b c π d := by
  unfold route; gcongr

theorem route_mem (hc : 0 < c) (d : ℝ) : route b c π d ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) hc.le), min_le_left _ _⟩

/-- At a fixed policy welfare does not fall when the expected fine rises. -/
theorem welfare_mono (hG : TagGame χ nH nB b) (hc : 0 < c) {π' : ℝ} (h : π ≤ π') {θ : ℝ × ℝ} (hθ : θ ∈ TagPolicies) :
    tagWelfare χ nH nB b c π θ ≤ tagWelfare χ nH nB b c π' θ := by
  have h1 := route_anti (b := b) hc (d := θ.2-θ.1) h
  have h2 := (route_mem (b := b) (π := π') hc (θ.2-θ.1)).1
  have hd : 0 ≤ θ.2-θ.1 := by linarith [hθ.2.1]
  have hχ := hG.χ0
  unfold tagWelfare
  set z := route b c π (θ.2-θ.1)
  set z' := route b c π' (θ.2-θ.1)
  have h3 : z'*(θ.2-θ.1) ≤ z*(θ.2-θ.1) := mul_le_mul_of_nonneg_right h1 hd
  have h4 : χ*nH*(θ.1+z*(θ.2-θ.1)) ≤ χ*nH*(θ.1+z'*(θ.2-θ.1)) :=
    mul_le_mul_of_nonpos_left (by linarith) (mul_neg_of_pos_of_neg hχ hG.nH0).le
  have h5 : χ*(c*z'^2/2) ≤ χ*(c*z^2/2) := by gcongr
  linarith

theorem VC_mono (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) {π' : ℝ} (h : π ≤ π') :
    VC χ nH nB b c π ≤ VC χ nH nB b c π' := by
  obtain ⟨θ, hθ, h1, -⟩ := VC_attained (nB := nB) hG hc hπ
  obtain ⟨-, -, -, h2⟩ := VC_attained (nB := nB) hG hc (hπ.trans h)
  linarith [h2 θ hθ, welfare_mono (nB := nB) hG hc h hθ]

/-- The upper bound of part (iv): moving the policy by `d₀` gives a policy of the game without audits. -/
theorem VC_upper (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) :
    VC χ nH nB b c π ≤ VC χ nH nB b c 0+VA χ nH nB*(π/b) := by
  obtain ⟨θ, hθ, h1, -⟩ := VC_attained (nB := nB) hG hc hπ
  obtain ⟨-, -, -, h2⟩ := VC_attained (nB := nB) hG hc le_rfl
  obtain ⟨d, hd, hH, h3, hθe⟩ := policy_gap hθ
  have hd0 := d0_nonneg hG hπ
  have hχ := hG.χ0
  have hχn : χ*nH < 0 := mul_neg_of_pos_of_neg hχ hG.nH0
  have hVA := VA_pos (nB := nB) hG
  suffices hs : ∃ θ' ∈ TagPolicies, tagWelfare χ nH nB b c π θ ≤ tagWelfare χ nH nB b c 0 θ'+VA χ nH nB*(π/b) by
    obtain ⟨θ', hθ', h4⟩ := hs
    linarith [h2 θ' hθ']
  rcases le_or_gt d (π/b) with h4 | h4
  · -- nothing is routed
    rw [hθe, welfare_low hG h4]
    have h5 := mul_le_mul_of_nonneg_left h4 hVA.le
    rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
    · refine ⟨(1, 1), ⟨zero_le_one, le_rfl, le_rfl⟩, ?_⟩
      have h6 := welfare_low (c := c) (π := 0) (nB := nB) hG (θH := 1) (d := 0) (by simp)
      rw [add_zero] at h6
      have e : VA χ nH nB = -(χ*nH) := by unfold VA cutValue; rw [max_eq_right hn]; ring
      rw [h6]; rw [e] at h5 ⊢
      have h7 : (χ*nH+(1-χ)*nB)*θ.1 ≤ (χ*nH+(1-χ)*nB)*(1-d) := mul_le_mul_of_nonneg_left (by linarith) hn
      nlinarith
    · refine ⟨(0, 0), ⟨le_rfl, le_rfl, zero_le_one⟩, ?_⟩
      have h6 := welfare_low (c := c) (π := 0) (nB := nB) hG (θH := 0) (d := 0) (by simp)
      rw [add_zero] at h6
      have e : VA χ nH nB = (1-χ)*nB := by unfold VA cutValue; rw [max_eq_left hn.le]; ring
      rw [h6]; rw [e] at h5 ⊢
      have h7 : (χ*nH+(1-χ)*nB)*θ.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn.le hH
      linarith
  · obtain ⟨e, rfl⟩ : ∃ e, d = π/b+e := ⟨d-π/b, by ring⟩
    have he0 : 0 ≤ e := by linarith
    have hr : route b c 0 e = route b c π (π/b+e) := by
      unfold route
      congr 3
      have := hG.b0
      field_simp; ring
    have hz := (route_mem (b := b) (π := π) hc (π/b+e)).1
    set z := route b c π (π/b+e) with hzd
    have hW : tagWelfare χ nH nB b c π θ = χ*nH*(θ.1+z*(π/b+e))+(1-χ)*nB*(θ.1+(π/b+e))-χ*(c*z^2/2) := by
      rw [hθe]; unfold tagWelfare; simp only [add_sub_cancel_left]; rw [← hzd]
    have hW0 (x : ℝ) : tagWelfare χ nH nB b c 0 (x, x+e) = χ*nH*(x+z*e)+(1-χ)*nB*(x+e)-χ*(c*z^2/2) := by
      unfold tagWelfare; simp only [add_sub_cancel_left]; rw [hr]
    have h7 : χ*nH*(z*(π/b)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hχn.le (by positivity)
    rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
    · refine ⟨(θ.1+π/b, θ.1+π/b+e), ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩, ?_⟩
      have e1 : VA χ nH nB = -(χ*nH) := by unfold VA cutValue; rw [max_eq_right hn]; ring
      rw [hW, hW0, e1]; nlinarith
    · refine ⟨(θ.1, θ.1+e), ⟨hH, by simp only; linarith, by simp only; linarith⟩, ?_⟩
      have e1 : VA χ nH nB = (1-χ)*nB := by unfold VA cutValue; rw [max_eq_left hn.le]; ring
      rw [hW, hW0, e1]; nlinarith

theorem VC_nonneg (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) : 0 ≤ VC χ nH nB b c π := by
  obtain ⟨-, -, -, h2⟩ := VC_attained (nB := nB) hG hc hπ
  have hd0 := d0_nonneg hG hπ
  have h0 := welfare_low (c := c) (nB := nB) hG (θH := 0) (d := 0) hd0
  have h1 := welfare_low (c := c) (nB := nB) hG (θH := 1) (d := 0) hd0
  rw [add_zero] at h0 h1
  have g0 := h2 (0, 0) ⟨le_rfl, le_rfl, zero_le_one⟩
  have g1 := h2 (1, 1) ⟨zero_le_one, le_rfl, le_rfl⟩
  rw [h0] at g0; rw [h1] at g1
  unfold cutValue at g0 g1
  rcases max_cases 0 (χ*nH+(1-χ)*nB) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g0 g1 <;> linarith

/-- The lower bound of part (iv): the gap `min(1, d₀)`, at which nothing is routed. -/
theorem VC_lower (hG : TagGame χ nH nB b) (hc : 0 < c) (hπ : 0 ≤ π) :
    VA χ nH nB*min 1 (π/b) ≤ VC χ nH nB b c π := by
  obtain ⟨-, -, -, h2⟩ := VC_attained (nB := nB) hG hc hπ
  have hd0 := d0_nonneg hG hπ
  set m := min 1 (π/b) with hm
  have m0 : 0 ≤ m := le_min zero_le_one hd0
  have m1 : m ≤ 1 := min_le_left _ _
  rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
  · have h3 := welfare_low (c := c) (nB := nB) hG (θH := 1-m) (d := m) (min_le_right _ _)
    have h4 := h2 (1-m, 1-m+m) ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    rw [h3] at h4
    unfold VA cutValue at *
    rw [max_eq_right hn] at h4 ⊢
    nlinarith
  · have h3 := welfare_low (c := c) (nB := nB) hG (θH := 0) (d := m) (min_le_right _ _)
    have h4 := h2 (0, 0+m) ⟨le_rfl, by simp only; linarith, by simp only; linarith⟩
    rw [h3] at h4
    unfold VA cutValue at *
    rw [max_eq_left hn.le] at h4 ⊢
    nlinarith

/-- Without audits the tag value is at most a constant times the routing cost. -/
theorem VC_zero_small (hG : TagGame χ nH nB b) (hc : 0 < c) :
    VC χ nH nB b c 0 ≤ (χ*nH^2/2+((1-χ)*nB)^2/(2*χ))/(b*(2*(-nH)+b))*c := by
  have hb := hG.b0
  have hχ := hG.χ0
  have hg := gPar_pos hG hc
  have h3 : 0 < b*(2*(-nH)+b) := mul_pos hb (by linarith [hG.nH0])
  have e : (χ*nH^2/2+((1-χ)*nB)^2/(2*χ))/(b*(2*(-nH)+b))*c = χ*nH^2/2*gPar nH b c+((1-χ)*nB)^2/(2*χ)*gPar nH b c := by
    unfold gPar; ring
  have p1 : 0 ≤ χ*nH^2/2*gPar nH b c := by positivity
  have p2 : 0 ≤ ((1-χ)*nB)^2/(2*χ)*gPar nH b c := by positivity
  obtain ⟨t1, t2⟩ := appendix_T19_1_iii (π := 0) (nB := nB) hG hc le_rfl hb
  rw [e]
  rcases le_or_gt 0 (χ*nH+(1-χ)*nB) with hn | hn
  · rw [(t1 hn).2.2.1]
    set x := eHigh nH b c 0
    have h4 : -nH*(0/b)+-nH*(1-0/c)*x-x^2/(2*gPar nH b c) ≤ nH^2/2*gPar nH b c := by
      have e2 : nH^2/2*gPar nH b c-(-nH*(0/b)+-nH*(1-0/c)*x-x^2/(2*gPar nH b c)) =
          (nH*gPar nH b c+x)^2/(2*gPar nH b c) := by field_simp; ring
      have : 0 ≤ (nH*gPar nH b c+x)^2/(2*gPar nH b c) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h4 hχ.le
    linarith
  · rw [(t2 hn).2.2.1]
    set x := eLow χ nH nB b c 0
    have e2 : ((1-χ)*nB)^2/(2*χ)*gPar nH b c-((1-χ)*nB*(0/b)+((1-χ)*nB-χ*(-nH)*0/c)*x-χ*x^2/(2*gPar nH b c)) =
        ((1-χ)*nB*gPar nH b c-χ*x)^2/(2*χ*gPar nH b c) := by field_simp; ring
    have : 0 ≤ ((1-χ)*nB*gPar nH b c-χ*x)^2/(2*χ*gPar nH b c) := by positivity
    linarith

/-- **Proposition T19.1(iv).** `V_C` is nondecreasing in `π`; the printed two-sided bound holds; and the three limits:
`π → 0` at fixed `c`, `π` and `c` to zero together, and `c → 0` at fixed `π`. -/
theorem appendix_T19_1_iv (hG : TagGame χ nH nB b) :
    (∀ c, 0 < c → MonotoneOn (VC χ nH nB b c) (Ici 0)) ∧
    (∀ c π, 0 < c → 0 ≤ π →
      max (VC χ nH nB b c 0) (VA χ nH nB*min 1 (π/b)) ≤ VC χ nH nB b c π ∧
      VC χ nH nB b c π ≤ min (VA χ nH nB) (VC χ nH nB b c 0+VA χ nH nB*(π/b))) ∧
    (∀ c, 0 < c → Tendsto (VC χ nH nB b c) (𝓝[≥] 0) (𝓝 (VC χ nH nB b c 0))) ∧
    Tendsto (fun p : ℝ × ℝ => VC χ nH nB b p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝[≥] 0) (𝓝 0) ∧
    ∀ π, 0 ≤ π → Tendsto (fun c => VC χ nH nB b c π) (𝓝[>] 0) (𝓝 (VA χ nH nB*min 1 (π/b))) := by
  have hb := hG.b0
  have hVA := VA_pos (nB := nB) hG
  have hle (c π : ℝ) (hc : 0 < c) (hπ : 0 ≤ π) : VC χ nH nB b c π ≤ VA χ nH nB := by
    rcases le_or_gt b π with h | h
    · exact ((appendix_T19_1_ii hG hc hπ).1.mpr h).le
    · exact ((appendix_T19_1_ii hG hc hπ).2.2 h).le
  have hbound (c π : ℝ) (hc : 0 < c) (hπ : 0 ≤ π) :
      max (VC χ nH nB b c 0) (VA χ nH nB*min 1 (π/b)) ≤ VC χ nH nB b c π ∧
      VC χ nH nB b c π ≤ min (VA χ nH nB) (VC χ nH nB b c 0+VA χ nH nB*(π/b)) :=
    ⟨max_le (VC_mono hG hc le_rfl hπ) (VC_lower hG hc hπ), le_min (hle c π hc hπ) (VC_upper hG hc hπ)⟩
  set Q := (χ*nH^2/2+((1-χ)*nB)^2/(2*χ))/(b*(2*(-nH)+b))
  have hVC0 : Tendsto (fun c => VC χ nH nB b c 0) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => Q*c) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun c : ℝ => Q*c) (𝓝 0) (𝓝 (Q*0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [self_mem_nhdsWithin] with c hc using VC_nonneg hG hc le_rfl
    · filter_upwards [self_mem_nhdsWithin] with c hc using VC_zero_small hG hc
  have hlin : Tendsto (fun π : ℝ => VA χ nH nB*(π/b)) (𝓝[≥] 0) (𝓝 0) := by
    have hcont : Continuous fun π : ℝ => VA χ nH nB*(π/b) := by fun_prop
    have := hcont.tendsto 0
    simp only [zero_div, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun c hc π hπ π' hπ' h => VC_mono hG hc hπ h, hbound, fun c hc => ?_, ?_, fun π hπ => ?_⟩
  · have h1 : Tendsto (fun π : ℝ => VC χ nH nB b c 0+VA χ nH nB*(π/b)) (𝓝[≥] 0) (𝓝 (VC χ nH nB b c 0)) := by
      simpa using hlin.const_add (VC χ nH nB b c 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with π hπ using (le_max_left _ _).trans (hbound c π hc hπ).1
    · filter_upwards [self_mem_nhdsWithin] with π hπ using (hbound c π hc hπ).2.trans (min_le_right _ _)
  · have h1 : Tendsto (fun p : ℝ × ℝ => VC χ nH nB b p.1 0+VA χ nH nB*(p.2/b)) (𝓝[>] 0 ×ˢ 𝓝[≥] 0) (𝓝 0) := by
      have := (hVC0.comp tendsto_fst).add (hlin.comp tendsto_snd)
      rw [add_zero] at this; exact this
    have hmem : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[≥] 0, 0 < p.1 ∧ 0 ≤ p.2 :=
      prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hmem] with p hp using VC_nonneg hG hp.1 hp.2
    · filter_upwards [hmem] with p hp using (hbound _ _ hp.1 hp.2).2.trans (min_le_right _ _)
  · have h1 : Tendsto (fun c => min (VA χ nH nB) (VC χ nH nB b c 0+VA χ nH nB*(π/b))) (𝓝[>] 0)
        (𝓝 (VA χ nH nB*min 1 (π/b))) := by
      have h2 : VA χ nH nB*min 1 (π/b) = min (VA χ nH nB) (0+VA χ nH nB*(π/b)) := by
        rw [zero_add, mul_min_of_nonneg _ _ hVA.le, mul_one]
      rw [h2]
      exact tendsto_const_nhds.min (hVC0.add_const _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with c hc using (le_max_right _ _).trans (hbound c π hc hπ).1
    · filter_upwards [self_mem_nhdsWithin] with c hc using (hbound c π hc hπ).2

/-- The first economy of the appendix's table meets the hypotheses. -/
example : TagGame (3/10) (-1) 1 (1/2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Game

end Paper1Revision95C
