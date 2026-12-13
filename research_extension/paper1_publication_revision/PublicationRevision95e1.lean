import PublicationRevision60

/-!
# Paper 1, revision 95e, part 1: relabeling with two classes (S9.3 `n:relabel`, S22.1 `n:relabelmain`, T4.1)

Revision 60 solves the game with the best response and the optimal policy written into the definitions. Here the game is
stated from its primitives and the printed clauses are theorems about it.

* `IsRoute`: a share in `[0, 1]` that maximizes the payoff of a harmful trader at the posted retentions.
* `TagPolicy`: `0 ≤ θ_H ≤ θ_B ≤ 1`. `tagLevels`, `uniformLevels`, `auditLevels`: the welfare levels the supervisor can
  reach under each record, traders responding. `IsTagOptimum`: a policy that is best over all policies.
* `gainTags`, `gainAudit`: the welfare gains over the uniform cut, as differences of suprema. These are `V_C` and `V_A`.

Covered: deterministic policies and deterministic routing shares. The best response is unique, so a trader that may
randomize over shares gains nothing. Theorems are named after the printed clause.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set Paper1Revision60

/-! ### The game -/

/-- Welfare net of routing resources: a share `χ` of activity is harmful, is worth `nH` per retained unit and pays
`c z²/2` per unit; a share `1 - χ` is benign and is worth `nB` per retained unit. -/
noncomputable def social (χ nH nB c θH θB z : ℝ) : ℝ :=
  χ*(nH*((1-z)*θH+z*θB)-c*z^2/2)+(1-χ)*(nB*θB)

/-- `z` is a best response of a harmful trader: it maximizes `b((1-z)θ_H + zθ_B) - c z²/2` over `[0, 1]`. -/
def IsRoute (b c θH θB z : ℝ) : Prop :=
  z ∈ Icc (0:ℝ) 1 ∧ ∀ z' ∈ Icc (0:ℝ) 1, b*((1-z')*θH+z'*θB)-c*z'^2/2 ≤ b*((1-z)*θH+z*θB)-c*z^2/2

/-- The policies under class tags. -/
def TagPolicy (θH θB : ℝ) : Prop := 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1

/-- Welfare levels under class tags, harmful traders choosing a best response. -/
def tagLevels (χ nH nB b c : ℝ) : Set ℝ :=
  {W | ∃ θH θB z, TagPolicy θH θB ∧ IsRoute b c θH θB z ∧ W = social χ nH nB c θH θB z}

/-- Welfare levels without disclosure: one retention for all activity, no labels to route through. -/
def uniformLevels (χ nH nB c : ℝ) : Set ℝ := {W | ∃ θ ∈ Icc (0:ℝ) 1, W = social χ nH nB c θ θ 0}

/-- Welfare levels under an owner-linked audit trail: the share routed is zero. -/
def auditLevels (χ nH nB c : ℝ) : Set ℝ := {W | ∃ θH θB, TagPolicy θH θB ∧ W = social χ nH nB c θH θB 0}

/-- An optimal policy under class tags: no policy with a best response gives more welfare. -/
def IsTagOptimum (χ nH nB b c θH θB : ℝ) : Prop :=
  TagPolicy θH θB ∧ ∀ z, IsRoute b c θH θB z → ∀ W ∈ tagLevels χ nH nB b c, W ≤ social χ nH nB c θH θB z

/-- `V_C`: the welfare gain of class tags over the uniform cut. -/
noncomputable def gainTags (χ nH nB b c : ℝ) : ℝ := sSup (tagLevels χ nH nB b c)-sSup (uniformLevels χ nH nB c)

/-- `V_A`: the welfare gain of the audit trail over the uniform cut. -/
noncomputable def gainAudit (χ nH nB c : ℝ) : ℝ := sSup (auditLevels χ nH nB c)-sSup (uniformLevels χ nH nB c)

/-- `n̄ = χ n_H + (1-χ) n_B`. -/
def nbar (χ nH nB : ℝ) : ℝ := χ*nH+(1-χ)*nB

/-- `s_B = (1-χ) n_B`. -/
def sB (χ nB : ℝ) : ℝ := (1-χ)*nB

/-- `g = c_R/(b(2α+b))` with `α = -n_H`. -/
noncomputable def gR (nH b c : ℝ) : ℝ := c/(b*(2*(-nH)+b))

/-- With fixed costs, the audit trail gives strictly more welfare than class tags. -/
def AuditDominates (χ nH nB b c FA FC : ℝ) : Prop :=
  sSup (tagLevels χ nH nB b c)-FC < sSup (auditLevels χ nH nB c)-FA

/-! ### Connection with Revision 60 -/

theorem social_eq (χ nH nB c θH θB z : ℝ) : social χ nH nB c θH θB z = welfare χ (-nH) nB c θH θB z := by
  unfold social welfare; ring

theorem nbar_eq (χ nH nB : ℝ) : nbar χ nH nB = mNet χ (-nH) nB := by unfold nbar mNet; ring

theorem sB_eq (χ nB : ℝ) : sB χ nB = sBen χ nB := rfl

theorem gR_eq (nH b c : ℝ) : gR nH b c = gOf (-nH) b c := rfl

/-- The payoff loss from any other share is at least `c (z - z*)²/2`. -/
theorem route_gap {b c θH θB z : ℝ} (hc : 0 < c) (hz1 : z ≤ 1) :
    c*(z-zStar b c θH θB)^2/2 ≤ (b*((1-zStar b c θH θB)*θH+zStar b c θH θB*θB)-c*zStar b c θH θB^2/2)
      -(b*((1-z)*θH+z*θB)-c*z^2/2) := by
  unfold zStar
  rcases le_total (b*(θB-θH)/c) 1 with h | h
  · rw [min_eq_right h]
    apply le_of_eq
    field_simp
    ring
  · rw [min_eq_left h]
    have hbd : c ≤ b*(θB-θH) := by rwa [one_le_div hc] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hbd)]

theorem isRoute_iff {b c θH θB : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : θH ≤ θB) (z : ℝ) :
    IsRoute b c θH θB z ↔ z = zStar b c θH θB := by
  have h0 : 0 ≤ zStar b c θH θB :=
    le_min zero_le_one (div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hθ)) hc.le)
  have h1 : zStar b c θH θB ≤ 1 := min_le_left _ _
  constructor
  · rintro ⟨hz, hbest⟩
    have h2 := hbest _ ⟨h0, h1⟩
    have h3 := route_gap (b := b) (θH := θH) (θB := θB) hc hz.2
    have h4 : c*(z-zStar b c θH θB)^2/2 ≤ 0 := by linarith
    have h5 : (z-zStar b c θH θB)^2 ≤ 0 := by nlinarith [sq_nonneg (z-zStar b c θH θB)]
    have h6 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h5 (sq_nonneg _))
    linarith
  · rintro rfl
    refine ⟨⟨h0, h1⟩, fun z' hz' => ?_⟩
    have h3 := route_gap (b := b) (θH := θH) (θB := θB) hc hz'.2
    have : 0 ≤ c*(z'-zStar b c θH θB)^2/2 := by positivity
    linarith

theorem tagLevels_eq {χ nH nB b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    tagLevels χ nH nB b c =
      {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = tagWelfare χ (-nH) nB b c θH θB} := by
  ext W
  constructor
  · rintro ⟨θH, θB, z, hp, hz, rfl⟩
    rw [isRoute_iff hb hc hp.2.1] at hz
    exact ⟨θH, θB, hp.1, hp.2.1, hp.2.2, by rw [social_eq, hz]; rfl⟩
  · rintro ⟨θH, θB, h0, h1, h2, rfl⟩
    exact ⟨θH, θB, _, ⟨h0, h1, h2⟩, (isRoute_iff hb hc h1 _).mpr rfl, by rw [social_eq]; rfl⟩

theorem tagLevels_isGreatest {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    IsGreatest (tagLevels χ nH nB b c) (max 0 (nbar χ nH nB)+tagValue χ (-nH) nB b c) := by
  rw [tagLevels_eq hb hc, nbar_eq]
  exact tag_welfare_isGreatest hχ0 hχ1 (neg_pos.mpr hH) hB hb hc

theorem uniformLevels_isGreatest (χ nH nB c : ℝ) :
    IsGreatest (uniformLevels χ nH nB c) (max 0 (nbar χ nH nB)) := by
  have e : uniformLevels χ nH nB c = {x | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = nbar χ nH nB*θ} := by
    ext W
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ.1, hθ.2, by unfold social nbar; ring⟩
    · rintro ⟨θ, h0, h1, rfl⟩; exact ⟨θ, ⟨h0, h1⟩, by unfold social nbar; ring⟩
  rw [e]; exact uniform_welfare_isGreatest _

theorem auditLevels_isGreatest {χ nH nB : ℝ} (c : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB) :
    IsGreatest (auditLevels χ nH nB c) (sB χ nB) := by
  have e : auditLevels χ nH nB c =
      {x | ∃ θH θB : ℝ, 0 ≤ θH ∧ θH ≤ θB ∧ θB ≤ 1 ∧ x = welfare χ (-nH) nB c θH θB 0} := by
    ext W
    constructor
    · rintro ⟨θH, θB, hp, rfl⟩; exact ⟨θH, θB, hp.1, hp.2.1, hp.2.2, social_eq ..⟩
    · rintro ⟨θH, θB, h0, h1, h2, rfl⟩; exact ⟨θH, θB, ⟨h0, h1, h2⟩, (social_eq ..).symm⟩
  rw [e]; exact audit_welfare_isGreatest c hχ0 hχ1 (neg_pos.mpr hH) hB

theorem gainTags_eq {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : gainTags χ nH nB b c = tagValue χ (-nH) nB b c := by
  unfold gainTags
  rw [(tagLevels_isGreatest hχ0 hχ1 hH hB hb hc).csSup_eq, (uniformLevels_isGreatest χ nH nB c).csSup_eq]
  ring

theorem gainAudit_eq {χ nH nB : ℝ} (c : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB) :
    gainAudit χ nH nB c = sB χ nB-max 0 (nbar χ nH nB) := by
  unfold gainAudit
  rw [(auditLevels_isGreatest c hχ0 hχ1 hH hB).csSup_eq, (uniformLevels_isGreatest χ nH nB c).csSup_eq]

theorem auditValue_eq (χ nH nB : ℝ) : auditValue χ (-nH) nB = sB χ nB-max 0 (nbar χ nH nB) := by
  rw [nbar_eq]; rfl

theorem isTagOptimum_iff {χ nH nB b c θH θB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : IsTagOptimum χ nH nB b c θH θB ↔ TagPolicy θH θB ∧
      tagWelfare χ (-nH) nB b c θH θB = max 0 (nbar χ nH nB)+tagValue χ (-nH) nB b c := by
  have hG := tagLevels_isGreatest hχ0 hχ1 hH hB hb hc
  constructor
  · rintro ⟨hp, h⟩
    have h1 := h _ ((isRoute_iff hb hc hp.2.1 _).mpr rfl) _ hG.1
    refine ⟨hp, le_antisymm (hG.2 ⟨θH, θB, _, hp, (isRoute_iff hb hc hp.2.1 _).mpr rfl, ?_⟩) ?_⟩
    · rw [social_eq]; rfl
    · rwa [social_eq] at h1
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun z hz W hW => ?_⟩
    rw [(isRoute_iff hb hc hp.2.1 z).mp hz, social_eq]
    exact (hG.2 hW).trans h.ge

/-! ### Every optimal policy -/

/-- `a d - d²/(2g)` is maximized over `d ≤ 1` only at `min 1 (a g)`. -/
theorem quad_eq_phi {a g d : ℝ} (hg : 0 < g) (hd1 : d ≤ 1) (h : a*d-d^2/(2*g) = phi a g) : d = min 1 (a*g) := by
  have h2g : (0:ℝ) < 2*g := by positivity
  rcases le_total (a*g) 1 with hag | hag
  · rw [phi_inner hg hag] at h
    have key : a^2*g/2-(a*d-d^2/(2*g)) = (d-a*g)^2/(2*g) := by field_simp; ring
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at key
    rw [min_eq_right hag]
    rcases key with key | key
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp key
      linarith
    · exact absurd key h2g.ne'
  · rw [phi_outer hag] at h
    have key : a-1/(2*g)-(a*d-d^2/(2*g)) = (1-d)*(2*(a*g)-1-d)/(2*g) := by field_simp; ring
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at key
    rw [min_eq_left hag]
    rcases key with key | key
    · rcases mul_eq_zero.mp key with k | k <;> linarith
    · exact absurd key h2g.ne'

/-- **At every optimal policy** the label gap is `min 1 (a g)`, with `a = α` when `n̄ ≥ 0` and `a = s_B/χ` when
`n̄ < 0`; when `n̄ < 0` also `θ_H = 0`, and when `n̄ > 0` also `θ_B = 1`. -/
theorem optimum_gap {χ nH nB b c θH θB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (h : IsTagOptimum χ nH nB b c θH θB) :
    θB-θH = min 1 (effA χ (-nH) nB*gR nH b c) ∧ (nbar χ nH nB < 0 → θH = 0) ∧ (0 < nbar χ nH nB → θB = 1) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  obtain ⟨⟨h0, h1, h2⟩, hval⟩ := (isTagOptimum_iff hχ0 hχ1 hH hB hb hc).mp h
  have hg : 0 < gR nH b c := gOf_pos hα hb hc
  rw [nbar_eq] at hval
  obtain ⟨-, hz1⟩ := hiding_share_interior_of_optimal hχ0 hχ1 hα hB hb hc h0 h1 h2 hval
  have hlt : b*(θB-θH) < c := by
    by_contra hge
    have : zStar b c θH θB = 1 := by
      unfold zStar; exact min_eq_left ((one_le_div hc).mpr (not_lt.mp hge))
    linarith
  rw [tagWelfare_interior hα hb hc hlt] at hval
  rw [nbar_eq]
  have hd1 : θB-θH ≤ 1 := by linarith
  unfold tagValue at hval
  by_cases hm : 0 ≤ mNet χ (-nH) nB
  · rw [effA_of_nonneg hm] at hval ⊢
    rw [max_eq_right hm] at hval
    have hq := quad_le_phi (a := -nH) hg hd1
    have hq' := mul_le_mul_of_nonneg_left hq hχ0.le
    have hmθ : mNet χ (-nH) nB*θB ≤ mNet χ (-nH) nB := by nlinarith
    have hgg : gOf (-nH) b c = gR nH b c := rfl
    rw [hgg] at hval
    refine ⟨quad_eq_phi hg hd1 ?_, fun hm' => absurd hm (not_le.mpr hm'), fun hm' => ?_⟩
    · have : χ*(-nH*(θB-θH)-(θB-θH)^2/(2*gR nH b c)) = χ*phi (-nH) (gR nH b c) := by linarith
      exact mul_left_cancel₀ hχ0.ne' this
    · have : mNet χ (-nH) nB*θB = mNet χ (-nH) nB*1 := by linarith
      exact mul_left_cancel₀ hm'.ne' this
  · have hm' : mNet χ (-nH) nB < 0 := not_le.mp hm
    rw [effA_of_neg hm'] at hval ⊢
    rw [max_eq_left hm'.le, zero_add] at hval
    have hgg : gOf (-nH) b c = gR nH b c := rfl
    rw [hgg] at hval
    have hq := mul_le_mul_of_nonneg_left (quad_le_phi (a := sBen χ nB/χ) hg hd1) hχ0.le
    have e : mNet χ (-nH) nB*θB+χ*(-nH*(θB-θH)-(θB-θH)^2/(2*gR nH b c)) =
        χ*(sBen χ nB/χ*(θB-θH)-(θB-θH)^2/(2*gR nH b c))+mNet χ (-nH) nB*θH := by
      unfold mNet sBen; field_simp; ring
    rw [e] at hval
    have hθ : mNet χ (-nH) nB*θH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm'.le h0
    refine ⟨quad_eq_phi hg hd1 ?_, fun _ => ?_, fun hp => absurd hp (not_lt.mpr hm'.le)⟩
    · exact mul_left_cancel₀ hχ0.ne' (by linarith)
    · have : mNet χ (-nH) nB*θH = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hm'.ne

/-- The share routed at every optimal policy is `b min 1 (a g)/c`. -/
theorem optimum_share {χ nH nB b c θH θB z : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (h : IsTagOptimum χ nH nB b c θH θB) (hz : IsRoute b c θH θB z) :
    z = b*min 1 (effA χ (-nH) nB*gR nH b c)/c := by
  have hα : 0 < -nH := neg_pos.mpr hH
  rw [(isRoute_iff hb hc h.1.2.1 z).mp hz, gR_eq, ← hiding_share_eq (nB := nB) hχ0 hα hb hc]
  unfold zStar
  rw [(optimum_gap hχ0 hχ1 hH hB hb hc h).1, (optPolicy_gap (nB := nB) hχ0 hα hb hc).1]
  rfl

theorem optPolicy_isTagOptimum {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    IsTagOptimum χ nH nB b c (optPolicy χ (-nH) nB b c).1 (optPolicy χ (-nH) nB b c).2 := by
  have hα : 0 < -nH := neg_pos.mpr hH
  refine (isTagOptimum_iff hχ0 hχ1 hH hB hb hc).mpr ⟨optPolicy_feasible hχ0 hχ1 hα hB hb hc, ?_⟩
  rw [nbar_eq]; exact tagWelfare_optPolicy hχ0 hα hb hc

/-! ### Proposition S9.3 -/

/-- **S9.3(i).** For posted retentions `θ_H ≤ θ_B` the share `min{1, b(θ_B - θ_H)/c_R}` is the only best response. -/
theorem supp_S9_3_i {b c θH θB : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : θH ≤ θB) (z : ℝ) :
    IsRoute b c θH θB z ↔ z = min 1 (b*(θB-θH)/c) := isRoute_iff hb hc hθ z

/-- **S9.3(ii), first sentence.** The largest welfare is `max{0, n̄}` without disclosure and `s_B` under an audit trail,
where it is also the largest over all pairs of retentions in `[0, 1]`, ordered or not. -/
theorem supp_S9_3_ii_levels {χ nH nB : ℝ} (c : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB) :
    IsGreatest (uniformLevels χ nH nB c) (max 0 (nbar χ nH nB)) ∧ IsGreatest (auditLevels χ nH nB c) (sB χ nB) ∧
      ∀ θH ∈ Icc (0:ℝ) 1, ∀ θB ∈ Icc (0:ℝ) 1, social χ nH nB c θH θB 0 ≤ sB χ nB := by
  refine ⟨uniformLevels_isGreatest χ nH nB c, auditLevels_isGreatest c hχ0 hχ1 hH hB, fun θH h1 θB h2 => ?_⟩
  unfold social sB
  have h3 : χ*(nH*θH) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hχ0.le (mul_nonpos_of_nonpos_of_nonneg hH.le h1.1)
  have h4 : (1-χ)*(nB*θB) ≤ (1-χ)*nB :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB.le h2.2) (sub_nonneg.mpr hχ1.le)
  nlinarith

/-- **S9.3(ii), first case, `n̄ ≥ 0`.** The policy `θ_B = 1` with gap `min{1, α g}` is optimal, every optimal policy has
this gap, `θ_B = 1` is forced when `n̄ > 0`, and `V_C` has the two printed forms. -/
theorem supp_S9_3_ii_nonneg {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (hn : 0 ≤ nbar χ nH nB) :
    IsTagOptimum χ nH nB b c (1-min 1 (-nH*gR nH b c)) 1 ∧
    (∀ θH θB, IsTagOptimum χ nH nB b c θH θB →
      θB-θH = min 1 (-nH*gR nH b c) ∧ (0 < nbar χ nH nB → θB = 1)) ∧
    (-nH*gR nH b c ≤ 1 → gainTags χ nH nB b c = χ*(-nH)^2*gR nH b c/2) ∧
    (¬ -nH*gR nH b c ≤ 1 → gainTags χ nH nB b c = χ*(-nH)-χ/(2*gR nH b c)) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have hm : 0 ≤ mNet χ (-nH) nB := by rwa [← nbar_eq]
  refine ⟨?_, fun θH θB h => ?_, fun h => ?_, fun h => ?_⟩
  · have := optPolicy_isTagOptimum hχ0 hχ1 hH hB hb hc
    rwa [optPolicy_of_nonneg hm] at this
  · obtain ⟨h1, -, h3⟩ := optimum_gap hχ0 hχ1 hH hB hb hc h
    rw [effA_of_nonneg hm] at h1
    exact ⟨h1, h3⟩
  · rw [gainTags_eq hχ0 hχ1 hH hB hb hc]; exact tagValue_mnonneg_inner hα hb hc hm h
  · rw [gainTags_eq hχ0 hχ1 hH hB hb hc]; exact tagValue_mnonneg_outer hα hb hc hm (not_le.mp h).le

/-- **S9.3(ii), second case, `n̄ < 0`.** The only optimal policy is `θ_H = 0`, `θ_B = min{1, s_B g/χ}`, and `V_C` has
the two printed forms. -/
theorem supp_S9_3_ii_neg {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (hn : nbar χ nH nB < 0) :
    (∀ θH θB, IsTagOptimum χ nH nB b c θH θB ↔ θH = 0 ∧ θB = min 1 (sB χ nB*gR nH b c/χ)) ∧
    (sB χ nB*gR nH b c ≤ χ → gainTags χ nH nB b c = sB χ nB^2*gR nH b c/(2*χ)) ∧
    (¬ sB χ nB*gR nH b c ≤ χ → gainTags χ nH nB b c = sB χ nB-χ/(2*gR nH b c)) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have hm : mNet χ (-nH) nB < 0 := by rwa [← nbar_eq]
  have e : sB χ nB*gR nH b c/χ = sBen χ nB/χ*gR nH b c := by rw [sB_eq]; ring
  refine ⟨fun θH θB => ⟨fun h => ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := optimum_gap hχ0 hχ1 hH hB hb hc h
    rw [effA_of_neg hm, h2 hn, sub_zero] at h1
    exact ⟨h2 hn, by rw [h1, e]⟩
  · rintro ⟨rfl, rfl⟩
    have := optPolicy_isTagOptimum hχ0 hχ1 hH hB hb hc
    rw [optPolicy_of_neg hm] at this
    rw [e]; exact this
  · rw [gainTags_eq hχ0 hχ1 hH hB hb hc]; exact tagValue_mneg_inner hχ0 hα hb hc hm h
  · rw [gainTags_eq hχ0 hχ1 hH hB hb hc]; exact tagValue_mneg_outer hχ0 hα hb hc hm (not_le.mp h).le

/-- **S9.3(ii), last sentence.** At every optimal policy the share routed is strictly between `0` and `1`; when the gap
is interior it is `α/(2α+b)` for `n̄ ≥ 0` and `s_B/(χ(2α+b))` for `n̄ < 0`. Neither contains `c_R`. -/
theorem supp_S9_3_ii_share {χ nH nB b c θH θB z : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) (h : IsTagOptimum χ nH nB b c θH θB) (hz : IsRoute b c θH θB z) :
    z ∈ Ioo (0:ℝ) 1 ∧
    (0 ≤ nbar χ nH nB → -nH*gR nH b c ≤ 1 → z = -nH/(2*(-nH)+b)) ∧
    (nbar χ nH nB < 0 → sB χ nB*gR nH b c ≤ χ → z = sB χ nB/(χ*(2*(-nH)+b))) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have hs := optimum_share hχ0 hχ1 hH hB hb hc h hz
  have hs' := hiding_share_eq (nB := nB) hχ0 hα hb hc
  have e : z = zStar b c (optPolicy χ (-nH) nB b c).1 (optPolicy χ (-nH) nB b c).2 := by rw [hs, hs']; rfl
  rw [e, nbar_eq]
  exact ⟨⟨opt_hiding_share_pos hχ0 hχ1 hα hB hb hc, opt_hiding_share_lt_one hχ0 hα hb hc⟩,
    fun hm h1 => hiding_share_mnonneg_inner hχ0 hα hb hc hm h1,
    fun hm h1 => hiding_share_mneg_inner hχ0 hα hb hc hm h1⟩

/-- An optimal policy and a best response to it exist. -/
theorem supp_S9_3_optimum_exists {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) : ∃ θH θB z, IsTagOptimum χ nH nB b c θH θB ∧ IsRoute b c θH θB z := by
  have h := optPolicy_isTagOptimum hχ0 hχ1 hH hB hb hc
  exact ⟨_, _, _, h, (isRoute_iff hb hc h.1.2.1 _).mpr rfl⟩

/-- **S9.3(iii), first sentence.** `V_C` is continuous and strictly increasing on `(0, ∞)`, tends to `0` and to
`V_A = s_B - max{0, n̄}`, and is below `V_A`; and `V_A` is the gain of the audit trail. -/
theorem supp_S9_3_iii_shape {χ nH nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB) (hb : 0 < b) :
    ContinuousOn (fun c => gainTags χ nH nB b c) (Ioi 0) ∧ StrictMonoOn (fun c => gainTags χ nH nB b c) (Ioi 0) ∧
    Tendsto (fun c => gainTags χ nH nB b c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun c => gainTags χ nH nB b c) atTop (𝓝 (sB χ nB-max 0 (nbar χ nH nB))) ∧
    (∀ c, 0 < c → gainTags χ nH nB b c < sB χ nB-max 0 (nbar χ nH nB)) ∧
    ∀ c, gainAudit χ nH nB c = sB χ nB-max 0 (nbar χ nH nB) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have e : EqOn (fun c => tagValue χ (-nH) nB b c) (fun c => gainTags χ nH nB b c) (Ioi 0) :=
    fun c hc => (gainTags_eq hχ0 hχ1 hH hB hb hc).symm
  rw [← auditValue_eq]
  refine ⟨(tagValue_continuousOn hα hb).congr e.symm, (tagValue_strictMonoOn hχ0 hχ1 hα hB hb).congr e, ?_, ?_,
    fun c hc => ?_, fun c => ?_⟩
  · exact (tagValue_tendsto_zero hχ0 hα hb).congr' (eventually_mem_nhdsWithin.mono e)
  · exact (tagValue_tendsto_audit hχ0 hχ1 hα hB hb).congr' ((eventually_gt_atTop 0).mono e)
  · rw [gainTags_eq hχ0 hχ1 hH hB hb hc]; exact tagValue_lt_audit hχ0 hχ1 hα hB hb hc
  · rw [auditValue_eq]; exact gainAudit_eq c hχ0 hχ1 hH hB

/-- The audit trail strictly dominates exactly when `F_A - F_C < V_A - V_C(c_R)`. -/
theorem auditDominates_iff (χ nH nB b c FA FC : ℝ) :
    AuditDominates χ nH nB b c FA FC ↔ FA-FC < gainAudit χ nH nB c-gainTags χ nH nB b c := by
  unfold AuditDominates gainAudit gainTags
  constructor <;> intro h <;> linarith

/-- **S9.3(iii), fixed costs.** The trail strictly dominates if (and only if) `F_A - F_C < V_A - V_C(c_R)`. For
`0 < F_A - F_C < V_A` there is exactly one `c* > 0` such that it dominates exactly for `c_R < c*`. At zero incremental
cost it dominates for every `c_R > 0`; for `F_A - F_C ≥ V_A` for none. -/
theorem supp_S9_3_iii_costs {χ nH nB b FA FC : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) :
    (∀ c, 0 < c → (AuditDominates χ nH nB b c FA FC ↔
      FA-FC < sB χ nB-max 0 (nbar χ nH nB)-gainTags χ nH nB b c)) ∧
    (0 < FA-FC → FA-FC < sB χ nB-max 0 (nbar χ nH nB) →
      ∃! cut : ℝ, 0 < cut ∧ ∀ c, 0 < c → (AuditDominates χ nH nB b c FA FC ↔ c < cut)) ∧
    (FA-FC = 0 → ∀ c, 0 < c → AuditDominates χ nH nB b c FA FC) ∧
    (sB χ nB-max 0 (nbar χ nH nB) ≤ FA-FC → ∀ c, 0 < c → ¬ AuditDominates χ nH nB b c FA FC) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have hiff (c : ℝ) : AuditDominates χ nH nB b c FA FC ↔
      FA-FC < sB χ nB-max 0 (nbar χ nH nB)-gainTags χ nH nB b c := by
    rw [auditDominates_iff, gainAudit_eq c hχ0 hχ1 hH hB]
  obtain ⟨-, hmono, -, -, hlt, -⟩ := supp_S9_3_iii_shape hχ0 hχ1 hH hB hb
  refine ⟨fun c _ => hiff c, fun h0 h1 => ?_, fun h0 c hc => ?_, fun h0 c hc => ?_⟩
  · rw [← auditValue_eq] at h1 hiff
    obtain ⟨cut, ⟨hcut, hval⟩, -⟩ := cutoff_existsUnique hχ0 hχ1 hα hB hb h0 h1
    have hP : ∀ c, 0 < c → (AuditDominates χ nH nB b c FA FC ↔ c < cut) := fun c hc => by
      rw [hiff c, ← hmono.lt_iff_lt (mem_Ioi.mpr hc) (mem_Ioi.mpr hcut)]
      rw [gainTags_eq hχ0 hχ1 hH hB hb hcut]
      constructor <;> intro h <;> linarith
    refine ⟨cut, ⟨hcut, hP⟩, ?_⟩
    rintro cut' ⟨hcut', hP'⟩
    apply le_antisymm
    · by_contra h
      have h2 := (hP' _ hcut).mpr (not_le.mp h)
      exact lt_irrefl _ ((hP _ hcut).mp h2)
    · by_contra h
      have h2 := (hP _ hcut').mpr (not_le.mp h)
      exact lt_irrefl _ ((hP' _ hcut').mp h2)
  · rw [hiff, h0]; have := hlt c hc; linarith
  · rw [hiff]
    have := tagValue_pos hχ0 hχ1 hα hB hb hc
    rw [← gainTags_eq hχ0 hχ1 hH hB hb hc] at this
    linarith

/-! ### Proposition S22.1 -/

/-- **S22.1(i).** The best response, and a share strictly between `0` and `1` at every optimal policy. -/
theorem supp_S22_1_i {χ nH nB b c : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    (∀ θH θB z, TagPolicy θH θB → (IsRoute b c θH θB z ↔ z = min 1 (b*(θB-θH)/c))) ∧
    (∃ θH θB, IsTagOptimum χ nH nB b c θH θB) ∧
    ∀ θH θB z, IsTagOptimum χ nH nB b c θH θB → IsRoute b c θH θB z → z ∈ Ioo (0:ℝ) 1 :=
  ⟨fun _ _ z hp => isRoute_iff hb hc hp.2.1 z, ⟨_, _, optPolicy_isTagOptimum hχ0 hχ1 hH hB hb hc⟩,
    fun _ _ _ h hz => (supp_S9_3_ii_share hχ0 hχ1 hH hB hb hc h hz).1⟩

/-- **S22.1(ii).** `V_C` is continuous, strictly increasing, with the two limits, and below `V_A`. -/
theorem supp_S22_1_ii {χ nH nB b : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB) (hb : 0 < b) :
    ContinuousOn (fun c => gainTags χ nH nB b c) (Ioi 0) ∧ StrictMonoOn (fun c => gainTags χ nH nB b c) (Ioi 0) ∧
    Tendsto (fun c => gainTags χ nH nB b c) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun c => gainTags χ nH nB b c) atTop (𝓝 ((1-χ)*nB-max 0 (χ*nH+(1-χ)*nB))) ∧
    (∀ c, 0 < c → gainTags χ nH nB b c < (1-χ)*nB-max 0 (χ*nH+(1-χ)*nB)) ∧
    ∀ c, gainAudit χ nH nB c = (1-χ)*nB-max 0 (χ*nH+(1-χ)*nB) := supp_S9_3_iii_shape hχ0 hχ1 hH hB hb

/-- **S22.1(iii).** Dominance exactly when `F_A - F_C < V_A - V_C(c_R)`; always at zero incremental cost. -/
theorem supp_S22_1_iii {χ nH nB b c FA FC : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hb : 0 < b) (hc : 0 < c) :
    (AuditDominates χ nH nB b c FA FC ↔ FA-FC < gainAudit χ nH nB c-gainTags χ nH nB b c) ∧
    (FA = FC → AuditDominates χ nH nB b c FA FC) :=
  ⟨auditDominates_iff .., fun h => (supp_S9_3_iii_costs hχ0 hχ1 hH hB hb).2.2.1 (sub_eq_zero.mpr h) c hc⟩

end Paper1Revision95E
