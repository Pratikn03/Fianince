import Proofs.Formal.V77_PilotFull

/-!
# Online Supplement Theorem `thm:pilot_full` (iv): when dealers reprice

An equilibrium with population `M` and root `D` is the paper's closed loop with persistence `ā/D`, impact `κ₋(D)/D` and
population `Υ_D M` (Technical Appendix `thm:eqreduced`(i)); its passive record is the stationary record of that loop.

* `kLow_solves`, `phi_zero`: `κ₋(D)` solves the dealers' condition, and `φ₀ = 1 + ā - D`.
* `new_budget`: the pilot record estimates the new effective budget by the sum of its fitted coefficients.
* `removed_moments`: the displayed identity.
* `plain_difference`: what the plain before-minus-during difference misses.
* `moments_rate`: the removed groups' effective moments at rate `(log T) T^(-γ/2)`.

Differences from print.  The reduced form is the definition of the pilot's record, not a conclusion.  The hypotheses are
those of `n:eqcut`(iv) that concern the pre-cut root; the slope condition and the lower bound on the population weight
are not needed.  Any root in the stated range is allowed, not only the principal one.  The news variance is arbitrary.
-/

namespace V77Pilot

open Finset MeasureTheory ProbabilityTheory V77Price V77Cost V77Passive V77Lags
open scoped NNReal ENNReal

/-- Dealer primitives `(ā, A, σ_F, σ_ξ)`, the bound `r̄` on memories, and the margin `μ`. -/
structure Prim (ab A sF sx rbar mu : ℝ) : Prop where
  ab0 : 0 ≤ ab
  A0 : 0 < A
  sF0 : 0 < sF
  sx0 : 0 < sx
  r0 : 0 < rbar
  mu0 : 0 < mu
  z1 : rbar + mu < 1

/-- `max(D_min, r̄) + μ`, with `D_min = ā + 2Aσ_Fσ_ξ`. -/
noncomputable def lowD (ab A sF sx rbar mu : ℝ) : ℝ := max (ab + 2 * A * sF * sx) rbar + mu

/-- `(D - ā)² - 4A²σ_F²σ_ξ²`. -/
noncomputable def disc (ab A sF sx D : ℝ) : ℝ := (D - ab) ^ 2 - 4 * A ^ 2 * sF ^ 2 * sx ^ 2

/-- The low-impact root `κ₋(D)`. -/
noncomputable def kLow (ab A sF sx D : ℝ) : ℝ := D * ((D - ab) - √(disc ab A sF sx D)) / (2 * A * sx ^ 2)

/-- Effective impact `κ* = κ₋(D)/D`. -/
noncomputable def kEff (ab A sF sx D : ℝ) : ℝ := kLow ab A sF sx D / D

/-- `Υ_D(r) = (D - ā)/(D - r)`. -/
noncomputable def Ups (ab D r : ℝ) : ℝ := (D - ab) / (D - r)

/-- The effective population `Υ_D M`. -/
noncomputable def effPop (ab D : ℝ) (M : ℝ →₀ ℝ) : ℝ →₀ ℝ :=
  Finsupp.onFinset M.support (fun r => Ups ab D r * M r) fun r hr => by
    rw [Finsupp.mem_support_iff]; exact right_ne_zero_of_mul hr

/-- Lag coefficients of the pricing error at root `D`. -/
noncomputable def phi (ab A sF sx : ℝ) (M : ℝ →₀ ℝ) (D : ℝ) : ℕ → ℝ :=
  coef (ab / D) (kEff ab A sF sx D) (effPop ab D M)

/-- Effective budget at root `D`. -/
noncomputable def effBudget (ab A sF sx : ℝ) (M : ℝ →₀ ℝ) (D : ℝ) : ℝ :=
  budget (ab / D) (kEff ab A sF sx D) (effPop ab D M)

/-- `D` is a low-impact equilibrium root for `M` in the range of `n:eqcut`(iv): `D = 1 - κ₋(D) S_M(D)`. -/
structure Eqm (ab A sF sx rbar mu m Wbar : ℝ) (M : ℝ →₀ ℝ) (D : ℝ) : Prop where
  weight : ∀ r, 0 ≤ M r
  rate : ∀ r ∈ M.support, 0 ≤ r ∧ r ≤ rbar
  mass : (M.sum fun _ w => w) ≤ Wbar
  low : lowD ab A sF sx rbar mu ≤ D
  root : D = 1 - kLow ab A sF sx D * M.sum fun r w => w / (D - r)
  stable : effBudget ab A sF sx M D ≤ 1 - m

variable {ab A sF sx rbar mu : ℝ}

lemma low_facts (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) :
    rbar + mu ≤ D ∧ mu ≤ D ∧ mu ≤ D - ab ∧ mu ^ 2 ≤ disc ab A sF sx D := by
  have h1 := le_max_left (ab + 2 * A * sF * sx) rbar
  have h2 := le_max_right (ab + 2 * A * sF * sx) rbar
  have hc : 0 < 2 * A * sF * sx := by have := h.A0; have := h.sF0; have := h.sx0; positivity
  have h0 := h.r0
  have hm := h.mu0
  unfold lowD at hD
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h3 : 2 * A * sF * sx + mu ≤ D - ab := by linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  unfold disc
  nlinarith

lemma sqrt_lt (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) :
    √(disc ab A sF sx D) < D - ab := by
  obtain ⟨-, -, h3, -⟩ := low_facts h hD
  rw [Real.sqrt_lt' (h.mu0.trans_le h3)]
  have := h.A0; have := h.sF0; have := h.sx0
  unfold disc
  have : 0 < 4 * A ^ 2 * sF ^ 2 * sx ^ 2 := by positivity
  linarith

lemma kLow_pos (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) : 0 < kLow ab A sF sx D := by
  have h1 := sqrt_lt h hD
  have h2 := h.mu0.trans_le (low_facts h hD).2.1
  have := h.A0; have := h.sx0
  unfold kLow
  exact div_pos (mul_pos h2 (by linarith)) (by positivity)

/-- `κ₋(D)` solves the dealers' condition `κ(D - ā) = A (σ_F² + κ²σ_ξ²/D²) D` of `thm:inventory`(i). -/
theorem kLow_solves (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) :
    kLow ab A sF sx D * (D - ab) = A * (sF ^ 2 + kLow ab A sF sx D ^ 2 * sx ^ 2 / D ^ 2) * D := by
  obtain ⟨-, h2, -, h4⟩ := low_facts h hD
  have hD0 : D ≠ 0 := (h.mu0.trans_le h2).ne'
  have := h.A0.ne'; have := h.sx0.ne'
  have hs := Real.sq_sqrt ((sq_nonneg mu).trans h4)
  unfold kLow
  set s := √(disc ab A sF sx D)
  unfold disc at hs
  field_simp
  linear_combination (-1 : ℝ) * hs

lemma inv_kEff (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) :
    1 / kEff ab A sF sx D = ((D - ab) + √(disc ab A sF sx D)) / (2 * A * sF ^ 2) := by
  obtain ⟨-, h2, -, h4⟩ := low_facts h hD
  have hD0 : D ≠ 0 := (h.mu0.trans_le h2).ne'
  have := h.A0.ne'; have := h.sx0.ne'; have := h.sF0.ne'
  have hs := Real.sq_sqrt ((sq_nonneg mu).trans h4)
  have hlt := sqrt_lt h hD
  unfold kEff kLow
  set s := √(disc ab A sF sx D)
  unfold disc at hs
  have : D - ab - s ≠ 0 := by linarith
  field_simp
  linear_combination hs

lemma kEff_pos (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) : 0 < kEff ab A sF sx D :=
  div_pos (kLow_pos h hD) (h.mu0.trans_le (low_facts h hD).2.1)

lemma kEff_le (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) (hD1 : D ≤ 1) :
    kEff ab A sF sx D ≤ 1 / (2 * A * sx ^ 2) := by
  have hD0 := h.mu0.trans_le (low_facts h hD).2.1
  have := h.A0; have := h.sx0
  have hs := Real.sqrt_nonneg (disc ab A sF sx D)
  have : kEff ab A sF sx D = ((D - ab) - √(disc ab A sF sx D)) / (2 * A * sx ^ 2) := by
    unfold kEff kLow; field_simp
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith [h.ab0]) (by positivity)

lemma inv_kEff_le (h : Prim ab A sF sx rbar mu) {D : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) (hD1 : D ≤ 1) :
    1 / kEff ab A sF sx D ≤ 1 / (A * sF ^ 2) := by
  have := h.A0; have := h.sF0
  rw [inv_kEff h hD, show 1 / (A * sF ^ 2) = 2 / (2 * A * sF ^ 2) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith [sqrt_lt h hD, h.ab0]) (by positivity)

lemma inv_kEff_lip (h : Prim ab A sF sx rbar mu) {D E : ℝ} (hD : lowD ab A sF sx rbar mu ≤ D) (hD1 : D ≤ 1)
    (hE : lowD ab A sF sx rbar mu ≤ E) (hE1 : E ≤ 1) :
    |1 / kEff ab A sF sx D - 1 / kEff ab A sF sx E| ≤ (1 + 1 / mu) / (2 * A * sF ^ 2) * |D - E| := by
  have := h.A0; have := h.sF0; have hm := h.mu0
  obtain ⟨-, -, d3, d4⟩ := low_facts h hD
  obtain ⟨-, -, e3, e4⟩ := low_facts h hE
  rw [inv_kEff h hD, inv_kEff h hE, ← sub_div, abs_div, abs_of_pos (show 0 < 2 * A * sF ^ 2 by positivity),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have s1 : mu ≤ √(disc ab A sF sx D) := Real.le_sqrt_of_sq_le d4
  have s2 : mu ≤ √(disc ab A sF sx E) := Real.le_sqrt_of_sq_le e4
  have q1 := Real.sq_sqrt ((sq_nonneg mu).trans d4)
  have q2 := Real.sq_sqrt ((sq_nonneg mu).trans e4)
  set s := √(disc ab A sF sx D)
  set t := √(disc ab A sF sx E)
  have key : (s - t) * (s + t) = (D - E) * (D + E - 2 * ab) := by unfold disc at q1 q2; linear_combination q1 - q2
  have h5 : |s - t| ≤ 1 / mu * |D - E| := by
    have h6 : |s - t| * (s + t) = |D - E| * (D + E - 2 * ab) := by
      rw [← abs_of_pos (show 0 < s + t by linarith), ← abs_mul, key, abs_mul,
        abs_of_pos (show 0 < D + E - 2 * ab by linarith)]
    have h7 : |s - t| * (2 * mu) ≤ |s - t| * (s + t) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h8 : |D - E| * (D + E - 2 * ab) ≤ |D - E| * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [h.ab0]) (abs_nonneg _)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]; linarith
  calc |D - ab + s - (E - ab + t)| = |(D - E) + (s - t)| := by congr 1; ring
    _ ≤ |D - E| + |s - t| := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ### The effective population -/

lemma effPop_apply (D : ℝ) (M : ℝ →₀ ℝ) (r : ℝ) : effPop ab D M r = Ups ab D r * M r := rfl

lemma effPop_add (D : ℝ) (M N : ℝ →₀ ℝ) : effPop ab D (M + N) = effPop ab D M + effPop ab D N := by
  ext r; simp only [effPop_apply, Finsupp.add_apply]; ring

lemma effPop_sum (D : ℝ) (M : ℝ →₀ ℝ) (f : ℝ → ℝ) :
    ((effPop ab D M).sum fun r w => w * f r) = M.sum fun r w => Ups ab D r * w * f r := by
  unfold effPop
  rw [Finsupp.onFinset_sum _ fun _ => zero_mul _]; rfl

/-- Nonnegative, memories in `[0, r̄]`, total at most `W`. -/
structure Pop (rbar W : ℝ) (N : ℝ →₀ ℝ) : Prop where
  weight : ∀ r, 0 ≤ N r
  rate : ∀ r ∈ N.support, 0 ≤ r ∧ r ≤ rbar
  mass : (N.sum fun _ w => w) ≤ W

lemma Pop.bound {W B : ℝ} {N : ℝ →₀ ℝ} (h : Pop rbar W N) (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → r ≤ rbar → |f r| ≤ B) : |N.sum fun r w => w * f r| ≤ W * B := by
  unfold Finsupp.sum
  calc _ ≤ ∑ r ∈ N.support, |N r * f r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ N.support, N r * B := sum_le_sum fun r hr => by
        rw [abs_mul, abs_of_nonneg (h.weight r)]
        exact mul_le_mul_of_nonneg_left (hf r (h.rate r hr).1 (h.rate r hr).2) (h.weight r)
    _ = (N.sum fun _ w => w) * B := by rw [← sum_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right h.mass hB

lemma effPop_pop (h : Prim ab A sF sx rbar mu) {W D : ℝ} {M : ℝ →₀ ℝ} (hM : Pop rbar W M)
    (hD : lowD ab A sF sx rbar mu ≤ D) (hD1 : D ≤ 1) : Pop rbar (W / mu) (effPop ab D M) := by
  obtain ⟨h1, h2, h3, -⟩ := low_facts h hD
  have hm := h.mu0
  have hU : ∀ r ≤ rbar, 0 ≤ Ups ab D r ∧ Ups ab D r ≤ 1 / mu := fun r hr => by
    have h4 : mu ≤ D - r := by linarith
    unfold Ups
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_div₀ zero_le_one (by linarith [h.ab0]) hm h4⟩
  have hs : ∀ r ∈ (effPop ab D M).support, r ∈ M.support := fun r hr => by
    rw [Finsupp.mem_support_iff, effPop_apply] at hr
    rw [Finsupp.mem_support_iff]; exact right_ne_zero_of_mul hr
  refine ⟨fun r => ?_, fun r hr => hM.rate r (hs r hr), ?_⟩
  · rw [effPop_apply]
    by_cases hr : r ∈ M.support
    · exact mul_nonneg (hU r (hM.rate r hr).2).1 (hM.weight r)
    · rw [Finsupp.notMem_support_iff.1 hr, mul_zero]
  · have e := effPop_sum (ab := ab) D M fun _ => 1
    simp only [mul_one] at e
    rw [e]
    calc _ ≤ ∑ r ∈ M.support, 1 / mu * M r := sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_right (hU r (hM.rate r hr).2).2 (hM.weight r)
      _ = 1 / mu * M.sum fun _ w => w := by rw [← mul_sum]; rfl
      _ ≤ 1 / mu * W := mul_le_mul_of_nonneg_left hM.mass (by positivity)
      _ = _ := by ring

section eqm
variable {m Wbar : ℝ} {M : ℝ →₀ ℝ} {D : ℝ}

lemma Eqm.pop (he : Eqm ab A sF sx rbar mu m Wbar M D) : Pop rbar Wbar M := ⟨he.weight, he.rate, he.mass⟩

lemma Eqm.le_one (h : Prim ab A sF sx rbar mu) (he : Eqm ab A sF sx rbar mu m Wbar M D) : D ≤ 1 := by
  have h1 := (low_facts h he.low).1
  have h2 : 0 ≤ M.sum fun r w => w / (D - r) :=
    sum_nonneg fun r hr => div_nonneg (he.weight r) (by linarith [(he.rate r hr).2, h.mu0])
  have h3 := mul_nonneg (kLow_pos h he.low).le h2
  linarith [he.root]

/-- `φ₀ = 1 + ā - D`: the first autoregressive coefficient identifies the root. -/
theorem phi_zero (h : Prim ab A sF sx rbar mu) (he : Eqm ab A sF sx rbar mu m Wbar M D) :
    phi ab A sF sx M D 0 = 1 + ab - D := by
  have hD0 : D ≠ 0 := (h.mu0.trans_le (low_facts h he.low).2.1).ne'
  have e : kern (effPop ab D M) 0 = (D - ab) * M.sum fun r w => w / (D - r) := by
    unfold kern
    rw [effPop_sum]
    unfold Finsupp.sum
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by unfold Ups; ring
  have h1 : kLow ab A sF sx D * M.sum (fun r w => w / (D - r)) = 1 - D := by linarith [he.root]
  unfold phi coef
  rw [ite_eq_left rfl, e]
  unfold kEff
  field_simp
  linear_combination (D - ab) * h1

/-- The reduced form is in the class of `V77_LagCoefGeneral`, with a constant free of the population. -/
lemma Eqm.inClass (h : Prim ab A sF sx rbar mu) (hm : 0 < m) (he : Eqm ab A sF sx rbar mu m Wbar M D) :
    Admissible (ab / D) (kEff ab A sF sx D) (effPop ab D M) ∧
      InClass m rbar (1 / (2 * A * sx ^ 2) * (Wbar / mu) / (1 - rbar)) (phi ab A sF sx M D)
        (effBudget ab A sF sx M D) := by
  have hD0 : 0 < D := h.mu0.trans_le (low_facts h he.low).2.1
  have hp := effPop_pop h he.pop he.low (he.le_one h)
  have hr1 : rbar < 1 := by linarith [h.z1, h.mu0]
  have hA : Admissible (ab / D) (kEff ab A sF sx D) (effPop ab D M) :=
    ⟨div_nonneg h.ab0 hD0.le, kEff_pos h he.low, fun r hr => ⟨(hp.rate r hr).1, (hp.rate r hr).2.trans_lt hr1⟩,
      hp.weight, by have := he.stable; unfold effBudget at this; linarith⟩
  have h1 := inClass_coef hA h.r0 hr1 (fun r hr => (hp.rate r hr).2) hp.mass he.stable
  refine ⟨hA, h1.l1, h1.sum, fun L hL N => (h1.tail L hL N).trans ?_⟩
  have hW : 0 ≤ Wbar / mu := (sum_nonneg fun r _ => hp.weight r).trans hp.mass
  have := h.r0
  have h1r : 0 < 1 - rbar := by linarith
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (kEff_le h he.low (he.le_one h)) hW) h1r.le) (by positivity)

end eqm

/-- **(iv), the new budget.**  A pilot record of `T ≥ C ε⁻² β⁻¹ log²(1/ε)` dates gives the new effective budget to
accuracy `ε`, with probability at least `1 - 2β`, as the sum of its fitted coefficients.  `C, ε₀` and the number of lags
do not depend on the population. -/
theorem new_budget (h : Prim ab A sF sx rbar mu) {m Wbar : ℝ} (hm : 0 < m) (hW : 0 < Wbar) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ L : ℕ, ∀ β, 0 < β → β ≤ 1 → ∀ T : ℕ,
      C * (1 / ε ^ 2) * (1 / β) * Real.log (1 / ε) ^ 2 ≤ T → ∀ MS D', Eqm ab A sF sx rbar mu m Wbar MS D' →
      ∀ v : ℝ≥0, v ≠ 0 → passiveLaw (phi ab A sF sx MS D') v T
        {x | ¬ |budgetHat L T x - effBudget ab A sF sx MS D'| ≤ ε} ≤ ENNReal.ofReal (2 * β) := by
  have hr1 : rbar < 1 := by linarith [h.z1, h.mu0]
  have h1r : 0 < 1 - rbar := by linarith
  have := h.A0; have := h.sx0; have := h.mu0
  obtain ⟨C, ε₀, hC, hε₀, -, H⟩ := coef_len hm h.r0 hr1 (Q := 1 / (2 * A * sx ^ 2) * (Wbar / mu) / (1 - rbar))
    (by positivity)
  refine ⟨C, ε₀, hC, hε₀, fun ε hε hε1 => ⟨lagsE rbar ε, fun β hβ hβ1 T hT MS D' he v hv => ?_⟩⟩
  refine (measure_mono ?_).trans (H ε hε hε1 β hβ hβ1 T hT _ _ (he.inClass h hm).2 v hv)
  intro x hx hg
  exact hx hg.2

/-! ### The identity -/

/-- `∫ r^j/(x - r) dN`. -/
noncomputable def res (N : ℝ →₀ ℝ) (j : ℕ) (x : ℝ) : ℝ := N.sum fun r w => w * (r ^ j / (x - r))

lemma res_hasSum {W : ℝ} {N : ℝ →₀ ℝ} (hN : Pop rbar W N) (j : ℕ) {x : ℝ} (hx : rbar < x) :
    HasSum (fun n : ℕ => kern N (j + n) / x ^ (n + 1)) (res N j x) := by
  unfold kern res Finsupp.sum
  simp only [sum_div]
  refine hasSum_sum fun r hr => ?_
  obtain ⟨h0, h1⟩ := hN.rate r hr
  have hx0 : 0 < x := by linarith
  have h2 : r / x < 1 := by rw [div_lt_one hx0]; linarith
  have h3 := (hasSum_geometric_of_lt_one (div_nonneg h0 hx0.le) h2).mul_left (N r * r ^ j / x)
  have h4 : x - r ≠ 0 := by linarith
  convert h3 using 1
  · funext n; rw [div_pow, pow_add, pow_succ]; field_simp
  · rw [show 1 - r / x = (x - r) / x by field_simp, inv_div]; field_simp

/-- Retained groups: their moments under `Υ_D` from those under `Υ_{D'}`. -/
lemma retained_moment {W D D' : ℝ} {MS : ℝ →₀ ℝ} (hM : Pop rbar W MS) (hD : rbar < D) (hD' : rbar < D') (ha : ab < D')
    (j : ℕ) : kern (effPop ab D MS) j =
      (D - ab) / (D' - ab) * (kern (effPop ab D' MS) j + (D' - D) * res (effPop ab D' MS) j D) := by
  unfold kern res
  rw [effPop_sum, effPop_sum, effPop_sum]
  unfold Finsupp.sum
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h1 := (hM.rate r hr).2
  have a1 : D - r ≠ 0 := by linarith
  have a2 : D' - r ≠ 0 := by linarith
  have a3 : D' - ab ≠ 0 := by linarith
  unfold Ups
  field_simp
  ring

/-- **(iv), the displayed identity**, with convergence of the series. -/
theorem removed_moments (h : Prim ab A sF sx rbar mu) {m Wbar D D' : ℝ} {MR MS : ℝ →₀ ℝ}
    (he : Eqm ab A sF sx rbar mu m Wbar (MR + MS) D) (he' : Eqm ab A sF sx rbar mu m Wbar MS D') (j : ℕ) :
    Summable (fun n : ℕ => kern (effPop ab D' MS) (j + n) / D ^ (n + 1)) ∧
    kern (effPop ab D MR) j = kern (effPop ab D (MR + MS)) j - (D - ab) / (D' - ab) *
      (kern (effPop ab D' MS) j + (D' - D) * ∑' n : ℕ, kern (effPop ab D' MS) (j + n) / D ^ (n + 1)) := by
  obtain ⟨d1, -, -, -⟩ := low_facts h he.low
  obtain ⟨e1, -, e3, -⟩ := low_facts h he'.low
  have hm := h.mu0
  have hs := res_hasSum (effPop_pop h he'.pop he'.low (he'.le_one h)) j (show rbar < D by linarith)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, ← retained_moment he'.pop (by linarith) (by linarith) (by linarith), effPop_add, kern_add]
  ring

/-- **(iv), the plain difference.**  Before minus during misses the removed groups' effective moment by the term shown.
It vanishes when the root does not move or every retained memory equals `ā`, and in general not otherwise. -/
theorem plain_difference {W D D' : ℝ} {MR MS : ℝ →₀ ℝ} (hM : Pop rbar W MS) (hD : rbar < D) (hD' : rbar < D') (j : ℕ) :
    kern (effPop ab D (MR + MS)) j - kern (effPop ab D' MS) j - kern (effPop ab D MR) j =
      (D' - D) * MS.sum fun r w => w * ((r - ab) * r ^ j / ((D - r) * (D' - r))) := by
  rw [effPop_add, kern_add]
  unfold kern
  rw [effPop_sum D MS, effPop_sum D' MS]
  unfold Finsupp.sum
  have e : ∀ x y z : ℝ, x + y - z - x = y - z := fun x y z => by ring
  rw [e, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  have h1 := (hM.rate r hr).2
  have a1 : D - r ≠ 0 := by linarith
  have a2 : D' - r ≠ 0 := by linarith
  unfold Ups
  field_simp
  ring

/-! ### The estimator -/

/-- Estimated root: `1 + ā - φ̂₀` projected on `[max(D_min, r̄) + μ, 1]`. -/
noncomputable def rootHat (ab lo : ℝ) (p : ℕ → ℝ) : ℝ := max lo (min (1 + ab - p 0) 1)

/-- Estimated effective tap from fitted coefficients `p`. -/
noncomputable def effTap (ab A sF sx lo : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p j - if j = 0 then ab / rootHat ab lo p else 0) * (1 / kEff ab A sF sx (rootHat ab lo p))

/-- Estimated effective moment of the removed groups: the identity with fitted coefficients `p` (before) and `q` (during)
and the series cut after `J` terms. -/
noncomputable def momHat (ab A sF sx lo : ℝ) (p q : ℕ → ℝ) (J j : ℕ) : ℝ :=
  effTap ab A sF sx lo p j - (rootHat ab lo p - ab) / (rootHat ab lo q - ab) *
    (effTap ab A sF sx lo q j + (rootHat ab lo q - rootHat ab lo p) *
      ∑ n ∈ range J, effTap ab A sF sx lo q (j + n) / rootHat ab lo p ^ (n + 1))

lemma rootHat_facts {lo D e : ℝ} {p : ℕ → ℝ} (h1 : lo ≤ D) (h2 : D ≤ 1) (h : |p 0 - (1 + ab - D)| ≤ e) :
    lo ≤ rootHat ab lo p ∧ rootHat ab lo p ≤ 1 ∧ |rootHat ab lo p - D| ≤ e := by
  unfold rootHat
  refine ⟨le_max_left _ _, max_le (h1.trans h2) (min_le_right _ _), ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 h
  rw [abs_le]
  constructor
  · have : D - e ≤ min (1 + ab - p 0) 1 := le_min (by linarith) (by linarith)
    linarith [le_max_right lo (min (1 + ab - p 0) 1)]
  · have : max lo (min (1 + ab - p 0) 1) ≤ D + e :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith

/-- Constant for a single effective tap. -/
noncomputable def cTap (A sF mu : ℝ) : ℝ := (1 + 1 / mu ^ 2) * (1 / (A * sF ^ 2)) + (1 + 1 / mu) / (2 * A * sF ^ 2)

lemma effTap_err (h : Prim ab A sF sx rbar mu) {m Wbar D e : ℝ} {M : ℝ →₀ ℝ} (hm : 0 < m)
    (he : Eqm ab A sF sx rbar mu m Wbar M D) {p : ℕ → ℝ} (h0 : |p 0 - phi ab A sF sx M D 0| ≤ e) {j : ℕ}
    (hj : |p j - phi ab A sF sx M D j| ≤ e) :
    |effTap ab A sF sx (lowD ab A sF sx rbar mu) p j - kern (effPop ab D M) j| ≤ cTap A sF mu * e := by
  have hD1 := he.le_one h
  rw [phi_zero h he] at h0
  obtain ⟨r1, r2, r3⟩ := rootHat_facts he.low hD1 h0
  set E := rootHat ab (lowD ab A sF sx rbar mu) p with hE
  have hmu := h.mu0
  have hA0 := h.A0; have hsF := h.sF0
  have he0 : 0 ≤ e := (abs_nonneg _).trans h0
  obtain ⟨-, d2, d3, -⟩ := low_facts h he.low
  obtain ⟨-, e2, e3, -⟩ := low_facts h r1
  obtain ⟨hAd, hcl⟩ := he.inClass h hm
  have hy := kEff_pos h he.low
  set y := kEff ab A sF sx D with hydef
  have hyE := kEff_pos h r1
  set k := kern (effPop ab D M) j with hk
  -- `φ_j - ā/D 1_{j=0} = y k ∈ [0, 1]`
  have hk0 : 0 ≤ k := sum_nonneg fun r hr => mul_nonneg (hAd.weight r) (pow_nonneg (hAd.rate r hr).1 _)
  have hphi : phi ab A sF sx M D j = (if j = 0 then ab / D else 0) + y * k := rfl
  have hyk : y * k ≤ 1 := by
    have h5 : phi ab A sF sx M D j ≤ effBudget ab A sF sx M D :=
      le_hasSum hcl.sum j fun i _ => coef_nonneg hAd i
    have h6 : 0 ≤ if j = 0 then ab / D else 0 := by split_ifs; exacts [hAd.a_nonneg, le_rfl]
    linarith [he.stable]
  have hyk0 : 0 ≤ y * k := mul_nonneg hy.le hk0
  have hcar : |(if j = 0 then ab / E else 0) - if j = 0 then ab / D else 0| ≤ 1 / mu ^ 2 * e := by
    split_ifs
    · have hD0 : 0 < D := by linarith
      have hE0 : 0 < E := by linarith
      rw [show ab / E - ab / D = ab / (E * D) * (D - E) by field_simp, abs_mul, abs_sub_comm D E,
        abs_of_nonneg (div_nonneg h.ab0 (by positivity))]
      refine mul_le_mul (div_le_div₀ zero_le_one (by linarith) (by positivity) ?_) r3 (abs_nonneg _) (by positivity)
      rw [sq]; exact mul_le_mul e2 d2 hmu.le hE0.le
    · simp only [sub_self, abs_zero]; positivity
  have e1 : effTap ab A sF sx (lowD ab A sF sx rbar mu) p j - k =
      ((p j - phi ab A sF sx M D j) - ((if j = 0 then ab / E else 0) - if j = 0 then ab / D else 0)) *
        (1 / kEff ab A sF sx E) + y * k * (1 / kEff ab A sF sx E - 1 / y) := by
    unfold effTap
    rw [← hE, hphi]
    have := hyE.ne'
    field_simp
    ring
  rw [e1]
  have b1 := inv_kEff_le h r1 r2
  have b2 := inv_kEff_lip h r1 r2 he.low hD1
  have b3 : 0 < 1 / kEff ab A sF sx E := by positivity
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (e + 1 / mu ^ 2 * e) * (1 / (A * sF ^ 2)) + 1 * ((1 + 1 / mu) / (2 * A * sF ^ 2) * e) := by
      rw [abs_mul, abs_mul, abs_of_pos b3, abs_of_nonneg hyk0]
      refine add_le_add (mul_le_mul ((abs_sub _ _).trans (add_le_add hj hcar)) b1 b3.le (by positivity))
        (mul_le_mul hyk (b2.trans (mul_le_mul_of_nonneg_left r3 (by positivity))) (abs_nonneg _) zero_le_one)
    _ = _ := by unfold cTap; ring

lemma pow_div_le {r x : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hmu : 0 < mu) (hx : mu ≤ x - r) (j : ℕ) :
    0 ≤ r ^ j / (x - r) ∧ r ^ j / (x - r) ≤ 1 / mu :=
  ⟨div_nonneg (pow_nonneg h0 _) (by linarith), div_le_div₀ zero_le_one (pow_le_one₀ h0 h1) hmu hx⟩

/-- The truncated series with estimated taps and an estimated point. -/
lemma series_err {W D E e : ℝ} {N : ℝ →₀ ℝ} (hN : Pop rbar W N) (hr0 : 0 < rbar) (hmu : 0 < mu) (hz : rbar + mu < 1)
    (hD : rbar + mu ≤ D) (hE : rbar + mu ≤ E) (j J : ℕ) {t : ℕ → ℝ}
    (ht : ∀ n < J, |t n - kern N (j + n)| ≤ e) (he : 0 ≤ e) :
    |∑ n ∈ range J, t n / E ^ (n + 1) - res N j D| ≤
      e * (1 / (rbar + mu)) ^ J / (1 - (rbar + mu)) + W / mu * (rbar / (rbar + mu)) ^ J + W / mu ^ 2 * |E - D| := by
  set z := rbar + mu with hzdef
  have hz0 : 0 < z := by positivity
  have hE0 : 0 < E := by linarith
  have hr1 : rbar ≤ 1 := by linarith
  have h1z : 0 < 1 - z := by linarith
  -- noise
  have a1 : |∑ n ∈ range J, (t n - kern N (j + n)) / E ^ (n + 1)| ≤ e * (1 / z) ^ J / (1 - z) := by
    have hg : ∑ n ∈ range J, 1 / z ^ (n + 1) = ((1 / z) ^ J - 1) / (1 - z) := by
      have h1 : (1 / z : ℝ) ≠ 1 := by
        intro h2; rw [div_eq_iff hz0.ne', one_mul] at h2; linarith
      have h2 := geom_sum_eq h1 J
      have h3 : ∑ n ∈ range J, 1 / z ^ (n + 1) = 1 / z * ∑ n ∈ range J, (1 / z) ^ n := by
        rw [mul_sum]; exact sum_congr rfl fun n _ => by rw [one_div_pow, pow_succ]; field_simp
      rw [h3, h2, show 1 / z - 1 = (1 - z) / z by field_simp]
      field_simp
    calc _ ≤ ∑ n ∈ range J, |(t n - kern N (j + n)) / E ^ (n + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range J, e * (1 / z ^ (n + 1)) := sum_le_sum fun n hn => by
          rw [abs_div, abs_of_pos (pow_pos hE0 _), div_eq_mul_one_div]
          exact mul_le_mul (ht n (mem_range.1 hn)) (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ hz0.le hE _)) (by positivity) he
      _ = e * (((1 / z) ^ J - 1) / (1 - z)) := by rw [← mul_sum, hg]
      _ ≤ e * ((1 / z) ^ J / (1 - z)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1z.le) he
      _ = _ := by ring
  -- truncation
  have a2 : ∑ n ∈ range J, kern N (j + n) / E ^ (n + 1) =
      res N j E - N.sum fun r w => w * (r ^ j / (E - r) * (r / E) ^ J) := by
    unfold kern res Finsupp.sum
    simp only [sum_div]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨h0, h1⟩ := hN.rate r hr
    have h2 : E - r ≠ 0 := by linarith
    have h3 : r / E ≠ 1 := by intro h4; rw [div_eq_iff hE0.ne', one_mul] at h4; exact h2 (by linarith)
    have h4 : ∑ n ∈ range J, N r * r ^ (j + n) / E ^ (n + 1) = N r * r ^ j / E * ∑ n ∈ range J, (r / E) ^ n := by
      rw [mul_sum]; exact sum_congr rfl fun n _ => by rw [div_pow, pow_add, pow_succ]; field_simp
    have h5 : r - E ≠ 0 := fun h => h2 (by linarith)
    rw [h4, geom_sum_eq h3, show r / E - 1 = (r - E) / E by field_simp]
    field_simp
    ring
  have a3 : |N.sum fun r w => w * (r ^ j / (E - r) * (r / E) ^ J)| ≤ W * (1 / mu * (rbar / z) ^ J) :=
    hN.bound (by positivity) fun r h0 h1 => by
      obtain ⟨b1, b2⟩ := pow_div_le h0 (h1.trans hr1) hmu (show mu ≤ E - r by linarith) j
      have b3 : 0 ≤ r / E := div_nonneg h0 hE0.le
      rw [abs_of_nonneg (mul_nonneg b1 (pow_nonneg b3 _))]
      exact mul_le_mul b2 (pow_le_pow_left₀ b3 (div_le_div₀ hr0.le h1 hz0 hE) _) (pow_nonneg b3 _) (by positivity)
  have a4 : |res N j E - res N j D| ≤ W * (1 / mu ^ 2 * |E - D|) := by
    have e1 : res N j E - res N j D = N.sum fun r w => w * (r ^ j / (E - r) - r ^ j / (D - r)) := by
      unfold res Finsupp.sum
      rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e1]
    refine hN.bound (by positivity) fun r h0 h1 => ?_
    have c1 : mu ≤ E - r := by linarith
    have c2 : mu ≤ D - r := by linarith
    have c3 : 0 < E - r := by linarith
    have c4 : 0 < D - r := by linarith
    rw [show r ^ j / (E - r) - r ^ j / (D - r) = r ^ j / ((E - r) * (D - r)) * (D - E) by field_simp; ring, abs_mul,
      abs_sub_comm D E, abs_of_nonneg (div_nonneg (pow_nonneg h0 _) (mul_pos c3 c4).le)]
    refine mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one (pow_le_one₀ h0 (h1.trans hr1)) (by positivity) ?_)
      (abs_nonneg _)
    rw [sq]; exact mul_le_mul c1 c2 hmu.le c3.le
  have e2 : ∑ n ∈ range J, t n / E ^ (n + 1) - res N j D = ∑ n ∈ range J, (t n - kern N (j + n)) / E ^ (n + 1) -
      (N.sum fun r w => w * (r ^ j / (E - r) * (r / E) ^ J)) + (res N j E - res N j D) := by
    have : ∑ n ∈ range J, (t n - kern N (j + n)) / E ^ (n + 1) =
        ∑ n ∈ range J, t n / E ^ (n + 1) - ∑ n ∈ range J, kern N (j + n) / E ^ (n + 1) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
    rw [this, a2]; ring
  rw [e2]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  calc _ ≤ e * (1 / z) ^ J / (1 - z) + W * (1 / mu * (rbar / z) ^ J) + W * (1 / mu ^ 2 * |E - D|) := by linarith
    _ = _ := by ring

/-- **Deterministic error of the estimated moments.** -/
theorem momHat_err (h : Prim ab A sF sx rbar mu) {m Wbar : ℝ} (hm : 0 < m) (hW : 0 < Wbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ MR MS D D', Eqm ab A sF sx rbar mu m Wbar (MR + MS) D → Eqm ab A sF sx rbar mu m Wbar MS D' →
      ∀ (p q : ℕ → ℝ) (e₀ e₁ : ℝ) (J j : ℕ), (∀ i ≤ j, |p i - phi ab A sF sx (MR + MS) D i| ≤ e₀) →
      (∀ i ≤ j + J, |q i - phi ab A sF sx MS D' i| ≤ e₁) →
      |momHat ab A sF sx (lowD ab A sF sx rbar mu) p q J j - kern (effPop ab D MR) j| ≤
        C * (e₀ + e₁ * (1 / (rbar + mu)) ^ J + (rbar / (rbar + mu)) ^ J) := by
  have hmu := h.mu0
  have hr0 := h.r0
  have hz := h.z1
  have hA0 := h.A0; have hsF := h.sF0
  set z := rbar + mu with hzdef
  have hz0 : 0 < z := by positivity
  have h1z : 0 < 1 - z := by linarith
  set c := cTap A sF mu with hc
  have hc0 : 0 < c := by rw [hc]; unfold cTap; positivity
  set W := Wbar / mu with hWdef
  have hW0 : 0 < W := by positivity
  set c1 := c / (1 - z) + W / mu + W / mu ^ 2 with hc1
  have hc10 : 0 < c1 := by positivity
  set c2 := c + c1 + 2 * (W / mu) with hc2
  have hc20 : 0 < c2 := by positivity
  set c3 := 2 / mu ^ 2 * (W + W / mu) with hc3
  have hc30 : 0 < c3 := by positivity
  refine ⟨c + 1 / mu * c2 + c3, by positivity, fun MR MS D D' he he' p q e₀ e₁ J j hp hq => ?_⟩
  have hD1 := he.le_one h
  have hD1' := he'.le_one h
  obtain ⟨d1, -, d3, -⟩ := low_facts h he.low
  obtain ⟨d1', -, d3', -⟩ := low_facts h he'.low
  have p0 := hp 0 (Nat.zero_le _)
  have q0 := hq 0 (Nat.zero_le _)
  have e00 : 0 ≤ e₀ := (abs_nonneg _).trans p0
  have e10 : 0 ≤ e₁ := (abs_nonneg _).trans q0
  obtain ⟨r1, r2, r3⟩ := rootHat_facts (ab := ab) (p := p) (e := e₀) he.low hD1 (by rw [← phi_zero h he]; exact p0)
  obtain ⟨s1, s2, s3⟩ := rootHat_facts (ab := ab) (p := q) (e := e₁) he'.low hD1' (by rw [← phi_zero h he']; exact q0)
  have tp := effTap_err h hm he p0 (hp j le_rfl)
  have tq := fun n (hn : n ≤ J) => effTap_err h hm he' q0 (hq (j + n) (by omega))
  have hN := effPop_pop h he'.pop he'.low hD1'
  have hser := series_err hN hr0 hmu hz d1 (low_facts h r1).1 j J (fun n hn => tq n hn.le) (by positivity)
  obtain ⟨g1, -, g3, -⟩ := low_facts h r1
  obtain ⟨g1', -, g3', -⟩ := low_facts h s1
  set lo := lowD ab A sF sx rbar mu
  have eq : momHat ab A sF sx lo p q J j - kern (effPop ab D MR) j =
      (effTap ab A sF sx lo p j - kern (effPop ab D (MR + MS)) j) -
      ((rootHat ab lo p - ab) / (rootHat ab lo q - ab) * (effTap ab A sF sx lo q j + (rootHat ab lo q - rootHat ab lo p) *
        ∑ n ∈ range J, effTap ab A sF sx lo q (j + n) / rootHat ab lo p ^ (n + 1)) -
      (D - ab) / (D' - ab) * (kern (effPop ab D' MS) j + (D' - D) * res (effPop ab D' MS) j D)) := by
    have h1 : kern (effPop ab D (MR + MS)) j = kern (effPop ab D MR) j + kern (effPop ab D MS) j := by
      rw [effPop_add, kern_add]
    rw [← retained_moment he'.pop (by linarith) (by linarith) (by linarith), h1]
    unfold momHat; ring
  rw [eq]
  have t0 := tq 0 (Nat.zero_le _)
  rw [add_zero] at t0
  set E := rootHat ab lo p
  set E' := rootHat ab lo q
  set k := kern (effPop ab D' MS) j
  set k' := effTap ab A sF sx lo q j
  set G := res (effPop ab D' MS) j D
  set G' := ∑ n ∈ range J, effTap ab A sF sx lo q (j + n) / E ^ (n + 1)
  set X := e₀ + e₁ * (1 / z) ^ J + (rbar / z) ^ J with hX
  have x1 : 1 ≤ (1 / z) ^ J := one_le_pow₀ (by rw [le_div_iff₀ hz0]; linarith)
  have x2 : e₁ ≤ e₁ * (1 / z) ^ J := le_mul_of_one_le_right e10 x1
  have x3 : 0 ≤ (rbar / z) ^ J := by positivity
  have x4 : e₀ ≤ X := by linarith
  have x5 : e₁ ≤ X := by linarith
  have x6 : (rbar / z) ^ J ≤ X := by linarith
  have x7 : e₁ * (1 / z) ^ J ≤ X := by linarith
  have x8 : e₀ + e₁ ≤ X := by linarith
  have X0 : 0 ≤ X := e00.trans x4
  -- size of the pieces
  have hk : |k| ≤ W := by
    have := hN.bound zero_le_one (f := fun r => r ^ j) fun r h0 h1 => by
      rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 (by linarith)
    rwa [mul_one] at this
  have hG : |G| ≤ W / mu := by
    have := hN.bound (B := 1 / mu) (by positivity) (f := fun r => r ^ j / (D - r)) fun r h0 h1 => by
      obtain ⟨b1, b2⟩ := pow_div_le h0 (by linarith) hmu (show mu ≤ D - r by linarith) j
      rwa [abs_of_nonneg b1]
    rwa [mul_one_div] at this
  have hG' : |G' - G| ≤ c1 * X := by
    refine hser.trans ?_
    have y1 : c * e₁ * (1 / z) ^ J / (1 - z) ≤ c / (1 - z) * X := by
      calc _ = c / (1 - z) * (e₁ * (1 / z) ^ J) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left x7 (by positivity)
    have y2 : W / mu * (rbar / z) ^ J ≤ W / mu * X := mul_le_mul_of_nonneg_left x6 (by positivity)
    have y3 : W / mu ^ 2 * |E - D| ≤ W / mu ^ 2 * X := mul_le_mul_of_nonneg_left (r3.trans x4) (by positivity)
    rw [hc1, add_mul, add_mul]; linarith
  have hBB : |(k' + (E' - E) * G') - (k + (D' - D) * G)| ≤ c2 * X := by
    have y0 : (k' + (E' - E) * G') - (k + (D' - D) * G) = (k' - k) + ((E' - E) * (G' - G) + ((E' - D') - (E - D)) * G) := by
      ring
    have y1 : |E' - E| ≤ 1 := by
      have := h.ab0
      rw [abs_le]; constructor <;> linarith
    have y2 : |(E' - D') - (E - D)| ≤ X := (abs_sub _ _).trans (by linarith)
    rw [y0]
    calc _ ≤ |k' - k| + (|(E' - E) * (G' - G)| + |((E' - D') - (E - D)) * G|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ c * X + (1 * (c1 * X) + X * (W / mu)) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (t0.trans (mul_le_mul_of_nonneg_left x5 hc0.le))
            (add_le_add (mul_le_mul y1 hG' (abs_nonneg _) zero_le_one) (mul_le_mul y2 hG (abs_nonneg _) X0))
      _ ≤ _ := by
          have : 0 ≤ W / mu * X := by positivity
          rw [hc2]; linarith
  have hB : |k + (D' - D) * G| ≤ W + W / mu := by
    have y1 : |D' - D| ≤ 1 := by
      have := h.ab0
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |k| + |(D' - D) * G| := abs_add_le _ _
      _ ≤ W + 1 * (W / mu) := by rw [abs_mul]; exact add_le_add hk (mul_le_mul y1 hG (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hEa : 0 < E' - ab := by linarith
  have hDa : 0 < D' - ab := by linarith
  have hρ : |(E - ab) / (E' - ab)| ≤ 1 / mu := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hEa.le)]
    exact div_le_div₀ zero_le_one (by linarith [h.ab0]) hmu g3'
  have hρρ : |(E - ab) / (E' - ab) - (D - ab) / (D' - ab)| ≤ 2 / mu ^ 2 * X := by
    have y0 : (E - ab) / (E' - ab) - (D - ab) / (D' - ab) =
        ((E - D) * (D' - ab) - (D - ab) * (E' - D')) / ((E' - ab) * (D' - ab)) := by field_simp; ring
    rw [y0, abs_div, abs_of_pos (mul_pos hEa hDa), div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by rw [sq]; exact mul_le_mul g3' d3' hmu.le hEa.le)
    calc _ ≤ |(E - D) * (D' - ab)| + |(D - ab) * (E' - D')| := abs_sub _ _
      _ ≤ X * 1 + 1 * X := by
          rw [abs_mul, abs_mul, abs_of_pos hDa, abs_of_nonneg (show 0 ≤ D - ab by linarith)]
          exact add_le_add (mul_le_mul (r3.trans x4) (by linarith [h.ab0]) hDa.le X0)
            (mul_le_mul (by linarith [h.ab0]) (s3.trans x5) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have key : |(E - ab) / (E' - ab) * (k' + (E' - E) * G') - (D - ab) / (D' - ab) * (k + (D' - D) * G)| ≤
      1 / mu * (c2 * X) + 2 / mu ^ 2 * X * (W + W / mu) := by
    have y0 : (E - ab) / (E' - ab) * (k' + (E' - E) * G') - (D - ab) / (D' - ab) * (k + (D' - D) * G) =
        (E - ab) / (E' - ab) * ((k' + (E' - E) * G') - (k + (D' - D) * G)) +
        ((E - ab) / (E' - ab) - (D - ab) / (D' - ab)) * (k + (D' - D) * G) := by ring
    rw [y0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hρ hBB (abs_nonneg _) (by positivity))
      (mul_le_mul hρρ hB (abs_nonneg _) (by positivity))
  calc _ ≤ _ := abs_sub _ _
    _ ≤ c * X + (1 / mu * (c2 * X) + 2 / mu ^ 2 * X * (W + W / mu)) :=
        add_le_add (tp.trans (mul_le_mul_of_nonneg_left x4 hc0.le)) key
    _ = _ := by rw [hc3]; ring

/-! ### The rate -/

/-- `γ = log((r̄ + μ)/r̄)/log(1/r̄)`. -/
noncomputable def gam (rbar mu : ℝ) : ℝ := Real.log ((rbar + mu) / rbar) / Real.log (1 / rbar)

/-- Terms kept in the series: `⌈log T/(2 log(1/r̄))⌉`. -/
noncomputable def terms (rbar : ℝ) (T : ℕ) : ℕ := ⌈Real.log T / (2 * -Real.log rbar)⌉₊

lemma gam_mem (hr0 : 0 < rbar) (hmu : 0 < mu) (hz : rbar + mu < 1) : 0 < gam rbar mu ∧ gam rbar mu < 1 := by
  have h1 : 0 < Real.log (1 / rbar) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  unfold gam
  refine ⟨div_pos (Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)) h1, ?_⟩
  rw [div_lt_one h1]
  exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hz hr0)

lemma trunc_rates (hr0 : 0 < rbar) (hmu : 0 < mu) (hz : rbar + mu < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 / √(T : ℝ) * (1 / (rbar + mu)) ^ terms rbar T ≤ 1 / (rbar + mu) * (T : ℝ) ^ (-(gam rbar mu / 2)) ∧
      (rbar / (rbar + mu)) ^ terms rbar T ≤ (T : ℝ) ^ (-(gam rbar mu / 2)) := by
  set z := rbar + mu with hzdef
  have hz0 : 0 < z := by positivity
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlg : 0 ≤ Real.log T := Real.log_nonneg hT1
  set l := -Real.log rbar with hl
  have hl0 : 0 < l := by rw [hl]; exact neg_pos.2 (Real.log_neg hr0 (by linarith))
  have hlz : Real.log z < 0 := Real.log_neg hz0 hz
  set g := gam rbar mu with hg
  have egl : g * l = Real.log z + l := by
    rw [hg]; unfold gam
    rw [Real.log_div hz0.ne' hr0.ne', one_div, Real.log_inv, ← hl, div_mul_cancel₀ _ hl0.ne', hl]; ring
  have hg0 : 0 < g := (gam_mem hr0 hmu hz).1
  set J := terms rbar T with hJ
  have j1 : Real.log T / (2 * l) ≤ J := Nat.le_ceil _
  have j2 : (J : ℝ) ≤ Real.log T / (2 * l) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have eT : ∀ s : ℝ, (T : ℝ) ^ s = Real.exp (Real.log T * s) := fun s => Real.rpow_def_of_pos hT0 s
  constructor
  · have e1 : (1 / z) ^ J = Real.exp (-Real.log z * J) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]
    have e2 : 1 / z = Real.exp (-Real.log z) := by rw [Real.exp_neg, Real.exp_log hz0, one_div]
    have e3 : 1 / √(T : ℝ) = Real.exp (Real.log T * (-(1 / 2))) := by
      rw [← eT, Real.rpow_neg hT0.le, Real.sqrt_eq_rpow, one_div]
    rw [e1, e3, e2, eT, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left j2 (neg_nonneg.2 hlz.le)
    have h2 : -Real.log z * (Real.log T / (2 * l) + 1) = Real.log T * ((l - g * l) / (2 * l)) + -Real.log z := by
      rw [egl]; ring
    have h3 : (l - g * l) / (2 * l) = 1 / 2 - g / 2 := by field_simp
    rw [h2, h3] at h1
    linarith
  · have e1 : (rbar / z) ^ J = Real.exp (-(g * l) * J) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_div hr0.ne' hz0.ne', egl, hl]
      congr 1; ring
    rw [e1, eT]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left j1 (mul_pos hg0 hl0).le
    have h2 : g * l * (Real.log T / (2 * l)) = Real.log T * (g / 2) := by field_simp
    rw [h2] at h1
    linarith

/-- Fitted coefficients of a record as a sequence. -/
noncomputable def fit (L T : ℕ) (x : Fin T → ℝ) (j : ℕ) : ℝ := if h : j < L then coefHat L T x ⟨j, h⟩ else 0

section
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

/-- **(iv), the rate.**  One record per regime, both of length at least `T`, with any joint law: the first `j₀` effective
moments of the removed groups are all within `C (log T) T^(-γ/2)`, with probability at least `1 - 4β`.  `C`, `T₀` and the
lag rule `L` do not depend on the populations, so not on the number of groups or their spacing. -/
theorem moments_rate (h : Prim ab A sF sx rbar mu) {m Wbar : ℝ} (hm : 0 < m) (hW : 0 < Wbar) (j₀ : ℕ) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ → ℕ, ∃ Tmin : ℕ, ∀ T ≥ Tmin, ∀ T₀ ≥ T, ∀ T₁ ≥ T, ∀ MR MS D D',
      Eqm ab A sF sx rbar mu m Wbar (MR + MS) D → Eqm ab A sF sx rbar mu m Wbar MS D' →
      ∀ v v' : ℝ≥0, v ≠ 0 → v' ≠ 0 → ∀ (X₀ : Ω → Fin T₀ → ℝ) (X₁ : Ω → Fin T₁ → ℝ), Measurable X₀ → Measurable X₁ →
      Pr.map X₀ = passiveLaw (phi ab A sF sx (MR + MS) D) v T₀ → Pr.map X₁ = passiveLaw (phi ab A sF sx MS D') v' T₁ →
        Pr {ω | ¬ ∀ j < j₀, |momHat ab A sF sx (lowD ab A sF sx rbar mu) (fit (L T₀) T₀ (X₀ ω)) (fit (L T₁) T₁ (X₁ ω))
          (terms rbar T₁) j - kern (effPop ab D MR) j| ≤ C * (Real.log T * (T : ℝ) ^ (-(gam rbar mu / 2)))} ≤
        ENNReal.ofReal (4 * β) := by
  have hmu := h.mu0
  have hr0 := h.r0
  have hz := h.z1
  have hr1 : rbar < 1 := by linarith
  have h1r : 0 < 1 - rbar := by linarith
  have hA0 := h.A0; have hsx := h.sx0
  obtain ⟨C₁, hC₁, T₁₀, h3, H⟩ := coef_rate hm hr0 hr1 (Q := 1 / (2 * A * sx ^ 2) * (Wbar / mu) / (1 - rbar))
    (by positivity) (j₀ + 1) hβ hβ1
  obtain ⟨C₂, hC₂, HM⟩ := momHat_err h hm hW
  obtain ⟨g0, g1⟩ := gam_mem hr0 hmu hz
  set g := gam rbar mu with hg
  have hz0 : 0 < rbar + mu := by positivity
  refine ⟨C₂ * (C₁ + C₁ * (1 / (rbar + mu)) + 1), by positivity, fun T => lagsE rbar (acc C₁ T),
    max T₁₀ ⌈Real.exp (1 / (g / 2))⌉₊, fun T hT T₀ hT₀ T₁ hT₁ MR MS D D' he he' v v' hv hv' X₀ X₁ m₀ m₁ l₀ l₁ => ?_⟩
  have a1 : T₁₀ ≤ T := (le_max_left _ _).trans hT
  have a2 : Real.exp (1 / (g / 2)) ≤ T :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  obtain ⟨u1, -, -, u4⟩ := H T₀ (a1.trans hT₀)
  obtain ⟨w1, -, -, w4⟩ := H T₁ (a1.trans hT₁)
  refine two_bad hβ.le (of_law m₀ l₀ (u4 _ _ (he.inClass h hm).2 v hv))
    (of_law m₁ l₁ (w4 _ _ (he'.inClass h hm).2 v' hv')) fun ω hω₀ hω₁ j hj => ?_
  have main := HM MR MS D D' he he' (fit (lagsE rbar (acc C₁ T₀)) T₀ (X₀ ω)) (fit (lagsE rbar (acc C₁ T₁)) T₁ (X₁ ω))
    (acc C₁ T₀) (acc C₁ T₁) (terms rbar T₁) j
    (fun i hi => by
      have : i < lagsE rbar (acc C₁ T₀) := by omega
      unfold fit; rw [dite_eq_left this]; exact hω₀.1 ⟨i, this⟩)
    (fun i hi => by
      have : i < lagsE rbar (acc C₁ T₁) := by unfold terms at hi; omega
      unfold fit; rw [dite_eq_left this]; exact hω₁.1 ⟨i, this⟩)
  refine main.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  -- each length: `(log t) t^(-γ/2)`, decreasing for `t ≥ T`
  set R : ℕ → ℝ := fun t => Real.log t * (t : ℝ) ^ (-(g / 2)) with hR
  have a2' : Real.exp (g / 2)⁻¹ ≤ (T : ℝ) := by rw [← one_div]; exact a2
  have mono : ∀ t ≥ T, R t ≤ R T := fun t ht => by
    have ht' : (T : ℝ) ≤ t := by exact_mod_cast ht
    have h5 := Real.log_div_self_rpow_antitoneOn (show 0 < g / 2 by positivity)
      (Set.mem_Ici.2 a2') (Set.mem_Ici.2 (a2'.trans ht')) ht'
    have h6 : ∀ s : ℕ, R s = Real.log s / (s : ℝ) ^ (g / 2) := fun s => by
      show Real.log s * (s : ℝ) ^ (-(g / 2)) = _
      rw [Real.rpow_neg (Nat.cast_nonneg s), ← div_eq_mul_inv]
    rw [h6, h6]; exact h5
  have big : ∀ t ≥ T, 3 ≤ (t : ℝ) ∧ 1 ≤ Real.log t := fun t ht => by
    have h5 : (3 : ℝ) ≤ t := by exact_mod_cast h3.trans (a1.trans ht)
    refine ⟨h5, ?_⟩
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h5
  have b0 : acc C₁ T₀ ≤ C₁ * R T := by
    obtain ⟨c1, c2⟩ := big T₀ hT₀
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mono T₀ hT₀) hC₁.le)
    unfold acc
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [hR]; simp only
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by linarith)
  obtain ⟨c1, c2⟩ := big T₁ hT₁
  obtain ⟨t1, t2⟩ := trunc_rates hr0 hmu hz (T := T₁) (by
    have : (1 : ℝ) ≤ T₁ := by linarith
    exact_mod_cast this)
  have hP : 0 < (T₁ : ℝ) ^ (-(g / 2)) := Real.rpow_pos_of_pos (by linarith) _
  have b1 : acc C₁ T₁ * (1 / (rbar + mu)) ^ terms rbar T₁ ≤ C₁ * (1 / (rbar + mu)) * R T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mono T₁ hT₁) (by positivity))
    unfold acc
    calc _ = C₁ * Real.log T₁ * (1 / √(T₁ : ℝ) * (1 / (rbar + mu)) ^ terms rbar T₁) := by ring
      _ ≤ C₁ * Real.log T₁ * (1 / (rbar + mu) * (T₁ : ℝ) ^ (-(g / 2))) :=
          mul_le_mul_of_nonneg_left t1 (mul_nonneg hC₁.le (by linarith))
      _ = _ := by rw [hR]; ring
  have b2 : (rbar / (rbar + mu)) ^ terms rbar T₁ ≤ R T := by
    refine (t2.trans ?_).trans (mono T₁ hT₁)
    exact le_mul_of_one_le_left hP.le c2
  calc _ ≤ C₁ * R T + C₁ * (1 / (rbar + mu)) * R T + R T := by linarith
    _ = _ := by ring

end

end V77Pilot

#print axioms V77Pilot.kLow_solves
#print axioms V77Pilot.phi_zero
#print axioms V77Pilot.new_budget
#print axioms V77Pilot.removed_moments
#print axioms V77Pilot.plain_difference
#print axioms V77Pilot.momHat_err
#print axioms V77Pilot.moments_rate
