import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paper 1, revision 74: endogenous trading rules (Technical Appendix, Proposition `prop:lucas`)

Technical Appendix, Section `app:lucas`. A desk of class `i` picks its scale `q ≥ 0` to maximize the perceived
surplus `(β V - τ T) q - (1/2)(b V + ν D) q²`, where `V` and `D` are the variances of its signal and of the signal's
one-period change, `T` its expected turnover per unit of scale, `τ` a proportional tax and `ν` a quadratic charge.
The belief and risk parameters `(β, b)` differ by class and are not observed.

* `chargeScale_optimal`, `taxScale_optimal`: the scales the desk chooses under a charge and under a tax.
* `prepolicy_scale`, `prepolicy_ratio_only`: before the policy the scale is `β / b`, so it does not change when
  `(β, b)` is multiplied by a common factor.
* `charge_retention`: under a charge the scale is the pre-policy scale times `1 / (1 + ν D / (b V))`.
* `charge_retention_realizable`, `tax_retention_realizable`: every retention in `(0, 1)` is produced by some
  `(β, b)` with the given pre-policy scale, whatever the positive moments.
* `lucas_nonidentification`: two economies with the same pre-policy scales and any two retention vectors in
  `(0, 1)^K`; their post-policy budgets differ by `κ ∑ (φ_i - φ'_i) q_i⁰`.
* `lucas_budget_any`: every budget strictly between `a` and the pre-policy budget is the post-policy budget of an
  economy with the given pre-policy scales.
* `knife_edge`, `uniform_cut_of_common_elasticity`: two classes have the same retention exactly when
  `D / (b V)` is the same for both; with a common value `e` the charge multiplies every scale, and so the kernel, by
  `1 / (1 + ν e)`.
* `rigid_bound`, `rigid_bound_four`, `rigid_limit`: the scale under the charge is within `(β/b) ν D / (b V)` of the
  pre-policy scale, within `(β/b) 4 ν / b` when `D ≤ 4 V`, and tends to the pre-policy scale when `(β, b)` is
  multiplied by a factor that grows without bound.

The moments `V`, `D`, `T` enter as arbitrary positive numbers. The statements therefore cover both readings of the
appendix: desks that use the pre-policy moments, and desks that use the moments of the post-policy price law. That a
fixed point exists in the second reading (Brouwer), and that `D ≤ 4 V` for a stationary signal, are proved on paper.
-/

namespace Paper1Revision74

open Finset Filter Topology

/-- Perceived surplus per period of a desk with scale `q`. -/
noncomputable def surplus (β b V D T τ ν q : ℝ) : ℝ :=
  (β * V - τ * T) * q - (1 / 2) * (b * V + ν * D) * q ^ 2

/-- The desk's scale under a quadratic charge `ν` (no tax). -/
noncomputable def chargeScale (β b V D ν : ℝ) : ℝ := β * V / (b * V + ν * D)

/-- The desk's scale under a proportional tax `τ` (no charge). -/
noncomputable def taxScale (β b V T τ : ℝ) : ℝ := max 0 ((β * V - τ * T) / (b * V))

theorem chargeScale_optimal (β b V D T ν q : ℝ) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    surplus β b V D T 0 ν q ≤ surplus β b V D T 0 ν (chargeScale β b V D ν) := by
  have hc : 0 < b * V + ν * D := by
    have h1 : 0 < b * V := mul_pos hb hV
    have h2 : 0 ≤ ν * D := mul_nonneg hν hD
    linarith
  have h : surplus β b V D T 0 ν (chargeScale β b V D ν) - surplus β b V D T 0 ν q
      = (b * V + ν * D) / 2 * (q - β * V / (b * V + ν * D)) ^ 2 := by
    unfold surplus chargeScale
    field_simp
    ring
  have h2 : 0 ≤ (b * V + ν * D) / 2 * (q - β * V / (b * V + ν * D)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem taxScale_optimal (β b V D T τ q : ℝ) (hb : 0 < b) (hV : 0 < V) (hq : 0 ≤ q) :
    surplus β b V D T τ 0 q ≤ surplus β b V D T τ 0 (taxScale β b V T τ) := by
  have hc : 0 < b * V := mul_pos hb hV
  by_cases hg : β * V - τ * T ≤ 0
  · have hz : taxScale β b V T τ = 0 := by
      unfold taxScale
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hg hc.le)
    rw [hz]
    unfold surplus
    have h1 : (β * V - τ * T) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg hq
    have h2 : 0 ≤ (1 / 2) * (b * V + 0 * D) * q ^ 2 := by
      have : 0 ≤ b * V + 0 * D := by linarith
      exact mul_nonneg (mul_nonneg (by norm_num) this) (sq_nonneg _)
    simp only [zero_mul, mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h2 ⊢
    linarith
  · rw [not_le] at hg
    have hz : taxScale β b V T τ = (β * V - τ * T) / (b * V) := by
      unfold taxScale
      exact max_eq_right (div_nonneg hg.le hc.le)
    rw [hz]
    have h : surplus β b V D T τ 0 ((β * V - τ * T) / (b * V)) - surplus β b V D T τ 0 q
        = (b * V) / 2 * (q - (β * V - τ * T) / (b * V)) ^ 2 := by
      unfold surplus
      field_simp
      ring
    have h2 : 0 ≤ (b * V) / 2 * (q - (β * V - τ * T) / (b * V)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

theorem prepolicy_scale (β b V D : ℝ) (hb : b ≠ 0) (hV : V ≠ 0) : chargeScale β b V D 0 = β / b := by
  unfold chargeScale
  field_simp
  ring

theorem prepolicy_ratio_only (β b V D l : ℝ) (hb : b ≠ 0) (hV : V ≠ 0) (hl : l ≠ 0) :
    chargeScale (l * β) (l * b) V D 0 = chargeScale β b V D 0 := by
  rw [prepolicy_scale _ _ _ _ (mul_ne_zero hl hb) hV, prepolicy_scale _ _ _ _ hb hV]
  field_simp

theorem charge_retention (β b V D ν : ℝ) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    chargeScale β b V D ν = β / b * (1 / (1 + ν * D / (b * V))) := by
  have hbV : 0 < b * V := mul_pos hb hV
  have h2 : 0 ≤ ν * D := mul_nonneg hν hD
  have hc : b * V + ν * D ≠ 0 := by linarith
  have h1 : 1 + ν * D / (b * V) ≠ 0 := by
    have : 0 ≤ ν * D / (b * V) := div_nonneg h2 hbV.le
    linarith
  unfold chargeScale
  field_simp

theorem charge_retention_realizable (q0 φ ν V D : ℝ) (hq0 : 0 < q0) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hν : 0 < ν)
    (hV : 0 < V) (hD : 0 < D) :
    ∃ β b : ℝ, 0 < β ∧ 0 < b ∧ chargeScale β b V D 0 = q0 ∧ chargeScale β b V D ν = φ * q0 := by
  have h1φ : 0 < 1 - φ := by linarith
  have hb : 0 < ν * D * φ / ((1 - φ) * V) := by positivity
  refine ⟨ν * D * φ / ((1 - φ) * V) * q0, ν * D * φ / ((1 - φ) * V), by positivity, hb, ?_, ?_⟩
  · rw [prepolicy_scale _ _ _ _ hb.ne' hV.ne']
    field_simp
  · unfold chargeScale
    have hden : ν * D * φ / ((1 - φ) * V) * V + ν * D = ν * D / (1 - φ) := by
      field_simp
      ring
    rw [hden]
    field_simp

theorem tax_retention_realizable (q0 φ τ V T : ℝ) (hq0 : 0 < q0) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hτ : 0 < τ)
    (hV : 0 < V) (hT : 0 < T) :
    ∃ β b : ℝ, 0 < β ∧ 0 < b ∧ β / b = q0 ∧ taxScale β b V T τ = φ * q0 := by
  have h1φ : 0 < 1 - φ := by linarith
  have hβ : 0 < τ * T / ((1 - φ) * V) := by positivity
  have hb : 0 < τ * T / ((1 - φ) * V) / q0 := by positivity
  refine ⟨τ * T / ((1 - φ) * V), τ * T / ((1 - φ) * V) / q0, hβ, hb, ?_, ?_⟩
  · field_simp
  · have hval : (τ * T / ((1 - φ) * V) * V - τ * T) / (τ * T / ((1 - φ) * V) / q0 * V) = φ * q0 := by
      field_simp
      ring
    unfold taxScale
    rw [hval]
    exact max_eq_right (by positivity)

theorem lucas_nonidentification {K : ℕ} (a κ ν : ℝ) (hν : 0 < ν) (q0 V D V' D' φ φ' : Fin K → ℝ)
    (hq0 : ∀ i, 0 < q0 i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 < D i) (hV' : ∀ i, 0 < V' i) (hD' : ∀ i, 0 < D' i)
    (hφ : ∀ i, 0 < φ i ∧ φ i < 1) (hφ' : ∀ i, 0 < φ' i ∧ φ' i < 1) :
    ∃ β b β' b' : Fin K → ℝ,
      (∀ i, 0 < β i ∧ 0 < b i ∧ 0 < β' i ∧ 0 < b' i) ∧
      (∀ i, chargeScale (β i) (b i) (V i) (D i) 0 = q0 i) ∧
      (∀ i, chargeScale (β' i) (b' i) (V' i) (D' i) 0 = q0 i) ∧
      (∀ i, chargeScale (β i) (b i) (V i) (D i) ν = φ i * q0 i) ∧
      (∀ i, chargeScale (β' i) (b' i) (V' i) (D' i) ν = φ' i * q0 i) ∧
      (a + κ * ∑ i, chargeScale (β i) (b i) (V i) (D i) ν)
        - (a + κ * ∑ i, chargeScale (β' i) (b' i) (V' i) (D' i) ν) = κ * ∑ i, (φ i - φ' i) * q0 i := by
  choose β b hβ hb h0 h1 using fun i =>
    charge_retention_realizable (q0 i) (φ i) ν (V i) (D i) (hq0 i) (hφ i).1 (hφ i).2 hν (hV i) (hD i)
  choose β' b' hβ' hb' h0' h1' using fun i =>
    charge_retention_realizable (q0 i) (φ' i) ν (V' i) (D' i) (hq0 i) (hφ' i).1 (hφ' i).2 hν (hV' i) (hD' i)
  refine ⟨β, b, β', b', fun i => ⟨hβ i, hb i, hβ' i, hb' i⟩, h0, h0', h1, h1', ?_⟩
  simp only [h1, h1']
  have : ∑ i, (φ i - φ' i) * q0 i = ∑ i, φ i * q0 i - ∑ i, φ' i * q0 i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

theorem lucas_budget_any {K : ℕ} (a κ ν s : ℝ) (hκ : 0 < κ) (hν : 0 < ν) (q0 V D : Fin K → ℝ)
    (hq0 : ∀ i, 0 < q0 i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 < D i) (hs : a < s) (hs' : s < a + κ * ∑ i, q0 i) :
    ∃ β b : Fin K → ℝ, (∀ i, 0 < β i ∧ 0 < b i) ∧ (∀ i, chargeScale (β i) (b i) (V i) (D i) 0 = q0 i) ∧
      a + κ * ∑ i, chargeScale (β i) (b i) (V i) (D i) ν = s := by
  have hsum : 0 < ∑ i, q0 i := by
    by_contra h
    rw [not_lt] at h
    have : κ * ∑ i, q0 i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le h
    linarith
  have hden : 0 < κ * ∑ i, q0 i := mul_pos hκ hsum
  have hφ0 : 0 < (s - a) / (κ * ∑ i, q0 i) := div_pos (by linarith) hden
  have hφ1 : (s - a) / (κ * ∑ i, q0 i) < 1 := by
    rw [div_lt_one hden]
    linarith
  choose β b hβ hb h0 h1 using fun i =>
    charge_retention_realizable (q0 i) ((s - a) / (κ * ∑ i, q0 i)) ν (V i) (D i) (hq0 i) hφ0 hφ1 hν (hV i) (hD i)
  refine ⟨β, b, fun i => ⟨hβ i, hb i⟩, h0, ?_⟩
  simp only [h1]
  rw [← Finset.mul_sum]
  field_simp
  ring

theorem knife_edge (b₁ V₁ D₁ b₂ V₂ D₂ ν : ℝ) (hb₁ : 0 < b₁) (hV₁ : 0 < V₁) (hD₁ : 0 ≤ D₁) (hb₂ : 0 < b₂)
    (hV₂ : 0 < V₂) (hD₂ : 0 ≤ D₂) (hν : 0 < ν) :
    1 / (1 + ν * D₁ / (b₁ * V₁)) = 1 / (1 + ν * D₂ / (b₂ * V₂)) ↔ D₁ / (b₁ * V₁) = D₂ / (b₂ * V₂) := by
  have h1 : 0 ≤ D₁ / (b₁ * V₁) := div_nonneg hD₁ (mul_pos hb₁ hV₁).le
  have h2 : 0 ≤ D₂ / (b₂ * V₂) := div_nonneg hD₂ (mul_pos hb₂ hV₂).le
  have e1 : ν * D₁ / (b₁ * V₁) = ν * (D₁ / (b₁ * V₁)) := by ring
  have e2 : ν * D₂ / (b₂ * V₂) = ν * (D₂ / (b₂ * V₂)) := by ring
  rw [e1, e2]
  have p1 : 0 < 1 + ν * (D₁ / (b₁ * V₁)) := by
    have : 0 ≤ ν * (D₁ / (b₁ * V₁)) := mul_nonneg hν.le h1
    linarith
  have p2 : 0 < 1 + ν * (D₂ / (b₂ * V₂)) := by
    have : 0 ≤ ν * (D₂ / (b₂ * V₂)) := mul_nonneg hν.le h2
    linarith
  constructor
  · intro h
    have h3 : 1 + ν * (D₁ / (b₁ * V₁)) = 1 + ν * (D₂ / (b₂ * V₂)) := by
      have := congrArg (fun x => 1 / x) h
      simpa [one_div, inv_inv] using this
    have h4 : ν * (D₁ / (b₁ * V₁)) = ν * (D₂ / (b₂ * V₂)) := by linarith
    exact mul_left_cancel₀ hν.ne' h4
  · intro h
    rw [h]

theorem uniform_cut_of_common_elasticity {K : ℕ} (ν e : ℝ) (hν : 0 ≤ ν) (β b V D r : Fin K → ℝ)
    (hb : ∀ i, 0 < b i) (hV : ∀ i, 0 < V i) (hD : ∀ i, 0 ≤ D i) (he : ∀ i, D i / (b i * V i) = e) :
    (∀ i, chargeScale (β i) (b i) (V i) (D i) ν = 1 / (1 + ν * e) * (β i / b i)) ∧
      ∀ m : ℕ, ∑ i, chargeScale (β i) (b i) (V i) (D i) ν * (1 - r i) * r i ^ m
        = 1 / (1 + ν * e) * ∑ i, β i / b i * (1 - r i) * r i ^ m := by
  have hscale : ∀ i, chargeScale (β i) (b i) (V i) (D i) ν = 1 / (1 + ν * e) * (β i / b i) := by
    intro i
    rw [charge_retention _ _ _ _ _ (hb i) (hV i) hν (hD i)]
    have : ν * D i / (b i * V i) = ν * e := by
      rw [← he i]
      ring
    rw [this]
    ring
  refine ⟨hscale, fun m => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hscale i]
    ring

theorem rigid_bound (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    |chargeScale β b V D ν - β / b| ≤ β / b * (ν * D / (b * V)) := by
  have hbV : 0 < b * V := mul_pos hb hV
  have hx : 0 ≤ ν * D / (b * V) := div_nonneg (mul_nonneg hν hD) hbV.le
  have h1 : 0 < 1 + ν * D / (b * V) := by linarith
  have hq : 0 ≤ β / b := div_nonneg hβ hb.le
  rw [charge_retention _ _ _ _ _ hb hV hν hD]
  have hdiff : β / b * (1 / (1 + ν * D / (b * V))) - β / b
      = -(β / b * ((ν * D / (b * V)) / (1 + ν * D / (b * V)))) := by
    field_simp
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hq (div_nonneg hx h1.le))]
  have hle : ν * D / (b * V) / (1 + ν * D / (b * V)) ≤ ν * D / (b * V) :=
    div_le_self hx (by linarith)
  exact mul_le_mul_of_nonneg_left hle hq

theorem rigid_bound_four (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hDV : D ≤ 4 * V) : |chargeScale β b V D ν - β / b| ≤ β / b * (4 * ν / b) := by
  refine (rigid_bound β b V D ν hβ hb hV hν hD).trans ?_
  have hq : 0 ≤ β / b := div_nonneg hβ hb.le
  refine mul_le_mul_of_nonneg_left ?_ hq
  rw [div_le_div_iff₀ (mul_pos hb hV) hb]
  nlinarith [mul_nonneg hν hb.le, mul_nonneg (mul_nonneg hν hb.le) (by linarith : (0 : ℝ) ≤ 4 * V - D)]

theorem rigid_limit (β b V D ν : ℝ) (hβ : 0 ≤ β) (hb : 0 < b) (hV : 0 < V) (hν : 0 ≤ ν) (hD : 0 ≤ D) :
    Tendsto (fun l : ℝ => chargeScale (l * β) (l * b) V D ν) atTop (𝓝 (β / b)) := by
  have hbV : 0 < b * V := mul_pos hb hV
  have hbound : ∀ᶠ l : ℝ in atTop, |chargeScale (l * β) (l * b) V D ν - β / b| ≤ β / b * (ν * D / (b * V)) / l := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    have h := rigid_bound (l * β) (l * b) V D ν (mul_nonneg hl.le hβ) (mul_pos hl hb) hV hν hD
    have e1 : l * β / (l * b) = β / b := by field_simp
    have e2 : ν * D / (l * b * V) = ν * D / (b * V) / l := by field_simp
    rw [e1, e2] at h
    calc |chargeScale (l * β) (l * b) V D ν - β / b| ≤ β / b * (ν * D / (b * V) / l) := h
      _ = β / b * (ν * D / (b * V)) / l := by ring
  have hzero : Tendsto (fun l : ℝ => β / b * (ν * D / (b * V)) / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun l : ℝ => chargeScale (l * β) (l * b) V D ν - β / b) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) hzero
  have := hsub.add_const (β / b)
  simpa using this

end Paper1Revision74
