import PublicationRevision90d

/-!
# Paper 1, Revision 90e: the autoregressive coefficients at a principal root, for Proposition S16.1

`M_X = g Q_X`, `D_X` the largest root of `F_X(D) = D - 1 + κ_-(D) S_X(D)`.

* `tapOf`, `budgetOf`, `responseOf`: the autoregressive coefficients `φ_0 = a* + κ* k̃_0`, `φ_j = κ* k̃_j`, the
  effective budget, and the price response to a unit flow shock, for a population `g Q` at a root `D`.
* `taps_budget`, `effectiveTap_lipschitz`, `impact_lipschitz`, `effectiveTap_gap`: the bounds used in Revision 90f.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology Nat NNReal

namespace Paper1Revision90

open CurrentMM (p1KappaMinus p1SM gaussianRecordLaw p1RepeatedMean ObservationRecord)
open Paper1Revision88 (Primitives kappaLow loopBudget)
open Paper1Revision38 (causalInverse causalInverse_zero)

/-- `∫ r^j Υ_D(r) dM(r)` with `M = g Q`, `Υ_D(r) = (D-ā)/(D-r)`: the effective tap at lag `j`. -/
noncomputable def effectiveTap (a : ℝ) (g : ℝ → ℝ) (Q : Measure ℝ) (D : ℝ) (j : ℕ) : ℝ :=
  (D-a)*∫ r, r^j*(g r*(D-r)⁻¹) ∂Q

/-- The autoregressive coefficients of the equilibrium at the root `D`. -/
noncomputable def tapOf (a A sF sX : ℝ) (g : ℝ → ℝ) (Q : Measure ℝ) (D : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a/D else 0)+kappaLow a A sF sX D/D*effectiveTap a g Q D j

/-- The effective budget `a* + κ* ∫ (1-r)⁻¹ dM̃(r)`. -/
noncomputable def budgetOf (a A sF sX : ℝ) (g : ℝ → ℝ) (Q : Measure ℝ) (D : ℝ) : ℝ :=
  a/D+kappaLow a A sF sX D/D*((D-a)*∫ r, (1-r)⁻¹*(g r*(D-r)⁻¹) ∂Q)

/-- The price response to a unit flow shock at rest: `κ*` times the impulse response of the autoregression. -/
noncomputable def responseOf (a A sF sX : ℝ) (g : ℝ → ℝ) (Q : Measure ℝ) (D : ℝ) (n : ℕ) : ℝ :=
  kappaLow a A sF sX D/D*causalInverse (tapOf a A sF sX g Q D) n

/-! ### Effective taps -/

section Taps

variable {g : ℝ → ℝ} {Q : Measure ℝ} [IsFiniteMeasure Q] {lo hi gM μ b a : ℝ}

theorem tap_integrable (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) {D : ℝ} (hD : hi < D) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) : Integrable (fun r => f r*(g r*(D-r)⁻¹)) Q :=
  integrable_window hQ (hf.mul (hg.mul (ContinuousOn.inv₀ (by fun_prop) fun u hu h => by linarith [hu.2])))

theorem effectiveTap_le (hQ : Q (Icc lo hi)ᶜ = 0) (hlo : 0 ≤ lo) (hb : hi ≤ b) (hμ : 0 < μ)
    (hgM : ∀ u ∈ Icc lo hi, |g u| ≤ gM) {D : ℝ} (hD : b+μ ≤ D) (hDa : a ≤ D) (hDa1 : D-a ≤ 1) (j : ℕ) :
    |effectiveTap a g Q D j| ≤ Q.real univ*gM/μ*b^j := by
  have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun r => r^j*(g r*(D-r)⁻¹)) (C := b^j*(gM*μ⁻¹)) (by
    filter_upwards [ae_window hQ] with r hr
    have h1 : μ ≤ D-r := by linarith [hr.2]
    have h2 : 0 ≤ r := hlo.trans hr.1
    have h3 : 0 < D-r := hμ.trans_le h1
    have h4 : 0 ≤ gM := (abs_nonneg _).trans (hgM r hr)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h2 j), abs_of_pos (inv_pos.mpr h3)]
    exact mul_le_mul (pow_le_pow_left₀ h2 (hr.2.trans hb) j)
      (mul_le_mul (hgM r hr) (inv_anti₀ hμ h1) (inv_pos.mpr h3).le h4) (by positivity)
      (pow_nonneg (h2.trans (hr.2.trans hb)) j))
  rw [Real.norm_eq_abs] at h
  unfold effectiveTap
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hDa)]
  have h5 : 0 ≤ |∫ r, r^j*(g r*(D-r)⁻¹) ∂Q| := abs_nonneg _
  calc (D-a)*|∫ r, r^j*(g r*(D-r)⁻¹) ∂Q| ≤ 1*(b^j*(gM*μ⁻¹)*Q.real univ) :=
        mul_le_mul hDa1 h h5 zero_le_one
    _ = Q.real univ*gM/μ*b^j := by rw [div_eq_mul_inv]; ring

theorem effectiveTap_lipschitz (hQ : Q (Icc lo hi)ᶜ = 0) (hg : ContinuousOn g (Icc lo hi)) (hlo : 0 ≤ lo)
    (hb : hi ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hgM : ∀ u ∈ Icc lo hi, |g u| ≤ gM) {D D' : ℝ} (hD : b+μ ≤ D) (hD' : b+μ ≤ D') (j : ℕ) :
    |effectiveTap a g Q D j-effectiveTap a g Q D' j| ≤ Q.real univ*gM/μ^2*b^j*|D-D'| := by
  unfold effectiveTap
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((tap_integrable hQ hg (by linarith) (by fun_prop)).const_mul _)
    ((tap_integrable hQ hg (by linarith) (by fun_prop)).const_mul _)]
  have h := norm_integral_le_of_norm_le_const (μ := Q)
    (f := fun r => (D-a)*(r^j*(g r*(D-r)⁻¹))-(D'-a)*(r^j*(g r*(D'-r)⁻¹))) (C := b^j*(gM*(|D-D'|/μ^2))) (by
      filter_upwards [ae_window hQ] with r hr
      have h1 : μ ≤ D-r := by linarith [hr.2]
      have h1' : μ ≤ D'-r := by linarith [hr.2]
      have h2 : 0 ≤ r := hlo.trans hr.1
      have h3 : 0 < D-r := hμ.trans_le h1
      have h3' : 0 < D'-r := hμ.trans_le h1'
      have h4 : 0 ≤ gM := (abs_nonneg _).trans (hgM r hr)
      have h5 : |a-r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2], by linarith⟩
      have e : (D-a)*(r^j*(g r*(D-r)⁻¹))-(D'-a)*(r^j*(g r*(D'-r)⁻¹)) =
          r^j*(g r*((a-r)*(D-D')/((D-r)*(D'-r)))) := by field_simp; ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h2 j), abs_div, abs_mul,
        abs_of_pos (mul_pos h3 h3')]
      refine mul_le_mul (pow_le_pow_left₀ h2 (hr.2.trans hb) j) (mul_le_mul (hgM r hr) ?_ (by positivity) h4)
        (by positivity) (pow_nonneg (h2.trans (hr.2.trans hb)) j)
      calc |a-r| * |D-D'|/((D-r)*(D'-r)) ≤ 1*|D-D'|/μ^2 := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)) (by positivity) ?_
            rw [pow_two]; exact mul_le_mul h1 h1' hμ.le h3.le
        _ = |D-D'|/μ^2 := by rw [one_mul])
  rw [Real.norm_eq_abs] at h
  calc _ ≤ b^j*(gM*(|D-D'|/μ^2))*Q.real univ := h
    _ = _ := by ring

/-- The coefficients are nonnegative and their sums are at most the effective budget. -/
theorem taps_budget {A sF sX : ℝ} (hp : Primitives a A sF sX) (hQ : Q (Icc lo hi)ᶜ = 0)
    (hg : ContinuousOn g (Icc lo hi)) (hg0 : ∀ u ∈ Icc lo hi, 0 ≤ g u) (hlo : 0 ≤ lo) (hhi : hi < 1) {D : ℝ}
    (hD : hi < D) (hDa : a < D) :
    (∀ j, 0 ≤ tapOf a A sF sX g Q D j) ∧
      ∀ N, ∑ j ∈ Finset.range N, tapOf a A sF sX g Q D j ≤ budgetOf a A sF sX g Q D := by
  have hD0 : 0 < D := hp.a0.trans_lt hDa
  have hk : 0 < kappaLow a A sF sX D/D := div_pos (CurrentMM.p1_kappaMinus_pos a A _ _ D hp.A0 (pow_pos hp.F0 2)
    (pow_pos hp.X0 2) hD0 hDa) hD0
  have hDa' : 0 ≤ D-a := (sub_pos.mpr hDa).le
  have ha : 0 ≤ a/D := div_nonneg hp.a0 hD0.le
  refine ⟨fun j => ?_, fun N => ?_⟩
  · have h1 : 0 ≤ ∫ r, r^j*(g r*(D-r)⁻¹) ∂Q := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_window hQ] with r hr
      exact mul_nonneg (pow_nonneg (hlo.trans hr.1) j)
        (mul_nonneg (hg0 r hr) (inv_nonneg.mpr (by linarith [hr.2])))
    unfold tapOf effectiveTap
    have : 0 ≤ if j = 0 then a/D else 0 := by split_ifs <;> [exact ha; exact le_rfl]
    positivity
  · unfold tapOf budgetOf effectiveTap
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range N, (if j = 0 then a/D else 0) ≤ a/D := by
      rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => a/D)]; split_ifs <;> [exact le_rfl; exact ha]
    have h2 : ∑ j ∈ Finset.range N, ∫ r, r^j*(g r*(D-r)⁻¹) ∂Q ≤ ∫ r, (1-r)⁻¹*(g r*(D-r)⁻¹) ∂Q := by
      rw [← integral_finsetSum _ fun j _ => tap_integrable hQ hg hD (by fun_prop)]
      refine integral_mono_ae (integrable_finsetSum _ fun j _ => tap_integrable hQ hg hD (by fun_prop))
        (tap_integrable hQ hg hD (ContinuousOn.inv₀ (by fun_prop) fun u hu h => by linarith [hu.2])) ?_
      filter_upwards [ae_window hQ] with r hr
      have h3 : 0 ≤ r := hlo.trans hr.1
      have h4 : r < 1 := hr.2.trans_lt hhi
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hg0 r hr) (inv_nonneg.mpr (by linarith [hr.2])))
      rw [← tsum_geometric_of_lt_one h3 h4]
      exact (summable_geometric_of_lt_one h3 h4).sum_le_tsum _ fun i _ => pow_nonneg h3 i
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hDa') hk.le)

end Taps

/-! ### The dealer branch is Lipschitz away from the fold -/

theorem impact_lipschitz {a A sF sX μ : ℝ} (hp : Primitives a A sF sX) (hμ : 0 < μ) {D D' : ℝ}
    (hD : dealerFloor a A sF sX+μ ≤ D) (hD' : dealerFloor a A sF sX+μ ≤ D') (h1 : D ≤ 1) (h1' : D' ≤ 1) :
    |kappaLow a A sF sX D/D-kappaLow a A sF sX D'/D'| ≤ (1+1/μ)/(2*A*sX^2)*|D-D'| := by
  have hA := hp.A0
  have hF := hp.F0
  have hX := hp.X0
  have ha := hp.a0
  have ht : 0 < 2*A*sF*sX := by positivity
  unfold dealerFloor at hD hD'
  have key (D : ℝ) (hD : a+2*A*sF*sX+μ ≤ D) : 0 < D ∧ 0 ≤ (D-a)^2-4*A^2*sF^2*sX^2 ∧
      μ ≤ Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2) ∧
      kappaLow a A sF sX D/D = ((D-a)-Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2))/(2*A*sX^2) := by
    have h0 : 0 < D := by linarith
    have h2 : μ^2 ≤ (D-a)^2-4*A^2*sF^2*sX^2 := by
      have e : (D-a)^2-4*A^2*sF^2*sX^2 = (D-a-2*A*sF*sX)*(D-a+2*A*sF*sX) := by ring
      rw [e, pow_two]
      exact mul_le_mul (by linarith) (by linarith) hμ.le (by linarith)
    refine ⟨h0, (sq_nonneg μ).trans h2, Real.le_sqrt_of_sq_le h2, ?_⟩
    unfold kappaLow p1KappaMinus; field_simp
  obtain ⟨h0, hd, hs, e⟩ := key D hD
  obtain ⟨h0', hd', hs', e'⟩ := key D' hD'
  rw [e, e', ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*A*sX^2), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have q := Real.sq_sqrt hd
  have q' := Real.sq_sqrt hd'
  set s := Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2)
  set s' := Real.sqrt ((D'-a)^2-4*A^2*sF^2*sX^2)
  have h3 : |s-s'| * (2*μ) ≤ |D-D'| * 2 := by
    have h4 : |s-s'| * (s+s') = |D-D'| * ((D-a)+(D'-a)) := by
      rw [← abs_of_pos (by linarith : 0 < s+s'), ← abs_mul, ← abs_of_pos (by linarith : 0 < (D-a)+(D'-a)), ← abs_mul]
      congr 1; linear_combination q-q'
    calc |s-s'| * (2*μ) ≤ |s-s'| * (s+s') := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |D-D'| * ((D-a)+(D'-a)) := h4
      _ ≤ |D-D'| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h5 : |s-s'| ≤ 1/μ*|D-D'| := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ]; linarith
  calc |D-a-s-(D'-a-s')| = |(D-D')-(s-s')| := by congr 1; ring
    _ ≤ |D-D'|+|s-s'| := abs_sub _ _
    _ ≤ (1+1/μ)*|D-D'| := by linarith

/-! ### Matched moments in all taps at once -/

/-- `∑_j j(j-1)…(j-k+1) b^{j-k}` converges. -/
theorem descFactorial_sum {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ N, ∑ j ∈ Finset.range N, (j.descFactorial k:ℝ)*b^(j-k) ≤ B := by
  have hs : Summable (fun j : ℕ => (j.descFactorial k:ℝ)*b^(j-k)) := by
    have h := (summable_descFactorial_mul_geometric_of_norm_lt_one k
      (show ‖b‖ < 1 by rw [Real.norm_of_nonneg hb.le]; exact hb1)).mul_right (b^k)⁻¹
    refine h.congr fun j => ?_
    rcases lt_or_ge j k with hj | hj
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]
    · rw [mul_assoc]; congr 1
      rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  exact ⟨∑' j : ℕ, (j.descFactorial k:ℝ)*b^(j-k), tsum_nonneg fun j => by positivity,
    fun N => hs.sum_le_tsum _ fun j _ => by positivity⟩

/-- **The effective taps of matched measures are close in `ℓ¹`**, uniformly in the window, in `D` and in the
measures. -/
theorem effectiveTap_gap (n : ℕ) {g : ℝ → ℝ} {α β a : ℝ} (hg : AnalyticOnNhd ℝ g (Icc α β)) {b μ Wbar : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hμ : 0 < μ) (hW : 0 ≤ Wbar) :
    ∃ G ≥ 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 b →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QA.real univ ≤ Wbar → QB.real univ ≤ Wbar →
        MatchedTo n QA QB → ∀ D, b+μ ≤ D → a ≤ D → D-a ≤ 1 → ∀ N,
        ∑ j ∈ Finset.range N, |effectiveTap a g QA D j-effectiveTap a g QB D j| ≤ G*Δ^(n+1) := by
  choose H hH0 hH using quotient_derivative_bound hg hμ
  choose B hB0 hB using descFactorial_sum hb hb1
  refine ⟨2*Wbar*((∑ k ∈ Finset.range (n+1+1), ((n+1).choose k:ℝ)*B k*H (n+1-k))*2^(n+1)/n !), by
    have : 0 ≤ ∑ k ∈ Finset.range (n+1+1), ((n+1).choose k:ℝ)*B k*H (n+1-k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hB0 k)) (hH0 _)
    positivity, ?_⟩
  intro rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch D hD hDa hDa1 N
  have hlh : rc-Δ < rc+Δ := by linarith
  have hhi : rc+Δ ≤ b := (hsub0 ⟨hlh.le, le_rfl⟩).2
  have hlo0 : 0 ≤ rc-Δ := (hsub0 ⟨le_rfl, hlh.le⟩).1
  let Cj : ℕ → ℝ := fun j => ∑ k ∈ Finset.range (n+1+1), ((n+1).choose k:ℝ)*((j.descFactorial k:ℝ)*b^(j-k))*H (n+1-k)
  have hone (j : ℕ) : |effectiveTap a g QA D j-effectiveTap a g QB D j| ≤ 2*Wbar*(Cj j*(2*Δ)^(n+1)/n !) := by
    have hq : ContDiffOn ℝ (n+1:ℕ) (fun r => g r*(D-r)⁻¹) (Icc (rc-Δ) (rc+Δ)) :=
      (contDiffOn_window hg hsub (n+1)).mul (contDiffOn_resolvent (by linarith) (n+1))
    have hpw : ContDiffOn ℝ (n+1:ℕ) (fun r : ℝ => r^j) (Icc (rc-Δ) (rc+Δ)) := by fun_prop
    have hder (u : ℝ) (hu : u ∈ Icc (rc-Δ) (rc+Δ)) :
        ‖iteratedDerivWithin (n+1) (fun r => r^j*(g r*(D-r)⁻¹)) (Icc (rc-Δ) (rc+Δ)) u‖ ≤ Cj j := by
      refine leibniz_bound (F := fun k => (j.descFactorial k:ℝ)*b^(j-k)) (H := H) (uniqueDiffOn_Icc hlh) hpw hq hu
        (fun k _ => ?_) fun k _ => hH k _ _ D hlh hsub (by linarith) u hu
      rw [show (fun r : ℝ => r^j) = (· ^ j) from rfl, iteratedDerivWithin_pow hu (uniqueDiffOn_Icc hlh)]
      have hu0 : 0 ≤ u := hlo0.trans hu.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 (hu.2.trans hhi) _) (by positivity)
    have h := matched_integral_gap (f := fun r => r^j*(g r*(D-r)⁻¹)) hlh.le hQA hQB hmatch
      (by exact_mod_cast hpw.mul hq) hder
    have hC0 : 0 ≤ Cj j := (norm_nonneg _).trans (hder (rc-Δ) ⟨le_rfl, hlh.le⟩)
    unfold effectiveTap
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hDa), show 2*Δ = rc+Δ-(rc-Δ) by ring]
    have hR : 0 ≤ Cj j*(rc+Δ-(rc-Δ))^(n+1)/n ! := by
      have : 0 ≤ rc+Δ-(rc-Δ) := by linarith
      positivity
    calc (D-a)*|∫ r, r^j*(g r*(D-r)⁻¹) ∂QA-∫ r, r^j*(g r*(D-r)⁻¹) ∂QB|
        ≤ 1*((QA.real univ+QB.real univ)*(Cj j*(rc+Δ-(rc-Δ))^(n+1)/n !)) :=
          mul_le_mul hDa1 h (abs_nonneg _) zero_le_one
      _ ≤ 2*Wbar*(Cj j*(rc+Δ-(rc-Δ))^(n+1)/n !) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hR
  refine (Finset.sum_le_sum fun j _ => hone j).trans ?_
  have hsum : ∑ j ∈ Finset.range N, Cj j ≤ ∑ k ∈ Finset.range (n+1+1), ((n+1).choose k:ℝ)*B k*H (n+1-k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB k N) (by positivity)) (hH0 _)
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, mul_pow]
  calc 2*Wbar*((∑ j ∈ Finset.range N, Cj j)*(2^(n+1)*Δ^(n+1))/n !) ≤
        2*Wbar*((∑ k ∈ Finset.range (n+1+1), ((n+1).choose k:ℝ)*B k*H (n+1-k))*(2^(n+1)*Δ^(n+1))/n !) := by gcongr
    _ = _ := by ring

end Paper1Revision90
