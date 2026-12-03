import PublicationRevision55b
import PublicationRevision56b

/-!
# Paper 1, revision 65: Theorem S8.4(ii) (`thm:eqhalt`), the insider's unconstrained values

Online Supplement, Theorem `thm:eqhalt`(ii): "The insider's values differ by `O(|d|³)`."

Revision 55b proves this for the values over schedules bounded by a constant `B`, with a bound that grows with `B`.
The insider's value in the paper is the unconstrained one, `V(Δk) = (Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏` of Theorem `thm:rents`(i). This
file works in the matrix form of Revision 56b and proves the comparison for it:

* `rentA_mulVec_sub2`, `rentA_bilin_bound2`, `rentQ_bilin_bound2`: for two kernel errors `Δk₁`, `Δk₂`,
  `|xᵀ (Q₁ - Q₂) y| ≤ λ² T ‖Δk₁ - Δk₂‖₁ / ((1 - λ ε₁)(1 - λ ε₂)) ‖x‖ ‖y‖` (the perturbation argument of Theorem
  `thm:rents`(ii) with base point `Δk₂` instead of `0`);
* `rentValue_diff_le`: under the condition of Theorem `thm:rents`(ii) for both,
  `|V(Δk₁) - V(Δk₂)| ≤ 4 Σ₀ T² ‖Δk₁ - Δk₂‖₁ / ((1 - λ ε₁)(1 - λ ε₂))`;
* `optimal_schedule_bounded`: under that condition the optimal schedule `b* = ½ Q⁻¹ 𝟏` exists, is the unique
  maximizer of the expected profit, attains `V(Δk)`, and has `‖b*‖ ≤ (2/λ) √T`, a bound free of the kernels;
* `eqhalt_ii_unconstrained`: for the Gauss and Radau economies with the same dealer rule `(λ, k̂)`, both optimal
  schedules exist with that bound, and
  `|V^G - V^R| ≤ 8 Σ₀ T² W |d|³ / ((1 - ρ)⁴ (1 - λ ε_G)(1 - λ ε_R))`;
* `eqhalt_ii_condition_example`: the condition holds in both economies when the dealer uses the Gauss kernel and
  `λ (4T + 1) · 2W|d|³/(1 - ρ)⁴ ≤ 1`.
-/

namespace Paper1Revision65

open Matrix Finset Paper1Revision56b

variable {T : ℕ}

theorem errToeplitz_sub (dk₁ dk₂ : ℕ → ℝ) :
    errToeplitz T dk₁ - errToeplitz T dk₂ = errToeplitz T (fun m => dk₁ m - dk₂ m) := by
  ext t u
  simp only [errToeplitz, Matrix.sub_apply]
  split_ifs <;> simp

/-- `A₁ y - A₂ y = λ² C (I - λL₁)⁻¹ (L₁ - L₂) (I - λL₂)⁻¹ y`. -/
theorem rentA_mulVec_sub2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (y : Fin T → ℝ) :
    rentA T lam dk₁ *ᵥ y - rentA T lam dk₂ *ᵥ y =
      (lam ^ 2) • (onesLower T *ᵥ ((rentM T lam dk₁)⁻¹ *ᵥ
        (errToeplitz T (fun m => dk₁ m - dk₂ m) *ᵥ ((rentM T lam dk₂)⁻¹ *ᵥ y)))) := by
  have key : (rentM T lam dk₁)⁻¹ *ᵥ y - (rentM T lam dk₂)⁻¹ *ᵥ y =
      lam • ((rentM T lam dk₁)⁻¹ *ᵥ
        (errToeplitz T (fun m => dk₁ m - dk₂ m) *ᵥ ((rentM T lam dk₂)⁻¹ *ᵥ y))) := by
    set m₂ := (rentM T lam dk₂)⁻¹ *ᵥ y with hm₂
    have h2 : rentM T lam dk₂ *ᵥ m₂ = y := rentM_mulVec_inv lam dk₂ y
    have hM : rentM T lam dk₂ - rentM T lam dk₁ = lam • errToeplitz T (fun m => dk₁ m - dk₂ m) := by
      rw [rentM, rentM, ← errToeplitz_sub, smul_sub]
      abel
    have hdiff : y - rentM T lam dk₁ *ᵥ m₂ = lam • (errToeplitz T (fun m => dk₁ m - dk₂ m) *ᵥ m₂) := by
      calc y - rentM T lam dk₁ *ᵥ m₂ = rentM T lam dk₂ *ᵥ m₂ - rentM T lam dk₁ *ᵥ m₂ := by rw [h2]
        _ = (rentM T lam dk₂ - rentM T lam dk₁) *ᵥ m₂ := (sub_mulVec _ _ _).symm
        _ = _ := by rw [hM, smul_mulVec]
    calc (rentM T lam dk₁)⁻¹ *ᵥ y - m₂
        = (rentM T lam dk₁)⁻¹ *ᵥ y - (rentM T lam dk₁)⁻¹ *ᵥ (rentM T lam dk₁ *ᵥ m₂) := by
          rw [rentM_inv_mulVec]
      _ = (rentM T lam dk₁)⁻¹ *ᵥ (y - rentM T lam dk₁ *ᵥ m₂) := (mulVec_sub _ _ _).symm
      _ = _ := by rw [hdiff, mulVec_smul]
  rw [rentA, rentA, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, smul_mulVec, ← smul_sub, ← mulVec_sub, key,
    mulVec_smul, smul_smul, sq]

/-- **Bilinear perturbation bound between two kernel errors**:
`|xᵀ (A₁ - A₂) y| ≤ λ² T ‖Δk₁ - Δk₂‖₁ / ((1 - λ ε₁)(1 - λ ε₂)) ‖x‖ ‖y‖`. -/
theorem rentA_bilin_bound2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hlam : 0 ≤ lam)
    (h1 : lam * kernelErr T dk₁ < 1) (h2 : lam * kernelErr T dk₂ < 1) (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentA T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentA T lam dk₂ *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) * (nrm x * nrm y) := by
  have hd1 : 0 < 1 - lam * kernelErr T dk₁ := by linarith
  have hd2 : 0 < 1 - lam * kernelErr T dk₂ := by linarith
  rw [← dotProduct_sub, rentA_mulVec_sub2, dotProduct_smul, smul_eq_mul, dot_mulVec_eq_transpose,
    abs_mul, abs_of_nonneg (sq_nonneg lam)]
  set E := kernelErr T (fun m => dk₁ m - dk₂ m) with hE
  set m₂ := (rentM T lam dk₂)⁻¹ *ᵥ y with hm₂
  set v := errToeplitz T (fun m => dk₁ m - dk₂ m) *ᵥ m₂ with hv
  set u := (rentM T lam dk₁)⁻¹ *ᵥ v with hu
  have hE0 : 0 ≤ E := kernelErr_nonneg _
  have ha := abs_dot_le ((onesLower T)ᵀ *ᵥ x) u
  have hb := nrm_onesLower_transpose_le x
  have hc : nrm u * (1 - lam * kernelErr T dk₁) ≤ nrm v := nrm_rentM_inv_le lam dk₁ hlam v
  have hdd : nrm v ≤ E * nrm m₂ := nrm_errToeplitz_le (fun m => dk₁ m - dk₂ m) m₂
  have he : nrm m₂ * (1 - lam * kernelErr T dk₂) ≤ nrm y := nrm_rentM_inv_le lam dk₂ hlam y
  have hm' : nrm m₂ ≤ nrm y / (1 - lam * kernelErr T dk₂) := by rw [le_div_iff₀ hd2]; exact he
  have hv' : nrm v ≤ E * (nrm y / (1 - lam * kernelErr T dk₂)) :=
    hdd.trans (mul_le_mul_of_nonneg_left hm' hE0)
  have hu' : nrm u ≤ E * (nrm y / (1 - lam * kernelErr T dk₂)) / (1 - lam * kernelErr T dk₁) := by
    rw [le_div_iff₀ hd1]
    exact hc.trans hv'
  have hx0 := nrm_nonneg x
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  calc lam ^ 2 * |((onesLower T)ᵀ *ᵥ x) ⬝ᵥ u|
      ≤ lam ^ 2 * (nrm ((onesLower T)ᵀ *ᵥ x) * nrm u) := mul_le_mul_of_nonneg_left ha (sq_nonneg lam)
    _ ≤ lam ^ 2 * ((T * nrm x) *
          (E * (nrm y / (1 - lam * kernelErr T dk₂)) / (1 - lam * kernelErr T dk₁))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam)
        exact mul_le_mul hb hu' (nrm_nonneg _) (mul_nonneg hT0 hx0)
    _ = lam ^ 2 * T * E / ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) *
          (nrm x * nrm y) := by
        field_simp

/-- The same bound for the symmetric parts. -/
theorem rentQ_bilin_bound2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hlam : 0 ≤ lam)
    (h1 : lam * kernelErr T dk₁ < 1) (h2 : lam * kernelErr T dk₂ < 1) (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentQ T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentQ T lam dk₂ *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) * (nrm x * nrm y) := by
  rw [rentQ_bilin, rentQ_bilin]
  have ha := rentA_bilin_bound2 lam dk₁ dk₂ hlam h1 h2 x y
  have hb := rentA_bilin_bound2 lam dk₁ dk₂ hlam h1 h2 y x
  rw [mul_comm (nrm y) (nrm x)] at hb
  have e : (x ⬝ᵥ (rentA T lam dk₁ *ᵥ y) + y ⬝ᵥ (rentA T lam dk₁ *ᵥ x)) / 2 -
      (x ⬝ᵥ (rentA T lam dk₂ *ᵥ y) + y ⬝ᵥ (rentA T lam dk₂ *ᵥ x)) / 2 =
      ((x ⬝ᵥ (rentA T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentA T lam dk₂ *ᵥ y)) +
        (y ⬝ᵥ (rentA T lam dk₁ *ᵥ x) - y ⬝ᵥ (rentA T lam dk₂ *ᵥ x))) / 2 := by ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (x ⬝ᵥ (rentA T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentA T lam dk₂ *ᵥ y))
    (y ⬝ᵥ (rentA T lam dk₁ *ᵥ x) - y ⬝ᵥ (rentA T lam dk₂ *ᵥ x))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `𝟏ᵀ g₁ - 𝟏ᵀ g₂ = g₂ᵀ (Q₂ - Q₁) g₁` for `g_j = Q_j⁻¹ 𝟏`. -/
theorem value_diff_identity2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hQ1 : (rentQ T lam dk₁).PosDef)
    (hQ2 : (rentQ T lam dk₂).PosDef) :
    onesVec T ⬝ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T) - onesVec T ⬝ᵥ ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) =
      ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam dk₂ *ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T)) -
      ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam dk₁ *ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T)) := by
  set g₁ := (rentQ T lam dk₁)⁻¹ *ᵥ onesVec T with hg₁
  set g₂ := (rentQ T lam dk₂)⁻¹ *ᵥ onesVec T with hg₂
  have hQg1 : rentQ T lam dk₁ *ᵥ g₁ = onesVec T := rentQ_mulVec_inv lam dk₁ hQ1 _
  have hQg2 : rentQ T lam dk₂ *ᵥ g₂ = onesVec T := rentQ_mulVec_inv lam dk₂ hQ2 _
  have e1 : onesVec T ⬝ᵥ g₁ = g₂ ⬝ᵥ (rentQ T lam dk₂ *ᵥ g₁) := by
    rw [← hQg2, symm_dot_of_transpose _ (rentQ_transpose lam dk₂)]
  have e2 : onesVec T ⬝ᵥ g₂ = g₂ ⬝ᵥ (rentQ T lam dk₁ *ᵥ g₁) := by
    rw [hQg1, dotProduct_comm]
  rw [e1, e2]

/-- **Values at two kernel errors.** Under the condition of Theorem `thm:rents`(ii) for both,
`|V(Δk₁) - V(Δk₂)| ≤ 4 Σ₀ T² ‖Δk₁ - Δk₂‖₁ / ((1 - λ ε₁)(1 - λ ε₂))`. -/
theorem rentValue_diff_le (Sig0 lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hc1 : lam * T * kernelErr T dk₁ ≤ (1 - lam * kernelErr T dk₁) / 4)
    (hc2 : lam * T * kernelErr T dk₂ ≤ (1 - lam * kernelErr T dk₂) / 4) :
    |rentValue T Sig0 lam dk₁ - rentValue T Sig0 lam dk₂| ≤
      4 * Sig0 * T ^ 2 * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) := by
  have hQ1 := rentQ_posDef lam dk₁ hlam hc1
  have hQ2 := rentQ_posDef lam dk₂ hlam hc2
  have hl1 := lam_err_le lam dk₁ hlam.le hc1
  have hl2 := lam_err_le lam dk₂ hlam.le hc2
  have hd1 : 0 < 1 - lam * kernelErr T dk₁ := by linarith
  have hd2 : 0 < 1 - lam * kernelErr T dk₂ := by linarith
  have hdiff := value_diff_identity2 lam dk₁ dk₂ hQ1 hQ2
  set E := kernelErr T (fun m => dk₁ m - dk₂ m) with hE
  have hE0 : 0 ≤ E := kernelErr_nonneg _
  set g₁ := (rentQ T lam dk₁)⁻¹ *ᵥ onesVec T with hg₁
  set g₂ := (rentQ T lam dk₂)⁻¹ *ᵥ onesVec T with hg₂
  have hQg1 : rentQ T lam dk₁ *ᵥ g₁ = onesVec T := rentQ_mulVec_inv lam dk₁ hQ1 _
  have hQg2 : rentQ T lam dk₂ *ᵥ g₂ = onesVec T := rentQ_mulVec_inv lam dk₂ hQ2 _
  have hn1 : nrm g₁ ≤ 4 / lam * nrm (onesVec T) := nrm_rentQ_inv_le lam dk₁ hlam hc1 g₁ _ hQg1
  have hn2 : nrm g₂ ≤ 4 / lam * nrm (onesVec T) := nrm_rentQ_inv_le lam dk₂ hlam hc2 g₂ _ hQg2
  have hbil := rentQ_bilin_bound2 lam dk₁ dk₂ hlam.le (by linarith) (by linarith) g₂ g₁
  rw [← hE] at hbil
  have h1T : nrm (onesVec T) * nrm (onesVec T) = T := nrm_onesVec_mul_self
  have h10 := nrm_nonneg (onesVec T)
  have h4l : 0 < 4 / lam := by positivity
  have hB : nrm g₂ * nrm g₁ ≤ (4 / lam) ^ 2 * T := by
    calc nrm g₂ * nrm g₁ ≤ (4 / lam * nrm (onesVec T)) * (4 / lam * nrm (onesVec T)) :=
          mul_le_mul hn2 hn1 (nrm_nonneg _) (mul_nonneg h4l.le h10)
      _ = (4 / lam) ^ 2 * (nrm (onesVec T) * nrm (onesVec T)) := by ring
      _ = (4 / lam) ^ 2 * T := by rw [h1T]
  have hβ0 : 0 ≤ lam ^ 2 * T * E /
      ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) := by positivity
  have habs : |onesVec T ⬝ᵥ g₁ - onesVec T ⬝ᵥ g₂| ≤
      lam ^ 2 * T * E / ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) *
        ((4 / lam) ^ 2 * T) := by
    rw [hdiff, abs_sub_comm]
    exact le_trans hbil (mul_le_mul_of_nonneg_left hB hβ0)
  have hV : rentValue T Sig0 lam dk₁ - rentValue T Sig0 lam dk₂ =
      Sig0 / 4 * (onesVec T ⬝ᵥ g₁ - onesVec T ⬝ᵥ g₂) := by
    rw [rentValue, rentValue]
    ring
  rw [hV, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Sig0 / 4)]
  calc Sig0 / 4 * |onesVec T ⬝ᵥ g₁ - onesVec T ⬝ᵥ g₂|
      ≤ Sig0 / 4 * (lam ^ 2 * T * E / ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) *
          ((4 / lam) ^ 2 * T)) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 4 * Sig0 * T ^ 2 * E / ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) := by
        field_simp

/-- **The unconstrained optimal schedule exists and is bounded.** Under the condition of Theorem `thm:rents`(ii),
`b* = ½ Q⁻¹ 𝟏` maximizes the insider's expected profit over all schedules, is the only maximizer, attains
`V(Δk)`, and has `‖b*‖ ≤ (2/λ) ‖𝟏‖ = (2/λ) √T`: a bound that does not depend on the kernels. -/
theorem optimal_schedule_bounded (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 < Sig0) (hlam : 0 < lam)
    (hc : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    (∀ b, rentObjective T Sig0 lam dk b ≤
      rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T))) ∧
    (∀ b, rentObjective T Sig0 lam dk b =
      rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) →
      b = (1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) ∧
    rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) =
      rentValue T Sig0 lam dk ∧
    nrm ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) ≤ 2 / lam * nrm (onesVec T) ∧
    nrm (onesVec T) * nrm (onesVec T) = T := by
  have hQ := rentQ_posDef lam dk hlam hc
  obtain ⟨hmax, huniq, hval⟩ := rents_optimum lam Sig0 dk hQ hSig
  refine ⟨hmax, huniq, hval, ?_, nrm_onesVec_mul_self⟩
  have hQg : rentQ T lam dk *ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T) = onesVec T := rentQ_mulVec_inv lam dk hQ _
  have hn := nrm_rentQ_inv_le lam dk hlam hc _ _ hQg
  rw [nrm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e : 2 / lam * nrm (onesVec T) = 1 / 2 * (4 / lam * nrm (onesVec T)) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hn (by norm_num)

/-- **Theorem S8.4(ii), the insider's values.** The Gauss and Radau economies (kernels `k^G`, `k^R` on rates `c + d s`,
total weight `W`, `ρ = |c| + |d| < 1`) with the same dealer rule `(λ, k̂)`, both under the condition of Theorem
`thm:rents`(ii). The unconstrained optimal schedules exist in both and are bounded by `(2/λ) √T`, and
`|V^G - V^R| ≤ 8 Σ₀ T² W |d|³ / ((1 - ρ)⁴ (1 - λ ε_G)(1 - λ ε_R))`. -/
theorem eqhalt_ii_unconstrained (W c d σ lam Sig0 : ℝ) (khat : ℕ → ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3)
    (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 < lam) (hSig : 0 < Sig0)
    (hG : lam * T * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m)) / 4)
    (hR : lam * T * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m)) / 4) :
    (∀ b, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) b ≤
      rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m)) ∧
    (∀ b, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) b ≤
      rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m)) ∧
    (∃ bG : Fin T → ℝ, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) bG =
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) ∧
      nrm bG ≤ 2 / lam * nrm (onesVec T)) ∧
    (∃ bR : Fin T → ℝ, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) bR =
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) ∧
      nrm bR ≤ 2 / lam * nrm (onesVec T)) ∧
    |rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) -
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m)| ≤
      4 * Sig0 * T ^ 2 * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) /
        ((1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m)) *
          (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m))) := by
  obtain ⟨hmaxG, -, hvalG, hbG, -⟩ := optimal_schedule_bounded Sig0 lam
    (fun m => Paper1Revision55b.kG W c d σ m - khat m) hSig hlam hG
  obtain ⟨hmaxR, -, hvalR, hbR, -⟩ := optimal_schedule_bounded Sig0 lam
    (fun m => Paper1Revision55b.kR W c d m - khat m) hSig hlam hR
  refine ⟨fun b => (hmaxG b).trans hvalG.le, fun b => (hmaxR b).trans hvalR.le, ⟨_, hvalG, hbG⟩,
    ⟨_, hvalR, hbR⟩, ?_⟩
  have h := rentValue_diff_le Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m)
    (fun m => Paper1Revision55b.kR W c d m - khat m) hSig.le hlam hG hR
  have hl1 := lam_err_le lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) hlam.le hG
  have hl2 := lam_err_le lam (fun m => Paper1Revision55b.kR W c d m - khat m) hlam.le hR
  have hgap : kernelErr T (fun m => (Paper1Revision55b.kG W c d σ m - khat m) -
      (Paper1Revision55b.kR W c d m - khat m)) ≤ 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4 := by
    unfold kernelErr
    have e : ∀ m, (Paper1Revision55b.kG W c d σ m - khat m) - (Paper1Revision55b.kR W c d m - khat m) =
        Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kR W c d m := fun m => by ring
    simp_rw [e]
    exact Paper1Revision55b.kernel_gap_l1_le W c d σ hW hσ hσ0 hρ (T - 1)
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (mul_pos (by linarith) (by linarith)).le
  exact mul_le_mul_of_nonneg_left hgap (by positivity)

/-- The condition is satisfiable in both economies at once: a dealer who uses the Gauss kernel, with
`λ (4T + 1) · 2W|d|³/(1 - ρ)⁴ ≤ 1`. -/
theorem eqhalt_ii_condition_example (W c d σ lam : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hsmall : lam * (4 * T + 1) * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) ≤ 1) :
    lam * T * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kG W c d σ m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kG W c d σ m)) / 4 ∧
    lam * T * kernelErr T (fun m => Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m)) / 4 := by
  constructor
  · have h0 : kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kG W c d σ m) = 0 := by
      simp [kernelErr]
    rw [h0]
    norm_num
  · rw [rents_condition_iff]
    have hgap : kernelErr T (fun m => Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m) ≤
        2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4 := by
      unfold kernelErr
      have e : ∀ m, |Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m| =
          |Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kR W c d m| := fun m => abs_sub_comm _ _
      simp_rw [e]
      exact Paper1Revision55b.kernel_gap_l1_le W c d σ hW hσ hσ0 hρ (T - 1)
    have hT : (0 : ℝ) ≤ lam * (4 * T + 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hgap hT).trans hsmall

end Paper1Revision65
