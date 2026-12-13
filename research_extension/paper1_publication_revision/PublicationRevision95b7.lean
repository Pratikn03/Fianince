import PublicationRevision87c
import PublicationRevision95b5
import CurrentProofs.Paper1GaussRadau

/-!
# Paper 1, Revision 95b7: market-wide versus targeted intervention (Online Supplement Proposition `prop:target`, S5.1)

* `supp_S5_1_i_cut`, `supp_S5_1_i_identity`, `supp_S5_1_i_no_rate`: the uniform cut, the identity `S = 1 - κ/∑ υ_t`,
  and the fact that the identity alone gives no estimator: without a bound on the memories, no number of experiments of
  any finite depth recovers the budget over the stable class.
* `two_rules`: the two-point Gauss and Gauss-Radau rules in closed form.
* `normal_exact_test`: the exact (Neyman-Pearson) bound for two normal records with a common variance.
* `supp_S5_1_ii_budgets`, `supp_S5_1_ii_records`: the pair for `K = 2`.
* `supp_S5_1_iii`: the targeted decision from tagged flows; the number of records does not depend on the spacing.
-/

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM

section UniformCut

/-- The feedback budget `S = a + κ ∑ w_i/(1 - r_i)`. -/
noncomputable def budget {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : ℝ := a+∑ i, contrib κ (w i) (r i)

theorem budget_eq {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : budget a κ w r = a+κ*∑ i, w i/(1-r i) := by
  unfold budget contrib
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **S5.1(i), the uniform cut.** Scaling all weights by `θ` gives the budget `a + θ (S - a)`, so a cut meets the
ceiling exactly when `a + θ (S - a) ≤ s̄`; for `a < s̄` and `a < S` the largest feasible scale in `[0, 1]` is
`min {1, (s̄ - a)/(S - a)}`. -/
theorem supp_S5_1_i_cut {K : ℕ} (a κ sbar : ℝ) (w r : Fin K → ℝ) (ha : a < sbar) (hS : a < budget a κ w r) :
    (∀ θ, budget a κ (fun i => θ*w i) r = a+θ*(budget a κ w r-a)) ∧
    (∀ θ, budget a κ (fun i => θ*w i) r ≤ sbar ↔ a+θ*(budget a κ w r-a) ≤ sbar) ∧
    IsGreatest {θ | θ ∈ Icc (0:ℝ) 1 ∧ budget a κ (fun i => θ*w i) r ≤ sbar} (min 1 ((sbar-a)/(budget a κ w r-a))) := by
  have h1 (θ : ℝ) : budget a κ (fun i => θ*w i) r = a+θ*(budget a κ w r-a) := by
    unfold budget contrib
    rw [add_sub_cancel_left, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hp : 0 < budget a κ w r-a := by linarith
  have hq : 0 < (sbar-a)/(budget a κ w r-a) := div_pos (by linarith) hp
  refine ⟨h1, fun θ => by rw [h1], ⟨⟨(lt_min one_pos hq).le, min_le_left _ _⟩, ?_⟩, ?_⟩
  · rw [h1]
    have := mul_le_mul_of_nonneg_right (min_le_right 1 ((sbar-a)/(budget a κ w r-a))) hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at this
    linarith
  · rintro θ ⟨h2, h3⟩
    rw [h1] at h3
    exact le_min h2.2 (by rw [le_div_iff₀ hp]; linarith)

/-- **S5.1(i), the identity.** In a stable economy with nonnegative weights the responses are summable and
`S = 1 - κ/∑ υ_t`. -/
theorem supp_S5_1_i_identity {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hS : budget a κ w r < 1) :
    HasSum (priceResp a κ w r) (κ/(1-budget a κ w r)) ∧ budget a κ w r = 1-κ/∑' t, priceResp a κ w r t := by
  have hb := budget_eq a κ w r
  set S := budget a κ w r with hSdef
  have h1S : 0 < 1-S := by linarith
  set φ : ℕ → ℝ := Paper1Revision40.passiveAR Finset.univ w r a κ with hφ
  set ψ : ℕ → ℝ := Paper1Revision86.response Finset.univ w r a κ with hψ
  have hφs : HasSum φ S := by
    rw [hb]
    exact Paper1Revision40.passive_ar_hasSum Finset.univ w r a κ fun i _ => ⟨⟨hr i, (hr1 i).le⟩, hr1 i⟩
  have hφ0 (j : ℕ) : 0 ≤ φ j :=
    Paper1Revision40.passive_ar_nonneg Finset.univ w r a κ ha hκ.le (fun i _ => hw i) (fun i _ => hr i) j
  have hφn : Summable fun j => ‖φ j‖ := by simpa only [Real.norm_of_nonneg (hφ0 _)] using hφs.summable
  have hψ0 : ψ 0 = 1 := Paper1Revision86.response_zero
  have hψr (j : ℕ) : ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k) := Paper1Revision86.response_step j
  have hψn : Summable fun j => ‖ψ j‖ := Paper1Revision86.response_summable φ ψ (1-S) h1S hφn
    (by simp only [Real.norm_of_nonneg (hφ0 _)]; rw [hφs.tsum_eq]; linarith) hψ0 hψr
  have hψs : Summable ψ := hψn.of_norm
  have e1 : (∑' j, ψ (j+1)) = S*∑' j, ψ j := by
    rw [← hφs.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hφn hψn]
    exact tsum_congr fun j => hψr j
  have e2 := hψs.tsum_eq_zero_add
  rw [hψ0, e1] at e2
  have e3 : (∑' j, ψ j) = 1/(1-S) := by rw [eq_div_iff h1S.ne']; linarith
  have hsum : HasSum (priceResp a κ w r) (κ/(1-S)) := by
    have := hψs.hasSum.mul_left κ
    rw [e3, mul_one_div] at this
    exact this
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq]
  field_simp
  ring

/-- **S5.1(i), no unconditional rate.** The class of all stable economies with one group, weight `w > 0`, memory
`r ∈ [0, 1)` and budget at most `a + b < 1`. For every number `N` of experiments, every depth `T` and every noise
variance, no procedure recovers the budget within `tol < b/4` with probability above one half: slow memories hide the
budget in the responses beyond the record. So the identity needs a tail bound. -/
theorem supp_S5_1_i_no_rate (a κ b : ℝ) (hκ : 0 < κ) (hb : 0 < b) (N T T' : ℕ) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hσf : σf2 ≠ 0) (tol α : ℝ) (htol : tol < b/4) (hα : α < 1/2) :
    ¬ Recovers N T T' σ2 σf2 tol α {p : Member Empty 1 | ∃ w r : Fin 1 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, r i ∈ Ico (0:ℝ) 1) ∧
      budget a κ w r ≤ a+b ∧ p = ⟨priceResp a κ w r, fun e => e.elim, fun _ => budget a κ w r⟩} := by
  intro hrec
  -- two economies with memory `1 - δ` and contributions `b` and `b/2`
  obtain ⟨H, hH, hHb⟩ := p1_response_bound a κ (b/κ) (by positivity) T
  set Gc : ℝ := ∑ t ∈ Finset.range T, p1GapConst a |κ| (b/κ) H t with hGc
  have hGc0 : 0 ≤ Gc := Finset.sum_nonneg fun t _ => p1GapConst_nonneg a |κ| _ H (abs_nonneg _) (by positivity) hH t
  have hσp : (0:ℝ) < σ2 := by positivity
  set M : ℝ := N*((b/(2*κ)*Gc)^2/σ2) with hM
  have hM0 : 0 ≤ M := by positivity
  set c : ℝ := 4*(1-2*α)^2 with hc
  have h12 : 0 < 1-2*α := by linarith
  have hc0 : 0 < c := by positivity
  set δ : ℝ := min 1 (c/(2*(M+1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ^2*M < c := by
    have h1 : δ*(2*(M+1)) ≤ c := by
      have := min_le_right 1 (c/(2*(M+1)))
      rwa [← hδ, le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hδ0.le hM0, mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ0.le hM0)]
  let w (u : ℝ) : Fin 1 → ℝ := fun _ => u*δ/κ
  let r : Fin 1 → ℝ := fun _ => 1-δ
  have hbud (u : ℝ) : budget a κ (w u) r = a+u := by
    unfold budget contrib
    rw [Fin.sum_univ_one]
    show a+κ*(u*δ/κ)/(1-(1-δ)) = a+u
    rw [sub_sub_cancel]
    field_simp
  have hmem (u : ℝ) (hu : 0 < u) (hub : u ≤ b) :
      (⟨priceResp a κ (w u) r, fun e => e.elim, fun _ => budget a κ (w u) r⟩ :
      Member Empty 1) ∈ {p : Member Empty 1 | ∃ w r : Fin 1 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, r i ∈ Ico (0:ℝ) 1) ∧
        budget a κ w r ≤ a+b ∧ p = ⟨priceResp a κ w r, fun e => e.elim, fun _ => budget a κ w r⟩} :=
    ⟨w u, r, fun _ => by positivity, fun _ => ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩,
      by rw [hbud]; linarith, rfl⟩
  have hl := recovers_lower hσ hσf hα.le hrec _ _ (hmem b hb le_rfl) (hmem (b/2) (by positivity) (by linarith)) 0 (by
    show 2*tol < |budget a κ (w b) r-budget a κ (w (b/2)) r|
    rw [hbud, hbud, show a+b-(a+b/2) = b/2 by ring, abs_of_pos (by positivity)]; linarith)
  have hk (u : ℝ) (j : ℕ) : kern (w u) r j = u*δ/κ*(1-δ)^j := by
    unfold kern
    exact Fin.sum_univ_one _
  have hpow (j : ℕ) : 0 ≤ (1-δ)^j ∧ (1-δ)^j ≤ 1 := ⟨pow_nonneg (by linarith) j, pow_le_one₀ (by linarith) (by linarith)⟩
  have hkb (u : ℝ) (hu : 0 ≤ u) (hub : u ≤ b) (j : ℕ) : |kern (w u) r j| ≤ b/κ := by
    rw [hk, abs_of_nonneg (mul_nonneg (by positivity) (hpow j).1)]
    calc u*δ/κ*(1-δ)^j ≤ u*δ/κ*1 := mul_le_mul_of_nonneg_left (hpow j).2 (by positivity)
      _ ≤ b/κ := by
          rw [mul_one]; refine div_le_div_of_nonneg_right ?_ hκ.le
          nlinarith
  have hlb := priceResp_loop a κ (w b) r
  have hlh := priceResp_loop a κ (w (b/2)) r
  have hgap := p1_impulse_gap_finite_horizon a κ (b/κ) H (b/(2*κ)*δ) _ _ _ _ T (by positivity) hH (by positivity) hlb.1
    hlh.1 hlb.2 hlh.2 (hkb b hb.le le_rfl)
    (fun s hs => hHb _ _ hlh.1 hlh.2 (hkb (b/2) (by positivity) (by linarith)) s hs.le) (fun j _ => by
      rw [hk, hk, show b*δ/κ*(1-δ)^j-b/2*δ/κ*(1-δ)^j = b/(2*κ)*δ*(1-δ)^j by field_simp; ring,
        abs_of_nonneg (mul_nonneg (by positivity) (hpow j).1)]
      exact mul_le_of_le_one_right (by positivity) (hpow j).2)
  have hsum : (∑ t ∈ Finset.range T, |priceResp a κ (w b) r t-priceResp a κ (w (b/2)) r t|) ≤ b/(2*κ)*δ*Gc := by
    rw [hGc, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => hgap t (Finset.mem_range.mp ht)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hl
  have h3 : (N:ℝ)*((∑ t ∈ Finset.range T, |priceResp a κ (w b) r t-priceResp a κ (w (b/2)) r t|)^2/σ2) ≤ δ^2*M := by
    calc _ ≤ (N:ℝ)*((b/(2*κ)*δ*Gc)^2/σ2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum 2) hσp.le) (Nat.cast_nonneg _)
      _ = δ^2*M := by rw [hM]; ring
  linarith

end UniformCut

section Pair

/-- The two-point rules in closed form: Gauss nodes `∓√(1/3)` with weights `1/2`, Radau nodes `-1, 1/3` with weights
`1/4, 3/4`. -/
theorem two_rules : IsGaussRule grGNode grGWeight ∧ IsRadauRule grRNode grRWeight := by
  have hs0 : 0 < Real.sqrt (1/3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)
  have hint (p : ℝ[X]) (hp : p.natDegree < 4) : (∫ x in (-1:ℝ)..1, p.eval x)/2 = p.coeff 0+p.coeff 2/3 := by
    simp only [Polynomial.eval_eq_sum_range' hp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow, integral_pow, integral_pow]
    · simp only [smul_eq_mul]; norm_num; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨⟨fun i j hij => ?_, p1_gr_positive_weights.1, fun p hp => ?_⟩,
    ⟨fun i j hij => ?_, p1_gr_positive_weights.2, fun i hi => ?_, fun p hp => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [grGNode] at hij ⊢
  · have hd : p.natDegree < 4 := by omega
    rw [hint p hd]
    simp only [Polynomial.eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one,
      Fin.sum_univ_two, grGWeight, grGNode, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination p.coeff 2*hsq
  · fin_cases i <;> fin_cases j <;> (simp [grRNode] at hij ⊢; try norm_num)
  · have : i = 0 := Fin.ext hi
    subst this; rfl
  · have hd : p.natDegree < 4 := by omega
    have hc : p.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hint p hd]
    simp only [Polynomial.eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one,
      Fin.sum_univ_two, grRWeight, grRNode, Matrix.cons_val_zero, Matrix.cons_val_one, hc]
    ring

/-- Memories of the pair: `r_c + Δ s_i`. -/
noncomputable def gaussRate (rc Δ : ℝ) : Fin 2 → ℝ := rate rc Δ grGNode

/-- Memories of the second economy. -/
noncomputable def radauRate (rc Δ : ℝ) : Fin 2 → ℝ := rate rc Δ grRNode

/-- The largest activity `max_i w_i/(1 - r_i)` of a two-group economy. -/
noncomputable def qMax (w r : Fin 2 → ℝ) : ℝ := max (w 0/(1-r 0)) (w 1/(1-r 1))

/-- The budget after halting a group with the largest activity. -/
noncomputable def postHalt (a κ : ℝ) (w r : Fin 2 → ℝ) : ℝ := budget a κ w r-κ*qMax w r

/-- **S5.1(ii), the budgets.** With total weight `W` and centre `r_c < 1`: the largest normalized weights
`(1-r_c) q_max/W` tend to `1/2` and `3/4`; the budgets differ by at most `C Δ³`; the difference of the largest
activities is `W/(4(1-r_c))` up to `C Δ`; and for small spacings every ceiling in the nonempty interval between the two
post-halt budgets is met by the Radau economy and breached by the Gauss economy. -/
theorem supp_S5_1_ii_budgets (a κ W rc : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) :
    let G := fun Δ => (fun i => W*grGWeight i, gaussRate rc Δ)
    let R := fun Δ => (fun i => W*grRWeight i, radauRate rc Δ)
    Tendsto (fun Δ => (1-rc)*qMax (G Δ).1 (G Δ).2/W) (𝓝 0) (𝓝 (1/2)) ∧
    Tendsto (fun Δ => (1-rc)*qMax (R Δ).1 (R Δ).2/W) (𝓝 0) (𝓝 (3/4)) ∧
    ∃ C > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
      |budget a κ (G Δ).1 (G Δ).2-budget a κ (R Δ).1 (R Δ).2| ≤ C*Δ^3 ∧
      |qMax (R Δ).1 (R Δ).2-qMax (G Δ).1 (G Δ).2-W/(4*(1-rc))| ≤ C*Δ ∧
      postHalt a κ (R Δ).1 (R Δ).2 < postHalt a κ (G Δ).1 (G Δ).2 ∧
      ∀ sbar, postHalt a κ (R Δ).1 (R Δ).2 ≤ sbar → sbar < postHalt a κ (G Δ).1 (G Δ).2 →
        postHalt a κ (R Δ).1 (R Δ).2 ≤ sbar ∧ ¬ postHalt a κ (G Δ).1 (G Δ).2 ≤ sbar := by
  intro G R
  set u := 1-rc with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hs0 : 0 < Real.sqrt (1/3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)
  set s3 := Real.sqrt (1/3 : ℝ) with hs3
  have hs1 : s3 < 1 := by nlinarith
  have g0 (Δ : ℝ) : 1-(G Δ).2 0 = u+Δ*s3 := by simp only [G, gaussRate, rate, grGNode, Matrix.cons_val_zero, hu]; ring
  have g1 (Δ : ℝ) : 1-(G Δ).2 1 = u-Δ*s3 := by show 1-(rc+Δ*s3) = _; rw [hu]; ring
  have r0 (Δ : ℝ) : 1-(R Δ).2 0 = u+Δ := by simp only [R, radauRate, rate, grRNode, Matrix.cons_val_zero, hu]; ring
  have r1 (Δ : ℝ) : 1-(R Δ).2 1 = u-Δ/3 := by show 1-(rc+Δ*(1/3)) = _; rw [hu]; ring
  have w0 (Δ : ℝ) : (G Δ).1 0 = W/2 ∧ (G Δ).1 1 = W/2 ∧ (R Δ).1 0 = W/4 ∧ (R Δ).1 1 = 3*W/4 := by
    simp only [G, R, grGWeight, grRWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have qG (Δ : ℝ) : qMax (G Δ).1 (G Δ).2 = max (W/2/(u+Δ*s3)) (W/2/(u-Δ*s3)) := by
    unfold qMax; rw [g0, g1, (w0 Δ).1, (w0 Δ).2.1]
  have qR (Δ : ℝ) : qMax (R Δ).1 (R Δ).2 = max (W/4/(u+Δ)) (3*W/4/(u-Δ/3)) := by
    unfold qMax; rw [r0, r1, (w0 Δ).2.2.1, (w0 Δ).2.2.2]
  have hcont {f g : ℝ → ℝ} {l m : ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h1 : f 0 = l) (h2 : g 0 = m) :
      Tendsto (fun Δ => max (f Δ) (g Δ)) (𝓝 0) (𝓝 (max l m)) := by
    have := Filter.Tendsto.max hf hg
    rwa [h1, h2] at this
  have tG : Tendsto (fun Δ => qMax (G Δ).1 (G Δ).2) (𝓝 0) (𝓝 (W/2/u)) := by
    simp only [qG]
    have := hcont (f := fun Δ => W/2/(u+Δ*s3)) (g := fun Δ => W/2/(u-Δ*s3)) (l := W/2/u) (m := W/2/u)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hu0.ne'))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hu0.ne')) (by simp) (by simp)
    rwa [max_self] at this
  have tR : Tendsto (fun Δ => qMax (R Δ).1 (R Δ).2) (𝓝 0) (𝓝 (3*W/4/u)) := by
    simp only [qR]
    have := hcont (f := fun Δ => W/4/(u+Δ)) (g := fun Δ => 3*W/4/(u-Δ/3)) (l := W/4/u) (m := 3*W/4/u)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hu0.ne'))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hu0.ne')) (by simp) (by simp)
    rwa [max_eq_right (div_le_div_of_nonneg_right (by linarith) hu0.le)] at this
  refine ⟨?_, ?_, ?_⟩
  · have := (tG.const_mul u).div_const W
    rwa [show u*(W/2/u)/W = 1/2 by field_simp] at this
  · have := (tR.const_mul u).div_const W
    rwa [show u*(3*W/4/u)/W = 3/4 by field_simp] at this
  set C : ℝ := 4*κ*W/u^4+2*W/u^2 with hC
  have hC0 : 0 < C := by positivity
  set δ : ℝ := min (min (u/2) 1) (κ*W/(8*u*(κ*C+C))) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨C, hC0, δ, hδ0, fun Δ hΔ hΔδ => ?_⟩
  have d1 : Δ < u/2 := hΔδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : Δ < 1 := hΔδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : Δ*(κ*C+C) < κ*W/(8*u) := by
    have h1 : Δ < κ*W/(8*u*(κ*C+C)) := hΔδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hΔs : 0 < Δ*s3 ∧ Δ*s3 < Δ := ⟨by positivity, by nlinarith⟩
  -- budgets
  have hB : |budget a κ (G Δ).1 (G Δ).2-budget a κ (R Δ).1 (R Δ).2| ≤ C*Δ^3 := by
    have h1 := p1_gr_aggregate_gap W u Δ hW hΔ.le (by linarith)
    have e1 : budget a κ (G Δ).1 (G Δ).2-budget a κ (R Δ).1 (R Δ).2 =
        κ*((∑ i, grIntensity grGWeight grGNode W u Δ i)-∑ i, grIntensity grRWeight grRNode W u Δ i) := by
      rw [budget_eq, budget_eq, add_sub_add_left_eq_sub, ← mul_sub]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> unfold grIntensity <;>
        simp only [G, R, gaussRate, radauRate, rate, hu] <;> congr 1 <;> ring
    rw [e1, abs_mul, abs_of_pos hκ]
    have h2 : 2*W*Δ^3/(u^3*(u-Δ)) ≤ 2*W*Δ^3/(u^3*(u/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc κ * |_| ≤ κ*(2*W*Δ^3/(u^3*(u/2))) := mul_le_mul_of_nonneg_left (h1.trans h2) hκ.le
      _ = 4*κ*W/u^4*Δ^3 := by field_simp; ring
      _ ≤ C*Δ^3 := mul_le_mul_of_nonneg_right (by rw [hC]; linarith [show 0 < 2*W/u^2 by positivity]) (by positivity)
  -- activities
  have hqG : qMax (G Δ).1 (G Δ).2 = W/2/(u-Δ*s3) := by
    rw [qG]; exact max_eq_right (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
  have hqR : qMax (R Δ).1 (R Δ).2 = 3*W/4/(u-Δ/3) := by
    rw [qR]; exact max_eq_right (div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith))
  have hone (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht : t ≤ Δ) : 0 ≤ c/(u-t)-c/u ∧ c/(u-t)-c/u ≤ 2*c/u^2*Δ := by
    have h1 : 0 < u-t := by linarith
    have e1 : c/(u-t)-c/u = c*t/(u*(u-t)) := by field_simp; ring
    rw [e1]
    refine ⟨by positivity, ?_⟩
    calc c*t/(u*(u-t)) ≤ c*Δ/(u*(u/2)) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht hc.le)
          (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hu0.le)
      _ = 2*c/u^2*Δ := by field_simp
  have hQ : |qMax (R Δ).1 (R Δ).2-qMax (G Δ).1 (G Δ).2-W/(4*u)| ≤ C*Δ := by
    rw [hqG, hqR]
    obtain ⟨p1, p2⟩ := hone (W/2) (Δ*s3) (by positivity) hΔs.1.le hΔs.2.le
    obtain ⟨p3, p4⟩ := hone (3*W/4) (Δ/3) (by positivity) (by positivity) (by linarith)
    have e1 : W/(4*u) = 3*W/4/u-W/2/u := by field_simp; ring
    have p5 : 2*(W/2)/u^2*Δ ≤ C*Δ := mul_le_mul_of_nonneg_right (by
      rw [hC, show 2*(W/2)/u^2 = W/u^2 by ring, show 2*W/u^2 = W/u^2+W/u^2 by ring]
      linarith [show 0 < 4*κ*W/u^4 by positivity, show 0 < W/u^2 by positivity]) hΔ.le
    have p6 : 2*(3*W/4)/u^2*Δ ≤ C*Δ := mul_le_mul_of_nonneg_right (by
      rw [hC, show 2*(3*W/4)/u^2 = 3/4*(2*W/u^2) by ring]
      linarith [show 0 < 4*κ*W/u^4 by positivity, show 0 < 2*W/u^2 by positivity]) hΔ.le
    rw [e1, abs_le]
    constructor <;> linarith
  have hlt : postHalt a κ (R Δ).1 (R Δ).2 < postHalt a κ (G Δ).1 (G Δ).2 := by
    unfold postHalt
    have h1 := (abs_le.mp hB).1
    have h2 := (abs_le.mp hQ).1
    have h3 : C*Δ^3 ≤ C*Δ := by
      have : Δ^3 ≤ Δ^1 := pow_le_pow_of_le_one hΔ.le d2.le (by norm_num)
      rw [pow_one] at this
      exact mul_le_mul_of_nonneg_left this hC0.le
    have h4 := mul_le_mul_of_nonneg_left h2 hκ.le
    have h5 : κ*(W/(4*u)) = 2*(κ*W/(8*u)) := by field_simp; ring
    have h6 : 0 < κ*W/(8*u) := by positivity
    have e2 : Δ*(κ*C+C) = κ*(C*Δ)+C*Δ := by ring
    rw [e2] at d3
    nlinarith
  exact ⟨hB, hQ, hlt, fun sbar h1 h2 => ⟨h1, not_le.mpr h2⟩⟩

end Pair

section ExactTest

open Paper1Revision87

/-- The risk of a record is at most the risk of any event: `R(1, 1) ≤ (P₀(A) + P₁(Aᶜ))/2`. -/
theorem lawRisk_le_event {Ω : Type*} [MeasurableSpace Ω] (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    {A : Set Ω} (hA : MeasurableSet A) : lawRisk 1 1 P ≤ 1/2*((P 0).real A+(P 1).real Aᶜ) := by
  have h := hasDensities_sum P
  set f : Fin 2 → Ω → ℝ :=
    ![Paper1Revision52.rdens (P 0) (P 0+P 1), Paper1Revision52.rdens (P 1) (P 0+P 1)]
  have hr : ∀ (i : Fin 2) (B : Set Ω), MeasurableSet B → (P i).real B = ∫ x, B.indicator (f i) x ∂(P 0+P 1) := by
    intro i B hB
    rw [← integral_indicator_one hB, h.integral_eq i]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hx]
  rw [lawRisk_eq h zero_le_one zero_le_one, hr 0 A hA, hr 1 _ hA.compl,
    ← integral_add ((h.integrable 0).indicator hA) ((h.integrable 1).indicator hA.compl)]
  unfold Paper1Revision81.recordRisk
  refine mul_le_mul_of_nonneg_left (integral_mono ?_
    (((h.integrable 0).indicator hA).add ((h.integrable 1).indicator hA.compl)) fun x => ?_) (by norm_num)
  · exact ((h.integrable 0).const_mul 1).inf ((h.integrable 1).const_mul 1)
  · by_cases hx : x ∈ A <;> simp [hx]

/-- The product normal law with a common variance as a multivariate normal law. -/
theorem normalLaw_eq_multivariate {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) :
    (normalLaw m fun _ => v).map (WithLp.toLp 2) =
    multivariateGaussian (WithLp.toLp 2 m) ((v:ℝ) • (1 : Matrix _ _ ℝ)) := by
  have hS : ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul v.2
  have : IsProbabilityMeasure ((normalLaw m fun _ => v).map (WithLp.toLp 2)) :=
    inferInstance
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n)) ?_
  ext t
  unfold normalLaw
  rw [charFun_pi, charFun_multivariateGaussian hS]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_mul, PiLp.inner_apply]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Exact two-point bound.** `z` is the upper quartile of the standard normal law, `Φ(z) = 3/4`. Two normal records
with means `m, m'` and a common variance `v > 0`: a test with both error probabilities at most `1/4` needs
`(2 z)² v ≤ ∑ (m_i - m'_i)²`. -/
theorem normal_exact_test {n : ℕ} (m m' : Fin n → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) (hz : stdCdf z = 3/4)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (h0 : (normalLaw m fun _ => v).real A ≤ 1/4)
    (h1 : (normalLaw m' fun _ => v).real Aᶜ ≤ 1/4) : (2*z)^2*v ≤ ∑ i, (m i-m' i)^2 := by
  have hvp : (0:ℝ) < v := by positivity
  have hsym (x : ℝ) : stdCdf (-x) = 1-stdCdf x := by
    have e1 : (gaussianReal 0 1).real (Ici x) = stdCdf (-x) := by
      rw [stdCdf_eq]
      have h2 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← h2]
      rw [map_measureReal_apply measurable_neg measurableSet_Ici]
      congr 1; ext y; simp
    have hna : (gaussianReal 0 1).real (Iio x) = stdCdf x := by
      rw [stdCdf_eq, measureReal_def, measureReal_def]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1) (a := x))]
    rw [← e1, ← hna, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have hmono (x y : ℝ) (hxy : x < y) : stdCdf x < stdCdf y := by
    rw [stdCdf_eq, stdCdf_eq]
    have h2 : 0 < (gaussianReal 0 1).real (Ioc x y) := by
      rw [measureReal_def]
      refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
      have h3 : volume (Ioc x y) = 0 := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h3
      linarith
    have h3 : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy.le).symm
    rw [h3, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    linarith
  have hz0 : 0 < z := by
    by_contra h
    rw [not_lt] at h
    have h2 := hsym z
    have h3 : stdCdf z ≤ stdCdf (-z) := by
      rcases h.eq_or_lt with h | h
      · rw [h]; simp
      · exact (hmono _ _ (by linarith)).le
    rw [hz] at h2 h3; linarith
  -- transfer to the multivariate law
  let S : Matrix (Fin n) (Fin n) ℝ := (v:ℝ) • 1
  have hS : S.PosDef := Matrix.PosDef.one.smul hvp
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin n)) := fun i => multivariateGaussian (WithLp.toLp 2 (![m, m'] i)) S
  let B : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' A
  have hB : MeasurableSet B := (WithLp.measurable_ofLp 2 _) hA
  have htr (μ : Fin n → ℝ) (E : Set (Fin n → ℝ)) (hE : MeasurableSet E) :
      (multivariateGaussian (WithLp.toLp 2 μ) S).real (WithLp.ofLp ⁻¹' E) = (normalLaw μ fun _ => v).real E := by
    rw [← normalLaw_eq_multivariate μ v, map_measureReal_apply (WithLp.measurable_toLp 2 _)
      ((WithLp.measurable_ofLp 2 _) hE)]
    rfl
  have hrisk := lawRisk_le_event P hB
  have e0 : (P 0).real B = (normalLaw m fun _ => v).real A := htr m A hA
  have e1 : (P 1).real Bᶜ = (normalLaw m' fun _ => v).real Aᶜ := htr m' Aᶜ hA.compl
  rw [e0, e1] at hrisk
  have hg := gaussian_record_risk (fun i => WithLp.toLp 2 (![m, m'] i)) hS one_pos one_pos
  rw [show lawRisk 1 1 P = _ from hg] at hrisk
  set d := Real.sqrt (mahaSq S ((WithLp.toLp 2 (![m, m'] 1) : EuclideanSpace ℝ (Fin n))-WithLp.toLp 2 (![m, m'] 0)))
      with hd
  have hmaha : mahaSq S ((WithLp.toLp 2 (![m, m'] 1) : EuclideanSpace ℝ (Fin n))-WithLp.toLp 2 (![m, m'] 0)) =
      (∑ i, (m i-m' i)^2)/v := by
    unfold mahaSq
    have hinv : S⁻¹ = (v:ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hvp.ne', one_smul]
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have hnn : 0 ≤ ∑ i, (m i-m' i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd2 : d^2 = (∑ i, (m i-m' i)^2)/v := by rw [hd, hmaha, Real.sq_sqrt (by positivity)]
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdz : 2*z ≤ d := by
    unfold gaussRisk at hrisk
    by_cases hdz : d = 0
    · rw [ite_eq_left hdz] at hrisk; norm_num at hrisk; linarith
    rw [ite_eq_right hdz] at hrisk
    have ht : haltThreshold 1 1 d = d/2 := by unfold haltThreshold; simp
    rw [ht, show d/2-d = -(d/2) by ring, hsym] at hrisk
    have h3 : stdCdf z ≤ stdCdf (d/2) := by rw [hz]; linarith
    by_contra hcon
    have := hmono (d/2) z (by linarith)
    linarith
  have h5 : (2*z)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hdz 2
  rw [hd2, le_div_iff₀ hvp] at h5
  exact h5

/-- The quartile exists and is positive. -/
theorem quartile_exists : ∃ z : ℝ, 0 < z ∧ stdCdf z = 3/4 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hc : Continuous stdCdf := by
    refine continuous_iff_continuousAt.mpr fun a => ?_
    have h := StieltjesFunction.measure_singleton (cdf (gaussianReal 0 1)) a
    rw [measure_cdf, measure_singleton] at h
    have h2 := ENNReal.ofReal_eq_zero.mp h.symm
    have h3 : Function.leftLim (cdf (gaussianReal 0 1)) a ≤ cdf (gaussianReal 0 1) a :=
      (monotone_cdf _).leftLim_le le_rfl
    refine (monotone_cdf (gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim.mpr ?_
    rw [StieltjesFunction.rightLim_eq]; linarith
  have h1 : Tendsto stdCdf atTop (𝓝 1) := tendsto_cdf_atTop _
  have h0 : Tendsto stdCdf atBot (𝓝 0) := tendsto_cdf_atBot _
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc
    ((h0.eventually_le_const (by norm_num : (0:ℝ) < 3/4)).exists)
    ((h1.eventually_const_le (by norm_num : (3/4:ℝ) < 1)).exists)
  refine ⟨z, ?_, hz⟩
  by_contra h
  rw [not_lt] at h
  have hm : stdCdf z ≤ stdCdf (-z) := monotone_cdf _ (by linarith)
  have e1 : stdCdf (-z)+stdCdf z = 1 := by
    have h2 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
    have h3 : (gaussianReal 0 1).real (Ici z) = stdCdf (-z) := by
      rw [stdCdf_eq]
      conv_lhs => rw [← h2]
      rw [map_measureReal_apply measurable_neg measurableSet_Ici]
      congr 1; ext y; simp
    have h4 : (gaussianReal 0 1).real (Iio z) = stdCdf z := by
      rw [stdCdf_eq, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1) (a := z))]
    rw [← h3, ← h4, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
    ring
  rw [hz] at hm e1
  linarith

end ExactTest

section Records

open Paper1Revision87 (stdCdf)

/-- The squared distance of the two price responses over the recorded dates. -/
noncomputable def respDist (a κ W rc Δ : ℝ) (T : ℕ) : ℝ := ∑ t ∈ Finset.range T,
  (priceResp a κ (fun i => W*grGWeight i) (gaussRate rc Δ) t-priceResp a κ (fun i => W*grRWeight i) (radauRate rc Δ)
      t)^2

/-- **S5.1(ii), reset records.** For a pair that is stable at the largest spacing `Δm`, there is `c > 0` such that for
every spacing and every record horizon `T`, with the same horizon in the record and in the response norm: a test that
tells the two economies apart from `N` independent price records with normal noise of variance `σ²` and both errors at
most `1/4` has `N ‖υ^G - υ^R‖² ≥ (2 z σ)²`, where `Φ(z) = 3/4`; for `T ≥ 5` the norm is positive, so this is the
printed first inequality, and `(2 z σ)²/‖υ^G - υ^R‖² ≥ c σ² Δ⁻⁶`. -/
theorem supp_S5_1_ii_records (a κ W rc Δm z : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔm : Δm ≤ rc)
    (hwin : rc+Δm < 1) (hst : a+κ*W/(1-rc-Δm) < 1) (hz0 : 0 < z) (hz : stdCdf z = 3/4) :
    ∃ c > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T : ℕ,
      (∀ (N : ℕ) (σ2 : ℝ≥0), σ2 ≠ 0 → ∀ A : Set (Fin N × Fin T → ℝ), MeasurableSet A →
        (normalLaw (fun p : Fin N × Fin T => priceResp a κ (fun i => W*grGWeight i) (gaussRate rc Δ) p.2)
          fun _ => σ2).real A ≤ 1/4 →
        (normalLaw (fun p : Fin N × Fin T => priceResp a κ (fun i => W*grRWeight i) (radauRate rc Δ) p.2)
          fun _ => σ2).real Aᶜ ≤ 1/4 → (2*z)^2*σ2 ≤ N*respDist a κ W rc Δ T) ∧
      (5 ≤ T → 0 < respDist a κ W rc Δ T ∧ ∀ σ2 : ℝ≥0, c*σ2/Δ^6 ≤ (2*z)^2*σ2/respDist a κ W rc Δ T) := by
  have h1ρ : 0 < 1-(rc+Δm) := by linarith
  have hst' : |a|+|κ| * (W/(1-(rc+Δm))) < 1 := by
    rw [abs_of_nonneg ha, abs_of_pos hκ, ← mul_div_assoc, ← sub_sub]; exact hst
  obtain ⟨H, hH, G, hG, hR⟩ := respBound_stable a κ _ _ le_rfl hst'
  set Eg : ℝ := 2*W/(1-(rc+Δm))^4 with hEg
  have hEg0 : 0 < Eg := by positivity
  refine ⟨(2*z)^2/((G+1)*Eg)^2, by positivity, fun Δ hΔ hΔ1 T => ?_⟩
  have hrc0 : 0 ≤ rc := by linarith
  set wG : Fin 2 → ℝ := fun i => W*grGWeight i with hwG
  set wR : Fin 2 → ℝ := fun i => W*grRWeight i with hwR
  have pG (i : Fin 2) : 0 < wG i := mul_pos hW (p1_gr_positive_weights.1 i)
  have pR (i : Fin 2) : 0 < wR i := mul_pos hW (p1_gr_positive_weights.2 i)
  have sG : ∑ i, wG i = W := by rw [hwG, ← Finset.mul_sum, p1_gr_normalized_weights.1, mul_one]
  have sR : ∑ i, wR i = W := by rw [hwR, ← Finset.mul_sum, p1_gr_normalized_weights.2, mul_one]
  have hlG := priceResp_loop a κ wG (gaussRate rc Δ)
  have hlR := priceResp_loop a κ wR (radauRate rc Δ)
  refine ⟨fun N σ2 hσ A hA h0 h1 => ?_, fun hT => ?_⟩
  · -- move the index set to `Fin n`
    let e := Fintype.equivFin (Fin N × Fin T)
    have hmp (m : Fin N × Fin T → ℝ) : (normalLaw (fun k => m (e.symm k)) fun _ => σ2).map
        (MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin T => ℝ) e.symm) = normalLaw m fun _ => σ2 :=
      (measurePreserving_piCongrLeft (fun i => gaussianReal (m i) σ2) e.symm).map_eq
    let g := MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin T => ℝ) e.symm
    have hq (m : Fin N × Fin T → ℝ) (B : Set (Fin N × Fin T → ℝ)) (hB : MeasurableSet B) :
        (normalLaw (fun k => m (e.symm k)) fun _ => σ2).real (g ⁻¹' B) = (normalLaw m fun _ => σ2).real B := by
      rw [← hmp m, map_measureReal_apply (MeasurableEquiv.measurable _) hB]
    have h := normal_exact_test _ _ σ2 hσ z hz (g ⁻¹' A) (g.measurable hA) ((hq _ A hA).trans_le h0)
      (by rw [← preimage_compl, hq _ Aᶜ hA.compl]; exact h1)
    refine h.trans (le_of_eq ?_)
    rw [e.symm.sum_comp fun p : Fin N × Fin T => (priceResp a κ wG (gaussRate rc Δ) p.2-
      priceResp a κ wR (radauRate rc Δ) p.2)^2, Fintype.sum_prod_type]
    simp only []
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, respDist,
      Fin.sum_univ_eq_sum_range (fun t => (priceResp a κ wG (gaussRate rc Δ) t-priceResp a κ wR (radauRate rc Δ) t)^2)]
  · -- the kernels agree at lags 0, 1, 2 and differ at lag 3
    have hkd (j : ℕ) : kern wG (gaussRate rc Δ) j = ∑ i, wG i*(rc+Δ*grGNode i)^j := rfl
    have hkd' (j : ℕ) : kern wR (radauRate rc Δ) j = ∑ i, wR i*(rc+Δ*grRNode i)^j := rfl
    have m0 := p1_gr_three_matched_moments W 0 (by norm_num)
    have m1 := p1_gr_three_matched_moments W 1 (by norm_num)
    have m2 := p1_gr_three_matched_moments W 2 (by norm_num)
    have m3 := p1_gr_third_moment_gap W
    simp only [Fin.sum_univ_two, pow_zero, mul_one, pow_one] at m0 m1 m2 m3
    have k0 : kern wG (gaussRate rc Δ) 0 = kern wR (radauRate rc Δ) 0 := by
      rw [hkd, hkd']; simp only [Fin.sum_univ_two, pow_zero, mul_one, hwG, hwR]; exact m0
    have k1 : kern wG (gaussRate rc Δ) 1 = kern wR (radauRate rc Δ) 1 := by
      rw [hkd, hkd']; simp only [Fin.sum_univ_two, pow_one, hwG, hwR]; linear_combination rc*m0+Δ*m1
    have k2 : kern wG (gaussRate rc Δ) 2 = kern wR (radauRate rc Δ) 2 := by
      rw [hkd, hkd']; simp only [Fin.sum_univ_two, hwG, hwR]; linear_combination rc^2*m0+2*rc*Δ*m1+Δ^2*m2
    have k3 : kern wG (gaussRate rc Δ) 3-kern wR (radauRate rc Δ) 3 = Δ^3*(2*W/9) := by
      rw [hkd, hkd']; simp only [Fin.sum_univ_two, hwG, hwR]
      linear_combination rc^3*m0+3*rc^2*Δ*m1+3*rc*Δ^2*m2+Δ^3*m3
    have u0 : priceResp a κ wG (gaussRate rc Δ) 0 = priceResp a κ wR (radauRate rc Δ) 0 := by rw [hlG.1, hlR.1]
    have u1 : priceResp a κ wG (gaussRate rc Δ) 1 = priceResp a κ wR (radauRate rc Δ) 1 := by
      rw [hlG.2 0, hlR.2 0]; simp [u0, k0]
    have u2 : priceResp a κ wG (gaussRate rc Δ) 2 = priceResp a κ wR (radauRate rc Δ) 2 := by
      rw [hlG.2 1, hlR.2 1]; simp [Finset.sum_range_succ, u0, u1, k0, k1]
    have u3 : priceResp a κ wG (gaussRate rc Δ) 3 = priceResp a κ wR (radauRate rc Δ) 3 := by
      rw [hlG.2 2, hlR.2 2]; simp [Finset.sum_range_succ, u0, u1, u2, k0, k1, k2]
    have u4 : priceResp a κ wG (gaussRate rc Δ) 4-priceResp a κ wR (radauRate rc Δ) 4 = κ*(Δ^3*(2*W/9))*κ := by
      rw [hlG.2 3, hlR.2 3]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
        show 3-1 = 2 from rfl, show 3-2 = 1 from rfl, u1, u2, u3, k0, k1, k2, hlG.1, hlR.1, ← k3]
      ring
    have hpos : 0 < respDist a κ W rc Δ T := by
      refine lt_of_lt_of_le (b := (priceResp a κ wG (gaussRate rc Δ) 4-priceResp a κ wR (radauRate rc Δ) 4)^2) ?_
        (Finset.single_le_sum (f := fun t => (priceResp a κ wG (gaussRate rc Δ) t-
          priceResp a κ wR (radauRate rc Δ) t)^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
      rw [u4]; positivity
    have hr (s : Fin 2 → ℝ) (hb : ∀ i, |s i| ≤ 1) (i : Fin 2) := rate_mem hΔ hΔ1 hΔm hb i
    have hgap := (hR _ _ _ _ hlG hlR
      (kern_l1 _ _ (rc+Δm) _ (fun i => (pG i).le) (fun i => (hr _ p1_gr_node_bounds.1 i).1)
        (fun i => (hr _ p1_gr_node_bounds.1 i).2) hwin (by rw [sG]))
      (kern_l1 _ _ (rc+Δm) _ (fun i => (pR i).le) (fun i => (hr _ p1_gr_node_bounds.2 i).1)
        (fun i => (hr _ p1_gr_node_bounds.2 i).2) hwin (by rw [sR])) T).2 (Eg*Δ^3) (fun n => by
      have h2 := p1_matched_kernel_gap_l1 wG grGNode wR grRNode rc Δ W 3 hΔ.le (by rw [abs_of_nonneg hrc0]; linarith)
        (fun i => (pG i).le) (fun i => (pR i).le) sG.le sR.le p1_gr_node_bounds.1 p1_gr_node_bounds.2
        (p1_gr_three_matched_moments W) n
      refine h2.trans ?_
      rw [abs_of_nonneg hrc0, mul_one_div, hEg, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h1ρ.le (by linarith) _))
    have hle : respDist a κ W rc Δ T ≤ ((G+1)*Eg)^2*Δ^6 := by
      calc respDist a κ W rc Δ T ≤ (∑ t ∈ Finset.range T, |priceResp a κ wG (gaussRate rc Δ) t-
            priceResp a κ wR (radauRate rc Δ) t|)^2 := by
            unfold respDist
            rw [show (∑ t ∈ Finset.range T, (priceResp a κ wG (gaussRate rc Δ) t-priceResp a κ wR (radauRate rc Δ)
                t)^2) =
              ∑ t ∈ Finset.range T, |priceResp a κ wG (gaussRate rc Δ) t-priceResp a κ wR (radauRate rc Δ) t|^2 from
              Finset.sum_congr rfl fun t _ => (sq_abs _).symm]
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
        _ ≤ (G*(Eg*Δ^3))^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hgap 2
        _ ≤ ((G+1)*(Eg*Δ^3))^2 := by gcongr; linarith
        _ = _ := by ring
    refine ⟨hpos, fun σ2 => ?_⟩
    rw [div_mul_eq_mul_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) hpos hle

end Records

section Targeted

/-- **S5.1(iii), the targeted decision from tagged flows.** Class `i` carries the verified label `i`; its weight lies
in `[ω_min, W̄]` and its memory is at most `r̄ < 1`. For a ceiling at a fixed distance `μ > 0` from the budget after
the halt of the largest class, a number `N₀` of tagged records decides with error at most `β` whether the halt meets
the ceiling, over all centres, spacings and rescaled memories: `N₀` is chosen before them. -/
theorem supp_S5_1_iii (K : ℕ) (hK : 2 ≤ K) (κ ωmin Wb rb : ℝ) (hκ : 0 < κ) (hω : 0 < ωmin) (hωW : ωmin ≤ Wb)
    (hrb0 : 0 ≤ rb) (hrb : rb < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ N₀ : ℕ, ∀ (N T T' : ℕ) (hT : 2 ≤ T) (hT' : 2 ≤ T'), N₀ ≤ N → ∀ (a s sbar rc Δ : ℝ) (w t : Fin K → ℝ), s ≤ 1 → 0 <
    Δ →
      TagClass a κ ωmin Wb rb s w (rate rc Δ t) → ∀ hne : (Finset.univ : Finset (Fin K)).Nonempty,
      μ ≤ |largestHalt hne a (fun i => contrib κ (w i) (rate rc Δ t i))-sbar| →
      (tagLaw N T T' a κ w (rate rc Δ t) σ2 σf2).real
        {x | ¬ (largestHalt hne a (fun i => gHat κ ωmin Wb rb hT hT' i x) ≤ sbar ↔
          largestHalt hne a (fun i => contrib κ (w i) (rate rc Δ t i)) ≤ sbar)} ≤ β := by
  obtain ⟨C, hC, h⟩ := targeted_decision K hK κ ωmin Wb rb hκ hω hωW hrb0 hrb σ2 σf2 hσ
  refine ⟨⌈C*Real.log (K/β)/μ^2⌉₊, fun N T T' hT hT' hN a s sbar rc Δ w t hs _ hcls hne hm => ?_⟩
  exact h μ β hμ hβ hβ1 N T T' hT hT' ((Nat.le_ceil _).trans (by exact_mod_cast hN)) a s sbar w _ hs hcls hne hm

end Targeted

end Paper1Revision95B
