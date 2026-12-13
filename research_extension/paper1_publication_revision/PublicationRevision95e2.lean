import PublicationRevision95e1

/-!
# Paper 1, revision 95e, part 2: comparative statics of the two-class game (Corollary T4.1 `cor:relabelstatics`)

Every statement is about arbitrary optimal policies at two parameter values, both interior in the sense of Proposition
S9.3(ii): `α g ≤ 1` when `n̄ ≥ 0`, `s_B g ≤ χ` when `n̄ < 0`. "Rises" and "falls" are strict inequalities between the
two values. A change in the harm `α = -n_H` also changes `n̄`; the statement then asks for `n̄ ≥ 0` at both values.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set Paper1Revision60

theorem gR_lt_cost {nH b c c' : ℝ} (hH : nH < 0) (hb : 0 < b) (h : c < c') : gR nH b c < gR nH b c' :=
  div_lt_div_of_pos_right h (mul_pos hb (by linarith))

theorem gR_lt_gain {nH b b' c : ℝ} (hH : nH < 0) (hb : 0 < b) (hc : 0 < c) (h : b < b') : gR nH b' c < gR nH b c := by
  unfold gR
  apply div_lt_div_of_pos_left hc (mul_pos hb (by linarith))
  nlinarith

/-- **T4.1(i).** For `n̄ ≥ 0`, at interior optima the label gap is `α c_R/(b(2α+b))`; it rises with `c_R` and falls
with `b`. -/
theorem appendix_T4_1_i {χ nH nB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hH : nH < 0) (hB : 0 < nB)
    (hn : 0 ≤ nbar χ nH nB) :
    (∀ b c θH θB : ℝ, 0 < b → 0 < c → -nH*gR nH b c ≤ 1 → IsTagOptimum χ nH nB b c θH θB →
      θB-θH = -nH*c/(b*(2*(-nH)+b))) ∧
    (∀ b c c' θH θB θH' θB' : ℝ, 0 < b → 0 < c → c < c' → -nH*gR nH b c' ≤ 1 → IsTagOptimum χ nH nB b c θH θB →
      IsTagOptimum χ nH nB b c' θH' θB' → θB-θH < θB'-θH') ∧
    (∀ b b' c θH θB θH' θB' : ℝ, 0 < b → b < b' → 0 < c → -nH*gR nH b c ≤ 1 → IsTagOptimum χ nH nB b c θH θB →
      IsTagOptimum χ nH nB b' c θH' θB' → θB'-θH' < θB-θH) := by
  have hα : 0 < -nH := neg_pos.mpr hH
  have key (b c θH θB : ℝ) (hb : 0 < b) (hc : 0 < c) (h1 : -nH*gR nH b c ≤ 1)
      (h : IsTagOptimum χ nH nB b c θH θB) : θB-θH = -nH*gR nH b c := by
    rw [((supp_S9_3_ii_nonneg hχ0 hχ1 hH hB hb hc hn).2.1 _ _ h).1, min_eq_right h1]
  refine ⟨fun b c θH θB hb hc h1 h => ?_, fun b c c' θH θB θH' θB' hb hc hcc h1 h h' => ?_,
    fun b b' c θH θB θH' θB' hb hbb hc h1 h h' => ?_⟩
  · rw [key b c θH θB hb hc h1 h]; unfold gR; ring
  · have hlt := mul_lt_mul_of_pos_left (gR_lt_cost hH hb hcc) hα
    rw [key b c θH θB hb hc (hlt.le.trans h1) h, key b c' θH' θB' hb (hc.trans hcc) h1 h']; exact hlt
  · have hlt := mul_lt_mul_of_pos_left (gR_lt_gain hH hb hc hbb) hα
    rw [key b c θH θB hb hc h1 h, key b' c θH' θB' (hb.trans hbb) hc (hlt.le.trans h1) h']; exact hlt

/-- **T4.1(ii).** At interior optima the share routed is `α/(2α+b)` for `n̄ ≥ 0` and `s_B/(χ(2α+b))` for `n̄ < 0`,
whatever `c_R`; it falls with `b`; and for `n̄ ≥ 0` it rises with `α`. -/
theorem appendix_T4_1_ii {χ nB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hB : 0 < nB) :
    (∀ nH b c θH θB z : ℝ, nH < 0 → 0 < b → 0 < c → 0 ≤ nbar χ nH nB → -nH*gR nH b c ≤ 1 →
      IsTagOptimum χ nH nB b c θH θB → IsRoute b c θH θB z → z = -nH/(2*(-nH)+b)) ∧
    (∀ nH b c θH θB z : ℝ, nH < 0 → 0 < b → 0 < c → nbar χ nH nB < 0 → sB χ nB*gR nH b c ≤ χ →
      IsTagOptimum χ nH nB b c θH θB → IsRoute b c θH θB z → z = sB χ nB/(χ*(2*(-nH)+b))) ∧
    (∀ nH b b' : ℝ, nH < 0 → 0 < b → b < b' → -nH/(2*(-nH)+b') < -nH/(2*(-nH)+b) ∧
      sB χ nB/(χ*(2*(-nH)+b')) < sB χ nB/(χ*(2*(-nH)+b))) ∧
    (∀ nH nH' b : ℝ, nH < 0 → -nH < -nH' → 0 < b → -nH/(2*(-nH)+b) < -nH'/(2*(-nH')+b)) := by
  refine ⟨fun nH b c θH θB z hH hb hc hn h1 h hz => (supp_S9_3_ii_share hχ0 hχ1 hH hB hb hc h hz).2.1 hn h1,
    fun nH b c θH θB z hH hb hc hn h1 h hz => (supp_S9_3_ii_share hχ0 hχ1 hH hB hb hc h hz).2.2 hn h1,
    fun nH b b' hH hb hbb => ⟨?_, ?_⟩, fun nH nH' b hH hlt hb => ?_⟩
  · exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  · exact div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hχ1) hB) (mul_pos hχ0 (by linarith))
      (mul_lt_mul_of_pos_left (by linarith) hχ0)
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **T4.1(iii).** At interior optima `V_C` is `χ α² c_R/(2b(2α+b))` for `n̄ ≥ 0` and `s_B² c_R/(2χ b(2α+b))` for
`n̄ < 0`; both rise with `c_R` and fall with `b`; and for `n̄ ≥ 0` it rises with `α`. -/
theorem appendix_T4_1_iii {χ nB : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hB : 0 < nB) :
    (∀ nH b c : ℝ, nH < 0 → 0 < b → 0 < c → 0 ≤ nbar χ nH nB → -nH*gR nH b c ≤ 1 →
      gainTags χ nH nB b c = χ*(-nH)^2*c/(2*b*(2*(-nH)+b))) ∧
    (∀ nH b c : ℝ, nH < 0 → 0 < b → 0 < c → nbar χ nH nB < 0 → sB χ nB*gR nH b c ≤ χ →
      gainTags χ nH nB b c = sB χ nB^2*c/(2*χ*b*(2*(-nH)+b))) ∧
    (∀ nH b c c' : ℝ, nH < 0 → 0 < b → 0 < c → c < c' → gainTags χ nH nB b c < gainTags χ nH nB b c') ∧
    (∀ nH b b' c : ℝ, nH < 0 → 0 < b → b < b' → 0 < c → gainTags χ nH nB b' c < gainTags χ nH nB b c) ∧
    (∀ nH nH' b c : ℝ, nH < 0 → -nH < -nH' → 0 < b → 0 < c → 0 ≤ nbar χ nH nB → 0 ≤ nbar χ nH' nB →
      -nH*gR nH b c ≤ 1 → -nH'*gR nH' b c ≤ 1 → gainTags χ nH nB b c < gainTags χ nH' nB b c) := by
  have f1 (nH b c : ℝ) (hH : nH < 0) (hb : 0 < b) (hc : 0 < c) (hn : 0 ≤ nbar χ nH nB) (h1 : -nH*gR nH b c ≤ 1) :
      gainTags χ nH nB b c = χ*(-nH)^2*c/(2*b*(2*(-nH)+b)) := by
    rw [(supp_S9_3_ii_nonneg hχ0 hχ1 hH hB hb hc hn).2.2.1 h1]
    have : 2*(-nH)+b ≠ 0 := by linarith
    unfold gR; field_simp
  refine ⟨f1, fun nH b c hH hb hc hn h1 => ?_, fun nH b c c' hH hb hc hcc => ?_, fun nH b b' c hH hb hbb hc => ?_,
    fun nH nH' b c hH hlt hb hc hn hn' h1 h1' => ?_⟩
  · rw [(supp_S9_3_ii_neg hχ0 hχ1 hH hB hb hc hn).2.1 h1]
    have : 2*(-nH)+b ≠ 0 := by linarith
    unfold gR; field_simp
  · exact (supp_S9_3_iii_shape hχ0 hχ1 hH hB hb).2.1 (mem_Ioi.mpr hc) (mem_Ioi.mpr (hc.trans hcc)) hcc
  · have hα : 0 < -nH := neg_pos.mpr hH
    rw [gainTags_eq hχ0 hχ1 hH hB hb hc, gainTags_eq hχ0 hχ1 hH hB (hb.trans hbb) hc]
    exact mul_lt_mul_of_pos_left (phi_strictMonoOn (effA_pos hχ0 hχ1 hα hB)
      (mem_Ioi.mpr (gOf_pos hα (hb.trans hbb) hc)) (mem_Ioi.mpr (gOf_pos hα hb hc)) (gR_lt_gain hH hb hc hbb)) hχ0
  · have hα : 0 < -nH := neg_pos.mpr hH
    have hα' : 0 < -nH' := hα.trans hlt
    rw [f1 nH b c hH hb hc hn h1, f1 nH' b c (by linarith) hb hc hn' h1',
      div_lt_div_iff₀ (by positivity) (by positivity)]
    generalize -nH = x at *
    generalize -nH' = y at *
    have h2 : 0 < χ*c*b := by positivity
    have h3 : x^2*(2*y+b) < y^2*(2*x+b) := by
      nlinarith [mul_pos (mul_pos hα hα') (sub_pos.mpr hlt), mul_pos hb (mul_pos (sub_pos.mpr hlt) (add_pos hα hα'))]
    have h4 := mul_lt_mul_of_pos_left h3 h2
    nlinarith

/-- Interior optima exist in both cases, with two values of every parameter, so the statements are not empty. -/
theorem appendix_T4_1_example :
    (0 ≤ nbar (1/2) (-1) 3 ∧ 0 ≤ nbar (1/2) (-2) 3 ∧ (-(-1):ℝ)*gR (-1) 1 2 ≤ 1 ∧ (-(-2):ℝ)*gR (-2) 1 2 ≤ 1) ∧
    (nbar (1/2) (-1) (1/2) < 0 ∧ sB (1/2) (1/2)*gR (-1) 1 2 ≤ 1/2) := by
  unfold nbar sB gR; norm_num

end Paper1Revision95E
