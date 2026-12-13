import PublicationRevision95b4

/-!
# Paper 1, Revision 95b5: what verified tags settle (Online Supplement Proposition `prop:tagtargets`, S5.4)

* `contrib κ w r = κ w/(1-r)`: the contribution of a class to the feedback budget. `TagClass`: the printed class
  (weights in `[ω_min, W̄]`, memories in `[0, r̄]`, budget at most `s < 1`); the bound on the budget is only used in
  part (iii).
* `gHat`: the contributions from the first two averaged flows and prices, with weights and memories projected on the
  class.
* `supp_S5_4_i_lipschitz`, `supp_S5_4_i_estimate`, `supp_S5_4_i_budget`: a named class.
* `supp_S5_4_ii_names`, `supp_S5_4_ii_tie`, `supp_S5_4_ii_near`: the largest class.
* `supp_S5_4_iii_margin`, `supp_S5_4_iii_limits`, `supp_S5_4_iii_records`: a memory cutoff.
* `targeted_decision`: the halt of the largest class, decided from tags; used for Proposition S5.1(iii).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM

section Named

/-- Contribution of a class with weight `w` and memory `r` to the feedback budget. -/
noncomputable def contrib (κ w r : ℝ) : ℝ := κ*w/(1-r)

/-- **S5.4(i), first claim.** Contributions are Lipschitz in the weight and the memory. -/
theorem supp_S5_4_i_lipschitz {κ Wb rb w w' r r' : ℝ} (hκ : 0 < κ) (hrb : rb < 1) (hw' : 0 ≤ w' ∧ w' ≤ Wb) (hr : r ≤ rb)
    (hr' : r' ≤ rb) :
    |contrib κ w r-contrib κ w' r'| ≤ κ * |w-w'|/(1-rb)+κ*Wb * |r-r'|/(1-rb)^2 := by
  have h0 : 0 < 1-rb := by linarith
  have h1 : 1-rb ≤ 1-r := by linarith
  have h2 : 1-rb ≤ 1-r' := by linarith
  have p1 : 0 < 1-r := by linarith
  have p2 : 0 < 1-r' := by linarith
  have e : contrib κ w r-contrib κ w' r' = κ*(w-w')/(1-r)+κ*w'*(r-r')/((1-r)*(1-r')) := by
    unfold contrib; field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos hκ, abs_of_pos p1]
    exact div_le_div_of_nonneg_left (by positivity) h0 h1
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg hw'.1, abs_of_pos (mul_pos p1 p2)]
    have hW : 0 ≤ Wb := hw'.1.trans hw'.2
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'.2 hκ.le) (abs_nonneg _)
    · rw [pow_two]; exact mul_le_mul h1 h2 h0.le p1.le

/-- The printed class: weights in `[ω_min, W̄]`, memories in `[0, r̄]`, budget at most `s`. -/
structure TagClass {K : ℕ} (a κ ωmin Wb rb s : ℝ) (w r : Fin K → ℝ) : Prop where
  anchor : 0 ≤ a
  weight : ∀ i, w i ∈ Icc ωmin Wb
  memory : ∀ i, r i ∈ Icc 0 rb
  stable : a+κ*∑ i, w i/(1-r i) ≤ s

/-- The tagged record of an economy: prices at `T` dates and the flows of all classes at `T'` dates, `N` experiments. -/
noncomputable def tagLaw {K : ℕ} (N T T' : ℕ) (a κ : ℝ) (w r : Fin K → ℝ) (σ2 σf2 : ℝ≥0) :
    Measure (Fin N × (Fin T ⊕ Fin K × Fin T') → ℝ) :=
  recordLaw N T T' (priceResp a κ w r) (fun i => taggedFlowImpulse (w i) (r i) (priceResp a κ w r)) σ2 σf2

instance {K : ℕ} (N T T' : ℕ) (a κ : ℝ) (w r : Fin K → ℝ) (σ2 σf2 : ℝ≥0) :
    IsProbabilityMeasure (tagLaw N T T' a κ w r σ2 σf2) := by unfold tagLaw; infer_instance

/-- Projection on an interval. -/
noncomputable def clampTo (lo hi x : ℝ) : ℝ := max lo (min x hi)

theorem clampTo_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampTo lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampTo_close {lo hi y : ℝ} (hy : y ∈ Icc lo hi) (x : ℝ) : |clampTo lo hi x-y| ≤ |x-y| := by
  unfold clampTo
  have h1 := hy.1; have h2 := hy.2
  rcases le_total x hi with h | h
  · rw [min_eq_left h]
    rcases le_total lo x with h3 | h3
    · rw [max_eq_right h3]
    · rw [max_eq_left h3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_right (h1.trans h2), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- The estimated contribution of class `i`. -/
noncomputable def gHat {K N T T' : ℕ} (κ ωmin Wb rb : ℝ) (hT : 2 ≤ T) (hT' : 2 ≤ T') (i : Fin K)
    (x : Fin N × (Fin T ⊕ Fin K × Fin T') → ℝ) : ℝ :=
  contrib κ (clampTo ωmin Wb (wHat hT hT' i x)) (clampTo 0 rb (rHat hT hT' i x))

theorem measurable_gHat {K N T T' : ℕ} (κ ωmin Wb rb : ℝ) (hT : 2 ≤ T) (hT' : 2 ≤ T') (i : Fin K) :
    Measurable (gHat κ ωmin Wb rb hT hT' i : (Fin N × (Fin T ⊕ Fin K × Fin T') → ℝ) → ℝ) := by
  have h1 := measurable_wHat (N := N) hT hT' i
  have h2 := measurable_rHat (N := N) hT hT' i
  unfold gHat contrib clampTo
  fun_prop

theorem contrib_mem {κ Wb rb w r : ℝ} (hκ : 0 < κ) (hrb : rb < 1) (hw : 0 ≤ w ∧ w ≤ Wb) (hr : r ≤ rb) :
    contrib κ w r ∈ Icc 0 (κ*Wb/(1-rb)) := by
  have h0 : 0 < 1-rb := by linarith
  have h1 : 0 < 1-r := by linarith
  have hW : 0 ≤ Wb := hw.1.trans hw.2
  unfold contrib
  exact ⟨div_nonneg (mul_nonneg hκ.le hw.1) h1.le, div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw.2 hκ.le) h0
    (by linarith)⟩

/-- `log (2(2K+2)/β) ≤ 4 log (K/β)` for `K ≥ 2`, `β < 1`. -/
theorem log_count {K : ℕ} (hK : 2 ≤ K) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Real.log (2*(2*(K:ℝ)+2)/β) ≤ 4*Real.log (K/β) := by
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  rw [show 4*Real.log (K/β) = Real.log ((K/β)^4) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  rw [div_pow, div_le_div_iff₀ hβ (by positivity)]
  have h1 : β^4 ≤ β := by
    calc β^4 ≤ β^1 := pow_le_pow_of_le_one hβ.le hβ1.le (by norm_num)
      _ = β := pow_one β
  have h2 : 2*(2*(K:ℝ)+2) ≤ K^4 := by
    have : (8:ℝ) ≤ K^3 := by calc (8:ℝ) = 2^3 := by norm_num
                              _ ≤ K^3 := pow_le_pow_left₀ (by norm_num) hKr 3
    nlinarith
  calc 2*(2*(K:ℝ)+2)*β^4 ≤ K^4*β := mul_le_mul h2 h1 (by positivity) (by positivity)

/-- **S5.4(i), from `N` tagged records.** There is `C`, depending on the impact, the bounds of the class and the noise
variances, such that for every number `K ≥ 2` of classes, every accuracy `ε` and level `β`,
`N ≥ C ε⁻² log(K/β)` tagged records estimate all contributions within `ε` with probability at least `1 - β`, under every
economy of the class. `C` depends neither on `K` nor on how close the memories are. -/
theorem supp_S5_4_i_estimate (κ ωmin Wb rb : ℝ) (hκ : 0 < κ) (hω : 0 < ωmin) (hωW : ωmin ≤ Wb) (hrb0 : 0 ≤ rb)
    (hrb : rb < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    ∃ C > 0, ∀ K : ℕ, 2 ≤ K → ∀ ε β : ℝ, 0 < ε → 0 < β → β < 1 → ∀ (N T T' : ℕ) (hT : 2 ≤ T) (hT' : 2 ≤ T'),
      C*Real.log (K/β)/ε^2 ≤ N → ∀ (a s : ℝ) (w r : Fin K → ℝ), s ≤ 1 → TagClass a κ ωmin Wb rb s w r →
      (tagLaw N T T' a κ w r σ2 σf2).real
        {x | ¬ ∀ i, |gHat κ ωmin Wb rb hT hT' i x-contrib κ (w i) (r i)| ≤ ε} ≤ β := by
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  have hW : 0 < Wb := hω.trans_le hωW
  have h1r : 0 < 1-rb := by linarith
  set Gm : ℝ := κ*Wb/(1-rb) with hGm
  set Lg : ℝ := κ/(1-rb)+κ*Wb/(1-rb)^2 with hLg
  have hGm0 : 0 < Gm := by positivity
  have hLg0 : 0 < Lg := by positivity
  have hLt : 0 < tagLip κ ωmin Wb 1 := tagLip_pos hκ hω hW.le zero_le_one
  set c₁ : ℝ := min (min (κ/2) (κ*ωmin/2)/Gm) (1/(Lg*tagLip κ ωmin Wb 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨8*V/c₁^2, by positivity, ?_⟩
  intro K hK ε β hε hβ hβ1 N T T' hT hT' hN a s w r hs hcls
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 0 < Real.log (K/β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hw0 (i : Fin K) : 0 ≤ w i ∧ w i ≤ Wb := ⟨hω.le.trans (hcls.weight i).1, (hcls.weight i).2⟩
  rcases le_or_gt Gm ε with hbig | hsmall
  · -- both contributions lie in one interval of length at most `ε`
    have : {x : Fin N × (Fin T ⊕ Fin K × Fin T') → ℝ |
        ¬ ∀ i, |gHat κ ωmin Wb rb hT hT' i x-contrib κ (w i) (r i)| ≤ ε} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      apply hx
      intro i
      have g1 := contrib_mem hκ hrb (hw0 i) (hcls.memory i).2
      have c1 := clampTo_mem hωW (wHat hT hT' i x)
      have c2 := clampTo_mem hrb0 (rHat hT hT' i x)
      have g2 := contrib_mem hκ hrb ⟨hω.le.trans c1.1, c1.2⟩ c2.2
      rw [abs_le]
      unfold gHat
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
    rw [this, measureReal_empty]; exact hβ.le
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  set e : ℝ := c₁*ε with he
  have he0 : 0 < e := by positivity
  have hemin : e ≤ min (κ/2) (κ*ωmin/2) := by
    calc e ≤ min (κ/2) (κ*ωmin/2)/Gm*Gm := mul_le_mul (min_le_left _ _) hsmall.le hε.le (by positivity)
      _ = _ := by field_simp
  have heL : Lg*(tagLip κ ωmin Wb 1*e) ≤ ε := by
    calc Lg*(tagLip κ ωmin Wb 1*e) = Lg*tagLip κ ωmin Wb 1*c₁*ε := by rw [he]; ring
      _ ≤ Lg*tagLip κ ωmin Wb 1*(1/(Lg*tagLip κ ωmin Wb 1))*ε := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  have hmass : κ*∑ i, w i ≤ 1-a := by
    have h1 : (∑ i, w i) ≤ ∑ i, w i/(1-r i) := Finset.sum_le_sum fun i _ => by
      have h3 := hcls.memory i
      rw [le_div_iff₀ (by linarith [h3.2])]
      nlinarith [(hw0 i).1, h3.1]
    have := mul_le_mul_of_nonneg_left h1 hκ.le
    linarith [hcls.stable]
  have hυ1 : |priceResp a κ w r 1| ≤ 1*priceResp a κ w r 0 := by
    have hs0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw0 i).1
    have ha := hcls.anchor
    rw [priceResp_one, (priceResp_loop _ _ _ _).1, one_mul, abs_of_nonneg (by positivity)]
    nlinarith
  have htag := tag_recovers (J := Fin K) hκ hω he0 (hemin.trans (min_le_left _ _)) (hemin.trans (min_le_right _ _))
    (by exact_mod_cast hNr) hT hT' (le_max_left σ2 σf2) (le_max_right σ2 σf2) (priceResp a κ w r)
    (by rw [(priceResp_loop _ _ _ _).1]) hυ1 w r hcls.weight
    (fun i => ⟨(hcls.memory i).1, (hcls.memory i).2.trans hrb.le⟩)
  refine le_trans (measureReal_mono ?_) (htag.trans ?_)
  · intro x hx hx'
    apply hx
    intro i
    obtain ⟨g1, g2⟩ := hx'.2 i
    have c1 := clampTo_mem hωW (wHat hT hT' i x)
    have c2 := clampTo_mem hrb0 (rHat hT hT' i x)
    have q1 := (clampTo_close (hcls.weight i) (wHat hT hT' i x)).trans g1
    have q2 := (clampTo_close (hcls.memory i) (rHat hT hT' i x)).trans g2
    have hl := supp_S5_4_i_lipschitz (w := clampTo ωmin Wb (wHat hT hT' i x)) hκ hrb (hw0 i) c2.2 (hcls.memory i).2
    refine hl.trans (le_trans ?_ heL)
    calc _ ≤ κ*(tagLip κ ωmin Wb 1*e)/(1-rb)+κ*Wb*(tagLip κ ωmin Wb 1*e)/(1-rb)^2 := by gcongr
      _ = _ := by rw [hLg]; ring
  · rw [Fintype.card_fin, neg_div]
    refine tail_small (by positivity) hβ ?_
    refine (log_count hK hβ hβ1).trans ?_
    rw [div_le_iff₀ (by positivity)] at hN
    rw [le_div_iff₀ (by positivity), he, mul_pow]
    have h3 : 8*V/c₁^2*Real.log (K/β)*c₁^2 = 8*V*Real.log (K/β) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ c₁^2)]

/-- **S5.4(i), the budget after halting a named class.** If all contributions are estimated within `ε` and the budget
within `ε'`, the budget after halting class `i` is estimated within `ε + ε'`. With all classes tagged, `S = a + ∑ g_i`
itself is estimated within `K ε`. -/
theorem supp_S5_4_i_budget {K : ℕ} (a : ℝ) (g ĝ : Fin K → ℝ) (S Ŝ ε ε' : ℝ) (hg : ∀ i, |ĝ i-g i| ≤ ε) (hS : |Ŝ-S| ≤ ε')
    (i : Fin K) : |(Ŝ-ĝ i)-(S-g i)| ≤ ε'+ε ∧ |(a+∑ j, ĝ j)-(a+∑ j, g j)| ≤ K*ε := by
  constructor
  · rw [show (Ŝ-ĝ i)-(S-g i) = (Ŝ-S)-(ĝ i-g i) by ring]
    exact (abs_sub _ _).trans (add_le_add hS (hg i))
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hg j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Named

section Largest

/-- **S5.4(ii), naming the largest class.** If the largest contribution exceeds every other by `Γ > 0`, then
`N ≥ C Γ⁻² log(K/β)` tagged records name its class: with probability at least `1 - β` its estimated contribution is the
only largest one. -/
theorem supp_S5_4_ii_names (κ ωmin Wb rb : ℝ) (hκ : 0 < κ) (hω : 0 < ωmin) (hωW : ωmin ≤ Wb) (hrb0 : 0 ≤ rb)
    (hrb : rb < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    ∃ C > 0, ∀ K : ℕ, 2 ≤ K → ∀ Γ β : ℝ, 0 < Γ → 0 < β → β < 1 → ∀ (N T T' : ℕ) (hT : 2 ≤ T) (hT' : 2 ≤ T'),
      C*Real.log (K/β)/Γ^2 ≤ N → ∀ (a s : ℝ) (w r : Fin K → ℝ), s ≤ 1 → TagClass a κ ωmin Wb rb s w r →
      ∀ i, (∀ j, j ≠ i → contrib κ (w j) (r j)+Γ ≤ contrib κ (w i) (r i)) →
      (tagLaw N T T' a κ w r σ2 σf2).real
        {x | ¬ ∀ j, j ≠ i → gHat κ ωmin Wb rb hT hT' j x < gHat κ ωmin Wb rb hT hT' i x} ≤ β := by
  obtain ⟨C, hC, h⟩ := supp_S5_4_i_estimate κ ωmin Wb rb hκ hω hωW hrb0 hrb σ2 σf2 hσ
  refine ⟨9*C, by positivity, ?_⟩
  intro K hK Γ β hΓ hβ hβ1 N T T' hT hT' hN a s w r hs hcls i hi
  refine le_trans (measureReal_mono ?_) (h K hK (Γ/3) β (by positivity) hβ hβ1 N T T' hT hT' ?_ a s w r hs hcls)
  · intro x hx hx'
    apply hx
    intro j hj
    have h1 := abs_le.mp (hx' i)
    have h2 := abs_le.mp (hx' j)
    linarith [hi j hj]
  · refine le_trans (le_of_eq ?_) hN
    field_simp; ring

/-- **S5.4(ii), a tie.** Weight `0.10` with memory `0.50` and weight `0.05` with memory `0.75` give equal contributions
`0.20 κ`; halting either class leaves the same budget; the tagged responses of the two classes differ. So the largest
contribution does not define a unique class. -/
theorem supp_S5_4_ii_tie (κ S : ℝ) (hκ : 0 < κ) : contrib κ 0.10 0.50 = 0.20*κ ∧ contrib κ 0.05 0.75 = 0.20*κ ∧
    S-contrib κ 0.10 0.50 = S-contrib κ 0.05 0.75 ∧
    ∀ υ : ℕ → ℝ, υ 0 = κ → taggedFlowImpulse 0.10 0.50 υ 0 ≠ taggedFlowImpulse 0.05 0.75 υ 0 := by
  have h1 : contrib κ 0.10 0.50 = 0.20*κ := by unfold contrib; ring
  have h2 : contrib κ 0.05 0.75 = 0.20*κ := by unfold contrib; ring
  refine ⟨h1, h2, by rw [h1, h2], fun υ h => ?_⟩
  rw [flow_zero, flow_zero, h]
  intro h3
  linarith

/-- **S5.4(ii), any tie rule.** If every contribution is estimated within `ε` and `i'` is a class with the largest
estimated contribution, however ties are resolved, then class `i'` contributes at most `2ε` less than any class, and
halting it leaves a budget at most `2ε` above the least budget that one halt can leave. -/
theorem supp_S5_4_ii_near {K : ℕ} (g ĝ : Fin K → ℝ) (S ε : ℝ) (hg : ∀ i, |ĝ i-g i| ≤ ε) (i' : Fin K)
    (hi' : ∀ j, ĝ j ≤ ĝ i') (i : Fin K) : g i-2*ε ≤ g i' ∧ S-g i' ≤ S-g i+2*ε := by
  have h1 := abs_le.mp (hg i); have h2 := abs_le.mp (hg i'); have h3 := hi' i
  constructor <;> linarith

/-- The budget after halting a class with the largest contribution. -/
noncomputable def largestHalt {K : ℕ} (hne : (Finset.univ : Finset (Fin K)).Nonempty) (a : ℝ) (g : Fin K → ℝ) : ℝ :=
  a+∑ i, g i-Finset.univ.sup' hne g

theorem sup_close {K : ℕ} (hne : (Finset.univ : Finset (Fin K)).Nonempty) (g g' : Fin K → ℝ) (ε : ℝ)
    (h : ∀ i, |g i-g' i| ≤ ε) : |Finset.univ.sup' hne g-Finset.univ.sup' hne g'| ≤ ε := by
  have key (u v : Fin K → ℝ) (h : ∀ i, |u i-v i| ≤ ε) : Finset.univ.sup' hne u ≤ Finset.univ.sup' hne v+ε := by
    refine Finset.sup'_le hne _ fun i hi => ?_
    have := (abs_le.mp (h i)).2
    linarith [Finset.le_sup' v hi]
  rw [abs_le]
  constructor
  · linarith [key g' g fun i => by rw [abs_sub_comm]; exact h i]
  · linarith [key g g' h]

/-- **The halt of the largest class, decided from tags.** For a ceiling at distance at least `μ` from the budget after
the halt, `N ≥ C μ⁻² log(K/β)` tagged records decide with probability at least `1 - β` whether the ceiling is met, for
every economy of the class: the rule compares the estimated budget with the ceiling. `C` depends on `K` and on the
class, not on how close the memories are. -/
theorem targeted_decision (K : ℕ) (hK : 2 ≤ K) (κ ωmin Wb rb : ℝ) (hκ : 0 < κ) (hω : 0 < ωmin) (hωW : ωmin ≤ Wb)
    (hrb0 : 0 ≤ rb) (hrb : rb < 1) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    ∃ C > 0, ∀ μ β : ℝ, 0 < μ → 0 < β → β < 1 → ∀ (N T T' : ℕ) (hT : 2 ≤ T) (hT' : 2 ≤ T'),
      C*Real.log (K/β)/μ^2 ≤ N → ∀ (a s sbar : ℝ) (w r : Fin K → ℝ), s ≤ 1 → TagClass a κ ωmin Wb rb s w r →
      ∀ hne : (Finset.univ : Finset (Fin K)).Nonempty, μ ≤ |largestHalt hne a (fun i => contrib κ (w i) (r i))-sbar| →
      (tagLaw N T T' a κ w r σ2 σf2).real {x | ¬ (largestHalt hne a (fun i => gHat κ ωmin Wb rb hT hT' i x) ≤ sbar ↔
        largestHalt hne a (fun i => contrib κ (w i) (r i)) ≤ sbar)} ≤ β := by
  obtain ⟨C, hC, h⟩ := supp_S5_4_i_estimate κ ωmin Wb rb hκ hω hωW hrb0 hrb σ2 σf2 hσ
  have hKr : (0:ℝ) < (K:ℝ)+2 := by positivity
  refine ⟨((K:ℝ)+2)^2*C, by positivity, ?_⟩
  intro μ β hμ hβ hβ1 N T T' hT hT' hN a s sbar w r hs hcls hne hm
  refine le_trans (measureReal_mono ?_) (h K hK (μ/(K+2)) β (by positivity) hβ hβ1 N T T' hT hT' ?_ a s w r hs hcls)
  · intro x hx hx'
    apply hx
    set ε := μ/((K:ℝ)+2) with hε
    have hε0 : 0 < ε := by positivity
    have hεμ : ((K:ℝ)+1)*ε < μ := by
      calc ((K:ℝ)+1)*ε < ((K:ℝ)+2)*ε := by nlinarith
        _ = μ := by rw [hε]; field_simp
    have h1 : |largestHalt hne a (fun i => gHat κ ωmin Wb rb hT hT' i x)-
        largestHalt hne a (fun i => contrib κ (w i) (r i))| ≤ (K+1)*ε := by
      have g1 := (supp_S5_4_i_budget a (fun i => contrib κ (w i) (r i)) (fun i => gHat κ ωmin Wb rb hT hT' i x) 0 0 ε 0
        hx' (by simp) ⟨0, by omega⟩).2
      have g2 := sup_close hne (fun i => gHat κ ωmin Wb rb hT hT' i x) (fun i => contrib κ (w i) (r i)) ε hx'
      unfold largestHalt
      rw [show ∀ p q u v : ℝ, (p-q)-(u-v) = (p-u)-(q-v) by intros; ring]
      refine (abs_sub _ _).trans ?_
      linarith
    have h2 := abs_le.mp h1
    rcases le_abs.mp hm with h3 | h3
    · constructor <;> intro h4 <;> linarith
    · constructor <;> intro _ <;> linarith
  · refine le_trans (le_of_eq ?_) hN
    field_simp

end Largest

section Cutoff

/-- The budget after a rule that halts every memory below `c`. -/
noncomputable def cutoffBudget {K : ℕ} (a κ c : ℝ) (w r : Fin K → ℝ) : ℝ :=
  a+∑ i, if r i < c then 0 else contrib κ (w i) (r i)

/-- Memories of the first economy, `(c - Δ/2, c + 3Δ/4)`. -/
noncomputable def cutA (c Δ : ℝ) : Fin 2 → ℝ := ![c-Δ/2, c+3*Δ/4]

/-- Memories of the second economy, `(c + Δ/2, c + 3Δ/4)`. -/
noncomputable def cutB (c Δ : ℝ) : Fin 2 → ℝ := ![c+Δ/2, c+3*Δ/4]

/-- **S5.4(iii), distance to the cutoff.** All memories are at least `Δ/2` from the cutoff; the rule halts the first
class of the first economy only. -/
theorem supp_S5_4_iii_margin (a κ c w Δ : ℝ) (hΔ : 0 < Δ) :
    (∀ i, Δ/2 ≤ |cutA c Δ i-c|) ∧ (∀ i, Δ/2 ≤ |cutB c Δ i-c|) ∧
    cutoffBudget a κ c (fun _ => w) (cutA c Δ) = a+contrib κ w (c+3*Δ/4) ∧
    cutoffBudget a κ c (fun _ => w) (cutB c Δ) = a+contrib κ w (c+Δ/2)+contrib κ w (c+3*Δ/4) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · show Δ/2 ≤ |c-Δ/2-c|
      rw [show c-Δ/2-c = -(Δ/2) by ring, abs_neg, abs_of_pos (by positivity)]
    · show Δ/2 ≤ |c+3*Δ/4-c|
      rw [show c+3*Δ/4-c = 3*Δ/4 by ring, abs_of_pos (by positivity)]; linarith
  · fin_cases i
    · show Δ/2 ≤ |c+Δ/2-c|
      rw [show c+Δ/2-c = Δ/2 by ring, abs_of_pos (by positivity)]
    · show Δ/2 ≤ |c+3*Δ/4-c|
      rw [show c+3*Δ/4-c = 3*Δ/4 by ring, abs_of_pos (by positivity)]; linarith
  · have h1 : c-Δ/2 < c := by linarith
    have h2 : ¬ c+3*Δ/4 < c := by linarith
    simp [cutoffBudget, Fin.sum_univ_two, cutA, h1, h2]
  · have h1 : ¬ c+Δ/2 < c := by linarith
    have h2 : ¬ c+3*Δ/4 < c := by linarith
    simp [cutoffBudget, Fin.sum_univ_two, cutB, h1, h2]; ring

/-- **S5.4(iii), the limits of the two budgets.** -/
theorem supp_S5_4_iii_limits (a κ c w : ℝ) (hc : c < 1) :
    Tendsto (fun Δ => cutoffBudget a κ c (fun _ => w) (cutA c Δ)) (𝓝[>] 0) (𝓝 (a+κ*w/(1-c))) ∧
    Tendsto (fun Δ => cutoffBudget a κ c (fun _ => w) (cutB c Δ)) (𝓝[>] 0) (𝓝 (a+2*κ*w/(1-c))) := by
  have hne : 1-c ≠ 0 := by linarith
  have hlim (u : ℝ) : Tendsto (fun Δ => contrib κ w (c+u*Δ)) (𝓝[>] 0) (𝓝 (κ*w/(1-c))) := by
    have h1 : ContinuousAt (fun Δ : ℝ => contrib κ w (c+u*Δ)) 0 := by
      unfold contrib
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hne)
    have h2 := h1.tendsto
    simp only [mul_zero, add_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).congr fun _ => rfl
  constructor
  · refine ((hlim (3/4)).const_add a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    rw [(supp_S5_4_iii_margin a κ c w Δ hΔ).2.2.1]; congr 2; ring
  · have h3 := ((hlim (1/2)).const_add a).add (hlim (3/4))
    rw [show a+κ*w/(1-c)+κ*w/(1-c) = a+2*κ*w/(1-c) by ring] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    rw [(supp_S5_4_iii_margin a κ c w Δ hΔ).2.2.2]; congr 2 <;> ring_nf

set_option maxHeartbeats 1000000 in
/-- **S5.4(iii), tagged records needed and sufficient for this pair.** The limiting economies are stable. For a ceiling
strictly between the two limits there are `Δ₀, c₀, C > 0` such that for every `Δ ≤ Δ₀` and all numbers of dates
`T, T' ≥ 2`: the first economy meets the ceiling and the second breaches it; every test of which economy generated `N`
tagged records with both error probabilities at most `1/4` has `N ≥ c₀ Δ⁻²`; and for `N ≥ C Δ⁻²` such a test exists. -/
theorem supp_S5_4_iii_records (a κ c w sbar : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1) (hw : 0 < w)
    (hst : a+2*κ*w/(1-c) < 1) (h1 : a+κ*w/(1-c) < sbar) (h2 : sbar < a+2*κ*w/(1-c)) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hσf : σf2 ≠ 0) :
    ∃ Δ₀ > 0, ∃ c₀ > 0, ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → ∀ T T' : ℕ, 2 ≤ T → 2 ≤ T' →
      cutoffBudget a κ c (fun _ => w) (cutA c Δ) ≤ sbar ∧ sbar < cutoffBudget a κ c (fun _ => w) (cutB c Δ) ∧
      (∀ (N : ℕ) (A : Set (Fin N × (Fin T ⊕ Fin 2 × Fin T') → ℝ)), MeasurableSet A →
        (tagLaw N T T' a κ (fun _ => w) (cutA c Δ) σ2 σf2).real A ≤ 1/4 →
        (tagLaw N T T' a κ (fun _ => w) (cutB c Δ) σ2 σf2).real Aᶜ ≤ 1/4 → c₀/Δ^2 ≤ N) ∧
      ∀ N : ℕ, C/Δ^2 ≤ N → ∃ A : Set (Fin N × (Fin T ⊕ Fin 2 × Fin T') → ℝ), MeasurableSet A ∧
        (tagLaw N T T' a κ (fun _ => w) (cutA c Δ) σ2 σf2).real A ≤ 1/4 ∧
        (tagLaw N T T' a κ (fun _ => w) (cutB c Δ) σ2 σf2).real Aᶜ ≤ 1/4 := by
  obtain ⟨l1, l2⟩ := supp_S5_4_iii_limits a κ c w hc1
  have e1 := (l1.eventually_le_const h1).and (l2.eventually_const_lt h2)
  -- a window that keeps both economies stable
  have l3 : Tendsto (fun Δ : ℝ => a+2*κ*w/(1-(c+3*Δ/4))) (𝓝[>] 0) (𝓝 (a+2*κ*w/(1-c))) := by
    have h3 : ContinuousAt (fun Δ : ℝ => a+2*κ*w/(1-(c+3*Δ/4))) 0 :=
      continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp; linarith))
    have := h3.tendsto
    simp only [mul_zero, zero_div, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l4 : ∀ᶠ Δ : ℝ in 𝓝[>] 0, Δ < min (2*c) (1-c) :=
    (eventually_lt_nhds (lt_min (by linarith) (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨Δ₀, hΔ₀, hall⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp ((e1.and (l3.eventually_lt_const hst)).and l4)
  have hΔ₀' : 0 < Δ₀ := hΔ₀
  obtain ⟨⟨-, hst₀⟩, hwin₀⟩ := hall ⟨hΔ₀', le_rfl⟩
  set ρ : ℝ := c+3*Δ₀/4 with hρ
  have hρ1 : ρ < 1 := by have := (lt_min_iff.mp hwin₀).2; rw [hρ]; linarith
  have h1ρ : 0 < 1-ρ := by linarith
  have hst' : |a|+|κ| * (2*w/(1-ρ)) < 1 := by
    rw [abs_of_nonneg ha, abs_of_pos hκ]
    have : κ*(2*w/(1-ρ)) = 2*κ*w/(1-ρ) := by ring
    rw [this]; exact hst₀
  obtain ⟨H, hH, G, hG, hR⟩ := respBound_stable a κ _ _ le_rfl hst'
  have hσp : (0:ℝ) < σ2 := by positivity
  have hσfp : (0:ℝ) < σf2 := by positivity
  set V := max σ2 σf2 with hVdef
  have hV : (0:ℝ) < V := lt_of_lt_of_le hσp (by exact_mod_cast le_max_left σ2 σf2)
  set Eg : ℝ := w/(1-ρ)^2 with hEg
  set Q : ℝ := (G*Eg)^2/σ2+2*((w/(1-ρ)*(G*Eg)+Eg*H)^2/σf2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Δ₀, hΔ₀', 1/(Q+1), by positivity, 8*V*Real.log 8/(κ*w)^2,
    div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by positivity), ?_⟩
  intro Δ hΔ hΔ1 T T' hT hT'
  obtain ⟨⟨⟨b1, b2⟩, -⟩, hwin⟩ := hall ⟨hΔ, hΔ1⟩
  have hΔc : Δ < 2*c := (lt_min_iff.mp hwin).1
  have hrA (i : Fin 2) : 0 ≤ cutA c Δ i ∧ cutA c Δ i ≤ ρ := by
    fin_cases i
    · show 0 ≤ c-Δ/2 ∧ c-Δ/2 ≤ ρ
      constructor <;> linarith
    · show 0 ≤ c+3*Δ/4 ∧ c+3*Δ/4 ≤ ρ
      constructor <;> linarith
  have hrB (i : Fin 2) : 0 ≤ cutB c Δ i ∧ cutB c Δ i ≤ ρ := by
    fin_cases i
    · show 0 ≤ c+Δ/2 ∧ c+Δ/2 ≤ ρ
      constructor <;> linarith
    · show 0 ≤ c+3*Δ/4 ∧ c+3*Δ/4 ≤ ρ
      constructor <;> linarith
  have hd (i : Fin 2) : |cutA c Δ i-cutB c Δ i| = if i = 0 then Δ else 0 := by
    fin_cases i
    · show |c-Δ/2-(c+Δ/2)| = Δ
      rw [show c-Δ/2-(c+Δ/2) = -Δ by ring, abs_neg, abs_of_pos hΔ]
    · show |c+3*Δ/4-(c+3*Δ/4)| = 0
      rw [sub_self, abs_zero]
  have hgeo (i : Fin 2) (n : ℕ) : (∑ m ∈ Finset.range n, |w*cutA c Δ i^m-w*cutB c Δ i^m|) ≤ if i =
      0 then Eg*Δ else 0 := by
    have := geo_gap w w _ _ ρ (hrA i).1 (hrA i).2 (hrB i).1 (hrB i).2 hρ1 n
    rw [sub_self, abs_zero, zero_div, zero_add, abs_of_pos hw, hd i] at this
    refine this.trans (le_of_eq ?_)
    split
    · rw [hEg]; ring
    · simp
  have hEgΔ : 0 ≤ Eg*Δ := by positivity
  have hsumw : (∑ _i : Fin 2, w)/(1-ρ) ≤ 2*w/(1-ρ) := by simp
  refine ⟨b1, b2, fun N A hA h0 h1 => ?_, fun N hN => ?_⟩
  · have htest := record_two_point N T T' _ _ _ _ σ2 σf2 hσ hσf A hA (1/4) (1/4) (by norm_num) h0 h1
    have hinf := information_le (J := Fin 2) T T' hR (fun _ => w) (cutA c Δ) (fun _ => w) (cutB c Δ)
      (kern_l1 _ _ ρ _ (fun _ => hw.le) (fun i => (hrA i).1) (fun i => (hrA i).2) hρ1 hsumw)
      (kern_l1 _ _ ρ _ (fun _ => hw.le) (fun i => (hrB i).1) (fun i => (hrB i).2) hρ1 hsumw) (Eg*Δ)
      (fun n => by
        calc (∑ m ∈ Finset.range n, |kern (fun _ => w) (cutA c Δ) m-kern (fun _ => w) (cutB c Δ) m|)
            ≤ ∑ m ∈ Finset.range n, ∑ i, |w*cutA c Δ i^m-w*cutB c Δ i^m| := Finset.sum_le_sum fun m _ => by
              unfold kern; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, ∑ m ∈ Finset.range n, |w*cutA c Δ i^m-w*cutB c Δ i^m| := Finset.sum_comm
          _ ≤ ∑ i : Fin 2, if i = 0 then Eg*Δ else 0 := Finset.sum_le_sum fun i _ => hgeo i n
          _ = Eg*Δ := by simp)
      (fun _ => w) (cutA c Δ) (fun _ => w) (cutB c Δ) (w/(1-ρ)) (Eg*Δ)
      (fun i => by
        have := geo_l1 w _ ρ (hrA i).1 (hrA i).2 hρ1 T'
        rwa [abs_of_pos hw] at this)
      (fun i => (hgeo i T').trans (by split <;> [exact le_rfl; exact hEgΔ])) σ2 σf2
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have h3 := htest.trans (mul_le_mul_of_nonneg_left hinf hN0)
    have e2 : (G*(Eg*Δ))^2/σ2+(Fintype.card (Fin 2):ℝ)*((w/(1-ρ)*(G*(Eg*Δ))+Eg*Δ*H)^2/σf2) = Q*Δ^2 := by
      rw [hQ, Fintype.card_fin]; push_cast; ring
    rw [e2] at h3
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hN0 (by positivity : 0 ≤ Δ^2)]
  · -- the test on the second flow of the first class
    have hN0 : (0:ℝ) < N := lt_of_lt_of_le (div_pos (div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num)))
      (by positivity)) (by positivity)) hN
    let i1 : Fin T ⊕ Fin 2 × Fin T' := Sum.inr (0, ⟨1, by omega⟩)
    set m : ℝ := w*((c-Δ/2)*κ+κ*(a+κ*∑ _i : Fin 2, w)) with hm
    set h : ℝ := κ*w*Δ/2 with hh
    have hh0 : 0 < h := by positivity
    have mA : recordMean T T' (priceResp a κ (fun _ => w) (cutA c Δ))
        (fun i => taggedFlowImpulse w (cutA c Δ i) (priceResp a κ (fun _ => w) (cutA c Δ))) i1 = m := by
      show taggedFlowImpulse w (cutA c Δ 0) _ 1 = m
      rw [flow_one, (priceResp_loop _ _ _ _).1, priceResp_one]
      rfl
    have mB : recordMean T T' (priceResp a κ (fun _ => w) (cutB c Δ))
        (fun i => taggedFlowImpulse w (cutB c Δ i) (priceResp a κ (fun _ => w) (cutB c Δ))) i1 = m+2*h := by
      show taggedFlowImpulse w (cutB c Δ 0) _ 1 = m+2*h
      rw [flow_one, (priceResp_loop _ _ _ _).1, priceResp_one, show cutB c Δ 0 = c+Δ/2 from rfl, hm, hh]
      ring
    have hvar : recordVar (Fin 2) T T' σ2 σf2 i1 ≤ V := le_max_right _ _
    have htail : 2*Real.exp (-(N*h^2)/(2*V)) ≤ 1/4 := by
      have := tail_small (M := 1) (x := N*h^2/(2*V)) (α := 1/4) one_pos (by norm_num) (by
        rw [show (2*1/(1/4):ℝ) = 8 by norm_num, le_div_iff₀ (by positivity)]
        rw [div_div, div_le_iff₀ (by positivity)] at hN
        rw [hh]
        nlinarith)
      rw [one_mul, ← neg_div] at this
      exact this
    refine ⟨{x | m+h ≤ avg x i1}, measurableSet_le measurable_const (measurable_avg i1), ?_, ?_⟩
    · have ht := avg_tail (by exact_mod_cast hN0 : 0 < N) (recordMean T T' (priceResp a κ (fun _ => w) (cutA c Δ))
        fun i => taggedFlowImpulse w (cutA c Δ i) (priceResp a κ (fun _ => w) (cutA c Δ)))
        (recordVar (Fin 2) T T' σ2 σf2) V i1 hvar h hh0.le
      rw [mA] at ht
      refine le_trans (measureReal_mono fun x hx => ?_) (ht.trans htail)
      have hx' : m+h ≤ avg x i1 := hx
      calc h ≤ avg x i1-m := by linarith
        _ ≤ |avg x i1-m| := le_abs_self _
    · have ht := avg_tail (by exact_mod_cast hN0 : 0 < N) (recordMean T T' (priceResp a κ (fun _ => w) (cutB c Δ))
        fun i => taggedFlowImpulse w (cutB c Δ i) (priceResp a κ (fun _ => w) (cutB c Δ)))
        (recordVar (Fin 2) T T' σ2 σf2) V i1 hvar h hh0.le
      rw [mB] at ht
      refine le_trans (measureReal_mono fun x hx => ?_) (ht.trans htail)
      have hx' : ¬ m+h ≤ avg x i1 := hx
      calc h ≤ -(avg x i1-(m+2*h)) := by linarith [not_le.mp hx']
        _ ≤ |avg x i1-(m+2*h)| := neg_le_abs _

end Cutoff

end Paper1Revision95B
