import PublicationRevision95b4

/-!
# Paper 1, Revision 95b17: the hypotheses of Theorem S5.3 and Main Theorem 7.1(iv) can be met

* `pair_gaps`: for every `K ≥ 2` the first node of the Gauss rule is larger than `-1` and its first weight is larger
  than the first weight of the Gauss-Radau rule. So the two economies have a positive weight difference and a positive
  node difference.
* `rich_class`: a class with nonempty interior that contains both rules.
* `supp_S5_5_witness`: the hypotheses of the two-sided count in Theorem S5.5.
* `supp_S5_3_witness`: for every `K ≥ 2` and every centre `0 < r_c < 1` there are a rich class with nonempty interior
  and all other data that satisfy the hypotheses of `supp_S5_3_i`, `supp_S5_3_ii` and `main_7_1_iv` together.
-/

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41

/-- **The two rules differ**, in the first node and in the first weight. -/
theorem pair_gaps {K : ℕ} (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG) (hR : IsRadauRule sR ωR) :
    sR ⟨0, by omega⟩ < sG ⟨0, by omega⟩ ∧ ωR ⟨0, by omega⟩ < ωG ⟨0, by omega⟩ := by
  classical
  let i0 : Fin K := ⟨0, by omega⟩
  let R : Finset (Fin K) := Finset.univ.erase i0
  let q : ℝ[X] := ∏ i ∈ R, (X-C (sG i))^2
  have hcard : R.card = K-1 := by simp [R]
  have hdeg : q.natDegree ≤ 2*K-2 := by
    refine (natDegree_prod_le _ _).trans ?_
    calc (∑ i ∈ R, ((X-C (sG i))^2 : ℝ[X]).natDegree) ≤ ∑ _i ∈ R, 2 :=
          Finset.sum_le_sum fun i _ => (natDegree_pow_le).trans (by rw [natDegree_X_sub_C])
      _ ≤ 2*K-2 := by rw [Finset.sum_const, hcard, smul_eq_mul]; omega
  have hev (x : ℝ) : q.eval x = ∏ i ∈ R, (x-sG i)^2 := by simp [q, eval_prod]
  have hq0 (x : ℝ) : 0 ≤ q.eval x := by rw [hev]; exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hzero (i : Fin K) (hi : i ≠ i0) : q.eval (sG i) = 0 := by
    rw [hev]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp)
  have hlt (i : Fin K) (hi : i ∈ R) : sG i0 < sG i := hG.mono (by
    have h1 := (Finset.mem_erase.mp hi).1
    rw [Fin.lt_def]
    have : i.val ≠ 0 := fun h => h1 (Fin.ext h)
    show 0 < i.val; omega)
  have hqpos : 0 < q.eval (sG i0) := by
    rw [hev]; exact Finset.prod_pos fun i hi => pow_pos_of_ne (hlt i hi)
  have hR0 : sR i0 = -1 := hR.first i0 rfl
  have hnode : -1 < sG i0 := by
    have hd : ((X+1)*q : ℝ[X]).natDegree ≤ 2*K-1 := by
      refine natDegree_mul_le.trans ?_
      have : (X+1 : ℝ[X]).natDegree = 1 := natDegree_X_add_C (1:ℝ)
      omega
    have h1 := hG.exact _ hd
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [eval_mul, hzero i hi]; ring) (by simp)] at h1
    have h2 : 0 < ∫ x in (-1:ℝ)..1, ((X+1)*q : ℝ[X]).eval x := by
      refine intervalIntegral.integral_pos (by norm_num) (Polynomial.continuous _).continuousOn (fun x hx => ?_) ?_
      · rw [eval_mul]
        exact mul_nonneg (by simp; linarith [hx.1]) (hq0 x)
      · obtain ⟨x, hx, hx'⟩ := (Set.Ioo_infinite (by norm_num : (-1:ℝ) < 1)).exists_notMem_finset (Finset.univ.image sG)
        refine ⟨x, ⟨hx.1.le, hx.2.le⟩, ?_⟩
        rw [eval_mul, hev]
        refine mul_pos (by simp; linarith [hx.1]) (Finset.prod_pos fun i _ => ?_)
        have : x-sG i ≠ 0 := fun h => hx' (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by linarith⟩)
        positivity
    rw [eval_mul] at h1
    have h3 : 0 < (X+1 : ℝ[X]).eval (sG i0) := by
      have h4 : 0 < ωG i0*((X+1 : ℝ[X]).eval (sG i0)*q.eval (sG i0)) := by rw [h1]; linarith
      exact pos_of_mul_pos_left (pos_of_mul_pos_right h4 (hG.pos i0).le) hqpos.le
    simp at h3; linarith
  refine ⟨by show sR i0 < sG i0; rw [hR0]; exact hnode, ?_⟩
  show ωR i0 < ωG i0
  have e1 := hG.exact q (by omega)
  have e2 := hR.exact q hdeg
  rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [hzero i hi, mul_zero]) (by simp)] at e1
  have h1 : ωR i0*q.eval (-1) ≤ ωG i0*q.eval (sG i0) := by
    rw [e1, ← e2, ← hR0]
    exact Finset.single_le_sum (f := fun i => ωR i*q.eval (sR i)) (fun i _ => mul_nonneg (hR.pos i).le (hq0 _))
      (Finset.mem_univ i0)
  have h2 : q.eval (sG i0) < q.eval (-1) := by
    rw [hev, hev]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i hi => pow_pos_of_ne (hlt i hi)) (fun i hi => ?_)
      (Finset.card_pos.mp (by omega))
    have := hlt i hi
    nlinarith
  have h3 := hR.pos i0
  have h4 := hG.pos i0
  nlinarith
where
  pow_pos_of_ne {x y : ℝ} (h : x < y) : 0 < (x-y)^2 := by
    have : x-y ≠ 0 := (sub_neg.mpr h).ne
    positivity

/-- A finite family of positive numbers has a positive lower bound. -/
theorem pos_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ γ > 0, ∀ i, γ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- A rich class: for every `K ≥ 2` and every total weight `W > 0` a separated compact class that contains the two
rules and a ball of radius `1/(2K)`, with weights in a nondegenerate interval. -/
theorem rich_class (K : ℕ) (hK : 2 ≤ K) (W : ℝ) (hW0 : 0 < W) :
    ∃ (C : PronyClass K) (sG ωG sR ωR sc : Fin K → ℝ), IsGaussRule sG ωG ∧ IsRadauRule sR ωR ∧ sG ∈ C.S ∧ sR ∈ C.S ∧
      C.ωmin < C.ωmax ∧ C.ωmax = W ∧ (∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) ∧ (∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) ∧
      {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < (1/(2*K))^2} ⊆ C.S ∧
      sR ⟨0, by omega⟩ < sG ⟨0, by omega⟩ ∧ ωR ⟨0, by omega⟩ < ωG ⟨0, by omega⟩ := by
  obtain ⟨sG, ωG, sR, ωR, hG, hR, hbG, hbR⟩ := rules_exist K hK
  obtain ⟨g1, g2⟩ := pair_gaps hK hG hR
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  let pairs := {p : Fin K × Fin K // p.1 < p.2}
  obtain ⟨γG, hγG, hγG'⟩ := pos_lower (fun p : pairs => sG p.1.2-sG p.1.1) fun p => sub_pos.mpr (hG.mono p.2)
  obtain ⟨γR, hγR, hγR'⟩ := pos_lower (fun p : pairs => sR p.1.2-sR p.1.1) fun p => sub_pos.mpr (hR.mono p.2)
  set γ := min (min γG γR) (1/K) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨mG, hmG, hmG'⟩ := pos_lower (fun i => W*ωG i) fun i => mul_pos hW0 (hG.pos i)
  obtain ⟨mR, hmR, hmR'⟩ := pos_lower (fun i => W*ωR i) fun i => mul_pos hW0 (hR.pos i)
  have hle {ω : Fin K → ℝ} (hp : ∀ i, 0 < ω i) (hs : ∑ i, ω i = 1) (i : Fin K) : W*ω i ≤ W := by
    have : ω i ≤ 1 := by rw [← hs]; exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
    nlinarith
  obtain ⟨sumG, sumR, -⟩ := rules_match hG hR
  set ωm := min (min mG mR) (W/2) with hωm
  have hωm0 : 0 < ωm := by positivity
  have hωmW : ωm < W := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let C : PronyClass K :=
    { S := {s | (∀ i j, i < j → γ ≤ s j-s i) ∧ ∀ i, |s i| ≤ 1}
      compact := by
        refine (isCompact_Icc (a := fun _ : Fin K => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset ?_ fun s hs =>
          ⟨fun i => (abs_le.mp (hs.2 i)).1, fun i => (abs_le.mp (hs.2 i)).2⟩
        have e : {s : Fin K → ℝ | (∀ i j, i < j → γ ≤ s j-s i) ∧ ∀ i, |s i| ≤ 1} =
            (⋂ i, ⋂ j, ⋂ _ : i < j, {s | γ ≤ s j-s i}) ∩ ⋂ i, {s | |s i| ≤ 1} := by ext s; simp
        rw [e]
        exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))) (isClosed_iInter fun i =>
          isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const)
      γ := γ
      γpos := hγ0
      sep := fun s hs => hs.1
      box := fun s hs => hs.2
      ωmin := ωm
      ωmax := W
      ωmin_pos := hωm0
      ωle := hωmW.le }
  let sc : Fin K → ℝ := fun i => (2*(i.val:ℝ)+1)/K-1
  refine ⟨C, sG, ωG, sR, ωR, sc, hG, hR, ⟨fun i j hij => ?_, hbG⟩, ⟨fun i j hij => ?_, hbR⟩, hωmW, rfl, fun i => ?_,
    fun i => ?_, fun s hs => ⟨fun i j hij => ?_, fun i => ?_⟩, g1, g2⟩
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hγG' ⟨(i, j), hij⟩)
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hγR' ⟨(i, j), hij⟩)
  · exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (hmG' i), hle hG.pos sumG i⟩
  · exact ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (hmR' i), hle hR.pos sumR i⟩
  · -- separation in the ball
    have hc (i : Fin K) : |s i-sc i| < 1/(2*K) := by
      refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ hs) (by positivity)
      exact Finset.single_le_sum (f := fun i => (s i-sc i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have a1 := (abs_lt.mp (hc i)).2
    have a2 := (abs_lt.mp (hc j)).1
    have a3 : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
    have a4 : 2/K ≤ sc j-sc i := by
      simp only [sc]
      rw [show (2*(j.val:ℝ)+1)/K-1-((2*(i.val:ℝ)+1)/K-1) = (2*(j.val-i.val))/K by ring]
      exact div_le_div_of_nonneg_right (by linarith) hK0.le
    have a5 : (2:ℝ)/K-1/(2*K)-1/(2*K) = 1/K := by field_simp; norm_num
    refine (min_le_right _ _).trans ?_
    linarith
  · have hc : |s i-sc i| < 1/(2*K) := by
      refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ hs) (by positivity)
      exact Finset.single_le_sum (f := fun i => (s i-sc i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have a1 := abs_lt.mp hc
    have a3 : (i.val:ℝ)+1 ≤ K := by exact_mod_cast i.2
    have a4 : sc i ≤ 1-1/K := by
      simp only [sc]
      have : (2*(i.val:ℝ)+1)/K ≤ (2*K-1)/K := div_le_div_of_nonneg_right (by linarith) hK0.le
      have e : (2*(K:ℝ)-1)/K = 2-1/K := by field_simp
      linarith
    have a5 : -1+1/K ≤ sc i := by
      simp only [sc]
      have h0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
      have : 1/(K:ℝ) ≤ (2*(i.val:ℝ)+1)/K := div_le_div_of_nonneg_right (by linarith) hK0.le
      linarith
    have a6 : (1:ℝ)/(2*K) ≤ 1/K := one_div_le_one_div_of_le hK0 (by linarith)
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2]

/-- **The hypotheses of Theorem S5.3 and Main Theorem 7.1(iv) can be met** for every `K ≥ 2` and every centre. -/
theorem supp_S5_3_witness (K : ℕ) (hK : 2 ≤ K) (rc : ℝ) (hrc0 : 0 < rc) (hrc1 : rc < 1) :
    ∃ (C : PronyClass K) (sG ωG sR ωR : Fin K → ℝ) (a κ Δm W tol c₀ ϱ : ℝ) (sc : Fin K → ℝ),
      IsGaussRule sG ωG ∧ IsRadauRule sR ωR ∧ 0 ≤ a ∧ 0 < κ ∧ 0 < W ∧ 0 < Δm ∧ Δm < rc ∧ Δm < 1-rc ∧
      a+κ*W/(1-rc-Δm) < 1 ∧ sG ∈ C.S ∧ sR ∈ C.S ∧ C.ωmin < C.ωmax ∧
      (∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) ∧ (∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) ∧
      0 < tol ∧ (∃ i, 2*tol < |W*ωG i-W*ωR i|) ∧ 0 < c₀ ∧ c₀ < ϱ ∧
      {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ C.S ∧ ∃ i, 2*c₀ < |sG i-sR i| := by
  have h1r : 0 < 1-rc := by linarith
  have hW0 : 0 < (1-rc)/4 := by positivity
  obtain ⟨C, sG, ωG, sR, ωR, sc, hG, hR, h1, h2, h3, -, h4, h5, h6, g1, g2⟩ := rich_class K hK _ hW0
  set W := (1-rc)/4 with hW
  set Δm := min rc (1-rc)/2 with hΔm
  have hΔ0 : 0 < Δm := by positivity
  have hΔ1 : Δm ≤ rc/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hΔ2 : Δm ≤ (1-rc)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have gW : 0 < W*(ωG i0-ωR i0) := mul_pos hW0 (sub_pos.mpr g2)
  have gs : 0 < sG i0-sR i0 := sub_pos.mpr g1
  refine ⟨C, sG, ωG, sR, ωR, 0, 1, Δm, W, W*(ωG i0-ωR i0)/4, min (1/(4*K)) ((sG i0-sR i0)/4), 1/(2*K), sc, hG, hR,
      le_rfl,
    one_pos, hW0, hΔ0, by linarith, by linarith, ?_, h1, h2, h3, h4, h5, by positivity, ⟨i0, ?_⟩, by positivity, ?_, h6,
    ⟨i0, ?_⟩⟩
  · rw [zero_add, one_mul, div_lt_one (by linarith)]; linarith
  · rw [← mul_sub, abs_of_pos gW]; linarith
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · rw [abs_of_pos gs]
    have := min_le_right (1/(4*(K:ℝ))) ((sG i0-sR i0)/4)
    linarith

/-- **The hypotheses of the two-sided count in Theorem S5.5 can be met** for every number `M` of tagged groups, every
`K' ≥ 2` and every centre. -/
theorem supp_S5_5_witness (M K : ℕ) (hK : 2 ≤ K) (rc : ℝ) (hrc0 : 0 < rc) (hrc1 : rc < 1) :
    ∃ (C : PronyClass K) (sG ωG sR ωR : Fin K → ℝ) (a κ Δm W vmin vmax rbar tol : ℝ) (wt st : Fin M → ℝ),
      IsGaussRule sG ωG ∧ IsRadauRule sR ωR ∧ 0 ≤ a ∧ 0 < κ ∧ 0 < W ∧ 0 < Δm ∧ Δm ≤ rc ∧ rc+Δm ≤ rbar ∧ rbar < 1 ∧
      sG ∈ C.S ∧ sR ∈ C.S ∧ (∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) ∧ (∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) ∧ 0 < vmin ∧ vmin ≤
          vmax ∧
      (∀ i, wt i ∈ Icc vmin vmax) ∧ (∀ i, |st i| ≤ 1) ∧ a+κ*(∑ i, wt i+W)/(1-rc-Δm) < 1 ∧ 0 < tol ∧
      ∃ i, 2*tol < |W*ωG i-W*ωR i| := by
  have h1r : 0 < 1-rc := by linarith
  have hW0 : 0 < (1-rc)/8 := by positivity
  obtain ⟨C, sG, ωG, sR, ωR, sc, hG, hR, h1, h2, -, -, h4, h5, -, -, g2⟩ := rich_class K hK _ hW0
  set W := (1-rc)/8 with hW
  set Δm := min rc (1-rc)/2 with hΔm
  have hΔ0 : 0 < Δm := by positivity
  have hΔ1 : Δm ≤ rc/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hΔ2 : Δm ≤ (1-rc)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  have gW : 0 < W*(ωG i0-ωR i0) := mul_pos hW0 (sub_pos.mpr g2)
  have hv : 0 < W/(M+1) := by positivity
  refine ⟨C, sG, ωG, sR, ωR, 0, 1, Δm, W, W/(M+1), W/(M+1), rc+Δm, W*(ωG i0-ωR i0)/4, fun _ => W/(M+1), fun _ => 0, hG,
      hR,
    le_rfl, one_pos, hW0, hΔ0, by linarith, le_rfl, by linarith, h1, h2, h4, h5, hv, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩,
    fun _ => by simp, ?_, by positivity, ⟨i0, ?_⟩⟩
  · have hs : ∑ _i : Fin M, W/((M:ℝ)+1) ≤ W := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
          div_le_iff₀ (by positivity)]
      nlinarith
    rw [zero_add, one_mul, div_lt_one (by linarith)]; linarith
  · rw [← mul_sub, abs_of_pos gW]; linarith

end Paper1Revision95B
