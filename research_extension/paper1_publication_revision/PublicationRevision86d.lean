import PublicationRevision86c

/-!
# Paper 1, Revision 86d: the decision margins of Theorem 7.1(ii) hold on the hard pairs

The last parenthesis of Theorem 7.1(ii): for the ceiling midway between the two budgets after the restriction, the printed node and
ceiling margins hold on the hard pairs of Proposition 7.2, with constants free of the spacing.

* `hard_pair_class`: both members of a pair lie in one compact class.
* `halt_margin`: halting the largest group (`main_7_2_ii`).
* `gauss_radau_first`: the second Radau node lies to the right of the first Gauss node.
* `cutoff_margin`: halting memories below a cutoff (`main_7_2_iii`).

Also here: `main_7_5_iii_taps`, Theorem 7.5(iii) from tap records with the number of records written out.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision86

open Paper1Revision40 Paper1Revision41 Paper1Revision48 CurrentMM

/-- Finitely many positive numbers have a positive lower bound. -/
theorem pos_lower_bound {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- Two increasing node vectors in `[-1, 1]` with positive weights lie in one compact class. -/
theorem hard_pair_class {K : ℕ} (W : ℝ) (hW : 0 < W) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hm1 : StrictMono s₁)
    (hm2 : StrictMono s₂) (hb1 : ∀ i, |s₁ i| ≤ 1) (hb2 : ∀ i, |s₂ i| ≤ 1) (hp1 : ∀ i, 0 < ω₁ i) (hp2 : ∀ i, 0 < ω₂ i)
    (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1) :
    ∃ C : PronyClass K, s₁ ∈ C.S ∧ s₂ ∈ C.S ∧ (∀ i, W*ω₁ i ∈ Icc C.ωmin C.ωmax) ∧ ∀ i, W*ω₂ i ∈ Icc C.ωmin C.ωmax := by
  obtain ⟨g, hg, hgap⟩ := pos_lower_bound
    (fun p : Bool × {p : Fin K × Fin K // p.1 < p.2} => cond p.1 (s₁ p.2.1.2-s₁ p.2.1.1) (s₂ p.2.1.2-s₂ p.2.1.1))
    (by rintro ⟨_ | _, p, hp⟩
        · simpa using hm2 hp
        · simpa using hm1 hp)
  obtain ⟨c, hc, hlow⟩ := pos_lower_bound (fun p : Bool × Fin K => cond p.1 (ω₁ p.2) (ω₂ p.2))
    (by rintro ⟨_ | _, i⟩
        · exact hp2 i
        · exact hp1 i)
  have h1 (ω : Fin K → ℝ) (hp : ∀ i, 0 < ω i) (hs : ∑ i, ω i = 1) (i : Fin K) : ω i ≤ 1 := by
    rw [← hs]; exact Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
  refine ⟨{ S := {s₁, s₂}, compact := (Set.toFinite _).isCompact, γ := g, γpos := hg, sep := ?_, box := ?_,
            ωmin := W*min c 1, ωmax := W, ωmin_pos := mul_pos hW (lt_min hc one_pos),
            ωle := mul_le_of_le_one_right hW.le (min_le_right _ _) }, by simp, by simp, ?_, ?_⟩
  · rintro s (rfl | rfl) i j hij
    · exact hgap (true, ⟨(i, j), hij⟩)
    · exact hgap (false, ⟨(i, j), hij⟩)
  · rintro s (rfl | rfl) i
    · exact hb1 i
    · exact hb2 i
  · exact fun i => ⟨mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hlow (true, i))) hW.le,
      mul_le_of_le_one_right hW.le (h1 ω₁ hp1 hs1 i)⟩
  · exact fun i => ⟨mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hlow (false, i))) hW.le,
      mul_le_of_le_one_right hW.le (h1 ω₂ hp2 hs2 i)⟩

/-- Distance of two numbers from their midpoint. -/
theorem midpoint_margin {x y g : ℝ} (h : 2*g ≤ x-y) : g ≤ |x-(x+y)/2| ∧ g ≤ |y-(x+y)/2| := by
  constructor
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

/-- **Theorem 7.1(ii), halting the largest group: the midway ceiling is covered.** The hypotheses on the pair are
conclusions of `main_7_2_ii`. For small spacings both post-halt budgets are at least `μ_s` away from the ceiling midway
between them, with `μ_s` free of the spacing. -/
theorem halt_margin {K : ℕ} (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmax : ∀ hne : (Finset.univ : Finset (Fin K)).Nonempty, Finset.univ.sup' hne ω₁ < Finset.univ.sup' hne ω₂)
    (a κ W rc : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) (hne : (Finset.univ : Finset (Fin K)).Nonempty) :
    ∃ μs > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
      let R₁ := haltLargestBudget hne a κ rc Δ (s₁, fun i => W*ω₁ i)
      let R₂ := haltLargestBudget hne a κ rc Δ (s₂, fun i => W*ω₂ i)
      μs ≤ |R₁-(R₁+R₂)/2| ∧ μs ≤ |R₂-(R₁+R₂)/2| := by
  have h1rc : 0 < 1-rc := by linarith
  have hcont (s ω : Fin K → ℝ) :
      ContinuousAt (fun Δ : ℝ => haltLargestBudget hne a κ rc Δ (s, fun i => W*ω i)) 0 := by
    have hg (i : Fin K) : ContinuousAt (fun Δ : ℝ => groupLoad rc Δ (s, fun i => W*ω i) i) 0 := by
      unfold groupLoad
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa using h1rc.ne'
    unfold haltLargestBudget
    refine ContinuousAt.sub (continuousAt_const.add (continuousAt_const.mul ?_)) (continuousAt_const.mul ?_)
    · exact tendsto_finsetSum _ fun i _ => hg i
    · exact ContinuousAt.finset_sup'_apply hne fun i _ => hg i
  have hval (s ω : Fin K → ℝ) (hs : ∑ i, ω i = 1) : haltLargestBudget hne a κ rc 0 (s, fun i => W*ω i) =
      a+κ*(W/(1-rc))-κ*(W/(1-rc)*Finset.univ.sup' hne ω) := by
    have e1 (i : Fin K) : groupLoad rc 0 (s, fun i => W*ω i) i = W/(1-rc)*ω i := by
      unfold groupLoad; simp only [zero_mul, add_zero]; ring
    unfold haltLargestBudget
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, hs, mul_one,
      show groupLoad rc 0 (s, fun i => W*ω i) = fun i => W/(1-rc)*ω i from funext e1,
      ← Finset.mul₀_sup' (by positivity)]
  set g : ℝ := κ*(W/(1-rc))*(Finset.univ.sup' hne ω₂-Finset.univ.sup' hne ω₁) with hg
  have hg0 : 0 < g := mul_pos (by positivity) (sub_pos.mpr (hmax hne))
  have hlim := ((hcont s₁ ω₁).sub (hcont s₂ ω₂)).eventually_const_le
    (u := g/2) (by simp only [Pi.sub_apply]; rw [hval s₁ ω₁ hs1, hval s₂ ω₂ hs2, show a+κ*(W/(1-rc))-κ*(W/(1-rc)*
      Finset.univ.sup' hne ω₁)-(a+κ*(W/(1-rc))-κ*(W/(1-rc)*Finset.univ.sup' hne ω₂)) = g by rw [hg]; ring]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlim
  refine ⟨g/4, by positivity, δ, hδ, fun Δ hΔ hΔδ => ?_⟩
  have := hball (y := Δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hΔ]; exact hΔδ)
  simp only [Pi.sub_apply] at this
  exact midpoint_margin (by linarith)

/-- **The second Radau node lies to the right of the first Gauss node.** Two rules with `K` nodes whose moments agree below
`2K - 1`; the second has the node `-1` and the nodes of the first lie above `-1`. -/
theorem gauss_radau_first {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ) (hm1 : StrictMono sG) (hm2 : StrictMono sR)
    (hR0 : sR ⟨0, by omega⟩ = -1) (hin : ∀ i, -1 < sG i) (hp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j) : sG ⟨0, by omega⟩ < sR ⟨1, by omega⟩ := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  set i0 : Fin K := ⟨0, by omega⟩
  set i1 : Fin K := ⟨1, by omega⟩
  set rest : Finset (Fin K) := Finset.univ.filter fun i => 2 ≤ i.val with hrest
  have hcard : rest.card = K-2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (fun i => 2 ≤ i.val)
    have h2 : (Finset.univ.filter fun i : Fin K => ¬ 2 ≤ i.val) = {i0, i1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        i0, i1, Fin.ext_iff]; omega
    rw [h2, Finset.card_pair (by simp [i0, i1, Fin.ext_iff]), Finset.card_univ, Fintype.card_fin] at h1
    rw [hrest]; omega
  let p : Polynomial ℝ := (∏ i, (Polynomial.X-Polynomial.C (sG i)))*∏ i ∈ rest, (Polynomial.X-Polynomial.C (sR i))
  have hdeg : p.natDegree < 2*K-1 := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hcard,
      Finset.card_univ, Fintype.card_fin]
    omega
  have heq : ∑ i, ωG i*p.eval (sG i) = ∑ i, ωR i*p.eval (sR i) := by
    have e (ω s : Fin K → ℝ) : ∑ i, ω i*p.eval (s i) =
        ∑ j ∈ Finset.range (2*K-1), p.coeff j*∑ i, ω i*s i^j := by
      simp only [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, e]
    exact Finset.sum_congr rfl fun j hj => by rw [hmom j (Finset.mem_range.mp hj)]
  have hev (x : ℝ) : p.eval x = (∏ i, (x-sG i))*∏ i ∈ rest, (x-sR i) := by
    simp [p, Polynomial.eval_prod]
  have hG0 : ∑ i, ωG i*p.eval (sG i) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [hev, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul, mul_zero]
  have hRrest : ∑ i ∈ rest, ωR i*p.eval (sR i) = 0 := Finset.sum_eq_zero fun i hi => by
    rw [hev, Finset.prod_eq_zero hi (sub_self _), mul_zero, mul_zero]
  -- the sign of `p` to the left of all its roots
  have hsign (x : ℝ) : p.eval x = (∏ i, (sG i-x))*∏ i ∈ rest, (sR i-x) := by
    have e1 (t : Finset (Fin K)) (s : Fin K → ℝ) : ∏ i ∈ t, (x-s i) = (-1)^t.card*∏ i ∈ t, (s i-x) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [hev, e1, e1, hcard, Finset.card_univ, Fintype.card_fin]
    have : ((-1:ℝ)^K)*(-1)^(K-2) = 1 := by
      rw [← pow_add, show K+(K-2) = 2*(K-1) by omega, pow_mul]; norm_num
    linear_combination ((∏ i, (sG i-x))*∏ i ∈ rest, (sR i-x))*this
  have hrestR (i : Fin K) (hi : i ∈ rest) : sR i1 < sR i :=
    hm2 (Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hi).2; simp only [i1]; omega))
  have h01 : sR i0 < sR i1 := hm2 (Fin.lt_def.mpr (by simp [i0, i1]))
  have hpos0 : 0 < p.eval (sR i0) := by
    rw [hsign]
    refine mul_pos (Finset.prod_pos fun i _ => ?_) (Finset.prod_pos fun i hi => ?_)
    · rw [hR0]; linarith [hin i]
    · linarith [hrestR i hi]
  have hpos1 : 0 ≤ p.eval (sR i1) := by
    rw [hsign]
    refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun i hi => ?_)
    · have : sG i0 ≤ sG i := hm1.monotone (Fin.le_def.mpr (by simp [i0]))
      linarith
    · linarith [hrestR i hi]
  have hsplit : ∑ i, ωR i*p.eval (sR i) = ωR i0*p.eval (sR i0)+ωR i1*p.eval (sR i1) := by
    have h2 : (Finset.univ.filter fun i : Fin K => ¬ 2 ≤ i.val) = {i0, i1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        i0, i1, Fin.ext_iff]; omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K => 2 ≤ i.val), h2, hRrest, zero_add,
      Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])]
  have := mul_pos (hp i0) hpos0
  have := mul_nonneg (hp i1).le hpos1
  linarith

/-- **Theorem 7.1(ii), the cutoff decision: node margin and midway ceiling.** The hypotheses on the pair are conclusions of
`main_7_2_iii`, whose centre `c = r_cut + Δ(1 - s^G_0)/2` is used here. Every memory is at least `ν_c Δ` away from the
cutoff, and for small spacings both post-restriction budgets are at least `κW/(4K²)` away from the ceiling midway
between them. -/
theorem cutoff_margin {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ) (hm1 : StrictMono sG) (hm2 : StrictMono sR)
    (hR0 : sR ⟨0, by omega⟩ = -1) (hin : ∀ i, -1 < sG i ∧ sG i < 1) (hp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j) :
    ∃ νc > 0, ∀ (a κ W μ rcut : ℝ), 0 < κ → 0 < W → 0 < μ → ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
      let c := rcut+Δ*(1-sG ⟨0, by omega⟩)/2
      (∀ i, νc*Δ ≤ |c+Δ*sG i-rcut|) ∧ (∀ i, νc*Δ ≤ |c+Δ*sR i-rcut|) ∧
      ∀ q₁ q₂ : Fin K → ℝ, |econBudget a κ q₁-econBudget a κ q₂| ≤ 2*κ*W*Δ^(2*K-1)/μ^(2*K) →
        horizonRemoved κ rcut q₁ (fun i => 1-(c+Δ*sG i)) = 0 →
        κ*W/(K:ℝ)^2 ≤ horizonRemoved κ rcut q₂ (fun i => 1-(c+Δ*sR i)) →
        let R₁ := econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-(c+Δ*sG i))
        let R₂ := econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-(c+Δ*sR i))
        κ*W/(4*(K:ℝ)^2) ≤ |R₁-(R₁+R₂)/2| ∧ κ*W/(4*(K:ℝ)^2) ≤ |R₂-(R₁+R₂)/2| := by
  set t : ℝ := (1-sG ⟨0, by omega⟩)/2 with ht
  have hg0 := hin ⟨0, by omega⟩
  have hfirst := gauss_radau_first hK sG ωG sR ωR hm1 hm2 hR0 (fun i => (hin i).1) hp hmom
  obtain ⟨ν, hν, hlow⟩ := pos_lower_bound (fun p : Bool × Fin K => |t+cond p.1 (sG p.2) (sR p.2)|) (by
    rintro ⟨_ | _, i⟩
    · refine abs_pos.mpr ?_
      show t+sR i ≠ 0
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h, hR0, ht]; intro h'; linarith
      · have : sR ⟨1, by omega⟩ ≤ sR i := hm2.monotone (Fin.le_def.mpr h)
        rw [ht]; intro h'; linarith
    · refine abs_pos.mpr ?_
      show t+sG i ≠ 0
      have : sG ⟨0, by omega⟩ ≤ sG i := hm1.monotone (Fin.le_def.mpr (Nat.zero_le _))
      rw [ht]; intro h'; linarith)
  refine ⟨ν, hν, fun a κ W μ rcut hκ hW hμ => ?_⟩
  have hKr : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  refine ⟨min 1 (μ^(2*K)/(4*(K:ℝ)^2)), lt_min one_pos (by positivity), fun Δ hΔ hΔδ => ?_⟩
  have hnode (b : Bool) (i : Fin K) : ν*Δ ≤ |rcut+Δ*(1-sG ⟨0, by omega⟩)/2+Δ*cond b (sG i) (sR i)-rcut| := by
    rw [show rcut+Δ*(1-sG ⟨0, by omega⟩)/2+Δ*cond b (sG i) (sR i)-rcut = Δ*(t+cond b (sG i) (sR i)) by rw [ht]; ring,
      abs_mul, abs_of_pos hΔ, mul_comm ν]
    exact mul_le_mul_of_nonneg_left (hlow (b, i)) hΔ.le
  refine ⟨hnode true, hnode false, fun q₁ q₂ hB h1 h2 => ?_⟩
  have hpow : Δ^(2*K-1) ≤ μ^(2*K)/(4*(K:ℝ)^2) := by
    have h3 : Δ ≤ 1 := hΔδ.le.trans (min_le_left _ _)
    calc Δ^(2*K-1) ≤ Δ^1 := pow_le_pow_of_le_one hΔ.le h3 (by omega)
      _ = Δ := pow_one _
      _ ≤ _ := hΔδ.le.trans (min_le_right _ _)
  have hB2 : 2*κ*W*Δ^(2*K-1)/μ^(2*K) ≤ κ*W/(2*(K:ℝ)^2) := by
    rw [div_le_iff₀ (by positivity)]
    calc 2*κ*W*Δ^(2*K-1) ≤ 2*κ*W*(μ^(2*K)/(4*(K:ℝ)^2)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by field_simp; ring
  have h3 := (abs_le.mp (hB.trans hB2)).1
  have h4 : κ*W/(K:ℝ)^2 = κ*W/(2*(K:ℝ)^2)+κ*W/(2*(K:ℝ)^2) := by field_simp; ring
  have h5 : κ*W/(2*(K:ℝ)^2) = 2*(κ*W/(4*(K:ℝ)^2)) := by field_simp; ring
  refine midpoint_margin ?_
  rw [h1]
  linarith

/-- **Theorem 7.5(iii), composition across the cut from tap records.** `C` depends only on the two classes and the accuracy
`ε`. With `N₀, N₁ ≥ C v (1 + log(1/β)) max{Δ_R^{-(4K_R-2)}, Δ_B^{-(4K_B-2)}}` records of the taps `0, …, 2 max(K_R, K_B) - 1`
in the two regimes, both sides are recovered to accuracy `ε` with probability at least `1 - β`. -/
theorem main_7_5_iii_taps {KR KB : ℕ} (hKR : 1 ≤ KR) (hKB : 1 ≤ KB) (CR : PronyClass KR) (CB : PronyClass KB) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1-|rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1-|rcB| →
      ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
      ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N₀ N₁ : ℕ)
        (ξ₀ : Fin N₀ × Fin (2*max KR KB) → Ω → ℝ) (ξ₁ : Fin N₁ × Fin (2*max KR KB) → Ω → ℝ) (v : ℝ≥0) (β : ℝ),
        0 < v → iIndepFun ξ₀ P → (∀ q, HasSubgaussianMGF (ξ₀ q) v P) → iIndepFun ξ₁ P →
        (∀ q, HasSubgaussianMGF (ξ₁ q) v P) → 0 < β → β < 1 →
        C*v*(1+Real.log (1/β))*max (1/ΔR^(4*KR-2)) (1/ΔB^(4*KB-2)) ≤ N₀ →
        C*v*(1+Real.log (1/β))*max (1/ΔR^(4*KR-2)) (1/ΔB^(4*KB-2)) ≤ N₁ →
        P.real {ω | ¬ (PronyRecovers KR rcR ΔR
            (fun j => tapSeq (observedRecord (fun j => atomTaps rcR ΔR sR ωR j+atomTaps rcB ΔB sB ωB j) ξ₀ ω) j-
              tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω) j) sR ωR ε ∧
          PronyRecovers KB rcB ΔB (tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω)) sB ωB ε)} ≤ β := by
  obtain ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, h⟩ := thm_7_5_iii_general CR CB
  set T₀ : ℝ := ((2*max KR KB : ℕ) : ℝ) with hT₀
  have hT₀1 : 1 ≤ T₀ := by rw [hT₀]; exact_mod_cast (show 1 ≤ 2*max KR KB by omega)
  set l : ℝ := 1+Real.log (4*T₀) with hl
  have hl1 : 0 ≤ Real.log (4*T₀) := Real.log_nonneg (by linarith)
  have hl0 : 0 < l := by rw [hl]; linarith
  set eR := min cR (ε/LR) with heR
  set eB := min cB (ε/LB) with heB
  have heR0 : 0 < eR := lt_min hcR (by positivity)
  have heB0 : 0 < eB := lt_min hcB (by positivity)
  set PR : ℝ := 2^(2*KR)*2 with hPR
  set PB : ℝ := 2^(2*KB)*2 with hPB
  refine ⟨2*l*(PR^2/eR^2+PB^2/eB^2), by positivity, ?_⟩
  intro rcR ΔR rcB ΔB hrR hΔR hΔR1 hrB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB Ω _ P _ N₀ N₁ ξ₀ ξ₁ v β hv hi₀ hs₀ hi₁ hs₁ hβ
    hβ1 hN₀ hN₁
  set Mx := max (1/ΔR^(4*KR-2)) (1/ΔB^(4*KB-2)) with hMx
  have hlβ : 0 ≤ Real.log (1/β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hMx0 : 0 < Mx := lt_max_of_lt_left (by positivity)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  set N := min N₀ N₁ with hN
  have hNC : 2*l*(PR^2/eR^2+PB^2/eB^2)*v*(1+Real.log (1/β))*Mx ≤ (N:ℝ) := by
    rw [hN, Nat.cast_min]; exact le_min hN₀ hN₁
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hNC
  have hN0 : 0 < N := by exact_mod_cast hNr
  set lg := Real.log (4*T₀/β) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hlgle : lg ≤ l*(1+Real.log (1/β)) := by
    rw [hlg, show 4*T₀/β = 4*T₀*(1/β) by ring, Real.log_mul (by positivity) (by positivity), hl]
    nlinarith [mul_nonneg hl1 hlβ]
  set u := Real.sqrt 2*Real.sqrt lg*Real.sqrt v/Real.sqrt N with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u^2 = 2*lg*v/N := by
    rw [hu, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlg0, Real.sq_sqrt hv'.le,
      Real.sq_sqrt hNr.le]
  -- one side at a time
  have side (K : ℕ) (hK : 1 ≤ K) (Δ e Q : ℝ) (hΔ : 0 < Δ) (he : 0 < e) (hQ : 0 < Q)
      (hM : 1/Δ^(4*K-2) ≤ Mx) (hC : Q^2/e^2 ≤ PR^2/eR^2+PB^2/eB^2) : Q*u*(Δ^(2*K-1))⁻¹ ≤ e := by
    have h1 : (Q*u*(Δ^(2*K-1))⁻¹)^2 ≤ e^2 := by
      have e1 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
      rw [mul_pow, mul_pow, inv_pow, e1, hu2]
      have h2 : 2*(l*(1+Real.log (1/β)))*v*(Q^2/e^2)*(1/Δ^(4*K-2)) ≤ N := by
        refine le_trans ?_ hNC
        calc 2*(l*(1+Real.log (1/β)))*v*(Q^2/e^2)*(1/Δ^(4*K-2))
            ≤ 2*(l*(1+Real.log (1/β)))*v*(PR^2/eR^2+PB^2/eB^2)*Mx := by gcongr
          _ = _ := by ring
      have h3 : 2*lg*v*(Q^2/e^2)*(1/Δ^(4*K-2)) ≤ N := le_trans (by gcongr) h2
      have h4 : Q^2*(2*lg*v/N)*(Δ^(4*K-2))⁻¹ = e^2*(2*lg*v*(Q^2/e^2)*(1/Δ^(4*K-2))/N) := by field_simp
      rw [h4]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hNr).mpr h3)
    exact (pow_le_pow_iff_left₀ (by positivity) he.le two_ne_zero).mp h1
  have hR2 := side KR hKR ΔR eR PR hΔR heR0 (by positivity) (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
  have hB2 := side KB hKB ΔB eB PB hΔB heB0 (by positivity) (le_max_right _ _) (le_add_of_nonneg_left (by positivity))
  have hR3 : 2^(2*KR)*(2*u)*(ΔR^(2*KR-1))⁻¹ ≤ eR := by
    rw [show (2:ℝ)^(2*KR)*(2*u) = PR*u by rw [hPR]; ring]; exact hR2
  have hB3 : 2^(2*KB)*u*(ΔB^(2*KB-1))⁻¹ ≤ eB := by
    refine le_trans ?_ hB2
    have : (2:ℝ)^(2*KB)*u ≤ PB*u := mul_le_mul_of_nonneg_right
      (by rw [hPB]; linarith [show (0:ℝ) < 2^(2*KB) by positivity]) hu0
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have key := h rcR ΔR rcB ΔB hrR hΔR hΔR1 hrB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB P N N₀ N₁ hN0 (min_le_left _ _)
    (min_le_right _ _) ξ₀ ξ₁ v hv hi₀ hs₀ hi₁ hs₁ β hβ hβ1 (by omega) (hR3.trans (min_le_left _ _))
    (hB3.trans (min_le_left _ _))
  refine (measureReal_mono ?_).trans key
  intro ω hω hcon
  refine hω ⟨pronyRecovers_mono hcon.1 ?_, pronyRecovers_mono hcon.2 ?_⟩
  · calc _ ≤ LR*eR := mul_le_mul_of_nonneg_left hR3 hLR.le
      _ ≤ LR*(ε/LR) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLR.le
      _ = ε := by field_simp
  · calc _ ≤ LB*eB := mul_le_mul_of_nonneg_left hB3 hLB.le
      _ ≤ LB*(ε/LB) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLB.le
      _ = ε := by field_simp

/-- **Theorem 7.5(iii), one group on each side of the cut.** As `thm_7_5_iii_one_atom` (Revision 41), without the bound `1` on
the smallest weight: `128 max(W̄, 1)² v log(8/β)/(ε² w_min²)` records in each regime give all four tap ratios to accuracy
`ε`, whatever the distance between the two memories. -/
theorem main_7_5_iii_one (wR rR wB rB wmin Wbar ε β : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N₀ N₁ : ℕ} (ξ₀ : Fin N₀ × Fin 2 → Ω → ℝ) (ξ₁ : Fin N₁ × Fin 2 → Ω → ℝ) (v : ℝ≥0)
    (hv : 0 < v) (hwmin : 0 < wmin) (hwR : wmin ≤ wR) (hwB : wmin ≤ wB) (hW : wR+wB ≤ Wbar)
    (hrR : 0 ≤ rR ∧ rR ≤ 1) (hrB : 0 ≤ rB ∧ rB ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcount₀ : 128*(max Wbar 1)^2*v*Real.log (8/β)/(ε^2*wmin^2) ≤ N₀)
    (hcount₁ : 128*(max Wbar 1)^2*v*Real.log (8/β)/(ε^2*wmin^2) ≤ N₁)
    (hind₀ : iIndepFun ξ₀ P) (hsub₀ : ∀ q, HasSubgaussianMGF (ξ₀ q) v P)
    (hind₁ : iIndepFun ξ₁ P) (hsub₁ : ∀ q, HasSubgaussianMGF (ξ₁ q) v P) :
    P.real {ω |
      let y₀ := observedRecord (preTaps wR rR wB rB) ξ₀ ω
      let y₁ := observedRecord (pilotTaps wB rB) ξ₁ ω
      ¬ (|(tapAvg y₀ 0-tapAvg y₁ 0)-wR| ≤ ε ∧
         |(tapAvg y₀ 1-tapAvg y₁ 1)/(tapAvg y₀ 0-tapAvg y₁ 0)-rR| ≤ ε ∧
         |tapAvg y₁ 0-wB| ≤ ε ∧ |tapAvg y₁ 1/tapAvg y₁ 0-rB| ≤ ε)} ≤ β := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hlog : 0 < Real.log (8/β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hM : 0 < max Wbar 1 := lt_max_of_lt_right one_pos
  have hm0 : 0 < min wmin 1 := lt_min hwmin one_pos
  have hratio : wmin ≤ max Wbar 1*min wmin 1 := by
    rcases le_total wmin 1 with h | h
    · rw [min_eq_left h]; exact le_mul_of_one_le_left hwmin.le (le_max_right _ _)
    · rw [min_eq_right h, mul_one]; exact le_max_of_le_left (by linarith)
  have hc : 128*v*Real.log (8/β)/(ε^2*(min wmin 1)^2) ≤ 128*(max Wbar 1)^2*v*Real.log (8/β)/(ε^2*wmin^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : wmin^2 ≤ (max Wbar 1)^2*(min wmin 1)^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hwmin.le hratio 2
    calc 128*v*Real.log (8/β)*(ε^2*wmin^2) = 128*v*Real.log (8/β)*ε^2*wmin^2 := by ring
      _ ≤ 128*v*Real.log (8/β)*ε^2*((max Wbar 1)^2*(min wmin 1)^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hpos : 0 < 128*v*Real.log (8/β)/(ε^2*(min wmin 1)^2) := by positivity
  have hN₀ : 0 < N₀ := by exact_mod_cast hpos.trans_le (hc.trans hcount₀)
  have hN₁ : 0 < N₁ := by exact_mod_cast hpos.trans_le (hc.trans hcount₁)
  exact thm_7_5_iii_one_atom wR rR wB rB (min wmin 1) ε β P ξ₀ ξ₁ v hv hm0 (min_le_right _ _)
    ((min_le_left _ _).trans hwR) ((min_le_left _ _).trans hwB) hrR hrB hε hε1 hβ hN₀ hN₁ (hc.trans hcount₀)
    (hc.trans hcount₁) hind₀ hsub₀ hind₁ hsub₁

end Paper1Revision86
