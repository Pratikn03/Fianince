import Mathlib
import Proofs.Formal.V77_CostSeparation

/-!
# Main Theorem `n:separation` (Supervisory separation), the targeted-halt side, as one sample-size theorem

`halt_sample_size`: for every `K ≥ 2`, center, total weight and price impact there are two `K`-group rules, a budget gap
`g > 0`, a constant `γ > 0` and a spacing `Δ₀ > 0`, such that for every `Δ < Δ₀` the two economies are stable, a halt of
the largest group leaves post-halt budgets at least `g` apart, and for **every** ceiling strictly between them a decision
rule that says whether the halt meets the ceiling and errs with probability at most `1/4` in each economy needs
`N ≥ γ σ² Δ^{-(4K-2)}` reset records, or a stationary passive record of length `T ≥ γ Δ^{-(4K-2)}`.

The pair (Supplement, "The targeted halt for every `K`"): the `K`-point Gauss rule and a rule whose nodes are the zeros
of a small perturbation of the Gauss node polynomial. `exists_max_ne` proves that some such rule has a different largest
weight. The proof follows the Supplement: the weight at a node is `1/Λ(node)`, where `Λ` is the diagonal of the
reproducing kernel (`weight_eq`); the level sets of `Λ` are finite; two members of the family have no common node
(`no_common_root`). The Supplement perturbs `p_K` by `-c p_{K-1}`; here the perturbation is `c (r - g)`, with `g` and `r`
the monic Gauss and Radau node polynomials. `r - g` has degree at most `K - 1` and is orthogonal to degree `≤ K - 2`,
so it is a multiple of `p_{K-1}` and the family is the same.

Reading of "the largest group": `IsLargest` accepts a group of largest weight and also a group of largest contribution
`w/(1 - r)` to the budget. The theorem holds for either reading and for every choice among ties.

Differences from print. Existence of the pair is what the printed theorem asserts; it is not proved here that the
Gauss/Gauss–Radau pair of `n:cost` itself has different largest weights for every `K` (for `K = 2` the weights are
`1/2` and `3/4`). The statement is for `Δ < Δ₀`. The uniform-cut half is `V77Passive.uniform_cut_decision`
(`V77_PassiveUpper.lean`).
-/

namespace V77Halt

open Finset Polynomial MeasureTheory V77Price V77Target V77Cost V77GaussRadau
open scoped NNReal

/-! ### Node polynomials and the reproducing kernel -/

/-- Monic polynomial with zeros at the nodes. -/
noncomputable def nodal {K : ℕ} (s : Fin K → ℝ) : ℝ[X] := ∏ i, (X - C (s i))

lemma nodal_monic {K : ℕ} (s : Fin K → ℝ) : (nodal s).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma nodal_natDegree {K : ℕ} (s : Fin K → ℝ) : (nodal s).natDegree = K := by
  unfold nodal; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp

lemma nodal_degree {K : ℕ} (s : Fin K → ℝ) : (nodal s).degree = K := by
  rw [degree_eq_natDegree (nodal_monic s).ne_zero, nodal_natDegree]

lemma nodal_eval {K : ℕ} (s : Fin K → ℝ) (i : Fin K) : (nodal s).eval (s i) = 0 := by
  unfold nodal; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)

lemma nodal_root {K : ℕ} {s : Fin K → ℝ} {x : ℝ} (h : (nodal s).eval x = 0) : ∃ i, x = s i := by
  unfold nodal at h; rw [eval_prod, prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

lemma sub_degree_lt {K : ℕ} (s t : Fin K → ℝ) : (nodal s - nodal t).degree < K := by
  have := degree_sub_lt_left (p := nodal s) (q := nodal t) (by rw [nodal_degree, nodal_degree]) (nodal_monic s).ne_zero
    (by rw [(nodal_monic s).leadingCoeff, (nodal_monic t).leadingCoeff])
  rwa [nodal_degree] at this

/-- Exactness of a rule through degree `n`, for the uniform probability on `[-1, 1]`. -/
def Exact {K : ℕ} (w s : Fin K → ℝ) (n : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ n → ∑ i, w i * p.eval (s i) = polyDefInt p / 2

lemma Exact.orth {K : ℕ} {w s : Fin K → ℝ} {n : ℕ} (h : Exact w s n) {q : ℝ[X]} (hq : q.natDegree + K ≤ n) :
    polyDefInt (q * nodal s) = 0 := by
  have := h (q * nodal s) (natDegree_mul_le.trans (by rwa [nodal_natDegree]))
  simp only [eval_mul, nodal_eval, mul_zero, sum_const_zero] at this
  linarith

/-- Diagonal of the reproducing kernel, written with the Gauss rule. -/
noncomputable def Lam {K : ℕ} (w s : Fin K → ℝ) : ℝ[X] := ∑ k, C (w k)⁻¹ * lagrangeBasis s k ^ 2

/-- **The weight at a node is `1/Λ(node)`**, for every rule that is exact through degree `2K - 2`. -/
lemma weight_eq {K : ℕ} (hK : 1 ≤ K) {wG sG w s : Fin K → ℝ} (hG : Exact wG sG (2 * K - 2)) (iG : Function.Injective sG)
    (pG : ∀ i, 0 < wG i) (h : Exact w s (2 * K - 2)) (hs : Function.Injective s) (i : Fin K) :
    w i * (Lam wG sG).eval (s i) = 1 := by
  set p := lagrangeBasis s i
  have hp : p.natDegree ≤ K - 1 := lagrangeBasis_natDegree_le hK s i
  let Q : ℝ[X] := ∑ k, C ((wG k)⁻¹ * (lagrangeBasis sG k).eval (s i)) * lagrangeBasis sG k
  have hQ : Q.natDegree ≤ K - 1 := natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le hK sG k)
  have hdeg : (p * Q).natDegree ≤ 2 * K - 2 := natDegree_mul_le.trans (by omega)
  have e1 : ∑ j, w j * (p * Q).eval (s j) = w i * Q.eval (s i) := by
    rw [sum_eq_single i (fun j _ hj => by rw [eval_mul, lagrangeBasis_eval_other s i j hj]; ring) (by simp),
      eval_mul, lagrangeBasis_eval_same s hs, one_mul]
  have hQG : ∀ j, Q.eval (sG j) = (wG j)⁻¹ * (lagrangeBasis sG j).eval (s i) := fun j => by
    simp only [Q, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single j (fun k _ hk => by rw [lagrangeBasis_eval_other sG k j hk.symm, mul_zero]) (by simp),
      lagrangeBasis_eval_same sG iG, mul_one]
  have e2 : ∑ j, wG j * (p * Q).eval (sG j) = 1 := by
    have h1 : p.eval (s i) = 1 := lagrangeBasis_eval_same s hs i
    rw [lagrange_interp_eq hK sG iG p (by omega), eval_finsetSum] at h1
    rw [← h1]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, hQG, eval_mul, eval_C]
    have := (pG j).ne'
    field_simp
  have e3 : Q.eval (s i) = (Lam wG sG).eval (s i) := by
    simp only [Q, Lam, eval_finsetSum, eval_mul, eval_C, eval_pow]
    exact sum_congr rfl fun k _ => by ring
  rw [← e3, ← e1, h _ hdeg, ← hG _ hdeg, e2]

/-- `Λ` has degree `2K - 2 > 0`, so its level sets are finite. -/
lemma Lam_level_finite {K : ℕ} (hK : 2 ≤ K) {w s : Fin K → ℝ} (hs : Function.Injective s) (hw : ∀ i, 0 < w i) (v : ℝ) :
    {x : ℝ | (Lam w s).eval x = v}.Finite := by
  have hcoef : ∀ k, 0 < (C (w k)⁻¹ * lagrangeBasis s k ^ 2).coeff (2 * (K - 1)) := fun k => by
    set A := ∏ j ∈ univ.erase k, (s k - s j)⁻¹
    set P : ℝ[X] := ∏ j ∈ univ.erase k, (X - C (s j))
    have hA : A ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
      inv_ne_zero (sub_ne_zero.2 fun h => (mem_erase.1 hj).1 (hs h.symm))
    have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hPd : P.natDegree = K - 1 := by
      simp only [P]; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
    have e : lagrangeBasis s k = C A * P := by
      unfold lagrangeBasis; rw [prod_mul_distrib, ← map_prod]
    have hc : (P ^ 2).coeff (2 * (K - 1)) = 1 := by
      have := (hP.pow 2).coeff_natDegree
      rwa [hP.natDegree_pow, hPd] at this
    rw [e, mul_pow, ← C_pow, coeff_C_mul, coeff_C_mul, hc, mul_one]
    exact mul_pos (inv_pos.2 (hw k)) (by positivity)
  have hne : Lam w s - C v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (2 * (K - 1))) h0
    simp only [coeff_sub, coeff_zero, coeff_C, show 2 * (K - 1) ≠ 0 by omega, ite_false, sub_zero, Lam,
      finsetSum_coeff] at h1
    have : 0 < ∑ k, (C (w k)⁻¹ * lagrangeBasis s k ^ 2).coeff (2 * (K - 1)) :=
      sum_pos (fun k _ => hcoef k) ⟨⟨0, by omega⟩, mem_univ _⟩
    linarith
  refine (Lam w s - C v).roots.toFinset.finite_toSet.subset fun x hx => ?_
  have hx' : (Lam w s).eval x = v := hx
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hx', sub_self]

/-! ### The family of rules -/

/-- The Gauss and Radau node polynomials have no common zero. -/
lemma no_common_root {K : ℕ} (hK : 2 ≤ K) {wG sG wR sR : Fin K → ℝ} (hG : Exact wG sG (2 * K - 1))
    (mG : ∀ i, sG i ∈ Set.Ioo (-1 : ℝ) 1) (hR : Exact wR sR (2 * K - 2)) (lR : ∃ i, sR i = -1) {x : ℝ}
    (h1 : (nodal sG).eval x = 0) (h2 : (nodal sR).eval x = 0) : False := by
  obtain ⟨i, rfl⟩ := nodal_root h1
  obtain ⟨j, hj⟩ := nodal_root h2
  set g := nodal sG with hg
  set r := nodal sR with hr
  let g' : ℝ[X] := ∏ k ∈ univ.erase i, (X - C (sG k))
  let r' : ℝ[X] := ∏ k ∈ univ.erase j, (X - C (sR k))
  have eg : g = (X - C (sG i)) * g' := (mul_prod_erase univ (fun k => X - C (sG k)) (mem_univ i)).symm
  have er : r = (X - C (sG i)) * r' := by
    rw [hj]; exact (mul_prod_erase univ (fun k => X - C (sR k)) (mem_univ j)).symm
  have mg' : g'.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have dg' : g'.natDegree = K - 1 := by
    simp only [g']; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have dr' : r'.natDegree = K - 1 := by
    simp only [r']; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have o1 : polyDefInt (g' * r) = 0 := by
    have : g' * r = r' * g := by rw [eg, er]; ring
    rw [this]; exact hG.orth (by omega)
  set e := g - r with he
  have de : e.natDegree ≤ K - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => coeff_eq_zero_of_degree_lt ?_
    exact (sub_degree_lt sG sR).trans_le (by exact_mod_cast (by omega : K ≤ n))
  have o2 : polyDefInt (e * g) = 0 := hG.orth (by omega)
  have o3 : polyDefInt (e * r) = 0 := by
    let q := e - C (e.coeff (K - 1)) * g'
    have dq : q.natDegree ≤ K - 1 - 1 := by
      refine natDegree_le_pred ?_ ?_
      · exact (natDegree_sub_le _ _).trans (max_le de ((natDegree_C_mul_le _ _).trans dg'.le))
      · have : g'.coeff (K - 1) = 1 := by rw [← dg']; exact mg'.coeff_natDegree
        simp only [q, coeff_sub, coeff_C_mul, this, mul_one, sub_self]
    have o4 : polyDefInt (q * r) = 0 := hR.orth (by omega)
    have : e * r = q * r + C (e.coeff (K - 1)) * (g' * r) := by simp only [q]; ring
    rw [this, polyDefInt_add, polyDefInt_C_mul, o4, o1]; ring
  have o5 : polyDefInt (e ^ 2) = 0 := by
    have : e ^ 2 = e * g - e * r := by rw [he]; ring
    rw [this, polyDefInt_sub, o2, o3, sub_zero]
  have e0 : e = 0 := by
    by_contra hne; exact (polyDefInt_sq_pos e hne).ne' o5
  obtain ⟨k, hk⟩ := lR
  have : g.eval (-1) = 0 := by rw [sub_eq_zero.1 e0, ← hk]; exact nodal_eval sR k
  obtain ⟨l, hl⟩ := nodal_root this
  exact (mG l).1.ne hl

lemma exists_root {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b) (h : p.eval a * p.eval b < 0) :
    ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc' hab hc ⟨h2.le, h1.le⟩
  · exact intermediate_value_Icc hab hc ⟨h1.le, h2.le⟩

/-- Zeros of a small perturbation of a node polynomial with simple zeros in `(-1, 1)`. -/
lemma perturbed_nodes {K : ℕ} {s t : Fin K → ℝ} (hs : Function.Injective s) (hm : ∀ i, s i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ c₀ > 0, ∀ c ∈ Set.Ioo (0 : ℝ) c₀, ∃ u : Fin K → ℝ, Function.Injective u ∧ (∀ i, |u i| ≤ 1) ∧
      nodal u = nodal s + C c * (nodal t - nodal s) := by
  have hδ : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (∀ i j, i ≠ j → 2 * δ < |s i - s j|) ∧
      (∀ i, δ < 1 - s i) ∧ ∀ i, δ < 1 + s i := by
    have lt : ∀ b : ℝ, 0 < b → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < b := fun b hb =>
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · filter_upwards [lt (|s i - s j| / 2) (half_pos (abs_pos.2 (sub_ne_zero.2 fun h => hij (hs h))))] with δ h _
        linarith
    · exact Filter.eventually_all.2 fun i => lt _ (by linarith [(hm i).2])
    · exact Filter.eventually_all.2 fun i => lt _ (by linarith [(hm i).1])
  obtain ⟨δ, ⟨h1, h2, h3⟩, hδ0⟩ := (hδ.and self_mem_nhdsWithin).exists
  replace hδ0 : 0 < δ := hδ0
  let ω : ℝ → ℝ[X] := fun c => nodal s + C c * (nodal t - nodal s)
  have hsign : ∀ i, (ω 0).eval (s i - δ) * (ω 0).eval (s i + δ) < 0 := fun i => by
    simp only [ω, C_0, zero_mul, add_zero]
    unfold nodal
    rw [eval_prod, eval_prod, ← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ i)]
    refine mul_neg_of_neg_of_pos ?_ (prod_pos fun j hj => ?_)
    · simp only [eval_sub, eval_X, eval_C]; nlinarith
    · simp only [eval_sub, eval_X, eval_C]
      have h4 := h1 i j (mem_erase.1 hj).1.symm
      have h5 : δ ^ 2 < (s i - s j) ^ 2 := by rw [← sq_abs (s i - s j)]; nlinarith
      nlinarith
  have hev : ∀ᶠ c in nhds (0 : ℝ), ∀ i, (ω c).eval (s i - δ) * (ω c).eval (s i + δ) < 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hcont : Continuous fun c => (ω c).eval (s i - δ) * (ω c).eval (s i + δ) := by
      simp only [ω, eval_add, eval_mul, eval_C]; fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (hsign i))
  obtain ⟨c₀, hc₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  have hc' := hball (y := c) (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2)
  choose u hu hu0 using fun i => exists_root (by linarith) (hc' i)
  have uinj : Function.Injective u := fun i j hij => by
    by_contra hne
    have h4 := h1 i j hne
    have h5 := hu i
    have h6 := hu j
    rw [hij] at h5
    have : |s i - s j| ≤ 2 * δ := abs_le.2 ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩
    linarith
  refine ⟨u, uinj, fun i => abs_le.2 ⟨by linarith [(hu i).1, h3 i], by linarith [(hu i).2, h2 i]⟩, ?_⟩
  refine eq_of_degree_sub_lt_of_eval_index_eq univ uinj.injOn ?_ fun i _ => by rw [nodal_eval]; exact (hu0 i).symm
  rw [card_univ, Fintype.card_fin, show nodal u - (nodal s + C c * (nodal t - nodal s)) =
    (nodal u - nodal s) - C c * (nodal t - nodal s) by ring]
  refine (degree_sub_le _ _).trans_lt (max_lt (sub_degree_lt u s) ?_)
  rw [degree_C_mul hc.1.ne']; exact sub_degree_lt t s

/-- **Some rule of the family has a different largest weight.** -/
theorem exists_max_ne {K : ℕ} (hK : 2 ≤ K) : ∃ w s w' s' : Fin K → ℝ, IsGauss K w s ∧ Matched K w s w' s' ∧
    ∃ i j, (∀ k, w k ≤ w i) ∧ (∀ k, w' k ≤ w' j) ∧ w i ≠ w' j := by
  obtain ⟨wG, sG, wR, sR, hG, hR, hm, -⟩ := gauss_radau_pair hK
  have exG : Exact wG sG (2 * K - 1) := fun p hp => by rw [hG.exact p hp, polyDefInt_eq_integral]
  have exG' : Exact wG sG (2 * K - 2) := fun p hp => exG p (by omega)
  have exR : Exact wR sR (2 * K - 2) := fun p hp => by rw [hR.exact p hp, polyDefInt_eq_integral]
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max wG
  obtain ⟨c₀, hc₀, hfam⟩ := perturbed_nodes (t := sR) hm.inj hG.mem
  choose! u uinj uabs unod using hfam
  let ω : ℝ → Fin K → ℝ := fun c k => polyDefInt (lagrangeBasis (u c) k) / 2
  have hrule : ∀ c ∈ Set.Ioo (0 : ℝ) c₀, Exact (ω c) (u c) (2 * K - 2) ∧ Matched K wG sG (ω c) (u c) := fun c hc => by
    have horth : ∀ q : ℝ[X], q.natDegree ≤ K - 2 → polyDefInt (q * ∏ k, (X - C (u c k))) = 0 := fun q hq => by
      change polyDefInt (q * nodal (u c)) = 0
      rw [unod c hc, show q * (nodal sG + C c * (nodal sR - nodal sG)) =
        q * nodal sG + C c * (q * nodal sR - q * nodal sG) by ring, polyDefInt_add, polyDefInt_C_mul, polyDefInt_sub,
        exG'.orth (by omega), exR.orth (by omega)]
      ring
    obtain ⟨q1, q2, q3⟩ := p1_quasi_orthog_quadrature_exact hK (K - 2) (u c) (uinj c hc) horth
    have ex : Exact (ω c) (u c) (2 * K - 2) := fun p hp => q1 p (by omega)
    refine ⟨ex, hm.rule, ⟨uabs c hc, q3 le_rfl, q2⟩, hm.inj, uinj c hc, hm.mean, fun j hj => ?_⟩
    have dj : (X ^ j : ℝ[X]).natDegree ≤ 2 * K - 2 := by rw [natDegree_X_pow]; omega
    have a1 := exG' _ dj
    have a2 := ex _ dj
    simp only [eval_pow, eval_X] at a1 a2
    rw [a1, a2]
  by_contra hcon
  have hall : ∀ c ∈ Set.Ioo (0 : ℝ) c₀, ∃ j, ω c j = wG i := fun c hc => by
    obtain ⟨j, hj⟩ := Finite.exists_max (ω c)
    refine ⟨j, ?_⟩
    by_contra hne
    exact hcon ⟨wG, sG, ω c, u c, hG, (hrule c hc).2, i, j, hi, hj, fun h => hne h.symm⟩
  choose! j hj using hall
  have hmaps : Set.MapsTo (fun c => u c (j c)) (Set.Ioo (0 : ℝ) c₀) {x | (Lam wG sG).eval x = (wG i)⁻¹} := fun c hc => by
    have := weight_eq (by omega) exG' hm.inj hG.pos (hrule c hc).1 (uinj c hc) (j c)
    rw [hj c hc] at this
    exact eq_inv_of_mul_eq_one_right this
  obtain ⟨c, hc, d, hd, hcd, heq⟩ := (Set.Ioo_infinite hc₀).exists_ne_map_eq_of_mapsTo hmaps
    (Lam_level_finite hK hm.inj hG.pos _)
  have z1 : (nodal (u c)).eval (u c (j c)) = 0 := nodal_eval _ _
  have z2 : (nodal (u d)).eval (u c (j c)) = 0 := by
    have : u c (j c) = u d (j d) := heq
    rw [this]; exact nodal_eval _ _
  rw [unod c hc] at z1
  rw [unod d hd] at z2
  simp only [eval_add, eval_mul, eval_C, eval_sub] at z1 z2
  set x := u c (j c)
  have z3 : (c - d) * ((nodal sR).eval x - (nodal sG).eval x) = 0 := by linarith
  have z4 := (mul_eq_zero.1 z3).resolve_left (sub_ne_zero.2 hcd)
  rw [z4, mul_zero, add_zero] at z1
  exact no_common_root hK exG hG.mem exR hR.left z1 (by linarith)

/-! ### Post-halt budgets -/

/-- `r` is the memory of a largest group: largest weight, or largest contribution `w/(1 - r)` to the budget. -/
def IsLargest (M : ℝ →₀ ℝ) (r : ℝ) : Prop :=
  r ∈ M.support ∧ ((∀ ρ ∈ M.support, M ρ ≤ M r) ∨ ∀ ρ ∈ M.support, M ρ / (1 - ρ) ≤ M r / (1 - r))

/-- Budget after the group with memory `r` is halted. -/
noncomputable def haltBudget (a κ : ℝ) (M : ℝ →₀ ℝ) (r : ℝ) : ℝ := budget a κ (M.erase r)

lemma haltBudget_eq (a κ : ℝ) {M : ℝ →₀ ℝ} {r : ℝ} (hr : r ∈ M.support) :
    haltBudget a κ M r = budget a κ M - κ * (M r / (1 - r)) := by
  unfold haltBudget budget
  have := Finsupp.add_sum_erase M r (fun r w => w / (1 - r)) hr
  rw [← this]; ring

/-- The post-halt budget is within `4κWΔ/u²` of `a + κW(1 - m)/u`, `u = 1 - r_c`, `m` the largest weight. -/
lemma haltBudget_near {K : ℕ} {w s : Fin K → ℝ} (h : IsRule w s) (hs : Function.Injective s) {i₀ : Fin K}
    (hi₀ : ∀ k, w k ≤ w i₀) {a κ W c Δ : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hΔ : 0 < Δ) (hc : c < 1)
    (hΔu : Δ ≤ (1 - c) / 2) {r : ℝ} (hr : IsLargest (pop W c Δ w s) r) :
    |haltBudget a κ (pop W c Δ w s) r - (a + κ * W * ((1 - w i₀) / (1 - c)))| ≤ κ * W * (4 * Δ / (1 - c) ^ 2) := by
  obtain ⟨hr1, hr2⟩ := hr
  rw [haltBudget_eq a κ hr1]
  rw [pop_support hW h hs hΔ.ne', mem_image] at hr1
  obtain ⟨i, -, rfl⟩ := hr1
  have mem : ∀ k, c + Δ * s k ∈ (pop W c Δ w s).support := fun k => by
    rw [pop_support hW h hs hΔ.ne']; exact mem_image_of_mem _ (mem_univ k)
  have ap := fun k => pop_apply_self (W := W) (c := c) (w := w) hs hΔ.ne' k
  set u := 1 - c with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hn := h.node
  have hd : ∀ k, u / 2 ≤ 1 - (c + Δ * s k) := fun k => by
    obtain ⟨l, r⟩ := abs_le.1 (hn k); rw [hu] at hΔu ⊢; nlinarith
  have hd0 : ∀ k, 0 < 1 - (c + Δ * s k) := fun k => (half_pos hu0).trans_le (hd k)
  have hw1 : ∀ k, w k ≤ 1 := fun k => by
    rw [← h.mass]; exact single_le_sum (fun j _ => (h.pos j).le) (mem_univ k)
  -- each reciprocal
  have hinv : ∀ k, |1 / (1 - (c + Δ * s k)) - 1 / u| ≤ 2 * Δ / u ^ 2 := fun k => by
    have e : 1 / (1 - (c + Δ * s k)) - 1 / u = Δ * s k / ((1 - (c + Δ * s k)) * u) := by
      rw [div_sub_div _ _ (hd0 k).ne' hu0.ne']; congr 1; rw [hu]; ring
    rw [e, abs_div, abs_of_pos (mul_pos (hd0 k) hu0), abs_mul, abs_of_pos hΔ, div_le_div_iff₀ (mul_pos (hd0 k) hu0)
      (by positivity)]
    have := hn k
    have h1 : Δ * |s k| * u ^ 2 ≤ Δ * 1 * u ^ 2 := by gcongr
    have h2 : 2 * Δ * (u / 2 * u) ≤ 2 * Δ * ((1 - (c + Δ * s k)) * u) := by gcongr; exact hd k
    linarith
  -- the halted weight is close to the largest weight
  have hwi : w i₀ - w i ≤ 2 * Δ / u := by
    rcases hr2 with h1 | h1
    · have := h1 _ (mem i₀)
      rw [ap, ap] at this
      have := le_of_mul_le_mul_left this hW
      have : 0 ≤ 2 * Δ / u := by positivity
      linarith
    · have := h1 _ (mem i₀)
      rw [ap, ap, div_le_div_iff₀ (hd0 i₀) (hd0 i)] at this
      have h3 : w i₀ * (1 - (c + Δ * s i)) ≤ w i * (1 - (c + Δ * s i₀)) := by
        have : W * (w i₀ * (1 - (c + Δ * s i))) ≤ W * (w i * (1 - (c + Δ * s i₀))) := by linarith
        exact le_of_mul_le_mul_left this hW
      obtain ⟨l1, r1⟩ := abs_le.1 (hn i)
      obtain ⟨l2, r2⟩ := abs_le.1 (hn i₀)
      have p1 := h.pos i
      have p2 := h.pos i₀
      rw [le_div_iff₀ hu0]
      have h4 : w i₀ * (u - Δ) ≤ w i₀ * (1 - (c + Δ * s i)) :=
        mul_le_mul_of_nonneg_left (by rw [hu]; nlinarith) p2.le
      have h5 : w i * (1 - (c + Δ * s i₀)) ≤ w i * (u + Δ) := mul_le_mul_of_nonneg_left (by rw [hu]; nlinarith) p1.le
      nlinarith [hw1 i, hw1 i₀]
  -- assemble
  rw [budget_pop, ap]
  set S := ∑ k, w k / (1 - (c + Δ * s k))
  have hS : S = w i / (1 - (c + Δ * s i)) + ∑ k ∈ univ.erase i, w k / (1 - (c + Δ * s k)) :=
    (add_sum_erase univ _ (mem_univ i)).symm
  have hmass : ∑ k ∈ univ.erase i, w k = 1 - w i := by
    rw [← h.mass, ← add_sum_erase univ _ (mem_univ i)]; ring
  have hrest : |∑ k ∈ univ.erase i, w k / (1 - (c + Δ * s k)) - (1 - w i) / u| ≤ 2 * Δ / u ^ 2 := by
    rw [← hmass, sum_div, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ univ.erase i, w k * (2 * Δ / u ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [show w k / (1 - (c + Δ * s k)) - w k / u = w k * (1 / (1 - (c + Δ * s k)) - 1 / u) by ring, abs_mul,
            abs_of_pos (h.pos k)]
          exact mul_le_mul_of_nonneg_left (hinv k) (h.pos k).le
      _ ≤ 1 * (2 * Δ / u ^ 2) := by
          rw [← sum_mul, hmass]
          exact mul_le_mul_of_nonneg_right (by linarith [h.pos i]) (by positivity)
      _ = _ := one_mul _
  have e : a + κ * W * S - κ * (W * w i / (1 - (c + Δ * s i))) - (a + κ * W * ((1 - w i₀) / u)) =
      κ * W * ((∑ k ∈ univ.erase i, w k / (1 - (c + Δ * s k)) - (1 - w i) / u) + (w i₀ - w i) / u) := by
    rw [hS]; ring
  rw [e, abs_mul, abs_of_pos (mul_pos hκ hW)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (mul_pos hκ hW).le
  have h6 : |(w i₀ - w i) / u| ≤ 2 * Δ / u ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (by linarith [hi₀ i]) hu0.le), div_le_iff₀ hu0]
    calc _ ≤ _ := hwi
      _ = _ := by field_simp
  calc _ ≤ 2 * Δ / u ^ 2 + 2 * Δ / u ^ 2 := add_le_add hrest h6
    _ = _ := by ring

/-! ### The theorem -/

lemma matched_symm {K : ℕ} (hK : 2 ≤ K) {w s w' s' : Fin K → ℝ} (h : Matched K w s w' s') : Matched K w' s' w s :=
  ⟨h.rule', h.rule, h.inj', h.inj, h.mean' hK, fun j hj => (h.mom j hj).symm⟩

/-- **Main Theorem `n:separation`, targeted halt.** For every `K ≥ 2` there is a matched pair of `K`-point rules (one of
them the Gauss rule) such that, for every center, total weight and price impact with `a + κW/(1 - r_c) < 1`, there are
`Δ₀, g, γ > 0` with the following for every spacing `Δ < Δ₀`. Both economies are stable `K`-group populations. Halting a
largest group of `M₁` leaves a budget at least `g` above the one left by halting a largest group of `M₂`. For every
ceiling `s̄` strictly between the two post-halt budgets, let the event `E` be "the rule declares that the halt meets
`s̄`". If the rule errs with probability at most `1/4` in `M₁` (where the ceiling is breached) and in `M₂` (where it is
met), it uses at least `γ σ² Δ^{-(4K-2)}` reset records, or a stationary passive record of length at least
`γ Δ^{-(4K-2)}`. -/
theorem halt_sample_size {K : ℕ} (hK : 2 ≤ K) :
    ∃ w s w' s' : Fin K → ℝ, Matched K w s w' s' ∧ (IsGauss K w s ∨ IsGauss K w' s') ∧
      ∀ c W a κ : ℝ, 0 < c → c < 1 → 0 < W → 0 ≤ a → 0 < κ → a + κ * W / (1 - c) < 1 →
      ∃ Δ₀ > 0, ∃ g > 0, ∃ γ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ →
      let M₁ := pop W c Δ w s
      let M₂ := pop W c Δ w' s'
      Admissible a κ M₁ ∧ Admissible a κ M₂ ∧ M₁.support.card = K ∧ M₂.support.card = K ∧
      (∃ r, IsLargest M₁ r) ∧ (∃ r, IsLargest M₂ r) ∧
      ∀ r₁ r₂, IsLargest M₁ r₁ → IsLargest M₂ r₂ →
        haltBudget a κ M₂ r₂ + g ≤ haltBudget a κ M₁ r₁ ∧
        ∀ sbar, haltBudget a κ M₂ r₂ < sbar → sbar < haltBudget a κ M₁ r₁ → sbar < 1 ∧
          (∀ (σ : ℝ), 0 < σ → ∀ (N L : ℕ) (E : Set (Fin N × Fin L → ℝ)), MeasurableSet E →
            (resetLaw N L (resp (coef a κ M₁)) σ).real E ≤ 1 / 4 →
            (resetLaw N L (resp (coef a κ M₂)) σ).real Eᶜ ≤ 1 / 4 → γ * σ ^ 2 / Δ ^ (4 * K - 2) ≤ N) ∧
          (∀ (v : ℝ≥0), v ≠ 0 → ∀ (T : ℕ) (E : Set (Fin T → ℝ)), MeasurableSet E →
            (passiveLaw (coef a κ M₁) v T).real E ≤ 1 / 4 →
            (passiveLaw (coef a κ M₂) v T).real Eᶜ ≤ 1 / 4 → γ / Δ ^ (4 * K - 2) ≤ T) := by
  have hpair : ∃ w s w' s' : Fin K → ℝ, Matched K w s w' s' ∧ (IsGauss K w s ∨ IsGauss K w' s') ∧
      ∃ i j, (∀ k, w k ≤ w i) ∧ (∀ k, w' k ≤ w' j) ∧ w i < w' j := by
    obtain ⟨w, s, w', s', hG, hm, i, j, hi, hj, hne⟩ := exists_max_ne hK
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨w, s, w', s', hm, Or.inl hG, i, j, hi, hj, h⟩
    · exact ⟨w', s', w, s, matched_symm hK hm, Or.inr hG, j, i, hj, hi, h⟩
  obtain ⟨w, s, w', s', hm, hG, i, j, hi, hj, hlt⟩ := hpair
  refine ⟨w, s, w', s', hm, hG, fun c W a κ hc hc1 hW ha hκ hs0 => ?_⟩
  obtain ⟨C, -, γ, hγ, H⟩ := matched_sample_size (c := c) hK hm hW ha hκ
  set u := 1 - c with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hκW : 0 < κ * W := mul_pos hκ hW
  have ha1 : 0 < 1 - a := by have : 0 < κ * W / u := by positivity
                             linarith
  have hq : 0 < u - κ * W / (1 - a) := by
    have : κ * W / u < 1 - a := by linarith
    rw [div_lt_iff₀ hu0] at this
    rw [sub_pos, div_lt_iff₀ ha1]; linarith
  set m := w' j - w i with hmdef
  have hm0 : 0 < m := by rw [hmdef]; linarith
  refine ⟨min (min c (u / 2)) (min (u - κ * W / (1 - a)) (u * m / 16)), by positivity, κ * W * (m / (2 * u)),
    by positivity, γ, hγ, fun Δ hΔ hΔ0 => ?_⟩
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ : (Δ < c ∧ Δ < u / 2) ∧ Δ < u - κ * W / (1 - a) ∧ Δ < u * m / 16 := by
    simpa only [lt_min_iff] using hΔ0
  have h1 : c + Δ < 1 := by rw [hu] at d2; linarith
  have hS : a + κ * W / (1 - c - Δ) < 1 := by
    have h2 : κ * W / (1 - a) < u - Δ := by linarith
    rw [div_lt_iff₀ ha1] at h2
    have : κ * W / (u - Δ) < 1 - a := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨A1, A2, -, -, hr, hp⟩ := H Δ hΔ d1 h1 hS
  have exL : ∀ {w s : Fin K → ℝ}, IsRule w s → Function.Injective s → ∀ i, (∀ k, w k ≤ w i) →
      IsLargest (pop W c Δ w s) (c + Δ * s i) := fun {w s} h hs i hi => by
    refine ⟨by rw [pop_support hW h hs hΔ.ne']; exact mem_image_of_mem _ (mem_univ i), Or.inl fun ρ hρ => ?_⟩
    rw [pop_support hW h hs hΔ.ne', mem_image] at hρ
    obtain ⟨k, -, rfl⟩ := hρ
    rw [pop_apply_self hs hΔ.ne', pop_apply_self hs hΔ.ne']
    exact mul_le_mul_of_nonneg_left (hi k) hW.le
  refine ⟨A1, A2, pop_card hW hm.rule hm.inj hΔ.ne', pop_card hW hm.rule' hm.inj' hΔ.ne',
    ⟨_, exL hm.rule hm.inj i hi⟩, ⟨_, exL hm.rule' hm.inj' j hj⟩, fun r₁ r₂ L1 L2 => ⟨?_, fun sbar _ b2 => ⟨?_, hr, hp⟩⟩⟩
  · have n1 := (abs_le.1 (haltBudget_near (a := a) hm.rule hm.inj hi hκ hW hΔ hc1 d2.le L1)).1
    have n2 := (abs_le.1 (haltBudget_near (a := a) hm.rule' hm.inj' hj hκ hW hΔ hc1 d2.le L2)).2
    have h4 : 4 * Δ / u ^ 2 ≤ m / (4 * u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h5 : κ * W * (4 * Δ / u ^ 2) ≤ κ * W * (m / (4 * u)) := mul_le_mul_of_nonneg_left h4 hκW.le
    have h6 : κ * W * ((1 - w i) / u) - κ * W * ((1 - w' j) / u) =
        κ * W * (m / (2 * u)) + κ * W * (m / (4 * u)) + κ * W * (m / (4 * u)) := by
      rw [hmdef]; field_simp; ring
    linarith
  · have hL := L1.1
    have h7 : 0 ≤ κ * (pop W c Δ w s r₁ / (1 - r₁)) :=
      mul_nonneg hκ.le (div_nonneg (A1.weight _) (by linarith [(A1.rate _ hL).2]))
    rw [haltBudget_eq a κ hL] at b2
    linarith [A1.stable]

end V77Halt
