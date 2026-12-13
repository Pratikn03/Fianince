import CurrentProofs.Paper1EveryKHalt
import PublicationRevision95a9
import PublicationRevision95a13

/-!
# Paper 1, Revision 95a14: Lemma T1.5(ii)-(iii) and Proposition T1.6

`p` is any orthonormal sequence of polynomials of the uniform probability on `[-1, 1]` (degree `j`, either sign), and
`R_c` is the rule whose nodes are the zeros of `p_K - c p_{K-1}`.
-/

open Polynomial Set Filter
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision42 CurrentMM

/-- An admissible rule: `K` distinct nodes in `[-1, 1]` (listed in increasing order) and exactness through degree `2K -
2`. -/
structure Admissible (K : ℕ) (s ω : Fin K → ℝ) : Prop where
  mono : StrictMono s
  node : ∀ i, |s i| ≤ 1
  exact : ExactOn (2*K-2) s ω

section Family

/-- An orthonormal sequence consists of multiples of the Legendre polynomials. -/
theorem orthonormal_leg {p : ℕ → ℝ[X]} (hp : Orthonormal p) (j : ℕ) : ∃ β : ℝ, β ≠ 0 ∧ p j = C β*leg j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hp0 : p j ≠ 0 := fun h => by
      have := hp.orth j j; rw [h, zero_mul, show polyDefInt 0 = 0 by simpa using polyDefInt_C_mul 0 0] at this
      norm_num at this
    set β := (p j).leadingCoeff/legLead j with hβ
    have hl := legLead_pos j
    have hβ0 : β ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp0) hl.ne'
    refine ⟨β, hβ0, sub_eq_zero.mp ?_⟩
    set e := p j-C β*leg j with he
    have hd : e.degree < j := by
      have h1 : (C β*leg j).degree = j := by rw [degree_C_mul hβ0, leg_deg]
      have h2 : (p j).degree = j := by rw [degree_eq_natDegree hp0, hp.degree]
      have := degree_sub_lt_left (h2.trans h1.symm) hp0 (by
        rw [leadingCoeff_mul, leadingCoeff_C, (leg_degree j).2, hβ, div_mul_cancel₀ _ hl.ne'])
      rwa [h2] at this
    -- `e` is a combination of `p i`, `i < j`, all orthogonal to `p j`
    have horth : ∀ q : ℝ[X], q.degree < j → polyDefInt (p j*q) = 0 := by
      have key : ∀ n ≤ j, ∀ q : ℝ[X], q.degree < n → polyDefInt (p j*q) = 0 := by
        intro n
        induction n with
        | zero =>
          intro _ q hq
          have : q = 0 := by
            rw [← degree_eq_bot]; exact Nat.WithBot.lt_zero_iff.mp (by simpa using hq)
          rw [this, mul_zero]; simpa using polyDefInt_C_mul 0 0
        | succ n ihn =>
          intro hn q hq
          obtain ⟨γ, hγ, hpn⟩ := ih n (by omega)
          set δ := q.coeff n/(γ*legLead n) with hδ
          have hγl : γ*legLead n ≠ 0 := mul_ne_zero hγ (legLead_pos n).ne'
          have hq' : (q-C δ*p n).degree < n := by
            rw [degree_lt_iff_coeff_zero]
            intro m hm
            rcases hm.eq_or_lt with rfl | hm
            · have h1 : (leg n).coeff n = legLead n := by rw [← (leg_degree n).2, leadingCoeff, (leg_degree n).1]
              rw [coeff_sub, coeff_C_mul, hpn, coeff_C_mul, h1, hδ, div_mul_cancel₀ _ hγl, sub_self]
            · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := p n) (by rw [hp.degree]; exact hm),
                mul_zero,
                sub_zero]
              exact (degree_lt_iff_coeff_zero _ _).mp hq m (by exact_mod_cast hm)
          have h3 := hp.orth j n
          rw [ite_eq_right (by omega)] at h3
          have e1 : p j*q = p j*(q-C δ*p n)+C δ*(p j*p n) := by ring
          rw [e1, polyDefInt_add, ihn (by omega) _ hq', polyDefInt_C_mul, show polyDefInt (p j*p n)
              = 0 by linarith]; ring
      exact key j le_rfl
    apply orth_self_zero
    have e1 : e*e = p j*e-C β*(leg j*e) := by rw [he]; ring
    rw [e1, polyDefInt_sub, polyDefInt_C_mul, horth e hd, leg_orth j e hd]; ring

/-- Consecutive Legendre polynomials have no common zero. -/
theorem leg_no_common (k : ℕ) (x : ℝ) (h1 : (leg (k+1)).eval x = 0) (h0 : (leg k).eval x = 0) : False := by
  induction k with
  | zero => simp [leg] at h0
  | succ k ih =>
    have h := congrArg (eval x) (leg_rec k)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one, eval_X] at h
    rw [show k+2 = k+1+1 by ring, h1, h0, mul_zero, mul_zero, zero_sub] at h
    have h2 : ((k:ℝ)+1)*(leg k).eval x = 0 := by linarith
    exact ih h0 ((mul_eq_zero.mp h2).resolve_left (by positivity))

/-- A polynomial of degree `K` that alternates in sign at `K + 1` increasing points is a multiple of the node polynomial
of `K` increasing points between them. -/
theorem nodes_of_alternation {K : ℕ} (hK : 1 ≤ K) (q : ℝ[X]) (hq : q.natDegree = K) (u : ℕ → ℝ)
    (hu : ∀ i < K, u i < u (i+1)) (hs : ∀ i < K, q.eval (u i)*q.eval (u (i+1)) < 0) :
    ∃ s : Fin K → ℝ, StrictMono s ∧ (∀ i : Fin K, u i < s i ∧ s i < u (i+1)) ∧ q = C q.leadingCoeff*nodePoly s := by
  have hz (i : Fin K) : ∃ x, u i < x ∧ x < u (i+1) ∧ q.eval x = 0 := by
    have h1 := hs i i.2
    have hc : ContinuousOn (fun x => q.eval x) (Icc (u i) (u (i+1))) := q.continuous.continuousOn
    rcases mul_neg_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (hu i i.2).le hc ⟨hb, ha⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
    · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (hu i i.2).le hc ⟨ha, hb⟩
      exact ⟨x, hx.1, hx.2, hx0⟩
  choose s hs1 hs2 hs3 using hz
  have hle : ∀ i j : ℕ, i ≤ j → j ≤ K → u i ≤ u j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hu j (by omega)).le
  have hmono : StrictMono s := fun i j hij => by
    have : u (i+1) ≤ u j := hle _ _ (by exact_mod_cast hij) j.2.le
    exact (hs2 i).trans_le (this.trans (hs1 j).le)
  refine ⟨s, hmono, fun i => ⟨hs1 i, hs2 i⟩, ?_⟩
  rcases eq_or_ne q 0 with h0 | h0
  · simp [h0]
  have hl := leadingCoeff_ne_zero.mpr h0
  refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (q-C q.leadingCoeff*nodePoly s)
    (Finset.univ.image s) (fun x hx => ?_) ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_mul, (nodePoly_eval s _).mpr ⟨i, rfl⟩, hs3]; ring
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    rcases eq_or_ne (q-C q.leadingCoeff*nodePoly s) 0 with h1 | h1
    · rw [h1, natDegree_zero]; exact hK
    · have hd2 : (C q.leadingCoeff*nodePoly s).degree = K := by
        rw [degree_C_mul hl, degree_eq_natDegree (nodePoly_monic s).ne_zero, nodePoly_natDegree]
      have := degree_sub_lt_left (p := q) (q := C q.leadingCoeff*nodePoly s)
        (by rw [hd2, degree_eq_natDegree h0, hq]) h0
        (by rw [leadingCoeff_mul, leadingCoeff_C, (nodePoly_monic s).leadingCoeff, mul_one])
      rw [degree_eq_natDegree h0, hq] at this
      exact (natDegree_lt_iff_degree_lt h1).mpr this

/-- Points that separate the nodes of a rule with nodes in `(-1, 1)`. -/
theorem separators {K : ℕ} (s : Fin K → ℝ) (hm : StrictMono s) (hin : ∀ i, -1 < s i ∧ s i < 1) :
    ∃ u : ℕ → ℝ, (∀ i ≤ K, |u i| ≤ 1) ∧ ∀ i : Fin K, u i < s i ∧ s i < u (i+1) := by
  let u : ℕ → ℝ := fun i => if h : i < K then (if h0 : i = 0 then -1 else (s ⟨i-1, by omega⟩+s ⟨i, h⟩)/2) else 1
  refine ⟨u, fun i _ => ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [u]
    split_ifs with h h0
    · norm_num
    · have h1 := hin ⟨i-1, by omega⟩
      have h2 := hin ⟨i, h⟩
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · norm_num
  · simp only [u, i.2, ↓reduceDIte]
    split_ifs with h0
    · exact (hin i).1
    · have : s ⟨i-1, by omega⟩ < s i := hm (by rw [Fin.lt_def]; simp only; omega)
      simp only [Fin.eta]; linarith
  · by_cases h : (i:ℕ)+1 < K
    · have h2 : s i < s ⟨i+1, h⟩ := hm (by rw [Fin.lt_def]; simp)
      simp only [u, h, ↓reduceDIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Fin.eta]; linarith
    · simp only [u, h, ↓reduceDIte]; exact (hin i).2

theorem sign_stable {a b e f : ℝ} (hab : a*b < 0) (he : |e| < |a|) (hf : |f| < |b|) : (a-e)*(b-f) < 0 := by
  rcases mul_neg_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at he; rw [abs_of_neg h2] at hf
    have := abs_lt.mp he; have := abs_lt.mp hf
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg h1] at he; rw [abs_of_pos h2] at hf
    have := abs_lt.mp he; have := abs_lt.mp hf
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The node polynomial changes sign exactly once between consecutive separators. -/
theorem nodePoly_alternates {K : ℕ} (s : Fin K → ℝ) (u : ℕ → ℝ) (hu : ∀ i : Fin K, u i < s i ∧ s i < u (i+1)) (i : ℕ)
    (hi : i < K) : (nodePoly s).eval (u i)*(nodePoly s).eval (u (i+1)) < 0 := by
  have hle : ∀ i j : ℕ, i ≤ j → j ≤ K → u i ≤ u j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans ((hu ⟨j, by omega⟩).1.trans (hu ⟨j, by omega⟩).2).le
  unfold nodePoly
  rw [eval_prod, eval_prod, ← Finset.prod_mul_distrib]
  simp only [eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin K))]
  have h1 := hu ⟨i, hi⟩
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [h1.1]) (by linarith [h1.2]))
      (Finset.prod_pos fun j hj => ?_)
  have hne : (j:ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
  have h2 := hu j
  have h3 := hle i (i+1) (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · have h4 := hle (j+1) i (by omega) hi.le
    exact mul_pos (by linarith [h2.2]) (by linarith [h2.2])
  · have h4 := hle (i+1) j (by omega) j.2.le
    exact mul_pos_of_neg_of_neg (by linarith [h2.1]) (by linarith [h2.1])

/-- **Lemma T1.5(ii).** There is `c₀ > 0` such that for every `|c| ≤ c₀` the zeros of `p_K - c p_{K-1}` are the `K`
nodes of an admissible rule; and no point is a zero for two values of `c`. -/
theorem appendix_T1_5_ii {K : ℕ} (hK : 2 ≤ K) (p : ℕ → ℝ[X]) (hp : Orthonormal p) :
    (∃ c₀ > 0, ∀ c : ℝ, |c| ≤ c₀ → ∃ s ω : Fin K → ℝ, Admissible K s ω ∧
      ∀ x, (p K-C c*p (K-1)).eval x = 0 ↔ ∃ i, s i = x) ∧
    ∀ c c' x : ℝ, (p K-C c*p (K-1)).eval x = 0 → (p K-C c'*p (K-1)).eval x = 0 → c = c' := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨β, hβ, hpK⟩ := orthonormal_leg hp (k+1)
  obtain ⟨γ, hγ, hpk⟩ := orthonormal_leg hp k
  have hfac (c : ℝ) : p (k+1)-C c*p k = C β*(leg (k+1)-C (c*(γ/β))*leg k) := by
    rw [hpK, hpk, mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 3; field_simp
  constructor
  swap
  · intro c c' x h h'
    rw [hfac, eval_mul, eval_C, mul_eq_zero, or_iff_right hβ, eval_sub, eval_mul, eval_C] at h h'
    by_contra hne
    have h1 : (c*(γ/β)-c'*(γ/β))*(leg k).eval x = 0 := by linarith
    rw [← sub_mul, mul_eq_zero, or_iff_right (mul_ne_zero (sub_ne_zero.mpr hne) (div_ne_zero hγ hβ))] at h1
    rw [h1, mul_zero, sub_zero] at h
    exact leg_no_common k x h h1
  obtain ⟨sG, ωG, hG, hin, -, -⟩ := gauss_exists (k+1) hK
  obtain ⟨u, hu1, hu⟩ := separators sG hG.mono hin
  have hnp := hG.node_poly (by omega)
  have hlead := legLead_pos (k+1)
  have halt (i : ℕ) (hi : i < k+1) : (leg (k+1)).eval (u i)*(leg (k+1)).eval (u (i+1)) < 0 := by
    rw [hnp]; simp only [eval_mul, eval_C]
    have := nodePoly_alternates sG u hu i hi
    nlinarith [mul_neg_of_pos_of_neg (mul_pos hlead hlead) this]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) ((leg k).continuous.continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  obtain ⟨m, hm, hmu⟩ : ∃ m > 0, ∀ i ≤ k+1, m ≤ |(leg (k+1)).eval (u i)| := by
    have hne : ∀ i ≤ k+1, (leg (k+1)).eval (u i) ≠ 0 := by
      intro i hi h0
      rcases Nat.lt_or_ge i (k+1) with h1 | h1
      · have := halt i h1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
      · obtain rfl : i = k+1 := by omega
        have := halt k (by omega); rw [h0, mul_zero] at this; exact lt_irrefl _ this
    have hne' : (Finset.range (k+2)).Nonempty := ⟨0, by simp⟩
    refine ⟨(Finset.range (k+2)).inf' hne' fun i => |(leg (k+1)).eval (u i)|, ?_, fun i hi =>
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))⟩
    rw [gt_iff_lt, Finset.lt_inf'_iff]
    exact fun i hi => abs_pos.mpr (hne i (by rw [Finset.mem_range] at hi; omega))
  refine ⟨m/(M+1)/2*(|β|/|γ|), by have := abs_pos.mpr hβ; have := abs_pos.mpr hγ; positivity, fun c hc => ?_⟩
  set c' := c*(γ/β) with hc'
  have hc1 : |c'| ≤ m/(M+1)/2 := by
    have hβ' := abs_pos.mpr hβ
    have hγ' := abs_pos.mpr hγ
    rw [hc', abs_mul, abs_div]
    calc |c| * (|γ|/|β|) ≤ m/(M+1)/2*(|β|/|γ|)*(|γ|/|β|) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  set q := leg (k+1)-C c'*leg k with hq
  have hqd : (C c'*leg k).natDegree < (leg (k+1)).natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [(leg_degree _).1, (leg_degree _).1]; omega)
  have hqdeg : q.natDegree = k+1 := by rw [hq, natDegree_sub_eq_left_of_natDegree_lt hqd, (leg_degree _).1]
  have hqlead : q.leadingCoeff = legLead (k+1) := by
    rw [hq, leadingCoeff_sub_of_degree_lt (degree_lt_degree hqd), (leg_degree _).2]
  have hsmall (i : ℕ) (hi : i ≤ k+1) : |c'*(leg k).eval (u i)| < |(leg (k+1)).eval (u i)| := by
    have h1 := hM (u i) (abs_le.mp (hu1 i hi))
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul]
    calc |c'| * |(leg k).eval (u i)| ≤ m/(M+1)/2*M := mul_le_mul hc1 h1 (abs_nonneg _) (by positivity)
      _ < m := by
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      _ ≤ _ := hmu i hi
  obtain ⟨s, hs1, hs2, hs3⟩ := nodes_of_alternation (by omega : 1 ≤ k+1) q hqdeg u
    (fun i hi => (hu ⟨i, hi⟩).1.trans (hu ⟨i, hi⟩).2) fun i hi => by
      rw [hq]; simp only [eval_sub, eval_mul, eval_C]
      exact sign_stable (halt i hi) (hsmall i hi.le) (hsmall (i+1) hi)
  rw [hqlead] at hs3
  have horth : ∀ r : ℝ[X], r.natDegree ≤ k+1-2 → polyDefInt (r*∏ i, (X-C (s i))) = 0 := by
    intro r hr
    have h1 : C (legLead (k+1))*(r*nodePoly s) = leg (k+1)*r-C c'*(leg k*r) := by
      rw [show leg (k+1)*r-C c'*(leg k*r) = q*r by rw [hq]; ring, hs3]; ring
    have hrd (n : ℕ) (hn : k ≤ n) : r.degree < n := by
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast (by omega : r.natDegree < n)
    have h2 := congrArg polyDefInt h1
    rw [polyDefInt_C_mul, polyDefInt_sub, polyDefInt_C_mul, leg_orth (k+1) r (hrd _ (by omega)),
        leg_orth k r (hrd _ le_rfl),
      mul_zero, sub_zero, mul_eq_zero, or_iff_right hlead.ne'] at h2
    exact h2
  obtain ⟨hex, -, -⟩ := p1_quasi_orthog_quadrature_exact hK (k+1-2) s hs1.injective horth
  refine ⟨s, _, ⟨hs1, fun i => ?_, fun r hr => hex r (by omega)⟩, fun x => ?_⟩
  · have h1 := hs2 i
    have h2 := abs_le.mp (hu1 i i.2.le)
    have h3 := abs_le.mp (hu1 (i+1) i.2)
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [hfac, ← hc', ← hq, hs3, eval_mul, eval_mul, eval_C, eval_C, mul_eq_zero, or_iff_right hβ, mul_eq_zero,
      or_iff_right hlead.ne', nodePoly_eval]

/-- The sum of squares that defines `λ_K` takes every value finitely often. -/
theorem christoffel_level {K : ℕ} (hK : 2 ≤ K) (p : ℕ → ℝ[X]) (hp : Orthonormal p) (v : ℝ) :
    {x : ℝ | christoffel p K x = v}.Finite := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  set Q : ℝ[X] := ∑ j ∈ Finset.range (k+1), (p j)^2 with hQ
  have hQe (x : ℝ) : Q.eval x = ∑ j ∈ Finset.range (k+1), (p j).eval x^2 := by
    rw [hQ, eval_finsetSum]; simp only [eval_pow]
  have hleg (x : ℝ) : Q.eval x = ∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*(leg j).eval x^2 := by
    rw [hQe]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨β, hβ, h1⟩ := orthonormal_leg hp j
    have h2 := hp.orth j j
    rw [ite_eq_left rfl, h1, show C β*leg j*(C β*leg j) = C (β*β)*(leg j*leg j) by rw [C_mul]; ring, polyDefInt_C_mul,
      leg_norm] at h2
    have h3 : β^2 = 2*(j:ℝ)+1 := by field_simp at h2; linarith
    rw [h1, eval_mul, eval_C, mul_pow, h3]
  have hpos (x : ℝ) : 1 ≤ Q.eval x := by
    rw [hleg]
    have := Finset.single_le_sum (f := fun j : ℕ => (2*(j:ℝ)+1)*(leg j).eval x^2) (fun j _ => by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos k))
    simpa [leg] using this
  have hne : (1:ℝ[X])-C v*Q ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_zero] at h0 h1
    have hv : v ≠ 0 := by rintro rfl; norm_num at h0
    have h2 : Q.eval 0 = Q.eval 1 := mul_left_cancel₀ hv (by linarith)
    have e1 : Q.eval 1 = ((k:ℝ)+1)^2 := by
      rw [hleg]
      simp only [(leg_eval_one _).1, one_pow, mul_one]
      have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2*(j:ℝ)+1) = (n:ℝ)^2 := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [key]; push_cast; ring
    have e0 : Q.eval 0 = ((k:ℝ)+1)^2*((leg (k+1)).eval 0^2+(leg k).eval 0^2) := by
      have := christoffel_sum k 0
      rw [hleg]; linarith
    have hlt : (leg (k+1)).eval 0^2+(leg k).eval 0^2 < 1 := by
      have hb (m : ℕ) (hm : 1 ≤ m) : cbeta m^2 < 1 := by
        have h3 : cbeta m < 1 := by
          unfold cbeta; rw [div_lt_one (by positivity)]
          exact_mod_cast Nat.centralBinom_lt_four_pow (by omega)
        have := cbeta_pos m; nlinarith
      rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
      · have h3 := leg_zero m
        rw [← hm] at h3; rw [h3.1, h3.2]; have := hb m (by omega); linarith
      · have h3 := (leg_zero (m+1)).1
        have h4 := (leg_zero m).2
        rw [show 2*(m+1) = k+1 by omega] at h3
        rw [← hm] at h4
        rw [h3, h4]; have := hb (m+1) (by omega); linarith
    rw [e0, e1] at h2
    have : 0 < ((k:ℝ)+1)^2 := by positivity
    nlinarith
  refine (p1_rational_level_set_finite 1 Q v hne).subset fun x hx => ?_
  refine ⟨by have := hpos x; linarith, ?_⟩
  rw [eval_one, hQe]; exact hx

/-- Two admissible rules without a common node differ at degree `2K - 1`. -/
theorem admissible_gap {K : ℕ} (hK : 2 ≤ K) {s₁ ω₁ s₂ ω₂ : Fin K → ℝ} (h₁ : Admissible K s₁ ω₁)
    (h₂ : Admissible K s₂ ω₂)
    (hd : ∀ i j, s₁ i ≠ s₂ j) : ∑ i, ω₁ i*s₁ i^(2*K-1) ≠ ∑ i, ω₂ i*s₂ i^(2*K-1) := by
  intro heq
  let i₀ : Fin K := ⟨0, by omega⟩
  set r : ℝ[X] := nodePoly s₁*lagrangeBasis s₂ i₀ with hr
  have hrd : r.natDegree ≤ 2*K-1 := by
    refine natDegree_mul_le.trans ?_
    have := lagrangeBasis_natDegree_le (by omega) s₂ i₀
    rw [nodePoly_natDegree]; omega
  have hmom (j : ℕ) (hj : j ≤ 2*K-1) : ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j := by
    rcases Nat.lt_or_ge j (2*K-1) with h | h
    · exact exact_moments h₁.exact h₂.exact j (by omega)
    · obtain rfl : j = 2*K-1 := by omega
      exact heq
  have hint {s ω : Fin K → ℝ} : ∑ i, ω i*r.eval (s i) = ∑ j ∈ Finset.range (2*K), r.coeff j*∑ i, ω i*s i^j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_eq_sum_range' (n := 2*K) (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, ω₁ i*r.eval (s₁ i) = ∑ i, ω₂ i*r.eval (s₂ i) := by
    rw [hint, hint]
    exact Finset.sum_congr rfl fun j hj => by rw [hmom j (by rw [Finset.mem_range] at hj; omega)]
  have h4 : ∑ i, ω₁ i*r.eval (s₁ i) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [hr, eval_mul, (nodePoly_eval s₁ _).mpr ⟨i, rfl⟩]; ring
  have h5 : ∑ i, ω₂ i*r.eval (s₂ i) = ω₂ i₀*(nodePoly s₁).eval (s₂ i₀) := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hr, eval_mul, lagrangeBasis_eval_other s₂ i₀ j hj]; ring)
        (by simp),
      hr, eval_mul, lagrangeBasis_eval_same s₂ h₂.mono.injective i₀, mul_one]
  rw [h4, h5] at h3
  have h6 := (appendix_T1_5_i legN legN_orthonormal h₂.exact i₀).2
  rcases mul_eq_zero.mp h3.symm with h | h
  · exact h6.ne' h
  · obtain ⟨i, hi⟩ := (nodePoly_eval s₁ _).mp h
    exact hd i i₀ hi

/-- **Lemma T1.5(iii).** For every `c₀ > 0` as in part (ii) there are `c₁ ≠ c₂` in `[-c₀, c₀]` whose rules have
different largest weights (the first the smaller), and the moments of degree `2K - 1` of the two rules differ. -/
theorem appendix_T1_5_iii {K : ℕ} (hK : 2 ≤ K) (p : ℕ → ℝ[X]) (hp : Orthonormal p) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hadm : ∀ c : ℝ, |c| ≤ c₀ → ∃ s ω : Fin K → ℝ, Admissible K s ω ∧
      ∀ x, (p K-C c*p (K-1)).eval x = 0 ↔ ∃ i, s i = x) :
    ∃ c₁ ∈ Icc (-c₀) c₀, ∃ c₂ ∈ Icc (-c₀) c₀, c₁ ≠ c₂ ∧ ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ, Admissible K s₁ ω₁ ∧
        Admissible K s₂ ω₂ ∧
      (∀ x, (p K-C c₁*p (K-1)).eval x = 0 ↔ ∃ i, s₁ i = x) ∧ (∀ x, (p K-C c₂*p (K-1)).eval x = 0 ↔ ∃ i, s₂ i = x) ∧
      largest hK ω₁ < largest hK ω₂ ∧ ∑ i, ω₁ i*s₁ i^(2*K-1) ≠ ∑ i, ω₂ i*s₂ i^(2*K-1) := by
  classical
  have huniq := (appendix_T1_5_ii hK p hp).2
  choose! s ω h1 h2 using hadm
  let I : Set ℝ := Icc (-c₀) c₀
  have hI (c : ℝ) (hc : c ∈ I) : |c| ≤ c₀ := abs_le.mpr hc
  let N : ℝ → Finset ℝ := fun c => Finset.univ.image (s c)
  have hne (c : ℝ) (_ : c ∈ I) : (N c).Nonempty := ⟨s c ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hdisj : ∀ c ∈ I, ∀ d ∈ I, c ≠ d → ∀ i j, s c i ≠ s d j := by
    intro c hc d hd hcd i j hij
    exact hcd (huniq c d (s c i) ((h2 c (hI c hc) _).mpr ⟨i, rfl⟩) ((h2 d (hI d hd) _).mpr ⟨j, hij.symm⟩))
  obtain ⟨c, hc, d, hd, hc', hd', hdiff⟩ := p1_largest_weight_not_constant I (Icc_infinite (by linarith)) N hne
    (fun c hc d hd hcd => by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
      exact hdisj c hc d hd hcd i j hj.symm)
    (christoffel p K) (christoffel_level hK p hp) (fun _ => christoffel p K) (fun _ _ _ _ => rfl)
  have hsup (c : ℝ) (hc : c ∈ I) (h : (N c).Nonempty) : (N c).sup' h (christoffel p K) = largest hK (ω c) := by
    have hw (i : Fin K) : ω c i = christoffel p K (s c i) := (appendix_T1_5_i p hp (h1 c (hI c hc)).exact i).1
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [← hw]; exact le_largest hK _ i
    · refine largest_le hK fun i => ?_
      rw [hw]; exact Finset.le_sup' (christoffel p K) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [hsup c hc, hsup d hd] at hdiff
  have hcd : c ≠ d := fun h => hdiff (by rw [h])
  rcases lt_or_gt_of_ne hdiff with h | h
  · exact ⟨c, hc, d, hd, hcd, s c, ω c, s d, ω d, h1 c (hI c hc), h1 d (hI d hd), h2 c (hI c hc), h2 d (hI d hd), h,
      admissible_gap hK (h1 c (hI c hc)) (h1 d (hI d hd)) (hdisj c hc d hd hcd)⟩
  · exact ⟨d, hd, c, hc, hcd.symm, s d, ω d, s c, ω c, h1 d (hI d hd), h1 c (hI c hc), h2 d (hI d hd), h2 c (hI c hc),
      h,
      admissible_gap hK (h1 d (hI d hd)) (h1 c (hI c hc)) (hdisj d hd c hc hcd.symm)⟩

/-- An admissible rule has positive weights of unit mass. -/
theorem Admissible.unit {K : ℕ} {s ω : Fin K → ℝ} (h : Admissible K s ω) : UnitRule s ω := by
  refine ⟨h.node, fun i => (appendix_T1_5_i legN legN_orthonormal h.exact i).2.le, ?_⟩
  have := h.exact 1 (by simp)
  simpa [polyDefInt_one] using this

end Family

section Separation

variable {K : ℕ}

/-- **Proposition T1.6.** Two rules with the properties of Lemma T1.5(iii): nodes in `[-1, 1]`, positive weights of unit
mass, equal moments through order `2K - 2`, moments of order `2K - 1` that differ by `g ≠ 0`, largest weights `v₁ < v₂`.
Economy `j` has rates `r_c + Δ s^j_i`, merged weights `W ω^j_i`, contributions `q^j_i = W ω^j_i/(1 - r_c - Δ s^j_i)`,
budget `S^j = a + κ ∑ q^j_i` and response `h^j`. The constants depend on the rules and `(a, κ, W, r_c)` only. -/
theorem appendix_T1_6 (hK : 2 ≤ K) {s₁ ω₁ s₂ ω₂ : Fin K → ℝ} (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂)
    (hmom : ∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j)
    (hg : ∑ i, ω₁ i*s₁ i^(2*K-1) ≠ ∑ i, ω₂ i*s₂ i^(2*K-1)) (hv : largest hK ω₁ < largest hK ω₂) (a κ W rc : ℝ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) → a+κ*(W/(1-rc-Δ)) < 1 →
      let q₁ := fun i => W*ω₁ i/(1-rc-Δ*s₁ i)
      let q₂ := fun i => W*ω₂ i/(1-rc-Δ*s₂ i)
      let S₁ := a+κ*∑ i, q₁ i
      let S₂ := a+κ*∑ i, q₂ i
      let h₁ := resetResponse a κ (fun i => W*ω₁ i) fun i => rc+Δ*s₁ i
      let h₂ := resetResponse a κ (fun i => W*ω₂ i) fun i => rc+Δ*s₂ i
      let dist := fun T => Real.sqrt (∑ t ∈ Finset.range T, (h₁ t-h₂ t)^2)
      ((∀ T, dist T ≤ C*Δ^(2*K-1)) ∧
        ∀ T, 2*K+1 ≤ T → κ^2*W*|∑ i, ω₁ i*s₁ i^(2*K-1)-∑ i, ω₂ i*s₂ i^(2*K-1)| *Δ^(2*K-1) ≤ dist T) ∧
      (|S₁-S₂| ≤ C*Δ^(2*K-1) ∧
        |largest hK q₂-largest hK q₁-W*(largest hK ω₂-largest hK ω₁)/(1-rc)| ≤ C*Δ) ∧
      (Δ < δ → S₂-κ*largest hK q₂ < S₁-κ*largest hK q₁ ∧
        ∀ sbar, S₂-κ*largest hK q₂ ≤ sbar → sbar < S₁-κ*largest hK q₁ →
          (S₂-κ*largest hK q₂ ≤ sbar ∧ ¬ S₁-κ*largest hK q₁ ≤ sbar) ∧
          ∀ (N T : ℕ) (v : ℝ≥0), 2*K+1 ≤ T → v ≠ 0 →
            ∀ A : Set (Fin N × {t : ℕ // (t:ℕ∞) < (T:ℕ∞)} → ℝ), MeasurableSet A → (resetRecord N T h₁ v).real A ≤ 1/4 →
              (resetRecord N T h₂ v).real Aᶜ ≤ 1/4 →
              (2*zq (1/4)*Real.sqrt v/dist T)^2 ≤ N ∧
              c*v*(Δ^(4*K-2))⁻¹ ≤ (2*zq (1/4)*Real.sqrt v/dist T)^2) := by
  set J := 2*K-1 with hJ
  have hJ1 : J+1 = 2*K := by omega
  have h2J : 2*J = 4*K-2 := by omega
  set g := ∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J with hgd
  have hg0 : 0 < |g| := abs_pos.mpr (sub_ne_zero.mpr hg)
  have hκW : 0 < κ*W := mul_pos hκ hW
  -- neither rule has all its mass at one
  have hone {s ω : Fin K → ℝ} (h : UnitRule s ω) (h0 : ¬ ∑ i, ω i*s i < 1) (j : ℕ) : ∑ i, ω i*s i^j = 1 := by
    rw [← h.mass]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (h.weight i).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    · have h2 : s i = 1 := by
        by_contra h3
        exact h0 (h.mean_lt i h1 (lt_of_le_of_ne (abs_le.mp (h.node i)).2 h3))
      rw [h2, one_pow, mul_one]
  have hmean : ∑ i, ω₁ i*s₁ i = ∑ i, ω₂ i*s₂ i := by simpa only [pow_one] using hmom 1 (by omega)
  have hμ : ∑ i, ω₁ i*s₁ i < 1 := by
    by_contra h0
    exact hg ((hone h₁ h0 _).trans (hone h₂ (hmean ▸ h0) _).symm)
  obtain ⟨m, hm, hbud⟩ := common_margin (a := a) hκ hW hrc hμ
  have hCU := respConst_pos hκ hW hm J
  have hz : 0 < zq (1/4) := zq_pos (by norm_num) (by norm_num)
  have hd0 : 0 < 1-rc := by linarith
  obtain ⟨δ, hδ, hmar⟩ := p1_targetK_margin_eventually_pos J (by omega) hd0 hv
  set C := max (respConst κ W m J) (max (2*κ*W/(κ*W)^(J+1)) (2*W/(κ*W)^2)) with hC
  refine ⟨(2*zq (1/4)/respConst κ W m J)^2, by positivity, C, lt_max_of_lt_left hCU, δ, hδ, fun Δ hΔ hlt hS => ?_⟩
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
  have hΔ1 : rc+Δ < 1 := by linarith
  have hmarg : κ*W ≤ 1-(rc+Δ) :=
    window_margin (m := 1-(a+κ*(W/(1-rc-Δ)))) ha (by linarith) hΔ1 (by linarith)
  have hdΔ : κ*W ≤ 1-rc-Δ := by linarith
  have hd1 : κ*W ≤ 1-rc := by linarith
  intro q₁ q₂ S₁ S₂ r₁ r₂ dist
  obtain ⟨g1, g2, -, g4, -⟩ := window_reset_budget h₁ h₂ J hmom ha hκ hW hm hΔ hlt1.le hΔ1 hmarg
    (hbud Δ hΔ hΔ1 hS h₁ le_rfl) (hbud Δ hΔ hΔ1 hS h₂ hmean.ge)
  have hDJ : 0 < Δ^J := pow_pos hΔ _
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hup (T : ℕ) : dist T ≤ respConst κ W m J*Δ^J := Real.sqrt_le_iff.mpr ⟨by positivity, g4 T⟩
  have hlow (T : ℕ) (hT : 2*K+1 ≤ T) : κ^2*W*|g| *Δ^J ≤ dist T := by
    have h3 : |r₁ (J+1)-r₂ (J+1)| = κ^2*W*|g| *Δ^J := by
      rw [g2, abs_mul, abs_mul, abs_mul, abs_of_pos hDJ, abs_of_pos hW, abs_of_pos (by positivity : 0 < κ^2)]; ring
    rw [← h3]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun t => (r₁ t-r₂ t)^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have eact {s ω : Fin K → ℝ} : a+κ*∑ i, W*ω i/(1-rc-Δ*s i) = a+κ*W*p1Activity Finset.univ s ω (1-rc) Δ := by
    unfold p1Activity; simp only [Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨⟨fun T => (hup T).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hDJ.le), hlow⟩, ⟨?_, ?_⟩, fun hδΔ => ?_⟩
  · have h3 := p1_targetK_budget_gap (a := a) Finset.univ Finset.univ s₁ ω₁ s₂ ω₂ J hκ.le hW.le hΔ.le hlt2
      (fun i _ => h₁.node i) (fun i _ => h₂.node i) (fun i _ => h₁.weight i) (fun i _ => h₂.weight i)
          h₁.mass h₂.mass hmom
    rw [← eact, ← eact] at h3
    refine h3.trans ?_
    calc 2*κ*W*(Δ^J/((1-rc)^J*(1-rc-Δ))) ≤ 2*κ*W*(Δ^J/((κ*W)^J*(κ*W))) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hDJ.le (by positivity) ?_) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ hκW.le hd1 _) hdΔ hκW.le (by positivity)
      _ = 2*κ*W/(κ*W)^(J+1)*Δ^J := by rw [pow_succ]; ring
      _ ≤ C*Δ^J := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hDJ.le
  · have b1 := p1_targetK_largest_group Finset.univ hne s₁ ω₁ hW.le hΔ.le hlt2 (fun i _ => h₁.node i)
      (fun i _ => h₁.weight i) h₁.mass
    have b2 := p1_targetK_largest_group Finset.univ hne s₂ ω₂ hW.le hΔ.le hlt2 (fun i _ => h₂.node i)
      (fun i _ => h₂.weight i) h₂.mass
    change |largest hK q₁-W*largest hK ω₁/(1-rc)| ≤ _ at b1
    change |largest hK q₂-W*largest hK ω₂/(1-rc)| ≤ _ at b2
    have h3 : W*Δ/((1-rc)*(1-rc-Δ)) ≤ W/(κ*W)^2*Δ := by
      rw [div_mul_eq_mul_div, pow_two]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul hd1 hdΔ hκW.le hd0.le)
    have h4 : 2*W/(κ*W)^2*Δ ≤ C*Δ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hΔ.le
    have h5 : W*(largest hK ω₂-largest hK ω₁)/(1-rc) = W*largest hK ω₂/(1-rc)-W*largest hK ω₁/(1-rc) := by ring
    have h6 : 2*W/(κ*W)^2*Δ = 2*(W/(κ*W)^2*Δ) := by ring
    rw [h5, abs_le]
    obtain ⟨b3, b4⟩ := abs_le.mp b1
    obtain ⟨b5, b6⟩ := abs_le.mp b2
    constructor <;> linarith
  · have h3 := p1_targetK_separation (a := a) Finset.univ Finset.univ hne hne s₁ ω₁ s₂ ω₂ J hκ.le hW.le hΔ.le hlt2
      (fun i _ => h₁.node i) (fun i _ => h₂.node i) (fun i _ => h₁.weight i) (fun i _ => h₂.weight i)
          h₁.mass h₂.mass hmom
    rw [← eact, ← eact] at h3
    have h4 := hmar Δ hΔ.le hδΔ
    have h5 : S₂-κ*largest hK q₂ < S₁-κ*largest hK q₁ := by
      have : 0 < κ*W*p1TargetKMargin (largest hK ω₁) (largest hK ω₂) (1-rc) Δ J := by positivity
      exact sub_pos.mp (lt_of_lt_of_le this h3)
    refine ⟨h5, fun sbar hs2 hs1 => ⟨⟨hs2, not_le.mpr hs1⟩, fun N T v hT hv A hA e1 e2 => ?_⟩⟩
    have hdT : 0 < dist T := lt_of_lt_of_le (by positivity) (hlow T hT)
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by positivity)
    constructor
    · have h6 := reset_two_point N T r₁ r₂ v hv A hA e1 e2
      rw [Real.sqrt_mul (Nat.cast_nonneg N)] at h6
      have h7 : 2*zq (1/4)*Real.sqrt v/dist T ≤ Real.sqrt N := (div_le_iff₀ hdT).mpr h6
      calc _ ≤ Real.sqrt N^2 := pow_le_pow_left₀ (by positivity) h7 2
        _ = N := Real.sq_sqrt (Nat.cast_nonneg N)
    · have h8 : 2*zq (1/4)*Real.sqrt v/(respConst κ W m J*Δ^J) ≤ 2*zq (1/4)*Real.sqrt v/dist T :=
        div_le_div_of_nonneg_left (by positivity) hdT (hup T)
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h8 2)
      rw [← h2J, div_pow, div_pow, mul_pow (2*zq (1/4)), Real.sq_sqrt (NNReal.coe_nonneg v),
          mul_pow (respConst κ W m J), ← pow_mul, mul_comm J 2]
      field_simp

/-- Rules as in Proposition T1.6 exist for every `K ≥ 2`, in the family of Lemma T1.5. -/
theorem appendix_T1_6_pair (hK : 2 ≤ K) (p : ℕ → ℝ[X]) (hp : Orthonormal p) :
    ∃ (c₁ c₂ : ℝ) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ), c₁ ≠ c₂ ∧ Admissible K s₁ ω₁ ∧ Admissible K s₂ ω₂ ∧
      (∀ x, (p K-C c₁*p (K-1)).eval x = 0 ↔ ∃ i, s₁ i = x) ∧ (∀ x, (p K-C c₂*p (K-1)).eval x = 0 ↔ ∃ i, s₂ i = x) ∧
      UnitRule s₁ ω₁ ∧ UnitRule s₂ ω₂ ∧ (∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) ∧
      ∑ i, ω₁ i*s₁ i^(2*K-1) ≠ ∑ i, ω₂ i*s₂ i^(2*K-1) ∧ largest hK ω₁ < largest hK ω₂ := by
  obtain ⟨⟨c₀, hc₀, hadm⟩, -⟩ := appendix_T1_5_ii hK p hp
  obtain ⟨c₁, -, c₂, -, hne, s₁, ω₁, s₂, ω₂, h1, h2, h3, h4, h5, h6⟩ := appendix_T1_5_iii hK p hp c₀ hc₀ hadm
  exact ⟨c₁, c₂, s₁, ω₁, s₂, ω₂, hne, h1, h2, h3, h4, h1.unit, h2.unit,
    fun j hj => exact_moments h1.exact h2.exact j (by omega), h6, h5⟩

end Separation

end Paper1Revision95A
