import PublicationRevision95g2

/-!
# Paper 1, Revision 95G, part 3: Technical Appendix, Proposition T21.1(iii)

The law of the pricing error is `(a', c, r, σ_e)`: the mass `a'` at memory zero, the atoms `c_i > 0` at the positive
memory rates `r_i`, and the innovation standard deviation. `φ_0 = a' + ∑ c_i`.

* `appendix_T21_1_iii_reduction`: the post-cut budget of every economy with a given law is one function of `(ā, ϱ)`.
* `appendix_T21_1_iii_candidate`: every candidate pair is realized, for every `A > 0`, by an economy with that law.
* `appendix_T21_1_iii_compatible`, `appendix_T21_1_iii_fold`: compatibility and (eq:rootslope); the fold.
* `appendix_T21_1_iii_upwards`, `appendix_T21_1_iii_increasing`: larger pairs.
* `appendix_T21_1_iii_bound`, `appendix_T21_1_iii_bound_economies`: the least upper bound, approached and not attained.
* `zero_carry_example`: with `ā = 0` and no mass at memory zero there is no candidate pair, although the law comes from
  a principal equilibrium.
-/

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95G

open CurrentMM (p1KappaMinus p1SM)
open Paper1Revision88 (Primitives kappaLow)
open Paper1Revision90 (postCutF LargestRoot dealerFloor)

/-- The law of the pricing error: mass at memory zero, atoms, rates, innovation standard deviation. -/
structure RecordLaw (K : ℕ) where
  m0 : ℝ
  c : Fin K → ℝ
  r : Fin K → ℝ
  σ : ℝ

namespace RecordLaw

variable {K : ℕ} (L : RecordLaw K)

/-- `φ_0 = a' + ∑ c_i`. -/
noncomputable def φ0 : ℝ := L.m0+∑ i, L.c i

/-- `φ_j`. -/
noncomputable def tap (j : ℕ) : ℝ := (if j = 0 then L.m0 else 0)+∑ i, L.c i*L.r i^j

/-- `ā_max = a'(1 - φ_0)/(1 - a')`. -/
noncomputable def aMax : ℝ := L.m0*(1-L.φ0)/(1-L.m0)

/-- At least one atom, positive atoms at rates in `(0, 1)`, nonnegative mass at zero, `φ_0 < 1`, `σ_e > 0`. -/
structure Valid : Prop where
  K0 : 0 < K
  c0 : ∀ i, 0 < L.c i
  r0 : ∀ i, 0 < L.r i
  r1 : ∀ i, L.r i < 1
  m0 : 0 ≤ L.m0
  φ1 : L.φ0 < 1
  σ0 : 0 < L.σ

/-- **A candidate pair**, as printed: `ϱ > 1` and `max{0, max r_i - (1 - φ_0)} < ā ≤ ā_max`. -/
def Candidate (a ϱ : ℝ) : Prop := 1 < ϱ ∧ max 0 ((⨆ i, L.r i)-(1-L.φ0)) < a ∧ a ≤ L.aMax

/-- The same conditions with `ā = 0` allowed. -/
def WidePair (a ϱ : ℝ) : Prop := 1 < ϱ ∧ 0 ≤ a ∧ (∀ i, L.r i < 1-L.φ0+a) ∧ a ≤ L.aMax

end RecordLaw

/-- The law of the pricing error of an economy at a root `D` of its dealer equation. -/
noncomputable def lawOf {K : ℕ} (E : Economy K) (D : ℝ) : RecordLaw K := ⟨E.massZero D, E.atom D, E.r, E.innov D⟩

/-- The economy, with any number of groups, has at the root `D` the given law: the same autoregressive coefficients at
every lag and the same innovation standard deviation. -/
structure Economy.Generates {K K' : ℕ} (E : Economy K') (L : RecordLaw K) (D : ℝ) : Prop where
  adm : E.Admissible
  root : E.IsRoot 1 D
  taps : ∀ j, E.tap D j = L.tap j
  innov : E.innov D = L.σ

/-- **Compatibility**: a candidate pair for which the root `D` is the largest one, in an economy with the given law. -/
def RecordLaw.Compatible {K : ℕ} (L : RecordLaw K) (a ϱ : ℝ) : Prop :=
  L.Candidate a ϱ ∧ ∃ (K' : ℕ) (E : Economy K') (D : ℝ), E.Generates L D ∧ E.a = a ∧ E.sF/E.innov D = ϱ ∧
    E.IsPrincipal 1 D

section Law

variable {K : ℕ} {L : RecordLaw K}

theorem lawOf_valid {E : Economy K} {D : ℝ} (h : E.Admissible) (hD : E.IsRoot 1 D) :
    (lawOf E D).Valid ∧ E.Generates (lawOf E D) D := by
  obtain ⟨hd, hD0, -, -, -, -, hk⟩ := root_basic h hD.1
  obtain ⟨hc, hm, -, hsum, -⟩ := atoms_facts h hD
  refine ⟨⟨h.K0, hc, h.r0, h.r1, ?_, ?_, (varrho_facts h hD.1).1⟩, h, hD, fun j => E.tap_eq D j, rfl⟩
  · change 0 ≤ E.massZero D
    have := h.prim.a0
    exact (mul_nonneg_iff_of_pos_right hD0).mp (this.trans hm)
  · change E.massZero D+∑ i, E.atom D i < 1
    linarith

theorem candidate_wide {a ϱ : ℝ} (hc : L.Candidate a ϱ) : L.WidePair a ϱ := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨h1, ((le_max_left _ _).trans_lt h2).le, fun i => ?_, h3⟩
  have := (le_ciSup (Set.finite_range L.r).bddAbove i)
  have := (le_max_right _ _).trans_lt h2
  linarith

theorem wide_candidate (h : L.Valid) {a ϱ : ℝ} (hw : L.WidePair a ϱ) (ha : 0 < a) : L.Candidate a ϱ := by
  obtain ⟨h1, -, h2, h3⟩ := hw
  have : Nonempty (Fin K) := ⟨⟨0, h.K0⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := L.r)
  refine ⟨h1, max_lt ha ?_, h3⟩
  rw [← hj]; linarith [h2 j]

/-- `ā ≤ ā_max` says that the mass at zero covers the carry, and it keeps `D` below one. -/
theorem aMax_iff (h : L.Valid) {a : ℝ} :
    (a ≤ L.aMax ↔ a ≤ L.m0*(1-L.φ0+a)) ∧ (a ≤ L.aMax → 1-L.φ0+a < 1) ∧ L.m0 < 1 ∧ 0 ≤ L.aMax := by
  have hc : 0 < ∑ i, L.c i := Finset.sum_pos (fun i _ => h.c0 i) ⟨⟨0, h.K0⟩, Finset.mem_univ _⟩
  have hφ : L.φ0 = L.m0+∑ i, L.c i := rfl
  have h1 := h.φ1
  have hm1 : L.m0 < 1 := by linarith
  have hiff : a ≤ L.aMax ↔ a ≤ L.m0*(1-L.φ0+a) := by
    unfold RecordLaw.aMax
    rw [le_div_iff₀ (by linarith)]
    constructor <;> intro hh <;> linarith
  refine ⟨hiff, fun hh => ?_, hm1, div_nonneg (mul_nonneg h.m0 (by linarith)) (by linarith)⟩
  have h2 : a*(1-L.m0) ≤ L.m0*(1-L.φ0) := by have := hiff.mp hh; linarith
  have h3 : L.m0*(1-L.φ0) < L.φ0*(1-L.m0) := by nlinarith
  have h4 : a < L.φ0 := lt_of_mul_lt_mul_right (h2.trans_lt h3) (by linarith)
  linarith

/-- **Proposition T21.1(iii), candidates.** For a pair with `ϱ > 1`, `0 ≤ ā ≤ ā_max` and `D = 1 - φ_0 + ā` above
every memory rate, and for every `A > 0`, there is an economy with carry share `ā`, risk aversion `A`, `σ_F = ϱ σ_e`
and the given law (the same rates and atoms, the same mass at zero): `D` is a root of its dealer equation above
every memory rate and above `D_min`, the weights `c_i D (D - r_i)/(d κ)` are positive and the weight at memory zero
is nonnegative. -/
theorem appendix_T21_1_iii_candidate (h : L.Valid) {a ϱ : ℝ} (hw : L.WidePair a ϱ) {A : ℝ} (hA : 0 < A) :
    ∃ E : Economy K, E.a = a ∧ E.A = A ∧ E.sF = ϱ*L.σ ∧ E.r = L.r ∧ E.Generates L (1-L.φ0+a) ∧
      E.massZero (1-L.φ0+a) = L.m0 ∧ E.atom (1-L.φ0+a) = L.c ∧
      dealerFloor E.a E.A E.sF E.sX < 1-L.φ0+a ∧ (∀ i, E.r i < 1-L.φ0+a) ∧ (∀ i, 0 < E.w i) ∧ 0 ≤ E.w0 ∧
      E.sF/E.innov (1-L.φ0+a) = ϱ := by
  obtain ⟨hϱ, ha, hr, hmax⟩ := hw
  obtain ⟨hiff, hlt, hm1, -⟩ := aMax_iff (a := a) h
  have hm := hiff.mp hmax
  have hD1 := hlt hmax
  have hφ := h.φ1
  have hσ := h.σ0
  set d := 1-L.φ0 with hd
  have hd0 : 0 < d := by linarith
  set D := d+a with hDdef
  have hD0 : 0 < D := by linarith
  set k := A*(ϱ^2+1)*L.σ^2/d with hk
  have hk0 : 0 < k := by positivity
  let E : Economy K := ⟨a, A, ϱ*L.σ, L.σ/k, (L.m0*D-a)/(d*k), fun i => L.c i*(D-L.r i)/(d*k), L.r⟩
  have hq1 : 0 < ϱ^2-1 := by nlinarith
  have hs : 4*A^2*(ϱ*L.σ)^2*(L.σ/k)^2 = (2*ϱ*d/(1+ϱ^2))^2 := by
    rw [hk]; field_simp; ring
  have hsq : Real.sqrt ((D-a)^2-4*A^2*(ϱ*L.σ)^2*(L.σ/k)^2) = d*(ϱ^2-1)/(1+ϱ^2) := by
    rw [hs, show (D-a)^2-(2*ϱ*d/(1+ϱ^2))^2 = (d*(ϱ^2-1)/(1+ϱ^2))^2 by
      rw [show D-a = d by rw [hDdef]; ring]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have himp : E.impact D = D*k := by
    change D*((D-a)-Real.sqrt ((D-a)^2-4*A^2*(ϱ*L.σ)^2*(L.σ/k)^2))/(2*A*(L.σ/k)^2) = _
    rw [hsq, show D-a = d by rw [hDdef]; ring, hk]
    field_simp
    ring
  have himp' : E.impact D/D = k := by rw [himp]; field_simp
  have hfloor : dealerFloor E.a E.A E.sF E.sX < D := by
    change a+2*A*(ϱ*L.σ)*(L.σ/k) < D
    have e1 : 2*A*(ϱ*L.σ)*(L.σ/k) = d*(2*ϱ/(1+ϱ^2)) := by rw [hk]; field_simp; ring
    have e2 : 2*ϱ/(1+ϱ^2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    rw [e1, hDdef]
    nlinarith
  have : Nonempty (Fin K) := ⟨⟨0, h.K0⟩⟩
  have hlow : E.low < D := by
    refine max_lt hfloor ?_
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := E.r)
    rw [← hj]; exact hr j
  have hadm : E.Admissible := by
    refine ⟨⟨ha, ?_, hA, mul_pos (by linarith) hσ, div_pos hσ hk0⟩, h.K0, ?_, fun i => ?_, h.r0, h.r1⟩
    · change a < 1; linarith
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_pos (mul_pos (h.c0 i) (by linarith [hr i])) (by positivity)
  have hmz : E.massZero D = L.m0 := by
    unfold Economy.massZero
    rw [himp']
    change a/D+k*((L.m0*D-a)/(d*k)*(D-a)/D) = L.m0
    rw [show D-a = d by rw [hDdef]; ring]
    field_simp
    ring
  have hat : E.atom D = L.c := by
    funext i
    unfold Economy.atom
    rw [himp']
    change k*(L.c i*(D-L.r i)/(d*k)*(D-a)/(D-L.r i)) = L.c i
    have : D-L.r i ≠ 0 := by have := hr i; linarith
    rw [show D-a = d by rw [hDdef]; ring]
    field_simp
  have hin : E.innov D = L.σ := by
    unfold Economy.innov
    rw [himp']
    change k*(L.σ/k) = L.σ
    field_simp
  have hroot : E.IsRoot 1 D := by
    refine ⟨hlow, hD1.le, ?_⟩
    have e1 : E.F 1 D = D-1+E.impact D*E.S D := by unfold Economy.F postCutF Economy.impact; ring
    have e2 : k*E.S D = (L.m0*D-a)/d/D+(∑ i, L.c i)/d := by
      rw [E.S_eq, mul_add, Finset.mul_sum, Finset.sum_div]
      congr 1
      · change k*((L.m0*D-a)/(d*k)/D) = _
        field_simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        change k*(L.c i*(D-L.r i)/(d*k)/(D-L.r i)) = _
        have : D-L.r i ≠ 0 := by have := hr i; linarith
        field_simp
    have e3 : ∑ i, L.c i = 1-d-L.m0 := by
      have : L.φ0 = L.m0+∑ i, L.c i := rfl
      linarith
    rw [e1, himp, mul_assoc, e2, e3]
    have e4 : a = D-d := by rw [hDdef]; ring
    rw [e4]
    field_simp
    ring
  refine ⟨E, rfl, rfl, rfl, rfl, ⟨hadm, hroot, fun j => ?_, hin⟩, hmz, hat, hfloor, hr, hadm.wpos, hadm.w0, ?_⟩
  · rw [E.tap_eq, hmz, hat]; rfl
  · rw [hin]; exact mul_div_cancel_right₀ _ hσ.ne'

/-- **The law identifies what the budget needs.** An economy with the given law, whatever the number of its groups, has
`D = 1 - φ_0 + ā`, the same mass at zero and the same `X(z)`, `z ≥ D`; its pair meets the candidate conditions, with
`ā = 0` allowed. -/
theorem Economy.Generates.identify {K' : ℕ} {E : Economy K'} {D : ℝ} (h : L.Valid) (hg : E.Generates L D) :
    D = 1-L.φ0+E.a ∧ L.WidePair E.a (E.sF/E.innov D) ∧
      (∀ z, D ≤ z → feedX (E.atom D) E.r z = feedX L.c L.r z) := by
  obtain ⟨hd, hD0, hr, -, -, -, hk⟩ := root_basic hg.adm hg.root.1
  obtain ⟨hc, hm, hD1, hsum, ht0⟩ := atoms_facts hg.adm hg.root
  have hmom (m : ℕ) : ∑ i, E.atom D i*E.r i*E.r i^m = ∑ i, L.c i*L.r i*L.r i^m := by
    have h1 := hg.taps (m+1)
    rw [E.tap_eq] at h1
    unfold RecordLaw.tap at h1
    simp only [Nat.add_one_ne_zero, ite_false, zero_add] at h1
    simpa only [pow_succ', ← mul_assoc] using h1
  have hid := CurrentMM.p1_thm_merged_measure_identified Finset.univ Finset.univ E.r (fun i => E.atom D i*E.r i) L.r
    (fun i => L.c i*L.r i) hmom
  have hG (g : ℝ → ℝ) : ∑ i, E.atom D i*E.r i*g (E.r i) = ∑ i, L.c i*L.r i*g (L.r i) :=
    CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ E.r _ L.r _ g hid
  have hrL (i : Fin K) : L.r i < D := by
    classical
    by_contra hcon
    have h1 := hG fun x => if x < D then 0 else 1
    rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_left_of_eq_true _ _ (eq_true (hr i)), mul_zero])] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (mul_pos (h.c0 i) (h.r0 i)).le
      (by split_ifs <;> norm_num))).mp h1.symm i (Finset.mem_univ i)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcon), mul_one] at h2
    exact (mul_pos (h.c0 i) (h.r0 i)).ne' h2
  have hcs : ∑ i, E.atom D i = ∑ i, L.c i := by
    have h1 := hG fun x => 1/x
    rwa [Finset.sum_congr rfl fun i _ => show E.atom D i*E.r i*(1/E.r i) = E.atom D i by
        have := (hg.adm.r0 i).ne'; field_simp,
      Finset.sum_congr rfl fun i _ => show L.c i*L.r i*(1/L.r i) = L.c i by have := (h.r0 i).ne'; field_simp] at h1
  have h0 : L.φ0 = 1-(D-E.a) := by
    rw [← ht0, hg.taps 0]; unfold RecordLaw.tap RecordLaw.φ0; simp
  have hm0 : E.massZero D = L.m0 := by
    have : L.φ0 = L.m0+∑ i, L.c i := rfl
    linarith
  have hDeq : D = 1-L.φ0+E.a := by linarith
  refine ⟨hDeq, ⟨(varrho_facts hg.adm hg.root.1).2.1, hg.adm.prim.a0, fun i => by rw [← hDeq]; exact hrL i, ?_⟩,
    fun z _ => ?_⟩
  · rw [(aMax_iff h).1, ← hDeq, ← hm0]; exact hm
  · have h1 := hG fun x => 1/(z-x)
    simp only [mul_one_div] at h1
    exact h1

/-- The standing conditions of part 1 at a pair that meets the candidate conditions. -/
theorem wide_cutData (h : L.Valid) {a ϱ : ℝ} (hw : L.WidePair a ϱ) : CutData L.c L.r (1-L.φ0) (1-L.φ0+a) := by
  obtain ⟨E, ha, -, -, hr, hg, -, hat, -⟩ := appendix_T21_1_iii_candidate h hw one_pos
  have h1 := cutData hg.adm hg.root
  rwa [hat, hr, ha, show 1-L.φ0+a-a = 1-L.φ0 by ring] at h1

/-- The displacement `D_θ - D` of the principal root at a pair: the solution of the equation of part 1. -/
noncomputable def RecordLaw.move (L : RecordLaw K) (θ a e : ℝ) : ℝ :=
  Classical.epsilon (IsCutRoot L.c L.r (1-L.φ0) e (1-L.φ0+a) θ)

/-- **The post-cut budget as a function of the pair** `(ā, ϱ)`, for a given law and cut. -/
noncomputable def RecordLaw.budget (L : RecordLaw K) (θ a ϱ : ℝ) : ℝ :=
  1-shortfall L.c L.r (1-L.φ0) (1-L.φ0+a) (L.move θ a (eOf (1-L.φ0) ϱ))

/-- The limit `ϱ → ∞` at `ā_max`: the same formula at `e = 2d`, where the impact ratio is `h(y) = d/(d + y)`. -/
noncomputable def RecordLaw.limit (L : RecordLaw K) (θ : ℝ) : ℝ :=
  1-shortfall L.c L.r (1-L.φ0) (1-L.φ0+L.aMax) (L.move θ L.aMax (2*(1-L.φ0)))

theorem move_spec {d D e θ a : ℝ} (hd : d = 1-L.φ0) (hD : D = 1-L.φ0+a) (h : CutData L.c L.r d D) (he : d < e)
    (hθ : 0 < θ) (hθ1 : θ < 1) : IsCutRoot L.c L.r d e D θ (L.move θ a e) := by
  subst hd hD
  exact Classical.epsilon_spec (h.cutRoot_exists he hθ hθ1)

theorem shortfall_congr {K' : ℕ} {c r : Fin K → ℝ} {c' r' : Fin K' → ℝ} {d D : ℝ} (hD : D ≤ 1)
    (h : ∀ z, D ≤ z → feedX c r z = feedX c' r' z) {y : ℝ} (hy : 0 ≤ y) :
    shortfall c r d D y = shortfall c' r' d D y := by
  unfold shortfall; rw [h 1 hD, h _ (by linarith)]

theorem isCutRoot_congr {K' : ℕ} {c r : Fin K → ℝ} {c' r' : Fin K' → ℝ} {d e D θ y : ℝ}
    (h : ∀ z, D ≤ z → feedX c r z = feedX c' r' z) : IsCutRoot c r d e D θ y ↔ IsCutRoot c' r' d e D θ y := by
  unfold IsCutRoot cutGap
  refine and_congr_right fun hy => ?_
  rw [h _ (by linarith [hy.1])]

/-- **Proposition T21.1(iii), first claim.** Every economy that has the given law at a root `D` of its dealer equation
(in particular at its principal equilibrium), with any number of groups, has after the cut `0 < θ < 1` a principal root,
and the budget there is the value at `(ā, σ_F/σ_e)` of one function that depends only on the law and `θ`. -/
theorem appendix_T21_1_iii_reduction (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {K' : ℕ} {E : Economy K'}
    {D : ℝ} (hg : E.Generates L D) :
    (∃ z, E.IsPrincipal θ z) ∧ ∀ z, E.IsPrincipal θ z →
      z = 1-L.φ0+E.a+L.move θ E.a (eOf (1-L.φ0) (E.sF/E.innov D)) ∧
      E.budget θ z = L.budget θ E.a (E.sF/E.innov D) := by
  obtain ⟨hDeq, hw, hX⟩ := hg.identify h
  have hdat := cutData hg.adm hg.root
  obtain ⟨-, -, -, he1, he2, -, -⟩ := root_basic hg.adm hg.root.1
  obtain ⟨-, hϱ, heq⟩ := varrho_facts hg.adm hg.root.1
  have hd : D-E.a = 1-L.φ0 := by linarith
  have hdatL := wide_cutData h hw
  constructor
  · obtain ⟨y, hy⟩ := hdat.cutRoot_exists he1 hθ hθ1
    refine ⟨D+y, (isPrincipal_iff_cutRoot hg.adm hg.root hθ hθ1 _).mpr ?_⟩
    rwa [show D+y-D = y by ring]
  · intro z hz
    have h1 := (isPrincipal_iff_cutRoot hg.adm hg.root hθ hθ1 z).mp hz
    have hzD := h1.1.1
    have hb := budget_eq_shortfall hg.adm hg.root hθ hθ1 hz
    rw [isCutRoot_congr hX, heq, hd] at h1
    rw [shortfall_congr hdat.D1.le hX hzD.le, hd] at hb
    have h2 := move_spec (a := E.a) (θ := θ) rfl rfl hdatL (eOf_mem hdatL.d0 hϱ).1 hθ hθ1
    rw [← hDeq] at h2 hdatL
    have h3 := cutRoot_unique hdatL (eOf_mem hdatL.d0 hϱ).1 (eOf_mem hdatL.d0 hϱ).2.le hθ hθ1 h1 h2
    refine ⟨by rw [← hDeq, ← h3]; ring, ?_⟩
    rw [hb, h3]
    unfold RecordLaw.budget
    rw [← hDeq]

/-- The slope of an economy with the given law is the printed left side of (eq:rootslope) at its pair. -/
theorem slope_eq {K' : ℕ} {E : Economy K'} {D : ℝ} (h : L.Valid) (hg : E.Generates L D) :
    slopeAt (E.atom D) E.r (D-E.a) (E.eVal D) D =
      Paper1Revision95D.rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D) := by
  obtain ⟨hDeq, hw, hX⟩ := hg.identify h
  obtain ⟨-, hϱ, heq⟩ := varrho_facts hg.adm hg.root.1
  rw [← slopeAt_eq L.c L.r h.φ1 hϱ, heq, show D-E.a = 1-L.φ0 by linarith, ← hDeq]
  unfold slopeAt
  rw [hX D le_rfl]

/-- **Proposition T21.1(iii), compatibility.** In every economy with the given law, `D` is the largest root of the
dealer equation exactly when (eq:rootslope) holds at its pair; so a candidate pair is compatible exactly when
(eq:rootslope) holds. -/
theorem appendix_T21_1_iii_compatible (h : L.Valid) :
    (∀ (K' : ℕ) (E : Economy K') (D : ℝ), E.Generates L D →
      (E.IsPrincipal 1 D ↔ 0 ≤ Paper1Revision95D.rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D))) ∧
    ∀ a ϱ, L.Candidate a ϱ → (L.Compatible a ϱ ↔ 0 ≤ Paper1Revision95D.rootSlope L.φ0 L.c L.r a ϱ) := by
  have key (K' : ℕ) (E : Economy K') (D : ℝ) (hg : E.Generates L D) :
      E.IsPrincipal 1 D ↔ 0 ≤ Paper1Revision95D.rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D) := by
    rw [principal_iff_slope hg.adm hg.root, slope_eq h hg]
  refine ⟨key, fun a ϱ hc => ⟨?_, fun hs => ?_⟩⟩
  · rintro ⟨-, K', E, D, hg, rfl, rfl, hp⟩
    exact (key K' E D hg).mp hp
  · obtain ⟨E, ha, -, -, -, hg, -, -, -, -, -, -, hϱ⟩ :=
      appendix_T21_1_iii_candidate h (candidate_wide hc) one_pos
    exact ⟨hc, K, E, _, hg, ha, hϱ, (key K E _ hg).mpr (by rw [ha, hϱ]; exact hs)⟩

/-- The dealer equation is differentiable at its roots. -/
theorem dealer_differentiableAt {E : Economy K} {D θ : ℝ} (h : E.Admissible) (hD : E.low < D) :
    DifferentiableAt ℝ (E.F θ) D := by
  obtain ⟨hd, hD0, hr, he1, he2, hs, -⟩ := root_basic h hD
  have hne : (D-E.a)^2-4*E.A^2*E.sF^2*E.sX^2 ≠ 0 := by
    rw [← hs, show (D-E.a)^2-E.eVal D*(2*(D-E.a)-E.eVal D) = (E.eVal D-(D-E.a))^2 by ring]
    exact (pow_pos (by linarith) 2).ne'
  have h1 : DifferentiableAt ℝ (fun z => kappaLow E.a E.A E.sF E.sX z) D := by
    unfold kappaLow p1KappaMinus
    refine DifferentiableAt.div_const (differentiableAt_id.mul
      ((by fun_prop : DifferentiableAt ℝ (fun z => z-E.a) D).sub (DifferentiableAt.sqrt (by fun_prop) hne))) _
  have h2 : DifferentiableAt ℝ E.S D := by
    have : E.S = fun z => E.w0/z+∑ i, E.w i/(z-E.r i) := funext E.S_eq
    rw [this]
    refine (DifferentiableAt.div (by fun_prop) differentiableAt_id hD0.ne').add (DifferentiableAt.fun_sum fun i _ => ?_)
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by have := hr i; linarith)
  exact (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => z-1) D).add ((h1.const_mul θ).mul h2)

/-- **Proposition T21.1(iii), the fold.** The left side of (eq:rootslope) is the derivative `∂_D F(·; 1)` at `D`. At
equality it vanishes, `D` is still the largest root, and no `ν, δ₁ > 0` bound that derivative from below on
`[D - δ₁, 1]`. This is about `θ = 1`, no cut. After a cut, `θ < 1`, the slope condition of Main Theorem 7.3(iv) holds at a
fold: see `fold_slope_condition` and `fold_counterexample` in part 4. -/
theorem appendix_T21_1_iii_fold (h : L.Valid) {K' : ℕ} {E : Economy K'} {D : ℝ} (hg : E.Generates L D) :
    HasDerivAt (E.F 1) (Paper1Revision95D.rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D)) D ∧
      (Paper1Revision95D.rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D) = 0 → E.IsPrincipal 1 D ∧
        ∀ ν δ₁ : ℝ, 0 < ν → 0 < δ₁ → ¬ ∀ z ∈ Icc (D-δ₁) 1, ν ≤ deriv (E.F 1) z) := by
  have h1 := dealer_hasDerivAt hg.adm hg.root
  rw [slope_eq h hg] at h1
  have h2 := (dealer_differentiableAt (θ := 1) hg.adm hg.root.1).hasDerivAt
  have h3 := (uniqueDiffWithinAt_Ici D).eq_deriv _ h2.hasDerivWithinAt h1
  rw [h3] at h2
  refine ⟨h2, fun h0 => ⟨((appendix_T21_1_iii_compatible h).1 K' E D hg).mpr h0.ge, fun ν δ₁ hν hδ hcon => ?_⟩⟩
  have := hcon D ⟨by linarith, hg.root.2.1⟩
  rw [h2.deriv, h0] at this
  linarith

/-- **Proposition T21.1(iii), larger pairs.** If a pair is compatible, so is every candidate with `ā' ≥ ā` and
`ϱ' ≥ ϱ`. -/
theorem appendix_T21_1_iii_upwards (h : L.Valid) {a a' ϱ ϱ' : ℝ} (hc : L.Compatible a ϱ) (hc' : L.Candidate a' ϱ')
    (ha : a ≤ a') (hϱ : ϱ ≤ ϱ') : L.Compatible a' ϱ' := by
  have hw := candidate_wide hc.1
  have hw' := candidate_wide hc'
  refine ((appendix_T21_1_iii_compatible h).2 a' ϱ' hc').mpr ?_
  have h1 := (aMax_iff (a := a') h).2.1 hw'.2.2.2
  exact Paper1Revision95D.appendix_T21_1_iii_closed L.φ0 h.φ1 L.c L.r h.c0 (fun i => (h.r0 i).le) a a' ϱ ϱ' hc.1.1 ha
    hϱ hw.2.2.1 (by linarith) (((appendix_T21_1_iii_compatible h).2 a ϱ hc.1).mp hc)

theorem budget_lt_varrho (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {a ϱ ϱ' : ℝ} (hw : L.WidePair a ϱ)
    (hlt : ϱ < ϱ') : L.budget θ a ϱ < L.budget θ a ϱ' := by
  have hdat := wide_cutData h hw
  have m1 := eOf_mem hdat.d0 hw.1
  have m2 := eOf_mem hdat.d0 (hw.1.trans hlt)
  have := (shortfall_lt_of_lt_e hdat m1.1 (eOf_strictMono hdat.d0 hw.1 hlt) m2.2.le hθ hθ1
    (move_spec (a := a) rfl rfl hdat m1.1 hθ hθ1) (move_spec (a := a) rfl rfl hdat m2.1 hθ hθ1)).2
  unfold RecordLaw.budget; linarith

theorem budget_lt_carry (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {a a' ϱ : ℝ} (hw : L.WidePair a ϱ)
    (hw' : L.WidePair a' ϱ) (hlt : a < a') : L.budget θ a ϱ < L.budget θ a' ϱ := by
  have hdat := wide_cutData h hw
  have hdat' := wide_cutData h hw'
  have m1 := eOf_mem hdat.d0 hw.1
  have := (shortfall_lt_of_lt_D hdat hdat' m1.1 m1.2.le hθ hθ1 (by linarith)
    (move_spec (a := a) rfl rfl hdat m1.1 hθ hθ1) (move_spec (a := a') rfl rfl hdat' m1.1 hθ hθ1)).2.2
  unfold RecordLaw.budget; linarith

/-- **Proposition T21.1(iii), monotonicity.** The post-cut budget is strictly increasing in `ā` and in `ϱ`: between two
candidate pairs with `ā ≤ ā'`, `ϱ ≤ ϱ'` that differ, it is strictly larger at the second. Compatibility is not
needed. -/
theorem appendix_T21_1_iii_increasing (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {a a' ϱ ϱ' : ℝ}
    (hw : L.WidePair a ϱ) (hw' : L.WidePair a' ϱ') (ha : a ≤ a') (hϱ : ϱ ≤ ϱ') (hne : a < a' ∨ ϱ < ϱ') :
    L.budget θ a ϱ < L.budget θ a' ϱ' := by
  have hmid : L.WidePair a' ϱ := ⟨hw.1, hw'.2.1, hw'.2.2⟩
  rcases ha.eq_or_lt with h1 | h1
  · subst h1
    exact budget_lt_varrho h hθ hθ1 hw (hne.resolve_left (lt_irrefl _))
  · refine (budget_lt_carry h hθ hθ1 hw hmid h1).trans_le ?_
    rcases hϱ.eq_or_lt with h2 | h2
    · rw [h2]
    · exact (budget_lt_varrho h hθ hθ1 hmid h2).le

/-- The limit as `ϱ → ∞` at `ā_max`; it exceeds the budget of every pair and is below one. -/
theorem limit_facts (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {a ϱ : ℝ} (hw : L.WidePair a ϱ) :
    Tendsto (L.budget θ L.aMax) atTop (𝓝 (L.limit θ)) ∧ L.budget θ a ϱ < L.limit θ ∧ L.limit θ < 1 := by
  have hmax : L.WidePair L.aMax ϱ :=
    ⟨hw.1, hw.2.1.trans hw.2.2.2, fun i => (hw.2.2.1 i).trans_le (by linarith [hw.2.2.2]), le_rfl⟩
  have hdat := wide_cutData h hmax
  have hd := hdat.d0
  have hlim := move_spec (a := L.aMax) rfl rfl hdat (by linarith : 1-L.φ0 < 2*(1-L.φ0)) hθ hθ1
  have hIcc : L.move θ L.aMax (2*(1-L.φ0)) ∈ Icc 0 (1-(1-L.φ0+L.aMax)) := ⟨hlim.1.1.le, hlim.1.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 := cutRoot_tendsto hdat hθ hθ1 hlim (Y := L.move θ L.aMax)
      (fun e he => move_spec (a := L.aMax) rfl rfl hdat he.1 hθ hθ1)
    have h2 := ((shortfall_continuousAt hdat hIcc).tendsto.comp h1).comp (eOf_tendsto hd)
    exact tendsto_const_nhds.sub h2
  · refine lt_of_le_of_lt (b := L.budget θ L.aMax ϱ) ?_ ?_
    · rcases hw.2.2.2.eq_or_lt with h1 | h1
      · rw [← h1]
      · exact (budget_lt_carry h hθ hθ1 hw hmax h1).le
    · have m1 := eOf_mem hd hw.1
      have := (shortfall_lt_of_lt_e hdat m1.1 m1.2 le_rfl hθ hθ1 (move_spec (a := L.aMax) rfl rfl hdat m1.1 hθ hθ1)
        hlim).2
      unfold RecordLaw.budget RecordLaw.limit; linarith
  · have := shortfall_pos hdat hIcc
    unfold RecordLaw.limit; linarith

/-- **Proposition T21.1(iii), the bound over the compatible pairs.** The law comes from a principal equilibrium (of
`E₀`, at `D₀`) and the mass at memory zero is positive. Then compatible pairs exist, the least upper bound of the
post-cut budget over them is the finite limit as `ϱ → ∞` at `ā_max`, and no compatible pair attains it. -/
theorem appendix_T21_1_iii_bound (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {K₀ : ℕ} {E₀ : Economy K₀}
    {D₀ : ℝ} (hg : E₀.Generates L D₀) (hp : E₀.IsPrincipal 1 D₀) (hm : 0 < L.m0) :
    Tendsto (L.budget θ L.aMax) atTop (𝓝 (L.limit θ)) ∧ L.limit θ < 1 ∧
      (∀ ϱ, E₀.sF/E₀.innov D₀ ≤ ϱ → L.Compatible L.aMax ϱ) ∧
      IsLUB {β | ∃ a ϱ, L.Compatible a ϱ ∧ β = L.budget θ a ϱ} (L.limit θ) ∧
      ∀ a ϱ, L.Compatible a ϱ → L.budget θ a ϱ < L.limit θ := by
  obtain ⟨-, hw, -⟩ := hg.identify h
  obtain ⟨t1, -, t3⟩ := limit_facts h hθ hθ1 hw
  have hslope := ((appendix_T21_1_iii_compatible h).1 K₀ E₀ D₀ hg).mp hp
  have hmax0 : 0 < L.aMax := div_pos (mul_pos hm (by linarith [h.φ1])) (by linarith [(aMax_iff (a := 0) h).2.2.1])
  have hcomp (ϱ : ℝ) (hϱ : E₀.sF/E₀.innov D₀ ≤ ϱ) : L.Compatible L.aMax ϱ := by
    have hwide : L.WidePair L.aMax ϱ :=
      ⟨hw.1.trans_le hϱ, hmax0.le, fun i => (hw.2.2.1 i).trans_le (by linarith [hw.2.2.2]), le_rfl⟩
    refine ((appendix_T21_1_iii_compatible h).2 _ _ (wide_candidate h hwide hmax0)).mpr ?_
    exact Paper1Revision95D.appendix_T21_1_iii_closed L.φ0 h.φ1 L.c L.r h.c0 (fun i => (h.r0 i).le) _ _ _ _ hw.1
      hw.2.2.2 hϱ hw.2.2.1 (by linarith [(aMax_iff (a := L.aMax) h).2.1 le_rfl]) hslope
  have hlt (a ϱ : ℝ) (hc : L.Compatible a ϱ) : L.budget θ a ϱ < L.limit θ :=
    (limit_facts h hθ hθ1 (candidate_wide hc.1)).2.1
  refine ⟨t1, t3, hcomp, ⟨?_, fun M hM => ?_⟩, hlt⟩
  · rintro _ ⟨a, ϱ, hc, rfl⟩
    exact (hlt a ϱ hc).le
  · refine le_of_tendsto t1 ?_
    filter_upwards [eventually_ge_atTop (E₀.sF/E₀.innov D₀)] with ϱ hϱ
    exact hM ⟨_, ϱ, hcomp ϱ hϱ, rfl⟩

/-- For a law that comes from a principal equilibrium, compatible pairs exist exactly when there is mass at memory zero,
that is, when `ā₀ > 0` or a group of memory zero is present. -/
theorem compatible_exists_iff (h : L.Valid) {K₀ : ℕ} {E₀ : Economy K₀} {D₀ : ℝ} (hg : E₀.Generates L D₀)
    (hp : E₀.IsPrincipal 1 D₀) : (∃ a ϱ, L.Compatible a ϱ) ↔ 0 < L.m0 := by
  constructor
  · rintro ⟨a, ϱ, hc⟩
    refine lt_of_le_of_ne h.m0 fun h0 => ?_
    have h1 := (le_max_left _ _).trans_lt hc.1.2.1
    have h2 := hc.1.2.2
    have h3 : L.aMax = 0 := by unfold RecordLaw.aMax; rw [← h0, zero_mul, zero_div]
    linarith
  · intro hm
    exact ⟨_, _, (appendix_T21_1_iii_bound h one_half_pos one_half_lt_one hg hp hm).2.2.1 _ le_rfl⟩

/-- **No smaller upper bound follows from the law alone.** The least upper bound of the post-cut budget over all
economies that have the given law at their principal equilibrium, with any number of groups and any dealer
primitives, is the same limit, and none of them attains it. Here the mass at zero may vanish and `ā = 0` is allowed.
-/
theorem appendix_T21_1_iii_bound_economies (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {K₀ : ℕ}
    {E₀ : Economy K₀} {D₀ : ℝ} (hg : E₀.Generates L D₀) (hp : E₀.IsPrincipal 1 D₀) :
    IsLUB {β | ∃ (K' : ℕ) (E : Economy K') (D z : ℝ), E.Generates L D ∧ E.IsPrincipal 1 D ∧ E.IsPrincipal θ z ∧
        β = E.budget θ z} (L.limit θ) ∧
      ∀ (K' : ℕ) (E : Economy K') (D z : ℝ), E.Generates L D → E.IsPrincipal θ z → E.budget θ z < L.limit θ := by
  have hlt (K' : ℕ) (E : Economy K') (D z : ℝ) (hgE : E.Generates L D) (hz : E.IsPrincipal θ z) :
      E.budget θ z < L.limit θ := by
    rw [((appendix_T21_1_iii_reduction h hθ hθ1 hgE).2 z hz).2]
    exact (limit_facts h hθ hθ1 (hgE.identify h).2.1).2.1
  refine ⟨⟨?_, fun B hB => ?_⟩, hlt⟩
  · rintro _ ⟨K', E, D, z, hgE, -, hz, rfl⟩
    exact (hlt K' E D z hgE hz).le
  · obtain ⟨-, hw, -⟩ := hg.identify h
    obtain ⟨t1, -, -⟩ := limit_facts h hθ hθ1 hw
    have hslope := ((appendix_T21_1_iii_compatible h).1 K₀ E₀ D₀ hg).mp hp
    refine le_of_tendsto t1 ?_
    filter_upwards [eventually_ge_atTop (E₀.sF/E₀.innov D₀)] with ϱ hϱ
    have hwide : L.WidePair L.aMax ϱ :=
      ⟨hw.1.trans_le hϱ, hw.2.1.trans hw.2.2.2, fun i => (hw.2.2.1 i).trans_le (by linarith [hw.2.2.2]), le_rfl⟩
    obtain ⟨E, ha, -, -, -, hgE, -, -, -, -, -, -, hr⟩ := appendix_T21_1_iii_candidate h hwide one_pos
    obtain ⟨⟨z, hz⟩, hall⟩ := appendix_T21_1_iii_reduction h hθ hθ1 hgE
    refine hB ⟨K, E, _, z, hgE, ?_, hz, ?_⟩
    · rw [(appendix_T21_1_iii_compatible h).1 K E _ hgE, ha, hr]
      exact Paper1Revision95D.appendix_T21_1_iii_closed L.φ0 h.φ1 L.c L.r h.c0 (fun i => (h.r0 i).le) _ _ _ _ hw.1
        hw.2.2.2 hϱ hw.2.2.1 (by linarith [(aMax_iff (a := L.aMax) h).2.1 le_rfl]) hslope
    · rw [(hall z hz).2, ha, hr]

end Law

/-! ## Examples -/

/-- The law of the example printed after the proposition: `φ_0 = 0.40`, one atom `0.15` at rate `0.20`. -/
noncomputable def exampleLaw : RecordLaw 1 := ⟨1/4, fun _ => 3/20, fun _ => 1/5, 1⟩

theorem exampleLaw_valid : exampleLaw.Valid :=
  ⟨one_pos, fun _ => by norm_num [exampleLaw], fun _ => by norm_num [exampleLaw], fun _ => by norm_num [exampleLaw],
    by norm_num [exampleLaw], by norm_num [exampleLaw, RecordLaw.φ0], by norm_num [exampleLaw]⟩

/-- **The printed example.** The pair `(0.20, 3)` is compatible; `(0.20, 1.1)` is a candidate and is not. -/
theorem example_pairs : exampleLaw.Compatible (1/5) 3 ∧ exampleLaw.Candidate (1/5) (11/10) ∧
    ¬ exampleLaw.Compatible (1/5) (11/10) := by
  have hφ : exampleLaw.φ0 = 2/5 := by norm_num [exampleLaw, RecordLaw.φ0]
  have hsup : (⨆ i, exampleLaw.r i) = 1/5 := by simp [exampleLaw]
  have hc (ϱ : ℝ) (h : 1 < ϱ) : exampleLaw.Candidate (1/5) ϱ := by
    refine ⟨h, ?_, ?_⟩
    · rw [hφ, hsup]; norm_num
    · unfold RecordLaw.aMax; rw [hφ]; norm_num [exampleLaw]
  have hiff := (appendix_T21_1_iii_compatible exampleLaw_valid).2
  refine ⟨(hiff _ _ (hc 3 (by norm_num))).mpr ?_, hc _ (by norm_num), fun hcon => ?_⟩
  · rw [hφ]; norm_num [Paper1Revision95D.rootSlope, exampleLaw]
  · have := (hiff _ _ (hc _ (by norm_num))).mp hcon
    rw [hφ] at this
    norm_num [Paper1Revision95D.rootSlope, exampleLaw] at this

/-- **A law without candidate pairs.** One group of memory `1/5`, carry share zero and no trader of memory zero: the law
`φ_0 = 1/10` comes from a principal equilibrium, but `ā_max = 0`, so no pair meets the printed strict inequality
`0 < ā`. The bound over compatible pairs needs mass at memory zero; `appendix_T21_1_iii_bound_economies` does not. -/
theorem zero_carry_example : ∃ (E : Economy 1) (D : ℝ), E.Admissible ∧ E.IsRoot 1 D ∧ E.IsPrincipal 1 D ∧ E.a = 0 ∧
    ∀ a ϱ, ¬ (lawOf E D).Candidate a ϱ := by
  let L : RecordLaw 1 := ⟨0, fun _ => 1/10, fun _ => 1/5, 1⟩
  have hφ : L.φ0 = 1/10 := by norm_num [L, RecordLaw.φ0]
  have hv : L.Valid := ⟨one_pos, fun _ => by norm_num [L], fun _ => by norm_num [L], fun _ => by norm_num [L],
    le_rfl, by rw [hφ]; norm_num, by norm_num [L]⟩
  have hmax : L.aMax = 0 := by unfold RecordLaw.aMax; simp [L]
  have hw : L.WidePair 0 3 := ⟨by norm_num, le_rfl, fun i => by rw [hφ]; norm_num [L], hmax.ge⟩
  obtain ⟨E, ha, -, -, hr, hg, hmz, hat, -, -, -, -, hϱ⟩ := appendix_T21_1_iii_candidate hv hw one_pos
  refine ⟨E, _, hg.adm, hg.root, ?_, ha, fun a ϱ hc => ?_⟩
  · rw [(appendix_T21_1_iii_compatible hv).1 1 E _ hg, ha, hϱ, hφ]
    norm_num [Paper1Revision95D.rootSlope, L]
  · have h1 := (le_max_left _ _).trans_lt hc.2.1
    have h2 := hc.2.2
    have h3 : (lawOf E (1-L.φ0+0)).aMax = 0 := by
      unfold RecordLaw.aMax lawOf
      simp only
      rw [hmz]; simp [L]
    linarith

end Paper1Revision95G
