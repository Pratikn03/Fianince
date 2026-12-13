import PublicationRevision95g4

/-!
# Paper 1, Revision 95G, part 5: Proposition T21.1(iii) with the corrected definition of a candidate

A candidate is a pair with `ϱ > 1`, `ā ≥ 0` and `max r_i - (1 - φ_0) < ā ≤ ā_max`: a carry share of zero is allowed.
Every clause of part (iii) is proved for this definition, without a condition on the mass `a'` at memory zero.

* `corrected_iii_reduction`, `corrected_iii_candidate`, `corrected_iii_compatible`, `corrected_iii_fold`,
  `corrected_iii_upwards`, `corrected_iii_increasing`, `corrected_iii_bound`.
* `corrected_true_pair`: the pair of the true economy is compatible.
* `corrected_zero_max`: what the statement says when `ā_max = 0`.
-/

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95G

open Paper1Revision90 (dealerFloor)
open Paper1Revision95D (rootSlope)

/-- **A candidate pair, corrected definition**: `ϱ > 1`, `ā ≥ 0`, `max r_i - (1 - φ_0) < ā ≤ ā_max`. -/
def RecordLaw.IsCandidate {K : ℕ} (L : RecordLaw K) (a ϱ : ℝ) : Prop :=
  1 < ϱ ∧ 0 ≤ a ∧ (⨆ i, L.r i)-(1-L.φ0) < a ∧ a ≤ L.aMax

/-- **Compatibility**: a candidate pair for which `D` is the largest root of the dealer equation, in an economy with the
given law. -/
def RecordLaw.IsCompatible {K : ℕ} (L : RecordLaw K) (a ϱ : ℝ) : Prop :=
  L.IsCandidate a ϱ ∧ ∃ (K' : ℕ) (E : Economy K') (D : ℝ), E.Generates L D ∧ E.a = a ∧ E.sF/E.innov D = ϱ ∧
    E.IsPrincipal 1 D

section Corrected

variable {K : ℕ} {L : RecordLaw K}

theorem isCandidate_iff (h : L.Valid) {a ϱ : ℝ} : L.IsCandidate a ϱ ↔ L.WidePair a ϱ := by
  have : Nonempty (Fin K) := ⟨⟨0, h.K0⟩⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun i => ?_, h4⟩
    have := le_ciSup (Set.finite_range L.r).bddAbove i
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := L.r)
    refine ⟨h1, h2, ?_, h4⟩
    rw [← hj]; linarith [h3 j]

/-- **First claim.** The post-cut budget of every economy with the given law, at its principal post-cut root (which
exists), is the value at `(ā, σ_F/σ_e)` of one function fixed by the law and `θ`; the pair is a candidate. -/
theorem corrected_iii_reduction (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {K' : ℕ} {E : Economy K'} {D : ℝ}
    (hg : E.Generates L D) : L.IsCandidate E.a (E.sF/E.innov D) ∧ (∃ z, E.IsPrincipal θ z) ∧
      ∀ z, E.IsPrincipal θ z → E.budget θ z = L.budget θ E.a (E.sF/E.innov D) := by
  obtain ⟨h1, h2⟩ := appendix_T21_1_iii_reduction h hθ hθ1 hg
  exact ⟨(isCandidate_iff h).mpr (hg.identify h).2.1, h1, fun z hz => (h2 z hz).2⟩

/-- **Candidates.** For a candidate pair and every `A > 0` there is an economy with carry share `ā`, risk aversion `A`,
`σ_F = ϱ σ_e` and the given law. `D = 1 - φ_0 + ā` is a root of its dealer equation, above every memory rate and above
`D_min`; the weights are positive and the mass at memory zero is nonnegative. -/
theorem corrected_iii_candidate (h : L.Valid) {a ϱ : ℝ} (hc : L.IsCandidate a ϱ) {A : ℝ} (hA : 0 < A) :
    ∃ E : Economy K, E.a = a ∧ E.A = A ∧ E.sF = ϱ*L.σ ∧ E.r = L.r ∧ E.Generates L (1-L.φ0+a) ∧
      E.sF/E.innov (1-L.φ0+a) = ϱ ∧ E.IsRoot 1 (1-L.φ0+a) ∧ (∀ i, E.r i < 1-L.φ0+a) ∧
      dealerFloor E.a E.A E.sF E.sX < 1-L.φ0+a ∧ (∀ i, 0 < E.w i) ∧ 0 ≤ E.w0 := by
  obtain ⟨E, h1, h2, h3, h4, h5, -, -, h6, h7, h8, h9, h10⟩ :=
    appendix_T21_1_iii_candidate h ((isCandidate_iff h).mp hc) hA
  exact ⟨E, h1, h2, h3, h4, h5, h10, h5.root, h7, h6, h8, h9⟩

/-- **Compatibility.** A candidate is compatible exactly when (eq:rootslope) holds; and then `D` is the largest root in
every economy with the given law and this pair, not only in one. -/
theorem corrected_iii_compatible (h : L.Valid) {a ϱ : ℝ} (hc : L.IsCandidate a ϱ) :
    (L.IsCompatible a ϱ ↔ 0 ≤ rootSlope L.φ0 L.c L.r a ϱ) ∧
      ∀ (K' : ℕ) (E : Economy K') (D : ℝ), E.Generates L D → E.a = a → E.sF/E.innov D = ϱ →
        (E.IsPrincipal 1 D ↔ 0 ≤ rootSlope L.φ0 L.c L.r a ϱ) := by
  have key := (appendix_T21_1_iii_compatible h).1
  refine ⟨⟨?_, fun hs => ?_⟩, fun K' E D hg ha hϱ => by rw [key K' E D hg, ha, hϱ]⟩
  · rintro ⟨-, K', E, D, hg, rfl, rfl, hp⟩
    exact (key K' E D hg).mp hp
  · obtain ⟨E, ha, -, -, -, hg, hϱ, -⟩ := corrected_iii_candidate h hc one_pos
    exact ⟨hc, K, E, _, hg, ha, hϱ, (key K E _ hg).mpr (by rw [ha, hϱ]; exact hs)⟩

/-- **Equality is a fold of `F(·; 1)`.** The left side of (eq:rootslope) is the slope of `F(·; 1)` at `D`. So equality
holds exactly when that slope is zero, and `D` is then still the largest root. -/
theorem corrected_iii_fold (h : L.Valid) {K' : ℕ} {E : Economy K'} {D : ℝ} (hg : E.Generates L D) :
    E.F 1 D = 0 ∧ HasDerivAt (E.F 1) (rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D)) D ∧
      (rootSlope L.φ0 L.c L.r E.a (E.sF/E.innov D) = 0 ↔ deriv (E.F 1) D = 0) ∧
      (deriv (E.F 1) D = 0 → E.IsPrincipal 1 D) := by
  have h1 := (appendix_T21_1_iii_fold h hg).1
  refine ⟨hg.root.2.2, h1, by rw [h1.deriv], fun h0 => ?_⟩
  rw [h1.deriv] at h0
  exact ((appendix_T21_1_iii_compatible h).1 K' E D hg).mpr h0.ge

/-- **Larger pairs.** If a pair is compatible, so is every candidate with a larger `ā` or a larger `ϱ` (or both). -/
theorem corrected_iii_upwards (h : L.Valid) {a a' ϱ ϱ' : ℝ} (hc : L.IsCompatible a ϱ) (hc' : L.IsCandidate a' ϱ')
    (ha : a ≤ a') (hϱ : ϱ ≤ ϱ') : L.IsCompatible a' ϱ' := by
  have hw := (isCandidate_iff h).mp hc.1
  refine (corrected_iii_compatible h hc').1.mpr ?_
  have h1 := (aMax_iff (a := a') h).2.1 hc'.2.2.2
  exact Paper1Revision95D.appendix_T21_1_iii_closed L.φ0 h.φ1 L.c L.r h.c0 (fun i => (h.r0 i).le) a a' ϱ ϱ' hw.1 ha hϱ
    hw.2.2.1 (by linarith) ((corrected_iii_compatible h hc.1).1.mp hc)

/-- **Monotonicity.** Over the compatible pairs the post-cut budget is strictly increasing in `ā` at given `ϱ` and in
`ϱ` at given `ā`. -/
theorem corrected_iii_increasing (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    (∀ ϱ, StrictMonoOn (fun a => L.budget θ a ϱ) {a | L.IsCompatible a ϱ}) ∧
      ∀ a, StrictMonoOn (fun ϱ => L.budget θ a ϱ) {ϱ | L.IsCompatible a ϱ} :=
  ⟨fun _ _ ha _ ha' hlt => budget_lt_carry h hθ hθ1 ((isCandidate_iff h).mp ha.1) ((isCandidate_iff h).mp ha'.1) hlt,
    fun _ _ hϱ _ _ hlt => budget_lt_varrho h hθ hθ1 ((isCandidate_iff h).mp hϱ.1) hlt⟩

/-- **The true pair is compatible**, for every law that comes from a principal equilibrium, `ā = 0` included. -/
theorem corrected_true_pair (h : L.Valid) {K₀ : ℕ} {E₀ : Economy K₀} {D₀ : ℝ} (hg : E₀.Generates L D₀)
    (hp : E₀.IsPrincipal 1 D₀) : L.IsCompatible E₀.a (E₀.sF/E₀.innov D₀) :=
  ⟨(isCandidate_iff h).mpr (hg.identify h).2.1, K₀, E₀, D₀, hg, rfl, rfl, hp⟩

/-- **The bound.** The law comes from a principal equilibrium (of `E₀`, at `D₀`). The pairs `(ā_max, ϱ)` are
compatible for every `ϱ` from the true value on; along them the post-cut budget has a limit below one as `ϱ → ∞`; that
limit is the least upper bound over the compatible pairs, and no compatible pair attains it. There is no condition on
the mass at memory zero. -/
theorem corrected_iii_bound (h : L.Valid) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {K₀ : ℕ} {E₀ : Economy K₀} {D₀ : ℝ}
    (hg : E₀.Generates L D₀) (hp : E₀.IsPrincipal 1 D₀) :
    (∀ ϱ, E₀.sF/E₀.innov D₀ ≤ ϱ → L.IsCompatible L.aMax ϱ) ∧
      Tendsto (L.budget θ L.aMax) atTop (𝓝 (L.limit θ)) ∧ L.limit θ < 1 ∧
      IsLUB {β | ∃ a ϱ, L.IsCompatible a ϱ ∧ β = L.budget θ a ϱ} (L.limit θ) ∧
      ∀ a ϱ, L.IsCompatible a ϱ → L.budget θ a ϱ < L.limit θ := by
  have hc := corrected_true_pair h hg hp
  have hw := (isCandidate_iff h).mp hc.1
  obtain ⟨t1, -, t3⟩ := limit_facts h hθ hθ1 hw
  have hcomp (ϱ : ℝ) (hϱ : E₀.sF/E₀.innov D₀ ≤ ϱ) : L.IsCompatible L.aMax ϱ :=
    corrected_iii_upwards h hc ((isCandidate_iff h).mpr ⟨hw.1.trans_le hϱ, hw.2.1.trans hw.2.2.2,
      fun i => (hw.2.2.1 i).trans_le (by linarith [hw.2.2.2]), le_rfl⟩) hw.2.2.2 hϱ
  have hlt (a ϱ : ℝ) (hc : L.IsCompatible a ϱ) : L.budget θ a ϱ < L.limit θ :=
    (limit_facts h hθ hθ1 ((isCandidate_iff h).mp hc.1)).2.1
  refine ⟨hcomp, t1, t3, ⟨?_, fun M hM => ?_⟩, hlt⟩
  · rintro _ ⟨a, ϱ, hc, rfl⟩
    exact (hlt a ϱ hc).le
  · refine le_of_tendsto t1 ?_
    filter_upwards [eventually_ge_atTop (E₀.sF/E₀.innov D₀)] with ϱ hϱ
    exact hM ⟨_, ϱ, hcomp ϱ hϱ, rfl⟩

/-- **The case `ā_max = 0`.** It occurs exactly when there is no mass at memory zero. Every candidate then has `ā =
0`, and the law fixes the carry share: every economy with this law has `ā = 0`. The statements in `ā` are empty, and
the bound of `corrected_iii_bound` is the limit as `ϱ → ∞` at `ā = 0`. -/
theorem corrected_zero_max (h : L.Valid) :
    (L.aMax = 0 ↔ L.m0 = 0) ∧ (L.aMax = 0 → (∀ a ϱ, L.IsCandidate a ϱ → a = 0) ∧
      ∀ (K' : ℕ) (E : Economy K') (D : ℝ), E.Generates L D → E.a = 0) := by
  have h1 := (aMax_iff (a := 0) h).2.2.1
  have hcand (h0 : L.aMax = 0) (a ϱ : ℝ) (hc : L.IsCandidate a ϱ) : a = 0 :=
    le_antisymm (hc.2.2.2.trans_eq h0) hc.2.1
  refine ⟨⟨fun h0 => ?_, fun h0 => by unfold RecordLaw.aMax; rw [h0, zero_mul, zero_div]⟩, fun h0 => ⟨hcand h0, ?_⟩⟩
  · unfold RecordLaw.aMax at h0
    have h2 := (div_eq_zero_iff.mp h0).resolve_right (by linarith)
    exact (mul_eq_zero.mp h2).resolve_right (by linarith [h.φ1])
  · exact fun K' E D hg => hcand h0 _ _ ((isCandidate_iff h).mpr (hg.identify h).2.1)

end Corrected

/-- The case `ā_max = 0` occurs for the law of a principal equilibrium, and there the corrected definition has
compatible pairs. -/
theorem corrected_zero_carry_example : ∃ (E : Economy 1) (D : ℝ), E.Admissible ∧ E.IsPrincipal 1 D ∧ E.a = 0 ∧
    (lawOf E D).aMax = 0 ∧ (lawOf E D).IsCompatible 0 (E.sF/E.innov D) := by
  obtain ⟨E, D, hadm, hroot, hp, ha, hno⟩ := zero_carry_example
  obtain ⟨hv, hg⟩ := lawOf_valid hadm hroot
  have hc := corrected_true_pair hv hg hp
  rw [ha] at hc
  refine ⟨E, D, hadm, hp, ha, ?_, hc⟩
  by_contra hne
  have h0 := (aMax_iff (a := 0) hv).2.2.2
  have hw := (isCandidate_iff hv).mp hc.1
  refine hno (lawOf E D).aMax (E.sF/E.innov D) (wide_candidate hv ⟨hw.1, h0, fun i => ?_, le_rfl⟩
    (lt_of_le_of_ne h0 (Ne.symm hne)))
  linarith [hw.2.2.1 i]

end Paper1Revision95G
