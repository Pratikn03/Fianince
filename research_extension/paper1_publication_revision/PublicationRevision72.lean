import PublicationRevision62
import CurrentProofs.Paper1PronyUpper
import CurrentProofs.Paper1GeneralLevel
import CurrentProofs.Paper1Tagged

/-!
# Paper 1, revision 72: Theorem S5.3(i) (`thm:discvalue`), the two-sided count and ratio for weights

Online Supplement, Theorem `thm:discvalue`(i): "to recover the weights to a fixed accuracy smaller than half the
weight difference between the [hard pair] economies, `c ≤ N_t ≤ C`, so `N_p / N_t ≍ (Δη)^-(4K-2)`."

Earlier revisions prove the lower bound on the price-only count and the upper bound on the tagged count. The
registers listed "composing the upper bounds into the two-sided ratio" as proved on paper only: no Lean statement
said that some procedure recovers the weights from prices at `C (Δη)^-(4K-2)` experiments. This file proves it and
composes the four bounds.

* `RecoversAny`: some procedure, measurable or not, recovers the weights over a class; its failure set has (outer)
  probability at most `α`. `recoversAny_of_recoversWeights`: the measurable procedures of Revision 62 are a
  special case.
* `any_recovery_decides`: a procedure that recovers on two populations whose first weights differ by more than
  `2 tol` yields a measurable test between their records with both errors at most `α`.
* `price_only_any_lower`: so every procedure needs `N ≥ c (Δη)^-(4K-2)` on a class that contains the hard pair.
* `priceClass`: the rich class of Theorem `prop:esprit` as a set of pairs (merged weights in memory order, price
  impulse response).
* `pronyEst`: Prony's method applied to the averaged taps `1, …, 2K` of the record.
* `price_only_recovers`: there is `e₀ > 0`, depending only on the class and the accuracy, such that Prony's method
  recovers every weight within `tol` with probability at least `1 - α` over the whole class as soon as
  `2 σ² log(2K/α) ≤ N e₀² (Δη)^(4K-2)`.
* `thm_discvalue_i_price_two_sided`: both bounds for the same class.
* `TaggedRecoversRF`, `tagged_recovers_rf`, `minTaggedCountRF_spec`: the tagged count is at least one and at most
  `⌈K σ_f² / (κ² tol² β)⌉`, whatever the memory rates.
* `thm_discvalue_i_ratio`: for the least counts, `c (Δη)^-(4K-2) ≤ N_p / N_t ≤ C (Δη)^-(4K-2) + 1`.
-/

namespace Paper1Revision72

open MeasureTheory ProbabilityTheory Finset CurrentMM Paper1Revision52 Paper1Revision62
open scoped ENNReal NNReal

/-! ### Procedures that need not be measurable -/

/-- Some procedure recovers the group weights over the class `P`: a function of the record (no measurability is
asked) whose failure set, the records at which some weight is missed by more than `tol`, has probability at most
`α` under every population of `P`. For a set that is not measurable the probability is the outer probability. -/
def RecoversAny (N T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : Prop :=
  ∃ est : ObservationRecord (N * T) → Fin (L + 1) → ℝ,
    ∀ p ∈ P, tapLaw N T p.2 σ2 (recoverEvent est p.1 tol)ᶜ ≤ ENNReal.ofReal α

/-- The measurable procedures of Revision 62 are procedures in the sense of `RecoversAny`. -/
theorem recoversAny_of_recoversWeights {N T L : ℕ} {σ2 : ℝ≥0} {tol α : ℝ}
    {P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))} (h : RecoversWeights N T L σ2 tol α P) :
    RecoversAny N T L σ2 tol α P := by
  obtain ⟨est, hest, hall⟩ := h
  refine ⟨est, fun p hp => ?_⟩
  have hm := measurableSet_recoverEvent est p.1 tol hest
  have h1 := hall p hp
  have h2 : (tapLaw N T p.2 σ2).real (recoverEvent est p.1 tol)ᶜ ≤ α := by
    rw [measureReal_compl hm, probReal_univ]; linarith
  calc tapLaw N T p.2 σ2 (recoverEvent est p.1 tol)ᶜ
      = ENNReal.ofReal ((tapLaw N T p.2 σ2).real (recoverEvent est p.1 tol)ᶜ) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal h2

/-- **Recovery decides, for any procedure.** If a procedure misses the weights `vA` by more than `tol` with
probability at most `α₀` under `μA`, and the weights `vB` likewise under `μB`, and the first weights differ by more
than `2 tol`, then there is a measurable test with both error probabilities at most `α₀`. -/
theorem any_recovery_decides {X : Type*} [MeasurableSpace X] (μA μB : Measure X) {L : ℕ}
    (est : X → Fin (L + 1) → ℝ) (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hα₀ : 0 ≤ α₀)
    (hgap : 2 * tol < vA 0 - vB 0)
    (hA : μA {x | ∀ i, |est x i - vA i| ≤ tol}ᶜ ≤ ENNReal.ofReal α₀)
    (hB : μB {x | ∀ i, |est x i - vB i| ≤ tol}ᶜ ≤ ENNReal.ofReal α₀) :
    ∃ S : Set X, MeasurableSet S ∧ μA.real S ≤ α₀ ∧ μB.real Sᶜ ≤ α₀ := by
  refine ⟨(toMeasurable μB {x | ∀ i, |est x i - vB i| ≤ tol}ᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · have hsub : (toMeasurable μB {x | ∀ i, |est x i - vB i| ≤ tol}ᶜ)ᶜ ⊆ {x | ∀ i, |est x i - vA i| ≤ tol}ᶜ := by
      intro x hx hxA
      have hxB : x ∈ {x | ∀ i, |est x i - vB i| ≤ tol} := by
        by_contra hnot
        exact hx (subset_toMeasurable μB _ hnot)
      have h1 : |est x 0 - vA 0| ≤ tol := hxA 0
      have h2 : |est x 0 - vB 0| ≤ tol := hxB 0
      have h3 := abs_le.mp h1
      have h4 := abs_le.mp h2
      linarith
    have h1 : μA (toMeasurable μB {x | ∀ i, |est x i - vB i| ≤ tol}ᶜ)ᶜ ≤ ENNReal.ofReal α₀ :=
      (measure_mono hsub).trans hA
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hα₀ h1
  · rw [compl_compl, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hα₀ ?_
    rw [measure_toMeasurable]
    exact hB

/-- **Every price-only procedure needs `N ≥ c (Δη)^-(4K-2)`.** `K = L + 1` groups, the binomial-grid hard pair
with memories `c + d·(grid nodes)`, reset experiments of depth `T` with `N(0, σ²)` noise per tap. If the class `P`
contains both members and some procedure, measurable or not, recovers the weights within `tol`, less than half the
gap between the members' first weights, with probability `1 - α₀` on `P`, then
`4 σ² (1 - 2α₀)² ≤ N T (2 W 2^T d^(2K-1) G)²`. -/
theorem price_only_any_lower (L : ℕ) (a κ c d W H : ℝ) (N T : ℕ) (q rate q' rate' : Fin (L + 1) → ℝ)
    (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), q i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), q' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (hh' : ∀ t, t < T → |actualCohortImpulse a κ q' rate' t| ≤ H)
    (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hα0 : 0 ≤ α₀) (hα : α₀ ≤ 1 / 2) (hgap : 2 * tol < vA 0 - vB 0)
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (vA, actualCohortImpulse a κ q rate) ∈ P) (hPB : (vB, actualCohortImpulse a κ q' rate') ∈ P)
    (hrec : RecoversAny N T L σ2 tol α₀ P) :
    4 * (σ2 : ℝ) * (1 - 2 * α₀) ^ 2 ≤
      N * T * ((2 * W * 2 ^ T * d ^ (2 * L + 1)) * p1GapConst a |κ| W H T) ^ 2 := by
  obtain ⟨est, hall⟩ := hrec
  obtain ⟨Sset, hSm, h1, h2⟩ := any_recovery_decides (tapLaw N T (actualCohortImpulse a κ q rate) σ2)
    (tapLaw N T (actualCohortImpulse a κ q' rate') σ2) est vA vB tol α₀ hα0 hgap (hall _ hPA) (hall _ hPB)
  have h := p1_thm_kcohort_lower_bound_every_K_general L a κ c d W H N T q rate q' rate' σ2 hσ hc hd hcd hH hW
    hr hr' hq hq' hh' α₀ α₀ (by linarith) Sset hSm h1 h2
  have e : 1 - α₀ - α₀ = 1 - 2 * α₀ := by ring
  rwa [e] at h

/-! ### The class and Prony's method on the record -/

/-- The rich class of Theorem `prop:esprit`, as pairs (merged weights in memory order, price impulse response):
memories `r_c + Δ s_i` with `s ∈ S`, weights in `[ω_min, ω_max]`, and the response of the closed loop with known
`(a, κ)`. -/
def priceClass (L : ℕ) (a κ : ℝ) (S : Set (Fin (L + 1) → ℝ)) (ωmin ωmax rc Δ : ℝ) :
    Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)) :=
  {p | ∃ s ∈ S, (∀ i, p.1 i ∈ Set.Icc ωmin ωmax) ∧ p.2 0 = κ ∧
    ∀ t, p.2 (t + 1) = a * p.2 t + κ * ∑ j ∈ range (t + 1), (∑ i, p.1 i * (rc + Δ * s i) ^ j) * p.2 (t - j)}

/-- A cohort economy with merged weights `w` and memories `r_c + Δ s_i`, `s ∈ S`, belongs to the class. -/
theorem impulse_mem_priceClass (L : ℕ) (a κ : ℝ) (S : Set (Fin (L + 1) → ℝ)) (ωmin ωmax rc Δ : ℝ)
    (w s q rate : Fin (L + 1) → ℝ) (hs : s ∈ S) (hw : ∀ i, w i ∈ Set.Icc ωmin ωmax)
    (hr : ∀ i, 1 - rate i = rc + Δ * s i) (hq : ∀ i, q i * rate i = w i) :
    (w, actualCohortImpulse a κ q rate) ∈ priceClass L a κ S ωmin ωmax rc Δ := by
  refine ⟨s, hs, hw, p1_impulse_zero a κ q rate, fun t => ?_⟩
  have hk : ∀ m, cohortKernel q rate m = ∑ i, w i * (rc + Δ * s i) ^ m := fun m => by
    unfold cohortKernel
    exact Finset.sum_congr rfl fun i _ => by rw [hq i, hr i]
  show actualCohortImpulse a κ q rate (t + 1) = a * actualCohortImpulse a κ q rate t +
    κ * ∑ j ∈ range (t + 1), (∑ i, w i * (rc + Δ * s i) ^ j) * actualCohortImpulse a κ q rate (t - j)
  rw [p1_impulse_closed_loop_recursion]
  simp only [hk]

/-- The average over the `N` experiments of tap `t` of the record. -/
noncomputable def tapMean (N T t : ℕ) : ObservationRecord (N * T) → ℝ :=
  linEstimate N T (fun s => if s = t then 1 else 0)

/-- **Gaussian error of an averaged tap**: `P(|h̄_t - h_t| ≥ ε) ≤ exp(-N ε²/(2σ²))` for `t < T`. -/
theorem tapMean_tail (N T : ℕ) (hN : 0 < N) (k : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (t : ℕ) (ht : t < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (tapLaw N T k σ2).real {x | ε ≤ |tapMean N T t x - k t|} ≤ Real.exp (-((N : ℝ) * ε ^ 2) / (2 * σ2)) := by
  have hsum1 : ∑ s ∈ range T, (if s = t then (1 : ℝ) else 0) * k s = k t := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, ht, ↓reduceIte]
  have hsum2 : ∑ s ∈ range T, (if s = t then (1 : ℝ) else 0) ^ 2 = 1 := by
    have e : ∀ s, (if s = t then (1 : ℝ) else 0) ^ 2 = if s = t then 1 else 0 := fun s => by
      by_cases hst : s = t <;> simp [hst]
    simp only [e, Finset.sum_ite_eq', Finset.mem_range, ht, ↓reduceIte]
  have h := linEstimate_tail N T hN k (fun s => if s = t then 1 else 0) σ2 hσ (by rw [hsum2]; exact one_pos) hε
  rw [hsum1, hsum2, mul_one] at h
  exact h

/-- The weights of the ordered representation that matches the estimated moments, when one exists; zero
otherwise. By `CurrentMM.p1_prony_polynomial` this is what Prony's method computes. -/
noncomputable def pronyWeights (K : ℕ) (a κ rc Δ : ℝ) (hhat : ℕ → ℝ) : Fin K → ℝ :=
  open Classical in
  if h : ∃ x : PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧
      momentMap K x = pronyMomentEstimate K a κ rc Δ hhat
  then (Classical.choose h).2 else 0

/-- Prony's method on the record: the first tap is the known `κ`, later taps are averaged over the experiments. -/
noncomputable def pronyEst (N T L : ℕ) (a κ rc Δ : ℝ) (x : ObservationRecord (N * T)) : Fin (L + 1) → ℝ :=
  pronyWeights (L + 1) a κ rc Δ (fun t => if t = 0 then κ else tapMean N T t x)

/-- **The price-only upper bound of Theorem `thm:discvalue`(i).** On the rich class there is `e₀ > 0`, depending
only on the class and on the accuracy `tol`, such that for every spacing `Δ`, noise variance `σ²` and level `α`:
if `2 σ² log(2K/α) ≤ N e₀² Δ^(4K-2)`, then Prony's method on `N` reset experiments of depth `T > 2K` recovers every
merged weight within `tol`, with probability at least `1 - α`, under every population of the class. -/
theorem price_only_recovers (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc : |rc| < 1)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ e₀ > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - |rc| → ∀ (N T : ℕ) (σ2 : ℝ≥0) (α : ℝ),
      0 < N → 2 * (L + 1) < T → σ2 ≠ 0 → 0 < α →
      2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) ≤ N * (e₀ * Δ ^ (2 * (L + 1) - 1)) ^ 2 →
      RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) := by
  obtain ⟨c₁, hc₁, Lc, hLc, C, hC0, hdet⟩ :=
    p1_prony_deterministic (K := L + 1) a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax hωmin hωle rc hrc
  have h2K : (0 : ℝ) < 2 ^ (2 * (L + 1)) := by positivity
  have hMpos : 0 < 2 ^ (2 * (L + 1)) * (C + 1) := by positivity
  refine ⟨min 1 (min (c₁ / (2 ^ (2 * (L + 1)) * (C + 1))) (tol / (Lc * (2 ^ (2 * (L + 1)) * (C + 1))))),
    by positivity, ?_⟩
  intro Δ hΔ0 hΔ1 N T σ2 α hN hT hσ hα hNbig
  set M : ℝ := 2 ^ (2 * (L + 1)) * (C + 1) with hM
  set e₀ : ℝ := min 1 (min (c₁ / M) (tol / (Lc * M))) with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀1 : e₀ ≤ 1 := min_le_left _ _
  have he₀c : e₀ ≤ c₁ / M := (min_le_right _ _).trans (min_le_left _ _)
  have he₀t : e₀ ≤ tol / (Lc * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hΔle1 : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  set D : ℝ := Δ ^ (2 * (L + 1) - 1) with hD
  have hD0 : 0 < D := pow_pos hΔ0 _
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ0.le hΔle1
  set e : ℝ := e₀ * D with he
  have he0 : 0 < e := mul_pos he₀pos hD0
  have he1 : e ≤ 1 := by
    have := mul_le_mul he₀1 hD1 hD0.le zero_le_one
    linarith
  have hδeq : 2 ^ (2 * (L + 1)) * (C * e) * D⁻¹ = 2 ^ (2 * (L + 1)) * C * e₀ := by
    rw [he]; field_simp
  have hδM : 2 ^ (2 * (L + 1)) * C * e₀ ≤ M * e₀ := by
    rw [hM]; nlinarith [mul_pos h2K he₀pos]
  have hδc : M * e₀ ≤ c₁ := by
    have := (le_div_iff₀ hMpos).mp he₀c
    linarith
  have hδt : Lc * (M * e₀) ≤ tol := by
    have := (le_div_iff₀ (mul_pos hLc hMpos)).mp he₀t
    linarith
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have hKr : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
  refine ⟨pronyEst N T L a κ rc Δ, ?_⟩
  rintro ⟨ω, h⟩ ⟨s, hs, hω, h0, hrec⟩
  have hsub : (recoverEvent (pronyEst N T L a κ rc Δ) ω tol)ᶜ ⊆
      ⋃ t ∈ Finset.Icc 1 (2 * (L + 1)), {x | e ≤ |tapMean N T t x - h t|} := by
    intro x hx
    by_contra hxB
    apply hx
    have hclose : ∀ t ≤ 2 * (L + 1), |(fun t => if t = 0 then κ else tapMean N T t x) t - h t| ≤ e := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h0' : h 0 = κ := h0
        simp only [↓reduceIte, h0', sub_self, abs_zero]
        exact he0.le
      · simp only [ht0, ↓reduceIte]
        by_contra hgt
        apply hxB
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
        exact ⟨t, ⟨Nat.one_le_iff_ne_zero.mpr ht0, ht⟩, le_of_lt (not_le.mp hgt)⟩
    obtain ⟨hex, huniq⟩ := hdet Δ hΔ0 hΔ1 s hs ω hω h h0 hrec
      (fun t => if t = 0 then κ else tapMean N T t x) e he0.le he1 hclose (by rw [hδeq]; exact hδM.trans hδc)
    have hval : pronyEst N T L a κ rc Δ x = (Classical.choose hex).2 := by
      unfold pronyEst pronyWeights
      split
      · rfl
      · exact absurd hex ‹_›
    obtain ⟨hm, hw, hf⟩ := Classical.choose_spec hex
    intro i
    rw [hval]
    refine (huniq _ hm hw hf i).trans ?_
    rw [hδeq]
    exact (mul_le_mul_of_nonneg_left hδM hLc.le).trans hδt
  have hexp : Real.exp (-((N : ℝ) * e ^ 2) / (2 * σ2)) ≤ α / (2 * ((L : ℝ) + 1)) := by
    have hlog : Real.log (2 * ((L : ℝ) + 1) / α) ≤ (N : ℝ) * e ^ 2 / (2 * σ2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-((N : ℝ) * e ^ 2) / (2 * σ2)) ≤ Real.exp (-Real.log (2 * ((L : ℝ) + 1) / α)) := by
          rw [Real.exp_le_exp, neg_div]; linarith
      _ = α / (2 * ((L : ℝ) + 1)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hmeasB : (tapLaw N T h σ2).real (⋃ t ∈ Finset.Icc 1 (2 * (L + 1)), {x | e ≤ |tapMean N T t x - h t|}) ≤
      α := by
    calc (tapLaw N T h σ2).real (⋃ t ∈ Finset.Icc 1 (2 * (L + 1)), {x | e ≤ |tapMean N T t x - h t|})
        ≤ ∑ t ∈ Finset.Icc 1 (2 * (L + 1)), (tapLaw N T h σ2).real {x | e ≤ |tapMean N T t x - h t|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc 1 (2 * (L + 1)), α / (2 * ((L : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht' := Finset.mem_Icc.mp ht
          exact (tapMean_tail N T hN h σ2 hσ t (by omega) he0.le).trans hexp
      _ = α := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          field_simp
  calc tapLaw N T h σ2 (recoverEvent (pronyEst N T L a κ rc Δ) ω tol)ᶜ
      ≤ tapLaw N T h σ2 (⋃ t ∈ Finset.Icc 1 (2 * (L + 1)), {x | e ≤ |tapMean N T t x - h t|}) :=
        measure_mono hsub
    _ = ENNReal.ofReal ((tapLaw N T h σ2).real
          (⋃ t ∈ Finset.Icc 1 (2 * (L + 1)), {x | e ≤ |tapMean N T t x - h t|})) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hmeasB

/-! ### Both bounds on the price-only count -/

/-- **Theorem `thm:discvalue`(i), the price-only count from both sides.** On a rich class that contains the
binomial-grid hard pair, with reset experiments of depth `T > 2K`, there are `e₀ > 0` and `C_low ≥ 0`, depending on
the class, the accuracy and `T` but not on the spacing `Δ`, the noise or the level, such that:
every procedure that recovers the weights needs `4 σ² (1 - 2α)² ≤ C_low N Δ^(4K-2)`, and Prony's method recovers
them as soon as `2 σ² log(2K/α) ≤ N e₀² Δ^(4K-2)`. -/
theorem thm_discvalue_i_price_two_sided (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc0 : 0 ≤ rc) (hrc1 : rc < 1)
    (W : ℝ) (hW : 0 < W) (hSA : pairNodeA L ∈ S) (hSB : pairNodeB L ∈ S)
    (hwA : ∀ i, pairWeightA L W i ∈ Set.Icc ωmin ωmax) (hwB : ∀ i, pairWeightB L W i ∈ Set.Icc ωmin ωmax)
    (tol : ℝ) (htol : 0 < tol) (hgap : tol < L * W / 4 ^ L) (T : ℕ) (hT : 2 * (L + 1) < T) :
    ∃ e₀ > 0, ∃ Clow ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ < 1 - rc → ∀ (σ2 : ℝ≥0) (α : ℝ), σ2 ≠ 0 → 0 < α → α ≤ 1 / 2 →
      (∀ N : ℕ, RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) →
        4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤ Clow * N * Δ ^ (4 * L + 2)) ∧
      (∀ N : ℕ, 0 < N → 2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) ≤ N * e₀ ^ 2 * Δ ^ (4 * L + 2) →
        RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ)) := by
  have habs : |rc| = rc := abs_of_nonneg hrc0
  obtain ⟨e₀, he₀, hup⟩ := price_only_recovers L a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax hωmin hωle rc
    (by rw [habs]; exact hrc1) tol htol
  have hA0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * ωmax := by
    have := hωmin.le.trans hωle
    positivity
  obtain ⟨H, hH0, hHbd⟩ := p1_response_bound a κ (((L + 1 : ℕ) : ℝ) * ωmax) hA0 T
  refine ⟨e₀, he₀, T * (2 * W * 2 ^ T * p1GapConst a |κ| W H T) ^ 2, by positivity, ?_⟩
  intro Δ hΔ0 hΔ1 σ2 α hσ hα0 hα
  have hpowe : 2 * (L + 1) - 1 = 2 * L + 1 := by omega
  refine ⟨fun N hrec => ?_, fun N hN hNbig => ?_⟩
  · -- the hard pair as cohort economies
    have hnodeA : ∀ i : Fin (L + 1), |pairNodeA L i| ≤ 1 := fun i =>
      p1_gridNode_abs_le L _ (by have := i.isLt; omega)
    have hnodeB : ∀ i : Fin (L + 1), |pairNodeB L i| ≤ 1 := fun i =>
      p1_gridNode_abs_le L _ (by have := i.isLt; omega)
    have hrateA : ∀ i : Fin (L + 1), 0 < 1 - (rc + Δ * pairNodeA L i) := fun i => by
      have h2 : Δ * pairNodeA L i ≤ Δ * 1 := mul_le_mul_of_nonneg_left (abs_le.mp (hnodeA i)).2 hΔ0.le
      linarith
    have hrateB : ∀ i : Fin (L + 1), 0 < 1 - (rc + Δ * pairNodeB L i) := fun i => by
      have h2 : Δ * pairNodeB L i ≤ Δ * 1 := mul_le_mul_of_nonneg_left (abs_le.mp (hnodeB i)).2 hΔ0.le
      linarith
    set rateA : Fin (L + 1) → ℝ := fun i => 1 - (rc + Δ * pairNodeA L i) with hrateAdef
    set rateB : Fin (L + 1) → ℝ := fun i => 1 - (rc + Δ * pairNodeB L i) with hrateBdef
    set qA : Fin (L + 1) → ℝ := fun i => pairWeightA L W i / rateA i with hqAdef
    set qB : Fin (L + 1) → ℝ := fun i => pairWeightB L W i / rateB i with hqBdef
    have hrA : ∀ i, 1 - rateA i = rc + Δ * pairNodeA L i := fun i => by rw [hrateAdef]; ring
    have hrB : ∀ i, 1 - rateB i = rc + Δ * pairNodeB L i := fun i => by rw [hrateBdef]; ring
    have hqA : ∀ i, qA i * rateA i = pairWeightA L W i := fun i => div_mul_cancel₀ _ (hrateA i).ne'
    have hqB : ∀ i, qB i * rateB i = pairWeightB L W i := fun i => div_mul_cancel₀ _ (hrateB i).ne'
    have hPA := impulse_mem_priceClass L a κ S ωmin ωmax rc Δ (pairWeightA L W) (pairNodeA L) qA rateA hSA hwA
      hrA hqA
    have hPB := impulse_mem_priceClass L a κ S ωmin ωmax rc Δ (pairWeightB L W) (pairNodeB L) qB rateB hSB hwB
      hrB hqB
    -- a bound on the second member's response that does not depend on the spacing
    have hkB : ∀ j, |cohortKernel qB rateB j| ≤ ((L + 1 : ℕ) : ℝ) * ωmax := by
      intro j
      rw [p1_cohortKernel_eq_mgKernel qB rateB (pairNodeB L) rc Δ hrB]
      refine p1_mg_kernel_abs_le univ _ (pairNodeB L) rc Δ _ j hrc0 hΔ0.le (by linarith)
        (fun i _ => by rw [hqB i]; exact hωmin.le.trans (hwB i).1) (fun i _ => hnodeB i) ?_
      calc ∑ i, qB i * rateB i ≤ ∑ _i : Fin (L + 1), ωmax :=
            Finset.sum_le_sum fun i _ => by rw [hqB i]; exact (hwB i).2
        _ = ((L + 1 : ℕ) : ℝ) * ωmax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hh' : ∀ t, t < T → |actualCohortImpulse a κ qB rateB t| ≤ H := fun t ht =>
      hHbd (cohortKernel qB rateB) (actualCohortImpulse a κ qB rateB) (p1_impulse_zero a κ qB rateB)
        (p1_impulse_closed_loop_recursion a κ qB rateB) hkB t ht.le
    have hgap' : 2 * tol < pairWeightA L W 0 - pairWeightB L W 0 := by
      rw [pair_weight_gap]
      have e : 2 * (L : ℝ) * W / 4 ^ L = 2 * (L * W / 4 ^ L) := by ring
      linarith
    have h := price_only_any_lower L a κ rc Δ W H N T qA rateA qB rateB σ2 hσ hrc0 hΔ0.le (by linarith) hH0
      hW.le hrA hrB hqA hqB hh' (pairWeightA L W) (pairWeightB L W) tol α hα0.le hα hgap' _ hPA hPB hrec
    calc 4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2
        ≤ N * T * ((2 * W * 2 ^ T * Δ ^ (2 * L + 1)) * p1GapConst a |κ| W H T) ^ 2 := h
      _ = T * (2 * W * 2 ^ T * p1GapConst a |κ| W H T) ^ 2 * N * Δ ^ (4 * L + 2) := by ring
  · refine hup Δ hΔ0 (by rw [habs]; exact hΔ1.le) N T σ2 α hN hT hσ hα0 ?_
    have e : (e₀ * Δ ^ (2 * (L + 1) - 1)) ^ 2 = e₀ ^ 2 * Δ ^ (4 * L + 2) := by
      rw [hpowe]; ring
    rw [e]
    linarith

/-! ### The tagged count and the ratio -/

/-- Experiments needed from prices alone: the least positive `N` at which some procedure recovers the weights. -/
noncomputable def minPriceCount (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℕ :=
  sInf {N | 0 < N ∧ RecoversAny N T L σ2 tol α P}

/-- Tagged recovery in reset experiments: some function of the tagged record (each group's first-period flow in
`N` experiments, with `N(0, σ_f²)` noise) misses a merged weight by more than `tol` with probability at most `β`,
under every cohort economy with known `(a, κ)`, whatever its memory rates. -/
def TaggedRecoversRF (K N : ℕ) (a κ : ℝ) (vf : ℝ≥0) (tol β : ℝ) : Prop :=
  ∃ est : (Fin K → Fin N → ℝ) → Fin K → ℝ, ∀ q rate : Fin K → ℝ,
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N =>
        gaussianReal (q i * cohortImpulseMemory a κ q rate i 0) vf)
      {x | ¬ ∀ i, |est x i - q i * rate i| ≤ tol} ≤ ENNReal.ofReal β

/-- The tagged estimate `(mean flow)/κ` recovers all `K` weights once `K σ_f² ≤ N κ² tol² β`. -/
theorem tagged_recovers_rf (K N : ℕ) (hN : 0 < N) (a κ : ℝ) (hκ : κ ≠ 0) (vf : ℝ≥0) (tol β : ℝ)
    (htol : 0 < tol) (hsize : K * (vf : ℝ) ≤ N * κ ^ 2 * tol ^ 2 * β) : TaggedRecoversRF K N a κ vf tol β := by
  refine ⟨fun x i => (∑ e, x i e) / N / κ, fun q rate => ?_⟩
  have h := p1_thm_tagged_recovery_all_classes N hN a κ hκ q rate vf tol htol
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hpos : 0 < (N : ℝ) * κ ^ 2 * tol ^ 2 := by positivity
  refine (measure_mono ?_).trans (h.trans ?_)
  · intro x hx
    have hx' : ¬ ∀ i, |(∑ e, x i e) / N / κ - q i * rate i| ≤ tol := hx
    rw [not_forall] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact Set.mem_iUnion.mpr ⟨i, (not_le.mp hi).le⟩
  · calc (K : ℝ≥0∞) * ENNReal.ofReal (vf / (N * κ ^ 2 * tol ^ 2))
        = ENNReal.ofReal (K * (vf / (N * κ ^ 2 * tol ^ 2))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal β := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ hpos]
          linarith

/-- Experiments needed with tags: the least positive `N` at which the tagged record recovers the weights. -/
noncomputable def minTaggedCountRF (K : ℕ) (a κ : ℝ) (vf : ℝ≥0) (tol β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRecoversRF K N a κ vf tol β}

/-- `1 ≤ N_t ≤ ⌈K σ_f² / (κ² tol² β)⌉`: the tagged count is bounded by a number free of the memory rates. -/
theorem minTaggedCountRF_spec (K : ℕ) (hK : 0 < K) (a κ : ℝ) (hκ : κ ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (tol β : ℝ) (htol : 0 < tol) (hβ : 0 < β) :
    0 < minTaggedCountRF K a κ vf tol β ∧
      minTaggedCountRF K a κ vf tol β ≤ ⌈K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hvpos : (0 : ℝ) < vf := by positivity
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hx : 0 < K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β) := by positivity
  have hN0pos : 0 < ⌈K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ := Nat.ceil_pos.mpr hx
  have hrec : TaggedRecoversRF K ⌈K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ a κ vf tol β := by
    refine tagged_recovers_rf K _ hN0pos a κ hκ vf tol β htol ?_
    have h1 : K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β) ≤ ⌈K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hne : {N | 0 < N ∧ TaggedRecoversRF K N a κ vf tol β}.Nonempty := ⟨_, hN0pos, hrec⟩
  exact ⟨(Nat.sInf_mem hne).1, Nat.sInf_le ⟨hN0pos, hrec⟩⟩

/-- **Theorem `thm:discvalue`(i): the ratio from both sides.** On a rich class that contains the binomial-grid
hard pair, with `N_p` the least number of reset experiments at which some price-only procedure recovers the
weights within `tol` at level `1 - α`, and `N_t` the least number at which the tagged record does at level
`1 - β`: `1 ≤ N_t ≤ ⌈K σ_f²/(κ² tol² β)⌉`, and
`c Δ^-(4K-2) ≤ N_p / N_t ≤ C Δ^-(4K-2) + 1`, with `c = 4σ²(1-2α)²/(C_low ⌈K σ_f²/(κ² tol² β)⌉)` and
`C = 2σ² log(2K/α)/e₀²`; `e₀` and `C_low` do not depend on `Δ`. -/
theorem thm_discvalue_i_ratio (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc0 : 0 ≤ rc) (hrc1 : rc < 1)
    (W : ℝ) (hW : 0 < W) (hSA : pairNodeA L ∈ S) (hSB : pairNodeB L ∈ S)
    (hwA : ∀ i, pairWeightA L W i ∈ Set.Icc ωmin ωmax) (hwB : ∀ i, pairWeightB L W i ∈ Set.Icc ωmin ωmax)
    (tol : ℝ) (htol : 0 < tol) (hgap : tol < L * W / 4 ^ L) (T : ℕ) (hT : 2 * (L + 1) < T)
    (vf : ℝ≥0) (hvf : vf ≠ 0) (β : ℝ) (hβ : 0 < β) :
    ∃ e₀ > 0, ∃ Clow ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ < 1 - rc → ∀ (σ2 : ℝ≥0) (α : ℝ), σ2 ≠ 0 → 0 < α → α ≤ 1 / 2 →
      0 < minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) ∧
      0 < minTaggedCountRF (L + 1) a κ vf tol β ∧
      minTaggedCountRF (L + 1) a κ vf tol β ≤ ⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ ∧
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤
        Clow * (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) * Δ ^ (4 * L + 2) ∧
      (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) ≤
        2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) / (e₀ ^ 2 * Δ ^ (4 * L + 2)) + 1 ∧
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤
        Clow * (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ : ℝ) *
          ((minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
            minTaggedCountRF (L + 1) a κ vf tol β) * Δ ^ (4 * L + 2) ∧
      (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
          minTaggedCountRF (L + 1) a κ vf tol β ≤
        2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) / (e₀ ^ 2 * Δ ^ (4 * L + 2)) + 1 := by
  obtain ⟨e₀, he₀, Clow, hClow, hboth⟩ := thm_discvalue_i_price_two_sided L a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax
    hωmin hωle rc hrc0 hrc1 W hW hSA hSB hwA hwB tol htol hgap T hT
  obtain ⟨hNt0, hNtle⟩ := minTaggedCountRF_spec (L + 1) (Nat.succ_pos L) a κ hκ vf hvf tol β htol hβ
  refine ⟨e₀, he₀, Clow, hClow, ?_⟩
  intro Δ hΔ0 hΔ1 σ2 α hσ hα0 hα
  obtain ⟨hlow, hup⟩ := hboth Δ hΔ0 hΔ1 σ2 α hσ hα0 hα
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have hlogpos : 0 < Real.log (2 * ((L : ℝ) + 1) / α) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hα0]
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hden : 0 < e₀ ^ 2 * Δ ^ (4 * L + 2) := by positivity
  set x : ℝ := 2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) / (e₀ ^ 2 * Δ ^ (4 * L + 2)) with hx
  have hxpos : 0 < x := by positivity
  have hN0pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hxpos
  have hrec0 : RecoversAny ⌈x⌉₊ T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) := by
    refine hup ⌈x⌉₊ hN0pos ?_
    have h1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
    rw [hx, div_le_iff₀ hden] at h1
    linarith
  have hne : {N | 0 < N ∧ RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ)}.Nonempty :=
    ⟨_, hN0pos, hrec0⟩
  have hmem := Nat.sInf_mem hne
  have hNp0 : 0 < minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) := hmem.1
  have hNple : minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) ≤ ⌈x⌉₊ :=
    Nat.sInf_le ⟨hN0pos, hrec0⟩
  have hNpx : (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) ≤ x + 1 := by
    have h1 : ((minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℕ) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
      exact_mod_cast hNple
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hNplow := hlow _ hmem.2
  have hNtr : (1 : ℝ) ≤ minTaggedCountRF (L + 1) a κ vf tol β := by exact_mod_cast hNt0
  have hNtler : (minTaggedCountRF (L + 1) a κ vf tol β : ℝ) ≤
      (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ : ℝ) := by exact_mod_cast hNtle
  have hNpr : (0 : ℝ) ≤ minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) := Nat.cast_nonneg _
  refine ⟨hNp0, hNt0, hNtle, hNplow, hNpx, ?_, ?_⟩
  · have hratio0 : 0 ≤ (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
        minTaggedCountRF (L + 1) a κ vf tol β := div_nonneg hNpr (by linarith)
    have h1 : (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) =
        (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
          minTaggedCountRF (L + 1) a κ vf tol β * minTaggedCountRF (L + 1) a κ vf tol β := by
      field_simp
    have h3 : (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) ≤
        (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ : ℝ) *
          ((minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
            minTaggedCountRF (L + 1) a κ vf tol β) := by
      have h4 := mul_le_mul_of_nonneg_left hNtler hratio0
      linarith
    calc 4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2
        ≤ Clow * (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) * Δ ^ (4 * L + 2) :=
          hNplow
      _ ≤ Clow * ((⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ : ℝ) *
            ((minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
              minTaggedCountRF (L + 1) a κ vf tol β)) * Δ ^ (4 * L + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hClow) (by positivity)
      _ = _ := by ring
  · exact (div_le_self hNpr hNtr).trans hNpx

/-! ### The hypotheses can be met -/

/-- **The hypotheses of `thm_discvalue_i_ratio` hold for a concrete class**, for every `K = L + 1 ≥ 2`: the node
set made of the two members of the hard pair, separation `4/(2K-1)`, weights in `[W/4^(K-1), 2W]`, and accuracy
`(K-1) W / (2·4^(K-1))`. -/
theorem ratio_hypotheses_hold (L : ℕ) (hL : 1 ≤ L) (W : ℝ) (hW : 0 < W) :
    IsCompact ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)) ∧
    (0 : ℝ) < 4 / (2 * (L : ℝ) + 1) ∧
    (∀ s ∈ ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)), ∀ i j, i < j →
      4 / (2 * (L : ℝ) + 1) ≤ s j - s i) ∧
    (∀ s ∈ ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)), ∀ i, |s i| ≤ 1) ∧
    0 < W / 2 ^ (2 * L) ∧ W / 2 ^ (2 * L) ≤ 2 * W ∧
    (∀ i, pairWeightA L W i ∈ Set.Icc (W / 2 ^ (2 * L)) (2 * W)) ∧
    (∀ i, pairWeightB L W i ∈ Set.Icc (W / 2 ^ (2 * L)) (2 * W)) ∧
    0 < L * W / (2 * 4 ^ L) ∧ L * W / (2 * 4 ^ L) < L * W / 4 ^ L := by
  have hpos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have h2pos : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsepA : ∀ i j : Fin (L + 1), i < j → 4 / (2 * (L : ℝ) + 1) ≤ pairNodeA L j - pairNodeA L i := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    have e : pairNodeA L j - pairNodeA L i = 4 * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / (2 * (L : ℝ) + 1) := by
      unfold pairNodeA gridNode
      push_cast
      ring
    rw [e, div_le_div_iff_of_pos_right hpos]
    linarith
  have hsepB : ∀ i j : Fin (L + 1), i < j → 4 / (2 * (L : ℝ) + 1) ≤ pairNodeB L j - pairNodeB L i := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    have e : pairNodeB L j - pairNodeB L i = 4 * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / (2 * (L : ℝ) + 1) := by
      unfold pairNodeB gridNode
      push_cast
      ring
    rw [e, div_le_div_iff_of_pos_right hpos]
    linarith
  have hchoose : ∀ k : ℕ, k ≤ 2 * L + 1 →
      W / 2 ^ (2 * L) ≤ W * ((2 * L + 1).choose k : ℝ) / 2 ^ (2 * L) ∧
        W * ((2 * L + 1).choose k : ℝ) / 2 ^ (2 * L) ≤ 2 * W := by
    intro k hk
    have h1 : (1 : ℝ) ≤ ((2 * L + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have h2 : ((2 * L + 1).choose k : ℝ) ≤ 2 ^ (2 * L + 1) := by exact_mod_cast Nat.choose_le_two_pow _ _
    constructor
    · rw [div_le_div_iff_of_pos_right h2pos]
      nlinarith
    · rw [div_le_iff₀ h2pos]
      have e : 2 * W * 2 ^ (2 * L) = W * 2 ^ (2 * L + 1) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 hW.le
  refine ⟨(Set.toFinite _).isCompact, by positivity, ?_, ?_, by positivity, ?_, ?_, ?_, by positivity, ?_⟩
  · intro s hs i j hij
    rcases hs with rfl | hs
    · exact hsepA i j hij
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hsepB i j hij
  · intro s hs i
    rcases hs with rfl | hs
    · exact p1_gridNode_abs_le L _ (by have := i.isLt; omega)
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact p1_gridNode_abs_le L _ (by have := i.isLt; omega)
  · rw [div_le_iff₀ h2pos]
    have h3 : (1 : ℝ) ≤ 2 ^ (2 * L) := one_le_pow₀ (by norm_num)
    nlinarith
  · intro i
    exact hchoose _ (by have := i.isLt; omega)
  · intro i
    exact hchoose _ (by have := i.isLt; omega)
  · have h4 : (0 : ℝ) < 4 ^ L := by positivity
    have hx : 0 < (L : ℝ) * W := by positivity
    rw [div_lt_div_iff₀ (by positivity) h4]
    nlinarith

end Paper1Revision72
