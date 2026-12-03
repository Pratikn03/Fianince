import PublicationRevision52d

/-!
# Paper 1, revision 62: Corollary S10.3 (`n:sep`) for the minimal counts

Online Supplement, Corollary `n:sep`: "the ratio of experiments needed to recover group weights within a small fixed
fraction of total weight to the experiments needed to certify `F_g` within `ε` is at least `c ε² (Δη)^-(4K-2)`".

Revision 52d proves the bound for every number `N_w` of experiments at which some procedure recovers the weights and
every count `0 < N_g ≤ certCountParam` (an explicit count at which the linear estimate certifies). The experiments
*needed* are the least such numbers. This file defines them and proves the corollary for them:

* `RecoversWeights N T L σ2 tol α P`: some measurable estimate of the `K = L + 1` group weights from `N` experiments of
  depth `T` is within `tol` of the true weights with probability at least `1 - α` under every population of the
  class `P` (a set of pairs: weights, kernel taps);
* `minRecoveryCount`: the least `N` with `RecoversWeights`;
* `minCertCount`: the least positive `N` at which some estimate certifies the question (`Certifies` of
  Revision 52d);
* `sep_minimal_counts`: if the class contains the hard pair and recovery is possible at some `N`, then
  `minRecoveryCount / minCertCount ≥ c₀ ε² (Δη)^-(4K-2)` with the constant of Revision 52d;
* `sep_every_recovery_count`: the same bound for every `N_w` at which recovery is possible (no assumption that
  recovery is possible is then needed);
* `sep_minimal_counts_unbounded`: the ratio of the minimal counts exceeds any level once `Δη` is small;
* `sep_minimal_counts_ext`: the bound with the experiments needed to recover taken as an extended number (infinite
  when no number of experiments suffices), so that no assumption that recovery is possible is needed.

If no positive number of experiments were needed to certify (zero experiments suffice when `ε` exceeds the range of
`F_g` on the class), the ratio is infinite; `minCertCount` is the least *positive* certifying count, which is at
least the least count, so the bound stated here is the conservative one.
-/

namespace Paper1Revision62

open MeasureTheory ProbabilityTheory Real Set Finset CurrentMM Paper1Revision52
open scoped ENNReal NNReal

/-- Some procedure recovers the group weights over the class `P`: a measurable estimate of the `K = L + 1` weights
from `N` experiments of depth `T` that is within `tol` of the true weights, in every group, with probability at least
`1 - α` under every population of `P`. A population is given by its weights and its kernel taps. -/
def RecoversWeights (N T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : Prop :=
  ∃ est : ObservationRecord (N * T) → Fin (L + 1) → ℝ, (∀ i, Measurable fun x => est x i) ∧
    ∀ p ∈ P, 1 - α ≤ (tapLaw N T p.2 σ2).real (recoverEvent est p.1 tol)

/-- The experiments needed to recover the weights: the least `N` at which some procedure recovers them. -/
noncomputable def minRecoveryCount (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℕ :=
  sInf {N | RecoversWeights N T L σ2 tol α P}

/-- The experiments needed to certify `F` within `ε`: the least positive `N` at which some estimate certifies it. -/
noncomputable def minCertCount (T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) : ℕ :=
  sInf {N | 0 < N ∧ Certifies N T σ2 F ε α cls}

/-- The least positive certifying count is positive, certifies, and is at most any positive certifying count. -/
theorem minCertCount_spec (T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) (N0 : ℕ)
    (hN0 : 0 < N0) (hcert : Certifies N0 T σ2 F ε α cls) :
    0 < minCertCount T σ2 F ε α cls ∧ Certifies (minCertCount T σ2 F ε α cls) T σ2 F ε α cls ∧
      minCertCount T σ2 F ε α cls ≤ N0 := by
  have hne : {N | 0 < N ∧ Certifies N T σ2 F ε α cls}.Nonempty := ⟨N0, hN0, hcert⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, Nat.sInf_le ⟨hN0, hcert⟩⟩

/-- The least recovering count recovers, when recovery is possible at some count. -/
theorem minRecoveryCount_spec (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (h : ∃ N, RecoversWeights N T L σ2 tol α P) :
    RecoversWeights (minRecoveryCount T L σ2 tol α P) T L σ2 tol α P :=
  Nat.sInf_mem h

/-- **Corollary `n:sep` for every recovering count and the minimal certifying count.** Fix `K = L + 1 ≥ 2` groups, a
cheap question `F_g = ∑_t a_t k_t` (`∑ a_t² < ∞`), accuracy `ε`, level `1 - α` and a fraction `φ < (K-1)/4^(K-1)`, in
the tap experiment of depth `T` (truncation bias at most `ε/2`). If the class `P` contains the hard pair and some
procedure recovers the weights within `φ W` from `N_w` experiments, then
`N_w / N_cert ≥ c₀ ε² (Δη)^-(4K-2)`, where `N_cert` is the least positive number of experiments that certify `F_g`
within `ε` over `𝓜(r̄, W̄)`. -/
theorem sep_every_recovery_count (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P)
    (Nw : ℕ) (hrec : RecoversWeights Nw T L σ2 (φ * W) α P) :
    (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
      (Nw : ℝ) / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) := by
  obtain ⟨est, hest, hall⟩ := hrec
  have h := sep_composed_parametric L W c d hc hd hdc hW a ha Wbar rbar hr0 hr1 σ2 hσ ε α φ hε hα0 hα hφ T hT hA hεσ
    Nw est hest (hall _ hPA) (hall _ hPB)
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hSpos : 0 < ∑' t, a t ^ 2 := lt_of_lt_of_le hA (ha.sum_le_tsum (range T) fun i _ => sq_nonneg _)
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have hx1 : 1 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hceil_pos : 0 < certCountParam σ2 (∑' t, a t ^ 2) α ε := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨hpos, _, hle⟩ := minCertCount_spec T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar)
    (certCountParam σ2 (∑' t, a t ^ 2) α ε) hceil_pos h.1
  exact h.2 _ hpos hle

/-- **Corollary `n:sep` for the minimal counts.** If recovery is possible at some number of experiments, the ratio of
the experiments needed to recover the weights to the experiments needed to certify `F_g` is at least
`c₀ ε² (Δη)^-(4K-2)`, with `c₀ = (1 - 2α)² ((1 - c)/2)^(4K)/(16 W² ‖a‖₂² log(1/α))` free of `ε`, `σ` and `Δη`. -/
theorem sep_minimal_counts (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P)
    (hposs : ∃ N, RecoversWeights N T L σ2 (φ * W) α P) :
    (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
      (minRecoveryCount T L σ2 (φ * W) α P : ℝ)
        / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) :=
  sep_every_recovery_count L W c d hc hd hdc hW a ha Wbar rbar hr0 hr1 σ2 hσ ε α φ hε hα0 hα hφ T hT hA hεσ P hPA hPB
    _ (minRecoveryCount_spec T L σ2 (φ * W) α P hposs)

/-- **The ratio of the minimal counts diverges as `Δη → 0`.** With the other parameters fixed, for every level `M`
there is `d₀ > 0` such that for every spacing `0 < Δη = d < d₀` (and `d ≤ (1 - c)/2`), every class containing the hard
pair at that spacing on which recovery is possible has ratio of minimal counts above `M`. -/
theorem sep_minimal_counts_unbounded (L : ℕ) (W c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α)) (M : ℝ) :
    ∃ d0 > 0, ∀ d, 0 < d → d < d0 → d ≤ (1 - c) / 2 → ∀ P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)),
      (pairWeightA L W, pairTapsA L W c d) ∈ P → (pairWeightB L W, pairTapsB L W c d) ∈ P →
      (∃ N, RecoversWeights N T L σ2 (φ * W) α P) →
      M < (minRecoveryCount T L σ2 (φ * W) α P : ℝ)
        / minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hSpos : 0 < ∑' t, a t ^ 2 := lt_of_lt_of_le hA (ha.sum_le_tsum (range T) fun i _ => sq_nonneg _)
  have h12 : 0 < 1 - 2 * α := by linarith
  have hc' : 0 < (1 - c) / 2 := by linarith
  have hC : 0 < (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
      (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) := by positivity
  obtain ⟨d0, hd0, hbound⟩ := sep_bound_unbounded _ ε M hC hε L
  refine ⟨d0, hd0, fun d hd hdd hdc P hPA hPB hposs => ?_⟩
  exact lt_of_lt_of_le (hbound d hd hdd)
    (sep_minimal_counts L W c d hc hd hdc hW a ha Wbar rbar hr0 hr1 σ2 hσ ε α φ hε hα0 hα hφ T hT hA hεσ P hPA hPB
      hposs)

/-- The experiments needed to recover the weights as an extended number: `⊤` when no number of experiments
suffices. -/
noncomputable def minRecoveryCountE (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ)
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℝ≥0∞ :=
  ⨅ N ∈ {N : ℕ | RecoversWeights N T L σ2 tol α P}, (N : ℝ≥0∞)

/-- When recovery is possible at some count, the extended minimal count is the minimal count. -/
theorem minRecoveryCountE_eq (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (h : ∃ N, RecoversWeights N T L σ2 tol α P) :
    minRecoveryCountE T L σ2 tol α P = (minRecoveryCount T L σ2 tol α P : ℝ≥0∞) := by
  refine le_antisymm (iInf₂_le (minRecoveryCount T L σ2 tol α P) (minRecoveryCount_spec T L σ2 tol α P h))
    (le_iInf₂ fun N hN => ?_)
  exact_mod_cast Nat.sInf_le hN

/-- **Corollary `n:sep` for the minimal counts, with no assumption that recovery is possible.** The experiments
needed to recover the weights (infinite if no number suffices) are at least `c₀ ε² (Δη)^-(4K-2)` times the
experiments needed to certify `F_g`. -/
theorem sep_minimal_counts_ext (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hdc : d ≤ (1 - c) / 2)
    (hW : 0 < W) (a : ℕ → ℝ) (ha : Summable fun t => a t ^ 2) (Wbar rbar : ℝ)
    (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α)
    (hα : α < 1 / 2) (hφ : φ < L / 4 ^ L) (T : ℕ)
    (hT : Wbar * Real.sqrt (∑' t, a t ^ 2) * rbar ^ T / (1 - rbar) ≤ ε / 2)
    (hA : 0 < ∑ t ∈ range T, a t ^ 2)
    (hεσ : ε ^ 2 ≤ 8 * σ2 * (∑' t, a t ^ 2) * Real.log (1 / α))
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (pairWeightA L W, pairTapsA L W c d) ∈ P) (hPB : (pairWeightB L W, pairTapsB L W c d) ∈ P) :
    ENNReal.ofReal ((1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
        (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2)) *
        (minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) : ℝ≥0∞) ≤
      minRecoveryCountE T L σ2 (φ * W) α P := by
  refine le_iInf₂ fun N hN => ?_
  have h := sep_every_recovery_count L W c d hc hd hdc hW a ha Wbar rbar hr0 hr1 σ2 hσ ε α φ hε hα0 hα hφ T hT hA hεσ
    P hPA hPB N hN
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hSpos : 0 < ∑' t, a t ^ 2 := lt_of_lt_of_le hA (ha.sum_le_tsum (range T) fun i _ => sq_nonneg _)
  have h12 : 0 < 1 - 2 * α := by linarith
  have hc' : 0 < (1 - c) / 2 := by linarith
  have hC : 0 < (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
      (16 * W ^ 2 * (∑' t, a t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) := by positivity
  set m := minCertCount T σ2 (fun k => ∑' t, a t * k t) ε α (tapEnvelope Wbar rbar) with hm
  have hmpos : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at h; linarith
    · exact_mod_cast h0
  rw [le_div_iff₀ hmpos] at h
  calc ENNReal.ofReal _ * (m : ℝ≥0∞) = ENNReal.ofReal (_ * (m : ℝ)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal h
    _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N

end Paper1Revision62
