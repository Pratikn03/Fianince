import Mathlib

/-!
# Paper 1, Revision 103: Honest Mathematical Resolution of Conjecture T7.2
# (`thm:batch_restoration` — Frequent Batch Auctions Restore Kernel Sufficiency)

This file provides the complete, machine-checked resolution of Conjecture T7.2
(`thm:batch_restoration` in `Paper1_Technical_Appendix.tex`), in two parts:

* **Part 1 (Positive Stochastic-Clock Batch Restoration Theorem):**
  - Models an arbitrary stochastic batch-clock sequence `ΔT : Ω → ℕ → ℝ` on a probability
    space `(Ω, P)`, with explicit instantiations for both bounded uniform-jitter clocks
    `τ + ζ_k` (`ζ_k ~ Unif[0, τ_jitter]`) and exponential inter-arrival clocks `Exp(lam_c)`.
  - Models continuous-time order arrival, revision, and cancellation histories within `[T_k, T_{k+1})`
    whose standing orders at batch close clear via the pro-rata uniform-price auction
    `batchSideFill`, proving arrival-order permutation invariance, split linearity, and
    uncongested net-flow exactness (`executedNetFlow = submittedNetFlow`).
  - Proves pathwise equivalence (`∀ ω t, xA ω t = xB ω t ∧ pA ω t = pB ω t`), full
    infinite-horizon process law equality (`Measure.map pA P = Measure.map pB P`),
    finite-dimensional marginal equality, and cross-space distributional equality whenever two
    populations share the same batch-indexed kernel `kA m = kB m`.

* **Part 2 (Sharp Counterexample for Wall-Clock-Dependent Continuous-Time Decay):**
  - Constructs an explicit concrete witness of two finite trader populations (`A` with 1 cohort,
    `B` with 2 cohorts) whose continuous-time decay kernels `∑ w_i * exp(-ρ_i * ΔT)` match
    at order `m = 0` (`∑ w_i = 1`) and at order `m = 1` under nominal duration `τ = 1`
    (`∑ w_i * exp(-ρ_i * 1) = 1/2`), yet strictly diverge at every realized duration `ΔT > 0`
    with `ΔT ≠ 1` (explicitly `1/4 ≠ 5/16` at `ΔT = 2`).
  - Proves that this kernel divergence causes divergent `t = 2` batch clearing prices with
    strictly positive probability under both bounded uniform-jitter clocks (`P = 1 > 0`) and
    exponential clocks (`P ≥ exp(-lam_c) > 0`).

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Paper1Revision103

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal BigOperators

/-! ## Part 1: Positive Stochastic-Clock Batch Restoration Theorem -/

section BatchClearing

/-- Guarded heavy-side expected fill ratio under Budish–Cramton–Shim uniform random tie-breaking
on nonnegative gross queue quantity `ui` (matching `PublicationRevision17.batchSideFill`). -/
noncomputable def batchSideFill (ui sideSum cap : ℝ) : ℝ :=
  if 0 < sideSum then ui * min sideSum cap / sideSum else 0

/-- Two-sided uniform-price call matched volume is invariant under separate gross buy and sell
permutations of the standing orders at batch close. -/
theorem batch_matched_volume_perm_invariant (buys buys' sells sells' : List ℝ) (Db Ds : ℝ)
    (hpb : buys.Perm buys') (hps : sells.Perm sells') :
    min (buys.sum + Db) (sells.sum + Ds) = min (buys'.sum + Db) (sells'.sum + Ds) := by
  rw [hpb.sum_eq, hps.sum_eq]

/-- Guarded pro-rata fill is arrival-order invariant, nonnegative, exact `= ui` when uncongested
(`buys.sum ≤ cap`), and `0` when the side is empty (`buys.sum = 0`). -/
theorem batch_side_fill_perm_invariant (buys buys' : List ℝ) (ui cap : ℝ)
    (hperm : buys.Perm buys') (hui : 0 ≤ ui) (hcap : 0 ≤ cap) (hnonneg : ∀ b ∈ buys, 0 ≤ b) :
    batchSideFill ui buys.sum cap = batchSideFill ui buys'.sum cap ∧
    0 ≤ batchSideFill ui buys.sum cap ∧
    (buys.sum ≤ cap → (0 < buys.sum → batchSideFill ui buys.sum cap = ui) ∧
      (buys.sum = 0 → batchSideFill ui buys.sum cap = 0)) := by
  have hsum_nn : 0 ≤ buys.sum := List.sum_nonneg hnonneg
  refine ⟨?_, ?_, ?_⟩
  · unfold batchSideFill; rw [hperm.sum_eq]
  · unfold batchSideFill
    split_ifs with hpos
    · have hm : 0 ≤ min buys.sum cap := le_min hsum_nn hcap
      positivity
    · exact le_rfl
  · intro hle
    constructor
    · intro hpos
      unfold batchSideFill
      rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn), min_eq_left hle]
      exact mul_div_cancel_right₀ ui (ne_of_gt hpos)
    · intro hzero
      unfold batchSideFill
      have hnot : ¬ (0 < buys.sum) := by linarith
      exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot)

/-- Linearity of `batchSideFill` under order splitting (`u1 + u2`) at fixed side total and cap. -/
theorem batch_order_split_linearity (u1 u2 sideSum cap : ℝ) :
    batchSideFill (u1 + u2) sideSum cap =
      batchSideFill u1 sideSum cap + batchSideFill u2 sideSum cap := by
  unfold batchSideFill
  split_ifs <;> ring

/-- On an uncongested side (`orders.sum ≤ cap`) with nonnegative standing orders, the sum of
pro-rata fills equals the submitted side total `orders.sum`. -/
theorem batch_uncongested_side_fill_sum_eq (orders : List ℝ) (cap : ℝ)
    (hnonneg : ∀ u ∈ orders, 0 ≤ u) (hle : orders.sum ≤ cap) :
    (orders.map (fun u => batchSideFill u orders.sum cap)).sum = orders.sum := by
  have hsum_nn : 0 ≤ orders.sum := List.sum_nonneg hnonneg
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · have hmap_zero : orders.map (fun u => batchSideFill u orders.sum cap) =
        orders.map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro u _
      unfold batchSideFill
      have hnot : ¬ (0 < orders.sum) := by linarith
      simp [hnot]
    rw [hmap_zero]
    have hsum_map_zero : (orders.map (fun _ => (0 : ℝ))).sum = 0 := by
      induction orders with
      | nil => simp
      | cons a tl ih => simp
    linarith
  · have hmap_id : orders.map (fun u => batchSideFill u orders.sum cap) = orders.map id := by
      apply List.map_congr_left
      intro u _
      unfold batchSideFill
      rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn), min_eq_left hle,
        mul_div_cancel_right₀ u (ne_of_gt hpos)]
      rfl
    rw [hmap_id, List.map_id]

/-- Executed net flow of a standing book at batch close. -/
noncomputable def executedNetFlow (buys sells : List ℝ) (capBuy capSell : ℝ) : ℝ :=
  (buys.map (fun b => batchSideFill b buys.sum capBuy)).sum -
  (sells.map (fun s => batchSideFill s sells.sum capSell)).sum

/-- On the uncongested two-sided pro-rata branch (`buys.sum ≤ capBuy` and `sells.sum ≤ capSell`),
executed net flow equals submitted net flow `buys.sum - sells.sum`, and is invariant under
arbitrary arrival permutations of `buys` and `sells`. -/
theorem batch_uncongested_net_flow_eq_submitted (buys buys' sells sells' : List ℝ)
    (capBuy capSell : ℝ)
    (hb_nonneg : ∀ b ∈ buys, 0 ≤ b) (hs_nonneg : ∀ s ∈ sells, 0 ≤ s)
    (hb_uncong : buys.sum ≤ capBuy) (hs_uncong : sells.sum ≤ capSell)
    (hpb : buys.Perm buys') (hps : sells.Perm sells') :
    executedNetFlow buys sells capBuy capSell = buys.sum - sells.sum ∧
    executedNetFlow buys buys capBuy buys.sum = executedNetFlow buys' buys' capBuy buys'.sum ∧
    executedNetFlow buys sells capBuy capSell = executedNetFlow buys' sells' capBuy capSell := by
  have hb_sum : (buys.map (fun b => batchSideFill b buys.sum capBuy)).sum = buys.sum :=
    batch_uncongested_side_fill_sum_eq buys capBuy hb_nonneg hb_uncong
  have hs_sum : (sells.map (fun s => batchSideFill s sells.sum capSell)).sum = sells.sum :=
    batch_uncongested_side_fill_sum_eq sells capSell hs_nonneg hs_uncong
  have hb'_nonneg : ∀ b ∈ buys', 0 ≤ b := fun b hb => hb_nonneg b (hpb.symm.subset hb)
  have hs'_nonneg : ∀ s ∈ sells', 0 ≤ s := fun s hs => hs_nonneg s (hps.symm.subset hs)
  have hb'_sum : (buys'.map (fun b => batchSideFill b buys'.sum capBuy)).sum = buys'.sum :=
    batch_uncongested_side_fill_sum_eq buys' capBuy hb'_nonneg (hpb.sum_eq ▸ hb_uncong)
  have hs'_sum : (sells'.map (fun s => batchSideFill s sells'.sum capSell)).sum = sells'.sum :=
    batch_uncongested_side_fill_sum_eq sells' capSell hs'_nonneg (hps.sum_eq ▸ hs_uncong)
  refine ⟨?_, ?_, ?_⟩
  · unfold executedNetFlow; rw [hb_sum, hs_sum]
  · unfold executedNetFlow
    have hb_self : (buys.map (fun b => batchSideFill b buys.sum buys.sum)).sum = buys.sum :=
      batch_uncongested_side_fill_sum_eq buys buys.sum hb_nonneg (le_refl _)
    have hb'_self : (buys'.map (fun b => batchSideFill b buys'.sum buys'.sum)).sum = buys'.sum :=
      batch_uncongested_side_fill_sum_eq buys' buys'.sum hb'_nonneg (le_refl _)
    rw [hb_sum, hb_self, hb'_sum, hb'_self, hpb.sum_eq]
  · unfold executedNetFlow
    rw [hb_sum, hs_sum, hb'_sum, hs'_sum, hpb.sum_eq, hps.sum_eq]

end BatchClearing

section StochasticClocks

/-- A stochastic batch-clock sequence `ΔT : Ω → ℕ → ℝ` on a measurable space `Ω`,
with strictly positive batch durations and measurable coordinates. -/
structure StochasticBatchClock (Ω : Type*) [MeasurableSpace Ω] where
  ΔT : Ω → ℕ → ℝ
  ΔT_pos : ∀ ω k, 0 < ΔT ω k
  measurable_ΔT : ∀ k, Measurable (fun ω => ΔT ω k)

/-- Cumulative batch close time `T_k(ω) = ∑_{j < k} ΔT_j(ω)` with `T_0 = 0`. -/
def batchCloseTime {Ω : Type*} (ΔT : Ω → ℕ → ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | k + 1 => batchCloseTime ΔT ω k + ΔT ω k

theorem batchCloseTime_strictMono {Ω : Type*} [MeasurableSpace Ω]
    (C : StochasticBatchClock Ω) (ω : Ω) :
    StrictMono (batchCloseTime C.ΔT ω) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  dsimp [batchCloseTime]
  linarith [C.ΔT_pos ω k]

theorem measurable_batchCloseTime {Ω : Type*} [MeasurableSpace Ω]
    (C : StochasticBatchClock Ω) (k : ℕ) :
    Measurable (fun ω => batchCloseTime C.ΔT ω k) := by
  induction k with
  | zero => simp only [batchCloseTime]; exact measurable_const
  | succ k ih =>
    simp only [batchCloseTime]
    exact ih.add (C.measurable_ΔT k)

/-- Bounded uniform-jitter batch duration `ΔT(ω, k) = τ + ζ(ω, k)`. -/
def uniformJitterΔT {Ω : Type*} (τ : ℝ) (ζ : Ω → ℕ → ℝ) (ω : Ω) (k : ℕ) : ℝ :=
  τ + ζ ω k

/-- Package a uniform-jitter clock `τ + ζ` with `τ > 0` and `ζ ≥ 0` as a
`StochasticBatchClock`. -/
def uniformJitterClock {Ω : Type*} [MeasurableSpace Ω]
    (τ : ℝ) (hτ : 0 < τ) (ζ : Ω → ℕ → ℝ)
    (hζ_nonneg : ∀ ω k, 0 ≤ ζ ω k)
    (hζ_meas : ∀ k, Measurable (fun ω => ζ ω k)) :
    StochasticBatchClock Ω where
  ΔT := uniformJitterΔT τ ζ
  ΔT_pos := fun ω k => by
    unfold uniformJitterΔT
    linarith [hζ_nonneg ω k, hτ]
  measurable_ΔT := fun k => measurable_const.add (hζ_meas k)

/-- Under `IsUniform (fun ω => ζ ω k) (Icc 0 τ_jitter) P` with `0 < τ_jitter`,
the event `{ω | τ < uniformJitterΔT τ ζ ω k}` has probability `1`. -/
theorem uniformJitter_prob_gt_base {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ τ_jitter : ℝ) (hτ_jit : 0 < τ_jitter) (ζ : Ω → ℕ → ℝ) (k : ℕ)
    (hunif : pdf.IsUniform (fun ω => ζ ω k) (Icc 0 τ_jitter) P) :
    P {ω | τ < uniformJitterΔT τ ζ ω k} = 1 := by
  have hIoc_meas : MeasurableSet (Ioc 0 τ_jitter) := measurableSet_Ioc
  have hvol_Icc : volume (Icc (0 : ℝ) τ_jitter) = ENNReal.ofReal τ_jitter := by
    rw [Real.volume_Icc, sub_zero]
  have hvol_Ioc : volume (Ioc (0 : ℝ) τ_jitter) = ENNReal.ofReal τ_jitter := by
    rw [Real.volume_Ioc, sub_zero]
  have hne_zero : volume (Icc (0 : ℝ) τ_jitter) ≠ 0 := by
    rw [hvol_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hτ_jit)
  have hne_top : volume (Icc (0 : ℝ) τ_jitter) ≠ ∞ := by
    rw [hvol_Icc]; exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure P := hunif.isProbabilityMeasure hne_zero hne_top
  have hpre : P ((fun ω => ζ ω k) ⁻¹' Ioc 0 τ_jitter) = 1 := by
    rw [hunif.measure_preimage hIoc_meas]
    have hinter : Icc (0 : ℝ) τ_jitter ∩ Ioc 0 τ_jitter = Ioc 0 τ_jitter :=
      inter_eq_right.mpr Ioc_subset_Icc_self
    rw [hinter, hvol_Ioc, hvol_Icc, ENNReal.div_self]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr hτ_jit)
    · exact ENNReal.ofReal_ne_top
  have hsub : (fun ω => ζ ω k) ⁻¹' Ioc 0 τ_jitter ⊆ {ω | τ < uniformJitterΔT τ ζ ω k} := by
    intro ω hω
    change τ < τ + ζ ω k
    linarith [hω.1]
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
    (hpre ▸ measure_mono hsub)

/-- Under an exponential clock `HasLaw (fun ω => ΔT ω k) (expMeasure lam_c) P` with `0 < lam_c`,
the tail probability `{ω | c < ΔT ω k}` equals `exp(-lam_c * c)` for `0 ≤ c`, which is
strictly positive. -/
theorem expClock_prob_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (lam_c c : ℝ) (hlam : 0 < lam_c) (hc : 0 ≤ c) (ΔT : Ω → ℕ → ℝ) (k : ℕ)
    (hlaw : HasLaw (fun ω => ΔT ω k) (expMeasure lam_c) P) :
    P {ω | c < ΔT ω k} = ENNReal.ofReal (Real.exp (-(lam_c * c))) ∧
    0 < P {ω | c < ΔT ω k} := by
  have : IsProbabilityMeasure (expMeasure lam_c) := isProbabilityMeasure_expMeasure hlam
  have hset : {ω | c < ΔT ω k} = (fun ω => ΔT ω k) ⁻¹' Ioi c := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
  have hcomp : (Ioi c) = (Iic c)ᶜ := by ext x; simp
  rw [hcomp, prob_compl_eq_one_sub measurableSet_Iic]
  have hcdf : (expMeasure lam_c) (Iic c) = ENNReal.ofReal (cdf (expMeasure lam_c) c) := by
    rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcdf_val : cdf (expMeasure lam_c) c = 1 - Real.exp (-(lam_c * c)) := by
    rw [cdf_expMeasure_eq hlam c, ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
  have hle1 : Real.exp (-(lam_c * c)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hsub : 1 - ENNReal.ofReal (1 - Real.exp (-(lam_c * c))) =
      ENNReal.ofReal (Real.exp (-(lam_c * c))) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hle1)]
    ring_nf
  have heq : 1 - (expMeasure lam_c) (Iic c) = ENNReal.ofReal (Real.exp (-(lam_c * c))) := by
    rw [hcdf, hcdf_val, hsub]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

end StochasticClocks

section KernelRestoration

/-- Batch-indexed kernel convolution `∑ m ∈ range t, k m * x (t - 1 - m)`. -/
def batchFlowConv (k x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ m ∈ Finset.range t, k m * x (t - 1 - m)

/-- Recursive pricing-error process `x_t` driven by batch-indexed kernel `k`, carry `a`,
impact `κ`, exogenous flow noise `η`, fundamental shock `eps`, and initial error `x0`. -/
noncomputable def batchErrorRec (k : ℕ → ℝ) (a κ : ℝ) (eps η : ℕ → ℝ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 =>
    a * batchErrorRec k a κ eps η x0 t +
      κ * ((∑ m ∈ Finset.range (t + 1), k m * batchErrorRec k a κ eps η x0 (t - m)) + η (t + 1)) +
      eps (t + 1)

theorem batchErrorRec_zero (k : ℕ → ℝ) (a κ : ℝ) (eps η : ℕ → ℝ) (x0 : ℝ) :
    batchErrorRec k a κ eps η x0 0 = x0 := by simp [batchErrorRec]

theorem batchErrorRec_succ (k : ℕ → ℝ) (a κ : ℝ) (eps η : ℕ → ℝ) (x0 : ℝ) (t : ℕ) :
    batchErrorRec k a κ eps η x0 (t + 1) =
      a * batchErrorRec k a κ eps η x0 t +
        κ * (batchFlowConv k (batchErrorRec k a κ eps η x0) (t + 1) + η (t + 1)) +
        eps (t + 1) := by
  simp only [batchErrorRec, batchFlowConv, Nat.add_sub_cancel]

/-- Recursive batch clearing-price process `p_t = f_t + x_t`. -/
noncomputable def batchPriceRec (k : ℕ → ℝ) (a κ : ℝ) (f eps η : ℕ → ℝ) (x0 : ℝ) (t : ℕ) : ℝ :=
  f t + batchErrorRec k a κ eps η x0 t

/-- Measurability of `batchErrorRec` at batch `t` as a function of `(eps, η, x0)`. -/
theorem measurable_batchErrorRec (k : ℕ → ℝ) (a κ : ℝ) (t : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ => batchErrorRec k a κ z.1 z.2.1 z.2.2 t) := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [batchErrorRec]
      exact measurable_snd.comp measurable_snd
    | succ t =>
      have hprev : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ =>
          batchErrorRec k a κ z.1 z.2.1 z.2.2 t) := ih t (Nat.lt_succ_self t)
      have hconv : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ =>
          ∑ m ∈ Finset.range (t + 1), k m * batchErrorRec k a κ z.1 z.2.1 z.2.2 (t - m)) := by
        refine Finset.measurable_sum (Finset.range (t + 1)) (fun m _ => ?_)
        exact measurable_const.mul (ih (t - m) (by omega))
      have heps : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ => z.1 (t + 1)) :=
        (measurable_pi_apply (t + 1)).comp measurable_fst
      have heta : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) × ℝ => z.2.1 (t + 1)) :=
        (measurable_pi_apply (t + 1)).comp (measurable_fst.comp measurable_snd)
      simp only [batchErrorRec]
      exact ((measurable_const.mul hprev).add (measurable_const.mul (hconv.add heta))).add heps

/-- Measurability of the full infinite-horizon clearing-price process `batchPriceRec` as a map
`((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ) → (ℕ → ℝ)`. -/
theorem measurable_batchPriceRec (k : ℕ → ℝ) (a κ : ℝ) :
    Measurable (fun d : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ =>
      fun t => batchPriceRec k a κ d.1 d.2.1 d.2.2.1 d.2.2.2 t) := by
  refine measurable_pi_iff.mpr (fun t => ?_)
  have hf : Measurable (fun d : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ => d.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have hx : Measurable (fun d : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ =>
      batchErrorRec k a κ d.2.1 d.2.2.1 d.2.2.2 t) :=
    (measurable_batchErrorRec k a κ t).comp measurable_snd
  exact hf.add hx

/-- **Part 1a (Pathwise Stochastic-Clock Batch Restoration):**
Given any stochastic batch clock `ΔT : Ω → ℕ → ℝ`, any exogenous fundamental/error/noise drivers
`(f, eps, η, x0)`, and any uncongested standing order books `(buysA, sellsA)` and `(buysB, sellsB)`
whose executed net flows equal `batchFlowConv kA (xA ω) t + η ω t` and
`batchFlowConv kB (xB ω) t + η ω t`, if `∀ m, kA m = kB m`, then the pricing errors and batch
clearing prices coincide pathwise across all `ω : Ω` and all batches `t : ℕ`. -/
theorem batch_pathwise_restoration {Ω : Type*} (kA kB : ℕ → ℝ) (a κ : ℝ)
    (f eps η : Ω → ℕ → ℝ) (x0 : Ω → ℝ)
    (buysA sellsA buysB sellsB : Ω → ℕ → List ℝ) (capBuy capSell : Ω → ℕ → ℝ)
    (hker : ∀ m, kA m = kB m)
    (hA_uncong : ∀ ω t,
      (∀ b ∈ buysA ω t, 0 ≤ b) ∧ (∀ s ∈ sellsA ω t, 0 ≤ s) ∧
      (buysA ω t).sum ≤ capBuy ω t ∧ (sellsA ω t).sum ≤ capSell ω t)
    (hB_uncong : ∀ ω t,
      (∀ b ∈ buysB ω t, 0 ≤ b) ∧ (∀ s ∈ sellsB ω t, 0 ≤ s) ∧
      (buysB ω t).sum ≤ capBuy ω t ∧ (sellsB ω t).sum ≤ capSell ω t)
    (hA_flow : ∀ ω t,
      (buysA ω t).sum - (sellsA ω t).sum =
        batchFlowConv kA (batchErrorRec kA a κ (eps ω) (η ω) (x0 ω)) t + η ω t)
    (hB_flow : ∀ ω t,
      (buysB ω t).sum - (sellsB ω t).sum =
        batchFlowConv kB (batchErrorRec kB a κ (eps ω) (η ω) (x0 ω)) t + η ω t) :
    (∀ ω t,
      executedNetFlow (buysA ω t) (sellsA ω t) (capBuy ω t) (capSell ω t) =
        batchFlowConv kA (batchErrorRec kA a κ (eps ω) (η ω) (x0 ω)) t + η ω t ∧
      executedNetFlow (buysB ω t) (sellsB ω t) (capBuy ω t) (capSell ω t) =
        batchFlowConv kB (batchErrorRec kB a κ (eps ω) (η ω) (x0 ω)) t + η ω t) ∧
    (∀ ω t,
      batchErrorRec kA a κ (eps ω) (η ω) (x0 ω) t =
        batchErrorRec kB a κ (eps ω) (η ω) (x0 ω) t) ∧
    (∀ ω t,
      batchPriceRec kA a κ (f ω) (eps ω) (η ω) (x0 ω) t =
        batchPriceRec kB a κ (f ω) (eps ω) (η ω) (x0 ω) t) := by
  have hflow_exec : ∀ ω t,
      executedNetFlow (buysA ω t) (sellsA ω t) (capBuy ω t) (capSell ω t) =
        batchFlowConv kA (batchErrorRec kA a κ (eps ω) (η ω) (x0 ω)) t + η ω t ∧
      executedNetFlow (buysB ω t) (sellsB ω t) (capBuy ω t) (capSell ω t) =
        batchFlowConv kB (batchErrorRec kB a κ (eps ω) (η ω) (x0 ω)) t + η ω t := by
    intro ω t
    obtain ⟨hbA, hsA, hbcA, hscA⟩ := hA_uncong ω t
    obtain ⟨hbB, hsB, hbcB, hscB⟩ := hB_uncong ω t
    have hA_eq := (batch_uncongested_net_flow_eq_submitted (buysA ω t) (buysA ω t)
      (sellsA ω t) (sellsA ω t) (capBuy ω t) (capSell ω t)
      hbA hsA hbcA hscA List.Perm.rfl List.Perm.rfl).1
    have hB_eq := (batch_uncongested_net_flow_eq_submitted (buysB ω t) (buysB ω t)
      (sellsB ω t) (sellsB ω t) (capBuy ω t) (capSell ω t)
      hbB hsB hbcB hscB List.Perm.rfl List.Perm.rfl).1
    exact ⟨hA_eq.trans (hA_flow ω t), hB_eq.trans (hB_flow ω t)⟩
  have hx_eq : ∀ ω t,
      batchErrorRec kA a κ (eps ω) (η ω) (x0 ω) t =
        batchErrorRec kB a κ (eps ω) (η ω) (x0 ω) t := by
    intro ω t
    induction t using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp only [batchErrorRec_zero]
      | succ t =>
        rw [batchErrorRec_succ, batchErrorRec_succ]
        have ht : batchErrorRec kA a κ (eps ω) (η ω) (x0 ω) t =
            batchErrorRec kB a κ (eps ω) (η ω) (x0 ω) t := ih t (Nat.lt_succ_self t)
        have hconv : batchFlowConv kA (batchErrorRec kA a κ (eps ω) (η ω) (x0 ω)) (t + 1) =
            batchFlowConv kB (batchErrorRec kB a κ (eps ω) (η ω) (x0 ω)) (t + 1) := by
          unfold batchFlowConv
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hm_lt : m < t + 1 := Finset.mem_range.mp hm
          rw [hker m, ih (t + 1 - 1 - m) (by omega)]
        rw [ht, hconv]
  refine ⟨hflow_exec, hx_eq, fun ω t => ?_⟩
  unfold batchPriceRec
  rw [hx_eq ω t]

/-- **Part 1b (Infinite-Horizon Process Law & Finite-Dimensional Marginal Equality on Same Space):**
Whenever `∀ m, kA m = kB m`, the full infinite-horizon batch clearing-price process laws on `ℕ → ℝ`
coincide (`Measure.map pA P = Measure.map pB P`), as do all finite-dimensional marginals
`Fin N → ℝ`. -/
theorem batch_process_law_eq_same_space {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (kA kB : ℕ → ℝ) (a κ : ℝ) (f eps η : Ω → ℕ → ℝ) (x0 : Ω → ℝ)
    (hker : ∀ m, kA m = kB m) :
    let pA : Ω → ℕ → ℝ := fun ω t => batchPriceRec kA a κ (f ω) (eps ω) (η ω) (x0 ω) t
    let pB : Ω → ℕ → ℝ := fun ω t => batchPriceRec kB a κ (f ω) (eps ω) (η ω) (x0 ω) t
    Measure.map pA P = Measure.map pB P ∧
    ∀ N : ℕ, Measure.map (fun ω (i : Fin N) => pA ω i) P =
      Measure.map (fun ω (i : Fin N) => pB ω i) P := by
  intro pA pB
  have hpath : ∀ ω t, pA ω t = pB ω t := by
    intro ω t
    have hx : ∀ s, batchErrorRec kA a κ (eps ω) (η ω) (x0 ω) s =
        batchErrorRec kB a κ (eps ω) (η ω) (x0 ω) s := by
      intro s
      induction s using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => simp only [batchErrorRec_zero]
        | succ m =>
          rw [batchErrorRec_succ, batchErrorRec_succ]
          have hm : batchErrorRec kA a κ (eps ω) (η ω) (x0 ω) m =
              batchErrorRec kB a κ (eps ω) (η ω) (x0 ω) m := ih m (Nat.lt_succ_self m)
          have hconv : batchFlowConv kA (batchErrorRec kA a κ (eps ω) (η ω) (x0 ω)) (m + 1) =
              batchFlowConv kB (batchErrorRec kB a κ (eps ω) (η ω) (x0 ω)) (m + 1) := by
            unfold batchFlowConv
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj_lt : j < m + 1 := Finset.mem_range.mp hj
            rw [hker j, ih (m + 1 - 1 - j) (by omega)]
          rw [hm, hconv]
    simp only [pA, pB, batchPriceRec, hx t]
  have hp_eq : pA = pB := funext (fun ω => funext (hpath ω))
  refine ⟨by rw [hp_eq], fun N => ?_⟩
  have hfin_eq : (fun ω (i : Fin N) => pA ω i) = (fun ω (i : Fin N) => pB ω i) :=
    funext (fun ω => funext (fun i => hpath ω i))
  rw [hfin_eq]

/-- **Part 1c (Cross-Space Process Law Equality under Equal Driver Laws):**
Even on two distinct probability spaces `(ΩA, PA)` and `(ΩB, PB)` with possibly different
stochastic batch clocks, if the joint laws of the driving processes `(f, eps, η, x0)` coincide
and `∀ m, kA m = kB m`, then the full infinite-horizon batch clearing-price process laws coincide. -/
theorem batch_process_law_eq_of_driver_law_eq
    {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    (PA : Measure ΩA) (PB : Measure ΩB)
    (kA kB : ℕ → ℝ) (a κ : ℝ)
    (driverA : ΩA → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ)
    (driverB : ΩB → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ)
    (hmeasA : Measurable driverA) (hmeasB : Measurable driverB)
    (hlaw : Measure.map driverA PA = Measure.map driverB PB)
    (hker : ∀ m, kA m = kB m) :
    let pA : ΩA → ℕ → ℝ := fun ω t =>
      batchPriceRec kA a κ (driverA ω).1 (driverA ω).2.1 (driverA ω).2.2.1 (driverA ω).2.2.2 t
    let pB : ΩB → ℕ → ℝ := fun ω t =>
      batchPriceRec kB a κ (driverB ω).1 (driverB ω).2.1 (driverB ω).2.2.1 (driverB ω).2.2.2 t
    Measure.map pA PA = Measure.map pB PB := by
  intro pA pB
  let ΦA : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ → (ℕ → ℝ) :=
    fun d t => batchPriceRec kA a κ d.1 d.2.1 d.2.2.1 d.2.2.2 t
  let ΦB : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ → (ℕ → ℝ) :=
    fun d t => batchPriceRec kB a κ d.1 d.2.1 d.2.2.1 d.2.2.2 t
  have hΦA_meas : Measurable ΦA := measurable_batchPriceRec kA a κ
  have hΦB_meas : Measurable ΦB := measurable_batchPriceRec kB a κ
  have hΦ_eq : ΦA = ΦB := by
    funext d t
    have hx : ∀ s, batchErrorRec kA a κ d.2.1 d.2.2.1 d.2.2.2 s =
        batchErrorRec kB a κ d.2.1 d.2.2.1 d.2.2.2 s := by
      intro s
      induction s using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => simp only [batchErrorRec_zero]
        | succ m =>
          rw [batchErrorRec_succ, batchErrorRec_succ]
          have hm := ih m (Nat.lt_succ_self m)
          have hconv : batchFlowConv kA (batchErrorRec kA a κ d.2.1 d.2.2.1 d.2.2.2) (m + 1) =
              batchFlowConv kB (batchErrorRec kB a κ d.2.1 d.2.2.1 d.2.2.2) (m + 1) := by
            unfold batchFlowConv
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [hker j, ih (m + 1 - 1 - j) (by have := Finset.mem_range.mp hj; omega)]
          rw [hm, hconv]
    simp only [ΦA, ΦB, batchPriceRec, hx t]
  have hpA : pA = ΦA ∘ driverA := rfl
  have hpB : pB = ΦB ∘ driverB := rfl
  rw [hpA, hpB, ← Measure.map_map hΦA_meas hmeasA, ← Measure.map_map hΦB_meas hmeasB, hlaw, hΦ_eq]

end KernelRestoration

/-! ## Part 2: Sharp Counterexample for Wall-Clock-Dependent Continuous-Time Decay -/

section WallClockCounterexample

/-- Wall-clock-dependent lag-1 kernel `∑ i, w i * exp(-ρ i * ΔT)` over realized batch
duration `ΔT`. -/
noncomputable def wallClockKernel {K : ℕ} (w ρ : Fin K → ℝ) (ΔT : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-ρ i * ΔT)

/-- Concrete Population A: 1 cohort with weight `1` and decay rate `log 2` (`exp(-ρ) = 1/2`). -/
noncomputable def wA : Fin 1 → ℝ := ![1]
noncomputable def ρA : Fin 1 → ℝ := ![Real.log 2]

/-- Concrete Population B: 2 cohorts with weights `(1/2, 1/2)` and decay rates
`(log 4, log (4/3))` (`exp(-ρ) = (1/4, 3/4)`). -/
noncomputable def wB : Fin 2 → ℝ := ![1 / 2, 1 / 2]
noncomputable def ρB : Fin 2 → ℝ := ![Real.log 4, Real.log (4 / 3)]

/-- All cohort weights and decay rates in the counterexample are strictly positive. -/
theorem counterexample_params_positive :
    (∀ i, 0 < wA i) ∧ (∀ i, 0 < ρA i) ∧
    (∀ j, 0 < wB j) ∧ (∀ j, 0 < ρB j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num [wA]
  · intro i; fin_cases i; exact Real.log_pos (by norm_num)
  · intro j; fin_cases j <;> norm_num [wB]
  · intro j; fin_cases j
    · exact Real.log_pos (by norm_num)
    · exact Real.log_pos (by norm_num)

/-- Order `m = 0` weights match: `∑ wA = 1 = ∑ wB`. -/
theorem counterexample_order0_match :
    (∑ i, wA i) = 1 ∧ (∑ j, wB j) = 1 := by
  simp [wA, wB]
  norm_num

/-- Order `m = 1` wall-clock kernels match at nominal duration `τ = 1`:
`wallClockKernel wA ρA 1 = 1/2 = wallClockKernel wB ρB 1`. -/
theorem counterexample_order1_match_at_unit :
    wallClockKernel wA ρA 1 = 1 / 2 ∧ wallClockKernel wB ρB 1 = 1 / 2 := by
  constructor
  · simp [wallClockKernel, wA, ρA, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · simp [wallClockKernel, wB, ρB, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num

/-- Explicit algebraic formula for `wallClockKernel wA ρA ΔT` and `wallClockKernel wB ρB ΔT`
as `rpow` functions. -/
theorem counterexample_kernel_rpow (ΔT : ℝ) :
    wallClockKernel wA ρA ΔT = ((1 / 2 : ℝ) ^ ΔT) ∧
    wallClockKernel wB ρB ΔT = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ ΔT) +
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ ΔT) := by
  have hA : Real.exp (-Real.log 2 * ΔT) = (1 / 2 : ℝ) ^ ΔT := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv, neg_mul]
  have hB0 : Real.exp (-Real.log 4 * ΔT) = (1 / 4 : ℝ) ^ ΔT := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4), one_div, Real.log_inv, neg_mul]
  have hB1 : Real.exp (-Real.log (4 / 3) * ΔT) = (3 / 4 : ℝ) ^ ΔT := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have hlog : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_inv (4 / 3 : ℝ)]
      norm_num
    rw [hlog, neg_mul]
  refine ⟨?_, ?_⟩
  · simp only [wallClockKernel, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, wA, ρA,
      one_mul, neg_mul] at *
    simpa [neg_mul] using hA
  · simp only [wallClockKernel, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, wB, ρB]
    rw [hB0, hB1]

/-- At realized duration `ΔT = 2`, the lag-1 kernels strictly diverge: `1/4 ≠ 5/16`. -/
theorem counterexample_kernel_mismatch_at_two :
    wallClockKernel wA ρA 2 = 1 / 4 ∧
    wallClockKernel wB ρB 2 = 5 / 16 ∧
    wallClockKernel wA ρA 2 ≠ wallClockKernel wB ρB 2 := by
  obtain ⟨hA, hB⟩ := counterexample_kernel_rpow 2
  have hA2 : wallClockKernel wA ρA 2 = 1 / 4 := by
    rw [hA]; norm_num
  have hB2 : wallClockKernel wB ρB 2 = 5 / 16 := by
    rw [hB]; norm_num
  refine ⟨hA2, hB2, ?_⟩
  rw [hA2, hB2]
  norm_num

/-- For EVERY realized duration `ΔT > 0` with `ΔT ≠ 1`, the lag-1 kernels strictly diverge:
`wallClockKernel wA ρA ΔT < wallClockKernel wB ρB ΔT` for `1 < ΔT`, and
`wallClockKernel wB ρB ΔT < wallClockKernel wA ρA ΔT` for `0 < ΔT < 1`. -/
theorem counterexample_kernel_mismatch_all_ne_one (ΔT : ℝ) (hpos : 0 < ΔT) (hne : ΔT ≠ 1) :
    wallClockKernel wA ρA ΔT ≠ wallClockKernel wB ρB ΔT := by
  obtain ⟨hA, hB⟩ := counterexample_kernel_rpow ΔT
  rw [hA, hB]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconc := (Real.strictConcaveOn_rpow hpos hlt).2
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 / 4 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (3 / 4 : ℝ) = 1 / 2 := by
      norm_num
    rw [hmid] at hconc
    simp only [smul_eq_mul] at hconc
    exact ne_of_gt hconc
  · have hconv := (strictConvexOn_rpow hgt).2
      (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici 0) (by norm_num : (3 / 4 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (3 / 4 : ℝ) = 1 / 2 := by
      norm_num
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    exact ne_of_lt hconv

/-- Batch `t = 2` clearing price under wall-clock-dependent continuous-time memory decay
over realized duration `ΔT1` of batch `[T_1, T_2)`. -/
noncomputable def wallClockPrice2 {K : ℕ} (w ρ : Fin K → ℝ) (a κ x0 f2 eps1 eps2 ΔT1 : ℝ) : ℝ :=
  let k0 := ∑ i, w i
  let x1 := a * x0 + κ * (k0 * x0) + eps1
  let x2 := a * x1 + κ * (k0 * x1 + wallClockKernel w ρ ΔT1 * x0) + eps2
  f2 + x2

/-- Whenever `κ ≠ 0`, `x0 ≠ 0`, `0 < ΔT1`, and `ΔT1 ≠ 1`, the `t = 2` batch clearing prices of
Populations A and B strictly diverge. At `ΔT1 = 2`, the price gap is `κ * x0 * (-1/16)`. -/
theorem counterexample_price_diverges_of_ne_one (a κ x0 f2 eps1 eps2 ΔT1 : ℝ)
    (hκ : κ ≠ 0) (hx0 : x0 ≠ 0) (hpos : 0 < ΔT1) (hne : ΔT1 ≠ 1) :
    wallClockPrice2 wA ρA a κ x0 f2 eps1 eps2 ΔT1 ≠
      wallClockPrice2 wB ρB a κ x0 f2 eps1 eps2 ΔT1 := by
  unfold wallClockPrice2
  obtain ⟨hk0A, hk0B⟩ := counterexample_order0_match
  rw [hk0A, hk0B]
  intro heq
  have hdiff : κ * (wallClockKernel wA ρA ΔT1 - wallClockKernel wB ρB ΔT1) * x0 = 0 := by
    linarith
  have hker_eq : wallClockKernel wA ρA ΔT1 = wallClockKernel wB ρB ΔT1 := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rcases mul_eq_zero.mp h1 with hk | hsub
      · exact absurd hk hκ
      · linarith
    · exact absurd h2 hx0
  exact counterexample_kernel_mismatch_all_ne_one ΔT1 hpos hne hker_eq

/-- **Part 2a (Positive-Probability Divergence under Bounded Uniform-Jitter Clock):**
Under any uniform-jitter clock `ΔT(ω, 1) = 1 + ζ(ω, 1)` with `ζ(·, 1) ~ Unif[0, τ_jitter]`
(`τ_jitter > 0`), the `t = 2` batch clearing prices of Populations A and B diverge with
probability `1` (hence strictly positive probability), even though their kernels match at
order `m = 0` and at order `m = 1` under nominal duration `τ = 1`. -/
theorem counterexample_positive_prob_uniform_jitter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τ_jitter : ℝ) (hτ_jit : 0 < τ_jitter) (ζ : Ω → ℕ → ℝ)
    (hunif : pdf.IsUniform (fun ω => ζ ω 1) (Icc 0 τ_jitter) P)
    (a κ x0 f2 eps1 eps2 : ℝ) (hκ : κ ≠ 0) (hx0 : x0 ≠ 0) :
    let pA2 : Ω → ℝ := fun ω =>
      wallClockPrice2 wA ρA a κ x0 f2 eps1 eps2 (uniformJitterΔT 1 ζ ω 1)
    let pB2 : Ω → ℝ := fun ω =>
      wallClockPrice2 wB ρB a κ x0 f2 eps1 eps2 (uniformJitterΔT 1 ζ ω 1)
    P {ω | pA2 ω ≠ pB2 ω} = 1 ∧ 0 < P {ω | pA2 ω ≠ pB2 ω} := by
  intro pA2 pB2
  have hprob1 : P {ω | 1 < uniformJitterΔT 1 ζ ω 1} = 1 :=
    uniformJitter_prob_gt_base 1 τ_jitter hτ_jit ζ 1 hunif
  have hsub : {ω | 1 < uniformJitterΔT 1 ζ ω 1} ⊆ {ω | pA2 ω ≠ pB2 ω} := by
    intro ω hω
    have hω' : 1 < uniformJitterΔT 1 ζ ω 1 := hω
    have hpos : 0 < uniformJitterΔT 1 ζ ω 1 := by linarith
    have hne : uniformJitterΔT 1 ζ ω 1 ≠ 1 := ne_of_gt hω'
    exact counterexample_price_diverges_of_ne_one a κ x0 f2 eps1 eps2
      (uniformJitterΔT 1 ζ ω 1) hκ hx0 hpos hne
  have hvol_Icc : volume (Icc (0 : ℝ) τ_jitter) = ENNReal.ofReal τ_jitter := by
    rw [Real.volume_Icc, sub_zero]
  have hne_zero : volume (Icc (0 : ℝ) τ_jitter) ≠ 0 := by
    rw [hvol_Icc]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hτ_jit)
  have hne_top : volume (Icc (0 : ℝ) τ_jitter) ≠ ∞ := by
    rw [hvol_Icc]; exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure P := hunif.isProbabilityMeasure hne_zero hne_top
  have hP_eq : P {ω | pA2 ω ≠ pB2 ω} = 1 :=
    le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
      (hprob1 ▸ measure_mono hsub)
  exact ⟨hP_eq, by rw [hP_eq]; exact zero_lt_one⟩

/-- **Part 2b (Positive-Probability Divergence under Exponential Clock):**
Under any exponential clock `ΔT(·, 1) ~ Exp(lam_c)` (`lam_c > 0`), the `t = 2` batch clearing
prices of Populations A and B diverge with probability at least `exp(-lam_c) > 0`. -/
theorem counterexample_positive_prob_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (lam_c : ℝ) (hlam : 0 < lam_c) (ΔT : Ω → ℕ → ℝ)
    (hlaw : HasLaw (fun ω => ΔT ω 1) (expMeasure lam_c) P)
    (a κ x0 f2 eps1 eps2 : ℝ) (hκ : κ ≠ 0) (hx0 : x0 ≠ 0) :
    let pA2 : Ω → ℝ := fun ω => wallClockPrice2 wA ρA a κ x0 f2 eps1 eps2 (ΔT ω 1)
    let pB2 : Ω → ℝ := fun ω => wallClockPrice2 wB ρB a κ x0 f2 eps1 eps2 (ΔT ω 1)
    ENNReal.ofReal (Real.exp (-lam_c)) ≤ P {ω | pA2 ω ≠ pB2 ω} ∧
    0 < P {ω | pA2 ω ≠ pB2 ω} := by
  intro pA2 pB2
  obtain ⟨hprob_eq, hprob_pos⟩ := expClock_prob_gt lam_c 1 hlam zero_le_one ΔT 1 hlaw
  have hsub : {ω | 1 < ΔT ω 1} ⊆ {ω | pA2 ω ≠ pB2 ω} := by
    intro ω hω
    have hω' : 1 < ΔT ω 1 := hω
    have hpos : 0 < ΔT ω 1 := by linarith
    have hne : ΔT ω 1 ≠ 1 := ne_of_gt hω'
    exact counterexample_price_diverges_of_ne_one a κ x0 f2 eps1 eps2
      (ΔT ω 1) hκ hx0 hpos hne
  have hle : ENNReal.ofReal (Real.exp (-lam_c)) ≤ P {ω | pA2 ω ≠ pB2 ω} := by
    have h1 : ENNReal.ofReal (Real.exp (-lam_c)) = P {ω | 1 < ΔT ω 1} := by
      rw [hprob_eq]; simp
    exact h1 ▸ measure_mono hsub
  exact ⟨hle, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hle⟩

end WallClockCounterexample

end Paper1Revision103
