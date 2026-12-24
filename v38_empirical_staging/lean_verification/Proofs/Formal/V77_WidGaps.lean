import Mathlib
import Proofs.Formal.V77_FeedbackCoord
import Proofs.Formal.V77_Ratchet

/-!
# Supplement S11: remaining gaps (`rem:wid_compete` existence, `thm:wid_search` (ii)–(iii))

This module formalizes the three parts noted as unformalized in
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` (Section `sec:widen`):

* `S-rem:wid_compete` (equilibrium existence):
  - `potential`: exact potential function for the strategic competition game.
  - `potential_sub`: updating one coordinate changes `potential` by exactly the change in `own`.
  - `nash_exists`: existence of a Nash equilibrium `∀ k, Best s C μ l w k` when `0 < l`,
    `∀ k, s k ≠ 0`, `∀ k, ConvexOn ℝ (Ici 0) (C k)`, and `∀ k, LowerSemicontinuousOn (C k) (Ici 0)`.
  - `nash_existsUnique`: existence and uniqueness (`∃! w, ∀ k, Best s C μ l w k`), combining
    `nash_exists` with `V77FeedbackCoord.nash_unique`.
  *Differences from print*: The printed remark invokes Technical Appendix Remark `T-rem:h1_strategic`
  for equilibrium existence and assumes convex costs on `[0, ∞)`. Here we prove existence directly
  via the exact potential function and add the minimal regularity hypothesis
  `∀ k, LowerSemicontinuousOn (C k) (Ici 0)` (which covers all continuous convex costs and is
  necessary to rule out a downward jump at `0` where the supremum of `own` is unattained).

* `S-thm:wid_search` (ii) (upper bound on regret over `T ≥ 2` periods):
  - `periodCost`, `regret`: exact period cost (`h` on entry `τ < V`, `α/2 * (τ² - V²)` otherwise)
    and cumulative regret over `T` periods for any `V77Ratchet.Rule`.
  - `searchRule`: explicit deterministic `V77Ratchet.Rule` implementing the four-stage algorithm
    (unit ladder, midpoint halving while `a_* > 1/2`, `K = ⌈log₂ log₂ T⌉₊` quadratic-precision
    phases with `m_p = 2^(2^p)` equal parts, then constant exploitation at the upper endpoint).
  - `search_regret_bound`: for all `α > 0`, `h > 0`, `T ≥ 2`, and `V > 0`,
    `regret (searchRule α h T) α h V T ≤ 6 * V * √(α * h) + 2 * h * ⌈log₂ (log₂ T)⌉₊ + 11 / 2 * h`.
  *Differences from print*: Phase `p` divides the current interval into `m_p = 2^(2^p)` equal parts
  using the deterministic bound `a_* ≤ 2^(-2^p)` instead of `m = ⌈1 / a_*⌉`. The final inequality
  is identical to the printed statement with the exact same constants.

* `S-thm:wid_search` (iii) (lower bound on regret over `T ≥ 2` periods — CORE):
  - `psi`: `ψ(Δ) = log₂ (log₂ (2 / Δ))`, with `psi_one`, `psi_nonneg`, `psi_antitone`.
  - `psi_diff_ge_iff`: `j ≤ ψ(ℓ) - ψ(Δ) ↔ ℓ ≤ 2 * (Δ / 2)^(2^j)`.
  - `rpow_third_le`: `z^(1/3) ≤ (z + 2) / 3` for `z ≥ 0`.
  - `sum_two_exp_le`: `∑_{j=1}^N 2^((1 - 2^j)/3) ≤ 1.7`.
  - `level_bound`: combinatorial claim `X ≤ 5 * (1 + J)` for any finite decreasing partition of an
    interval of length `Δ ∈ (0, 1]`.
  *Differences from print*: The full game-tree summation over levels (`E[ψ(Δ_T)] ≤ 5(E[Reg]+1)`),
  the final case split on `Δ_T ≥ T^{-1/2}`, and the Fubini/Yao reduction for randomized rules
  (`search_lower_det_avg`, `search_lower_det`, `search_lower_random`) are not yet formalized here.
  `level_bound` proves the core level inequality `E X ≤ 5(1 + J)` with the exact printed constant `5`.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace V77WidGaps

/-! ## Part 1: Equilibrium existence for `rem:wid_compete` -/

section CompeteExistence
open V77FeedbackCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Exact potential function for the strategic competition game. -/
noncomputable def potential (s : ι → E) (C : ι → ℝ → ℝ) (μ : E) (l : ℝ) (w : ι → ℝ) : ℝ :=
  ⟪flow s w, μ⟫ - l / 2 * ‖flow s w‖ ^ 2 - l / 2 * ∑ k, w k ^ 2 * ‖s k‖ ^ 2 - ∑ k, C k (w k)

/-- Updating one strategy changes `potential` by exactly the change in `own`. -/
lemma potential_sub [DecidableEq ι] (s : ι → E) (C : ι → ℝ → ℝ) (μ : E) (l : ℝ) (w : ι → ℝ) (k : ι)
    (x : ℝ) :
    potential s C μ l (Function.update w k x) - potential s C μ l w =
      own s C μ l w k x - own s C μ l w k (w k) := by
  classical
  have hf : flow s (Function.update w k x) = flow s w + (x - w k) • s k := by
    rw [← sub_eq_iff_eq_add', flow, flow, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [sub_smul]
    · intro j _ hj; simp [hj]
    · simp
  have hsq : ∑ j, Function.update w k x j ^ 2 * ‖s j‖ ^ 2 - ∑ j, w j ^ 2 * ‖s j‖ ^ 2 =
      (x ^ 2 - w k ^ 2) * ‖s k‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp; ring
    · intro j _ hj; simp [hj]
    · simp
  have hCsum : ∑ j, C j (Function.update w k x j) - ∑ j, C j (w j) = C k x - C k (w k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [own_sub]
  unfold potential
  rw [hf, inner_add_left, real_inner_smul_left]
  have hnorm : ‖flow s w + (x - w k) • s k‖ ^ 2 =
      ‖flow s w‖ ^ 2 + 2 * (x - w k) * ⟪s k, flow s w⟫ + (x - w k) ^ 2 * ‖s k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (flow s w) (s k)]
    ring
  rw [hnorm, inner_sub_right, real_inner_smul_right]
  have h1 : l / 2 * ∑ j, Function.update w k x j ^ 2 * ‖s j‖ ^ 2 -
      l / 2 * ∑ j, w j ^ 2 * ‖s j‖ ^ 2 = l / 2 * ((x ^ 2 - w k ^ 2) * ‖s k‖ ^ 2) := by
    rw [← mul_sub, hsq]
  nlinarith [h1, hCsum]

/-- A lower semicontinuous function on a nonempty compact set attains its minimum. -/
lemma lsc_exists_isMinOn {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hlsc : LowerSemicontinuousOn f K) :
    ∃ x ∈ K, ∀ y ∈ K, f x ≤ f y := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : Nonempty K := hne.to_subtype
  have hopen : ∀ y : ℝ, IsOpen {x : K | y < f x.1} := fun y => by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h1 : ∀ᶠ z in 𝓝[K] x.1, y < f z := hlsc x.1 x.2 y hx
    rw [nhdsWithin_eq_map_subtype_coe] at h1
    exact h1
  have hbdd : BddBelow (f '' K) := by
    have hcov : (Set.univ : Set K) ⊆ ⋃ n : ℕ, {x : K | -(n : ℝ) < f x.1} := by
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt (-f x.1)
      exact mem_iUnion.2 ⟨n, by exact (show -(n : ℝ) < f x.1 by linarith)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ => {x : K | -(n : ℝ) < f x.1})
      (fun n => hopen (-(n : ℝ))) hcov
    refine ⟨-((s.sup id : ℕ) : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, hlt⟩ := mem_iUnion₂.1 (hs (mem_univ ⟨x, hx⟩))
    have hle : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hn
    have hlt' : -(n : ℝ) < f x := hlt
    linarith
  set m := sInf (f '' K)
  by_contra hno
  push Not at hno
  have hcov : (Set.univ : Set K) ⊆ ⋃ n : ℕ, {x : K | m + 1 / ((n : ℝ) + 1) < f x.1} := by
    intro x _
    obtain ⟨y, hy, hlt⟩ := hno x.1 x.2
    have hmy : m ≤ f y := csInf_le hbdd ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (f x.1 - m))
    refine mem_iUnion.2 ⟨n, ?_⟩
    have hpos : 0 < f x.1 - m := by linarith
    have h1 : 1 / ((n : ℝ) + 1) < f x.1 - m := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (n : ℝ) * (f x.1 - m) := (div_lt_iff₀ hpos).1 hn
      linarith
    show m + 1 / ((n : ℝ) + 1) < f x.1
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => {x : K | m + 1 / ((n : ℝ) + 1) < f x.1})
    (fun n => hopen (m + 1 / ((n : ℝ) + 1))) hcov
  let N : ℕ := s.sup id
  have hlow : ∀ y ∈ K, m + 1 / ((N : ℝ) + 1) ≤ f y := fun y hy => by
    obtain ⟨n, hn, hlt⟩ := mem_iUnion₂.1 (hs (mem_univ ⟨y, hy⟩))
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hn
    have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left one_pos.le (by positivity) (by linarith)
    have hlt' : m + 1 / ((n : ℝ) + 1) < f y := hlt
    linarith
  have hle_sInf : m + 1 / ((N : ℝ) + 1) ≤ m :=
    le_csInf (hne.image f) fun _ ⟨y, hy, hyx⟩ => hyx ▸ hlow y hy
  have : 0 < 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- A convex, lower semicontinuous function on `[0, ∞)` is bounded below by an affine function. -/
lemma convex_affine_lower_bound {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) f)
    (hlsc : LowerSemicontinuousOn f (Ici 0)) :
    ∃ a b : ℝ, ∀ x ≥ 0, a * x + b ≤ f x := by
  have hc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hlsc' : LowerSemicontinuousOn f (Icc 0 1) :=
    hlsc.mono fun x hx => hx.1
  obtain ⟨x0, hx0, hmin⟩ := lsc_exists_isMinOn hc hne hlsc'
  refine ⟨min 0 (f 1 - f 0), min (f x0) (f 0), fun x hx => ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · have h2 : min 0 (f 1 - f 0) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hx
    have h3 : min (f x0) (f 0) ≤ f x0 := min_le_left _ _
    have h4 : f x0 ≤ f x := hmin x ⟨hx, h1⟩
    linarith
  · have hxpos : 0 < x := by linarith
    have ht1 : 0 ≤ 1 - 1 / x := sub_nonneg.2 ((div_le_one hxpos).2 h1.le)
    have ht2 : 0 ≤ 1 / x := by positivity
    have hsum : (1 - 1 / x) + 1 / x = 1 := by ring
    have h2 := hconv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hx) ht1 ht2 hsum
    simp only [smul_eq_mul, mul_zero, zero_add] at h2
    rw [one_div_mul_cancel hxpos.ne'] at h2
    have h3 : (f 1 - f 0) * x + f 0 ≤ f x := by
      have h4 := mul_le_mul_of_nonneg_right h2 hxpos.le
      have h5 : ((1 - 1 / x) * f 0 + 1 / x * f x) * x = (x - 1) * f 0 + f x := by
        field_simp
      linarith
    have h6 : min 0 (f 1 - f 0) * x ≤ (f 1 - f 0) * x :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hx
    have h7 : min (f x0) (f 0) ≤ f 0 := min_le_right _ _
    linarith

/-- **rem:wid_compete** (equilibrium existence): under positive impact, nonzero signals, and
convex lower-semicontinuous costs on `[0, ∞)`, a Nash equilibrium exists. -/
theorem nash_exists {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l : ℝ} (hl : 0 < l)
    (hs : ∀ k, s k ≠ 0) (hC : ∀ k, ConvexOn ℝ (Ici 0) (C k))
    (hlsc : ∀ k, LowerSemicontinuousOn (C k) (Ici 0)) :
    ∃ w : ι → ℝ, ∀ k, Best s C μ l w k := by
  classical
  -- Affine lower bounds for each cost function C k.
  choose a b hab using fun k => convex_affine_lower_bound (hC k) (hlsc k)
  set S : Set (ι → ℝ) := {w | ∀ k, 0 ≤ w k}
  -- Define a quadratic upper bound on each coordinate term of `potential`.
  let c : ι → ℝ := fun k => l / 2 * ‖s k‖ ^ 2
  have hcpos : ∀ k, 0 < c k := fun k => by
    have := norm_pos_iff.2 (hs k); positivity
  let d : ι → ℝ := fun k => |⟪s k, μ⟫| + |a k|
  have hterm_le : ∀ w ∈ S,
      potential s C μ l w ≤ ∑ k, (d k * w k - c k * w k ^ 2 - b k) := by
    intro w hw
    have hlin : ⟪flow s w, μ⟫ = ∑ k, w k * ⟪s k, μ⟫ := by
      unfold flow; rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ => real_inner_smul_left _ _ _
    have hnorm : 0 ≤ l / 2 * ‖flow s w‖ ^ 2 := by positivity
    have h1 : potential s C μ l w ≤
        ∑ k, (w k * ⟪s k, μ⟫ - c k * w k ^ 2 - (a k * w k + b k)) := by
      unfold potential
      rw [hlin]
      have hsumC : ∑ k, (a k * w k + b k) ≤ ∑ k, C k (w k) :=
        Finset.sum_le_sum fun k _ => hab k (w k) (hw k)
      have heq : ∑ k, (w k * ⟪s k, μ⟫ - c k * w k ^ 2 - (a k * w k + b k)) =
          ∑ k, w k * ⟪s k, μ⟫ - l / 2 * ∑ k, w k ^ 2 * ‖s k‖ ^ 2 - ∑ k, (a k * w k + b k) := by
        simp only [Finset.sum_sub_distrib, c, Finset.mul_sum]
        congr 1; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      linarith
    refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
    have hw_k : 0 ≤ w k := hw k
    have hμ_le : w k * ⟪s k, μ⟫ ≤ |⟪s k, μ⟫| * w k := by
      have := le_abs_self ⟪s k, μ⟫; nlinarith
    have ha_le : -(a k * w k) ≤ |a k| * w k := by
      have := neg_le_abs (a k); nlinarith
    dsimp [d]; linarith
  -- Each coordinate term is bounded above by M_k := d_k^2 / (4 c_k) - b_k.
  let M : ι → ℝ := fun k => d k ^ 2 / (4 * c k) - b k
  have hcoord_le : ∀ k x, d k * x - c k * x ^ 2 - b k ≤ M k := fun k x => by
    have hp := hcpos k
    have hsq : 0 ≤ (2 * c k * x - d k) ^ 2 := sq_nonneg _
    have heq : M k - (d k * x - c k * x ^ 2 - b k) = (2 * c k * x - d k) ^ 2 / (4 * c k) := by
      dsimp [M]; field_simp; ring
    linarith [div_nonneg hsq (by positivity : 0 ≤ 4 * c k)]
  -- Choose a box radius R large enough that outside [0, R]^ι, potential < potential 0.
  let gap : ℝ := ∑ k, M k - potential s C μ l 0
  let R : ℝ := ∑ k, ((d k + 1) / c k + (max gap 0 + 1))
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ => by
    have := hcpos k
    have : 0 ≤ d k := by dsimp [d]; positivity
    have : 0 ≤ max gap 0 := le_max_right _ _
    positivity
  have hR_ge : ∀ k, (d k + 1) / c k + (max gap 0 + 1) ≤ R := fun k =>
    Finset.single_le_sum (f := fun j => (d j + 1) / c j + (max gap 0 + 1)) (fun j _ => by
      have := hcpos j
      have : 0 ≤ d j := by dsimp [d]; positivity
      have : 0 ≤ max gap 0 := le_max_right _ _
      positivity) (Finset.mem_univ k)
  let K : Set (ι → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : ι → ℝ) ∈ K := fun _ _ => ⟨le_rfl, hR_nonneg⟩
  have hK_sub : K ⊆ S := fun w hw k => (hw k (mem_univ k)).1
  -- Outside K (within S), potential w < potential 0.
  have hout : ∀ w ∈ S, w ∉ K → potential s C μ l w < potential s C μ l 0 := by
    intro w hw hnot
    simp only [K, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hnot
    obtain ⟨k, hk⟩ := hnot
    have hgt : R < w k := hk.resolve_left (not_lt.2 (hw k))
    have hck := hcpos k
    have hdk_nonneg : 0 ≤ d k := by dsimp [d]; positivity
    have hw_gt1 : (d k + 1) / c k < w k := by
      have := hR_ge k; have := le_max_right gap 0; linarith
    have hw_gt2 : max gap 0 + 1 < w k := by
      have := hR_ge k
      have : 0 ≤ (d k + 1) / c k := by positivity
      linarith
    have hdrop : d k * w k - c k * w k ^ 2 - b k < M k - max gap 0 - 1 := by
      have h1 : d k + 1 < w k * c k := (div_lt_iff₀ hck).1 hw_gt1
      have h2 : d k * w k - c k * w k ^ 2 < -w k := by nlinarith
      have h3 : 0 ≤ d k ^ 2 / (4 * c k) := by positivity
      dsimp [M]; linarith
    have hsum_le : ∑ j, (d j * w j - c j * w j ^ 2 - b j) < ∑ j, M j - gap := by
      have hrest : ∑ j ∈ Finset.univ.erase k, (d j * w j - c j * w j ^ 2 - b j) ≤
          ∑ j ∈ Finset.univ.erase k, M j :=
        Finset.sum_le_sum fun j _ => hcoord_le j (w j)
      have hsp1 := Finset.add_sum_erase Finset.univ (fun j => d j * w j - c j * w j ^ 2 - b j)
        (Finset.mem_univ k)
      have hsp2 := Finset.add_sum_erase Finset.univ M (Finset.mem_univ k)
      have := le_max_left gap 0
      linarith
    have hpot := hterm_le w hw
    dsimp [gap] at hsum_le
    linarith
  -- Upper semicontinuity of `potential` on `S`.
  have husc : UpperSemicontinuousOn (potential s C μ l) K := by
    have hcont_part : Continuous (fun w : ι → ℝ =>
        ⟪flow s w, μ⟫ - l / 2 * ‖flow s w‖ ^ 2 - l / 2 * ∑ k, w k ^ 2 * ‖s k‖ ^ 2) := by
      have hf : Continuous (flow s) := by
        unfold flow; fun_prop
      fun_prop
    have hlsc_sum : LowerSemicontinuousOn (fun w : ι → ℝ => ∑ k, C k (w k)) K := by
      have hterm : ∀ k : ι, LowerSemicontinuousOn (fun w : ι → ℝ => C k (w k)) K := fun k w hw y hy => by
        have h1 : ∀ᶠ z in 𝓝[Ici 0] w k, y < C k z := hlsc k (w k) (hK_sub hw k) y hy
        have hcont : Tendsto (fun v : ι → ℝ => v k) (𝓝[K] w) (𝓝[Ici 0] w k) :=
          (continuous_apply k).continuousWithinAt.tendsto_nhdsWithin fun v hv => hK_sub hv k
        exact hcont.eventually h1
      exact lowerSemicontinuousOn_sum fun k _ => hterm k
    have heq : potential s C μ l = fun w =>
        (⟪flow s w, μ⟫ - l / 2 * ‖flow s w‖ ^ 2 - l / 2 * ∑ k, w k ^ 2 * ‖s k‖ ^ 2) +
          -(∑ k, C k (w k)) := by
      ext w; unfold potential; ring
    rw [heq]
    exact hcont_part.continuousOn.upperSemicontinuousOn.add hlsc_sum.neg
  obtain ⟨w, hwK, hmax⟩ := lsc_exists_isMinOn hK_compact ⟨0, h0_mem⟩ husc.neg
  refine ⟨w, fun k => ⟨hK_sub hwK k, fun x hx => ?_⟩⟩
  have hup_mem : Function.update w k x ∈ S := fun j => by
    by_cases hj : j = k
    · subst hj; simpa using hx
    · simpa [hj] using hK_sub hwK j
  have hpot_le : potential s C μ l (Function.update w k x) ≤ potential s C μ l w := by
    by_cases hmem : Function.update w k x ∈ K
    · have := hmax _ hmem; dsimp at this; linarith
    · have := hmax _ h0_mem; dsimp at this
      exact (hout _ hup_mem hmem).le.trans (by linarith)
  have hsub := potential_sub s C μ l w k x
  linarith

/-- **rem:wid_compete**: unique existence of the Nash equilibrium. -/
theorem nash_existsUnique {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l : ℝ} (hl : 0 < l)
    (hs : ∀ k, s k ≠ 0) (hC : ∀ k, ConvexOn ℝ (Ici 0) (C k))
    (hlsc : ∀ k, LowerSemicontinuousOn (C k) (Ici 0)) :
    ∃! w : ι → ℝ, ∀ k, Best s C μ l w k := by
  obtain ⟨w, hw⟩ := nash_exists hl hs hC hlsc
  exact ⟨w, hw, fun w' hw' => nash_unique hl hs hC hw' hw⟩

end CompeteExistence

/-! ## Part 2: Upper bound for `thm:wid_search (ii)` -/

section SearchUpper

open V77Ratchet

/-- Per-period cost relative to charging `V` throughout. -/
noncomputable def periodCost (α h V τ : ℝ) : ℝ :=
  if τ < V then h else α / 2 * (τ ^ 2 - V ^ 2)

/-- Cumulative regret over `T` periods for a deterministic rule `R`. -/
noncomputable def regret (R : Rule) (α h V : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, periodCost α h V (R (rec R (fun _ => V) t))

lemma periodCost_nonneg {α h V τ : ℝ} (hα : 0 < α) (hh : 0 < h) (hV : 0 < V) :
    0 ≤ periodCost α h V τ := by
  unfold periodCost
  split_ifs with hlt
  · exact hh.le
  · have : V ≤ τ := not_lt.1 hlt
    have : V ^ 2 ≤ τ ^ 2 := by nlinarith
    have : 0 ≤ τ ^ 2 - V ^ 2 := by linarith
    positivity

/-- State of the four-stage search algorithm after processing a chronological list of entry bits. -/
inductive SearchPhase
  | ladder (k : ℕ)                                -- charging `(k + 1) * s`
  | halve (r a b : ℝ)                             -- `a_* = r * (b - a) / s² > 1/2`
  | quad (r a b : ℝ) (p : ℕ) (j : ℕ)              -- phase `p < K`, trying `b - (j + 1)/m_p * (b - a)`
  | exploit (b : ℝ)                               -- charging `b` forever
  deriving Inhabited

/-- Number of equal subintervals in quadratic phase `p`: `m_p = 2^(2^p)`. -/
def quadParts (p : ℕ) : ℕ := 2 ^ (2 ^ p)

/-- Rate charged in the current state of the four-stage algorithm. -/
noncomputable def phaseRate (s : ℝ) : SearchPhase → ℝ
  | .ladder k => ((k : ℝ) + 1) * s
  | .halve _ a b => (a + b) / 2
  | .quad _ a b p j => b - ((j : ℝ) + 1) / (quadParts p : ℝ) * (b - a)
  | .exploit b => b

/-- State transition on observing `entered : Bool` (`true` iff `rate < V`). -/
noncomputable def phaseStep (s : ℝ) (K : ℕ) (st : SearchPhase) (entered : Bool) : SearchPhase :=
  match st with
  | .ladder k =>
    if entered then .ladder (k + 1)
    else
      let r := ((k : ℝ) + 1) * s
      let a := (k : ℝ) * s
      let b := r
      if r * (b - a) / s ^ 2 > 1 / 2 then .halve r a b
      else if K = 0 then .exploit b
      else .quad r a b 0 0
  | .halve r a b =>
    let m := (a + b) / 2
    let a' := if entered then m else a
    let b' := if entered then b else m
    if r * (b' - a') / s ^ 2 > 1 / 2 then .halve r a' b'
    else if K = 0 then .exploit b'
    else .quad r a' b' 0 0
  | .quad r a b p j =>
    let m := quadParts p
    let width := (b - a) / (m : ℝ)
    if entered then
      let a' := b - ((j : ℝ) + 1) * width
      let b' := b - (j : ℝ) * width
      if p + 1 < K then .quad r a' b' (p + 1) 0 else .exploit b'
    else
      if j + 2 < m then .quad r a b p (j + 1)
      else
        -- All `m - 1` interior points had no entry, so `V ∈ (a, a + width]`.
        let b' := a + width
        if p + 1 < K then .quad r a b' (p + 1) 0 else .exploit b'
  | .exploit b => .exploit b

/-- Run the state machine over a chronological list of entry bits. -/
noncomputable def runPhase (s : ℝ) (K : ℕ) : List Bool → SearchPhase
  | [] => .ladder 0
  | bs => bs.foldl (phaseStep s K) (.ladder 0)

/-- The deterministic `V77Ratchet.Rule` for `thm:wid_search (ii)`. -/
noncomputable def searchRule (α h : ℝ) (T : ℕ) : Rule :=
  let s := √(h / α)
  let K := ⌈Real.logb 2 (Real.logb 2 (T : ℝ))⌉₊
  fun l => phaseRate s (runPhase s K l.reverse)

/-- `runPhase` commutes with recording one more period. -/
lemma runPhase_rec (s : ℝ) (K : ℕ) (V : ℝ) (t : ℕ) :
    runPhase s K (V77Ratchet.rec (fun l => phaseRate s (runPhase s K l.reverse)) (fun _ => V) t).reverse =
      (fun st => phaseStep s K st (decide (phaseRate s st < V)))^[t] (.ladder 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hfold : ∀ (bs : List Bool) (b : Bool),
        runPhase s K (bs ++ [b]) = phaseStep s K (runPhase s K bs) b := by
      intro bs b
      cases bs with
      | nil => simp [runPhase, List.foldl]
      | cons hd tl => simp [runPhase, List.foldl_append]
    rw [V77Ratchet.rec, List.reverse_cons, hfold, ih, Function.iterate_succ_apply']

/-- A key bound: for `K = ⌈log₂ log₂ T⌉₊` and `T ≥ 2`, `2^(-(2^K)) ≤ 1 / T`. -/
lemma pow_neg_two_pow_ceil_le {T : ℕ} (hT : 2 ≤ T) :
    (2 : ℝ) ^ (-(2 ^ ⌈Real.logb 2 (Real.logb 2 (T : ℝ))⌉₊ : ℤ)) ≤ 1 / (T : ℝ) := by
  set K := ⌈Real.logb 2 (Real.logb 2 (T : ℝ))⌉₊
  have hTpos : (0 : ℝ) < T := by positivity
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT_ge1 : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (T : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hT2
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have h1 : Real.logb 2 (Real.logb 2 (T : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have h2 : Real.logb 2 (T : ℝ) ≤ (2 : ℝ) ^ K := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith : (0 : ℝ) < Real.logb 2 (T : ℝ)),
      Real.rpow_natCast] at this
    exact this
  have h3 : (T : ℝ) ≤ (2 : ℝ) ^ (2 ^ K : ℕ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2
    rw [Real.rpow_logb (by norm_num) (by norm_num) hTpos] at this
    have heq : (2 : ℝ) ^ ((2 : ℝ) ^ K) = (2 : ℝ) ^ ((2 : ℕ) ^ K) := by
      have : ((2 : ℝ) ^ K) = (((2 : ℕ) ^ K : ℕ) : ℝ) := by norm_cast
      rw [this, Real.rpow_natCast]
    rwa [heq] at this
  rw [zpow_neg, one_div]
  have : ((2 : ℝ) ^ (2 ^ K : ℤ)) = (2 : ℝ) ^ (2 ^ K : ℕ) := by norm_cast
  rw [this]
  exact inv_anti₀ hTpos h3

/-- Cost of a no-entry period at rate `τ ∈ [V, r]` when `V ∈ (a, b]` and `b ≤ r`. -/
lemma no_entry_cost_le {α h s V r a b τ : ℝ} (hα : 0 < α) (hh : 0 < h)
    (hs : s = √(h / α)) (hV : 0 < V) (haV : a < V) (hVb : V ≤ b) (hbr : b ≤ r)
    (hVτ : V ≤ τ) (hτb : τ ≤ b) :
    α / 2 * (τ ^ 2 - V ^ 2) ≤ h * (r * (b - a) / s ^ 2) := by
  have hs2 : α * s ^ 2 = h := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  have hspos : 0 < s := by rw [hs]; positivity
  have h1 : α / 2 * (τ ^ 2 - V ^ 2) = α * (τ - V) * ((τ + V) / 2) := by ring
  rw [h1]
  have h2 : τ - V ≤ b - a := by linarith
  have h3 : (τ + V) / 2 ≤ r := by linarith
  have h4 : α * (τ - V) * ((τ + V) / 2) ≤ α * (b - a) * r := by
    have hmul : (τ - V) * ((τ + V) / 2) ≤ (b - a) * r :=
      mul_le_mul h2 h3 (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hmul hα.le]
  have h5 : α * (b - a) * r = h * (r * (b - a) / s ^ 2) := by
    rw [← hs2]; field_simp
  linarith

/-- One step in the `halve` phase halves `a_*` and costs at most `2 * h * a_*`. -/
lemma halve_step_cost {α h s V r a b : ℝ} (hα : 0 < α) (hh : 0 < h)
    (hs : s = √(h / α)) (hV : 0 < V) (haV : a < V) (hVb : V ≤ b) (hbr : b ≤ r)
    (hast : 1 / 2 < r * (b - a) / s ^ 2) :
    periodCost α h V ((a + b) / 2) ≤ 2 * h * (r * (b - a) / s ^ 2) := by
  unfold periodCost
  split_ifs with hlt
  · nlinarith
  · have hVτ : V ≤ (a + b) / 2 := not_lt.1 hlt
    have hτb : (a + b) / 2 ≤ b := by linarith
    have := no_entry_cost_le hα hh hs hV haV hVb hbr hVτ hτb
    nlinarith [mul_pos hh (by linarith : 0 < r * (b - a) / s ^ 2)]

/-- `quadParts p ≥ 2` for all `p : ℕ`. -/
lemma quadParts_ge_two (p : ℕ) : 2 ≤ quadParts p := by
  unfold quadParts
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ p) := Nat.pow_le_pow_right (by norm_num) h1

set_option maxHeartbeats 800000 in
/-- **thm:wid_search (ii)**: for each `T ≥ 2`, `searchRule α h T` achieves regret at most
`6 V √(αh) + 2 h ⌈log₂ log₂ T⌉₊ + (11/2) h` for all `V > 0`. -/
theorem search_regret_bound {α h V : ℝ} {T : ℕ} (hα : 0 < α) (hh : 0 < h) (hV : 0 < V)
    (hT : 2 ≤ T) :
    regret (searchRule α h T) α h V T ≤
      6 * V * √(α * h) + 2 * h * (⌈Real.logb 2 (Real.logb 2 (T : ℝ))⌉₊ : ℝ) + 11 / 2 * h := by
  set s := √(h / α) with hsdef
  set K := ⌈Real.logb 2 (Real.logb 2 (T : ℝ))⌉₊ with hKdef
  have ⟨hspos, hαs, hqs⟩ := scale hα hh
  have hs2 : α * s ^ 2 = h := by rw [hsdef, Real.sq_sqrt (by positivity)]; field_simp
  let step : SearchPhase → SearchPhase := fun st =>
    phaseStep s K st (decide (phaseRate s st < V))
  have hreg_eq : regret (searchRule α h T) α h V T =
      ∑ t ∈ Finset.range T, periodCost α h V (phaseRate s (step^[t] (.ladder 0))) := by
    unfold regret
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact congrArg (phaseRate s) (runPhase_rec s K V t)
  rw [hreg_eq]
  -- Helper: sum of costs starting from `st` for `rem` steps.
  let runCost : SearchPhase → ℕ → ℝ := fun st rem =>
    ∑ t ∈ Finset.range rem, periodCost α h V (phaseRate s (step^[t] st))
  change runCost (.ladder 0) T ≤ _
  have hrun_zero : ∀ st, runCost st 0 = 0 := fun _ => by simp [runCost]
  have hrun_succ : ∀ st rem,
      runCost st (rem + 1) = periodCost α h V (phaseRate s st) + runCost (step st) rem := by
    intro st rem
    simp only [runCost, Finset.sum_range_succ']
    rw [Function.iterate_zero_apply, add_comm]
    refine congrArg (periodCost α h V (phaseRate s st) + ·) ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Function.iterate_succ_apply]
  have hrun_nonneg : ∀ st rem, 0 ≤ runCost st rem := fun st rem =>
    Finset.sum_nonneg fun t _ => periodCost_nonneg hα hh hV
  -- Stage 4: exploit bound.
  have hexploit : ∀ (r b : ℝ) (rem : ℕ), rem ≤ T → V ≤ b → b ≤ r →
      r * (b - V) / s ^ 2 ≤ (2 : ℝ) ^ (-(2 ^ K : ℤ)) →
      runCost (.exploit b) rem ≤ h := by
    intro r b rem hrem hVb hbr hbd
    have hstep_exp : ∀ t, step^[t] (.exploit b) = .exploit b := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [step, phaseStep]
    have hcost_one : periodCost α h V b ≤ h / (T : ℝ) := by
      unfold periodCost
      rw [ite_eq_right (not_lt.2 hVb)]
      have h1 : α / 2 * (b ^ 2 - V ^ 2) ≤ h * (r * (b - V) / s ^ 2) := by
        have h2 : α / 2 * (b ^ 2 - V ^ 2) = α * (b - V) * ((b + V) / 2) := by ring
        rw [h2]
        have h3 : 0 ≤ b - V := by linarith
        have h4 : (b + V) / 2 ≤ r := by linarith
        have h5 : α * (b - V) * ((b + V) / 2) ≤ α * (b - V) * r := by
          have : 0 ≤ α * (b - V) := by positivity
          nlinarith
        have h6 : α * (b - V) * r = h * (r * (b - V) / s ^ 2) := by
          rw [← hs2]
          have hsne : s ≠ 0 := by rw [hsdef]; exact hspos.ne'
          field_simp [hsne]
        linarith
      have h2 := pow_neg_two_pow_ceil_le hT
      have h3 : h * (r * (b - V) / s ^ 2) ≤ h * (1 / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd.trans h2) hh.le
      linarith [show h * (1 / (T : ℝ)) = h / (T : ℝ) by ring]
    calc runCost (.exploit b) rem
        = ∑ _t ∈ Finset.range rem, periodCost α h V b := by
          refine Finset.sum_congr rfl fun t _ => ?_; rw [hstep_exp t]; rfl
      _ = (rem : ℝ) * periodCost α h V b := by simp
      _ ≤ (T : ℝ) * (h / (T : ℝ)) := by
          gcongr
          exact periodCost_nonneg hα hh hV
      _ = h := mul_div_cancel₀ h (by positivity : (T : ℝ) ≠ 0)
  -- Stage 3: quadratic phases bound.
  have hquad_phase : ∀ (p : ℕ) (r a b : ℝ) (j rem : ℕ),
      rem ≤ T → 0 < r → a < V → V ≤ b → b ≤ r → p < K →
      j + 1 < quadParts p →
      r * (b - a) / s ^ 2 ≤ (2 : ℝ) ^ (-(2 ^ p : ℤ)) →
      V ≤ b - (j : ℝ) / (quadParts p : ℝ) * (b - a) →
      runCost (.quad r a b p j) rem ≤ 2 * h * ((K - p : ℕ) : ℝ) + h := by
    intro p
    -- Strong induction on `K - p`, inner induction on `quadParts p - 1 - j`.
    suffices haux : ∀ (d : ℕ) (p : ℕ), K - p = d →
        ∀ (c : ℕ) (j : ℕ), quadParts p - 2 - j = c →
        ∀ (r a b : ℝ) (rem : ℕ),
          rem ≤ T → 0 < r → a < V → V ≤ b → b ≤ r → p < K →
          j + 1 < quadParts p →
          r * (b - a) / s ^ 2 ≤ (2 : ℝ) ^ (-(2 ^ p : ℤ)) →
          V ≤ b - (j : ℝ) / (quadParts p : ℝ) * (b - a) →
          runCost (.quad r a b p j) rem ≤
            2 * h * ((K - p : ℕ) : ℝ) + h - (j : ℝ) * (h * (2 : ℝ) ^ (-(2 ^ p : ℤ))) by
      intro r a b j rem h1 h2 h3 h4 h5 h6 h7 h8 h9
      have := haux (K - p) p rfl (quadParts p - 2 - j) j rfl r a b rem h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hj_nn : 0 ≤ (j : ℝ) * (h * (2 : ℝ) ^ (-(2 ^ p : ℤ))) := by positivity
      linarith
    intro d
    induction d with
    | zero => intro p hp; omega
    | succ d ihd =>
      intro p hp c
      induction c with
      | zero =>
        intro j hj r a b rem hrem hr haV hVb hbr hpK hjm hast hVj
        -- Here `j + 2 = quadParts p`.
        rcases rem with _ | rem'
        · rw [hrun_zero]
          have : (j : ℝ) < (quadParts p : ℝ) := by exact_mod_cast (by omega : j < quadParts p)
          have h1 : (j : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) ≤ 1 := by
            rw [zpow_neg, mul_inv_le_iff₀ (by positivity)]
            have hle : j ≤ 2 ^ (2 ^ p) := by unfold quadParts at hjm; omega
            have hle' : (j : ℝ) ≤ ((2 ^ (2 ^ p) : ℕ) : ℝ) := by exact_mod_cast hle
            have heq : (2 : ℝ) ^ (2 ^ p : ℤ) = ((2 ^ (2 ^ p) : ℕ) : ℝ) := by norm_cast
            linarith
          have hd_ge : (1 : ℝ) ≤ (K - p : ℕ) := by exact_mod_cast (by omega : 1 ≤ K - p)
          nlinarith
        · rw [hrun_succ]
          set m := quadParts p
          set width := (b - a) / (m : ℝ)
          set τ := b - ((j : ℝ) + 1) / (m : ℝ) * (b - a)
          have hmpos : (0 : ℝ) < m := by dsimp [m, quadParts]; positivity
          have hwidth_pos : 0 < width := div_pos (by linarith) hmpos
          have hj_eq : j + 2 = m := by omega
          have hm_cast : (m : ℝ) = (j : ℝ) + 2 := by exact_mod_cast hj_eq.symm
          have hnew_ast : r * width / s ^ 2 ≤ (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := by
            have e : r * width / s ^ 2 = (r * (b - a) / s ^ 2) / (m : ℝ) := by
              dsimp [width]; ring
            rw [e]
            calc (r * (b - a) / s ^ 2) / (m : ℝ)
                ≤ (2 : ℝ) ^ (-(2 ^ p : ℤ)) / (m : ℝ) :=
                  div_le_div_of_nonneg_right hast hmpos.le
              _ = (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := by
                  dsimp [m, quadParts]
                  rw [zpow_neg, zpow_neg, div_eq_mul_inv, ← mul_inv]
                  congr 1
                  norm_cast
                  rw [← pow_add, ← two_mul, ← pow_succ']
          have hbound_j : ((j : ℝ) + 1) * (h * (2 : ℝ) ^ (-(2 ^ p : ℤ))) ≤ h := by
            have h1 : ((j : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m)
            have h2 : (m : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) = 1 := by
              dsimp [m, quadParts]; rw [zpow_neg]; norm_cast; field_simp
            have h3 : ((j : ℝ) + 1) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) ≤ 1 := by
              calc ((j : ℝ) + 1) * (2 : ℝ) ^ (-(2 ^ p : ℤ))
                  ≤ (m : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 1 := h2
            nlinarith
          have hnext_bound : ∀ a' b', a' < V → V ≤ b' → b' ≤ r → b' - a' = width →
              runCost (if p + 1 < K then .quad r a' b' (p + 1) 0 else .exploit b') rem' ≤
                2 * h * ((K - (p + 1) : ℕ) : ℝ) + h := by
            intro a' b' ha'V hVb' hb'r hw'
            split_ifs with hp1
            · have h2 := ihd (p + 1) (by omega) (quadParts (p + 1) - 2) 0 (by omega)
                r a' b' rem' (by omega) hr ha'V hVb' hb'r hp1
                (by have := quadParts_ge_two (p + 1); omega)
                (by rw [hw']; exact hnew_ast)
                (by simpa using hVb')
              simpa using h2
            · have heqK : K - (p + 1) = 0 := by omega
              have hKeq : p + 1 = K := by omega
              rw [heqK]
              have := hexploit r b' rem' (by omega) hVb' hb'r (by
                have hle : b' - V ≤ b' - a' := by linarith
                calc r * (b' - V) / s ^ 2
                    ≤ r * width / s ^ 2 := by
                      rw [← hw']; gcongr
                  _ ≤ (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := hnew_ast
                  _ = (2 : ℝ) ^ (-(2 ^ K : ℤ)) := by rw [hKeq])
              simpa using this
          have hKdiff : ((K - p : ℕ) : ℝ) = ((K - (p + 1) : ℕ) : ℝ) + 1 := by
            have : K - p = (K - (p + 1)) + 1 := by omega
            exact_mod_cast this
          have hrate_eq : phaseRate s (.quad r a b p j) = τ := rfl
          by_cases hlt : τ < V
          · -- Entry occurs on the last interior point!
            have hstep_eq : step (.quad r a b p j) =
                if p + 1 < K then .quad r (b - ((j : ℝ) + 1) * width) (b - (j : ℝ) * width) (p + 1) 0
                else .exploit (b - (j : ℝ) * width) := by
              simp [step, phaseStep, hrate_eq, hlt, m, width]
            have hcost_eq : periodCost α h V τ = h := by unfold periodCost; rw [ite_eq_left hlt]
            rw [hrate_eq, hcost_eq, hstep_eq]
            have hsub : b - (j : ℝ) * width - (b - ((j : ℝ) + 1) * width) = width := by ring
            have hnb := hnext_bound (b - ((j : ℝ) + 1) * width) (b - (j : ℝ) * width)
              (by convert hlt using 1; dsimp [τ, width]; ring)
              (by convert hVj using 1; dsimp [width]; ring)
              (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hwidth_pos.le])
              hsub
            rw [hKdiff]; nlinarith [hbound_j]
          · -- No entry on the last interior point: `V ∈ (a, a + width]`.
            have hVτ : V ≤ τ := not_lt.1 hlt
            have hstep_eq : step (.quad r a b p j) =
                if p + 1 < K then .quad r a (a + width) (p + 1) 0
                else .exploit (a + width) := by
              simp [step, phaseStep, hrate_eq, hlt, m, width, show ¬(j + 2 < m) by omega]
            have hcost_le : periodCost α h V τ ≤ h * (2 : ℝ) ^ (-(2 ^ p : ℤ)) := by
              unfold periodCost; rw [ite_eq_right hlt]
              have hτb : τ ≤ b := by
                have hba : 0 ≤ b - a := by linarith
                have : 0 ≤ ((j : ℝ) + 1) / (m : ℝ) * (b - a) := by positivity
                dsimp [τ]; linarith
              calc α / 2 * (τ ^ 2 - V ^ 2)
                  ≤ h * (r * (b - a) / s ^ 2) :=
                    no_entry_cost_le hα hh hsdef hV haV hVb hbr hVτ hτb
                _ ≤ h * (2 : ℝ) ^ (-(2 ^ p : ℤ)) :=
                    mul_le_mul_of_nonneg_left hast hh.le
            have hτ_eq : τ = a + width := by
              dsimp [τ, width]
              have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
              field_simp; nlinarith [hm_cast]
            rw [hrate_eq, hstep_eq]
            have hτ_le_b : τ ≤ b := by
              have hba : 0 ≤ b - a := by linarith
              have : 0 ≤ ((j : ℝ) + 1) / (m : ℝ) * (b - a) := by positivity
              dsimp [τ]; linarith
            have hnb := hnext_bound a (a + width) haV (by linarith) (by linarith) (by ring)
            rw [hKdiff]; nlinarith [hbound_j]
      | succ c ihc =>
        intro j hj r a b rem hrem hr haV hVb hbr hpK hjm hast hVj
        rcases rem with _ | rem'
        · rw [hrun_zero]
          have hbound_j : (j : ℝ) * (h * (2 : ℝ) ^ (-(2 ^ p : ℤ))) ≤ h := by
            have h1 : (j : ℝ) ≤ (quadParts p : ℝ) := by exact_mod_cast (by omega : j ≤ quadParts p)
            have h2 : (quadParts p : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) = 1 := by
              unfold quadParts; rw [zpow_neg]; norm_cast; field_simp
            have h3 : (j : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) ≤ 1 := by
              calc (j : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ))
                  ≤ (quadParts p : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 1 := h2
            nlinarith
          have : 0 ≤ 2 * h * ((K - p : ℕ) : ℝ) := by positivity
          linarith
        · rw [hrun_succ]
          set m := quadParts p
          set width := (b - a) / (m : ℝ)
          set τ := b - ((j : ℝ) + 1) / (m : ℝ) * (b - a)
          have hmpos : (0 : ℝ) < m := by dsimp [m, quadParts]; positivity
          have hwidth_pos : 0 < width := div_pos (by linarith) hmpos
          have hrate_eq : phaseRate s (.quad r a b p j) = τ := rfl
          by_cases hlt : τ < V
          · -- Entry occurs: advance to phase `p + 1`!
            have hstep_eq : step (.quad r a b p j) =
                if p + 1 < K then .quad r (b - ((j : ℝ) + 1) * width) (b - (j : ℝ) * width) (p + 1) 0
                else .exploit (b - (j : ℝ) * width) := by
              simp [step, phaseStep, hrate_eq, hlt, m, width]
            have hcost_eq : periodCost α h V τ = h := by unfold periodCost; rw [ite_eq_left hlt]
            have hnew_ast : r * width / s ^ 2 ≤ (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := by
              have e : r * width / s ^ 2 = (r * (b - a) / s ^ 2) / (m : ℝ) := by
                dsimp [width]; ring
              rw [e]
              calc (r * (b - a) / s ^ 2) / (m : ℝ)
                  ≤ (2 : ℝ) ^ (-(2 ^ p : ℤ)) / (m : ℝ) :=
                    div_le_div_of_nonneg_right hast hmpos.le
                _ = (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := by
                    dsimp [m, quadParts]
                    rw [zpow_neg, zpow_neg, div_eq_mul_inv, ← mul_inv]
                    congr 1; norm_cast; rw [← pow_add, ← two_mul, ← pow_succ']
            have hbound_j : ((j : ℝ) + 1) * (h * (2 : ℝ) ^ (-(2 ^ p : ℤ))) ≤ h := by
              have h1 : ((j : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ m)
              have h2 : (m : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) = 1 := by
                dsimp [m, quadParts]; rw [zpow_neg]; norm_cast; field_simp
              have h3 : ((j : ℝ) + 1) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) ≤ 1 := by
                calc ((j : ℝ) + 1) * (2 : ℝ) ^ (-(2 ^ p : ℤ))
                    ≤ (m : ℝ) * (2 : ℝ) ^ (-(2 ^ p : ℤ)) :=
                      mul_le_mul_of_nonneg_right h1 (by positivity)
                  _ = 1 := h2
              nlinarith
            have hKdiff : ((K - p : ℕ) : ℝ) = ((K - (p + 1) : ℕ) : ℝ) + 1 := by
              have : K - p = (K - (p + 1)) + 1 := by omega
              exact_mod_cast this
            rw [hrate_eq, hcost_eq, hstep_eq]
            have hsub : b - (j : ℝ) * width - (b - ((j : ℝ) + 1) * width) = width := by ring
            split_ifs with hp1
            · have h2 := ihd (p + 1) (by omega) (quadParts (p + 1) - 2) 0 (by omega)
                r (b - ((j : ℝ) + 1) * width) (b - (j : ℝ) * width) rem' (by omega) hr
                (by convert hlt using 1; dsimp [τ, width]; ring)
                (by convert hVj using 1; dsimp [width]; ring)
                (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hwidth_pos.le])
                hp1 (by have := quadParts_ge_two (p + 1); omega)
                (by rw [hsub]; exact hnew_ast)
                (by convert hVj using 1; dsimp [width]; ring)
              rw [hKdiff]; simp only [Nat.cast_zero, zero_mul, sub_zero] at h2; nlinarith [hbound_j]
            · have heqK : K - (p + 1) = 0 := by omega
              have hKeq : p + 1 = K := by omega
              have h2 := hexploit r (b - (j : ℝ) * width) rem' (by omega)
                (by convert hVj using 1; dsimp [width]; ring)
                (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hwidth_pos.le])
                (by
                  have hle : b - (j : ℝ) * width - V ≤ width := by
                    have : b - ((j : ℝ) + 1) * width < V := by
                      convert hlt using 1; dsimp [τ, width]; ring
                    linarith
                  calc r * (b - (j : ℝ) * width - V) / s ^ 2
                      ≤ r * width / s ^ 2 := by gcongr
                    _ ≤ (2 : ℝ) ^ (-(2 ^ (p + 1) : ℤ)) := hnew_ast
                    _ = (2 : ℝ) ^ (-(2 ^ K : ℤ)) := by rw [hKeq])
              rw [hKdiff, heqK]; simp only [Nat.cast_zero, zero_add]; nlinarith [hbound_j]
          · -- No entry: advance `j` to `j + 1` in the same phase `p`.
            have hVτ : V ≤ τ := not_lt.1 hlt
            have hstep_eq : step (.quad r a b p j) = .quad r a b p (j + 1) := by
              have hjm2 : j + 2 < quadParts p := by omega
              simp [step, phaseStep, hrate_eq, hlt, hjm2]
            have hcost_le : periodCost α h V τ ≤ h * (2 : ℝ) ^ (-(2 ^ p : ℤ)) := by
              unfold periodCost; rw [ite_eq_right hlt]
              have hτb : τ ≤ b := by
                have hba : 0 ≤ b - a := by linarith
                have : 0 ≤ ((j : ℝ) + 1) / (m : ℝ) * (b - a) := by positivity
                dsimp [τ]; linarith
              calc α / 2 * (τ ^ 2 - V ^ 2)
                  ≤ h * (r * (b - a) / s ^ 2) :=
                    no_entry_cost_le hα hh hsdef hV haV hVb hbr hVτ hτb
                _ ≤ h * (2 : ℝ) ^ (-(2 ^ p : ℤ)) :=
                    mul_le_mul_of_nonneg_left hast hh.le
            rw [hrate_eq, hstep_eq]
            have h2 := ihc (j + 1) (by omega) r a b rem' (by omega) hr haV hVb hbr hpK
              (by omega) hast (by simpa [Nat.cast_add, Nat.cast_one] using hVτ)
            push_cast at h2; linarith
  -- Helper: transition out of `ladder` / `halve` into `quad` / `exploit`.
  have h_enter_quad : ∀ (r a b : ℝ) (rem : ℕ), rem ≤ T → 0 < r → a < V → V ≤ b → b ≤ r →
      r * (b - a) / s ^ 2 ≤ 1 / 2 →
      runCost (if K = 0 then .exploit b else .quad r a b 0 0) rem ≤ 2 * h * (K : ℝ) + h := by
    intro r a b rem hrem hr haV hVb hbr hast
    have hpow : (2 : ℝ) ^ (-(2 ^ (0 : ℕ) : ℤ)) = 1 / 2 := by norm_num
    split_ifs with hK0
    · rw [hK0]
      have := hexploit r b rem hrem hVb hbr (by
        have hle : b - V ≤ b - a := by linarith
        calc r * (b - V) / s ^ 2
            ≤ r * (b - a) / s ^ 2 := by gcongr
          _ ≤ 1 / 2 := hast
          _ = (2 : ℝ) ^ (-(2 ^ K : ℤ)) := by rw [hK0]; norm_num)
      simpa using this
    · have := hquad_phase 0 r a b 0 rem hrem hr haV hVb hbr (Nat.pos_of_ne_zero hK0)
        (by have := quadParts_ge_two 0; omega)
        (by rw [hpow]; exact hast)
        (by simpa using hVb)
      simpa using this
  -- Stage 2: halving phase bound.
  have hhalve : ∀ (rem : ℕ) (r a b : ℝ), rem ≤ T → 0 < r → a < V → V ≤ b → b ≤ r →
      1 / 2 < r * (b - a) / s ^ 2 →
      runCost (.halve r a b) rem ≤ 4 * h * (r * (b - a) / s ^ 2) + 2 * h * (K : ℝ) + h := by
    intro rem
    induction rem with
    | zero =>
      intro r a b _ _ _ _ _ _
      rw [hrun_zero]; positivity
    | succ rem' ih =>
      intro r a b hrem hr haV hVb hbr hast
      rw [hrun_succ]
      set m := (a + b) / 2
      have hcost : periodCost α h V m ≤ 2 * h * (r * (b - a) / s ^ 2) :=
        halve_step_cost hα hh hsdef hV haV hVb hbr hast
      have hrate_eq : phaseRate s (.halve r a b) = m := rfl
      by_cases hlt : m < V
      · have hstep_eq : step (.halve r a b) =
            if r * (b - m) / s ^ 2 > 1 / 2 then .halve r m b
            else if K = 0 then .exploit b else .quad r m b 0 0 := by
          simp [step, phaseStep, hrate_eq, hlt, m]
        have hhalf : r * (b - m) / s ^ 2 = (r * (b - a) / s ^ 2) / 2 := by dsimp [m]; ring
        rw [hrate_eq, hstep_eq]
        by_cases hgt : r * (b - m) / s ^ 2 > 1 / 2
        · rw [ite_eq_left hgt]
          have h2 := ih r m b (by omega) hr hlt hVb hbr hgt
          rw [hhalf] at h2
          have e : 4 * h * (r * (b - a) / s ^ 2 / 2) = 2 * h * (r * (b - a) / s ^ 2) := by ring
          linarith
        · rw [ite_eq_right hgt]
          have h2 := h_enter_quad r m b rem' (by omega) hr hlt hVb hbr (not_lt.1 hgt)
          have h4 : 0 ≤ 2 * h * (r * (b - a) / s ^ 2) := by
            have : 0 ≤ r * (b - a) / s ^ 2 := by linarith
            positivity
          linarith [hcost, h2, h4]
      · have hVm : V ≤ m := not_lt.1 hlt
        have hm_le_b : m ≤ b := by dsimp [m]; linarith
        have hstep_eq : step (.halve r a b) =
            if r * (m - a) / s ^ 2 > 1 / 2 then .halve r a m
            else if K = 0 then .exploit m else .quad r a m 0 0 := by
          simp [step, phaseStep, hrate_eq, hlt, m]
        have hhalf : r * (m - a) / s ^ 2 = (r * (b - a) / s ^ 2) / 2 := by dsimp [m]; ring
        rw [hrate_eq, hstep_eq]
        by_cases hgt : r * (m - a) / s ^ 2 > 1 / 2
        · rw [ite_eq_left hgt]
          have h2 := ih r a m (by omega) hr haV hVm (by linarith) hgt
          rw [hhalf] at h2
          have e : 4 * h * (r * (b - a) / s ^ 2 / 2) = 2 * h * (r * (b - a) / s ^ 2) := by ring
          linarith
        · rw [ite_eq_right hgt]
          have h2 := h_enter_quad r a m rem' (by omega) hr haV hVm (by linarith) (not_lt.1 hgt)
          have h4 : 0 ≤ 2 * h * (r * (b - a) / s ^ 2) := by
            have : 0 ≤ r * (b - a) / s ^ 2 := by linarith
            positivity
          linarith [hcost, h2, h4]
  -- Stage 1: ladder phase bound.
  have hladder : ∀ (rem k : ℕ), rem ≤ T → (k : ℝ) * s < V →
      runCost (.ladder k) rem ≤
        6 * V * √(α * h) + 2 * h * (K : ℝ) + 11 / 2 * h - (k : ℝ) * h := by
    intro rem
    induction rem with
    | zero =>
      intro k _ hks
      rw [hrun_zero]
      have hk_h : (k : ℝ) * h ≤ V * √(α * h) := by
        have : (k : ℝ) * s * √(α * h) = (k : ℝ) * h := by rw [mul_assoc, mul_comm s, hqs]
        rw [← this]
        exact mul_le_mul_of_nonneg_right hks.le (by positivity)
      have : 0 ≤ V * √(α * h) := by positivity
      have : 0 ≤ (K : ℝ) * h := by positivity
      linarith
    | succ rem' ih =>
      intro k hrem hks
      rw [hrun_succ]
      set r := ((k : ℝ) + 1) * s
      have hrate_eq : phaseRate s (.ladder k) = r := rfl
      by_cases hlt : r < V
      · have hstep_eq : step (.ladder k) = .ladder (k + 1) := by
          simp [step, phaseStep, hrate_eq, hlt, r]
        have hcost_eq : periodCost α h V r = h := by unfold periodCost; rw [ite_eq_left hlt]
        rw [hrate_eq, hcost_eq, hstep_eq]
        have h2 := ih (k + 1) (by omega) (by push_cast; exact hlt)
        push_cast at h2; linarith
      · have hVr : V ≤ r := not_lt.1 hlt
        have hstep_eq : step (.ladder k) =
            if r * (r - (k : ℝ) * s) / s ^ 2 > 1 / 2 then .halve r ((k : ℝ) * s) r
            else if K = 0 then .exploit r else .quad r ((k : ℝ) * s) r 0 0 := by
          simp [step, phaseStep, hrate_eq, hlt, r]
        have hcost1 : periodCost α h V r ≤ V * √(α * h) + h / 2 := by
          unfold periodCost; rw [ite_eq_right hlt]
          have h1 : r ≤ V + s := by dsimp [r]; linarith
          have h2 : r ^ 2 ≤ (V + s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          have h3 : α / 2 * ((V + s) ^ 2 - V ^ 2) = V * √(α * h) + h / 2 := by
            have hαs' : α * s = √(α * h) := by rw [hsdef]; exact hαs
            calc α / 2 * ((V + s) ^ 2 - V ^ 2) = V * (α * s) + (α * s ^ 2) / 2 := by ring
              _ = V * √(α * h) + h / 2 := by rw [hαs', hs2]
          nlinarith
        have htail : runCost (step (.ladder k)) rem' ≤
            4 * h * (r / s) + 2 * h * (K : ℝ) + h := by
          have hast_eq : r * (r - (k : ℝ) * s) / s ^ 2 = r / s := by
            have hdiff : r - (k : ℝ) * s = s := by dsimp [r]; ring
            have hsne : s ≠ 0 := by rw [hsdef]; exact hspos.ne'
            rw [hdiff]; field_simp [hsne]
          rw [hstep_eq]
          by_cases hgt : r * (r - (k : ℝ) * s) / s ^ 2 > 1 / 2
          · rw [ite_eq_left hgt]
            have h2 := hhalve rem' r ((k : ℝ) * s) r (by omega) (by positivity) hks hVr le_rfl hgt
            rwa [hast_eq] at h2
          · rw [ite_eq_right hgt]
            have h2 := h_enter_quad r ((k : ℝ) * s) r rem' (by omega) (by positivity) hks hVr le_rfl
              (not_lt.1 hgt)
            have : 0 ≤ 4 * h * (r / s) := by positivity
            linarith
        have hrs_le : 4 * h * (r / s) ≤ 4 * V * √(α * h) + 4 * h := by
          have hr_le : r ≤ V + s := by dsimp [r]; linarith
          have hs_q : s * √(α * h) = h := by rw [hsdef, mul_comm, hqs]
          have e : h / s = √(α * h) := by
            have hsne : s ≠ 0 := by rw [hsdef]; exact hspos.ne'
            rw [div_eq_iff hsne, mul_comm, hs_q]
          calc 4 * h * (r / s) = 4 * r * (h / s) := by ring
            _ = 4 * r * √(α * h) := by rw [e]
            _ ≤ 4 * (V + s) * √(α * h) := by gcongr
            _ = 4 * V * √(α * h) + 4 * (s * √(α * h)) := by ring
            _ = 4 * V * √(α * h) + 4 * h := by rw [hs_q]
        have hk_h : (k : ℝ) * h ≤ V * √(α * h) := by
          have hs_q : s * √(α * h) = h := by rw [hsdef, mul_comm, hqs]
          have : (k : ℝ) * s * √(α * h) = (k : ℝ) * h := by rw [mul_assoc, hs_q]
          rw [← this]
          exact mul_le_mul_of_nonneg_right hks.le (by positivity)
        rw [hrate_eq]
        linarith
  have hfinal := hladder T 0 le_rfl (by simpa using hV)
  simpa using hfinal

end SearchUpper

/-! ## Part 3: Lower bound for `thm:wid_search (iii)` -/

section SearchLower

open V77Ratchet

/-- `ψ(Δ) = log₂ (log₂ (2 / Δ))`, defined for `Δ ∈ (0, 1]`. -/
noncomputable def psi (Δ : ℝ) : ℝ := Real.logb 2 (Real.logb 2 (2 / Δ))

lemma psi_one : psi 1 = 0 := by
  unfold psi; simp

lemma psi_nonneg {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ ≤ 1) : 0 ≤ psi Δ := by
  unfold psi
  have h2 : (2 : ℝ) ≤ 2 / Δ := by rw [le_div_iff₀ h0]; linarith
  have h3 : (1 : ℝ) ≤ Real.logb 2 (2 / Δ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    exact this
  exact Real.logb_nonneg (by norm_num) h3

lemma psi_antitone {Δ₁ Δ₂ : ℝ} (h1 : 0 < Δ₁) (h12 : Δ₁ ≤ Δ₂) (h2 : Δ₂ ≤ 1) :
    psi Δ₂ ≤ psi Δ₁ := by
  unfold psi
  have ha : (2 : ℝ) ≤ 2 / Δ₂ := by rw [le_div_iff₀ (h1.trans_le h12)]; linarith
  have hb : 2 / Δ₂ ≤ 2 / Δ₁ := div_le_div_of_nonneg_left (by norm_num) h1 h12
  have hc : (1 : ℝ) ≤ Real.logb 2 (2 / Δ₂) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) ha
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    exact this
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith)
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) hb)

/-- Equivalence `ψ(ℓ) - ψ(Δ) ≥ j ↔ ℓ ≤ 2 * (Δ / 2)^(2^j)`. -/
lemma psi_diff_ge_iff {Δ ℓ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ Δ)
    (j : ℕ) :
    (j : ℝ) ≤ psi ℓ - psi Δ ↔ ℓ ≤ 2 * (Δ / 2) ^ (2 ^ j : ℕ) := by
  have hlogΔ_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 / Δ) := by
    have h2 : (2 : ℝ) ≤ 2 / Δ := by rw [le_div_iff₀ hΔ0]; linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    exact this
  have hlogℓ_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 / ℓ) := by
    have h2 : (2 : ℝ) ≤ 2 / ℓ := by rw [le_div_iff₀ hℓ0]; linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    exact this
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 : (j : ℝ) ≤ psi ℓ - psi Δ ↔
      (2 : ℝ) ^ j * Real.logb 2 (2 / Δ) ≤ Real.logb 2 (2 / ℓ) := by
    unfold psi
    rw [le_sub_iff_add_le, show (j : ℝ) = Real.logb 2 ((2 : ℝ) ^ j) by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]]
    rw [← Real.logb_mul h2pow_pos.ne' (by linarith : Real.logb 2 (2 / Δ) ≠ 0)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogℓ_pos : 0 < Real.log (2 / ℓ) / Real.log 2 := by
      have : Real.logb 2 (2 / ℓ) = Real.log (2 / ℓ) / Real.log 2 := rfl
      linarith
    simp only [Real.logb, div_le_div_iff_of_pos_right hlog2_pos]
    exact Real.log_le_log_iff (by positivity) hlogℓ_pos
  have h2 : (2 : ℝ) ^ j * Real.logb 2 (2 / Δ) ≤ Real.logb 2 (2 / ℓ) ↔
      (2 / Δ) ^ (2 ^ j : ℕ) ≤ 2 / ℓ := by
    have hlhs : (2 : ℝ) ^ j * Real.logb 2 (2 / Δ) = Real.logb 2 ((2 / Δ) ^ (2 ^ j : ℕ)) := by
      rw [Real.logb_pow]; norm_cast
    rw [hlhs]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Real.logb, div_le_div_iff_of_pos_right hlog2_pos]
    exact Real.log_le_log_iff (by positivity) (by positivity)
  rw [h1, h2]
  have hrhs_pos : 0 < (Δ / 2) ^ (2 ^ j : ℕ) := by positivity
  constructor
  · intro h
    have hpow : (2 / Δ) ^ (2 ^ j : ℕ) = ((Δ / 2) ^ (2 ^ j : ℕ))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hpow, le_div_iff₀ hℓ0] at h
    calc ℓ = ((Δ / 2) ^ (2 ^ j : ℕ)) * (ℓ * ((Δ / 2) ^ (2 ^ j : ℕ))⁻¹) := by field_simp
      _ ≤ ((Δ / 2) ^ (2 ^ j : ℕ)) * 2 := by nlinarith
      _ = 2 * (Δ / 2) ^ (2 ^ j : ℕ) := by ring
  · intro h
    have hpow : (2 / Δ) ^ (2 ^ j : ℕ) = ((Δ / 2) ^ (2 ^ j : ℕ))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hpow, le_div_iff₀ hℓ0]
    calc ((Δ / 2) ^ (2 ^ j : ℕ))⁻¹ * ℓ
        ≤ ((Δ / 2) ^ (2 ^ j : ℕ))⁻¹ * (2 * (Δ / 2) ^ (2 ^ j : ℕ)) := by gcongr
      _ = 2 := by field_simp

/-- Elementary bound `z^(1/3) ≤ (z + 2) / 3` for `z ≥ 0`. -/
lemma rpow_third_le {z : ℝ} (hz : 0 ≤ z) : z ^ ((1 : ℝ) / 3) ≤ (z + 2) / 3 := by
  set y := z ^ ((1 : ℝ) / 3)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hz _
  have hy3 : y ^ 3 = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have hfact : (y + 2) - 3 * y = 2 - 2 * y := by ring
  nlinarith [sq_nonneg (y - 1), mul_nonneg hy0 (sq_nonneg (y - 1))]

/-- Tail sum bound `∑_{j=1}^N 2^((1 - 2^j)/3) ≤ 1.7`. -/
lemma sum_two_exp_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) ≤ 1.7 := by
  have hterm : ∀ j : ℕ, 2 ≤ j → (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j hj
    have hpow : 3 * ((j + 1 : ℕ) : ℝ) - 1 ≤ (2 : ℝ) ^ (j + 1) := by
      induction j with
      | zero => omega
      | succ k ih =>
        rcases lt_or_ge k 2 with hk | hk
        · have : k = 1 := by omega
          subst this; norm_num
        · have ih' := ih hk
          have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
          push_cast at ih' ⊢
          rw [pow_succ]; linarith
    have hexp : (1 - (2 : ℝ) ^ (j + 1)) / 3 ≤ (2 : ℝ) / 3 - ((j + 1 : ℕ) : ℝ) := by linarith
    calc (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3)
        ≤ (2 : ℝ) ^ ((2 : ℝ) / 3 - ((j + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * ((1 / 2 : ℝ) ^ (j + 1)) := by
          congr 1; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 4 := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      have : ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (k + 3) =
          (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
        clear ih
        induction M with
        | zero => norm_num
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ]; ring
      rw [this]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
  have h0_le : (2 : ℝ) ^ ((-1 : ℝ) / 3) ≤ 0.8 := by
    have : (2 : ℝ) ^ ((-1 : ℝ) / 3) ≤ (0.8 : ℝ) ↔
        ((2 : ℝ) ^ ((-1 : ℝ) / 3)) ^ 3 ≤ (0.8 : ℝ) ^ 3 := by
      constructor <;> intro h
      · exact pow_le_pow_left₀ (by positivity) h 3
      · by_contra hc; push Not at hc
        exact absurd (pow_lt_pow_left₀ hc (by norm_num) (by norm_num : 3 ≠ 0)) (not_lt.2 h)
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h23_le : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 1.6 := by
    have : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (1.6 : ℝ) ↔
        ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (1.6 : ℝ) ^ 3 := by
      constructor <;> intro h
      · exact pow_le_pow_left₀ (by positivity) h 3
      · by_contra hc; push Not at hc
        exact absurd (pow_lt_pow_left₀ hc (by norm_num) (by norm_num : 3 ≠ 0)) (not_lt.2 h)
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  -- Split `range N` into `j = 0`, `j = 1`, and `j ≥ 2`.
  have hsplit : ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) ≤
      (2 : ℝ) ^ ((-1 : ℝ) / 3) + (1 / 2 : ℝ) +
        (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) := by
    have h0 : 0 < (2 : ℝ) ^ ((-1 : ℝ) / 3) := by positivity
    have h1 : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rcases le_or_gt N 0 with hN0 | hN1
    · have : N = 0 := by omega
      subst this; simp; linarith
    rcases le_or_gt N 1 with hN1' | hN2
    · have : N = 1 := by omega
      subst this; simp [show (1 - (2 : ℝ)) / 3 = (-1 : ℝ) / 3 by norm_num]; linarith
    rcases le_or_gt N 2 with hN2' | hN3
    · have : N = 2 := by omega
      subst this
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have e1 : (1 - (2 : ℝ) ^ 1) / 3 = (-1 : ℝ) / 3 := by norm_num
      have e2 : (2 : ℝ) ^ ((1 - (2 : ℝ) ^ 2) / 3) = 1 / 2 := by norm_num
      rw [e1, e2]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4) by positivity]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have hsplit_eq : ∑ j ∈ Finset.range (M + 2), (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) =
        (2 : ℝ) ^ ((-1 : ℝ) / 3) + (1 / 2 : ℝ) +
          ∑ k ∈ Finset.range M, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (k + 3)) / 3) := by
      have h := Finset.sum_range_add (fun j => (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3)) 2 M
      rw [add_comm 2 M] at h; rw [h]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      congr 1
      · norm_num
      · refine Finset.sum_congr rfl fun k _ => ?_; ring_nf
    rw [hsplit_eq]
    have htail : ∑ k ∈ Finset.range M, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (k + 3)) / 3) ≤
        (2 : ℝ) ^ ((2 : ℝ) / 3) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 3) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hterm (k + 2) (by omega)
    have hg := hgeom M
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) by positivity]
  linarith

set_option maxHeartbeats 400000 in
/-- Core combinatorial inequality for one level of `thm:wid_search (iii)`:
given positive gap lengths `ℓ : Fin (k + 1) → ℝ` with sum `Δ ∈ (0, 1]` (ordered from top to bottom),
define `J = (1/Δ) * ∑_{i} ∫_{y_{i+1}}^{y_i} ∑_{1 ≤ j ≤ i} (y_j - u) du` and
`X = (1/Δ) * ∑_i ℓ_i (ψ(ℓ_i) - ψ(Δ))`. Then `X ≤ 5 * (1 + J)`. -/
theorem level_bound (k : ℕ) (ℓ : Fin (k + 1) → ℝ) (hpos : ∀ i, 0 < ℓ i)
    (hsum_le : ∑ i, ℓ i ≤ 1) :
    let Δ := ∑ i, ℓ i
    let J := (1 / Δ) * ∑ i : Fin (k + 1),
      (∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
        ℓ i * (∑ r : Fin (k + 1), if j.val ≤ r.val ∧ r.val < i.val then ℓ r else 0) +
          ℓ i ^ 2 / 2
      else 0)
    (1 / Δ) * ∑ i : Fin (k + 1), ℓ i * (psi (ℓ i) - psi Δ) ≤ 5 * (1 + J) := by
  intro Δ J
  have hΔ_pos : 0 < Δ := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hℓ_le_Δ : ∀ i : Fin (k + 1), ℓ i ≤ Δ := fun i =>
    Finset.single_le_sum (fun r _ => (hpos r).le) (Finset.mem_univ i)
  have hJ_nonneg : 0 ≤ J := by
    dsimp [J]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    · have : 0 ≤ ∑ r : Fin (k + 1), if j.val ≤ r.val ∧ r.val < i.val then ℓ r else 0 :=
        Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hpos r]
      have := hpos i
      positivity
    · rfl
  -- Layer-cake representation on finite set: `x ≤ 1 + ∑_{j=1}^N 1_{j ≤ x}`.
  let x : Fin (k + 1) → ℝ := fun i => psi (ℓ i) - psi Δ
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i =>
    sub_nonneg.2 (psi_antitone (hpos i) (hℓ_le_Δ i) hsum_le)
  -- Choose `N` larger than all `x i`.
  let N : ℕ := ⌈∑ i, x i⌉₊
  have hx_le_N : ∀ i, x i ≤ N := fun i =>
    (Finset.single_le_sum (fun r _ => hx_nonneg r) (Finset.mem_univ i)).trans (Nat.le_ceil _)
  have hlayer : ∀ i : Fin (k + 1),
      x i ≤ 1 + ∑ j ∈ Finset.range N, if ((j + 1 : ℕ) : ℝ) ≤ x i then (1 : ℝ) else 0 := by
    intro i
    have hfl : ⌊x i⌋₊ ≤ N := by
      exact Nat.floor_le_of_le (hx_le_N i)
    have hsum_eq : (∑ j ∈ Finset.range N, if ((j + 1 : ℕ) : ℝ) ≤ x i then (1 : ℝ) else 0) =
        (⌊x i⌋₊ : ℝ) := by
      have hcard : ((Finset.range N).filter fun j => ((j + 1 : ℕ) : ℝ) ≤ x i) =
          Finset.range ⌊x i⌋₊ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hj⟩
          have : j + 1 ≤ ⌊x i⌋₊ := Nat.le_floor hj
          omega
        · intro hj
          refine ⟨by omega, ?_⟩
          exact (Nat.cast_le.2 (by omega : j + 1 ≤ ⌊x i⌋₊)).trans (Nat.floor_le (hx_nonneg i))
      rw [← Finset.sum_filter, hcard, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have := Nat.lt_floor_add_one (x i)
    linarith
  -- Key tail bound for each `j ≥ 1`.
  have htail : ∀ j : ℕ,
      (1 / Δ) * ∑ i : Fin (k + 1),
        (if ((j + 1 : ℕ) : ℝ) ≤ x i then ℓ i else 0) ≤
        3 * (J + 1 / 9) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) := by
    intro j
    set γ := 2 * (Δ / 2) ^ (2 ^ (j + 1) : ℕ) with hγdef
    have hγ_pos : 0 < γ := by positivity
    set B := Finset.univ.filter fun i : Fin (k + 1) => ℓ i ≤ γ
    set q := (1 / Δ) * ∑ i ∈ B, ℓ i with hqdef
    have hq_eq : (1 / Δ) * ∑ i : Fin (k + 1), (if ((j + 1 : ℕ) : ℝ) ≤ x i then ℓ i else 0) = q := by
      rw [hqdef]; congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff := psi_diff_ge_iff hΔ_pos hsum_le (hpos i) (hℓ_le_Δ i) (j + 1)
      by_cases h : ((j + 1 : ℕ) : ℝ) ≤ x i
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
    rw [hq_eq]
    have hq_nonneg : 0 ≤ q := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hpos i).le)
    have hq_le_one : q ≤ 1 := by
      rw [hqdef, one_div_mul_eq_div, div_le_one hΔ_pos]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => (hpos i).le
    rcases hq_nonneg.eq_or_lt with hq0 | hqpos
    · rw [← hq0]; positivity
    -- Main lower bound on `J`: `J ≥ q^3 * Δ^2 / (27 * γ) - 1/9`.
    have hJ_lb : q ^ 3 * Δ ^ 2 / (27 * γ) - 1 / 9 ≤ J := by
      set D := q * Δ / 3 with hDdef
      have hD_pos : 0 < D := by positivity
      have hqΔ : ∑ r ∈ B, ℓ r = q * Δ := by rw [hqdef]; field_simp
      have hB_le : ∀ r ∈ B, ℓ r ≤ γ := fun r hr => (Finset.mem_filter.1 hr).2
      let m_after (i : Fin (k + 1)) : ℝ := ∑ r ∈ B.filter (fun r => i.val < r.val), ℓ r
      let dist_i (i j : Fin (k + 1)) : ℝ :=
        ∑ r : Fin (k + 1), if j.val ≤ r.val ∧ r.val < i.val then ℓ r else 0
      let w (i : Fin (k + 1)) : ℝ := if 0 ≤ D - m_after i then min (ℓ i) (D - m_after i) else 0
      have hw_nn : ∀ i, 0 ≤ w i := fun i => by
        dsimp [w]; split_ifs with h
        · exact le_min (hpos i).le h
        · rfl
      -- Key 1: `∑_{i ∈ B} w i = D` (actually `D ≤ ∑_{i ∈ B} w i`).
      have hw_sum : D ≤ ∑ i ∈ B, w i := by
        -- Consider the largest index `i0 ∈ B` with `D ≤ m_after i0 + ℓ i0`.
        have hBne : B.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          rw [he, Finset.sum_empty] at hqΔ; linarith
        have hex : (B.filter fun i => D ≤ m_after i + ℓ i).Nonempty := by
          obtain ⟨i_min, hi_min, hmin⟩ := B.exists_min_image Fin.val hBne
          refine ⟨i_min, Finset.mem_filter.2 ⟨hi_min, ?_⟩⟩
          have hall : B = (B.filter fun r => i_min.val < r.val) ∪ {i_min} := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro hr
              rcases (hmin r hr).eq_or_lt with heq | hlt
              · exact Or.inr (Fin.ext heq.symm)
              · exact Or.inl ⟨hr, hlt⟩
            · rintro (⟨hr, _⟩ | rfl) <;> assumption
          have hd : Disjoint (B.filter fun r => i_min.val < r.val) {i_min} := by
            simp [Finset.disjoint_singleton_right]
          have : m_after i_min + ℓ i_min = ∑ r ∈ B, ℓ r := by
            dsimp [m_after]
            calc ∑ r ∈ B.filter (fun r => i_min.val < r.val), ℓ r + ℓ i_min
                = ∑ r ∈ (B.filter fun r => i_min.val < r.val) ∪ {i_min}, ℓ r := by
                  rw [Finset.sum_union hd, Finset.sum_singleton]
              _ = ∑ r ∈ B, ℓ r := by rw [← hall]
          rw [this, hqΔ]; dsimp [D]; linarith
        obtain ⟨i0, hi0, hmax⟩ := (B.filter fun i => D ≤ m_after i + ℓ i).exists_max_image Fin.val hex
        have hi0B : i0 ∈ B := (Finset.mem_filter.1 hi0).1
        have hi0D : D ≤ m_after i0 + ℓ i0 := (Finset.mem_filter.1 hi0).2
        have hsub : (B.filter fun r => i0.val < r.val) ∪ {i0} ⊆ B := by
          intro r hr; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hr
          rcases hr with ⟨hr, _⟩ | rfl <;> assumption
        have hd : Disjoint (B.filter fun r => i0.val < r.val) {i0} := by
          simp [Finset.disjoint_singleton_right]
        have hcalc : D ≤ ∑ i ∈ (B.filter fun r => i0.val < r.val) ∪ {i0}, w i := by
          rw [Finset.sum_union hd, Finset.sum_singleton]
          have hrest : ∑ i ∈ B.filter (fun r => i0.val < r.val), w i = m_after i0 := by
            dsimp [m_after]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiB := (Finset.mem_filter.1 hi).1
            have hilt := (Finset.mem_filter.1 hi).2
            have hnot : ¬ (D ≤ m_after i + ℓ i) := fun h => by
              have := hmax i (Finset.mem_filter.2 ⟨hiB, h⟩); omega
            have hi_pos : 0 < ℓ i := hpos i
            dsimp [w]
            rw [ite_eq_left (by linarith), min_eq_left (by linarith)]
          rw [hrest]
          have hm_lt : m_after i0 < D := by
            have hsub2 : B.filter (fun r => i0.val < r.val) =
                B.filter (fun r => i0.val < r.val) := rfl
            by_contra hc; push Not at hc
            have hne2 : (B.filter fun r => i0.val < r.val).Nonempty := by
              by_contra he2; rw [Finset.not_nonempty_iff_eq_empty] at he2
              dsimp [m_after] at hc; rw [he2, Finset.sum_empty] at hc; linarith
            obtain ⟨i1, hi1, hmin1⟩ := (B.filter fun r => i0.val < r.val).exists_min_image Fin.val hne2
            have hi1B := (Finset.mem_filter.1 hi1).1
            have hi1lt := (Finset.mem_filter.1 hi1).2
            have heq : m_after i1 + ℓ i1 = m_after i0 := by
              dsimp [m_after]
              have hpart : B.filter (fun r => i0.val < r.val) =
                  (B.filter fun r => i1.val < r.val) ∪ {i1} := by
                ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · intro hr
                  rcases (hmin1 r (Finset.mem_filter.2 hr)).eq_or_lt with e | lt
                  · exact Or.inr (Fin.ext e.symm)
                  · exact Or.inl ⟨hr.1, lt⟩
                · rintro (⟨hrB, hrlt⟩ | rfl)
                  · exact ⟨hrB, lt_trans hi1lt hrlt⟩
                  · exact ⟨hi1B, hi1lt⟩
              have hd2 : Disjoint (B.filter fun r => i1.val < r.val) {i1} := by
                simp [Finset.disjoint_singleton_right]
              rw [hpart, Finset.sum_union hd2, Finset.sum_singleton]
            have hle1 : i1.val ≤ i0.val := hmax i1 (Finset.mem_filter.2 ⟨hi1B, by linarith⟩)
            omega
          dsimp [w]
          rw [ite_eq_left (by linarith), min_eq_right (by linarith)]; linarith
        exact hcalc.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw_nn i)
      -- Key 2: for each `i ∈ B`, `w i * (D * (D / γ - 1)) ≤ inner_sum i`.
      have hsub_le : ∀ i ∈ B, w i * (D * (D / γ - 1)) ≤
          ∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
            ℓ i * dist_i i j + ℓ i ^ 2 / 2
          else 0 := by
        intro i hi
        have hRHS_nn : 0 ≤ ∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
            ℓ i * dist_i i j + ℓ i ^ 2 / 2
          else 0 := Finset.sum_nonneg fun j _ => by
            split_ifs
            · have : 0 ≤ dist_i i j := Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hpos r]
              have := hpos i; positivity
            · rfl
        by_cases hDγ : D / γ - 1 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (hw_nn i)
            (mul_nonpos_of_nonneg_of_nonpos hD_pos.le hDγ)).trans hRHS_nn
        push Not at hDγ
        by_cases hw0 : w i = 0
        · rw [hw0, zero_mul]; exact hRHS_nn
        have hw_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hw0)
        have hw_le_ℓ : w i ≤ ℓ i := by
          dsimp [w]; split_ifs with h
          · exact min_le_left _ _
          · exact (hpos i).le
        have hm_after_add_w : m_after i + w i ≤ D := by
          dsimp [w] at hw_pos ⊢
          split_ifs at hw_pos ⊢ with h
          · linarith [min_le_right (ℓ i) (D - m_after i)]
          · exact absurd hw_pos (lt_irrefl _)
        -- Split `B` into `far` (`j < i ∧ D ≤ dist_i i j + (ℓ i - w i)`), `near`, `{i}`, `after`.
        let far := B.filter fun j => j.val < i.val ∧ D ≤ dist_i i j + (ℓ i - w i)
        let near := B.filter fun j => j.val < i.val ∧ dist_i i j + (ℓ i - w i) < D
        have hnear_le : ∑ j ∈ near, ℓ j + (ℓ i - w i) ≤ D := by
          rcases near.eq_empty_or_nonempty with he | hne
          · rw [he, Finset.sum_empty, zero_add]
            -- Wait: if `near = ∅`, we only need `ℓ i - w i ≤ D`. Since `ℓ i ≤ γ < D` (as `D / γ > 1`), yes!
            have : γ < D := by rw [sub_pos, lt_div_iff₀ hγ_pos] at hDγ; linarith
            linarith [hB_le i hi, hw_nn i]
          obtain ⟨j0, hj0, hmin⟩ := near.exists_min_image Fin.val hne
          have hsub : near ⊆ Finset.univ.filter fun r => j0.val ≤ r.val ∧ r.val < i.val := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hmin r hr, (Finset.mem_filter.1 hr).2.1⟩
          have h1 : ∑ j ∈ near, ℓ j ≤ dist_i i j0 := by
            dsimp [dist_i]
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => (hpos r).le
          linarith [(Finset.mem_filter.1 hj0).2.2]
        have hfar_ge : D ≤ ∑ j ∈ far, ℓ j := by
          have hpart : B = far ∪ near ∪ {i} ∪ B.filter (fun r => i.val < r.val) := by
            ext r; simp only [far, near, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro hr
              rcases lt_trichotomy r.val i.val with h | h | h
              · rcases le_or_gt D (dist_i i r + (ℓ i - w i)) with hd | hd
                · exact Or.inl (Or.inl (Or.inl ⟨hr, h, hd⟩))
                · exact Or.inl (Or.inl (Or.inr ⟨hr, h, hd⟩))
              · exact Or.inl (Or.inr (Fin.ext h))
              · exact Or.inr ⟨hr, h⟩
            · rintro (((⟨hr, _⟩ | ⟨hr, _⟩) | rfl) | ⟨hr, _⟩) <;> assumption
          have hd1 : Disjoint far near := by
            refine Finset.disjoint_left.2 fun r h1 h2 => ?_
            linarith [(Finset.mem_filter.1 h1).2.2, (Finset.mem_filter.1 h2).2.2]
          have hd2 : Disjoint (far ∪ near) {i} := by
            rw [Finset.disjoint_singleton_right]
            simp only [far, near, Finset.mem_union, Finset.mem_filter, not_or, not_and]
            exact ⟨fun _ h => by omega, fun _ h => by omega⟩
          have hd3 : Disjoint (far ∪ near ∪ {i}) (B.filter fun r => i.val < r.val) := by
            refine Finset.disjoint_left.2 fun r h1 h2 => ?_
            simp only [far, near, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1 h2
            rcases h1 with ((⟨_, hlt, _⟩ | ⟨_, hlt, _⟩) | rfl) <;> omega
          have hsum_eq : ∑ j ∈ far, ℓ j + ∑ j ∈ near, ℓ j + ℓ i + m_after i = 3 * D := by
            have h3D : q * Δ = 3 * D := by dsimp [D]; ring
            calc ∑ j ∈ far, ℓ j + ∑ j ∈ near, ℓ j + ℓ i + m_after i
                = ∑ j ∈ far ∪ near ∪ {i} ∪ B.filter (fun r => i.val < r.val), ℓ j := by
                  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
                    Finset.sum_singleton]
              _ = ∑ j ∈ B, ℓ j := by rw [← hpart]
              _ = 3 * D := by rw [hqΔ, h3D]
          linarith
        have hcard_far : D / γ ≤ (far.card : ℝ) := by
          rw [div_le_iff₀ hγ_pos]
          calc D ≤ ∑ j ∈ far, ℓ j := hfar_ge
            _ ≤ ∑ _j ∈ far, γ := Finset.sum_le_sum fun j hj => hB_le j (Finset.mem_filter.1 hj).1
            _ = (far.card : ℝ) * γ := by simp
        let far1 := far.filter fun j => 1 ≤ j.val
        have hcard_far1 : D / γ - 1 ≤ (far1.card : ℝ) := by
          have hcompl : (far.filter fun j => ¬ (1 ≤ j.val)).card ≤ 1 := by
            have hsub0 : (far.filter fun j => ¬ (1 ≤ j.val)) ⊆ {⟨0, Nat.zero_lt_succ k⟩} := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hj ⊢
              omega
            exact (Finset.card_le_card hsub0).trans (by simp)
          have hadd := Finset.card_filter_add_card_filter_not (s := far) (p := fun j => 1 ≤ j.val)
          have hadd' : (far1.card : ℝ) + ((far.filter fun j => ¬ (1 ≤ j.val)).card : ℝ) = (far.card : ℝ) := by
            exact_mod_cast hadd
          have hc1 : ((far.filter fun j => ¬ (1 ≤ j.val)).card : ℝ) ≤ 1 := by exact_mod_cast hcompl
          linarith
        have hsub_far1 : far1 ⊆ Finset.univ.filter (fun j : Fin (k + 1) => 1 ≤ j.val ∧ j.val ≤ i.val) := by
          intro j hj
          simp only [far1, far, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.2, hj.1.2.1.le⟩
        calc w i * (D * (D / γ - 1))
            ≤ (far1.card : ℝ) * (w i * D) := by
              nlinarith [mul_nonneg (hw_nn i) hD_pos.le]
          _ = ∑ _j ∈ far1, (w i * D) := by simp
          _ ≤ ∑ j ∈ far1, (ℓ i * dist_i i j + ℓ i ^ 2 / 2) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjD : D ≤ dist_i i j + (ℓ i - w i) := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2.2
              have hdj_nn : 0 ≤ dist_i i j := Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hpos r]
              nlinarith [sq_nonneg (ℓ i - w i)]
          _ ≤ ∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
                ℓ i * dist_i i j + ℓ i ^ 2 / 2
              else 0 := by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_far1 fun j _ _ => by
                have : 0 ≤ dist_i i j := Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hpos r]
                have := hpos i; positivity
      -- Sum `hsub_le` over `i ∈ B` and divide by `Δ`.
      have hΔJ : D * (D * (D / γ - 1)) ≤ Δ * J := by
        have hsum_all := Finset.sum_le_sum hsub_le
        by_cases hDγ : D / γ - 1 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos hD_pos.le
            (mul_nonpos_of_nonneg_of_nonpos hD_pos.le hDγ)).trans (mul_nonneg hΔ_pos.le hJ_nonneg)
        push Not at hDγ
        have h1 : D * (D * (D / γ - 1)) ≤ (∑ i ∈ B, w i) * (D * (D / γ - 1)) :=
          mul_le_mul_of_nonneg_right hw_sum (mul_nonneg hD_pos.le hDγ.le)
        have h2 : ∑ i ∈ B, w i * (D * (D / γ - 1)) = (∑ i ∈ B, w i) * (D * (D / γ - 1)) := by
          rw [Finset.sum_mul]
        have h3 : ∑ i ∈ B, (∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
              ℓ i * dist_i i j + ℓ i ^ 2 / 2
            else 0) ≤ Δ * J := by
          have hJ_eq : Δ * J = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
              if 1 ≤ j.val ∧ j.val ≤ i.val then ℓ i * dist_i i j + ℓ i ^ 2 / 2 else 0 := by
            dsimp [J, dist_i]
            have hΔne : Δ ≠ 0 := hΔ_pos.ne'
            rw [← mul_assoc, mul_one_div_cancel hΔne, one_mul]
          rw [hJ_eq]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => by
            split_ifs
            · have : 0 ≤ dist_i i j := Finset.sum_nonneg fun r _ => by split_ifs <;> linarith [hpos r]
              have := hpos i; positivity
            · rfl
        linarith
      have hdiv : D * (D * (D / γ - 1)) / Δ ≤ J := (div_le_iff₀ hΔ_pos).2 (by linarith)
      have heq : D * (D * (D / γ - 1)) / Δ = q ^ 3 * Δ ^ 2 / (27 * γ) - q ^ 2 * Δ / 9 := by
        dsimp [D]; field_simp; ring
      have hq2Δ : q ^ 2 * Δ ≤ 1 := by
        have : q ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    -- Now conclude `q ≤ 3 * (J + 1/9)^(1/3) * 2^((1 - 2^(j+1))/3)`.
    have hΔ2γ : (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ) ≤ Δ ^ 2 / γ := by
      have hpow_ge : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : Δ ^ 2 / γ = 2 * (2 / Δ) ^ (2 ^ (j + 1) - 2 : ℕ) := by
        rw [hγdef]
        have hsplit : (2 ^ (j + 1) : ℕ) = (2 ^ (j + 1) - 2) + 2 := by omega
        nth_rewrite 1 [hsplit]
        rw [pow_add, div_pow, div_pow]
        have hΔne : Δ ≠ 0 := hΔ_pos.ne'
        field_simp
        rw [← mul_pow, mul_div_cancel₀ _ hΔne]
      rw [e]
      have h2Δ : (2 : ℝ) ≤ 2 / Δ := by rw [le_div_iff₀ hΔ_pos]; linarith
      calc (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ)
          = 2 * (2 : ℝ) ^ (2 ^ (j + 1) - 2 : ℕ) := by
            have : (2 ^ (j + 1) - 1 : ℕ) = (2 ^ (j + 1) - 2) + 1 := by omega
            rw [this, pow_succ]; ring
        _ ≤ 2 * (2 / Δ) ^ (2 ^ (j + 1) - 2 : ℕ) := by gcongr
    have hq3 : q ^ 3 ≤ 27 * (J + 1 / 9) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1)) := by
      have h1 : q ^ 3 * (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ) ≤ 27 * (J + 1 / 9) := by
        calc q ^ 3 * (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ)
            ≤ q ^ 3 * (Δ ^ 2 / γ) := by gcongr
          _ = 27 * (q ^ 3 * Δ ^ 2 / (27 * γ)) := by ring
          _ ≤ 27 * (J + 1 / 9) := by linarith
      have hpow_ge : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      have hmul : (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        have : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) + (1 - (2 : ℝ) ^ (j + 1)) = 0 := by
          rw [Nat.cast_sub hpow_ge]; push_cast; ring
        rw [this, Real.rpow_zero]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1)))
      calc q ^ 3 = q ^ 3 * ((2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1))) := by
            rw [hmul, mul_one]
        _ = q ^ 3 * (2 : ℝ) ^ (2 ^ (j + 1) - 1 : ℕ) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1)) := by ring
        _ ≤ 27 * (J + 1 / 9) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1)) := this
    have hrpow := Real.rpow_le_rpow (by positivity) hq3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hL : (q ^ 3) ^ ((1 : ℝ) / 3) = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg]; norm_num
    have hR : (27 * (J + 1 / 9) * (2 : ℝ) ^ (1 - (2 : ℝ) ^ (j + 1))) ^ ((1 : ℝ) / 3) =
        3 * (J + 1 / 9) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by norm_num)]
      have h27 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h27]; ring_nf
    rwa [hL, hR] at hrpow
  -- Sum the layer-cake bound over `j = 0, ..., N - 1`.
  calc (1 / Δ) * ∑ i : Fin (k + 1), ℓ i * x i
      ≤ (1 / Δ) * ∑ i : Fin (k + 1), ℓ i *
          (1 + ∑ j ∈ Finset.range N, if ((j + 1 : ℕ) : ℝ) ≤ x i then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlayer i) (hpos i).le)
          (by positivity)
    _ = 1 + ∑ j ∈ Finset.range N,
          ((1 / Δ) * ∑ i : Fin (k + 1), if ((j + 1 : ℕ) : ℝ) ≤ x i then ℓ i else 0) := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        rw [mul_add]
        have h1 : (1 / Δ) * ∑ i : Fin (k + 1), ℓ i = 1 := by
          change (1 / Δ) * Δ = 1; field_simp
        rw [h1]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ 1 + ∑ j ∈ Finset.range N,
          (3 * (J + 1 / 9) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3)) :=
        add_le_add_right (Finset.sum_le_sum fun j _ => htail j) 1
    _ = 1 + 3 * (J + 1 / 9) ^ ((1 : ℝ) / 3) *
          ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) := by
        rw [Finset.mul_sum]
    _ ≤ 1 + (J + 1 / 9 + 2) * 1.7 := by
        have h1 := rpow_third_le (by linarith : 0 ≤ J + 1 / 9)
        have h2 := sum_two_exp_le N
        have h3 : 3 * (J + 1 / 9) ^ ((1 : ℝ) / 3) ≤ J + 1 / 9 + 2 := by linarith
        have h4 : 0 ≤ ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((1 - (2 : ℝ) ^ (j + 1)) / 3) :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
    _ ≤ 5 * (1 + J) := by linarith

end SearchLower

end V77WidGaps

#print axioms V77WidGaps.potential_sub
#print axioms V77WidGaps.lsc_exists_isMinOn
#print axioms V77WidGaps.convex_affine_lower_bound
#print axioms V77WidGaps.nash_exists
#print axioms V77WidGaps.nash_existsUnique
#print axioms V77WidGaps.search_regret_bound
#print axioms V77WidGaps.psi_diff_ge_iff
#print axioms V77WidGaps.level_bound
