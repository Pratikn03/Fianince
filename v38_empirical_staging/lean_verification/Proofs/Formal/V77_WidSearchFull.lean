import Mathlib
import Proofs.Formal.V77_WidGaps

/-!
# Supplement S11: full lower bound for `thm:wid_search (iii)`

This module completes the formalization of `S-thm:wid_search (iii)` from
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` (Section `sec:widen`),
building on `V77WidGaps.level_bound`:

* Rescaling:
  - `normPeriodCost`, `normRegretFrom`, `normRegret`: normalized per-period cost (`1` on entry
    `τ < u`, `τ - u` otherwise) and cumulative regret over `T` periods on `u ∈ (0, 1]`.
  - `normRule`: affine rescaling `R̃(l) = (R(l) - V₀) / δ` with `δ = h / (α * V₀)`.
  - `regret_ge_normRegret`: `h * normRegret (normRule V₀ δ R) u T ≤ regret R α h (V₀ + δ * u) T`
    for all `α > 0`, `h > 0`, `V₀ > 0`, and `u ∈ (0, 1]`.

* Finite interval partition / game-tree tracking of a deterministic `V77Ratchet.Rule`:
  - `Leaf`: one terminal cell `(lo, hi]` of the deterministic search tree over `rem` periods,
    recording the exact entry count `entries` and the exact integral `noEntryCost` of no-entry
    costs over `(lo, hi]`.
  - `scanLevel`: extracts the strictly decreasing running-minimum split points
    `y_0 = b > y_1 > ... > y_k > y_{k+1} = a` in `(a, b)` before the first step `m ≤ rem` with
    `τ_m ≤ a`.
  - `exactTree`: recursive construction of the finite list of `Leaf`s for `(R, l, a, b, rem)`,
    passing exact no-entry rates `rs` down via `addNoEntries` so `noEntryCost` is exact.
  - `exactTree_level_sum_bound`: summing `V77WidGaps.level_bound` over the levels of `exactTree`
    proves `(lfs.map fun lf => lf.len * (psi lf.len - psi (b - a))).sum ≤ 5 * ((b - a) + (lfs.map leafRegret).sum)`.
  - `exactTree_leaf_noEntry_ge`: every leaf satisfies
    `((rem - lf.entries : ℕ) : ℝ) * (lf.len ^ 2 / 2) ≤ lf.noEntryCost`.
  - `exactTree_integral_eq`: exact identity
    `∫ u in Ioc a b, normRegretFrom R u l rem = ((exactTree R l a b rem).map leafRegret).sum`.

* Lower bounds:
  - `search_lower_det_avg`: for every deterministic `R` and every `T ≥ 2`,
    `1 / 10 * (log₂ (log₂ T) - 1) - 1 ≤ ∫ u in Ioc 0 1, normRegret R u T`.
  - `search_lower_det`: for every deterministic `R`, `α > 0`, `h > 0`, `V₀ > 0`, `T ≥ 2`,
    there exists `V ∈ (V₀, V₀ + h / (α * V₀)]` with
    `h * (1 / 10 * (log₂ (log₂ T) - 1) - 1) ≤ regret R α h V T`.
  - `search_lower_random`: Yao/Fubini lower bound (`lintegral_lintegral_swap`) for every
    randomized rule `R : Ω → Rule` over any probability space `(Ω, P)`.
  - `search_lower_random_integral`: Bochner-integral corollary assuming integrability of the
    expected regret at the witness `V`.

*Differences from print*:
- The printed statement matches `search_lower_det` and `search_lower_random` with the exact same
  constants `1 / 10`, `- 1`, and interval `(V₀, V₀ + h / (α * V₀)]`.
- `search_lower_random` is stated using the Lebesgue integral `∫⁻ ω, ENNReal.ofReal (regret ...)`
  so that it holds without requiring finite expected regret; `search_lower_random_integral`
  gives the Bochner `∫ ω, regret ... ∂P` form under an `Integrable` hypothesis.
- `search_lower_random` assumes joint `AEMeasurable` of
  `fun p : Ω × ℝ => ENNReal.ofReal (regret (R p.1) α h (V₀ + δ * p.2) T)`
  with respect to `P.prod (volume.restrict (Ioc 0 1))`, which is the standard Fubini/Tonelli
  measurability condition.
-/

open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal

namespace V77WidSearchFull

open V77Ratchet V77WidGaps

/-! ## Part 1: Normalized cost and affine rescaling -/

/-- Normalized per-period cost on `(0, 1]`: `1` on entry (`τ < u`), `τ - u` otherwise. -/
noncomputable def normPeriodCost (u τ : ℝ) : ℝ :=
  if τ < u then 1 else τ - u

lemma normPeriodCost_nonneg {u τ : ℝ} : 0 ≤ normPeriodCost u τ := by
  unfold normPeriodCost
  split_ifs with h
  · norm_num
  · linarith

/-- Normalized regret starting from history `l` with `rem` remaining periods. -/
noncomputable def normRegretFrom (R : Rule) (u : ℝ) : List Bool → ℕ → ℝ
  | _, 0 => 0
  | l, rem + 1 =>
    let τ := R l
    normPeriodCost u τ + normRegretFrom R u (decide (τ < u) :: l) rem

/-- Normalized cumulative regret over `T` periods starting from empty history `[]`. -/
noncomputable def normRegret (R : Rule) (u : ℝ) (T : ℕ) : ℝ :=
  normRegretFrom R u [] T

lemma normRegretFrom_nonneg (R : Rule) (u : ℝ) (l : List Bool) (rem : ℕ) :
    0 ≤ normRegretFrom R u l rem := by
  induction rem generalizing l with
  | zero => simp [normRegretFrom]
  | succ rem ih =>
    simp only [normRegretFrom]
    linarith [normPeriodCost_nonneg (u := u) (τ := R l), ih (decide (R l < u) :: l)]

lemma normRegret_nonneg (R : Rule) (u : ℝ) (T : ℕ) : 0 ≤ normRegret R u T :=
  normRegretFrom_nonneg R u [] T

lemma normRegretFrom_rec_eq (R : Rule) (u : ℝ) (t rem : ℕ) :
    normRegretFrom R u (rec R (fun _ => u) t) rem =
      ∑ j ∈ Finset.range rem, normPeriodCost u (R (rec R (fun _ => u) (t + j))) := by
  induction rem generalizing t with
  | zero => simp [normRegretFrom]
  | succ rem ih =>
    rw [normRegretFrom, Finset.sum_range_succ']
    have hrec : (decide (R (rec R (fun _ => u) t) < u) :: rec R (fun _ => u) t) =
        rec R (fun _ => u) (t + 1) := rfl
    rw [hrec, ih (t + 1)]
    have hsum : ∑ j ∈ Finset.range rem, normPeriodCost u (R (rec R (fun _ => u) (t + 1 + j))) =
        ∑ j ∈ Finset.range rem, normPeriodCost u (R (rec R (fun _ => u) (t + (j + 1)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_; ring_nf
    rw [hsum, add_comm]
    simp only [add_zero]

lemma normRegret_eq_sum (R : Rule) (u : ℝ) (T : ℕ) :
    normRegret R u T = ∑ t ∈ Finset.range T, normPeriodCost u (R (rec R (fun _ => u) t)) := by
  have h := normRegretFrom_rec_eq R u 0 T
  have h0 : rec R (fun _ => u) 0 = [] := rfl
  rw [h0] at h
  simp only [zero_add] at h
  exact h

/-- Rescaled rule `R̃(l) = (R(l) - V₀) / δ`. -/
noncomputable def normRule (V₀ δ : ℝ) (R : Rule) : Rule :=
  fun l => (R l - V₀) / δ

lemma rec_normRule {V₀ δ : ℝ} (hδ : 0 < δ) (R : Rule) (u : ℝ) (t : ℕ) :
    rec (normRule V₀ δ R) (fun _ => u) t = rec R (fun _ => V₀ + δ * u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change decide (normRule V₀ δ R (rec (normRule V₀ δ R) (fun _ => u) t) < u) ::
        rec (normRule V₀ δ R) (fun _ => u) t =
      decide (R (rec R (fun _ => V₀ + δ * u) t) < V₀ + δ * u) ::
        rec R (fun _ => V₀ + δ * u) t
    rw [ih]
    unfold normRule
    have hiff : (R (rec R (fun _ => V₀ + δ * u) t) - V₀) / δ < u ↔
        R (rec R (fun _ => V₀ + δ * u) t) < V₀ + δ * u := by
      rw [div_lt_iff₀ hδ]; constructor <;> intro h <;> linarith
    by_cases h : R (rec R (fun _ => V₀ + δ * u) t) < V₀ + δ * u
    · simp [h, hiff.2 h]
    · simp [h, mt hiff.1 h]

/-- Pointwise rescaling lower bound: `h * normRegret R̃ u T ≤ regret R α h (V₀ + δ * u) T`. -/
theorem regret_ge_normRegret {α h V₀ u : ℝ} (hα : 0 < α) (hh : 0 < h) (hV₀ : 0 < V₀)
    (hu : 0 < u) (R : Rule) (T : ℕ) :
    let δ := h / (α * V₀)
    h * normRegret (normRule V₀ δ R) u T ≤ regret R α h (V₀ + δ * u) T := by
  intro δ
  have hδ : 0 < δ := by positivity
  rw [normRegret_eq_sum, Finset.mul_sum, regret]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [rec_normRule hδ R u t]
  set τ := R (rec R (fun _ => V₀ + δ * u) t)
  set V := V₀ + δ * u
  have hiff : (τ - V₀) / δ < u ↔ τ < V := by
    rw [div_lt_iff₀ hδ]; constructor <;> intro h' <;> linarith
  unfold normPeriodCost normRule periodCost
  by_cases hτ : τ < V
  · rw [ite_eq_left (hiff.2 hτ), ite_eq_left hτ, mul_one]
  · rw [ite_eq_right (mt hiff.1 hτ), ite_eq_right hτ]
    have hVτ : V ≤ τ := not_lt.1 hτ
    have hV_gt : V₀ < V := by dsimp [V]; nlinarith
    have hmul : α * V₀ * δ = h := by dsimp [δ]; field_simp
    have hsub : (τ - V₀) / δ - u = (τ - V) / δ := by dsimp [V]; field_simp; ring
    rw [hsub]
    have hlhs : h * ((τ - V) / δ) = α * V₀ * (τ - V) := by
      rw [← hmul]; field_simp
    rw [hlhs]
    have hsum_ge : 2 * V₀ ≤ τ + V := by linarith
    have : τ ^ 2 - V ^ 2 = (τ - V) * (τ + V) := by ring
    rw [this]
    have hprod : 2 * V₀ * (τ - V) ≤ (τ - V) * (τ + V) := by nlinarith
    nlinarith

/-! ## Part 2: Finite interval partition / game-tree tracking -/

/-- A terminal cell `(lo, hi]` of a deterministic search tree. -/
structure Leaf where
  lo : ℝ
  hi : ℝ
  entries : ℕ
  noEntryCost : ℝ

/-- Length of a leaf interval. -/
def Leaf.len (lf : Leaf) : ℝ := lf.hi - lf.lo

/-- Exact integral of regret over a leaf `(lo, hi]`. -/
noncomputable def leafRegret (lf : Leaf) : ℝ :=
  lf.len * (lf.entries : ℝ) + lf.noEntryCost

/-- Record one no-entry period charged at rate `r` on leaf `lf`. -/
noncomputable def addNoEntry (r : ℝ) (lf : Leaf) : Leaf :=
  ⟨lf.lo, lf.hi, lf.entries, lf.noEntryCost + lf.len * (r - lf.hi) + lf.len ^ 2 / 2⟩

/-- Record a list of no-entry periods on leaf `lf`. -/
noncomputable def addNoEntries (rs : List ℝ) (lf : Leaf) : Leaf :=
  rs.foldl (fun acc r => addNoEntry r acc) lf

lemma addNoEntries_lo (rs : List ℝ) (lf : Leaf) : (addNoEntries rs lf).lo = lf.lo := by
  induction rs generalizing lf with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma addNoEntries_hi (rs : List ℝ) (lf : Leaf) : (addNoEntries rs lf).hi = lf.hi := by
  induction rs generalizing lf with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma addNoEntries_entries (rs : List ℝ) (lf : Leaf) : (addNoEntries rs lf).entries = lf.entries := by
  induction rs generalizing lf with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma addNoEntries_len (rs : List ℝ) (lf : Leaf) : (addNoEntries rs lf).len = lf.len := by
  simp [Leaf.len, addNoEntries_lo, addNoEntries_hi]

lemma addNoEntries_noEntryCost (rs : List ℝ) (lf : Leaf) :
    (addNoEntries rs lf).noEntryCost =
      lf.noEntryCost + (rs.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum := by
  induction rs generalizing lf with
  | nil => simp [addNoEntries]
  | cons r rs ih =>
    simp only [addNoEntries, List.foldl_cons, List.map_cons, List.sum_cons]
    have h := ih (addNoEntry r lf)
    dsimp [addNoEntries] at h
    rw [h]
    dsimp [addNoEntry, Leaf.len]
    ring

/-- Algebraic identity for the telescoping no-entry integral. -/
lemma noEntry_term_eq (lo hi r : ℝ) :
    (hi - lo) * (r - hi) + (hi - lo) ^ 2 / 2 = ((r - lo) ^ 2 - (r - hi) ^ 2) / 2 := by ring

/-- Exact integral of `τ - u` over `u ∈ Ioc lo hi`. -/
lemma integral_noEntry_Ioc {lo hi τ : ℝ} (hlo : lo ≤ hi) :
    ∫ u in Ioc lo hi, (τ - u) = (hi - lo) * (τ - hi) + (hi - lo) ^ 2 / 2 := by
  have heq : ∫ u in lo..hi, (τ - u) = ∫ u in Ioc lo hi, (τ - u) :=
    intervalIntegral.integral_of_le hlo
  rw [← heq,
    intervalIntegral.integral_sub (f := fun _ => τ) (g := fun u => u)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]; ring

/-- Prepend `t` copies of `false` (in chronological order, so most recent first). -/
def prependFalses : ℕ → List Bool → List Bool
  | 0, l => l
  | t + 1, l => prependFalses t (false :: l)

lemma prependFalses_add (s t : ℕ) (l : List Bool) :
    prependFalses (s + t) l = prependFalses t (prependFalses s l) := by
  induction s generalizing l with
  | zero => simp [prependFalses]
  | succ s ih => simp [Nat.succ_add, prependFalses, ih]

lemma prependFalses_succ_eq (t : ℕ) (l : List Bool) :
    prependFalses (t + 1) l = false :: prependFalses t l := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih => simp only [prependFalses]; exact ih (false :: l)

/-- Strictly decreasing split points recorded during one level on `(a, b]`. -/
structure LevelData where
  splits : List (ℕ × ℝ)
  endStep : ℕ
  hitBelow : Bool

/-- Compute the running-minimum split points of one level starting from `(l, a, b)`. -/
noncomputable def scanLevel (R : Rule) (a : ℝ) : List Bool → ℝ → ℕ → ℕ → LevelData
  | _, _, offset, 0 => ⟨[], offset, false⟩
  | l, cur, offset, rem + 1 =>
    let τ := R l
    if τ ≤ a then
      ⟨[], offset, true⟩
    else if τ < cur then
      let rest := scanLevel R a (false :: l) τ (offset + 1) rem
      ⟨(offset, τ) :: rest.splits, rest.endStep, rest.hitBelow⟩
    else
      scanLevel R a (false :: l) cur (offset + 1) rem

/-- Structural invariants of `scanLevel`. -/
lemma scanLevel_inv (R : Rule) (a : ℝ) (l : List Bool) (cur : ℝ) (offset rem : ℕ)
    (hcur : a < cur) :
    let d := scanLevel R a l cur offset rem
    (offset ≤ d.endStep) ∧
    (d.endStep ≤ offset + rem) ∧
    (d.hitBelow = true ↔ d.endStep < offset + rem) ∧
    (d.splits.map Prod.snd).Pairwise (· > ·) ∧
    (∀ p ∈ d.splits, a < p.2 ∧ p.2 < cur ∧ offset ≤ p.1 ∧ p.1 < d.endStep) ∧
    (d.splits.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ d.splits, R (prependFalses (p.1 - offset) l) = p.2) ∧
    (d.hitBelow = true → R (prependFalses (d.endStep - offset) l) ≤ a) ∧
    (∀ t, t < d.endStep - offset →
      ∀ y, (y = cur ∨ ∃ p ∈ d.splits, p.1 ≤ offset + t ∧ p.2 = y) →
      (∀ p ∈ d.splits, p.1 ≤ offset + t → y ≤ p.2) →
      y ≤ R (prependFalses t l)) := by
  induction rem generalizing l cur offset with
  | zero => simp [scanLevel]
  | succ rem ih =>
    simp only [scanLevel]
    set τ := R l
    by_cases hτa : τ ≤ a
    · simp only [hτa, ↓reduceIte, le_refl, Nat.le_add_right, true_and,
        List.map_nil, List.Pairwise.nil, List.not_mem_nil, IsEmpty.forall_iff,
        forall_const, Nat.sub_self, prependFalses, Nat.not_lt_zero]
      exact ⟨by simp, hτa, trivial⟩
    · push Not at hτa
      by_cases hτc : τ < cur
      · have ih' := ih (false :: l) τ (offset + 1) hτa
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih'
        simp only [not_le_of_gt hτa, ↓reduceIte, hτc, List.map_cons, List.pairwise_cons]
        refine ⟨by omega, by omega, by rw [h3]; omega, ⟨?_, h4⟩, ?_, ⟨?_, h6⟩, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          exact (h5 p hp).2.1
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact ⟨hτa, hτc, le_rfl, by omega⟩
          · obtain ⟨ha1, hc1, ho1, he1⟩ := h5 p hp'
            exact ⟨ha1, hc1.trans hτc, by omega, he1⟩
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          have := (h5 p hp).2.2.1; omega
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · simp [prependFalses, τ]
          · have ho1 := (h5 p hp').2.2.1
            have heq : p.1 - offset = (p.1 - (offset + 1)) + 1 := by omega
            rw [heq, prependFalses]; exact h7 p hp'
        · intro hh
          have heq : (scanLevel R a (false :: l) τ (offset + 1) rem).endStep - offset =
              ((scanLevel R a (false :: l) τ (offset + 1) rem).endStep - (offset + 1)) + 1 := by omega
          rw [heq, prependFalses]; exact h8 hh
        · intro t ht y hy hymin
          rcases t with _ | t'
          · simp only [prependFalses, Nat.add_zero]
            exact hymin (offset, τ) (by simp) le_rfl
          · have ht' : t' < (scanLevel R a (false :: l) τ (offset + 1) rem).endStep - (offset + 1) := by
              omega
            rw [prependFalses]
            apply h9 t' ht' y
            · rcases hy with rfl | ⟨p, hp, hple, hpe⟩
              · have := hymin (offset, τ) (by simp) (by omega)
                exact absurd hτc (not_lt.2 this)
              · rcases List.mem_cons.1 hp with rfl | hp'
                · exact Or.inl hpe.symm
                · exact Or.inr ⟨p, hp', by omega, hpe⟩
            · intro p hp hle
              exact hymin p (List.mem_cons_of_mem _ hp) (by omega)
      · push Not at hτc
        have ih' := ih (false :: l) cur (offset + 1) hcur
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih'
        simp only [not_le_of_gt hτa, ↓reduceIte, not_lt_of_ge hτc]
        refine ⟨by omega, by omega, by rw [h3]; omega, h4, ?_, h6, ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨ha1, hc1, ho1, he1⟩ := h5 p hp
          exact ⟨ha1, hc1, by omega, he1⟩
        · intro p hp
          have ho1 := (h5 p hp).2.2.1
          have heq : p.1 - offset = (p.1 - (offset + 1)) + 1 := by omega
          rw [heq, prependFalses]; exact h7 p hp
        · intro hh
          have heq : (scanLevel R a (false :: l) cur (offset + 1) rem).endStep - offset =
              ((scanLevel R a (false :: l) cur (offset + 1) rem).endStep - (offset + 1)) + 1 := by omega
          rw [heq, prependFalses]; exact h8 hh
        · intro t ht y hy hymin
          rcases t with _ | t'
          · rcases hy with rfl | ⟨p, hp, hle, _⟩
            · simpa [prependFalses] using hτc
            · have := (h5 p hp).2.2.1; omega
          · have ht' : t' < (scanLevel R a (false :: l) cur (offset + 1) rem).endStep - (offset + 1) := by
              omega
            rw [prependFalses]
            apply h9 t' ht' y
            · rcases hy with rfl | ⟨p, hp, hle, hpe⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨p, hp, by omega, hpe⟩
            · intro p hp hle
              exact hymin p hp (by omega)

/-- Exact gap list helpers. -/
def gapList (a b : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => [(a, b)]
  | y :: ys => (y, b) :: gapList a y ys

lemma gapList_length (a b : ℝ) (ys : List ℝ) :
    (gapList a b ys).length = ys.length + 1 := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih => simp [gapList, ih]

lemma gapList_pos {a b : ℝ} {ys : List ℝ}
    (hp : ys.Pairwise (· > ·)) (hb : ∀ y ∈ ys, a < y ∧ y < b) (hab : a < b) :
    ∀ g ∈ gapList a b ys, g.1 < g.2 := by
  induction ys generalizing b with
  | nil => intro g hg; simp [gapList] at hg; subst hg; exact hab
  | cons y ys ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp hb
    intro g hg; simp only [gapList, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact hb.1.2
    · exact ih hp.2 (fun z hz => ⟨(hb.2 z hz).1, hp.1 z hz⟩) hb.1.1 g hg'

lemma gapList_sum_len (a b : ℝ) (ys : List ℝ) :
    ((gapList a b ys).map fun g => g.2 - g.1).sum = b - a := by
  induction ys generalizing b with
  | nil => simp [gapList]
  | cons y ys ih => simp [gapList, ih]

lemma gapList_subset {a b : ℝ} {ys : List ℝ}
    (hp : ys.Pairwise (· > ·)) (hb : ∀ y ∈ ys, a < y ∧ y < b) (hab : a < b) :
    ∀ g ∈ gapList a b ys, a ≤ g.1 ∧ g.2 ≤ b := by
  induction ys generalizing b with
  | nil => intro g hg; simp [gapList] at hg; subst hg; exact ⟨le_rfl, le_rfl⟩
  | cons y ys ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp hb
    intro g hg; simp only [gapList, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact ⟨hb.1.1.le, le_rfl⟩
    · have h := ih hp.2 (fun z hz => ⟨(hb.2 z hz).1, hp.1 z hz⟩) hb.1.1 g hg'
      exact ⟨h.1, h.2.trans hb.1.2.le⟩

lemma gapList_get_snd (a b : ℝ) (ys : List ℝ) (i : ℕ) (hi : i < (gapList a b ys).length) :
    ((gapList a b ys)[i]'hi).2 =
      if h : i = 0 then b else ys[i - 1]'(by rw [gapList_length] at hi; omega) := by
  induction ys generalizing b i with
  | nil =>
    have : i = 0 := by simp [gapList] at hi; omega
    subst this; simp [gapList]
  | cons y ys ih =>
    rcases i with _ | i'
    · simp [gapList]
    · simp only [gapList, List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rcases i' with _ | i''
      · simp [ih]
      · have hlen : i'' + 1 < (gapList a y ys).length := by simp [gapList] at hi; omega
        simpa [gapList] using ih y (i'' + 1) hlen

/-- Sum of gap lengths `r` with `j ≤ r < i` equals `g_j.2 - g_i.2`. -/
lemma gapList_sum_between (a b : ℝ) (ys : List ℝ) (j i : ℕ) (hji : j ≤ i)
    (hi : i < (gapList a b ys).length) :
    let gs := gapList a b ys
    (∑ r : Fin gs.length,
      if j ≤ r.val ∧ r.val < i then (gs[r.val]).2 - (gs[r.val]).1 else 0) =
      (gs[j]'(lt_of_le_of_lt hji hi)).2 - (gs[i]'hi).2 := by
  induction ys generalizing b j i with
  | nil =>
    have hi0 : i = 0 := by simp [gapList] at hi; omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0; simp [gapList]
  | cons y ys ih =>
    dsimp only
    set gs := gapList a b (y :: ys)
    have hgs : gs = (y, b) :: gapList a y ys := rfl
    rcases j with _ | j'
    · rcases i with _ | i'
      · simp
      · have hi' : i' < (gapList a y ys).length := by simp [gs, gapList] at hi; omega
        have hstep := ih y 0 i' (Nat.zero_le _) hi'
        simp only at hstep
        have hsplit : (∑ r : Fin gs.length,
            if 0 ≤ r.val ∧ r.val < i' + 1 then (gs[r.val]).2 - (gs[r.val]).1 else 0) =
            (b - y) + (∑ r : Fin (gapList a y ys).length,
              if 0 ≤ r.val ∧ r.val < i' then
                ((gapList a y ys)[r.val]).2 - ((gapList a y ys)[r.val]).1 else 0) := by
          have h1 : (∑ r : Fin gs.length,
              if 0 ≤ r.val ∧ r.val < i' + 1 then (gs[r.val]).2 - (gs[r.val]).1 else 0) =
              ∑ n ∈ Finset.range ((gapList a y ys).length + 1),
                if hn : n < gs.length then
                  (if 0 ≤ n ∧ n < i' + 1 then (gs[n]'hn).2 - (gs[n]'hn).1 else 0)
                else 0 := by
            have hlen : gs.length = (gapList a y ys).length + 1 := by simp [gs, gapList]
            refine Finset.sum_bij (fun r _ => r.val) (fun r _ => by have := r.isLt; simp; omega)
              (fun r1 _ r2 _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by rw [hlen]; exact Finset.mem_range.1 hn⟩, Finset.mem_univ _, rfl⟩)
              (fun r _ => by simp [r.isLt])
          have h2 : (∑ r : Fin (gapList a y ys).length,
              if 0 ≤ r.val ∧ r.val < i' then
                ((gapList a y ys)[r.val]).2 - ((gapList a y ys)[r.val]).1 else 0) =
              ∑ n ∈ Finset.range (gapList a y ys).length,
                if hn : n < (gapList a y ys).length then
                  (if 0 ≤ n ∧ n < i' then ((gapList a y ys)[n]'hn).2 - ((gapList a y ys)[n]'hn).1 else 0)
                else 0 := by
            refine Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.2 r.isLt)
              (fun r1 _ r2 _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, Finset.mem_range.1 hn⟩, Finset.mem_univ _, rfl⟩)
              (fun r _ => by simp [r.isLt])
          rw [h1, h2, Finset.sum_range_succ', add_comm]
          have hlen : gs.length = (gapList a y ys).length + 1 := by simp [gs, gapList]
          have h0 : 0 < gs.length := by omega
          simp only [h0, ↓reduceDIte, le_refl, true_and, Nat.zero_lt_succ, ↓reduceIte]
          have h0val : (gs[0]'h0).2 - (gs[0]'h0).1 = b - y := by simp [hgs]
          rw [h0val]; congr 1
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn' : n < (gapList a y ys).length := Finset.mem_range.1 hn
          have hn1 : n + 1 < gs.length := by omega
          simp only [hn1, hn', ↓reduceDIte, Nat.add_lt_add_iff_right]
          by_cases hlt : n < i' <;> simp [hlt, hgs]
        rw [hsplit, hstep]
        have h0_snd : (gs[0]'(by omega)).2 = b := by simp [hgs]
        have hsub0 : ((gapList a y ys)[0]'(by omega)).2 = y := by
          have := gapList_get_snd a y ys 0 (by omega); simpa using this
        have hsi : (gs[i' + 1]'hi).2 = ((gapList a y ys)[i']'hi').2 := by simp [hgs]
        rw [h0_snd, hsi, hsub0]; ring
    · rcases i with _ | i'
      · omega
      · have hi' : i' < (gapList a y ys).length := by simp [gs, gapList] at hi; omega
        have hstep := ih y j' i' (by omega) hi'
        simp only at hstep
        have hsplit : (∑ r : Fin gs.length,
            if j' + 1 ≤ r.val ∧ r.val < i' + 1 then (gs[r.val]).2 - (gs[r.val]).1 else 0) =
            (∑ r : Fin (gapList a y ys).length,
              if j' ≤ r.val ∧ r.val < i' then
                ((gapList a y ys)[r.val]).2 - ((gapList a y ys)[r.val]).1 else 0) := by
          have hlen : gs.length = (gapList a y ys).length + 1 := by simp [gs, gapList]
          have h1 : (∑ r : Fin gs.length,
              if j' + 1 ≤ r.val ∧ r.val < i' + 1 then (gs[r.val]).2 - (gs[r.val]).1 else 0) =
              ∑ n ∈ Finset.range ((gapList a y ys).length + 1),
                if hn : n < gs.length then
                  (if j' + 1 ≤ n ∧ n < i' + 1 then (gs[n]'hn).2 - (gs[n]'hn).1 else 0)
                else 0 := by
            refine Finset.sum_bij (fun r _ => r.val) (fun r _ => by have := r.isLt; simp; omega)
              (fun r1 _ r2 _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by rw [hlen]; exact Finset.mem_range.1 hn⟩, Finset.mem_univ _, rfl⟩)
              (fun r _ => by simp [r.isLt])
          have h2 : (∑ r : Fin (gapList a y ys).length,
              if j' ≤ r.val ∧ r.val < i' then
                ((gapList a y ys)[r.val]).2 - ((gapList a y ys)[r.val]).1 else 0) =
              ∑ n ∈ Finset.range (gapList a y ys).length,
                if hn : n < (gapList a y ys).length then
                  (if j' ≤ n ∧ n < i' then ((gapList a y ys)[n]'hn).2 - ((gapList a y ys)[n]'hn).1 else 0)
                else 0 := by
            refine Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.2 r.isLt)
              (fun r1 _ r2 _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, Finset.mem_range.1 hn⟩, Finset.mem_univ _, rfl⟩)
              (fun r _ => by simp [r.isLt])
          rw [h1, h2, Finset.sum_range_succ', add_comm]
          have h0 : 0 < gs.length := by omega
          have hfalse : ¬ (j' + 1 ≤ 0 ∧ 0 < i' + 1) := by omega
          simp only [h0, ↓reduceDIte, if_neg hfalse, zero_add]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn' : n < (gapList a y ys).length := Finset.mem_range.1 hn
          have hn1 : n + 1 < gs.length := by omega
          simp only [hn1, hn', ↓reduceDIte, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right]
          by_cases hc : j' ≤ n ∧ n < i'
          · simp [hc, hgs]
          · simp [hc]
        rw [hsplit, hstep]
        rfl

/-- For EVERY `i < (gapList a b ys).length` and every `t < stepEnd(i)`,
`R (prependFalses t l) ≥ (gapList a b ys)[i].2`. -/
lemma scanLevel_all_ge_gap_snd (R : Rule) (a b : ℝ) (l : List Bool) (rem : ℕ) (hab : a < b) :
    let d := scanLevel R a l b 0 rem
    let ys := d.splits.map Prod.snd
    let gs := gapList a b ys
    ∀ (i : ℕ) (hi : i < gs.length) (t : ℕ),
      t < (if h : i < d.splits.length then (d.splits[i]'h).1 else d.endStep) →
      (gs[i]'hi).2 ≤ R (prependFalses t l) := by
  have inv := scanLevel_inv R a l b 0 rem hab
  dsimp only at inv
  obtain ⟨_, _, _, hdesc, hbounds, hinc, _, _, hmin⟩ := inv
  intro d ys gs i hi t ht
  have hlen_gs : gs.length = d.splits.length + 1 := by
    simp [gs, gapList_length, ys]
  let S := d.splits.filter fun p => p.1 ≤ t
  have hstep : (∀ p ∈ S, (gs[i]'hi).2 ≤ p.2) := by
    intro p hp
    simp only [S, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp.1
    have hji : j < i := by
      by_contra hge; push Not at hge
      by_cases hi_sp : i < d.splits.length
      · simp only [hi_sp, ↓reduceDIte] at ht
        rcases hge.eq_or_lt with rfl | hlt
        · have := hp.2; omega
        · have hle_t : (d.splits[j]'hj).1 ≤ t := hp.2
          have h1 := List.pairwise_iff_getElem.1 hinc i j (by simp only [List.length_map]; exact hi_sp)
            (by simp only [List.length_map]; exact hj) hlt
          simp only [List.getElem_map] at h1
          exact absurd (hle_t.trans_lt ht) (not_lt.2 h1.le)
      · omega
    have hgs_i : (gs[i]'hi).2 = (d.splits[i - 1]'(by omega)).2 := by
      have := gapList_get_snd a b ys i hi
      simp only [show i ≠ 0 by omega, ↓reduceDIte] at this
      have hys_i : ys[i - 1]'(by simp only [ys, List.length_map]; omega) = (d.splits[i - 1]'(by omega)).2 := by
        simp [ys]
      exact this.trans hys_i
    rw [hgs_i]
    have hji_le : j ≤ i - 1 := by omega
    rcases hji_le.eq_or_lt with heq | hlt
    · simp [heq]
    · have hi1 : i - 1 < d.splits.length := by
        have := gapList_length a b ys; omega
      have h1 := List.pairwise_iff_getElem.1 hdesc j (i - 1) (by simp only [List.length_map]; exact hj)
        (by simp only [List.length_map]; exact hi1) hlt
      simp only [List.getElem_map] at h1
      exact h1.le
  have ht_end : t < d.endStep := by
    by_cases hi_sp : i < d.splits.length
    · simp only [hi_sp, ↓reduceDIte] at ht
      exact ht.trans (hbounds _ (List.getElem_mem hi_sp)).2.2.2
    · simp only [hi_sp, ↓reduceDIte] at ht; exact ht
  have hle_b : (gs[i]'hi).2 ≤ b := by
    have := gapList_subset hdesc (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact ⟨(hbounds p hp).1, (hbounds p hp).2.1⟩) hab (gs[i]'hi) (List.getElem_mem hi)
    exact this.2
  by_cases hS : S = []
  · refine hle_b.trans (hmin t (by omega) b (Or.inl rfl) ?_)
    intro p hp hpt
    have : p ∈ S := List.mem_filter.2 ⟨hp, by simpa using hpt⟩
    simp [hS] at this
  · have hne : S ≠ [] := hS
    let last := S.getLast hne
    have hlast_S : last ∈ S := List.getLast_mem hne
    have hlast_sp : last ∈ d.splits := (List.mem_filter.1 hlast_S).1
    have hlast_le : last.1 ≤ t := by simpa using (List.mem_filter.1 hlast_S).2
    have hlast_ge : (gs[i]'hi).2 ≤ last.2 := hstep last hlast_S
    refine hlast_ge.trans (hmin t (by omega) last.2 (Or.inr ⟨last, hlast_sp, by omega, rfl⟩) ?_)
    intro p hp hpt
    have hpS : p ∈ S := List.mem_filter.2 ⟨hp, by simpa using hpt⟩
    obtain ⟨j1, hj1, h1⟩ := List.mem_iff_getElem.1 hpS
    have hlast_eq : last = S[S.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [hlast_eq, ← h1]
    have hS_desc : (S.map Prod.snd).Pairwise (· > ·) :=
      (hdesc.sublist (List.filter_sublist.map _))
    rcases (by omega : j1 ≤ S.length - 1).eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := List.pairwise_iff_getElem.1 hS_desc j1 (S.length - 1) (by simp [hj1]) (by simp; omega) hlt
      simp only [List.getElem_map] at this
      exact this.le

/-- Exact `J` quantity appearing in `V77WidGaps.level_bound`. -/
noncomputable def levelJ (k : ℕ) (ℓ : Fin (k + 1) → ℝ) : ℝ :=
  let Δ := ∑ i, ℓ i
  (1 / Δ) * ∑ i : Fin (k + 1),
    (∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
      ℓ i * (∑ r : Fin (k + 1), if j.val ≤ r.val ∧ r.val < i.val then ℓ r else 0) +
        ℓ i ^ 2 / 2
    else 0)

lemma mul_levelJ_eq_of_lt {a b : ℝ} (hab : a < b) (ys : List ℝ) :
    let gs := gapList a b ys
    let k := ys.length
    let ℓ : Fin (k + 1) → ℝ := fun i =>
      let g := gs[i.val]'(by rw [gapList_length]; exact i.isLt)
      g.2 - g.1
    (b - a) * levelJ k ℓ =
      ∑ i : Fin (k + 1),
        ∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
          ℓ i * ((gs[j.val]'(by rw [gapList_length]; exact j.isLt)).2 -
            (gs[i.val]'(by rw [gapList_length]; exact i.isLt)).2) + ℓ i ^ 2 / 2
        else 0 := by
  intro gs k ℓ
  have hsum : (∑ i, ℓ i) = b - a := by
    have h1 : (∑ i : Fin (k + 1), ℓ i) = (gs.map fun g => g.2 - g.1).sum := by
      have hlen : gs.length = k + 1 := gapList_length a b ys
      rw [← List.sum_ofFn]; congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by
        simp only [List.getElem_ofFn, List.getElem_map, ℓ]
    rw [h1, gapList_sum_len]
  have hne : b - a ≠ 0 := by linarith
  unfold levelJ
  rw [hsum, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hji
  · have hi' : i.val < gs.length := by rw [gapList_length]; exact i.isLt
    have hbet := gapList_sum_between a b ys j.val i.val hji.2 hi'
    congr 2
    have hlen : gs.length = k + 1 := gapList_length a b ys
    refine (Finset.sum_bij (fun r _ => ⟨r.val, by exact lt_of_lt_of_eq r.isLt hlen.symm⟩) ?_ ?_ ?_ ?_).trans hbet
    · intro r _; exact Finset.mem_univ _
    · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r _; exact ⟨⟨r.val, by exact lt_of_lt_of_eq r.isLt hlen⟩, Finset.mem_univ _, rfl⟩
    · intro r _; rfl
  · rfl

/-- The exact recursive search tree for a deterministic rule `R`. -/
noncomputable def exactTree (R : Rule) : List Bool → ℝ → ℝ → ℕ → List Leaf
  | _, a, b, 0 => [⟨a, b, 0, 0⟩]
  | l, a, b, rem + 1 =>
    let d := scanLevel R a l b 0 (rem + 1)
    let ys := d.splits.map Prod.snd
    let gs := gapList a b ys
    let k := ys.length
    have hlen_gs : gs.length = d.splits.length + 1 := by simp [gs, gapList_length, ys]
    let processGap (i : ℕ) : List Leaf :=
      if hi : i < gs.length then
        let g := gs[i]'hi
        if hlast : i = k then
          let rs := (List.range d.endStep).map fun t => R (prependFalses t l)
          if d.hitBelow = true then
            let subRem := rem - d.endStep
            let l' := true :: prependFalses d.endStep l
            (exactTree R l' g.1 g.2 subRem).map fun lf =>
              let lf' := addNoEntries rs lf
              ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
          else
            [addNoEntries rs ⟨g.1, g.2, 0, 0⟩]
        else
          let sp := d.splits[i]'(by simp only [k, ys, List.length_map] at hlast; omega)
          let rs := (List.range sp.1).map fun t => R (prependFalses t l)
          let subRem := rem - sp.1
          let l' := true :: prependFalses sp.1 l
          (exactTree R l' g.1 g.2 subRem).map fun lf =>
            let lf' := addNoEntries rs lf
            ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
      else []
    (List.range gs.length).flatMap processGap
termination_by _ _ _ rem => rem
decreasing_by
  all_goals omega

/-! ## Part 3: Contiguous leaf chains and exact tree invariants -/

/-- A nonempty contiguous top-to-bottom chain of half-open intervals `(lo, hi]` covering `(a, b]`. -/
def CoversChain : ℝ → ℝ → List Leaf → Prop
  | _, _, [] => False
  | a, b, [lf] => lf.lo = a ∧ lf.hi = b ∧ a < b
  | a, b, lf :: lf' :: rest => lf.hi = b ∧ lf.lo < lf.hi ∧ CoversChain a lf.lo (lf' :: rest)

lemma CoversChain.ne_nil {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs) : lfs ≠ [] := by
  cases lfs <;> simp_all [CoversChain]

lemma CoversChain.lt {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs) : a < b := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil => exact h.2.2
    | cons lf' rest' =>
      exact (ih h.2.2).trans (by linarith [h.1, h.2.1])

lemma CoversChain.bounds {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs) :
    ∀ lf ∈ lfs, lf.lo < lf.hi ∧ a ≤ lf.lo ∧ lf.hi ≤ b := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil =>
      intro x hx; simp at hx; subst hx
      exact ⟨by linarith [h.1, h.2.1, h.2.2], h.1.symm.le, h.2.1.le⟩
    | cons lf' rest' =>
      intro x hx
      have hsub := ih h.2.2
      have hlt : a < lf.lo := h.2.2.lt
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨h.2.1, hlt.le, h.1.le⟩
      · have hx'' := hsub x hx'
        exact ⟨hx''.1, hx''.2.1, hx''.2.2.trans (by linarith [h.1, h.2.1])⟩

lemma CoversChain.sum_len {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs) :
    (lfs.map Leaf.len).sum = b - a := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil => simp [Leaf.len, h.1, h.2.1]
    | cons lf' rest' =>
      have hrest := ih h.2.2
      simp only [List.map_cons, List.sum_cons, Leaf.len] at hrest ⊢
      rw [h.1]; linarith

lemma CoversChain.sum_noEntry {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs) (r : ℝ) :
    (lfs.map fun lf => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum =
      (b - a) * (r - b) + (b - a) ^ 2 / 2 := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil => simp [Leaf.len, h.1, h.2.1]
    | cons lf' rest' =>
      have hrest := ih h.2.2
      simp only [List.map_cons, List.sum_cons, Leaf.len] at hrest ⊢
      rw [h.1]; linarith

lemma CoversChain.append {a m b : ℝ} {l1 l2 : List Leaf}
    (h1 : CoversChain m b l1) (h2 : CoversChain a m l2) :
    CoversChain a b (l1 ++ l2) := by
  induction l1 generalizing b with
  | nil => exact h1.elim
  | cons lf rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => exact h2.elim
      | cons lf2 rest2 =>
        simp only [List.singleton_append, CoversChain]
        exact ⟨h1.2.1, by linarith [h1.1, h1.2.1, h1.2.2], by rwa [h1.1]⟩
    | cons lf' rest' =>
      simp only [List.cons_append, CoversChain]
      exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma CoversChain.map_preserves {a b : ℝ} {lfs : List Leaf} {f : Leaf → Leaf}
    (h : CoversChain a b lfs) (hlo : ∀ lf, (f lf).lo = lf.lo) (hhi : ∀ lf, (f lf).hi = lf.hi) :
    CoversChain a b (lfs.map f) := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, CoversChain]
      exact ⟨by rw [hlo]; exact h.1, by rw [hhi]; exact h.2.1, h.2.2⟩
    | cons lf' rest' =>
      simp only [List.map_cons, CoversChain]
      exact ⟨by rw [hhi]; exact h.1, by rw [hlo, hhi]; exact h.2.1,
        by rw [hlo]; exact ih h.2.2⟩

lemma CoversChain.integrableOn {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs)
    {f : ℝ → ℝ} (hf : ∀ lf ∈ lfs, IntegrableOn f (Ioc lf.lo lf.hi)) :
    IntegrableOn f (Ioc a b) := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil =>
      have := hf lf (by simp)
      rwa [h.1, h.2.1] at this
    | cons lf' rest' =>
      have h1 := hf lf (by simp)
      have h2 := ih h.2.2 (fun x hx => hf x (by simp [hx]))
      have hunion : Ioc a b = Ioc a lf.lo ∪ Ioc lf.lo lf.hi := by
        rw [← h.1, Ioc_union_Ioc_eq_Ioc h.2.2.lt.le h.2.1.le]
      rw [hunion]
      exact h2.union h1

lemma CoversChain.setIntegral_eq {a b : ℝ} {lfs : List Leaf} (h : CoversChain a b lfs)
    {f : ℝ → ℝ} (hf : ∀ lf ∈ lfs, IntegrableOn f (Ioc lf.lo lf.hi)) :
    ∫ u in Ioc a b, f u = (lfs.map fun lf => ∫ u in Ioc lf.lo lf.hi, f u).sum := by
  induction lfs generalizing a b with
  | nil => exact h.elim
  | cons lf rest ih =>
    cases rest with
    | nil =>
      simp [h.1, h.2.1]
    | cons lf' rest' =>
      have h1 := hf lf (by simp)
      have h2 : IntegrableOn f (Ioc a lf.lo) :=
        h.2.2.integrableOn (fun x hx => hf x (by simp [hx]))
      have hdisj : Disjoint (Ioc a lf.lo) (Ioc lf.lo lf.hi) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      have hunion : Ioc a b = Ioc a lf.lo ∪ Ioc lf.lo lf.hi := by
        rw [← h.1, Ioc_union_Ioc_eq_Ioc h.2.2.lt.le h.2.1.le]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc h2 h1,
        ih h.2.2 (fun x hx => hf x (by simp [hx]))]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Concatenation of `CoversChain`s indexed by `gapList`. -/
lemma coversChain_flatMap_range {a b : ℝ} {ys : List ℝ}
    (hp : ys.Pairwise (· > ·)) (hb : ∀ y ∈ ys, a < y ∧ y < b) (hab : a < b)
    (F : ℕ → List Leaf)
    (hF : ∀ (i : ℕ) (hi : i < (gapList a b ys).length),
      CoversChain ((gapList a b ys)[i]'hi).1 ((gapList a b ys)[i]'hi).2 (F i)) :
    CoversChain a b ((List.range (gapList a b ys).length).flatMap F) := by
  induction ys generalizing b F with
  | nil =>
    have h0 := hF 0 (by simp [gapList])
    simpa [gapList] using h0
  | cons y ys ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp hb
    have hlen : (gapList a b (y :: ys)).length = (gapList a y ys).length + 1 := by
      simp [gapList]
    have hrange : List.range ((gapList a y ys).length + 1) =
        0 :: (List.range (gapList a y ys).length).map Nat.succ := by
      rw [List.range_succ_eq_map]
    rw [hlen, hrange, List.flatMap_cons, List.flatMap_map]
    have hhead : CoversChain y b (F 0) := by
      simpa [gapList] using hF 0 (by omega)
    have htail : CoversChain a y ((List.range (gapList a y ys).length).flatMap (fun i => F (i + 1))) :=
      ih hp.2 (fun z hz => ⟨(hb.2 z hz).1, hp.1 z hz⟩) hb.1.1 (fun i => F (i + 1))
        (fun i hi => by simpa [gapList] using hF (i + 1) (by omega))
    exact hhead.append htail

/-- Helper: `addNoEntries` preserves `CoversChain` and adds the exact sum of no-entry integrals. -/
lemma sum_leafRegret_addNoEntries_succ (rs : List ℝ) (lfs : List Leaf) {a b : ℝ}
    (hchain : CoversChain a b lfs) :
    ((lfs.map fun lf =>
        let lf' := addNoEntries rs lf
        ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩).map leafRegret).sum =
      (b - a) + (rs.map fun r => (b - a) * (r - b) + (b - a) ^ 2 / 2).sum +
        (lfs.map leafRegret).sum := by
  have h1 : ∀ l : List Leaf,
      ((l.map fun lf =>
          let lf' := addNoEntries rs lf
          ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩).map leafRegret).sum =
        (l.map Leaf.len).sum +
          ((l.map fun lf => (rs.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum).sum) +
          (l.map leafRegret).sum := by
    intro l
    induction l with
    | nil => simp
    | cons lf rest ih =>
      simp only [List.map_cons, List.sum_cons, leafRegret, Leaf.len,
        addNoEntries_lo, addNoEntries_hi, addNoEntries_entries, addNoEntries_noEntryCost] at *
      push_cast; linarith
  have hswap : ∀ (rs' : List ℝ) (l : List Leaf),
      (l.map fun lf => (rs'.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum).sum =
        (rs'.map fun r => (l.map fun lf => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum).sum := by
    intro rs' l
    induction rs' with
    | nil => simp
    | cons r rs'' ihr =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit : ∀ l' : List Leaf,
          (l'.map fun lf => lf.len * (r - lf.hi) + lf.len ^ 2 / 2 +
            (rs''.map fun r' => lf.len * (r' - lf.hi) + lf.len ^ 2 / 2).sum).sum =
          (l'.map fun lf => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum +
            (l'.map fun lf => (rs''.map fun r' => lf.len * (r' - lf.hi) + lf.len ^ 2 / 2).sum).sum := by
        intro l'
        induction l' with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; linarith
      rw [hsplit l, ihr]
  rw [h1 lfs, hchain.sum_len, hswap rs lfs]
  congr 2
  congr 1
  refine List.map_congr_left fun r _ => hchain.sum_noEntry r

/-- `exactTree` always produces a contiguous chain covering `(a, b]`. -/
theorem exactTree_coversChain (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ) (hab : a < b) :
    CoversChain a b (exactTree R l a b rem) := by
  induction rem using Nat.strong_induction_on generalizing l a b with
  | _ rem ih =>
    rcases rem with _ | rem'
    · simp [exactTree, CoversChain, hab]
    · set d := scanLevel R a l b 0 (rem' + 1)
      set ys := d.splits.map Prod.snd
      set gs := gapList a b ys
      set k := ys.length
      have inv := scanLevel_inv R a l b 0 (rem' + 1) hab
      dsimp only at inv
      obtain ⟨_, hend_le, _, hdesc, hbounds, _, _, _, _⟩ := inv
      have hys_b : ∀ y ∈ ys, a < y ∧ y < b := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hbounds p hp).1, (hbounds p hp).2.1⟩
      have hlen_gs : gs.length = d.splits.length + 1 := by simp [gs, gapList_length, ys]
      let processGap (i : ℕ) : List Leaf :=
        if hi : i < gs.length then
          let g := gs[i]'hi
          if hlast : i = k then
            let rs := (List.range d.endStep).map fun t => R (prependFalses t l)
            if d.hitBelow = true then
              (exactTree R (true :: prependFalses d.endStep l) g.1 g.2 (rem' - d.endStep)).map
                fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
            else [addNoEntries rs ⟨g.1, g.2, 0, 0⟩]
          else
            let sp := d.splits[i]'(by simp only [k, ys, List.length_map] at hlast; omega)
            let rs := (List.range sp.1).map fun t => R (prependFalses t l)
            (exactTree R (true :: prependFalses sp.1 l) g.1 g.2 (rem' - sp.1)).map
              fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
        else []
      have htree_eq : exactTree R l a b (rem' + 1) = (List.range gs.length).flatMap processGap := by
        simp [exactTree, d, ys, gs, k, processGap]
      rw [htree_eq]
      refine coversChain_flatMap_range hdesc hys_b hab processGap fun i hi => ?_
      have hi' : i < gs.length := hi
      have hg_lt : (gs[i]'hi').1 < (gs[i]'hi').2 :=
        gapList_pos hdesc hys_b hab _ (List.getElem_mem hi')
      by_cases hlast : i = k
      · by_cases hhit : d.hitBelow = true
        · have hpeq : processGap i =
              (exactTree R (true :: prependFalses d.endStep l) (gs[i]'hi').1 (gs[i]'hi').2 (rem' - d.endStep)).map
                fun lf => let lf' := addNoEntries ((List.range d.endStep).map fun t => R (prependFalses t l)) lf
                          ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩ := by
            dsimp only [processGap]
            rw [dite_eq_left hi', dite_eq_left hlast, ite_eq_left hhit]
          rw [hpeq]
          have hsub := ih (rem' - d.endStep) (by omega)
            (true :: prependFalses d.endStep l) (gs[i]'hi').1 (gs[i]'hi').2 hg_lt
          exact hsub.map_preserves (fun lf => addNoEntries_lo _ lf) (fun lf => addNoEntries_hi _ lf)
        · have hpeq : processGap i =
              [addNoEntries ((List.range d.endStep).map fun t => R (prependFalses t l)) ⟨(gs[i]'hi').1, (gs[i]'hi').2, 0, 0⟩] := by
            dsimp only [processGap]
            rw [dite_eq_left hi', dite_eq_left hlast, ite_eq_right hhit]
          rw [hpeq]
          simp only [CoversChain, addNoEntries_lo, addNoEntries_hi]
          exact ⟨rfl, rfl, hg_lt⟩
      · have hisp : i < d.splits.length := by simp only [k, ys, List.length_map] at hlast; omega
        have hsp_lt : (d.splits[i]'hisp).1 < d.endStep := (hbounds _ (List.getElem_mem hisp)).2.2.2
        have hpeq : processGap i =
            (exactTree R (true :: prependFalses (d.splits[i]'hisp).1 l) (gs[i]'hi').1 (gs[i]'hi').2 (rem' - (d.splits[i]'hisp).1)).map
              fun lf => let lf' := addNoEntries ((List.range (d.splits[i]'hisp).1).map fun t => R (prependFalses t l)) lf
                        ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩ := by
          dsimp only [processGap]
          rw [dite_eq_left hi', dite_eq_right hlast]
        rw [hpeq]
        have hsub := ih (rem' - (d.splits[i]'hisp).1) (by omega)
          (true :: prependFalses (d.splits[i]'hisp).1 l) (gs[i]'hi').1 (gs[i]'hi').2 hg_lt
        exact hsub.map_preserves (fun lf => addNoEntries_lo _ lf) (fun lf => addNoEntries_hi _ lf)

/-- Helper: `normRegretFrom` over `m` all-false steps followed by one entry step `true`. -/
lemma normRegretFrom_allFalse_then_entry (R : Rule) (l : List Bool) (u : ℝ) (m rem : ℕ)
    (hno : ∀ t < m, u ≤ R (prependFalses t l))
    (hent : R (prependFalses m l) < u) :
    normRegretFrom R u l (m + 1 + rem) =
      ((List.range m).map fun t => R (prependFalses t l) - u).sum +
        1 + normRegretFrom R u (true :: prependFalses m l) rem := by
  induction m generalizing l with
  | zero =>
    rw [show 0 + 1 + rem = rem + 1 by omega, normRegretFrom, normPeriodCost]
    simp only [prependFalses] at hent ⊢
    rw [if_pos hent]
    simp [hent]
  | succ m ih =>
    have h0 : ¬ (R l < u) := not_lt.2 (by simpa [prependFalses] using hno 0 (Nat.zero_lt_succ m))
    rw [show m + 1 + 1 + rem = (m + 1 + rem) + 1 by omega, normRegretFrom]
    simp only [normPeriodCost, h0, ↓reduceIte, decide_false]
    have ih' := ih (false :: l) (fun t ht => by
      simpa [prependFalses] using hno (t + 1) (Nat.succ_lt_succ ht))
      (by simpa [prependFalses] using hent)
    have hsum : ((List.range (m + 1)).map fun t => R (prependFalses t l) - u).sum =
        (R l - u) + ((List.range m).map fun t => R (prependFalses t (false :: l)) - u).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [prependFalses]; rfl
    rw [hsum, show prependFalses (m + 1) l = prependFalses m (false :: l) by rfl]
    linarith

/-- Helper: `normRegretFrom` over `m` all-false steps reaching the horizon (`rem = 0`). -/
lemma normRegretFrom_allFalse_end (R : Rule) (l : List Bool) (u : ℝ) (m : ℕ)
    (hno : ∀ t < m, u ≤ R (prependFalses t l)) :
    normRegretFrom R u l m =
      ((List.range m).map fun t => R (prependFalses t l) - u).sum := by
  induction m generalizing l with
  | zero => simp [normRegretFrom]
  | succ m ih =>
    have h0 : ¬ (R l < u) := not_lt.2 (by simpa [prependFalses] using hno 0 (Nat.zero_lt_succ m))
    rw [normRegretFrom]
    simp only [normPeriodCost, h0, ↓reduceIte, decide_false]
    have ih' := ih (false :: l) (fun t ht => by
      simpa [prependFalses] using hno (t + 1) (Nat.succ_lt_succ ht))
    have hsum : ((List.range (m + 1)).map fun t => R (prependFalses t l) - u).sum =
        (R l - u) + ((List.range m).map fun t => R (prependFalses t (false :: l)) - u).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [prependFalses]; rfl
    rw [hsum, ih']

/-- Master leaf invariant: every leaf `lf` of `exactTree R l a b rem` comes with an exact list
`rs` of no-entry rates (`rs.length = rem - lf.entries`, all `≥ lf.hi`) reproducing both
`lf.noEntryCost` and `normRegretFrom R u l rem` pointwise on `Ioc lf.lo lf.hi`. -/
theorem exactTree_leaf_spec (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ) (hab : a < b) :
    ∀ lf ∈ exactTree R l a b rem,
      lf.entries ≤ rem ∧
      ∃ rs : List ℝ,
        rs.length = rem - lf.entries ∧
        (∀ r ∈ rs, lf.hi ≤ r) ∧
        lf.noEntryCost = (rs.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum ∧
        (∀ u ∈ Ioc lf.lo lf.hi,
          normRegretFrom R u l rem = (lf.entries : ℝ) + (rs.map fun r => r - u).sum) := by
  induction rem using Nat.strong_induction_on generalizing l a b with
  | _ rem ih =>
    rcases rem with _ | rem'
    · intro lf hlf
      simp [exactTree] at hlf; subst hlf
      exact ⟨le_rfl, [], by simp, by simp, by simp, by simp [normRegretFrom]⟩
    · intro lf hlf
      set d := scanLevel R a l b 0 (rem' + 1)
      set ys := d.splits.map Prod.snd
      set gs := gapList a b ys
      set k := ys.length
      have hlen_gs : gs.length = d.splits.length + 1 := by simp [gs, gapList_length, ys]
      let processGap (i : ℕ) : List Leaf :=
        if hi : i < gs.length then
          let g := gs[i]'hi
          if hlast : i = k then
            let rs := (List.range d.endStep).map fun t => R (prependFalses t l)
            if d.hitBelow = true then
              (exactTree R (true :: prependFalses d.endStep l) g.1 g.2 (rem' - d.endStep)).map
                fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
            else [addNoEntries rs ⟨g.1, g.2, 0, 0⟩]
          else
            let sp := d.splits[i]'(by simp only [k, ys, List.length_map] at hlast; omega)
            let rs := (List.range sp.1).map fun t => R (prependFalses t l)
            (exactTree R (true :: prependFalses sp.1 l) g.1 g.2 (rem' - sp.1)).map
              fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
        else []
      have htree_eq : exactTree R l a b (rem' + 1) = (List.range gs.length).flatMap processGap := by
        simp [exactTree, d, ys, gs, k, processGap]
      rw [htree_eq, List.mem_flatMap] at hlf
      obtain ⟨i, hi_range, hlf_i⟩ := hlf
      have hi : i < gs.length := List.mem_range.1 hi_range
      simp only [processGap, dite_eq_left hi] at hlf_i
      have inv := scanLevel_inv R a l b 0 (rem' + 1) hab
      dsimp only at inv
      obtain ⟨_, hend_le, hhit_iff, hdesc, hbounds, _, hsp_rate, hbelow_rate, _⟩ := inv
      have hys_b : ∀ y ∈ ys, a < y ∧ y < b := by
        intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hbounds p hp).1, (hbounds p hp).2.1⟩
      have hg_lt : (gs[i]'hi).1 < (gs[i]'hi).2 :=
        gapList_pos hdesc hys_b hab _ (List.getElem_mem hi)
      have hall_ge := scanLevel_all_ge_gap_snd R a b l (rem' + 1) hab i hi
      have hend_le' : d.endStep ≤ rem' + 1 := by simpa using hend_le
      by_cases hlast : i = k
      · simp only [dite_eq_left hlast] at hlf_i
        have hnot_sp : ¬ (i < d.splits.length) := by simp only [k, ys, List.length_map] at hlast; omega
        set rs0 := (List.range d.endStep).map fun t => R (prependFalses t l)
        have hrs0_ge : ∀ r ∈ rs0, (gs[i]'hi).2 ≤ r := by
          intro r hr
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
          have ht' : t < d.endStep := List.mem_range.1 ht
          exact hall_ge t (by rw [dite_eq_right hnot_sp]; exact ht')
        by_cases hhit : d.hitBelow = true
        · simp only [ite_eq_left hhit, List.mem_map] at hlf_i
          obtain ⟨c, hc, rfl⟩ := hlf_i
          have hend_lt : d.endStep < rem' + 1 := by simpa using hhit_iff.1 hhit
          have hg_eq : gs[k]'(by omega) = gs[i]'hi := by simp [hlast]
          have hc_b := (exactTree_coversChain R (true :: prependFalses d.endStep l)
            (gs[i]'hi).1 (gs[i]'hi).2 (rem' - d.endStep) hg_lt).bounds c hc
          obtain ⟨hc_ent, rs1, hrs1_len, hrs1_ge, hrs1_cost, hrs1_val⟩ :=
            ih (rem' - d.endStep) (by omega) (true :: prependFalses d.endStep l)
              (gs[i]'hi).1 (gs[i]'hi).2 hg_lt c hc
          refine ⟨by simp [addNoEntries_entries]; omega, rs0 ++ rs1, ?_, ?_, ?_, ?_⟩
          · simp [rs0, addNoEntries_entries, hrs1_len]; omega
          · intro r hr
            simp only [addNoEntries_hi, List.mem_append] at hr ⊢
            rcases hr with hr0 | hr1
            · exact hc_b.2.2.trans (hrs0_ge r hr0)
            · exact hrs1_ge r hr1
          · simp only [addNoEntries_noEntryCost, addNoEntries_lo, addNoEntries_hi,
              Leaf.len, List.map_append, List.sum_append, hrs1_cost]
            ring
          · intro u hu
            simp only [addNoEntries_lo, addNoEntries_hi] at hu
            simp only [addNoEntries_entries, List.map_append, List.sum_append]
            have hno : ∀ t < d.endStep, u ≤ R (prependFalses t l) := fun t ht =>
              (hu.2.trans hc_b.2.2).trans (hall_ge t (by rw [dite_eq_right hnot_sp]; exact ht))
            have hent : R (prependFalses d.endStep l) < u := by
              have h1 : R (prependFalses d.endStep l) ≤ a := by simpa using hbelow_rate hhit
              have h2 : a ≤ (gs[i]'hi).1 :=
                (gapList_subset hdesc hys_b hab _ (List.getElem_mem hi)).1
              linarith [hc_b.2.1, hu.1]
            have hrun := normRegretFrom_allFalse_then_entry R l u d.endStep (rem' - d.endStep) hno hent
            rw [show d.endStep + 1 + (rem' - d.endStep) = rem' + 1 by omega] at hrun
            rw [hrun, hrs1_val u hu]
            simp only [rs0, List.map_map, Function.comp_def]
            push_cast; ring
        · rw [ite_eq_right hhit] at hlf_i
          have hlf_eq : lf = addNoEntries rs0 ⟨(gs[i]'hi).1, (gs[i]'hi).2, 0, 0⟩ := by
            have := List.mem_singleton.1 hlf_i
            simpa [hlast] using this
          subst hlf_eq
          have hend_eq : d.endStep = rem' + 1 := by
            by_contra hne
            have hlt : d.endStep < 0 + (rem' + 1) := by omega
            exact hhit (hhit_iff.2 hlt)
          refine ⟨by simp [addNoEntries_entries], rs0, ?_, ?_, ?_, ?_⟩
          · simp [rs0, addNoEntries_entries, hend_eq]
          · intro r hr; simp only [addNoEntries_hi]; exact hrs0_ge r hr
          · simp [addNoEntries_noEntryCost, addNoEntries_lo, addNoEntries_hi, Leaf.len]
          · intro u hu
            simp only [addNoEntries_lo, addNoEntries_hi] at hu
            simp only [addNoEntries_entries, Nat.cast_zero, zero_add]
            have hno : ∀ t < rem' + 1, u ≤ R (prependFalses t l) := fun t ht =>
              hu.2.trans (hall_ge t (by rw [dite_eq_right hnot_sp, hend_eq]; exact ht))
            rw [normRegretFrom_allFalse_end R l u (rem' + 1) hno]
            simp [rs0, hend_eq, List.map_map, Function.comp_def]
      · simp only [dite_eq_right hlast, List.mem_map] at hlf_i
        obtain ⟨c, hc, rfl⟩ := hlf_i
        have hisp : i < d.splits.length := by simp only [k, ys, List.length_map] at hlast; omega
        set sp := d.splits[i]'hisp
        have hsp_mem : sp ∈ d.splits := List.getElem_mem hisp
        have hsp_lt : sp.1 < d.endStep := (hbounds sp hsp_mem).2.2.2
        have hsp_le : sp.1 ≤ rem' := by omega
        set rs0 := (List.range sp.1).map fun t => R (prependFalses t l)
        have hrs0_ge : ∀ r ∈ rs0, (gs[i]'hi).2 ≤ r := by
          intro r hr
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
          have ht' : t < sp.1 := List.mem_range.1 ht
          exact hall_ge t (by rw [dite_eq_left hisp]; exact ht')
        have hc_b := (exactTree_coversChain R (true :: prependFalses sp.1 l)
          (gs[i]'hi).1 (gs[i]'hi).2 (rem' - sp.1) hg_lt).bounds c hc
        obtain ⟨hc_ent, rs1, hrs1_len, hrs1_ge, hrs1_cost, hrs1_val⟩ :=
          ih (rem' - sp.1) (by omega) (true :: prependFalses sp.1 l)
            (gs[i]'hi).1 (gs[i]'hi).2 hg_lt c hc
        refine ⟨by simp [addNoEntries_entries]; omega, rs0 ++ rs1, ?_, ?_, ?_, ?_⟩
        · simp [rs0, addNoEntries_entries, hrs1_len]; omega
        · intro r hr
          simp only [addNoEntries_hi, List.mem_append] at hr ⊢
          rcases hr with hr0 | hr1
          · exact hc_b.2.2.trans (hrs0_ge r hr0)
          · exact hrs1_ge r hr1
        · simp only [addNoEntries_noEntryCost, addNoEntries_lo, addNoEntries_hi,
            Leaf.len, List.map_append, List.sum_append, hrs1_cost]
          ring
        · intro u hu
          simp only [addNoEntries_lo, addNoEntries_hi] at hu
          simp only [addNoEntries_entries, List.map_append, List.sum_append]
          have hno : ∀ t < sp.1, u ≤ R (prependFalses t l) := fun t ht =>
            (hu.2.trans hc_b.2.2).trans (hall_ge t (by rw [dite_eq_left hisp]; exact ht))
          have hent : R (prependFalses sp.1 l) < u := by
            have h1 : R (prependFalses sp.1 l) = sp.2 := by simpa using hsp_rate sp hsp_mem
            have h2 : (gs[i]'hi).1 = sp.2 := by
              have : ∀ (a' b' : ℝ) (ys' : List ℝ) (j : ℕ) (hj : j < ys'.length),
                  ((gapList a' b' ys')[j]'(by rw [gapList_length]; omega)).1 = ys'[j]'hj := by
                intro a' b' ys'
                induction ys' generalizing b' with
                | nil => intro j hj; exact absurd hj (Nat.not_lt_zero j)
                | cons y ys'' ihy =>
                  intro j hj
                  rcases j with _ | j'
                  · simp [gapList]
                  · simpa [gapList] using ihy y j' (by simp at hj; omega)
              have hlen_ys : i < ys.length := by simp only [ys, List.length_map]; exact hisp
              have h3 := this a b ys i hlen_ys
              simpa [gs, ys, sp] using h3
            linarith [hc_b.2.1, hu.1]
          have hrun := normRegretFrom_allFalse_then_entry R l u sp.1 (rem' - sp.1) hno hent
          rw [show sp.1 + 1 + (rem' - sp.1) = rem' + 1 by omega] at hrun
          rw [hrun, hrs1_val u hu]
          simp only [rs0, List.map_map, Function.comp_def]
          push_cast; ring

/-- Helper: a finite sum of affine terms `r - u` is integrable on `Ioc lo hi`. -/
lemma integrableOn_list_sum_sub (rs : List ℝ) (lo hi : ℝ) :
    IntegrableOn (fun u => (rs.map fun r => r - u).sum) (Ioc lo hi) := by
  induction rs with
  | nil => simp [integrableOn_zero]
  | cons r rs' ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
      (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).add ih

/-- Exact identity between the Lebesgue integral of `normRegretFrom` and the leaf-sum. -/
theorem exactTree_integral_eq (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ) (hab : a < b) :
    ∫ u in Ioc a b, normRegretFrom R u l rem =
      ((exactTree R l a b rem).map leafRegret).sum := by
  have hchain := exactTree_coversChain R l a b rem hab
  have hspec := exactTree_leaf_spec R l a b rem hab
  have hint : ∀ lf ∈ exactTree R l a b rem,
      IntegrableOn (fun u => normRegretFrom R u l rem) (Ioc lf.lo lf.hi) := by
    intro lf hlf
    obtain ⟨_, rs, _, _, _, hval⟩ := hspec lf hlf
    have hcongr : IntegrableOn (fun u => (lf.entries : ℝ) + (rs.map fun r => r - u).sum)
        (Ioc lf.lo lf.hi) :=
      IntegrableOn.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (integrableOn_list_sum_sub rs lf.lo lf.hi)
    exact hcongr.congr_fun (fun u hu => (hval u hu).symm) measurableSet_Ioc
  rw [hchain.setIntegral_eq hint]
  congr 1
  refine List.map_congr_left fun lf hlf => ?_
  have hlo : lf.lo ≤ lf.hi := (hchain.bounds lf hlf).1.le
  obtain ⟨_, rs, _, _, hcost, hval⟩ := hspec lf hlf
  rw [setIntegral_congr_fun measurableSet_Ioc hval]
  have hsum_int : ∀ rs' : List ℝ,
      ∫ u in Ioc lf.lo lf.hi, (rs'.map fun r => r - u).sum =
        (rs'.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum := by
    intro rs'
    induction rs' with
    | nil => simp
    | cons r rs'' ihr =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : IntegrableOn (fun u => r - u) (Ioc lf.lo lf.hi) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
          (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [integral_add h1 (integrableOn_list_sum_sub rs'' lf.lo lf.hi),
        integral_noEntry_Ioc hlo, ihr]; rfl
  have h1 : IntegrableOn (fun _ : ℝ => (lf.entries : ℝ)) (Ioc lf.lo lf.hi) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [integral_add h1 (integrableOn_list_sum_sub rs lf.lo lf.hi),
    setIntegral_const, smul_eq_mul, hsum_int rs]
  have hvol : volume.real (Ioc lf.lo lf.hi) = lf.len := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hlo)]; rfl
  rw [hvol, ← hcost, leafRegret]

/-- Integrability of `normRegret` on `Ioc 0 1` for every deterministic rule `R`. -/
theorem normRegret_integrableOn (R : Rule) (T : ℕ) :
    IntegrableOn (fun u => normRegret R u T) (Ioc (0 : ℝ) 1) := by
  have hchain := exactTree_coversChain R [] 0 1 T (by norm_num)
  have hspec := exactTree_leaf_spec R [] 0 1 T (by norm_num)
  refine hchain.integrableOn fun lf hlf => ?_
  obtain ⟨_, rs, _, _, _, hval⟩ := hspec lf hlf
  have hcongr : IntegrableOn (fun u => (lf.entries : ℝ) + (rs.map fun r => r - u).sum)
      (Ioc lf.lo lf.hi) :=
    IntegrableOn.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_list_sum_sub rs lf.lo lf.hi)
  exact hcongr.congr_fun (fun u hu => (hval u hu).symm) measurableSet_Ioc

/-- Every leaf of `exactTree` has nonnegative `noEntryCost` and satisfies the `Δ^2 / 2` bound. -/
lemma exactTree_leaf_noEntry_ge (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ) (hab : a < b) :
    ∀ lf ∈ exactTree R l a b rem,
      0 ≤ lf.noEntryCost ∧
      ((rem - lf.entries : ℕ) : ℝ) * (lf.len ^ 2 / 2) ≤ lf.noEntryCost := by
  intro lf hlf
  have hlo : 0 < lf.len := sub_pos.2 ((exactTree_coversChain R l a b rem hab).bounds lf hlf).1
  obtain ⟨_, rs, hlen, hge, hcost, _⟩ := exactTree_leaf_spec R l a b rem hab lf hlf
  rw [hcost, ← hlen]
  have hsum : ∀ rs' : List ℝ, (∀ r ∈ rs', lf.hi ≤ r) →
      (rs'.length : ℝ) * (lf.len ^ 2 / 2) ≤
        (rs'.map fun r => lf.len * (r - lf.hi) + lf.len ^ 2 / 2).sum := by
    intro rs' hge'
    induction rs' with
    | nil => simp
    | cons r rs'' ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      have hr : 0 ≤ r - lf.hi := sub_nonneg.2 (hge' r (by simp))
      have ih' := ih (fun x hx => hge' x (by simp [hx]))
      nlinarith
  have h1 := hsum rs hge
  exact ⟨(by positivity : 0 ≤ (rs.length : ℝ) * (lf.len ^ 2 / 2)).trans h1, h1⟩

/-- Every leaf satisfies `lf.len * (lf.entries + (rem - lf.entries) * lf.len / 2) ≤ leafRegret lf`. -/
lemma exactTree_leaf_regret_ge (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ) (hab : a < b) :
    ∀ lf ∈ exactTree R l a b rem,
      lf.len * ((lf.entries : ℝ) + ((rem - lf.entries : ℕ) : ℝ) * lf.len / 2) ≤ leafRegret lf := by
  intro lf hlf
  have h2 := (exactTree_leaf_noEntry_ge R l a b rem hab lf hlf).2
  unfold leafRegret
  linarith

/-- Outer game-tree induction summing `V77WidGaps.level_bound` over all levels of `exactTree`. -/
theorem exactTree_level_sum_bound (R : Rule) (l : List Bool) (a b : ℝ) (rem : ℕ)
    (hab : a < b) (hΔ1 : b - a ≤ 1) :
    ((exactTree R l a b rem).map fun lf => lf.len * (psi lf.len - psi (b - a))).sum ≤
      5 * ((b - a) + ((exactTree R l a b rem).map leafRegret).sum) := by
  induction rem using Nat.strong_induction_on generalizing l a b with
  | _ rem ih =>
    rcases rem with _ | rem'
    · simp only [exactTree, List.map_singleton, List.sum_singleton, Leaf.len, sub_self, mul_zero,
        leafRegret, Nat.cast_zero, add_zero]
      linarith
    · set d := scanLevel R a l b 0 (rem' + 1)
      set ys := d.splits.map Prod.snd
      set gs := gapList a b ys
      set k := ys.length
      have inv := scanLevel_inv R a l b 0 (rem' + 1) hab
      dsimp only at inv
      obtain ⟨_, hend_le, _, hdesc, hbounds, hinc, hsp_rate, _, _⟩ := inv
      have hys_b : ∀ y ∈ ys, a < y ∧ y < b := by
        intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hbounds p hp).1, (hbounds p hp).2.1⟩
      have hlen_gs : gs.length = k + 1 := gapList_length a b ys
      have hlen_sp : d.splits.length = k := by simp [k, ys]
      let ℓ : Fin (k + 1) → ℝ := fun i =>
        let g := gs[i.val]'(by have := i.isLt; rw [hlen_gs]; exact this)
        g.2 - g.1
      have hℓ_pos : ∀ i : Fin (k + 1), 0 < ℓ i := fun i =>
        sub_pos.2 (gapList_pos hdesc hys_b hab _ (List.getElem_mem (by have := i.isLt; rw [hlen_gs]; exact this)))
      have hℓ_sum : ∑ i : Fin (k + 1), ℓ i = b - a := by
        have h1 : (∑ i : Fin (k + 1), ℓ i) = (gs.map fun g => g.2 - g.1).sum := by
          rw [← List.sum_ofFn]; congr 1
          refine List.ext_getElem (by simp [hlen_gs]) fun i hi1 hi2 => by
            simp only [List.getElem_ofFn, List.getElem_map, ℓ]
        rw [h1, gapList_sum_len]
      -- Apply `V77WidGaps.level_bound` to the current level's gaps.
      have hlb := V77WidGaps.level_bound k ℓ hℓ_pos (by linarith)
      have hlb' : ∑ i : Fin (k + 1), ℓ i * (psi (ℓ i) - psi (b - a)) ≤
          5 * ((b - a) + (b - a) * levelJ k ℓ) := by
        have hΔpos : 0 < b - a := sub_pos.2 hab
        have hmul := mul_le_mul_of_nonneg_left hlb hΔpos.le
        change (b - a) * ((1 / (∑ i, ℓ i)) * ∑ i, ℓ i * (psi (ℓ i) - psi (∑ i, ℓ i))) ≤
          (b - a) * (5 * (1 + levelJ k ℓ)) at hmul
        rw [hℓ_sum, ← mul_assoc, mul_one_div_cancel hΔpos.ne', one_mul] at hmul
        linarith
      -- Lower-bound the level's no-entry cost on each gap `i` by the split sum `∑_{1 ≤ j ≤ i}`.
      have hlevel_J_le : ∀ i : Fin (k + 1),
          let stepEnd := if h : i.val < d.splits.length then (d.splits[i.val]'h).1 else d.endStep
          let rs := (List.range stepEnd).map fun t => R (prependFalses t l)
          let g := gs[i.val]'(by omega)
          (∑ j : Fin (k + 1), if 1 ≤ j.val ∧ j.val ≤ i.val then
              ℓ i * ((gs[j.val]'(by omega)).2 - g.2) + ℓ i ^ 2 / 2
            else 0) ≤
          (rs.map fun r => ℓ i * (r - g.2) + ℓ i ^ 2 / 2).sum := by
        intro i stepEnd rs g
        have hhi : i.val < gs.length := by omega
        have hall_ge := scanLevel_all_ge_gap_snd R a b l (rem' + 1) hab i.val hhi
        -- Use injective map `j ↦ d.splits[j - 1].1` from `filter (1 ≤ j ≤ i)` to `Finset.range stepEnd`.
        let S := Finset.univ.filter fun j : Fin (k + 1) => 1 ≤ j.val ∧ j.val ≤ i.val
        let f : Fin (k + 1) → ℕ := fun j =>
          if hj : 1 ≤ j.val ∧ j.val ≤ i.val then
            (d.splits[j.val - 1]'(by omega)).1
          else 0
        have hf_maps : ∀ j ∈ S, f j ∈ Finset.range stepEnd := by
          intro j hj
          have hji : 1 ≤ j.val ∧ j.val ≤ i.val := (Finset.mem_filter.1 hj).2
          simp only [f, hji, ↓reduceDIte, Finset.mem_range]
          by_cases hisp : i.val < d.splits.length
          · simp only [stepEnd, hisp, ↓reduceDIte]
            have hlt_ji : j.val - 1 < i.val := by omega
            have hlt_j : j.val - 1 < (d.splits.map Prod.fst).length := by simp; omega
            have hlt_i : i.val < (d.splits.map Prod.fst).length := by simp [hisp]
            have hlt := List.pairwise_iff_getElem.1 hinc (j.val - 1) i.val hlt_j hlt_i hlt_ji
            simpa using hlt
          · simp only [stepEnd, hisp, ↓reduceDIte]
            have hlt_j : j.val - 1 < d.splits.length := by have := i.isLt; omega
            exact (hbounds _ (List.getElem_mem hlt_j)).2.2.2
        have hf_inj : Set.InjOn f S := by
          intro j1 hj1 j2 hj2 heq
          have h1 : 1 ≤ j1.val ∧ j1.val ≤ i.val := (Finset.mem_filter.1 hj1).2
          have h2 : 1 ≤ j2.val ∧ j2.val ≤ i.val := (Finset.mem_filter.1 hj2).2
          have hlt1 : j1.val - 1 < (d.splits.map Prod.fst).length := by
            have := i.isLt; simp; omega
          have hlt2 : j2.val - 1 < (d.splits.map Prod.fst).length := by
            have := i.isLt; simp; omega
          simp only [f, h1, h2, and_self, ↓reduceDIte] at heq
          rcases lt_trichotomy (j1.val - 1) (j2.val - 1) with hlt | he | hgt
          · have hlt' := List.pairwise_iff_getElem.1 hinc (j1.val - 1) (j2.val - 1) hlt1 hlt2 hlt
            simp only [List.getElem_map] at hlt'
            exact absurd heq (ne_of_lt hlt')
          · exact Fin.ext (by omega)
          · have hlt' := List.pairwise_iff_getElem.1 hinc (j2.val - 1) (j1.val - 1) hlt2 hlt1 hgt
            simp only [List.getElem_map] at hlt'
            exact absurd heq.symm (ne_of_lt hlt')
        rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin (k + 1) => 1 ≤ j.val ∧ j.val ≤ i.val) = S from rfl]
        have hterm_eq : ∀ j ∈ S,
            ℓ i * ((gs[j.val]'(by omega)).2 - g.2) + ℓ i ^ 2 / 2 =
            ℓ i * (R (prependFalses (f j) l) - g.2) + ℓ i ^ 2 / 2 := by
          intro j hj
          have hji : 1 ≤ j.val ∧ j.val ≤ i.val := (Finset.mem_filter.1 hj).2
          have hjlt : j.val - 1 < d.splits.length := by have := j.isLt; omega
          have hrate : R (prependFalses (f j) l) = (d.splits[j.val - 1]'hjlt).2 := by
            simp only [f, hji, ↓reduceDIte]
            simpa using hsp_rate _ (List.getElem_mem hjlt)
          have hgs_j : (gs[j.val]'(by have := j.isLt; omega)).2 = (d.splits[j.val - 1]'hjlt).2 := by
            have hjgs : j.val < gs.length := by have := j.isLt; omega
            have := gapList_get_snd a b ys j.val hjgs
            simp only [show j.val ≠ 0 by omega, ↓reduceDIte] at this
            have hys_j : ys[j.val - 1]'(by simp [ys]; exact hjlt) = (d.splits[j.val - 1]'hjlt).2 := by
              simp [ys]
            exact this.trans hys_j
          rw [hrate, hgs_j]
        rw [Finset.sum_congr rfl hterm_eq]
        have himg := Finset.sum_image (f := fun t => ℓ i * (R (prependFalses t l) - g.2) + ℓ i ^ 2 / 2)
          (s := S) (g := f) hf_inj
        rw [← himg]
        have hsub : S.image f ⊆ Finset.range stepEnd := by
          intro t ht; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht; exact hf_maps j hj
        have hnn : ∀ t ∈ Finset.range stepEnd, t ∉ S.image f →
            0 ≤ ℓ i * (R (prependFalses t l) - g.2) + ℓ i ^ 2 / 2 := by
          intro t ht _
          have hge := hall_ge t (List.mem_range.1 ht)
          have hℓi := hℓ_pos i
          nlinarith
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
        have hlist_eq : (rs.map fun r => ℓ i * (r - g.2) + ℓ i ^ 2 / 2).sum =
            ∑ t ∈ Finset.range stepEnd, (ℓ i * (R (prependFalses t l) - g.2) + ℓ i ^ 2 / 2) := by
          have hgen : ∀ (n : ℕ),
              (((List.range n).map fun t => R (prependFalses t l)).map
                fun r => ℓ i * (r - g.2) + ℓ i ^ 2 / 2).sum =
              ∑ t ∈ Finset.range n, (ℓ i * (R (prependFalses t l) - g.2) + ℓ i ^ 2 / 2) := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, Finset.sum_range_succ, ihn]
          exact hgen stepEnd
        linarith
      -- Rewrite the LHS and RHS of `exactTree` as sums over `i : Fin (k + 1)`.
      let processGap (i : ℕ) : List Leaf :=
        if hi : i < gs.length then
          let g := gs[i]'hi
          if hlast : i = k then
            let rs := (List.range d.endStep).map fun t => R (prependFalses t l)
            if d.hitBelow = true then
              (exactTree R (true :: prependFalses d.endStep l) g.1 g.2 (rem' - d.endStep)).map
                fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
            else [addNoEntries rs ⟨g.1, g.2, 0, 0⟩]
          else
            let sp := d.splits[i]'(by omega)
            let rs := (List.range sp.1).map fun t => R (prependFalses t l)
            (exactTree R (true :: prependFalses sp.1 l) g.1 g.2 (rem' - sp.1)).map
              fun lf => let lf' := addNoEntries rs lf; ⟨lf'.lo, lf'.hi, lf'.entries + 1, lf'.noEntryCost⟩
        else []
      have htree_eq : exactTree R l a b (rem' + 1) = (List.range (k + 1)).flatMap processGap := by
        simp [exactTree, d, ys, gs, k, hlen_gs, processGap]
      -- Per-gap inductive bound.
      have hgap_bound : ∀ i : Fin (k + 1),
          ((processGap i.val).map fun lf => lf.len * (psi lf.len - psi (b - a))).sum ≤
            ℓ i * (psi (ℓ i) - psi (b - a)) +
              5 * (((processGap i.val).map leafRegret).sum -
                (((List.range (if h : i.val < d.splits.length then (d.splits[i.val]'h).1 else d.endStep)).map
                  fun t => R (prependFalses t l)).map
                  fun r => ℓ i * (r - (gs[i.val]'(by omega)).2) + ℓ i ^ 2 / 2).sum) := by
        intro i
        have hi : i.val < gs.length := by omega
        set g := gs[i.val]'hi
        have hlen_g : g.2 - g.1 = ℓ i := rfl
        have hg_lt : g.1 < g.2 := gapList_pos hdesc hys_b hab _ (List.getElem_mem hi)
        have hℓi_le : ℓ i ≤ 1 := by
          have := gapList_subset hdesc hys_b hab _ (List.getElem_mem hi)
          linarith
        -- Helper for splitting `psi lf.len - psi (b - a)`.
        have hsplit_psi : ∀ (lfs : List Leaf), CoversChain g.1 g.2 lfs →
            (lfs.map fun lf => lf.len * (psi lf.len - psi (b - a))).sum =
              (lfs.map fun lf => lf.len * (psi lf.len - psi (ℓ i))).sum +
                ℓ i * (psi (ℓ i) - psi (b - a)) := by
          intro lfs hch
          have h1 : ∀ l' : List Leaf,
              (l'.map fun lf => lf.len * (psi lf.len - psi (b - a))).sum =
                (l'.map fun lf => lf.len * (psi lf.len - psi (ℓ i))).sum +
                  (l'.map Leaf.len).sum * (psi (ℓ i) - psi (b - a)) := by
            intro l'
            induction l' with
            | nil => simp
            | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; linarith
          rw [h1 lfs, hch.sum_len, hlen_g]
        by_cases hlast : i.val = k
        · have hnot_sp : ¬ (i.val < d.splits.length) := by omega
          simp only [processGap, hi, hlast, ↓reduceDIte, hnot_sp]
          set rs := (List.range d.endStep).map fun t => R (prependFalses t l)
          by_cases hhit : d.hitBelow = true
          · have hk_lt : k < gs.length := by omega
            have hnot_k : ¬ (k < d.splits.length) := by omega
            simp only [dite_eq_left hk_lt, if_pos hhit, dite_eq_right hnot_k]
            set child := exactTree R (true :: prependFalses d.endStep l) gs[k].1 gs[k].2 (rem' - d.endStep)
            have hch := exactTree_coversChain R (true :: prependFalses d.endStep l) gs[k].1 gs[k].2
              (rem' - d.endStep) (by simpa [g, hlast] using hg_lt)
            have hih := ih (rem' - d.endStep) (by omega) (true :: prependFalses d.endStep l)
              gs[k].1 gs[k].2 (by simpa [g, hlast] using hg_lt) (by
                have hℓi_def : gs[k].2 - gs[k].1 = ℓ i := by simp [ℓ, hlast]
                linarith [hℓi_le, hℓi_def])
            have hreg := sum_leafRegret_addNoEntries_succ rs child hch
            have hℓi_def : gs[k].2 - gs[k].1 = ℓ i := by simp [ℓ, hlast]
            have hg_eq : g.2 = gs[k].2 := by simp [g, hlast]
            have h1 := hsplit_psi child (by simpa [g, hlast] using hch)
            rw [hℓi_def] at hreg hih
            have hlhs_eq :
                (List.map (fun lf => lf.len * (psi lf.len - psi (b - a)))
                  (List.map (fun lf =>
                    let lf' := addNoEntries rs lf
                    ({ lo := lf'.lo, hi := lf'.hi, entries := lf'.entries + 1, noEntryCost := lf'.noEntryCost } : Leaf))
                  child)).sum =
                (List.map (fun lf => lf.len * (psi lf.len - psi (b - a))) child).sum := by
              simp only [List.map_map, Function.comp_def, Leaf.len,
                addNoEntries_lo, addNoEntries_hi]
            have hrs_eq : (List.map (fun r => ℓ i * (r - gs[k].2) + ℓ i ^ 2 / 2) rs).sum =
                (List.map (fun r => ℓ i * (r - g.2) + ℓ i ^ 2 / 2)
                  (List.map (fun t => R (prependFalses t l)) (List.range d.endStep))).sum := by
              rw [hg_eq]
            have hreg' : (List.map leafRegret
                  (List.map (fun lf =>
                    let lf' := addNoEntries rs lf
                    ({ lo := lf'.lo, hi := lf'.hi, entries := lf'.entries + 1, noEntryCost := lf'.noEntryCost } : Leaf))
                  child)).sum =
                ℓ i + (List.map (fun r => ℓ i * (r - g.2) + ℓ i ^ 2 / 2)
                  (List.map (fun t => R (prependFalses t l)) (List.range d.endStep))).sum +
                (List.map leafRegret child).sum := by
              rw [← hrs_eq]; exact hreg
            linarith [hlhs_eq, h1, hih, hreg']
          · have hfalse_eq : d.hitBelow ≠ true := hhit
            have hk_lt : k < gs.length := by omega
            have hnot_k : ¬ (k < d.splits.length) := by omega
            simp only [dite_eq_left hk_lt, ite_eq_right hfalse_eq, dite_eq_right hnot_k,
              List.map_singleton, List.sum_singleton, Leaf.len,
              addNoEntries_lo, addNoEntries_hi, leafRegret,
              addNoEntries_entries, addNoEntries_noEntryCost, Nat.cast_zero, mul_zero, zero_add]
            have hℓi_def : gs[k].2 - gs[k].1 = ℓ i := by simp [ℓ, hlast]
            have hg_eq : g.2 = gs[k].2 := by simp [g, hlast]
            rw [hℓi_def, hg_eq]; linarith
        · have hisp : i.val < d.splits.length := by omega
          simp only [processGap, hi, hlast, ↓reduceDIte, hisp]
          set sp := d.splits[i.val]'hisp
          set rs := (List.range sp.1).map fun t => R (prependFalses t l)
          set child := exactTree R (true :: prependFalses sp.1 l) g.1 g.2 (rem' - sp.1)
          have hch := exactTree_coversChain R (true :: prependFalses sp.1 l) g.1 g.2
            (rem' - sp.1) hg_lt
          have hih := ih (rem' - sp.1) (by omega) (true :: prependFalses sp.1 l)
            g.1 g.2 hg_lt hℓi_le
          have hreg := sum_leafRegret_addNoEntries_succ rs child hch
          have hlhs_eq :
              ((child.map fun lf =>
                  let lf' := addNoEntries rs lf
                  ({ lo := lf'.lo, hi := lf'.hi, entries := lf'.entries + 1, noEntryCost := lf'.noEntryCost } : Leaf)).map
                fun lf => lf.len * (psi lf.len - psi (b - a))).sum =
              (child.map fun lf => lf.len * (psi lf.len - psi (b - a))).sum := by
            simp only [List.map_map, Function.comp_def, Leaf.len,
              addNoEntries_lo, addNoEntries_hi]
          have h1 := hsplit_psi child hch
          linarith
      -- Sum `hgap_bound` over `i : Fin (k + 1)` and combine with `hlb'` and `hlevel_J_le`.
      have hflat_sum : ∀ (f : Leaf → ℝ),
          (((List.range (k + 1)).flatMap processGap).map f).sum =
            ∑ i : Fin (k + 1), ((processGap i.val).map f).sum := by
        intro f
        have hfl : ∀ (xs : List ℕ), ((xs.flatMap processGap).map f).sum =
            (xs.map fun i => ((processGap i).map f).sum).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons x xs' ihx => simp [List.flatMap_cons, List.map_append, List.sum_append, ihx]
        rw [hfl, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [htree_eq, hflat_sum, hflat_sum]
      have hsum_gaps := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgap_bound i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_gaps
      have hJ_sum : (b - a) * levelJ k ℓ ≤
          ∑ i : Fin (k + 1),
            (((List.range (if h : i.val < d.splits.length then (d.splits[i.val]'h).1 else d.endStep)).map
              fun t => R (prependFalses t l)).map
              fun r => ℓ i * (r - (gs[i.val]'(by omega)).2) + ℓ i ^ 2 / 2).sum := by
        rw [mul_levelJ_eq_of_lt hab ys]
        exact Finset.sum_le_sum fun i _ => hlevel_J_le i
      linarith

/-! ## Part 4: `Δ_T ≥ T^{-1/2}` case split, deterministic & randomized lower bounds -/

/-- `1 / 10 * (log₂ (log₂ T) - 1) - 1 ≤ √T / 8` for all `T ≥ 2`. -/
lemma target_le_sqrt_div_8 {T : ℕ} (hT : 2 ≤ T) :
    1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1 ≤ √(T : ℝ) / 8 := by
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hlogT_pos : 0 < Real.logb 2 (T : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hT2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this; linarith
  -- `log₂ T ≤ 3 * √T` for all `T ≥ 2`.
  have hlogT_le : Real.logb 2 (T : ℝ) ≤ 3 * √(T : ℝ) := by
    have hlog_sqrt : Real.log (T : ℝ) ≤ 2 * (√(T : ℝ) - 1) := by
      have hTsq : (T : ℝ) = √(T : ℝ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      calc Real.log (T : ℝ) = Real.log (√(T : ℝ) ^ 2) := by rw [← hTsq]
        _ = 2 * Real.log (√(T : ℝ)) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 2 * (√(T : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith
  -- `log (log₂ T) ≤ log 3 + log √T ≤ 2 + (√T / 4 - 1 + log 4)` using `log u ≤ u - 1` on `u = √T / 4`.
  have hlog_u : Real.log (√(T : ℝ) / 4) ≤ √(T : ℝ) / 4 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_ll : Real.log (Real.logb 2 (T : ℝ)) ≤ √(T : ℝ) / 4 + 2 := by
    have h1 : Real.log (Real.logb 2 (T : ℝ)) ≤ Real.log (3 * √(T : ℝ)) :=
      Real.log_le_log hlogT_pos hlogT_le
    have h2 : Real.log (3 * √(T : ℝ)) = Real.log 12 + Real.log (√(T : ℝ) / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h3 : Real.log 12 ≤ 3 := by
      have : (12 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
        rw [← Real.exp_nat_mul] at this
        have h12 : (12 : ℝ) ≤ (2.5 : ℝ) ^ 3 := by norm_num
        have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (12 : ℝ) ≤ (2.5 : ℝ) ^ 3 := h12
          _ ≤ Real.exp 1 ^ 3 := by gcongr
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).2 this
    linarith
  have hlogb_ll : Real.logb 2 (Real.logb 2 (T : ℝ)) ≤ √(T : ℝ) / 2 + 4 := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]; nlinarith
  linarith

/-- Lower bound on `psi (T^{-1/2})` for all `T ≥ 2`. -/
lemma psi_inv_sqrt_ge {T : ℕ} (hT : 2 ≤ T) :
    Real.logb 2 (Real.logb 2 (T : ℝ)) - 1 ≤ psi ((√(T : ℝ))⁻¹) := by
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hlogT_ge1 : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hT2
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
  unfold psi
  rw [div_inv_eq_mul]
  have hinner : (1 / 2 : ℝ) * Real.logb 2 (T : ℝ) ≤ Real.logb 2 (2 * √(T : ℝ)) := by
    have hsqrt_log : Real.logb 2 (√(T : ℝ)) = Real.logb 2 (T : ℝ) / 2 := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]; ring
    rw [Real.logb_mul (by norm_num) hsqrt_pos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), hsqrt_log]
    linarith
  have hlog_step := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hinner
  rw [Real.logb_mul (by norm_num) (by linarith : Real.logb 2 (T : ℝ) ≠ 0),
    show Real.logb 2 (1 / 2 : ℝ) = -1 by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]] at hlog_step
  linarith

/-- **thm:wid_search (iii)** (average bound for deterministic rules on `(0, 1]`):
for every deterministic rule `R` and every `T ≥ 2`,
`1 / 10 * (log₂ (log₂ T) - 1) - 1 ≤ ∫ u in Ioc 0 1, normRegret R u T`. -/
theorem search_lower_det_avg (R : Rule) {T : ℕ} (hT : 2 ≤ T) :
    1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1 ≤
      ∫ u in Ioc (0 : ℝ) 1, normRegret R u T := by
  have hint_eq : ∫ u in Ioc (0 : ℝ) 1, normRegret R u T =
      ((exactTree R [] 0 1 T).map leafRegret).sum :=
    exactTree_integral_eq R [] 0 1 T (by norm_num)
  rw [hint_eq]
  set lfs := exactTree R [] 0 1 T
  have hchain := exactTree_coversChain R [] 0 1 T (by norm_num)
  have hpsi_sum := exactTree_level_sum_bound R [] 0 1 T (by norm_num) (by norm_num)
  simp only [sub_zero, psi_one] at hpsi_sum
  have hlen_sum : (lfs.map Leaf.len).sum = 1 := by simpa using hchain.sum_len
  -- Split leaves into `Bad` (`Δ ≥ T^{-1/2}`) and `Good` (`Δ < T^{-1/2}`).
  set thr : ℝ := (√(T : ℝ))⁻¹
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hthr_pos : 0 < thr := by positivity
  have hthr_le1 : thr ≤ 1 := by
    dsimp [thr]; rw [inv_le_one₀ hsqrt_pos]
    have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
    calc (1 : ℝ) = √1 := by simp
      _ ≤ √(T : ℝ) := Real.sqrt_le_sqrt h1
  let bad := lfs.filter fun lf => thr ≤ lf.len
  let good := lfs.filter fun lf => ¬ (thr ≤ lf.len)
  set p := (bad.map Leaf.len).sum
  set avgReg := (lfs.map leafRegret).sum
  have hreg_nn : ∀ lf ∈ lfs, 0 ≤ leafRegret lf := fun lf hlf => by
    have hlen : 0 < lf.len := sub_pos.2 (hchain.bounds lf hlf).1
    have hne : 0 ≤ lf.noEntryCost := (exactTree_leaf_noEntry_ge R [] 0 1 T (by norm_num) lf hlf).1
    unfold leafRegret; positivity
  have havg_nn : 0 ≤ avgReg :=
    List.sum_nonneg fun x hx => by
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hx; exact hreg_nn lf hlf
  have hsum_split : ∀ (f : Leaf → ℝ),
      (lfs.map f).sum = (bad.map f).sum + (good.map f).sum := by
    intro f
    have : ∀ l' : List Leaf,
        (l'.map f).sum =
          ((l'.filter fun lf => decide (thr ≤ lf.len)).map f).sum +
            ((l'.filter fun lf => decide (¬ thr ≤ lf.len)).map f).sum := by
      intro l'
      induction l' with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : thr ≤ x.len
        · simp [List.filter_cons, hx, ih]; ring
        · simp [List.filter_cons, hx, not_le.1 hx, ih]; ring
    exact this lfs
  by_cases hp : (1 / 2 : ℝ) < p
  · -- Case 1: `p = P(Δ_T ≥ T^{-1/2}) > 1/2`.
    have hbad_ge : ∀ lf ∈ bad, lf.len * (√(T : ℝ) / 4) ≤ leafRegret lf := by
      intro lf hlf
      have hmem : lf ∈ lfs := (List.mem_filter.1 hlf).1
      have hΔ : thr ≤ lf.len := by simpa using (List.mem_filter.1 hlf).2
      have hlen_pos : 0 < lf.len := sub_pos.2 (hchain.bounds lf hmem).1
      have hent_le : lf.entries ≤ T := (exactTree_leaf_spec R [] 0 1 T (by norm_num) lf hmem).1
      have hbase := exactTree_leaf_regret_ge R [] 0 1 T (by norm_num) lf hmem
      have hbr : √(T : ℝ) / 4 ≤ (lf.entries : ℝ) + ((T - lf.entries : ℕ) : ℝ) * lf.len / 2 := by
        have hT_cast : ((T - lf.entries : ℕ) : ℝ) = (T : ℝ) - (lf.entries : ℝ) :=
          Nat.cast_sub hent_le
        rw [hT_cast]
        by_cases hn : (T : ℝ) / 2 ≤ (lf.entries : ℝ)
        · have h1 : √(T : ℝ) ≤ (T : ℝ) := by
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
            nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T)]
          have h2 : 0 ≤ ((T : ℝ) - (lf.entries : ℝ)) * lf.len / 2 := by
            have : (lf.entries : ℝ) ≤ (T : ℝ) := by exact_mod_cast hent_le
            nlinarith
          linarith
        · push Not at hn
          have hmul : (T : ℝ) * thr = √(T : ℝ) := by
            dsimp [thr]
            have hTsq : (T : ℝ) = √(T : ℝ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            calc (T : ℝ) * (√(T : ℝ))⁻¹ = √(T : ℝ) ^ 2 * (√(T : ℝ))⁻¹ := by rw [← hTsq]
              _ = √(T : ℝ) := by field_simp
          nlinarith
      exact (mul_le_mul_of_nonneg_left hbr hlen_pos.le).trans hbase
    have hbad_sum : p * (√(T : ℝ) / 4) ≤ (bad.map leafRegret).sum := by
      have : ∀ l' : List Leaf, (∀ lf ∈ l', lf ∈ bad) →
          (l'.map Leaf.len).sum * (√(T : ℝ) / 4) ≤ (l'.map leafRegret).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hbad_ge x (hl' x (by simp))
          have h2 := ih (fun y hy => hl' y (by simp [hy]))
          linarith
      exact this bad (fun _ h => h)
    have hgood_nn : 0 ≤ (good.map leafRegret).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hx
        exact hreg_nn lf (List.mem_filter.1 hlf).1
    have havg_ge : √(T : ℝ) / 8 ≤ avgReg := by
      have := hsum_split leafRegret
      nlinarith
    exact (target_le_sqrt_div_8 hT).trans havg_ge
  · -- Case 2: `p ≤ 1/2`, so `P(Δ_T < T^{-1/2}) = 1 - p ≥ 1/2`.
    push Not at hp
    by_cases hneg : Real.logb 2 (Real.logb 2 (T : ℝ)) - 1 ≤ 0
    · linarith
    push Not at hneg
    have hgood_sum_len : (good.map Leaf.len).sum = 1 - p := by
      have := hsum_split Leaf.len; linarith
    have hgood_psi : (1 - p) * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) ≤
        (good.map fun lf => lf.len * psi lf.len).sum := by
      rw [← hgood_sum_len]
      have : ∀ l' : List Leaf, (∀ lf ∈ l', lf ∈ good) →
          (l'.map Leaf.len).sum * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) ≤
            (l'.map fun lf => lf.len * psi lf.len).sum := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hx_good := hl' x (by simp)
          have hmem : x ∈ lfs := (List.mem_filter.1 hx_good).1
          have hlt : x.len < thr := not_le.1 (by simpa using (List.mem_filter.1 hx_good).2)
          have hx_pos : 0 < x.len := sub_pos.2 (hchain.bounds x hmem).1
          have hpsi_x : Real.logb 2 (Real.logb 2 (T : ℝ)) - 1 ≤ psi x.len :=
            (psi_inv_sqrt_ge hT).trans (psi_antitone hx_pos hlt.le hthr_le1)
          have h1 := mul_le_mul_of_nonneg_left hpsi_x hx_pos.le
          have h2 := ih (fun y hy => hl' y (by simp [hy]))
          linarith
      exact this good (fun _ h => h)
    have hbad_psi_nn : 0 ≤ (bad.map fun lf => lf.len * psi lf.len).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hx
        have hmem := (List.mem_filter.1 hlf).1
        have hb := hchain.bounds lf hmem
        have hlen_pos : 0 < lf.len := sub_pos.2 hb.1
        have hlen_le1 : lf.len ≤ 1 := by unfold Leaf.len; linarith
        exact mul_nonneg hlen_pos.le (psi_nonneg hlen_pos hlen_le1)
    have hpsi_total : (1 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) ≤
        (lfs.map fun lf => lf.len * psi lf.len).sum := by
      have := hsum_split (fun lf => lf.len * psi lf.len)
      nlinarith
    linarith

/-- **thm:wid_search (iii)** (deterministic worst-case lower bound):
for every deterministic rule `R`, every `α, h, V₀ > 0`, and every `T ≥ 2`, there exists
`V ∈ (V₀, V₀ + h / (α * V₀)]` with `regret R α h V T ≥ h * (1/10 * (log₂ log₂ T - 1) - 1)`. -/
theorem search_lower_det (R : Rule) {α h V₀ : ℝ} (hα : 0 < α) (hh : 0 < h) (hV₀ : 0 < V₀)
    {T : ℕ} (hT : 2 ≤ T) :
    let δ := h / (α * V₀)
    ∃ V ∈ Ioc V₀ (V₀ + δ),
      h * (1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1) ≤ regret R α h V T := by
  intro δ
  have hδ : 0 < δ := by positivity
  set c : ℝ := 1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1
  by_contra hall
  push Not at hall
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1, normRegret (normRule V₀ δ R) u T < c := by
    intro u hu
    have hV : V₀ + δ * u ∈ Ioc V₀ (V₀ + δ) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have h1 := hall (V₀ + δ * u) hV
    have h2 := regret_ge_normRegret hα hh hV₀ hu.1 R T
    nlinarith
  have hint := normRegret_integrableOn (normRule V₀ δ R) T
  have hconst_int : IntegrableOn (fun _ : ℝ => c) (Ioc (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hpos_diff : 0 < ∫ u in Ioc (0 : ℝ) 1, (c - normRegret (normRule V₀ δ R) u T) := by
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_ (hconst_int.sub hint) |>.2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (sub_pos.2 (hpt u hu)).le
    · have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support (fun u => c - normRegret (normRule V₀ δ R) u T) :=
        fun u hu => (sub_pos.2 (hpt u hu)).ne'
      have hvol : (0 : ℝ≥0∞) < volume (Ioc (0 : ℝ) 1) := by simp
      exact hvol.trans_le (measure_mono (Set.subset_inter hsub Subset.rfl))
  rw [integral_sub hconst_int hint, setIntegral_const, smul_eq_mul] at hpos_diff
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by simp [Measure.real]
  rw [hvol, one_mul] at hpos_diff
  have havg := search_lower_det_avg (normRule V₀ δ R) hT
  change c ≤ ∫ u in Ioc (0 : ℝ) 1, normRegret (normRule V₀ δ R) u T at havg
  linarith

/-- **thm:wid_search (iii)** (randomized rule, Yao/Fubini via `lintegral_lintegral_swap`):
for any probability space `(Ω, P)` and any randomized rule `R : Ω → Rule` whose rescaled regret is
jointly `AEMeasurable`, there exists `V ∈ (V₀, V₀ + h / (α * V₀)]` whose expected regret
(in `ℝ≥0∞`, allowing infinite expectation) is at least `h * (1/10 * (log₂ log₂ T - 1) - 1)`. -/
theorem search_lower_random {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → Rule) {α h V₀ : ℝ} (hα : 0 < α) (hh : 0 < h) (hV₀ : 0 < V₀) {T : ℕ} (hT : 2 ≤ T)
    (hmeas : AEMeasurable
      (fun p : Ω × ℝ => ENNReal.ofReal (regret (R p.1) α h (V₀ + h / (α * V₀) * p.2) T))
      (P.prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    let δ := h / (α * V₀)
    ∃ V ∈ Ioc V₀ (V₀ + δ),
      ENNReal.ofReal (h * (1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1)) ≤
        ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h V T) ∂P := by
  intro δ
  have hδ : 0 < δ := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set c : ℝ := h * (1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1)
  have hω_lb : ∀ ω : Ω,
      ENNReal.ofReal c ≤ ∫⁻ u, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂μ := by
    intro ω
    have havg := search_lower_det_avg (normRule V₀ δ (R ω)) hT
    have hmul : c ≤ ∫ u in Ioc (0 : ℝ) 1, h * normRegret (normRule V₀ δ (R ω)) u T := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left havg hh.le
    have h1 : ENNReal.ofReal c ≤
        ∫⁻ u, ENNReal.ofReal (h * normRegret (normRule V₀ δ (R ω)) u T) ∂μ := by
      calc ENNReal.ofReal c
          ≤ ENNReal.ofReal (∫ u in Ioc (0 : ℝ) 1, h * normRegret (normRule V₀ δ (R ω)) u T) :=
            ENNReal.ofReal_le_ofReal hmul
        _ = ∫⁻ u, ENNReal.ofReal (h * normRegret (normRule V₀ δ (R ω)) u T) ∂μ := by
            refine ofReal_integral_eq_lintegral_ofReal
              ((normRegret_integrableOn (normRule V₀ δ (R ω)) T).const_mul h) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
            exact mul_nonneg hh.le (normRegret_nonneg _ _ _)
    refine h1.trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ENNReal.ofReal_le_ofReal (regret_ge_normRegret hα hh hV₀ hu.1 (R ω) T)
  have hswap : ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂P ∂μ =
      ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂μ ∂P :=
    (lintegral_lintegral_swap hmeas).symm
  have htotal : ENNReal.ofReal c ≤
      ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂P ∂μ := by
    rw [hswap]
    calc ENNReal.ofReal c
        = ∫⁻ _ω, ENNReal.ofReal c ∂P := by simp
      _ ≤ ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂μ ∂P :=
          lintegral_mono hω_lb
  by_contra hall
  push Not at hall
  have hle_ae : ∀ᵐ u ∂μ,
      ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂P < ENNReal.ofReal c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hall (V₀ + δ * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hmeas_g : AEMeasurable
      (fun u => ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂P) μ :=
    hmeas.lintegral_prod_left'
  set g : ℝ → ℝ≥0∞ := fun u => ∫⁻ ω, ENNReal.ofReal (regret (R ω) α h (V₀ + δ * u) T) ∂P
  have hsub_pos : 0 < ∫⁻ u, (ENNReal.ofReal c - g u) ∂μ := by
    have hae_sub : AEMeasurable (fun u => ENNReal.ofReal c - g u) μ :=
      AEMeasurable.sub aemeasurable_const hmeas_g
    rw [lintegral_congr_ae hae_sub.ae_eq_mk, lintegral_pos_iff_support hae_sub.measurable_mk]
    have hsup : ∀ᵐ u ∂μ, u ∈ Function.support (hae_sub.mk _) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_sub.ae_eq_mk] with u hu heq
      rw [Function.mem_support, ← heq]
      exact (tsub_pos_of_lt (hall (V₀ + δ * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)).ne'
    have hcompl : μ (Function.support (hae_sub.mk _))ᶜ = 0 := by rwa [ae_iff] at hsup
    have htot_μ : μ univ = 1 := by simp [μ]
    have hmeas_sup : μ (Function.support (hae_sub.mk _)) = 1 := by
      have := measure_add_measure_compl (μ := μ) (measurableSet_support hae_sub.measurable_mk)
      rw [hcompl, add_zero, htot_μ] at this
      exact this
    rw [hmeas_sup]; norm_num
  have hadd : ∫⁻ u, (ENNReal.ofReal c - g u) ∂μ + ∫⁻ u, g u ∂μ = ENNReal.ofReal c := by
    rw [← lintegral_add_right' _ hmeas_g]
    have hcongr : (fun u => ENNReal.ofReal c - g u + g u) =ᵐ[μ] fun _ => ENNReal.ofReal c :=
      hle_ae.mono fun u hu => tsub_add_cancel_of_le hu.le
    rw [lintegral_congr_ae hcongr]; simp [μ]
  have htot_eq : ENNReal.ofReal c = ∫⁻ u, g u ∂μ :=
    le_antisymm htotal (by
      calc ∫⁻ u, g u ∂μ ≤ ∫⁻ _u, ENNReal.ofReal c ∂μ := lintegral_mono_ae (hle_ae.mono fun _ h => h.le)
        _ = ENNReal.ofReal c := by simp [μ])
  have hfin : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [htot_eq] at hadd
  have hzero : ∫⁻ u, (ENNReal.ofReal c - g u) ∂μ = 0 := by
    have : ENNReal.ofReal c + ∫⁻ u, (ENNReal.ofReal c - g u) ∂μ = ENNReal.ofReal c + 0 := by
      rw [add_zero, add_comm, htot_eq]; exact hadd
    exact (ENNReal.add_right_inj hfin).1 this
  exact hsub_pos.ne' hzero

/-- Bochner-integral corollary of `search_lower_random` when expected regret is finite. -/
theorem search_lower_random_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Ω → Rule) {α h V₀ : ℝ} (hα : 0 < α) (hh : 0 < h) (hV₀ : 0 < V₀)
    {T : ℕ} (hT : 2 ≤ T)
    (hmeas : AEMeasurable
      (fun p : Ω × ℝ => ENNReal.ofReal (regret (R p.1) α h (V₀ + h / (α * V₀) * p.2) T))
      (P.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint : ∀ V ∈ Ioc V₀ (V₀ + h / (α * V₀)),
      Integrable (fun ω => regret (R ω) α h V T) P) :
    let δ := h / (α * V₀)
    ∃ V ∈ Ioc V₀ (V₀ + δ),
      h * (1 / 10 * (Real.logb 2 (Real.logb 2 (T : ℝ)) - 1) - 1) ≤
        ∫ ω, regret (R ω) α h V T ∂P := by
  intro δ
  obtain ⟨V, hV, hlb⟩ := search_lower_random P R hα hh hV₀ hT hmeas
  refine ⟨V, hV, ?_⟩
  have hnn : ∀ ω, 0 ≤ regret (R ω) α h V T := fun ω =>
    Finset.sum_nonneg fun _ _ => periodCost_nonneg hα hh (hV₀.trans hV.1)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint V hV) (ae_of_all P hnn)] at hlb
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)).1 hlb

end V77WidSearchFull

#print axioms V77WidSearchFull.regret_ge_normRegret
#print axioms V77WidSearchFull.exactTree_coversChain
#print axioms V77WidSearchFull.exactTree_integral_eq
#print axioms V77WidSearchFull.exactTree_level_sum_bound
#print axioms V77WidSearchFull.search_lower_det_avg
#print axioms V77WidSearchFull.search_lower_det
#print axioms V77WidSearchFull.search_lower_random
#print axioms V77WidSearchFull.search_lower_random_integral

