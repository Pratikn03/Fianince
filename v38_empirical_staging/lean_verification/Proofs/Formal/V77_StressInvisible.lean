import Mathlib

/-!
# Main Proposition `prop:stress_invisible` (No information without stress), both halves

Economy (Main eq. `eq:baseline`) with per-period order caps. Group `i` has weight `w i`, memory rate `r i` and cap
`cap i`; its uncapped flow at date `t` is `w i * Σ_{j ≥ 0} (r i)^j x_{t-1-j}` and its submitted flow is that number
clipped to `[-cap i, cap i]`. Prices solve `x_t = a x_{t-1} + κ Σ_i q_{i,t} + u_t`, where `u_t` is news plus any
probe. The record starts at date `0` after an arbitrary public past `z j = x_{-1-j}` (rest is `z = 0`).

* `calm_invisible`: two capped populations with the same uncapped kernel have the same prices through date `T` if no
  cap binds in either through `T`, whatever their caps.
* `visible_only_after_binding`: if prices of two populations with the same kernel differ at `t`, a cap has bound in
  one of them at some date `≤ t`. This is "observable only after", for all populations, caps, pasts and shocks.
* `calm_law`: the same for laws: on the event that no cap binds through `T`, the two price records have the same law.
* `gap_at_first_binding`: the price gap at the first date of divergence is `κ` times the gap in clipped flow.
* `stress_reveals_caps`: the converse. Two populations with positive weights and caps give the same prices for every
  shock-and-probe path if and only if they put the same total weight on every pair (memory rate, cap/weight). So the
  caps do become observable, exactly up to merging groups that have equal rates and equal cap-to-weight ratios.
* `stress_reveals_caps_law`: the same for laws. With i.i.d. Gaussian news of any positive variance, the law of the
  first three prices from rest already determines those weights.
-/

namespace V77Stress

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Clip `y` to `[-c, c]`. -/
noncomputable def clip (c y : ℝ) : ℝ := max (-c) (min c y)

lemma clip_of_abs_le {c y : ℝ} (h : |y| ≤ c) : clip c y = y := by
  have := abs_le.1 h
  unfold clip; rw [min_eq_right this.2, max_eq_right this.1]

/-- The public past at date `t`: lag `j` is `x_{t-1-j}`, read from the record `x` or from the initial past `z`. -/
def past (z x : ℕ → ℝ) (t j : ℕ) : ℝ := if j < t then x (t - 1 - j) else z (j - t)

lemma past_congr {z x x' : ℕ → ℝ} {t : ℕ} (h : ∀ s < t, x s = x' s) : past z x t = past z x' t := by
  funext j; unfold past; split_ifs with hj
  · exact h _ (by omega)
  · rfl

/-- The memory state `Σ_{j ≥ 0} r^j x_{t-1-j}` of a group with rate `r`. -/
noncomputable def mem (r : ℝ) (z x : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, r ^ j * past z x t j

lemma mem_congr {r : ℝ} {z x x' : ℕ → ℝ} {t : ℕ} (h : ∀ s < t, x s = x' s) : mem r z x t = mem r z x' t := by
  unfold mem; rw [past_congr h]

lemma summable_past {r : ℝ} {z : ℕ → ℝ} (hz : Summable fun j => r ^ j * z j) (x : ℕ → ℝ) (t : ℕ) :
    Summable fun j => r ^ j * past z x t j := by
  rw [← summable_nat_add_iff t]
  have : (fun j => r ^ (j + t) * past z x t (j + t)) = fun j => r ^ t * (r ^ j * z j) := by
    funext j; simp [past, pow_add]; ring
  rw [this]; exact hz.mul_left _

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The uncapped feedback kernel `k_m = Σ_i w_i r_i^m`. -/
def kernel (w r : ι → ℝ) (m : ℕ) : ℝ := ∑ i, w i * r i ^ m

/-- Total submitted (clipped) flow at date `t`. -/
noncomputable def flow (w r cap : ι → ℝ) (z x : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i, clip (cap i) (w i * mem (r i) z x t)

/-- `x` is the pricing-error path of the capped economy under shocks-plus-probes `u` and past `z`. -/
def IsPath (a κ : ℝ) (w r cap : ι → ℝ) (z u x : ℕ → ℝ) : Prop :=
  ∀ t, x t = a * past z x t 0 + κ * flow w r cap z x t + u t

/-- Some cap binds at date `t`: a group wants to trade more than its cap. -/
def Binds (w r cap : ι → ℝ) (z x : ℕ → ℝ) (t : ℕ) : Prop := ∃ i, cap i < |w i * mem (r i) z x t|

lemma flow_congr {w r cap : ι → ℝ} {z x x' : ℕ → ℝ} {t : ℕ} (h : ∀ s < t, x s = x' s) :
    flow w r cap z x t = flow w r cap z x' t := by
  unfold flow; exact sum_congr rfl fun i _ => by rw [mem_congr h]

/-- While no cap binds, total flow is the kernel applied to the public past. -/
lemma flow_calm {w r cap : ι → ℝ} {z x : ℕ → ℝ} {t : ℕ} (hz : ∀ i, Summable fun j => r i ^ j * z j)
    (h : ¬ Binds w r cap z x t) : flow w r cap z x t = ∑' m, kernel w r m * past z x t m := by
  unfold Binds at h; push Not at h
  unfold flow
  rw [sum_congr rfl fun i _ => clip_of_abs_le (h i)]
  simp only [mem, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (summable_past (hz i) x t).mul_left (w i)]
  refine tsum_congr fun m => ?_
  unfold kernel; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

/-- **No information without stress.** Same kernel, any caps, any common past and shocks: prices agree through `T`
if no cap binds in either economy through `T`. -/
theorem calm_invisible (a κ : ℝ) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} {z u x x' : ℕ → ℝ}
    (hz : ∀ i, Summable fun j => r i ^ j * z j) (hz' : ∀ i, Summable fun j => r' i ^ j * z j)
    (hk : ∀ m, kernel w r m = kernel w' r' m)
    (hx : IsPath a κ w r cap z u x) (hx' : IsPath a κ w' r' cap' z u x') (T : ℕ)
    (hT : ∀ t ≤ T, ¬ Binds w r cap z x t ∧ ¬ Binds w' r' cap' z x' t) : ∀ t ≤ T, x t = x' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hp : ∀ s < t, x s = x' s := fun s hs => ih s hs (by omega)
    rw [hx t, hx' t, flow_calm hz (hT t ht).1, flow_calm hz' (hT t ht).2, past_congr hp]
    simp only [hk]

/-- **Observable only after a cap binds.** If the prices of two populations with the same kernel differ at `t`, some
cap has bound at a date `s ≤ t` in one of the two economies. -/
theorem visible_only_after_binding (a κ : ℝ) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} {z u x x' : ℕ → ℝ}
    (hz : ∀ i, Summable fun j => r i ^ j * z j) (hz' : ∀ i, Summable fun j => r' i ^ j * z j)
    (hk : ∀ m, kernel w r m = kernel w' r' m)
    (hx : IsPath a κ w r cap z u x) (hx' : IsPath a κ w' r' cap' z u x') {t : ℕ} (hne : x t ≠ x' t) :
    ∃ s ≤ t, Binds w r cap z x s ∨ Binds w' r' cap' z x' s := by
  by_contra hcon
  push Not at hcon
  exact hne (calm_invisible a κ hz hz' hk hx hx' t (fun s hs => hcon s hs) t le_rfl)

/-- **Law form.** On the event that no cap binds through `T`, the two price records up to `T` have the same law. -/
theorem calm_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a κ : ℝ) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ}
    {z : ℕ → ℝ} {u X X' : Ω → ℕ → ℝ}
    (hz : ∀ i, Summable fun j => r i ^ j * z j) (hz' : ∀ i, Summable fun j => r' i ^ j * z j)
    (hk : ∀ m, kernel w r m = kernel w' r' m)
    (hx : ∀ ω, IsPath a κ w r cap z (u ω) (X ω)) (hx' : ∀ ω, IsPath a κ w' r' cap' z (u ω) (X' ω)) (T : ℕ)
    (A : Set (Fin (T + 1) → ℝ)) :
    P {ω | (∀ t ≤ T, ¬ Binds w r cap z (X ω) t ∧ ¬ Binds w' r' cap' z (X' ω) t) ∧ (fun s : Fin (T + 1) => X ω s) ∈ A} =
    P {ω | (∀ t ≤ T, ¬ Binds w r cap z (X ω) t ∧ ¬ Binds w' r' cap' z (X' ω) t) ∧
      (fun s : Fin (T + 1) => X' ω s) ∈ A} := by
  congr 1; ext ω
  refine and_congr_right fun h => ?_
  have := calm_invisible a κ hz hz' hk (hx ω) (hx' ω) T h
  rw [show (fun s : Fin (T + 1) => X ω s) = fun s : Fin (T + 1) => X' ω s from
    funext fun s => this s (by omega)]

/-- At the first date the paths can differ, the price gap is `κ` times the gap in clipped flow. -/
theorem gap_at_first_binding (a κ : ℝ) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} {z u x x' : ℕ → ℝ}
    (hx : IsPath a κ w r cap z u x) (hx' : IsPath a κ w' r' cap' z u x') {t : ℕ} (h : ∀ s < t, x s = x' s) :
    x t - x' t = κ * (flow w r cap z x t - flow w' r' cap' z x t) := by
  rw [hx t, hx' t, past_congr h, flow_congr (w := w') h]; ring

/-! ### The converse: stress reveals the caps -/

/-- Causal recursions have a solution. -/
lemma exists_causal (G : (ℕ → ℝ) → ℕ → ℝ) (hG : ∀ x x' t, (∀ s < t, x s = x' s) → G x t = G x' t) :
    ∃ x, ∀ t, x t = G x t := by
  let X : ℕ → ℕ → ℝ := fun n => Nat.rec (fun _ => 0) (fun _ y => G y) n
  have hs : ∀ n t, t < n → ∀ m, n ≤ m → X m t = X n t := by
    intro n
    induction n with
    | zero => intro t ht; omega
    | succ n ih =>
      intro t ht m hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact hG _ _ t fun s hs => ih s (by omega) m (by omega)
  refine ⟨fun t => X (t + 1) t, fun t => ?_⟩
  change G (X t) t = _
  exact hG _ _ t fun s hst => hs (s + 1) s (by omega) t (by omega)

lemma exists_path (a κ : ℝ) (w r cap : ι → ℝ) (z u : ℕ → ℝ) : ∃ x, IsPath a κ w r cap z u x :=
  exists_causal (fun x t => a * past z x t 0 + κ * flow w r cap z x t + u t) fun x x' t h => by
    rw [past_congr h, flow_congr h]

lemma path_congr {a κ : ℝ} {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} {z u x x' : ℕ → ℝ}
    (hf : ∀ y t, flow w r cap z y t = flow w' r' cap' z y t)
    (hx : IsPath a κ w r cap z u x) (hx' : IsPath a κ w' r' cap' z u x') : x = x' := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih => rw [hx t, hx' t, past_congr ih, flow_congr ih, hf]

/-- Clipping a scaled state: for `w > 0`, `clip c (w y) = w * clip (c / w) y`. -/
lemma clip_scale {w : ℝ} (hw : 0 < w) (c y : ℝ) : clip c (w * y) = w * clip (c / w) y := by
  unfold clip
  rw [mul_max_of_nonneg _ _ hw.le, mul_min_of_nonneg _ _ hw.le, mul_neg, mul_div_cancel₀ _ hw.ne']

/-- Total weight on memory rate `ρ` and cap-to-weight ratio `θ`. -/
noncomputable def mergedCap (w r cap : ι → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical exact ∑ i ∈ univ.filter (fun i => (r i, cap i / w i) = p), w i

/-- Second difference of `clip θ` at a point that is not a kink vanishes for small steps. -/
lemma second_diff_zero {θ y : ℝ} (hθ : 0 < θ) (h1 : y ≠ θ) (h2 : y ≠ -θ) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), clip θ (y + δ) + clip θ (y - δ) - 2 * clip θ y = 0 := by
  have hd : 0 < min |y - θ| |y + θ| :=
    lt_min (abs_pos.2 (sub_ne_zero.2 h1)) (abs_pos.2 (by intro h; exact h2 (by linarith)))
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have a1 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have a2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have h0 := hδ.1
  unfold clip
  rcases lt_or_gt_of_ne h1 with h | h
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · rw [abs_of_neg (by linarith)] at a1 a2
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (by linarith)] at a1
      rw [abs_of_pos (by linarith)] at a2
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_pos (by linarith)] at a1
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]; ring

/-- Clipped linear responses with different (rate, threshold) pairs are linearly independent. -/
lemma clip_independent (S : Finset (ℝ × ℝ)) (hS : ∀ p ∈ S, 0 < p.2) (c : ℝ × ℝ → ℝ)
    (h : ∀ A v : ℝ, ∑ p ∈ S, c p * clip p.2 (v + p.1 * A) = 0) : ∀ p ∈ S, c p = 0 := by
  classical
  intro p0 hp0
  obtain ⟨A, hA⟩ := Infinite.exists_notMem_finset
    (S.image (fun q => (p0.2 - q.2) / (p0.1 - q.1)) ∪ S.image (fun q => (p0.2 + q.2) / (p0.1 - q.1)))
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hA
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ q ∈ S.erase p0,
      clip q.2 (p0.2 - p0.1 * A + q.1 * A + δ) + clip q.2 (p0.2 - p0.1 * A + q.1 * A - δ)
        - 2 * clip q.2 (p0.2 - p0.1 * A + q.1 * A) = 0 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    obtain ⟨hne, hqS⟩ := mem_erase.1 hq
    have h0 := hS p0 hp0
    have hq0 := hS q hqS
    refine second_diff_zero hq0 ?_ ?_
    · intro he
      by_cases hr : p0.1 = q.1
      · exact hne (Prod.ext hr.symm (by rw [hr] at he; linarith))
      · exact hA.1 q hqS (by rw [div_eq_iff (sub_ne_zero.2 hr)]; linarith)
    · intro he
      by_cases hr : p0.1 = q.1
      · rw [hr] at he; linarith
      · exact hA.2 q hqS (by rw [div_eq_iff (sub_ne_zero.2 hr)]; linarith)
  have hθ := hS p0 hp0
  obtain ⟨δ, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hθ)).exists
  have e : ∑ p ∈ S, c p * (clip p.2 (p0.2 - p0.1 * A + p.1 * A + δ) + clip p.2 (p0.2 - p0.1 * A + p.1 * A - δ)
        - 2 * clip p.2 (p0.2 - p0.1 * A + p.1 * A)) = 0 := by
    have e1 := h A (p0.2 - p0.1 * A + δ)
    have e2 := h A (p0.2 - p0.1 * A - δ)
    have e3 := h A (p0.2 - p0.1 * A)
    have : ∑ p ∈ S, c p * (clip p.2 (p0.2 - p0.1 * A + p.1 * A + δ) + clip p.2 (p0.2 - p0.1 * A + p.1 * A - δ)
        - 2 * clip p.2 (p0.2 - p0.1 * A + p.1 * A)) =
        ∑ p ∈ S, c p * clip p.2 (p0.2 - p0.1 * A + δ + p.1 * A) +
        ∑ p ∈ S, c p * clip p.2 (p0.2 - p0.1 * A - δ + p.1 * A) -
        2 * ∑ p ∈ S, c p * clip p.2 (p0.2 - p0.1 * A + p.1 * A) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [show p0.2 - p0.1 * A + δ + p.1 * A = p0.2 - p0.1 * A + p.1 * A + δ by ring,
        show p0.2 - p0.1 * A - δ + p.1 * A = p0.2 - p0.1 * A + p.1 * A - δ by ring]
      ring
    rw [this, e1, e2, e3]; ring
  rw [← add_sum_erase _ _ hp0, sum_eq_zero (s := S.erase p0) fun q hq => by rw [h1 q hq, mul_zero], add_zero] at e
  have h3 : clip p0.2 (p0.2 - p0.1 * A + p0.1 * A + δ) + clip p0.2 (p0.2 - p0.1 * A + p0.1 * A - δ)
        - 2 * clip p0.2 (p0.2 - p0.1 * A + p0.1 * A) = -δ := by
    have := h2.1; have := h2.2
    unfold clip
    rw [min_eq_left (by linarith), min_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [h3] at e
  rcases mul_eq_zero.1 e with h | h
  · exact h
  · have := h2.1; linarith

omit [Fintype ι'] in
lemma flow_merged {w r cap : ι → ℝ} (hw : ∀ i, 0 < w i) (R : Finset (ℝ × ℝ))
    (hR : ∀ i, (r i, cap i / w i) ∈ R) (Y : ℝ → ℝ) :
    ∑ i, clip (cap i) (w i * Y (r i)) = ∑ p ∈ R, mergedCap w r cap p * clip p.2 (Y p.1) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun i => (r i, cap i / w i)) (t := R) fun i _ => hR i]
  refine sum_congr rfl fun p _ => ?_
  unfold mergedCap; rw [sum_mul]
  refine sum_congr (by congr) fun i hi => ?_
  have := (mem_filter.1 hi).2
  rw [clip_scale (hw i), ← this]

/-- Equal clipped responses to every pair of past prices force equal merged weights. -/
lemma merged_of_flow {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < cap i)
    (hw' : ∀ i, 0 < w' i) (hc' : ∀ i, 0 < cap' i)
    (h : ∀ A v : ℝ, ∑ i, clip (cap i) (w i * (v + r i * A)) = ∑ i, clip (cap' i) (w' i * (v + r' i * A))) :
    ∀ p, mergedCap w r cap p = mergedCap w' r' cap' p := by
  classical
  set R : Finset (ℝ × ℝ) := univ.image (fun i => (r i, cap i / w i)) ∪ univ.image (fun i => (r' i, cap' i / w' i))
  have hR : ∀ i, (r i, cap i / w i) ∈ R := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hR' : ∀ i, (r' i, cap' i / w' i) ∈ R := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hpos : ∀ p ∈ R, 0 < p.2 := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hp; exact div_pos (hc i) (hw i)
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hp; exact div_pos (hc' i) (hw' i)
  have hz := clip_independent R hpos (fun p => mergedCap w r cap p - mergedCap w' r' cap' p) fun A v => by
    simp only [sub_mul, sum_sub_distrib]
    rw [← flow_merged hw R hR fun ρ => v + ρ * A, ← flow_merged hw' R hR' fun ρ => v + ρ * A, h, sub_self]
  intro p
  by_cases hp : p ∈ R
  · exact sub_eq_zero.1 (hz p hp)
  · have e1 : univ.filter (fun i => (r i, cap i / w i) = p) = ∅ :=
      filter_eq_empty_iff.2 fun i _ hi => hp (hi ▸ hR i)
    have e2 : univ.filter (fun i => (r' i, cap' i / w' i) = p) = ∅ :=
      filter_eq_empty_iff.2 fun i _ hi => hp (hi ▸ hR' i)
    unfold mergedCap; rw [e1, e2]; simp

lemma flow_of_merged {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (h : ∀ p, mergedCap w r cap p = mergedCap w' r' cap' p) (Y : ℝ → ℝ) :
    ∑ i, clip (cap i) (w i * Y (r i)) = ∑ i, clip (cap' i) (w' i * Y (r' i)) := by
  classical
  set R : Finset (ℝ × ℝ) := univ.image (fun i => (r i, cap i / w i)) ∪ univ.image (fun i => (r' i, cap' i / w' i))
  rw [flow_merged hw R (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))) Y,
    flow_merged hw' R (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))) Y]
  simp only [h]

lemma mem_rest_two (r : ℝ) (x : ℕ → ℝ) : mem r (fun _ => 0) x 2 = x 1 + r * x 0 := by
  unfold mem
  rw [tsum_eq_sum (s := range 2) fun j hj => by
    simp only [mem_range, not_lt] at hj; simp [past, not_lt.2 hj]]
  simp [sum_range_succ, past]

lemma mem_rest_one (r : ℝ) (x : ℕ → ℝ) : mem r (fun _ => 0) x 1 = x 0 := by
  unfold mem
  rw [tsum_eq_sum (s := range 1) fun j hj => by
    simp only [mem_range, not_lt] at hj; simp [past, not_lt.2 hj]]
  simp [past]

lemma mem_rest_zero (r : ℝ) (x : ℕ → ℝ) : mem r (fun _ => 0) x 0 = 0 := by simp [mem, past]

/-- **Stress reveals the caps.** From rest, two populations with positive weights and caps produce the same prices for
every sequence of shocks and probes if and only if they put the same total weight on every pair
(memory rate, cap/weight). -/
theorem stress_reveals_caps (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ}
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < cap i) (hw' : ∀ i, 0 < w' i) (hc' : ∀ i, 0 < cap' i) :
    (∀ u x x', IsPath a κ w r cap (fun _ => 0) u x → IsPath a κ w' r' cap' (fun _ => 0) u x' → x = x') ↔
      ∀ p, mergedCap w r cap p = mergedCap w' r' cap' p := by
  constructor
  · intro h
    refine merged_of_flow hw hc hw' hc' fun A v => ?_
    let y : ℕ → ℝ := fun t => if t = 0 then A else v
    let u : ℕ → ℝ := fun t => y t - (a * past (fun _ => 0) y t 0 + κ * flow w r cap (fun _ => 0) y t)
    have hy : IsPath a κ w r cap (fun _ => 0) u y := fun t => by simp only [u]; ring
    obtain ⟨x', hx'⟩ := exists_path a κ w' r' cap' (fun _ => 0) u
    have hyx := h u y x' hy hx'
    subst hyx
    have := gap_at_first_binding a κ hy hx' (t := 2) fun _ _ => rfl
    rw [sub_self, eq_comm, mul_eq_zero, or_iff_right hκ, sub_eq_zero] at this
    simpa [flow, mem_rest_two, y] using this
  · intro h u x x' hx hx'
    exact path_congr (fun y t => flow_of_merged hw hw' h fun ρ => mem ρ (fun _ => 0) y t) hx hx'

/-- **Caps become observable, and only after a cap binds.** If two populations have the same uncapped kernel but put
different total weight on some (memory rate, cap/weight) pair, there is a shock-and-probe path from rest on which their
prices differ at some date, and on every such path a cap has bound by that date. -/
theorem observable_after_stress (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ}
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < cap i) (hw' : ∀ i, 0 < w' i) (hc' : ∀ i, 0 < cap' i)
    (hk : ∀ m, kernel w r m = kernel w' r' m) (hne : ∃ p, mergedCap w r cap p ≠ mergedCap w' r' cap' p) :
    (∃ u x x' t, IsPath a κ w r cap (fun _ => 0) u x ∧ IsPath a κ w' r' cap' (fun _ => 0) u x' ∧ x t ≠ x' t) ∧
    ∀ u x x' t, IsPath a κ w r cap (fun _ => 0) u x → IsPath a κ w' r' cap' (fun _ => 0) u x' → x t ≠ x' t →
      ∃ s ≤ t, Binds w r cap (fun _ => 0) x s ∨ Binds w' r' cap' (fun _ => 0) x' s := by
  refine ⟨?_, fun u x x' t hx hx' h =>
    visible_only_after_binding a κ (fun i => by simp) (fun i => by simp) hk hx hx' h⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp⟩ := hne
  exact hp ((stress_reveals_caps a hκ hw hc hw' hc').1 (fun u x x' hx hx' => funext fun t => hcon u x x' t hx hx') p)

lemma continuous_clip (c : ℝ) : Continuous (clip c) := by unfold clip; fun_prop

lemma abs_clip_le {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : |clip c y| ≤ c := by
  unfold clip; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Date-2 flow as a function of the two past prices. -/
noncomputable def flow2 (w r cap : ι → ℝ) (p : ℝ × ℝ) : ℝ := ∑ i, clip (cap i) (w i * (p.2 + r i * p.1))

lemma continuous_flow2 (w r cap : ι → ℝ) : Continuous (flow2 w r cap) := by
  unfold flow2
  exact continuous_finsetSum _ fun i _ => (continuous_clip _).comp (by fun_prop)

lemma abs_flow2_le {w r cap : ι → ℝ} (hc : ∀ i, 0 < cap i) (p : ℝ × ℝ) : |flow2 w r cap p| ≤ ∑ i, cap i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_clip_le (hc i).le _)

/-- **Stress reveals the caps, for price laws.** News is i.i.d. `N(0, v)` with `v > 0`. The first three prices from
rest have the same law in the two economies if and only if the two populations put the same total weight on every pair
(memory rate, cap/weight). -/
theorem stress_reveals_caps_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) {w r cap : ι → ℝ} {w' r' cap' : ι' → ℝ}
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < cap i) (hw' : ∀ i, 0 < w' i) (hc' : ∀ i, 0 < cap' i)
    {v : ℝ≥0} (hv : v ≠ 0) {ε : ℕ → Ω → ℝ} (hεm : ∀ t, Measurable (ε t)) (hind : iIndepFun ε P)
    (hlaw : ∀ t, P.map (ε t) = gaussianReal 0 v) {X X' : Ω → ℕ → ℝ}
    (hX : ∀ ω, IsPath a κ w r cap (fun _ => 0) (fun t => ε t ω) (X ω))
    (hX' : ∀ ω, IsPath a κ w' r' cap' (fun _ => 0) (fun t => ε t ω) (X' ω)) :
    P.map (fun ω => ((X ω 0, X ω 1), X ω 2)) = P.map (fun ω => ((X' ω 0, X' ω 1), X' ω 2)) ↔
      ∀ p, mergedCap w r cap p = mergedCap w' r' cap' p := by
  constructor
  swap
  · intro h
    have : X = X' := funext fun ω =>
      path_congr (fun y t => flow_of_merged hw hw' h fun ρ => mem ρ (fun _ => 0) y t) (hX ω) (hX' ω)
    rw [this]
  intro hL
  -- explicit first three prices
  let φ : ℝ → ℝ := fun e => a * e + κ * ∑ i, clip (cap i) (w i * e)
  let φ' : ℝ → ℝ := fun e => a * e + κ * ∑ i, clip (cap' i) (w' i * e)
  have hφ : Continuous φ := by
    have : Continuous fun e => ∑ i, clip (cap i) (w i * e) :=
      continuous_finsetSum _ fun i _ => (continuous_clip _).comp (by fun_prop)
    fun_prop
  have hφ' : Continuous φ' := by
    have : Continuous fun e => ∑ i, clip (cap' i) (w' i * e) :=
      continuous_finsetSum _ fun i _ => (continuous_clip _).comp (by fun_prop)
    fun_prop
  have c0 : ∀ c : ℝ, 0 < c → clip c 0 = 0 := fun c h => clip_of_abs_le (by simpa using h.le)
  have h0 : ∀ ω, X ω 0 = ε 0 ω := fun ω => by
    have := hX ω 0; simpa [flow, mem_rest_zero, past, c0 _ (hc _)] using this
  have h0' : ∀ ω, X' ω 0 = ε 0 ω := fun ω => by
    have := hX' ω 0; simpa [flow, mem_rest_zero, past, c0 _ (hc' _)] using this
  have h1 : ∀ ω, X ω 1 = φ (ε 0 ω) + ε 1 ω := fun ω => by
    have := hX ω 1; simpa [flow, mem_rest_one, past, h0, φ] using this
  have h1' : ∀ ω, X' ω 1 = φ' (ε 0 ω) + ε 1 ω := fun ω => by
    have := hX' ω 1; simpa [flow, mem_rest_one, past, h0', φ'] using this
  have h2 : ∀ ω, X ω 2 = a * X ω 1 + κ * flow2 w r cap (X ω 0, X ω 1) + ε 2 ω := fun ω => by
    have := hX ω 2; simpa [flow, mem_rest_two, past, flow2] using this
  have h2' : ∀ ω, X' ω 2 = a * X' ω 1 + κ * flow2 w' r' cap' (X' ω 0, X' ω 1) + ε 2 ω := fun ω => by
    have := hX' ω 2; simpa [flow, mem_rest_two, past, flow2] using this
  have m0 : Measurable fun ω => X ω 0 := by simp only [h0]; exact hεm 0
  have m0' : Measurable fun ω => X' ω 0 := by simp only [h0']; exact hεm 0
  have m1 : Measurable fun ω => X ω 1 := by simp only [h1]; exact (hφ.measurable.comp (hεm 0)).add (hεm 1)
  have m1' : Measurable fun ω => X' ω 1 := by simp only [h1']; exact (hφ'.measurable.comp (hεm 0)).add (hεm 1)
  have mF := (continuous_flow2 w r cap).measurable
  have mF' := (continuous_flow2 w' r' cap').measurable
  have m2 : Measurable fun ω => X ω 2 := by
    simp only [h2]; exact ((m1.const_mul a).add ((mF.comp (m0.prodMk m1)).const_mul κ)).add (hεm 2)
  have m2' : Measurable fun ω => X' ω 2 := by
    simp only [h2']; exact ((m1'.const_mul a).add ((mF'.comp (m0'.prodMk m1')).const_mul κ)).add (hεm 2)
  -- the residual computed with economy 2's rule
  let ψ : (ℝ × ℝ) × ℝ → ℝ := fun q => q.2 - (a * q.1.2 + κ * flow2 w' r' cap' q.1)
  have mψ : Measurable ψ := by
    have h : Measurable fun q : (ℝ × ℝ) × ℝ => flow2 w' r' cap' q.1 := mF'.comp measurable_fst
    have h' : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 := measurable_snd.comp measurable_fst
    exact measurable_snd.sub ((h'.const_mul a).add (h.const_mul κ))
  let D : ℝ × ℝ → ℝ := fun p => κ * (flow2 w r cap p - flow2 w' r' cap' p)
  have hDc : Continuous D := continuous_const.mul ((continuous_flow2 _ _ _).sub (continuous_flow2 _ _ _))
  let G : Ω → ℝ := fun ω => D (X ω 0, X ω 1)
  have mG : Measurable G := hDc.measurable.comp (m0.prodMk m1)
  have e1 : ∀ ω, ψ ((X ω 0, X ω 1), X ω 2) = ε 2 ω + G ω := fun ω => by simp only [ψ, h2 ω, G, D]; ring
  have e2 : ∀ ω, ψ ((X' ω 0, X' ω 1), X' ω 2) = ε 2 ω := fun ω => by simp only [ψ, h2' ω]; ring
  have hl : P.map (fun ω => ε 2 ω + G ω) = P.map (ε 2) := by
    have := congrArg (fun μ => Measure.map ψ μ) hL
    rw [Measure.map_map mψ ((m0.prodMk m1).prodMk m2), Measure.map_map mψ ((m0'.prodMk m1').prodMk m2')] at this
    simpa only [Function.comp_def, e1, e2] using this
  -- second moments
  have hsq : ∫ ω, (ε 2 ω + G ω) ^ 2 ∂P = ∫ ω, (ε 2 ω) ^ 2 ∂P := by
    have i1 := integral_map (μ := P) (φ := fun ω => ε 2 ω + G ω) ((hεm 2).add mG).aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    have i2 := integral_map (μ := P) (φ := ε 2) (hεm 2).aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [← i1, ← i2, hl]
  have hL2 : MemLp (ε 2) 2 P := by
    have : MemLp id 2 (P.map (ε 2)) := by rw [hlaw 2]; exact memLp_id_gaussianReal 2
    exact this.comp_of_map (hεm 2).aemeasurable
  have hmean : ∫ ω, ε 2 ω ∂P = 0 := by
    have := integral_map (μ := P) (φ := ε 2) (hεm 2).aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [← this, hlaw 2]; exact integral_id_gaussianReal
  have hGb : ∀ ω, |G ω| ≤ |κ| * (∑ i, cap i + ∑ i, cap' i) := fun ω => by
    simp only [G, D, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    exact add_le_add (abs_flow2_le hc _) (abs_flow2_le hc' _)
  have hGL : MemLp G 2 P := MemLp.of_bound mG.aestronglyMeasurable _ (Filter.Eventually.of_forall hGb)
  have hindG : IndepFun (ε 2) G P := by
    have h12 : IndepFun (fun ω => (ε 0 ω, ε 1 ω)) (ε 2) P :=
      hind.indepFun_prodMk hεm 0 1 2 (by norm_num) (by norm_num)
    have : G = (fun p : ℝ × ℝ => D (p.1, φ p.1 + p.2)) ∘ fun ω => (ε 0 ω, ε 1 ω) := by
      funext ω; simp only [G, Function.comp, h0, h1]
    rw [this]
    have hm : Measurable fun p : ℝ × ℝ => D (p.1, φ p.1 + p.2) := (hDc.comp (by fun_prop)).measurable
    exact (h12.comp hm measurable_id).symm
  have hcross : ∫ ω, ε 2 ω * G ω ∂P = 0 := by
    have := hindG.integral_mul_eq_mul_integral (hεm 2).aestronglyMeasurable mG.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hmean, zero_mul]
  have hG2 : ∫ ω, (G ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (ε 2 ω + G ω) ^ 2 = (ε 2 ω) ^ 2 + (2 * (ε 2 ω * G ω) + (G ω) ^ 2) := fun ω => by ring
    simp only [e] at hsq
    have ii : Integrable (fun ω => ε 2 ω * G ω) P := hL2.integrable_mul hGL
    have s1 : ∫ ω, ((ε 2 ω) ^ 2 + (2 * (ε 2 ω * G ω) + (G ω) ^ 2)) ∂P =
        ∫ ω, (ε 2 ω) ^ 2 ∂P + ∫ ω, (2 * (ε 2 ω * G ω) + (G ω) ^ 2) ∂P :=
      integral_add hL2.integrable_sq ((ii.const_mul 2).add hGL.integrable_sq)
    have s2 : ∫ ω, (2 * (ε 2 ω * G ω) + (G ω) ^ 2) ∂P = ∫ ω, 2 * (ε 2 ω * G ω) ∂P + ∫ ω, (G ω) ^ 2 ∂P :=
      integral_add (ii.const_mul 2) hGL.integrable_sq
    rw [s1, s2, integral_const_mul, hcross] at hsq
    linarith
  have hG0 : ∀ᵐ ω ∂P, G ω = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (G ω)) hGL.integrable_sq).1 hG2
    filter_upwards [this] with ω h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  -- full support of the first two shocks
  let H : ℝ × ℝ → ℝ := fun p => D (p.1, φ p.1 + p.2)
  have hH : Continuous H := hDc.comp (by fun_prop)
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 v)
  have hν : P.map (fun ω => (ε 0 ω, ε 1 ω)) = ν := by
    have := (indepFun_iff_map_prod_eq_prod_map_map (hεm 0).aemeasurable (hεm 1).aemeasurable).1
      (hind.indepFun (show (0 : ℕ) ≠ 1 by norm_num))
    rw [this, hlaw 0, hlaw 1]
  have : (gaussianReal 0 v).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have hae : H =ᵐ[ν] fun _ => 0 := by
    rw [← hν]
    refine (ae_map_iff ((hεm 0).prodMk (hεm 1)).aemeasurable
      (measurableSet_eq_fun hH.measurable measurable_const)).2 ?_
    filter_upwards [hG0] with ω h
    simpa only [G, H, h0, h1] using h
  have hall : H = fun _ => 0 := Measure.eq_of_ae_eq hae hH continuous_const
  refine merged_of_flow hw hc hw' hc' fun A y => ?_
  have := congrFun hall (A, y - φ A)
  simp only [H, D, add_sub_cancel, mul_eq_zero, hκ, false_or, sub_eq_zero] at this
  simpa only [flow2] using this

end V77Stress
