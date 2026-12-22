import Proofs.Formal.V77_Rule
import Proofs.Formal.V77_AuditFloor

/-!
# thm:base_order and cor:kink_groups (i), (iii)

A population at a fixed history is a finite list of fine units (`𝓑'`), each with a net flow and a
label saying which unit ("firm") of the coarser base `𝓑` contains it.  The set `β` of coarse units
is common to the populations compared.

* `alone_mono`, `alone_finest`, `alone_locked`, `mixed_not_locked` — (i);
* `separate_determines_coarse`, `fibre_subset`, `range_subset`, `strict_example`,
  `common_to_coarsest`, `common_rate_fails` — (ii);
* (iii) is `V77KinkCurve.curve_iff`;
* `verdict_sound`, `verdict_maximal` — (iv), first half; the `1-2α` abstention bound is
  `V77AuditFloor.abstention_bound_record`;
* `groups_first_response`, `groups_truncated`, `groups_pooled`, `halt_budget` —
  cor:kink_groups (i) and (iii) (the deterministic statements).

Not formalized: cor:kink_groups (ii) (Gauss/Radau weight multisets, midpoint test and its converse),
the sampling rate at the end of (iii), and (iv).
-/

open Set Filter Topology MeasureTheory

namespace V77BaseOrder
open V77KinkCurve V77KinkReveals V77Rule

/-! ## (i) Locking -/

/-- Refining the base keeps a strategy that is alone in its unit alone.  `b'` is the finer base and
`g` sends its units to the units of the coarser base. -/
theorem alone_mono {I U U' : Type*} (b' : I → U') (g : U' → U) (d : I)
    (h : ∀ i, g (b' i) = g (b' d) → i = d) : ∀ i, b' i = b' d → i = d :=
  fun i hi => h i (congrArg g hi)

/-- At the finest base every strategy is alone. -/
theorem alone_finest {I : Type*} (d : I) : ∀ i, (id i : I) = id d → i = d := fun _ h => h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
  {g : ℝ}

/-- **(i)** Alone in its unit, a `ḡ`-bounded dormant strategy is locked whatever its signal. -/
theorem alone_locked {κ : ℝ} (hg : 0 ≤ g) (hκ : g ≤ κ) (k : Dorm P (fun x => κ * |x|) g)
    (hu : k.u =ᵐ[P] 0) : k.Locked := by
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : (0 : ℝ) < w := hw
  have e1 : ∫ ω, κ * |k.u ω + w * k.s ω| ∂P = w * (κ * ∫ ω, |k.s ω| ∂P) := by
    rw [integral_congr_ae (g := fun ω => w * κ * |k.s ω|) (by
      filter_upwards [hu] with ω h; rw [h]; simp [abs_mul, abs_of_pos hw]; ring),
      integral_const_mul]; ring
  have e2 : ∫ ω, κ * |k.u ω| ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by filter_upwards [hu] with ω h; rw [h]; simp)]
    simp
  rw [e1, e2, sub_zero]
  refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans k.bounded).trans ?_) hw.le
  exact mul_le_mul_of_nonneg_right hκ k.mu_pos.le

/-- **(i)** If the unit carries other flow `u`, a profitable twin with signal `-sgn(u)` awakens at
every rate `κ`. -/
theorem mixed_not_locked {κ : ℝ} (hκ : 0 ≤ κ) (k : Dorm P (fun x => κ * |x|) g)
    (hs : ∀ᵐ ω ∂P, k.s ω = -Real.sign (k.u ω)) (hπ : 0 < k.π) : ¬ k.Locked := by
  refine against_flow_not_locked ?_ (fun x => by positivity) (by simp) k hs hπ
  have := (convexOn_abs_real).smul hκ
  exact this.congr fun x _ => by simp
where
  convexOn_abs_real : ConvexOn ℝ univ fun x : ℝ => |x| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-! ## (ii) Revealing -/

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A population at a history: fine units, their flows, and the coarse unit of each. -/
structure Pop (β : Type*) where
  n : ℕ
  flow : Fin n → ℝ
  firm : Fin n → β

/-- Net flow of coarse unit `b`. -/
def Pop.net (M : Pop β) (b : β) : ℝ := ∑ i with M.firm i = b, M.flow i

/-- Total flow at the finer base when each coarse unit `b` gets its own rates `p b`, `m b`. -/
noncomputable def Pop.fineSep (M : Pop β) (p m : β → ℝ) : ℝ :=
  ∑ i, resp (M.flow i) (p (M.firm i)) (m (M.firm i))

/-- Total flow at the coarser base with unit-specific rates. -/
noncomputable def Pop.coarseSep (M : Pop β) (p m : β → ℝ) : ℝ := ∑ b, resp (M.net b) (p b) (m b)

lemma resp_00 (a : ℝ) : resp a 0 0 = a := by
  unfold resp; rcases le_total 0 a with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma resp_big {a R : ℝ} (h : |a| ≤ R) : resp a R R = 0 := by
  have := abs_le.1 h
  unfold resp; rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

/-- **(ii)** Evidence at the finer base, with rates set separately for each coarse unit, determines
every coarse unit's net flow, and hence the evidence at the coarser base (at common rates and even
at unit-specific rates). -/
theorem separate_determines_coarse {M M' : Pop β}
    (h : ∀ p m : β → ℝ, (∀ b, 0 ≤ p b) → (∀ b, 0 ≤ m b) → M.fineSep p m = M'.fineSep p m) :
    M.net = M'.net ∧ ∀ p m, M.coarseSep p m = M'.coarseSep p m := by
  have key : M.net = M'.net := by
    funext b
    set R := ∑ i, |M.flow i| + ∑ i, |M'.flow i|
    have hR : 0 ≤ R := by positivity
    have b1 : ∀ i, |M.flow i| ≤ R := fun i =>
      (Finset.single_le_sum (f := fun i => |M.flow i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity))
    have b2 : ∀ i, |M'.flow i| ≤ R := fun i =>
      (Finset.single_le_sum (f := fun i => |M'.flow i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
    have e : ∀ N : Pop β, (∀ i, |N.flow i| ≤ R) →
        N.fineSep (fun c => if c = b then 0 else R) (fun c => if c = b then 0 else R) =
          N.net b := by
      intro N hN
      unfold Pop.fineSep Pop.net
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : N.firm i = b
      · simp [hi, resp_00]
      · simp [hi, resp_big (hN i)]
    rw [← e M b1, ← e M' b2]
    exact h _ _ (fun c => by split_ifs <;> simp [hR]) (fun c => by split_ifs <;> simp [hR])
  exact ⟨key, fun p m => by unfold Pop.coarseSep; rw [key]⟩

/-- Fibre of `M` in the class `𝒞` for the finer base (separate rates). -/
def fineFibre (𝒞 : Set (Pop β)) (M : Pop β) : Set (Pop β) :=
  {M' ∈ 𝒞 | ∀ p m : β → ℝ, (∀ b, 0 ≤ p b) → (∀ b, 0 ≤ m b) → M.fineSep p m = M'.fineSep p m}

/-- Fibre for the coarser base (common rates). -/
def coarseFibre (𝒞 : Set (Pop β)) (M : Pop β) : Set (Pop β) :=
  {M' ∈ 𝒞 | ∀ p m : ℝ, 0 ≤ p → 0 ≤ m →
    M.coarseSep (fun _ => p) (fun _ => m) = M'.coarseSep (fun _ => p) (fun _ => m)}

/-- **(ii)** Fibres shrink. -/
theorem fibre_subset (𝒞 : Set (Pop β)) (M : Pop β) : fineFibre 𝒞 M ⊆ coarseFibre 𝒞 M :=
  fun _ h => ⟨h.1, fun _ _ _ _ => (separate_determines_coarse h.2).2 _ _⟩

/-- **(ii)** So the range of any functional over the fibre shrinks. -/
theorem range_subset (𝒞 : Set (Pop β)) (M : Pop β) {V : Type*} (W : Pop β → V) :
    W '' fineFibre 𝒞 M ⊆ W '' coarseFibre 𝒞 M := image_mono (fibre_subset 𝒞 M)

/-- **(ii)** Strictness: one unit with flow `2`, against flows `3` and `-1`, look alike pooled but
not when billed separately. -/
theorem strict_example :
    let M : Pop Unit := ⟨1, ![2], fun _ => ()⟩
    let M' : Pop Unit := ⟨2, ![3, -1], fun _ => ()⟩
    M' ∈ coarseFibre univ M ∧ M' ∉ fineFibre univ M := by
  refine ⟨⟨mem_univ _, fun p m _ _ => ?_⟩, fun h => ?_⟩
  · simp only [Pop.coarseSep, Pop.net]
    norm_num [Fin.sum_univ_two]
  · have := h.2 (fun _ => 2) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    simp only [Pop.fineSep, resp] at this
    norm_num [Fin.sum_univ_two] at this

/-- **(ii)** With a single common rate, the finer evidence still determines the evidence at the
coarsest base. -/
theorem common_to_coarsest {s t : Multiset ℝ} (h : ∀ p m, 0 ≤ p → 0 ≤ m → F s p m = F t p m)
    (p m : ℝ) : resp s.sum p m = resp t.sum p m := by
  have := h 0 0 le_rfl le_rfl
  rw [F_eq_sum, F_eq_sum] at this
  simp only [resp_00, Multiset.map_id'] at this
  rw [this]

/-- **(ii)** Between intermediate bases a common rate is not enough: flows `1,2,3,4` with firms
`{1,2},{3,4}` or `{1,3},{2,4}`. -/
theorem common_rate_fails :
    let M : Pop (Fin 2) := ⟨4, ![1, 2, 3, 4], ![0, 0, 1, 1]⟩
    let M' : Pop (Fin 2) := ⟨4, ![1, 2, 3, 4], ![0, 1, 0, 1]⟩
    (∀ p m : ℝ, M.fineSep (fun _ => p) (fun _ => m) = M'.fineSep (fun _ => p) (fun _ => m)) ∧
      M.coarseSep (fun _ => 4) (fun _ => 0) ≠ M'.coarseSep (fun _ => 4) (fun _ => 0) := by
  refine ⟨fun p m => rfl, ?_⟩
  simp only [Pop.coarseSep, Pop.net, resp, Finset.sum_filter]
  norm_num [Fin.sum_univ_succ]

/-! ## (iv) Verdict -/

inductive Verdict | certSafe | certUnsafe | abstain
deriving DecidableEq

variable {Pp : Type*}

open Classical in
/-- The verdict of (iv) on a fibre. -/
noncomputable def verdict (fib : Set Pp) (W : Pp → ℝ) (Wbar : ℝ) : Verdict :=
  if ∀ M ∈ fib, W M ≤ Wbar then .certSafe else if ∀ M ∈ fib, Wbar < W M then .certUnsafe else .abstain

/-- A verdict is never wrong on the fibre. -/
def Sound (fib : Set Pp) (W : Pp → ℝ) (Wbar : ℝ) (v : Verdict) : Prop :=
  (v = .certSafe → ∀ M ∈ fib, W M ≤ Wbar) ∧ (v = .certUnsafe → ∀ M ∈ fib, Wbar < W M)

theorem verdict_sound (fib : Set Pp) (W : Pp → ℝ) (Wbar : ℝ) :
    Sound fib W Wbar (verdict fib W Wbar) := by
  unfold verdict Sound
  split_ifs with h1 h2 <;> simp <;> assumption

/-- Any never-wrong verdict based on the evidence (hence constant on the fibre) abstains where this
one does. -/
theorem verdict_maximal (fib : Set Pp) (W : Pp → ℝ) (Wbar : ℝ) (v : Verdict)
    (hv : Sound fib W Wbar v) (h : verdict fib W Wbar = .abstain) : v = .abstain := by
  unfold verdict at h
  split_ifs at h with h1 h2
  cases v with
  | certSafe => exact (h1 (hv.1 rfl)).elim
  | certUnsafe => exact (h2 (hv.2 rfl)).elim
  | abstain => rfl

/-! ## cor:kink_groups -/

/-- **(i)** Starting from rest at pricing error `A`, group `i` wants `w_i A` in the first period, so
the mean first response is `aA + κ G(A)`; the memory rates `r` do not enter.  `mem` is the group's
moving average of past errors, which is `A` at the first date. -/
theorem groups_first_response {K : ℕ} (a κ θ A : ℝ) (hθ : 0 ≤ θ) (hA : 0 < A) (w r : Fin K → ℝ)
    (hw : ∀ i, 0 < w i) :
    a * A + κ * ∑ i, resp (w i * ∑ j ∈ Finset.range 1, r i ^ j * A) θ θ =
      a * A + κ * G θ (Finset.univ.val.map w) A := by
  unfold G
  rw [Multiset.map_map]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 0 < w i * A := mul_pos (hw i) hA
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, resp, Function.comp]
  rw [max_eq_right (by linarith : -(w i * A) - θ ≤ 0), sub_zero]

lemma B_shift (s : Multiset ℝ) (r x : ℝ) : B (s.map fun f => f - r) x = B s (r + x) := by
  unfold B; rw [Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun f _ => by simp only [Function.comp]; congr 1; ring

/-- **(i)** With `θ` known, `G` on `(0, Ā]` determines all weights above `θ/Ā` with multiplicity. -/
theorem groups_truncated {θ Abar : ℝ} (hθ : 0 < θ) (hA : 0 < Abar) {s t : Multiset ℝ}
    (h : ∀ A, 0 < A → A ≤ Abar → G θ s A = G θ t A) :
    (s.filter fun w => θ / Abar < w) = t.filter fun w => θ / Abar < w := by
  set r := θ / Abar
  have hr : 0 < r := div_pos hθ hA
  have hB : ∀ x, 0 ≤ x → B (s.map fun f => f - r) x = B (t.map fun f => f - r) x := by
    intro x hx
    rw [B_shift, B_shift]
    have hrx : 0 < r + x := by linarith
    have h1 := h (θ / (r + x)) (div_pos hθ hrx) (by
      rw [div_le_iff₀ hrx]
      have : Abar * r = θ := by simp only [r]; field_simp
      nlinarith [mul_nonneg hA.le hx])
    rw [G_eq_scaled_B (div_pos hθ hrx), G_eq_scaled_B (div_pos hθ hrx),
      div_div_cancel₀ hθ.ne'] at h1
    exact mul_left_cancel₀ (div_pos hθ hrx).ne' h1
  have h2 := B_identifies_on_Ici hB
  have e : ∀ u : Multiset ℝ, ((u.map fun f => f - r).filter fun f => 0 < f) =
      (u.filter fun w => r < w).map fun f => f - r := by
    intro u; rw [Multiset.filter_map]
    congr 1; exact Multiset.filter_congr fun x _ => by simp [Function.comp]
  rw [e, e] at h2
  exact Multiset.map_injective (sub_left_injective) h2

/-- **(i)** Pooled billing, or no kink, reveals only the total weight. -/
theorem groups_pooled (θ : ℝ) {s t : Multiset ℝ} (hW : s.sum = t.sum) (A : ℝ) :
    Gpool θ s A = Gpool θ t A ∧ Glin s A = Glin t A := pooled_blind θ hW A

/-- **(iii)** The no-fee budget after removing group `j` is within
`κ (W - w_j) Δ / ((1-r_c)(1-r_c-Δ))` of `a + κ (W - w_j)/(1-r_c)`. -/
theorem halt_budget {K : ℕ} (a κ rc Δ : ℝ) (hκ : 0 ≤ κ) (hΔ : 0 ≤ Δ) (hrc : rc + Δ < 1)
    (w r : Fin K → ℝ) (hw : ∀ i, 0 < w i) (hr : ∀ i, |r i - rc| ≤ Δ) (j : Fin K) :
    |(a + κ * ∑ i ∈ Finset.univ.erase j, w i / (1 - r i)) -
        (a + κ * (∑ i, w i - w j) / (1 - rc))| ≤
      κ * (∑ i, w i - w j) * (Δ / ((1 - rc) * (1 - rc - Δ))) := by
  have hs : ∑ i, w i - w j = ∑ i ∈ Finset.univ.erase j, w i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]; ring
  have h1 : 0 < 1 - rc := by linarith
  have h2 : 0 < 1 - rc - Δ := by linarith
  have e : (a + κ * ∑ i ∈ Finset.univ.erase j, w i / (1 - r i)) -
      (a + κ * (∑ i ∈ Finset.univ.erase j, w i) / (1 - rc)) =
      κ * ∑ i ∈ Finset.univ.erase j, w i * ((r i - rc) / ((1 - r i) * (1 - rc))) := by
    rw [mul_div_assoc, Finset.sum_div, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have : 1 - r i ≠ 0 := by have := (abs_le.1 (hr i)).2; intro h; linarith
    field_simp; ring
  rw [hs, e, abs_mul, abs_of_nonneg hκ, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) hκ
  have h3 : 1 - rc - Δ ≤ 1 - r i := by have := (abs_le.1 (hr i)).2; linarith
  have h4 : 0 < 1 - r i := h2.trans_le h3
  rw [abs_mul, abs_of_pos (hw i), abs_div, abs_of_pos (mul_pos h4 h1)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i).le
  rw [mul_comm (1 - rc)]
  exact div_le_div₀ hΔ (hr i) (mul_pos h2 h1) (mul_le_mul_of_nonneg_right h3 h1.le)

end V77BaseOrder
