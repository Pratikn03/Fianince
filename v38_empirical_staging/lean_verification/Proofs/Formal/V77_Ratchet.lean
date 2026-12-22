import Mathlib

/-!
# Supplement S11: a rate that rises with observed entry (prop:wid_ratchet, thm:wid_search (i))

A deterministic *rule* maps the record of past periods (most recent first, `true` = entry period)
to the rate charged next: the supervisor sees only whether an entry period occurred.

* `ratchet_entries`, `ratchet_peak` : prop:wid_ratchet (i), for every sequence `v` and every
  entry record in which an entry period has `v t > rate` (strategies may stay out).
* `peak_lower`, `peak_lower_random`, `no_uniform_bound`, `no_uniform_bound_random` : prop:wid_ratchet (ii).  Only constant
  *rational* sequences are used in the hypothesis of the first one, which is what makes the
  randomized version a direct consequence ("almost surely" for each `V` separately is enough).
* `N_geometric` : `⌈log_ρ (V/τ₀)⌉ - 1`.
* `ladder_bound`, `ladder_sharp`, `ladder_unit`, `no_better_constant`, `geometric_order` :
  thm:wid_search (i), and the ladder of step `c √(h/α)`, whose constant is `c + 1/c`.

* `never_certified` : prop:wid_cert, for the claim `v_t ≤ B` made at an adapted time.

Parts (ii) and (iii) of thm:wid_search (the `log log T` bounds) are not formalised here.
-/

open Set Filter Topology MeasureTheory

namespace V77Ratchet

/-- Record of past periods, most recent first, to the rate of the next period. -/
abbrev Rule := List Bool → ℝ

/-- Record before period `t` when `e` lists the entry periods. -/
def hist (e : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => e t :: hist e t

/-- An entry period has `v t > τ t` (display eq:wid_noloss). -/
def NoLoss (R : Rule) (v : ℕ → ℝ) (e : ℕ → Bool) : Prop :=
  ∀ t, e t = true → R (hist e t) < v t

open Classical in
/-- Record before period `t` when a new unit trades exactly if `v t > τ t`. -/
noncomputable def rec (R : Rule) (v : ℕ → ℝ) : ℕ → List Bool
  | 0 => []
  | t + 1 => decide (R (rec R v t) < v t) :: rec R v t

open Classical in
/-- Entry periods in that case. -/
noncomputable def ent (R : Rule) (v : ℕ → ℝ) (t : ℕ) : Bool := decide (R (rec R v t) < v t)

lemma hist_ent (R : Rule) (v : ℕ → ℝ) (t : ℕ) : hist (ent R v) t = rec R v t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [hist, rec, ih, ent]

lemma noLoss_ent (R : Rule) (v : ℕ → ℝ) : NoLoss R v (ent R v) := fun t h => by
  rw [hist_ent]; simpa [ent] using h

/-- Rates never exceed `φ (max V τ₀)`, whatever `V` and the sequence. -/
def PeakBound (R : Rule) (φ : ℝ → ℝ) (τ0 : ℝ) : Prop :=
  ∀ (V : ℝ) (v : ℕ → ℝ) (e : ℕ → Bool), (∀ t, v t ≤ V) → NoLoss R v e →
    ∀ t, R (hist e t) ≤ φ (max V τ0)

/-- The conditions on `φ`. -/
structure Growth (φ : ℝ → ℝ) (τ0 : ℝ) : Prop where
  mono : MonotoneOn φ (Ici τ0)
  rcont : ∀ x, τ0 ≤ x → ContinuousWithinAt φ (Ici x) x
  gt : ∀ x, τ0 ≤ x → x < φ x
  top : Tendsto (fun k => φ^[k] τ0) atTop atTop

/-- Largest `k ≥ 0` with `φ^k(τ₀) < V`, and `0` if there is none. -/
noncomputable def N (φ : ℝ → ℝ) (τ0 V : ℝ) : ℕ := sSup {k | φ^[k] τ0 < V}

section
variable {φ : ℝ → ℝ} {τ0 : ℝ}

lemma iter_ge (hφ : Growth φ τ0) (k : ℕ) : τ0 ≤ φ^[k] τ0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hφ.gt _ ih).le

lemma iter_strictMono (hφ : Growth φ τ0) : StrictMono fun k => φ^[k] τ0 :=
  strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']; exact hφ.gt _ (iter_ge hφ k)

lemma N_bdd (hφ : Growth φ τ0) (V : ℝ) : BddAbove {k | φ^[k] τ0 < V} := by
  obtain ⟨K, hK⟩ := (hφ.top.eventually_ge_atTop V).exists
  refine ⟨K, fun k hk => ?_⟩
  by_contra h
  exact absurd (((iter_strictMono hφ).monotone (le_of_not_ge h)).trans_lt hk) (not_lt.2 hK)

lemma le_N (hφ : Growth φ τ0) {V : ℝ} {k : ℕ} (h : φ^[k] τ0 < V) : k ≤ N φ τ0 V :=
  le_csSup (N_bdd hφ V) h

lemma lt_of_le_N (hφ : Growth φ τ0) {V : ℝ} {k : ℕ} (hk : 0 < k) (h : k ≤ N φ τ0 V) :
    φ^[k] τ0 < V := by
  have hne : {k | φ^[k] τ0 < V}.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    simp only [N, h0, csSup_empty, bot_eq_zero'] at h; omega
  exact ((iter_strictMono hφ).monotone h).trans_lt (Nat.sSup_mem hne (N_bdd hφ V))

/-- `N = 0` if `V ≤ τ₀`. -/
lemma N_zero (hφ : Growth φ τ0) {V : ℝ} (h : V ≤ τ0) : N φ τ0 V = 0 := by
  by_contra h0
  exact absurd (lt_of_le_N hφ (Nat.pos_of_ne_zero h0) le_rfl) (not_lt.2 (h.trans (iter_ge hφ _)))

/-- Charge `φ^k(τ₀)` after `k-1` entry periods. -/
def ratchet (φ : ℝ → ℝ) (τ0 : ℝ) : Rule := fun l => φ^[l.count true + 1] τ0

lemma ratchet_count (hφ : Growth φ τ0) {V : ℝ} {v : ℕ → ℝ} {e : ℕ → Bool} (hv : ∀ t, v t ≤ V)
    (he : NoLoss (ratchet φ τ0) v e) (t : ℕ) : (hist e t).count true ≤ N φ τ0 V := by
  induction t with
  | zero => simp [hist]
  | succ t ih =>
    cases h : e t with
    | false => simpa [hist, h] using ih
    | true =>
      have := le_N hφ ((he t h).trans_le (hv t))
      simpa [hist, h] using this

lemma count_eq (e : ℕ → Bool) (t : ℕ) :
    (hist e t).count true = ((Finset.range t).filter fun j => e j = true).card := by
  induction t with
  | zero => simp [hist]
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    cases h : e t <;> simp [hist, h, ih]

/-- **prop:wid_ratchet (i)**, number of entry periods over the infinite horizon. -/
theorem ratchet_entries (hφ : Growth φ τ0) {V : ℝ} {v : ℕ → ℝ} {e : ℕ → Bool}
    (hv : ∀ t, v t ≤ V) (he : NoLoss (ratchet φ τ0) v e) :
    {t | e t = true}.encard ≤ N φ τ0 V := by
  by_contra h
  push Not at h
  obtain ⟨s, hs, hc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have hfin : s.Finite := Set.finite_of_encard_eq_coe (k := N φ τ0 V + 1) (by simpa using hc)
  obtain ⟨T, hT⟩ := hfin.bddAbove
  have h1 := ratchet_count hφ hv he (T + 1)
  rw [count_eq] at h1
  have h2 : hfin.toFinset ⊆ (Finset.range (T + 1)).filter fun j => e j = true := fun j hj => by
    have hj' := hfin.mem_toFinset.1 hj
    simpa using ⟨hT hj', hs hj'⟩
  have h3 := Finset.card_le_card h2
  rw [hfin.encard_eq_coe_toFinset_card] at hc
  have : hfin.toFinset.card = N φ τ0 V + 1 := by exact_mod_cast hc
  omega

/-- **prop:wid_ratchet (i)**, the rule has peak bound `φ`. -/
theorem ratchet_peak (hφ : Growth φ τ0) : PeakBound (ratchet φ τ0) φ τ0 := by
  intro V v e hv he t
  have h := ratchet_count hφ hv he t
  unfold ratchet
  rw [Function.iterate_succ_apply']
  refine hφ.mono (iter_ge hφ _) (mem_Ici.2 (le_max_right _ _)) ?_
  rcases Nat.eq_zero_or_pos ((hist e t).count true) with h0 | h0
  · rw [h0]; exact le_max_right _ _
  · exact (lt_of_le_N hφ h0 h).le.trans (le_max_left _ _)

/-- The ratchet never lowers the rate. -/
theorem ratchet_mono (hφ : Growth φ τ0) (e : ℕ → Bool) :
    Monotone fun t => ratchet φ τ0 (hist e t) := by
  refine monotone_nat_of_le_succ fun t => (iter_strictMono hφ).monotone ?_
  cases h : e t <;> simp [hist, h]

/-- As long as the all-entry rates stay below `V`, every period is an entry period. -/
lemma rec_const {R : Rule} {V : ℝ} {k : ℕ} (h : ∀ j < k, R (List.replicate j true) < V) :
    ∀ j ≤ k, rec R (fun _ => V) j = List.replicate j true := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [rec, ih (by omega), List.replicate_succ]
    simp [h j (by omega)]

/-- **prop:wid_ratchet (ii)**.  If the rates along every constant rational sequence respect the
peak bound, then along the constant sequence `V` the first `N φ τ₀ V` periods are entry periods,
the `k`-th at a rate at most `φ^k(τ₀)`. -/
theorem peak_lower (hφ : Growth φ τ0) {R : Rule}
    (hR : ∀ (q : ℚ) (t : ℕ), R (rec R (fun _ => (q : ℝ)) t) ≤ φ (max (q : ℝ) τ0)) (V : ℝ) :
    ∀ k < N φ τ0 V, ent R (fun _ => V) k = true ∧
      R (rec R (fun _ => V) k) ≤ φ^[k + 1] τ0 := by
  have key : ∀ k, R (List.replicate k true) ≤ φ^[k + 1] τ0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [Function.iterate_succ_apply']
      set m := φ^[k] τ0
      have hm : τ0 ≤ m := iter_ge hφ k
      have hq : ∀ q : ℚ, m < q → R (List.replicate k true) ≤ φ q := fun q hq => by
        have h1 : ∀ j < k, R (List.replicate j true) < (q : ℝ) := fun j hj =>
          ((ih j hj).trans ((iter_strictMono hφ).monotone hj)).trans_lt hq
        have h2 := hR q k
        rwa [rec_const h1 k le_rfl, max_eq_left (hm.trans hq.le)] at h2
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hφ.rcont m hm) ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right m hδ)
      have h3 := hd (mem_Ici.2 hq1.le) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h3
      linarith [hq q hq1]
  intro k hk
  have h1 : ∀ j < N φ τ0 V, R (List.replicate j true) < V := fun j hj =>
    (key j).trans_lt (lt_of_le_N hφ (Nat.succ_pos j) hj)
  have h2 := rec_const h1 k hk.le
  exact ⟨by simp [ent, h2, h1 k hk], by rw [h2]; exact key k⟩

/-- A rule with peak bound `φ` satisfies the hypothesis of `peak_lower`. -/
lemma PeakBound.const {R : Rule} (hR : PeakBound R φ τ0) (V : ℝ) (t : ℕ) :
    R (rec R (fun _ => V) t) ≤ φ (max V τ0) := by
  have := hR V (fun _ => V) (ent R fun _ => V) (fun _ => le_rfl) (noLoss_ent _ _) t
  rwa [hist_ent] at this

lemma le_encard_of {e : ℕ → Bool} {n : ℕ} (h : ∀ k < n, e k = true) :
    (n : ℕ∞) ≤ {t | e t = true}.encard := by
  have h1 : (↑(Finset.range n) : Set ℕ) ⊆ {t | e t = true} := fun k hk => h k (by simpa using hk)
  have h2 := Set.encard_le_encard h1
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h2

/-- **prop:wid_ratchet (ii)** as printed: at least `N φ τ₀ V` entry periods. -/
theorem peak_lower_count (hφ : Growth φ τ0) {R : Rule} (hR : PeakBound R φ τ0) (V : ℝ) :
    (N φ τ0 V : ℕ∞) ≤ {t | ent R (fun _ => V) t = true}.encard :=
  le_encard_of fun k hk => (peak_lower hφ (fun q t => hR.const q t) V k hk).1

/-- The ratchet attains the bound exactly on constant sequences. -/
theorem ratchet_exact (hφ : Growth φ τ0) (V : ℝ) :
    {t | ent (ratchet φ τ0) (fun _ => V) t = true}.encard = N φ τ0 V :=
  le_antisymm (ratchet_entries hφ (fun _ => le_rfl) (noLoss_ent _ _))
    (peak_lower_count hφ (ratchet_peak hφ) V)

/-- **prop:wid_ratchet (ii)**, randomized rules: `R ω` is the rule drawn. -/
theorem peak_lower_random (hφ : Growth φ τ0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → Rule}
    (hR : ∀ V : ℝ, ∀ᵐ ω ∂P, ∀ t, R ω (rec (R ω) (fun _ => V) t) ≤ φ (max V τ0)) :
    ∀ᵐ ω ∂P, ∀ V, (N φ τ0 V : ℕ∞) ≤ {t | ent (R ω) (fun _ => V) t = true}.encard := by
  filter_upwards [ae_all_iff.2 fun q : ℚ => hR q] with ω h V
  exact le_encard_of fun k hk => (peak_lower hφ h V k hk).1

end

/-- **prop:wid_ratchet (ii)**, last sentence: no rule has a bound that holds for all `V`. -/
theorem no_uniform_bound (R : Rule) (n : ℕ) :
    ∃ V, (n : ℕ∞) ≤ {t | ent R (fun _ => V) t = true}.encard := by
  set V := 1 + ∑ k ∈ Finset.range n, |R (List.replicate k true)|
  have h : ∀ k < n, R (List.replicate k true) < V := fun k hk => by
    have := Finset.single_le_sum (f := fun k => |R (List.replicate k true)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hk)
    linarith [le_abs_self (R (List.replicate k true))]
  exact ⟨V, le_encard_of fun k hk => by simp [ent, rec_const h k hk.le, h k hk]⟩

/-- The same sentence for randomized rules: no `n` bounds the entries almost surely for every `V`. -/
theorem no_uniform_bound_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NeZero P]
    (R : Ω → Rule) (n : ℕ) :
    ¬ ∀ V : ℝ, ∀ᵐ ω ∂P, {t | ent (R ω) (fun _ => V) t = true}.encard ≤ n := by
  intro h
  obtain ⟨ω, hω⟩ := (ae_all_iff.2 fun q : ℕ => h q).exists
  obtain ⟨q, hq⟩ := exists_nat_gt (∑ k ∈ Finset.range (n+1), |R ω (List.replicate k true)|)
  have h1 : ∀ k < n+1, R ω (List.replicate k true) < q := fun k hk => by
    have := Finset.single_le_sum (f := fun k => |R ω (List.replicate k true)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hk)
    linarith [le_abs_self (R ω (List.replicate k true))]
  have h2 : ((n+1 : ℕ) : ℕ∞) ≤ _ := le_encard_of (e := ent (R ω) fun _ => (q:ℝ)) (n := n+1)
    fun k hk => by simp [ent, rec_const h1 k hk.le, h1 k hk]
  have h3 := h2.trans (hω q)
  have : n + 1 ≤ n := by exact_mod_cast h3
  omega

/-- A push of the rate above `V` with volume at least `x₀` costs at least `(r - V) x₀`. -/
theorem push_cost {V r x x0 : ℝ} (hr : V ≤ r) (hx : x0 ≤ x) : (V - r) * x ≤ -((r - V) * x0) := by
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hr)]

/-! ## Overshoot by a factor -/

lemma growth_mul {ρ τ0 : ℝ} (hρ : 1 < ρ) (h0 : 0 < τ0) : Growth (fun x => ρ * x) τ0 where
  mono := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by linarith)
  rcont := fun _ _ => (continuous_const.mul continuous_id).continuousWithinAt
  gt := fun x hx => by nlinarith
  top := by
    simp only [mul_left_iterate]
    exact (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const h0

/-- Overshoot factor `ρ` and `V > τ₀`: exactly `⌈log_ρ (V/τ₀)⌉ - 1`. -/
theorem N_geometric {ρ τ0 V : ℝ} (hρ : 1 < ρ) (h0 : 0 < τ0) (hV : τ0 < V) :
    N (fun x => ρ * x) τ0 V = ⌈Real.logb ρ (V / τ0)⌉₊ - 1 := by
  have hL : 0 < Real.logb ρ (V / τ0) := Real.logb_pos hρ ((one_lt_div h0).2 hV)
  have hiff : ∀ k : ℕ, (fun x => ρ * x)^[k] τ0 < V ↔ k < ⌈Real.logb ρ (V / τ0)⌉₊ := fun k => by
    rw [Nat.lt_ceil, Real.lt_logb_iff_rpow_lt hρ (div_pos (h0.trans hV) h0), Real.rpow_natCast,
      lt_div_iff₀ h0, mul_left_iterate]
  have hpos : 0 < ⌈Real.logb ρ (V / τ0)⌉₊ := Nat.ceil_pos.2 hL
  refine le_antisymm ?_ (le_N (growth_mul hρ h0) ((hiff _).2 (by omega)))
  rcases Nat.eq_zero_or_pos (N (fun x => ρ * x) τ0 V) with h | h
  · omega
  · have := (hiff _).1 (lt_of_le_N (growth_mul hρ h0) h le_rfl); omega

/-! ## thm:wid_search (i) -/

/-- Under the constant `V` the first period without entry has index `n` (from `0`). -/
def Search (R : Rule) (V : ℝ) (n : ℕ) : Prop :=
  (∀ j < n, R (rec R (fun _ => V) j) < V) ∧ V ≤ R (rec R (fun _ => V) n)

/-- `S(V)`: `n` entry periods at `h`, then one period without entry. -/
noncomputable def cost (R : Rule) (α h V : ℝ) (n : ℕ) : ℝ :=
  n * h + α / 2 * (R (rec R (fun _ => V) n) ^ 2 - V ^ 2)

lemma search_unique {R : Rule} {V : ℝ} {n m : ℕ} (h : Search R V n) (h' : Search R V m) :
    n = m := by
  rcases lt_trichotomy n m with c | c | c
  · exact absurd (h'.1 n c) (not_lt.2 h.2)
  · exact c
  · exact absurd (h.1 m c) (not_lt.2 h'.2)

lemma rec_search {R : Rule} {V : ℝ} {n : ℕ} (h : ∀ j < n, R (rec R (fun _ => V) j) < V) :
    ∀ j ≤ n, rec R (fun _ => V) j = List.replicate j true := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have h1 := h j (by omega)
    rw [ih (by omega)] at h1
    rw [rec, ih (by omega), List.replicate_succ]; simp [h1]

/-- The search only involves the rates `r j` charged after `j` entry periods in a row. -/
lemma search_iff {R : Rule} {V : ℝ} {n : ℕ} :
    Search R V n ↔ (∀ j < n, R (List.replicate j true) < V) ∧ V ≤ R (List.replicate n true) := by
  constructor
  · intro h
    have e := rec_search h.1
    exact ⟨fun j hj => e j hj.le ▸ h.1 j hj, e n le_rfl ▸ h.2⟩
  · intro h
    have e := rec_const h.1
    exact ⟨fun j hj => (e j hj.le).symm ▸ h.1 j hj, (e n le_rfl).symm ▸ h.2⟩

lemma cost_eq {R : Rule} {α h V : ℝ} {n : ℕ} (hS : Search R V n) :
    cost R α h V n = n * h + α / 2 * (R (List.replicate n true) ^ 2 - V ^ 2) := by
  unfold cost; rw [rec_search hS.1 n le_rfl]

/-- Raise the rate in equal steps: `d, 2d, 3d, …`. -/
def ladder (d : ℝ) : Rule := fun l => (l.count true + 1) * d

lemma ladder_rate (d : ℝ) (n : ℕ) : ladder d (List.replicate n true) = (n + 1) * d := by
  simp [ladder]

/-- `s = √(h/α)`: `α s = √(αh)` and `√(αh) s = h`. -/
lemma scale {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    0 < √(h / α) ∧ α * √(h / α) = √(α * h) ∧ √(α * h) * √(h / α) = h := by
  have hs : 0 < √(h / α) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(h / α) ^ 2 = h / α := Real.sq_sqrt (by positivity)
  have h1 : α * √(h / α) = √(α * h) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), eq_comm]
    calc α * √(h / α) * (α * √(h / α)) = α ^ 2 * √(h / α) ^ 2 := by ring
      _ = α * h := by rw [h2]; field_simp
  refine ⟨hs, h1, ?_⟩
  rw [← h1, mul_assoc, ← pow_two, h2]; field_simp

lemma ladder_search {d V : ℝ} (hd : 0 < d) {n : ℕ} (h1 : n * d < V) (h2 : V ≤ (n + 1) * d) :
    Search (ladder d) V n := by
  refine search_iff.2 ⟨fun j hj => ?_, by rw [ladder_rate]; exact h2⟩
  rw [ladder_rate]
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  nlinarith

/-- Ladder of step `c √(h/α)`: search cost at most `(c + 1/c) V √(αh) + c² h/2`. -/
theorem ladder_bound {α h c V : ℝ} (hα : 0 < α) (hh : 0 < h) (hc : 0 < c) (hV : 0 < V) :
    ∃ n, Search (ladder (c * √(h / α))) V n ∧
      cost (ladder (c * √(h / α))) α h V n ≤ (c + 1 / c) * V * √(α * h) + c ^ 2 * h / 2 := by
  obtain ⟨hs, h1, h2⟩ := scale hα hh
  set s := √(h / α)
  set q := √(α * h)
  have hd : 0 < c * s := by positivity
  have hpos : 0 < ⌈V / (c * s)⌉₊ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨n, hn⟩ : ∃ n, ⌈V / (c * s)⌉₊ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have a1 : n * (c * s) < V := by
    rw [← lt_div_iff₀ hd]; exact Nat.lt_ceil.1 (by omega)
  have a2 : V ≤ (n + 1) * (c * s) := by
    rw [← div_le_iff₀ hd]; exact_mod_cast hn ▸ Nat.le_ceil (V / (c * s))
  have hS := ladder_search hd a1 a2
  refine ⟨n, hS, ?_⟩
  rw [cost_eq hS, ladder_rate]
  have hq : 0 < q := by rw [← h1]; positivity
  have b1 : n * h ≤ 1 / c * V * q := by
    have : n * h = 1 / c * (n * (c * s)) * q := by rw [← h2]; field_simp
    rw [this]; gcongr
  have b2 : ((n + 1) * (c * s)) ^ 2 ≤ (V + c * s) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have b3 : α / 2 * ((V + c * s) ^ 2 - V ^ 2) = c * V * q + c ^ 2 * h / 2 := by
    rw [← h2, ← h1]; ring
  nlinarith [mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ α / 2)]

/-- **thm:wid_search (i)**, the printed ladder: `S(V) ≤ 2 V √(αh) + h/2`. -/
theorem ladder_unit {α h V : ℝ} (hα : 0 < α) (hh : 0 < h) (hV : 0 < V) :
    ∃ n, Search (ladder √(h / α)) V n ∧
      cost (ladder √(h / α)) α h V n ≤ 2 * V * √(α * h) + h / 2 := by
  have := ladder_bound hα hh one_pos hV
  norm_num at this ⊢; exact this

/-- The bound of `ladder_bound` is exact just above every rung `k c √(h/α)`. -/
theorem ladder_sharp {α h c ε : ℝ} (hα : 0 < α) (hh : 0 < h) (hc : 0 < c) (hε : 0 < ε) (k : ℕ) :
    ∃ V, k * (c * √(h / α)) < V ∧ V < k * (c * √(h / α)) + ε ∧
      Search (ladder (c * √(h / α))) V k ∧
      (c + 1 / c) * V * √(α * h) + c ^ 2 * h / 2 - ε < cost (ladder (c * √(h / α))) α h V k := by
  obtain ⟨hs, h1, h2⟩ := scale hα hh
  set s := √(h / α)
  set q := √(α * h)
  have hd : 0 < c * s := by positivity
  set V0 := k * (c * s) with hV0
  have hcont : Continuous fun V : ℝ => k * h + α / 2 * (((k + 1) * (c * s)) ^ 2 - V ^ 2) -
      ((c + 1 / c) * V * q + c ^ 2 * h / 2 - ε) := by fun_prop
  have h0 : 0 < k * h + α / 2 * (((k + 1) * (c * s)) ^ 2 - V0 ^ 2) -
      ((c + 1 / c) * V0 * q + c ^ 2 * h / 2 - ε) := by
    have : k * h + α / 2 * (((k + 1) * (c * s)) ^ 2 - V0 ^ 2) -
      ((c + 1 / c) * V0 * q + c ^ 2 * h / 2 - ε) = ε := by
      rw [hV0, ← h2, ← h1]; field_simp; ring
    rw [this]; exact hε
  have e1 := (hcont.continuousAt (x := V0)).eventually (lt_mem_nhds h0)
  have e2 : ∀ᶠ V in 𝓝 V0, V < V0 + ε := gt_mem_nhds (by linarith)
  have e3 : ∀ᶠ V in 𝓝 V0, V < V0 + c * s := gt_mem_nhds (by linarith)
  obtain ⟨V, ⟨⟨a, b⟩, d⟩, hgt⟩ :=
    ((((e1.and e2).and e3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi V0 ∈ 𝓝[>] V0)).exists
  have hS := ladder_search hd (n := k) hgt (by rw [add_mul, one_mul]; exact d.le)
  refine ⟨V, hgt, b, hS, ?_⟩
  rw [cost_eq hS, ladder_rate]; linarith

/-- `c + 1/c ≥ 2`, with equality only at `c = 1`. -/
theorem step_constant {c : ℝ} (hc : 0 < c) : 2 ≤ c + 1 / c ∧ (c + 1 / c = 2 ↔ c = 1) := by
  have h : c + 1 / c - 2 = (c - 1) ^ 2 / c := by field_simp; ring
  have h2 : 0 ≤ (c - 1) ^ 2 / c := by positivity
  refine ⟨by linarith, fun h3 => ?_, fun h3 => by rw [h3]; norm_num⟩
  have h4 : (c - 1) ^ 2 / c = 0 := by linarith
  have h5 : (c - 1) ^ 2 = 0 := by simpa [hc.ne'] using h4
  nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]

/-- The increasing sequence of record rates cannot satisfy the cost bound with `η < 2`. -/
lemma records_false {η : ℝ} (hη : η < 2) (r : ℕ → ℝ) (h0 : 1 ≤ r 0) (hm : ∀ j, r j < r (j + 1))
    (hc : ∀ j : ℕ, j + (r (j + 1) ^ 2 - r j ^ 2) / 2 ≤ η * r j) : False := by
  have hpos : ∀ j, 1 ≤ r j := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => exact ih.trans (hm j).le
  have hstep : ∀ j : ℕ, r (j + 1) - r j ≤ η - j / r j := fun j => by
    have hp : 0 < r j := by linarith [hpos j]
    have e : (j : ℝ) = j / r j * r j := by field_simp
    have := hc j
    rw [e] at this
    have h3 : (r (j + 1) - r j) * r j ≤ (η - j / r j) * r j := by
      nlinarith [sq_nonneg (r (j + 1) - r j)]
    exact le_of_mul_le_mul_right h3 hp
  have hη0 : 0 < η := by have := hstep 0; have := hm 0; simp at *; linarith
  have hlin : ∀ j : ℕ, r j ≤ r 0 + η * j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep j
      have h2 : 0 ≤ (j : ℝ) / r j := div_nonneg (Nat.cast_nonneg _) (by linarith [hpos j])
      push_cast; linarith
  set K := (1 - η ^ 2 / 4) / (r 0 + η) with hK
  have hK0 : 0 < K := div_pos (by nlinarith) (by linarith)
  have hf : ∀ j : ℕ, K * (1 / ((j : ℝ) + 1)) ≤ ((j + 1 : ℕ) : ℝ) / r (j + 1) - j / r j := by
    intro j
    have hp : 0 < r j := by linarith [hpos j]
    have hp' : 0 < r (j + 1) := by linarith [hpos (j + 1)]
    set f := (j : ℝ) / r j with hfdef
    have hfj : (j : ℝ) = f * r j := by rw [hfdef]; field_simp
    have h1 := hstep j
    have h2 := hlin (j + 1)
    have hf0 : 0 ≤ f := div_nonneg (Nat.cast_nonneg _) hp.le
    have e : ((j + 1 : ℕ) : ℝ) / r (j + 1) - f = ((j : ℝ) + 1 - f * r (j + 1)) / r (j + 1) := by
      push_cast; field_simp
    rw [e]
    have hnum : 1 - η ^ 2 / 4 ≤ (j : ℝ) + 1 - f * r (j + 1) := by
      nlinarith [sq_nonneg (f - η / 2), mul_le_mul_of_nonneg_left h1 hf0]
    have hden : r (j + 1) ≤ (r 0 + η) * ((j : ℝ) + 1) := by
      push_cast at h2
      nlinarith [mul_nonneg (by linarith : 0 ≤ r 0) (Nat.cast_nonneg (α := ℝ) j)]
    have hnp : 0 < 1 - η ^ 2 / 4 := by nlinarith
    calc K * (1 / ((j : ℝ) + 1)) = (1 - η ^ 2 / 4) / ((r 0 + η) * ((j : ℝ) + 1)) := by
          rw [hK]; field_simp
      _ ≤ (1 - η ^ 2 / 4) / r (j + 1) := div_le_div_of_nonneg_left hnp.le hp' hden
      _ ≤ _ := by gcongr
  have hsum : ∀ n : ℕ, K * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ≤ n / r n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hf n]
  obtain ⟨n, hn⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    hK0).eventually_ge_atTop η).exists
  have h1 := hstep n
  have h2 := hsum n
  linarith [hm n]

/-- **thm:wid_search (i)**: for no `η < 2` does a deterministic rule reach
`S(V) ≤ η V √(αh)` for all large `V`. -/
theorem no_better_constant {α h η : ℝ} (hα : 0 < α) (hh : 0 < h) (hη : η < 2) (R : Rule) :
    ¬ ∃ V0, ∀ V, V0 ≤ V → ∃ n, Search R V n ∧ cost R α h V n ≤ η * V * √(α * h) := by
  rintro ⟨V0, H⟩
  obtain ⟨hs, h1, h2⟩ := scale hα hh
  set s := √(h / α)
  set q := √(α * h)
  -- normalised rates
  set u : ℕ → ℝ := fun j => R (List.replicate j true) / s with hu
  have H' : ∀ W, max (V0 / s) 1 ≤ W → ∃ n, (∀ j < n, u j < W) ∧ W ≤ u n ∧
      n + (u n ^ 2 - W ^ 2) / 2 ≤ η * W := by
    intro W hW
    obtain ⟨n, hS, hc⟩ := H (W * s) ((div_le_iff₀ hs).1 ((le_max_left _ _).trans hW))
    rw [cost_eq hS] at hc
    obtain ⟨a, b⟩ := search_iff.1 hS
    refine ⟨n, fun j hj => (div_lt_iff₀ hs).2 (a j hj), (le_div_iff₀ hs).2 b, ?_⟩
    have e : R (List.replicate n true) = u n * s := by simp only [hu]; field_simp
    rw [e] at hc
    have e2 : n * h + α / 2 * ((u n * s) ^ 2 - (W * s) ^ 2) =
        (n + (u n ^ 2 - W ^ 2) / 2) * h := by rw [← h2, ← h1]; ring
    have e3 : η * (W * s) * q = η * W * h := by rw [← h2]; ring
    rw [e2, e3] at hc
    exact le_of_mul_le_mul_right hc hh
  -- next record above `x`
  have next : ∀ x, max (V0 / s) 1 ≤ x → ∃ m, (∀ j < m, u j ≤ x) ∧ x < u m ∧
      m + (u m ^ 2 - x ^ 2) / 2 ≤ η * x := by
    intro x hx
    have hex : ∃ m, x < u m := by
      obtain ⟨n, _, hn, _⟩ := H' (x + 1) (by linarith)
      exact ⟨n, by linarith⟩
    classical
    refine ⟨Nat.find hex, fun j hj => not_lt.1 (Nat.find_min hex hj), Nat.find_spec hex, ?_⟩
    set m := Nat.find hex
    have hm : x < u m := Nat.find_spec hex
    have hW : ∀ W ∈ Ioo x (u m), m + (u m ^ 2 - W ^ 2) / 2 ≤ η * W := by
      intro W hW
      obtain ⟨n, a, b, c⟩ := H' W (hx.trans hW.1.le)
      have : n = m := by
        rcases lt_trichotomy n m with l | l | l
        · exact absurd (not_lt.1 (Nat.find_min hex l)) (not_le.2 (hW.1.trans_le b))
        · exact l
        · exact absurd (a m l) (not_lt.2 hW.2.le)
      rwa [this] at c
    have t1 : Tendsto (fun W : ℝ => (m : ℝ) + (u m ^ 2 - W ^ 2) / 2) (𝓝[>] x)
        (𝓝 (m + (u m ^ 2 - x ^ 2) / 2)) :=
      ((by fun_prop : Continuous fun W : ℝ => (m : ℝ) + (u m ^ 2 - W ^ 2) / 2).tendsto x).mono_left
        nhdsWithin_le_nhds
    have t2 : Tendsto (fun W : ℝ => η * W) (𝓝[>] x) (𝓝 (η * x)) :=
      ((by fun_prop : Continuous fun W : ℝ => η * W).tendsto x).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto t1 t2 (by
      filter_upwards [Ioo_mem_nhdsGT hm] with W h using hW W h)
  -- the sequence of records
  choose! idx i1 i2 i3 using next
  set x0 := max (V0 / s) 1
  let rr : ℕ → ℝ := fun j => (fun x => u (idx x))^[j] x0
  have rs : ∀ j, rr (j + 1) = u (idx (rr j)) := fun j => Function.iterate_succ_apply' _ _ _
  have rge : ∀ j, x0 ≤ rr j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [rs]; exact ih.trans (i2 _ ih).le
  have rlt : ∀ j, rr j < rr (j + 1) := fun j => by rw [rs]; exact i2 _ (rge j)
  have hidx : ∀ j, j ≤ idx (rr j) := fun j => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      refine Nat.succ_le_of_lt (ih.trans_lt ?_)
      by_contra hle
      have h3 := i2 _ (rge (j + 1))
      rcases (not_lt.1 hle).lt_or_eq with l | l
      · have h4 := i1 _ (rge j) _ l
        linarith [rlt j]
      · rw [l, ← rs] at h3; exact lt_irrefl _ h3
  refine records_false hη rr (le_max_right _ _) rlt fun j => ?_
  have h3 := i3 _ (rge j)
  rw [← rs] at h3
  have h4 : (j : ℝ) ≤ idx (rr j) := by exact_mod_cast hidx j
  linarith

/-- Multiply the rate by a fixed factor: `r₀ρ, r₀ρ², …`. -/
noncomputable def geometric (r0 ρ : ℝ) : Rule := fun l => r0 * ρ ^ (l.count true + 1)

/-- **thm:wid_search (i)**, last sentence: the search cost of a geometric rule is of order `V²`
along a sequence `V → ∞`, and at most of that order for all `V ≥ max 1 r₀`. -/
theorem geometric_order {α h r0 ρ : ℝ} (hα : 0 < α) (hh : 0 < h) (hr : 0 < r0) (hρ : 1 < ρ) :
    (∃ c > 0, ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
      ∀ k, ∃ n, Search (geometric r0 ρ) (v k) n ∧ c * v k ^ 2 ≤ cost (geometric r0 ρ) α h (v k) n) ∧
    ∃ C, ∀ V, max 1 r0 ≤ V → ∃ n, Search (geometric r0 ρ) V n ∧
      cost (geometric r0 ρ) α h V n ≤ C * V ^ 2 := by
  have rate : ∀ n, geometric r0 ρ (List.replicate n true) = r0 * ρ ^ (n + 1) := fun n => by
    simp [geometric]
  have hρ0 : 0 < ρ := by linarith
  have sm : StrictMono fun n : ℕ => r0 * ρ ^ n := fun a b hab =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρ hab) hr
  have srch : ∀ {V : ℝ} {n : ℕ}, r0 * ρ ^ n < V → V ≤ r0 * ρ ^ (n + 1) →
      Search (geometric r0 ρ) V n := fun {V n} a b => by
    refine search_iff.2 ⟨fun j hj => ?_, by rw [rate]; exact b⟩
    rw [rate]; exact (sm.monotone (Nat.succ_le_of_lt hj)).trans_lt a
  have ttop : Tendsto (fun n : ℕ => r0 * ρ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hr
  constructor
  · set m := (1 + ρ) / 2 with hm
    have hm1 : 1 < m := by rw [hm]; linarith
    have hm2 : m < ρ := by rw [hm]; linarith
    refine ⟨α / 2 * (ρ ^ 2 - m ^ 2) / m ^ 2, by
      have : 0 < ρ ^ 2 - m ^ 2 := by nlinarith
      positivity, fun k => r0 * ρ ^ k * m, ttop.atTop_mul_const (by linarith), fun k => ?_⟩
    have hp : 0 < r0 * ρ ^ k := by positivity
    have hS : Search (geometric r0 ρ) (r0 * ρ ^ k * m) k :=
      srch (by nlinarith) (by rw [pow_succ]; nlinarith)
    refine ⟨k, hS, ?_⟩
    rw [cost_eq hS, rate]
    have e : α / 2 * (ρ ^ 2 - m ^ 2) / m ^ 2 * (r0 * ρ ^ k * m) ^ 2 =
        α / 2 * ((r0 * ρ ^ (k + 1)) ^ 2 - (r0 * ρ ^ k * m) ^ 2) := by
      have : m ≠ 0 := by linarith
      field_simp
      ring
    rw [e]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
  · refine ⟨h / (r0 * (ρ - 1)) + α / 2 * (ρ ^ 2 - 1), fun V hV => ?_⟩
    have hV1 : 1 ≤ V := (le_max_left _ _).trans hV
    have hV2 : r0 ≤ V := (le_max_right _ _).trans hV
    classical
    have hex : ∃ n, V ≤ r0 * ρ ^ (n + 1) :=
      ((ttop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop V).exists
    set n := Nat.find hex
    have a2 : V ≤ r0 * ρ ^ (n + 1) := Nat.find_spec hex
    have a1 : n = 0 ∨ r0 * ρ ^ n < V := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · right
        have := Nat.find_min hex (m := n - 1) (by omega)
        rwa [Nat.sub_add_cancel h0, not_le] at this
    have a3 : r0 * ρ ^ n ≤ V := by
      rcases a1 with h0 | h0
      · rw [h0]; simpa using hV2
      · exact h0.le
    have hS : Search (geometric r0 ρ) V n := by
      rcases a1 with h0 | h0
      · refine search_iff.2 ⟨fun j hj => by omega, by rw [rate]; exact a2⟩
      · exact srch h0 a2
    refine ⟨n, hS, ?_⟩
    rw [cost_eq hS, rate]
    have b1 : (n : ℝ) * (ρ - 1) ≤ ρ ^ n := by
      have := one_add_mul_le_pow (a := ρ - 1) (by linarith) n
      rw [add_sub_cancel] at this; linarith
    have hd : 0 < r0 * (ρ - 1) := mul_pos hr (by linarith)
    have b2 : (n : ℝ) ≤ V ^ 2 / (r0 * (ρ - 1)) := by
      rw [le_div_iff₀ hd]
      calc (n : ℝ) * (r0 * (ρ - 1)) = r0 * (n * (ρ - 1)) := by ring
        _ ≤ r0 * ρ ^ n := mul_le_mul_of_nonneg_left b1 hr.le
        _ ≤ V := a3
        _ ≤ V ^ 2 := by nlinarith
    have b3 : (r0 * ρ ^ (n + 1)) ^ 2 ≤ (ρ * V) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [pow_succ]; nlinarith
    calc (n : ℝ) * h + α / 2 * ((r0 * ρ ^ (n + 1)) ^ 2 - V ^ 2)
        ≤ V ^ 2 / (r0 * (ρ - 1)) * h + α / 2 * ((ρ * V) ^ 2 - V ^ 2) := by gcongr
      _ = _ := by ring

/-! ## prop:wid_cert -/

section Cert
open scoped ENNReal
open ProbabilityTheory

/-- `(1-δ) Q + δ Dirac_M`. -/
noncomputable def contam (Q : Measure ℝ) (δ : ℝ≥0∞) (M : ℝ) : Measure ℝ :=
  (1 - δ) • Q + δ • Measure.dirac M

/-- `(1-δ)ⁿ` times the law of the first `n` draws under `Q` is below that under `Q'`. -/
lemma pow_pi_le {Q Q' : Measure ℝ} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {δ : ℝ≥0∞}
    (h : ∀ T, (1 - δ) * Q T ≤ Q' T) (n : ℕ) :
    (1 - δ) ^ n • Measure.pi (fun _ : Fin n => Q) ≤ Measure.pi (fun _ : Fin n => Q') := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  induction n with
  | zero => simp only [pow_zero, one_mul]; rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e := fun (ν : Measure ℝ) [IsProbabilityMeasure ν] =>
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0)
    set φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hT : MeasurableSet (φ.symm ⁻¹' S) := φ.symm.measurable hS
    have hb : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Measure.pi (fun _ : Fin (n + 1) => ν) S =
          ∫⁻ x, Measure.pi (fun _ : Fin n => ν) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂ν := by
      intro ν _
      have h1 := (e ν).measure_preimage hT.nullMeasurableSet
      have h2 : φ ⁻¹' (φ.symm ⁻¹' S) = S := by rw [← preimage_comp]; simp
      rw [h2] at h1
      rw [h1, Measure.prod_apply hT]
    rw [hb Q, hb Q']
    calc (1 - δ) ^ (n + 1) * ∫⁻ x, Measure.pi (fun _ : Fin n => Q) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q
        = (1 - δ) * ∫⁻ x, (1 - δ) ^ n *
            Measure.pi (fun _ : Fin n => Q) (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q := by
          rw [lintegral_const_mul _ (measurable_measure_prodMk_left hT)]; ring
      _ ≤ (1 - δ) * ∫⁻ x, Measure.pi (fun _ : Fin n => Q') (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂Q := by
          gcongr with x; exact ih _ (measurable_prodMk_left hT)
      _ = ∫⁻ x, Measure.pi (fun _ : Fin n => Q') (Prod.mk x ⁻¹' (φ.symm ⁻¹' S)) ∂((1 - δ) • Q) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ _ := lintegral_mono' (Measure.le_iff'.2 fun T => by
          rw [Measure.smul_apply, smul_eq_mul]; exact h T) le_rfl

/-- A supervisor who sees every draw, may randomize (seed `ξ : Ξ`), and may announce at a time
`S ≤ ∞` the claim `v_t ≤ B` almost surely.  `adapted`: whether a claim was made by time `n`, and
which, depends only on the seed and the first `n` draws. -/
structure Claimer (Ξ : Type*) [MeasurableSpace Ξ] where
  S : Ξ → (ℕ → ℝ) → ℕ∞
  B : Ξ → (ℕ → ℝ) → ℝ
  meas : ∀ (n : ℕ) (M : ℝ), MeasurableSet {p : Ξ × (Fin n → ℝ) |
    S p.1 (fun i => if h : i < n then p.2 ⟨i, h⟩ else 0) ≤ n ∧
      B p.1 (fun i => if h : i < n then p.2 ⟨i, h⟩ else 0) < M}
  adapted : ∀ (n : ℕ) ξ x y, (∀ i < n, x i = y i) → S ξ x ≤ n → S ξ y ≤ n ∧ B ξ x = B ξ y

/-- The claim `B` is false under `Q`: `Q (v > B) > 0`. -/
def FalseClaim (Q : Measure ℝ) (b : ℝ) : Prop := Q (Ioi b) ≠ 0

/-- **prop:wid_cert**.  `𝒬` is closed under contamination by point masses.  If under every law of
the class a false claim has probability at most `α`, any claim has probability at most `α`.
Draws are i.i.d. `Q`, independent of the seed; probabilities are outer measures, so no
measurability of the whole event is asked for. -/
theorem never_certified {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (C : Claimer Ξ) (𝒬 : Set (Measure ℝ)) (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hcl : ∀ Q ∈ 𝒬, ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 → ∀ M : ℝ, 0 < M → contam Q δ M ∈ 𝒬)
    {α : ℝ≥0∞}
    (hα : ∀ Q ∈ 𝒬, ν.prod (Measure.infinitePi fun _ : ℕ => Q)
      {p | C.S p.1 p.2 ≠ ⊤ ∧ FalseClaim Q (C.B p.1 p.2)} ≤ α) :
    ∀ Q ∈ 𝒬, ν.prod (Measure.infinitePi fun _ : ℕ => Q) {p | C.S p.1 p.2 ≠ ⊤} ≤ α := by
  intro Q hQ
  have := hprob Q hQ
  -- the first `n` draws
  let π : (n : ℕ) → Ξ × (ℕ → ℝ) → Ξ × (Fin n → ℝ) := fun n p => (p.1, fun i => p.2 i)
  have hπ : ∀ n (Q : Measure ℝ) [IsProbabilityMeasure Q], MeasurePreserving (π n)
      (ν.prod (Measure.infinitePi fun _ : ℕ => Q)) (ν.prod (Measure.pi fun _ : Fin n => Q)) := by
    intro n Q _
    have h1 : MeasurePreserving (fun (x : ℕ → ℝ) (i : Fin n) => x i)
        (Measure.infinitePi fun _ : ℕ => Q) (Measure.pi fun _ : Fin n => Q) := by
      refine ⟨by fun_prop, ?_⟩
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have e : (fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' (Set.univ.pi s) =
          Set.pi (Finset.range n) fun i => if h : i < n then s ⟨i, h⟩ else univ := by
        ext x
        simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio]
        exact ⟨fun h i hi => by simpa [hi] using h ⟨i, hi⟩,
          fun h i => by simpa [i.2] using h i i.2⟩
      rw [e, Measure.infinitePi_pi _ (fun i hi => by
        have hi' := Finset.mem_range.1 hi
        simpa [hi'] using hs ⟨i, hi'⟩), Finset.prod_range]
      exact Finset.prod_congr rfl fun i _ => by simp
    exact (MeasurePreserving.id ν).prod h1
  let D : (n : ℕ) → ℝ → Set (Ξ × (Fin n → ℝ)) := fun n M => {p |
    C.S p.1 (fun i => if h : i < n then p.2 ⟨i, h⟩ else 0) ≤ n ∧
      C.B p.1 (fun i => if h : i < n then p.2 ⟨i, h⟩ else 0) < M}
  have hD : ∀ n M, π n ⁻¹' D n M = {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < M} := by
    intro n M; ext ⟨ξ, x⟩
    have hx : ∀ i < n, (fun i => if h : i < n then x (⟨i, h⟩ : Fin n) else 0) i = x i :=
      fun i hi => by simp [hi]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨c, d⟩ := C.adapted n ξ _ x hx a
      exact ⟨c, d ▸ b⟩
    · rintro ⟨a, b⟩
      obtain ⟨c, d⟩ := C.adapted n ξ x _ (fun i hi => (hx i hi).symm) a
      exact ⟨c, d ▸ b⟩
  -- fixed `n` and `M`
  have hnM : ∀ (n : ℕ) (M : ℝ), 0 < M →
      ν.prod (Measure.infinitePi fun _ : ℕ => Q) {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < M} ≤ α := by
    intro n M hM
    have hstep : ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 → (1 - δ) ^ n *
        ν.prod (Measure.infinitePi fun _ : ℕ => Q) {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < M} ≤ α := by
      intro δ h0 h1
      have hm := hcl Q hQ δ h0 h1 M hM
      have := hprob _ hm
      refine le_trans ?_ (hα _ hm)
      calc _ = (1 - δ) ^ n * ν.prod (Measure.pi fun _ : Fin n => Q) (D n M) := by
            rw [← hD, (hπ n Q).measure_preimage (C.meas n M).nullMeasurableSet]
        _ = ν.prod ((1 - δ) ^ n • Measure.pi fun _ : Fin n => Q) (D n M) := by
            rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul]
        _ ≤ ν.prod (Measure.pi fun _ : Fin n => contam Q δ M) (D n M) :=
            Measure.prod_mono le_rfl (pow_pi_le (fun T => by
              simp only [contam, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
              exact le_self_add) n) _
        _ = ν.prod (Measure.infinitePi fun _ : ℕ => contam Q δ M)
              {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < M} := by
            rw [← hD, (hπ n _).measure_preimage (C.meas n M).nullMeasurableSet]
        _ ≤ _ := measure_mono fun p hp => by
            refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top n) hp.1, ?_⟩
            have h2 : δ ≤ contam Q δ M (Ioi (C.B p.1 p.2)) := by
              simp only [contam, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
              rw [Measure.dirac_apply_of_mem (mem_Ioi.2 hp.2), mul_one]; exact le_add_self
            exact (h0.trans_le h2).ne'
    set m := ν.prod (Measure.infinitePi fun _ : ℕ => Q) {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < M}
    have hlim : Tendsto (fun δ : ℝ≥0∞ => (1 - δ) ^ n * m) (𝓝[>] 0) (𝓝 ((1 - 0) ^ n * m)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top _ _))
      exact ENNReal.Tendsto.pow
        (ENNReal.Tendsto.sub tendsto_const_nhds tendsto_id (Or.inl ENNReal.one_ne_top))
    have := le_of_tendsto hlim (by
      have h1 : ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with δ h2 h3
      exact hstep δ h3 h2)
    simpa using this
  -- `n, M ↑ ∞`
  have hun : {p : Ξ × (ℕ → ℝ) | C.S p.1 p.2 ≠ ⊤} =
      ⋃ n : ℕ, {p | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < n + 1} := by
    ext p
    simp only [mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
      obtain ⟨m, hm⟩ := exists_nat_gt (C.B p.1 p.2)
      refine ⟨max k m, ?_, ?_⟩
      · rw [← hk]; exact_mod_cast le_max_left _ _
      · have : (m : ℝ) ≤ (max k m : ℕ) := by exact_mod_cast le_max_right _ _
        linarith
    · rintro ⟨n, h, _⟩; exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  have hmono : Monotone fun n : ℕ =>
      {p : Ξ × (ℕ → ℝ) | C.S p.1 p.2 ≤ n ∧ C.B p.1 p.2 < n + 1} := fun a b hab p hp =>
    ⟨hp.1.trans (by exact_mod_cast hab), hp.2.trans_le (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)⟩
  rw [hun, hmono.measure_iUnion]
  exact iSup_le fun n => hnM n _ (by positivity)

end Cert

end V77Ratchet

#print axioms V77Ratchet.ratchet_entries
#print axioms V77Ratchet.ratchet_peak
#print axioms V77Ratchet.ratchet_exact
#print axioms V77Ratchet.peak_lower
#print axioms V77Ratchet.peak_lower_count
#print axioms V77Ratchet.peak_lower_random
#print axioms V77Ratchet.no_uniform_bound
#print axioms V77Ratchet.no_uniform_bound_random
#print axioms V77Ratchet.N_geometric
#print axioms V77Ratchet.ladder_bound
#print axioms V77Ratchet.ladder_unit
#print axioms V77Ratchet.ladder_sharp
#print axioms V77Ratchet.step_constant
#print axioms V77Ratchet.no_better_constant
#print axioms V77Ratchet.geometric_order
#print axioms V77Ratchet.never_certified
