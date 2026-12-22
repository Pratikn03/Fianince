import Mathlib
import Proofs.Formal.V77_KinkReveals

/-!
# Partition curves, abstention bound, audit floor

* `partition_*`: what a per-block kink curve reveals, for blocks given by a labelling of the index set.
  "The curve of a finer partition determines that of a coarser one" is **false**
  (`finer_does_not_determine_coarser`). True statements: the curve of a partition reveals exactly the
  positive block sums (`partition_curve_iff`), and for nonnegative flows and `θ ≥ 0` a finer
  partition has the smaller curve (`refinement_le`), with equality at `θ = 0`.
* `abstention_bound`: two observationally equivalent worlds force abstention.
* `audit_floor_printed`, `audit_floor_sup_value`: `prop:audit_floor` as printed, in `[0,∞]`.
  `audit_floor`, `audit_floor_sup`, `audit_floor_unbounded`: real-valued versions.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open V77KinkReveals (B B_identifies_positive_part)

namespace V77AuditFloor

/-! ## Partitions -/

section partition
variable {ι β γ : Type*} [Fintype ι] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Net flow of block `b` when index `i` belongs to block `p i`. -/
def blockSum (f : ι → ℝ) (p : ι → β) (b : β) : ℝ := ∑ i with p i = b, f i

/-- Curve of the partition `p`: `Σ_b max(Σ_{p i = b} f_i - θ, 0)`. -/
noncomputable def BP (f : ι → ℝ) (p : ι → β) (θ : ℝ) : ℝ := ∑ b, max (blockSum f p b - θ) 0

lemma BP_eq_B (f : ι → ℝ) (p : ι → β) (θ : ℝ) :
    BP f p θ = B (Finset.univ.val.map (blockSum f p)) θ := by
  unfold BP B; rw [Multiset.map_map]; rfl

/-- **Exact information content.** Two partitioned families (possibly different index and label sets) have the same curve for
`θ > 0` iff their positive block sums agree as multisets. -/
theorem partition_curve_iff {ι' : Type*} [Fintype ι'] (f : ι → ℝ) (p : ι → β) (f' : ι' → ℝ)
    (p' : ι' → γ) :
    (∀ θ, 0 < θ → BP f p θ = BP f' p' θ) ↔
      ((Finset.univ.val.map (blockSum f p)).filter fun x => 0 < x)
        = ((Finset.univ.val.map (blockSum f' p')).filter fun x => 0 < x) := by
  simp_rw [BP_eq_B]; exact B_identifies_positive_part _ _

omit [Fintype γ] in
lemma blockSum_comp (f : ι → ℝ) (p : ι → β) (g : β → γ) (c : γ) :
    blockSum f (g ∘ p) c = ∑ b with g b = c, blockSum f p b := by
  unfold blockSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => (g ∘ p) i = c)
    (t := Finset.univ.filter fun b => g b = c) (g := p) (by simp)]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hb ⊢
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro rfl; exact ⟨hb, rfl⟩

lemma sum_pos_part_le {κ : Type*} (s : Finset κ) (x : κ → ℝ) (hx : ∀ k ∈ s, 0 ≤ x k) {θ : ℝ}
    (hθ : 0 ≤ θ) : ∑ k ∈ s, max (x k - θ) 0 ≤ max (∑ k ∈ s, x k - θ) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := ih fun k hk => hx k (Finset.mem_insert_of_mem hk)
    have h2 := hx a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ k ∈ s, x k :=
      Finset.sum_nonneg fun k hk => hx k (Finset.mem_insert_of_mem hk)
    refine (add_le_add_right h1 _).trans ?_
    rcases le_total (x a) θ with h | h <;> rcases le_total (∑ k ∈ s, x k) θ with h' | h'
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith

/-- **Refinement monotonicity.** For nonnegative flows and `θ ≥ 0`, a partition `p` that refines `g ∘ p` has the
pointwise smaller curve; at `θ = 0` the two agree (both equal the total flow, `BP_zero`). -/
theorem refinement_le (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ι → β) (g : β → γ) {θ : ℝ}
    (hθ : 0 ≤ θ) : BP f p θ ≤ BP f (g ∘ p) θ ∧ BP f p 0 = BP f (g ∘ p) 0 := by
  have hb : ∀ b, 0 ≤ blockSum f p b := fun b => Finset.sum_nonneg fun i _ => hf i
  refine ⟨?_, ?_⟩
  · unfold BP
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := g)
      (f := fun b => max (blockSum f p b - θ) 0)]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [blockSum_comp]
    exact sum_pos_part_le _ _ (fun b _ => hb b) hθ
  · unfold BP
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := g)
      (f := fun b => max (blockSum f p b - 0) 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [blockSum_comp, sub_zero, max_eq_left (Finset.sum_nonneg fun b _ => hb b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_zero, max_eq_left (hb b)]

omit [Fintype γ] [DecidableEq γ] in
/-- At `θ = 0` the curve of any partition of nonnegative flows is the total flow. -/
theorem BP_zero (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ι → β) : BP f p 0 = ∑ i, f i := by
  unfold BP
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := p) (f := f)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sub_zero]; exact max_eq_left (Finset.sum_nonneg fun i _ => hf i)

/-- **The finer curve does not determine the coarser one.** Flows `(1,1,2,2)` and `(1,2,1,2)` have the same
curve under the finest partition (one block per index) at every `θ`, but under the coarser partition
`{1,2},{3,4}` the block sums are `(2,4)` and `(3,3)`, and the curves differ at `θ = 3`. -/
theorem finer_does_not_determine_coarser :
    ∃ f f' : Fin 4 → ℝ, ∃ g : Fin 4 → Fin 2,
      (∀ θ, BP f id θ = BP f' id θ) ∧ BP f (g ∘ id) 3 ≠ BP f' (g ∘ id) 3 := by
  refine ⟨![1, 1, 2, 2], ![1, 2, 1, 2], ![0, 0, 1, 1], fun θ => ?_, ?_⟩
  · simp [BP, blockSum, Fin.sum_univ_four, Finset.sum_filter]; ring
  · simp [BP, blockSum, Fin.sum_univ_four, Finset.sum_filter]; norm_num
end partition

/-! ## Abstention -/

/-- The three actions of a supervisor. -/
inductive Act | adapt | freeze | abstain
  deriving DecidableEq

instance : MeasurableSpace Act := ⊤

/-- **Abstention bound.** If a rule has the same action law in two worlds, errs by adapting with probability
at most `α` in the first and by freezing with probability at most `α` in the second, then it abstains
with probability at least `1 - 2α` in both. -/
theorem abstention_bound {P₁ P₂ : Measure Act} [IsProbabilityMeasure P₁] (h : P₁ = P₂) {α : ℝ}
    (h1 : P₁.real {Act.adapt} ≤ α) (h2 : P₂.real {Act.freeze} ≤ α) :
    1 - 2 * α ≤ P₁.real {Act.abstain} ∧ 1 - 2 * α ≤ P₂.real {Act.abstain} := by
  subst h
  have hu : (univ : Set Act) = {Act.adapt} ∪ ({Act.freeze} ∪ {Act.abstain}) := by
    ext a; cases a <;> simp
  have h3 : P₁.real univ ≤ P₁.real {Act.adapt} + (P₁.real {Act.freeze} + P₁.real {Act.abstain}) := by
    rw [hu]
    exact (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
  rw [probReal_univ] at h3
  constructor <;> linarith

/-- Form with observations: worlds `Q₁, Q₂` on arbitrary spaces give the public record `Y₁, Y₂` the same law; the
rule is a Markov kernel `κ` from records to actions (so it may randomize). -/
theorem abstention_bound_record {Ω₁ Ω₂ 𝒴 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace 𝒴] (Q₁ : Measure Ω₁) (Q₂ : Measure Ω₂) [IsProbabilityMeasure Q₁]
    {Y₁ : Ω₁ → 𝒴} {Y₂ : Ω₂ → 𝒴} (hY₁ : AEMeasurable Y₁ Q₁) (hlaw : Q₁.map Y₁ = Q₂.map Y₂)
    (κ : Kernel 𝒴 Act) [IsMarkovKernel κ] {α : ℝ}
    (h1 : ((Q₁.map Y₁).bind κ).real {Act.adapt} ≤ α)
    (h2 : ((Q₂.map Y₂).bind κ).real {Act.freeze} ≤ α) :
    1 - 2 * α ≤ ((Q₁.map Y₁).bind κ).real {Act.abstain} ∧
      1 - 2 * α ≤ ((Q₂.map Y₂).bind κ).real {Act.abstain} := by
  have : IsProbabilityMeasure (Q₁.map Y₁) := (Measure.isProbabilityMeasure_map_iff hY₁).2 inferInstance
  have : IsProbabilityMeasure ((Q₁.map Y₁).bind κ) := inferInstance
  exact abstention_bound (by rw [hlaw]) h1 h2

/-! ## Audit floor -/

section floor
variable {I Ω : Type*} [MeasurableSpace Ω] {P : I → Measure Ω} {T : Ω → ℝ} {ν : Measure ℝ}
  {γ : I → ℝ} {δ : ℝ}

/-- **Audit floor, attained values.** If `T` has the same law `ν` in every world `i` and
`T ≥ |γ i|` with probability at least `1 - δ` in world `i`, then in every world `j` it exceeds each
`|γ i|` with probability at least `1 - δ`; in particular `sup |γ|` when the sup is attained. -/
theorem audit_floor (hT : Measurable T) (hlaw : ∀ i, (P i).map T = ν)
    (hcov : ∀ i, 1 - δ ≤ (P i).real {ω | |γ i| ≤ T ω}) (i j : I) :
    1 - δ ≤ (P j).real {ω | |γ i| ≤ T ω} := by
  have h : ∀ k, (P k).real {ω | |γ i| ≤ T ω} = ν.real (Ici |γ i|) := by
    intro k; rw [← hlaw k, map_measureReal_apply hT measurableSet_Ici]; rfl
  rw [h j, ← h i]; exact hcov i

/-- **Audit floor, supremum.** The sup need **not** be attained: with a bounded family,
`T ≥ sup_i |γ i|` with probability at least `1 - δ` in every world. -/
theorem audit_floor_sup [Nonempty I] [∀ i, IsProbabilityMeasure (P i)] (hT : Measurable T)
    (hlaw : ∀ i, (P i).map T = ν) (hcov : ∀ i, 1 - δ ≤ (P i).real {ω | |γ i| ≤ T ω})
    (hbdd : BddAbove (range fun i => |γ i|)) (j : I) :
    1 - δ ≤ (P j).real {ω | (⨆ i, |γ i|) ≤ T ω} := by
  set S := ⨆ i, |γ i| with hS
  -- `{T ≥ S} = ⋂ n, {T ≥ S - 1/(n+1)}`
  have hanti : Antitone fun n : ℕ => {ω | S - 1 / ((n : ℝ) + 1) ≤ T ω} := by
    intro n m hnm ω hω
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); gcongr
    simp only [mem_setOf_eq] at hω ⊢; linarith
  have hInter : (⋂ n : ℕ, {ω | S - 1 / ((n : ℝ) + 1) ≤ T ω}) = {ω | S ≤ T ω} := by
    ext ω
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      refine le_of_tendsto (f := fun n : ℕ => S - 1 / ((n : ℝ) + 1)) (x := atTop) ?_
        (Eventually.of_forall h)
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro h n
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim := tendsto_measure_iInter_atTop (μ := P j)
    (fun n => (measurableSet_le measurable_const hT).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hInter] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top (P j) _)).comp hlim
  refine ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup
    (show S - 1 / ((n : ℝ) + 1) < ⨆ i, |γ i| from by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      rw [← hS]; linarith)
  refine (audit_floor hT hlaw hcov i j).trans ?_
  exact measureReal_mono fun ω (hω : |γ i| ≤ T ω) => show _ ≤ T ω from hi.le.trans hω

/-- **Unbounded family.** If `|γ|` is unbounded over the family, no real-valued statistic with a
world-free law covers it with any confidence `1 - δ > 0`. -/
theorem audit_floor_unbounded [∀ i, IsProbabilityMeasure (P i)] (hT : Measurable T)
    (hlaw : ∀ i, (P i).map T = ν) (hcov : ∀ i, 1 - δ ≤ (P i).real {ω | |γ i| ≤ T ω})
    (hunb : ¬ BddAbove (range fun i => |γ i|)) : 1 ≤ δ := by
  obtain ⟨j⟩ : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hunb (by simp [range_eq_empty])
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) ≤ T ω} := by
    intro n m hnm ω hω
    exact le_trans (by exact_mod_cast hnm) (show (m : ℝ) ≤ T ω from hω)
  have hInter : (⋂ n : ℕ, {ω | (n : ℝ) ≤ T ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt (T ω)
  have hlim := tendsto_measure_iInter_atTop (μ := P j)
    (fun n => (measurableSet_le measurable_const hT).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hInter, measure_empty] at hlim
  have hlim' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have : 1 - δ ≤ (0 : ENNReal).toReal := by
    refine ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
    rw [not_bddAbove_iff] at hunb
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hunb n
    refine (audit_floor hT hlaw hcov i j).trans ?_
    exact measureReal_mono fun ω (hω : |γ i| ≤ T ω) => show _ ≤ T ω from hi.le.trans hω
  simp at this
  exact this
/-- **prop:audit_floor as printed.**  `θ i ∈ [0,∞]` is the largest normalized post-rule profit among
the dormant strategies of population `i`, `D` is the data, with the same law `ν` in every population
of the fibre, and `U` is a `[0,∞]`-valued statistic of the data.  If `U ≥ θ i` with probability at
least `1-δ` for every `i`, then `U ≥ sup θ` with probability at least `1-δ`. -/
theorem audit_floor_printed {𝒟 : Type*} [MeasurableSpace 𝒟] [Nonempty I]
    [∀ i, IsProbabilityMeasure (P i)] {D : Ω → 𝒟} (hD : Measurable D) {νD : Measure 𝒟}
    (hlaw : ∀ i, (P i).map D = νD) {U : 𝒟 → ENNReal} (hU : Measurable U) {θ : I → ENNReal}
    (hcov : ∀ i, 1 - δ ≤ (P i).real {ω | θ i ≤ U (D ω)}) (j : I) :
    1 - δ ≤ (P j).real {ω | (⨆ i, θ i) ≤ U (D ω)} := by
  have move : ∀ (i k : I) (c : ENNReal), (P i).real {ω | c ≤ U (D ω)} =
      (P k).real {ω | c ≤ U (D ω)} := by
    have h : ∀ (k : I) (c : ENNReal), (P k).real {ω | c ≤ U (D ω)} = νD.real {d | c ≤ U d} := by
      intro k c
      rw [← hlaw k, map_measureReal_apply hD (measurableSet_le measurable_const hU)]; rfl
    intro i k c; rw [h, h]
  obtain ⟨u, humono, hulim, hu⟩ := exists_seq_tendsto_sSup (range_nonempty θ) (OrderTop.bddAbove _)
  have hanti : Antitone fun n : ℕ => {ω | u n ≤ U (D ω)} :=
    fun n m h ω hω => (humono h).trans hω
  have hInter : (⋂ n : ℕ, {ω | u n ≤ U (D ω)}) = {ω | (⨆ i, θ i) ≤ U (D ω)} := by
    ext ω
    simp only [mem_iInter, mem_setOf_eq]
    refine ⟨fun h => le_of_tendsto hulim (Eventually.of_forall h), fun h n => ?_⟩
    obtain ⟨i, hi⟩ := hu n
    rw [← hi]; exact (le_iSup θ i).trans h
  have hlim := tendsto_measure_iInter_atTop (μ := P j) (s := fun n => {ω | u n ≤ U (D ω)})
    (fun n => (measurableSet_le measurable_const (hU.comp hD)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hInter] at hlim
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top (P j) _)).comp hlim)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨i, hi⟩ := hu n
  have := hcov i
  rw [hi, move i j] at this; exact this

/-- The supremum is the declared ceiling when twins come arbitrarily close to it, and it is `∞`
when normalized profits are unbounded; in the second case the bound above says `U = ∞` with
probability at least `1-δ`. -/
theorem audit_floor_sup_value {θ : I → ENNReal} {g : ENNReal} (hle : ∀ i, θ i ≤ g)
    (hclose : ∀ c < g, ∃ i, c < θ i) : (⨆ i, θ i) = g :=
  iSup_eq_of_forall_le_of_forall_lt_exists_gt hle hclose

end floor

end V77AuditFloor
