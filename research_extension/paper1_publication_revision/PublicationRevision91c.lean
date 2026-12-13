import PublicationRevision91b
import CurrentProofs.Paper1FiniteIdentification

/-!
# Paper 1, Revision 91c: what noiseless probes identify

Main Theorem 4.2 (`n:ident`) and Supplement Theorem S2.3(i) (`thm:merged`).

* `ProbeLoop`, `IsResponse`: equation (1) of the main text with a probe, no news, `x_{-1} = 0` and zero initial group
  states, in the printed parameters `(q_i, η_i)`. `exists_unique_response`: one price path for every probe sequence.
* `responses_iff_kernel`: identical responses on dates `0,…,T` to every probe sequence if and only if the kernels agree
  at lags `m < T`; the unit probe alone suffices. `responses_iff_measure`: the same at all dates and for the merged
  measure. `long_record_identifies`, `short_record_does_not_identify`: finite records.
* `eq_merged_iff`: for `η_i ∈ (0,1]` the displayed condition of Theorem S2.3(i) is equality of merged measures.
* `minimal_dimension`: the minimal state dimension of the price response, for repeated rates, weights that cancel and
  groups with `η = 1`. `anchor_merge`: a group with `η = 1` acts as part of the anchor.
-/

open MeasureTheory Finset Matrix

namespace Paper1Revision91

open CurrentMM

/-! ## The probing experiment -/

/-- The value one date earlier, with value `0` at date `-1`. -/
def prev (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => x t

/-- Model (1) with probe `v`, no news and zero values at date `-1`:
`x_t = a x_{t-1} + κ ∑_i q_i y_{i,t-1} + κ v_t`, `y_{i,t} = (1 - η_i) y_{i,t-1} + η_i x_t`. -/
structure ProbeLoop {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) (y : Fin K → ℕ → ℝ) : Prop where
  price : ∀ t, x t = a * prev x t + κ * ∑ i, q i * prev (y i) t + κ * v t
  memory : ∀ i t, y i t = (1 - η i) * prev (y i) t + η i * x t

/-- `x` is the noiseless price response of the economy `(q, η)` to the probe sequence `v`. -/
def IsResponse {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) : Prop := ∃ y, ProbeLoop a κ q η v x y

/-- Merged weights `w_i = q_i η_i`. -/
def weight {K : ℕ} (q η : Fin K → ℝ) (i : Fin K) : ℝ := q i * η i

/-- Memory rates `r_i = 1 - η_i`. -/
def rate {K : ℕ} (η : Fin K → ℝ) (i : Fin K) : ℝ := 1 - η i

/-- The feedback kernel of the economy `(q, η)`. -/
noncomputable def econKernel {K : ℕ} (q η : Fin K → ℝ) : ℕ → ℝ := eqKernel (weight q η) (rate η)

/-- The merged measure of the economy `(q, η)`. -/
noncomputable def econMeasure {K : ℕ} (q η : Fin K → ℝ) : SignedMeasure ℝ := mergedMeasure (weight q η) (rate η)

/-- The closed loop written with the kernel. -/
def KernelLoop (a κ : ℝ) (k : ℕ → ℝ) (v x : ℕ → ℝ) : Prop :=
  ∀ t, x t = a * prev x t + κ * ∑ m ∈ range t, k m * x (t - 1 - m) + κ * v t

theorem ProbeLoop.state {K : ℕ} {a κ : ℝ} {q η : Fin K → ℝ} {v x : ℕ → ℝ} {y : Fin K → ℕ → ℝ}
    (h : ProbeLoop a κ q η v x y) (i : Fin K) (t : ℕ) : prev (y i) t = η i * eqMem (rate η i) x t := by
  induction t with
  | zero => show (0 : ℝ) = η i * 0; ring
  | succ t ih =>
    show y i t = η i * (rate η i * eqMem (rate η i) x t + x t)
    rw [h.memory i t, ih, rate]; ring

theorem isResponse_iff_kernelLoop {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) :
    IsResponse a κ q η v x ↔ KernelLoop a κ (econKernel q η) v x := by
  have hf (t : ℕ) : ∑ i, q i * (η i * eqMem (rate η i) x t) = ∑ m ∈ range t, econKernel q η m * x (t - 1 - m) := by
    rw [econKernel, ← p1_eqAggFlow_kernel]
    exact sum_congr rfl fun i _ => by rw [weight]; ring
  constructor
  · rintro ⟨y, h⟩ t
    rw [h.price t, ← hf]
    simp only [h.state]
  · intro h
    have hp (i : Fin K) (t : ℕ) :
        prev (fun t => η i * eqMem (rate η i) x (t + 1)) t = η i * eqMem (rate η i) x t := by
      cases t with
      | zero => show (0 : ℝ) = η i * 0; ring
      | succ t => rfl
    refine ⟨fun i t => η i * eqMem (rate η i) x (t + 1), fun t => ?_, fun i t => ?_⟩
    · simp only [hp]
      rw [hf]; exact h t
    · rw [hp]
      show η i * (rate η i * eqMem (rate η i) x t + x t) = _
      rw [rate]; ring

/-- Solutions of the loop up to date `T` depend on the kernel only at lags `m < T`. -/
theorem kernelLoop_agree (a κ : ℝ) {k k' : ℕ → ℝ} (T : ℕ) (hk : ∀ m < T, k m = k' m) {v x x' : ℕ → ℝ}
    (h : KernelLoop a κ k v x) (h' : KernelLoop a κ k' v x') : ∀ t ≤ T, x t = x' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hp : prev x t = prev x' t := by
      cases t with
      | zero => rfl
      | succ t => exact ih t (Nat.lt_succ_self t) (by omega)
    rw [h t, h' t, hp]
    congr 3
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [hk m (by omega), ih (t - 1 - m) (by omega) (by omega)]

/-- The solution of the loop, built date by date. -/
noncomputable def loopHist (a κ : ℝ) (k v : ℕ → ℝ) : (t : ℕ) → Fin t → ℝ
  | 0 => fun j => j.elim0
  | t + 1 =>
    let h := loopHist a κ k v t
    Fin.snoc (α := fun _ => ℝ) h
      ((if ht : 0 < t then a * h ⟨t - 1, by omega⟩ else 0) + κ * ∑ m : Fin t, k m * h (Fin.rev m) + κ * v t)

/-- The price path of the loop with kernel `k` and probe `v`. -/
noncomputable def loopPath (a κ : ℝ) (k v : ℕ → ℝ) (t : ℕ) : ℝ := loopHist a κ k v (t + 1) (Fin.last t)

theorem loopHist_eq (a κ : ℝ) (k v : ℕ → ℝ) (t : ℕ) (j : Fin t) : loopHist a κ k v t j = loopPath a κ k v j := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rfl
    · simp only [loopHist, Fin.snoc_castSucc]; exact ih j

theorem loopPath_isLoop (a κ : ℝ) (k v : ℕ → ℝ) : KernelLoop a κ k v (loopPath a κ k v) := by
  intro t
  rw [← sum_rev_eq]
  show loopHist a κ k v (t + 1) (Fin.last t) = _
  simp only [loopHist, Fin.snoc_last, loopHist_eq]
  cases t with
  | zero => simp [prev]
  | succ t => simp [prev]

/-- Every economy has exactly one price response to every probe sequence. -/
theorem exists_unique_response {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (v : ℕ → ℝ) : ∃! x, IsResponse a κ q η v x := by
  refine ⟨loopPath a κ (econKernel q η) v, (isResponse_iff_kernelLoop _ _ _ _ _ _).2 (loopPath_isLoop _ _ _ _), ?_⟩
  intro x hx
  funext t
  exact kernelLoop_agree a κ t (fun _ _ => rfl) ((isResponse_iff_kernelLoop _ _ _ _ _ _).1 hx)
    (loopPath_isLoop _ _ _ _) t le_rfl

/-- The unit probe at date `0`. -/
def unitProbe : ℕ → ℝ := fun t => if t = 0 then 1 else 0

theorem unit_loop_zero {a κ : ℝ} {k h : ℕ → ℝ} (hh : KernelLoop a κ k unitProbe h) : h 0 = κ := by
  rw [hh 0]; simp [prev, unitProbe]

theorem unit_loop_succ {a κ : ℝ} {k h : ℕ → ℝ} (hh : KernelLoop a κ k unitProbe h) (t : ℕ) :
    h (t + 1) = a * h t + κ * ∑ m ∈ range (t + 1), k m * h (t - m) := by
  rw [hh (t + 1)]; simp [prev, unitProbe]

theorem unit_loop_iff {a κ : ℝ} {k h : ℕ → ℝ} : KernelLoop a κ k unitProbe h ↔
    h 0 = κ ∧ ∀ t, h (t + 1) = a * h t + κ * ∑ m ∈ range (t + 1), k m * h (t - m) := by
  refine ⟨fun hh => ⟨unit_loop_zero hh, unit_loop_succ hh⟩, fun ⟨h0, h1⟩ t => ?_⟩
  cases t with
  | zero => rw [h0]; simp [prev, unitProbe]
  | succ t => rw [h1]; simp [prev, unitProbe]

/-! ## Identification -/

/-- Recursive deconvolution. With nonzero impact, unit-probe responses that agree on dates `0,…,T` give kernels that
agree at lags `m < T`. The division is by the squared impact. -/
theorem deconvolution {a κ : ℝ} (hκ : κ ≠ 0) (T : ℕ) {k k' h h' : ℕ → ℝ} (hh : KernelLoop a κ k unitProbe h)
    (hh' : KernelLoop a κ k' unitProbe h') (he : ∀ t ≤ T, h t = h' t) : ∀ m < T, k m = k' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have e := he (m + 1) hm
    rw [unit_loop_succ hh, unit_loop_succ hh', he m hm.le, sum_range_succ, sum_range_succ] at e
    have e1 : ∑ j ∈ range m, k j * h (m - j) = ∑ j ∈ range m, k' j * h' (m - j) := sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      rw [ih j hj (hj.trans hm), he (m - j) (by omega)]
    rw [e1, Nat.sub_self, unit_loop_zero hh, unit_loop_zero hh'] at e
    have e2 := mul_left_cancel₀ hκ (add_left_cancel e)
    exact mul_right_cancel₀ hκ (add_left_cancel e2)

variable {K K' : ℕ}

/-- **Finite horizon.** With nonzero impact, two economies have identical price responses on dates `0,…,T` to every
probe sequence if and only if their kernels agree at lags `m < T`. -/
theorem responses_iff_kernel (a κ : ℝ) (hκ : κ ≠ 0) (T : ℕ) (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) :
    (∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ T, x t = x' t) ↔
      ∀ m < T, econKernel q η m = econKernel q' η' m := by
  simp only [isResponse_iff_kernelLoop]
  constructor
  · intro h
    exact deconvolution hκ T (loopPath_isLoop a κ _ _) (loopPath_isLoop a κ _ _)
      (h unitProbe _ _ (loopPath_isLoop a κ _ _) (loopPath_isLoop a κ _ _))
  · intro hk v x x' hx hx'
    exact kernelLoop_agree a κ T hk hx hx'

/-- **All dates.** With nonzero impact, two economies have identical price responses to every probe sequence if and only
if their merged measures coincide. -/
theorem responses_iff_measure (a κ : ℝ) (hκ : κ ≠ 0) (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) :
    (∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → x = x') ↔
      econMeasure q η = econMeasure q' η' := by
  rw [econMeasure, econMeasure, mergedMeasure_eq_iff_kernel]
  constructor
  · intro h m
    exact (responses_iff_kernel a κ hκ (m + 1) q η q' η').1 (fun v x x' hx hx' t _ => by rw [h v x x' hx hx'])
      m (Nat.lt_succ_self m)
  · intro h v x x' hx hx'
    funext t
    exact (responses_iff_kernel a κ hκ t q η q' η').2 (fun m _ => h m) v x x' hx hx' t le_rfl

/-- The response to the unit probe alone identifies the merged measure. -/
theorem unit_probe_identifies (a κ : ℝ) (hκ : κ ≠ 0) (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) (x : ℕ → ℝ)
    (hx : IsResponse a κ q η unitProbe x) (hx' : IsResponse a κ q' η' unitProbe x) :
    econMeasure q η = econMeasure q' η' := by
  rw [isResponse_iff_kernelLoop] at hx hx'
  exact (mergedMeasure_eq_iff_kernel _ _ _ _).2 fun m =>
    deconvolution hκ (m + 1) hx hx' (fun _ _ => rfl) m (Nat.lt_succ_self m)

/-- Records through date `T ≥ K + K'` identify the merged measure among economies with `K` and `K'` groups. -/
theorem long_record_identifies (a κ : ℝ) (hκ : κ ≠ 0) (T : ℕ) (hT : K + K' ≤ T) (q η : Fin K → ℝ)
    (q' η' : Fin K' → ℝ)
    (h : ∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ T, x t = x' t) :
    econMeasure q η = econMeasure q' η' := by
  have hk := (responses_iff_kernel a κ hκ T q η q' η').1 h
  refine (mergedMeasure_eq_iff _ _ _ _).2 (p1_thm_measure_from_finitely_many_moments univ univ _ _ _ _ fun m hm => ?_)
  simp only [card_univ, Fintype.card_fin] at hm
  exact hk m (hm.trans_le hT)

/-- A short record need not identify the merged measure: two economies of two groups with `q_i > 0` and `η_i ∈ (0,1)`
have identical responses through date `3` to every probe sequence, for every `a` and `κ`, and different merged
measures. -/
theorem short_record_does_not_identify : ∃ q η q' η' : Fin 2 → ℝ, (∀ i, 0 < q i ∧ η i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ i, 0 < q' i ∧ η' i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ a κ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ 3, x t = x' t) ∧
    econMeasure q η ≠ econMeasure q' η' := by
  obtain ⟨σ, hσ, h1, h2⟩ := gauss_radau_rates
  obtain ⟨hk, h3, -, -⟩ := gauss_radau_pair (1 / 2) (1 / 4) σ hσ (by norm_num)
  set r : Fin 2 → ℝ := ![(1 : ℝ) / 2 - 1 / 4 * σ, 1 / 2 + 1 / 4 * σ]
  set r' : Fin 2 → ℝ := ![(1 : ℝ) / 2 - 1 / 4, 1 / 2 + 1 / 4 / 3]
  set w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set w' : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hw : ∀ i, 0 < w i := fun i => by fin_cases i <;> simp [w]
  have hw' : ∀ i, 0 < w' i := fun i => by fin_cases i <;> simp [w']
  have key (u s : Fin 2 → ℝ) (hs : ∀ i, s i ∈ Set.Ioo (0 : ℝ) 1) :
      weight (fun i => u i / (1 - s i)) (fun i => 1 - s i) = u ∧ rate (fun i => 1 - s i) = s := by
    refine ⟨funext fun i => div_mul_cancel₀ _ (sub_pos.2 (hs i).2).ne', funext fun i => by simp [rate]⟩
  refine ⟨fun i => w i / (1 - r i), fun i => 1 - r i, fun i => w' i / (1 - r' i), fun i => 1 - r' i,
    fun i => ⟨div_pos (hw i) (sub_pos.2 (h1 i).2), sub_pos.2 (h1 i).2, by linarith [(h1 i).1]⟩,
    fun i => ⟨div_pos (hw' i) (sub_pos.2 (h2 i).2), sub_pos.2 (h2 i).2, by linarith [(h2 i).1]⟩, ?_, ?_⟩
  · intro a κ v x x' hx hx'
    rw [isResponse_iff_kernelLoop, econKernel, (key w r h1).1, (key w r h1).2] at hx
    rw [isResponse_iff_kernelLoop, econKernel, (key w' r' h2).1, (key w' r' h2).2] at hx'
    exact kernelLoop_agree a κ 3 hk hx hx'
  · rw [econMeasure, econMeasure, (key w r h1).1, (key w r h1).2, (key w' r' h2).1, (key w' r' h2).2]
    exact fun h => h3 ((mergedMeasure_eq_iff_kernel _ _ _ _).1 h 3)

/-- Zero impact identifies nothing: with `κ = 0` every economy has the zero response to every probe sequence. -/
theorem zero_impact (a : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) (hx : IsResponse a 0 q η v x) : x = 0 := by
  rw [isResponse_iff_kernelLoop] at hx
  funext t
  induction t with
  | zero => rw [hx 0]; simp [prev]
  | succ t ih => rw [hx (t + 1)]; simp [prev, ih]

/-- For `η_i ∈ (0,1]` the displayed condition of Theorem S2.3(i), an equation at every `η ∈ (0,1]`, holds exactly when
the merged measures coincide. Rates may repeat and weights may be zero or cancel. -/
theorem eq_merged_iff (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) (hη : ∀ i, η i ∈ Set.Ioc (0 : ℝ) 1)
    (hη' : ∀ i, η' i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ e ∈ Set.Ioc (0 : ℝ) 1, ∑ i ∈ univ.filter (fun i => η i = e), q i * e =
      ∑ j ∈ univ.filter (fun j => η' j = e), q' j * e) ↔ econMeasure q η = econMeasure q' η' := by
  have hw {n : ℕ} (q η : Fin n → ℝ) (e : ℝ) :
      ∑ i ∈ univ.filter (fun i => η i = e), q i * e = mergedWeight univ (rate η) (weight q η) (1 - e) := by
    unfold mergedWeight
    have : univ.filter (fun i => rate η i = 1 - e) = univ.filter (fun i => η i = e) :=
      filter_congr fun i _ => by rw [rate]; exact sub_right_inj
    rw [this]
    exact sum_congr rfl fun i hi => by rw [weight, (mem_filter.1 hi).2]
  have hz {n : ℕ} (q η : Fin n → ℝ) (h : ∀ i, η i ∈ Set.Ioc (0 : ℝ) 1) (e : ℝ) (he : e ∉ Set.Ioc (0 : ℝ) 1) :
      ∑ i ∈ univ.filter (fun i => η i = e), q i * e = 0 := by
    rw [filter_eq_empty_iff.2 fun i _ (hi : η i = e) => he (hi ▸ h i), sum_empty]
  rw [econMeasure, econMeasure, mergedMeasure_eq_iff]
  constructor
  · intro h ρ
    have := hw q η (1 - ρ)
    rw [sub_sub_cancel] at this
    rw [← this]
    have := hw q' η' (1 - ρ)
    rw [sub_sub_cancel] at this
    rw [← this]
    by_cases he : 1 - ρ ∈ Set.Ioc (0 : ℝ) 1
    · exact h _ he
    · rw [hz q η hη _ he, hz q' η' hη' _ he]
  · intro h e _
    rw [hw, hw, h]

end Paper1Revision91
