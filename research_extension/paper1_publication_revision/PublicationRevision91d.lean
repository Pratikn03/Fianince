import PublicationRevision91c

/-!
# Paper 1, Revision 91d: the minimal realization of the price response (Theorem S2.3(i))

A linear system with state dimension `d` realizes the price response of an economy if, from the zero state, it
returns the economy's response to every probe sequence. `minimal_dimension`: with nonzero impact and `η_i ∈ (0,1]`, the
smallest such `d` is `1 + N` if `a' ≠ 0` and `N` if `a' = 0`, where `a' = a + κ M({0})` and `N` is the number of
rates in `(0,1)` with nonzero merged mass. Rates may repeat, weights may have either sign, cancel or vanish.
`anchor_merge`: a group with `η = 1` and activity `q₀` acts like an increase of the anchor by `κ q₀`.

The lower bound uses `CurrentMM.p1_kalman_mcmillan_minimal_dimension`, which covers distinct rates in `(0,1)` and
nonzero activities; the reduction to that case and the attaining systems are proved here.
-/

open MeasureTheory Finset Matrix

namespace Paper1Revision91

open CurrentMM

variable {K : ℕ}

/-- The state of `z_{t+1} = A z_t + v_t b` from `z_0 = 0`. -/
def sysState {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (v : ℕ → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | t + 1 => A *ᵥ sysState A b v t + v t • b

/-- The system `z_{t+1} = A z_t + v_t b`, `x_t = c · z_t + d₀ v_t` returns the price response of the economy to every
probe sequence. -/
def Realizes (a κ : ℝ) (q η : Fin K → ℝ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (d₀ : ℝ) : Prop :=
  ∀ v x, IsResponse a κ q η v x → ∀ t, x t = c ⬝ᵥ sysState A b v t + d₀ * v t

/-- The state dimensions of the linear systems that realize the price response. -/
def realizationDims (a κ : ℝ) (q η : Fin K → ℝ) : Set ℕ :=
  {d | ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (d₀ : ℝ), Realizes a κ q η A b c d₀}

/-- The support of the merged measure inside `(0,1)`. -/
def innerSupport (q η : Fin K → ℝ) : Set ℝ := {ρ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ econMeasure q η {ρ} ≠ 0}

/-! ## Mass at rate zero belongs to the anchor -/

/-- Mass `m₀` of the kernel at lag `0` alone acts like an increase of the anchor by `κ m₀`. -/
theorem kernelLoop_shift (a κ m₀ : ℝ) {k k' : ℕ → ℝ} (hk : ∀ m, k m = (if m = 0 then m₀ else 0) + k' m)
    (v x : ℕ → ℝ) : KernelLoop a κ k v x ↔ KernelLoop (a + κ * m₀) κ k' v x := by
  have h (t : ℕ) : ∑ m ∈ range t, k m * x (t - 1 - m) = m₀ * prev x t + ∑ m ∈ range t, k' m * x (t - 1 - m) := by
    simp only [hk, add_mul, sum_add_distrib]
    congr 1
    cases t with
    | zero => simp [prev]
    | succ t => simp [ite_mul, prev]
  refine forall_congr' fun t => ?_
  rw [h]
  constructor <;> intro e <;> rw [e] <;> ring

/-- **A group with `η = 1` merges into the anchor.** Adding a group with activity `q₀` and `η = 1` gives the same
responses as raising the anchor from `a` to `a + κ q₀`. -/
theorem anchor_merge (a κ q₀ : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) :
    IsResponse a κ (Fin.cons q₀ q : Fin (K + 1) → ℝ) (Fin.cons 1 η : Fin (K + 1) → ℝ) v x ↔
      IsResponse (a + κ * q₀) κ q η v x := by
  rw [isResponse_iff_kernelLoop, isResponse_iff_kernelLoop]
  refine kernelLoop_shift a κ q₀ (fun m => ?_) v x
  simp only [econKernel, eqKernel, weight, rate, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  cases m with
  | zero => simp
  | succ m => simp

/-- The merged measure with equal rates merged, zero weights removed and the mass at rate `0` split off. -/
theorem reduced_economy (q η : Fin K → ℝ) (hη : ∀ i, η i ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ w r : Fin (innerSupport q η).ncard → ℝ, Function.Injective r ∧ (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, w i ≠ 0) ∧
      ∀ m, econKernel q η m = (if m = 0 then econMeasure q η {0} else 0) + eqKernel w r m := by
  classical
  set W : ℝ → ℝ := mergedWeight univ (rate η) (weight q η)
  have hW (ρ : ℝ) : econMeasure q η {ρ} = W ρ := mergedMeasure_singleton _ _ ρ
  have hW0 (ρ : ℝ) (h : W ρ ≠ 0) : ρ ∈ Set.Ico (0 : ℝ) 1 := by
    by_contra hn
    refine h ?_
    show ∑ i ∈ univ.filter (fun i => rate η i = ρ), weight q η i = 0
    rw [filter_eq_empty_iff.2 fun i _ (hi : rate η i = ρ) =>
      hn (hi ▸ ⟨sub_nonneg.2 (hη i).2, sub_lt_self 1 (hη i).1⟩), sum_empty]
  set P : Finset ℝ := (univ.image (rate η)).filter fun ρ => ρ ≠ 0 ∧ W ρ ≠ 0
  have hP : (P : Set ℝ) = innerSupport q η := by
    ext ρ
    simp only [P, coe_filter, mem_image, mem_univ, true_and, Set.mem_ofPred_eq, innerSupport, hW]
    constructor
    · rintro ⟨-, h0, h1⟩
      have := hW0 ρ h1
      exact ⟨⟨lt_of_le_of_ne this.1 (Ne.symm h0), this.2⟩, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨?_, h0.1.ne', h1⟩
      by_contra hn
      refine h1 ?_
      show ∑ i ∈ univ.filter (fun i => rate η i = ρ), weight q η i = 0
      rw [filter_eq_empty_iff.2 fun i _ (hi : rate η i = ρ) => hn ⟨i, hi⟩, sum_empty]
  have hcard : (innerSupport q η).ncard = P.card := by rw [← hP, Set.ncard_coe_finset]
  rw [hcard]
  set e := P.equivFin
  have hmem (i : Fin P.card) : ((e.symm i : P) : ℝ) ∈ innerSupport q η := by rw [← hP]; exact (e.symm i).2
  refine ⟨fun i => W (e.symm i), fun i => e.symm i, fun i j h => e.symm.injective (Subtype.ext h),
    fun i => (hmem i).1, fun i h => (hmem i).2 ((hW _).trans h), fun m => ?_⟩
  have h0 : (0 : ℝ) ∉ P := fun h => (mem_filter.1 h).2.1 rfl
  have hsum : econKernel q η m = ∑ ρ ∈ insert 0 P, W ρ * ρ ^ m := by
    refine p1_weighted_sum_eq_of_mergedWeight_eq univ (insert 0 P) (rate η) (weight q η) id W (fun ρ => ρ ^ m)
      fun ρ => ?_
    show W ρ = ∑ ρ' ∈ (insert 0 P).filter (fun ρ' => id ρ' = ρ), W ρ'
    simp only [id, filter_eq']
    split_ifs with h
    · simp
    · rw [sum_empty]
      by_contra hne
      refine h (mem_insert.2 ?_)
      by_cases hρ : ρ = 0
      · exact Or.inl hρ
      · refine Or.inr (mem_coe.1 ?_)
        rw [hP]
        have := hW0 ρ hne
        exact ⟨⟨lt_of_le_of_ne this.1 (Ne.symm hρ), this.2⟩, by rw [hW]; exact hne⟩
  rw [hsum, sum_insert h0, hW]
  congr 1
  · cases m <;> simp
  · rw [← sum_coe_sort P fun ρ => W ρ * ρ ^ m]
    exact Fintype.sum_equiv e _ _ fun ρ => by simp

/-! ## Systems that attain the dimension -/

/-- If the price is `x_t = ∑_i c_i m_{i,t} + κ v_t` with memory states `m_{i,t+1} = ρ_i m_{i,t} + x_t` from zero, then
those states realize it. -/
theorem realizes_of_memory {a κ : ℝ} {q η : Fin K → ℝ} {d : ℕ} (ρ c : Fin d → ℝ)
    (h : ∀ v x, IsResponse a κ q η v x → ∀ t, x t = ∑ i, c i * eqMem (ρ i) x t + κ * v t) :
    Realizes a κ q η (Matrix.diagonal ρ + Matrix.of fun _ j => c j) (fun _ => κ) c κ := by
  intro v x hx
  have hs : ∀ t i, sysState (Matrix.diagonal ρ + Matrix.of fun _ j => c j) (fun _ => κ) v t i =
      eqMem (ρ i) x t := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      show ((Matrix.diagonal ρ + Matrix.of fun _ j => c j) *ᵥ
        sysState (Matrix.diagonal ρ + Matrix.of fun _ j => c j) (fun _ => κ) v t
          + v t • (fun _ : Fin d => κ) : Fin d → ℝ) i =
        ρ i * eqMem (ρ i) x t + x t
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, Matrix.mulVec_diagonal, ih, h v x hx t]
      have : ((Matrix.of fun _ j => c j) *ᵥ
          sysState (Matrix.diagonal ρ + Matrix.of fun _ j => c j) (fun _ => κ) v t) i =
          ∑ j, c j * eqMem (ρ j) x t := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ih]
      rw [this, Pi.smul_apply, smul_eq_mul]
      ring
  intro t
  rw [h v x hx t]
  congr 1
  exact sum_congr rfl fun i _ => by rw [hs]

theorem eqMem_zero (x : ℕ → ℝ) (t : ℕ) : eqMem 0 x t = prev x t := by
  cases t with
  | zero => rfl
  | succ t => show 0 * eqMem 0 x t + x t = x t; ring

/-- The state of a system driven by the unit probe is `A^t b` at date `t + 1`. -/
theorem sysState_unit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (t : ℕ) :
    sysState A b unitProbe (t + 1) = (A ^ t) *ᵥ b := by
  induction t with
  | zero => simp [sysState, unitProbe]
  | succ t ih =>
    rw [sysState, ih, pow_succ', ← Matrix.mulVec_mulVec]
    simp [unitProbe]

/-- The count for an economy whose kernel is a mass `m₀` at lag `0` plus the kernel of `n` distinct rates in `(0,1)`
with nonzero weights. -/
theorem minimal_of_reduced (a κ m₀ : ℝ) (hκ : κ ≠ 0) (q η : Fin K → ℝ) {n : ℕ} (w r : Fin n → ℝ)
    (hinj : Function.Injective r) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, w i ≠ 0)
    (hk : ∀ m, econKernel q η m = (if m = 0 then m₀ else 0) + eqKernel w r m) :
    (a + κ * m₀ ≠ 0 → IsLeast (realizationDims a κ q η) (1 + n)) ∧
    (a + κ * m₀ = 0 → IsLeast (realizationDims a κ q η) n) := by
  set a' := a + κ * m₀ with ha'
  have hloop (v x : ℕ → ℝ) : IsResponse a κ q η v x ↔ KernelLoop a' κ (eqKernel w r) v x := by
    rw [isResponse_iff_kernelLoop]; exact kernelLoop_shift a κ m₀ hk v x
  have hmem (v x : ℕ → ℝ) (hx : IsResponse a κ q η v x) (t : ℕ) :
      x t = a' * prev x t + ∑ i, κ * w i * eqMem (r i) x t + κ * v t := by
    rw [(hloop v x).1 hx t, ← p1_eqAggFlow_kernel, eqAggFlow, mul_sum]
    simp only [mul_assoc]
  have lower : ∀ d ∈ realizationDims a κ q η, n ≤ d ∧ (a' ≠ 0 → n + 1 ≤ d) := by
    rintro d ⟨A, b, c, d₀, hA⟩
    have h1 (i : Fin n) : (1 : ℝ) - r i ≠ 0 := (sub_pos.2 (hr i).2).ne'
    have himp : KernelLoop a' κ (eqKernel w r) unitProbe
        (actualCohortImpulse a' κ (fun i => w i / (1 - r i)) (fun i => 1 - r i)) := by
      have hck : cohortKernel (fun i => w i / (1 - r i)) (fun i => 1 - r i) = eqKernel w r := by
        funext m
        refine sum_congr rfl fun i _ => ?_
        rw [div_mul_cancel₀ _ (h1 i), sub_sub_cancel]
      rw [unit_loop_iff, ← hck]
      exact ⟨p1_impulse_zero _ _ _ _, p1_impulse_closed_loop_recursion _ _ _ _⟩
    have hx := hA _ _ ((hloop _ _).2 himp)
    refine p1_kalman_mcmillan_minimal_dimension a' κ (fun i => w i / (1 - r i)) (fun i => 1 - r i) hκ
      (fun i => sub_pos.2 (hr i).2) (fun i => by linarith [(hr i).1]) (fun i => div_ne_zero (hw i) (h1 i))
      (fun i j h => hinj (sub_right_inj.1 h)) A b c d₀ ?_ fun t => ?_
    · rw [hx 0]; simp [sysState, unitProbe]
    · rw [hx (t + 1), sysState_unit]; simp [unitProbe]
  constructor
  · intro h
    rw [add_comm]
    refine ⟨⟨_, _, _, _, realizes_of_memory (Fin.cons 0 r : Fin (n + 1) → ℝ) (Fin.cons a' fun i => κ * w i)
      fun v x hx t => ?_⟩, fun d hd => (lower d hd).2 h⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eqMem_zero]
    exact hmem v x hx t
  · intro h
    refine ⟨⟨_, _, _, _, realizes_of_memory r (fun i => κ * w i) fun v x hx t => ?_⟩, fun d hd => (lower d hd).1⟩
    have := hmem v x hx t
    rwa [h, zero_mul, zero_add] at this

/-- **Minimal realization (Theorem S2.3(i)).** Let `κ ≠ 0`, `η_i ∈ (0,1]`, `a' = a + κ M({0})`, and let `N` be the
number of rates in `(0,1)` with nonzero merged mass. The smallest state dimension of a linear system that returns the
price response to every probe sequence is `1 + N` if `a' ≠ 0` and `N` if `a' = 0`, and it is attained. -/
theorem minimal_dimension (a κ : ℝ) (hκ : κ ≠ 0) (q η : Fin K → ℝ) (hη : ∀ i, η i ∈ Set.Ioc (0 : ℝ) 1) :
    (a + κ * econMeasure q η {0} ≠ 0 → IsLeast (realizationDims a κ q η) (1 + (innerSupport q η).ncard)) ∧
    (a + κ * econMeasure q η {0} = 0 → IsLeast (realizationDims a κ q η) (innerSupport q η).ncard) := by
  obtain ⟨w, r, hinj, hr, hw, hk⟩ := reduced_economy q η hη
  exact minimal_of_reduced a κ _ hκ q η w r hinj hr hw hk

/-- Signed cancellation and repeated rates are counted correctly: two groups with opposite weights at rate `1/2` leave
a price response of dimension `1` when `a ≠ 0`, the same as with no group. -/
theorem cancellation_example (a κ : ℝ) (hκ : κ ≠ 0) (ha : a ≠ 0) :
    IsLeast (realizationDims a κ ![1, -1] ![1 / 2, 1 / 2]) 1 := by
  have hη : ∀ i, ![(1 : ℝ) / 2, 1 / 2] i ∈ Set.Ioc (0 : ℝ) 1 := fun i => by fin_cases i <;> constructor <;> norm_num
  have hM (ρ : ℝ) : econMeasure ![1, -1] ![1 / 2, 1 / 2] {ρ} = 0 := by
    rw [econMeasure, mergedMeasure_singleton, mergedWeight, sum_filter, Fin.sum_univ_two]
    norm_num [weight, rate]
    split_ifs <;> norm_num
  have h := (minimal_dimension a κ hκ ![1, -1] ![1 / 2, 1 / 2] hη).1 (by rw [hM]; simpa using ha)
  have h0 : innerSupport ![1, -1] ![(1 : ℝ) / 2, 1 / 2] = ∅ :=
    Set.eq_empty_of_forall_notMem fun ρ h => h.2 (hM ρ)
  rwa [h0, Set.ncard_empty] at h

end Paper1Revision91
