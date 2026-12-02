import Mathlib.Analysis.Matrix.Spectrum
import CurrentProofs.Paper1MergedModel

/-!
# Revision 56a: Lemma S7.1 (`lem:cm`), positive price-response geometry, for every number of groups

Paper 1, online supplement, Lemma `lem:cm`:

> In the positive, stable economy the impulse response is a nonnegative mixture of decaying exponentials,
> `h_j = ∑_ℓ ω_ℓ λ_ℓ^j`, `ω_ℓ ≥ 0`, `∑_ℓ ω_ℓ = κ`, `0 ≤ λ_ℓ < 1`. It is completely monotone and nonincreasing;
> its peak is the direct impact `κ`, even though `J` is non-normal. In price/memory coordinates the price-only
> gain is `sup_t ‖e_xᵀ J^t‖₂ = 1`.

The object is the model's own impulse response `CurrentMM.actualCohortImpulse a κ q η j`, the price
coordinate of `J^j b` for the state-space model of the supplement (`impulse_eq_matrix` identifies `J` with the
displayed matrix `cohortMatrix`, `cohortMatrix_entries`); by `CurrentMM.p1_impulse_closed_loop_recursion` it is the
solution of `h₀ = κ`, `h_{t+1} = a h_t + κ ∑_{m ≤ t} k_m h_{t-m}`, `k_m = ∑_i q_i η_i (1 - η_i)^m`
(`lem_cm_of_recursion` states the lemma for any solution of that recursion).

Proof, following the paper:

* `symTransition` is `J' = diag(0, r) + u uᵀ`, `u = (√a, √(κ q_i η_i))`; `symTransition_intertwines` is
  `J' T = T J` with `T = diag(√a, √(κ q_i / η_i))` (the paper's `J' = T J T⁻¹`), valid for all `a ≥ 0`, `q ≥ 0`.
* `impulse_succ_sym`: `h_{t+1} = κ uᵀ (J')^t u` for every `a ≥ 0` (no division by `√a`, so `a = 0` is covered
  directly instead of by continuity, and zero-weight groups need not be omitted).
* `exists_preimage_symVec`: a vector `w` with `J' w = u` and `0 ≤ wᵀu ≤ 1` (`w = e_x/√a` if `a > 0`, an explicit
  memory vector if `a = 0`), so `h_{t+1} = κ wᵀ (J')^{t+2} w`.
* Spectral theorem (`Matrix.IsHermitian.spectral_theorem`): `quad_pow_spectral`. `J' ⪰ 0`
  (`symTransition_posSemidef`) and, by a weighted Cauchy–Schwarz inequality with
  `∑_o u_o²/(1 - d_o) = S` (`symVec_budget`), `xᵀ J' x < xᵀ x` for `x ≠ 0` when `S < 1`
  (`symTransition_quad_lt`); so every eigenvalue lies in `[0, 1)`.
  `one_sub_symTransition_posDef_iff`: `I - J' ≻ 0 ↔ S < 1`.
* `impulse_mixture_option`: the mixture, with weights `κ c_ℓ² μ_ℓ` on the eigenvalues `μ_ℓ` of `J'`
  (`c = Uᵀ w`) and one extra atom at rate `0` with weight `κ (1 - wᵀu) ≥ 0` (zero when `a > 0`).
* `negDiff_iterate_mixture`: `(-Δ)^N` of a mixture; complete monotonicity, monotonicity and the peak follow.
* `pow_nonneg_rowsum_le`, `priceRow_l1_le`, `priceRow_norm_le`, `priceRow_sup`: the price row of `J^t` has
  `ℓ¹` and `ℓ²` norm at most one, with equality at `t = 0`.
* `lem_cm_positive_price_response`: the lemma. `cohortMatrix_nonnormal_example`: `J` can be non-normal in the class.
-/

open Matrix Finset

namespace Paper1Revision56

open CurrentMM

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem quad_pow_spectral (A : Matrix n n ℝ) (hA : A.IsHermitian) (x : n → ℝ) (m : ℕ) :
    x ⬝ᵥ ((A ^ m) *ᵥ x) =
      ∑ ℓ, ((star (hA.eigenvectorUnitary : Matrix n n ℝ)) *ᵥ x) ℓ ^ 2 * hA.eigenvalues ℓ ^ m := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hspec := hA.spectral_theorem
  have hid : (RCLike.ofReal ∘ hA.eigenvalues : n → ℝ) = hA.eigenvalues := by
    funext i; simp
  rw [hid] at hspec
  have hpow : A ^ m = U * diagonal (fun i => hA.eigenvalues i ^ m) * star U := by
    have e : A ^ m = ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)) hA.eigenvectorUnitary)
        (diagonal hA.eigenvalues) ^ m := congrArg (· ^ m) hspec
    rw [e, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hst : x ᵥ* U = star U *ᵥ x := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  rw [hst]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem eigenvalue_eq_quad (A : Matrix n n ℝ) (hA : A.IsHermitian) (ℓ : n) :
    hA.eigenvalues ℓ = (hA.eigenvectorBasis ℓ).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis ℓ).ofLp) := by
  rw [hA.eigenvalues_eq ℓ]
  simp

theorem eigenvector_unit (A : Matrix n n ℝ) (hA : A.IsHermitian) (ℓ : n) :
    (hA.eigenvectorBasis ℓ).ofLp ⬝ᵥ (hA.eigenvectorBasis ℓ).ofLp = 1 := by
  have h1 := hA.eigenvectorBasis.orthonormal.1 ℓ
  have h2 := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis ℓ) (hA.eigenvectorBasis ℓ)
  rw [real_inner_self_eq_norm_sq, h1] at h2
  simpa using h2.symm

theorem eigenvalues_nonneg_of_quad (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (ℓ : n) : 0 ≤ hA.eigenvalues ℓ := by
  rw [eigenvalue_eq_quad]; exact hpsd _

theorem eigenvalues_lt_one_of_quad (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hlt : ∀ x, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < x ⬝ᵥ x) (ℓ : n) : hA.eigenvalues ℓ < 1 := by
  rw [eigenvalue_eq_quad]
  have hu := eigenvector_unit A hA ℓ
  have hne : (hA.eigenvectorBasis ℓ).ofLp ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  calc _ < _ := hlt _ hne
    _ = 1 := hu

omit [DecidableEq n] in
/-- For a real symmetric matrix, `(A w) ⬝ v = w ⬝ (A v)`. -/
theorem symm_dot (A : Matrix n n ℝ) (hA : A.IsHermitian) (w v : n → ℝ) :
    (A *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

end Spectral


section Model

variable {n : ℕ}

/-- `diag(0, r₁, …, r_K)` with memory rates `r_i = 1 - η_i` (price coordinate first). -/
def rateDiag (η : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim 0 (fun i => 1 - η i)

/-- The input direction `c = (1, η₁, …, η_K)` (the probe enters `b = κ c`). -/
def inVec (η : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim 1 η

/-- The feedback row `d = (a, κ q₁, …, κ q_K)`. -/
def feedVec (a κ : ℝ) (q : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim a (fun j => κ * q j)

/-- The paper's transition matrix `J = diag(0, r) + c dᵀ` (equation (J) of the supplement). -/
def cohortMatrix (a κ : ℝ) (q η : Fin n → ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  diagonal (rateDiag η) + vecMulVec (inVec η) (feedVec a κ q)

/-- `u = (√a, √(b₁η₁), …)` with `b_i = κ q_i`. -/
noncomputable def symVec (a κ : ℝ) (q η : Fin n → ℝ) : Option (Fin n) → ℝ :=
  fun o => o.elim (Real.sqrt a) (fun i => Real.sqrt (κ * q i * η i))

/-- `T = diag(√a, √(b₁/η₁), …)`. -/
noncomputable def symScale (a κ : ℝ) (q η : Fin n → ℝ) : Option (Fin n) → ℝ :=
  fun o => o.elim (Real.sqrt a) (fun i => Real.sqrt (κ * q i / η i))

/-- The symmetric price-first transition `J' = diag(0, r) + u uᵀ`. -/
noncomputable def symTransition (a κ : ℝ) (q η : Fin n → ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  diagonal (rateDiag η) + vecMulVec (symVec a κ q η) (symVec a κ q η)

theorem diag_vecMulVec_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (d c e x : ι → ℝ) (o : ι) :
    ((diagonal d + vecMulVec c e) *ᵥ x) o = d o * x o + c o * (e ⬝ᵥ x) := by
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
  congr 1
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]

theorem symTransition_isHermitian (a κ : ℝ) (q η : Fin n → ℝ) :
    (symTransition a κ q η).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [symTransition, Matrix.add_apply, diagonal_apply, vecMulVec_apply, star_trivial]
  by_cases h : i = j
  · subst h; ring
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [h, h', ↓reduceIte]
    ring

/-- `cohortMatrix` acts as the model's linear transition `cohortLinearTransition`. -/
theorem cohortMatrix_mulVec (a κ : ℝ) (q η : Fin n → ℝ) (z : Option (Fin n) → ℝ) :
    cohortMatrix a κ q η *ᵥ z = cohortLinearTransition a κ q η z := by
  funext o
  rw [cohortMatrix, diag_vecMulVec_mulVec]
  cases o with
  | none =>
    simp [rateDiag, inVec, feedVec, cohortLinearTransition, dotProduct, Fintype.sum_option,
      Finset.mul_sum, mul_assoc]
  | some i =>
    simp [rateDiag, inVec, feedVec, cohortLinearTransition, dotProduct, Fintype.sum_option,
      Finset.mul_sum, mul_assoc]

theorem cohortMatrix_pow_mulVec (a κ : ℝ) (q η : Fin n → ℝ) (t : ℕ) (z : Option (Fin n) → ℝ) :
    (cohortMatrix a κ q η ^ t) *ᵥ z = (cohortLinearTransition a κ q η ^ t) z := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, cohortMatrix_mulVec, pow_succ', Module.End.mul_apply]

theorem cohortInputVector_eq (κ : ℝ) (η : Fin n → ℝ) : cohortInputVector κ η = κ • inVec η := by
  funext o; cases o <;> simp [cohortInputVector, inVec, mul_comm]

/-- **The impulse response is the price coordinate of `J^j b`** with the paper's `J` and `b = κ(1, η)`. -/
theorem impulse_eq_matrix (a κ : ℝ) (q η : Fin n → ℝ) (j : ℕ) :
    actualCohortImpulse a κ q η j = ((cohortMatrix a κ q η ^ j) *ᵥ (κ • inVec η)) none := by
  rw [cohortMatrix_pow_mulVec, ← cohortInputVector_eq]
  rfl

theorem sqrt_mul_div_mul (c e : ℝ) (hc : 0 ≤ c) (he : 0 < e) :
    Real.sqrt (c * e) * Real.sqrt (c / e) = c := by
  rw [← Real.sqrt_mul (by positivity)]
  have : c * e * (c / e) = c * c := by field_simp
  rw [this, Real.sqrt_mul_self hc]

theorem sqrt_div_mul_self (c e : ℝ) (hc : 0 ≤ c) (he : 0 < e) :
    Real.sqrt (c / e) * e = Real.sqrt (c * e) := by
  have : c * e = c / e * (e * e) := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul_self he.le]

/-- The symmetrized state `ζ_t = T z_t`, with `z_t = J^t b` the impulse state. -/
noncomputable def symState (a κ : ℝ) (q η : Fin n → ℝ) (t : ℕ) : Option (Fin n) → ℝ :=
  fun o => o.elim (Real.sqrt a * actualCohortImpulse a κ q η t)
    (fun i => Real.sqrt (κ * q i / η i) * cohortImpulseMemory a κ q η i t)

theorem symVec_dot_symState (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (t : ℕ) :
    symVec a κ q η ⬝ᵥ symState a κ q η t = actualCohortImpulse a κ q η (t + 1) := by
  rw [p1_impulse_price_step]
  simp only [dotProduct, Fintype.sum_option, symVec, symState, Option.elim]
  have h1 : Real.sqrt a * (Real.sqrt a * actualCohortImpulse a κ q η t) =
      a * actualCohortImpulse a κ q η t := by
    rw [← mul_assoc, Real.mul_self_sqrt ha]
  rw [h1, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, sqrt_mul_div_mul (κ * q i) (η i) (mul_nonneg hκ (hq i)) (hη i)]
  ring

theorem symState_succ (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (t : ℕ) :
    symState a κ q η (t + 1) = symTransition a κ q η *ᵥ symState a κ q η t := by
  funext o
  rw [symTransition, diag_vecMulVec_mulVec, symVec_dot_symState a κ q η ha hκ hq hη]
  cases o with
  | none => simp [symState, rateDiag, symVec]
  | some i =>
    simp only [symState, rateDiag, symVec, Option.elim]
    rw [p1_impulse_memory_step, ← sqrt_div_mul_self (κ * q i) (η i) (mul_nonneg hκ (hq i)) (hη i)]
    ring

theorem symState_zero (a κ : ℝ) (q η : Fin n → ℝ) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) :
    symState a κ q η 0 = κ • symVec a κ q η := by
  funext o
  cases o with
  | none => simp [symState, symVec, p1_impulse_zero]; ring
  | some i =>
    simp only [symState, symVec, Option.elim, p1_impulse_memory_zero, Pi.smul_apply, smul_eq_mul]
    rw [← sqrt_div_mul_self (κ * q i) (η i) (mul_nonneg hκ (hq i)) (hη i)]
    ring

theorem symState_eq_pow (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (t : ℕ) :
    symState a κ q η t = (symTransition a κ q η ^ t) *ᵥ (κ • symVec a κ q η) := by
  induction t with
  | zero => rw [symState_zero a κ q η hκ hq hη]; simp
  | succ t ih =>
    rw [symState_succ a κ q η ha hκ hq hη, ih, mulVec_mulVec, ← pow_succ']

/-- **The symmetrized impulse identity**: `h_{t+1} = κ uᵀ (J')^t u`. -/
theorem impulse_succ_sym (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (t : ℕ) :
    actualCohortImpulse a κ q η (t + 1) =
      κ * (symVec a κ q η ⬝ᵥ ((symTransition a κ q η ^ t) *ᵥ symVec a κ q η)) := by
  rw [← symVec_dot_symState a κ q η ha hκ hq hη, symState_eq_pow a κ q η ha hκ hq hη,
    mulVec_smul, dotProduct_smul, smul_eq_mul]


theorem one_sub_rateDiag_pos (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) (o : Option (Fin n)) :
    0 < 1 - rateDiag η o := by
  cases o with
  | none => simp [rateDiag]
  | some i => simp [rateDiag, hη i]

theorem rateDiag_nonneg (η : Fin n → ℝ) (hη1 : ∀ i, η i ≤ 1) (o : Option (Fin n)) :
    0 ≤ rateDiag η o := by
  cases o with
  | none => simp [rateDiag]
  | some i => simp [rateDiag, hη1 i]

theorem symTransition_quad (a κ : ℝ) (q η : Fin n → ℝ) (x : Option (Fin n) → ℝ) :
    x ⬝ᵥ (symTransition a κ q η *ᵥ x) =
      ∑ o, rateDiag η o * x o ^ 2 + (symVec a κ q η ⬝ᵥ x) ^ 2 := by
  have h : symTransition a κ q η *ᵥ x =
      fun o => rateDiag η o * x o + symVec a κ q η o * (symVec a κ q η ⬝ᵥ x) := by
    funext o; exact diag_vecMulVec_mulVec _ _ _ _ o
  rw [h, sq (symVec a κ q η ⬝ᵥ x)]
  conv_rhs => rw [dotProduct, Finset.sum_mul]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun o _ => by ring
  · exact Finset.sum_congr rfl fun o _ => by ring

/-- The feedback budget in symmetric coordinates: `∑ u_o² / (1 - d_o) = a + κ ∑ q_i = S`. -/
theorem symVec_budget (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) :
    ∑ o, symVec a κ q η o ^ 2 / (1 - rateDiag η o) = a + κ * ∑ i, q i := by
  rw [Fintype.sum_option]
  simp only [symVec, rateDiag, Option.elim, sub_zero, div_one, Real.sq_sqrt ha]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hη' := hη i
  rw [Real.sq_sqrt (by have := hq i; positivity), sub_sub_cancel,
    mul_div_cancel_right₀ _ hη'.ne']

theorem symVec_dot_sq_le (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (x : Option (Fin n) → ℝ) :
    (symVec a κ q η ⬝ᵥ x) ^ 2 ≤ (a + κ * ∑ i, q i) * ∑ o, (1 - rateDiag η o) * x o ^ 2 := by
  rw [← symVec_budget a κ q η ha hκ hq hη, dotProduct]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro o _
    have := one_sub_rateDiag_pos η hη o
    positivity
  · intro o _
    have := one_sub_rateDiag_pos η hη o
    positivity
  · intro o _
    have h1 := (one_sub_rateDiag_pos η hη o).ne'
    apply le_of_eq
    field_simp

theorem symTransition_quad_nonneg (a κ : ℝ) (q η : Fin n → ℝ) (hη1 : ∀ i, η i ≤ 1)
    (x : Option (Fin n) → ℝ) : 0 ≤ x ⬝ᵥ (symTransition a κ q η *ᵥ x) := by
  rw [symTransition_quad]
  have := Finset.sum_nonneg fun o (_ : o ∈ Finset.univ) =>
    mul_nonneg (rateDiag_nonneg η hη1 o) (sq_nonneg (x o))
  positivity

theorem symTransition_quad_lt (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (hS : a + κ * ∑ i, q i < 1)
    (x : Option (Fin n) → ℝ) (hx : x ≠ 0) :
    x ⬝ᵥ (symTransition a κ q η *ᵥ x) < x ⬝ᵥ x := by
  rw [symTransition_quad]
  have hcs := symVec_dot_sq_le a κ q η ha hκ hq hη x
  have hpos : 0 < ∑ o, (1 - rateDiag η o) * x o ^ 2 := by
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hx
    apply Finset.sum_pos' (fun o _ => mul_nonneg (one_sub_rateDiag_pos η hη o).le (sq_nonneg _))
    exact ⟨o, Finset.mem_univ _, mul_pos (one_sub_rateDiag_pos η hη o)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ho)))⟩
  have hxx : x ⬝ᵥ x = ∑ o, rateDiag η o * x o ^ 2 + ∑ o, (1 - rateDiag η o) * x o ^ 2 := by
    rw [← Finset.sum_add_distrib, dotProduct]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [hxx]
  nlinarith

/-- A vector `w` with `J' w = u` and `0 ≤ wᵀu ≤ 1` (for `a > 0`, `w = e_x/√a`; for `a = 0` an explicit
memory vector). -/
theorem exists_preimage_symVec (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hη1 : ∀ i, η i < 1) :
    ∃ w : Option (Fin n) → ℝ, symTransition a κ q η *ᵥ w = symVec a κ q η ∧
      0 ≤ w ⬝ᵥ symVec a κ q η ∧ w ⬝ᵥ symVec a κ q η ≤ 1 := by
  rcases ha.lt_or_eq with ha' | ha'
  · set w : Option (Fin n) → ℝ := fun o => o.elim (1 / Real.sqrt a) (fun _ => 0) with hw
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha'
    have hdot : w ⬝ᵥ symVec a κ q η = 1 := by
      simp only [hw, dotProduct, Fintype.sum_option, Option.elim, zero_mul, Finset.sum_const_zero,
        add_zero, symVec]
      field_simp
    refine ⟨w, ?_, by rw [hdot]; norm_num, le_of_eq hdot⟩
    funext o
    rw [symTransition, diag_vecMulVec_mulVec, dotProduct_comm, hdot]
    cases o with
    | none => simp [rateDiag]
    | some i => simp [hw, rateDiag]
  · subst ha'
    set u := symVec 0 κ q η with hu
    have hr : ∀ i, 0 < 1 - η i := fun i => by linarith [hη1 i]
    set σ := ∑ i, u (some i) ^ 2 / (1 - η i) with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hr i).le
    set w : Option (Fin n) → ℝ := fun o => o.elim 0 (fun i => u (some i) / ((1 - η i) * (1 + σ)))
      with hw
    have hdot : w ⬝ᵥ u = σ / (1 + σ) := by
      simp only [hw, dotProduct, Fintype.sum_option, Option.elim, zero_mul, zero_add]
      rw [hσ, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hr i).ne'
      field_simp
    have h1σ : 0 < 1 + σ := by linarith
    refine ⟨w, ?_, ?_, ?_⟩
    · funext o
      rw [symTransition, diag_vecMulVec_mulVec, dotProduct_comm, ← hu, hdot]
      cases o with
      | none => simp [hu, symVec, rateDiag, hw]
      | some i =>
        simp only [hw, rateDiag, Option.elim]
        have := (hr i).ne'
        field_simp
    · rw [hdot]; positivity
    · rw [hdot, div_le_one h1σ]; linarith



/-- **Mixture representation on the eigen-index** (`Option` adds one atom at rate `0`). -/
theorem impulse_mixture_option (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (hS : a + κ * ∑ i, q i < 1) :
    ∃ ω lam : Option (Option (Fin n)) → ℝ, (∀ ℓ, 0 ≤ ω ℓ) ∧ ∑ ℓ, ω ℓ = κ ∧
      (∀ ℓ, 0 ≤ lam ℓ ∧ lam ℓ < 1) ∧
      ∀ j, actualCohortImpulse a κ q η j = ∑ ℓ, ω ℓ * lam ℓ ^ j := by
  obtain ⟨w, hw, hw0, hw1⟩ := exists_preimage_symVec a κ q η ha hη1
  have hH := symTransition_isHermitian a κ q η
  have hμ0 : ∀ ℓ, 0 ≤ hH.eigenvalues ℓ :=
    eigenvalues_nonneg_of_quad _ hH (symTransition_quad_nonneg a κ q η fun i => (hη1 i).le)
  have hμ1 : ∀ ℓ, hH.eigenvalues ℓ < 1 :=
    eigenvalues_lt_one_of_quad _ hH (symTransition_quad_lt a κ q η ha hκ hq hη hS)
  set μ := hH.eigenvalues with hμ
  set c := (star (hH.eigenvectorUnitary : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)) *ᵥ w with hc
  have hwu : w ⬝ᵥ symVec a κ q η = ∑ ℓ, c ℓ ^ 2 * μ ℓ := by
    have h1 := quad_pow_spectral (symTransition a κ q η) hH w 1
    rw [pow_one, hw] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [pow_one]
  refine ⟨fun o => o.elim (κ * (1 - w ⬝ᵥ symVec a κ q η)) (fun ℓ => κ * c ℓ ^ 2 * μ ℓ),
    fun o => o.elim 0 μ, ?_, ?_, ?_, ?_⟩
  · intro o
    cases o with
    | none => exact mul_nonneg hκ (by linarith)
    | some ℓ =>
      have := hμ0 ℓ
      exact mul_nonneg (mul_nonneg hκ (sq_nonneg _)) this
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hwu, ← Finset.sum_congr rfl fun ℓ _ => (mul_assoc κ (c ℓ ^ 2) (μ ℓ)).symm, ← Finset.mul_sum]
    ring
  · intro o
    cases o with
    | none => exact ⟨le_refl 0, one_pos⟩
    | some ℓ => exact ⟨hμ0 ℓ, hμ1 ℓ⟩
  · intro j
    rw [Fintype.sum_option]
    simp only [Option.elim]
    cases j with
    | zero =>
      rw [p1_impulse_zero]
      simp only [pow_zero, mul_one]
      rw [hwu, ← Finset.sum_congr rfl fun ℓ _ => (mul_assoc κ (c ℓ ^ 2) (μ ℓ)).symm, ← Finset.mul_sum]
      ring
    | succ t =>
      rw [impulse_succ_sym a κ q η ha hκ hq hη t, ← hw, symm_dot _ hH, mulVec_mulVec, mulVec_mulVec]
      have hp : symTransition a κ q η * symTransition a κ q η ^ t * symTransition a κ q η =
          symTransition a κ q η ^ (t + 2) := by
        rw [pow_succ, pow_succ']
      rw [hp, quad_pow_spectral _ hH w (t + 2), ← hc, ← hμ]
      rw [zero_pow (Nat.succ_ne_zero t), mul_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- Iterated backward difference `(-Δ) f (j) = f j - f (j + 1)`. -/
def negDiff (f : ℕ → ℝ) : ℕ → ℝ := fun j => f j - f (j + 1)

theorem negDiff_iterate_mixture {ι : Type*} [Fintype ι] (ω lam : ι → ℝ) (N : ℕ) :
    negDiff^[N] (fun j => ∑ ℓ, ω ℓ * lam ℓ ^ j) =
      fun j => ∑ ℓ, ω ℓ * lam ℓ ^ j * (1 - lam ℓ) ^ N := by
  induction N with
  | zero => funext j; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    simp only [negDiff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by ring


/-- Complete monotonicity of a sequence: `(-Δ)^N f (j) ≥ 0` for all `N, j`. -/
def CompletelyMonotoneSeq (f : ℕ → ℝ) : Prop := ∀ N j, 0 ≤ negDiff^[N] f j

theorem cohortMatrix_apply (a κ : ℝ) (q η : Fin n → ℝ) (o o' : Option (Fin n)) :
    cohortMatrix a κ q η o o' = (if o = o' then rateDiag η o else 0) + inVec η o * feedVec a κ q o' := by
  simp only [cohortMatrix, Matrix.add_apply, diagonal_apply, vecMulVec_apply]

/-- The entries of `cohortMatrix` are those of the displayed matrix `J` of the supplement. -/
theorem cohortMatrix_entries (a κ : ℝ) (q η : Fin n → ℝ) :
    cohortMatrix a κ q η none none = a ∧
    (∀ j, cohortMatrix a κ q η none (some j) = κ * q j) ∧
    (∀ i, cohortMatrix a κ q η (some i) none = η i * a) ∧
    (∀ i j, cohortMatrix a κ q η (some i) (some j) =
      (if i = j then 1 - η i else 0) + η i * (κ * q j)) := by
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩ <;>
    simp [cohortMatrix_apply, rateDiag, inVec, feedVec]

theorem cohortMatrix_nonneg (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (o o' : Option (Fin n)) :
    0 ≤ cohortMatrix a κ q η o o' := by
  rw [cohortMatrix_apply]
  have h1 : 0 ≤ (if o = o' then rateDiag η o else 0) := by
    split_ifs
    · exact rateDiag_nonneg η hη1 o
    · exact le_refl 0
  have h2 : 0 ≤ inVec η o := by
    cases o with
    | none => simp [inVec]
    | some i => exact hη0 i
  have h3 : 0 ≤ feedVec a κ q o' := by
    cases o' with
    | none => exact ha
    | some j => exact mul_nonneg hκ (hq j)
  exact add_nonneg h1 (mul_nonneg h2 h3)

theorem cohortMatrix_rowsum (a κ : ℝ) (q η : Fin n → ℝ) (o : Option (Fin n)) :
    ∑ o', cohortMatrix a κ q η o o' = rateDiag η o + inVec η o * (a + κ * ∑ i, q i) := by
  simp only [cohortMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.mul_sum, Fintype.sum_option, feedVec, Option.elim]

theorem cohortMatrix_rowsum_le (a κ : ℝ) (q η : Fin n → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hS : a + κ * ∑ i, q i ≤ 1) (o : Option (Fin n)) :
    ∑ o', cohortMatrix a κ q η o o' ≤ 1 := by
  rw [cohortMatrix_rowsum]
  cases o with
  | none => simpa [rateDiag, inVec] using hS
  | some i =>
    simp only [rateDiag, inVec, Option.elim]
    nlinarith [hη0 i]

/-- Powers of a nonnegative matrix with row sums at most one keep both properties. -/
theorem pow_nonneg_rowsum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i, ∑ j, A i j ≤ 1) (t : ℕ) :
    (∀ i j, 0 ≤ (A ^ t) i j) ∧ ∀ i, ∑ j, (A ^ t) i j ≤ 1 := by
  induction t with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_zero, one_apply]; split_ifs <;> norm_num
    · simp [one_apply]
  | succ t ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih0 i k) (h0 k j)
    · rw [pow_succ]
      simp only [mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k, ∑ j, (A ^ t) i k * A k j = ∑ k, (A ^ t) i k * ∑ j, A k j := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ k, (A ^ t) i k * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (ih0 i k)
        _ ≤ 1 := by simpa using ih1 i

/-- The price row `e_xᵀ J^t` as a vector of `ℓ²(Option (Fin n))`. -/
noncomputable def priceRow (a κ : ℝ) (q η : Fin n → ℝ) (t : ℕ) : EuclideanSpace ℝ (Option (Fin n)) :=
  WithLp.toLp 2 (fun k => (cohortMatrix a κ q η ^ t) none k)

theorem priceRow_l1_le (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (hS : a + κ * ∑ i, q i ≤ 1)
    (t : ℕ) : ∑ k, |(cohortMatrix a κ q η ^ t) none k| ≤ 1 := by
  obtain ⟨h0, h1⟩ := pow_nonneg_rowsum_le (cohortMatrix a κ q η)
    (cohortMatrix_nonneg a κ q η ha hκ hq hη0 hη1) (cohortMatrix_rowsum_le a κ q η hη0 hS) t
  calc ∑ k, |(cohortMatrix a κ q η ^ t) none k| = ∑ k, (cohortMatrix a κ q η ^ t) none k :=
        Finset.sum_congr rfl fun k _ => abs_of_nonneg (h0 none k)
    _ ≤ 1 := h1 none

theorem priceRow_norm_le (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (hS : a + κ * ∑ i, q i ≤ 1)
    (t : ℕ) : ‖priceRow a κ q η t‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := pow_nonneg_rowsum_le (cohortMatrix a κ q η)
    (cohortMatrix_nonneg a κ q η ha hκ hq hη0 hη1) (cohortMatrix_rowsum_le a κ q η hη0 hS) t
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k, ‖(priceRow a κ q η t).ofLp k‖ ^ 2 ≤ 1 := by
    calc ∑ k, ‖(priceRow a κ q η t).ofLp k‖ ^ 2 = ∑ k, ((cohortMatrix a κ q η ^ t) none k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by simp [priceRow]
      _ ≤ ∑ k, (cohortMatrix a κ q η ^ t) none k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk0 := h0 none k
          have hk1 : (cohortMatrix a κ q η ^ t) none k ≤ 1 :=
            le_trans (Finset.single_le_sum (fun k' _ => h0 none k') (Finset.mem_univ k)) (h1 none)
          nlinarith
      _ ≤ 1 := h1 none
  calc √(∑ k, ‖(priceRow a κ q η t).ofLp k‖ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hsum
    _ = 1 := Real.sqrt_one

theorem priceRow_norm_zero (a κ : ℝ) (q η : Fin n → ℝ) : ‖priceRow a κ q η 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [priceRow, one_apply]

/-- **Price-only gain**: `sup_t ‖e_xᵀ J^t‖₂ = 1`. -/
theorem priceRow_sup (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (hS : a + κ * ∑ i, q i ≤ 1) :
    (⨆ t : ℕ, ‖priceRow a κ q η t‖) = 1 := by
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (priceRow_norm_le a κ q η ha hκ hq hη0 hη1 hS)
  intro w hw
  exact ⟨0, by rw [priceRow_norm_zero]; exact hw⟩


/-- `T c = u` (the input direction is sent to `u`, so the input `b = κ c` becomes `κ u`). -/
theorem symScale_mul_inVec (a κ : ℝ) (q η : Fin n → ℝ) (hκ : 0 ≤ κ) (hq : ∀ i, 0 ≤ q i)
    (hη : ∀ i, 0 < η i) (o : Option (Fin n)) :
    symScale a κ q η o * inVec η o = symVec a κ q η o := by
  cases o with
  | none => simp [symScale, inVec, symVec]
  | some i =>
    simp only [symScale, inVec, symVec, Option.elim]
    exact sqrt_div_mul_self (κ * q i) (η i) (mul_nonneg hκ (hq i)) (hη i)

/-- `T u = d` (the feedback row is `d = T u`). -/
theorem symScale_mul_symVec (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) (o : Option (Fin n)) :
    symScale a κ q η o * symVec a κ q η o = feedVec a κ q o := by
  cases o with
  | none => simp [symScale, symVec, feedVec, Real.mul_self_sqrt ha]
  | some i =>
    simp only [symScale, symVec, feedVec, Option.elim]
    rw [mul_comm]
    exact sqrt_mul_div_mul (κ * q i) (η i) (mul_nonneg hκ (hq i)) (hη i)

/-- **The symmetrization `J' T = T J`** (`J' = T J T⁻¹` when `T` is invertible, i.e. `a > 0` and all
`q_i > 0`). The identity holds for every `a ≥ 0` and `q ≥ 0`. -/
theorem symTransition_intertwines (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) :
    symTransition a κ q η * diagonal (symScale a κ q η) =
      diagonal (symScale a κ q η) * cohortMatrix a κ q η := by
  ext o o'
  rw [mul_diagonal, diagonal_mul, cohortMatrix_apply]
  simp only [symTransition, Matrix.add_apply, diagonal_apply, vecMulVec_apply]
  rw [← symScale_mul_symVec a κ q η ha hκ hq hη o', ← symScale_mul_inVec a κ q η hκ hq hη o]
  split_ifs with h
  · subst h; ring
  · ring

/-- `J'` is positive semidefinite. -/
theorem symTransition_posSemidef (a κ : ℝ) (q η : Fin n → ℝ) (hη1 : ∀ i, η i ≤ 1) :
    (symTransition a κ q η).PosSemidef := by
  have h1 : (diagonal (rateDiag η)).PosSemidef :=
    PosSemidef.diagonal (fun o => rateDiag_nonneg η hη1 o)
  have h2 := posSemidef_vecMulVec_self_star (symVec a κ q η)
  rw [star_trivial] at h2
  exact h1.add h2

/-- **Stability in symmetric coordinates**: `I - J' ≻ 0` iff the feedback budget `S = a + κ ∑ q_i`
is below one. -/
theorem one_sub_symTransition_posDef_iff (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 < η i) :
    (1 - symTransition a κ q η).PosDef ↔ a + κ * ∑ i, q i < 1 := by
  have hH : (1 - symTransition a κ q η).IsHermitian :=
    isHermitian_one.sub (symTransition_isHermitian a κ q η)
  have hquad : ∀ x : Option (Fin n) → ℝ, x ⬝ᵥ ((1 - symTransition a κ q η) *ᵥ x) =
      x ⬝ᵥ x - x ⬝ᵥ (symTransition a κ q η *ᵥ x) := by
    intro x; rw [sub_mulVec, one_mulVec, dotProduct_sub]
  constructor
  · intro hpd
    set u := symVec a κ q η with hu
    set S := a + κ * ∑ i, q i with hS
    set x : Option (Fin n) → ℝ := fun o => u o / (1 - rateDiag η o) with hx
    have hux : u ⬝ᵥ x = S := by
      rw [hS, ← symVec_budget a κ q η ha hκ hq hη, dotProduct]
      exact Finset.sum_congr rfl fun o _ => by rw [hx]; ring
    have hxx : ∑ o, rateDiag η o * x o ^ 2 + ∑ o, (1 - rateDiag η o) * x o ^ 2 = x ⬝ᵥ x := by
      rw [← Finset.sum_add_distrib, dotProduct]
      exact Finset.sum_congr rfl fun o _ => by ring
    have hxd : ∑ o, (1 - rateDiag η o) * x o ^ 2 = S := by
      rw [← hux, dotProduct]
      refine Finset.sum_congr rfl fun o _ => ?_
      have := (one_sub_rateDiag_pos η hη o).ne'
      rw [hx]; field_simp
    by_cases hx0 : x = 0
    · have hS0 : S = 0 := by rw [← hux, hx0, dotProduct_zero]
      rw [hS0]; norm_num
    · have hpos := hpd.dotProduct_mulVec_pos hx0
      rw [star_trivial, hquad, symTransition_quad, ← hxx, hux, hxd] at hpos
      have hS0 : 0 ≤ S := by
        rw [← hxd]
        exact Finset.sum_nonneg fun o _ =>
          mul_nonneg (one_sub_rateDiag_pos η hη o).le (sq_nonneg _)
      nlinarith
  · intro hS
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    rw [star_trivial, hquad]
    have := symTransition_quad_lt a κ q η ha hκ hq hη hS x hx
    linarith

/-- The paper's budget `a + κ ∑ w_i/(1 - r_i)` (with `w_i = q_i η_i`, `r_i = 1 - η_i`) is `S = a + κ ∑ q_i`. -/
theorem budget_eq (a κ : ℝ) (q η : Fin n → ℝ) (hη : ∀ i, 0 < η i) :
    a + κ * ∑ i, q i * η i / (1 - (1 - η i)) = a + κ * ∑ i, q i := by
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_sub_cancel, mul_div_cancel_right₀ _ (hη i).ne']

/-- The index equivalence `Fin (n + 2) ≃ Option (Option (Fin n))`. -/
def mixIndex (n : ℕ) : Fin (n + 2) ≃ Option (Option (Fin n)) :=
  (finSuccEquiv (n + 1)).trans (Equiv.optionCongr (finSuccEquiv n))

/-- **Lemma S7.1 (`lem:cm`), positive price-response geometry.** In the positive, stable economy
(`a ≥ 0`, `κ > 0`, `q_i ≥ 0`, `η_i ∈ (0, 1)`, budget `S = a + κ ∑ q_i < 1`) the model's impulse response
`h_j = e_xᵀ J^j b` is a nonnegative mixture of at most `K + 2` decaying exponentials with weights summing to `κ`;
it is completely monotone and nonincreasing; its peak is `h₀ = κ`; and the price-only gain
`sup_t ‖e_xᵀ J^t‖₂` equals `1`. -/
theorem lem_cm_positive_price_response (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (hS : a + κ * ∑ i, q i < 1) :
    (∃ ω lam : Fin (n + 2) → ℝ, (∀ ℓ, 0 ≤ ω ℓ) ∧ ∑ ℓ, ω ℓ = κ ∧ (∀ ℓ, 0 ≤ lam ℓ ∧ lam ℓ < 1) ∧
        ∀ j, actualCohortImpulse a κ q η j = ∑ ℓ, ω ℓ * lam ℓ ^ j) ∧
    CompletelyMonotoneSeq (actualCohortImpulse a κ q η) ∧
    Antitone (actualCohortImpulse a κ q η) ∧
    actualCohortImpulse a κ q η 0 = κ ∧ (∀ j, actualCohortImpulse a κ q η j ≤ κ) ∧
    (⨆ t : ℕ, ‖priceRow a κ q η t‖) = 1 := by
  obtain ⟨ω, lam, hω, hsum, hlam, hrep⟩ :=
    impulse_mixture_option a κ q η ha hκ.le hq hη0 hη1 hS
  have hfun : actualCohortImpulse a κ q η = fun j => ∑ ℓ, ω ℓ * lam ℓ ^ j := funext hrep
  have hcm : CompletelyMonotoneSeq (actualCohortImpulse a κ q η) := by
    intro N j
    rw [hfun, negDiff_iterate_mixture]
    exact Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (mul_nonneg (hω ℓ) (pow_nonneg (hlam ℓ).1 j))
        (pow_nonneg (by linarith [(hlam ℓ).2]) N)
  have hanti : Antitone (actualCohortImpulse a κ q η) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have := hcm 1 j
    simp only [Function.iterate_one, negDiff] at this
    linarith
  refine ⟨⟨fun ℓ => ω (mixIndex n ℓ), fun ℓ => lam (mixIndex n ℓ), fun ℓ => hω _, ?_,
      fun ℓ => hlam _, fun j => ?_⟩, hcm, hanti, p1_impulse_zero a κ q η, fun j => ?_, ?_⟩
  · rw [Equiv.sum_comp (mixIndex n) ω, hsum]
  · rw [hrep j]
    exact (Equiv.sum_comp (mixIndex n) (fun ℓ => ω ℓ * lam ℓ ^ j)).symm
  · rw [← p1_impulse_zero a κ q η]
    exact hanti (Nat.zero_le j)
  · exact priceRow_sup a κ q η ha hκ.le hq (fun i => (hη0 i).le) (fun i => (hη1 i).le) hS.le


/-- **The lemma for the paper's scalar recursion.** Any sequence with `h₀ = κ` and
`h_{t+1} = a h_t + κ ∑_{m ≤ t} k_m h_{t-m}`, `k_m = ∑_i q_i η_i (1 - η_i)^m`, is the model's impulse response,
so it has the properties of `lem_cm_positive_price_response`. -/
theorem lem_cm_of_recursion (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (hS : a + κ * ∑ i, q i < 1)
    (h : ℕ → ℝ) (h0 : h 0 = κ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ m ∈ Finset.range (t + 1), cohortKernel q η m * h (t - m)) :
    (∃ ω lam : Fin (n + 2) → ℝ, (∀ ℓ, 0 ≤ ω ℓ) ∧ ∑ ℓ, ω ℓ = κ ∧ (∀ ℓ, 0 ≤ lam ℓ ∧ lam ℓ < 1) ∧
        ∀ j, h j = ∑ ℓ, ω ℓ * lam ℓ ^ j) ∧
    CompletelyMonotoneSeq h ∧ Antitone h ∧ (∀ j, h j ≤ h 0) := by
  have heq : h = actualCohortImpulse a κ q η := funext
    (p1_thm_merged_kernel_from_measure a κ (cohortKernel q η) h (actualCohortImpulse a κ q η)
      h0 (p1_impulse_zero a κ q η) hrec (p1_impulse_closed_loop_recursion a κ q η))
  subst heq
  obtain ⟨hmix, hcm, hanti, -, -, -⟩ := lem_cm_positive_price_response a κ q η ha hκ hq hη0 hη1 hS
  exact ⟨hmix, hcm, hanti, fun j => hanti (Nat.zero_le j)⟩

/-- A positive, stable economy (`a = 1/2`, `κ = 1/4`, one group with `q = η = 1/2`, so `S = 5/8 < 1`) in which
`J` is not normal: the conclusions above do not rest on normality of `J`. -/
theorem cohortMatrix_nonnormal_example :
    (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 2 + 1 / 4 * ∑ _i : Fin 1, (1 : ℝ) / 2 < 1 ∧
    cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2) *
        (cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2))ᵀ ≠
      (cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2))ᵀ *
        cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun h => ?_⟩
  have := congrFun (congrFun h none) none
  simp [mul_apply, Fintype.sum_option, cohortMatrix_apply, rateDiag, inVec, feedVec] at this
  norm_num at this

end Model

end Paper1Revision56
