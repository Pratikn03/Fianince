/-
# PublicationRevision56b — Supplement Theorem S8.3 (`thm:rents`): rents from a misjudged aggregate response

Paper: `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.tex`, Theorem `thm:rents`
and the market described in the paragraph "A misjudged dealer and a targeted halt" just above it.

Model (as in the paper): dates `t = 0, …, T-1` (`Fin T`), price changes `s_t = λ (y_t - f̂_t)`, total flow
`y_t = x_t + z_t + f_t`, `f_t = ∑_{m<t} k_m s_{t-1-m}`, `f̂_t = ∑_{m<t} k̂_m s_{t-1-m}`, prices
`p_t = ∑_{u ≤ t} s_u`, insider orders `x = v b`, realized profit `∑_t (v - p_t) x_t`.
`Δk = k - k̂`, `ε = ∑_{m ≤ T-2} |Δk_m|`, `C` lower-triangular ones, `L_{t,u} = Δk_{t-1-u}` for `u < t`,
`A = λ C (I - λ L)⁻¹`, `Q = (A + Aᵀ)/2`, `V(Δk) = (Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏`.

Final theorems:
* `rents_part_i`      — (i): expected profit `= Σ₀ (𝟏ᵀ b - bᵀ A b)` derived from the model, and the optimum.
* `rents_part_ii`     — (ii): `Q ≻ 0` and `|V(Δk) - V(0)| ≤ 2 Σ₀ T² ε / (1 - λ ε)`.
* `rents_part_iii`    — (iii): `V(0)`, `ω_m > 0`, and `|R| ≤ Σ₀ λ (25T+5)/4 · ε²`
                        (`rents_remainder_bound` has the sharper constant); `rents_exact_order`.
* `rents_part_iv`     — (iv): the `O_p(n^{-1/2})` transfer; `rents_part_iv_event` for one `n`.
* `rents_market_exists`, `rents_condition_zero` — the hypotheses are satisfiable.

The Euclidean operator-norm steps of the paper are done by hand (Schur test, `schur_test`), with
`nrm x = √(x ⬝ᵥ x)`. The optimization step reuses `CurrentMM.p1_rents_value`.
Differences from the paper are listed in `PublicationRevision56b_CORRESPONDENCE.md`.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.Independence.Integration
import CurrentProofs.Paper1EquilibriumExtras

open Matrix Finset MeasureTheory ProbabilityTheory

namespace Paper1Revision56b

section Defs

variable {T : ℕ}

/-- The all-ones vector `𝟏 ∈ ℝ^T`. -/
def onesVec (T : ℕ) : Fin T → ℝ := fun _ => 1

/-- `C`: the lower-triangular matrix of ones (`p = C s`). -/
def onesLower (T : ℕ) : Matrix (Fin T) (Fin T) ℝ := fun t u => if u ≤ t then 1 else 0

/-- `L`: the strictly lower Toeplitz matrix of the kernel error, `L_{t, t-1-m} = Δk_m`. -/
def errToeplitz (T : ℕ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun t u => if u < t then dk ((t : ℕ) - 1 - u) else 0

/-- `ε = ∑_{m ≤ T-2} |Δk_m|`. -/
def kernelErr (T : ℕ) (dk : ℕ → ℝ) : ℝ := ∑ m ∈ range (T - 1), |dk m|

/-- `I - λ L`. -/
def rentM (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ := 1 - lam • errToeplitz T dk

/-- `A = λ C (I - λ L)⁻¹`. -/
noncomputable def rentA (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (lam • onesLower T) * (rentM T lam dk)⁻¹

/-- `Q = (A + Aᵀ)/2`. -/
noncomputable def rentQ (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (1 / 2 : ℝ) • (rentA T lam dk + (rentA T lam dk)ᵀ)

/-- The insider's value `V(Δk) = (Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏`. -/
noncomputable def rentValue (T : ℕ) (Sig0 lam : ℝ) (dk : ℕ → ℝ) : ℝ :=
  Sig0 / 4 * (onesVec T ⬝ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T))

/-- Feedback flow predicted from past price changes by a kernel `k`: `∑_{m<t} k_m s_{t-1-m}`
(written with `u = t - 1 - m`; see `kernelFlow_eq_range`). -/
def kernelFlow (k : ℕ → ℝ) (s : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ u : Fin T, if u < t then k ((t : ℕ) - 1 - u) * s u else 0

/-- Extension of a finite path by zero. -/
def extendPath (s : Fin T → ℝ) (j : ℕ) : ℝ := if h : j < T then s ⟨j, h⟩ else 0

/-- **The market of Theorem `thm:rents`.** Price changes `s_t = λ (y_t - f̂_t)`, total flow
`y_t = x_t + z_t + f_t`, true feedback flow `f_t = ∑_{m<t} k_m s_{t-1-m}`, predicted flow
`f̂_t = ∑_{m<t} k̂_m s_{t-1-m}`. -/
def IsDealerPath (lam : ℝ) (k kh : ℕ → ℝ) (x z s : Fin T → ℝ) : Prop :=
  ∀ t, s t = lam * ((x t + z t + kernelFlow k s t) - kernelFlow kh s t)

/-- Price path `p_t = ∑_{u ≤ t} s_u` (`p_{-1} = 0`). -/
def pricePath (s : Fin T → ℝ) (t : Fin T) : ℝ := ∑ u : Fin T, if u ≤ t then s u else 0

/-- Realized insider profit `∑_t (v - p_t) x_t`. -/
def insiderProfit (v : ℝ) (x s : Fin T → ℝ) : ℝ := ∑ t, (v - pricePath s t) * x t

/-- The insider's expected-profit objective `J(b) = Σ₀ (𝟏ᵀ b - bᵀ A b)`. -/
noncomputable def rentObjective (T : ℕ) (Sig0 lam : ℝ) (dk : ℕ → ℝ) (b : Fin T → ℝ) : ℝ :=
  Sig0 * (onesVec T ⬝ᵥ b - b ⬝ᵥ (rentA T lam dk *ᵥ b))

end Defs

section Algebra

variable {T : ℕ}

theorem sum_range_ite_lt (g : ℕ → ℝ) (t T : ℕ) (ht : t ≤ T) :
    ∑ u ∈ range T, (if u < t then g u else 0) = ∑ u ∈ range t, g u := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 ht)]
  · exact Finset.sum_congr rfl fun u hu => ite_eq_left (Finset.mem_range.1 hu)
  · intro u _ hu
    exact ite_eq_right (by simpa using hu)

theorem kernelFlow_eq_range (k : ℕ → ℝ) (s : Fin T → ℝ) (t : Fin T) :
    kernelFlow k s t = ∑ m ∈ range t, k m * extendPath s ((t : ℕ) - 1 - m) := by
  have h1 : kernelFlow k s t = ∑ u ∈ range T,
      (if u < (t : ℕ) then k ((t : ℕ) - 1 - u) * extendPath s u else 0) := by
    rw [kernelFlow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [extendPath, dite_eq_left u.isLt, Fin.lt_def]
  rw [h1, sum_range_ite_lt _ t T t.isLt.le]
  rw [← Finset.sum_range_reflect (fun m => k m * extendPath s ((t : ℕ) - 1 - m))]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  congr 2
  omega

theorem errToeplitz_mulVec (k kh : ℕ → ℝ) (s : Fin T → ℝ) (t : Fin T) :
    (errToeplitz T (k - kh) *ᵥ s) t = kernelFlow k s t - kernelFlow kh s t := by
  simp only [mulVec, dotProduct, errToeplitz, kernelFlow, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem rentM_det (lam : ℝ) (dk : ℕ → ℝ) : (rentM T lam dk).det = 1 := by
  have hlow : (rentM T lam dk).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [rentM, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hij'), Matrix.smul_apply,
      errToeplitz, ite_eq_right (not_lt.2 hij'.le), smul_zero, sub_zero]
  rw [det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [rentM, errToeplitz]

theorem rentM_isUnit_det (lam : ℝ) (dk : ℕ → ℝ) : IsUnit (rentM T lam dk).det := by
  rw [rentM_det]; exact isUnit_one

theorem rentM_mulVec_inv (lam : ℝ) (dk : ℕ → ℝ) (y : Fin T → ℝ) :
    rentM T lam dk *ᵥ ((rentM T lam dk)⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (rentM_isUnit_det lam dk), one_mulVec]

theorem rentM_inv_mulVec (lam : ℝ) (dk : ℕ → ℝ) (y : Fin T → ℝ) :
    (rentM T lam dk)⁻¹ *ᵥ (rentM T lam dk *ᵥ y) = y := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (rentM_isUnit_det lam dk), one_mulVec]

/-- **The dealer rule in matrix form**: `s = λ (x + z + L s)`, i.e. `s = λ (I - λ L)⁻¹ (x + z)`. -/
theorem isDealerPath_iff (lam : ℝ) (k kh : ℕ → ℝ) (x z s : Fin T → ℝ) :
    IsDealerPath lam k kh x z s ↔ s = lam • ((rentM T lam (k - kh))⁻¹ *ᵥ (x + z)) := by
  have key : IsDealerPath lam k kh x z s ↔ rentM T lam (k - kh) *ᵥ s = lam • (x + z) := by
    constructor
    · intro h
      funext t
      have := h t
      simp only [rentM, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, errToeplitz_mulVec, Pi.add_apply]
      linarith
    · intro h t
      have := congrFun h t
      simp only [rentM, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, errToeplitz_mulVec, Pi.add_apply] at this
      linarith
  rw [key]
  constructor
  · intro h
    rw [← mulVec_smul, ← h, rentM_inv_mulVec]
  · intro h
    rw [h, mulVec_smul, rentM_mulVec_inv]

/-- The dealer's path exists (and is unique) for every order flow. -/
theorem dealerPath_exists (lam : ℝ) (k kh : ℕ → ℝ) (x z : Fin T → ℝ) :
    IsDealerPath lam k kh x z (lam • ((rentM T lam (k - kh))⁻¹ *ᵥ (x + z))) :=
  (isDealerPath_iff lam k kh x z _).2 rfl

theorem pricePath_eq (s : Fin T → ℝ) : pricePath s = onesLower T *ᵥ s := by
  funext t
  simp only [pricePath, mulVec, dotProduct, onesLower]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-- **Realized profit** with `x = v b`: `v² (𝟏ᵀ b - bᵀ A b) - v bᵀ A z`. -/
theorem insiderProfit_eq (lam : ℝ) (k kh : ℕ → ℝ) (b z s : Fin T → ℝ) (v : ℝ)
    (hs : IsDealerPath lam k kh (v • b) z s) :
    insiderProfit v (v • b) s =
      v ^ 2 * (onesVec T ⬝ᵥ b - b ⬝ᵥ (rentA T lam (k - kh) *ᵥ b)) -
        v * (b ⬝ᵥ (rentA T lam (k - kh) *ᵥ z)) := by
  rw [isDealerPath_iff] at hs
  have hp : pricePath s = rentA T lam (k - kh) *ᵥ (v • b + z) := by
    rw [pricePath_eq, hs, rentA, mulVec_smul, ← mulVec_mulVec, smul_mulVec]
  have hprof : insiderProfit v (v • b) s = v * (onesVec T ⬝ᵥ (v • b)) - (v • b) ⬝ᵥ pricePath s := by
    simp only [insiderProfit, onesVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => by ring
    · exact Finset.sum_congr rfl fun t _ => by ring
  rw [hprof, hp, mulVec_add, mulVec_smul, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring


/-- `b ⬝ (A z) = ∑_t (bᵀ A)_t z_t`. -/
theorem dot_mulVec_eq_sum (A : Matrix (Fin T) (Fin T) ℝ) (b z : Fin T → ℝ) :
    b ⬝ᵥ (A *ᵥ z) = ∑ t, (b ᵥ* A) t * z t := by
  rw [dotProduct_mulVec]; rfl

theorem dot_transpose_mulVec (A : Matrix (Fin T) (Fin T) ℝ) (x y : Fin T → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

/-- For a symmetric matrix, `(Q w) ⬝ v = w ⬝ (Q v)`. -/
theorem symm_dot_of_transpose (Q : Matrix (Fin T) (Fin T) ℝ) (hQ : Qᵀ = Q) (w v : Fin T → ℝ) :
    (Q *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (Q *ᵥ v) := by
  rw [dotProduct_comm, ← dot_transpose_mulVec, hQ]

theorem rentQ_transpose (lam : ℝ) (dk : ℕ → ℝ) : (rentQ T lam dk)ᵀ = rentQ T lam dk := by
  rw [rentQ, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- The quadratic form of `Q` is that of `A`. -/
theorem rentQ_quad (lam : ℝ) (dk : ℕ → ℝ) (x : Fin T → ℝ) :
    x ⬝ᵥ (rentQ T lam dk *ᵥ x) = x ⬝ᵥ (rentA T lam dk *ᵥ x) := by
  rw [rentQ, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dot_transpose_mulVec,
    smul_eq_mul]
  ring

/-- Bridge to `CurrentMM.p1Quad`. -/
theorem p1Quad_eq_dot (M : Matrix (Fin T) (Fin T) ℝ) (v : Fin T → ℝ) :
    CurrentMM.p1Quad M v = v ⬝ᵥ (M *ᵥ v) := by
  simp only [CurrentMM.p1Quad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- **Theorem `thm:rents` (i), the expected profit.** With `x = b v`, `E v = 0`, `E v² = Σ₀`, `v` independent
of the noise vector `z` (each `z_t` integrable) and the dealer's price path, the insider's expected profit is
`Σ₀ (𝟏ᵀ b - bᵀ A b)`, `A = λ C (I - λ L)⁻¹`. -/
theorem rents_expected_profit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ) (k kh : ℕ → ℝ) (b : Fin T → ℝ) (Sig0 : ℝ) (v : Ω → ℝ) (z s : Ω → Fin T → ℝ)
    (hv : Integrable v P) (hv2 : Integrable (fun ω => v ω ^ 2) P)
    (hmean : ∫ ω, v ω ∂P = 0) (hvar : ∫ ω, v ω ^ 2 ∂P = Sig0)
    (hz : ∀ t, Integrable (fun ω => z ω t) P) (hind : IndepFun v z P)
    (hs : ∀ ω, IsDealerPath lam k kh (v ω • b) (z ω) (s ω)) :
    ∫ ω, insiderProfit (v ω) (v ω • b) (s ω) ∂P = rentObjective T Sig0 lam (k - kh) b := by
  have hpt : ∀ ω, insiderProfit (v ω) (v ω • b) (s ω) =
      v ω ^ 2 * (onesVec T ⬝ᵥ b - b ⬝ᵥ (rentA T lam (k - kh) *ᵥ b)) -
        ∑ t, (b ᵥ* rentA T lam (k - kh)) t * (v ω * z ω t) := by
    intro ω
    rw [insiderProfit_eq lam k kh b (z ω) (s ω) (v ω) (hs ω),
      dot_mulVec_eq_sum (rentA T lam (k - kh)) b (z ω), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hind_t : ∀ t, IndepFun v (fun ω => z ω t) P := fun t =>
    hind.comp measurable_id (measurable_pi_apply t)
  have hint_t : ∀ t, Integrable (fun ω => v ω * z ω t) P := fun t =>
    (hind_t t).integrable_mul hv (hz t)
  have hzero : ∀ t, ∫ ω, v ω * z ω t ∂P = 0 := by
    intro t
    rw [(hind_t t).integral_fun_mul_eq_mul_integral hv.aestronglyMeasurable
      (hz t).aestronglyMeasurable, hmean, zero_mul]
  simp_rw [hpt]
  rw [integral_sub (hv2.mul_const _) (integrable_finsetSum _ fun t _ => (hint_t t).const_mul _),
    integral_finsetSum _ fun t _ => (hint_t t).const_mul _]
  simp only [integral_mul_const, integral_const_mul, hzero, mul_zero, Finset.sum_const_zero, sub_zero,
    hvar, rentObjective]

/-- **Theorem `thm:rents` (i), the optimum.** If `Q ≻ 0` and `Σ₀ > 0`, the schedule `b* = ½ Q⁻¹ 𝟏` is the unique
maximizer of `J`, and `J(b*) = V(Δk) = (Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏`. -/
theorem rents_optimum (lam Sig0 : ℝ) (dk : ℕ → ℝ) (hQ : (rentQ T lam dk).PosDef) (hSig : 0 < Sig0) :
    let bs := (1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)
    (∀ b, rentObjective T Sig0 lam dk b ≤ rentObjective T Sig0 lam dk bs) ∧
    (∀ b, rentObjective T Sig0 lam dk b = rentObjective T Sig0 lam dk bs → b = bs) ∧
    rentObjective T Sig0 lam dk bs = rentValue T Sig0 lam dk := by
  intro bs
  set Q := rentQ T lam dk with hQdef
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQbs : Q *ᵥ bs = (1 / 2 : ℝ) • onesVec T := by
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hQbs' : ∀ i, ∑ j, Q i j * bs j = 1 / 2 := by
    intro i
    have := congrFun hQbs i
    simpa [mulVec, dotProduct, onesVec] using this
  have hsym : ∀ i j, Q i j = Q j i := fun i j => by
    rw [← transpose_apply Q j i, hQdef, rentQ_transpose]
  have hJ : ∀ b, rentObjective T Sig0 lam dk b = Sig0 * (∑ i, b i - CurrentMM.p1Quad Q b) := by
    intro b
    rw [rentObjective, p1Quad_eq_dot, rentQ_quad]
    simp [onesVec, dotProduct]
  have hpsd : ∀ x, 0 ≤ CurrentMM.p1Quad Q x := by
    intro x
    rw [p1Quad_eq_dot]
    by_cases hx : x = 0
    · subst hx; simp
    · have := hQ.dotProduct_mulVec_pos hx
      rw [star_trivial] at this
      exact this.le
  -- the identity `J(b*) - J(b) = Σ₀ (b - b*)ᵀ Q (b - b*)`
  have hgap : ∀ b, rentObjective T Sig0 lam dk bs - rentObjective T Sig0 lam dk b =
      Sig0 * ((b - bs) ⬝ᵥ (Q *ᵥ (b - bs))) := by
    intro b
    have h1 : b ⬝ᵥ (Q *ᵥ bs) = (1 / 2) * (onesVec T ⬝ᵥ b) := by
      rw [hQbs, dotProduct_smul, dotProduct_comm, smul_eq_mul]
    have h2 : bs ⬝ᵥ (Q *ᵥ b) = (1 / 2) * (onesVec T ⬝ᵥ b) := by
      rw [← symm_dot_of_transpose Q (rentQ_transpose lam dk), hQbs, smul_dotProduct, smul_eq_mul]
    have h3 : bs ⬝ᵥ (Q *ᵥ bs) = (1 / 2) * (onesVec T ⬝ᵥ bs) := by
      rw [hQbs, dotProduct_smul, dotProduct_comm, smul_eq_mul]
    simp only [rentObjective, ← rentQ_quad, ← hQdef, mulVec_sub, dotProduct_sub, sub_dotProduct, h1, h2,
      h3]
    ring
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · have := hgap b
    have hq := hpsd (b - bs)
    rw [p1Quad_eq_dot] at hq
    nlinarith
  · have h0 := hgap b
    rw [hb, sub_self] at h0
    have hq : (b - bs) ⬝ᵥ (Q *ᵥ (b - bs)) = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h hSig.ne'
      · exact h
    by_contra hne
    have := hQ.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [star_trivial, hq] at this
    exact lt_irrefl 0 this
  · rw [hJ, CurrentMM.p1_rents_value Q bs hQbs', rentValue, ← hQdef]
    simp only [bs, onesVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_mul]
    ring


end Algebra

section Norms

variable {T : ℕ}

/-- The Euclidean norm on `ℝ^T` used in parts (ii)–(iv). -/
noncomputable def nrm (x : Fin T → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

theorem dot_self_nonneg (x : Fin T → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem nrm_nonneg (x : Fin T → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

theorem nrm_mul_self (x : Fin T → ℝ) : nrm x * nrm x = x ⬝ᵥ x :=
  Real.mul_self_sqrt (dot_self_nonneg x)

theorem abs_dot_le (x y : Fin T → ℝ) : |x ⬝ᵥ y| ≤ nrm x * nrm y := by
  rw [nrm, nrm, ← Real.sqrt_mul (dot_self_nonneg x)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [sq] at this
  simpa only [dotProduct, sq] using this

theorem dot_le_nrm (x y : Fin T → ℝ) : x ⬝ᵥ y ≤ nrm x * nrm y :=
  le_trans (le_abs_self _) (abs_dot_le x y)

/-- **Schur test.** Row sums of `|B|` at most `R`, column sums at most `Cc` give `‖B y‖² ≤ R Cc ‖y‖²`. -/
theorem schur_test (B : Matrix (Fin T) (Fin T) ℝ) (R Cc : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ t, ∑ u, |B t u| ≤ R) (hcol : ∀ u, ∑ t, |B t u| ≤ Cc) (y : Fin T → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ R * Cc * (y ⬝ᵥ y) := by
  have hrowsq : ∀ t, (B *ᵥ y) t ^ 2 ≤ R * ∑ u, |B t u| * y u ^ 2 := by
    intro t
    have h1 : (∑ u, B t u * y u) ^ 2 ≤ (∑ u, |B t u|) * ∑ u, |B t u| * y u ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro u _; exact abs_nonneg _
      · intro u _; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
      · intro u _
        have : |B t u| * (|B t u| * y u ^ 2) = (B t u * y u) ^ 2 := by
          rw [← mul_assoc, abs_mul_abs_self]; ring
        exact this.symm.le
    have h2 : 0 ≤ ∑ u, |B t u| * y u ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (B *ᵥ y) t ^ 2 = (∑ u, B t u * y u) ^ 2 := rfl
      _ ≤ (∑ u, |B t u|) * ∑ u, |B t u| * y u ^ 2 := h1
      _ ≤ R * ∑ u, |B t u| * y u ^ 2 := mul_le_mul_of_nonneg_right (hrow t) h2
  calc (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = ∑ t, (B *ᵥ y) t ^ 2 := by
        simp only [dotProduct, sq]
    _ ≤ ∑ t, R * ∑ u, |B t u| * y u ^ 2 := Finset.sum_le_sum fun t _ => hrowsq t
    _ = R * ∑ u, (∑ t, |B t u|) * y u ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ R * ∑ u, Cc * y u ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_right (hcol u) (sq_nonneg _)) hR
    _ = R * Cc * (y ⬝ᵥ y) := by
        simp only [dotProduct, Finset.mul_sum, sq, mul_assoc]

theorem nrm_mulVec_le (B : Matrix (Fin T) (Fin T) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ t, ∑ u, |B t u| ≤ R) (hcol : ∀ u, ∑ t, |B t u| ≤ R) (y : Fin T → ℝ) :
    nrm (B *ᵥ y) ≤ R * nrm y := by
  have h := schur_test B R R hR hrow hcol y
  rw [nrm, nrm, ← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem kernelErr_nonneg (dk : ℕ → ℝ) : 0 ≤ kernelErr T dk :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_errToeplitz (dk : ℕ → ℝ) (t u : Fin T) :
    |errToeplitz T dk t u| = if (u : ℕ) < t then |dk ((t : ℕ) - 1 - u)| else 0 := by
  simp only [errToeplitz, Fin.lt_def]
  split_ifs <;> simp

theorem errToeplitz_row (dk : ℕ → ℝ) (t : Fin T) : ∑ u, |errToeplitz T dk t u| ≤ kernelErr T dk := by
  simp only [abs_errToeplitz]
  rw [Fin.sum_univ_eq_sum_range (fun u => if u < (t : ℕ) then |dk ((t : ℕ) - 1 - u)| else 0) T,
    sum_range_ite_lt _ t T t.isLt.le,
    Finset.sum_range_reflect (fun m => |dk m|) t, kernelErr]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => abs_nonneg _

theorem errToeplitz_col (dk : ℕ → ℝ) (u : Fin T) : ∑ t, |errToeplitz T dk t u| ≤ kernelErr T dk := by
  simp only [abs_errToeplitz]
  rw [Fin.sum_univ_eq_sum_range (fun t => if (u : ℕ) < t then |dk (t - 1 - u)| else 0) T]
  have hu := u.isLt
  rw [← Finset.sum_range_add_sum_Ico _ (show (u : ℕ) + 1 ≤ T by omega)]
  have h1 : ∑ t ∈ range ((u : ℕ) + 1), (if (u : ℕ) < t then |dk (t - 1 - u)| else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => ite_eq_right (by simp at ht; omega)
  rw [h1, zero_add, Finset.sum_Ico_eq_sum_range, kernelErr]
  have h2 : ∑ j ∈ range (T - ((u : ℕ) + 1)),
      (if (u : ℕ) < (u : ℕ) + 1 + j then |dk ((u : ℕ) + 1 + j - 1 - u)| else 0) =
      ∑ j ∈ range (T - ((u : ℕ) + 1)), |dk j| :=
    Finset.sum_congr rfl fun j _ => by rw [ite_eq_left (by omega)]; congr 2; omega
  rw [h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => abs_nonneg _

theorem nrm_errToeplitz_le (dk : ℕ → ℝ) (y : Fin T → ℝ) :
    nrm (errToeplitz T dk *ᵥ y) ≤ kernelErr T dk * nrm y :=
  nrm_mulVec_le _ _ (kernelErr_nonneg dk) (errToeplitz_row dk) (errToeplitz_col dk) y

theorem nrm_onesLower_transpose_le (x : Fin T → ℝ) : nrm ((onesLower T)ᵀ *ᵥ x) ≤ T * nrm x := by
  have hle : ∀ t u, |(onesLower T)ᵀ t u| ≤ 1 := by
    intro t u
    simp only [transpose_apply, onesLower]
    split_ifs <;> simp
  have hsum : ∀ t, ∑ u, |(onesLower T)ᵀ t u| ≤ T := fun t => by
    calc ∑ u, |(onesLower T)ᵀ t u| ≤ ∑ _u : Fin T, (1 : ℝ) := Finset.sum_le_sum fun u _ => hle t u
      _ = T := by simp
  have hsum' : ∀ u, ∑ t, |(onesLower T)ᵀ t u| ≤ T := fun u => by
    calc ∑ t, |(onesLower T)ᵀ t u| ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ => hle t u
      _ = T := by simp
  exact nrm_mulVec_le _ _ (Nat.cast_nonneg T) hsum hsum' x

/-- `‖(I - λL)⁻¹ y‖ (1 - λ ε) ≤ ‖y‖`. -/
theorem nrm_rentM_inv_le (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 ≤ lam) (y : Fin T → ℝ) :
    nrm ((rentM T lam dk)⁻¹ *ᵥ y) * (1 - lam * kernelErr T dk) ≤ nrm y := by
  set m := (rentM T lam dk)⁻¹ *ᵥ y with hm
  have hMm : m - lam • (errToeplitz T dk *ᵥ m) = y := by
    have := rentM_mulVec_inv lam dk y
    rw [← hm, rentM, sub_mulVec, one_mulVec, smul_mulVec] at this
    exact this
  have hm2 : m = y + lam • (errToeplitz T dk *ᵥ m) := by rw [← hMm]; abel
  have hmm : m ⬝ᵥ m = m ⬝ᵥ y + lam * (m ⬝ᵥ (errToeplitz T dk *ᵥ m)) := by
    calc m ⬝ᵥ m = m ⬝ᵥ (y + lam • (errToeplitz T dk *ᵥ m)) := congrArg (m ⬝ᵥ ·) hm2
      _ = _ := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 := dot_le_nrm m y
  have h2 := dot_le_nrm m (errToeplitz T dk *ᵥ m)
  have h3 := nrm_errToeplitz_le dk m
  have hn0 := nrm_nonneg m
  have hy0 := nrm_nonneg y
  have hε := kernelErr_nonneg (T := T) dk
  rw [← nrm_mul_self] at hmm
  -- ‖m‖² ≤ ‖m‖‖y‖ + λ ‖m‖ ε ‖m‖
  have h4 : nrm m * nrm m ≤ nrm m * nrm y + lam * (nrm m * (kernelErr T dk * nrm m)) := by
    rw [hmm]
    have := mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 hn0)) hlam
    linarith
  rcases hn0.lt_or_eq with hpos | hzero
  · have : nrm m ≤ nrm y + lam * (kernelErr T dk * nrm m) := by
      have h5 : nrm m * nrm m ≤ nrm m * (nrm y + lam * (kernelErr T dk * nrm m)) := by nlinarith
      exact le_of_mul_le_mul_left h5 hpos
    nlinarith
  · rw [← hzero]; simp [hy0]


theorem nrm_smul (c : ℝ) (x : Fin T → ℝ) : nrm (c • x) = |c| * nrm x := by
  rw [nrm, nrm, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

theorem onesVec_dot_self : onesVec T ⬝ᵥ onesVec T = T := by
  simp [onesVec, dotProduct]

theorem nrm_onesVec_mul_self : nrm (onesVec T) * nrm (onesVec T) = T := by
  rw [nrm_mul_self, onesVec_dot_self]

end Norms

section PartII

variable {T : ℕ}

theorem errToeplitz_zero : errToeplitz T 0 = 0 := by
  ext t u; simp [errToeplitz]

theorem rentM_zero (lam : ℝ) : rentM T lam 0 = 1 := by
  rw [rentM, errToeplitz_zero, smul_zero, sub_zero]

theorem rentA_zero (lam : ℝ) : rentA T lam 0 = lam • onesLower T := by
  rw [rentA, rentM_zero, inv_one, mul_one]

/-- `A y - A₀ y = λ² C L (I - λL)⁻¹ y`. -/
theorem rentA_mulVec_sub (lam : ℝ) (dk : ℕ → ℝ) (y : Fin T → ℝ) :
    rentA T lam dk *ᵥ y - rentA T lam 0 *ᵥ y =
      (lam ^ 2) • (onesLower T *ᵥ (errToeplitz T dk *ᵥ ((rentM T lam dk)⁻¹ *ᵥ y))) := by
  set m := (rentM T lam dk)⁻¹ *ᵥ y with hm
  have hMm : m - lam • (errToeplitz T dk *ᵥ m) = y := by
    have := rentM_mulVec_inv lam dk y
    rw [← hm, rentM, sub_mulVec, one_mulVec, smul_mulVec] at this
    exact this
  rw [rentA_zero, rentA, ← mulVec_mulVec, ← hm, smul_mulVec, smul_mulVec, ← smul_sub, ← mulVec_sub]
  conv_lhs => rw [show m - y = lam • (errToeplitz T dk *ᵥ m) by rw [← hMm]; abel]
  rw [mulVec_smul, smul_smul, sq]

theorem dot_mulVec_eq_transpose (C : Matrix (Fin T) (Fin T) ℝ) (x w : Fin T → ℝ) :
    x ⬝ᵥ (C *ᵥ w) = (Cᵀ *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- **Bilinear perturbation bound**: `|xᵀ (A - A₀) y| ≤ β ‖x‖ ‖y‖`, `β = λ² T ε / (1 - λ ε)`. -/
theorem rentA_bilin_bound (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 ≤ lam) (hlε : lam * kernelErr T dk < 1)
    (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentA T lam dk *ᵥ y) - x ⬝ᵥ (rentA T lam 0 *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T dk / (1 - lam * kernelErr T dk) * (nrm x * nrm y) := by
  set ε := kernelErr T dk with hε
  set m := (rentM T lam dk)⁻¹ *ᵥ y with hm
  have hd : 0 < 1 - lam * ε := by linarith
  rw [← dotProduct_sub, rentA_mulVec_sub, dotProduct_smul, smul_eq_mul, dot_mulVec_eq_transpose,
    abs_mul, abs_of_nonneg (sq_nonneg lam)]
  have h1 := abs_dot_le ((onesLower T)ᵀ *ᵥ x) (errToeplitz T dk *ᵥ m)
  have h2 := nrm_onesLower_transpose_le x
  have h3 := nrm_errToeplitz_le dk m
  have h4 := nrm_rentM_inv_le lam dk hlam y
  rw [← hm, ← hε] at h4
  rw [← hε] at h3
  have hm' : nrm m ≤ nrm y / (1 - lam * ε) := by rw [le_div_iff₀ hd]; exact h4
  have hx0 := nrm_nonneg x
  have hy0 := nrm_nonneg y
  have hm0 := nrm_nonneg m
  have hε0 : 0 ≤ ε := kernelErr_nonneg dk
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  calc lam ^ 2 * |((onesLower T)ᵀ *ᵥ x) ⬝ᵥ (errToeplitz T dk *ᵥ m)|
      ≤ lam ^ 2 * (nrm ((onesLower T)ᵀ *ᵥ x) * nrm (errToeplitz T dk *ᵥ m)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
    _ ≤ lam ^ 2 * ((T * nrm x) * (ε * (nrm y / (1 - lam * ε)))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam)
        apply mul_le_mul h2 (le_trans h3 (mul_le_mul_of_nonneg_left hm' hε0)) (nrm_nonneg _)
          (by positivity)
    _ = lam ^ 2 * T * ε / (1 - lam * ε) * (nrm x * nrm y) := by
        field_simp

theorem onesLower_add_transpose :
    onesLower T + (onesLower T)ᵀ = 1 + vecMulVec (onesVec T) (onesVec T) := by
  ext t u
  simp only [Matrix.add_apply, transpose_apply, onesLower, one_apply, vecMulVec_apply, onesVec,
    mul_one]
  rcases lt_trichotomy t u with h | h | h
  · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le, ite_eq_right h.ne]
  · subst h; simp
  · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), ite_eq_right h.ne']
    ring

theorem quad_ones (x : Fin T → ℝ) :
    x ⬝ᵥ (vecMulVec (onesVec T) (onesVec T) *ᵥ x) = (onesVec T ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, onesVec, one_mul, mul_one]
  rw [sq, Finset.sum_mul]

/-- `xᵀ C x = (‖x‖² + (𝟏ᵀx)²)/2`. -/
theorem quad_onesLower (x : Fin T → ℝ) :
    x ⬝ᵥ (onesLower T *ᵥ x) = (x ⬝ᵥ x + (onesVec T ⬝ᵥ x) ^ 2) / 2 := by
  have h := congrArg (fun B => x ⬝ᵥ (B *ᵥ x)) (onesLower_add_transpose (T := T))
  simp only [add_mulVec, dotProduct_add, one_mulVec, quad_ones, dot_transpose_mulVec] at h
  linarith

/-- `Q₀ = (λ/2)(I + 𝟏𝟏ᵀ)`. -/
theorem rentQ_zero (lam : ℝ) :
    rentQ T lam 0 = (lam / 2) • (1 + vecMulVec (onesVec T) (onesVec T)) := by
  rw [rentQ, rentA_zero, transpose_smul, ← smul_add, onesLower_add_transpose, smul_smul]
  ring_nf

theorem rentQ_zero_quad (lam : ℝ) (x : Fin T → ℝ) :
    x ⬝ᵥ (rentQ T lam 0 *ᵥ x) = lam / 2 * (x ⬝ᵥ x + (onesVec T ⬝ᵥ x) ^ 2) := by
  rw [rentQ_zero, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, quad_ones,
    smul_eq_mul]

theorem rentQ_zero_mulVec_ones (lam : ℝ) :
    rentQ T lam 0 *ᵥ onesVec T = (lam * (T + 1) / 2) • onesVec T := by
  funext t
  rw [rentQ_zero, smul_mulVec, add_mulVec, one_mulVec]
  simp [mulVec, dotProduct, vecMulVec_apply, onesVec]
  ring

/-- `x ⬝ Q y = (x ⬝ A y + y ⬝ A x)/2`. -/
theorem rentQ_bilin (lam : ℝ) (dk : ℕ → ℝ) (x y : Fin T → ℝ) :
    x ⬝ᵥ (rentQ T lam dk *ᵥ y) = (x ⬝ᵥ (rentA T lam dk *ᵥ y) + y ⬝ᵥ (rentA T lam dk *ᵥ x)) / 2 := by
  rw [rentQ, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dot_transpose_mulVec,
    smul_eq_mul]
  ring

theorem rentQ_bilin_bound (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 ≤ lam) (hlε : lam * kernelErr T dk < 1)
    (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentQ T lam dk *ᵥ y) - x ⬝ᵥ (rentQ T lam 0 *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T dk / (1 - lam * kernelErr T dk) * (nrm x * nrm y) := by
  rw [rentQ_bilin, rentQ_bilin]
  have h1 := rentA_bilin_bound lam dk hlam hlε x y
  have h2 := rentA_bilin_bound lam dk hlam hlε y x
  rw [mul_comm (nrm y) (nrm x)] at h2
  have e : (x ⬝ᵥ (rentA T lam dk *ᵥ y) + y ⬝ᵥ (rentA T lam dk *ᵥ x)) / 2 -
      (x ⬝ᵥ (rentA T lam 0 *ᵥ y) + y ⬝ᵥ (rentA T lam 0 *ᵥ x)) / 2 =
      ((x ⬝ᵥ (rentA T lam dk *ᵥ y) - x ⬝ᵥ (rentA T lam 0 *ᵥ y)) +
        (y ⬝ᵥ (rentA T lam dk *ᵥ x) - y ⬝ᵥ (rentA T lam 0 *ᵥ x))) / 2 := by ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (x ⬝ᵥ (rentA T lam dk *ᵥ y) - x ⬝ᵥ (rentA T lam 0 *ᵥ y))
    (y ⬝ᵥ (rentA T lam dk *ᵥ x) - y ⬝ᵥ (rentA T lam 0 *ᵥ x))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Under the condition of part (ii), `λ ε ≤ 1/5`. -/
theorem lam_err_le (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 ≤ lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    lam * kernelErr T dk ≤ 1 / 5 := by
  have hε0 : 0 ≤ kernelErr T dk := kernelErr_nonneg dk
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    have : kernelErr 0 dk = 0 := by simp [kernelErr]
    rw [this, mul_zero]; norm_num
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have : lam * kernelErr T dk ≤ lam * T * kernelErr T dk := by
      have := mul_le_mul_of_nonneg_left hT1 (mul_nonneg hlam hε0)
      nlinarith
    linarith

/-- Coercivity: under the condition of part (ii), `xᵀ Q x ≥ (λ/4) ‖x‖²`. -/
theorem rentQ_coercive (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) (x : Fin T → ℝ) :
    lam / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (rentQ T lam dk *ᵥ x) := by
  have hle := lam_err_le lam dk hlam.le hcond
  have hlε : lam * kernelErr T dk < 1 := by linarith
  have hd : 0 < 1 - lam * kernelErr T dk := by linarith
  have hb := rentQ_bilin_bound lam dk hlam.le hlε x x
  rw [nrm_mul_self] at hb
  have h0 := rentQ_zero_quad lam x
  have hβ : lam ^ 2 * T * kernelErr T dk / (1 - lam * kernelErr T dk) ≤ lam / 4 := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hcond hlam.le
    nlinarith
  have hxx := dot_self_nonneg x
  have hsq := sq_nonneg (onesVec T ⬝ᵥ x)
  have habs := neg_abs_le (x ⬝ᵥ (rentQ T lam dk *ᵥ x) - x ⬝ᵥ (rentQ T lam 0 *ᵥ x))
  have hmul := mul_le_mul_of_nonneg_right hβ hxx
  nlinarith

theorem rentQ_isHermitian (lam : ℝ) (dk : ℕ → ℝ) : (rentQ T lam dk).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, rentQ_transpose]

theorem rentQ_posDef (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    (rentQ T lam dk).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (rentQ_isHermitian lam dk) fun x hx => ?_
  rw [star_trivial]
  have h := rentQ_coercive lam dk hlam hcond x
  have hpos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  nlinarith


theorem kernelErr_zero : kernelErr T 0 = 0 := by simp [kernelErr]

theorem rentQ_zero_posDef (lam : ℝ) (hlam : 0 < lam) : (rentQ T lam 0).PosDef :=
  rentQ_posDef lam 0 hlam (by rw [kernelErr_zero]; norm_num)

theorem rentQ_mulVec_inv (lam : ℝ) (dk : ℕ → ℝ) (hQ : (rentQ T lam dk).PosDef) (y : Fin T → ℝ) :
    rentQ T lam dk *ᵥ ((rentQ T lam dk)⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hQ.isUnit), one_mulVec]

/-- `Q₀⁻¹ 𝟏 = (2/(λ(T+1))) 𝟏`. -/
theorem rentQ_zero_inv_ones (lam : ℝ) (hlam : 0 < lam) :
    (rentQ T lam 0)⁻¹ *ᵥ onesVec T = (2 / (lam * (T + 1))) • onesVec T := by
  have hdet := (isUnit_iff_isUnit_det _).1 (rentQ_zero_posDef (T := T) lam hlam).isUnit
  have hT : (0 : ℝ) < T + 1 := by positivity
  have h : rentQ T lam 0 *ᵥ ((2 / (lam * (T + 1))) • onesVec T) = onesVec T := by
    rw [mulVec_smul, rentQ_zero_mulVec_ones, smul_smul]
    have : 2 / (lam * (T + 1)) * (lam * (T + 1) / 2) = 1 := by field_simp
    rw [this, one_smul]
  conv_lhs => rw [← h]
  rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- **`V(0) = Σ₀ T / (2 λ (T+1))`.** -/
theorem rentValue_zero (Sig0 lam : ℝ) (hlam : 0 < lam) :
    rentValue T Sig0 lam 0 = Sig0 * T / (2 * lam * (T + 1)) := by
  rw [rentValue, rentQ_zero_inv_ones lam hlam, dotProduct_smul, onesVec_dot_self, smul_eq_mul]
  have hT : (0 : ℝ) < T + 1 := by positivity
  field_simp
  ring

/-- `1ᵀ g - 1ᵀ g₀ = g₀ᵀ (Q₀ - Q) g` for `g = Q⁻¹ 𝟏`, `g₀ = Q₀⁻¹ 𝟏`. -/
theorem value_diff_identity (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 < lam) (hQ : (rentQ T lam dk).PosDef) :
    onesVec T ⬝ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T) - onesVec T ⬝ᵥ ((rentQ T lam 0)⁻¹ *ᵥ onesVec T) =
      ((rentQ T lam 0)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam 0 *ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) -
      ((rentQ T lam 0)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam dk *ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) := by
  set g := (rentQ T lam dk)⁻¹ *ᵥ onesVec T with hg
  set g0 := (rentQ T lam 0)⁻¹ *ᵥ onesVec T with hg0
  have hQg : rentQ T lam dk *ᵥ g = onesVec T := rentQ_mulVec_inv lam dk hQ _
  have hQg0 : rentQ T lam 0 *ᵥ g0 = onesVec T := rentQ_mulVec_inv lam 0 (rentQ_zero_posDef lam hlam) _
  have e1 : onesVec T ⬝ᵥ g = g0 ⬝ᵥ (rentQ T lam 0 *ᵥ g) := by
    rw [← hQg0, symm_dot_of_transpose _ (rentQ_transpose lam 0)]
  have e2 : onesVec T ⬝ᵥ g0 = g0 ⬝ᵥ (rentQ T lam dk *ᵥ g) := by
    rw [hQg, dotProduct_comm]
  rw [e1, e2]

/-- `‖Q⁻¹ y‖ ≤ (4/λ) ‖y‖` under the condition of part (ii). -/
theorem nrm_rentQ_inv_le (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) (g y : Fin T → ℝ)
    (hg : rentQ T lam dk *ᵥ g = y) : nrm g ≤ 4 / lam * nrm y := by
  have h1 := rentQ_coercive lam dk hlam hcond g
  rw [hg, ← nrm_mul_self] at h1
  have h2 := dot_le_nrm g y
  have hg0 := nrm_nonneg g
  have hy0 := nrm_nonneg y
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  rcases hg0.lt_or_eq with hpos | hzero
  · have : lam / 4 * nrm g * nrm g ≤ nrm y * nrm g := by nlinarith
    have h3 : lam / 4 * nrm g ≤ nrm y := le_of_mul_le_mul_right this hpos
    linarith
  · rw [← hzero]; nlinarith

/-- **Theorem `thm:rents` (ii).** If `λ T ε ≤ (1 - λ ε)/4`, then `Q ≻ 0` and
`|V(Δk) - V(0)| ≤ 2 Σ₀ T² ε / (1 - λ ε)`. -/
theorem rents_part_ii (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    (rentQ T lam dk).PosDef ∧
    |rentValue T Sig0 lam dk - rentValue T Sig0 lam 0| ≤
      2 * Sig0 * T ^ 2 * kernelErr T dk / (1 - lam * kernelErr T dk) := by
  have hQ := rentQ_posDef lam dk hlam hcond
  refine ⟨hQ, ?_⟩
  set ε := kernelErr T dk with hε
  have hle := lam_err_le lam dk hlam.le hcond
  have hlε : lam * ε < 1 := by linarith
  have hD : 0 < 1 - lam * ε := by linarith
  have hε0 : 0 ≤ ε := kernelErr_nonneg dk
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set g := (rentQ T lam dk)⁻¹ *ᵥ onesVec T with hg
  set g0 := (rentQ T lam 0)⁻¹ *ᵥ onesVec T with hg0
  set c := 2 / (lam * (T + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hQg : rentQ T lam dk *ᵥ g = onesVec T := rentQ_mulVec_inv lam dk hQ _
  have hng : nrm g ≤ 4 / lam * nrm (onesVec T) := nrm_rentQ_inv_le lam dk hlam hcond g _ hQg
  have hng0 : nrm g0 = c * nrm (onesVec T) := by
    rw [hg0, rentQ_zero_inv_ones lam hlam, nrm_smul, abs_of_pos hc0]
  have hbil := rentQ_bilin_bound lam dk hlam.le hlε g0 g
  have hdiff := value_diff_identity lam dk hlam hQ
  rw [← hg, ← hg0] at hdiff
  have hB : nrm g0 * nrm g ≤ c * (4 / lam) * T := by
    rw [hng0, ← nrm_onesVec_mul_self (T := T)]
    have := mul_le_mul_of_nonneg_left hng (mul_nonneg hc0.le (nrm_nonneg (onesVec T)))
    nlinarith [nrm_nonneg (onesVec T)]
  have hβ0 : 0 ≤ lam ^ 2 * T * ε / (1 - lam * ε) := by positivity
  have habs : |onesVec T ⬝ᵥ g - onesVec T ⬝ᵥ g0| ≤
      lam ^ 2 * T * ε / (1 - lam * ε) * (c * (4 / lam) * T) := by
    rw [hdiff, abs_sub_comm]
    exact le_trans hbil (mul_le_mul_of_nonneg_left hB hβ0)
  have hV : rentValue T Sig0 lam dk - rentValue T Sig0 lam 0 =
      Sig0 / 4 * (onesVec T ⬝ᵥ g - onesVec T ⬝ᵥ g0) := by
    rw [rentValue, rentValue]; ring
  rw [hV, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Sig0 / 4)]
  calc Sig0 / 4 * |onesVec T ⬝ᵥ g - onesVec T ⬝ᵥ g0|
      ≤ Sig0 / 4 * (lam ^ 2 * T * ε / (1 - lam * ε) * (c * (4 / lam) * T)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 2 * Sig0 * T ^ 2 * ε / (1 - lam * ε) / (T + 1) := by
        rw [hc]; field_simp
    _ ≤ 2 * Sig0 * T ^ 2 * ε / (1 - lam * ε) := by
        apply div_le_self (by positivity)
        linarith


end PartII

section PartIII

variable {T : ℕ}

/-- The first-order weights `ω_m = (T - m)(T - m - 1) / (2 (T+1)²)`. -/
noncomputable def rentWeight (T m : ℕ) : ℝ := ((T : ℝ) - m) * ((T : ℝ) - m - 1) / (2 * ((T : ℝ) + 1) ^ 2)

/-- The first-order term `∑_{m ≤ T-2} ω_m Δk_m`. -/
noncomputable def firstOrderTerm (T : ℕ) (dk : ℕ → ℝ) : ℝ := ∑ m ∈ range (T - 1), rentWeight T m * dk m

theorem sum_partial_sums (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ range (N + 1), ∑ m ∈ range t, f m = ∑ m ∈ range N, f m * ((N : ℝ) - m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun m => f m * (((N + 1 : ℕ) : ℝ) - m))]
    have e : ∑ m ∈ range N, f m * (((N + 1 : ℕ) : ℝ) - m) =
        ∑ m ∈ range N, f m * ((N : ℝ) - m) + ∑ m ∈ range N, f m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [e, Finset.sum_range_succ]
    push_cast
    ring

theorem sum_double_partial_sums (f : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ range N, ∑ t ∈ range (s + 1), ∑ m ∈ range t, f m =
      ∑ m ∈ range N, f m * (((N : ℝ) - m) * ((N : ℝ) - m - 1) / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, sum_partial_sums,
      Finset.sum_range_succ (fun m => f m * ((((N + 1 : ℕ) : ℝ) - m) * (((N + 1 : ℕ) : ℝ) - m - 1) / 2))]
    have e : ∑ m ∈ range N, f m * ((((N + 1 : ℕ) : ℝ) - m) * (((N + 1 : ℕ) : ℝ) - m - 1) / 2) =
        ∑ m ∈ range N, f m * (((N : ℝ) - m) * ((N : ℝ) - m - 1) / 2) +
          ∑ m ∈ range N, f m * ((N : ℝ) - m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [e]
    push_cast
    ring

theorem errToeplitz_mulVec_flow (dk : ℕ → ℝ) (s : Fin T → ℝ) (t : Fin T) :
    (errToeplitz T dk *ᵥ s) t = kernelFlow dk s t := by
  simp only [mulVec, dotProduct, errToeplitz, kernelFlow]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem errToeplitz_mulVec_ones (dk : ℕ → ℝ) (t : Fin T) :
    (errToeplitz T dk *ᵥ onesVec T) t = ∑ m ∈ range t, dk m := by
  rw [errToeplitz_mulVec_flow, kernelFlow_eq_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  have ht := t.isLt
  rw [extendPath, dite_eq_left (by omega)]
  simp [onesVec]

/-- **`𝟏ᵀ C L 𝟏 = ∑_{m ≤ T-2} Δk_m (T - m)(T - m - 1)/2`.** -/
theorem ones_onesLower_errToeplitz_ones (dk : ℕ → ℝ) :
    onesVec T ⬝ᵥ (onesLower T *ᵥ (errToeplitz T dk *ᵥ onesVec T)) =
      ∑ m ∈ range (T - 1), dk m * (((T : ℝ) - m) * ((T : ℝ) - m - 1) / 2) := by
  have hC : ∀ (w : Fin T → ℝ) (s : Fin T),
      (onesLower T *ᵥ w) s = ∑ t : Fin T, if t ≤ s then w t else 0 := by
    intro w s
    simp only [mulVec, dotProduct, onesLower]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have h1 : onesVec T ⬝ᵥ (onesLower T *ᵥ (errToeplitz T dk *ᵥ onesVec T)) =
      ∑ s ∈ range T, ∑ t ∈ range (s + 1), ∑ m ∈ range t, dk m := by
    rw [dotProduct]
    simp only [onesVec, one_mul, hC, errToeplitz_mulVec_ones]
    rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ t ∈ range (s + 1), ∑ m ∈ range t, dk m)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sum_range_ite_lt (fun t => ∑ m ∈ range t, dk m) (s + 1) T (by omega),
      ← Fin.sum_univ_eq_sum_range (fun t => if t < (s : ℕ) + 1 then ∑ m ∈ range t, dk m else 0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (t ≤ s) ↔ ((t : ℕ) < (s : ℕ) + 1) := by rw [Fin.le_def]; omega
    by_cases h : t ≤ s
    · rw [ite_eq_left h, ite_eq_left (this.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]
  rw [h1, sum_double_partial_sums]
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  · obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    push_cast
    ring

theorem rentWeight_pos (m : ℕ) (hm : m ∈ range (T - 1)) : 0 < rentWeight T m := by
  have hm' := Finset.mem_range.1 hm
  have h2 : (m : ℝ) + 2 ≤ T := by
    have : m + 2 ≤ T := by omega
    exact_mod_cast this
  unfold rentWeight
  apply div_pos _ (by positivity)
  nlinarith

theorem rentWeight_ge (m : ℕ) (hm : m ∈ range (T - 1)) : 1 / ((T : ℝ) + 1) ^ 2 ≤ rentWeight T m := by
  have hm' := Finset.mem_range.1 hm
  have h2 : (m : ℝ) + 2 ≤ T := by
    have : m + 2 ≤ T := by omega
    exact_mod_cast this
  have h3 : (2 : ℝ) ≤ ((T : ℝ) - m) * ((T : ℝ) - m - 1) := by nlinarith
  unfold rentWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((T : ℝ) + 1))
  linarith


/-- `‖δ‖ ≤ (4β/λ) ‖y₀‖` when `Q δ = Q₀ y₀ - Q y₀`. -/
theorem nrm_delta_le (lam : ℝ) (dk : ℕ → ℝ) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) (δ y0 : Fin T → ℝ)
    (hδ : rentQ T lam dk *ᵥ δ = rentQ T lam 0 *ᵥ y0 - rentQ T lam dk *ᵥ y0) :
    nrm δ ≤ 4 / lam * (lam ^ 2 * T * kernelErr T dk / (1 - lam * kernelErr T dk) * nrm y0) := by
  have hle := lam_err_le lam dk hlam.le hcond
  have hlε : lam * kernelErr T dk < 1 := by linarith
  have h1 := rentQ_coercive lam dk hlam hcond δ
  rw [hδ, dotProduct_sub, ← nrm_mul_self] at h1
  have h2 := rentQ_bilin_bound lam dk hlam.le hlε δ y0
  rw [abs_sub_comm] at h2
  have h3 := le_abs_self (δ ⬝ᵥ (rentQ T lam 0 *ᵥ y0) - δ ⬝ᵥ (rentQ T lam dk *ᵥ y0))
  set β := lam ^ 2 * T * kernelErr T dk / (1 - lam * kernelErr T dk)
  have hn0 := nrm_nonneg δ
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  rcases hn0.lt_or_eq with hpos | hzero
  · have : lam / 4 * nrm δ * nrm δ ≤ β * nrm y0 * nrm δ := by nlinarith
    have h4 : lam / 4 * nrm δ ≤ β * nrm y0 := le_of_mul_le_mul_right this hpos
    linarith
  · rw [← hzero]
    have : 0 ≤ β := by
      have hd : 0 < 1 - lam * kernelErr T dk := by linarith
      have := kernelErr_nonneg (T := T) dk
      positivity
    have := nrm_nonneg y0
    nlinarith

/-- **Theorem `thm:rents` (iii), first order with explicit remainder.** Under the condition of part (ii),
`V(Δk) = V(0) - Σ₀ ∑_{m ≤ T-2} ω_m Δk_m + R` with
`|R| ≤ Σ₀ λ ε² (1/(1-λε) + 4T/(1-λε)²)`. -/
theorem rents_remainder_bound (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    |rentValue T Sig0 lam dk - (rentValue T Sig0 lam 0 - Sig0 * firstOrderTerm T dk)| ≤
      Sig0 * lam * kernelErr T dk ^ 2 *
        (1 / (1 - lam * kernelErr T dk) + 4 * T / (1 - lam * kernelErr T dk) ^ 2) := by
  have hQ := rentQ_posDef lam dk hlam hcond
  have hQ0 := rentQ_zero_posDef (T := T) lam hlam
  have hle := lam_err_le lam dk hlam.le hcond
  have hlε : lam * kernelErr T dk < 1 := by linarith
  have hD : 0 < 1 - lam * kernelErr T dk := by linarith
  have hε0 : 0 ≤ kernelErr T dk := kernelErr_nonneg dk
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hdiff := value_diff_identity lam dk hlam hQ
  set ε := kernelErr T dk with hε
  set D := 1 - lam * ε with hDdef
  set β := lam ^ 2 * T * ε / D with hβ
  have hβ0 : 0 ≤ β := by positivity
  set g := (rentQ T lam dk)⁻¹ *ᵥ onesVec T with hg
  set g0 := (rentQ T lam 0)⁻¹ *ᵥ onesVec T with hg0
  set c := 2 / (lam * (T + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hg0c : g0 = c • onesVec T := rentQ_zero_inv_ones lam hlam
  have hQg : rentQ T lam dk *ᵥ g = onesVec T := rentQ_mulVec_inv lam dk hQ _
  have hQ0g0 : rentQ T lam 0 *ᵥ g0 = onesVec T := rentQ_mulVec_inv lam 0 hQ0 _
  set δ := g - g0 with hδ
  have hgδ : g = g0 + δ := by rw [hδ]; abel
  set m0 := (rentM T lam dk)⁻¹ *ᵥ g0 with hm0
  have hMm0 : m0 - lam • (errToeplitz T dk *ᵥ m0) = g0 := by
    have := rentM_mulVec_inv lam dk g0
    rw [← hm0, rentM, sub_mulVec, one_mulVec, smul_mulVec] at this
    exact this
  have hLm0 : errToeplitz T dk *ᵥ m0 =
      errToeplitz T dk *ᵥ g0 + lam • (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0)) := by
    have hm : m0 = g0 + lam • (errToeplitz T dk *ᵥ m0) := by rw [← hMm0]; abel
    conv_lhs => rw [hm]
    rw [mulVec_add, mulVec_smul]
  -- the first bracket
  set X := g0 ⬝ᵥ (onesLower T *ᵥ (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0))) with hX
  set S1 := ∑ m ∈ range (T - 1), dk m * (((T : ℝ) - m) * ((T : ℝ) - m - 1) / 2) with hS1
  have hfirst : g0 ⬝ᵥ (rentQ T lam 0 *ᵥ g0) - g0 ⬝ᵥ (rentQ T lam dk *ᵥ g0) =
      -(lam ^ 2 * (c ^ 2 * S1) + lam ^ 3 * X) := by
    rw [rentQ_quad, rentQ_quad, ← neg_sub, ← dotProduct_sub, rentA_mulVec_sub, ← hm0, hLm0,
      mulVec_add, mulVec_smul, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have hg0S : g0 ⬝ᵥ (onesLower T *ᵥ (errToeplitz T dk *ᵥ g0)) = c ^ 2 * S1 := by
      rw [hg0c, mulVec_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
        ones_onesLower_errToeplitz_ones, smul_eq_mul, smul_eq_mul]
      ring
    rw [hg0S]
    ring
  -- the second bracket
  set Y := g0 ⬝ᵥ (rentQ T lam 0 *ᵥ δ) - g0 ⬝ᵥ (rentQ T lam dk *ᵥ δ) with hY
  have hsplit : onesVec T ⬝ᵥ g - onesVec T ⬝ᵥ g0 = -(lam ^ 2 * (c ^ 2 * S1) + lam ^ 3 * X) + Y := by
    rw [hdiff, ← hfirst, hY]
    conv_lhs => rw [hgδ]
    rw [mulVec_add, mulVec_add, dotProduct_add, dotProduct_add]
    ring
  -- the value difference
  have hfo : Sig0 * firstOrderTerm T dk = Sig0 / 4 * (lam ^ 2 * (c ^ 2 * S1)) := by
    have e : Sig0 / 4 * (lam ^ 2 * (c ^ 2 * S1)) =
        ∑ m ∈ range (T - 1), Sig0 / 4 * (lam ^ 2 * (c ^ 2 *
          (dk m * (((T : ℝ) - m) * ((T : ℝ) - m - 1) / 2)))) := by
      rw [hS1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [e, firstOrderTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [rentWeight, hc]
    field_simp
    ring
  have hR : rentValue T Sig0 lam dk - (rentValue T Sig0 lam 0 - Sig0 * firstOrderTerm T dk) =
      Sig0 / 4 * (-(lam ^ 3 * X) + Y) := by
    rw [hfo]
    have hV : rentValue T Sig0 lam dk - rentValue T Sig0 lam 0 =
        Sig0 / 4 * (onesVec T ⬝ᵥ g - onesVec T ⬝ᵥ g0) := by
      rw [rentValue, rentValue]; ring
    have : rentValue T Sig0 lam dk - (rentValue T Sig0 lam 0 - Sig0 / 4 * (lam ^ 2 * (c ^ 2 * S1))) =
        (rentValue T Sig0 lam dk - rentValue T Sig0 lam 0) + Sig0 / 4 * (lam ^ 2 * (c ^ 2 * S1)) := by
      ring
    rw [this, hV, hsplit]
    ring
  -- norms
  have hn1 : nrm (onesVec T) * nrm (onesVec T) = T := nrm_onesVec_mul_self
  have hng0 : nrm g0 = c * nrm (onesVec T) := by rw [hg0c, nrm_smul, abs_of_pos hc0]
  have hng0sq : nrm g0 * nrm g0 = c ^ 2 * T := by rw [hng0, ← hn1]; ring
  have hm0n : nrm m0 ≤ nrm g0 / D := by
    have := nrm_rentM_inv_le lam dk hlam.le g0
    rw [← hm0, ← hε, ← hDdef] at this
    rw [le_div_iff₀ hD]; exact this
  have hXb : |X| ≤ T * ε ^ 2 * (c ^ 2 * T) / D := by
    rw [hX, dot_mulVec_eq_transpose]
    have h1 := abs_dot_le ((onesLower T)ᵀ *ᵥ g0) (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0))
    have h2 := nrm_onesLower_transpose_le g0
    have h3 := nrm_errToeplitz_le dk (errToeplitz T dk *ᵥ m0)
    have h4 := nrm_errToeplitz_le dk m0
    rw [← hε] at h3 h4
    have hb : nrm (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0)) ≤ ε * (ε * (nrm g0 / D)) :=
      le_trans h3 (mul_le_mul_of_nonneg_left (le_trans h4 (mul_le_mul_of_nonneg_left hm0n hε0)) hε0)
    calc |((onesLower T)ᵀ *ᵥ g0) ⬝ᵥ (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0))|
        ≤ nrm ((onesLower T)ᵀ *ᵥ g0) * nrm (errToeplitz T dk *ᵥ (errToeplitz T dk *ᵥ m0)) := h1
      _ ≤ (T * nrm g0) * (ε * (ε * (nrm g0 / D))) :=
          mul_le_mul h2 hb (nrm_nonneg _) (by have := nrm_nonneg g0; positivity)
      _ = T * ε ^ 2 * (nrm g0 * nrm g0) / D := by ring
      _ = T * ε ^ 2 * (c ^ 2 * T) / D := by rw [hng0sq]
  have hQδ : rentQ T lam dk *ᵥ δ = rentQ T lam 0 *ᵥ g0 - rentQ T lam dk *ᵥ g0 := by
    rw [hδ, mulVec_sub, hQg, hQ0g0]
  have hδn : nrm δ ≤ 4 / lam * (β * nrm g0) := nrm_delta_le lam dk hlam hcond δ g0 hQδ
  have hYb : |Y| ≤ 4 * β ^ 2 * (c ^ 2 * T) / lam := by
    have h1 := rentQ_bilin_bound lam dk hlam.le hlε g0 δ
    rw [← hε, ← hDdef, ← hβ] at h1
    rw [hY, abs_sub_comm]
    calc |g0 ⬝ᵥ (rentQ T lam dk *ᵥ δ) - g0 ⬝ᵥ (rentQ T lam 0 *ᵥ δ)| ≤ β * (nrm g0 * nrm δ) := h1
      _ ≤ β * (nrm g0 * (4 / lam * (β * nrm g0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδn (nrm_nonneg _)) hβ0
      _ = 4 * β ^ 2 * (nrm g0 * nrm g0) / lam := by field_simp
      _ = 4 * β ^ 2 * (c ^ 2 * T) / lam := by rw [hng0sq]
  -- assemble
  rw [hR, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Sig0 / 4)]
  have habs : |-(lam ^ 3 * X) + Y| ≤ lam ^ 3 * (T * ε ^ 2 * (c ^ 2 * T) / D) +
      4 * β ^ 2 * (c ^ 2 * T) / lam := by
    calc |-(lam ^ 3 * X) + Y| ≤ |-(lam ^ 3 * X)| + |Y| := abs_add_le _ _
      _ = lam ^ 3 * |X| + |Y| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ lam ^ 3)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hXb (by positivity)) hYb
  have hE : Sig0 / 4 * (lam ^ 3 * (T * ε ^ 2 * (c ^ 2 * T) / D) + 4 * β ^ 2 * (c ^ 2 * T) / lam) =
      Sig0 * lam * ε ^ 2 * (1 / D + 4 * T / D ^ 2) * ((T : ℝ) ^ 2 / (T + 1) ^ 2) := by
    rw [hβ, hc]
    field_simp
    ring
  have hfrac : (T : ℝ) ^ 2 / (T + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc Sig0 / 4 * |-(lam ^ 3 * X) + Y|
      ≤ Sig0 / 4 * (lam ^ 3 * (T * ε ^ 2 * (c ^ 2 * T) / D) + 4 * β ^ 2 * (c ^ 2 * T) / lam) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = Sig0 * lam * ε ^ 2 * (1 / D + 4 * T / D ^ 2) * ((T : ℝ) ^ 2 / (T + 1) ^ 2) := hE
    _ ≤ Sig0 * lam * ε ^ 2 * (1 / D + 4 * T / D ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = Sig0 * lam * ε ^ 2 * (1 / D + 4 * T / D ^ 2) := by ring

end PartIII

section PartIIIFinal

variable {T : ℕ}

/-- **Theorem `thm:rents` (iii).** `V(0) = Σ₀ T / (2 λ (T+1))`, the weights `ω_m` are positive, and under the
condition of part (ii), `V(Δk) = V(0) - Σ₀ ∑_{m ≤ T-2} ω_m Δk_m + R` with `|R| ≤ Σ₀ λ (25 T + 5)/4 · ε²`. -/
theorem rents_part_iii (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    rentValue T Sig0 lam 0 = Sig0 * T / (2 * lam * (T + 1)) ∧
    (∀ m ∈ range (T - 1), 0 < rentWeight T m) ∧
    |rentValue T Sig0 lam dk -
        (rentValue T Sig0 lam 0 - Sig0 * ∑ m ∈ range (T - 1), rentWeight T m * dk m)| ≤
      Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2 := by
  refine ⟨rentValue_zero Sig0 lam hlam, fun m hm => rentWeight_pos m hm, ?_⟩
  have h := rents_remainder_bound Sig0 lam dk hSig hlam hcond
  have hle := lam_err_le lam dk hlam.le hcond
  rw [firstOrderTerm] at h
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hD : (4 : ℝ) / 5 ≤ 1 - lam * kernelErr T dk := by linarith
  have hDpos : (0 : ℝ) < 1 - lam * kernelErr T dk := by linarith
  have h1 : 1 / (1 - lam * kernelErr T dk) ≤ 5 / 4 := by
    rw [div_le_iff₀ hDpos]; linarith
  have h2 : 4 * T / (1 - lam * kernelErr T dk) ^ 2 ≤ 25 * T / 4 := by
    rw [div_le_iff₀ (pow_pos hDpos 2)]
    have h16 : (16 : ℝ) / 25 ≤ (1 - lam * kernelErr T dk) ^ 2 := by nlinarith
    nlinarith
  refine h.trans ?_
  have h0 : 0 ≤ Sig0 * lam * kernelErr T dk ^ 2 := by positivity
  calc Sig0 * lam * kernelErr T dk ^ 2 *
        (1 / (1 - lam * kernelErr T dk) + 4 * T / (1 - lam * kernelErr T dk) ^ 2)
      ≤ Sig0 * lam * kernelErr T dk ^ 2 * (5 / 4 + 25 * T / 4) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) h0
    _ = Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2 := by ring

/-- If the dealer overstates the feedback everywhere (`Δk ≤ 0`), the first-order term is at most
`-ε/(T+1)²`. -/
theorem firstOrderTerm_le_of_nonpos (dk : ℕ → ℝ) (h : ∀ m ∈ range (T - 1), dk m ≤ 0) :
    firstOrderTerm T dk ≤ -(kernelErr T dk / ((T : ℝ) + 1) ^ 2) := by
  have hterm : ∀ m ∈ range (T - 1), rentWeight T m * dk m ≤ -(1 / ((T : ℝ) + 1) ^ 2) * |dk m| := by
    intro m hm
    have hw := rentWeight_ge m hm
    rw [abs_of_nonpos (h m hm)]
    nlinarith [h m hm]
  calc firstOrderTerm T dk ≤ ∑ m ∈ range (T - 1), -(1 / ((T : ℝ) + 1) ^ 2) * |dk m| :=
        Finset.sum_le_sum hterm
    _ = -(kernelErr T dk / ((T : ℝ) + 1) ^ 2) := by
        rw [← Finset.mul_sum, kernelErr]; ring

/-- If the dealer understates the feedback everywhere (`Δk ≥ 0`), the first-order term is at least
`ε/(T+1)²`. -/
theorem firstOrderTerm_ge_of_nonneg (dk : ℕ → ℝ) (h : ∀ m ∈ range (T - 1), 0 ≤ dk m) :
    kernelErr T dk / ((T : ℝ) + 1) ^ 2 ≤ firstOrderTerm T dk := by
  have hterm : ∀ m ∈ range (T - 1), 1 / ((T : ℝ) + 1) ^ 2 * |dk m| ≤ rentWeight T m * dk m := by
    intro m hm
    have hw := rentWeight_ge m hm
    rw [abs_of_nonneg (h m hm)]
    nlinarith [h m hm]
  calc kernelErr T dk / ((T : ℝ) + 1) ^ 2 = ∑ m ∈ range (T - 1), 1 / ((T : ℝ) + 1) ^ 2 * |dk m| := by
        rw [← Finset.mul_sum, kernelErr]; ring
    _ ≤ firstOrderTerm T dk := Finset.sum_le_sum hterm

/-- **Theorem `thm:rents` (iii), exact order and sign.** Under the condition of part (ii): if the dealer
overstates the feedback (`Δk ≤ 0`) the insider gains at least `Σ₀ ε/(T+1)² - C ε²`; if it understates it
(`Δk ≥ 0`) the insider loses at least `Σ₀ ε/(T+1)² - C ε²`, with `C = Σ₀ λ (25 T + 5)/4`. -/
theorem rents_exact_order (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    ((∀ m ∈ range (T - 1), dk m ≤ 0) →
      Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2 - Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2 ≤
        rentValue T Sig0 lam dk - rentValue T Sig0 lam 0) ∧
    ((∀ m ∈ range (T - 1), 0 ≤ dk m) →
      rentValue T Sig0 lam dk - rentValue T Sig0 lam 0 ≤
        -(Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2) +
          Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2) := by
  have h := (rents_part_iii Sig0 lam dk hSig hlam hcond).2.2
  rw [← firstOrderTerm, abs_le] at h
  constructor
  · intro hneg
    have h1 := mul_le_mul_of_nonneg_left (firstOrderTerm_le_of_nonpos dk hneg) hSig
    have e : Sig0 * -(kernelErr T dk / ((T : ℝ) + 1) ^ 2) =
        -(Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2) := by ring
    rw [e] at h1
    linarith [h.1]
  · intro hpos
    have h1 := mul_le_mul_of_nonneg_left (firstOrderTerm_ge_of_nonneg dk hpos) hSig
    have e : Sig0 * (kernelErr T dk / ((T : ℝ) + 1) ^ 2) =
        Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2 := by ring
    rw [e] at h1
    linarith [h.2]

end PartIIIFinal

section PartIV

variable {T : ℕ}

/-- The condition of part (ii) is `λ (4T+1) ε ≤ 1`; if `ε ≤ e` and `λ (4T+1) e ≤ 1`, then
`|V(Δk) - V(0)| ≤ (5/2) Σ₀ T² e`. -/
theorem rents_bound_of_err_le (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (e : ℝ)
    (he : kernelErr T dk ≤ e) (hsmall : lam * (4 * T + 1) * e ≤ 1) :
    |rentValue T Sig0 lam dk - rentValue T Sig0 lam 0| ≤ 5 / 2 * Sig0 * T ^ 2 * e := by
  have hε0 : 0 ≤ kernelErr T dk := kernelErr_nonneg dk
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hk : lam * (4 * T + 1) * kernelErr T dk ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left he (by positivity)) hsmall
  have hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4 := by linarith
  have h := (rents_part_ii Sig0 lam dk hSig hlam hcond).2
  have hle := lam_err_le lam dk hlam.le hcond
  have hDpos : (0 : ℝ) < 1 - lam * kernelErr T dk := by linarith
  have h0 : 0 ≤ Sig0 * (T : ℝ) ^ 2 * kernelErr T dk := by positivity
  have h1 : 2 * Sig0 * T ^ 2 * kernelErr T dk / (1 - lam * kernelErr T dk) ≤
      5 / 2 * Sig0 * T ^ 2 * kernelErr T dk := by
    rw [div_le_iff₀ hDpos]
    nlinarith
  have h2 : 5 / 2 * Sig0 * (T : ℝ) ^ 2 * kernelErr T dk ≤ 5 / 2 * Sig0 * T ^ 2 * e :=
    mul_le_mul_of_nonneg_left he (by positivity)
  linarith

/-- **Theorem `thm:rents` (iv), one sample size.** On the event `ε ≤ e` (with `λ (4T+1) e ≤ 1`) the rent is at
most `(5/2) Σ₀ T² e`; so the rent bound holds with at least the same probability. No measurability of the
estimator is needed. -/
theorem rents_part_iv_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Sig0 lam : ℝ)
    (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (dk : Ω → ℕ → ℝ) (e : ℝ) (hsmall : lam * (4 * T + 1) * e ≤ 1)
    (p : ENNReal) (hp : p ≤ P {ω | kernelErr T (dk ω) ≤ e}) :
    p ≤ P {ω | |rentValue T Sig0 lam (dk ω) - rentValue T Sig0 lam 0| ≤ 5 / 2 * Sig0 * T ^ 2 * e} :=
  hp.trans (measure_mono fun ω hω => rents_bound_of_err_le Sig0 lam (dk ω) hSig hlam e hω hsmall)

/-- **Theorem `thm:rents` (iv), the `O_p` transfer.** If the kernel error is `O_p(n^{-1/2})` (for every
`η > 0` there are `M, N` with `P(ε_n ≤ M n^{-1/2}) ≥ 1 - η` for `n ≥ N`), then the rent `V(Δk_n) - V(0)` is
`O_p(n^{-1/2})`, with constant `M' = (5/2) Σ₀ T² max(M, 0)` and the same probability `1 - η`. -/
theorem rents_part_iv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Sig0 lam : ℝ)
    (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (dk : ℕ → Ω → ℕ → ℝ)
    (hOp : ∀ η : ℝ, 0 < η → ∃ (M : ℝ) (N : ℕ), ∀ n ≥ N,
      ENNReal.ofReal (1 - η) ≤ P {ω | kernelErr T (dk n ω) ≤ M / Real.sqrt n}) :
    ∀ η : ℝ, 0 < η → ∃ (M' : ℝ) (N' : ℕ), ∀ n ≥ N',
      ENNReal.ofReal (1 - η) ≤
        P {ω | |rentValue T Sig0 lam (dk n ω) - rentValue T Sig0 lam 0| ≤ M' / Real.sqrt n} := by
  intro η hη
  obtain ⟨M, N, hMN⟩ := hOp η hη
  set Mp := max M 0 with hMp
  have hMp0 : 0 ≤ Mp := le_max_right _ _
  set K := lam * (4 * T + 1) * Mp with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨5 / 2 * Sig0 * T ^ 2 * Mp, max N (⌈K ^ 2⌉₊ + 1), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : ⌈K ^ 2⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnK : K ^ 2 ≤ (n : ℝ) := by
    have h1 : K ^ 2 ≤ (⌈K ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈K ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hKs : K ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hnK
  have hsmall : lam * (4 * T + 1) * (Mp / Real.sqrt n) ≤ 1 := by
    have : lam * (4 * T + 1) * (Mp / Real.sqrt n) = K / Real.sqrt n := by rw [hK]; ring
    rw [this, div_le_one hsq]
    exact hKs
  have hsub : ENNReal.ofReal (1 - η) ≤ P {ω | kernelErr T (dk n ω) ≤ Mp / Real.sqrt n} :=
    (hMN n hnN).trans (measure_mono fun ω hω =>
      le_trans hω (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le))
  have h := rents_part_iv_event P Sig0 lam hSig hlam (dk n) (Mp / Real.sqrt n) hsmall _ hsub
  have e : 5 / 2 * Sig0 * (T : ℝ) ^ 2 * (Mp / Real.sqrt n) =
      5 / 2 * Sig0 * T ^ 2 * Mp / Real.sqrt n := by ring
  rw [e] at h
  exact h

end PartIV

section PartIFinal

variable {T : ℕ}

/-- **Theorem `thm:rents` (i), assembled.** In the market above (insider value `v` of mean zero and variance
`Σ₀ > 0`, independent of the integrable noise `z`; for each schedule `b` the price changes `s b` follow the
dealer rule with insider orders `x = v b`), the expected profit of schedule `b` is
`J(b) = Σ₀ (𝟏ᵀ b - bᵀ A b)`; and if `Q ≻ 0`, then `b* = ½ Q⁻¹ 𝟏` maximizes expected profit, uniquely among
schedules, with value `V(Δk) = (Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏`. -/
theorem rents_part_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ) (k kh : ℕ → ℝ) (Sig0 : ℝ) (hSig : 0 < Sig0) (v : Ω → ℝ) (z : Ω → Fin T → ℝ)
    (s : (Fin T → ℝ) → Ω → Fin T → ℝ)
    (hv : Integrable v P) (hv2 : Integrable (fun ω => v ω ^ 2) P)
    (hmean : ∫ ω, v ω ∂P = 0) (hvar : ∫ ω, v ω ^ 2 ∂P = Sig0)
    (hz : ∀ t, Integrable (fun ω => z ω t) P) (hind : IndepFun v z P)
    (hs : ∀ b ω, IsDealerPath lam k kh (v ω • b) (z ω) (s b ω)) :
    (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
        Sig0 * (onesVec T ⬝ᵥ b - b ⬝ᵥ (rentA T lam (k - kh) *ᵥ b))) ∧
    ((rentQ T lam (k - kh)).PosDef →
      let bs := (1 / 2 : ℝ) • ((rentQ T lam (k - kh))⁻¹ *ᵥ onesVec T)
      (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P ≤
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P) ∧
      (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P → b = bs) ∧
      ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P =
        Sig0 / 4 * (onesVec T ⬝ᵥ ((rentQ T lam (k - kh))⁻¹ *ᵥ onesVec T))) := by
  have hJ : ∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
      rentObjective T Sig0 lam (k - kh) b := fun b =>
    rents_expected_profit P lam k kh b Sig0 v z (s b) hv hv2 hmean hvar hz hind (hs b)
  refine ⟨fun b => by rw [hJ b, rentObjective], fun hQ => ?_⟩
  intro bs
  obtain ⟨h1, h2, h3⟩ := rents_optimum lam Sig0 (k - kh) hQ hSig
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [hJ b, hJ bs]; exact h1 b
  · rw [hJ b, hJ bs] at hb; exact h2 b hb
  · rw [hJ bs, h3, rentValue]

end PartIFinal

section Satisfiable

variable {T : ℕ}

/-- The two-point probability space `{true, false}` with equal weights. -/
noncomputable def twoPt : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance twoPt_isProbabilityMeasure : IsProbabilityMeasure twoPt :=
  ⟨by simp [twoPt, ENNReal.inv_two_add_inv_two]⟩

theorem twoPt_integral (f : Bool → ℝ) : ∫ ω, f ω ∂twoPt = (f true + f false) / 2 := by
  have hi : ∀ (μ : Measure Bool) [IsFiniteMeasure μ], Integrable f μ := fun μ _ => Integrable.of_finite
  rw [twoPt, integral_add_measure ((hi (Measure.dirac true)).smul_measure (by simp))
    ((hi (Measure.dirac false)).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-- **The hypotheses of `rents_part_i` are satisfiable** for every `λ`, every pair of kernels and every
`Σ₀ ≥ 0`: a symmetric two-point value `v = ±√Σ₀`, zero noise, and the dealer's (unique) price path. -/
theorem rents_market_exists (lam : ℝ) (k kh : ℕ → ℝ) (Sig0 : ℝ) (hSig : 0 ≤ Sig0) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (v : Bool → ℝ) (z : Bool → Fin T → ℝ)
      (s : (Fin T → ℝ) → Bool → Fin T → ℝ),
      Integrable v P ∧ Integrable (fun ω => v ω ^ 2) P ∧ ∫ ω, v ω ∂P = 0 ∧ ∫ ω, v ω ^ 2 ∂P = Sig0 ∧
      (∀ t, Integrable (fun ω => z ω t) P) ∧ IndepFun v z P ∧
      ∀ b ω, IsDealerPath lam k kh (v ω • b) (z ω) (s b ω) := by
  refine ⟨twoPt, inferInstance, fun ω => if ω then Real.sqrt Sig0 else -Real.sqrt Sig0,
    fun _ => (0 : Fin T → ℝ),
    fun b ω => lam • ((rentM T lam (k - kh))⁻¹ *ᵥ
      ((if ω then Real.sqrt Sig0 else -Real.sqrt Sig0) • b + (0 : Fin T → ℝ))),
    Integrable.of_finite, Integrable.of_finite, ?_, ?_, fun t => Integrable.of_finite,
    indepFun_const_right _ _, fun b ω => dealerPath_exists lam k kh _ _⟩
  · rw [twoPt_integral]; simp
  · rw [twoPt_integral]; simp [Real.sq_sqrt hSig]

/-- The condition of part (ii) holds at `Δk = 0` (and, by continuity in `ε`, for all small kernel errors:
it is `λ (4T+1) ε ≤ 1`). -/
theorem rents_condition_zero (lam : ℝ) :
    lam * T * kernelErr T 0 ≤ (1 - lam * kernelErr T 0) / 4 := by
  rw [kernelErr_zero]; norm_num

theorem rents_condition_iff (lam : ℝ) (dk : ℕ → ℝ) :
    lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4 ↔
      lam * (4 * T + 1) * kernelErr T dk ≤ 1 := by
  constructor <;> intro h <;> linarith

end Satisfiable

end Paper1Revision56b
