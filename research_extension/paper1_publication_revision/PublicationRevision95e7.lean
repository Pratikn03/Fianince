import PublicationRevision73
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Filter.CountableSeparatingOn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paper 1, revision 95e, part 7: three evasion arguments (Proposition T3.2 `prop:strategic`)

The estimator and its finite-sample bound are those of Revision 73 (Proposition S5.2, statement (c)).

* Part (i), account splitting: `appendix_T3_2_i_matrix` (the instrument matrix and its determinant),
  `appendix_T3_2_i_identity` (recursion and weights of the sub-accounts), `appendix_T3_2_i_consistent` (sums of
  consistent estimates), `appendix_T3_2_i_sum_error` (error of the summed estimates at every sample size),
  `appendix_T3_2_i_sum_not_exact` (the sum of independent estimates is not exact), `appendix_T3_2_i_share`,
  `appendix_T3_2_i_vanishing`, `appendix_T3_2_i_ownership`.
* Part (ii), camouflage: `appendix_T3_2_ii_unprofitable`, `appendix_T3_2_ii_variance` (the variance requirement under
  exogenous noise and controlled instruments), `appendix_T3_2_ii_endogenous` (it fails for a report that depends on
  prices).
* Part (iii), scaling: `appendix_T3_2_iii_bound`, `appendix_T3_2_iii_aggregate`, `appendix_T3_2_iii_needs_bound`.

These are conditional calculations. No equilibrium of an evasion game is claimed.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set MeasureTheory ProbabilityTheory Paper1Revision73
open scoped BigOperators

/-! ### (i) Splitting -/

section Split

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The population instrument matrix `E[(z₁, z₂)ᵀ (f, g)]`. Proposition S5.2 has `z = (x_{t-1}, x_t)`, `f` the
reported lagged flow and `g = x_t`. -/
noncomputable def ivMatrix (P : Measure Ω) (z₁ z₂ f g : Ω → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∫ ω, z₁ ω*f ω ∂P, ∫ ω, z₁ ω*g ω ∂P; ∫ ω, z₂ ω*f ω ∂P, ∫ ω, z₂ ω*g ω ∂P]

theorem noise_free_moment {P : Measure Ω} [IsProbabilityMeasure P] {z f e : Ω → ℝ} (hz : MemLp z 2 P)
    (hf : MemLp f 2 P) (he : MemLp e 2 P) (h0 : ∫ ω, e ω ∂P = 0) (hi : IndepFun z e P) (α : ℝ) :
    ∫ ω, z ω*(α*f ω+e ω) ∂P = α*∫ ω, z ω*f ω ∂P := by
  have h1 : ∫ ω, z ω*e ω ∂P = 0 := by
    rw [hi.integral_fun_mul_eq_mul_integral hz.aestronglyMeasurable he.aestronglyMeasurable, h0, mul_zero]
  have e1 : (fun ω => z ω*(α*f ω+e ω)) = fun ω => α*(z ω*f ω)+z ω*e ω := by funext ω; ring
  have i1 : Integrable (fun ω => α*(z ω*f ω)) P := (hz.integrable_mul hf).const_mul α
  have i2 : Integrable (fun ω => z ω*e ω) P := hz.integrable_mul he
  rw [e1, integral_add i1 i2, h1, add_zero, integral_const_mul]

/-- **T3.2(i), the instrument matrix.** Prices `x`, the group's true flow `u`, its report `u + ε` and the reports
`α_m u + ε_m` of the sub-accounts, all square integrable; reporting errors centered and independent of prices. At every
date only the lagged-flow column scales: `Σ_m = Σ diag(α_m, 1)` and `det Σ_m = α_m det Σ`. -/
theorem appendix_T3_2_i_matrix {M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (x u ε : ℤ → Ω → ℝ)
    (εs : Fin M → ℤ → Ω → ℝ) (α : Fin M → ℝ) (hx : ∀ t, MemLp (x t) 2 P) (hu : ∀ t, MemLp (u t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hεs : ∀ m t, MemLp (εs m t) 2 P) (h0 : ∀ t, ∫ ω, ε t ω ∂P = 0)
    (h0s : ∀ m t, ∫ ω, εs m t ω ∂P = 0) (hi : ∀ s t, IndepFun (x s) (ε t) P)
    (his : ∀ m s t, IndepFun (x s) (εs m t) P) (m : Fin M) (t : ℤ) :
    ivMatrix P (x (t-1)) (x t) (fun ω => α m*u (t-1) ω+εs m (t-1) ω) (x t) =
      ivMatrix P (x (t-1)) (x t) (fun ω => u (t-1) ω+ε (t-1) ω) (x t)*Matrix.diagonal ![α m, 1] ∧
    (ivMatrix P (x (t-1)) (x t) (fun ω => α m*u (t-1) ω+εs m (t-1) ω) (x t)).det =
      α m*(ivMatrix P (x (t-1)) (x t) (fun ω => u (t-1) ω+ε (t-1) ω) (x t)).det := by
  have h1 (s : ℤ) := noise_free_moment (hx s) (hu (t-1)) (hεs m (t-1)) (h0s m (t-1)) (his m s (t-1)) (α m)
  have h2 (s : ℤ) := noise_free_moment (hx s) (hu (t-1)) (hε (t-1)) (h0 (t-1)) (hi s (t-1)) 1
  simp only [one_mul] at h2
  have hM : ivMatrix P (x (t-1)) (x t) (fun ω => α m*u (t-1) ω+εs m (t-1) ω) (x t) =
      ivMatrix P (x (t-1)) (x t) (fun ω => u (t-1) ω+ε (t-1) ω) (x t)*Matrix.diagonal ![α m, 1] := by
    unfold ivMatrix
    rw [h1, h1, h2, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  refine ⟨hM, ?_⟩
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [mul_comm]

/-- **T3.2(i), the true identity.** The sub-account `m` of a group with rate `r` and weight `w` follows the same
recursion with rate `r` and weight `α_m w`, and `∑ α_m w = w`. -/
theorem appendix_T3_2_i_identity {M : ℕ} (α : Fin M → ℝ) (hα : ∑ m, α m = 1) (r w : ℝ) (x u : ℕ → ℝ)
    (hu : ∀ t, u (t+1) = r*u t+w*x (t+1)) :
    (∀ m t, α m*u (t+1) = r*(α m*u t)+(α m*w)*x (t+1)) ∧ (∀ t, ∑ m, α m*u t = u t) ∧ w = ∑ m, α m*w :=
  ⟨fun m t => by rw [hu]; ring, fun t => by rw [← Finset.sum_mul, hα, one_mul],
    by rw [← Finset.sum_mul, hα, one_mul]⟩

/-- **T3.2(i), consistent estimates can be summed.** For a fixed finite number of sub-accounts, if each estimate tends
to its weight in probability then the sum tends to `∑ w_m` in probability. -/
theorem appendix_T3_2_i_consistent {M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (est : Fin M → ℕ → Ω → ℝ)
    (w : Fin M → ℝ) (h : ∀ m, TendstoInMeasure P (est m) atTop fun _ => w m) :
    TendstoInMeasure P (fun T ω => ∑ m, est m T ω) atTop fun _ => ∑ m, w m := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  set δ' := δ/(M+1) with hδ'
  have hpos : 0 < δ' := by positivity
  have h1 (m : Fin M) := (tendstoInMeasure_iff_measureReal_norm.mp (h m)) δ' hpos
  have h2 : Tendsto (fun T => ∑ m, P.real {ω | δ' ≤ ‖est m T ω-w m‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun m _ => h1 m
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun T => ?_) h2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le Finset.univ _)
  intro ω hω
  by_contra hn
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion, not_exists] at hn
  have h3 (m : Fin M) : ‖est m T ω-w m‖ ≤ δ' := (not_le.mp (hn m)).le
  have h4 : ‖∑ m, est m T ω-∑ m, w m‖ ≤ M*δ' := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => h3 m).trans ?_)
    simp
  have h5 : M*δ' < δ := by
    rw [hδ', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd (lt_of_le_of_lt h4 h5) (not_lt.mpr hω)

theorem a11_smul (α : ℝ) (x u : ℕ → ℝ) (T : ℕ) : a11 x (fun t => α*u t) T = α*a11 x u T := by
  unfold a11; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

theorem a21_smul (α : ℝ) (x u : ℕ → ℝ) (T : ℕ) : a21 x (fun t => α*u t) T = α*a21 x u T := by
  unfold a21; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

theorem dbar_smul (α : ℝ) (x u : ℕ → ℝ) (T : ℕ) : dbar x (fun t => α*u t) T = α*dbar x u T := by
  unfold dbar; rw [a11_smul, a21_smul]; ring

/-- **T3.2(i), the error of the summed estimates at every sample size.** Each sub-account reports `α_m u_t + ε_{m,t}`
with uncorrelated errors of variance `σ_m²`; `Q = ∑(x_t² + x_{t+1}²)` and `D̄` is the determinant for the whole group.
If `8σ_m(Q/η)^{1/2} Q ≤ α_m |D̄|` for each `m`, then with probability at least `1 - Mη` the sum of the estimated
weights is within the stated sum of `w`. The bound for each account grows like `1/α_m` as its share vanishes. -/
theorem appendix_T3_2_i_sum_error {M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ε : Fin M → ℕ → Ω → ℝ)
    (σ α : Fin M → ℝ) (hσ : ∀ m, 0 < σ m) (hL2 : ∀ m t, MemLp (ε m t) 2 P)
    (horth : ∀ m s t, ∫ ω, ε m s ω*ε m t ω ∂P = if s = t then σ m^2 else 0) (x u : ℕ → ℝ) (r w : ℝ)
    (hu : ∀ t, u (t+1) = r*u t+w*x (t+1)) (hα : ∀ m, 0 < α m) (hsum : ∑ m, α m = 1) (T : ℕ) (η : ℝ) (hη : 0 < η)
    (hD0 : dbar x u T ≠ 0)
    (hD : ∀ m, 8*σ m*Real.sqrt ((m0 x T+s22 x T)/η)*(m0 x T+s22 x T) ≤ α m*|dbar x u T|) :
    P.real {ω | ¬ |∑ m, ivWeight x (fun t => α m*u t) (ε m) T ω-w| ≤
      ∑ m, 4*(1+|r|)*σ m*Real.sqrt ((m0 x T+s22 x T)/η)*
        (α m*(|a11 x u T|+|a21 x u T|)+4*σ m*Real.sqrt ((m0 x T+s22 x T)/η))/(α m*|dbar x u T|)} ≤ M*η := by
  set q := Real.sqrt ((m0 x T+s22 x T)/η)
  have h1 (m : Fin M) := prop_tagged_finite_sample_explicit P (ε m) (σ m) (hσ m) (hL2 m) (horth m) x (fun t => α m*u t)
    r (α m*w) ((appendix_T3_2_i_identity α hsum r w x u hu).1 m) T η hη
    (by rw [dbar_smul]; exact mul_ne_zero (hα m).ne' hD0)
    (by rw [dbar_smul, abs_mul, abs_of_pos (hα m)]; exact hD m)
  simp only [dbar_smul, a11_smul, a21_smul, abs_mul, abs_of_pos (hα _)] at h1
  set bad : Fin M → Set Ω := fun m => {ω | ¬ (ivDet x (fun t => α m*u t) (ε m) T ω ≠ 0 ∧
    |ivRate x (fun t => α m*u t) (ε m) T ω-r| ≤
      8*(1+|r|)*σ m*q*(m0 x T+s22 x T)/(α m*|dbar x u T|) ∧
    |ivWeight x (fun t => α m*u t) (ε m) T ω-α m*w| ≤
      4*(1+|r|)*σ m*q*(α m*|a11 x u T|+α m*|a21 x u T|+4*σ m*q)/(α m*|dbar x u T|))} with hbad
  have h2 : P.real (⋃ m ∈ Finset.univ, bad m) ≤ M*η := by
    refine (measureReal_biUnion_finset_le Finset.univ bad).trans ((Finset.sum_le_sum fun m _ => h1 m).trans ?_)
    simp
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h2
  intro ω hω
  by_contra hn
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion, not_exists, hbad, mem_ofPred_eq, not_not] at hn
  apply hω
  have hw : w = ∑ m, α m*w := (appendix_T3_2_i_identity α hsum r w x u hu).2.2
  show |∑ m, ivWeight x (fun t => α m*u t) (ε m) T ω-w| ≤ _
  conv_lhs => rw [hw]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => (hn m).2.2.trans (le_of_eq ?_))
  ring

/-- If `X` and `Y` are independent and `X + Y` is almost surely constant, then `X` is almost surely constant. -/
theorem const_of_indep_sum_const {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    (hi : IndepFun X Y P) {w : ℝ} (h : ∀ᵐ ω ∂P, X ω+Y ω = w) : ∃ c, X =ᵐ[P] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hV : MeasurableSet ((fun y => w-y) ⁻¹' U) := (measurable_const.sub measurable_id) hU
  have e1 : (Y ⁻¹' ((fun y => w-y) ⁻¹' U) : Set Ω) =ᵐ[P] X ⁻¹' U := by
    filter_upwards [h] with ω hω
    have e : w-Y ω = X ω := by linarith
    apply propext
    show w-Y ω ∈ U ↔ X ω ∈ U
    rw [e]
  have h1 := hi.measure_inter_preimage_eq_mul U _ hU hV
  have e2 : (X ⁻¹' U ∩ Y ⁻¹' ((fun y => w-y) ⁻¹' U) : Set Ω) =ᵐ[P] X ⁻¹' U := by
    filter_upwards [h] with ω hω
    have e : w-Y ω = X ω := by linarith
    apply propext
    show X ω ∈ U ∧ w-Y ω ∈ U ↔ X ω ∈ U
    rw [e, and_self_iff]
  rw [measure_congr e2, measure_congr e1] at h1
  have h2 : P (X ⁻¹' U) = 0 ∨ P (X ⁻¹' U) = 1 := by
    by_cases h0 : P (X ⁻¹' U) = 0
    · exact Or.inl h0
    · right
      have h3 : P (X ⁻¹' U)*1 = P (X ⁻¹' U)*P (X ⁻¹' U) := by rw [mul_one]; exact h1
      exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).mp h3).symm
  rcases h2 with h2 | h2
  · right; exact measure_eq_zero_iff_ae_notMem.mp h2
  · left; exact (prob_compl_eq_zero_iff (hX hU)).mpr h2 |> fun h3 => by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h3] with ω hω
      exact not_not.mp hω

/-- **T3.2(i), the estimated sum has sampling error.** If the estimates of the sub-accounts are independent (as they are
given prices when the reporting errors are independent) and at least one is not almost surely constant, then their sum
is not almost surely equal to `w`, or to any other number. -/
theorem appendix_T3_2_i_sum_not_exact {M : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (est : Fin M → Ω → ℝ)
    (hm : ∀ m, Measurable (est m)) (hi : iIndepFun est P) (m : Fin M) (hne : ¬ ∃ c, est m =ᵐ[P] fun _ => c) (w : ℝ) :
    ¬ ∀ᵐ ω ∂P, ∑ k, est k ω = w := by
  intro h
  have h1 := (hi.indepFun_finsetSum_of_notMem hm (s := Finset.univ.erase m) (i := m) (Finset.notMem_erase m _)).symm
  have e : (∑ k ∈ Finset.univ.erase m, est k) = fun ω => ∑ k ∈ Finset.univ.erase m, est k ω := by
    funext ω; exact Finset.sum_apply ω _ _
  rw [e] at h1
  refine hne (const_of_indep_sum_const (w := w) (hm m) h1 ?_)
  filter_upwards [h] with ω hω
  rw [← hω]
  exact Finset.add_sum_erase _ (fun k => est k ω) (Finset.mem_univ m)

end Split

/-- **T3.2(i), the share restriction.** `M α̲ ≤ 1`. -/
theorem appendix_T3_2_i_share {M : ℕ} (α : Fin M → ℝ) (lo : ℝ) (h : ∀ m, lo ≤ α m) (hsum : ∑ m, α m = 1) :
    M*lo ≤ 1 := by
  have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h m
  rw [hsum] at this
  simpa using this

/-- **T3.2(i), no robustness to arbitrarily many vanishing accounts.** No positive lower bound on the shares survives an
unbounded number of accounts, and equal splits make the determinants `α_m det Σ` of every account arbitrarily small. -/
theorem appendix_T3_2_i_vanishing :
    (∀ lo : ℝ, 0 < lo → ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ α : Fin M → ℝ, ∑ m, α m = 1 → ¬ ∀ m, lo ≤ α m) ∧
    ∀ (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ), 0 < δ → ∃ (M : ℕ) (α : Fin M → ℝ), 0 < M ∧ (∀ m, 0 < α m) ∧
      ∑ m, α m = 1 ∧ ∀ m, |(S*Matrix.diagonal ![α m, 1]).det| < δ := by
  constructor
  · intro lo hlo
    obtain ⟨M0, hM0⟩ := exists_nat_gt (1/lo)
    refine ⟨M0, fun M hM α hsum h => ?_⟩
    have h1 := appendix_T3_2_i_share α lo h hsum
    have h2 : (M0:ℝ) ≤ M := Nat.cast_le.mpr hM
    rw [div_lt_iff₀ hlo] at hM0
    nlinarith
  · intro S δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (|S.det|/δ)
    have hM : (0:ℝ) < (n+1 : ℕ) := by positivity
    refine ⟨n+1, fun _ => 1/(n+1 : ℕ), n.succ_pos, fun _ => by positivity, ?_, fun m => ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hM.ne']
    · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/(n+1 : ℕ)), mul_one_div, div_lt_iff₀ hM]
      rw [div_lt_iff₀ hδ] at hn
      push_cast
      nlinarith

/-- **T3.2(i), a common rate does not identify ownership.** One owner with rate `r` and weight `W` who splits with
shares `α_m`, and `M` separate owners with the same rate `r` and weights `α_m W`, report the same flows along every
price path. So for `M ≥ 2` no rule that reads prices and the flows of the accounts says "one owner" in the first case
and "separate owners" in the second. -/
theorem appendix_T3_2_i_ownership {M : ℕ} (hM : 2 ≤ M) (α : Fin M → ℝ) (r W : ℝ) (x U : ℕ → ℝ) (v : Fin M → ℕ → ℝ)
    (hU : ∀ t, U (t+1) = r*U t+W*x (t+1)) (hv0 : ∀ m, v m 0 = α m*U 0)
    (hv : ∀ m t, v m (t+1) = r*v m t+α m*W*x (t+1)) :
    (∀ m t, v m t = α m*U t) ∧ ∀ sameOwner : (ℕ → ℝ) → (Fin M → ℕ → ℝ) → Fin M → Fin M → Prop,
      ¬ ((∀ i j, sameOwner x (fun m t => α m*U t) i j) ∧ ∀ i j, sameOwner x v i j ↔ i = j) := by
  have h1 : ∀ m t, v m t = α m*U t := fun m t => by
    induction t with
    | zero => exact hv0 m
    | succ t ih => rw [hv, hU, ih]; ring
  refine ⟨h1, fun sameOwner h => ?_⟩
  have e : v = fun m t => α m*U t := by funext m t; exact h1 m t
  have h2 := (h.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mp (by rw [e]; exact h.1 _ _)
  simp at h2

/-! ### (ii) Camouflage -/

/-- **T3.2(ii), camouflage is unprofitable.** For every spacing: if the expected execution cost is at least `c σ²` and
the expected gross profit at most `Π̄`, and `c σ² > Π̄`, then expected net profit is negative. Both expectations
exist. -/
theorem appendix_T3_2_ii_unprofitable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Gross Cost : ℝ → Ω → ℝ)
    (σ : ℝ → ℝ) (c Pbar : ℝ) (hG : ∀ Δ, 0 < Δ → Integrable (Gross Δ) P) (hC : ∀ Δ, 0 < Δ → Integrable (Cost Δ) P)
    (hcost : ∀ Δ, 0 < Δ → c*σ Δ^2 ≤ ∫ ω, Cost Δ ω ∂P) (hgross : ∀ Δ, 0 < Δ → ∫ ω, Gross Δ ω ∂P ≤ Pbar) :
    (∀ Δ, 0 < Δ → Pbar < c*σ Δ^2 → ∫ ω, (Gross Δ ω-Cost Δ ω) ∂P < 0) ∧
    ∀ (K : ℕ) (v : ℝ), 1 ≤ K → 0 < c → 0 < v → (∀ Δ, 0 < Δ → v/Δ^(4*K-2) ≤ σ Δ^2) →
      ∀ᶠ Δ in 𝓝[>] (0:ℝ), ∫ ω, (Gross Δ ω-Cost Δ ω) ∂P < 0 := by
  have h1 : ∀ Δ, 0 < Δ → Pbar < c*σ Δ^2 → ∫ ω, (Gross Δ ω-Cost Δ ω) ∂P < 0 := fun Δ hΔ h => by
    rw [integral_sub (hG Δ hΔ) (hC Δ hΔ)]
    linarith [hcost Δ hΔ, hgross Δ hΔ]
  refine ⟨h1, fun K v hK hc hv hσ => ?_⟩
  have h2 : Tendsto (fun Δ : ℝ => c*v*(Δ⁻¹)^(4*K-2)) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by omega)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop (mul_pos hc hv)
  filter_upwards [h2.eventually_gt_atTop Pbar, self_mem_nhdsWithin] with Δ h3 hΔ
  refine h1 Δ hΔ (h3.trans_le ?_)
  have h4 := mul_le_mul_of_nonneg_left (hσ Δ hΔ) hc.le
  rw [inv_pow]
  calc c*v*(Δ^(4*K-2))⁻¹ = c*(v/Δ^(4*K-2)) := by ring
    _ ≤ _ := h4

/-- **T3.2(ii), the variance requirement under the additional model.** Additive exogenous noise of variance `σ²`
(uncorrelated across dates, the price path fixed) and uniformly controlled instruments: `Q ≤ mT`, `|D̄| ≥ D T²`,
`|A₁₁|+|A₂₁| ≤ A T`, `|r| ≤ R`. There is `v > 0`, depending on these constants, the tolerance and the confidence only,
such that noise which makes the tagged estimate of the weight miss `w` by more than `tol` (or fail to exist) with
probability above `η` at `T ≥ 1` observations has `σ² > vT`. If `T` is at least `τ (Δη)^{-(4K-2)}`, the length that
prices alone need, then `σ² > vτ (Δη)^{-(4K-2)}`. -/
theorem appendix_T3_2_ii_variance (m A D R tol η : ℝ) (hm : 0 < m) (hA : 0 ≤ A) (hD : 0 < D) (hR : 0 ≤ R)
    (htol : 0 < tol) (hη : 0 < η) : ∃ v > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ε : ℕ → Ω → ℝ) (σ : ℝ) (x u : ℕ → ℝ) (r w : ℝ) (T : ℕ), 0 < σ → (∀ t, MemLp (ε t) 2 P) →
      (∀ s t, ∫ ω, ε s ω*ε t ω ∂P = if s = t then σ^2 else 0) → (∀ t, u (t+1) = r*u t+w*x (t+1)) → 1 ≤ T → |r| ≤ R →
      m0 x T+s22 x T ≤ m*T → D*(T:ℝ)^2 ≤ |dbar x u T| → |a11 x u T|+|a21 x u T| ≤ A*T →
      η < P.real {ω | ¬ (ivDet x u ε T ω ≠ 0 ∧ |ivWeight x u ε T ω-w| ≤ tol)} →
      v*T < σ^2 ∧ ∀ (K : ℕ) (τ Δ : ℝ), 0 < Δ → τ/Δ^(4*K-2) ≤ T → v*τ/Δ^(4*K-2) < σ^2 := by
  set g := Real.sqrt (m/η) with hg
  have hg0 : 0 < g := Real.sqrt_pos.mpr (div_pos hm hη)
  set y := min (D/(8*m)) (min 1 (tol*D/(4*(1+R)*(A+4)))) with hy
  have hy0 : 0 < y := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hy1 : y ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hyD : 8*y*m ≤ D := by
    have : y ≤ D/(8*m) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hyt : 4*(1+R)*y*(A+4*y) ≤ tol*D := by
    have h1 : y ≤ tol*D/(4*(1+R)*(A+4)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 4*(1+R)*y*(A+4*y) ≤ 4*(1+R)*y*(A+4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨(y/g)^2, by positivity, ?_⟩
  intro Ω _ P _ ε σ x u r w T hσ hL2 horth hu hT hr hQ hDT hAT hbad
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hmain : (y/g)^2*T < σ^2 := by
    by_contra hn
    have hn' := not_lt.mp hn
    set Q := m0 x T+s22 x T with hQdef
    have hQ0 : 0 ≤ Q := add_nonneg (Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.sum_nonneg fun t _ => sq_nonneg _)
    set ρ := σ*Real.sqrt (Q/η) with hρ
    have hρ0 : 0 ≤ ρ := mul_nonneg hσ.le (Real.sqrt_nonneg _)
    have hρy : ρ ≤ y*T := by
      have h1 : σ ≤ y/g*Real.sqrt T := by
        refine Real.le_sqrt_of_sq_le hn' |>.trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h2 : Real.sqrt (Q/η) ≤ g*Real.sqrt T := by
        rw [hg, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hQ hη.le
      calc ρ ≤ (y/g*Real.sqrt T)*(g*Real.sqrt T) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = y*(Real.sqrt T*Real.sqrt T) := by field_simp
        _ = y*T := by rw [Real.mul_self_sqrt hT0.le]
    have hDpos : 0 < |dbar x u T| := lt_of_lt_of_le (by positivity) hDT
    have hcond : 8*σ*Real.sqrt (Q/η)*Q ≤ |dbar x u T| := by
      have h1 : ρ*Q ≤ (y*T)*(m*T) := mul_le_mul hρy hQ hQ0 (by positivity)
      have h2 : 8*y*m*(T:ℝ)^2 ≤ D*(T:ℝ)^2 := mul_le_mul_of_nonneg_right hyD (sq_nonneg _)
      calc 8*σ*Real.sqrt (Q/η)*Q = 8*(ρ*Q) := by rw [hρ]; ring
        _ ≤ 8*((y*T)*(m*T)) := by linarith
        _ = 8*y*m*(T:ℝ)^2 := by ring
        _ ≤ |dbar x u T| := h2.trans hDT
    have h1 := prop_tagged_finite_sample_explicit P ε σ hσ hL2 horth x u r w hu T η hη (abs_pos.mp hDpos) hcond
    have hbound : 4*(1+|r|)*σ*Real.sqrt (Q/η)*(|a11 x u T|+|a21 x u T|+4*σ*Real.sqrt (Q/η))/|dbar x u T| ≤ tol := by
      rw [div_le_iff₀ hDpos]
      have h2 : |a11 x u T|+|a21 x u T|+4*ρ ≤ (A+4*y)*T := by linarith
      have h3 : 4*(1+|r|)*ρ ≤ 4*(1+R)*(y*T) :=
        mul_le_mul (by linarith) hρy hρ0 (by positivity)
      have h4 : 0 ≤ |a11 x u T|+|a21 x u T|+4*ρ := by positivity
      calc 4*(1+|r|)*σ*Real.sqrt (Q/η)*(|a11 x u T|+|a21 x u T|+4*σ*Real.sqrt (Q/η))
          = (4*(1+|r|)*ρ)*(|a11 x u T|+|a21 x u T|+4*ρ) := by rw [hρ]; ring
        _ ≤ (4*(1+R)*(y*T))*((A+4*y)*T) := mul_le_mul h3 h2 h4 (by positivity)
        _ = 4*(1+R)*y*(A+4*y)*(T:ℝ)^2 := by ring
        _ ≤ tol*D*(T:ℝ)^2 := mul_le_mul_of_nonneg_right hyt (sq_nonneg _)
        _ = tol*(D*(T:ℝ)^2) := by ring
        _ ≤ tol*|dbar x u T| := mul_le_mul_of_nonneg_left hDT htol.le
    refine absurd hbad (not_lt.mpr ((measureReal_mono ?_).trans h1))
    intro ω hω hgood
    exact hω ⟨hgood.1, hgood.2.2.trans hbound⟩
  refine ⟨hmain, fun K τ Δ _ hT' => lt_of_le_of_lt ?_ hmain⟩
  calc (y/g)^2*τ/Δ^(4*K-2) = (y/g)^2*(τ/Δ^(4*K-2)) := by ring
    _ ≤ (y/g)^2*T := mul_le_mul_of_nonneg_left hT' (by positivity)

/-- **T3.2(ii), exogeneity of the noise is needed for a variance requirement.** Let the trader report the flow that
another pair `(r', w')` would produce along the same bounded price path. The reporting error is then at most
`(w/(1-r) + w'/(1-r')) X` at every date, whatever the number of observations and the spacing, and at every sample size
at which the estimator is defined it returns exactly `(r', w')`. -/
theorem appendix_T3_2_ii_endogenous {Ω : Type*} [MeasurableSpace Ω] (x : ℕ → ℝ) (X r w r' w' : ℝ)
    (hx : ∀ t, |x t| ≤ X) (hr : r ∈ Ico (0:ℝ) 1) (hr' : r' ∈ Ico (0:ℝ) 1) (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    ∃ (u : ℕ → ℝ) (ε : ℕ → Ω → ℝ), (∀ t, u (t+1) = r*u t+w*x (t+1)) ∧
      (∀ t ω, |ε t ω| ≤ (w/(1-r)+w'/(1-r'))*X) ∧
      ∀ T ω, ivDet x u ε T ω ≠ 0 → ivRate x u ε T ω = r' ∧ ivWeight x u ε T ω = w' := by
  have hX : 0 ≤ X := (abs_nonneg _).trans (hx 0)
  let flow : ℝ → ℝ → ℕ → ℝ := fun ρ ω t => Nat.rec 0 (fun s a => ρ*a+ω*x (s+1)) t
  have hstep (ρ ω : ℝ) (t : ℕ) : flow ρ ω (t+1) = ρ*flow ρ ω t+ω*x (t+1) := rfl
  have hbd {ρ ω : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) (hω : 0 ≤ ω) (t : ℕ) : |flow ρ ω t| ≤ ω/(1-ρ)*X := by
    have h1 : 0 < 1-ρ := by linarith [hρ.2]
    induction t with
    | zero =>
      show |(0:ℝ)| ≤ _
      rw [abs_zero]; positivity
    | succ t ih =>
      rw [hstep]
      have h2 : |ρ*flow ρ ω t+ω*x (t+1)| ≤ ρ*(ω/(1-ρ)*X)+ω*X := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hρ.1, abs_of_nonneg hω]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hρ.1) (mul_le_mul_of_nonneg_left (hx _) hω)
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
  refine ⟨flow r w, fun t _ => flow r' w' t-flow r w t, hstep r w, fun t _ => ?_, fun T ω hdet => ?_⟩
  · have h1 := hbd hr hw t
    have h2 := hbd hr' hw' t
    have h3 := abs_sub (flow r' w' t) (flow r w t)
    rw [add_mul]; linarith
  · have e1 : ivS11 x (flow r w) (fun t _ => flow r' w' t-flow r w t) T ω = a11 x (flow r' w') T := by
      unfold ivS11 a11; exact Finset.sum_congr rfl fun t _ => by ring
    have e2 : ivS21 x (flow r w) (fun t _ => flow r' w' t-flow r w t) T ω = a21 x (flow r' w') T := by
      unfold ivS21 a21; exact Finset.sum_congr rfl fun t _ => by ring
    have e3 : ivH1 x (flow r w) (fun t _ => flow r' w' t-flow r w t) T ω =
        r'*a11 x (flow r' w') T+w'*s12 x T := by
      unfold ivH1 a11 s12
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        dsimp only
        rw [hstep r' w']; ring
    have e4 : ivH2 x (flow r w) (fun t _ => flow r' w' t-flow r w t) T ω =
        r'*a21 x (flow r' w') T+w'*s22 x T := by
      unfold ivH2 a21 s22
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        dsimp only
        rw [hstep r' w']; ring
    unfold ivRate ivWeight
    constructor
    · rw [div_eq_iff hdet]; unfold ivDet; rw [e1, e2, e3, e4]; ring
    · rw [div_eq_iff hdet]; unfold ivDet; rw [e1, e2, e3, e4]; ring

/-! ### (iii) Scaling -/

/-- **T3.2(iii).** If `1 - r ≥ η_min > 0` then `q = γw/(1-r) ≤ γw/η_min`; and `q → 0` as `γ → 0`, also when the trader
changes its memory with `γ`, as long as the bound holds. -/
theorem appendix_T3_2_iii_bound (w ηmin : ℝ) (hw : 0 ≤ w) (hη : 0 < ηmin) :
    (∀ γ r, 0 ≤ γ → ηmin ≤ 1-r → γ*w/(1-r) ≤ γ*w/ηmin) ∧
    ∀ r : ℝ → ℝ, (∀ γ, ηmin ≤ 1-r γ) → Tendsto (fun γ => γ*w/(1-r γ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ γ r, 0 ≤ γ → ηmin ≤ 1-r → γ*w/(1-r) ≤ γ*w/ηmin := fun γ r hγ hr =>
    div_le_div_of_nonneg_left (mul_nonneg hγ hw) hη hr
  refine ⟨h1, fun r hr => ?_⟩
  have hlim : Tendsto (fun γ : ℝ => γ*w/ηmin) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun γ : ℝ => γ*w/ηmin := by fun_prop
    have h0 := hc.tendsto 0
    rw [zero_mul, zero_div] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact div_nonneg (mul_nonneg (le_of_lt hγ) hw) (hη.le.trans (hr γ))
  · filter_upwards [self_mem_nhdsWithin] with γ hγ using h1 γ _ (le_of_lt hγ) (hr γ)

/-- **T3.2(iii), the other groups remain in the budget.** Scaling group `i` by `γ` takes the budget to
`a + κ ∑_{j ≠ i} q_j` as `γ → 0`. If that exceeds the ceiling, so does the budget at every `γ ≥ 0`; and this happens. -/
theorem appendix_T3_2_iii_aggregate {ι : Type*} [Fintype ι] [DecidableEq ι] (a κ : ℝ) (hκ : 0 ≤ κ) (q : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j) (i : ι) :
    Tendsto (fun γ => a+κ*∑ j, (if j = i then γ*q j else q j)) (𝓝[>] 0) (𝓝 (a+κ*∑ j ∈ Finset.univ.erase i, q j)) ∧
    (∀ ceiling, ceiling < a+κ*∑ j ∈ Finset.univ.erase i, q j →
      ∀ γ, 0 ≤ γ → ceiling < a+κ*∑ j, (if j = i then γ*q j else q j)) ∧
    ∃ (q' : Fin 2 → ℝ) (ceiling : ℝ), (∀ j, 0 < q' j) ∧ 1/4+1/4*∑ j, q' j < 1 ∧
      ∀ γ, 0 ≤ γ → ceiling < 1/4+1/4*∑ j, (if j = 0 then γ*q' j else q' j) := by
  have e (γ : ℝ) : ∑ j, (if j = i then γ*q j else q j) = γ*q i+∑ j ∈ Finset.univ.erase i, q j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  simp only [e]
  refine ⟨?_, fun ceiling h γ hγ => ?_, fun _ => 1, 1/3, fun _ => one_pos, by norm_num, fun γ hγ => ?_⟩
  · have hc : Continuous fun γ : ℝ => a+κ*(γ*q i+∑ j ∈ Finset.univ.erase i, q j) := by fun_prop
    have h0 := hc.tendsto 0
    rw [zero_mul, zero_add] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · have := mul_nonneg hκ (mul_nonneg hγ (hq i))
    rw [mul_add]; linarith
  · rw [Fin.sum_univ_two]; norm_num; linarith

/-- Without the bound on `1 - r` the conclusion of (iii) fails: with `1 - r = γ` the contribution stays at `w`. -/
theorem appendix_T3_2_iii_needs_bound (w : ℝ) : ∀ γ, 0 < γ → γ*w/(1-(1-γ)) = w := fun γ hγ => by
  rw [sub_sub_cancel]; field_simp

end Paper1Revision95E
