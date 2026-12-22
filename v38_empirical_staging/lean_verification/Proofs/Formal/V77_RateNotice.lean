import Proofs.Formal.V77_UnitRate

/-!
# sec:rate_notice — what the timing of the fee rate costs

`K` is the printed `K'`, `Ub` the printed `Ū`, `R` the printed `r̄`, `n = N T` the number of dates.
"Matching order `m`" means that all moments of orders *below* `m` agree.

* Lemma `rn_jac`: `jac_moment`, `jac_atoms`.
* Chebyshev zeros and power sums: `nod_cheb`, `nod_inj`, `nod_sum`, `nod_top`.
* The pair behind the exponent `6K-3`, every `K ≥ 1` and every number of units: `hard_kinks`; the pair
  for `K = 3` and two units: `three_two`.
* One date: `flow_gap` (deterministic), `window_info` (Gaussian window), `third` (third moments),
  `date_any`, `date_menu`, `info_order`.
* Lemma `rn_low`: `kinks_low`.
* Theorem `rate_notice`(ii) and the lower bounds in (iii), (iv), probes included: `notice_lower`,
  `announced_lower`.  Arithmetic of (iii), (iv): `order_react`, `order_announced`, `menu_enough`,
  `menu_needed`.
* Theorem `rate_standing`(i), (iv) and the lower bound in (iii): `standing_lower`, `standing_zero`,
  `announced_lower` with `standing_menu`.
* Proposition `rate_notice_more`(iv): `few_units`, `few_units_three`.
* Lemma `rn_curve`: `curve_separates`, `curve_match`, `curve_match_desc`, `curve_sharp`.

Differences from print.
* The upper bounds are not proved here: Theorem `rate_notice`(i), Theorem `rate_standing`(ii) and the
  upper bound in (iii), Proposition `rate_notice_more`(i)–(iii).  `order_react`, `order_announced`,
  `menu_enough` and `menu_needed` take the bounds of (i) and (ii) as hypotheses.  Theorem
  `base_deficiency` is not formalised.
* `N_J(ε)` is not defined.  The lower bounds hold for every policy and estimator that succeed; they count
  dates `n`, with a constant free of the record length `T`, so they cover `N` records (`n = N T`) and
  one uninterrupted path.  Success events are assumed measurable and estimates are finite measures.
* `rn_low`: condition (4) is stated as "some moment differs"; `n_own ≥ n_pair ≥ 1` is not needed.
* The third moment is bounded by Jensen, `E|x|³ ≤ E(|ε|+V)³/m³`, instead of Minkowski, and
  `KL ≥ log(4/3)` replaces Pinsker.  Both change constants only.
* `rn_jac`: the leading coefficient is `β₁⋯β_{K-1}` for every `l ≥ 1`, not only for `l = 1`.
* The power sums are computed from `s_u = cos((φ+2πu)/U)` instead of Newton's identities.
* `standing_lower` assumes only `a² < 1`; there are no probes, as in print.
-/

open Finset

namespace V77Notice

section Jacobi
open Polynomial

/-- `walk K α b n i`: the entry `(0,i)` of `H(s)^n` as a polynomial in `s`, where `H(s)` is the
`K × K` symmetric tridiagonal matrix with diagonal `(α 0, …, α (K-2), s)` and off-diagonal entries
`b 0, …, b (K-2)`. -/
noncomputable def walk (K : ℕ) (α b : ℕ → ℝ) : ℕ → ℕ → ℝ[X]
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => (if i + 1 = K then X else C (α i)) * walk K α b n i +
      (if i = 0 then 0 else C (b (i - 1)) * walk K α b n (i - 1)) +
      (if i + 1 < K then C (b i) * walk K α b n (i + 1) else 0)

/-- The matrix `H(s)`; the printed `β_{i+1}` is `(b i)²`. -/
noncomputable def jac (K : ℕ) (α b : ℕ → ℝ) (s : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => (if i = j then (if (i : ℕ) + 1 = K then s else α i) else 0) +
    (if (j : ℕ) = i + 1 then b i else 0) + (if (i : ℕ) = j + 1 then b j else 0)

variable {K : ℕ} {α b : ℕ → ℝ}

lemma jac_symm (s : ℝ) : (jac K α b s).IsHermitian := by
  ext i j
  simp only [jac, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

lemma jac_pow (s : ℝ) (hK : 0 < K) : ∀ n (i : Fin K),
    (jac K α b s ^ n) ⟨0, hK⟩ i = (walk K α b n i).eval s
  | 0, i => by
    simp only [pow_zero, Matrix.one_apply, walk, Fin.ext_iff]
    by_cases h : (i : ℕ) = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | n + 1, i => by
    rw [pow_succ, Matrix.mul_apply]
    have ih : ∀ j, (jac K α b s ^ n) ⟨0, hK⟩ j = (walk K α b n j).eval s := jac_pow s hK n
    simp only [ih]
    simp only [jac, Matrix.of_apply, mul_add, sum_add_distrib, walk, eval_add]
    congr 1
    · congr 1
      · rw [sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => (h (mem_univ _)).elim)]
        simp only [ite_true, eval_mul]; split_ifs <;> simp [mul_comm]
      · by_cases h : (i : ℕ) = 0
        · rw [sum_eq_zero fun j _ => by simp [h]]
          simp [h]
        · rw [sum_eq_single ⟨i - 1, by omega⟩ (fun j _ hj => by
            have : ¬ (i : ℕ) = j + 1 := fun h' => hj (Fin.ext (by simp; omega))
            simp [this]) (fun h => (h (mem_univ _)).elim)]
          have h1 : (i : ℕ) = i - 1 + 1 := by omega
          rw [ite_eq_left h1, ite_eq_right h, eval_mul, eval_C, mul_comm]
    · by_cases h : (i : ℕ) + 1 < K
      · rw [sum_eq_single ⟨i + 1, h⟩ (fun j _ hj => by
          have : (j : ℕ) ≠ i + 1 := fun h => hj (Fin.ext h)
          simp [this]) (fun h => (h (mem_univ _)).elim)]
        simp [h, mul_comm]
      · rw [sum_eq_zero fun j _ => by
          have : (j : ℕ) ≠ i + 1 := fun h' => h (h' ▸ j.2)
          simp [this]]
        simp [h]

/-- A level is not reached before its turn. -/
lemma walk_zero : ∀ n i, n < i → walk K α b n i = 0
  | 0, i, h => by simp only [walk]; rw [ite_eq_right (by omega)]
  | n + 1, i, h => by
    simp only [walk]
    rw [walk_zero n i (by omega), walk_zero n (i - 1) (by omega), walk_zero n (i + 1) (by omega)]
    simp

lemma walk_diag : ∀ i, i < K → walk K α b i i = C (∏ j ∈ range i, b j)
  | 0, _ => by simp [walk]
  | i + 1, h => by
    simp only [walk]
    rw [walk_zero i (i + 1) (by omega), walk_zero i (i + 1 + 1) (by omega)]
    simp only [mul_zero, zero_add, ite_self, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero,
      ite_false]
    rw [walk_diag i (by omega), prod_range_succ, ← C_mul, mul_comm]

lemma walk_deg (hK : 0 < K) : ∀ n i, i < K →
    (walk K α b n i).natDegree ≤ n + i - 2 * (K - 1)
  | 0, i, _ => by simp only [walk]; split_ifs <;> simp
  | n + 1, i, h => by
    simp only [walk]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · by_cases hi : i + 1 = K
      · rw [ite_eq_left hi]
        by_cases hn : n < i
        · rw [walk_zero n i hn]; simp
        · refine natDegree_mul_le.trans ?_
          have := walk_deg hK n i h
          rw [natDegree_X]; omega
      · rw [ite_eq_right hi]
        exact (natDegree_C_mul_le _ _).trans ((walk_deg hK n i h).trans (by omega))
    · split_ifs with hi
      · simp
      · exact (natDegree_C_mul_le _ _).trans ((walk_deg hK n (i - 1) (by omega)).trans (by omega))
    · split_ifs with hi
      · exact (natDegree_C_mul_le _ _).trans ((walk_deg hK n (i + 1) hi).trans (by omega))
      · simp

lemma walk_lead (hK : 0 < K) : ∀ n i l, i < K → 1 ≤ l → n + i = 2 * (K - 1) + l →
    (walk K α b n i).coeff l = (∏ j ∈ range (K - 1), b j) * ∏ j ∈ Ico i (K - 1), b j
  | 0, i, l, h, hl, he => by omega
  | n + 1, i, l, h, hl, he => by
    have hsmall : ∀ j, j < K → n + j < 2 * (K - 1) + l → (walk K α b n j).coeff l = 0 :=
      fun j hj hlt => coeff_eq_zero_of_natDegree_lt ((walk_deg hK n j hj).trans_lt (by omega))
    have h2 : (if i = 0 then 0 else C (b (i - 1)) * walk K α b n (i - 1)).coeff l = 0 := by
      split_ifs with h0
      · simp
      · rw [coeff_C_mul, hsmall _ (by omega) (by omega), mul_zero]
    simp only [walk, coeff_add]
    rw [h2, add_zero]
    by_cases hi : i + 1 = K
    · rw [ite_eq_left hi, ite_eq_right (by omega), coeff_zero, add_zero]
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [coeff_X_mul, show Ico i (K - 1) = ∅ by simp; omega, prod_empty, mul_one]
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · obtain rfl : n = i := by omega
        rw [walk_diag n h, coeff_C_zero, show K - 1 = n by omega]
      · rw [walk_lead hK n i l h hl0 (by omega), show Ico i (K - 1) = ∅ by simp; omega,
          prod_empty, mul_one]
    · rw [ite_eq_right hi, ite_eq_left (by omega), coeff_C_mul, coeff_C_mul,
        hsmall i h (by omega), mul_zero, zero_add,
        walk_lead hK n (i + 1) l (by omega) hl (by omega),
        prod_eq_prod_Ico_succ_bot (show i < K - 1 by omega)]
      ring

/-- **Lemma `rn_jac`, the moments.** `m_n(s) = (H(s)^n)_{11}`: free of `s` for `n ≤ 2K-2`; for
`n = 2K-2+l`, `l ≥ 1`, a polynomial in `s` of degree `l` with leading coefficient `β₁⋯β_{K-1}`. -/
theorem jac_moment (hK : 0 < K) :
    (∀ n, n ≤ 2 * K - 2 → ∀ s s', (jac K α b s ^ n) ⟨0, hK⟩ ⟨0, hK⟩ =
      (jac K α b s' ^ n) ⟨0, hK⟩ ⟨0, hK⟩) ∧
    ∀ l, 1 ≤ l → ∃ q : ℝ[X], q.natDegree ≤ l ∧ q.coeff l = ∏ j ∈ range (K - 1), b j ^ 2 ∧
      ∀ s, (jac K α b s ^ (2 * K - 2 + l)) ⟨0, hK⟩ ⟨0, hK⟩ = q.eval s := by
  constructor
  · intro n hn s s'
    rw [jac_pow s hK, jac_pow s' hK]
    have h := walk_deg (α := α) (b := b) hK n 0 hK
    rw [show n + 0 - 2 * (K - 1) = 0 by omega, Nat.le_zero] at h
    rw [show ((⟨0, hK⟩ : Fin K) : ℕ) = 0 from rfl, eq_C_of_natDegree_eq_zero h]; simp
  · intro l hl
    refine ⟨walk K α b (2 * K - 2 + l) 0, (walk_deg hK _ 0 hK).trans (by omega), ?_,
      fun s => jac_pow s hK _ _⟩
    rw [walk_lead hK _ 0 l hK hl (by omega), ← range_eq_Ico, prod_pow, sq]

/-- **Lemma `rn_jac`, the measure.** `(H(s)^n)_{11}` is the `n`-th moment of a probability measure
with at most `K` atoms. -/
theorem jac_atoms (hK : 0 < K) (s : ℝ) : ∃ r w : Fin K → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ n, ∑ i, w i * r i ^ n = (jac K α b s ^ n) ⟨0, hK⟩ ⟨0, hK⟩ := by
  set hA := jac_symm (K := K) (α := α) (b := b) s
  set V : Matrix (Fin K) (Fin K) ℝ := hA.eigenvectorUnitary.1
  have hV : V * star V = 1 := Unitary.coe_mul_star_self _
  have hV' : star V * V = 1 := Unitary.coe_star_mul_self _
  have hs : jac K α b s = V * Matrix.diagonal hA.eigenvalues * star V := by
    have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply] using this
  have hp : ∀ n, jac K α b s ^ n = V * Matrix.diagonal (hA.eigenvalues ^ n) * star V := fun n => by
    induction n with
    | zero => simp [hV]
    | succ n ih =>
      rw [pow_succ, ih]; nth_rewrite 2 [hs]
      calc _ = V * Matrix.diagonal (hA.eigenvalues ^ n) * (star V * V) *
            Matrix.diagonal hA.eigenvalues * star V := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hV', Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]; rfl
  have hm : ∀ n, ∑ i, V ⟨0, hK⟩ i ^ 2 * hA.eigenvalues i ^ n =
      (jac K α b s ^ n) ⟨0, hK⟩ ⟨0, hK⟩ := fun n => by
    rw [hp n, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Pi.pow_apply]; ring
  refine ⟨hA.eigenvalues, fun i => V ⟨0, hK⟩ i ^ 2, fun i => sq_nonneg _, ?_, hm⟩
  have := hm 0
  simpa using this
end Jacobi

/-! ### Chebyshev zeros -/

/-- `U cos((φ + 2πu)/U)`: the solutions `x` of `T_U(x) = cos φ`. -/
noncomputable def nod (U : ℕ) (φ : ℝ) (u : ℕ) : ℝ := Real.cos ((φ + 2 * Real.pi * u) / U)

lemma nod_cheb {U : ℕ} (hU : 0 < U) (φ : ℝ) (u : ℕ) :
    (Polynomial.Chebyshev.T ℝ U).eval (nod U φ u) = Real.cos φ := by
  have hU0 : (U : ℝ) ≠ 0 := by positivity
  unfold nod
  rw [Polynomial.Chebyshev.T_real_cos]
  have : ((U : ℤ) : ℝ) * ((φ + 2 * Real.pi * u) / U) = φ + u * (2 * Real.pi) := by
    push_cast; field_simp
  rw [this, Real.cos_add_nat_mul_two_pi]

/-- `Σ_u cos(m θ_u) cos^l θ_u`, `θ_u = (φ+2πu)/U`. -/
noncomputable def trig (U : ℕ) (φ : ℝ) (m : ℤ) (l : ℕ) : ℝ :=
  ∑ u ∈ range U, Real.cos (m * ((φ + 2 * Real.pi * u) / U)) * nod U φ u ^ l

lemma trig_succ (U : ℕ) (φ : ℝ) (m : ℤ) (l : ℕ) :
    trig U φ m (l + 1) = (trig U φ (m + 1) l + trig U φ (m - 1) l) / 2 := by
  unfold trig nod
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun u _ => ?_
  set t := (φ + 2 * Real.pi * u) / U
  push_cast
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]; ring

lemma trig_base {U : ℕ} (φ : ℝ) {m : ℤ} (h0 : m ≠ 0) (hm : |m| < U) : trig U φ m 0 = 0 := by
  have hU : 0 < U := by have := abs_nonneg m; omega
  have hU0 : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m / U))
  have hz1 : z ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [mul_comm (n : ℂ)] at hn
    have h3 := mul_left_cancel₀ h2 hn
    rw [div_eq_iff hU0] at h3
    have h4 : m = n * U := by exact_mod_cast h3
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at h4; exact h0 h4
    · have : (U : ℤ) ≤ |m| := by
        rw [h4, abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hn0)
      omega
  have hzU : z ^ U = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m, by field_simp⟩
  have hs : ∑ u ∈ range U, z ^ u = 0 := by
    have := geom_sum_mul z U
    rw [hzU, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hz1)
  have key : ((trig U φ m 0 : ℝ) : ℂ) =
      ((Complex.exp ((m * φ / U : ℝ) * Complex.I) * ∑ u ∈ range U, z ^ u).re : ℝ) := by
    congr 1
    unfold trig
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [pow_zero, mul_one, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast; field_simp
  rw [hs, mul_zero] at key
  simpa using key

/-- Power sums of order below `U` do not depend on `φ`. -/
lemma trig_const {U : ℕ} (φ φ' : ℝ) : ∀ (l : ℕ) (m : ℤ), |m| + l < U → trig U φ m l = trig U φ' m l
  | 0, m, h => by
    rcases eq_or_ne m 0 with rfl | h0
    · simp [trig]
    · rw [trig_base φ h0 (by simpa using h), trig_base φ' h0 (by simpa using h)]
  | l + 1, m, h => by
    rw [trig_succ, trig_succ, trig_const φ φ' l (m + 1) ?_, trig_const φ φ' l (m - 1) ?_]
    · have := abs_sub m 1; simp at this; push_cast at h; omega
    · have := abs_add_le m 1; simp at this; push_cast at h; omega

lemma nod_sum {U l : ℕ} (φ φ' : ℝ) (hl : l < U) :
    ∑ u ∈ range U, nod U φ u ^ l = ∑ u ∈ range U, nod U φ' u ^ l := by
  have := trig_const φ φ' l 0 (U := U) (by simpa using hl)
  simpa [trig] using this

lemma trig_top {U : ℕ} (hU : 0 < U) (φ φ' : ℝ) : ∀ (l : ℕ), l < U →
    trig U φ (U - l : ℤ) l - trig U φ' (U - l : ℤ) l = U * (Real.cos φ - Real.cos φ') / 2 ^ l
  | 0, _ => by
    have hU0 : (U : ℝ) ≠ 0 := by positivity
    have : ∀ ψ, trig U ψ (U - (0 : ℕ) : ℤ) 0 = U * Real.cos ψ := fun ψ => by
      unfold trig
      rw [sum_congr rfl fun u _ => ?_, sum_const, card_range, nsmul_eq_mul]
      rw [pow_zero, mul_one]
      have : (((U - (0 : ℕ) : ℤ)) : ℝ) * ((ψ + 2 * Real.pi * u) / U) = ψ + u * (2 * Real.pi) := by
        push_cast; field_simp; ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    rw [this, this]; ring
  | l + 1, h => by
    have ih := trig_top hU φ φ' l (by omega)
    rw [trig_succ, trig_succ]
    have e1 : (U - ((l + 1 : ℕ)) : ℤ) + 1 = U - l := by push_cast; ring
    rw [e1, trig_const φ φ' l (U - ((l + 1 : ℕ)) - 1 : ℤ) (by
      push_cast
      rw [abs_of_nonneg (by omega)]; omega)]
    rw [pow_succ, ← div_div, ← ih]; ring

lemma nod_top {U : ℕ} (hU : 0 < U) (φ φ' : ℝ) :
    ∑ u ∈ range U, nod U φ u ^ U - ∑ u ∈ range U, nod U φ' u ^ U =
      U * (Real.cos φ - Real.cos φ') / 2 ^ (U - 1) := by
  obtain ⟨V, rfl⟩ : ∃ V, U = V + 1 := ⟨U - 1, by omega⟩
  have h := trig_top hU φ φ' V (by omega)
  have e : (((V + 1 : ℕ) : ℤ) - V) = 1 := by push_cast; ring
  rw [e] at h
  have ev : ∀ ψ, trig (V + 1) ψ (-1) V = trig (V + 1) ψ 1 V := fun ψ => by
    unfold trig; refine sum_congr rfl fun u _ => ?_
    push_cast; rw [neg_one_mul, one_mul, Real.cos_neg]
  have z : ∀ ψ, ∑ u ∈ range (V + 1), nod (V + 1) ψ u ^ (V + 1) = trig (V + 1) ψ 1 V := fun ψ => by
    have : ∑ u ∈ range (V + 1), nod (V + 1) ψ u ^ (V + 1) = trig (V + 1) ψ 0 (V + 1) := by
      simp [trig]
    rw [this, trig_succ, zero_add, zero_sub, ev]; ring
  rw [z, z, h, Nat.add_sub_cancel]

/-- The `U` solutions are different when `cos φ` is not `±1`. -/
lemma nod_inj {U : ℕ} (hU : 0 < U) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) {u v : ℕ} (hu : u < U)
    (hv : v < U) (h : nod U φ u = nod U φ v) : u = v := by
  have hU0 : (U : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 h
  rcases hk with hk | hk
  · field_simp at hk
    have h2 : 2 * Real.pi * (v : ℝ) = 2 * Real.pi * (k * U + u) := by linarith
    have h3 := mul_left_cancel₀ (by positivity) h2
    have h4 : (v : ℤ) = k * U + u := by exact_mod_cast h3
    have h5 : k = 0 := by
      have a1 : k * U < 1 * U := by omega
      have a2 : (-1) * (U : ℤ) < k * U := by omega
      have := lt_of_mul_lt_mul_right a1 (by omega)
      have := lt_of_mul_lt_mul_right a2 (by omega)
      omega
    subst h5; omega
  · field_simp at hk
    have h2 : φ = Real.pi * (k * U - u - v : ℤ) := by push_cast; linarith
    have b1 : (0 : ℝ) < (k * U - u - v : ℤ) := by
      by_contra hn; push Not at hn
      nlinarith
    have b2 : ((k * U - u - v : ℤ) : ℝ) < 1 := by
      by_contra hn; push Not at hn
      nlinarith
    have b1' : 0 < k * U - u - v := by exact_mod_cast b1
    have b2' : k * U - u - v < 1 := by exact_mod_cast b2
    omega

/-- Moment of order `j` of `Σ_i w_i δ_{r_i}`. -/
def mo {K : ℕ} (r w : Fin K → ℝ) (j : ℕ) : ℝ := ∑ i, w i * r i ^ j

/-- The hypotheses of Lemma `rn_low`: `2U` probability measures with at most `K` atoms on `[0,R]`,
with matching orders `np` (all), `no` (each unit and its image) and `nt` (sums over units).  "Matching
order `n`" means that moments of all orders *below* `n` agree. -/
structure Kinks (U K np no nt : ℕ) where
  R : ℝ
  (r r' w w' : Fin U → Fin K → ℝ)
  hr : ∀ u i, 0 ≤ r u i ∧ r u i ≤ R
  hr' : ∀ u i, 0 ≤ r' u i ∧ r' u i ≤ R
  hw : ∀ u i, 0 ≤ w u i
  hw' : ∀ u i, 0 ≤ w' u i
  one : ∀ u, ∑ i, w u i = 1
  one' : ∀ u, ∑ i, w' u i = 1
  pair : ∀ j < np, ∀ u v, mo (r u) (w u) j = mo (r v) (w v) j ∧ mo (r u) (w u) j = mo (r' v) (w' v) j
  own : ∀ j < no, ∀ u, mo (r u) (w u) j = mo (r' u) (w' u) j
  tot : ∀ j < nt, ∑ u, mo (r u) (w u) j = ∑ u, mo (r' u) (w' u) j
  ne : ∀ u v, ∃ j, mo (r u) (w u) j ≠ mo (r' v) (w' v) j

/-- Moments of a shifted measure. -/
lemma mo_shift {K : ℕ} (r w : Fin K → ℝ) (c : ℝ) (j : ℕ) :
    mo (fun i => r i + c) w j = ∑ k ∈ range (j + 1), mo r w k * (c ^ (j - k) * j.choose k) := by
  unfold mo
  simp only [add_pow, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- Symmetric tridiagonal matrices give a pair once their moments match. -/
theorem kinks_of_jac {U K np no nt : ℕ} (hK : 0 < K) (α : ℕ → ℝ) (b b' : Fin U → ℕ → ℝ)
    (s s' : Fin U → ℝ) (M M' : Fin U → ℕ → ℝ)
    (hM : ∀ u n, M u n = (jac K α (b u) (s u) ^ n) ⟨0, hK⟩ ⟨0, hK⟩)
    (hM' : ∀ u n, M' u n = (jac K α (b' u) (s' u) ^ n) ⟨0, hK⟩ ⟨0, hK⟩)
    (pair : ∀ j < np, ∀ u v, M u j = M v j ∧ M u j = M' v j) (own : ∀ j < no, ∀ u, M u j = M' u j)
    (tot : ∀ j < nt, ∑ u, M u j = ∑ u, M' u j) (ne : ∀ u v, ∃ j, M u j ≠ M' v j) :
    ∃ P : Kinks U K np no nt, 0 < P.R ∧
      (∀ n, (∀ j < n, ∑ u, M u j = ∑ u, M' u j) →
        ∑ u, mo (P.r u) (P.w u) n - ∑ u, mo (P.r' u) (P.w' u) n = ∑ u, M u n - ∑ u, M' u n) ∧
      ∀ n u v, (∀ j < n, M u j = M' v j) →
        mo (P.r u) (P.w u) n - mo (P.r' v) (P.w' v) n = M u n - M' v n := by
  choose r w hw one hr using fun u => jac_atoms (α := α) (b := b u) hK (s u)
  choose r' w' hw' one' hr' using fun u => jac_atoms (α := α) (b := b' u) hK (s' u)
  have eM : ∀ u j, mo (r u) (w u) j = M u j := fun u j => by rw [hM]; exact hr u j
  have eM' : ∀ u j, mo (r' u) (w' u) j = M' u j := fun u j => by rw [hM']; exact hr' u j
  set c : ℝ := 1 + ∑ u, ∑ i, |r u i| + ∑ u, ∑ i, |r' u i|
  have bd : ∀ (q : Fin U → Fin K → ℝ) u i, |q u i| ≤ ∑ u, ∑ i, |q u i| := fun q u i =>
    (single_le_sum (f := fun i => |q u i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun u => ∑ i, |q u i|)
        (fun u _ => sum_nonneg fun i _ => abs_nonneg _) (mem_univ u))
  have p1 : 0 ≤ ∑ u, ∑ i, |r u i| := sum_nonneg fun u _ => sum_nonneg fun i _ => abs_nonneg _
  have p2 : 0 ≤ ∑ u, ∑ i, |r' u i| := sum_nonneg fun u _ => sum_nonneg fun i _ => abs_nonneg _
  have sh : ∀ u j, mo (fun i => r u i + c) (w u) j =
      ∑ k ∈ range (j + 1), M u k * (c ^ (j - k) * j.choose k) := fun u j => by
    rw [mo_shift]; simp only [eM]
  have sh' : ∀ u j, mo (fun i => r' u i + c) (w' u) j =
      ∑ k ∈ range (j + 1), M' u k * (c ^ (j - k) * j.choose k) := fun u j => by
    rw [mo_shift]; simp only [eM']
  have top : ∀ n u v, (∀ j < n, M u j = M' v j) →
      mo (fun i => r u i + c) (w u) n - mo (fun i => r' v i + c) (w' v) n = M u n - M' v n := by
    intro n u v h
    rw [sh, sh', sum_range_succ, sum_range_succ,
      sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]]
    simp
  have Top : ∀ n, (∀ j < n, ∑ u, M u j = ∑ u, M' u j) →
      ∑ u, mo (fun i => r u i + c) (w u) n - ∑ u, mo (fun i => r' u i + c) (w' u) n =
        ∑ u, M u n - ∑ u, M' u n := by
    intro n h
    simp only [sh, sh']
    rw [sum_comm, sum_comm (s := univ) (t := range (n + 1)) (f := fun u k => M' u k * _)]
    simp only [← sum_mul]
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]]
    simp
  refine ⟨⟨2 * c, fun u i => r u i + c, fun u i => r' u i + c, w, w', fun u i => ?_, fun u i => ?_,
    hw, hw', one, one', fun j hj u v => ⟨?_, ?_⟩, fun j hj u => ?_, fun j hj => ?_, fun u v => ?_⟩,
    by positivity, Top, top⟩
  · have := abs_le.1 (bd r u i); constructor <;> linarith
  · have := abs_le.1 (bd r' u i); constructor <;> linarith
  · rw [sh, sh]; exact sum_congr rfl fun k hk => by
      rw [(pair k (by have := mem_range.1 hk; omega) u v).1]
  · rw [sh, sh']; exact sum_congr rfl fun k hk => by
      rw [(pair k (by have := mem_range.1 hk; omega) u v).2]
  · rw [sh, sh']; exact sum_congr rfl fun k hk => by
      rw [own k (by have := mem_range.1 hk; omega) u]
  · have := Top j fun k hk => tot k (hk.trans hj)
    rw [tot j hj, sub_self] at this; linarith
  · classical
    have hn := Nat.find_spec (ne u v)
    have hl : ∀ j < Nat.find (ne u v), M u j = M' v j := fun j hj => not_not.1 (Nat.find_min _ hj)
    exact ⟨_, fun he => hn (by have := top _ u v hl; rw [he, sub_self] at this; linarith)⟩

/-- **The construction behind the exponent `6K'-3`, every `K' ≥ 1` and every number `U ≥ 1` of units.**
`U` probability measures and their images, each with at most `K` atoms, such that all `2U` have equal
moments through order `2K-2`, the sums have equal moments through order `2K-3+U`, and both orders are
sharp: at order `2K-1` every measure differs from every image, and at order `2K-2+U` the sums differ.
With `U = K+1` the sums agree through order `3K-2` and first differ at order `3K-1`. -/
theorem hard_kinks {U K : ℕ} (hK : 0 < K) (hU : 0 < U) :
    ∃ P : Kinks U K (2 * K - 1) (2 * K - 1) (2 * K - 2 + U), 0 < P.R ∧
      (∀ u v, mo (P.r u) (P.w u) (2 * K - 1) ≠ mo (P.r' v) (P.w' v) (2 * K - 1)) ∧
      ∑ u, mo (P.r u) (P.w u) (2 * K - 2 + U) ≠ ∑ u, mo (P.r' u) (P.w' u) (2 * K - 2 + U) := by
  set b : ℕ → ℝ := fun _ => 1 / 2
  set s : Fin U → ℝ := fun u => nod U (Real.pi / 2) u
  set s' : Fin U → ℝ := fun u => nod U (Real.pi / 3) u
  set B := ∏ j ∈ range (K - 1), b j ^ 2 with hB
  have hB0 : B ≠ 0 := by positivity
  have dis : ∀ u v, s u ≠ s' v := fun u v h => by
    have h1 := nod_cheb hU (Real.pi / 2) u
    have h2 := nod_cheb hU (Real.pi / 3) v
    change nod U (Real.pi / 2) u = nod U (Real.pi / 3) v at h
    rw [h, h2, Real.cos_pi_div_two, Real.cos_pi_div_three] at h1
    norm_num at h1
  obtain ⟨low, high⟩ := jac_moment (K := K) (α := fun _ => 0) (b := b) hK
  set M : ℝ → ℕ → ℝ := fun t n => (jac K (fun _ => 0) b t ^ n) ⟨0, hK⟩ ⟨0, hK⟩
  have hs : ∀ l < U, ∑ u, s u ^ l = ∑ u, s' u ^ l := fun l hl => by
    rw [Fin.sum_univ_eq_sum_range (fun u => nod U (Real.pi / 2) u ^ l),
      Fin.sum_univ_eq_sum_range (fun u => nod U (Real.pi / 3) u ^ l)]
    exact nod_sum _ _ hl
  have hsU : ∑ u, s u ^ U - ∑ u, s' u ^ U ≠ 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun u => nod U (Real.pi / 2) u ^ U),
      Fin.sum_univ_eq_sum_range (fun u => nod U (Real.pi / 3) u ^ U), nod_top hU,
      Real.cos_pi_div_two, Real.cos_pi_div_three]
    have : (0 : ℝ) < U := by positivity
    refine div_ne_zero (mul_ne_zero this.ne' (by norm_num)) (by positivity)
  have dif : ∀ l, 1 ≤ l → l ≤ U → ∑ u, M (s u) (2 * K - 2 + l) - ∑ u, M (s' u) (2 * K - 2 + l) =
      if l = U then B * (∑ u, s u ^ U - ∑ u, s' u ^ U) else 0 := by
    intro l hl hlU
    obtain ⟨q, q1, q2, q3⟩ := high l hl
    simp only [M, q3, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le q1)]
    rw [sum_comm, sum_comm (s := univ) (t := range l.succ) (f := fun u i => q.coeff i * s' u ^ i)]
    simp only [← mul_sum]
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by
      rw [hs i ((mem_range.1 hi).trans_le hlU)]]
    split_ifs with h
    · subst h; rw [q2]; ring
    · rw [hs l (by omega)]; ring
  have own1 : ∀ u v, M (s u) (2 * K - 1) ≠ M (s' v) (2 * K - 1) := fun u v h => by
    obtain ⟨q, q1, q2, q3⟩ := high 1 le_rfl
    rw [show 2 * K - 1 = 2 * K - 2 + 1 by omega] at h
    simp only [M, q3, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le q1), sum_range_succ,
      range_zero, sum_empty, pow_zero, pow_one, q2] at h
    exact dis u v (mul_left_cancel₀ hB0 (by linarith))
  have tot : ∀ j < 2 * K - 2 + U, ∑ u, M (s u) j = ∑ u, M (s' u) j := fun j hj => by
    by_cases h : j ≤ 2 * K - 2
    · exact sum_congr rfl fun u _ => low j h _ _
    · have := dif (j - (2 * K - 2)) (by omega) (by omega)
      rw [ite_eq_right (by omega), show 2 * K - 2 + (j - (2 * K - 2)) = j by omega] at this
      linarith
  obtain ⟨P, P0, P1, P2⟩ := kinks_of_jac (np := 2 * K - 1) (no := 2 * K - 1) (nt := 2 * K - 2 + U) hK
    (fun _ => 0) (fun _ => b) (fun _ => b) s s' (fun u => M (s u)) (fun u => M (s' u))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun j hj u v => ⟨low j (by omega) _ _, low j (by omega) _ _⟩)
    (fun j hj u => low j (by omega) _ _) tot (fun u v => ⟨_, own1 u v⟩)
  refine ⟨P, P0, fun u v h => own1 u v ?_, fun h => ?_⟩
  · have := P2 (2 * K - 1) u v fun j hj => low j (by omega) _ _
    rw [h, sub_self] at this; linarith
  · have := P1 (2 * K - 2 + U) tot
    rw [h, sub_self, dif U hU le_rfl, ite_eq_left rfl] at this
    exact mul_ne_zero hB0 hsU this.symm

/-- **Proposition `rate_notice_more`(iv), the pair for `K' = 3` and two units**: matching orders
`4`, `5` and `7`. -/
theorem three_two : ∃ P : Kinks 2 3 4 5 7, 0 < P.R := by
  have m : ∀ (b : ℕ → ℝ) (s : ℝ) n, (jac 3 (fun _ => 0) b s ^ n) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ =
      (walk 3 (fun _ => 0) b n 0).eval s := fun b s n => jac_pow s (by norm_num) n _
  set b : Fin 2 → ℕ → ℝ := fun u i => if u = 1 ∧ i = 1 then 2 else 1
  obtain ⟨P, h, -⟩ := kinks_of_jac (U := 2) (np := 4) (no := 5) (nt := 7) (K := 3) (by norm_num)
    (fun _ => 0) b b ![-4, 1] ![4, -1] _ _ (fun _ _ => rfl) (fun _ _ => rfl) (by
      simp only [m]
      intro j hj u v
      interval_cases j <;> fin_cases u <;> fin_cases v <;> simp [walk, b]) (by
      simp only [m]
      intro j hj u
      interval_cases j <;> fin_cases u <;> simp [walk, b]) (by
      simp only [m]
      intro j hj
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      interval_cases j <;> norm_num [walk, b]) (by
      simp only [m]
      intro u v
      fin_cases u <;> fin_cases v
      · exact ⟨5, by simp [walk, b]; norm_num⟩
      · exact ⟨4, by simp [walk, b]; norm_num⟩
      · exact ⟨4, by simp [walk, b]; norm_num⟩
      · exact ⟨5, by simp [walk, b]; norm_num⟩)
  exact ⟨P, h⟩

open V77Unit MeasureTheory ProbabilityTheory V77Seq
open scoped NNReal ENNReal


/-! ### One date -/
section Date
variable {ι : Type*} [Fintype ι]

/-- **Kinks that nearly coincide, one date.** All `2|ι|` flows are within `δ` of `q u₀`, each flow is
within `B` of its image, and the sums are within `A`.  Whatever the common rate, the totals differ by at
most `|ι| B`; if the rate is further than `δ` from the kink of `q u₀`, by at most `A`. -/
theorem flow_gap {q q' : ι → ℝ} {θ δ B A : ℝ} (u0 : ι) (hθ : 0 ≤ θ)
    (hq : ∀ u, |q u - q u0| ≤ δ) (hq' : ∀ u, |q' u - q u0| ≤ δ) (hB : ∀ u, |q u - q' u| ≤ B)
    (hA : |∑ u, q u - ∑ u, q' u| ≤ A) :
    |∑ u, soft (q u) θ - ∑ u, soft (q' u) θ| ≤ Fintype.card ι * B ∧
    (δ < |(|q u0| - θ)| → |∑ u, soft (q u) θ - ∑ u, soft (q' u) θ| ≤ A) := by
  constructor
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _u : ι, B := sum_le_sum fun u _ => (soft_lip hθ _ _).trans (hB u)
      _ = _ := by simp
  · intro h
    have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hq u0)
    have key : ∃ s : ℝ, (∀ x, |x - q u0| ≤ δ → soft x θ = x - s) ∨
        (∀ x, |x - q u0| ≤ δ → soft x θ = 0) := by
      rcases lt_abs.1 h with h1 | h1
      · rcases le_total 0 (q u0) with h0 | h0
        · rw [abs_of_nonneg h0] at h1
          refine ⟨θ, Or.inl fun x hx => ?_⟩
          have := abs_le.1 hx
          rw [soft_eq hθ]; unfold V77KinkCurve.resp
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h0] at h1
          refine ⟨-θ, Or.inl fun x hx => ?_⟩
          have := abs_le.1 hx
          rw [soft_eq hθ]; unfold V77KinkCurve.resp
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · refine ⟨0, Or.inr fun x hx => ?_⟩
        have := abs_le.1 hx
        have h2 := le_abs_self (q u0)
        have h3 := neg_abs_le (q u0)
        rw [soft_eq hθ]; unfold V77KinkCurve.resp
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    obtain ⟨s, hs | hs⟩ := key
    · rw [sum_congr rfl fun u _ => hs _ (hq u), sum_congr rfl fun u _ => hs _ (hq' u),
        sum_sub_distrib, sum_sub_distrib]
      simpa using hA
    · rw [sum_congr rfl fun u _ => hs _ (hq u), sum_congr rfl fun u _ => hs _ (hq' u)]
      simpa using hA0

lemma gauss_le {v : ℝ≥0} (hv : v ≠ 0) (μ : ℝ) (E : Set ℝ) :
    gaussianReal μ v E ≤ ENNReal.ofReal (1 / √(2 * Real.pi * v)) * volume E := by
  rw [gaussianReal_apply μ hv]
  calc _ ≤ ∫⁻ _x in E, ENNReal.ofReal (1 / √(2 * Real.pi * v)) := lintegral_mono fun x => by
        rw [gaussianPDF]; refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, one_div]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - μ)]) (by positivity)
    _ = _ := by rw [setLIntegral_const]

/-- **The window.** The last pricing error is `N(μ,v)`, every no-fee flow is `k₀ y` plus a known term,
and the rate is taken from a menu of `J` rates that does not depend on `y`.  Then the mean squared
difference of the totals is at most `A² + J · 4δ/(k₀ √(2πv)) · (|ι| B)²`. -/
theorem window_info {v : ℝ≥0} (hv : v ≠ 0) (μ : ℝ) {k0 δ B A : ℝ} (hk : 0 < k0) (u0 : ι)
    {c c' : ι → ℝ} (hc : ∀ u, |c u - c u0| ≤ δ) (hc' : ∀ u, |c' u - c u0| ≤ δ)
    (hB : ∀ u, |c u - c' u| ≤ B) (hA : |∑ u, c u - ∑ u, c' u| ≤ A) {J : ℕ} (t : Fin J → ℝ)
    {θ : ℝ → ℝ} (hθ : ∀ y, 0 ≤ θ y) (ht : ∀ y, ∃ j, θ y = t j) :
    ∫⁻ y, ENNReal.ofReal ((∑ u, soft (k0 * y + c u) (θ y) - ∑ u, soft (k0 * y + c' u) (θ y)) ^ 2)
      ∂(gaussianReal μ v) ≤
    ENNReal.ofReal (A ^ 2 + J * (4 * δ / (k0 * √(2 * Real.pi * v))) * (Fintype.card ι * B) ^ 2) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hc u0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB u0)
  have hs : 0 < √(2 * Real.pi * v) := by
    have : (0 : ℝ) < v := by positivity
    have := Real.pi_pos; positivity
  set I : Fin J → Bool → Set ℝ := fun j b =>
    Set.Icc (((if b then t j else -t j) - δ - c u0) / k0) (((if b then t j else -t j) + δ - c u0) / k0)
  set E : Set ℝ := ⋃ j, ⋃ b, I j b
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun b => measurableSet_Icc
  have hvol : volume E ≤ ENNReal.ofReal (J * (4 * δ / k0)) := by
    calc volume E ≤ ∑ j, ∑ b, volume (I j b) := by
          refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun j _ => ?_)
          exact measure_iUnion_fintype_le _ _
      _ = ∑ _j : Fin J, ∑ _b : Bool, ENNReal.ofReal (2 * δ / k0) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          push_cast
          congr 1; ring
  have hprob : gaussianReal μ v E ≤ ENNReal.ofReal (J * (4 * δ / (k0 * √(2 * Real.pi * v)))) := by
    refine (gauss_le hv μ E).trans ((mul_le_mul_right hvol _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hpt : ∀ y, ENNReal.ofReal
      ((∑ u, soft (k0 * y + c u) (θ y) - ∑ u, soft (k0 * y + c' u) (θ y)) ^ 2) ≤
      ENNReal.ofReal (A ^ 2) +
        E.indicator (fun _ => ENNReal.ofReal ((Fintype.card ι * B) ^ 2)) y := fun y => by
    obtain ⟨g1, g2⟩ := flow_gap (q := fun u => k0 * y + c u) (q' := fun u => k0 * y + c' u) (A := A)
      (B := B) (δ := δ) u0 (hθ y) (fun u => by simpa using hc u) (fun u => by simpa using hc' u)
      (fun u => by simpa using hB u) (by simpa [sum_add_distrib] using hA)
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g1 2
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) (g2 ?_) 2
      by_contra hn; push Not at hn
      apply hy
      obtain ⟨j, hj⟩ := ht y
      rw [hj] at hn
      have hn := abs_le.1 hn
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      rcases le_total 0 (k0 * y + c u0) with h0 | h0
      · rw [abs_of_nonneg h0] at hn
        refine Set.mem_iUnion.2 ⟨true, ?_⟩
        simp only [I, ite_true, Set.mem_Icc]
        rw [div_le_iff₀ hk, le_div_iff₀ hk]; constructor <;> linarith
      · rw [abs_of_nonpos h0] at hn
        refine Set.mem_iUnion.2 ⟨false, ?_⟩
        simp only [I, Set.mem_Icc, Bool.false_eq_true, ite_false]
        rw [div_le_iff₀ hk, le_div_iff₀ hk]; constructor <;> linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const hEm]
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  gcongr
  rw [mul_comm (_ * _) (_ ^ 2), ENNReal.ofReal_mul (by positivity)]
  gcongr
end Date

/-! ### Policies -/

/-- A policy.  The history before date `n` is a seed and the pricing errors seen so far.  At each date
the supervisor sets one rate per unit and adds a probe in `[-V, V]`, both functions of the history. -/
structure Policy (Sd : Type) [MeasurableSpace Sd] (U : ℕ) (V : ℝ) where
  rate : ∀ n, Fin U → V77Seq.Hist Sd n → ℝ
  rate_nonneg : ∀ n u h, 0 ≤ rate n u h
  rate_meas : ∀ n u, Measurable (rate n u)
  probe : ∀ n, V77Seq.Hist Sd n → ℝ
  probe_meas : ∀ n, Measurable (probe n)
  probe_ok : ∀ n h, |probe n h| ≤ V


section Pol
variable {Sd : Type} [MeasurableSpace Sd] {U : ℕ} {V : ℝ}

/-- A `J`-menu: one common rate, and at each date `n+1` the rate is one of `J` numbers fixed by the
history `h` before the last pricing error `x` is realized. -/
def Menu (J : ℕ) (D : Policy Sd U V) : Prop :=
  (∀ n u u' h, D.rate n u h = D.rate n u' h) ∧
  ∀ n (h : Hist Sd n), ∃ t : Fin J → ℝ, ∀ (x : ℝ) u, ∃ j, D.rate (n + 1) u (h, x) = t j

/-- The pricing error `i+1` dates before date `n`, `0` before the start of the current record.  Records
have `T` dates and start from rest. -/
def lag (T : ℕ) : ∀ n, Hist Sd n → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun h i => if (n + 1) % T = 0 then 0 else
      match i with
      | 0 => h.2
      | i + 1 => lag T n h.1 i

lemma lag_meas (T : ℕ) : ∀ n i, Measurable fun h : Hist Sd n => lag T n h i
  | 0, _ => measurable_const
  | n + 1, i => by
    by_cases hT : (n + 1) % T = 0
    · simp only [lag, hT, ite_true]; exact measurable_const
    · cases i with
      | zero =>
        simp only [lag, hT, ite_false]
        exact (measurable_snd : Measurable (Prod.snd : Hist Sd n × ℝ → ℝ))
      | succ i =>
        simp only [lag, hT, ite_false]
        exact (lag_meas T n i).comp (measurable_fst : Measurable (Prod.fst : Hist Sd n × ℝ → _))

/-- Conditional mean of the pricing error at date `n`:
`a x_{n-1} + κ Σ_u soft(q_u, θ_u) + probe`, `q_u = Σ_i k^u_i x_{n-1-i}`. -/
noncomputable def cm (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Policy Sd U V) (n : ℕ)
    (h : Hist Sd n) : ℝ :=
  a * lag T n h 0 + κ * ∑ u, soft (∑ i ∈ range n, k u i * lag T n h i) (D.rate n u h) + D.probe n h

lemma cm_meas (T : ℕ) (a κ : ℝ) (k : Fin U → ℕ → ℝ) (D : Policy Sd U V) (n : ℕ) :
    Measurable (cm T a κ k D n) := by
  have e : cm T a κ k D n = fun h => a * lag T n h 0 +
      κ * ∑ u, V77KinkCurve.resp (∑ i ∈ range n, k u i * lag T n h i) (D.rate n u h)
        (D.rate n u h) + D.probe n h := by
    funext h; unfold cm; congr 3
    exact sum_congr rfl fun u _ => soft_eq (D.rate_nonneg n u h) _
  rw [e]
  have hq : ∀ u, Measurable fun h : Hist Sd n => ∑ i ∈ range n, k u i * lag T n h i := fun u =>
    Finset.measurable_sum _ fun i _ => (lag_meas T n i).const_mul _
  refine (((lag_meas T n 0).const_mul a).add
    ((Finset.measurable_sum _ fun u _ => ?_).const_mul κ)).add (D.probe_meas n)
  unfold V77KinkCurve.resp
  exact (((hq u).sub (D.rate_meas n u)).max measurable_const).sub
    (((hq u).neg.sub (D.rate_meas n u)).max measurable_const)

/-! ### Third moments -/

/-- Jensen for the cube, with one free term. -/
lemma cube_le (s : Finset ℕ) {d y : ℕ → ℝ} {a y0 z m : ℝ} (ha : 0 ≤ a) (hd : ∀ i, 0 ≤ d i)
    (hy0 : 0 ≤ y0) (hy : ∀ i, 0 ≤ y i) (hz : 0 ≤ z) (hm : 0 < m) (h1 : a + ∑ i ∈ s, d i ≤ 1 - m) :
    (a * y0 + ∑ i ∈ s, d i * y i + z) ^ 3 ≤
      a * y0 ^ 3 + ∑ i ∈ s, d i * y i ^ 3 + z ^ 3 / m ^ 2 := by
  set S := a * y0 + ∑ i ∈ s, d i * y i + z with hS
  have hS0 : 0 ≤ S := by
    have := sum_nonneg fun i (_ : i ∈ s) => mul_nonneg (hd i) (hy i)
    positivity
  have yg : ∀ y, 0 ≤ y → 3 * (S ^ 2 * y) ≤ 2 * S ^ 3 + y ^ 3 := fun y hy => by
    nlinarith [mul_nonneg (sq_nonneg (S - y)) (by linarith : 0 ≤ 2 * S + y)]
  have e : 3 * S ^ 3 = a * (3 * (S ^ 2 * y0)) + ∑ i ∈ s, d i * (3 * (S ^ 2 * y i)) +
      m * (3 * (S ^ 2 * (z / m))) := by
    have : ∑ i ∈ s, d i * (3 * (S ^ 2 * y i)) = 3 * S ^ 2 * ∑ i ∈ s, d i * y i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]; field_simp
    calc S ^ 3 = S ^ 2 * S := by ring
      _ = S ^ 2 * (a * y0 + ∑ i ∈ s, d i * y i + z) := by rw [← hS]
      _ = _ := by ring
  have f : 3 * S ^ 3 ≤ a * (2 * S ^ 3 + y0 ^ 3) + ∑ i ∈ s, d i * (2 * S ^ 3 + y i ^ 3) +
      m * (2 * S ^ 3 + (z / m) ^ 3) := by
    rw [e]
    have := yg y0 hy0
    have := yg (z / m) (by positivity)
    have : ∑ i ∈ s, d i * (3 * (S ^ 2 * y i)) ≤ ∑ i ∈ s, d i * (2 * S ^ 3 + y i ^ 3) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (yg _ (hy i)) (hd i)
    gcongr
  have g : ∑ i ∈ s, d i * (2 * S ^ 3 + y i ^ 3) =
      2 * S ^ 3 * ∑ i ∈ s, d i + ∑ i ∈ s, d i * y i ^ 3 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hz3 : m * (z / m) ^ 3 = z ^ 3 / m ^ 2 := by field_simp
  have hS3 : 0 ≤ S ^ 3 := by positivity
  rw [g] at f
  nlinarith

lemma soft_sum_abs {k : Fin U → ℕ → ℝ} {x : ℕ → ℝ} {θ : Fin U → ℝ} (hθ : ∀ u, 0 ≤ θ u) (n : ℕ) :
    |∑ u, soft (∑ i ∈ range n, k u i * x i) (θ u)| ≤ ∑ i ∈ range n, (∑ u, |k u i|) * |x i| := by
  calc _ ≤ ∑ u, ∑ i ∈ range n, |k u i| * |x i| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => (soft_abs (hθ u) _).trans
          ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))))
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm

/-- `E(|ε| + V)³`, `ε ~ N(0,v)`. -/
noncomputable def G3 (v : ℝ≥0) (V : ℝ) : ℝ := ∫ e, (|e| + V) ^ 3 ∂(gaussianReal 0 v)

lemma G3_int (v : ℝ≥0) {V : ℝ} (hV : 0 ≤ V) :
    Integrable (fun e : ℝ => (|e| + V) ^ 3) (gaussianReal 0 v) := by
  have h : Integrable (fun e : ℝ => ‖e‖ ^ 3) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 3 (by norm_num)).integrable_norm_pow (by norm_num)
  refine ((h.add (integrable_const (V ^ 3))).const_mul 4).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun e => ?_)
  have := abs_nonneg e
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [mul_nonneg (by positivity : 0 ≤ |e| + V) (sq_nonneg (|e| - V))]

/-- **Third moments.** `E|x_s|³ ≤ E(|ε|+V)³/m³` at all dates, whatever the policy. -/
theorem third {T : ℕ} {a κ Kb m : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {k : Fin U → ℕ → ℝ}
    (hk : ∀ n, ∑ u, ∑ i ∈ range n, |k u i| ≤ Kb) (hm : 0 < m) (hst : a + κ * Kb ≤ 1 - m)
    (hV : 0 ≤ V) (D : Policy Sd U V) {ρ : Measure Sd} [IsProbabilityMeasure ρ] (v : ℝ≥0) : ∀ n i,
    ∫⁻ h, ENNReal.ofReal (|lag T n h i| ^ 3) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal (G3 v V / m ^ 3) := by
  have hmm := cm_meas T a κ k D
  intro n
  induction n with
  | zero => intro i; simp [lag]
  | succ n ih =>
    intro i
    have := law_prob (ρ := ρ) (v := v) hmm n
    have hg : Measurable fun h : Hist Sd n × ℝ => ENNReal.ofReal (|lag T (n + 1) h i| ^ 3) :=
      (((lag_meas T (n + 1) i).abs).pow_const 3).ennreal_ofReal
    rw [lintegral_law hmm n hg]
    by_cases hT : (n + 1) % T = 0
    · simp [lag, hT]
    cases i with
    | succ i =>
      simp only [lag, hT, ite_false, lintegral_const, measure_univ, mul_one]
      exact ih i
    | zero =>
      simp only [lag, hT, ite_false]
      set d : ℕ → ℝ := fun i => κ * ∑ u, |k u i|
      have hd : ∀ i, 0 ≤ d i := fun i => mul_nonneg hκ (sum_nonneg fun _ _ => abs_nonneg _)
      have hds : a + ∑ i ∈ range n, d i ≤ 1 - m := by
        rw [← mul_sum, sum_comm]
        have := mul_le_mul_of_nonneg_left (hk n) hκ
        linarith
      have hG0 : 0 ≤ G3 v V := integral_nonneg fun e => by positivity
      set M := G3 v V / m ^ 3
      have hM0 : 0 ≤ M := by positivity
      have inner : ∀ h, ∫⁻ y, ENNReal.ofReal (|y| ^ 3) ∂(gaussianReal (cm T a κ k D n h) v) ≤
          (ENNReal.ofReal a * ENNReal.ofReal (|lag T n h 0| ^ 3) +
            ∑ i ∈ range n, ENNReal.ofReal (d i) * ENNReal.ofReal (|lag T n h i| ^ 3)) +
            ENNReal.ofReal (G3 v V / m ^ 2) := fun h => by
        rw [shift_int (X := Unit) (g := fun p => ENNReal.ofReal (|p.2| ^ 3)) (by fun_prop) _ ()]
        have hpt : ∀ e : ℝ, ENNReal.ofReal (|cm T a κ k D n h + e| ^ 3) ≤
            (ENNReal.ofReal a * ENNReal.ofReal (|lag T n h 0| ^ 3) +
            ∑ i ∈ range n, ENNReal.ofReal (d i) * ENNReal.ofReal (|lag T n h i| ^ 3)) +
            ENNReal.ofReal ((|e| + V) ^ 3 / m ^ 2) := fun e => by
          have hs : ∑ i ∈ range n, ENNReal.ofReal (d i) * ENNReal.ofReal (|lag T n h i| ^ 3) =
              ENNReal.ofReal (∑ i ∈ range n, d i * |lag T n h i| ^ 3) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hd i) (by positivity)]
            exact sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hd i)).symm
          have hs0 : 0 ≤ ∑ i ∈ range n, d i * |lag T n h i| ^ 3 :=
            sum_nonneg fun i _ => mul_nonneg (hd i) (by positivity)
          rw [hs, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) hs0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (cube_le (range n) ha hd (abs_nonneg _)
            (fun i => abs_nonneg _) (by positivity) hm hds))
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
          have h1 := soft_sum_abs (k := k) (x := lag T n h) (θ := fun u => D.rate n u h)
            (fun u => D.rate_nonneg n u h) n
          have h2 : ∑ i ∈ range n, d i * |lag T n h i| =
              κ * ∑ i ∈ range n, (∑ u, |k u i|) * |lag T n h i| := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [d]; ring
          rw [h2]
          unfold cm
          refine (abs_add_le _ _).trans (le_trans (add_le_add_left ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add_left (le_of_eq (abs_mul _ _)) _))
              (D.probe_ok n h))) _) ?_)
          rw [abs_mul κ, abs_of_nonneg hκ, abs_of_nonneg ha]
          have := mul_le_mul_of_nonneg_left h1 hκ
          linarith
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal ((G3_int v hV).div_const _)
          (Filter.Eventually.of_forall fun e => by positivity), integral_div]
        rfl
      refine (lintegral_mono inner).trans ?_
      have hme : ∀ i, Measurable fun h : Hist Sd n => ENNReal.ofReal (|lag T n h i| ^ 3) :=
        fun i => (((lag_meas T n i).abs).pow_const 3).ennreal_ofReal
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left ((hme 0).const_mul _), lintegral_const_mul _ (hme 0),
        lintegral_finsetSum _ fun i _ => (hme i).const_mul _]
      calc _ ≤ ENNReal.ofReal a * ENNReal.ofReal M +
            ∑ i ∈ range n, ENNReal.ofReal (d i) * ENNReal.ofReal M +
            ENNReal.ofReal (G3 v V / m ^ 2) := by
            gcongr with i _
            · exact ih 0
            · rw [lintegral_const_mul _ (hme i)]; gcongr; exact ih i
        _ = ENNReal.ofReal (a * M + (∑ i ∈ range n, d i) * M + G3 v V / m ^ 2) := by
            rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hd i, ← ENNReal.ofReal_mul ha,
              ← ENNReal.ofReal_mul (sum_nonneg fun i _ => hd i), ← ENNReal.ofReal_add,
              ← ENNReal.ofReal_add]
            all_goals have := sum_nonneg fun i (_ : i ∈ range n) => hd i
            all_goals positivity
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have e : G3 v V / m ^ 2 = m * M := by simp only [M]; field_simp
            rw [e]
            nlinarith [mul_le_mul_of_nonneg_right hds hM0]
end Pol

section Info
variable {Sd : Type} [MeasurableSpace Sd] {U : ℕ} {V : ℝ}

/-- `𝓡 = Σ_{i≥0} 2^{-(i+1)} |x_{t-2-i}|`, a function of the history before the last pricing error. -/
noncomputable def RR (T n : ℕ) (h : Hist Sd n) : ℝ :=
  ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) * |lag T n h i|

omit [MeasurableSpace Sd] in
lemma RR_nonneg (T n : ℕ) (h : Hist Sd n) : 0 ≤ RR T n h :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (abs_nonneg _)

lemma half_sum (n : ℕ) : ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma RR_meas (T n : ℕ) : Measurable (RR (Sd := Sd) T n) :=
  Finset.measurable_sum _ fun i _ => ((lag_meas T n i).abs).const_mul _

lemma RR_third {T : ℕ} {μ : ∀ n, Measure (Hist Sd n)} {M : ℝ} (hM : 0 ≤ M)
    (h3 : ∀ n i, ∫⁻ h, ENNReal.ofReal (|lag T n h i| ^ 3) ∂(μ n) ≤ ENNReal.ofReal M) (n : ℕ) :
    ∫⁻ h, ENNReal.ofReal (RR T n h ^ 3) ∂(μ n) ≤ ENNReal.ofReal M := by
  have hd : ∀ i : ℕ, (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := fun i => by positivity
  have hpt : ∀ h : Hist Sd n, ENNReal.ofReal (RR T n h ^ 3) ≤
      ∑ i ∈ range n, ENNReal.ofReal ((1 / 2) ^ (i + 1)) * ENNReal.ofReal (|lag T n h i| ^ 3) :=
    fun h => by
      have := cube_le (range n) (d := fun i => (1 / 2 : ℝ) ^ (i + 1)) (y := fun i => |lag T n h i|)
        (a := 0) (y0 := 0) (z := 0) (m := (1 / 2) ^ n) le_rfl hd le_rfl (fun i => abs_nonneg _) le_rfl
        (by positivity) (by rw [half_sum, zero_add])
      simp only [zero_mul, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div] at this
      refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hd i) (by positivity)]
      exact sum_congr rfl fun i _ => ENNReal.ofReal_mul (hd i)
  have hme : ∀ i, Measurable fun h : Hist Sd n => ENNReal.ofReal (|lag T n h i| ^ 3) :=
    fun i => (((lag_meas T n i).abs).pow_const 3).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => (hme i).const_mul _]
  calc _ ≤ ∑ i ∈ range n, ENNReal.ofReal ((1 / 2) ^ (i + 1)) * ENNReal.ofReal M := by
        gcongr with i _; rw [lintegral_const_mul _ (hme i)]; gcongr; exact h3 n i
    _ = ENNReal.ofReal ((1 - (1 / 2) ^ n) * M) := by
        rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hd i, half_sum,
          ← ENNReal.ofReal_mul (by rw [← half_sum]; exact sum_nonneg fun i _ => hd i)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n])

/-- How close two families of kernels are: `k₀` common, all within `δp 2^{-j}` of one of them, each
within `δo 2^{-j}` of its image, sums within `δt 2^{-j}`. -/
structure Near (k k' : Fin U → ℕ → ℝ) (u0 : Fin U) (k0 δp δo δt : ℝ) : Prop where
  z : ∀ u, k u 0 = k0
  z' : ∀ u, k' u 0 = k0
  p : ∀ u j, |k u j - k u0 j| ≤ δp * (1 / 2) ^ j
  p' : ∀ u j, |k' u j - k u0 j| ≤ δp * (1 / 2) ^ j
  o : ∀ u j, |k u j - k' u j| ≤ δo * (1 / 2) ^ j
  t : ∀ j, |∑ u, k u j - ∑ u, k' u j| ≤ δt * (1 / 2) ^ j

omit [MeasurableSpace Sd] in
lemma lag_flow {T n : ℕ} (d : ℕ → ℝ) (h : Hist Sd n) {δ : ℝ} (hd : ∀ j, |d j| ≤ δ * (1 / 2) ^ j) :
    |∑ i ∈ range n, d (i + 1) * lag T n h i| ≤ δ * RR T n h := by
  unfold RR
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)

variable {T : ℕ} {a κ : ℝ} {k k' : Fin U → ℕ → ℝ} {u0 : Fin U} {k0 δp δo δt M : ℝ} {v : ℝ≥0}
  {ρ : Measure Sd} [IsProbabilityMeasure ρ]

/-- Any policy, rates may react and differ across units: the information of one date is of order
`δo²`. -/
theorem date_any (hN : Near k k' u0 k0 δp δo δt) (hM : 0 ≤ M) (D : Policy Sd U V)
    (h3 : ∀ n i, ∫⁻ h, ENNReal.ofReal (|lag T n h i| ^ 3) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal M) (n : ℕ) :
    ∫⁻ h, ENNReal.ofReal ((cm T a κ k D n h - cm T a κ k' D n h) ^ 2) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal (κ ^ 2 * (U * δo) ^ 2 * (1 + M)) := by
  have hmm := cm_meas T a κ k D
  have hδ : 0 ≤ δo := by simpa using (abs_nonneg _).trans (hN.o u0 0)
  cases n with
  | zero => simp [cm, lag]
  | succ n =>
    have := law_prob (ρ := ρ) (v := v) hmm n
    have hg : Measurable fun h : Hist Sd n × ℝ =>
        ENNReal.ofReal ((cm T a κ k D (n + 1) h - cm T a κ k' D (n + 1) h) ^ 2) :=
      (((cm_meas T a κ k D (n + 1)).sub (cm_meas T a κ k' D (n + 1))).pow_const 2).ennreal_ofReal
    rw [lintegral_law hmm n hg]
    have inner : ∀ h : Hist Sd n, ∫⁻ y, ENNReal.ofReal
        ((cm T a κ k D (n + 1) (h, y) - cm T a κ k' D (n + 1) (h, y)) ^ 2)
          ∂(gaussianReal (cm T a κ k D n h) v) ≤
        ENNReal.ofReal (κ ^ 2 * (U * δo) ^ 2) * (1 + ENNReal.ofReal (RR T n h ^ 3)) := fun h => by
      have hR := RR_nonneg T n h
      calc _ ≤ ∫⁻ _y, ENNReal.ofReal (κ ^ 2 * (U * δo) ^ 2) * (1 + ENNReal.ofReal (RR T n h ^ 3))
            ∂(gaussianReal (cm T a κ k D n h) v) := lintegral_mono fun y => ?_
        _ = _ := by simp
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hT : (n + 1) % T = 0
      · simp only [cm, lag, hT, ite_true, mul_zero, sum_const_zero, sub_self]
        simp; positivity
      have e : cm T a κ k D (n + 1) (h, y) - cm T a κ k' D (n + 1) (h, y) = κ * ∑ u,
          (soft (∑ i ∈ range (n + 1), k u i * lag T (n + 1) (h, y) i) (D.rate (n + 1) u (h, y)) -
           soft (∑ i ∈ range (n + 1), k' u i * lag T (n + 1) (h, y) i) (D.rate (n + 1) u (h, y))) := by
        unfold cm; rw [sum_sub_distrib]; ring
      have b : |∑ u,
          (soft (∑ i ∈ range (n + 1), k u i * lag T (n + 1) (h, y) i) (D.rate (n + 1) u (h, y)) -
           soft (∑ i ∈ range (n + 1), k' u i * lag T (n + 1) (h, y) i) (D.rate (n + 1) u (h, y)))|
          ≤ U * (δo * RR T n h) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _u : Fin U, δo * RR T n h := sum_le_sum fun u _ => ?_
          _ = _ := by simp
        refine (soft_lip (D.rate_nonneg _ _ _) _ _).trans ?_
        rw [← sum_sub_distrib, sum_range_succ']
        simp only [← sub_mul, hN.z, hN.z', sub_self, add_zero]
        simp only [lag, hT, ite_false]
        exact lag_flow (fun j => k u j - k' u j) h (hN.o u)
      have hR2 : RR T n h ^ 2 ≤ 1 + RR T n h ^ 3 := by nlinarith [sq_nonneg (RR T n h - 1)]
      rw [e, mul_pow, ← sq_abs (∑ u, _)]
      calc _ ≤ κ ^ 2 * (U * (δo * RR T n h)) ^ 2 := by gcongr
        _ = κ ^ 2 * (U * δo) ^ 2 * RR T n h ^ 2 := by ring
        _ ≤ _ := by gcongr
    refine (lintegral_mono inner).trans ?_
    have hme : Measurable fun h : Hist Sd n => ENNReal.ofReal (RR T n h ^ 3) :=
      ((RR_meas T n).pow_const 3).ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_one, measure_univ, ENNReal.ofReal_mul (q := 1 + M) (by positivity),
      ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
    gcongr
    exact RR_third hM h3 n

/-- **The information of one date under a `J`-menu** is of order `δt² + J δp δo²`. -/
theorem date_menu (hN : Near k k' u0 k0 δp δo δt) (hk0 : 0 < k0) (hv : v ≠ 0) (hM : 0 ≤ M)
    {J : ℕ} (D : Policy Sd U V) (hD : Menu J D)
    (h3 : ∀ n i, ∫⁻ h, ENNReal.ofReal (|lag T n h i| ^ 3) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal M) (n : ℕ) :
    ∫⁻ h, ENNReal.ofReal ((cm T a κ k D n h - cm T a κ k' D n h) ^ 2) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal (κ ^ 2 * (δt ^ 2 + J * (4 * δp / (k0 * √(2 * Real.pi * v))) * (U * δo) ^ 2) *
        (1 + M)) := by
  have hmm := cm_meas T a κ k D
  have hδ : 0 ≤ δo := by simpa using (abs_nonneg _).trans (hN.o u0 0)
  have hδp : 0 ≤ δp := by simpa using (abs_nonneg _).trans (hN.p u0 0)
  set X := κ ^ 2 * (δt ^ 2 + J * (4 * δp / (k0 * √(2 * Real.pi * v))) * (U * δo) ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  cases n with
  | zero => simp [cm, lag]
  | succ n =>
    have := law_prob (ρ := ρ) (v := v) hmm n
    have hg : Measurable fun h : Hist Sd n × ℝ =>
        ENNReal.ofReal ((cm T a κ k D (n + 1) h - cm T a κ k' D (n + 1) h) ^ 2) :=
      (((cm_meas T a κ k D (n + 1)).sub (cm_meas T a κ k' D (n + 1))).pow_const 2).ennreal_ofReal
    rw [lintegral_law hmm n hg]
    have inner : ∀ h : Hist Sd n, ∫⁻ y, ENNReal.ofReal
        ((cm T a κ k D (n + 1) (h, y) - cm T a κ k' D (n + 1) (h, y)) ^ 2)
          ∂(gaussianReal (cm T a κ k D n h) v) ≤
        ENNReal.ofReal X * (1 + ENNReal.ofReal (RR T n h ^ 3)) := fun h => by
      have hR := RR_nonneg T n h
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      by_cases hT : (n + 1) % T = 0
      · simp only [cm, lag, hT, ite_true, mul_zero, sum_const_zero, sub_self]
        simp
      obtain ⟨t, ht⟩ := hD.2 n h
      set c : Fin U → ℝ := fun u => ∑ i ∈ range n, k u (i + 1) * lag T n h i
      set c' : Fin U → ℝ := fun u => ∑ i ∈ range n, k' u (i + 1) * lag T n h i
      have e : ∀ y, cm T a κ k D (n + 1) (h, y) - cm T a κ k' D (n + 1) (h, y) = κ *
          (∑ u, soft (k0 * y + c u) (D.rate (n + 1) u0 (h, y)) -
            ∑ u, soft (k0 * y + c' u) (D.rate (n + 1) u0 (h, y))) := fun y => by
        have q : ∀ (g : Fin U → ℕ → ℝ), (∀ u, g u 0 = k0) → ∀ u,
            soft (∑ i ∈ range (n + 1), g u i * lag T (n + 1) (h, y) i) (D.rate (n + 1) u (h, y)) =
            soft (k0 * y + ∑ i ∈ range n, g u (i + 1) * lag T n h i) (D.rate (n + 1) u0 (h, y)) := by
          intro g hg u
          rw [hD.1 (n + 1) u u0 (h, y), sum_range_succ', hg u]
          simp only [lag, hT, ite_false]
          rw [add_comm]
        unfold cm
        rw [sum_congr rfl fun u _ => q k hN.z u, sum_congr rfl fun u _ => q k' hN.z' u]
        ring
      have df : ∀ (g g' : ℕ → ℝ), ∑ i ∈ range n, g (i + 1) * lag T n h i -
          ∑ i ∈ range n, g' (i + 1) * lag T n h i =
          ∑ i ∈ range n, (g (i + 1) - g' (i + 1)) * lag T n h i := fun g g' => by
        rw [← sum_sub_distrib]; simp only [sub_mul]
      have hw := window_info hv (cm T a κ k D n h) (k0 := k0) (δ := δp * RR T n h)
        (B := δo * RR T n h) (A := δt * RR T n h) hk0 u0 (c := c) (c' := c')
        (fun u => by
          simp only [c]; rw [df]; exact lag_flow (fun j => k u j - k u0 j) h (hN.p u))
        (fun u => by
          simp only [c, c']; rw [df]; exact lag_flow (fun j => k' u j - k u0 j) h (hN.p' u))
        (fun u => by
          simp only [c, c']; rw [df]; exact lag_flow (fun j => k u j - k' u j) h (hN.o u))
        (by
          have : ∀ g : Fin U → ℕ → ℝ, ∑ u, ∑ i ∈ range n, g u (i + 1) * lag T n h i =
              ∑ i ∈ range n, (∑ u, g u (i + 1)) * lag T n h i := fun g => by
            rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
          simp only [c, c']; rw [this, this, df (fun j => ∑ u, k u j) (fun j => ∑ u, k' u j)]
          exact lag_flow (fun j => ∑ u, k u j - ∑ u, k' u j) h hN.t)
        t (θ := fun y => D.rate (n + 1) u0 (h, y)) (fun y => D.rate_nonneg _ _ _) (fun y => ht y u0)
      have hR2 : RR T n h ^ 2 ≤ 1 + RR T n h ^ 3 := by nlinarith [sq_nonneg (RR T n h - 1)]
      have hR3 : RR T n h ^ 3 ≤ 1 + RR T n h ^ 3 := by linarith
      refine (le_of_eq (lintegral_congr fun y => by
        rw [e, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)])).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hw _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hX, Fintype.card_fin]
      set s := k0 * √(2 * Real.pi * v)
      have hs : 0 ≤ s := by positivity
      calc _ = κ ^ 2 * (δt ^ 2 * RR T n h ^ 2 +
            J * (4 * δp / s) * (U * δo) ^ 2 * RR T n h ^ 3) := by ring
        _ ≤ κ ^ 2 * (δt ^ 2 * (1 + RR T n h ^ 3) +
            J * (4 * δp / s) * (U * δo) ^ 2 * (1 + RR T n h ^ 3)) := by gcongr
        _ = _ := by ring
    refine (lintegral_mono inner).trans ?_
    have hme : Measurable fun h : Hist Sd n => ENNReal.ofReal (RR T n h ^ 3) :=
      ((RR_meas T n).pow_const 3).ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_one, measure_univ, ENNReal.ofReal_mul (q := 1 + M) (by positivity),
      ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
    gcongr
    exact RR_third hM h3 n

/-- Chain rule: `n` dates with at most `B` each. -/
theorem kl_dates (hv : v ≠ 0) (D : Policy Sd U V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, ∫⁻ h, ENNReal.ofReal ((cm T a κ k D n h - cm T a κ k' D n h) ^ 2)
      ∂(law ρ v (cm T a κ k D) n) ≤ ENNReal.ofReal B) (n : ℕ) :
    Integrable (llrS v (cm T a κ k D) (cm T a κ k' D) n) (law ρ v (cm T a κ k D) n) ∧
    ∫ h, llrS v (cm T a κ k D) (cm T a κ k' D) n h ∂(law ρ v (cm T a κ k D) n) ≤ n * (B / (2 * v)) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have hmm := cm_meas T a κ k D
  have hmm' := cm_meas T a κ k' D
  have hgm : ∀ i, Measurable fun h => cm T a κ k D i h - cm T a κ k' D i h :=
    fun i => (hmm i).sub (hmm' i)
  have hi : ∀ i, Integrable (fun h => (cm T a κ k D i h - cm T a κ k' D i h) ^ 2)
      (law ρ v (cm T a κ k D) i) := fun i =>
    (lintegral_ofReal_ne_top_iff_integrable ((hgm i).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => sq_nonneg _)).1 ((h i).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨h1, h2⟩ := V77Cons.kl_sum (ρ := ρ) hv hmm hmm' (fun i =>
    (memLp_two_iff_integrable_sq (hgm i).aestronglyMeasurable).2 (hi i)) n
  refine ⟨h1, ?_⟩
  rw [h2]
  calc _ ≤ ∑ _i ∈ range n, B / (2 * v) := sum_le_sum fun i _ => by
        gcongr
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun h => sq_nonneg _)
          ((hgm i).pow_const 2).aestronglyMeasurable]
        exact ENNReal.toReal_le_of_le_ofReal hB (h i)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
end Info

/-! ### From kinks to populations -/
section Pop
variable {U K np no nt Ub : ℕ}

/-- `U` units, unit `u` with mass `Wu` and shape the image of `Σ w_i δ_{r_i}` under `r ↦ h r`; the other
`Ub - U` units are empty. -/
noncomputable def pop (r w : Fin U → Fin K → ℝ) (Wu h : ℝ) (i : Fin Ub) : Measure ℝ :=
  if hi : (i : ℕ) < U then atoms (fun a => h * r ⟨i, hi⟩ a) (fun a => Wu * w ⟨i, hi⟩ a) else 0

variable {r w : Fin U → Fin K → ℝ} {Wu h R0 : ℝ}

lemma pop_fin (i : Fin Ub) : IsFiniteMeasure (pop r w Wu h i) := by
  unfold pop; split_ifs
  · exact atoms_fin _ _
  · infer_instance

lemma pop_sum (hU : U ≤ Ub) (F : (ℕ → ℝ) → ℝ) (hF : F (fun _ => 0) = 0) :
    ∑ i : Fin Ub, F (ker (pop r w Wu h i)) =
      ∑ u : Fin U, F (ker (atoms (fun a => h * r u a) (fun a => Wu * w u a))) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hU) (Fin.castLE_injective hU) _ _ (fun i hi => ?_)
    fun u => ?_
  · have : ¬ (i : ℕ) < U := fun h => hi ⟨⟨i, h⟩, by ext; rfl⟩
    have e : ker (pop r w Wu h i) = fun _ => 0 := by funext j; simp [pop, this, ker]
    rw [e, hF]
  · have : ((Fin.castLE hU u : Fin Ub) : ℕ) < U := u.2
    simp only [pop, this, dite_true]; rfl

lemma ker_atoms (hWu : 0 ≤ Wu) (hw : ∀ u i, 0 ≤ w u i) (u : Fin U) (j : ℕ) :
    ker (atoms (fun a => h * r u a) (fun a => Wu * w u a)) j = Wu * h ^ j * mo (r u) (w u) j := by
  unfold ker mo
  rw [integral_atoms fun i => mul_nonneg hWu (hw u i), mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_pow]; ring

lemma pop_in (hU : U ≤ Ub) (hWu : 0 ≤ Wu) (hh : 0 ≤ h) (hr : ∀ u i, 0 ≤ r u i ∧ r u i ≤ R0)
    (hw : ∀ u i, 0 ≤ w u i) (one : ∀ u, ∑ i, w u i = 1) {R W : ℝ} (hR : h * R0 ≤ R) (hR0 : 0 ≤ R)
    (hW : U * Wu ≤ W) : InPop K W R (pop r w Wu h : Fin Ub → Measure ℝ) := by
  refine ⟨fun i a => if hi : (i : ℕ) < U then h * r ⟨i, hi⟩ a else 0,
    fun i a => if hi : (i : ℕ) < U then Wu * w ⟨i, hi⟩ a else 0, fun i a => ?_, fun i a => ?_, ?_,
    fun i => ?_⟩
  · beta_reduce; split_ifs with hi
    · exact ⟨mul_nonneg hh (hr _ _).1, (mul_le_mul_of_nonneg_left (hr _ _).2 hh).trans hR⟩
    · exact ⟨le_rfl, hR0⟩
  · beta_reduce; split_ifs with hi
    · exact mul_nonneg hWu (hw _ _)
    · exact le_rfl
  · refine le_trans (le_of_eq ?_) hW
    have : ∑ u : Fin U, ∑ a, Wu * w u a = U * Wu := by simp [← mul_sum, one]
    rw [← this]; symm
    refine Fintype.sum_of_injective (Fin.castLE hU) (Fin.castLE_injective hU) _ _ (fun i hi => ?_)
      fun u => ?_
    · have : ¬ (i : ℕ) < U := fun h => hi ⟨⟨i, h⟩, by ext; rfl⟩
      simp [this]
    · have : ((Fin.castLE hU u : Fin Ub) : ℕ) < U := u.2
      simp only [this, dite_true]; rfl
  · by_cases hi : (i : ℕ) < U
    · simp only [pop, hi, dite_true]
    · simp [pop, hi, atoms]

/-- Total mass of unit `i`. -/
lemma pop_mass (hWu : 0 ≤ Wu) (hw : ∀ u i, 0 ≤ w u i) (one : ∀ u, ∑ i, w u i = 1) (i : Fin Ub) :
    pop r w Wu h i = 0 ∨ ker (pop r w Wu h i) 0 = Wu := by
  by_cases hi : (i : ℕ) < U
  · right
    have e : pop r w Wu h i = atoms (fun a => h * r ⟨i, hi⟩ a) (fun a => Wu * w ⟨i, hi⟩ a) := by
      simp [pop, hi]
    rw [e, ker_atoms hWu hw]; simp [mo, one]
  · left; simp [pop, hi]

/-- Moments that agree below order `n` give kernels of images under `r ↦ h r` that differ by
`O(h^n 2^{-j})`: the deterministic step from matched moments to flows. -/
lemma kernel_scale {m m' : ℕ → ℝ} {n : ℕ} (hWu : 0 ≤ Wu) (hh : 0 ≤ h) (hR0 : 0 ≤ R0)
    (hs : h * R0 ≤ 1 / 2) {B : ℝ} (hB : 0 ≤ B) (hm : ∀ j < n, m j = m' j)
    (hb : ∀ j, |m j - m' j| ≤ B * R0 ^ j) (j : ℕ) :
    |Wu * h ^ j * m j - Wu * h ^ j * m' j| ≤ Wu * B * (2 * R0) ^ n * h ^ n * (1 / 2) ^ j := by
  by_cases hj : j < n
  · rw [hm j hj, sub_self, abs_zero]; positivity
  · push Not at hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ Wu * h ^ (n + i) * (B * R0 ^ (n + i)) := by gcongr; exact hb _
      _ = Wu * B * R0 ^ n * h ^ n * (h * R0) ^ i := by rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ Wu * B * R0 ^ n * h ^ n * (1 / 2) ^ i := by gcongr
      _ = _ := by
        rw [mul_pow, pow_add (1 / 2 : ℝ)]
        have : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
        calc _ = Wu * B * R0 ^ n * h ^ n * (1 / 2) ^ i * (2 ^ n * (1 / 2) ^ n) := by
              rw [this, mul_one]
          _ = _ := by ring

lemma mo_bd {r w : Fin K → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R0) (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (j : ℕ) : 0 ≤ mo r w j ∧ mo r w j ≤ R0 ^ j := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hr i).1 _), ?_⟩
  calc mo r w j ≤ ∑ i, w i * R0 ^ j := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).1 (hr i).2 j) (hw i)
    _ = _ := by rw [← sum_mul, one, one_mul]

/-- The kernels of the two scaled populations are near, with `δ = C₁ h^{np}, C₁ h^{no}, C₁ h^{nt}`. -/
theorem kinks_near (P : Kinks U K np no nt) (hP : 0 < P.R) (u0 : Fin U) (hWu : 0 ≤ Wu) (hh : 0 ≤ h)
    (hs : h * P.R ≤ 1 / 2) :
    Near (fun u => ker (atoms (fun a => h * P.r u a) (fun a => Wu * P.w u a)))
      (fun u => ker (atoms (fun a => h * P.r' u a) (fun a => Wu * P.w' u a))) u0 Wu
      (Wu * 1 * (2 * P.R) ^ np * h ^ np) (Wu * 1 * (2 * P.R) ^ no * h ^ no)
      (Wu * U * (2 * P.R) ^ nt * h ^ nt) := by
  have b := fun u => mo_bd (P.hr u) (P.hw u) (P.one u)
  have b' := fun u => mo_bd (P.hr' u) (P.hw' u) (P.one' u)
  have d : ∀ {x y z : ℝ}, 0 ≤ x ∧ x ≤ z → 0 ≤ y ∧ y ≤ z → |x - y| ≤ 1 * z := fun hx hy => by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_, fun u j => ?_, fun j => ?_⟩
  · rw [ker_atoms hWu P.hw]; simp [mo, P.one]
  · rw [ker_atoms hWu P.hw']; simp [mo, P.one']
  · rw [ker_atoms hWu P.hw, ker_atoms hWu P.hw]
    exact kernel_scale hWu hh hP.le hs zero_le_one (fun j hj => (P.pair j hj u u0).1)
      (fun j => d (b u j) (b u0 j)) j
  · rw [ker_atoms hWu P.hw, ker_atoms hWu P.hw']
    exact kernel_scale hWu hh hP.le hs zero_le_one (fun j hj => (P.pair j hj u0 u).2.symm)
      (fun j => d (b' u j) (b u0 j)) j
  · rw [ker_atoms hWu P.hw, ker_atoms hWu P.hw']
    exact kernel_scale hWu hh hP.le hs zero_le_one (fun j hj => P.own j hj u)
      (fun j => d (b u j) (b' u j)) j
  · simp only [ker_atoms hWu P.hw, ker_atoms hWu P.hw']
    rw [← mul_sum, ← mul_sum]
    refine kernel_scale (m := fun j => ∑ u, mo (P.r u) (P.w u) j)
      (m' := fun j => ∑ u, mo (P.r' u) (P.w' u) j) hWu hh hP.le hs (Nat.cast_nonneg U)
      (fun j hj => P.tot j hj) (fun j => ?_) j
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _u : Fin U, 1 * P.R ^ j := sum_le_sum fun u _ => d (b u j) (b' u j)
      _ = _ := by simp

/-- One unit against one unit: a moment that differs keeps the images at distance `≥ c h`. -/
lemma dist_one {r w r' w' : Fin K → ℝ} (hR0 : 0 < R0) (hWu : 0 < Wu) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R0)
    (hr' : ∀ i, 0 ≤ r' i ∧ r' i ≤ R0) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) {j : ℕ}
    (hne : mo r w j ≠ mo r' w' j) : ∃ c > 0, ∀ h, 0 < h → h ≤ 1 →
      c * h ≤ rho (atoms (fun a => h * r a) (fun a => Wu * w a))
        (atoms (fun a => h * r' a) (fun a => Wu * w' a)) := by
  set L := 1 + j * R0 ^ (j - 1) + R0 ^ j with hL
  have hL0 : 0 < L := by positivity
  refine ⟨Wu * |mo r w j - mo r' w' j| / L, by
    have := abs_pos.2 (sub_ne_zero.2 hne); positivity, fun h hh hh1 => ?_⟩
  set cl : ℝ → ℝ := fun x => max 0 (min x R0)
  have cl0 : ∀ x, 0 ≤ cl x := fun x => le_max_left _ _
  have cl1 : ∀ x, cl x ≤ R0 := fun x => max_le hR0.le (min_le_right _ _)
  have clL : ∀ x y, |cl x - cl y| ≤ |x - y| := fun x y => by
    refine (abs_max_sub_max_le_max 0 (min x R0) 0 (min y R0)).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max x R0 y R0).trans ?_)
    rw [sub_self, abs_zero]; exact max_le le_rfl (abs_nonneg _)
  have clid : ∀ x, 0 ≤ x → x ≤ R0 → cl x = x := fun x h0 h1 => by
    simp only [cl]; rw [min_eq_left h1, max_eq_right h0]
  set f : ℝ → ℝ := fun x => h / L * cl (x / h) ^ j with hf
  have hA : Adm f := by
    constructor
    · intro x
      rw [hf]; beta_reduce
      rw [abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (cl0 _) _)), div_mul_eq_mul_div,
        div_le_one hL0]
      have h1 : cl (x / h) ^ j ≤ R0 ^ j := pow_le_pow_left₀ (cl0 _) (cl1 _) j
      have h2 : 0 ≤ cl (x / h) ^ j := pow_nonneg (cl0 _) _
      have h3 : (0 : ℝ) ≤ j * R0 ^ (j - 1) := by positivity
      nlinarith
    · intro x y
      rw [hf]; beta_reduce
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have h1 := abs_pow_sub_pow_le (cl (x / h)) (cl (y / h)) j
      have h2 : max |cl (x / h)| |cl (y / h)| ^ (j - 1) ≤ R0 ^ (j - 1) := by
        refine pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) ?_ _
        rw [abs_of_nonneg (cl0 _), abs_of_nonneg (cl0 _)]; exact max_le (cl1 _) (cl1 _)
      have h3 : |cl (x / h) - cl (y / h)| ≤ |x - y| / h := by
        refine (clL _ _).trans (le_of_eq ?_)
        rw [← sub_div, abs_div, abs_of_pos hh]
      calc _ ≤ h / L * (|x - y| / h * j * R0 ^ (j - 1)) := by
            gcongr; exact h1.trans (by gcongr)
        _ = |x - y| * (j * R0 ^ (j - 1) / L) := by field_simp
        _ ≤ |x - y| * 1 := by
            gcongr; rw [div_le_one hL0, hL]; linarith [pow_pos hR0 j]
        _ = _ := mul_one _
  have hA' : Adm fun x => -f x := ⟨fun x => by rw [abs_neg]; exact hA.1 x, fun x y => by
    rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hA.2 x y⟩
  have ev : ∀ (q p : Fin K → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ R0) → (∀ i, 0 ≤ p i) →
      ∫ x, f x ∂(atoms (fun a => h * q a) (fun a => Wu * p a)) = Wu * h / L * mo q p j := by
    intro q p hq hp
    rw [integral_atoms fun i => mul_nonneg hWu.le (hp i)]
    unfold mo; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hf]
    rw [mul_div_cancel_left₀ _ hh.ne', clid _ (hq i).1 (hq i).2]; ring
  have f1 : IsFiniteMeasure (atoms (fun a => h * r a) (fun a => Wu * w a)) := atoms_fin _ _
  have f2 : IsFiniteMeasure (atoms (fun a => h * r' a) (fun a => Wu * w' a)) := atoms_fin _ _
  have g1 := le_rho_fin (μ := atoms (fun a => h * r a) (fun a => Wu * w a))
    (ν := atoms (fun a => h * r' a) (fun a => Wu * w' a)) hA
  have g2 := le_rho_fin (μ := atoms (fun a => h * r a) (fun a => Wu * w a))
    (ν := atoms (fun a => h * r' a) (fun a => Wu * w' a)) hA'
  rw [integral_neg, integral_neg] at g2
  rw [ev r w hr hw, ev r' w' hr' hw'] at g1 g2
  have : Wu * |mo r w j - mo r' w' j| / L * h =
      |Wu * h / L * mo r w j - Wu * h / L * mo r' w' j| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Wu * h / L)]; ring
  rw [this, abs_le']
  constructor <;> linarith

/-- The two populations are at distance `≥ c h`: unit `0` of the first is far from every unit of the
second, empty ones included. -/
lemma kinks_dist (P : Kinks U K np no nt) (hP : 0 < P.R) (hU : 0 < U) (hUb : U ≤ Ub) (hWu : 0 < Wu) :
    ∃ c > 0, ∀ h, 0 < h → h ≤ 1 → ∀ i : Fin Ub,
      c * h ≤ rho (pop P.r P.w Wu h (⟨0, hU.trans_le hUb⟩ : Fin Ub)) (pop P.r' P.w' Wu h i) := by
  have : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  choose j hj using P.ne ⟨0, hU⟩
  choose c hc hc' using fun v => dist_one hP hWu (P.hr ⟨0, hU⟩) (P.hr' v) (P.hw ⟨0, hU⟩) (P.hw' v) (hj v)
  obtain ⟨v0, hv0⟩ := Finite.exists_min c
  refine ⟨min (c v0) Wu, lt_min (hc v0) hWu, fun h hh hh1 i => ?_⟩
  have e0 : pop P.r P.w Wu h (⟨0, hU.trans_le hUb⟩ : Fin Ub) =
      atoms (fun a => h * P.r ⟨0, hU⟩ a) (fun a => Wu * P.w ⟨0, hU⟩ a) := by simp [pop, hU]
  by_cases hi : (i : ℕ) < U
  · have e1 : pop P.r' P.w' Wu h i =
        atoms (fun a => h * P.r' ⟨i, hi⟩ a) (fun a => Wu * P.w' ⟨i, hi⟩ a) := by simp [pop, hi]
    rw [e0, e1]
    refine le_trans ?_ (hc' ⟨i, hi⟩ h hh hh1)
    gcongr; exact (min_le_left _ _).trans (hv0 _)
  · have e1 : pop P.r' P.w' Wu h i = 0 := by simp [pop, hi]
    rw [e1]
    have f0 := pop_fin (r := P.r) (w := P.w) (Wu := Wu) (h := h) (⟨0, hU.trans_le hUb⟩ : Fin Ub)
    have b := le_rho_fin (μ := pop P.r P.w Wu h (⟨0, hU.trans_le hUb⟩ : Fin Ub)) (ν := 0)
      (f := fun _ => (1 : ℝ)) ⟨by simp, by simp⟩
    have m : ∫ _x, (1 : ℝ) ∂(pop P.r P.w Wu h (⟨0, hU.trans_le hUb⟩ : Fin Ub)) = Wu := by
      have := ker_atoms (h := h) (r := P.r) hWu.le P.hw ⟨0, hU⟩ 0
      rw [e0]; simpa [ker, mo, P.one] using this
    rw [m, integral_zero_measure, sub_zero] at b
    refine le_trans ?_ b
    calc _ ≤ Wu * 1 := by gcongr; exact min_le_right _ _
      _ = _ := mul_one _

/-- An estimate cannot be within `ε` of two populations when one unit of the first is further than
`2ε` from every unit of the second. -/
lemma apart {ε : ℝ} (hU : 1 ≤ U) {Q P P' : Fin U → Measure ℝ} (hQ : ∀ u, IsFiniteMeasure (Q u))
    (hP : ∀ u, IsFiniteMeasure (P u)) (hP' : ∀ u, IsFiniteMeasure (P' u)) (u0 : Fin U)
    (hd : ∀ i, 2 * ε < rho (P u0) (P' i)) (h1 : dPop Q P ≤ ε) (h0 : dPop Q P' ≤ ε) : False := by
  obtain ⟨σ, hσ⟩ := (dPop_le_iff hU).1 h1
  obtain ⟨τ, hτ⟩ := (dPop_le_iff hU).1 h0
  have a1 := hσ (σ.symm u0)
  have a0 := hτ (σ.symm u0)
  rw [Equiv.apply_symm_apply] at a1
  have := hQ (σ.symm u0)
  have := hP u0
  have := hP' (τ (σ.symm u0))
  refine absurd (rho_le fun f hf => ?_) (not_le.2 (hd (τ (σ.symm u0))))
  have hf' : Adm fun x => -f x := ⟨fun x => by rw [abs_neg]; exact hf.1 x, fun x y => by
    rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hf.2 x y⟩
  have b1 := (le_rho_fin hf').trans a1
  have b0 := (le_rho_fin hf).trans a0
  rw [integral_neg, integral_neg] at b1
  linarith
end Pop

/-- **From matched moments to information.** Kinks with matching orders `np`, `no`, `nt`, scaled by `h`:
under a `J`-menu one date carries information of order `h^{2nt} + J h^{2no+np}`.  The first term is the
one of the sums (moments that agree through order `m = nt - 1` give `h^{2(m+1)}`), the second is the
probability `J h^{np}` that a rate falls among the kinks times the squared gap of single flows. -/
theorem info_order {U K np no nt J T n : ℕ} {V a κ M Wu h : ℝ} {v : ℝ≥0} {Sd : Type}
    [MeasurableSpace Sd] {ρ : Measure Sd} [IsProbabilityMeasure ρ] (P : Kinks U K np no nt)
    (hP : 0 < P.R) (u0 : Fin U) (hWu : 0 < Wu) (hh : 0 ≤ h) (hs : h * P.R ≤ 1 / 2) (hv : v ≠ 0)
    (hM : 0 ≤ M) {k k' : Fin U → ℕ → ℝ}
    (hk : k = fun u => ker (atoms (fun a => h * P.r u a) (fun a => Wu * P.w u a)))
    (hk' : k' = fun u => ker (atoms (fun a => h * P.r' u a) (fun a => Wu * P.w' u a)))
    (D : Policy Sd U V) (hD : Menu J D)
    (h3 : ∀ n i, ∫⁻ g, ENNReal.ofReal (|lag T n g i| ^ 3) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal M) :
    ∫⁻ g, ENNReal.ofReal ((cm T a κ k D n g - cm T a κ k' D n g) ^ 2) ∂(law ρ v (cm T a κ k D) n) ≤
      ENNReal.ofReal (κ ^ 2 * (1 + M) * ((Wu * U * (2 * P.R) ^ nt) ^ 2 +
        4 * (Wu * 1 * (2 * P.R) ^ np) / (Wu * √(2 * Real.pi * v)) *
          (U * (Wu * 1 * (2 * P.R) ^ no)) ^ 2) * (h ^ (2 * nt) + J * h ^ (2 * no + np))) := by
  subst hk hk'
  refine (date_menu (kinks_near P hP u0 hWu.le hh hs) hWu hv hM D hD h3 n).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set s := Wu * √(2 * Real.pi * v)
  have hs0 : 0 ≤ s := by positivity
  set A := (Wu * U * (2 * P.R) ^ nt) ^ 2
  set B := 4 * (Wu * 1 * (2 * P.R) ^ np) / s * (U * (Wu * 1 * (2 * P.R) ^ no)) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := by positivity
  have x : 0 ≤ h ^ (2 * nt) := by positivity
  have y : 0 ≤ J * h ^ (2 * no + np) := by positivity
  calc _ = κ ^ 2 * (1 + M) * (A * h ^ (2 * nt) + B * (J * h ^ (2 * no + np))) := by
        simp only [A, B]
        rw [pow_add, mul_comm 2 no, mul_comm 2 nt, pow_mul, pow_mul]; ring
    _ ≤ κ ^ 2 * (1 + M) * ((A + B) * (h ^ (2 * nt) + J * h ^ (2 * no + np))) := by
        gcongr; nlinarith [mul_nonneg hA y, mul_nonneg hB x]
    _ = _ := by ring


section Low
variable {U K np no nt Ub : ℕ} {Sd : Type} [MeasurableSpace Sd] {V : ℝ}

/-- The policy seen by the first `U` units. -/
def Policy.res (hU : U ≤ Ub) (D : Policy Sd Ub V) : Policy Sd U V where
  rate n u h := D.rate n (Fin.castLE hU u) h
  rate_nonneg n _ h := D.rate_nonneg n _ h
  rate_meas n _ := D.rate_meas n _
  probe := D.probe
  probe_meas := D.probe_meas
  probe_ok := D.probe_ok

lemma Menu.res {J : ℕ} (hU : U ≤ Ub) {D : Policy Sd Ub V} (h : Menu J D) : Menu J (D.res hU) :=
  ⟨fun n _ _ g => h.1 n _ _ g, fun n g => by
    obtain ⟨t, ht⟩ := h.2 n g
    exact ⟨t, fun x _ => ht x _⟩⟩

lemma cm_pop (hU : U ≤ Ub) (T : ℕ) (a κ : ℝ) (r w : Fin U → Fin K → ℝ) (Wu h : ℝ)
    (D : Policy Sd Ub V) : cm T a κ (fun i => ker (pop r w Wu h i)) D =
      cm T a κ (fun u => ker (atoms (fun a => h * r u a) (fun a => Wu * w u a))) (D.res hU) := by
  funext n g
  unfold cm
  congr 3
  symm
  refine Fintype.sum_of_injective (Fin.castLE hU) (Fin.castLE_injective hU) _ _ (fun i hi => ?_)
    fun u => ?_
  · have : ¬ (i : ℕ) < U := fun h => hi ⟨⟨i, h⟩, by ext; rfl⟩
    simp [pop, this, ker, soft]
  · have : ((Fin.castLE hU u : Fin Ub) : ℕ) < U := u.2
    simp only [pop, this, dite_true]; rfl

/-- After `n` dates (`T` per record) the policy `D` and the estimate `Ph` have `P(d ≤ ε) ≥ 3/4` at every
population of the class whose nonempty units have mass at least `w0`.  `ker (Q i) 0` is the mass of unit
`i`; `w0 = 0` is no restriction.  Success events are assumed measurable. -/
def Learns (K : ℕ) (W R w0 ε : ℝ) (T : ℕ) (a κ σ : ℝ) (ρ : Measure Sd) (D : Policy Sd Ub V) (n : ℕ)
    (Ph : Hist Sd n → Fin Ub → Measure ℝ) : Prop :=
  (∀ h u, IsFiniteMeasure (Ph h u)) ∧
  ∀ Q : Fin Ub → Measure ℝ, InPop K W R Q → (∀ i, Q i = 0 ∨ w0 ≤ ker (Q i) 0) →
    MeasurableSet {h | dPop (Ph h) Q ≤ ε} ∧
    3 / 4 ≤ (law ρ (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D) n).real {h | dPop (Ph h) Q ≤ ε}

lemma Learns.mono {W R w0 w1 ε : ℝ} {T : ℕ} {a κ σ : ℝ} {ρ : Measure Sd} {D : Policy Sd Ub V} {n : ℕ}
    {Ph : Hist Sd n → Fin Ub → Measure ℝ} (h : Learns K W R w0 ε T a κ σ ρ D n Ph) (hw : w0 ≤ w1) :
    Learns K W R w1 ε T a κ σ ρ D n Ph :=
  ⟨h.1, fun Q hQ hm => h.2 Q hQ fun i => (hm i).imp_right hw.trans⟩

lemma InPop.fin {W R : ℝ} {Q : Fin Ub → Measure ℝ} (h : InPop K W R Q) (u : Fin Ub) :
    IsFiniteMeasure (Q u) := by
  obtain ⟨r, w, -, -, -, hP⟩ := h
  rw [hP u]; exact atoms_fin _ _

/-- Two populations of the class that no estimate is within `ε` of at once need divergence
`log(4/3)`. -/
lemma learns_kl {W R w0 ε : ℝ} {T : ℕ} {a κ σ : ℝ} (hσ : 0 < σ) {ρ : Measure Sd}
    [IsProbabilityMeasure ρ] {D : Policy Sd Ub V} {n : ℕ} {Ph : Hist Sd n → Fin Ub → Measure ℝ}
    (h : Learns K W R w0 ε T a κ σ ρ D n Ph) {Q Q' : Fin Ub → Measure ℝ}
    (hQ : InPop K W R Q) (hQ' : InPop K W R Q') (m : ∀ i, Q i = 0 ∨ w0 ≤ ker (Q i) 0)
    (m' : ∀ i, Q' i = 0 ∨ w0 ≤ ker (Q' i) 0) 
    (hd : ∀ g, dPop (Ph g) Q ≤ ε → dPop (Ph g) Q' ≤ ε → False)
    (hi : Integrable (llrS (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D)
      (cm T a κ (fun u => ker (Q' u)) D) n)
      (law ρ (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D) n)) :
    Real.log (4 / 3) ≤ ∫ g, llrS (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D)
      (cm T a κ (fun u => ker (Q' u)) D) n g
      ∂(law ρ (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D) n) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    exact (Real.toNNReal_pos.2 (by positivity)).ne'
  obtain ⟨e1, s1⟩ := h.2 Q hQ m
  obtain ⟨e0, s0⟩ := h.2 Q' hQ' m'
  have c1 := cm_meas T a κ (fun u => ker (Q u)) D
  have c0 := cm_meas T a κ (fun u => ker (Q' u)) D
  refine V77Cons.kl_needed (ρ := ρ) hv c1 c0 n hi e0 ?_
  have pr1 := law_prob (ρ := ρ) (v := (σ ^ 2).toNNReal) c1 n
  have pr0 := law_prob (ρ := ρ) (v := (σ ^ 2).toNNReal) c0 n
  have t0 := probReal_compl_eq_one_sub (μ := law ρ (σ ^ 2).toNNReal
    (cm T a κ (fun u => ker (Q' u)) D) n) e0
  have t1 := probReal_compl_eq_one_sub (μ := law ρ (σ ^ 2).toNNReal
    (cm T a κ (fun u => ker (Q u)) D) n) e1
  have t2 : (law ρ (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D) n).real
      {g | dPop (Ph g) Q' ≤ ε} ≤ (law ρ (σ ^ 2).toNNReal (cm T a κ (fun u => ker (Q u)) D) n).real
        {g | dPop (Ph g) Q ≤ ε}ᶜ :=
    measureReal_mono fun g a0 a1 => hd g a1 a0
  linarith

/-- **Lemma `rn_low`.** `U` units and their images with matching orders `np` (all), `no` (own image)
and `nt` (sums) force, for every policy with bounded probes, `n ≥ c ε^{-2no}` dates, and under a
`J`-menu `n ≥ c min{ε^{-2nt}, J⁻¹ ε^{-(2no+np)}}`.  `c` does not depend on the length `T` of a record, so
the bounds hold for the dates of one uninterrupted path. -/
theorem kinks_low (P : Kinks U K np no nt) (hP : 0 < P.R) (hU : 0 < U) (hUb : U ≤ Ub)
    {a κ σ W R m : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1)
    (hm : 0 < m) (hst : a + κ * W / (1 - R) ≤ 1 - m) (hV : 0 ≤ V) : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (T n : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub V) (Ph : Hist Sd n → Fin Ub → Measure ℝ),
      Learns K W R (W / U) ε T a κ σ ρ D n Ph →
      c * (1 / ε ^ (2 * no)) ≤ n ∧
      ∀ J : ℕ, 0 < J → Menu J D → c * min (1 / ε ^ (2 * nt)) (1 / (J * ε ^ (2 * no + np))) ≤ n := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  set Wu := W / U with hWu
  have hWu0 : 0 < Wu := by positivity
  have h1R : 0 < 1 - R := by linarith
  obtain ⟨c0, hc0, hdist⟩ := kinks_dist (Ub := Ub) P hP hU hUb hWu0
  set v := (σ ^ 2).toNNReal with hvdef
  have hvv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : v ≠ 0 := by
    exact (Real.toNNReal_pos.2 (by positivity)).ne'
  have hG : 0 ≤ G3 v V := integral_nonneg fun e => by positivity
  set M := G3 v V / m ^ 3
  have hM : 0 ≤ M := by positivity
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  set s := Wu * √(2 * Real.pi * v) with hs
  have hs0 : 0 < s := by have := Real.pi_pos; rw [hs, hvv]; positivity
  set Cp := Wu * 1 * (2 * P.R) ^ np
  set Co := Wu * 1 * (2 * P.R) ^ no
  set Ct := Wu * U * (2 * P.R) ^ nt
  have hCp : 0 < Cp := by positivity
  have hCo : 0 < Co := by positivity
  have hCt : 0 < Ct := by positivity
  set g := 3 / c0 with hg
  have hg0 : 0 < g := by positivity
  set E1 := κ ^ 2 * (U * (Co * g ^ no)) ^ 2 * (1 + M) / (2 * σ ^ 2) with hE1
  set E2 := κ ^ 2 * ((Ct * g ^ nt) ^ 2 + 4 * (Cp * g ^ np) / s * (U * (Co * g ^ no)) ^ 2) *
    (1 + M) / (2 * σ ^ 2) with hE2
  have hE10 : 0 < E1 := by positivity
  have hE20 : 0 < E2 := by positivity
  set hmax := min 1 (min (R / P.R) (1 / (2 * P.R)))
  have hmax0 : 0 < hmax := by positivity
  refine ⟨min (Real.log (4 / 3) / E1) (Real.log (4 / 3) / E2), hmax / g, by positivity,
    by positivity, ?_⟩
  intro ε hε hε0 T n Sd _ ρ _ D Ph hL
  set h := g * ε with hh
  have hh0 : 0 < h := by positivity
  have hhm : h ≤ hmax := by rw [le_div_iff₀ hg0] at hε0; linarith
  have h1 : h ≤ 1 := hhm.trans (min_le_left _ _)
  have h2 : h * P.R ≤ R := by
    have := hhm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hP] at this
  have h3 : h * P.R ≤ 1 / 2 := by
    have := hhm.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hUW : (U : ℝ) * Wu ≤ W := by rw [hWu]; field_simp; exact le_rfl
  have A := pop_in (Ub := Ub) hUb hWu0.le hh0.le P.hr P.hw P.one h2 hR0.le hUW
  have A' := pop_in (Ub := Ub) hUb hWu0.le hh0.le P.hr' P.hw' P.one' h2 hR0.le hUW
  have mA := fun i : Fin Ub => (pop_mass (h := h) (r := P.r) hWu0.le P.hw P.one i).imp_right
    fun e => e.ge
  have mA' := fun i : Fin Ub => (pop_mass (h := h) (r := P.r') hWu0.le P.hw' P.one' i).imp_right
    fun e => e.ge
  have hfar : ∀ i : Fin Ub, 2 * ε < rho (pop P.r P.w Wu h (⟨0, hU.trans_le hUb⟩ : Fin Ub))
      (pop P.r' P.w' Wu h i) := fun i => by
    refine lt_of_lt_of_le ?_ (hdist h hh0 h1 i)
    have : c0 * h = 3 * ε := by rw [hh, hg]; field_simp
    linarith
  have need := fun hi => learns_kl hσ hL A A' mA mA'
    (fun g => apart (hU.trans_le hUb) (hL.1 g) (InPop.fin A) (InPop.fin A') _ hfar) hi
  rw [cm_pop hUb, cm_pop hUb] at need
  set k : Fin U → ℕ → ℝ := fun u => ker (atoms (fun a => h * P.r u a) (fun a => Wu * P.w u a))
  set k' : Fin U → ℕ → ℝ := fun u => ker (atoms (fun a => h * P.r' u a) (fun a => Wu * P.w' u a))
  have hN : Near k k' ⟨0, hU⟩ Wu (Cp * h ^ np) (Co * h ^ no) (Ct * h ^ nt) :=
    kinks_near P hP ⟨0, hU⟩ hWu0.le hh0.le h3
  have hgeo : ∀ n, ∑ i ∈ range n, R ^ i ≤ 1 / (1 - R) := fun n => by
    have hs := summable_geometric_of_lt_one hR0.le hR1
    have := hs.sum_le_tsum (range n) (fun i _ => by positivity)
    rwa [tsum_geometric_of_lt_one hR0.le hR1, ← one_div] at this
  have hKb : ∀ n, ∑ u, ∑ i ∈ range n, |k u i| ≤ W / (1 - R) := fun n => by
    have b : ∀ u i, |k u i| ≤ Wu * R ^ i := fun u i => by
      have b := mo_bd (P.hr u) (P.hw u) (P.one u) i
      simp only [k]
      rw [ker_atoms hWu0.le P.hw, abs_of_nonneg (mul_nonneg (by positivity) b.1)]
      calc _ ≤ Wu * h ^ i * P.R ^ i := by gcongr; exact b.2
        _ = Wu * (h * P.R) ^ i := by rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ∑ _u : Fin U, Wu * (1 / (1 - R)) := sum_le_sum fun u _ => by
          refine (sum_le_sum fun i _ => b u i).trans ?_
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hgeo n) hWu0.le
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hWu]; field_simp
  have h3m := third (T := T) ha hκ.le hKb hm (by rwa [mul_div_assoc] at hst) hV (D.res hUb) (ρ := ρ) v
  have fin : ∀ {E B q : ℝ}, 0 < q → 0 ≤ B → B / (2 * v) ≤ E * q → 0 < E →
      (∀ n, ∫⁻ g, ENNReal.ofReal ((cm T a κ k (D.res hUb) n g - cm T a κ k' (D.res hUb) n g) ^ 2)
        ∂(law ρ v (cm T a κ k (D.res hUb)) n) ≤ ENNReal.ofReal B) →
      Real.log (4 / 3) / E * (1 / q) ≤ n := by
    intro E B q hq hB hBE hE hdate
    obtain ⟨i1, i2⟩ := kl_dates hv (D.res hUb) hB hdate n
    have := (need i1).trans i2
    rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
    exact this.trans (mul_le_mul_of_nonneg_left hBE (Nat.cast_nonneg n))
  constructor
  · refine le_trans ?_ (fin (E := E1) (q := ε ^ (2 * no)) (by positivity) (by positivity) ?_ hE10
      (date_any hN hM (D.res hUb) h3m))
    · gcongr; exact min_le_left _ _
    · rw [hvv, hE1, hh, mul_pow g ε, mul_comm 2 no, pow_mul]
      refine le_of_eq ?_; field_simp
  · intro J hJ hD
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hqm : min (1 / ε ^ (2 * nt)) (1 / (J * ε ^ (2 * no + np))) =
        1 / max (ε ^ (2 * nt)) (J * ε ^ (2 * no + np)) := by
      rcases le_total (ε ^ (2 * nt)) (J * ε ^ (2 * no + np)) with hle | hle
      · rw [max_eq_right hle, min_eq_right (one_div_le_one_div_of_le (by positivity) hle)]
      · rw [max_eq_left hle, min_eq_left (one_div_le_one_div_of_le (by positivity) hle)]
    rw [hqm]
    refine le_trans ?_ (fin (E := E2) (q := max (ε ^ (2 * nt)) (J * ε ^ (2 * no + np)))
      (lt_max_of_lt_left (by positivity)) (by positivity) ?_ hE20
      (date_menu hN hWu0 hv hM (D.res hUb) (hD.res hUb) h3m))
    · gcongr; exact min_le_right _ _
    · rw [← hs, hvv, hE2]
      set q := max (ε ^ (2 * nt)) (J * ε ^ (2 * no + np))
      have q1 : ε ^ (2 * nt) ≤ q := le_max_left _ _
      have q2 : J * ε ^ (2 * no + np) ≤ q := le_max_right _ _
      have : (Ct * h ^ nt) ^ 2 + J * (4 * (Cp * h ^ np) / s) * (U * (Co * h ^ no)) ^ 2 ≤
          ((Ct * g ^ nt) ^ 2 + 4 * (Cp * g ^ np) / s * (U * (Co * g ^ no)) ^ 2) * q := by
        calc _ = (Ct * g ^ nt) ^ 2 * ε ^ (2 * nt) +
              4 * (Cp * g ^ np) / s * (U * (Co * g ^ no)) ^ 2 * (J * ε ^ (2 * no + np)) := by
              rw [hh, mul_pow g ε, mul_pow g ε, mul_pow g ε, pow_add, mul_comm 2 no, mul_comm 2 nt,
                pow_mul, pow_mul]
              ring
          _ ≤ (Ct * g ^ nt) ^ 2 * q + 4 * (Cp * g ^ np) / s * (U * (Co * g ^ no)) ^ 2 * q := by
              gcongr
          _ = _ := by ring
      calc _ ≤ κ ^ 2 * (((Ct * g ^ nt) ^ 2 + 4 * (Cp * g ^ np) / s * (U * (Co * g ^ no)) ^ 2) * q) *
            (1 + M) / (2 * σ ^ 2) := by gcongr
        _ = _ := by ring
end Low

section Main
variable {K Ub : ℕ} {V : ℝ}

/-- **Theorem `rate_notice`(ii), and the lower bounds in (iii) and (iv).**  `n` is the number of dates
(`N` records of `T` dates are `n = N T`).  For every policy with bounded probes, rates that react or
differ across units included, `n ≥ c ε^{-(4K-2)}`.  If `Ub ≥ K+1` and the rate comes from a `J`-menu,
`n ≥ c ε^{-(4K-2)} max(1, Λ)`, `Λ = 1/(J ε^{2K-1})`. -/
theorem notice_lower (hK : 0 < K) (hUb : 0 < Ub) {a κ σ W R m : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ)
    (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hV : 0 ≤ V) : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (T n : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub V) (Ph : Hist Sd n → Fin Ub → Measure ℝ),
      Learns K W R 0 ε T a κ σ ρ D n Ph →
      c * (1 / ε ^ (4 * K - 2)) ≤ n ∧
      (K + 1 ≤ Ub → ∀ J : ℕ, 0 < J → Menu J D →
        c * (1 / ε ^ (4 * K - 2)) * max 1 (1 / (J * ε ^ (2 * K - 1))) ≤ n) := by
  obtain ⟨P1, hP1, -⟩ := hard_kinks (U := 1) hK one_pos
  obtain ⟨c1, e1, hc1, he1, H1⟩ := kinks_low P1 hP1 one_pos hUb ha hκ hσ hW hR0 hR1 hm hst hV
  have x : 2 * (2 * K - 1) = 4 * K - 2 := by omega
  by_cases hU : K + 1 ≤ Ub
  · obtain ⟨P2, hP2, -⟩ := hard_kinks (U := K + 1) hK (Nat.succ_pos K)
    obtain ⟨c2, e2, hc2, he2, H2⟩ :=
      kinks_low P2 hP2 (Nat.succ_pos K) hU ha hκ hσ hW hR0 hR1 hm hst hV
    refine ⟨min c1 c2, min 1 (min e1 e2), by positivity, by positivity, ?_⟩
    intro ε hε hε0 T n Sd _ ρ _ D Ph hL
    have l1 := (H1 ε hε (hε0.trans ((min_le_right _ _).trans (min_le_left _ _))) T n Sd ρ D Ph
      (hL.mono (by positivity))).1
    rw [x] at l1
    have l1' : min c1 c2 * (1 / ε ^ (4 * K - 2)) ≤ n :=
      le_trans (by gcongr; exact min_le_left _ _) l1
    refine ⟨l1', fun _ J hJ hD => ?_⟩
    have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have l2 := (H2 ε hε (hε0.trans ((min_le_right _ _).trans (min_le_right _ _))) T n Sd ρ D Ph
      (hL.mono (by positivity))).2 J hJ hD
    have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
    rw [min_eq_right (one_div_le_one_div_of_le (by positivity) (by
      calc ε ^ (2 * (2 * K - 2 + (K + 1))) ≤ ε ^ (2 * (2 * K - 1) + (2 * K - 1)) :=
            pow_le_pow_of_le_one hε.le hε1 (by omega)
        _ ≤ J * _ := le_mul_of_one_le_left (by positivity) hJ0)), x] at l2
    rcases max_choice (1 : ℝ) (1 / (J * ε ^ (2 * K - 1))) with h | h
    · rw [h, mul_one]; exact l1'
    · rw [h]
      refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2)
        (by positivity)) l2)
      rw [pow_add]; field_simp
  · refine ⟨c1, e1, hc1, he1, ?_⟩
    intro ε hε hε0 T n Sd _ ρ _ D Ph hL
    have l1 := (H1 ε hε hε0 T n Sd ρ D Ph (hL.mono (by positivity))).1
    rw [x] at l1
    exact ⟨l1, fun h => (hU h).elim⟩

/-- **Theorem `rate_notice`(iv), lower bound, and `rate_standing`(iii), lower bound.**  If the rate is
announced one date ahead (`J = 1`; in particular if it is fixed in advance, or one standing rate),
`n ≥ c ε^{-(6K-3)}`, even if every nonempty unit is known to have mass at least `w0 ≤ W/(K+1)`. -/
theorem announced_lower (hK : 0 < K) (hUb : K + 1 ≤ Ub) {a κ σ W R m w0 : ℝ} (ha : 0 ≤ a)
    (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hV : 0 ≤ V) (hw0 : w0 ≤ W / (K + 1)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (T n : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub V) (Ph : Hist Sd n → Fin Ub → Measure ℝ),
      Learns K W R w0 ε T a κ σ ρ D n Ph → Menu 1 D → c * (1 / ε ^ (6 * K - 3)) ≤ n := by
  obtain ⟨P2, hP2, -⟩ := hard_kinks (U := K + 1) hK (Nat.succ_pos K)
  obtain ⟨c2, e2, hc2, he2, H2⟩ :=
    kinks_low P2 hP2 (Nat.succ_pos K) hUb ha hκ hσ hW hR0 hR1 hm hst hV
  refine ⟨c2, min 1 e2, hc2, by positivity, ?_⟩
  intro ε hε hε0 T n Sd _ ρ _ D Ph hL hD
  have l2 := (H2 ε hε (hε0.trans (min_le_right _ _)) T n Sd ρ D Ph
    (hL.mono (by push_cast; exact hw0))).2 1 one_pos hD
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  rw [Nat.cast_one, one_mul, min_eq_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_of_le_one hε.le hε1 (by omega))),
    show 2 * (2 * K - 1) + (2 * K - 1) = 6 * K - 3 by omega] at l2
  exact l2

/-- **Proposition `rate_notice_more`(iv).**  With at most `Ub ≥ 1` units an announced rate needs
`n ≥ c ε^{-min(4K-4+2Ub, 6K-3)}`. -/
theorem few_units (hK : 0 < K) (hUb : 0 < Ub) {a κ σ W R m : ℝ} (ha : 0 ≤ a)
    (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hV : 0 ≤ V) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (T n : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub V) (Ph : Hist Sd n → Fin Ub → Measure ℝ),
      Learns K W R 0 ε T a κ σ ρ D n Ph → Menu 1 D →
      c * (1 / ε ^ min (4 * K - 4 + 2 * Ub) (6 * K - 3)) ≤ n := by
  obtain ⟨P2, hP2, -⟩ := hard_kinks (U := Ub) hK hUb
  obtain ⟨c2, e2, hc2, he2, H2⟩ := kinks_low P2 hP2 hUb le_rfl ha hκ hσ hW hR0 hR1 hm hst hV
  refine ⟨c2, min 1 e2, hc2, by positivity, ?_⟩
  intro ε hε hε0 T n Sd _ ρ _ D Ph hL hD
  have l2 := (H2 ε hε (hε0.trans (min_le_right _ _)) T n Sd ρ D Ph
    (hL.mono (by positivity))).2 1 one_pos hD
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc2.le) l2
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by omega))
  · rw [Nat.cast_one, one_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by omega))

/-- **Proposition `rate_notice_more`(iv), `K' = 3`, two units**: exponent `14`. -/
theorem few_units_three (hUb : 2 ≤ Ub) {a κ σ W R m : ℝ} (ha : 0 ≤ a)
    (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hV : 0 ≤ V) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (T n : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub V) (Ph : Hist Sd n → Fin Ub → Measure ℝ),
      Learns 3 W R 0 ε T a κ σ ρ D n Ph → Menu 1 D → c * (1 / ε ^ 14) ≤ n := by
  obtain ⟨P2, hP2⟩ := three_two
  obtain ⟨c2, e2, hc2, he2, H2⟩ := kinks_low P2 hP2 two_pos hUb ha hκ hσ hW hR0 hR1 hm hst hV
  refine ⟨c2, e2, hc2, he2, ?_⟩
  intro ε hε hε0 T n Sd _ ρ _ D Ph hL hD
  have l2 := (H2 ε hε hε0 T n Sd ρ D Ph (hL.mono (by positivity))).2 1 one_pos hD
  simpa using l2
end Main

/-! ### The arithmetic of the notice-and-menu theorem -/
section Arith
variable {K : ℕ} {ε : ℝ}

/-- `J = ∞`, i.e. `Λ = 0`: both bounds are of exact order `ε^{-(4K-2)}`. -/
theorem order_react {c C N : ℝ}
    (lo : c * (1 / ε ^ (4 * K - 2)) * max 1 0 ≤ N)
    (up : N ≤ C * (1 / ε ^ (4 * K - 2)) * ((1 + 0) * Real.log (2 + 0))) :
    c * (1 / ε ^ (4 * K - 2)) ≤ N ∧ N ≤ C * Real.log 2 * (1 / ε ^ (4 * K - 2)) := by
  rw [max_eq_left zero_le_one, mul_one] at lo
  refine ⟨lo, up.trans (le_of_eq ?_)⟩
  rw [add_zero, add_zero]; ring

/-- `J = 1`: the bounds are `c ε^{-(6K-3)}` and `C(4K+2) ε^{-(6K-3)} log(1/ε)`, for `ε ≤ 1/2`. -/
theorem order_announced (hK : 0 < K) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {c C N : ℝ} (hc : 0 ≤ c)
    (hC : 0 ≤ C) (lo : c * (1 / ε ^ (4 * K - 2)) * max 1 (1 / ((1 : ℕ) * ε ^ (2 * K - 1))) ≤ N)
    (up : N ≤ C * (1 / ε ^ (4 * K - 2)) * ((1 + 1 / ((1 : ℕ) * ε ^ (2 * K - 1))) *
      Real.log (2 + 1 / ((1 : ℕ) * ε ^ (2 * K - 1))))) :
    c * (1 / ε ^ (6 * K - 3)) ≤ N ∧
      N ≤ C * (4 * K + 2) * (1 / ε ^ (6 * K - 3) * Real.log (1 / ε)) := by
  rw [Nat.cast_one, one_mul] at lo up
  set L := 1 / ε ^ (2 * K - 1) with hL
  have e : 1 / ε ^ (6 * K - 3) = 1 / ε ^ (4 * K - 2) * L := by
    rw [hL, show 6 * K - 3 = 4 * K - 2 + (2 * K - 1) by omega, pow_add]; field_simp
  have hp : 0 < 1 / ε ^ (4 * K - 2) := by positivity
  have h2 : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hL2 : 2 ≤ L := by
    rw [hL, ← one_div_pow]
    calc (2 : ℝ) ≤ 1 / ε := h2
      _ = (1 / ε) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hl2 : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log two_pos h2
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogL : Real.log L = (2 * K - 1) * Real.log (1 / ε) := by
    rw [hL, ← one_div_pow, Real.log_pow]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlog : Real.log (2 + L) ≤ (2 * K + 1) * Real.log (1 / ε) := by
    calc _ ≤ Real.log (2 ^ 2 * L) := Real.log_le_log (by linarith) (by linarith)
      _ = 2 * Real.log 2 + Real.log L := by
          rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow]; norm_num
      _ ≤ _ := by rw [hlogL]; linarith
  have hlogpos : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  constructor
  · rw [e, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) lo
  · refine up.trans ?_
    calc _ ≤ C * (1 / ε ^ (4 * K - 2)) * ((2 * L) * ((2 * K + 1) * Real.log (1 / ε))) := by
          gcongr; linarith
      _ = _ := by rw [e]; ring

/-- A menu of at least `A ε^{-(2K-1)}` rates restores the reactive order. -/
theorem menu_enough (hε : 0 < ε) {A C N J : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hJ : A * (1 / ε ^ (2 * K - 1)) ≤ J)
    (up : N ≤ C * (1 / ε ^ (4 * K - 2)) * ((1 + 1 / (J * ε ^ (2 * K - 1))) *
      Real.log (2 + 1 / (J * ε ^ (2 * K - 1))))) :
    N ≤ C * ((1 + 1 / A) * Real.log (2 + 1 / A)) * (1 / ε ^ (4 * K - 2)) := by
  have hp : 0 < ε ^ (2 * K - 1) := by positivity
  rw [mul_one_div, div_le_iff₀ hp] at hJ
  have hL : 1 / (J * ε ^ (2 * K - 1)) ≤ 1 / A := one_div_le_one_div_of_le hA hJ
  have hL0 : 0 ≤ 1 / (J * ε ^ (2 * K - 1)) := one_div_nonneg.2 (hA.le.trans hJ)
  have hlog : 0 ≤ Real.log (2 + 1 / (J * ε ^ (2 * K - 1))) := Real.log_nonneg (by linarith)
  have hA' : 0 < 1 / A := by positivity
  refine up.trans ?_
  calc _ ≤ C * (1 / ε ^ (4 * K - 2)) * ((1 + 1 / A) * Real.log (2 + 1 / A)) := by gcongr
    _ = _ := by ring

/-- No menu of smaller order does: `N ≤ B ε^{-(4K-2)}` forces `J ≥ (c/B) ε^{-(2K-1)}`. -/
theorem menu_needed (hε : 0 < ε) {c B N J : ℝ} (hc : 0 < c) (hB : 0 < B) (hJ : 0 < J)
    (lo : c * (1 / ε ^ (4 * K - 2)) * max 1 (1 / (J * ε ^ (2 * K - 1))) ≤ N)
    (up : N ≤ B * (1 / ε ^ (4 * K - 2))) : c / B * (1 / ε ^ (2 * K - 1)) ≤ J := by
  have hp : 0 < 1 / ε ^ (4 * K - 2) := by positivity
  have h := (mul_le_mul_of_nonneg_left (le_max_right 1 (1 / (J * ε ^ (2 * K - 1))))
    (by positivity : 0 ≤ c * (1 / ε ^ (4 * K - 2)))).trans (lo.trans up)
  have h2 : c * (1 / (J * ε ^ (2 * K - 1))) ≤ B :=
    le_of_mul_le_mul_right (by linarith) hp
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
  rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
  linarith
end Arith

/-! ### Curves separate sizes -/
section Curve
variable {U k : ℕ} {z z' : ℕ → ℝ}

/-- Between the two truncated sizes the difference of the curves falls with slope at least one. -/
lemma curve_drop (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i) (hz' : ∀ i j, i ≤ j → j < U → z' j ≤ z' i)
    (hk : k < U) {t0 θ₁ θ₂ : ℝ} (h1 : max (z' k) t0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ max (z k) t0)
    (hlt : max (z' k) t0 < max (z k) t0) :
    θ₂ - θ₁ ≤ (flow U z θ₁ - flow U z' θ₁) - (flow U z θ₂ - flow U z' θ₂) := by
  have hhi : max (z k) t0 = z k := by
    rcases max_choice (z k) t0 with h | h
    · exact h
    · rw [h] at hlt; exact absurd (le_max_right (z' k) t0) (not_le.2 hlt)
  rw [hhi] at h2
  have h1' : z' k ≤ θ₁ := (le_max_left _ _).trans h1
  unfold flow
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  calc θ₂ - θ₁ = ∑ i ∈ range U, if i = k then θ₂ - θ₁ else 0 := by
        rw [sum_ite_eq' (range U) k, ite_eq_left (mem_range.2 hk)]
    _ ≤ _ := sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  have lip : max (z' i - θ₁) 0 - max (z' i - θ₂) 0 ≤ θ₂ - θ₁ := by
    have := le_abs_self (max (z' i - θ₁) 0 - max (z' i - θ₂) 0)
    have h := abs_max_sub_max_le_abs (z' i - θ₁) (z' i - θ₂) 0
    rw [show z' i - θ₁ - (z' i - θ₂) = θ₂ - θ₁ by ring, abs_of_nonneg (sub_nonneg.2 h12)] at h
    linarith
  have mono : max (z i - θ₂) 0 ≤ max (z i - θ₁) 0 := max_le_max (by linarith) le_rfl
  rcases lt_trichotomy i k with h | h | h
  · have a := hz i k h.le hk
    rw [ite_eq_right h.ne, max_eq_left (by linarith : 0 ≤ z i - θ₁),
      max_eq_left (by linarith : 0 ≤ z i - θ₂)]
    linarith
  · subst h
    rw [ite_eq_left rfl, max_eq_left (by linarith : 0 ≤ z i - θ₁),
      max_eq_left (by linarith : 0 ≤ z i - θ₂), max_eq_right (by linarith : z' i - θ₁ ≤ 0),
      max_eq_right (by linarith : z' i - θ₂ ≤ 0)]
    linarith
  · have a := hz' k i h.le hi
    rw [ite_eq_right h.ne', max_eq_right (by linarith : z' i - θ₁ ≤ 0),
      max_eq_right (by linarith : z' i - θ₂ ≤ 0)]
    linarith

lemma flow_cont (U : ℕ) (z : ℕ → ℝ) : Continuous (flow U z) := by
  unfold flow; fun_prop

lemma curve_lt (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i) (hz' : ∀ i j, i ≤ j → j < U → z' j ≤ z' i)
    (hk : k < U) {t0 : ℝ} (hlt : max (z' k) t0 < max (z k) t0) :
    (∃ θ ∈ Set.Icc (max (z' k) t0) (max (z k) t0),
      (max (z k) t0 - max (z' k) t0) / 2 ≤ |flow U z θ - flow U z' θ|) ∧
    (max (z k) t0 - max (z' k) t0) ^ 3 / 12 ≤
      ∫ θ in (max (z' k) t0)..(max (z k) t0), (flow U z θ - flow U z' θ) ^ 2 := by
  set lo := max (z' k) t0 with hlo
  set hi := max (z k) t0 with hhi
  set F : ℝ → ℝ := fun θ => flow U z θ - flow U z' θ with hF
  have drop : ∀ θ₁ θ₂, lo ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ hi → θ₂ - θ₁ ≤ F θ₁ - F θ₂ :=
    fun θ₁ θ₂ a b c => curve_drop hz hz' hk a b c hlt
  have hFc : Continuous F := (flow_cont U z).sub (flow_cont U z')
  constructor
  · by_contra hn; push Not at hn
    have a := abs_lt.1 (hn lo ⟨le_rfl, hlt.le⟩)
    have b := abs_lt.1 (hn hi ⟨hlt.le, le_rfl⟩)
    have c := drop lo hi le_rfl hlt.le le_rfl
    simp only [hF] at c
    linarith [a.1, a.2, b.1, b.2]
  · have hr : ∫ θ in lo..hi, F (lo + hi - θ) ^ 2 = ∫ θ in lo..hi, F θ ^ 2 := by
      have := intervalIntegral.integral_comp_sub_left (a := lo) (b := hi) (fun x => F x ^ 2) (lo + hi)
      simpa using this
    have hc2 : Continuous fun θ => F θ ^ 2 := hFc.pow 2
    have hc3 : Continuous fun θ => F (lo + hi - θ) ^ 2 := (hFc.comp (by fun_prop)).pow 2
    have hs : 2 * ∫ θ in lo..hi, F θ ^ 2 = ∫ θ in lo..hi, (F θ ^ 2 + F (lo + hi - θ) ^ 2) := by
      rw [intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _), hr]
      ring
    have hq : ∫ θ in lo..hi, (2 * θ - (lo + hi)) ^ 2 / 2 = (hi - lo) ^ 3 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => (2 * θ - (lo + hi)) ^ 3 / 12) (fun x _ => ?_)
        ((by fun_prop : Continuous fun θ : ℝ => (2 * θ - (lo + hi)) ^ 2 / 2).intervalIntegrable _ _)]
      · ring
      · have h1 : HasDerivAt (fun θ : ℝ => 2 * θ - (lo + hi)) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).sub_const (lo + hi)
        have := (h1.pow 3).div_const 12
        refine this.congr_deriv ?_
        norm_num; ring
    have hle : ∫ θ in lo..hi, (2 * θ - (lo + hi)) ^ 2 / 2 ≤
        ∫ θ in lo..hi, (F θ ^ 2 + F (lo + hi - θ) ^ 2) := by
      refine intervalIntegral.integral_mono_on hlt.le
        ((by fun_prop : Continuous fun θ : ℝ => (2 * θ - (lo + hi)) ^ 2 / 2).intervalIntegrable _ _)
        ((hc2.add hc3).intervalIntegrable _ _) fun θ hθ => ?_
      have key : (2 * θ - (lo + hi)) ^ 2 ≤ (F θ - F (lo + hi - θ)) ^ 2 := by
        rcases le_total θ (lo + hi - θ) with h | h
        · have := drop θ (lo + hi - θ) hθ.1 h (by linarith [hθ.1])
          nlinarith
        · have := drop (lo + hi - θ) θ (by linarith [hθ.2]) h hθ.2
          nlinarith
      nlinarith [sq_nonneg (F θ + F (lo + hi - θ))]
    rw [hq, ← hs] at hle
    show (hi - lo) ^ 3 / 12 ≤ ∫ θ in lo..hi, F θ ^ 2
    linarith

/-- **Lemma `rn_curve`.** `z`, `z'` in decreasing order, `η = |z_k ∨ t₀ - z'_k ∨ t₀|`.  On the interval
between the two truncated sizes `sup |B - B'| ≥ η/2` and `∫ (B - B')² ≥ η³/12`. -/
theorem curve_separates (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i)
    (hz' : ∀ i j, i ≤ j → j < U → z' j ≤ z' i) (hk : k < U) (t0 : ℝ) :
    (∃ θ ∈ Set.uIcc (max (z k) t0) (max (z' k) t0),
      |max (z k) t0 - max (z' k) t0| / 2 ≤ |flow U z θ - flow U z' θ|) ∧
    |max (z k) t0 - max (z' k) t0| ^ 3 / 12 ≤
      ∫ θ in Set.uIoc (max (z k) t0) (max (z' k) t0), (flow U z θ - flow U z' θ) ^ 2 := by
  rcases lt_trichotomy (max (z k) t0) (max (z' k) t0) with h | h | h
  · obtain ⟨⟨θ, h1, h2⟩, h3⟩ := curve_lt hz' hz hk h
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h), Set.uIcc_of_le h.le, Set.uIoc_of_le h.le]
    refine ⟨⟨θ, h1, by rwa [abs_sub_comm (flow U z θ)]⟩, ?_⟩
    rw [intervalIntegral.integral_of_le h.le] at h3
    simpa only [sub_sq_comm (flow U z _)] using h3
  · rw [h]; simp
  · obtain ⟨⟨θ, h1, h2⟩, h3⟩ := curve_lt hz hz' hk h
    rw [abs_of_pos (sub_pos.2 h), Set.uIcc_comm, Set.uIcc_of_le h.le, Set.uIoc_comm,
      Set.uIoc_of_le h.le]
    exact ⟨⟨θ, h1, h2⟩, by rwa [intervalIntegral.integral_of_le h.le] at h3⟩

/-- **The matching step.** Two flow curves within `g` of each other at all rates `θ ≥ 0` have sorted
sizes within `2g`, for every number of units. -/
theorem curve_match (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i)
    (hz' : ∀ i j, i ≤ j → j < U → z' j ≤ z' i) (h0 : ∀ i < U, 0 ≤ z i) (h0' : ∀ i < U, 0 ≤ z' i)
    {g : ℝ} (hg : ∀ θ, 0 ≤ θ → |flow U z θ - flow U z' θ| ≤ g) (hk : k < U) :
    |z k - z' k| ≤ 2 * g := by
  obtain ⟨⟨θ, h1, h2⟩, -⟩ := curve_separates hz hz' hk 0
  rw [max_eq_left (h0 k hk), max_eq_left (h0' k hk)] at h1 h2
  have : 0 ≤ θ := (le_min (h0 k hk) (h0' k hk)).trans h1.1
  linarith [hg θ this]

/-- The matching step for the unsorted sizes of a population: `desc` lists them in decreasing order. -/
theorem curve_match_desc {x y : Fin U → ℝ} (hx : ∀ u, 0 ≤ x u) (hy : ∀ u, 0 ≤ y u) {g : ℝ}
    (hg : ∀ θ, 0 ≤ θ → |∑ u, max (x u - θ) 0 - ∑ u, max (y u - θ) 0| ≤ g) (hk : k < U) :
    |desc x k - desc y k| ≤ 2 * g :=
  curve_match (desc_anti x) (desc_anti y)
    (fun i hi => by obtain ⟨u, hu⟩ := desc_mem x hi; rw [hu]; exact hx u)
    (fun i hi => by obtain ⟨u, hu⟩ := desc_mem y hi; rw [hu]; exact hy u)
    (fun θ hθ => by rw [flow_desc, flow_desc]; exact hg θ hθ) hk

/-- **Sharpness**, any `U ≥ 2`: sizes `η(3/2, 3/2, 0, …)` and `η(2, 1/2, 0, …)` have curves within `η/2`
at all rates, and their second sizes differ by `η`. -/
theorem curve_sharp (hU : 2 ≤ U) {η : ℝ} (hη : 0 ≤ η) : ∃ z z' : ℕ → ℝ,
    (∀ i j, i ≤ j → j < U → z j ≤ z i) ∧ (∀ i j, i ≤ j → j < U → z' j ≤ z' i) ∧
    (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ z' i) ∧ (∀ θ, |flow U z θ - flow U z' θ| ≤ η / 2) ∧
    |z 1 - z' 1| = η := by
  refine ⟨fun i => if i < 2 then 3 / 2 * η else 0,
    fun i => if i = 0 then 2 * η else if i = 1 then 1 / 2 * η else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij _; beta_reduce; split_ifs <;> first | omega | linarith
  · intro i j hij _; beta_reduce; split_ifs <;> first | omega | linarith
  · intro i; beta_reduce; split_ifs <;> linarith
  · intro i; beta_reduce; split_ifs <;> linarith
  · intro θ
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hU
    unfold flow
    rw [← sum_sub_distrib, add_comm, sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => by simp]
    simp only [zero_add, Nat.zero_lt_succ, ite_true, one_ne_zero, ite_false, Nat.one_lt_ofNat]
    rw [abs_le]
    constructor <;>
    · rcases max_cases (3 / 2 * η - θ) 0 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases max_cases (2 * η - θ) 0 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases max_cases (1 / 2 * η - θ) 0 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      rw [h1, h2, h3] <;> linarith
  · norm_num
    rw [show 3 / 2 * η - 1 / 2 * η = η by ring, abs_of_nonneg hη]
end Curve

section Standing
variable {Ub K : ℕ} {V : ℝ}

/-- One standing common rate is a `1`-menu. -/
lemma standing_menu {Sd : Type} [MeasurableSpace Sd] {D : Policy Sd Ub V} {θ : ℝ}
    (h : ∀ n u g, D.rate n u g = θ) : Menu 1 D :=
  ⟨fun n u u' g => by rw [h, h], fun n g => ⟨fun _ => θ, fun x u => ⟨0, h _ _ _⟩⟩⟩

/-- `E[Z²; Z > t] ≤ (t + 1/t) e^{-t²/2}/√(2π)`, as an integral of the density. -/
lemma half_tail {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in Set.Ioi t, ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal ((t + 1 / t) * Real.exp (-t ^ 2 / 2) / √(2 * Real.pi)) := by
  have hpi := Real.pi_pos
  set q := √(2 * Real.pi)
  have hq : 0 < q := by positivity
  set G : ℝ → ℝ := fun z => -((z + 1 / z) * Real.exp (-z ^ 2 / 2) / q)
  have hd : ∀ z ∈ Set.Ici t, HasDerivAt G ((z ^ 2 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) / q) z := by
    intro z hz
    have hz0 : 0 < z := ht.trans_le hz
    have h1 : HasDerivAt (fun z : ℝ => z + 1 / z) (1 + -(z ^ 2)⁻¹) z := by
      simp only [one_div]; exact (hasDerivAt_id z).add (hasDerivAt_inv hz0.ne')
    have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z ^ 2 / 2)) (Real.exp (-z ^ 2 / 2) * (-z)) z := by
      have : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-z) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const 2
        refine this.congr_deriv ?_
        norm_num; ring
      exact this.exp
    refine ((h1.mul h2).div_const q).neg.congr_deriv ?_
    field_simp; ring
  have hlim : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have a1 : Filter.Tendsto (fun z : ℝ => z ^ 1 * Real.exp (-z)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have a2 : Filter.Tendsto (fun z : ℝ => 2 * (z ^ 1 * Real.exp (-z)) / q) Filter.atTop (nhds 0) := by
      simpa using (a1.const_mul 2).div_const q
    refine squeeze_zero_norm' ?_ a2
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    simp only [G]
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, ← mul_assoc]
    have b1 : 1 / z ≤ z := by rw [div_le_iff₀ hz0]; nlinarith
    have b2 : Real.exp (-z ^ 2 / 2) ≤ Real.exp (-z) := Real.exp_le_exp.2 (by nlinarith)
    gcongr
    linarith
  have hnn : ∀ z ∈ Set.Ioi t, 0 ≤ (z ^ 2 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) / q :=
    fun z _ => by positivity
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
  have hInt := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
  calc _ ≤ ∫⁻ z in Set.Ioi t,
        ENNReal.ofReal ((z ^ 2 + 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) / q) := by
        refine lintegral_mono fun z => ?_
        rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have : 0 ≤ 1 / z ^ 2 := by positivity
        have e : (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * z ^ 2 =
          z ^ 2 * Real.exp (-z ^ 2 / 2) / q := by simp only [q]; field_simp
        rw [e]; gcongr; linarith
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hInt
          ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hnn)), hI]
        congr 1; simp only [G]; ring

/-- **Gaussian core of the standing-fee bound.** `E[(C|Z| - θ)₊²] ≤ 2C²(t+1/t)e^{-t²/2}/√(2π)`,
`t = θ/C`. -/
theorem tail_flow {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) :
    ∫⁻ z, ENNReal.ofReal (max (C * |z| - θ) 0 ^ 2) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (C ^ 2 * (2 * (θ / C + 1 / (θ / C)) * Real.exp (-(θ / C) ^ 2 / 2) /
        √(2 * Real.pi))) := by
  set t := θ / C with ht
  have ht0 : 0 < t := by positivity
  have hneg : ∫⁻ z in Set.Iio (-t), ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1) =
      ∫⁻ z in Set.Ioi t, ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1) := by
    have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_rhs => rw [← h]
    rw [setLIntegral_map measurableSet_Ioi (by fun_prop) measurable_neg]
    simp
  have hpt : ∀ z, ENNReal.ofReal (max (C * |z| - θ) 0 ^ 2) ≤ ENNReal.ofReal (C ^ 2) *
      ((Set.Ioi t).indicator (fun z => ENNReal.ofReal (z ^ 2)) z +
        (Set.Iio (-t)).indicator (fun z => ENNReal.ofReal (z ^ 2)) z) := fun z => by
    by_cases hz : t < |z|
    · have a : ENNReal.ofReal (max (C * |z| - θ) 0 ^ 2) ≤
          ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (z ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs z, ← mul_pow]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by positivity)) 2
      refine a.trans (mul_le_mul_right ?_ _)
      rcases lt_abs.1 hz with h | h
      · rw [Set.indicator_of_mem (show z ∈ Set.Ioi t from h)]; exact le_self_add
      · rw [Set.indicator_of_mem (show z ∈ Set.Iio (-t) from by simp only [Set.mem_Iio]; linarith)]
        exact le_add_self
    · push Not at hz
      rw [ht, le_div_iff₀ hC] at hz
      rw [max_eq_right (by linarith)]; simp
  refine (lintegral_mono hpt).trans ?_
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (hm.indicator measurableSet_Ioi), lintegral_indicator measurableSet_Ioi,
    lintegral_indicator measurableSet_Iio, hneg, ENNReal.ofReal_mul (sq_nonneg _)]
  gcongr
  refine (add_le_add (half_tail ht0) (half_tail ht0)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- The same for `N(0,w)`, `w ≤ S`. -/
lemma tail_flow_var {w : ℝ≥0} {S b θ : ℝ} (hS : 0 < S) (hw : (w : ℝ) ≤ S) (hb : 0 < b) (hθ : 0 < θ) :
    ∫⁻ x, ENNReal.ofReal (max (b * |x| - θ) 0 ^ 2) ∂(gaussianReal 0 w) ≤
      ENNReal.ofReal ((b * √S) ^ 2 * (2 * (θ / (b * √S) + 1 / (θ / (b * √S))) *
        Real.exp (-(θ / (b * √S)) ^ 2 / 2) / √(2 * Real.pi))) := by
  have e : gaussianReal 0 w = (gaussianReal 0 1).map (fun x => √(w : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt]
  rw [e, lintegral_map (by fun_prop) (by fun_prop)]
  refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
    (tail_flow (by positivity : 0 < b * √S) hθ)
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  have := Real.sqrt_le_sqrt hw
  gcongr

variable {Sd : Type} [MeasurableSpace Sd]

/-- With no units and no probes the pricing error is a stationary-variance-bounded AR(1): the last
pricing error is `N(0,w)` with `w ≤ σ²/(1-a²)`. -/
lemma ar_law {T : ℕ} {a κ : ℝ} (ha1 : a ^ 2 < 1) (D : Policy Sd Ub 0) {ρ : Measure Sd}
    [IsProbabilityMeasure ρ] (v : ℝ≥0) : ∀ n, ∃ w : ℝ≥0, (w : ℝ) ≤ v / (1 - a ^ 2) ∧
      (law ρ v (cm T a κ (fun _ : Fin Ub => fun _ => 0) D) n).map (fun h => lag T n h 0) =
        gaussianReal 0 w := by
  set k : Fin Ub → ℕ → ℝ := fun _ => fun _ => 0
  have hmm := cm_meas T a κ k D
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have hq : 0 ≤ (v : ℝ) / (1 - a ^ 2) := by positivity
  have hcm : ∀ n h, cm T a κ k D n h = a * lag T n h 0 := fun n h => by
    have hp : D.probe n h = 0 := abs_nonpos_iff.1 (D.probe_ok n h)
    simp [cm, hp, k, soft]
  intro n
  induction n with
  | zero =>
    refine ⟨0, by simpa using hq, ?_⟩
    have := law_prob (ρ := ρ) (v := v) hmm 0
    simp only [lag]
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  | succ n ih =>
    have := law_prob (ρ := ρ) (v := v) hmm n
    have := law_prob (ρ := ρ) (v := v) hmm (n + 1)
    by_cases hT : (n + 1) % T = 0
    · refine ⟨0, by simpa using hq, ?_⟩
      simp only [lag, hT, ite_true]
      rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
    · obtain ⟨w, hw, hl⟩ := ih
      set p : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩
      have e : (p : ℝ) = a ^ 2 := rfl
      refine ⟨p * w + v, ?_, ?_⟩
      · rw [NNReal.coe_add, NNReal.coe_mul, e]
        rw [le_div_iff₀ h1] at hw ⊢
        have : (0 : ℝ) ≤ v := v.2
        nlinarith [sq_nonneg a]
      · simp only [lag, hT, ite_false]
        show (((law ρ v (cm T a κ k D) n).prod (gaussianReal 0 v)).map _).map
          (Prod.snd : Hist Sd n × ℝ → ℝ) = _
        rw [Measure.map_map measurable_snd (meas_step hmm n)]
        have e : (Prod.snd ∘ fun p : Hist Sd n × ℝ => (p.1, cm T a κ k D n p.1 + p.2)) =
            (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (fun h => a * lag T n h 0) id := by
          funext p; simp [hcm]
        have hl0 : Measurable fun h : Hist Sd n => a * lag T n h 0 := (lag_meas T n 0).const_mul a
        rw [e, ← Measure.map_map (by fun_prop) (hl0.prodMap measurable_id),
          ← Measure.map_prod_map _ _ hl0 measurable_id, Measure.map_id]
        have e2 : (law ρ v (cm T a κ k D) n).map (fun h => a * lag T n h 0) =
            gaussianReal 0 (p * w) := by
          have : (fun h : Hist Sd n => a * lag T n h 0) = (fun x => a * x) ∘ fun h => lag T n h 0 := rfl
          rw [this, ← Measure.map_map (by fun_prop) (lag_meas T n 0), hl,
            gaussianReal_map_const_mul, mul_zero]
          rfl
        rw [e2]
        have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
          (v₁ := p * w) (v₂ := v)
        rw [add_zero] at this
        exact this

/-- Populations of units at persistence `0`. -/
noncomputable def flat (U : ℕ) (K : ℕ) (Wu : ℝ) : Fin Ub → Measure ℝ :=
  pop (U := U) (K := K) (fun _ _ => 0) (fun _ i => if (i : ℕ) = 0 then 1 else 0) Wu 1

lemma flat_one (hK : 0 < K) : ∑ i : Fin K, (if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
  rw [sum_eq_single ⟨0, hK⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h))
    (fun h => (h (mem_univ _)).elim)]
  simp

lemma flat_in {U : ℕ} (hK : 0 < K) (hU : U ≤ Ub) {Wu W R : ℝ} (hWu : 0 ≤ Wu) (hR : 0 ≤ R)
    (hW : U * Wu ≤ W) : InPop K W R (flat (Ub := Ub) U K Wu) :=
  pop_in (R0 := 0) hU hWu zero_le_one (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ i => by split_ifs <;> norm_num) (fun _ => flat_one hK) (by simpa using hR) hR hW

lemma flat_ker {U : ℕ} (hK : 0 < K) {Wu : ℝ} (hWu : 0 ≤ Wu) (i : Fin Ub) (j : ℕ) :
    ker (flat U K Wu i) j = if (i : ℕ) < U ∧ j = 0 then Wu else 0 := by
  by_cases hi : (i : ℕ) < U
  · have e : flat U K Wu i = atoms (fun a : Fin K => 1 * (fun (_ : Fin U) (_ : Fin K) => (0 : ℝ)) ⟨i, hi⟩ a)
        (fun a => Wu * (fun (_ : Fin U) (i : Fin K) => if (i : ℕ) = 0 then (1 : ℝ) else 0) ⟨i, hi⟩ a) := by
      simp [flat, pop, hi]
    rw [e, ker_atoms (h := 1) (r := fun (_ : Fin U) (_ : Fin K) => (0 : ℝ))
      (w := fun (_ : Fin U) (i : Fin K) => if (i : ℕ) = 0 then (1 : ℝ) else 0) hWu
      (fun _ i => by split_ifs <;> norm_num) ⟨i, hi⟩ j]
    unfold mo
    rw [← sum_mul, flat_one hK]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hi]
    · simp [hj.ne']
  · simp [flat, pop, hi, ker]

/-- Total masses that differ keep units apart. -/
lemma mass_dist {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |ker μ 0 - ker ν 0| ≤ rho μ ν := by
  have a := le_rho_fin (μ := μ) (ν := ν) (f := fun _ => (1 : ℝ)) ⟨by simp, by simp⟩
  have b := le_rho_fin (μ := μ) (ν := ν) (f := fun _ => (-1 : ℝ)) ⟨by simp, by simp⟩
  have e : ∀ μ : Measure ℝ, ker μ 0 = ∫ _x, (1 : ℝ) ∂μ := fun μ => by simp [ker]
  rw [integral_neg, integral_neg] at b
  rw [e, e, abs_le']; constructor <;> linarith

/-- **Theorem `rate_standing`(iv).** If the rate is always `0` and two units are allowed, no number of
dates, no probes and no estimator reach `d ≤ ε < W/4` with probability `3/4`. -/
theorem standing_zero (hK : 0 < K) (hUb : 2 ≤ Ub) {W R ε : ℝ} (hW : 0 < W) (hR : 0 ≤ R)
    (hε : ε < W / 4) {T n : ℕ} {a κ σ : ℝ} {ρ : Measure Sd} [IsProbabilityMeasure ρ]
    {D : Policy Sd Ub V} (hD : ∀ n u g, D.rate n u g = 0) (Ph : Hist Sd n → Fin Ub → Measure ℝ) :
    ¬ Learns K W R 0 ε T a κ σ ρ D n Ph := by
  intro hL
  have A := flat_in (R := R) (W := W) (Wu := W / 2) hK hUb (by positivity) hR (by push_cast; linarith)
  have A' := flat_in (R := R) (W := W) (Wu := W) (U := 1) (Ub := Ub) hK (by omega) hW.le hR (by simp)
  have m : ∀ {U : ℕ} {Wu : ℝ}, 0 ≤ Wu → ∀ i : Fin Ub,
      flat U K Wu i = 0 ∨ 0 ≤ ker (flat U K Wu i) 0 := fun h i => Or.inr (by
    rw [flat_ker hK h]; split_ifs <;> simp [h])
  obtain ⟨e1, s1⟩ := hL.2 _ A (m (by positivity))
  obtain ⟨e0, s0⟩ := hL.2 _ A' (m hW.le)
  have hs : ∀ q : ℝ, soft q 0 = q := fun q => by simp [soft, sign_mul_abs]
  have hcm : cm T a κ (fun u => ker (flat (Ub := Ub) 2 K (W / 2) u)) D =
      cm T a κ (fun u => ker (flat (Ub := Ub) 1 K W u)) D := by
    funext n g
    unfold cm
    simp only [hD, hs]
    congr 3
    rw [sum_comm, sum_comm (s := univ) (t := range n)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_mul]
    congr 1
    simp only [flat_ker hK hW.le, flat_ker hK (by positivity : 0 ≤ W / 2)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [and_true]
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hUb
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 then W / 2 else 0),
        Fin.sum_univ_eq_sum_range (fun i => if i < 1 then W else 0), add_comm 2 N]
      rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ',
        sum_eq_zero fun i _ => by simp, sum_eq_zero fun i _ => by simp]
      norm_num
    · simp [hj.ne']
  rw [hcm] at s1
  have pr := law_prob (ρ := ρ) (v := (σ ^ 2).toNNReal)
    (cm_meas T a κ (fun u => ker (flat (Ub := Ub) 1 K W u)) D) n
  have c0 := probReal_compl_eq_one_sub (μ := law ρ (σ ^ 2).toNNReal
    (cm T a κ (fun u => ker (flat (Ub := Ub) 1 K W u)) D) n) e0
  have hsub := measureReal_mono (μ := law ρ (σ ^ 2).toNNReal
    (cm T a κ (fun u => ker (flat (Ub := Ub) 1 K W u)) D) n)
    (s₁ := {h | dPop (Ph h) (flat 2 K (W / 2)) ≤ ε}) (s₂ := {h | dPop (Ph h) (flat 1 K W) ≤ ε}ᶜ)
    (fun g a1 a0 => apart (by omega) (hL.1 g) (InPop.fin A) (InPop.fin A') ⟨0, by omega⟩ (fun i => by
      have := InPop.fin A ⟨0, by omega⟩
      have := InPop.fin A' i
      refine lt_of_lt_of_le ?_ mass_dist
      rw [flat_ker hK hW.le, flat_ker hK (by positivity)]
      simp only [Nat.zero_lt_two, and_self, ite_true, and_true]
      split_ifs
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [sub_zero, abs_of_nonneg (by positivity)]; linarith) a1 a0)
  linarith

/-- **Theorem `rate_standing`(i).** If every rate charged is at least `θ > 0`, however and unit by unit,
then for small `ε` at least `exp((1-a²)θ²/(18σ²ε²))` records of `T` dates are needed. -/
theorem standing_lower (hK : 0 < K) (hUb : 0 < Ub) {a κ σ W R θ : ℝ} (ha1 : a ^ 2 < 1) (hκ : 0 < κ)
    (hσ : 0 < σ) (hW : 0 < W) (hR : 0 ≤ R) (hθ : 0 < θ) {T : ℕ} (hT : 0 < T) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (N : ℕ) (Sd : Type) [MeasurableSpace Sd] (ρ : Measure Sd)
      [IsProbabilityMeasure ρ] (D : Policy Sd Ub 0) (Ph : Hist Sd (N * T) → Fin Ub → Measure ℝ),
      (∀ n u g, θ ≤ D.rate n u g) → Learns K W R 0 ε T a κ σ ρ D (N * T) Ph →
      Real.exp ((1 - a ^ 2) * θ ^ 2 / (18 * σ ^ 2 * ε ^ 2)) ≤ N := by
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  set v := (σ ^ 2).toNNReal with hvdef
  have hvv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  set S := σ ^ 2 / (1 - a ^ 2) with hS
  have hS0 : 0 < S := by positivity
  set τ := θ / (3 * √S) with hτ
  have hτ0 : 0 < τ := by positivity
  set A := κ ^ 2 * (3 * √S) ^ 2 * 2 / √(2 * Real.pi) / (2 * σ ^ 2) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min 1 (min (W / 3) (Real.log (4 / 3) / (T * A * (τ + 1 / τ)))), by positivity, ?_⟩
  intro ε hε hε0 N Sd _ ρ _ D Ph hD hL
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεW : 3 * ε ≤ W := by
    have := hε0.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hεT : ε * (T * A * (τ + 1 / τ)) ≤ Real.log (4 / 3) := by
    have := hε0.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the empty population and one unit of mass `3ε`
  have Q0 := flat_in (R := R) (W := W) (Wu := 0) (U := 0) (Ub := Ub) hK (by omega) le_rfl hR
    (by simpa using hW.le)
  have Q1 := flat_in (R := R) (W := W) (Wu := 3 * ε) (U := 1) (Ub := Ub) hK (by omega)
    (by positivity) hR (by simpa using hεW)
  have m : ∀ {U : ℕ} {Wu : ℝ}, 0 ≤ Wu → ∀ i : Fin Ub,
      flat U K Wu i = 0 ∨ 0 ≤ ker (flat U K Wu i) 0 := fun h i => Or.inr (by
    rw [flat_ker hK h]; split_ifs <;> simp [h])
  have need := learns_kl hσ hL Q0 Q1 (m le_rfl) (m (by positivity)) (fun g a0 a1 =>
    apart (by omega) (hL.1 g) (InPop.fin Q1) (InPop.fin Q0) ⟨0, hUb⟩ (fun i => by
      have := InPop.fin Q1 ⟨0, hUb⟩
      have := InPop.fin Q0 i
      refine lt_of_lt_of_le ?_ mass_dist
      rw [flat_ker hK le_rfl, flat_ker hK (by positivity)]
      simp only [zero_lt_one, and_self, ite_true, not_lt_zero, false_and, ite_false, sub_zero]
      rw [abs_of_nonneg (by positivity)]; linarith) a1 a0)
  have k0 : (fun u => ker (flat (Ub := Ub) 0 K 0 u)) = fun _ => fun _ => 0 := by
    funext u j; rw [flat_ker hK le_rfl]; simp
  rw [k0] at need
  set k1 : Fin Ub → ℕ → ℝ := fun u => ker (flat (Ub := Ub) 1 K (3 * ε) u) with hk1
  set t := θ / (3 * ε * √S) with ht
  have ht' : t = τ / ε := by rw [ht, hτ]; field_simp
  have ht0 : 0 < t := by positivity
  set B := κ ^ 2 * ((3 * ε * √S) ^ 2 * (2 * (t + 1 / t) * Real.exp (-t ^ 2 / 2) / √(2 * Real.pi)))
    with hB
  have hB0 : 0 ≤ B := by positivity
  have hdate : ∀ n, ∫⁻ g, ENNReal.ofReal
      ((cm T a κ (fun _ => fun _ => 0) D n g - cm T a κ k1 D n g) ^ 2)
      ∂(law ρ v (cm T a κ (fun _ => fun _ => 0) D) n) ≤ ENNReal.ofReal B := fun n => by
    obtain ⟨w, hw, hl⟩ := ar_law (T := T) (κ := κ) ha1 D (ρ := ρ) v n
    rw [hvv, ← hS] at hw
    have hpt : ∀ g, ENNReal.ofReal ((cm T a κ (fun _ => fun _ => 0) D n g - cm T a κ k1 D n g) ^ 2) ≤
        ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal (max (3 * ε * |lag T n g 0| - θ) 0 ^ 2) := fun g => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : cm T a κ (fun _ => fun _ => 0) D n g - cm T a κ k1 D n g =
          -(κ * ∑ u, soft (∑ i ∈ range n, k1 u i * lag T n g i) (D.rate n u g)) := by
        unfold cm; simp [soft]
      rw [e, neg_sq, mul_pow, ← sq_abs (∑ u, _)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
      have single : ∀ u, |soft (∑ i ∈ range n, k1 u i * lag T n g i) (D.rate n u g)| ≤
          if u = ⟨0, hUb⟩ then max (3 * ε * |lag T n g 0| - θ) 0 else 0 := fun u => by
        have sm : |soft (∑ i ∈ range n, k1 u i * lag T n g i) (D.rate n u g)| ≤
            max (|∑ i ∈ range n, k1 u i * lag T n g i| - D.rate n u g) 0 := by
          unfold soft
          rw [abs_mul, abs_of_nonneg (a := max _ _) (le_max_right _ _)]
          refine mul_le_of_le_one_left (le_max_right _ _) ?_
          rcases lt_trichotomy (∑ i ∈ range n, k1 u i * lag T n g i) 0 with h | h | h
          · simp [sign_neg h]
          · simp [h]
          · simp [sign_pos h]
        refine sm.trans ?_
        split_ifs with hu
        · refine max_le_max (sub_le_sub ?_ (hD n u g)) le_rfl
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ i ∈ range n, if i = 0 then 3 * ε * |lag T n g 0| else 0 :=
                sum_le_sum fun i _ => by
                  simp only [hk1]
                  rw [flat_ker hK (by positivity), hu]
                  by_cases hi : i = 0
                  · subst hi; simp [abs_mul, abs_of_pos hε]
                  · simp [hi]
            _ ≤ _ := by
                rw [sum_ite_eq' (range n) 0]; split_ifs
                · exact le_rfl
                · positivity
        · have hu' : ¬ (u : ℕ) < 1 := fun h => hu (Fin.ext (by simp; omega))
          have : ∑ i ∈ range n, k1 u i * lag T n g i = 0 := sum_eq_zero fun i _ => by
            simp only [hk1]; rw [flat_ker hK (by positivity)]; simp [hu']
          rw [this, abs_zero]
          exact max_le (by linarith [D.rate_nonneg n u g]) le_rfl
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => single u).trans ?_)
      rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB, ENNReal.ofReal_mul (sq_nonneg κ)]
    refine mul_le_mul_right ?_ _
    have := tail_flow_var hS0 hw (by positivity : 0 < 3 * ε) hθ
    rw [← hl, lintegral_map (by fun_prop) (lag_meas T n 0)] at this
    exact this
  obtain ⟨i1, i2⟩ := kl_dates hv D hB0 hdate (N * T)
  have fin := (need i1).trans i2
  have hexp : Real.exp (-t ^ 2 / 2) * Real.exp ((1 - a ^ 2) * θ ^ 2 / (18 * σ ^ 2 * ε ^ 2)) = 1 := by
    rw [← Real.exp_add]
    have : -t ^ 2 / 2 + (1 - a ^ 2) * θ ^ 2 / (18 * σ ^ 2 * ε ^ 2) = 0 := by
      have : t ^ 2 = θ ^ 2 * (1 - a ^ 2) / (9 * ε ^ 2 * σ ^ 2) := by
        rw [ht, div_pow, mul_pow, Real.sq_sqrt hS0.le, hS]; field_simp; norm_num
      rw [this]; field_simp; ring
    rw [this, Real.exp_zero]
  set X := Real.exp ((1 - a ^ 2) * θ ^ 2 / (18 * σ ^ 2 * ε ^ 2))
  have hX : 0 < X := Real.exp_pos _
  have hBv : B / (2 * v) = A * ε ^ 2 * (t + 1 / t) * Real.exp (-t ^ 2 / 2) := by
    rw [hvv, hB, hA]; ring
  have hsm : A * ε ^ 2 * (t + 1 / t) ≤ A * (τ + 1 / τ) * ε := by
    have : ε ^ 2 * (t + 1 / t) = ε * τ + ε ^ 3 / τ := by rw [ht']; field_simp
    have h3 : ε ^ 3 / τ ≤ ε / τ := by
      gcongr
      calc ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
        _ = ε := pow_one ε
    calc _ = A * (ε * τ + ε ^ 3 / τ) := by rw [← this]; ring
      _ ≤ A * (ε * τ + ε / τ) := by gcongr
      _ = _ := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : Real.log (4 / 3) * X ≤ N * Real.log (4 / 3) := by
    calc _ ≤ ((N * T : ℕ) : ℝ) * (B / (2 * v)) * X := by gcongr
      _ = N * T * (A * ε ^ 2 * (t + 1 / t)) * (Real.exp (-t ^ 2 / 2) * X) := by
          rw [hBv]; push_cast; ring
      _ ≤ N * T * (A * (τ + 1 / τ) * ε) * 1 := by rw [hexp]; gcongr
      _ = N * (ε * (T * A * (τ + 1 / τ))) := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_left (by linarith) hlog
end Standing

end V77Notice

#print axioms V77Notice.jac_moment
#print axioms V77Notice.jac_atoms
#print axioms V77Notice.nod_cheb
#print axioms V77Notice.nod_inj
#print axioms V77Notice.nod_sum
#print axioms V77Notice.nod_top
#print axioms V77Notice.hard_kinks
#print axioms V77Notice.three_two
#print axioms V77Notice.flow_gap
#print axioms V77Notice.window_info
#print axioms V77Notice.third
#print axioms V77Notice.date_any
#print axioms V77Notice.date_menu
#print axioms V77Notice.info_order
#print axioms V77Notice.kl_dates
#print axioms V77Notice.kinks_low
#print axioms V77Notice.notice_lower
#print axioms V77Notice.announced_lower
#print axioms V77Notice.few_units
#print axioms V77Notice.few_units_three
#print axioms V77Notice.order_react
#print axioms V77Notice.order_announced
#print axioms V77Notice.menu_enough
#print axioms V77Notice.menu_needed
#print axioms V77Notice.curve_separates
#print axioms V77Notice.curve_match
#print axioms V77Notice.curve_match_desc
#print axioms V77Notice.curve_sharp
#print axioms V77Notice.standing_menu
#print axioms V77Notice.tail_flow
#print axioms V77Notice.standing_zero
#print axioms V77Notice.standing_lower
