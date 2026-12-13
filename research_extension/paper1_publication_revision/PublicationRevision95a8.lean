import PublicationRevision95a6

/-!
# Paper 1, Revision 95a8: Christoffel numbers and Proposition T2.2

* `appendix_T1_5_i`: the weights of every rule with `K` distinct nodes that is exact through degree `2K - 2` are
  `1/∑_{j<K} p_j(s_i)²`, for every orthonormal sequence of polynomials `p_j` of degree `j`; in particular they are
  positive.
* `appendix_T2_2`: for every `K ≥ 2` the largest Gauss-Radau weight exceeds the largest Gauss weight.
* `appendix_T2_2_asymptotic`: the difference is `π/(4K²)` up to `C/K³`, with one constant `C` for all `K ≥ 2`.
-/

open Polynomial Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95A

open CurrentMM

/-- Orthonormal polynomials of the uniform probability on `[-1, 1]`: degree `j` and `(1/2)∫ p_i p_j = 1{i = j}`. -/
structure Orthonormal (p : ℕ → ℝ[X]) : Prop where
  degree : ∀ j, (p j).natDegree = j
  orth : ∀ i j, polyDefInt (p i*p j)/2 = if i = j then 1 else 0

/-- The function `λ_K` of Appendix Section T1.2. -/
noncomputable def christoffel (p : ℕ → ℝ[X]) (K : ℕ) (s : ℝ) : ℝ := 1/∑ j ∈ Finset.range K, (p j).eval s^2

/-- **Lemma T1.5(i).** -/
theorem appendix_T1_5_i {K : ℕ} (p : ℕ → ℝ[X]) (hp : Orthonormal p) {t ω : Fin K → ℝ}
    (hex : ExactOn (2*K-2) t ω) (i : Fin K) : ω i = christoffel p K (t i) ∧ 0 < ω i := by
  classical
  let V : Matrix (Fin K) (Fin K) ℝ := fun j m => (p j).eval (t m)
  have h1 : V*(Matrix.diagonal ω*V.transpose) = 1 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (p j*p l).natDegree ≤ 2*K-2 := by
      refine natDegree_mul_le.trans ?_
      rw [hp.degree, hp.degree]; omega
    have h2 := hex _ hd
    rw [hp.orth] at h2
    simp only [Fin.ext_iff]
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, eval_mul]; simp only [V]; ring
  have h2 := mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 i) i
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h3
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply] at h3
  have h4 : ω i*∑ j ∈ Finset.range K, (p j).eval (t i)^2 = 1 := by
    rw [← h3, ← Fin.sum_univ_eq_sum_range (fun j => (p j).eval (t i)^2) K, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [V]; ring
  have h5 : 0 ≤ ∑ j ∈ Finset.range K, (p j).eval (t i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ∑ j ∈ Finset.range K, (p j).eval (t i)^2 ≠ 0 := fun h => by rw [h, mul_zero] at h4; norm_num at h4
  have h7 : ω i = christoffel p K (t i) := by rw [christoffel, eq_div_iff h6]; exact h4
  exact ⟨h7, by rw [h7, christoffel]; exact one_div_pos.mpr (lt_of_le_of_ne h5 (Ne.symm h6))⟩

/-- The normalized Legendre polynomials are orthonormal. -/
noncomputable def legN (j : ℕ) : ℝ[X] := C (Real.sqrt (2*j+1))*leg j

theorem legN_orthonormal : Orthonormal legN := by
  have hs (j : ℕ) : 0 < Real.sqrt (2*(j:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun j => by rw [legN, natDegree_C_mul (hs j).ne', (leg_degree j).1], fun i j => ?_⟩
  have e : legN i*legN j = C (Real.sqrt (2*i+1)*Real.sqrt (2*j+1))*(leg i*leg j) := by rw [legN, legN, C_mul]; ring
  rw [e, polyDefInt_C_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [mul_comm (leg i), leg_orth j (leg i) (by rw [leg_deg]; exact_mod_cast h), ite_eq_right h.ne]; ring
  · rw [leg_norm, ite_eq_left rfl, Real.mul_self_sqrt (by positivity)]; field_simp
  · rw [leg_orth i (leg j) (by rw [leg_deg]; exact_mod_cast h), ite_eq_right h.ne']; ring

/-- The Christoffel-Darboux formula on the diagonal. -/
theorem christoffel_sum (k : ℕ) (x : ℝ) :
    (1-x^2)*∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*(leg j).eval x^2 =
      ((k:ℝ)+1)^2*((leg (k+1)).eval x^2+(leg k).eval x^2-2*x*(leg (k+1)).eval x*(leg k).eval x) := by
  induction k with
  | zero => simp [leg]; ring
  | succ k ih =>
    have h := congrArg (eval x) (leg_rec k)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one, eval_X] at h
    rw [Finset.sum_range_succ, mul_add, ih]
    set a := (leg k).eval x
    set b := (leg (k+1)).eval x
    set c := (leg (k+1+1)).eval x
    have h' : ((k:ℝ)+2)*c = (2*k+3)*x*b-(k+1)*a := h
    push_cast
    linear_combination (-((k:ℝ)+2)*c+2*((k:ℝ)+2)*x*b-((2*k+3)*x*b-(k+1)*a))*h'

theorem leg_sys (k : ℕ) (hk : 1 ≤ k) : LegSys ((k:ℝ)+1) (fun x => (leg (k+1)).eval x) fun x => (leg k).eval x := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd := leg_deriv k
  refine ⟨by linarith, (leg (k+1)).continuous, (leg k).continuous, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hy := LegSys.y_pos hx
    have h := congrArg (eval x) hd.1
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_one, eval_X, eval_pow] at h
    refine (p1_poly_hasDerivAt (leg (k+1)) x).congr_deriv ?_
    rw [eq_div_iff hy.ne']; linarith
  · have hy := LegSys.y_pos hx
    have h := congrArg (eval x) hd.2
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_one, eval_X, eval_pow] at h
    refine (p1_poly_hasDerivAt (leg k) x).congr_deriv ?_
    rw [eq_div_iff hy.ne']; linarith
  · have hy := LegSys.y_pos hx
    have h := christoffel_sum k x
    have h1 : (1:ℝ) ≤ ∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*(leg j).eval x^2 := by
      have := Finset.single_le_sum (f := fun j : ℕ => (2*(j:ℝ)+1)*(leg j).eval x^2) (fun j _ => by positivity)
        (Finset.mem_range.mpr (Nat.succ_pos k))
      simpa [leg] using this
    have h2 : 0 < ((k:ℝ)+1)^2*((leg (k+1)).eval x^2+(leg k).eval x^2-2*x*(leg (k+1)).eval x*(leg k).eval x) := by
      rw [← h]; positivity
    exact (pos_iff_pos_of_mul_pos h2).mp (by positivity)

/-- The weight of an admissible rule at an interior node. -/
theorem weight_eq {k : ℕ} {s ω : Fin (k+1) → ℝ} (hex : ExactOn (2*(k+1)-2) s ω) (i : Fin (k+1))
    (hi : s i ∈ Ioo (-1:ℝ) 1) :
    ω i = 1/LegSys.S ((k:ℝ)+1) (fun x => (leg (k+1)).eval x) (fun x => (leg k).eval x) (s i) := by
  rw [(appendix_T1_5_i legN legN_orthonormal hex i).1, christoffel]
  have hy := LegSys.y_pos hi
  congr 1
  rw [LegSys.S, eq_div_iff hy.ne', ← christoffel_sum, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [legN, eval_mul, eval_C, mul_pow, Real.sq_sqrt (by positivity)]

theorem leg_zero (m : ℕ) : (leg (2*m)).eval 0^2 = cbeta m^2 ∧ (leg (2*m+1)).eval 0 = 0 := by
  induction m with
  | zero => simp [leg, cbeta]
  | succ m ih =>
    have h1 := congrArg (eval 0) (leg_rec (2*m))
    have h2 := congrArg (eval 0) (leg_rec (2*m+1))
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one, eval_X, mul_zero, zero_mul, zero_sub]
        at h1 h2
    push_cast at h1 h2
    constructor
    · rw [show 2*(m+1) = 2*m+2 by ring, cbeta_succ, mul_pow, ← ih.1]
      have h3 : (leg (2*m+2)).eval 0 = -((2*m+1)/(2*m+2)*(leg (2*m)).eval 0) := by
        have : (2*(m:ℝ)+2) ≠ 0 := by positivity
        field_simp; linarith
      rw [h3]; ring
    · rw [show 2*(m+1)+1 = 2*m+1+2 by ring]
      rw [ih.2, mul_zero, neg_zero] at h2
      have : (2*(m:ℝ)+1+2) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h2).resolve_left this

/-- The sign of both functions can be changed at once. -/
theorem S_neg (K : ℝ) (A B : ℝ → ℝ) (x : ℝ) : LegSys.S K (fun x => -A x) (fun x => -B x) x = LegSys.S K A B x := by
  unfold LegSys.S; ring_nf

theorem H_neg (K : ℝ) (A B : ℝ → ℝ) (x : ℝ) : LegSys.H K (fun x => -A x) (fun x => -B x) x = LegSys.H K A B x := by
  unfold LegSys.H; ring_nf

/-- Size of `S` at a point whose energy `H` is at most the one at zero plus `e`. -/
theorem S_le_of_H {K e u : ℝ} {A B : ℝ → ℝ} (h : LegSys K A B) (hu : u ∈ Ioo (-1:ℝ) 1)
    (hH : LegSys.H K A B u ≤ LegSys.H K A B 0+e) :
    LegSys.S K A B u ≤ K^2*(A 0^2+B 0^2)*
      Real.exp (1/K*(B u^2/(A u^2+B u^2))-1/K*(B 0^2/(A 0^2+B 0^2))+e)/(1-u^2) := by
  have hy := LegSys.y_pos hu
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
  have hN := h.pos u hu
  have hN0 := h.pos 0 h0
  have hE0 := h.energy_pos h0
  unfold LegSys.H at hH
  simp only [mul_zero, zero_mul, sub_zero] at hH hN0
  have h1 : A u^2+B u^2-2*u*A u*B u ≤ (A 0^2+B 0^2)*
      Real.exp (1/K*(B u^2/(A u^2+B u^2))-1/K*(B 0^2/(A 0^2+B 0^2))+e) := by
    rw [← Real.log_le_log_iff hN (by positivity), Real.log_mul hE0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  unfold LegSys.S
  refine div_le_div_of_nonneg_right ?_ hy.le
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg K)]

section Largest

variable {k : ℕ}

/-- `K² + K + 1/2` times `P_K(0)²` plus `K² P_{K-1}(0)²`: the lower bound of `S` at all Gauss nodes. -/
noncomputable def gaussFloor (k : ℕ) : ℝ :=
  (((k:ℝ)+1)^2+((k:ℝ)+1)+1/2)*(leg (k+1)).eval 0^2+((k:ℝ)+1)^2*(leg k).eval 0^2

theorem gaussFloor_pos (hk : 1 ≤ k) : 0 < gaussFloor k := by
  have h := (leg_sys k hk).energy_pos (x := 0) (by norm_num)
  unfold gaussFloor
  nlinarith [sq_nonneg ((leg (k+1)).eval 0), sq_nonneg ((leg k).eval 0), (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg ((leg (k+1)).eval 0)),
    mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg ((leg k).eval 0)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (Nat.cast_nonneg k : (0:ℝ) ≤ k))
        (sq_nonneg ((leg k).eval 0)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (Nat.cast_nonneg k : (0:ℝ) ≤ k))
      (sq_nonneg ((leg (k+1)).eval 0))]

theorem gauss_node_iff {s ω : Fin (k+1) → ℝ} (hk : 1 ≤ k) (h : GaussRule (k+1) s ω) (x : ℝ) :
    (leg (k+1)).eval x = 0 ↔ ∃ i, s i = x := by
  rw [h.node_poly (by omega), eval_mul, eval_C, mul_eq_zero, or_iff_right (legLead_pos (k+1)).ne', nodePoly_eval]

theorem radau_node_iff {s ω : Fin (k+1) → ℝ} (h : RadauRule (k+1) s ω) (x : ℝ) :
    (leg (k+1)).eval x+(leg k).eval x = 0 ↔ ∃ i, s i = x := by
  rw [← eval_add, h.node_poly, eval_mul, eval_C, mul_eq_zero, or_iff_right (legLead_pos (k+1)).ne', nodePoly_eval]

/-- Every Gauss weight is at most `1/gaussFloor`. -/
theorem gauss_weight_le (hk : 1 ≤ k) {s ω : Fin (k+1) → ℝ} (h : GaussRule (k+1) s ω) (i : Fin (k+1)) :
    ω i ≤ 1/gaussFloor k := by
  have hi : s i ∈ Ioo (-1:ℝ) 1 := (h.facts (by omega)).1 i
  rw [weight_eq (fun p hp => h.exact p (by omega)) i hi]
  exact one_div_le_one_div_of_le (gaussFloor_pos hk)
    ((leg_sys k hk).S_gauss_ge hi ((gauss_node_iff hk h (s i)).mpr ⟨i, rfl⟩))

/-- The distance of the interior Radau nodes from `-1` is at least `1/K²`. -/
theorem radau_interior {x : ℝ} (hx : x ∈ Ioc (-1:ℝ) 0) (h0 : (leg (k+1)).eval x+(leg k).eval x = 0) :
    1 ≤ ((k:ℝ)+1)^2*(1+x) := by
  have hd := leg_deriv k
  set R : ℝ[X] := leg (k+1)+leg k with hR
  set V : ℝ[X] := leg k-leg (k+1) with hV
  have hRd : (1-X)*R.derivative = ((k:ℝ[X])+1)*V := by
    have hne : (1+X : ℝ[X]) ≠ 0 := fun h => by have := congrArg (eval 0) h; simp at this
    apply mul_left_cancel₀ hne
    rw [hR, hV, derivative_add]; linear_combination hd.1+hd.2
  have hVd : (1+X)*V.derivative = -((k:ℝ[X])+1)*R := by
    have hne : (1-X : ℝ[X]) ≠ 0 := fun h => by have := congrArg (eval 0) h; simp at this
    apply mul_left_cancel₀ hne
    rw [hR, hV, derivative_sub]; linear_combination hd.2-hd.1
  have hRd' (z : ℝ) : (1-z)*R.derivative.eval z = ((k:ℝ)+1)*V.eval z := by
    simpa using congrArg (eval z) hRd
  have hVd' (z : ℝ) : (1+z)*V.derivative.eval z = -((k:ℝ)+1)*R.eval z := by
    simpa [neg_add, sub_eq_add_neg] using congrArg (eval z) hVd
  have hRm : R.eval (-1) = 0 := by
    rw [hR, eval_add, (leg_eval_one _).2, (leg_eval_one _).2, pow_succ]; ring
  have hVm : |V.eval (-1)| = 2 := by
    rw [hV, eval_sub, (leg_eval_one _).2, (leg_eval_one _).2, pow_succ,
      show (-1:ℝ)^k-(-1)^k*(-1) = 2*(-1)^k by ring, abs_mul, abs_pow]; norm_num
  have hRx : R.eval x = 0 := by rw [hR, eval_add]; exact h0
  obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero (f := fun z => R.eval z) hx.1 R.continuous.continuousOn
    (by rw [hRm, hRx]) fun z _ => p1_poly_hasDerivAt R z
  have hVξ : V.eval ξ = 0 := by
    have h1 := hRd' ξ
    rw [hξ0, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  obtain ⟨z₀, hz₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨-1, left_mem_Icc.mpr hξ.1.le⟩ : (Icc (-1) ξ).Nonempty)
    (V.continuous.abs.continuousOn)
  set M := |V.eval z₀| with hM
  have hM2 : 2 ≤ M := by rw [← hVm]; exact hmax (left_mem_Icc.mpr hξ.1.le)
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hξ0' : ξ < 0 := hξ.2.trans_le hx.2
  have hRb : ∀ z ∈ Icc (-1) ξ, |R.eval z| ≤ ((k:ℝ)+1)*M*(1+z) := by
    intro z hz
    have h1 := (convex_Icc (-1) ξ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => R.eval z)
      (f' := fun z => R.derivative.eval z) (C := ((k:ℝ)+1)*M)
      (fun y _ => (p1_poly_hasDerivAt R y).hasDerivWithinAt) (fun y hy => by
        have h2 := hRd' y
        have h3 : 1 ≤ 1-y := by linarith [hy.2]
        have h4 : |V.eval y| ≤ M := hmax hy
        rw [Real.norm_eq_abs]
        have h5 : (1-y)*|R.derivative.eval y| = ((k:ℝ)+1)*|V.eval y| := by
          rw [← abs_of_pos (by linarith : 0 < 1-y), ← abs_mul, h2, abs_mul, abs_of_pos (by positivity)]
        calc |R.derivative.eval y| ≤ (1-y)*|R.derivative.eval y| := le_mul_of_one_le_left (abs_nonneg _) h3
          _ = ((k:ℝ)+1)*|V.eval y| := h5
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)) (left_mem_Icc.mpr hξ.1.le) hz
    simp only [hRm, sub_zero, Real.norm_eq_abs] at h1
    rwa [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z- -1), sub_neg_eq_add, add_comm z] at h1
  have hz₀ξ : z₀ < ξ := by
    rcases hz₀.2.eq_or_lt with h1 | h1
    · exfalso; rw [hM, h1, hVξ, abs_zero] at hM2; norm_num at hM2
    · exact h1
  obtain ⟨c, hc, hc1⟩ := exists_hasDerivAt_eq_slope (fun z => V.eval z) (fun z => V.derivative.eval z) hz₀ξ
    V.continuous.continuousOn fun z _ => p1_poly_hasDerivAt V z
  rw [hVξ, zero_sub, eq_div_iff (by linarith)] at hc1
  have hc' : c ∈ Icc (-1) ξ := ⟨hz₀.1.trans hc.1.le, hc.2.le⟩
  have hcp : 0 < 1+c := by linarith [hz₀.1, hc.1]
  have h6 : |V.derivative.eval c| ≤ ((k:ℝ)+1)^2*M := by
    have h7 : (1+c)*|V.derivative.eval c| = ((k:ℝ)+1)*|R.eval c| := by
      rw [← abs_of_pos hcp, ← abs_mul, hVd', abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (k:ℝ)+1)]
    have h8 : (1+c)*|V.derivative.eval c| ≤ (1+c)*(((k:ℝ)+1)^2*M) := by
      rw [h7]
      calc _ ≤ ((k:ℝ)+1)*(((k:ℝ)+1)*M*(1+c)) := mul_le_mul_of_nonneg_left (hRb c hc') (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h8 hcp
  have h9 : M ≤ ((k:ℝ)+1)^2*M*(ξ-z₀) := by
    calc M = |V.derivative.eval c*(ξ-z₀)| := by rw [hc1, abs_neg]
      _ = |V.derivative.eval c| * (ξ-z₀) := by rw [abs_mul, abs_of_pos (by linarith : 0 < ξ-z₀)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by linarith)
  have h10 : 1 ≤ ((k:ℝ)+1)^2*(ξ-z₀) := by
    have : M*1 ≤ M*(((k:ℝ)+1)^2*(ξ-z₀)) := by rw [mul_one]; linarith
    exact le_of_mul_le_mul_left this (by linarith)
  refine h10.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [hz₀.1, hξ.2]

/-- Every interior Gauss-Radau weight is at most `(1 + 1/(2K) + 1/K²)/gaussFloor`. -/
theorem radau_weight_le (hk : 1 ≤ k) {s ω : Fin (k+1) → ℝ} (h : RadauRule (k+1) s ω) (i : Fin (k+1))
    (hi : s i ∈ Ioo (-1:ℝ) 1) :
    ω i ≤ (2*((k:ℝ)+1)^2+((k:ℝ)+1)+2)/(2*((k:ℝ)+1)^2)*(1/gaussFloor k) := by
  have h0 := (radau_node_iff h (s i)).mpr ⟨i, rfl⟩
  have hb := (leg_sys k hk).S_radau_bound hi h0
  rw [weight_eq h.exact i hi]
  set x := s i
  set K : ℝ := (k:ℝ)+1 with hKdef
  have hK : 2 ≤ K := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                        linarith
  have hfl := gaussFloor_pos hk
  have hy := LegSys.y_pos hi
  have hs := Real.sqrt_pos.mpr hy
  have hs2 := Real.sq_sqrt hy.le
  have hs1 : Real.sqrt (1-x^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
  set q := Real.sqrt (1-x^2)
  have hnum : q*(2*K^2+K+(1-x)/4)+(1-x)*(1+x^2)/(4*q) ≤ 2*K^2+K+2 := by
    rcases le_total 0 x with hx | hx
    · have h1 : 1-x ≤ q := by
        by_contra hc
        push Not at hc
        nlinarith [hi.2]
      have h2 : (1-x)*(1+x^2)/(4*q) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hi.2, mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+x^2 by positivity)]
      have h3 : q*(2*K^2+K+(1-x)/4) ≤ 1*(2*K^2+K+1/4) :=
        mul_le_mul hs1 (by linarith) (by nlinarith [hi.2]) zero_le_one
      linarith
    · have h1 := radau_interior ⟨hi.1, hx⟩ h0
      rw [← hKdef] at h1
      have h2 : 1 ≤ K*q := by
        have h3 : 1^2 ≤ (K*q)^2 := by rw [mul_pow, hs2]; nlinarith [hi.1, mul_nonneg (sq_nonneg K) (neg_nonneg.mpr hx)]
        exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).mp h3
      have h4 : (1-x)*(1+x^2)/(4*q) ≤ 1/q := by
        rw [div_le_div_iff₀ (by positivity) hs]
        nlinarith [hi.1, mul_le_mul (show 1-x ≤ 2 by linarith [hi.1]) (show 1+x^2 ≤ 2 by nlinarith [hi.1, hi.2])
          (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
      have h5 : 1/q ≤ K := by rw [div_le_iff₀ hs]; exact h2
      have h6 : q*(2*K^2+K+(1-x)/4) ≤ q*(2*K^2+K+1/2) := mul_le_mul_of_nonneg_left (by linarith [hi.1]) hs.le
      have h7 : 0 ≤ (1-q)*(2*K^2+K+1/2-1/q) := mul_nonneg (by linarith) (by nlinarith)
      have h8 : q*(1/q) = 1 := mul_one_div_cancel hs.ne'
      nlinarith
  have h2 : gaussFloor k*(1/LegSys.S K (fun x => (leg (k+1)).eval x) (fun x => (leg k).eval x) x) ≤
      (2*K^2+K+2)/(2*K^2) := hb.trans (div_le_div_of_nonneg_right hnum (by positivity))
  rw [mul_one_div, le_div_iff₀ hfl, mul_comm]
  exact h2

/-- Odd `K = 2m + 1`: the Gauss node zero and a Radau node to its left. -/
theorem odd_nodes (m : ℕ) (hm : 1 ≤ m) (hk : k = 2*m) :
    (leg (k+1)).eval 0 = 0 ∧ gaussFloor k = ((k:ℝ)+1)^2*cbeta m^2 ∧
    ∃ u ∈ Ioo (-1:ℝ) 1, u^2 ≤ (Real.pi/(2*((k:ℝ)+1)))^2 ∧ (leg (k+1)).eval u+(leg k).eval u = 0 ∧
      LegSys.S ((k:ℝ)+1) (fun x => eval x (leg (k+1)))
        (fun x => eval x (leg k)) u < gaussFloor k ∧
      LegSys.S ((k:ℝ)+1) (fun x => eval x (leg (k+1)))
        (fun x => eval x (leg k)) u ≤ gaussFloor k*
        Real.exp (-(1/(2*((k:ℝ)+1)))+14*(Real.pi/(2*((k:ℝ)+1)))^3)/(1-u^2) := by
  have hk1 : 1 ≤ k := by omega
  have hz := leg_zero m
  rw [← hk] at hz
  have hfl : gaussFloor k = ((k:ℝ)+1)^2*cbeta m^2 := by unfold gaussFloor; rw [hz.1, hz.2]; ring
  have hB0 : (leg k).eval 0 ≠ 0 := by
    intro h; rw [h] at hz; have := pow_pos (cbeta_pos m) 2; rw [← hz.1] at this; norm_num at this
  have hKr : (2:ℝ) ≤ (k:ℝ)+1 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk1
                                   linarith
  have core : ∀ A B : ℝ → ℝ, LegSys ((k:ℝ)+1) A B → A 0 = 0 → 0 < B 0 → B 0^2 = cbeta m^2 →
      ∃ u ∈ Ioo (-1:ℝ) 1, u^2 ≤ (Real.pi/(2*((k:ℝ)+1)))^2 ∧ A u+B u = 0 ∧ LegSys.S ((k:ℝ)+1) A B u < gaussFloor k ∧
        LegSys.S ((k:ℝ)+1) A B u ≤ gaussFloor k*
          Real.exp (-(1/(2*((k:ℝ)+1)))+14*(Real.pi/(2*((k:ℝ)+1)))^3)/(1-u^2) := by
    intro A B h hA hB hBm
    obtain ⟨u, hu, h1, h2, h3, h4⟩ := h.odd_zero hA hB
    have hd1 : Real.pi/(2*((k:ℝ)+1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [Real.pi_lt_d2]
    have hu' : u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hS0 : LegSys.S ((k:ℝ)+1) A B 0 = gaussFloor k := by
      unfold LegSys.S; rw [hA, hfl, ← hBm]; ring
    refine ⟨u, hu', by nlinarith [hu.1, hu.2], h1, by rw [← hS0]; exact h2, ?_⟩
    have h5 := S_le_of_H h hu' h3
    have hA' : A u = -B u := by linarith
    have e1 : B u^2/(A u^2+B u^2) = 1/2 := by rw [hA']; field_simp; norm_num
    have e2 : B 0^2/(A 0^2+B 0^2) = 1 := by rw [hA]; field_simp; norm_num
    rw [e1, e2, hA, hBm] at h5
    refine h5.trans (le_of_eq ?_)
    rw [hfl]
    congr 2
    · ring
    · congr 1; field_simp; ring
  refine ⟨hz.2, hfl, ?_⟩
  rcases lt_or_gt_of_ne hB0 with hneg | hpos
  · obtain ⟨u, g1, g2, g3, g4, g5⟩ := core _ _ (leg_sys k hk1).neg (by simp [hz.2]) (by simpa using hneg)
      (by rw [neg_sq]; exact hz.1)
    rw [S_neg] at g4 g5
    exact ⟨u, g1, g2, by linarith, g4, g5⟩
  · exact core _ _ (leg_sys k hk1) hz.2 hpos hz.1

/-- Even `K = 2m`: a Radau node and a Gauss node to the right of zero. -/
theorem even_nodes (m : ℕ) (hm : 1 ≤ m) (hk : k+1 = 2*m) :
    gaussFloor k = (((k:ℝ)+1)^2+((k:ℝ)+1)+1/2)*cbeta m^2 ∧
    (∃ u ∈ Ioo (-1:ℝ) 1, u^2 ≤ (Real.pi/(4*((k:ℝ)+1)))^2 ∧ (leg (k+1)).eval u+(leg k).eval u = 0 ∧
      LegSys.S ((k:ℝ)+1) (fun x => eval x (leg (k+1)))
        (fun x => eval x (leg k)) u ≤ ((k:ℝ)+1)^2*cbeta m^2*Real.exp (1/(2*((k:ℝ)+1)))/(1-u^2)) ∧
    ∃ t ∈ Ioo (-1:ℝ) 1, t^2 ≤ (Real.pi/(2*((k:ℝ)+1)))^2 ∧ (leg (k+1)).eval t = 0 ∧
      LegSys.S ((k:ℝ)+1) (fun x => eval x (leg (k+1)))
        (fun x => eval x (leg k)) t ≤ ((k:ℝ)+1)^2*cbeta m^2*Real.exp (1/((k:ℝ)+1))/(1-t^2) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨l, rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by omega⟩
  have hz1 := (leg_zero (l+1)).1
  have hz2 := (leg_zero l).2
  rw [← hk] at hz1
  rw [show 2*l+1 = k by omega] at hz2
  have hfl : gaussFloor k = (((k:ℝ)+1)^2+((k:ℝ)+1)+1/2)*cbeta (l+1)^2 := by unfold gaussFloor; rw [hz1, hz2]; ring
  have hA0 : (leg (k+1)).eval 0 ≠ 0 := by
    intro h; rw [h] at hz1; have := pow_pos (cbeta_pos (l+1)) 2; rw [← hz1] at this; norm_num at this
  have hKr : (2:ℝ) ≤ (k:ℝ)+1 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk1
                                   linarith
  have hKm : (k:ℝ)+1 = 2*((l+1:ℕ):ℝ) := by exact_mod_cast hk
  have core : ∀ A B : ℝ → ℝ, LegSys ((k:ℝ)+1) A B → B 0 = 0 → 0 < A 0 → A 0^2 = cbeta (l+1)^2 →
      (∃ u ∈ Ioo (-1:ℝ) 1, u^2 ≤ (Real.pi/(4*((k:ℝ)+1)))^2 ∧ A u+B u = 0 ∧
        LegSys.S ((k:ℝ)+1) A B u ≤ ((k:ℝ)+1)^2*cbeta (l+1)^2*Real.exp (1/(2*((k:ℝ)+1)))/(1-u^2)) ∧
      ∃ t ∈ Ioo (-1:ℝ) 1, t^2 ≤ (Real.pi/(2*((k:ℝ)+1)))^2 ∧ A t = 0 ∧
        LegSys.S ((k:ℝ)+1) A B t ≤ ((k:ℝ)+1)^2*cbeta (l+1)^2*Real.exp (1/((k:ℝ)+1))/(1-t^2) := by
    intro A B h hB hA hAm
    obtain ⟨⟨u, hu, h1, h2⟩, t, ht, h3, h4⟩ := h.even_zero hKm hB hA
    have hd1 : Real.pi/(2*((k:ℝ)+1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [Real.pi_lt_d2]
    have hd2 : Real.pi/(4*((k:ℝ)+1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [Real.pi_lt_d2]
    have hu' : u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e0 : B 0^2/(A 0^2+B 0^2) = 0 := by rw [hB]; simp
    constructor
    · refine ⟨u, hu', pow_le_pow_left₀ hu.1.le hu.2 2, h1, ?_⟩
      have h5 := S_le_of_H h hu' (e := 0) (by linarith)
      have hE := h.energy_pos hu'
      have hB' : B u = -A u := by linarith
      have hAu : A u^2 ≠ 0 := fun hc => by rw [hB', neg_sq, hc] at hE; norm_num at hE
      have e1 : B u^2/(A u^2+B u^2) = 1/2 := by
        rw [hB', neg_sq, ← two_mul, div_mul_cancel_right₀ hAu]; norm_num
      rw [e1, e0, hB, hAm] at h5
      refine h5.trans (le_of_eq ?_)
      congr 2
      · ring
      · congr 1; field_simp; ring
    · refine ⟨t, ht', pow_le_pow_left₀ ht.1.le ht.2 2, h3, ?_⟩
      have h5 := S_le_of_H h ht' (e := 0) (by linarith)
      have hE := h.energy_pos ht'
      rw [h3, zero_pow two_ne_zero, zero_add] at hE
      have e1 : B t^2/(A t^2+B t^2) = 1 := by rw [h3, zero_pow two_ne_zero, zero_add]; exact div_self hE.ne'
      rw [e1, e0, hB, hAm] at h5
      refine h5.trans (le_of_eq ?_)
      congr 2
      · ring
      · congr 1; ring
  refine ⟨hfl, ?_⟩
  rcases lt_or_gt_of_ne hA0 with hneg | hpos
  · obtain ⟨⟨u, g1, g2, g3, g4⟩, t, g5, g6, g7, g8⟩ := core _ _ (leg_sys k hk1).neg (by simp [hz2])
      (by simpa using hneg)
      (by rw [neg_sq]; exact hz1)
    rw [S_neg] at g4 g8
    exact ⟨⟨u, g1, g2, by linarith, g4⟩, t, g5, g6, by linarith, g8⟩
  · exact core _ _ (leg_sys k hk1) hz2 hpos hz1

end Largest

end Paper1Revision95A
