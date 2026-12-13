import PublicationRevision95f21

/-!
# Paper 1, Revision 95f26: spectral radii of the solver table and of Table tab:hetimpact

The state is `(x_{t-1}, u_{1,t}, …, u_{K,t})`, with `x_t = a x_{t-1} + κ ∑ u_{i,t}` and
`u_{i,t+1} = r_i u_{i,t} + w_i x_t`. For
positive loadings the largest eigenvalue in modulus is the real root above the memories of
`a/z + κ ∑ w_i/(z - r_i) = 1`.

* Part 1: the general statement.
* Part 2: the column "spectral radius" of the solver table (Online Supplement), at the reduced form `a* = ā/D`,
  `κ* = κ/D`,
  `w̃_i = w_i (D - ā)/(D - r_i)` of the solved equilibria.
* Part 3: the two designs of Table tab:hetimpact (Technical Appendix), with impact-weighted weights.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-! ## Part 1: the largest eigenvalue -/

section Modes

variable {n : ℕ}

/-- `z` is an eigenvalue of the state recursion. -/
def IsMode (a κ : ℝ) (w r : Fin n → ℝ) (z : ℂ) : Prop :=
  ∃ (x : ℂ) (u : Fin n → ℂ), (x ≠ 0 ∨ u ≠ 0) ∧ z * x = a * x + κ * ∑ i, u i ∧ ∀ i, z * u i = r i * u i + w i * (z * x)

/-- `ρ` is the spectral radius: the modulus of every eigenvalue is at most `ρ`, with equality for one. -/
def IsSpecRadius (a κ : ℝ) (w r : Fin n → ℝ) (ρ : ℝ) : Prop :=
  (∃ z, IsMode a κ w r z ∧ ‖z‖ = ρ) ∧ ∀ z, IsMode a κ w r z → ‖z‖ ≤ ρ

/-- An eigenvalue above the memories solves the loop equation. -/
theorem mode_loop {a κ m : ℝ} {w r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ m) {z : ℂ} (hz : IsMode a κ w r z)
    (hm : m < ‖z‖)
    (h0 : 0 < ‖z‖) : (a : ℂ) / z + κ * ∑ i, (w i : ℂ) / (z - r i) = 1 := by
  obtain ⟨x, u, hne, e1, e2⟩ := hz
  have z0 : z ≠ 0 := norm_pos_iff.1 h0
  have d : ∀ i, z - r i ≠ 0 := by
    intro i hc
    have : ‖z‖ = r i := by rw [sub_eq_zero.1 hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i).1]
    linarith [(hr i).2]
  have us : ∀ i, u i = w i * (z * x) / (z - r i) := fun i => by
    rw [eq_div_iff (d i)]
    linear_combination e2 i
  have x0 : x ≠ 0 := by
    intro hx
    refine hne.elim (fun h => h hx) fun h => h (funext fun i => ?_)
    rw [us i, hx]
    simp
  have s : ∑ i, u i = (z * x) * ∑ i, (w i : ℂ) / (z - r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [us i]; ring
  rw [s] at e1
  have zx : z * x ≠ 0 := mul_ne_zero z0 x0
  refine mul_left_cancel₀ zx ?_
  rw [mul_one]
  conv_rhs => rw [e1]
  field_simp

/-- A real root of the loop equation is an eigenvalue. -/
theorem loop_mode {a κ ρ : ℝ} {w r : Fin n → ℝ} (h0 : ρ ≠ 0) (hr : ∀ i, r i ≠ ρ)
    (h : a / ρ + κ * ∑ i, w i / (ρ - r i) = 1) : IsMode a κ w r ρ := by
  refine ⟨1, fun i => ((w i * ρ / (ρ - r i) : ℝ) : ℂ), Or.inl one_ne_zero, ?_, fun i => ?_⟩
  · have e : ρ = a + κ * ∑ i, w i * ρ / (ρ - r i) := by
      have k : ∑ i, w i * ρ / (ρ - r i) = ρ * ∑ i, w i / (ρ - r i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [k]
      have : ρ * (a / ρ + κ * ∑ i, w i / (ρ - r i)) = ρ := by rw [h, mul_one]
      rw [← this]
      rw [this]
      field_simp at this ⊢
      linarith
    rw [mul_one, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg _ e
  · have d : ρ - r i ≠ 0 := sub_ne_zero.2 fun hc => hr i hc.symm
    have e : ρ * (w i * ρ / (ρ - r i)) = r i * (w i * ρ / (ρ - r i)) + w i * ρ := by
      field_simp
      ring
    rw [mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg _ e

/-- **Spectral radius for positive loadings.** -/
theorem specRadius_pos {a κ m l u : ℝ} {w r : Fin n → ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ m) (hm : 0 ≤ m) (hml : m < l) (hlu : l ≤ u) (h1 : 1 ≤ a / l + κ * ∑ i, w i / (l - r i))
    (h2 : a / u + κ * ∑ i, w i / (u - r i) ≤ 1) : ∃ ρ ∈ Icc l u, IsSpecRadius a κ w r ρ := by
  have hl : 0 < l := hm.trans_lt hml
  have cont : ContinuousOn (fun z : ℝ => a / z + κ * ∑ i, w i / (z - r i)) (Icc l u) := by
    refine ContinuousOn.add (continuousOn_const.div continuousOn_id fun z hz => (hl.trans_le hz.1).ne')
      (ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun i _ => continuousOn_const.div
          (by fun_prop) ?_))
    intro z hz
    have := (hr i).2
    exact (by linarith [hz.1] : 0 < z - r i).ne'
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc' hlu cont ⟨h2, h1⟩
  have ρ0 : 0 < ρ := hl.trans_le hρ.1
  have ρm : m < ρ := hml.trans_le hρ.1
  refine ⟨ρ, hρ, ⟨ρ, loop_mode ρ0.ne' (fun i => ?_) e, ?_⟩, fun z hz => ?_⟩
  · exact ne_of_lt (by linarith [(hr i).2])
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ0]
  · by_contra hc
    have hc := not_le.1 hc
    have z0 := ρ0.trans hc
    have k := congrArg norm (mode_loop hr hz (ρm.trans hc) z0)
    rw [norm_one] at k
    have b1 : ‖(a : ℂ) / z‖ < a / ρ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact div_lt_div_of_pos_left ha ρ0 hc
    have b2 : ‖(κ : ℂ) * ∑ i, (w i : ℂ) / (z - r i)‖ ≤ κ * ∑ i, w i / (ρ - r i) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hκ
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      have p : 0 < ρ - r i := by linarith [(hr i).2]
      refine div_le_div_of_nonneg_left (hw i) p ?_
      have q := norm_sub_norm_le z (r i : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i).1] at q
      linarith
    have := norm_add_le ((a : ℂ) / z) (κ * ∑ i, (w i : ℂ) / (z - r i))
    linarith

end Modes

/-! ## Part 2: the solver table -/

/-- Spectral radius `p` (three digits) of the reduced form of an equilibrium with root `D`. -/
def SolverRadius {n : ℕ} (w r : Fin n → ℝ) (D p : ℝ) : Prop :=
  ∃ ρ, |ρ - p| ≤ 0.0005 ∧
    IsSpecRadius (0.6 / D) (p1KappaMinus 0.6 0.2 1 0.25 D / D) (fun i => (D - 0.6) / (D - r i) * w i) r ρ

/-- From the rounded row to the radius. -/
theorem radius_cert {n : ℕ} {w r : Fin n → ℝ} {D p m l u : ℝ} (hD : 0.6 < D)
    (hK : 0 ≤ p1KappaMinus 0.6 0.2 1 0.25 D / D)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ m) (hrD : ∀ i, r i < D) (hm : 0 ≤ m) (hml : m < l) (hlu : l ≤ u)
    (hp : |l - p| ≤ 0.0005) (hp' : |u - p| ≤ 0.0005)
    (h1 : 1 ≤ 0.6 / D / l + p1KappaMinus 0.6 0.2 1 0.25 D / D * ∑ i, (D - 0.6) / (D - r i) * w i / (l - r i))
    (h2 : 0.6 / D / u + p1KappaMinus 0.6 0.2 1 0.25 D / D * ∑ i, (D - 0.6) / (D - r i) * w i / (u - r i) ≤ 1) :
    SolverRadius w r D p := by
  have D0 : 0 < D := by linarith
  obtain ⟨ρ, hρ, h⟩ := specRadius_pos (a := 0.6 / D) (by positivity) hK
    (fun i => mul_nonneg (div_nonneg (by linarith) (sub_pos.2 (hrD i)).le) (hw i)) hr hm hml hlu h1 h2
  have a := abs_le.1 hp
  have b := abs_le.1 hp'
  exact ⟨ρ, abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, h⟩

/-- Enclosures of `D` and `κ / D` from a row. -/
theorem solved_in {D k d kd e : ℝ} {X Y E : Iv} (h : Solved D k d kd e e e) (hd : In d X) (hk : In kd Y) (he : In e E) :
    In D (Iv.hullOf (Iv.sub X E) (Iv.add X E)) ∧
      In (p1KappaMinus 0.6 0.2 1 0.25 D / D) (Iv.hullOf (Iv.sub Y E) (Iv.add Y E)) := by
  obtain ⟨-, h2, h3⟩ := h
  have a := abs_le.1 h2
  have b := abs_le.1 h3
  exact ⟨(hd.sub he).between (hd.add he) (by linarith) (by linarith),
    (hk.sub he).between (hk.add he) (by linarith) (by linarith)⟩

/-- **No groups**: `0.600`. -/
theorem radius_none : SolverRadius (n := 0) ![] ![] 1 0.600 := by
  have k := In.kappa (D := 1) (In.sci 6 1) (In.sci 2 1) In.one (In.sci 25 2) In.one
  exact radius_cert (m := 0) (l := 0.6) (u := 0.6) (by norm_num) (In.zero.le (k.div In.one) (by decide +kernel))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Weight `0.02` at `0.7`**: `0.787` at the principal equilibrium. -/
theorem radius_one : ∃ D1 D : ℝ, TwoRoots Finset.univ (oneW 0.02) (oneR 0.7) 0.6 0.2 1 0.25 1 D1 D ∧
    SolverRadius (oneW 0.02) (oneR 0.7) D 0.787 := by
  obtain ⟨D1, D, h, s, -⟩ := solver_one_group
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 9533 4) (In.sci 6206 4) (In.sci 5 5)
  have g : (0.7 : ℝ) < D := (In.sci 7 1).lt hD (by decide +kernel)
  have k0 := In.zero.le hK (by decide +kernel)
  refine ⟨D1, D, h, radius_cert (m := 0.7) (l := 0.7865) (u := 0.7867) (by linarith) k0 (fun _ => by norm_num [oneW])
    (fun _ => by norm_num [oneR]) (fun _ => g) (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) ?_ ?_⟩
  all_goals
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    simp only [Fin.sum_univ_one, oneW, oneR]
    cert

/-- **Weights `0.005, 0.005` at `0.5, 0.85`**: `0.881`. -/
theorem radius_two : ∃ D : ℝ, IsPrincipal Finset.univ ![0.005, 0.005] ![0.5, 0.85] 0.6 0.2 1 0.25 1 D ∧
    SolverRadius ![0.005, 0.005] ![0.5, 0.85] D 0.881 := by
  obtain ⟨D, h, s⟩ := solver_two_groups
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 970292 6) (In.sci 586573 6) (In.sci 5 7)
  have g : (0.9 : ℝ) < D := (In.sci 9 1).lt hD (by decide +kernel)
  have k0 := In.zero.le hK (by decide +kernel)
  refine ⟨D, h, radius_cert (m := 0.85) (l := 0.8809) (u := 0.881) (by linarith) k0 (fun i => by
    fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (fun i => by
    fin_cases i
    · exact lt_trans (by norm_num) g
    · exact lt_trans (by norm_num) g) (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) ?_ ?_⟩
  all_goals
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    cert

/-- **The split configuration** `0.0025, 0.0025, 0.005` at `0.5, 0.5, 0.85`: the same root, and `0.881`. -/
theorem radius_split : ∃ D : ℝ, IsPrincipal Finset.univ ![0.0025, 0.0025, 0.005] ![0.5, 0.5, 0.85] 0.6 0.2 1 0.25 1 D ∧
    Solved D 0.569147 0.970292 0.586573 0.0000005 0.0000005 0.0000005 ∧
    SolverRadius ![0.0025, 0.0025, 0.005] ![0.5, 0.5, 0.85] D 0.881 := by
  obtain ⟨D, h, s⟩ := solver_two_groups
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 970292 6) (In.sci 586573 6) (In.sci 5 7)
  have g : (0.9 : ℝ) < D := (In.sci 9 1).lt hD (by decide +kernel)
  have k0 := In.zero.le hK (by decide +kernel)
  have adm : ∀ x, Admissible Finset.univ ![0.5, 0.5, 0.85] 0.6 0.2 1 0.25 x ↔
      Admissible Finset.univ ![0.5, 0.85] 0.6 0.2 1 0.25 x := by
    intro x
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    simp only [Finset.mem_univ, forall_true_left, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    simp
  refine ⟨D, ⟨(adm D).2 h.1, by rw [solver_split]; exact h.2.1, fun x hx hx0 => h.2.2 x ((adm x).1 hx) (by
    rw [← solver_split]; exact hx0)⟩, s, radius_cert (m := 0.85) (l := 0.8809) (u := 0.881) (by linarith) k0
        (fun i => by
    fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (fun i => by
    fin_cases i
    · exact lt_trans (by norm_num) g
    · exact lt_trans (by norm_num) g
    · exact lt_trans (by norm_num) g) (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) ?_ ?_⟩
  all_goals
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cert

/-- **Gauss pair**: `0.766`. -/
theorem radius_gauss : ∃ D : ℝ, IsPrincipal Finset.univ ![0.01, 0.01] ![0.6 - 0.2 / √3,
    0.6 + 0.2 / √3] 0.6 0.2 1 0.25 1 D ∧
    SolverRadius ![0.01, 0.01] ![0.6 - 0.2 / √3, 0.6 + 0.2 / √3] D 0.766 := by
  obtain ⟨D, h, s⟩ := solver_gauss_pair
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 9649 4) (In.sci 5969 4) (In.sci 5 5)
  have g : (0.72 : ℝ) < D := (In.sci 72 2).lt hD (by decide +kernel)
  have k0 := In.zero.le hK (by decide +kernel)
  have q := (In.sci 2 1).div (In.ofNat 3).sqrt
  have q0 : 0 ≤ 0.2 / √3 := by positivity
  have q1 : 0.2 / √3 ≤ 0.12 := q.le (In.sci 12 2) (by decide +kernel)
  refine ⟨D, h, radius_cert (m := 0.72) (l := 0.766) (u := 0.7663) (by linarith) k0 (fun i => by
    fin_cases i <;> norm_num) (fun i => by
    fin_cases i
    · exact ⟨by change 0 ≤ 0.6 - 0.2 / √3; linarith, by change 0.6 - 0.2 / √3 ≤ 0.72; linarith⟩
    · exact ⟨by change 0 ≤ 0.6 + 0.2 / √3; linarith, by change 0.6 + 0.2 / √3 ≤ 0.72; linarith⟩) (fun i => by
    fin_cases i
    · change 0.6 - 0.2 / √3 < D; linarith
    · change 0.6 + 0.2 / √3 < D; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) ?_ ?_⟩
  all_goals
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    cert

/-- **Radau pair**: `0.738`. -/
theorem radius_radau : ∃ D : ℝ, IsPrincipal Finset.univ ![0.005, 0.015] ![0.4, 0.6 + 0.2 / 3] 0.6 0.2 1 0.25 1 D ∧
    SolverRadius ![0.005, 0.015] ![0.4, 0.6 + 0.2 / 3] D 0.738 := by
  obtain ⟨D, h, s⟩ := solver_radau_pair
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 9662 4) (In.sci 5945 4) (In.sci 5 5)
  have g : (0.7 : ℝ) < D := (In.sci 7 1).lt hD (by decide +kernel)
  have k0 := In.zero.le hK (by decide +kernel)
  refine ⟨D, h, radius_cert (m := 0.67) (l := 0.7379) (u := 0.7381) (by linarith) k0 (fun i => by
    fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (fun i => by
    fin_cases i
    · exact lt_trans (by norm_num) g
    · exact lt_trans (by norm_num) g) (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) ?_ ?_⟩
  all_goals
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    cert

/-- One group whose two eigenvalues are complex: the spectral radius is `√(a r)`. -/
theorem specRadius_complex {a κ w r : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : (a + r + κ * w) ^ 2 < 4 * (a * r)) :
    IsSpecRadius a κ (fun _ : Fin 1 => w) (fun _ => r) (√(a * r)) := by
  set s := a + r + κ * w with hs
  have q0 : 0 < a * r := mul_pos ha hr
  have char : ∀ z : ℂ, IsMode a κ (fun _ : Fin 1 => w) (fun _ => r) z → z ^ 2 - s * z + a * r = 0 := by
    rintro z ⟨x, u, hne, e1, e2⟩
    rw [Fin.sum_univ_one] at e1
    have e3 := e2 0
    have k : (z ^ 2 - s * z + a * r) * x = 0 := by
      rw [hs]
      push_cast
      linear_combination (z - r) * e1 + κ * e3
    refine (mul_eq_zero.1 k).resolve_right fun hx => ?_
    rw [hx] at e1 e3
    have u0 : u 0 ≠ 0 := by
      refine fun h0 => hne.elim (fun h => h hx) fun h => h (funext fun i => ?_)
      rw [Subsingleton.elim i 0, h0]
      rfl
    have zr : z = r := by
      refine mul_right_cancel₀ u0 ?_
      linear_combination e3
    have κ0 : (κ : ℂ) = 0 := by
      have : (κ : ℂ) * u 0 = 0 := by linear_combination -e1
      exact (mul_eq_zero.1 this).resolve_right u0
    have κ0' : κ = 0 := by exact_mod_cast κ0
    have : (a + r) ^ 2 < 4 * (a * r) := by simpa [hs, κ0'] using hd
    nlinarith [sq_nonneg (a - r)]
  have modulus : ∀ z : ℂ, z ^ 2 - s * z + a * r = 0 → ‖z‖ = √(a * r) := by
    intro z hz
    have re := congrArg Complex.re hz
    have im := congrArg Complex.im hz
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at re im
    have i0 : z.im ≠ 0 := by
      intro h0
      rw [h0] at re
      nlinarith [sq_nonneg (2 * z.re - s)]
    have h1 : 2 * z.re - s = 0 := by
      refine mul_right_cancel₀ i0 ?_
      linarith
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    have hs2 : s = 2 * z.re := by linarith
    rw [hs2] at re
    linarith
  have disc : 0 ≤ a * r - s ^ 2 / 4 := by linarith
  set t := √(a * r - s ^ 2 / 4) with ht
  have t2 : t ^ 2 = a * r - s ^ 2 / 4 := Real.sq_sqrt disc
  set z : ℂ := ⟨s / 2, t⟩ with hz
  have hzq : z ^ 2 - s * z + a * r = 0 := by
    apply Complex.ext <;> simp [hz, sq] <;> nlinarith
  refine ⟨⟨z, ⟨z - r, fun _ => w * z, ?_, ?_, fun _ => ?_⟩, modulus z hzq⟩, fun y hy => (modulus y (char y hy)).le⟩
  · refine Or.inl fun hc => ?_
    have e : z = r := sub_eq_zero.1 hc
    have im := congrArg Complex.im e
    have tz : t = 0 := by simpa [hz] using im
    have re := congrArg Complex.re e
    have sr : s / 2 = r := by simpa [hz] using re
    rw [tz] at t2
    nlinarith
  · rw [Fin.sum_univ_one]
    rw [hs] at hzq
    push_cast at hzq
    linear_combination hzq
  · ring

/-- **Negative feedback**, `-0.2` at `0.7`: `0.597`. -/
theorem radius_negative : ∃ D : ℝ, p1Fcut Finset.univ (oneW (-0.2)) (oneR 0.7) 0.6 0.2 1 0.25 1 D = 0 ∧
    SolverRadius (oneW (-0.2)) (oneR 0.7) D 0.597 := by
  obtain ⟨D, h, s⟩ := solver_negative
  obtain ⟨hD, hK⟩ := solved_in s (In.sci 11767 4) (In.sci 3579 4) (In.sci 5 5)
  have g : (1 : ℝ) < D := In.one.lt hD (by decide +kernel)
  refine ⟨D, h, √(0.6 / D * 0.7), ?_, ?_⟩
  · cert
  · have D0 : 0 < D := by linarith
    refine specRadius_complex (a := 0.6 / D) (w := (D - 0.6) / (D - 0.7) * -0.2) (r := 0.7) (by positivity)
        (by norm_num) ?_
    set K := p1KappaMinus 0.6 0.2 1 0.25 D / D
    cert

/-! ## Part 3: class-specific impacts -/

/-- **Design C1 of Table tab:hetimpact**: spectral radius `0.9727`, and smallest modulus `1.0281` of a root of
`1 - z (a + ∑ k_m z^m)`, the inverse of the spectral radius. -/
theorem hetimpact_radius_C1 : ∃ ρ, |ρ - 0.9727| ≤ 0.00005 ∧ |1 / ρ - 1.0281| ≤ 0.00005 ∧
    IsSpecRadius 0.97 1 ![0.0035 * 0.24, 0.012 * 0.066, -0.00037 * -0.022] ![0.35, 0.41, 0.33] ρ := by
  obtain ⟨ρ, hρ, h⟩ := specRadius_pos (a := 0.97) (κ := 1) (m := 0.41) (l := 0.97269) (u := 0.9727)
    (w := ![0.0035 * 0.24, 0.012 * 0.066, -0.00037 * -0.022]) (r := ![0.35, 0.41, 0.33]) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
  have r0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  refine ⟨ρ, abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, ?_, h⟩
  rw [abs_le, neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ r0, sub_le_iff_le_add, div_le_iff₀ r0]
  constructor <;> linarith [hρ.1, hρ.2]

/-- **Design C2 of Table tab:hetimpact**: spectral radius `0.7217`, and smallest modulus `1.3856`. The dealers' loading
is
negative; it is combined with the first class's. -/
theorem hetimpact_radius_C2 : ∃ ρ, |ρ - 0.7217| ≤ 0.00005 ∧ |1 / ρ - 1.3856| ≤ 0.00005 ∧
    IsSpecRadius 0.3 1 ![0.5 * 0.3, 1.2 * 0.1, -0.4 * 0.2] ![0.35, 0.41, 0.33] ρ := by
  have cont : ContinuousOn (fun z : ℝ => 0.3 / z + 0.5 * 0.3 / (z - 0.35) + 1.2 * 0.1 / (z - 0.41) + -0.4 * 0.2 /
      (z - 0.33))
      (Icc 0.72169 0.7217) := by
    refine ((continuousOn_const.div continuousOn_id fun z hz => ?_).add (continuousOn_const.div
        (by fun_prop) fun z hz => ?_)
      |>.add (continuousOn_const.div (by fun_prop) fun z hz => ?_)).add (continuousOn_const.div
          (by fun_prop) fun z hz => ?_)
    all_goals
      have := hz.1
      norm_num at this ⊢
      intro hc
      linarith
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc' (by norm_num) cont (show (1 : ℝ) ∈ Icc _ _ by constructor <;> norm_num)
  have r0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  have r1 : 0.7 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  simp only at e
  refine ⟨ρ, abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, ?_, ⟨ρ, loop_mode r0.ne' (fun i => ?_) ?_, ?_⟩,
    fun z hz => ?_⟩
  · rw [abs_le, neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ r0, sub_le_iff_le_add, div_le_iff₀ r0]
    constructor <;> linarith [hρ.1, hρ.2]
  · refine ne_of_lt (lt_trans ?_ r1)
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
  · by_contra hc
    have hc := not_le.1 hc
    have z0 := r0.trans hc
    have k := mode_loop (m := 0.41) (fun i => by fin_cases i <;> norm_num) hz (by linarith) z0
    rw [Fin.sum_univ_three] at k
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, one_mul] at k
    have low : ∀ r : ℝ, 0 ≤ r → r ≤ 0.41 → 0 < ρ - r ∧ ρ - r ≤ ‖z - r‖ := by
      intro r h0 h1
      have q := norm_sub_norm_le z (r : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at q
      exact ⟨by linarith, by linarith⟩
    obtain ⟨a1, a2⟩ := low 0.35 (by norm_num) (by norm_num)
    obtain ⟨b1, b2⟩ := low 0.41 (by norm_num) (by norm_num)
    obtain ⟨c1, c2⟩ := low 0.33 (by norm_num) (by norm_num)
    have zn : z ≠ 0 := norm_pos_iff.1 z0
    have an : z - ((0.35 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.1 (a1.trans_le a2)
    have bn : z - ((0.41 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.1 (b1.trans_le b2)
    have cn : z - ((0.33 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.1 (c1.trans_le c2)
    have split : (1 : ℂ) = ((0.3 : ℝ) : ℂ) / z + ((0.07 : ℝ) : ℂ) / (z - ((0.35 : ℝ) : ℂ)) +
        ((0.0016 : ℝ) : ℂ) / ((z - ((0.35 : ℝ) : ℂ)) * (z - ((0.33 : ℝ) : ℂ))) +
        ((0.12 : ℝ) : ℂ) / (z - ((0.41 : ℝ) : ℂ)) := by
      rw [← k]
      field_simp
      push_cast
      ring
    have real : (1 : ℝ) = 0.3 / ρ + 0.07 / (ρ - 0.35) + 0.0016 / ((ρ - 0.35) * (ρ - 0.33)) + 0.12 / (ρ - 0.41) := by
      rw [← e]
      have := r0.ne'
      have := a1.ne'
      have := b1.ne'
      have := c1.ne'
      field_simp
      ring
    have n := congrArg norm split
    rw [norm_one] at n
    have t1 := norm_add_le (((0.3 : ℝ) : ℂ) / z + ((0.07 : ℝ) : ℂ) / (z - ((0.35 : ℝ) : ℂ)) +
        ((0.0016 : ℝ) : ℂ) / ((z - ((0.35 : ℝ) : ℂ)) * (z - ((0.33 : ℝ) : ℂ)))) (((0.12 : ℝ) : ℂ) / (z -
            ((0.41 : ℝ) : ℂ)))
    have t2 := norm_add_le (((0.3 : ℝ) : ℂ) / z + ((0.07 : ℝ) : ℂ) / (z - ((0.35 : ℝ) : ℂ)))
        (((0.0016 : ℝ) : ℂ) / ((z - ((0.35 : ℝ) : ℂ)) * (z - ((0.33 : ℝ) : ℂ))))
    have t3 := norm_add_le (((0.3 : ℝ) : ℂ) / z) (((0.07 : ℝ) : ℂ) / (z - ((0.35 : ℝ) : ℂ)))
    rw [norm_div, Complex.norm_real] at t1
    rw [norm_div (((0.0016 : ℝ) : ℂ)), norm_mul, Complex.norm_real] at t2
    rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real] at t3
    simp only [Real.norm_eq_abs] at t1 t2 t3
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.12)] at t1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.0016)] at t2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.3), abs_of_pos (by norm_num : (0 : ℝ) < 0.07)] at t3
    have u1 : 0.3 / ‖z‖ < 0.3 / ρ := div_lt_div_of_pos_left (by norm_num) r0 hc
    have u2 : 0.07 / ‖z - ((0.35 : ℝ) : ℂ)‖ ≤ 0.07 / (ρ - 0.35) := div_le_div_of_nonneg_left (by norm_num) a1 a2
    have u3 : 0.0016 / (‖z - ((0.35 : ℝ) : ℂ)‖ * ‖z - ((0.33 : ℝ) : ℂ)‖) ≤ 0.0016 / ((ρ - 0.35) * (ρ - 0.33)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos a1 c1) (mul_le_mul a2 c2 c1.le (norm_nonneg _))
    have u4 : 0.12 / ‖z - ((0.41 : ℝ) : ℂ)‖ ≤ 0.12 / (ρ - 0.41) := div_le_div_of_nonneg_left (by norm_num) b1 b2
    linarith

end Paper1Revision95F
