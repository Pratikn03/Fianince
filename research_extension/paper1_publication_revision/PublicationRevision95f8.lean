import PublicationRevision95f7

/-!
# Paper 1, Revision 95f8: determinants, definiteness and stationary covariances by interval arithmetic

* Part 1: `det_schur`, `posDef_of_schur`, and the interval versions `In.det`, `posDef_cert` by Gaussian elimination.
* Part 2: `lyapunov_error`: an approximate solution of `P = F P Fᵀ + G Gᵀ` with a small residual is close to the exact
  one;
  `lyapunov_exists_unique`.
-/

namespace Paper1Revision95F

open Set Matrix

/-! ## Part 1: elimination -/

/-- Schur complement of the first diagonal entry. -/
noncomputable def schur {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0

theorem det_schur {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : M 0 0 ≠ 0) :
    M.det = M 0 0 * (schur M).det := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => Fin.cases (M 0 j) (fun i' => Fin.cases 0 (fun j' => schur M i' j') j) i with hB
  have e : M.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => Fin.cases 0 (fun i' => M i'.succ 0 / M 0 0) i) 0
      rfl fun i j => ?_
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [hB]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [hB, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        field_simp
        ring
      · simp only [hB, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, schur]
        ring
  rw [e, Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · have : B.submatrix (Fin.succAbove 0) Fin.succ = schur M := by
      ext i j
      simp [hB]
    rw [this]
    simp [hB]
  · intro i _ hi
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
    simp [hB]
  · simp

/-- The quadratic form `xᵀ M x`. -/
def quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, x i * M i j * x j

theorem quad_schur {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : Mᵀ = M) (h : M 0 0 ≠ 0)
    (x : Fin (n + 1) → ℝ) : quad M x = M 0 0 * (x 0 + (∑ j : Fin n, M 0 j.succ * x j.succ) / M 0 0) ^ 2 +
      quad (schur M) fun i => x i.succ := by
  have sym : ∀ i : Fin n, M i.succ 0 = M 0 i.succ := fun i => by
    conv_lhs => rw [← hs]
    rfl
  set T := ∑ j : Fin n, M 0 j.succ * x j.succ with hT
  have e1 : quad M x = x 0 * M 0 0 * x 0 + 2 * x 0 * T + ∑ i : Fin n, ∑ j : Fin n,
      x i.succ * M i.succ j.succ * x j.succ := by
    unfold quad
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have a1 : ∑ j : Fin n, x 0 * M 0 j.succ * x j.succ = x 0 * T := by
      rw [hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ i : Fin n, ∑ j, x i.succ * M i.succ j * x j =
        x 0 * T + ∑ i : Fin n, ∑ j : Fin n, x i.succ * M i.succ j.succ * x j.succ := by
      rw [hT, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, sym]
      ring
    rw [a1, a2]
    ring
  have e2 : quad (schur M) (fun i => x i.succ) =
      (∑ i : Fin n, ∑ j : Fin n, x i.succ * M i.succ j.succ * x j.succ) - T ^ 2 / M 0 0 := by
    have a3 : T ^ 2 / M 0 0 = ∑ i : Fin n, ∑ j : Fin n, M 0 i.succ * x i.succ * (M 0 j.succ * x j.succ) / M 0 0 := by
      rw [sq, hT, Finset.sum_mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
    rw [a3, ← Finset.sum_sub_distrib]
    unfold quad
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [schur, Matrix.of_apply, sym]
    ring
  rw [e1, e2]
  field_simp
  ring

theorem schur_symm {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hs : Mᵀ = M) : (schur M)ᵀ = schur M := by
  have sym : ∀ i j, M i j = M j i := fun i j => by
    conv_lhs => rw [← hs]
    rfl
  ext i j
  simp only [schur, Matrix.transpose_apply, Matrix.of_apply]
  rw [sym j.succ i.succ, sym j.succ 0, sym 0 i.succ]
  ring

theorem posDef_of_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hs : Mᵀ = M) (h : ∀ x, x ≠ 0 → 0 < quad M x) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  · refine lt_of_lt_of_eq (h x hx) ?_
    simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace Iv

def schur {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → Iv) : Fin n → Fin n → Iv := fun i j =>
  sub (M i.succ j.succ) (div (mul (M i.succ 0) (M 0 j.succ)) (M 0 0))

def det : (n : ℕ) → (Fin n → Fin n → Iv) → Iv
  | 0, _ => frac 1 1
  | n + 1, M => mul (M 0 0) (det n (schur M))

/-- All pivots are positive. -/
def pivots : (n : ℕ) → (Fin n → Fin n → Iv) → Bool
  | 0, _ => true
  | n + 1, M => (frac 0 1).sbelow (M 0 0) && pivots n (schur M)

end Iv

theorem In.schur {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M' : Fin (n + 1) → Fin (n + 1) → Iv}
    (h : ∀ i j, In (M i j) (M' i j)) (i j : Fin n) : In (Paper1Revision95F.schur M i j) (Iv.schur M' i j) :=
  (h _ _).sub (((h _ _).mul (h _ _)).div (h _ _))

/-- **Elimination certificate.** If the interval pivots are positive the matrix is positive definite and the product of
the
pivots encloses its determinant. -/
theorem posDef_cert : ∀ (n : ℕ) {M : Matrix (Fin n) (Fin n) ℝ} {M' : Fin n → Fin n → Iv}, Mᵀ = M →
    (∀ i j, In (M i j) (M' i j)) → Iv.pivots n M' = true →
      (∀ x, x ≠ 0 → 0 < quad M x) ∧ In M.det (Iv.det n M') := by
  intro n
  induction n with
  | zero =>
    intro M M' _ _ _
    refine ⟨fun x hx => absurd (Subsingleton.elim x 0) hx, ?_⟩
    rw [Matrix.det_fin_zero]
    exact In.one
  | succ n ih =>
    intro M M' hs h hp
    simp only [Iv.pivots, Bool.and_eq_true] at hp
    have p0 : 0 < M 0 0 := In.zero.lt (h 0 0) hp.1
    obtain ⟨k1, k2⟩ := ih (schur_symm hs) (fun i j => In.schur h i j) hp.2
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [quad_schur M hs p0.ne']
      by_cases ht : (fun i : Fin n => x i.succ) = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          refine hx (funext fun i => ?_)
          refine Fin.cases h0 (fun i' => ?_) i
          exact congrFun ht i'
        have z : ∀ i : Fin n, x i.succ = 0 := fun i => congrFun ht i
        rw [ht]
        simp only [z, mul_zero, Finset.sum_const_zero, zero_div, add_zero]
        have : quad (Paper1Revision95F.schur M) 0 = 0 := by simp [quad]
        rw [this]
        positivity
      · have := k1 _ ht
        positivity
    · rw [det_schur M p0.ne']
      exact (h 0 0).mul k2

/-! ## Part 2: the stationary covariance equation -/

section Lyapunov

variable {n : ℕ}

/-- **Error of an approximate solution.** `F` has nonnegative entries and contracts the positive vector `v` by `c < 1`.
If
`D = F D Fᵀ + E` and `|E i j| ≤ δ v_i v_j`, then `|D i j| ≤ δ / (1 - c²) v_i v_j`. -/
theorem lyapunov_error [NeZero n] {F D E : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} {c δ : ℝ} (hF : ∀ i j, 0 ≤ F i j)
    (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1) (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i)
    (hD : D = F * D * Fᵀ + E) (hE : ∀ i j, |E i j| ≤ δ * (v i * v j)) (i j : Fin n) :
    |D i j| ≤ δ / (1 - c ^ 2) * (v i * v j) := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  set N := Finset.univ.sup' hne fun p : Fin n × Fin n => |D p.1 p.2| / (v p.1 * v p.2) with hN
  have up : ∀ a b, |D a b| ≤ N * (v a * v b) := by
    intro a b
    have k := Finset.le_sup' (fun p : Fin n × Fin n => |D p.1 p.2| / (v p.1 * v p.2)) (Finset.mem_univ (a, b))
    rwa [← hN, div_le_iff₀ (mul_pos (hv a) (hv b))] at k
  have N0 : 0 ≤ N := by
    have := (abs_nonneg _).trans (up i j)
    exact nonneg_of_mul_nonneg_left this (mul_pos (hv i) (hv j))
  have step : ∀ a b, |D a b| ≤ (N * c ^ 2 + δ) * (v a * v b) := by
    intro a b
    have e : D a b = ∑ k, ∑ l, F a l * D l k * F b k + E a b := by
      conv_lhs => rw [hD]
      rw [Matrix.add_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    have b1 : |∑ k, ∑ l, F a l * D l k * F b k| ≤ N * ((∑ l, F a l * v l) * ∑ k, F b k * v k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hF _ _), abs_of_nonneg (hF _ _)]
      have := mul_le_mul_of_nonneg_left (up l k) (mul_nonneg (hF a l) (hF b k))
      linarith
    have p1 : 0 ≤ ∑ l, F a l * v l := Finset.sum_nonneg fun l _ => mul_nonneg (hF _ _) (hv l).le
    have p2 : 0 ≤ ∑ l, F b l * v l := Finset.sum_nonneg fun l _ => mul_nonneg (hF _ _) (hv l).le
    have b2 : (∑ l, F a l * v l) * ∑ k, F b k * v k ≤ (c * v a) * (c * v b) :=
      mul_le_mul (hFv a) (hFv b) p2 (mul_nonneg hc0 (hv a).le)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left b2 N0
    have := hE a b
    nlinarith
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hN2 : N ≤ N * c ^ 2 + δ := by
    refine Finset.sup'_le hne _ fun p _ => ?_
    rw [div_le_iff₀ (mul_pos (hv _) (hv _))]
    exact step _ _
  have hN3 : N ≤ δ / (1 - c ^ 2) := by
    rw [le_div_iff₀ hc2]
    linarith
  exact (up i j).trans (mul_le_mul_of_nonneg_right hN3 (mul_pos (hv i) (hv j)).le)

/-- The stationary covariance equation has exactly one solution, and it is symmetric. -/
theorem lyapunov_exists_unique [NeZero n] {F : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} {c : ℝ} (hF : ∀ i j, 0 ≤ F i j)
    (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1) (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ∃! S : Matrix (Fin n) (Fin n) ℝ, S = F * S * Fᵀ + Q := by
  have zero : ∀ D : Matrix (Fin n) (Fin n) ℝ, D = F * D * Fᵀ → D = 0 := by
    intro D hD
    ext i j
    have k := lyapunov_error (D := D) (E := 0) (δ := 0) hF hv hc0 hc hFv (by rw [add_zero]; exact hD) (by simp) i j
    rw [zero_div, zero_mul] at k
    exact abs_eq_zero.1 (le_antisymm k (abs_nonneg _))
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun D => D - F * D * Fᵀ
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r A => by simp [smul_sub] }
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    exact fun D hD => zero D (sub_eq_zero.1 hD)
  obtain ⟨S, hS⟩ := (LinearMap.injective_iff_surjective.1 inj) Q
  have hS' : S - F * S * Fᵀ = Q := hS
  refine ⟨S, by rw [← hS']; abel, fun S' h' => ?_⟩
  refine inj ?_
  show S' - F * S' * Fᵀ = S - F * S * Fᵀ
  rw [hS', sub_eq_iff_eq_add, add_comm]
  exact h'

/-! ### The certificate in interval form -/

namespace Iv

def sumI : (n : ℕ) → (Fin n → Iv) → Iv
  | 0, _ => frac 0 1
  | n + 1, f => add (f 0) (sumI n fun i => f i.succ)

def mulN (n : ℕ) (A B : Fin n → Fin n → Iv) : Fin n → Fin n → Iv := fun i j => sumI n fun k => mul (A i k) (B k j)

/-- Data of a certificate: the approximation `hat / d`, the vector `v / dv`, the contraction `c / dc` and the size
`δ / dδ` of the residual. -/
structure Lyap (n : ℕ) where
  hat : Fin n → Fin n → ℤ
  d : ℕ
  v : Fin n → ℤ
  dv : ℕ
  c : ℕ
  dc : ℕ
  δ : ℕ
  dδ : ℕ

variable {n : ℕ}

def Lyap.hatI (L : Lyap n) : Fin n → Fin n → Iv := fun i j => frac (L.hat i j) L.d

def Lyap.resid (L : Lyap n) (F : Fin n → Fin n → Iv) (G : Fin n → Iv) (i j : Fin n) : Iv :=
  sub (add (mulN n (mulN n F L.hatI) (fun i j => F j i) i j) (mul (G i) (G j))) (L.hatI i j)

def Lyap.ok (L : Lyap n) (F : Fin n → Fin n → Iv) (G : Fin n → Iv) : Bool :=
  decide (0 < L.d ∧ 0 < L.dv ∧ 0 < L.dδ ∧ L.c < L.dc ∧ (∀ i, 0 < L.v i) ∧ (∀ i j, (frac 0 1).below (F i j) = true) ∧
    (∀ i, (sumI n fun j => mul (F i j) (frac (L.v j) L.dv)).below (mul (frac L.c L.dc) (frac (L.v i) L.dv)) = true) ∧
    ∀ i j, (abs (L.resid F G i j)).below (mul (frac L.δ L.dδ) (mul (frac (L.v i) L.dv) (frac (L.v j) L.dv))) = true)

/-- Enclosure of the solution. -/
def Lyap.sol (L : Lyap n) (i j : Fin n) : Iv :=
  widen (L.hatI i j) (mul (div (frac L.δ L.dδ) (sub (frac 1 1) (pow (frac L.c L.dc) 2)))
    (mul (frac (L.v i) L.dv) (frac (L.v j) L.dv)))

end Iv

theorem In.sumI : ∀ (n : ℕ) {f : Fin n → ℝ} {f' : Fin n → Iv}, (∀ i, In (f i) (f' i)) →
    In (∑ i, f i) (Iv.sumI n f')
  | 0, f, f', _ => by simpa [Iv.sumI] using In.zero
  | n + 1, f, f', h => by
    rw [Fin.sum_univ_succ]
    exact (h 0).add (In.sumI n fun i => h i.succ)

theorem In.mulN {A B : Matrix (Fin n) (Fin n) ℝ} {A' B' : Fin n → Fin n → Iv} (hA : ∀ i j, In (A i j) (A' i j))
    (hB : ∀ i j, In (B i j) (B' i j)) (i j : Fin n) : In ((A * B) i j) (Iv.mulN n A' B' i j) := by
  rw [Matrix.mul_apply]
  exact In.sumI n fun k => (hA i k).mul (hB k j)

/-- **Certificate for `S = F S Fᵀ + G Gᵀ`.** The equation has one solution, and it lies in the computed enclosure. -/
theorem lyap_cert [NeZero n] {F : Matrix (Fin n) (Fin n) ℝ} {G : Fin n → ℝ} {F' : Fin n → Fin n → Iv} {G' : Fin n → Iv}
    (hF : ∀ i j, In (F i j) (F' i j)) (hG : ∀ i, In (G i) (G' i)) (L : Iv.Lyap n) (h : L.ok F' G' = true) :
    (∃! S : Matrix (Fin n) (Fin n) ℝ, S = F * S * Fᵀ + vecMulVec G G) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = F * S * Fᵀ + vecMulVec G G → ∀ i j, In (S i j) (L.sol i j) := by
  simp only [Iv.Lyap.ok, decide_eq_true_eq] at h
  obtain ⟨d0, dv0, dδ0, hc, hv, hF0, hFv, hE⟩ := h
  have dvR : (0 : ℝ) < L.dv := by exact_mod_cast dv0
  have dcR : (0 : ℝ) < L.dc := by exact_mod_cast (Nat.zero_le _).trans_lt hc
  set v : Fin n → ℝ := fun i => (L.v i : ℝ) / L.dv with hvdef
  have vI : ∀ i, In (v i) (Iv.frac (L.v i) L.dv) := fun i => In.frac _ _
  have v0 : ∀ i, 0 < v i := fun i => div_pos (by exact_mod_cast hv i) dvR
  have cI : In ((L.c : ℝ) / L.dc) (Iv.frac L.c L.dc) := by simpa using In.frac (L.c : ℤ) L.dc
  have δI : In ((L.δ : ℝ) / L.dδ) (Iv.frac L.δ L.dδ) := by simpa using In.frac (L.δ : ℤ) L.dδ
  have c0 : (0 : ℝ) ≤ (L.c : ℝ) / L.dc := by positivity
  have c1 : (L.c : ℝ) / L.dc < 1 := by
    rw [div_lt_one dcR]
    exact_mod_cast hc
  have nF : ∀ i j, 0 ≤ F i j := fun i j => In.zero.le (hF i j) (hF0 i j)
  have cF : ∀ i, ∑ j, F i j * v j ≤ (L.c : ℝ) / L.dc * v i := fun i =>
    (In.sumI n fun j => (hF i j).mul (vI j)).le (cI.mul (vI i)) (hFv i)
  refine ⟨lyapunov_exists_unique nF v0 c0 c1 cF _, fun S hS i j => ?_⟩
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (L.hat i j : ℝ) / L.d with hH
  have HI : ∀ i j, In (H i j) (L.hatI i j) := fun i j => In.frac _ _
  set E := F * H * Fᵀ + vecMulVec G G - H with hEdef
  have hD : S - H = F * (S - H) * Fᵀ + E := by
    rw [hEdef, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hS]
    abel
  have EI : ∀ i j, In (E i j) (L.resid F' G' i j) := fun i j =>
    ((In.mulN (In.mulN hF HI) (fun i j => hF j i) i j).add ((hG i).mul (hG j))).sub (HI i j)
  have k := lyapunov_error (D := S - H) (E := E) (δ := (L.δ : ℝ) / L.dδ) nF v0 c0 c1 cF hD
    (fun i j => (EI i j).abs.le (δI.mul ((vI i).mul (vI j))) (hE i j)) i j
  exact (HI i j).widen ((δI.div (In.one.sub (cI.pow 2))).mul ((vI i).mul (vI j))) k

end Lyapunov

end Paper1Revision95F
