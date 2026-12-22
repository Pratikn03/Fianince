import Proofs.Formal.V77_UnitRate

/-!
# thm:unit_rate as one statement about one minimax number

`Nstar K U T a κ σ W R Ab ε common` is the printed `N*(ε)`: the least number `N` of records for which some
design (rates unit by unit, replacements and private randomization, all functions of the pricing errors
seen) and some estimator satisfy `P(d ≤ ε) ≥ 3/4` for every population of the class.  `common = True`
restricts to designs with one common rate.  `K` is the printed `K'`, `U` the printed `Ū`, `R` the printed
`r̄`, `T` the printed `T₀`, `Ab` the printed `Ā`.

* `unit_rate`: `c ε^{-(4K-2)} ≤ N*(ε) ≤ N*_common(ε) ≤ C ε^{-(4K-2)} log²(1/ε)`, both numbers attained.
* `design_reaches`: the search of `V77_UnitRate` run as an adaptive design in the sequential market of the
  lower bound.  The averages are rounded down to a grid, so rates and estimates depend on finitely many
  integers and are measurable.
* `exp_wsum`, `news_tail`: exponential moment and tail bound for the news along an adaptive history.
* `rate_numbers`: the arithmetic of the count (as in `V77Unit.upper_rate`, with `2σ` in place of `σ`).

Differences from print.
* Records have exactly `T` dates.  A record that ends earlier is one whose later dates are ignored.
* The success event `{d ≤ ε}` is required to be measurable, and the estimated measures to be finite.
* The rounding of the averages is not in the printed proof; it changes only the constant `C`.
* `a < 1` is not listed: it follows from `a + κW/(1-R) ≤ 1-m`.
-/

open Finset MeasureTheory ProbabilityTheory V77Seq
open scoped NNReal

set_option linter.unusedSectionVars false

namespace V77Unit

/-! ## Values along a history -/
section Trace
variable {Sd : Type} [MeasurableSpace Sd]

/-- Values of `F n` (history before date `n`, observation at date `n`) for the dates `n < N`. -/
def tr (F : ∀ n, Hist Sd n × ℝ → ℝ) : ∀ N, Hist Sd N → ℕ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun h i => if i = n then F n h else tr F n h.1 i

/-- The pricing errors observed before date `N`; `0` from date `N` on. -/
def obsv : ∀ N, Hist Sd N → ℕ → ℝ := tr fun _ p => p.2

/-- The conditional means at the dates before `N`. -/
def mns (m : ∀ n, Hist Sd n → ℝ) : ∀ N, Hist Sd N → ℕ → ℝ := tr fun n p => m n p.1

lemma tr_ge (F : ∀ n, Hist Sd n × ℝ → ℝ) : ∀ N h i, N ≤ i → tr F N h i = 0
  | 0, _, _, _ => rfl
  | n + 1, h, i, hi => by
    unfold tr
    rw [ite_eq_right (by omega)]; exact tr_ge F n h.1 i (by omega)

lemma tr_lt (F : ∀ n, Hist Sd n × ℝ → ℝ) (N : ℕ) (h : Hist Sd (N + 1)) {i : ℕ} (hi : i < N) :
    tr F (N + 1) h i = tr F N h.1 i := by
  conv_lhs => unfold tr
  rw [ite_eq_right (by omega)]

lemma tr_eq (F : ∀ n, Hist Sd n × ℝ → ℝ) (N : ℕ) (h : Hist Sd (N + 1)) :
    tr F (N + 1) h N = F N h := by
  conv_lhs => unfold tr
  rw [ite_eq_left rfl]

lemma tr_meas {F : ∀ n, Hist Sd n × ℝ → ℝ} (hF : ∀ n, Measurable (F n)) :
    ∀ N i, Measurable fun h => tr F N h i
  | 0, _ => measurable_const
  | n + 1, i => by
    by_cases hi : i = n
    · have : (fun h : Hist Sd (n + 1) => tr F (n + 1) h i) = F n := by
        funext h; rw [hi]; exact tr_eq F n h
      rw [this]; exact hF n
    · have : (fun h : Hist Sd (n + 1) => tr F (n + 1) h i) = fun h => tr F n h.1 i := by
        funext h; conv_lhs => unfold tr
        rw [ite_eq_right hi]
      rw [this]
      exact (tr_meas hF n i).comp (measurable_fst : Measurable (Prod.fst : Hist Sd n × ℝ → _))

lemma obsv_meas (N i : ℕ) : Measurable fun h : Hist Sd N => obsv N h i :=
  tr_meas (fun _ => measurable_snd) N i

/-- A conditional mean that is a function of the observations is that function of the observations
before its date, read off any later history. -/
lemma mns_eq {m : ∀ n, Hist Sd n → ℝ} {M : ℕ → (ℕ → ℝ) → ℝ} {p : ℕ → Prop}
    (hM : ∀ n, p n → ∀ h, m n h = M n (obsv n h)) : ∀ N h n, n < N → p n →
      mns m N h n = M n fun i => if i < n then obsv N h i else 0
  | 0, _, _, hn, _ => by omega
  | N + 1, h, n, hn, hp => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
    · have e1 := mns_eq hM N h.1 n hlt hp
      unfold mns at e1 ⊢
      rw [tr_lt _ N h hlt, e1]
      congr 1; funext i
      by_cases hi : i < n
      · rw [ite_eq_left hi, ite_eq_left hi]; exact (tr_lt _ N h (hi.trans hlt)).symm
      · rw [ite_eq_right hi, ite_eq_right hi]
    · unfold mns
      rw [tr_eq, hM n hp]
      congr 1; funext i
      by_cases hi : i < n
      · rw [ite_eq_left hi]; exact (tr_lt _ n h hi).symm
      · rw [ite_eq_right hi]; exact tr_ge _ n h.1 i (by omega)

variable {ρ : Measure Sd} [IsProbabilityMeasure ρ] {v : ℝ≥0} {m : ∀ n, Hist Sd n → ℝ}

/-- Weighted sum of the news before date `N`. -/
noncomputable def wsum (m : ∀ n, Hist Sd n → ℝ) (c : ℕ → ℝ) (N : ℕ) (h : Hist Sd N) : ℝ :=
  ∑ n ∈ range N, c n * (obsv N h n - mns m N h n)

lemma wsum_succ (c : ℕ → ℝ) (N : ℕ) (h : Hist Sd (N + 1)) :
    wsum m c (N + 1) h = wsum m c N h.1 + c N * (h.2 - m N h.1) := by
  unfold wsum
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    unfold obsv mns
    rw [tr_lt _ N h (mem_range.1 hn), tr_lt _ N h (mem_range.1 hn)]
  · unfold obsv mns; rw [tr_eq, tr_eq]

lemma wsum_meas (hm : ∀ n, Measurable (m n)) (c : ℕ → ℝ) (N : ℕ) : Measurable (wsum m c N) := by
  unfold wsum
  refine Finset.measurable_sum _ fun n _ => ((obsv_meas N n).sub ?_).const_mul _
  exact tr_meas (fun n => (hm n).comp measurable_fst) N n

/-- Exponential moment of a weighted sum of the news. -/
lemma exp_wsum (hm : ∀ n, Measurable (m n)) (c : ℕ → ℝ) : ∀ N,
    ∫⁻ h, ENNReal.ofReal (Real.exp (wsum m c N h)) ∂(law ρ v m N) =
      ENNReal.ofReal (Real.exp (v * (∑ n ∈ range N, c n ^ 2) / 2)) := by
  intro N
  induction N with
  | zero => show ∫⁻ h : Sd, _ ∂ρ = _; simp [wsum]
  | succ N ih =>
    have hG : Measurable fun p : Hist Sd N × ℝ =>
        ENNReal.ofReal (Real.exp (wsum m c (N + 1) p)) :=
      (wsum_meas hm c (N + 1)).exp.ennreal_ofReal
    refine (lintegral_law hm N hG).trans ?_
    have e : ∀ h, ∫⁻ y, ENNReal.ofReal (Real.exp (wsum m c (N + 1) (h, y)))
        ∂(gaussianReal (m N h) v) = ENNReal.ofReal (Real.exp (wsum m c N h)) *
          ENNReal.ofReal (Real.exp (v * c N ^ 2 / 2)) := fun h => by
      rw [shift_int hG (m N h) h]
      have e1 : ∀ y, ENNReal.ofReal (Real.exp (wsum m c (N + 1) (h, m N h + y))) =
          ENNReal.ofReal (Real.exp (wsum m c N h)) * ENNReal.ofReal (Real.exp (c N * y)) :=
        fun y => by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2
          refine (wsum_succ c N (h, m N h + y)).trans ?_
          show wsum m c N h + c N * (m N h + y - m N h) = _
          ring
      simp only [e1]
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal (c N))
        (Filter.Eventually.of_forall fun y => by positivity)]
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (c N)
      unfold mgf at this
      rw [this]; congr 2; ring
    simp only [e]
    rw [lintegral_mul_const _ (wsum_meas hm c N).exp.ennreal_ofReal, ih,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, sum_range_succ]
    congr 2; ring

/-- One-sided Chernoff bound for the news at the dates `A`. -/
lemma news_tail_one (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range N) (h0 : 0 < A.card) {sg : ℝ} (hsg : sg ^ 2 = 1) {u : ℝ} (hu : 0 ≤ u) :
    (law ρ v m N).real {h | u ≤ sg * ∑ n ∈ A, (obsv N h n - mns m N h n)} ≤
      Real.exp (-u ^ 2 / (2 * (A.card * v))) := by
  classical
  have := law_prob (ρ := ρ) (v := v) hm N
  have hv0 : (0 : ℝ) < v := by positivity
  have hc : (0 : ℝ) < A.card := by exact_mod_cast h0
  set t := u / (A.card * v) with ht
  have ht0 : 0 ≤ t := by positivity
  set c : ℕ → ℝ := fun n => if n ∈ A then t * sg else 0 with hcdef
  have hw : ∀ h, wsum m c N h = t * (sg * ∑ n ∈ A, (obsv N h n - mns m N h n)) := fun h => by
    unfold wsum
    rw [← mul_assoc, mul_sum, ← sum_subset hA fun n _ hn => by simp [hcdef, hn]]
    exact sum_congr rfl fun n hn => by simp [hcdef, hn]
  have hs : ∑ n ∈ range N, c n ^ 2 = A.card * t ^ 2 := by
    rw [← sum_subset hA fun n _ hn => by simp [hcdef, hn],
      sum_congr rfl fun n hn => (by simp [hcdef, hn, mul_pow, hsg] : c n ^ 2 = t ^ 2),
      sum_const, nsmul_eq_mul]
  have hmk := mul_meas_ge_le_lintegral (μ := law ρ v m N) (wsum_meas hm c N).exp.ennreal_ofReal
    (ENNReal.ofReal (Real.exp (t * u)))
  rw [exp_wsum hm c N, hs] at hmk
  have hsub : (law ρ v m N) {h | u ≤ sg * ∑ n ∈ A, (obsv N h n - mns m N h n)} ≤
      (law ρ v m N) {h | ENNReal.ofReal (Real.exp (t * u)) ≤
        ENNReal.ofReal (Real.exp (wsum m c N h))} := by
    refine measure_mono fun h hh => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hw]; exact mul_le_mul_of_nonneg_left hh ht0
  have h1 := (mul_le_mul_right hsub (ENNReal.ofReal (Real.exp (t * u)))).trans hmk
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h2
  refine h2.trans (le_of_eq ?_)
  congr 1; rw [ht]; field_simp; ring

/-- Two-sided bound for the news at the dates `A`. -/
lemma news_tail (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range N) (h0 : 0 < A.card) {u : ℝ} (hu : 0 ≤ u) :
    (law ρ v m N).real {h | u ≤ |∑ n ∈ A, (obsv N h n - mns m N h n)|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (A.card * v))) := by
  have := law_prob (ρ := ρ) (v := v) hm N
  have h1 := news_tail_one (ρ := ρ) hv hm hA h0 (sg := 1) (by norm_num) hu
  have h2 := news_tail_one (ρ := ρ) hv hm hA h0 (sg := -1) (by norm_num) hu
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  refine le_trans (measureReal_mono fun h hh => ?_) (measureReal_union_le _ _)
  rcases le_abs.1 (show u ≤ |_| from hh) with h | h
  · left; show u ≤ 1 * _; rwa [one_mul]
  · right; show u ≤ -1 * _; rwa [neg_one_mul]

end Trace

/-! ## The search as a design: fresh records, one common rate, rounded averages -/
section Algo

/-- The bisection depends on the readings at earlier steps only. -/
lemma cut_congr {Z E : ℝ} {R R' : ℕ → ℝ → ℝ} : ∀ {j : ℕ}, (∀ i < j, ∀ θ, R i θ = R' i θ) →
    cut Z E R j = cut Z E R' j
  | 0, _ => rfl
  | j + 1, h => by
    have ih := cut_congr (Z := Z) (E := E) fun i hi => h i (Nat.lt_succ_of_lt hi)
    unfold cut
    rw [ih, h j (Nat.lt_succ_self j)]

lemma expl_congr {Z e : ℝ} {J : ℕ} {obs obs' : ℕ → ℕ → ℝ → ℝ} : ∀ {k : ℕ},
    (∀ k' < k, ∀ j < J, ∀ θ, obs k' j θ = obs' k' j θ) → expl Z e J obs k = expl Z e J obs' k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := expl_congr (Z := Z) (e := e) fun k' hk => h k' (Nat.lt_succ_of_lt hk)
    have hc : cut Z (Ek e k) (fun j θ => obs k j θ - expl Z e J obs k θ) J =
        cut Z (Ek e k) (fun j θ => obs' k j θ - expl Z e J obs' k θ) J :=
      cut_congr fun j hj θ => by rw [h k (Nat.lt_succ_self k) j hj, ih]
    funext θ
    unfold expl
    rw [hc, ih]

/-- The rate asked depends on earlier readings only. -/
lemma ask_congr {Z e : ℝ} {J k j : ℕ} {obs obs' : ℕ → ℕ → ℝ → ℝ}
    (h1 : ∀ k' < k, ∀ j < J, ∀ θ, obs k' j θ = obs' k' j θ)
    (h2 : ∀ j' < j, ∀ θ, obs k j' θ = obs' k j' θ) :
    ask Z (Ek e k) (resid Z e J obs k) j = ask Z (Ek e k) (resid Z e J obs' k) j := by
  have : cut Z (Ek e k) (resid Z e J obs k) j = cut Z (Ek e k) (resid Z e J obs' k) j :=
    cut_congr fun i hi θ => by unfold resid; rw [h2 i hi, expl_congr h1]
  unfold ask; rw [this]

lemma cut_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (E : ℝ) (R : ℕ → ℝ → ℝ) : ∀ j,
    0 ≤ (cut Z E R j).1 ∧ 0 ≤ (cut Z E R j).2
  | 0 => ⟨le_rfl, hZ⟩
  | j + 1 => by
    have ih := cut_nonneg hZ E R j
    unfold cut; split_ifs
    · exact ⟨by simp only; linarith [ih.1, ih.2], ih.2⟩
    · exact ⟨ih.1, by simp only; linarith [ih.1, ih.2]⟩

lemma ask_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (E : ℝ) (R : ℕ → ℝ → ℝ) (j : ℕ) : 0 ≤ ask Z E R j := by
  unfold ask; linarith [(cut_nonneg hZ E R j).1, (cut_nonneg hZ E R j).2]

/-- The numbers of the design. `T` dates in a record, response read at date `L`, `n₀` records for each
query, `J` steps, `nv` directions, grid `g`. -/
structure Par where
  (a κ Ab Z e g : ℝ)
  (T L n₀ J U nv : ℕ)

variable (q : Par)

/-- Record index of repetition `i` of query (direction `s`, size `k`, step `j`). -/
def Par.rc (s k j i : ℕ) : ℕ := ((s * q.U + k) * q.J + j) * q.n₀ + i

/-- Date at which that record is read. -/
def Par.dt (s k j i : ℕ) : ℕ := q.rc s k j i * q.T + q.L

/-- The average reading of a query, rounded down to the grid: an integer. -/
noncomputable def Par.qz (y : ℕ → ℝ) (s k j : ℕ) : ℤ :=
  ⌊(∑ i ∈ range q.n₀, (y (q.dt s k j i) - q.a * q.Ab) / q.κ) / q.n₀ / q.g⌋

/-- The rounded readings for direction `s`. -/
noncomputable def Par.ob (y : ℕ → ℝ) (s : ℕ) : ℕ → ℕ → ℝ → ℝ := fun k j _ => q.g * q.qz y s k j

/-- Common rate at date `n`, a function of the pricing errors seen. -/
noncomputable def Par.rt (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  if n % q.T = q.L then
    ask q.Z (Ek q.e (n / q.T / q.n₀ / q.J % q.U))
      (resid q.Z q.e q.J (q.ob y (n / q.T / q.n₀ / q.J / q.U)) (n / q.T / q.n₀ / q.J % q.U))
      (n / q.T / q.n₀ % q.J)
  else 0

/-- Direction used in record `r`. -/
noncomputable def Par.τ (r : ℕ) : ℝ :=
  if h : r / q.n₀ / q.J / q.U < q.nv then dirs q.nv ⟨_, h⟩ else 0

lemma Par.τ_ok (r : ℕ) : 0 ≤ q.τ r ∧ q.τ r ≤ 1 := by
  unfold Par.τ; split_ifs with h
  · exact (dirs_ok q.nv).2 _
  · exact ⟨le_rfl, zero_le_one⟩

lemma divmod {a b c : ℕ} (h : c < b) : (a * b + c) / b = a ∧ (a * b + c) % b = c := by
  have hb : 0 < b := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

lemma Par.dt_dec {s k j i : ℕ} (hL : q.L < q.T) (hi : i < q.n₀) (hj : j < q.J) (hk : k < q.U) :
    q.dt s k j i % q.T = q.L ∧ q.dt s k j i / q.T = q.rc s k j i ∧
      q.rc s k j i / q.n₀ % q.J = j ∧ q.rc s k j i / q.n₀ / q.J % q.U = k ∧
      q.rc s k j i / q.n₀ / q.J / q.U = s := by
  unfold Par.dt Par.rc
  refine ⟨(divmod hL).2, (divmod hL).1, ?_, ?_, ?_⟩
  · rw [(divmod hi).1, (divmod hj).2]
  · rw [(divmod hi).1, (divmod hj).1, (divmod hk).2]
  · rw [(divmod hi).1, (divmod hj).1, (divmod hk).1]

lemma lex_lt {a b c a' : ℕ} (h : a < a') (hb : c < b) : a * b + c < a' * b := by
  have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this; omega

lemma Par.dt_lt {s k j i k' j' i' : ℕ} (hL : q.L < q.T) (hi' : i' < q.n₀) (hj' : j' < q.J)
    (h : k' < k ∨ k' = k ∧ j' < j) : q.dt s k' j' i' < q.dt s k j i := by
  have h1 : (s * q.U + k') * q.J + j' < (s * q.U + k) * q.J + j := by
    rcases h with h | ⟨rfl, h⟩
    · have := lex_lt (b := q.J) (c := j') (show s * q.U + k' < s * q.U + k by omega) hj'
      omega
    · omega
  have h2 : q.rc s k' j' i' < q.rc s k j i := by
    unfold Par.rc; have := lex_lt (b := q.n₀) (c := i') h1 hi'; omega
  unfold Par.dt; have := lex_lt (b := q.T) (c := q.L) h2 hL; omega

lemma Par.dt_bound {s k j i : ℕ} (hL : q.L < q.T) (hi : i < q.n₀) (hj : j < q.J) (hk : k < q.U)
    (hs : s < q.nv) : q.dt s k j i < q.nv * q.U * q.J * q.n₀ * q.T :=
  lex_lt (lex_lt (lex_lt (lex_lt hs hk) hj) hi) hL

/-- The rate at the dates of a query, computed from the errors before that date, is the one the search
asks for when it is run on all readings. -/
lemma Par.rt_eq {s k j i : ℕ} (hL : q.L < q.T) (hi : i < q.n₀) (hj : j < q.J) (hk : k < q.U)
    (y : ℕ → ℝ) {ob' : ℕ → ℕ → ℝ → ℝ}
    (hob : ∀ k' < q.U, ∀ j' < q.J, ∀ θ, ob' k' j' θ = q.ob y s k' j' θ) :
    q.rt (q.dt s k j i) (fun n => if n < q.dt s k j i then y n else 0) =
      ask q.Z (Ek q.e k) (resid q.Z q.e q.J ob' k) j := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := q.dt_dec (s := s) hL hi hj hk
  have key : ∀ k' j', j' < q.J → k' < k ∨ k' = k ∧ j' < j → ∀ θ,
      q.ob (fun n => if n < q.dt s k j i then y n else 0) s k' j' θ = ob' k' j' θ := by
    intro k' j' hj' h θ
    rw [hob k' (by omega) j' hj']
    unfold Par.ob Par.qz
    have e1 : ∀ i' ∈ range q.n₀, ((if q.dt s k' j' i' < q.dt s k j i then y (q.dt s k' j' i') else 0) -
        q.a * q.Ab) / q.κ = (y (q.dt s k' j' i') - q.a * q.Ab) / q.κ := fun i' hi' => by
      rw [ite_eq_left (q.dt_lt (i := i) hL (mem_range.1 hi') hj' h)]
    simp only
    rw [sum_congr rfl e1]
  unfold Par.rt
  rw [ite_eq_left d1, d2, d3, d4, d5]
  exact ask_congr (fun k' hk' j' hj' => key k' j' hj' (.inl hk'))
    fun j' hj' => key k j' (by omega) (.inr ⟨rfl, hj'⟩)

variable {Sd : Type} [MeasurableSpace Sd]

lemma Par.qz_meas (N s k j : ℕ) : Measurable fun h : Hist Sd N => q.qz (obsv N h) s k j := by
  unfold Par.qz
  refine Int.measurable_floor.comp (((Finset.measurable_sum _ fun i _ => ?_).div_const _).div_const _)
  exact ((obsv_meas N _).sub_const _).div_const _

/-- Rates are measurable because they depend on finitely many integers. -/
lemma Par.rt_meas (n : ℕ) : Measurable fun h : Hist Sd n => q.rt n (obsv n h) := by
  unfold Par.rt
  split_ifs with hn
  swap
  · exact measurable_const
  generalize n / q.T / q.n₀ / q.J % q.U = k
  generalize n / q.T / q.n₀ % q.J = j
  generalize n / q.T / q.n₀ / q.J / q.U = s
  let Q : Hist Sd n → (Fin (k + 1) × Fin (q.J + j + 1) → ℤ) := fun h p => q.qz (obsv n h) s p.1 p.2
  have hQ : Measurable Q := measurable_pi_iff.2 fun p => q.qz_meas n s p.1 p.2
  let G : (Fin (k + 1) × Fin (q.J + j + 1) → ℤ) → ℝ := fun z =>
    ask q.Z (Ek q.e k) (resid q.Z q.e q.J (fun k' j' _ =>
      if h : k' < k + 1 ∧ j' < q.J + j + 1 then q.g * z (⟨k', h.1⟩, ⟨j', h.2⟩) else 0) k) j
  have hG : Measurable G := measurable_of_countable G
  have : (fun h : Hist Sd n => ask q.Z (Ek q.e k) (resid q.Z q.e q.J (q.ob (obsv n h) s) k) j) =
      G ∘ Q := by
    funext h
    refine ask_congr (fun k' hk' j' hj' θ => ?_) fun j' hj' θ => ?_
    · rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
    · rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
  rw [this]; exact hG.comp hQ

/-- The design: before date `L` of record `r` the errors are replaced by `Ā τ_r^{L-1-c}`; at date `L` one
common rate is set and the error is read. -/
noncomputable def Par.design (Sd : Type) [MeasurableSpace Sd] (hZ : 0 ≤ q.Z) (hA : 0 ≤ q.Ab) :
    Design Sd q.U q.Ab where
  rate n _ h := q.rt n (obsv n h)
  rate_nonneg n _ h := by
    unfold Par.rt; split_ifs
    · exact ask_nonneg hZ _ _ _
    · exact le_rfl
  rate_meas n _ := q.rt_meas n
  put n p := if n % q.T < q.L then q.Ab * q.τ (n / q.T) ^ (q.L - 1 - n % q.T) else p.2
  put_meas n := by
    by_cases h : n % q.T < q.L
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h, ite_false]; exact measurable_snd
  put_ok n h x := by
    by_cases hn : n % q.T < q.L
    · right
      simp only [hn, ite_true]
      have h1 := q.τ_ok (n / q.T)
      rw [abs_mul, abs_of_nonneg hA, abs_of_nonneg (pow_nonneg h1.1 _)]
      exact mul_le_of_le_one_right hA (pow_le_one₀ h1.1 h1.2)
    · left; simp only [hn, ite_false]

end Algo

set_option maxHeartbeats 1000000 in
/-- The numbers of the upper bound: directions `nv`, bisection steps `J`, records per query `n₀`,
reading error `e`, moment error `δ`. -/
lemma rate_numbers {K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) {κ σ W Ab : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hW : 0 < W) (hA : 0 < Ab) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ (nv J n₀ : ℕ) (e δ : ℝ), ((nv * U * J * n₀ : ℕ) : ℝ) ≤
        C * (1 / ε ^ (4 * K - 2)) * Real.log (1 / ε) ^ 2 ∧
      (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 ≤ nv ∧ 0 < e ∧ Ab * (2 * K : ℕ) * W / 2 ^ J ≤ 2 * e ∧
      2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2 ≤ n₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
      CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab ≤ δ ∧
      C5 K W * δ ^ (1 / (2 * K - 1 : ℝ)) = ε := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  obtain ⟨nv, hnv⟩ : ∃ nv, nv = (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 := ⟨_, rfl⟩
  set p := 2 * K - 1 with hp
  have hp1 : 1 ≤ p := by omega
  have hC5 : 1 ≤ C5 K W := by
    unfold C5
    have h1 : (1 : ℝ) ≤ 4 ^ (2 * K - 2) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 4 * (K : ℝ) * W := by positivity
    nlinarith
  have hCV := CV_nonneg (2 * K) (dirs nv)
  set Z := Ab * (2 * K : ℕ) * W with hZ
  have hZ0 : 0 < Z := by
    have : (0 : ℝ) < (2 * K : ℕ) := by exact_mod_cast (by omega : 0 < 2 * K)
    positivity
  set c₁ := Ab / ((CV (2 * K) (dirs nv) + 1) * 2 ^ (U + 1) * C5 K W ^ p) with hc₁
  have hc0 : 0 < c₁ := by positivity
  set a₁ := (|Real.log (Z / (2 * c₁))| + p) / Real.log 2 with ha₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a₁ := by positivity
  set x := 8 * ((nv * U : ℕ) : ℝ) * (a₁ + 1) with hx
  have hnvU : (0 : ℝ) < (nv * U : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < nv) (by omega : 0 < U)
  have hx0 : 0 < x := by positivity
  set C := ((nv * U : ℕ) : ℝ) * (a₁ + 1) * (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) with hC
  refine ⟨C, Real.exp (-1), by positivity, Real.exp_pos _, fun ε hε hε0 => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (Real.exp_le_one_iff.2 (by norm_num))
  set ℓ := Real.log (1 / ε) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv]
    have := Real.log_le_log hε hε0
    rw [Real.log_exp] at this; linarith
  set e := c₁ * ε ^ p with he
  have he0 : 0 < e := by positivity
  set J := ⌈Real.logb 2 (Z / (2 * e))⌉₊ with hJ
  set n₀ := ⌈2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2⌉₊ with hn₀
  refine ⟨nv, J, n₀, e, (ε / C5 K W) ^ p, ?_, hnv.ge, he0, steps_enough hZ0 he0, Nat.le_ceil _, ?_⟩
  · -- the count
    have hJ1 : (J : ℝ) ≤ (a₁ + 1) * ℓ := by
      have h1 : Real.logb 2 (Z / (2 * e)) ≤ a₁ * ℓ := by
        have e1 : Z / (2 * e) = Z / (2 * c₁) * (1 / ε) ^ p := by
          rw [he, one_div, inv_pow]; field_simp
        rw [Real.logb, e1, Real.log_mul (by positivity) (by positivity), Real.log_pow, ha₁,
          div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hl2.le
        have := le_abs_self (Real.log (Z / (2 * c₁)))
        have h3 := abs_nonneg (Real.log (Z / (2 * c₁)))
        nlinarith
      have h2 : (J : ℝ) ≤ a₁ * ℓ + 1 := by
        rcases le_total 0 (Real.logb 2 (Z / (2 * e))) with h | h
        · exact (Nat.ceil_lt_add_one h).le.trans (by linarith)
        · rw [hJ, Nat.ceil_eq_zero.2 h]; push_cast; positivity
      linarith
    have hlog : Real.log (8 * (nv * U * J : ℕ)) ≤ (x + 1) * ℓ := by
      rcases Nat.eq_zero_or_pos J with h | h
      · rw [h]; simp; positivity
      · have hJ0 : (0 : ℝ) < J := by exact_mod_cast h
        have h1 : (8 : ℝ) * (nv * U * J : ℕ) ≤ x * ℓ := by
          rw [Nat.cast_mul (nv * U) J, hx]
          calc (8 : ℝ) * (((nv * U : ℕ) : ℝ) * J) ≤ 8 * (((nv * U : ℕ) : ℝ) * ((a₁ + 1) * ℓ)) := by
                gcongr
            _ = _ := by ring
        have h2 : (0 : ℝ) < 8 * (nv * U * J : ℕ) := by
          rw [Nat.cast_mul (nv * U) J]; positivity
        refine (Real.log_le_log h2 h1).trans ?_
        rw [Real.log_mul hx0.ne' (by positivity)]
        have h3 := Real.log_le_sub_one_of_pos hx0
        have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < ℓ)
        nlinarith
    have hq : (1 : ℝ) ≤ 1 / ε ^ (4 * K - 2) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hε.le hε1
    have hn1 : (n₀ : ℝ) ≤ (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ *
        (1 / ε ^ (4 * K - 2)) := by
      have h1 : 2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2 ≤
          2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) := by
        have e2 : (κ * e) ^ 2 = κ ^ 2 * c₁ ^ 2 * ε ^ (4 * K - 2) := by
          rw [he, mul_pow, mul_pow, ← pow_mul, show p * 2 = 4 * K - 2 by omega]; ring
        rw [e2]
        calc _ ≤ 2 * σ ^ 2 * ((x + 1) * ℓ) / (κ ^ 2 * c₁ ^ 2 * ε ^ (4 * K - 2)) := by gcongr
          _ = _ := by field_simp
      have h0 : 0 ≤ 2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) := by
        positivity
      have h2 : (n₀ : ℝ) ≤ 2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) + 1 := by
        rcases le_total 0 (2 * σ ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2) with h | h
        · exact (Nat.ceil_lt_add_one h).le.trans (by linarith)
        · rw [hn₀, Nat.ceil_eq_zero.2 h]; push_cast; linarith
      have h5 := one_le_mul_of_one_le_of_one_le hℓ1 hq
      have e5 : (2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ * (1 / ε ^ (4 * K - 2)) =
          2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) * ℓ * (1 / ε ^ (4 * K - 2)) +
            ℓ * (1 / ε ^ (4 * K - 2)) := by ring
      rw [e5]; linarith
    rw [Nat.cast_mul, Nat.cast_mul (nv * U) J]
    calc ((nv * U : ℕ) : ℝ) * J * n₀ ≤ ((nv * U : ℕ) : ℝ) * ((a₁ + 1) * ℓ) *
          ((2 * σ ^ 2 * (x + 1) / (κ ^ 2 * c₁ ^ 2) + 1) * ℓ * (1 / ε ^ (4 * K - 2))) := by gcongr
      _ = _ := by rw [hC]; ring
  · set δ := (ε / C5 K W) ^ p with hδ
    have hC0 : 0 < C5 K W := by linarith
    have hδ0 : 0 < δ := by positivity
    have hεC : ε / C5 K W ≤ 1 := (div_le_one hC0).2 (hε1.trans hC5)
    have hδ1 : δ ≤ 1 := pow_le_one₀ (by positivity) hεC
    have hle : CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab ≤ δ := by
      have e1 : CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab =
          CV (2 * K) (dirs nv) / (CV (2 * K) (dirs nv) + 1) * δ := by
        rw [he, hc₁, hδ, div_pow]; field_simp
      rw [e1]
      exact mul_le_of_le_one_left hδ0.le ((div_le_one (by linarith)).2 (by linarith))
    refine ⟨hδ0, hδ1, hle, ?_⟩
    have e3 : (2 * K - 1 : ℝ) = ((p : ℕ) : ℝ) := by rw [hp, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e3, hδ, one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    field_simp

/-! ## The minimax number of records -/
section Minimax

/-- `N` records reach accuracy `ε`: some design (rates unit by unit, replacements and private
randomization, all functions of the pricing errors seen) and some estimator have `P(d ≤ ε) ≥ 3/4` for
every population of the class.  `common` asks for one rate common to all units.  Records have `T` dates. -/
def Reaches (K U T : ℕ) (a κ σ W R Ab ε : ℝ) (common : Prop) (N : ℕ) : Prop :=
  ∃ (Sd : Type) (_ : MeasurableSpace Sd) (ρ : Measure Sd) (_ : IsProbabilityMeasure ρ)
    (D : Design Sd U Ab) (Ph : Hist Sd (N * T) → Fin U → Measure ℝ),
    (common → ∀ n u u' h, D.rate n u h = D.rate n u' h) ∧ (∀ h u, IsFiniteMeasure (Ph h u)) ∧
    ∀ P, InPop K W R P → MeasurableSet {h | dPop (Ph h) P ≤ ε} ∧
      3 / 4 ≤ (law ρ (σ ^ 2).toNNReal (mean T a κ (fun u => ker (P u)) D) (N * T)).real
        {h | dPop (Ph h) P ≤ ε}

/-- The printed `N*(ε)`: the least number of records that reaches accuracy `ε`. -/
noncomputable def Nstar (K U T : ℕ) (a κ σ W R Ab ε : ℝ) (common : Prop) : ℕ :=
  sInf {N | Reaches K U T a κ σ W R Ab ε common N}

variable (q : Par)

/-- The rounded readings of all queries: finitely many integers. -/
noncomputable def Par.Q {Sd : Type} [MeasurableSpace Sd] (N : ℕ) (h : Hist Sd N) :
    Fin q.nv × Fin q.U × Fin q.J → ℤ := fun p => q.qz (obsv N h) p.1 p.2.1 p.2.2

/-- The readings for direction `s` recovered from those integers. -/
noncomputable def Par.zob (z : Fin q.nv × Fin q.U × Fin q.J → ℤ) (s : Fin q.nv) : ℕ → ℕ → ℝ → ℝ :=
  fun k j _ => if h : k < q.U ∧ j < q.J then q.g * z (s, ⟨k, h.1⟩, ⟨j, h.2⟩) else 0

lemma choice_fin {U K : ℕ} {W R Ab e : ℝ} {nv : ℕ} (t : Fin nv → ℝ) (zh : Fin nv → ℕ → ℝ) (u : Fin U) :
    IsFiniteMeasure ((choice K W R Ab e t zh : Fin U → Measure ℝ) u) := by
  unfold choice
  split_ifs with h
  · obtain ⟨r, w, -, -, -, hP⟩ := h.choose_spec.1
    rw [hP]; exact atoms_fin _ _
  · infer_instance

set_option maxHeartbeats 1000000 in
/-- The design reaches the accuracy, with one common rate. -/
theorem design_reaches {K U T : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hT : 2 * K + 1 ≤ T) {a κ σ W R Ab e : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hR : R ≤ 1) (hW : 0 ≤ W) (hA : 0 < Ab) (he : 0 < e) {nv : ℕ}
    (hnv : (2 * K - 1) * (U + 1) ^ 2 / 4 + 1 ≤ nv) {J n₀ : ℕ}
    (hJ : Ab * (2 * K : ℕ) * W / 2 ^ J ≤ 2 * e)
    (hn₀ : 2 * (2 * σ) ^ 2 * Real.log (8 * (nv * U * J : ℕ)) / (κ * e) ^ 2 ≤ n₀)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hle : CV (2 * K) (dirs nv) * (2 ^ (U + 1) * e) / Ab ≤ δ) :
    Reaches K U T a κ σ W R Ab (C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))) True (nv * U * J * n₀) := by
  classical
  set Z := Ab * (2 * K : ℕ) * W with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set q : Par := ⟨a, κ, Ab, Z, e, e / 2, T, 2 * K, n₀, J, U, nv⟩ with hq
  have hL : q.L < q.T := by simp only [hq]; omega
  set N := nv * U * J * n₀ * T with hN
  set D : Design Unit U Ab := q.design Unit hZ0 hA.le with hD
  let PhZ : (Fin nv × Fin U × Fin J → ℤ) → Fin U → Measure ℝ := fun z =>
    choice K W R Ab e (dirs nv) fun s k => est Z e J (q.zob z s) k
  have hQm : Measurable fun h : Hist Unit N => q.Q N h :=
    measurable_pi_iff.2 fun p => q.qz_meas N p.1 p.2.1 p.2.2
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, D, fun h => PhZ (q.Q N h),
    fun _ n u u' h => rfl, fun h u => choice_fin _ _ u, fun P hP => ⟨?_, ?_⟩⟩
  · exact hQm (MeasurableSet.of_discrete (s := {z | dPop (PhZ z) P ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))}))
  set m := mean T a κ (fun u => ker (P u)) D with hm
  have hmm : ∀ n, Measurable (m n) := mean_meas T a κ _ D
  have hpr := law_prob (ρ := Measure.dirac ()) (v := (σ ^ 2).toNNReal) hmm N
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h0
    have h0' : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hvv, h0] at h0'; simp at h0'
  -- the conditional mean at a reading date
  have hmean : ∀ n, n % T = 2 * K → ∀ h : Hist Unit n,
      m n h = price a κ (2 * K) Ab (q.τ (n / T)) P (q.rt n (obsv n h)) 0 := fun n hn h => by
    have := price_is_market (T := T) (L := 2 * K) (by omega) (by omega) a κ P D q.τ
      (fun n p hnp => by simp only [hD, Par.design, hq]; rw [ite_eq_left hnp]) hn h
      (θ := q.rt n (obsv n h)) (fun u => rfl) 0
    rw [← this, add_zero]
  have hinj : ∀ s k j, Function.Injective (q.dt s k j) := fun s k j i i' h => by
    unfold Par.dt Par.rc at h
    have h1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q.T) (Nat.add_right_cancel h)
    omega
  let A : Fin nv × Fin U × Fin J → Finset ℕ := fun p =>
    (range n₀).image (q.dt p.1 p.2.1 p.2.2)
  have hAN : ∀ p, A p ⊆ range N := fun p n hn => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (q.dt_bound hL (mem_range.1 hi) p.2.2.2 p.2.1.2 p.1.2)
  have hAc : ∀ p, (A p).card = n₀ := fun p => by
    rw [card_image_of_injective _ (hinj _ _ _), card_range]
  let bad : Fin nv × Fin U × Fin J → Set (Hist Unit N) := fun p =>
    {h | n₀ * (κ * (e / 2)) ≤ |∑ n ∈ A p, (obsv N h n - mns m N h n)|}
  have hbad : ∀ p, (law (Measure.dirac ()) (σ ^ 2).toNNReal m N).real (bad p) ≤
      1 / (4 * (nv * U * J : ℕ)) := fun p => by
    have hc : 1 ≤ nv * U * J := by
      have h1 : 0 < nv := p.1.pos
      have h2 : 0 < J := p.2.2.pos
      exact Nat.succ_le_of_lt (by positivity)
    have hc' : (1 : ℝ) ≤ (nv * U * J : ℕ) := by exact_mod_cast hc
    have hlog : 0 < Real.log (8 * (nv * U * J : ℕ)) := Real.log_pos (by linarith)
    have hn : (0 : ℝ) < n₀ := lt_of_lt_of_le (by positivity) hn₀
    have hn' : 0 < n₀ := by exact_mod_cast hn
    refine (news_tail (ρ := Measure.dirac ()) hv hmm (hAN p) (by rw [hAc]; exact hn')
      (u := n₀ * (κ * (e / 2))) (by positivity)).trans ?_
    rw [hAc, hvv]
    have h1 : Real.exp (-(n₀ * (κ * (e / 2))) ^ 2 / (2 * (n₀ * σ ^ 2))) ≤
        1 / (8 * (nv * U * J : ℕ)) := by
      rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < 8 * (nv * U * J : ℕ)), ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by positivity)] at hn₀
      have e1 : -(n₀ * (κ * (e / 2))) ^ 2 / (2 * (n₀ * σ ^ 2)) =
          -(n₀ * (κ * e) ^ 2 / (8 * σ ^ 2)) := by field_simp; ring
      rw [e1, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ 2 * (1 / (8 * ((nv * U * J : ℕ) : ℝ))) := by linarith
      _ = _ := by field_simp; ring
  have hunion : (law (Measure.dirac ()) (σ ^ 2).toNNReal m N).real (⋃ p, bad p) ≤ 1 / 4 := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun p _ => hbad p).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos (nv * U * J) with h0 | h0
    · rw [h0]; norm_num
    · have : (0 : ℝ) < (nv * U * J : ℕ) := by exact_mod_cast h0
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmeas : MeasurableSet (⋃ p, bad p) := by
    refine MeasurableSet.iUnion fun p => measurableSet_le measurable_const ?_
    refine (Finset.measurable_sum _ fun n _ => (obsv_meas N n).sub ?_).abs
    exact tr_meas (fun n => (hmm n).comp measurable_fst) N n
  have hgood : (⋃ p, bad p)ᶜ ⊆
      {h | dPop (PhZ (q.Q N h)) P ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))} := by
    intro h hω
    rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    set z := q.Q N h with hz
    set zh : Fin nv → ℕ → ℝ := fun s k => est Z e J (q.zob z s) k with hzh
    have ht01 := (dirs_ok nv).2
    have hsz := fun s u => size_bounds (L := 2 * K) hR hA.le (ht01 s).1 (ht01 s).2 hP u
    have hread : ∀ s : Fin nv, ∀ k < U, ∀ j < J,
        |q.zob z s k j (ask Z (Ek e k) (resid Z e J (q.zob z s) k) j) -
          flow U (desc (size (2 * K) Ab (dirs nv s) P))
            (ask Z (Ek e k) (resid Z e J (q.zob z s) k) j)| ≤ e := by
      intro s k hk j hj
      set θ := ask Z (Ek e k) (resid Z e J (q.zob z s) k) j with hθ
      have hθ0 : 0 ≤ θ := ask_nonneg hZ0 _ _ _
      have hb := hω (s, ⟨k, hk⟩, ⟨j, hj⟩)
      simp only [bad, Set.mem_ofPred_eq, not_le] at hb
      have hn : (0 : ℝ) < n₀ := by
        rcases Nat.eq_zero_or_pos n₀ with h0 | h0
        · have h1 := abs_nonneg (∑ n ∈ A (s, ⟨k, hk⟩, ⟨j, hj⟩), (obsv N h n - mns m N h n))
          rw [h0] at hb; simp only [Nat.cast_zero, zero_mul] at hb; linarith
        · exact_mod_cast h0
      have e0 : ∑ n ∈ A (s, ⟨k, hk⟩, ⟨j, hj⟩), (obsv N h n - mns m N h n) =
          ∑ i ∈ range n₀, (obsv N h (q.dt s k j i) - mns m N h (q.dt s k j i)) :=
        sum_image fun i _ i' _ hii => hinj _ _ _ hii
      rw [e0] at hb
      set F := flow U (desc (size (2 * K) Ab (dirs nv s) P)) θ with hF
      have hmn : ∀ i ∈ range n₀, mns m N h (q.dt s k j i) = a * Ab + κ * F := fun i hi => by
        have hi := mem_range.1 hi
        obtain ⟨d1, d2, -, -, d5⟩ := q.dt_dec (s := s) hL hi hj hk
        have hlt := q.dt_bound (s := s) hL hi hj hk s.2
        rw [mns_eq (p := fun n => n % T = 2 * K)
          (M := fun n y => price a κ (2 * K) Ab (q.τ (n / T)) P (q.rt n y) 0) hmean N h _ hlt d1]
        rw [q.rt_eq hL hi hj hk (obsv N h) (ob' := q.zob z s) fun k' hk' j' hj' θ => by
          unfold Par.zob; rw [dite_eq_left ⟨hk', hj'⟩]; rfl]
        have e2 : q.τ (q.dt s k j i / T) = dirs nv s := by
          have : q.dt s k j i / T = q.rc s k j i := d2
          rw [this]; unfold Par.τ
          rw [dite_eq_left (by rw [d5]; exact s.2)]
          congr 1; exact Fin.ext d5
        rw [e2]
        show price a κ (2 * K) Ab (dirs nv s) P θ 0 = _
        rw [hF, flow_desc]; unfold price
        rw [sum_congr rfl fun u _ => soft_nonneg (hsz s u).1 hθ0, pow_zero, mul_one, add_zero]
      have e1 : (∑ i ∈ range n₀, (obsv N h (q.dt s k j i) - a * Ab) / κ) / n₀ = F +
          (∑ i ∈ range n₀, (obsv N h (q.dt s k j i) - mns m N h (q.dt s k j i))) / (n₀ * κ) := by
        have h1 : ∀ i ∈ range n₀, (obsv N h (q.dt s k j i) - a * Ab) / κ = F +
            (obsv N h (q.dt s k j i) - mns m N h (q.dt s k j i)) / κ := fun i hi => by
          rw [hmn i hi]; field_simp; ring
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
        field_simp
      have e3 : |(∑ i ∈ range n₀, (obsv N h (q.dt s k j i) - mns m N h (q.dt s k j i))) / (n₀ * κ)| ≤
          e / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < n₀ * κ), div_le_iff₀ (by positivity)]
        linarith
      set S := (∑ i ∈ range n₀, (obsv N h (q.dt s k j i) - mns m N h (q.dt s k j i))) / (n₀ * κ)
      have e4 : q.zob z s k j θ = e / 2 * ⌊(F + S) / (e / 2)⌋ := by
        unfold Par.zob; rw [dite_eq_left ⟨hk, hj⟩, ← e1]; rfl
      have f1 := Int.floor_le ((F + S) / (e / 2))
      have f2 := Int.lt_floor_add_one ((F + S) / (e / 2))
      rw [le_div_iff₀ (by positivity)] at f1
      rw [div_lt_iff₀ (by positivity)] at f2
      rw [e4]
      have := abs_le.1 e3
      rw [abs_le]; constructor <;> nlinarith
    have hest : ∀ s, ∀ k < U, |zh s k - desc (size (2 * K) Ab (dirs nv s) P) k| ≤ 2 ^ U * e := by
      intro s k hk
      refine (sizes_found (desc_anti _) (fun i hi => ?_) (fun i hi => ?_) he.le hJ
        (hread s) k hk).2
      · obtain ⟨u, hu⟩ := desc_mem (size (2 * K) Ab (dirs nv s) P) hi
        rw [hu]; exact (hsz s u).1
      · obtain ⟨u, hu⟩ := desc_mem (size (2 * K) Ab (dirs nv s) P) hi
        rw [hu]; exact (hsz s u).2
    have hex : ∃ Q : Fin U → Measure ℝ, Qual K W R Ab e (dirs nv) zh Q := ⟨P, hP, hest⟩
    have hqq : Qual K W R Ab e (dirs nv) zh (choice K W R Ab e (dirs nv) zh : Fin U → Measure ℝ) := by
      unfold choice; rw [dite_eq_left hex]; exact hex.choose_spec
    refine sizes_to_loss hK hU hR hA (S := Fin nv) (by simpa using hnv) (dirs_ok nv).1 hqq.1 hP
      (η := 2 ^ (U + 1) * e) (fun s k hk => ?_) hδ hδ1 hle
    have h1 := hqq.2 s k hk
    have h2 := hest s k hk
    rw [abs_sub_comm] at h1
    refine (abs_sub_le _ (zh s k) _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [pow_succ]; ring
  have h1 := measureReal_mono (μ := law (Measure.dirac ()) (σ ^ 2).toNNReal m N) hgood
  rw [probReal_compl_eq_one_sub hmeas] at h1
  have h2 : (3 : ℝ) / 4 ≤ (law (Measure.dirac ()) (σ ^ 2).toNNReal m N).real
      {h | dPop (PhZ (q.Q N h)) P ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ))} := by linarith
  exact h2

/-- **thm:unit_rate.**  One minimax quantity, `Nstar`, with two-sided bounds.  Under the printed
conditions there are `c, C, ε₀ > 0`, free of `ε`, such that for `ε ≤ ε₀` the number `N*(ε)` is reached and
`c ε^{-(4K-2)} ≤ N*(ε) ≤ C ε^{-(4K-2)} log²(1/ε)`.  The upper bound already holds for the least number of
records among designs with one common rate; the lower bound holds with rates set unit by unit. -/
theorem unit_rate {K U T : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hT : 2 * K + 1 ≤ T) {a κ σ W R m Ab : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hm : 0 < m)
    (hst : a + κ * W / (1 - R) ≤ 1 - m) (hA : 0 < Ab) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      Reaches K U T a κ σ W R Ab ε False (Nstar K U T a κ σ W R Ab ε False) ∧
      Reaches K U T a κ σ W R Ab ε True (Nstar K U T a κ σ W R Ab ε True) ∧
      c * (1 / ε ^ (4 * K - 2)) ≤ Nstar K U T a κ σ W R Ab ε False ∧
      Nstar K U T a κ σ W R Ab ε False ≤ Nstar K U T a κ σ W R Ab ε True ∧
      (Nstar K U T a κ σ W R Ab ε True : ℝ) ≤
        C * (1 / ε ^ (4 * K - 2)) * Real.log (1 / ε) ^ 2 := by
  obtain ⟨C, ε₁, hC, hε₁, hup⟩ := rate_numbers hK hU hκ (by positivity : 0 < 2 * σ) hW hA
  obtain ⟨c, ε₂, hc, hε₂, hlo⟩ := lower_rate (Ab := Ab) hK hU (by omega : 1 ≤ T) ha hκ hσ hW hR0 hR1
    hm hst hA.le
  refine ⟨c, C, min ε₁ ε₂, hc, hC, lt_min hε₁ hε₂, fun ε hε hε0 => ?_⟩
  obtain ⟨nv, J, n₀, e, δ, hcount, hnv, he, hJ, hn₀, hδ, hδ1, hle, hval⟩ :=
    hup ε hε (hε0.trans (min_le_left _ _))
  have hreach := design_reaches (T := T) (a := a) hK hU hT hκ hσ hR1.le hW.le hA he hnv hJ hn₀ hδ hδ1 hle
  rw [hval] at hreach
  have hmono : ∀ N, Reaches K U T a κ σ W R Ab ε True N → Reaches K U T a κ σ W R Ab ε False N :=
    fun N ⟨Sd, i1, ρ, i2, D, Ph, _, h2, h3⟩ => ⟨Sd, i1, ρ, i2, D, Ph, fun h => h.elim, h2, h3⟩
  have r1 : Reaches K U T a κ σ W R Ab ε True (Nstar K U T a κ σ W R Ab ε True) :=
    Nat.sInf_mem (s := {N | Reaches K U T a κ σ W R Ab ε True N}) ⟨_, hreach⟩
  have r0 : Reaches K U T a κ σ W R Ab ε False (Nstar K U T a κ σ W R Ab ε False) :=
    Nat.sInf_mem (s := {N | Reaches K U T a κ σ W R Ab ε False N}) ⟨_, hmono _ hreach⟩
  refine ⟨r0, r1, ?_, Nat.sInf_le (hmono _ r1), ?_⟩
  · obtain ⟨Sd, i1, ρ, i2, D, Ph, -, h2, h3⟩ := r0
    exact hlo ε hε (hε0.trans (min_le_right _ _)) _ Sd ρ D Ph h2 (fun P hP => (h3 P hP).1)
      fun P hP => (h3 P hP).2
  · exact (Nat.cast_le.2 (Nat.sInf_le hreach)).trans hcount

end Minimax

end V77Unit

#print axioms V77Unit.unit_rate
#print axioms V77Unit.design_reaches
#print axioms V77Unit.news_tail
