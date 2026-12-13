import PublicationRevision95a4

/-!
# Paper 1, Revision 95a11: Supplement Theorem S4.4 (passive cost)

The passive price is the stationary output of i.i.d. `N(0, σ)` news through the closed loop (`PassiveEconomy`; `σ` is
the variance, and an innovation `ξ` that enters through the impact `κ` is the case of news `κ ξ`). Every bound below is
free of `σ`, of the separation and of the number of observations.

* `gap_pair`: two economies whose kernels first differ at one lag, by `± g e`, and differ by at most `E e` in total,
  with `e` the size of the leading moment gap.
* `supp_S4_4_i`, `supp_S4_4_ii`, `supp_S4_4_iii`: the three pairs. In part (i) the weights are activities `q_i`, as
  printed; in part (ii) "weights" is read both ways, as merged weights `w_i = q_i η_i` and as activities.
* `supp_S4_4_ii_factor`: the factor `(4p₋p₊)²` cannot be dropped.
* `supp_S4_4_exponents`: Stein's lemma, Chernoff's theorem and the bracket for a fixed pair.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision39 Paper1Revision40 Paper1Revision41 Paper1Revision45
  Paper1Revision47 Paper1Revision82 Paper1Revision84 Paper1Revision85 Paper1Revision86 CurrentMM

section General

variable {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'} {w r : ι → ℝ} {w' r' : ι' → ℝ} {a κ b b' m : ℝ}

/-- The conclusions about one pair of economies: the divergence rate per observation lies between `c e²` (for `e ≤ δ`)
and `C e²`, every record of `n` observations has divergence at most `C n e²`, and a test with both errors at most `1/4`
has `n ≥ c e⁻²`. -/
def PassiveBounds (s : Finset ι) (w r : ι → ℝ) (s' : Finset ι') (w' r' : ι' → ℝ) (a κ c C δ e : ℝ) : Prop :=
  ∀ (σ : ℝ≥0), 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ) (o o' : ℤ),
    PassiveEconomy P s w r a κ σ x → PassiveEconomy P' s' w' r' a κ σ x' →
    (∃ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal/(n:ℝ)) atTop
      (𝓝 I) ∧ I ≤ C*e^2 ∧ (e ≤ δ → c*e^2 ≤ I)) ∧
    (∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤ ENNReal.ofReal (C*n*e^2)) ∧
    ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → P.real {ω | errorRecord x n o ω ∈ A} ≤ 1/4 →
      P'.real {ω | errorRecord x' n o' ω ∉ A} ≤ 1/4 → c*(e^2)⁻¹ ≤ n

/-- The constants for a leading gap `g e` and a total gap `E e`. -/
noncomputable def upC (κ m E : ℝ) : ℝ := 512/m^10*(κ*E)^2
noncomputable def lowC (κ m E g : ℝ) : ℝ := min (m^2/64*(κ*g)^2) (1/2/upC κ m E)
noncomputable def thrC (κ m E g : ℝ) : ℝ := m^2*g/(2*κ*E^2)

theorem constants_pos {κ m E g : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hE : 0 < E) (hg : 0 < g) :
    0 < upC κ m E ∧ 0 < lowC κ m E g ∧ 0 < thrC κ m E g := by
  have h1 : 0 < upC κ m E := by unfold upC; positivity
  refine ⟨h1, ?_, ?_⟩
  · unfold lowC; positivity
  · unfold thrC; positivity

theorem gap_pair (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hb : b < 1) (hb' : b' < 1) (hc : InClass s w r a κ b m)
    (hc' : InClass s' w' r' a κ b' m) (J : ℕ) (hz : ∀ j < J, kernelTap s w r j = kernelTap s' w' r' j) {E g e : ℝ}
    (hE : 0 < E) (hg : 0 < g) (he : 0 < e)
    (hL : ∀ N, ∑ j ∈ Finset.range N, |kernelTap s w r j-kernelTap s' w' r' j| ≤ E*e)
    (hlead : |kernelTap s w r J-kernelTap s' w' r' J| = g*e) :
    PassiveBounds.{u, v} s w r s' w' r' a κ (lowC κ m E g) (upC κ m E) (thrC κ m E g) e := by
  intro σ hσ Ω Ω' _ _ P P' _ _ x x' o o' hx hx'
  obtain ⟨g1, g2, g3, g4⟩ := pair_rate ha hκ hm hb hb' hc hc' (σ := σ) (by exact_mod_cast hσ) J hz _ hL
  have e1 (n : ℕ) := economy_law hx hσ ha hκ.le hm hb hc n o
  have e2 (n : ℕ) := economy_law hx' hσ ha hκ.le hm hb' hc' n o'
  have hU := (constants_pos hκ hm hE hg).1
  simp_rw [← e1, ← e2] at g1
  refine ⟨⟨_, g1, g2.trans (le_of_eq (by rw [upC]; ring)), fun hs => ?_⟩, fun n => ?_, fun n A hA hP hP' => ?_⟩
  · rw [hlead] at g3
    have h1 : (κ*(kernelTap s w r J-kernelTap s' w' r' J))^2 = (κ*(g*e))^2 := by
      rw [mul_pow, ← sq_abs (kernelTap s w r J-kernelTap s' w' r' J), hlead, ← mul_pow]
    rw [h1] at g3
    refine le_trans ?_ (g3 ?_)
    · calc lowC κ m E g*e^2 ≤ m^2/64*(κ*g)^2*e^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ = _ := by ring
    · rw [thrC, le_div_iff₀ (by positivity)] at hs
      calc (κ*(E*e))^2 = κ/2*e*(e*(2*κ*E^2)) := by ring
        _ ≤ κ/2*e*(m^2*g) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
  · rw [e1, e2]
    exact (g4 n).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [upC]; ring)))
  · have h3 := pair_test ha hκ hm hb hb' hc hc' hσ _ hL P P' hx hx' o o' n (1/4) (1/4) (by norm_num) A hA hP hP'
    have h4 : 1/2 ≤ upC κ m E*e^2*n := by
      refine le_trans (by norm_num) (h3.trans (le_of_eq (by rw [upC]; ring)))
    calc lowC κ m E g*(e^2)⁻¹ ≤ 1/2/upC κ m E*(e^2)⁻¹ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ n := by
          rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]; linarith

/-- Merged weights of groups with activities `q_i` and adaptation rates `η_i = 1 - r_i`. -/
theorem activity_tap {K : ℕ} (q r : Fin K → ℝ) (j : ℕ) :
    kernelTap Finset.univ (fun i => q i*(1-r i)) r j = ∑ i, q i*r i^j-∑ i, q i*r i^(j+1) := by
  unfold kernelTap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The budget of groups with activities `q_i` is `a + κ ∑ q_i`. -/
theorem activity_class {K : ℕ} {q r : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, r i ∈ Icc 0 b) (hb : b < 1)
    (hS : a+κ*∑ i, q i ≤ 1-m) : InClass Finset.univ (fun i => q i*(1-r i)) r a κ b m := by
  have h1 (i : Fin K) : 0 < 1-r i := by linarith [(hr i).2]
  refine ⟨fun i _ => mul_nonneg (hq i) (h1 i).le, fun i _ => hr i, ?_⟩
  simpa only [mul_div_cancel_right₀ _ (h1 _).ne'] using hS

/-- Differences of consecutive values at most double a total gap. -/
theorem diff_gap {D : ℕ → ℝ} {E : ℝ} (h : ∀ N, ∑ j ∈ Finset.range N, |D j| ≤ E) (N : ℕ) :
    ∑ j ∈ Finset.range N, |D j-D (j+1)| ≤ 2*E := by
  have h1 : ∑ j ∈ Finset.range N, |D (j+1)| ≤ E := by
    refine le_trans ?_ (h (N+1))
    rw [Finset.sum_range_succ']; linarith [abs_nonneg (D 0)]
  calc _ ≤ ∑ j ∈ Finset.range N, (|D j|+|D (j+1)|) := Finset.sum_le_sum fun j _ => abs_sub _ _
    _ ≤ 2*E := by rw [Finset.sum_add_distrib]; linarith [h N]

end General

section PartOne

/-- **Supplement Theorem S4.4(i).** One group of activity `q` at rate `η̄` against two groups of activity `q/2` at `η̄ ±
δ`: `I = Θ(δ⁴)`, with constants that depend on `(a, κ, q)`, the margin `m` and the smallest rate. -/
theorem supp_S4_4_i (a κ q m ηmin : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hq : 0 < q) (hm : 0 < m) (hη : 0 < ηmin)
    (hS : a+κ*q ≤ 1-m) :
    ∃ c > 0, ∃ C > 0, ∃ δ₀ > 0, ∀ ηbar δ : ℝ, 0 < δ → ηmin ≤ ηbar-δ → ηbar+δ ≤ 1 →
      let q₁ : Fin 2 → ℝ := fun _ => q/2
      let η₁ : Fin 2 → ℝ := ![ηbar-δ, ηbar+δ]
      let q₀ : Fin 1 → ℝ := fun _ => q
      let η₀ : Fin 1 → ℝ := fun _ => ηbar
      (∀ j < 2, ∑ i, q₁ i*η₁ i^j = ∑ i, q₀ i*η₀ i^j) ∧ ∑ i, q₁ i*η₁ i^2-∑ i, q₀ i*η₀ i^2 = q*δ^2 ∧
      PassiveBounds.{u, v} Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) Finset.univ (fun i => q₀ i*η₀ i)
        (fun i => 1-η₀ i) a κ c C δ₀ (δ^2) := by
  obtain ⟨h1, h2, h3⟩ := constants_pos (κ := κ) (m := m) (E := 4*q/ηmin^3) (g := q) hκ hm (by positivity) hq
  refine ⟨_, h2, _, h1, _, h3, fun ηbar δ hδ hlo hhi => ?_⟩
  intro q₁ η₁ q₀ η₀
  have hη₁ : ∀ i, ηmin ≤ η₁ i ∧ η₁ i ≤ 1 := fun i => by fin_cases i <;> simp [η₁] <;> constructor <;> linarith
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · interval_cases j <;> simp only [q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
      ring
  · simp only [q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set r := 1-ηbar with hr
  let D : ℕ → ℝ := fun j => ∑ i : Fin 2, q₁ i*(1-η₁ i)^j-∑ i : Fin 1, q₀ i*(1-η₀ i)^j
  have hDsum (N : ℕ) : ∑ j ∈ Finset.range N, |D j| ≤ 2*q*δ^2/ηmin^3 := by
    have h := p1_matched_kernel_gap_l1 (fun _ : Fin 2 => q/2) ![1, -1] (fun _ : Fin 1 => q) (fun _ => 0) r δ q 2 hδ.le
      (by rw [abs_of_nonneg (by linarith)]; linarith) (fun _ => by positivity) (fun _ => hq.le)
          (by rw [Fin.sum_univ_two]; linarith) (by simp)
      (fun i => by fin_cases i <;> simp) (fun _ => by simp) (fun j hj => by
        rw [Fin.sum_univ_two, Fin.sum_univ_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        interval_cases j <;> ring) N
    rw [abs_of_nonneg (by linarith : 0 ≤ r)] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.trans ?_)
    · simp only [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2
      · congr 2 <;> rw [hr] <;> ring_nf
      · rw [hr]; ring_nf
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hη.le (by linarith) _)
  have hk (j : ℕ) : kernelTap Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) j-
      kernelTap Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) j = D j-D (j+1) := by
    have e1 := activity_tap q₁ (fun i => 1-η₁ i) j
    have e2 := activity_tap q₀ (fun i => 1-η₀ i) j
    simp only [sub_sub_cancel] at e1 e2
    rw [e1, e2]; simp only [D]; ring
  have hD0 : D 0 = 0 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]
  have hD1 : D 1 = 0 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]; ring
  have hD2 : D 2 = q*δ^2 := by simp [D, q₁, η₁, q₀, η₀, Fin.sum_univ_two]; ring
  have hcl₁ : InClass Finset.univ (fun i => q₁ i*η₁ i) (fun i => 1-η₁ i) a κ (1-ηmin) m := by
    have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := q₁) (r := fun i => 1-η₁ i)
      (fun _ => by simp only [q₁]; positivity) (fun i => ⟨by linarith [(hη₁ i).2], by linarith [(hη₁ i).1]⟩)
          (by linarith)
      (by rw [show ∑ i, q₁ i = q by simp only [q₁, Fin.sum_univ_two]; ring]; exact hS)
    simpa only [sub_sub_cancel] using this
  have hcl₀ : InClass Finset.univ (fun i => q₀ i*η₀ i) (fun i => 1-η₀ i) a κ (1-ηmin) m := by
    have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := q₀) (r := fun i => 1-η₀ i)
      (fun _ => hq.le) (fun i => ⟨by simp only [η₀]; linarith, by simp only [η₀]; linarith⟩) (by linarith)
      (by simpa [q₀] using hS)
    simpa only [sub_sub_cancel] using this
  refine gap_pair ha hκ hm (by linarith) (by linarith) hcl₁ hcl₀ 1 (fun j hj => ?_) (by positivity) hq (by positivity)
    (fun N => ?_) ?_
  · obtain rfl : j = 0 := by omega
    exact sub_eq_zero.mp (by rw [hk, hD0, hD1, sub_zero])
  · simp only [hk]
    refine (diff_gap hDsum N).trans (le_of_eq ?_); ring
  · rw [hk, hD1, hD2, zero_sub, abs_neg, abs_of_pos (by positivity)]

end PartOne

section PartTwo

theorem choose_three_ge (n : ℕ) (hn : 3 ≤ n) : n ≤ n.choose 3+2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : (n+1).choose 3 = n.choose 2+n.choose 3 := Nat.choose_succ_succ' n 2
    have h2 : 1 ≤ n.choose 2 := Nat.choose_pos (by omega)
    omega

/-- A geometric bound on the gap of the pair of part (ii), uniform in `τ`: all binomial terms have one sign and the term
of order `k` is at most `2 binom(k,3)` times the leading one. -/
theorem tau_gap_bound (q pm pp r Δ : ℝ) (hq : 0 ≤ q) (hpm : 0 ≤ pm) (hle : pm ≤ pp) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (j : ℕ) :
    |(q*pp*(r+pm*Δ)^j+q*pm*(r-pp*Δ)^j)-(q*pm*(r+pp*Δ)^j+q*pp*(r-pm*Δ)^j)| ≤
      if 3 ≤ j then 2*(2*q*pm*pp*(pp-pm))*Δ^3*pp*((j.choose 3:ℝ)*(r+pp*Δ)^(j-3)) else 0 := by
  have hpp : 0 ≤ pp := hpm.trans hle
  have hgap (k : ℕ) : |pm*(pp^k-(-pp)^k)-pp*(pm^k-(-pm)^k)| ≤
      if 3 ≤ k then 4*pm*pp*(pp-pm)*pp*((k.choose 3:ℝ)*pp^(k-3)) else 0 := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_pow, hk.neg_pow, sub_self, sub_self, mul_zero, mul_zero, sub_self, abs_zero]
      split_ifs <;> [exact mul_nonneg (by have := sub_nonneg.mpr hle; positivity) (by positivity); exact le_rfl]
    · rw [hk.neg_pow, hk.neg_pow]
      obtain ⟨l, rfl⟩ := hk
      rcases l with _ | l
      · norm_num; ring
      rw [ite_eq_left (by omega), show 2*(l+1)+1 = (2*l+1)+2 by ring, show (2*l+1)+2-3 = 2*l by omega]
      have e : pm*(pp^(2*l+1+2)- -pp^(2*l+1+2))-pp*(pm^(2*l+1+2)- -pm^(2*l+1+2)) =
          2*pm*pp*(pp^(2*l+2)-pm^(2*l+2)) := by ring
      rw [e, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hpm hle _)))]
      have h1 : pp^(2*l+2)-pm^(2*l+2) ≤ (pp-pm)*((2*l+2 : ℕ):ℝ)*pp^(2*l+1) := by
        have h2 := abs_pow_sub_pow_le pp pm (2*l+2)
        rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hpm hle _)), abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg hpp, abs_of_nonneg hpm, max_eq_left hle] at h2
        simpa using h2
      have h3 : ((2*l+2 : ℕ):ℝ) ≤ 2*((2*l+1+2).choose 3:ℝ) := by
        have h4 : 2*l+2 ≤ 2*(2*l+1+2).choose 3 := by have := choose_three_ge (2*l+1+2) (by omega); omega
        exact_mod_cast h4
      calc 2*pm*pp*(pp^(2*l+2)-pm^(2*l+2)) ≤ 2*pm*pp*((pp-pm)*(2*((2*l+1+2).choose 3:ℝ))*pp^(2*l+1)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hle)) (by positivity)
        _ = _ := by ring
  have hexp (x : ℝ) (j : ℕ) : (r+x*Δ)^j = ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*r^(j-k)*Δ^k*x^k := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have e1 : (q*pp*(r+pm*Δ)^j+q*pm*(r-pp*Δ)^j)-(q*pm*(r+pp*Δ)^j+q*pp*(r-pm*Δ)^j) =
      -(q*∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*r^(j-k)*Δ^k*(pm*(pp^k-(-pp)^k)-pp*(pm^k-(-pm)^k))) := by
    rw [show r-pp*Δ = r+(-pp)*Δ by ring, show r-pm*Δ = r+(-pm)*Δ by ring, hexp, hexp, hexp, hexp]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, abs_neg, abs_mul, abs_of_nonneg hq]
  have hterm (k : ℕ) : |(j.choose k:ℝ)*r^(j-k)*Δ^k*(pm*(pp^k-(-pp)^k)-pp*(pm^k-(-pm)^k))| ≤
      (j.choose k:ℝ)*r^(j-k)*Δ^k*(if 3 ≤ k then 4*pm*pp*(pp-pm)*pp*((k.choose 3:ℝ)*pp^(k-3)) else 0) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.choose k:ℝ)*r^(j-k)*Δ^k)]
    exact mul_le_mul_of_nonneg_left (hgap k) (by positivity)
  split_ifs with hj
  · obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
    have hmain : ∑ k ∈ Finset.range (n+3+1), |((n+3).choose k:ℝ)*r^(n+3-k)*Δ^k*(pm*(pp^k-(-pp)^k)-pp*(pm^k-(-pm)^k))| ≤
        4*pm*pp*(pp-pm)*Δ^3*pp*(((n+3).choose 3:ℝ)*(r+pp*Δ)^n) := by
      refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
      rw [show n+3+1 = 3+(n+1) by ring, Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => by
        rw [ite_eq_right (by rw [Finset.mem_range] at hk; omega), mul_zero]), zero_add, hexp, Finset.mul_sum,
            Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega), show n+3-(3+k) = n-k by omega, show 3+k-3 = k by omega]
      have hc : ((n+3).choose (3+k):ℝ)*((3+k).choose 3:ℝ) = ((n+3).choose 3:ℝ)*(n.choose k:ℝ) := by
        have := Nat.choose_mul (n := n+3) (k := 3+k) (s := 3) (by omega)
        rw [show n+3-3 = n by omega, show 3+k-3 = k by omega] at this
        exact_mod_cast this
      calc ((n+3).choose (3+k):ℝ)*r^(n-k)*Δ^(3+k)*(4*pm*pp*(pp-pm)*pp*(((3+k).choose 3:ℝ)*pp^k)) =
          ((n+3).choose (3+k):ℝ)*((3+k).choose 3:ℝ)*(r^(n-k)*Δ^(3+k)*(4*pm*pp*(pp-pm)*pp*pp^k)) := by ring
        _ = _ := by rw [hc]; ring
    rw [show n+3-3 = n by omega]
    calc q*|∑ k ∈ Finset.range (n+3+1), _| ≤ q*(4*pm*pp*(pp-pm)*Δ^3*pp*(((n+3).choose 3:ℝ)*(r+pp*Δ)^n)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hmain) hq
      _ = _ := by ring
  · have : ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*r^(j-k)*Δ^k*(pm*(pp^k-(-pp)^k)-pp*(pm^k-(-pm)^k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have h1 := hterm k
      rw [ite_eq_right (by rw [Finset.mem_range] at hk; omega), mul_zero] at h1
      exact abs_nonpos_iff.mp h1
    rw [this, abs_zero, mul_zero]

/-- The two economies of part (ii): shares `p_∓ = 1/2 ∓ τ/q`. -/
noncomputable def shareM (q τ : ℝ) : ℝ := 1/2-τ/q
noncomputable def shareP (q τ : ℝ) : ℝ := 1/2+τ/q

theorem shares {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hτq : τ < q/2) :
    0 < shareM q τ ∧ shareM q τ ≤ shareP q τ ∧ shareP q τ ≤ 1 ∧ shareM q τ+shareP q τ = 1 ∧
      2*q*shareM q τ*shareP q τ*(shareP q τ-shareM q τ) = 4*τ*shareM q τ*shareP q τ ∧
      0 < 4*shareM q τ*shareP q τ ∧ 4*shareM q τ*shareP q τ ≤ 1 := by
  have h1 : τ/q < 1/2 := by rw [div_lt_iff₀ hq]; linarith
  have h2 : 0 < τ/q := div_pos hτ hq
  have h3 : q*(τ/q) = τ := by field_simp
  unfold shareM shareP
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_, by nlinarith, by nlinarith⟩
  linear_combination 4*(1/2-τ/q)*(1/2+τ/q)*h3

/-- **Supplement Theorem S4.4(ii).** `θ₀` places weights `(q p₋, q p₊)` at rates `(η̄ - p₊Δ, η̄ + p₋Δ)` and `θ₁` weights
`(q p₊, q p₋)` at `(η̄ - p₋Δ, η̄ + p₊Δ)`. The weighted moments of the rates agree through order two and differ by
`4τ p₋p₊ Δ³` at order three, and the bounds hold with the leading gap `e = τ (4p₋p₊) Δ³`, with constants that do not
depend on `τ ∈ (0, q/2)` or `Δ`. The statement is proved for both readings of "weights": as merged weights `w_i` (first
clause; the budget condition is the one of those economies) and as activities `q_i`, `w_i = q_i η_i` (second clause). -/
theorem supp_S4_4_ii (a κ q m ηmin : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hq : 0 < q) (hm : 0 < m) (hη : 0 < ηmin) :
    ∃ c > 0, ∃ C > 0, ∃ δ₀ > 0, ∀ τ ηbar Δ : ℝ, 0 < τ → τ < q/2 → 0 < Δ → ηmin ≤ ηbar-shareP q τ*Δ →
      ηbar+shareP q τ*Δ ≤ 1 →
      let w₀ : Fin 2 → ℝ := ![q*shareM q τ, q*shareP q τ]
      let η₀ : Fin 2 → ℝ := ![ηbar-shareP q τ*Δ, ηbar+shareM q τ*Δ]
      let w₁ : Fin 2 → ℝ := ![q*shareP q τ, q*shareM q τ]
      let η₁ : Fin 2 → ℝ := ![ηbar-shareM q τ*Δ, ηbar+shareP q τ*Δ]
      let e := τ*(4*shareM q τ*shareP q τ)*Δ^3
      (η₀ 1-η₀ 0 = Δ ∧ η₁ 1-η₁ 0 = Δ) ∧ (∀ j ≤ 2, ∑ i, w₁ i*η₁ i^j = ∑ i, w₀ i*η₀ i^j) ∧
      ∑ i, w₁ i*η₁ i^3-∑ i, w₀ i*η₀ i^3 = 4*τ*shareM q τ*shareP q τ*Δ^3 ∧
      (a+κ*∑ i, w₁ i/η₁ i ≤ 1-m → a+κ*∑ i, w₀ i/η₀ i ≤ 1-m →
        PassiveBounds.{u, v} Finset.univ w₁ (fun i => 1-η₁ i) Finset.univ w₀ (fun i => 1-η₀ i) a κ c C δ₀ e) ∧
      (a+κ*q ≤ 1-m → PassiveBounds.{u, v} Finset.univ (fun i => w₁ i*η₁ i) (fun i => 1-η₁ i) Finset.univ
        (fun i => w₀ i*η₀ i) (fun i => 1-η₀ i) a κ c C δ₀ e) := by
  obtain ⟨h1, h2, h3⟩ := constants_pos (κ := κ) (m := m) (E := 4/ηmin^4) (g := 1) hκ hm (by positivity) one_pos
  refine ⟨_, h2, _, h1, _, h3, fun τ ηbar Δ hτ hτq hΔ hlo hhi => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := shares hq hτ hτq
  set pm := shareM q τ
  set pp := shareP q τ
  have hpp : 0 < pp := p1.trans_le p2
  intro w₀ η₀ w₁ η₁ e
  have he : 0 < e := by positivity
  set r := 1-ηbar with hr
  have hr0 : 0 ≤ r := by have : 0 < pp*Δ := by positivity
                         linarith
  have hmΔ : pm*Δ ≤ pp*Δ := mul_le_mul_of_nonneg_right p2 hΔ.le
  have hpmΔ : 0 < pm*Δ := by positivity
  have hη₀ : ∀ i, ηmin ≤ η₀ i ∧ η₀ i ≤ 1 := fun i => by fin_cases i <;> simp [η₀] <;> constructor <;> linarith
  have hη₁ : ∀ i, ηmin ≤ η₁ i ∧ η₁ i ≤ 1 := fun i => by fin_cases i <;> simp [η₁] <;> constructor <;> linarith
  have hw₀ : ∀ i, 0 ≤ w₀ i := fun i => by fin_cases i <;> simp [w₀] <;> positivity
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i => by fin_cases i <;> simp [w₁] <;> positivity
  let D : ℕ → ℝ := fun j => ∑ i : Fin 2, w₁ i*(1-η₁ i)^j-∑ i : Fin 2, w₀ i*(1-η₀ i)^j
  have hDe (j : ℕ) : D j = (q*pp*(r+pm*Δ)^j+q*pm*(r-pp*Δ)^j)-(q*pm*(r+pp*Δ)^j+q*pp*(r-pm*Δ)^j) := by
    simp only [D, w₁, η₁, w₀, η₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hr]; ring_nf
  have hDb (j : ℕ) : |D j| ≤ if 3 ≤ j then 2*(2*q*pm*pp*(pp-pm))*Δ^3*pp*((j.choose 3:ℝ)*(r+pp*Δ)^(j-3)) else 0 := by
    rw [hDe]; exact tau_gap_bound q pm pp r Δ hq.le p1.le p2 hr0 hΔ.le j
  have hR0 : 0 < r+pp*Δ := by have : 0 < pp*Δ := by positivity
                              linarith
  have hR1 : r+pp*Δ ≤ 1-ηmin := by linarith
  have hDsum (N : ℕ) : ∑ j ∈ Finset.range N, |D j| ≤ 2/ηmin^4*e := by
    have hg := p1_choose_geom_sum_le (r+pp*Δ) hR0.le (by linarith) 3 N
    calc ∑ j ∈ Finset.range N, |D j| ≤
        ∑ j ∈ Finset.range N, 2*e*pp/(r+pp*Δ)^3*((j.choose 3:ℝ)*(r+pp*Δ)^j) := by
          refine Finset.sum_le_sum fun j _ => (hDb j).trans ?_
          split_ifs with hj
          · obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
            rw [p5, show n+3-3 = n by omega, pow_add (r+pp*Δ) n 3]
            apply le_of_eq; simp only [e]; field_simp
          · positivity
      _ ≤ 2*e*pp/(r+pp*Δ)^3*((r+pp*Δ)^3/(1-(r+pp*Δ))^(3+1)) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2*e*pp/(1-(r+pp*Δ))^4 := by field_simp
      _ ≤ 2*e*1/ηmin^4 := by
          have h5 : ηmin ≤ 1-(r+pp*Δ) := by linarith
          gcongr
      _ = _ := by ring
  have hDz (j : ℕ) (hj : j < 3) : D j = 0 := by
    have := hDb j; rw [ite_eq_right (by omega)] at this; exact abs_nonpos_iff.mp this
  have hD3 : D 3 = -e := by
    have e1 : D 3 = -(2*q*pm*pp*(pp-pm)*(pm+pp))*Δ^3 := by rw [hDe]; ring
    rw [e1, p4, mul_one, p5]; simp only [e]; ring
  have hq2 : q*pp+q*pm = q := by rw [← mul_add, add_comm, p4, mul_one]
  refine ⟨⟨?_, ?_⟩, fun j hj => ?_, ?_, fun hS₁ hS₀ => ?_, fun hS => ?_⟩
  · simp only [η₀, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination Δ*p4
  · simp only [η₁, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination Δ*p4
  · interval_cases j <;>
      simp only [w₁, η₁, w₀, η₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · have e1 : ∑ i, w₁ i*η₁ i^3-∑ i, w₀ i*η₀ i^3 = 2*q*pm*pp*(pp-pm)*(pm+pp)*Δ^3 := by
      simp only [w₁, η₁, w₀, η₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [e1, p4, mul_one, p5]
  · have hcl {w η : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hη' : ∀ i, ηmin ≤ η i ∧ η i ≤ 1) (hS : a+κ*∑ i, w i/η i ≤ 1-m) :
        InClass Finset.univ w (fun i => 1-η i) a κ (1-ηmin) m :=
      ⟨fun i _ => hw i, fun i _ => ⟨by linarith [(hη' i).2], by linarith [(hη' i).1]⟩, by simpa only [sub_sub_cancel]
          using hS⟩
    refine gap_pair ha hκ hm (by linarith) (by linarith) (hcl hw₁ hη₁ hS₁) (hcl hw₀ hη₀ hS₀) 3
      (fun j hj => sub_eq_zero.mp (hDz j hj)) (by positivity) one_pos he (fun N => ?_) ?_
    · refine (hDsum N).trans (mul_le_mul_of_nonneg_right ?_ he.le)
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · change |D 3| = _; rw [hD3, abs_neg, abs_of_pos he, one_mul]
  · have hsum₁ : ∑ i, w₁ i = q := by simpa [w₁, Fin.sum_univ_two] using hq2
    have hsum₀ : ∑ i, w₀ i = q := by simpa [w₀, Fin.sum_univ_two, add_comm] using hq2
    have hcl {w η : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hη' : ∀ i, ηmin ≤ η i ∧ η i ≤ 1) (hs : ∑ i, w i = q) :
        InClass Finset.univ (fun i => w i*η i) (fun i => 1-η i) a κ (1-ηmin) m := by
      have := activity_class (a := a) (κ := κ) (m := m) (b := 1-ηmin) (q := w) (r := fun i => 1-η i) hw
        (fun i => ⟨by linarith [(hη' i).2], by linarith [(hη' i).1]⟩) (by linarith) (by rw [hs]; exact hS)
      simpa only [sub_sub_cancel] using this
    have hk (j : ℕ) : kernelTap Finset.univ (fun i => w₁ i*η₁ i) (fun i => 1-η₁ i) j-
        kernelTap Finset.univ (fun i => w₀ i*η₀ i) (fun i => 1-η₀ i) j = D j-D (j+1) := by
      have e1 := activity_tap w₁ (fun i => 1-η₁ i) j
      have e2 := activity_tap w₀ (fun i => 1-η₀ i) j
      simp only [sub_sub_cancel] at e1 e2
      rw [e1, e2]; simp only [D]; ring
    refine gap_pair ha hκ hm (by linarith) (by linarith) (hcl hw₁ hη₁ hsum₁) (hcl hw₀ hη₀ hsum₀) 2
      (fun j hj => sub_eq_zero.mp (by rw [hk, hDz j (by omega), hDz (j+1) (by omega), sub_zero])) (by positivity)
          one_pos
      he (fun N => ?_) ?_
    · simp only [hk]
      exact (diff_gap hDsum N).trans (le_of_eq (by ring))
    · rw [hk, hDz 2 (by norm_num), hD3, zero_sub, neg_neg, abs_of_pos he, one_mul]

/-- The size of the leading gap of part (ii): at most `τ Δ³`, and at least `(3/4) τ Δ³` for `τ ≤ q/4`. With
`supp_S4_4_ii` this is `I = Θ(τ² Δ⁶)` uniformly for `τ ≤ q/4`, and the test bound `T ≥ c τ⁻² Δ⁻⁶` for every `τ ∈ (0,
q/2)`. -/
theorem supp_S4_4_ii_uniform {q τ Δ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hτq : τ < q/2) (hΔ : 0 < Δ) :
    (τ*(4*shareM q τ*shareP q τ)*Δ^3)^2 ≤ τ^2*Δ^6 ∧ (τ^2*Δ^6)⁻¹ ≤ ((τ*(4*shareM q τ*shareP q τ)*Δ^3)^2)⁻¹ ∧
    (τ*(4*shareM q τ*shareP q τ)*Δ^3)^2 = τ^2*(1-4*τ^2/q^2)^2*Δ^6 ∧
    (τ ≤ q/4 → 9/16*(τ^2*Δ^6) ≤ (τ*(4*shareM q τ*shareP q τ)*Δ^3)^2) := by
  obtain ⟨-, -, -, -, -, p6, p7⟩ := shares hq hτ hτq
  have e : (τ*(4*shareM q τ*shareP q τ)*Δ^3)^2 = τ^2*Δ^6*(4*shareM q τ*shareP q τ)^2 := by ring
  have h1 : (τ*(4*shareM q τ*shareP q τ)*Δ^3)^2 ≤ τ^2*Δ^6 := by
    rw [e]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ p6.le p7)
  refine ⟨h1, inv_anti₀ (by positivity) h1, ?_, fun h => ?_⟩
  · rw [e]; unfold shareM shareP; field_simp; ring
  · have h2 : 3/4 ≤ 4*shareM q τ*shareP q τ := by
      have h3 : τ/q ≤ 1/4 := by rw [div_le_iff₀ hq]; linarith
      have h4 : 0 < τ/q := div_pos hτ hq
      unfold shareM shareP; nlinarith
    rw [e]
    have h5 : (3/4:ℝ)^2 ≤ (4*shareM q τ*shareP q τ)^2 := pow_le_pow_left₀ (by norm_num) h2 2
    nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ τ^2*Δ^6 by positivity)]

/-- The threshold of part (ii) in terms of the spacing, free of `τ`: `Δ ≤ min(1, 2δ₀/q)` gives `e ≤ δ₀`. -/
theorem supp_S4_4_ii_threshold {q τ Δ δ₀ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hτq : τ < q/2) (hΔ : 0 < Δ)
    (h : Δ ≤ min 1 (2*δ₀/q)) : τ*(4*shareM q τ*shareP q τ)*Δ^3 ≤ δ₀ := by
  obtain ⟨-, -, -, -, -, p6, p7⟩ := shares hq hτ hτq
  obtain ⟨h1, h2⟩ := le_min_iff.mp h
  rw [le_div_iff₀ hq] at h2
  have h3 : Δ^3 ≤ Δ := pow_le_of_le_one hΔ.le h1 (by norm_num)
  calc τ*(4*shareM q τ*shareP q τ)*Δ^3 ≤ q/2*1*Δ := by gcongr
    _ ≤ δ₀ := by linarith

/-- **The factor `(4p₋p₊)²` cannot be dropped.** No constant `c > 0` gives `c τ² Δ⁶ ≤ C τ² (4p₋p₊)² Δ⁶` for all `τ <
q/2`, so no lower bound `I ≥ c τ² Δ⁶` is compatible with the upper bound of part (ii) as `τ → q/2`. -/
theorem supp_S4_4_ii_factor (q C Δ : ℝ) (hq : 0 < q) (hC : 0 < C) (hΔ : 0 < Δ) (c : ℝ) (hc : 0 < c) :
    ∃ τ, 0 < τ ∧ τ < q/2 ∧ C*(τ*(4*shareM q τ*shareP q τ)*Δ^3)^2 < c*(τ^2*Δ^6) := by
  set ε := min (1/4) (c/(8*C)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ c/(8*C) := min_le_right _ _
  have hτ0 : 0 < q*(1/2-ε) := mul_pos hq (by linarith)
  refine ⟨q*(1/2-ε), hτ0, by nlinarith, ?_⟩
  have e1 : 4*shareM q (q*(1/2-ε))*shareP q (q*(1/2-ε)) = 4*ε*(1-ε) := by
    unfold shareM shareP; rw [mul_div_cancel_left₀ _ hq.ne']; ring
  rw [e1]
  have h1 : C*(4*ε*(1-ε))^2 < c := by
    have h2 : (4*ε*(1-ε))^2 ≤ 4*ε := by
      have h3 : (1-ε)^2 ≤ 1 := by nlinarith
      have h4 : 16*ε^2*(1-ε)^2 ≤ 16*ε^2*1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    rw [le_div_iff₀ (by positivity)] at hε2
    nlinarith
  have h3 : 0 < (q*(1/2-ε))^2*Δ^6 := by positivity
  calc C*(q*(1/2-ε)*(4*ε*(1-ε))*Δ^3)^2 = C*(4*ε*(1-ε))^2*((q*(1/2-ε))^2*Δ^6) := by ring
    _ < _ := mul_lt_mul_of_pos_right h1 h3

end PartTwo

section PartThree

/-- **Supplement Theorem S4.4(iii)**: for every `K ≥ 2` the Gauss and Gauss-Radau economies of Theorem S4.1 have
`I = Θ(Δ^{4K-2})`, with the finite-record bound and the sample requirement; the leading gap is `e = Δ^{2K-1}`. -/
theorem supp_S4_4_iii {K : ℕ} (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc m : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → 0 < rc-Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      PassiveBounds.{u, v} Finset.univ (fun i => W*ωG i) (fun i => rc+Δ*sG i) Finset.univ (fun i => W*ωR i)
        (fun i => rc+Δ*sR i) a κ c C δ (Δ^(2*K-1)) ∧
      PassiveBounds.{v, u} Finset.univ (fun i => W*ωR i) (fun i => rc+Δ*sR i) Finset.univ (fun i => W*ωG i)
        (fun i => rc+Δ*sG i) a κ c C δ (Δ^(2*K-1)) := by
  have hK1 : 1 ≤ K := by omega
  have hg := momentGap_pos hK1
  have hκW : 0 < κ*W := mul_pos hκ hW
  have hmom := rules_match hK1 hG hR
  have hgap := (appendix_T2_1_gap hK1 hG hR).2
  obtain ⟨h1, h2, h3⟩ := constants_pos (κ := κ) (m := m) (E := 2*W/(κ*W)^(2*K-1+1)) (g := W*momentGap K) hκ hm
    (by positivity) (by positivity)
  refine ⟨_, h2, _, h1, _, h3, fun Δ hΔ hlo h1' hS => ?_⟩
  have h0 : Δ ≤ rc := by linarith
  have uG := hG.unit hK
  have uR := hR.unit hK
  have hcG := window_class (a := a) (m := m) hκ hW hΔ h0 h1' hS uG
  have hcR := window_class (a := a) (m := m) hκ hW hΔ h0 h1' hS uR
  have hL := window_gap' hκ (window_margin ha hm h1' hS) hW hΔ h0 h1' uG uR (2*K-1) hmom
  have hlead := window_lead (W := W) (rc := rc) (Δ := Δ) (2*K-1) hmom
  rw [hgap] at hlead
  have hpos : 0 < W*momentGap K*Δ^(2*K-1) := by positivity
  constructor
  · exact gap_pair ha hκ hm h1' h1' hcG hcR (2*K-1) (window_low (2*K-1) hmom) (by positivity) (by positivity)
      (pow_pos hΔ _) hL (by rw [hlead, abs_of_pos hpos])
  · exact gap_pair ha hκ hm h1' h1' hcR hcG (2*K-1) (fun j hj => (window_low (2*K-1) hmom j hj).symm) (by positivity)
      (by positivity) (pow_pos hΔ _) (fun N => by simpa only [abs_sub_comm] using hL N)
      (by rw [abs_sub_comm, hlead, abs_of_pos hpos])

end PartThree

section Exponents

/-- **Supplement Theorem S4.4, error exponents of a fixed pair**, for records of the two processes. `S < 1` bounds the
budget of both economies (the stability index), `B = ((1+S)/(1-S))²`, `I` is the divergence rate `lim n⁻¹ KL(P₁ⁿ ‖ P₀ⁿ)`
and `C` the Chernoff information of the two spectra. (1) Stein: at every fixed type-I level `α` the smallest type-II
error decays at exponential rate `I`, and the likelihood-ratio test with threshold `n(I - ε)` has type-I error tending
to zero and type-II error at most `e^{-n(I-ε)}`. (2) `I/(2B(B+1)²) ≤ C ≤ I`. (3) For all large `n` every test has an
error of at least `e^{-n(C+ε)}`, (4) both errors of the likelihood-ratio test are at most `e^{-n(C-ε)}`, and (5) `-n⁻¹
log e*_n → C`. -/
theorem supp_S4_4_exponents {ι ι' : Type*} {s : Finset ι} {s' : Finset ι'} {w r : ι → ℝ} {w' r' : ι' → ℝ} {a κ b b' : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (S : ℝ) (hS : S < 1) (hb : b < 1) (hb' : b' < 1) (hc : InClass s w r a κ b (1-S))
    (hc' : InClass s' w' r' a κ b' (1-S)) {σ : ℝ≥0} (hσ : 0 < σ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {x : ℤ → Ω → ℝ}
    {x' : ℤ → Ω' → ℝ} (hx : PassiveEconomy P s w r a κ σ x) (hx' : PassiveEconomy P' s' w' r' a κ σ x') (o o' : ℤ) :
    let Q₁ := fun n : ℕ => P.map (errorRecord x n o)
    let Q₀ := fun n : ℕ => P'.map (errorRecord x' n o')
    let llr := fun (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) =>
      llrStat (covarianceSection n (innovationCovariance (response s' w' r' a κ) σ))
        (covarianceSection n (innovationCovariance (response s w r a κ) σ)) y
    let B := ((1+S)/(1-S))^2
    let C := chernoffC (response s' w' r' a κ) (response s w r a κ) σ
    ∃ I, Tendsto (fun n : ℕ => (klDiv (Q₁ n) (Q₀ n)).toReal/(n:ℝ)) atTop (𝓝 I) ∧
      (∀ α, 0 < α → α < 1 → Tendsto (fun n : ℕ => -Real.log (steinOpt (Q₀ n) (Q₁ n) α)/n) atTop (𝓝 I)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ => (Q₁ n).real {y | llr n y < n*(I-ε)}) atTop (𝓝 0) ∧
        ∀ n : ℕ, (Q₀ n).real {y | n*(I-ε) ≤ llr n y} ≤ Real.exp (-(n*(I-ε)))) ∧
      I/(2*B*(B+1)^2) ≤ C ∧ C ≤ I ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        Real.exp (-(n*(C+ε))) ≤ max ((Q₀ n).real A) ((Q₁ n).real Aᶜ)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, (Q₀ n).real {y | 0 ≤ llr n y} ≤ Real.exp (-(n*(C-ε))) ∧
        (Q₁ n).real {y | llr n y < 0} ≤ Real.exp (-(n*(C-ε)))) ∧
      Tendsto (fun n : ℕ => -Real.log (minimaxError (Q₀ n) (Q₁ n))/n) atTop (𝓝 C) := by
  intro Q₁ Q₀ llr B C
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  have hm : 0 < 1-S := by linarith
  have e1 : Q₁ = fun n => recordLaw n (response s w r a κ) σ := funext fun n => economy_law hx hσ ha hκ.le hm hb hc n o
  have e0 : Q₀ = fun n => recordLaw n (response s' w' r' a κ) σ :=
    funext fun n => economy_law hx' hσ ha hκ.le hm hb' hc' n o'
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := pair_exponents ha hκ S hS hb hb' hc hc' hσ'
  have h1 := class_stable ha hκ.le hm hb hc
  have h0 := class_stable ha hκ.le hm hb' hc'
  have m1 := recip_mass h1
  have m0 := recip_mass h0
  simp only [sub_sub_cancel] at m1 m0
  have hlr := (stable_filter_lr_exponents (T := 2*Real.pi) (recip (passiveAR s' w' r' a κ)) _
    (recip (passiveAR s w r a κ)) _ S σ hS hσ' rfl rfl m0 m1 h0.response h1.response
        (recip_reciprocal _ _ h0.zero h0.step)
    (recip_reciprocal _ _ h1.zero h1.step)).1
  have hL : ∃ L, ∀ N, ∑ j ∈ Finset.range N, |kernelTap s w r j-kernelTap s' w' r' j| ≤ L := by
    refine ⟨∑' j, κ⁻¹*‖passiveAR s w r a κ j-passiveAR s' w' r' a κ j‖, fun N => ?_⟩
    have hsum : Summable fun j => κ⁻¹*‖passiveAR s w r a κ j-passiveAR s' w' r' a κ j‖ :=
      ((h1.summable.add h0.summable).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)).mul_left _
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hsum.sum_le_tsum _ fun _ _ => by positivity)
    rw [ar_gap, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, inv_mul_cancel_left₀ hκ.ne']
  obtain ⟨L, hL⟩ := hL
  have hrate := (pair_rate ha hκ hm hb hb' hc hc' hσ' 0 (by simp) L hL).1
  rw [e1, e0]
  exact ⟨_, hrate, g1, hlr.1, g2, g3, g4, g5, g6⟩

end Exponents

end Paper1Revision95A
