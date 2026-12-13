import PublicationRevision95b10
import Mathlib.Probability.IdentDistribIndep

/-!
# Paper 1, Revision 95b15: almost sure convergence of averages of products of filtered shocks

For the last sentence of Online Supplement Proposition `prop:tagged` (S5.2). The pointwise ergodic theorem is not in
Mathlib. For filters of independent shocks with geometric memory its conclusion is proved here from Etemadi's strong
law.

* `cesaro_residues`: averages along all residue classes give the average.
* `as_base`: averages of `ξ_{t-i} ξ_{t-j}` converge almost surely.
* `ALin`: processes approximated by finite moving averages in `L²` and, almost surely, along time averages; closed
  under sums, multiples, shifts by one date and the geometric recursion `U_{t+1} = r U_t + w X_{t+1}`.
* `as_mul`: averages of products of two such processes converge almost surely to the mean.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

section Residues

theorem split_residues (M : ℕ) (hM : 0 < M) (z : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, z t = ∑ c ∈ Finset.range M, ∑ m ∈ Finset.range ((T+(M-1-c))/M), z (M*m+c) := by
  induction T with
  | zero =>
    rw [Finset.sum_range_zero]
    refine (Finset.sum_eq_zero fun c hc => ?_).symm
    have : (0+(M-1-c))/M = 0 := Nat.div_eq_of_lt (by omega)
    rw [this, Finset.sum_range_zero]
  | succ T ih =>
    have hmod := Nat.mod_lt T hM
    have hdm := Nat.div_add_mod T M
    have hstep (c : ℕ) (hc : c ∈ Finset.range M) :
        ∑ m ∈ Finset.range ((T+1+(M-1-c))/M), z (M*m+c) =
          (∑ m ∈ Finset.range ((T+(M-1-c))/M), z (M*m+c))+if c = T%M then z T else 0 := by
      have hcM := Finset.mem_range.mp hc
      by_cases h : c = T%M
      · have e1 : (T+(M-1-c))/M = T/M := by
          rw [show T+(M-1-c) = (M-1)+M*(T/M) by omega, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega),
              zero_add]
        have e2 : (T+1+(M-1-c))/M = T/M+1 := by
          rw [show T+1+(M-1-c) = 0+M*(T/M+1) by rw [Nat.mul_add]; omega, Nat.add_mul_div_left _ _ hM, Nat.zero_div,
              zero_add]
        rw [e1, e2, Finset.sum_range_succ, ite_eq_left h, show M*(T/M)+c = T by omega]
      · have e1 : (T+1+(M-1-c))/M = (T+(M-1-c))/M := by
          rw [show T+1+(M-1-c) = (T+(M-1-c))+1 by omega, Nat.succ_div, ite_eq_right, add_zero]
          rintro ⟨q, hq⟩
          have h1 : T = M*(q-1)+c := by
            rcases q with _ | q
            · omega
            · rw [Nat.mul_add] at hq; simp only [Nat.add_sub_cancel]; omega
          apply h
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hcM]
        rw [e1, ite_eq_right h, add_zero]
    rw [Finset.sum_range_succ, ih, Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq' (Finset.range M) (T%M), ite_eq_left (Finset.mem_range.mpr hmod)]

/-- Averages along all residue classes modulo `M` give the average. -/
theorem cesaro_residues (M : ℕ) (hM : 0 < M) (z : ℕ → ℝ) (l : ℝ)
    (h : ∀ c < M, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n, z (M*m+c))/n) atTop (𝓝 l)) :
    Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, z t)/T) atTop (𝓝 l) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  let cnt (c T : ℕ) : ℕ := (T+(M-1-c))/M
  have hlow (c T : ℕ) : T < M*(cnt c T+1) := by
    have := Nat.lt_mul_div_succ (T+(M-1-c)) hM
    exact lt_of_le_of_lt (Nat.le_add_right _ _) this
  have hup (c T : ℕ) : M*cnt c T ≤ T+M := by
    have := Nat.mul_div_le (T+(M-1-c)) M
    exact this.trans (by omega)
  have hcnt (c : ℕ) : Tendsto (cnt c) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨M*(b+1), fun T hT => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have h1 : M*(cnt c T+1) ≤ M*(b+1) := Nat.mul_le_mul_left M (by omega)
    have := hlow c T
    omega
  have hfrac (c : ℕ) : Tendsto (fun T : ℕ => (cnt c T:ℝ)/T) atTop (𝓝 (1/M)) := by
    have h1 : Tendsto (fun T : ℕ => (cnt c T:ℝ)/T-1/M) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℕ => (T:ℝ)⁻¹) ?_ tendsto_inv_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with T hT
      have hT' : (0:ℝ) < T := by exact_mod_cast hT
      have a1 : (T:ℝ) < M*(cnt c T+1) := by exact_mod_cast hlow c T
      have a2 : (M:ℝ)*cnt c T ≤ T+M := by exact_mod_cast hup c T
      rw [Real.norm_eq_abs, show (cnt c T:ℝ)/T-1/M = (M*cnt c T-T)/(M*T) by field_simp, abs_div,
        abs_of_pos (mul_pos hMr hT'), div_le_iff₀ (by positivity), show (T:ℝ)⁻¹*(M*T) = M by field_simp, abs_le]
      constructor <;> linarith
    simpa using h1.add_const (1/(M:ℝ))
  have hsum : Tendsto (fun T : ℕ => ∑ c ∈ Finset.range M,
      (∑ m ∈ Finset.range (cnt c T), z (M*m+c))/(cnt c T)*((cnt c T:ℝ)/T)) atTop (𝓝 (∑ _c ∈ Finset.range M, l*(1/M))) :=
    tendsto_finsetSum _ fun c hc => ((h c (Finset.mem_range.mp hc)).comp (hcnt c)).mul (hfrac c)
  have e1 : ∑ _c ∈ Finset.range M, l*(1/(M:ℝ)) = l := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rw [e1] at hsum
  refine hsum.congr fun T => ?_
  rw [split_residues M hM z T, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  show (∑ m ∈ Finset.range (cnt c T), z (M*m+c))/(cnt c T)*((cnt c T:ℝ)/T) = (∑ m ∈ Finset.range (cnt c T), z (M*m+c))/T
  by_cases h0 : cnt c T = 0
  · rw [h0]; simp
  · have : (cnt c T:ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp

end Residues

section Path

/-- The energy of a geometric recursion. -/
theorem energy (e g : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ t, e (t+1) = r*e t+g t) (T : ℕ) :
    (1-r)*∑ t ∈ Finset.range T, (e t)^2 ≤ (e 0)^2+(∑ t ∈ Finset.range T, (g t)^2)/(1-r) := by
  have h1 : 0 < 1-r := by linarith
  have hconv (a b : ℝ) : (r*a+b)^2 ≤ r*a^2+b^2/(1-r) := by
    have e1 : r*a^2+b^2/(1-r)-(r*a+b)^2 = r/(1-r)*((1-r)*a-b)^2 := by field_simp; ring
    have : 0 ≤ r/(1-r)*((1-r)*a-b)^2 := by positivity
    linarith
  have key : (e T)^2+(1-r)*∑ t ∈ Finset.range T, (e t)^2 ≤ (e 0)^2+(∑ t ∈ Finset.range T, (g t)^2)/(1-r) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h T, add_div, mul_add]
      linarith [hconv (e T) (g T)]
  linarith [sq_nonneg (e T)]

/-- If the averages of `g²` are eventually at most `b`, those of `e²` are eventually at most `2 b/(1-r)²`. -/
theorem energy_avg (e g : ℕ → ℝ) {r b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : 0 < b) (h : ∀ t, e (t+1) = r*e t+g t)
    (hg : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (g t)^2)/T ≤ b) :
    ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (e t)^2)/T ≤ 2*b/(1-r)^2 := by
  have h1 : 0 < 1-r := by linarith
  have h2 : ∀ᶠ T : ℕ in atTop, (e 0)^2*(T:ℝ)⁻¹ ≤ b/(1-r) := by
    have : Tendsto (fun T : ℕ => (e 0)^2*(T:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((e 0)^2)
    exact this.eventually_le_const (by positivity)
  filter_upwards [hg, h2, eventually_gt_atTop 0] with T a1 a2 hT
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have a3 := energy e g hr0 hr1 h T
  rw [div_le_iff₀ hT'] at a1
  rw [← div_eq_mul_inv, div_le_iff₀ hT'] at a2
  rw [div_le_iff₀ hT']
  have a4 : (∑ t ∈ Finset.range T, (g t)^2)/(1-r) ≤ b*T/(1-r) := div_le_div_of_nonneg_right a1 h1.le
  have a5 : (1-r)*∑ t ∈ Finset.range T, (e t)^2 ≤ (1-r)*(2*b/(1-r)^2*T) := by
    calc _ ≤ b/(1-r)*T+b*T/(1-r) := by linarith
      _ = (1-r)*(2*b/(1-r)^2*T) := by field_simp; ring
  exact le_of_mul_le_mul_left a5 h1

theorem avg_mono {z z' : ℕ → ℝ} (h : ∀ t, z t ≤ z' t) (T : ℕ) :
    (∑ t ∈ Finset.range T, z t)/T ≤ (∑ t ∈ Finset.range T, z' t)/T :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => h t) (Nat.cast_nonneg T)

/-- The average of `(y + z)²` from those of `y²` and `z²`. -/
theorem avg_sq_add (y z : ℕ → ℝ) {b c : ℝ} (hy : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (y t)^2)/T ≤ b)
    (hz : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (z t)^2)/T ≤ c) :
    ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (y t+z t)^2)/T ≤ 2*b+2*c := by
  filter_upwards [hy, hz] with T h1 h2
  refine (avg_mono (z' := fun t => 2*(y t)^2+2*(z t)^2) (fun t => by nlinarith [sq_nonneg (y t-z t)]) T).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc, mul_div_assoc]
  linarith

/-- Shift by one date to the right. -/
theorem avg_shift (z : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (h0 : ∀ t, 0 ≤ z t)
    (h : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, z t)/T ≤ b) :
    ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, z (t+1))/T ≤ 2*b := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨max T₀ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have h1 := hT₀ (T+1) (((le_max_left _ _).trans hT).trans (Nat.le_succ T))
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT1
  rw [div_le_iff₀ (by positivity), Finset.sum_range_succ'] at h1
  rw [div_le_iff₀ (by positivity)]
  push_cast at h1
  nlinarith [h0 0]

/-- Shift by one date to the left; `z0` is the additional first value. -/
theorem avg_shift_left (z y : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (h0 : ∀ t, 0 ≤ z t) (hy : ∀ t, y (t+1) = z t)
    (h : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, z t)/T ≤ b) :
    ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, y t)/T ≤ 2*b := by
  have h2 : ∀ᶠ T : ℕ in atTop, |y 0| * (T:ℝ)⁻¹ ≤ b := by
    have : Tendsto (fun T : ℕ => |y 0| * (T:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |y 0|
    exact this.eventually_le_const hb
  filter_upwards [h, h2, eventually_gt_atTop 0] with T a1 a2 hT
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ hT'] at a1
  rw [← div_eq_mul_inv, div_le_iff₀ hT'] at a2
  rw [div_le_iff₀ hT']
  obtain ⟨n, rfl⟩ : ∃ n, T = n+1 := ⟨T-1, by omega⟩
  rw [Finset.sum_range_succ'] at ⊢
  rw [Finset.sum_range_succ] at a1
  simp only [hy]
  linarith [le_abs_self (y 0), h0 n]

/-- The elementary bound behind the passage to the limit. -/
theorem mul_close {x y f g δ : ℝ} (hδ : 0 < δ) :
    |x*y-f*g| ≤ 1/(2*δ)*((x-f)^2+(y-g)^2)+δ/2*(y^2+(2*x^2+2*(x-f)^2)) := by
  have am (a b : ℝ) : |a*b| ≤ 1/(2*δ)*a^2+δ/2*b^2 := by
    have e1 : 1/(2*δ)*a^2+δ/2*b^2-a*b = 1/(2*δ)*(a-δ*b)^2 := by field_simp; ring
    have e2 : 1/(2*δ)*a^2+δ/2*b^2+a*b = 1/(2*δ)*(a+δ*b)^2 := by field_simp; ring
    have p1 : 0 ≤ 1/(2*δ)*(a-δ*b)^2 := by positivity
    have p2 : 0 ≤ 1/(2*δ)*(a+δ*b)^2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have h1 := am (x-f) y
  have h2 := am (y-g) f
  have h3 : |x*y-f*g| ≤ |(x-f)*y|+|(y-g)*f| := by
    rw [show x*y-f*g = (x-f)*y+(y-g)*f by ring]; exact abs_add_le _ _
  have h4 : δ/2*f^2 ≤ δ/2*(2*x^2+2*(x-f)^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2*x-f)]) (by positivity)
  nlinarith

end Path

section Almost

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- **Products of two shocks**, almost surely. -/
theorem as_base (h : Shocks P ξ v) (i j : ℤ) : ∀ᵐ ω ∂P,
    Tendsto (fun T : ℕ => tavg (fun t ω => ξ (t-i) ω*ξ (t-j) ω) T ω) atTop (𝓝 (if i = j then v else 0)) := by
  set M : ℕ := (i-j).natAbs+1 with hM
  have hc (c : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ m ∈ Finset.range n,
      ξ (((M*m+c : ℕ):ℤ)-i) ω*ξ (((M*m+c : ℕ):ℤ)-j) ω)/n) atTop (𝓝 (if i = j then v else 0)) := by
    let X : ℕ → Ω → ℝ := fun m ω => ξ (((M*m+c : ℕ):ℤ)-i) ω*ξ (((M*m+c : ℕ):ℤ)-j) ω
    have hint : Integrable (X 0) P := (erg_base h i j).int _
    have hmean : ∫ ω, X 0 ω ∂P = if i = j then v else 0 := (erg_base h i j).mean _
    have hid (m : ℕ) : IdentDistrib (X m) (X 0) P P := by
      by_cases hij : i = j
      · subst hij
        have := ((h.ident (((M*m+c : ℕ):ℤ)-i)).trans (h.ident (((M*0+c : ℕ):ℤ)-i)).symm).comp
          (u := fun z : ℝ => z*z) (by fun_prop)
        exact this
      · have h1 := IdentDistrib.prodMk ((h.ident (((M*m+c : ℕ):ℤ)-i)).trans (h.ident (((M*0+c : ℕ):ℤ)-i)).symm)
          ((h.ident (((M*m+c : ℕ):ℤ)-j)).trans (h.ident (((M*0+c : ℕ):ℤ)-j)).symm)
          (h.pair_indep (by omega)) (h.pair_indep (by omega))
        exact h1.comp (u := fun z : ℝ × ℝ => z.1*z.2) (by fun_prop)
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) X) := by
      intro m n hmn
      have hgap : ∀ p q : ℕ, p < q → M*p+M ≤ M*q := fun p q hpq => by
        have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hpq)
        rwa [Nat.mul_succ] at this
      have hdis : Disjoint ({((M*m+c : ℕ):ℤ)-i, ((M*m+c : ℕ):ℤ)-j} : Finset ℤ)
          {((M*n+c : ℕ):ℤ)-i, ((M*n+c : ℕ):ℤ)-j} := by
        rw [Finset.disjoint_left]
        intro s hs ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases lt_or_gt_of_ne hmn with hlt | hlt
        · have := hgap m n hlt; omega
        · have := hgap n m hlt; omega
      have hi := h.indep.indepFun_finset _ _ hdis h.meas
      exact hi.comp (φ := fun z : ({((M*m+c : ℕ):ℤ)-i, ((M*m+c : ℕ):ℤ)-j} : Finset ℤ) →
          ℝ => z ⟨((M*m+c : ℕ):ℤ)-i, by simp⟩*z ⟨((M*m+c : ℕ):ℤ)-j, by simp⟩)
        (ψ := fun z : ({((M*n+c : ℕ):ℤ)-i, ((M*n+c : ℕ):ℤ)-j} : Finset ℤ) →
        ℝ => z ⟨((M*n+c : ℕ):ℤ)-i, by simp⟩*z ⟨((M*n+c : ℕ):ℤ)-j, by simp⟩) (by fun_prop) (by fun_prop)
    have := strong_law_ae_real X hint hindep hid
    rw [hmean] at this
    exact this
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  exact cesaro_residues M (by omega) (fun t => ξ ((t:ℤ)-i) ω*ξ ((t:ℤ)-j) ω) _ fun c _ => hω c

/-- Products of two finite moving averages, almost surely, with the limit equal to the mean. -/
theorem as_fil (h : Shocks P ξ v) (s s' : Finset ℤ) (ψ χ : ℤ → ℝ) : ∀ᵐ ω ∂P,
    Tendsto (fun T : ℕ => tavg (fun t ω => fil ξ s ψ t ω*fil ξ s' χ t ω) T ω) atTop
      (𝓝 (∫ ω, fil ξ s ψ 0 ω*fil ξ s' χ 0 ω ∂P)) := by
  have e1 (t : ℤ) (ω : Ω) : fil ξ s ψ t ω*fil ξ s' χ t ω = ∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*(ξ (t-i) ω*ξ (t-j) ω) := by
    unfold fil
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hmean : ∫ ω, fil ξ s ψ 0 ω*fil ξ s' χ 0 ω ∂P = ∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*(if i = j then v else 0) := by
    have hsum := erg_sum (P := P) s (Z := fun i t ω => ∑ j ∈ s', ψ i*χ j*(ξ (t-i) ω*ξ (t-j) ω))
      (c := fun i => ∑ j ∈ s', ψ i*χ j*(if i = j then v else 0))
      fun i _ => erg_sum s' fun j _ => (erg_base h i j).smul (ψ i*χ j)
    rw [← hsum.mean 0]
    exact integral_congr_ae (ae_of_all _ fun ω => e1 0 ω)
  rw [hmean]
  filter_upwards [ae_all_iff.mpr fun i : ℤ => ae_all_iff.mpr fun j : ℤ => as_base h i j] with ω hω
  have h1 : Tendsto (fun T : ℕ => ∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*tavg (fun t ω => ξ (t-i) ω*ξ (t-j) ω) T ω) atTop
      (𝓝 (∑ i ∈ s, ∑ j ∈ s', ψ i*χ j*(if i = j then v else 0))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hω i j).const_mul _
  refine h1.congr fun T => ?_
  unfold tavg
  simp only [e1]
  symm
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- A process approximated by finite moving averages of the shocks, in `L²` uniformly over the dates and, almost
surely, in the time average of the squared error. -/
structure ALin (P : Measure Ω) (ξ X : ℤ → Ω → ℝ) : Prop where
  mem : ∀ t, MemLp (X t) 2 P
  approx : ∀ δ > 0, ∃ (s : Finset ℤ) (ψ : ℤ → ℝ), (∀ t, ∫ ω, (X t ω-fil ξ s ψ t ω)^2 ∂P ≤ δ^2) ∧
    ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (X (t:ℤ) ω-fil ξ s ψ (t:ℤ) ω)^2)/T ≤ δ^2

omit [IsProbabilityMeasure P] in
theorem ALin.lin {X : ℤ → Ω → ℝ} (hX : ALin P ξ X) : Lin P ξ X :=
  ⟨hX.mem, fun δ hδ => let ⟨s, ψ, h, _⟩ := hX.approx δ hδ; ⟨s, ψ, h⟩⟩

omit [IsProbabilityMeasure P] in
theorem alin_shock (h : Shocks P ξ v) : ALin P ξ ξ := by
  have e (t : ℤ) (ω : Ω) : ξ t ω-fil ξ {0} (fun _ => 1) t ω = 0 := by simp [fil]
  refine ⟨h.memLp, fun δ hδ => ⟨{0}, fun _ => 1, fun t => ?_, ae_of_all _ fun ω => Eventually.of_forall fun T => ?_⟩⟩
  · simp only [e]; simp; positivity
  · simp only [e]; simp; positivity

omit [IsProbabilityMeasure P] in
theorem ALin.congr {X Y : ℤ → Ω → ℝ} (hX : ALin P ξ X) (hXY : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) : ALin P ξ Y := by
  refine ⟨fun t => (memLp_congr_ae (hXY t)).mpr (hX.mem t), fun δ hδ => ?_⟩
  obtain ⟨s, ψ, h1, h2⟩ := hX.approx δ hδ
  refine ⟨s, ψ, fun t => ?_, ?_⟩
  · refine (le_of_eq (integral_congr_ae ?_)).trans (h1 t)
    filter_upwards [hXY t] with ω hω; rw [hω]
  · filter_upwards [h2, ae_all_iff.mpr hXY] with ω h3 h4
    simpa only [h4] using h3

omit [IsProbabilityMeasure P] in
theorem ALin.add (h : Shocks P ξ v) {X Y : ℤ → Ω → ℝ} (hX : ALin P ξ X) (hY : ALin P ξ Y) :
    ALin P ξ fun t ω => X t ω+Y t ω := by
  refine ⟨fun t => (hX.mem t).add (hY.mem t), fun δ hδ => ?_⟩
  obtain ⟨s, ψ, h1, h2⟩ := hX.approx (δ/2) (by positivity)
  obtain ⟨s', ψ', h1', h2'⟩ := hY.approx (δ/2) (by positivity)
  obtain ⟨u, χ, hu⟩ := fil_add (ξ := ξ) s s' ψ ψ'
  have e (t : ℤ) (ω : Ω) : X t ω+Y t ω-fil ξ u χ t ω = (X t ω-fil ξ s ψ t ω)+(Y t ω-fil ξ s' ψ' t ω) := by
    rw [← hu t ω]; ring
  refine ⟨u, χ, fun t => ?_, ?_⟩
  · have h3 := sq_add_le ((hX.mem t).sub (fil_memLp h s ψ t)) ((hY.mem t).sub (fil_memLp h s' ψ' t))
    simp only [Pi.sub_apply] at h3
    simp only [e]
    nlinarith [h1 t, h1' t]
  · filter_upwards [h2, h2'] with ω h3 h4
    simp only [e]
    filter_upwards [avg_sq_add _ _ h3 h4] with T h5
    exact h5.trans (by nlinarith [sq_nonneg δ])

omit [IsProbabilityMeasure P] in
theorem ALin.smul {X : ℤ → Ω → ℝ} (hX : ALin P ξ X) (c : ℝ) : ALin P ξ fun t ω => c*X t ω := by
  refine ⟨fun t => (hX.mem t).const_mul c, fun δ hδ => ?_⟩
  obtain ⟨s, ψ, h1, h2⟩ := hX.approx (δ/(|c|+1)) (by positivity)
  have e (t : ℤ) (ω : Ω) : (c*X t ω-fil ξ s (fun j => c*ψ j) t ω)^2 = c^2*(X t ω-fil ξ s ψ t ω)^2 := by
    have : fil ξ s (fun j => c*ψ j) t ω = c*fil ξ s ψ t ω := by
      unfold fil; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hc : c^2 ≤ (|c|+1)^2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
  have hd : (|c|+1)^2*(δ/(|c|+1))^2 = δ^2 := by field_simp
  refine ⟨s, fun j => c*ψ j, fun t => ?_, ?_⟩
  · simp only [e]
    rw [integral_const_mul, ← hd]
    exact mul_le_mul hc (h1 t) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [h2] with ω h3
    filter_upwards [h3] with T h4
    simp only [e]
    rw [← Finset.mul_sum, mul_div_assoc, ← hd]
    exact mul_le_mul hc h4 (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg T)) (by positivity)

omit [MeasurableSpace Ω] in
theorem fil_shift (s : Finset ℤ) (ψ : ℤ → ℝ) (k : ℤ) : ∃ (s' : Finset ℤ) (ψ' : ℤ → ℝ), ∀ t (ω : Ω),
    fil ξ s' ψ' t ω = fil ξ s ψ (t+k) ω := by
  refine ⟨s.map (Equiv.subRight k).toEmbedding, fun j => ψ (j+k), fun t ω => ?_⟩
  unfold fil
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
  congr 2; ring

omit [IsProbabilityMeasure P] in
theorem ALin.next {X : ℤ → Ω → ℝ} (hX : ALin P ξ X) : ALin P ξ fun t => X (t+1) := by
  refine ⟨fun t => hX.mem _, fun δ hδ => ?_⟩
  obtain ⟨s, ψ, h1, h2⟩ := hX.approx (δ/2) (by positivity)
  obtain ⟨s', ψ', e⟩ := fil_shift (ξ := ξ) s ψ 1
  refine ⟨s', ψ', fun t => ?_, ?_⟩
  · simp only [e]; exact (h1 (t+1)).trans (by nlinarith [sq_nonneg δ])
  · filter_upwards [h2] with ω h3
    filter_upwards [avg_shift (fun t : ℕ => (X (t:ℤ) ω-fil ξ s ψ (t:ℤ) ω)^2) (by positivity) (fun _ => sq_nonneg _) h3]
      with T h4
    simp only [e]
    push_cast at h4
    exact h4.trans (by nlinarith [sq_nonneg δ])

omit [IsProbabilityMeasure P] in
theorem ALin.prev {X : ℤ → Ω → ℝ} (hX : ALin P ξ X) : ALin P ξ fun t => X (t+-1) := by
  refine ⟨fun t => hX.mem _, fun δ hδ => ?_⟩
  obtain ⟨s, ψ, h1, h2⟩ := hX.approx (δ/2) (by positivity)
  obtain ⟨s', ψ', e⟩ := fil_shift (ξ := ξ) s ψ (-1)
  refine ⟨s', ψ', fun t => ?_, ?_⟩
  · simp only [e]; exact (h1 (t+-1)).trans (by nlinarith [sq_nonneg δ])
  · filter_upwards [h2] with ω h3
    filter_upwards [avg_shift_left (fun t : ℕ => (X (t:ℤ) ω-fil ξ s ψ (t:ℤ) ω)^2)
      (fun t : ℕ => (X ((t:ℤ)+-1) ω-fil ξ s ψ ((t:ℤ)+-1) ω)^2) (by positivity) (fun _ => sq_nonneg _)
      (fun t => by push_cast; rw [show (t:ℤ)+1+-1 = t by ring]) h3] with T h4
    simp only [e]
    exact h4.trans (by nlinarith [sq_nonneg δ])

/-- **The geometric recursion** `U_{t+1} = r U_t + w X_{t+1}` with bounded second moments. -/
theorem ALin.ar (h : Shocks P ξ v) {X U : ℤ → Ω → ℝ} (hX : ALin P ξ X) (hU : ∀ t, MemLp (U t) 2 P) (C : ℝ)
    (hC : ∀ t, ∫ ω, (U t ω)^2 ∂P ≤ C) (r w : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hflow : ∀ t, ∀ᵐ ω ∂P, U (t+1) ω = r*U t ω+w*X (t+1) ω) : ALin P ξ U := by
  have h1r : 0 < 1-r := by linarith
  refine ⟨hU, fun δ hδ => ?_⟩
  -- input error
  set θ : ℝ := δ*(1-r)/(4*(|w|+1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hwθ : (|w|+1)^2*θ^2 = δ^2*(1-r)^2/16 := by rw [hθ]; field_simp; ring
  have hw2 : w^2 ≤ (|w|+1)^2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
  obtain ⟨s, ψ, hs, has⟩ := hX.next.approx θ hθ0
  set F : ℤ → Ω → ℝ := fil ξ s ψ with hF
  have mF (t : ℤ) : MemLp (F t) 2 P := fil_memLp h s ψ t
  -- the truncated recursion is a finite moving average
  let V : ℕ → ℤ → Ω → ℝ := fun n t ω => ∑ k ∈ Finset.range n, w*r^k*F (t-1-(k:ℤ)) ω
  have hVfil (n : ℕ) : ∃ (s' : Finset ℤ) (ψ' : ℤ → ℝ), ∀ t ω, fil ξ s' ψ' t ω = V n t ω := by
    induction n with
    | zero => exact ⟨∅, fun _ => 0, fun t ω => by simp [fil, V]⟩
    | succ n ih =>
      obtain ⟨s1, p1, e1⟩ := ih
      obtain ⟨s2, p2, e2⟩ := fil_shift (ξ := ξ) s ψ (-1-(n:ℤ))
      obtain ⟨s3, p3, e3⟩ := fil_add (ξ := ξ) s1 s2 p1 fun j => w*r^n*p2 j
      refine ⟨s3, p3, fun t ω => ?_⟩
      rw [← e3, e1]
      simp only [V]
      rw [Finset.sum_range_succ]
      congr 1
      rw [show t-1-(n:ℤ) = t+(-1-(n:ℤ)) by ring, hF, ← e2]
      unfold fil; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨B, hB0, hB⟩ : ∃ B ≥ 0, ∀ t, ∫ ω, (F t ω)^2 ∂P ≤ B :=
    ⟨_, by have := h.var_nonneg; positivity, fun t => fil_bound h s ψ t⟩
  -- choose the truncation
  have hlim : Tendsto (fun n : ℕ => (w^2*(B+1))*(r^2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)).const_mul (w^2*(B+1))
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (show (0:ℝ) < δ^2*(1-r)^2/16 by positivity)).exists
  obtain ⟨s', ψ', hfil⟩ := hVfil n
  -- the error solves the same recursion with a small input
  let g : ℤ → Ω → ℝ := fun t ω => w*(X (t+1) ω-F t ω)+w*r^n*F (t-(n:ℤ)) ω
  have hE : ∀ᵐ ω ∂P, ∀ t, U (t+1) ω-V n (t+1) ω = r*(U t ω-V n t ω)+g t ω := by
    filter_upwards [ae_all_iff.mpr hflow] with ω hω t
    have hV : V n (t+1) ω = r*V n t ω+w*F t ω-w*r^n*F (t-(n:ℤ)) ω := by
      have e1 : V n (t+1) ω = ∑ k ∈ Finset.range n, w*r^k*F (t-(k:ℤ)) ω :=
        Finset.sum_congr rfl fun k _ => by rw [show t+1-1-(k:ℤ) = t-k by ring]
      have e2 : r*V n t ω = ∑ k ∈ Finset.range n, w*r^(k+1)*F (t-((k+1 : ℕ):ℤ)) ω := by
        simp only [V]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show t-1-(k:ℤ) = t-((k+1 : ℕ):ℤ) by push_cast; ring]; ring
      have e3 := Finset.sum_range_succ' (fun k : ℕ => w*r^k*F (t-(k:ℤ)) ω) n
      rw [Finset.sum_range_succ] at e3
      simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero] at e3
      rw [e1, e2]; linarith
    rw [hω t, hV]; simp only [g]; ring
  have mV (t : ℤ) : MemLp (V n t) 2 P :=
    (memLp_congr_ae (ae_of_all _ fun ω => hfil t ω)).mp (fil_memLp h s' ψ' t)
  have mE (t : ℤ) : MemLp (fun ω => U t ω-V n t ω) 2 P := (hU t).sub (mV t)
  have m1 (t : ℤ) : MemLp (fun ω => w*(X (t+1) ω-F t ω)) 2 P := ((hX.mem (t+1)).sub (mF t)).const_mul w
  have m2 (t : ℤ) : MemLp (fun ω => w*r^n*F (t-(n:ℤ)) ω) 2 P := (mF _).const_mul _
  have mg (t : ℤ) : MemLp (g t) 2 P := (m1 t).add (m2 t)
  have hgsmall (t : ℤ) : ∫ ω, (g t ω)^2 ∂P ≤ δ^2*(1-r)^2/4 := by
    have a1 := sq_add_le (m1 t) (m2 t)
    simp only [mul_pow] at a1
    rw [integral_const_mul, integral_const_mul] at a1
    have a2 : w^2*∫ ω, (X (t+1) ω-F t ω)^2 ∂P ≤ δ^2*(1-r)^2/16 := by
      rw [← hwθ]; exact mul_le_mul hw2 (hs t) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have a3 : w^2*(r^n)^2*∫ ω, (F (t-(n:ℤ)) ω)^2 ∂P ≤ δ^2*(1-r)^2/16 := by
      refine le_trans ?_ hn
      calc w^2*(r^n)^2*∫ ω, (F (t-(n:ℤ)) ω)^2 ∂P ≤ w^2*(r^n)^2*(B+1) :=
            mul_le_mul_of_nonneg_left ((hB _).trans (by linarith)) (by positivity)
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm n 2]; ring
    have a4 : ∫ ω, (g t ω)^2 ∂P = ∫ ω, (w*(X (t+1) ω-F t ω)+w*r^n*F (t-(n:ℤ)) ω)^2 ∂P := rfl
    rw [a4]
    linarith
  refine ⟨s', ψ', fun t => ?_, ?_⟩
  · -- second moments
    simp only [hfil]
    set a : ℤ → ℝ := fun t => ∫ ω, (U t ω-V n t ω)^2 ∂P with ha
    have hconv (p q : ℝ) : (r*p+q)^2 ≤ r*p^2+(1-r)⁻¹*q^2 := by
      have e1 : r*p^2+(1-r)⁻¹*q^2-(r*p+q)^2 = r/(1-r)*((1-r)*p-q)^2 := by field_simp; ring
      have : 0 ≤ r/(1-r)*((1-r)*p-q)^2 := by positivity
      linarith
    have hstep (t : ℤ) : a (t+1) ≤ r*a t+δ^2*(1-r)/4 := by
      calc a (t+1) ≤ ∫ ω, (r*(U t ω-V n t ω)^2+(1-r)⁻¹*(g t ω)^2) ∂P := by
            refine integral_mono_ae (mE (t+1)).integrable_sq
              (((mE t).integrable_sq.const_mul r).add ((mg t).integrable_sq.const_mul _)) ?_
            filter_upwards [hE] with ω hω
            show (U (t+1) ω-V n (t+1) ω)^2 ≤ _
            rw [hω t]; exact hconv _ _
        _ = r*a t+(1-r)⁻¹*∫ ω, (g t ω)^2 ∂P := by
            rw [integral_add ((mE t).integrable_sq.const_mul r) ((mg t).integrable_sq.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ r*a t+(1-r)⁻¹*(δ^2*(1-r)^2/4) := by
            have := mul_le_mul_of_nonneg_left (hgsmall t) (inv_nonneg.mpr h1r.le); linarith
        _ = _ := by field_simp
    obtain ⟨A, hA⟩ : ∃ A, ∀ t, a t ≤ A := by
      have hVlin : Lin P ξ (V n) := ⟨mV, fun δ' hδ' => ⟨s', ψ', fun t => by simp only [hfil]; simp; positivity⟩⟩
      obtain ⟨B', -, hB'⟩ := hVlin.bdd h
      refine ⟨2*C+2*B', fun t => ?_⟩
      have h3 := sq_add_le (hU t) (mV t).neg
      simp only [Pi.neg_apply, neg_sq, ← sub_eq_add_neg] at h3
      exact h3.trans (by linarith [hC t, hB' t])
    have hiter (k : ℕ) : ∀ t, a t ≤ r^k*(A-δ^2/4)+δ^2/4 := by
      induction k with
      | zero => intro t; simpa using hA t
      | succ k ih =>
        intro t
        have h3 := hstep (t-1)
        rw [sub_add_cancel] at h3
        have h4 := mul_le_mul_of_nonneg_left (ih (t-1)) hr0
        calc a t ≤ r*(r^k*(A-δ^2/4)+δ^2/4)+δ^2*(1-r)/4 := by linarith
          _ = _ := by ring
    have hl : Tendsto (fun k : ℕ => r^k*(A-δ^2/4)+δ^2/4) atTop (𝓝 (δ^2/4)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (A-δ^2/4)).add_const (δ^2/4)
    have := ge_of_tendsto' hl fun k => hiter k t
    exact this.trans (by nlinarith [sq_nonneg δ])
  · -- time averages
    obtain ⟨s2, p2, e2⟩ := fil_shift (ξ := ξ) s ψ (-(n:ℤ))
    filter_upwards [hE, has, as_fil h s2 s2 p2 p2] with ω hω h3 h4
    have hb2 : ∫ ω, fil ξ s2 p2 0 ω*fil ξ s2 p2 0 ω ∂P ≤ B := by
      refine (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))).trans (hB (0+-(n:ℤ)))
      show fil ξ s2 p2 0 ω*fil ξ s2 p2 0 ω = (F (0+-(n:ℤ)) ω)^2
      rw [e2, pow_two]
    have h5 : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (w*r^n*F ((t:ℤ)-(n:ℤ)) ω)^2)/T ≤ δ^2*(1-r)^2/16 := by
      filter_upwards [h4.eventually_le_const (show _ < B+1 by linarith)] with T h6
      have e3 : (∑ t ∈ Finset.range T, (w*r^n*F ((t:ℤ)-(n:ℤ)) ω)^2)/T =
          w^2*(r^n)^2*tavg (fun t ω => fil ξ s2 p2 t ω*fil ξ s2 p2 t ω) T ω := by
        unfold tavg
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        show _ = w^2*(r^n)^2*(fil ξ s2 p2 (t:ℤ) ω*fil ξ s2 p2 (t:ℤ) ω)
        rw [e2, ← sub_eq_add_neg]; ring
      rw [e3]
      refine le_trans ?_ hn
      calc w^2*(r^n)^2*tavg (fun t ω => fil ξ s2 p2 t ω*fil ξ s2 p2 t ω) T ω ≤ w^2*(r^n)^2*(B+1) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm n 2]; ring
    have h6 : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (w*(X ((t:ℤ)+1) ω-F (t:ℤ) ω))^2)/T ≤ δ^2*(1-r)^2/16 := by
      filter_upwards [h3] with T h7
      simp only [mul_pow]
      rw [← Finset.mul_sum, mul_div_assoc, ← hwθ]
      exact mul_le_mul hw2 h7 (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg T))
          (by positivity)
    have h7 := avg_sq_add _ _ h6 h5
    have h8 := energy_avg (fun t : ℕ => U (t:ℤ) ω-V n (t:ℤ) ω) (fun t : ℕ => g (t:ℤ) ω) (r := r)
      (b := 2*(δ^2*(1-r)^2/16)+2*(δ^2*(1-r)^2/16)) hr0 hr1 (by positivity)
      (fun t => by push_cast; exact hω t) h7
    filter_upwards [h8] with T h9
    simp only [hfil]
    have e3 : 2*(2*(δ^2*(1-r)^2/16)+2*(δ^2*(1-r)^2/16))/(1-r)^2 = δ^2/2 := by field_simp; ring
    refine h9.trans ?_
    rw [e3]; linarith [sq_nonneg δ]

/-- **The strong law for products**: almost surely the averages of `X_t Y_t` converge to `E X_0 Y_0`. -/
theorem as_mul (h : Shocks P ξ v) {X Y : ℤ → Ω → ℝ} (hX : ALin P ξ X) (hY : ALin P ξ Y) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ => tavg (fun t ω => X t ω*Y t ω) T ω) atTop (𝓝 (∫ ω, X 0 ω*Y 0 ω ∂P)) := by
  have hbd {X : ℤ → Ω → ℝ} (hX : ALin P ξ X) : ∃ B ≥ 0, (∫ ω, (X 0 ω)^2 ∂P ≤ B) ∧
      ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (X (t:ℤ) ω)^2)/T ≤ B := by
    obtain ⟨s, ψ, -, h2⟩ := hX.approx 1 one_pos
    obtain ⟨B₁, hB₁, hB₁'⟩ := hX.lin.bdd h
    set m := ∫ ω, fil ξ s ψ 0 ω*fil ξ s ψ 0 ω ∂P with hm
    have hm0 : 0 ≤ m := integral_nonneg fun _ => mul_self_nonneg _
    refine ⟨max B₁ (2*1^2+2*(m+1)), le_max_of_le_left hB₁, (hB₁' 0).trans (le_max_left _ _), ?_⟩
    filter_upwards [h2, as_fil h s s ψ ψ] with ω h3 h4
    have h5 : ∀ᶠ T : ℕ in atTop, (∑ t ∈ Finset.range T, (fil ξ s ψ (t:ℤ) ω)^2)/T ≤ m+1 := by
      filter_upwards [h4.eventually_le_const (show m < m+1 by linarith)] with T h6
      refine (le_of_eq ?_).trans h6
      unfold tavg; congr 1; exact Finset.sum_congr rfl fun t _ => pow_two _
    filter_upwards [avg_sq_add _ _ h3 h5] with T h6
    simp only [sub_add_cancel] at h6
    exact h6.trans (le_max_right _ _)
  obtain ⟨BX, hBX0, hBX, hBXa⟩ := hbd hX
  obtain ⟨BY, hBY0, hBY, hBYa⟩ := hbd hY
  set A : ℝ := 2+(BY+(2*BX+2)) with hA
  have hA0 : 0 < A := by positivity
  let d : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hd0 (n : ℕ) : 0 < d n := by positivity
  have hd1 (n : ℕ) : d n ≤ 1 := by
    simp only [d]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  choose s ψ hs has using fun n => hX.approx (d n) (hd0 n)
  choose s' χ hs' has' using fun n => hY.approx (d n) (hd0 n)
  -- the bound used twice
  have hfinal (δ p q y x : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp : p ≤ δ^2) (hq : q ≤ δ^2) (hy : y ≤ BY) (hx : x ≤ BX) :
      1/(2*δ)*(p+q)+δ/2*(y+(2*x+2*p)) ≤ δ*A := by
    have a1 : 1/(2*δ)*(p+q) ≤ 1/(2*δ)*(δ^2+δ^2) := mul_le_mul_of_nonneg_left (add_le_add hp hq) (by positivity)
    have a2 : 1/(2*δ)*(δ^2+δ^2) = δ := by field_simp; ring
    have a3 : δ/2*(y+(2*x+2*p)) ≤ δ*(BY+(2*BX+2)) := by
      have h3 : p ≤ 1 := hp.trans (pow_le_one₀ hδ.le hδ1)
      have h4 : δ/2*(y+(2*x+2*p)) ≤ δ/2*(BY+(2*BX+2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [mul_nonneg hδ.le (by positivity : 0 ≤ BY+(2*BX+2))]
    rw [hA]; nlinarith
  have hmean (n : ℕ) : |(∫ ω, X 0 ω*Y 0 ω ∂P)-∫ ω, fil ξ (s n) (ψ n) 0 ω*fil ξ (s' n) (χ n) 0 ω ∂P| ≤ d n*A := by
    have mX := hX.mem 0; have mY := hY.mem 0
    have mF := fil_memLp h (s n) (ψ n) 0; have mG := fil_memLp h (s' n) (χ n) 0
    have i1 := (mX.sub mF).integrable_sq
    have i2 := (mY.sub mG).integrable_sq
    have i3 := mX.integrable_sq
    have i4 := mY.integrable_sq
    rw [← integral_sub (int_mul mX mY) (int_mul mF mG)]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono ((int_mul mX mY).sub (int_mul mF mG)).abs
      (((i1.add i2).const_mul (1/(2*d n))).add ((i4.add ((i3.const_mul 2).add (i1.const_mul 2))).const_mul (d n/2)))
      fun ω => mul_close (hd0 n)).trans ?_
    refine (le_of_eq ?_).trans (hfinal (d n) _ _ _ _ (hd0 n) (hd1 n) (hs n 0) (hs' n 0) hBY hBX)
    have e1 := integral_add ((i1.add i2).const_mul (1/(2*d n)))
      ((i4.add ((i3.const_mul 2).add (i1.const_mul 2))).const_mul (d n/2))
    refine e1.trans ?_
    rw [integral_const_mul, integral_const_mul]
    have e2 := integral_add i1 i2
    have e4 := integral_add (i3.const_mul 2) (i1.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at e4
    have e3 := (integral_add i4 ((i3.const_mul 2).add (i1.const_mul 2))).trans
      (congrArg (fun z => (∫ ω, (Y 0 ω)^2 ∂P)+z) e4)
    exact congrArg₂ (fun a b => 1/(2*d n)*a+d n/2*b) e2 e3
  filter_upwards [hBXa, hBYa, ae_all_iff.mpr has, ae_all_iff.mpr has',
    ae_all_iff.mpr fun n => as_fil h (s n) (s' n) (ψ n) (χ n)] with ω h1 h2 h3 h4 h5
  rw [Metric.tendsto_atTop']
  intro e he
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d n*(2*A+1) < e := by
    have hl : Tendsto (fun n : ℕ => d n*(2*A+1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2*A+1)
      rwa [zero_mul] at this
    exact (hl.eventually_lt_const he).exists
  have h6 := Metric.tendsto_nhds.mp (h5 n) (d n) (hd0 n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((((h1.and h2).and (h3 n)).and (h4 n)).and h6)
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hN T hT.le
  rw [Real.dist_eq] at a5 ⊢
  set FG := tavg (fun t ω => fil ξ (s n) (ψ n) t ω*fil ξ (s' n) (χ n) t ω) T ω with hFG
  have b1 : |tavg (fun t ω => X t ω*Y t ω) T ω-FG| ≤ d n*A := by
    refine le_trans ?_ (hfinal (d n) _ _ _ _ (hd0 n) (hd1 n) a3 a4 a2 a1)
    rw [hFG]
    unfold tavg
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => mul_close (hd0 n))) (Nat.cast_nonneg T)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have b2 := hmean n
  rw [abs_sub_comm] at b2
  have b3 := abs_sub_le (tavg (fun t ω => X t ω*Y t ω) T ω) FG (∫ ω, X 0 ω*Y 0 ω ∂P)
  have b4 := abs_sub_le FG (∫ ω, fil ξ (s n) (ψ n) 0 ω*fil ξ (s' n) (χ n) 0 ω ∂P) (∫ ω, X 0 ω*Y 0 ω ∂P)
  calc _ ≤ d n*A+(d n+d n*A) := by linarith
    _ = d n*(2*A+1) := by ring
    _ < e := hn

end Almost

end Paper1Revision95B
