import PublicationRevision67
import PublicationRevision95d6

/-!
# Paper 1, Revision 95D, part 8: stationary solutions of a loop with contributions of any sign

`charFn a w r z = 1 - z (a + ∑_i w_i/(1 - r_i z))` is the characteristic function of the loop with persistence `a`,
(impact-weighted) merged weights `w` and memory rates `r ∈ [0,1)`.

* `stationary_exists_of_noZero`: if it has no zero in `|z| ≤ 1`, every sequence of white shocks has a stationary
  solution that is a causal filter of them.
* `noZero_of_stationary`: a stationary solution whose shocks are uncorrelated with the past exists only if it has no
  zero in `|z| ≤ 1`.
* `noZero_of_smallGain`: the small-gain condition, also after a uniform cut.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision82 (toLp_norm_le)
open Paper1Revision85 (StationaryLoop LoopPath)

section Signed

variable {ι : Type*} [Fintype ι]

/-- The loop gain `g(z) = a + ∑_i w_i/(1 - r_i z) = a + ∑_m k_m z^m`. -/
noncomputable def gainFn (a : ℝ) (w r : ι → ℝ) (z : ℂ) : ℂ := a+∑ i, (w i:ℂ)/(1-r i*z)

/-- The characteristic function `1 - z g(z)`. -/
noncomputable def charFn (a : ℝ) (w r : ι → ℝ) (z : ℂ) : ℂ := 1-z*gainFn a w r z

theorem one_sub_ne_zero' {ρ : ℝ} (h : ρ ∈ Ico (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : (1:ℂ)-ρ*z ≠ 0 := by
  intro h1
  have h2 : ‖(ρ:ℂ)*z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 hz).trans_lt h.2
  rw [← sub_eq_zero.mp h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- The gain is the generating function of the kernel on the closed unit disk. -/
theorem gainFn_hasSum (a : ℝ) (w r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    HasSum (fun m : ℕ => ((∑ i, w i*r i^m : ℝ):ℂ)*z^m) (gainFn a w r z-a) := by
  have h1 (i : ι) : HasSum (fun m : ℕ => (w i:ℂ)*(r i*z)^m) ((w i:ℂ)/(1-r i*z)) := by
    have : ‖(r i:ℂ)*z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr i).1]
      exact (mul_le_of_le_one_right (hr i).1 hz).trans_lt (hr i).2
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_norm_lt_one this).mul_left _
  have h2 := hasSum_sum fun i (_ : i ∈ Finset.univ) => h1 i
  unfold gainFn
  rw [add_sub_cancel_left]
  convert h2 using 1
  funext m; push_cast; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring

/-- One step of the state `(x, y)` without shocks; `c i` is the contribution `κ_i q_i`. -/
noncomputable def loopStep (a : ℝ) (c r : ι → ℝ) (u : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (a*u.1+∑ i, c i*u.2 i, fun i => r i*u.2 i+(1-r i)*(a*u.1+∑ i, c i*u.2 i))

/-- The state `n` dates after a unit shock at rest. -/
noncomputable def loopState (a : ℝ) (c r : ι → ℝ) (n : ℕ) : ℝ × (ι → ℝ) := (loopStep a c r)^[n] (1, fun i => 1-r i)

theorem loopState_succ (a : ℝ) (c r : ι → ℝ) (n : ℕ) :
    loopState a c r (n+1) = loopStep a c r (loopState a c r n) := Function.iterate_succ_apply' _ _ _

/-- The complex linear transition. -/
noncomputable def loopStepC (a : ℝ) (c r : ι → ℝ) : (ℂ × (ι → ℂ)) →ₗ[ℂ] (ℂ × (ι → ℂ)) where
  toFun u := ((a:ℂ)*u.1+∑ i, (c i:ℂ)*u.2 i, fun i => (r i:ℂ)*u.2 i+(1-r i)*((a:ℂ)*u.1+∑ i, (c i:ℂ)*u.2 i))
  map_add' u v := by
    have h : ∑ i, (c i:ℂ)*(u.2 i+v.2 i) = ∑ i, (c i:ℂ)*u.2 i+∑ i, (c i:ℂ)*v.2 i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; rw [h]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; rw [h]; ring
  map_smul' s u := by
    have h : ∑ i, (c i:ℂ)*(s*u.2 i) = s*∑ i, (c i:ℂ)*u.2 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [h]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [h]; ring

/-- An eigenvalue of the transition outside the open disk gives a zero of the characteristic function in the closed
disk. -/
theorem eigen_lt_one (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → charFn a (fun i => c i*(1-r i)) r z ≠ 0) (ζ : ℂ)
    (hζ : ∃ u, u ≠ 0 ∧ loopStepC a c r u = ζ • u) : ‖ζ‖ < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, he⟩ := hζ
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hcon; linarith
  have hd (i : ι) : ζ-r i ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_of_nonneg (hr i).1] at hcon
    linarith [(hr i).2]
  have e1 : (a:ℂ)*u.1+∑ i, (c i:ℂ)*u.2 i = ζ*u.1 := congrArg Prod.fst he
  have e2 (i : ι) : (r i:ℂ)*u.2 i+(1-r i)*((a:ℂ)*u.1+∑ i, (c i:ℂ)*u.2 i) = ζ*u.2 i :=
    congrFun (congrArg Prod.snd he) i
  have e3 (i : ι) : u.2 i = (1-r i)*ζ*u.1/(ζ-r i) := by
    have := e2 i; rw [e1] at this
    rw [eq_div_iff (hd i)]; linear_combination -this
  have hu1 : u.1 ≠ 0 := by
    intro h0
    apply hu
    ext i
    · exact h0
    · rw [e3 i, h0]; simp
  have hz : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hcon
  refine h ζ⁻¹ hz ?_
  have e4 : (a:ℂ)+∑ i, (c i:ℂ)*((1-r i)*ζ/(ζ-r i)) = ζ := by
    apply mul_right_cancel₀ hu1
    rw [← e1, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [e3 i]; ring
  unfold charFn gainFn
  have e5 : ∑ i, ((c i*(1-r i) : ℝ):ℂ)/(1-r i*ζ⁻¹) = ∑ i, (c i:ℂ)*((1-r i)*ζ/(ζ-r i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (1:ℂ)-r i*ζ⁻¹ ≠ 0 := one_sub_ne_zero' (hr i) hz
    have h2 := hd i
    have h3 : (1:ℂ)-r i*ζ⁻¹ = (ζ-r i)/ζ := by field_simp
    rw [h3]; push_cast; field_simp
  rw [e5, e4, inv_mul_cancel₀ hζ0, sub_self]

theorem loopState_cast (a : ℝ) (c r : ι → ℝ) (n : ℕ) :
    (((loopState a c r n).1 : ℂ), fun i => ((loopState a c r n).2 i : ℂ)) =
      (⇑(loopStepC a c r))^[n] (1, fun i => 1-(r i:ℂ)) := by
  induction n with
  | zero => ext i <;> simp [loopState]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, loopState_succ]
    unfold loopStep loopStepC
    ext i
    · simp
    · simp

/-- The state after a shock dies out geometrically when the characteristic function has no zero in the closed disk. -/
theorem loopState_summable (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → charFn a (fun i => c i*(1-r i)) r z ≠ 0) :
    (Summable fun n => ‖(loopState a c r n).1‖) ∧ ∀ i, Summable fun n => ‖(loopState a c r n).2 i‖ := by
  have : Nontrivial (ℂ × (ι → ℂ)) := inferInstance
  obtain ⟨p, hp0, hp1, hev⟩ := Paper1Revision67.powers_decay_of_eigenvalues_lt_one (loopStepC a c r)
    (eigen_lt_one a c r hr h)
  set b : ℂ × (ι → ℂ) := (1, fun i => 1-(r i:ℂ))
  have hg : Summable fun n : ℕ => p^n*‖b‖ := (summable_geometric_of_lt_one hp0 hp1).mul_right _
  constructor
  · refine hg.of_norm_bounded_eventually_nat ?_
    filter_upwards [hev] with n hn
    have h1 := hn b
    rw [← loopState_cast] at h1
    rw [norm_norm, ← Complex.norm_real]
    exact (norm_fst_le _).trans h1
  · intro i
    refine hg.of_norm_bounded_eventually_nat ?_
    filter_upwards [hev] with n hn
    have h1 := hn b
    rw [← loopState_cast] at h1
    rw [norm_norm, ← Complex.norm_real]
    exact ((norm_le_pi_norm (fun i => ((loopState a c r n).2 i : ℂ)) i).trans (norm_snd_le
      ((((loopState a c r n).1 : ℂ)), fun i => ((loopState a c r n).2 i : ℂ)))).trans h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem filt_step {e : ℤ → E} {B : ℝ} (hB : ∀ t, ‖e t‖ ≤ B) {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (t : ℤ) :
    filt e h (t+1) = h 0 • e (t+1)+filt e (fun n => h (n+1)) t := by
  unfold filt
  rw [(filt_summable hB hh (t+1)).tsum_eq_zero_add]
  simp only [Nat.cast_zero, sub_zero]
  congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; omega

/-- The causal filter solves the loop, for contributions of any sign. -/
theorem filter_loopPath (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → charFn a (fun i => c i*(1-r i)) r z ≠ 0) {e : ℤ → E} {B : ℝ} (hB : ∀ t, ‖e t‖ ≤ B) :
    LoopPath Finset.univ c (fun i => 1-r i) a 1 e (filt e fun n => (loopState a c r n).1)
      (fun i => filt e fun n => (loopState a c r n).2 i) := by
  obtain ⟨s1, s2⟩ := loopState_summable a c r hr h
  have hx (t : ℤ) := filt_summable hB s1 t
  have hy (i : ι) (t : ℤ) := filt_summable hB (s2 i) t
  have hcomb (t : ℤ) : filt e (fun n => (loopState a c r (n+1)).1) t =
      a • filt e (fun n => (loopState a c r n).1) t+∑ i, c i • filt e (fun n => (loopState a c r n).2 i) t := by
    unfold filt
    rw [← (hx t).tsum_const_smul]
    have h1 : ∑ i, c i • ∑' m : ℕ, (loopState a c r m).2 i • e (t-m) =
        ∑' m : ℕ, ∑ i, c i • (loopState a c r m).2 i • e (t-m) := by
      rw [Summable.tsum_finsetSum fun i _ => (hy i t).const_smul (c i)]
      exact Finset.sum_congr rfl fun i _ => ((hy i t).tsum_const_smul _).symm
    rw [h1, ← ((hx t).const_smul a).tsum_add (summable_sum fun i _ => (hy i t).const_smul (c i))]
    refine tsum_congr fun m => ?_
    change (loopState a c r (m+1)).1 • e (t-m) = _
    rw [loopState_succ]
    change (a*(loopState a c r m).1+∑ i, c i*(loopState a c r m).2 i) • e (t-m) = _
    rw [add_smul, Finset.sum_smul, mul_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  constructor
  · intro t
    rw [filt_step hB s1, hcomb, one_smul]
    simp only [loopState, Function.iterate_zero, id, one_smul]
    abel
  · intro i _ t
    have h1 : filt e (fun n => (loopState a c r (n+1)).2 i) t =
        r i • filt e (fun n => (loopState a c r n).2 i) t+(1-r i) • filt e (fun n => (loopState a c r (n+1)).1) t := by
      have s3 := filt_summable hB ((summable_nat_add_iff 1).mpr s1) t
      unfold filt
      rw [← (hy i t).tsum_const_smul, ← s3.tsum_const_smul, ← ((hy i t).const_smul _).tsum_add (s3.const_smul _)]
      refine tsum_congr fun m => ?_
      change (loopState a c r (m+1)).2 i • e (t-m) = r i • (loopState a c r m).2 i • e (t-m)+
        (1-r i) • (loopState a c r (m+1)).1 • e (t-m)
      rw [loopState_succ, smul_smul, smul_smul, ← add_smul]; rfl
    rw [filt_step hB (s2 i), h1, filt_step hB s1]
    simp only [loopState, Function.iterate_zero, id, sub_sub_cancel, one_smul, smul_add]
    abel

/-! ### Processes -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A bounded path of the loop in `L²` is a stationary solution of the recursion. -/
theorem stationaryLoop_of_path {q η : ι → ℝ} {a κ C : ℝ} {e : ℤ → Ω → ℝ} (he : ∀ t, MemLp (e t) 2 P)
    {x : ℤ → Lp ℝ 2 P} {y : ι → ℤ → Lp ℝ 2 P}
    (hL : LoopPath Finset.univ q η a κ (fun t => (he t).toLp (e t)) x y) (hx : ∀ t, ‖x t‖ ≤ C)
    (hy : ∀ i t, ‖y i t‖ ≤ C) :
    StationaryLoop P Finset.univ q η a κ e (fun t => (x t : Ω → ℝ)) (fun i t => (y i t : Ω → ℝ)) := by
  have hsq (F : Lp ℝ 2 P) (hF : ‖F‖ ≤ C) : (∫ ω, (F ω)^2 ∂P) ≤ C^2 := by
    have h1 : (∫ ω, (F ω)^2 ∂P) = ‖F‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  have hsum (t : ℤ) : ((∑ i, q i • y i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ∑ i, q i*y i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ (fun i => q i • y i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i, (q i • y i t : Lp ℝ 2 P) ω = q i*y i t ω := by
      rw [ae_all_iff]; intro i
      filter_upwards [Lp.coeFn_smul (q i) (y i t)] with ω h3
      rw [h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl fun i _ => h4 i
  refine ⟨fun t => Lp.memLp _, fun i _ t => Lp.memLp _, fun t => ?_, fun i hi t => ?_,
    C^2, fun t => hsq _ (hx t), fun i _ t => hsq _ (hy i t)⟩
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hL.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (he (t+1)).coeFn_toLp, hsum t,
      Lp.coeFn_add (a • x t + κ • ∑ i, q i • y i t) ((he (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • x t) (κ • ∑ i, q i • y i t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul κ (∑ i, q i • y i t)] with ω e1 e4 e5 e6 e7 e8 e9
    rw [e1, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e4, e5, smul_eq_mul, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hL.memory i hi t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add ((1-η i) • y i t) (η i • x (t+1)),
      Lp.coeFn_smul (1-η i) (y i t), Lp.coeFn_smul (η i) (x (t+1))] with ω e1 e5 e6 e7
    rw [e1, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The shocks of a solution are news: each is uncorrelated with the prices and signals of earlier dates. -/
def ShocksAreNews (P : Measure Ω) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) : Prop :=
  ∀ s t, s < t → ∫ ω, e t ω*x s ω ∂P = 0 ∧ ∀ i, ∫ ω, e t ω*y i s ω ∂P = 0

/-- **Sufficiency.** If the characteristic function has no zero in the closed unit disk, the loop driven by any white
shocks has a stationary solution, and the shocks of that solution are news. -/
theorem stationary_exists_of_noZero (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → charFn a (fun i => c i*(1-r i)) r z ≠ 0) {v : ℝ} {e : ℤ → Ω → ℝ} (he : WhiteShocks P e v) :
    ∃ (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ), StationaryLoop P Finset.univ c (fun i => 1-r i) a 1 e x y ∧
      ShocksAreNews P e x y := by
  have hw := he.whiteNoise
  obtain ⟨s1, s2⟩ := loopState_summable a c r hr h
  set e' : ℤ → Lp ℝ 2 P := fun t => (he.memLp t).toLp (e t)
  have hL := filter_loopPath a c r hr h hw.norm_le
  set X := filt e' fun n => (loopState a c r n).1
  set Y := fun i => filt e' fun n => (loopState a c r n).2 i
  let C := (∑' m, ‖(loopState a c r m).1‖)*Real.sqrt v+∑ i, (∑' m, ‖(loopState a c r m).2 i‖)*Real.sqrt v
  have n1 : 0 ≤ (∑' m, ‖(loopState a c r m).1‖)*Real.sqrt v :=
    mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
  have n2 (i : ι) : 0 ≤ (∑' m, ‖(loopState a c r m).2 i‖)*Real.sqrt v :=
    mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
  have hX (t : ℤ) : ‖X t‖ ≤ C :=
    (filt_norm_le hw.norm_le s1 t).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => n2 i))
  have hY (i : ι) (t : ℤ) : ‖Y i t‖ ≤ C := (filt_norm_le hw.norm_le (s2 i) t).trans
    ((Finset.single_le_sum (f := fun i => (∑' m, ‖(loopState a c r m).2 i‖)*Real.sqrt v) (fun i _ => n2 i)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left n1))
  refine ⟨_, _, stationaryLoop_of_path he.memLp hL hX hY, fun s t hst => ?_⟩
  have key (F : Lp ℝ 2 P) (hF : inner ℝ (e' t) F = 0) : ∫ ω, e t ω*F ω ∂P = 0 := by
    rw [← hF, ← inner_toLp (he.memLp t) (Lp.memLp F), Lp.toLp_coeFn]
  exact ⟨key _ (filter_orth hw s1 t s hst), fun i => key _ (filter_orth hw (s2 i) t s hst)⟩

/-- **Necessity.** A stationary solution whose shocks have positive variance and are news exists only if the
characteristic function has no zero in the closed unit disk. Contributions may have any sign. -/
theorem noZero_of_stationary [IsProbabilityMeasure P] (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1) {v : ℝ}
    (hv : 0 < v) {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ c (fun i => 1-r i) a 1 e x y) (hn : ShocksAreNews P e x y) (z : ℂ)
    (hz : ‖z‖ ≤ 1) : charFn a (fun i => c i*(1-r i)) r z ≠ 0 := by
  intro h0
  have hz0 : z ≠ 0 := by rintro rfl; unfold charFn at h0; simp at h0
  set l : ℂ := z⁻¹
  have hl : 1 ≤ ‖l‖ := by rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
  have hl0 : l ≠ 0 := inv_ne_zero hz0
  have hd (i : ι) : l-r i ≠ 0 := by
    intro h1; rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_of_nonneg (hr i).1] at hl; linarith [(hr i).2]
  -- a left eigenvector of the transition
  let α : ℂ := a/l
  let β : ι → ℂ := fun i => (c i:ℂ)/(l-r i)
  have hroot : α+∑ i, β i*(1-r i) = 1 := by
    unfold charFn gainFn at h0
    have h1 : z*((a:ℂ)+∑ i, ((c i*(1-r i) : ℝ):ℂ)/(1-r i*z)) = 1 := (sub_eq_zero.mp h0).symm
    refine Eq.trans ?_ h1
    rw [mul_add, Finset.mul_sum]
    congr 1
    · simp only [α, l]; field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := one_sub_ne_zero' (hr i) hz
      have h3 : l-r i = (1-r i*z)/z := by simp only [l]; field_simp
      simp only [β]; rw [h3]; push_cast; field_simp
  obtain ⟨C, hCx, hCy⟩ := hp.bounded
  have mx := hp.memx
  have my (i : ι) (t : ℤ) : MemLp (y i t) 2 P := StationaryLoop.memy' hp i t
  let U : ℤ → Ω → ℂ := fun t ω => α*x t ω+∑ i, β i*y i t ω
  have hUm (t : ℤ) : MemLp (U t) 2 P :=
    ((mx t).ofReal.const_mul α).add (memLp_finsetSum _ fun i _ => (my i t).ofReal.const_mul (β i))
  have hstep (t : ℤ) : ∀ᵐ ω ∂P, U (t+1) ω = l*U t ω+e (t+1) ω := by
    have hmem : ∀ᵐ ω ∂P, ∀ i, y i (t+1) ω = (1-(1-r i))*y i t ω+(1-r i)*x (t+1) ω := by
      rw [ae_all_iff]; exact fun i => hp.memory i (Finset.mem_univ i) t
    filter_upwards [hp.price t, hmem] with ω h1 h2
    have h3 : U (t+1) ω = (α+∑ i, β i*(1-r i))*x (t+1) ω+∑ i, β i*r i*y i t ω := by
      simp only [U, add_mul, Finset.sum_mul, add_assoc]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2 i]; push_cast; ring
    rw [h3, hroot, one_mul, h1]
    simp only [U, mul_add, Finset.mul_sum, one_mul]
    push_cast
    have h4 : l*(α*x t ω) = a*x t ω := by simp only [α]; field_simp
    have h5 : ∑ i, l*(β i*y i t ω) = ∑ i, (c i:ℂ)*y i t ω+∑ i, β i*r i*y i t ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hd i; simp only [β]; field_simp; ring
    rw [h4, h5]; ring
  -- second moments
  let N : ℤ → ℝ := fun t => ∫ ω, ‖U t ω‖^2 ∂P
  have hcross (t : ℤ) : ∫ ω, e (t+1) ω*(l*U t ω).re ∂P = 0 := by
    have h1 : (fun ω => e (t+1) ω*(l*U t ω).re) =
        fun ω => (l*α).re*(e (t+1) ω*x t ω)+∑ i, (l*β i).re*(e (t+1) ω*y i t ω) := by
      funext ω
      have : (l*U t ω).re = (l*α).re*x t ω+∑ i, (l*β i).re*y i t ω := by
        simp only [U, mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum, ← mul_assoc, Complex.re_mul_ofReal]
      rw [this, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have i1 : Integrable (fun ω => e (t+1) ω*x t ω) P := (he.memLp _).integrable_mul (mx t)
    have i2 (i : ι) : Integrable (fun ω => e (t+1) ω*y i t ω) P := (he.memLp _).integrable_mul (my i t)
    rw [h1, integral_add (i1.const_mul _) (integrable_finsetSum _ fun i _ => (i2 i).const_mul _),
      integral_finsetSum _ fun i _ => (i2 i).const_mul _, integral_const_mul, (hn t (t+1) (by omega)).1, mul_zero,
      zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hn t (t+1) (by omega)).2 i, mul_zero]
  have hN (t : ℤ) : N (t+1) = ‖l‖^2*N t+v := by
    have h1 : ∀ᵐ ω ∂P, ‖U (t+1) ω‖^2 = ‖l‖^2*‖U t ω‖^2+2*(e (t+1) ω*(l*U t ω).re)+e (t+1) ω*e (t+1) ω := by
      filter_upwards [hstep t] with ω h2
      rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.conj_ofReal, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      ring
    have i1 : Integrable (fun ω => ‖U t ω‖^2) P := (hUm t).norm.integrable_sq
    have i3 : Integrable (fun ω => e (t+1) ω*e (t+1) ω) P := (he.memLp _).integrable_mul (he.memLp _)
    have i2 : Integrable (fun ω => e (t+1) ω*(l*U t ω).re) P :=
      (he.memLp _).integrable_mul ((hUm t).const_mul l).re
    simp only [N]
    have i12 : Integrable (fun ω => ‖l‖^2*‖U t ω‖^2+2*(e (t+1) ω*(l*U t ω).re)) P :=
      (i1.const_mul _).add (i2.const_mul _)
    rw [integral_congr_ae h1, integral_add i12 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, hcross, he.cov,
      ite_eq_left rfl]
    ring
  have hN0 (t : ℤ) : 0 ≤ N t := integral_nonneg fun ω => sq_nonneg _
  have hgrow (n : ℕ) : (n:ℝ)*v ≤ N n := by
    induction n with
    | zero => simpa using hN0 0
    | succ n ih =>
      have h1 := hN n
      have h2 : N n ≤ ‖l‖^2*N n := le_mul_of_one_le_left (hN0 _) (one_le_pow₀ hl)
      push_cast; rw [h1]; linarith
  -- the second moments are bounded
  obtain ⟨D, hD⟩ : ∃ D, ∀ t, N t ≤ D := by
    refine ⟨2*‖α‖^2*C+2*(∑ i, ‖β i‖^2)*∑ _i : ι, C, fun t => ?_⟩
    have hpt (ω : Ω) : ‖U t ω‖^2 ≤ 2*‖α‖^2*x t ω^2+2*(∑ i, ‖β i‖^2)*∑ i, y i t ω^2 := by
      have e1 : ‖U t ω‖ ≤ ‖α‖*|x t ω|+∑ i, ‖β i‖*|y i t ω| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have e2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖β i‖) fun i => |y i t ω|
      simp only [sq_abs] at e2
      have e3 := pow_le_pow_left₀ (norm_nonneg _) e1 2
      have e4 : (‖α‖*|x t ω|)^2 = ‖α‖^2*x t ω^2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖α‖*|x t ω|-∑ i, ‖β i‖*|y i t ω|)]
    have i1 : Integrable (fun ω => 2*‖α‖^2*x t ω^2) P := (mx t).integrable_sq.const_mul _
    have i2 : Integrable (fun ω => ∑ i, y i t ω^2) P := integrable_finsetSum _ fun i _ => (my i t).integrable_sq
    calc N t ≤ ∫ ω, 2*‖α‖^2*x t ω^2+2*(∑ i, ‖β i‖^2)*∑ i, y i t ω^2 ∂P :=
          integral_mono (hUm t).norm.integrable_sq (i1.add (i2.const_mul _)) hpt
      _ = 2*‖α‖^2*(∫ ω, x t ω^2 ∂P)+2*(∑ i, ‖β i‖^2)*∑ i, ∫ ω, y i t ω^2 ∂P := by
          rw [integral_add i1 (i2.const_mul _), integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun i _ => (my i t).integrable_sq]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hCx t) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hCy i hi t)
            (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  obtain ⟨n, hn'⟩ := exists_nat_gt (D/v)
  rw [div_lt_iff₀ hv] at hn'
  linarith [hgrow n, hD n]

/-- **The small-gain condition**: if `|g| < 1` on the unit circle, then for every cut `θ ∈ [0, 1]` of all flows the
characteristic function has no zero in the closed disk. -/
theorem noZero_of_smallGain (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) (w r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖gainFn a w r z‖ < 1) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    charFn a (fun i => θ*w i) r z ≠ 0 := by
  have hg (z : ℂ) : gainFn a (fun i => θ*w i) r z = (1-θ)*a+θ*gainFn a w r z := by
    unfold gainFn
    rw [mul_add, Finset.mul_sum, ← add_assoc]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hcirc (z : ℂ) (hz : ‖z‖ = 1) : ‖gainFn a (fun i => θ*w i) r z‖ < 1 := by
    rw [hg]
    have h1 : ‖(1-θ:ℂ)*a‖ = (1-θ)*a := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by linarith [hθ.2]) ha.1)]
    have h2 : ‖(θ:ℂ)*gainFn a w r z‖ = θ*‖gainFn a w r z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h1, h2]
    have h3 := h z hz
    rcases hθ.1.eq_or_lt with h4 | h4
    · rw [← h4]; simpa using ha.2
    · have h5 : θ*‖gainFn a w r z‖ < θ*1 := mul_lt_mul_of_pos_left h3 h4
      have h6 : (1-θ)*a ≤ (1-θ)*1 := mul_le_mul_of_nonneg_left ha.2.le (by linarith [hθ.2])
      linarith
  have hdiff : DiffContOnCl ℂ (gainFn a (fun i => θ*w i) r) (Metric.ball 0 1) := by
    have hD : DifferentiableOn ℂ (gainFn a (fun i => θ*w i) r) (Metric.closedBall 0 1) := by
      unfold gainFn
      refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ => ?_)
      refine (differentiableOn_const _).div (by fun_prop) fun z hz => one_sub_ne_zero' (hr i) (by simpa using hz)
    exact hD.diffContOnCl_ball (by rfl)
  -- the maximum of the gain is attained on the circle
  obtain ⟨z1, hz1, hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    ((hdiff.continuousOn.mono (by
      rw [closure_ball (0:ℂ) one_ne_zero]; exact Metric.sphere_subset_closedBall)).norm)
  have hz1' : ‖z1‖ = 1 := by simpa using hz1
  have hdisk : ‖gainFn a (fun i => θ*w i) r z‖ ≤ ‖gainFn a (fun i => θ*w i) r z1‖ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff (fun u hu => ?_)
      (z := z) (by rw [closure_ball (0:ℂ) one_ne_zero]; simpa using hz)
    rw [frontier_ball (0:ℂ) one_ne_zero] at hu
    exact hmax hu
  intro h0
  unfold charFn at h0
  have h1 : ‖z*gainFn a (fun i => θ*w i) r z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul] at h1
  have h2 : ‖z‖*‖gainFn a (fun i => θ*w i) r z‖ ≤ 1*‖gainFn a (fun i => θ*w i) r z‖ :=
    mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  linarith [hcirc z1 hz1']

/-- With `a ∈ [0,1)`, a budget `a + ∑ c_i ≥ 1` gives a real zero of the characteristic function in `(0, 1]`. -/
theorem zero_of_budget (a : ℝ) (c r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1) (h : 1 ≤ a+∑ i, c i) :
    ∃ z ∈ Ioc (0:ℝ) 1, charFn a (fun i => c i*(1-r i)) r z = 0 := by
  let f : ℝ → ℝ := fun z => 1-z*(a+∑ i, c i*(1-r i)/(1-r i*z))
  have hne (i : ι) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 1-r i*z ≠ 0 := by
    have : r i*z < 1 := (mul_le_of_le_one_right (hr i).1 hz.2).trans_lt (hr i).2
    intro h; linarith
  have hf : ContinuousOn f (Icc 0 1) := by
    refine continuousOn_const.sub (continuousOn_id.mul (continuousOn_const.add
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.div (by fun_prop) fun z hz => hne i z hz)))
  have f0 : f 0 = 1 := by simp [f]
  have f1 : f 1 ≤ 0 := by
    have : ∑ i, c i*(1-r i)/(1-r i*1) = ∑ i, c i := Finset.sum_congr rfl fun i _ => by
      rw [mul_one, mul_div_assoc, div_self (by linarith [(hr i).2]), mul_one]
    simp only [f]; rw [this]; linarith
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' zero_le_one hf ⟨f1, by rw [f0]; exact zero_le_one⟩
  have hz0 : z ≠ 0 := by rintro rfl; rw [f0] at hfz; exact one_ne_zero hfz
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 hz0.symm, hz.2⟩, ?_⟩
  have : charFn a (fun i => c i*(1-r i)) r z = ((f z : ℝ):ℂ) := by
    unfold charFn gainFn; simp only [f]; push_cast; rfl
  rw [this, hfz, Complex.ofReal_zero]

end Signed

end Paper1Revision95D
