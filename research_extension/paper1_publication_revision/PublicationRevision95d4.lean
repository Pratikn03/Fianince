import PublicationRevision88a
import PublicationRevision86

/-!
# Paper 1, Revision 95D, part 4: the impulse response of a positive closed loop

Facts about the loop of main-text (1) with nonnegative weights that Propositions T15.1 and T17.1 need.

* `hankel_nonneg`: the impulse response `ψ` is the moment sequence of a positive semidefinite operator; hence it is
  log-convex (`response_logConvex`) and convex (`response_convex`).
* `filt`, `filt_conv`, `inner_filt`: linear filters of orthogonal shocks in a Hilbert space.
* `autocorrelation_mono`: adding nonnegative feedback never lowers the first autocorrelation of an exponentially
  smoothed price.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap)

/-! ### The response as a moment sequence -/

section Hankel

variable {ι : Type*} [Fintype ι]

/-- One step of the symmetric realization of the loop with persistence `a`, weights `W` and memory rates `r`. -/
noncomputable def symStep (a : ℝ) (W r : ι → ℝ) (u : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  ((a+∑ i, W i)*u.1+∑ i, Real.sqrt (W i)*Real.sqrt (r i)*u.2 i,
    fun i => Real.sqrt (W i)*Real.sqrt (r i)*u.1+r i*u.2 i)

/-- The inner product of two states. -/
noncomputable def pairing (u v : ℝ × (ι → ℝ)) : ℝ := u.1*v.1+∑ i, u.2 i*v.2 i

theorem pairing_comm (u v : ℝ × (ι → ℝ)) : pairing u v = pairing v u := by
  unfold pairing; congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem pairing_lin (s t : ℝ) (u u' v : ℝ × (ι → ℝ)) :
    pairing (s • u+t • u') v = s*pairing u v+t*pairing u' v := by
  unfold pairing
  have h : ∑ i, (s • u+t • u').2 i*v.2 i = s*∑ i, u.2 i*v.2 i+t*∑ i, u'.2 i*v.2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring

theorem pairing_symStep (a : ℝ) (W r : ι → ℝ) (u v : ℝ × (ι → ℝ)) :
    pairing (symStep a W r u) v = pairing u (symStep a W r v) := by
  unfold pairing symStep
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ i, Real.sqrt (W i)*Real.sqrt (r i)*u.2 i*v.1 = ∑ i, u.2 i*(Real.sqrt (W i)*Real.sqrt (r i)*v.1) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, Real.sqrt (W i)*Real.sqrt (r i)*u.1*v.2 i = ∑ i, u.1*(Real.sqrt (W i)*Real.sqrt (r i)*v.2 i) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, r i*u.2 i*v.2 i = ∑ i, u.2 i*(r i*v.2 i) := Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, W i*u.1*v.1 = ∑ i, u.1*(W i*v.1) := Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, h4]; ring

theorem pairing_step_nonneg (a : ℝ) (W r : ι → ℝ) (ha : 0 ≤ a) (hW : ∀ i, 0 ≤ W i) (hr : ∀ i, 0 ≤ r i)
    (u : ℝ × (ι → ℝ)) : 0 ≤ pairing u (symStep a W r u) := by
  have h : pairing u (symStep a W r u) = a*u.1^2+∑ i, (Real.sqrt (W i)*u.1+Real.sqrt (r i)*u.2 i)^2 := by
    have h1 : ∀ i, (Real.sqrt (W i)*u.1+Real.sqrt (r i)*u.2 i)^2 =
        u.1*(W i*u.1)+u.1*(Real.sqrt (W i)*Real.sqrt (r i)*u.2 i)+
          u.2 i*(Real.sqrt (W i)*Real.sqrt (r i)*u.1)+u.2 i*(r i*u.2 i) := fun i => by
      have e1 := Real.mul_self_sqrt (hW i)
      have e2 := Real.mul_self_sqrt (hr i)
      linear_combination u.1^2*e1+(u.2 i)^2*e2
    simp only [h1, Finset.sum_add_distrib]
    unfold pairing symStep
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [h]
  exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The state `n` steps after a unit shock. -/
noncomputable def symState (a : ℝ) (W r : ι → ℝ) (n : ℕ) : ℝ × (ι → ℝ) := (symStep a W r)^[n] (1, 0)

theorem symState_succ (a : ℝ) (W r : ι → ℝ) (n : ℕ) :
    symState a W r (n+1) = symStep a W r (symState a W r n) := Function.iterate_succ_apply' _ _ _

theorem pairing_symState (a : ℝ) (W r : ι → ℝ) (m n : ℕ) :
    pairing (symState a W r m) (symState a W r n) = (symState a W r (m+n)).1 := by
  induction m generalizing n with
  | zero => rw [zero_add]; unfold pairing; simp [symState]
  | succ m ih => rw [symState_succ, pairing_symStep, ← symState_succ, ih]; congr 2; omega

/-- The first coordinate of the state is the impulse response of the loop. -/
theorem symState_response (a : ℝ) (W r : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hr : ∀ i, 0 ≤ r i) (n : ℕ) :
    (symState a W r n).1 = causalInverse (passiveAR Finset.univ W r a 1) n := by
  set φ := passiveAR Finset.univ W r a 1
  have hs (n : ℕ) : ∀ i, ∑ k ∈ Finset.range (n+1), W i*r i^k*(symState a W r (n-k)).1 =
      W i*(symState a W r n).1+Real.sqrt (W i)*Real.sqrt (r i)*(symState a W r n).2 i := by
    induction n with
    | zero => intro i; simp [symState]
    | succ n ih =>
      intro i
      rw [Finset.sum_range_succ']
      have h1 : ∑ k ∈ Finset.range (n+1), W i*r i^(k+1)*(symState a W r (n+1-(k+1))).1 =
          r i*∑ k ∈ Finset.range (n+1), W i*r i^k*(symState a W r (n-k)).1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right]; ring
      rw [h1, ih i]
      have h2 : (symState a W r (n+1)).2 i =
          Real.sqrt (W i)*Real.sqrt (r i)*(symState a W r n).1+r i*(symState a W r n).2 i := by
        rw [symState_succ]; rfl
      rw [h2]
      have e1 := Real.mul_self_sqrt (hW i)
      have e2 := Real.mul_self_sqrt (hr i)
      simp only [pow_zero, mul_one, Nat.sub_zero]
      linear_combination -(Real.sqrt (r i)*Real.sqrt (r i)*(symState a W r n).1)*e1-
        W i*(symState a W r n).1*e2
  have hstep (n : ℕ) : (symState a W r (n+1)).1 =
      ∑ k ∈ Finset.range (n+1), φ k*(symState a W r (n-k)).1 := by
    have h1 : (symState a W r (n+1)).1 = a*(symState a W r n).1+
        ∑ i, (W i*(symState a W r n).1+Real.sqrt (W i)*Real.sqrt (r i)*(symState a W r n).2 i) := by
      rw [symState_succ, Finset.sum_add_distrib, ← Finset.sum_mul]
      change (a+∑ i, W i)*_+_ = _
      ring
    rw [h1, Finset.sum_congr rfl fun i _ => (hs n i).symm, Finset.sum_comm]
    have h2 : ∀ k ∈ Finset.range (n+1), φ k*(symState a W r (n-k)).1 =
        (if k = 0 then a*(symState a W r n).1 else 0)+∑ i, W i*r i^k*(symState a W r (n-k)).1 := fun k _ => by
      simp only [φ, passiveAR, kernelTap, one_mul, add_mul, Finset.sum_mul]
      by_cases h : k = 0
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    congr 1
    simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [causalInverse_zero]; rfl
    | succ n =>
      rw [hstep, causalInverse_rec]
      exact Finset.sum_congr rfl fun k _ => by rw [ih (n-k) (by omega)]

/-- **Positive semidefinite Hankel forms.** With nonnegative persistence, weights and memory rates the impulse response
satisfies `s² ψ_m + 2 s t ψ_{m+1} + t² ψ_{m+2} ≥ 0`. -/
theorem hankel_nonneg (a : ℝ) (W r : ι → ℝ) (ha : 0 ≤ a) (hW : ∀ i, 0 ≤ W i) (hr : ∀ i, 0 ≤ r i) (m : ℕ)
    (s t : ℝ) :
    let ψ := causalInverse (passiveAR Finset.univ W r a 1)
    0 ≤ s^2*ψ m+2*s*t*ψ (m+1)+t^2*ψ (m+2) := by
  intro ψ
  have hψ (n : ℕ) : ψ n = (symState a W r n).1 := (symState_response a W r hW hr n).symm
  let comb (n : ℕ) : ℝ × (ι → ℝ) := s • symState a W r n+t • symState a W r (n+1)
  have hbil (n k : ℕ) : pairing (comb n) (comb k) = s^2*ψ (n+k)+2*s*t*ψ (n+k+1)+t^2*ψ (n+k+2) := by
    have h1 : pairing (comb n) (comb k) = s*s*pairing (symState a W r n) (symState a W r k)+
        s*t*pairing (symState a W r n) (symState a W r (k+1))+
        t*s*pairing (symState a W r (n+1)) (symState a W r k)+
        t*t*pairing (symState a W r (n+1)) (symState a W r (k+1)) := by
      simp only [comb]
      rw [pairing_lin, pairing_comm (symState a W r n), pairing_comm (symState a W r (n+1)), pairing_lin, pairing_lin,
        pairing_comm (symState a W r k), pairing_comm (symState a W r k), pairing_comm (symState a W r (k+1)),
        pairing_comm (symState a W r (k+1))]
      ring
    rw [h1, pairing_symState, pairing_symState, pairing_symState, pairing_symState, hψ, hψ, hψ,
      show n+(k+1) = n+k+1 by ring, show n+1+k = n+k+1 by ring, show n+1+(k+1) = n+k+2 by ring]
    ring
  have hcomb (n : ℕ) : symStep a W r (comb n) = comb (n+1) := by
    simp only [comb, symState_succ]
    unfold symStep
    ext i
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have e (c : ℝ) (f g : ι → ℝ) : ∑ i, f i*(c*g i) = ∑ i, c*(f i*g i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e, e]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [show 2*n = n+n by ring, ← hbil]
    unfold pairing
    exact add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · rw [show 2*n+1 = n+(n+1) by ring, ← hbil, ← hcomb]
    exact pairing_step_nonneg a W r ha hW hr _

end Hankel

/-! ### Filters of orthogonal shocks -/

section Filters

/-- Convolution of two causal filters. -/
noncomputable def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), f k*g (n-k)

theorem mk_conv (f g : ℕ → ℝ) : PowerSeries.mk (conv f g) = PowerSeries.mk f*PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [conv]

theorem mk_injective {f g : ℕ → ℝ} (h : PowerSeries.mk f = PowerSeries.mk g) : f = g := by
  funext n; simpa using congrArg (PowerSeries.coeff n) h

theorem conv_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ conv f g n :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (hg _)

theorem conv_summable {f g : ℕ → ℝ} (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    Summable fun n => ‖conv f g n‖ := by
  have h := summable_norm_sum_mul_range_of_summable_norm hf hg
  exact h

/-- The generating function of the causal inverse. -/
theorem mk_causalInverse (φ : ℕ → ℝ) :
    (1-PowerSeries.X*PowerSeries.mk φ)*PowerSeries.mk (causalInverse φ) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, ← mk_conv]
  cases n with
  | zero => simp [causalInverse_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, causalInverse_rec]
    simp [conv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The causal filter `∑_m h_m e_{t-m}`. -/
noncomputable def filt (e : ℤ → E) (h : ℕ → ℝ) (t : ℤ) : E := ∑' m : ℕ, h m • e (t-m)

theorem inner_tsum_right (x : E) {f : ℕ → E} (hf : Summable f) : inner ℝ x (∑' n, f n) = ∑' n, inner ℝ x (f n) :=
  (innerSL ℝ x).map_tsum hf

theorem filt_summable {e : ℤ → E} {B : ℝ} (hB : ∀ t, ‖e t‖ ≤ B) {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (t : ℤ) :
    Summable fun m : ℕ => h m • e (t-m) :=
  Summable.of_norm_bounded (hh.mul_right B) fun m => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem filt_norm_le {e : ℤ → E} {B : ℝ} (hB : ∀ t, ‖e t‖ ≤ B) {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (t : ℤ) :
    ‖filt e h t‖ ≤ (∑' m, ‖h m‖)*B := by
  rw [← tsum_mul_right]
  exact tsum_of_norm_bounded (hh.mul_right B).hasSum fun m => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

/-- A filter of a filter is the filter of the convolution. -/
theorem filt_conv {e : ℤ → E} {B : ℝ} (hB : ∀ t, ‖e t‖ ≤ B) {h p : ℕ → ℝ} (hh : Summable fun m => ‖h m‖)
    (hp : Summable fun m => ‖p m‖) (t : ℤ) : filt e (conv p h) t = filt (filt e h) p t := by
  have hF : Summable fun z : ℕ × ℕ => (p z.1*h z.2) • e (t-(z.1+z.2:ℕ)) :=
    Summable.of_norm_bounded ((hp.mul_of_nonneg hh (fun _ => norm_nonneg _) fun _ => norm_nonneg _).mul_right B)
      fun z => by
        rw [norm_smul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have h1 : filt (filt e h) p t = ∑' z : ℕ × ℕ, (p z.1*h z.2) • e (t-(z.1+z.2:ℕ)) := by
    rw [hF.tsum_prod]
    refine tsum_congr fun l => ?_
    unfold filt
    rw [← (filt_summable hB hh (t-l)).tsum_const_smul]
    refine tsum_congr fun m => ?_
    rw [smul_smul]; congr 2; push_cast; omega
  rw [h1, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
    fun z : ℕ × ℕ => (p z.1*h z.2) • e (t-(z.1+z.2:ℕ))]
  have hG := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hF
  refine Eq.trans ?_ (hG.tsum_sigma' fun n => (hasSum_fintype _).summable).symm
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, Function.comp]
  rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) fun z : ℕ × ℕ => (p z.1*h z.2) • e (t-(z.1+z.2:ℕ))]
  have h3 : ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, (p z.1*h z.2) • e (t-(z.1+z.2:ℕ)) =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, (p z.1*h z.2) • e (t-(n:ℕ)) :=
    Finset.sum_congr rfl fun z hz => by rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hz]
  rw [h3, ← Finset.sum_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Orthogonal shocks with a common second moment. -/
def WhiteNoise (e : ℤ → E) (v : ℝ) : Prop := ∀ s t, inner ℝ (e s) (e t) = if s = t then v else 0

theorem WhiteNoise.norm_le {e : ℤ → E} {v : ℝ} (he : WhiteNoise e v) (t : ℤ) : ‖e t‖ ≤ Real.sqrt v := by
  have h := he t t
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The covariance of a filter of orthogonal shocks at lag `k`. -/
theorem inner_filt {e : ℤ → E} {v : ℝ} (he : WhiteNoise e v) {h g : ℕ → ℝ} (hh : Summable fun m => ‖h m‖)
    (hg : Summable fun m => ‖g m‖) (t : ℤ) (k : ℕ) :
    inner ℝ (filt e h t) (filt e g (t+k)) = v*∑' m, h m*g (m+k) := by
  have hsh := filt_summable he.norm_le hh t
  have hsg := filt_summable he.norm_le hg (t+k)
  have h1 (n : ℕ) : inner ℝ (e (t-n)) (filt e g (t+k)) = g (n+k)*v := by
    unfold filt
    rw [inner_tsum_right _ hsg]
    rw [tsum_eq_single (n+k)]
    · rw [inner_smul_right, he, ite_eq_left (by push_cast; ring)]
    · intro m hm
      rw [inner_smul_right, he, ite_eq_right, mul_zero]
      intro h; apply hm; have : (m:ℤ) = n+k := by linarith
      exact_mod_cast this
  have h2 : inner ℝ (filt e h t) (filt e g (t+k)) = ∑' n, inner ℝ (h n • e (t-n)) (filt e g (t+k)) := by
    rw [real_inner_comm, show filt e h t = ∑' n : ℕ, h n • e (t-n) from rfl, inner_tsum_right _ hsh]
    exact tsum_congr fun n => real_inner_comm _ _
  rw [h2, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [inner_smul_left, h1]; simp only [conj_trivial]; ring

/-- Positive averages of vectors with nonnegative inner products have a nonnegative inner product. -/
theorem inner_tsum_nonneg {A B : ℕ → E} {CA CB : ℝ} (hA : ∀ l, ‖A l‖ ≤ CA) (hB : ∀ l, ‖B l‖ ≤ CB) {p : ℕ → ℝ}
    (hp : Summable fun m => ‖p m‖) (hp0 : ∀ l, 0 ≤ p l) (h : ∀ l l', 0 ≤ inner ℝ (A l) (B l')) :
    0 ≤ inner ℝ (∑' l, p l • A l) (∑' l, p l • B l) := by
  have hs {Z : ℕ → E} {C : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ C) : Summable fun l => p l • Z l :=
    Summable.of_norm_bounded (hp.mul_right C) fun m => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hZ _) (norm_nonneg _)
  have h1 (l : ℕ) : 0 ≤ inner ℝ (A l) (∑' l, p l • B l) := by
    rw [inner_tsum_right _ (hs hB)]
    exact tsum_nonneg fun l' => by rw [inner_smul_right]; exact mul_nonneg (hp0 _) (h l l')
  rw [real_inner_comm, inner_tsum_right _ (hs hA)]
  exact tsum_nonneg fun l => by
    rw [inner_smul_right, real_inner_comm]; exact mul_nonneg (hp0 _) (h1 l)

end Filters

end Paper1Revision95D
