import PublicationRevision95d5

/-!
# Paper 1, Revision 95D, part 6: the stationary loop as a filter; Proposition T17.1(iii) and (iv)

* `loop_filters`: in a stationary solution of the loop with nonnegative contributions and budget below one, prices and
  signals are the causal filters of the shocks.
* `appendix_T17_1_iii`, `appendix_T17_1_iii_nonlinear`, `appendix_T17_1_iii_best`, `appendix_T17_1_iii_regression`: the
  correlation of the close with anything formed from the record up to the previous close.
* `appendix_T17_1_iv`: no bound on the budget.
* `minute_process_exists`: such a process exists.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap passive_ar_hasSum passive_ar_nonneg)
open Paper1Revision82 (StableTaps toLp_norm_le bounded_flow_unique)
open Paper1Revision84 (GaussianShocks)
open Paper1Revision85 (StationaryLoop LoopPath loopPath_exists)

section Process

variable {ι : Type*} [Fintype ι] {a κ : ℝ} {q r : ι → ℝ}

/-- A closed loop whose classes have nonnegative contributions `κ q_i` and whose budget is below one. -/
structure PositiveLoop (a κ : ℝ) (q r : ι → ℝ) : Prop where
  carry : 0 ≤ a
  weight : ∀ i, 0 ≤ κ*q i
  memory : ∀ i, r i ∈ Ico (0:ℝ) 1
  budget : a+κ*∑ i, q i < 1

theorem MinuteEconomy.positiveLoop (h : MinuteEconomy a κ q r) : PositiveLoop a κ q r :=
  ⟨h.carry, fun i => (h.weight i).le, h.memory, h.budget⟩

theorem exists_rate_bound (r : ι → ℝ) (h : ∀ i, r i ∈ Ico (0:ℝ) 1) : ∃ b < 1, ∀ i, r i ∈ Icc 0 b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, zero_lt_one, fun i => hι.elim i⟩
  · obtain ⟨i, hi⟩ := rmax_attained r
    exact ⟨rmax r, by rw [hi]; exact (h i).2, fun j => ⟨(h j).1, le_rmax r j⟩⟩

theorem PositiveLoop.stable (h : PositiveLoop a κ q r) :
    StableTaps (minuteTap a κ q r) (minuteResponse a κ q r) (1-(a+κ*∑ i, q i)) := by
  have hw (i : ι) : 0 ≤ κ*q i*(1-r i) := mul_nonneg (h.weight i) (by linarith [(h.memory i).2])
  have hs := passive_ar_hasSum Finset.univ (fun i => κ*q i*(1-r i)) r a 1 fun i _ =>
    ⟨⟨(h.memory i).1, (h.memory i).2.le⟩, (h.memory i).2⟩
  have hS : a+1*∑ i, κ*q i*(1-r i)/(1-r i) = a+κ*∑ i, q i := by
    rw [one_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => mul_div_cancel_right₀ _ (by linarith [(h.memory i).2])
  rw [hS, ← minuteTap_eq_unit] at hs
  have hnn (j : ℕ) : 0 ≤ minuteTap a κ q r j := by
    rw [minuteTap_eq_unit]
    exact passive_ar_nonneg _ _ _ _ _ h.carry zero_le_one (fun i _ => hw i) (fun i _ => (h.memory i).1) j
  have e1 : (fun j => ‖minuteTap a κ q r j‖) = minuteTap a κ q r := funext fun j => Real.norm_of_nonneg (hnn j)
  have hb := h.budget
  have s1 : Summable fun j => ‖minuteTap a κ q r j‖ := by rw [e1]; exact hs.summable
  have s2 : (∑' j, ‖minuteTap a κ q r j‖) ≤ 1-(1-(a+κ*∑ i, q i)) := by rw [e1, hs.tsum_eq]; linarith
  exact ⟨by linarith, s1, s2, Paper1Revision86.response_summable _ _ _ (by linarith) s1 s2 (causalInverse_zero _)
    (causalInverse_rec _), causalInverse_zero _, causalInverse_rec _⟩

theorem PositiveLoop.response_summable (h : PositiveLoop a κ q r) : Summable fun m => ‖minuteResponse a κ q r m‖ :=
  h.stable.response

theorem PositiveLoop.response_nonneg (h : PositiveLoop a κ q r) (m : ℕ) : 0 ≤ minuteResponse a κ q r m := by
  have hnn (j : ℕ) : 0 ≤ minuteTap a κ q r j := by
    rw [minuteTap_eq_unit]
    exact passive_ar_nonneg _ _ _ _ _ h.carry zero_le_one
      (fun i _ => mul_nonneg (h.weight i) (by linarith [(h.memory i).2])) (fun i _ => (h.memory i).1) j
  unfold minuteResponse
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [causalInverse_zero]; exact zero_le_one
    | succ m =>
      rw [causalInverse_rec]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn k) (ih (m-k) (by omega))

theorem PositiveLoop.response_convex (h : PositiveLoop a κ q r) (m : ℕ) :
    0 ≤ minuteResponse a κ q r m-2*minuteResponse a κ q r (m+1)+minuteResponse a κ q r (m+2) := by
  have h1 := hankel_nonneg a (fun i => κ*q i*(1-r i)) r h.carry
    (fun i => mul_nonneg (h.weight i) (by linarith [(h.memory i).2])) (fun i => (h.memory i).1) m 1 (-1)
  unfold minuteResponse
  rw [minuteTap_eq_unit]
  dsimp only at h1
  linarith

/-- The response of the smoothed price of a class with memory rate `ρ`. -/
noncomputable def smoothResponse (a κ : ℝ) (q r : ι → ℝ) (ρ : ℝ) : ℕ → ℝ :=
  conv (expWeights ρ) (minuteResponse a κ q r)

theorem PositiveLoop.smooth_summable (h : PositiveLoop a κ q r) (i : ι) :
    Summable fun m => ‖smoothResponse a κ q r (r i) m‖ :=
  conv_summable (expWeights_summable (h.memory i).1 (h.memory i).2) h.response_summable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Prices and signals are filters of the shocks.** -/
theorem loop_filters (h : PositiveLoop a κ q r) {e x : ℤ → E} {y : ι → ℤ → E}
    (hp : LoopPath Finset.univ q (fun i => 1-r i) a κ e x y) {K C : ℝ} (hK : ∀ t, ‖e t‖ ≤ K) (hx : ∀ t, ‖x t‖ ≤ C)
    (hy : ∀ i, ∀ t, ‖y i t‖ ≤ C) (t : ℤ) :
    x t = filt e (minuteResponse a κ q r) t ∧ ∀ i, y i t = filt e (smoothResponse a κ q r (r i)) t := by
  obtain ⟨b, hb1, hb⟩ := exists_rate_bound r h.memory
  have hst := h.stable
  have hφ : minuteTap a κ q r = passiveAR Finset.univ (fun i => q i*(1-r i)) (fun i => 1-(1-r i)) a κ := by
    unfold minuteTap; congr 1; funext i; ring
  rw [hφ] at hst
  have h1 (t : ℤ) : x t = filt e (minuteResponse a κ q r) t :=
    hp.eq_filter b _ K C C hb1 (fun i _ => by simpa using hb i) _ hst hK hx (fun i _ => hy i) t
  refine ⟨h1 t, fun i => ?_⟩
  have h2 := bounded_flow_unique (r i) (1-r i) C C (by
      rw [abs_of_nonneg (h.memory i).1]; exact (h.memory i).2) (fun t => y i (t-1)) x (fun t => hy i _) hx (fun t => by
        have := hp.memory i (Finset.mem_univ i) (t-1)
        simpa only [add_sub_cancel_right, sub_add_cancel, sub_sub_cancel] using this) t
  simp only [add_sub_cancel_right] at h2
  unfold smoothResponse
  rw [filt_conv hK h.response_summable (expWeights_summable (h.memory i).1 (h.memory i).2), h2]
  unfold filt expWeights
  refine tsum_congr fun k => ?_
  rw [h1]; rfl

end Process

/-! ### Proposition T17.1(iii) -/

section DailyRecord

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shocks with mean zero and variance `v` that are uncorrelated over time. -/
structure WhiteShocks (P : Measure Ω) (e : ℤ → Ω → ℝ) (v : ℝ) : Prop where
  memLp : ∀ t, MemLp (e t) 2 P
  mean : ∀ t, ∫ ω, e t ω ∂P = 0
  cov : ∀ s t, ∫ ω, e s ω*e t ω ∂P = if s = t then v else 0

theorem inner_toLp {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω*g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]; simp [mul_comm]

theorem WhiteShocks.whiteNoise {P : Measure Ω} {e : ℤ → Ω → ℝ} {v : ℝ} (h : WhiteShocks P e v) :
    WhiteNoise (fun t => (h.memLp t).toLp (e t)) v := fun s t => by rw [inner_toLp, h.cov]

/-- The squared correlation of two variables. -/
noncomputable def corrSq (P : Measure Ω) (X Z : Ω → ℝ) : ℝ := cov[X, Z; P] ^2/(Var[X; P]*Var[Z; P])

/-- The bound `R_n² = ∑_{m ≥ n} ψ_m²/∑_{m ≥ 0} ψ_m²`. -/
noncomputable def shareR2 {ι : Type*} [Fintype ι] (a κ : ℝ) (q r : ι → ℝ) (n : ℕ) : ℝ :=
  (∑' m, minuteResponse a κ q r (m+n)^2)/∑' m, minuteResponse a κ q r m^2

/-- The closed linear span in `L²` of the prices and signals up to date `T`. -/
noncomputable def recordSpace {ι : Type*} {P : Measure Ω} {x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}
    (hx : ∀ t, MemLp (x t) 2 P) (hy : ∀ i t, MemLp (y i t) 2 P) (T : ℤ) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ ({f | ∃ s ≤ T, f = (hx s).toLp (x s)} ∪ {f | ∃ i, ∃ s ≤ T, f = (hy i s).toLp (y i s)}))
    |>.topologicalClosure

variable {ι : Type*} [Fintype ι] {a κ v : ℝ} {q r : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}

theorem StationaryLoop.memy' (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (i : ι) (t : ℤ) :
    MemLp (y i t) 2 P := hp.memy i (Finset.mem_univ i) t

/-- A stationary solution of the loop as a path in `L²`, with the prices and signals themselves. -/
theorem loopPath_toLp {η : ι → ℝ} (hem : ∀ t, MemLp (e t) 2 P)
    (hp : StationaryLoop P Finset.univ q η a κ e x y) :
    LoopPath Finset.univ q η a κ (fun t => (hem t).toLp (e t)) (fun t => (hp.memx t).toLp (x t))
      (fun i t => (hp.memy i (Finset.mem_univ i) t).toLp (y i t)) := by
  have my (i : ι) (t : ℤ) : MemLp (y i t) 2 P := hp.memy i (Finset.mem_univ i) t
  constructor
  · intro t
    apply Lp.ext
    have hsum : ((∑ i, q i • (my i t).toLp (y i t) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω => ∑ i, q i*y i t ω := by
      have h1 := Lp.coeFn_fun_finsetSum Finset.univ (fun i => q i • (my i t).toLp (y i t))
      have h2 : ∀ᵐ ω ∂P, ∀ i, (q i • (my i t).toLp (y i t) : Lp ℝ 2 P) ω = q i*y i t ω := by
        rw [ae_all_iff]; intro i
        filter_upwards [Lp.coeFn_smul (q i) ((my i t).toLp (y i t)),
          (my i t).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, h4, smul_eq_mul]
      filter_upwards [h1, h2] with ω h3 h4
      rw [h3]; exact Finset.sum_congr rfl fun i _ => h4 i
    filter_upwards [hp.price t, (hp.memx (t+1)).coeFn_toLp, (hp.memx t).coeFn_toLp, (hem (t+1)).coeFn_toLp, hsum,
      Lp.coeFn_add (a • (hp.memx t).toLp (x t) + κ • ∑ i, q i • (my i t).toLp (y i t))
        ((hem (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • (hp.memx t).toLp (x t)) (κ • ∑ i, q i • (my i t).toLp (y i t)),
      Lp.coeFn_smul a ((hp.memx t).toLp (x t)),
      Lp.coeFn_smul κ (∑ i, q i • (my i t).toLp (y i t))] with ω e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e2, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e3, e4, e5, e1, smul_eq_mul,
      smul_eq_mul]
  · intro i _ t
    apply Lp.ext
    filter_upwards [hp.memory i (Finset.mem_univ i) t, (my i (t+1)).coeFn_toLp,
      (my i t).coeFn_toLp, (hp.memx (t+1)).coeFn_toLp,
      Lp.coeFn_add ((1-η i) • (my i t).toLp (y i t)) (η i • (hp.memx (t+1)).toLp (x (t+1))),
      Lp.coeFn_smul (1-η i) ((my i t).toLp (y i t)),
      Lp.coeFn_smul (η i) ((hp.memx (t+1)).toLp (x (t+1)))] with ω e1 e2 e3 e4 e5 e6 e7
    rw [e2, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, e3, e4, smul_eq_mul, smul_eq_mul, e1]

/-- The filter representation of a stationary record. -/
theorem stationary_filters (h : PositiveLoop a κ q r) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (t : ℤ) :
    (hp.memx t).toLp (x t) = filt (fun t => (he.memLp t).toLp (e t)) (minuteResponse a κ q r) t ∧
      ∀ i, (StationaryLoop.memy' hp i t).toLp (y i t) =
        filt (fun t => (he.memLp t).toLp (e t)) (smoothResponse a κ q r (r i)) t := by
  obtain ⟨C, hCx, hCy⟩ := hp.bounded
  have hL := loopPath_toLp he.memLp hp
  exact loop_filters h hL he.whiteNoise.norm_le (fun t => toLp_norm_le P _ _ C (hCx t))
    (fun i t => toLp_norm_le P _ _ C (hCy i (Finset.mem_univ i) t)) t

/-- A variable whose covariance with every shock after date `T` is zero. -/
def BlindAfter (P : Measure Ω) (e : ℤ → Ω → ℝ) (Z : Ω → ℝ) (T : ℤ) : Prop := ∀ s, T < s → cov[e s, Z; P] = 0

theorem filter_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {e : ℤ → E} {v : ℝ}
    (he : WhiteNoise e v) {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (s t : ℤ) (hst : t < s) :
    inner ℝ (e s) (filt e h t) = 0 := by
  unfold filt
  rw [inner_tsum_right _ (filt_summable he.norm_le hh t)]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  rw [inner_smul_right, he, ite_eq_right (by omega), mul_zero]

/-- The main bound: a variable uncorrelated with the shocks of the last `n` periods. -/
theorem corr_bound [Nonempty ι] (h : MinuteEconomy a κ q r) (hv : 0 < v) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (t : ℤ) (n : ℕ) (Z : Ω → ℝ) (hZ : MemLp Z 2 P)
    (hvar : 0 < Var[Z; P]) (hblind : BlindAfter P e Z (t-n)) : corrSq P (x t) Z ≤ shareR2 a κ q r n := by
  have hl := h.positiveLoop
  set ψ := minuteResponse a κ q r
  have hψ := hl.response_summable
  set e' : ℤ → Lp ℝ 2 P := fun t => (he.memLp t).toLp (e t)
  have hw : WhiteNoise e' v := he.whiteNoise
  have hX := (stationary_filters hl he hp t).1
  have hψn : Summable fun m => ‖ψ (m+n)‖ := (summable_nat_add_iff n).mpr hψ
  -- split the price
  set Pd := filt e' (fun m => ψ (m+n)) (t-n)
  have hsplit : filt e' ψ t = ∑ m ∈ Finset.range n, ψ m • e' (t-m)+Pd := by
    unfold filt Pd filt
    rw [← (filt_summable hw.norm_le hψ t).sum_add_tsum_nat_add n]
    congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; omega
  have hmean : ∫ ω, x t ω ∂P = 0 := by
    have h1 : inner ℝ ((memLp_const (1:ℝ)).toLp fun _ : Ω => (1:ℝ) : Lp ℝ 2 P) ((hp.memx t).toLp (x t)) = 0 := by
      rw [hX]; unfold filt
      rw [inner_tsum_right _ (filt_summable hw.norm_le hψ t)]
      refine (tsum_congr fun m => ?_).trans tsum_zero
      rw [inner_smul_right, inner_toLp]; simp [he.mean]
    rw [inner_toLp] at h1; simpa using h1
  set Z' : Ω → ℝ := fun ω => Z ω-∫ ω, Z ω ∂P
  have hZ' : MemLp Z' 2 P := hZ.sub (memLp_const _)
  have hcovZ (f : Ω → ℝ) (hf : MemLp f 2 P) (hf0 : ∫ ω, f ω ∂P = 0) :
      cov[f, Z; P] = inner ℝ (hf.toLp f) (hZ'.toLp Z') := by
    rw [inner_toLp, covariance]; simp only [hf0, sub_zero]; rfl
  have hvarZ : Var[Z; P] = ‖hZ'.toLp Z'‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp, variance_eq_integral hZ.aestronglyMeasurable.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Z', pow_two])
  have hvarX : Var[x t; P] = v*∑' m, ψ m^2 := by
    rw [variance_eq_integral (hp.memx t).aestronglyMeasurable.aemeasurable, hmean]
    have h1 : inner ℝ ((hp.memx t).toLp (x t)) ((hp.memx t).toLp (x t)) = v*∑' m, ψ m^2 := by
      rw [hX]
      have := inner_filt hw hψ hψ t 0
      simp only [Nat.cast_zero, add_zero] at this
      rw [this]; congr 1; exact tsum_congr fun m => (pow_two _).symm
    rw [← h1, inner_toLp]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [sub_zero, pow_two])
  have horth (s : ℤ) (hs : t-n < s) : inner ℝ (e' s) (hZ'.toLp Z') = 0 := by
    rw [← hcovZ (e s) (he.memLp s) (he.mean s)]; exact hblind s hs
  have hcov : cov[x t, Z; P] = inner ℝ Pd (hZ'.toLp Z') := by
    rw [hcovZ _ (hp.memx t) hmean, hX, hsplit, inner_add_left, sum_inner]
    rw [Finset.sum_eq_zero, zero_add]
    intro m hm
    have := Finset.mem_range.mp hm
    rw [inner_smul_left, horth _ (by omega), mul_zero]
  have hPd : ‖Pd‖^2 = v*∑' m, ψ (m+n)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have := inner_filt hw hψn hψn (t-n) 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]; congr 1; exact tsum_congr fun m => (pow_two _).symm
  have hsq : Summable fun m => ψ m^2 := by
    have := summable_shift_mul hψ hψ 0
    refine this.congr fun m => ?_; rw [add_zero, pow_two]
  have hden : 0 < ∑' m, ψ m^2 := hsq.tsum_pos (fun m => sq_nonneg _) 0 (by have := h.response_pos 0; positivity)
  unfold corrSq shareR2
  rw [hcov, hvarX, div_le_div_iff₀ (mul_pos (mul_pos hv hden) hvar) hden]
  have hcs : (inner ℝ Pd (hZ'.toLp Z'))^2 ≤ ‖Pd‖^2*‖hZ'.toLp Z'‖^2 := by
    rw [← mul_pow]; exact sq_le_sq' (by
      have := abs_real_inner_le_norm Pd (hZ'.toLp Z'); rw [abs_le] at this; linarith [this.1])
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [← hvarZ, hPd] at hcs
  calc _ ≤ (v*∑' m, ψ (m+n)^2*1)*Var[Z; P]*∑' m, ψ m^2 := by
        simp only [mul_one]; exact mul_le_mul_of_nonneg_right hcs hden.le
    _ = _ := by simp only [mul_one]; ring

/-- A variable in the closed linear span of the record has mean zero and is uncorrelated with later shocks. -/
theorem recordSpace_blind (h : PositiveLoop a κ q r) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (T : ℤ) (Z : Ω → ℝ) (hZ : MemLp Z 2 P)
    (hmem : hZ.toLp Z ∈ recordSpace hp.memx (StationaryLoop.memy' hp) T) : BlindAfter P e Z T := by
  intro s hs
  have h1 : recordSpace hp.memx (StationaryLoop.memy' hp) T ≤
      (LinearMap.ker (innerSL ℝ ((he.memLp s).toLp (e s))).toLinearMap) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker (innerSL ℝ ((he.memLp s).toLp (e s))))
    rintro f (⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩)
    · rw [(stationary_filters h he hp u).1]
      exact filter_orth he.whiteNoise h.response_summable s u (by omega)
    · rw [(stationary_filters h he hp u).2 i]
      exact filter_orth he.whiteNoise (h.smooth_summable i) s u (by omega)
  have h2 : inner ℝ ((he.memLp s).toLp (e s)) (hZ.toLp Z) = 0 := h1 hmem
  rw [inner_toLp] at h2
  rw [covariance_eq_sub (he.memLp s) hZ, he.mean s, zero_mul, sub_zero]; exact h2

theorem shareR2_le [Nonempty ι] (h : MinuteEconomy a κ q r) (ρ : ℝ) (hρ : ρ ∈ Ioo (rmax r) 1)
    (hG : gainAt a κ q r ρ = 1) (n : ℕ) : shareR2 a κ q r n ≤ ρ^(2*n)/(1-ρ^2) := by
  set ψ := minuteResponse a κ q r
  have hb := (appendix_T17_1_ii h ρ hρ hG).1
  have hρ0 : 0 ≤ ρ := h.rmax_mem.1.trans hρ.1.le
  have hρ2 : ρ^2 < 1 := by nlinarith [hρ.2]
  have hg := hasSum_geometric_of_lt_one (sq_nonneg ρ) hρ2
  have hsq : Summable fun m => ψ m^2 := by
    have := summable_shift_mul h.positiveLoop.response_summable h.positiveLoop.response_summable 0
    refine this.congr fun m => ?_; rw [add_zero, pow_two]
  have h1 : ∑' m, ψ (m+n)^2 ≤ ρ^(2*n)/(1-ρ^2) := by
    have h2 := hg.mul_left (ρ^(2*n))
    rw [← div_eq_mul_inv] at h2
    refine hasSum_le (fun m => ?_) ((summable_nat_add_iff n).mpr hsq).hasSum h2
    calc ψ (m+n)^2 ≤ (ρ^(m+n))^2 := pow_le_pow_left₀ (hb _).1 (hb _).2 2
      _ = _ := by ring
  have h3 : 1 ≤ ∑' m, ψ m^2 := by
    have := hsq.le_tsum 0 fun m _ => sq_nonneg _
    have h0 : ψ 0 = 1 := causalInverse_zero _
    rwa [h0, one_pow] at this
  unfold shareR2
  exact (div_le_self (tsum_nonneg fun _ => sq_nonneg _) h3).trans h1

/-- **Proposition T17.1(iii), linear functions of the record.** The day has `n` periods and closes at date `t`. For
every `Z` of positive variance in the closed linear span of the prices and signals up to the previous close,
`Corr(X, Z)² ≤ R_n² ≤ ρ^{2n}/(1 - ρ²)`. The shocks are only assumed uncorrelated. -/
theorem appendix_T17_1_iii [Nonempty ι] (h : MinuteEconomy a κ q r) (hv : 0 < v) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (ρ : ℝ) (hρ : ρ ∈ Ioo (rmax r) 1)
    (hG : gainAt a κ q r ρ = 1) (t : ℤ) (n : ℕ) (Z : Ω → ℝ) (hZ : MemLp Z 2 P) (hvar : 0 < Var[Z; P])
    (hmem : hZ.toLp Z ∈ recordSpace hp.memx (StationaryLoop.memy' hp) (t-n)) :
    corrSq P (x t) Z ≤ shareR2 a κ q r n ∧ shareR2 a κ q r n ≤ ρ^(2*n)/(1-ρ^2) :=
  ⟨corr_bound h hv he hp t n Z hZ hvar (recordSpace_blind h.positiveLoop he hp _ Z hZ hmem), shareR2_le h ρ hρ hG n⟩

end DailyRecord

end Paper1Revision95D
