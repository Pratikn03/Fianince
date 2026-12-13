import PublicationRevision95d8

/-!
# Paper 1, Revision 95D, part 13: Proposition T17.1(iii), remaining clauses, and (iv)

* `minute_process_exists`: the stationary minute economy exists for any white shocks.
* `appendix_T17_1_iii_best`: equality for the best linear predictor.
* `appendix_T17_1_iii_nonlinear`: any function of the record when the shocks are independent.
* `appendix_T17_1_iii_regression`: regressions of the close on earlier closes and earlier daily flows.
* `appendix_T17_1_iv`: no bound on the budget.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision82 (toLp_norm_le)
open Paper1Revision85 (StationaryLoop LoopPath loopPath_exists)

section Rest

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {a κ v : ℝ} {q r : ι → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}

/-- **The stationary minute economy exists** for every sequence of white shocks. -/
theorem minute_process_exists (h : PositiveLoop a κ q r) (he : WhiteShocks P e v) :
    ∃ (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ), StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y := by
  obtain ⟨b, hb1, hb⟩ := exists_rate_bound r h.memory
  have hst := h.stable
  have hφ : minuteTap a κ q r = Paper1Revision40.passiveAR Finset.univ (fun i => q i*(1-r i))
      (fun i => 1-(1-r i)) a κ := by unfold minuteTap; congr 1; funext i; ring
  rw [hφ] at hst
  obtain ⟨x, y, hL, C, hx, hy⟩ := loopPath_exists Finset.univ q (fun i => 1-r i) a κ b _ _
    (fun t => (he.memLp t).toLp (e t)) hb1 (fun i _ => by simpa using hb i) _ hst he.whiteNoise.norm_le
  exact ⟨_, _, stationaryLoop_of_path he.memLp hL hx fun i => hy i (Finset.mem_univ i)⟩

/-- Prices and signals up to `T`, and every shock up to `T`, lie in the closed span of the record. -/
theorem recordSpace_mem (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (he : WhiteShocks P e v)
    (T : ℤ) : let R := recordSpace hp.memx (StationaryLoop.memy' hp) T
    (∀ s ≤ T, (hp.memx s).toLp (x s) ∈ R) ∧ (∀ i, ∀ s ≤ T, (StationaryLoop.memy' hp i s).toLp (y i s) ∈ R) ∧
      ∀ s ≤ T, (he.memLp s).toLp (e s) ∈ R := by
  intro R
  have h1 : ∀ s ≤ T, (hp.memx s).toLp (x s) ∈ R := fun s hs =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h2 : ∀ i, ∀ s ≤ T, (StationaryLoop.memy' hp i s).toLp (y i s) ∈ R := fun i s hs =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨i, s, hs, rfl⟩))
  refine ⟨h1, h2, fun s hs => ?_⟩
  have h3 := (loopPath_toLp he.memLp hp).price (s-1)
  rw [sub_add_cancel] at h3
  have h4 : (he.memLp s).toLp (e s) = (hp.memx s).toLp (x s)-(a • (hp.memx (s-1)).toLp (x (s-1))+
      κ • ∑ i, q i • (StationaryLoop.memy' hp i (s-1)).toLp (y i (s-1))) := by rw [h3]; abel
  rw [h4]
  exact sub_mem (h1 s hs) (add_mem (Submodule.smul_mem _ _ (h1 _ (by omega)))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h2 i _ (by omega)))))

/-- A variable of the closed span of the record has mean zero. -/
theorem recordSpace_mean (h : PositiveLoop a κ q r) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (T : ℤ) (F : Lp ℝ 2 P)
    (hF : F ∈ recordSpace hp.memx (StationaryLoop.memy' hp) T) : ∫ ω, F ω ∂P = 0 := by
  set one : Lp ℝ 2 P := (memLp_const (1:ℝ)).toLp fun _ : Ω => (1:ℝ)
  have hone (g : ℕ → ℝ) (hg : Summable fun m => ‖g m‖) (s : ℤ) :
      inner ℝ one (filt (fun t => (he.memLp t).toLp (e t)) g s) = 0 := by
    unfold filt
    rw [inner_tsum_right _ (filt_summable he.whiteNoise.norm_le hg s)]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    rw [inner_smul_right, inner_toLp]; simp [he.mean]
  have h1 : recordSpace hp.memx (StationaryLoop.memy' hp) T ≤ LinearMap.ker (innerSL ℝ one).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker (innerSL ℝ one))
    rintro f (⟨u, -, rfl⟩ | ⟨i, u, -, rfl⟩)
    · rw [(stationary_filters h he hp u).1]; exact hone _ h.response_summable u
    · rw [(stationary_filters h he hp u).2 i]; exact hone _ (h.smooth_summable i) u
  have h2 : inner ℝ one F = 0 := h1 hF
  rw [← Lp.toLp_coeFn F (Lp.memLp F), inner_toLp] at h2
  simpa using h2

/-- **Proposition T17.1(iii), equality.** The best linear predictor of the close from the record up to the previous
close (the orthogonal projection in `L²`) has positive variance and `Corr(X, Z)² = R_n²`. -/
theorem appendix_T17_1_iii_best [Nonempty ι] (h : MinuteEconomy a κ q r) (hv : 0 < v) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (t : ℤ) (n : ℕ) :
    ∃ Z ∈ recordSpace hp.memx (StationaryLoop.memy' hp) (t-n),
      (∀ W ∈ recordSpace hp.memx (StationaryLoop.memy' hp) (t-n), inner ℝ ((hp.memx t).toLp (x t)-Z) W = 0) ∧
      0 < Var[Z; P] ∧ corrSq P (x t) Z = shareR2 a κ q r n := by
  have hl := h.positiveLoop
  set ψ := minuteResponse a κ q r
  have hψ := hl.response_summable
  set e' : ℤ → Lp ℝ 2 P := fun t => (he.memLp t).toLp (e t)
  have hw : WhiteNoise e' v := he.whiteNoise
  have hψn : Summable fun m => ‖ψ (m+n)‖ := (summable_nat_add_iff n).mpr hψ
  set R := recordSpace hp.memx (StationaryLoop.memy' hp) (t-n)
  set Z := filt e' (fun m => ψ (m+n)) (t-n)
  have hX := (stationary_filters hl he hp t).1
  have hsplit : (hp.memx t).toLp (x t) = ∑ m ∈ Finset.range n, ψ m • e' (t-m)+Z := by
    rw [hX]; unfold Z filt
    rw [← (filt_summable hw.norm_le hψ t).sum_add_tsum_nat_add n]
    congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; omega
  have hZR : Z ∈ R := by
    have hs := (filt_summable hw.norm_le hψn (t-n)).hasSum
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs (Eventually.of_forall fun S => ?_)
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ((recordSpace_mem hp he (t-n)).2.2 _ (by omega))
  have horth (W : Lp ℝ 2 P) (hW : W ∈ R) : inner ℝ ((hp.memx t).toLp (x t)-Z) W = 0 := by
    have hb := recordSpace_blind hl he hp (t-n) W (Lp.memLp W) (by rw [Lp.toLp_coeFn]; exact hW)
    rw [hsplit, add_sub_cancel_right, sum_inner]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := hb (t-m) (by have := Finset.mem_range.mp hm; omega)
    rw [covariance_eq_sub (he.memLp _) (Lp.memLp W), he.mean, zero_mul, sub_zero] at h1
    rw [inner_smul_left]
    have h2 : inner ℝ (e' (t-m)) W = 0 := by
      rw [← h1, ← Lp.toLp_coeFn W (Lp.memLp W), inner_toLp]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp W).coeFn_toLp] with ω h3
      simp only [Pi.mul_apply]; rw [h3]
    rw [h2, mul_zero]
  have hZn : ‖Z‖^2 = v*∑' m, ψ (m+n)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have := inner_filt hw hψn hψn (t-n) 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]; congr 1; exact tsum_congr fun m => (pow_two _).symm
  have hXn : ‖(hp.memx t).toLp (x t)‖^2 = v*∑' m, ψ m^2 := by
    rw [hX, ← real_inner_self_eq_norm_sq]
    have := inner_filt hw hψ hψ t 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]; congr 1; exact tsum_congr fun m => (pow_two _).symm
  have hsq : Summable fun m => ψ m^2 := by
    have := summable_shift_mul hψ hψ 0
    refine this.congr fun m => ?_; rw [add_zero, pow_two]
  have hpos1 : 0 < ∑' m, ψ (m+n)^2 := ((summable_nat_add_iff n).mpr hsq).tsum_pos (fun m => sq_nonneg _) 0
    (by have := h.response_pos (0+n); positivity)
  have hpos2 : 0 < ∑' m, ψ m^2 := hsq.tsum_pos (fun m => sq_nonneg _) 0 (by have := h.response_pos 0; positivity)
  have hmZ := recordSpace_mean hl he hp (t-n) Z hZR
  have hmX : ∫ ω, x t ω ∂P = 0 := by
    have h1 := recordSpace_mean hl he hp t _ ((recordSpace_mem hp he t).1 t le_rfl)
    rw [← h1]; exact integral_congr_ae (hp.memx t).coeFn_toLp.symm
  have hVZ : Var[Z; P] = ‖Z‖^2 := by
    rw [variance_eq_integral (Lp.memLp Z).aestronglyMeasurable.aemeasurable, hmZ, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
  have hVX : Var[x t; P] = ‖(hp.memx t).toLp (x t)‖^2 := by
    rw [variance_eq_integral (hp.memx t).aestronglyMeasurable.aemeasurable, hmX, ← real_inner_self_eq_norm_sq,
      inner_toLp]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [sub_zero, pow_two])
  have hcov : cov[x t, Z; P] = ‖Z‖^2 := by
    rw [covariance_eq_sub (hp.memx t) (Lp.memLp Z), hmX, zero_mul, sub_zero]
    have h1 := horth Z hZR
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h1
    have h2 := inner_toLp (hp.memx t) (Lp.memLp Z)
    rw [Lp.toLp_coeFn] at h2
    rw [← h1, h2]; rfl
  refine ⟨Z, hZR, horth, by rw [hVZ, hZn]; positivity, ?_⟩
  unfold corrSq shareR2
  rw [hcov, hVX, hVZ, hZn, hXn]
  change _ = (∑' m, ψ (m+n)^2)/∑' m, ψ m^2
  generalize (∑' m, ψ (m+n)^2) = B at hpos1 ⊢
  generalize (∑' m, ψ m^2) = A at hpos2 ⊢
  field_simp

/-- A filter of vectors measurable with respect to a σ-algebra is measurable with respect to it. -/
theorem filt_info {Ω' : Type*} (m : MeasurableSpace Ω') [mΩ : MeasurableSpace Ω'] {Q : Measure Ω'} (hm : m ≤ mΩ)
    (E : ℤ → Lp ℝ 2 Q) {B : ℝ} (hB : ∀ t, ‖E t‖ ≤ B) (T : ℤ) (hE : ∀ u ≤ T, AEStronglyMeasurable[m] (E u) Q) {g : ℕ → ℝ}
    (hg : Summable fun k => ‖g k‖) (u : ℤ) (hu : u ≤ T) : AEStronglyMeasurable[m] (filt E g u : Lp ℝ 2 Q) Q := by
  have hcl : IsClosed {f : Lp ℝ 2 Q | AEStronglyMeasurable[m] f Q} := isClosed_aestronglyMeasurable hm
  refine hcl.mem_of_tendsto (filt_summable hB hg u).hasSum (Eventually.of_forall fun S => ?_)
  have h1 (k : ℕ) : AEStronglyMeasurable[m] (g k • E (u-k) : Lp ℝ 2 Q) Q :=
    ((hE (u-k) (by omega)).const_smul (g k)).congr (Lp.coeFn_smul _ _).symm
  change AEStronglyMeasurable[m] ((∑ k ∈ S, g k • E (u-k) : Lp ℝ 2 Q) : Ω' → ℝ) Q
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => 0, stronglyMeasurable_const, Lp.coeFn_zero _ _ _⟩
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact ((h1 k).add ih).congr (Lp.coeFn_add _ _).symm

/-- A centered variable independent of some information is uncorrelated with every function of variables that the
information determines. -/
theorem indep_info {Ω' J : Type*} [Countable J] (m : MeasurableSpace Ω') [mΩ : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] (hm : m ≤ mΩ) (f : J → Ω' → ℝ) (hf : ∀ j, AEStronglyMeasurable[m] (f j) Q)
    (φ : (J → ℝ) → ℝ)
    (hφ : Measurable φ) (ε : Ω' → ℝ) (hε : Measurable ε) (hmean : ∫ ω, ε ω ∂Q = 0)
    (hind : Indep (MeasurableSpace.comap ε inferInstance) m Q) : ∫ ω, ε ω*φ (fun j => f j ω) ∂Q = 0 := by
  let Z' : Ω' → ℝ := fun ω => φ fun j => (hf j).mk _ ω
  have hZ'm : Measurable[m] Z' := by
    have h1 : Measurable[m] fun ω (j : J) => (hf j).mk _ ω :=
      @Measurable.of_eval _ _ _ m _ _ fun j => (hf j).stronglyMeasurable_mk.measurable
    exact hφ.comp h1
  have hZZ' : ∀ᵐ ω ∂Q, φ (fun j => f j ω) = Z' ω := by
    have h1 : ∀ᵐ ω ∂Q, ∀ j, f j ω = (hf j).mk _ ω := ae_all_iff.mpr fun j => (hf j).ae_eq_mk
    filter_upwards [h1] with ω h2
    simp only [Z']; congr 1; exact funext h2
  have hindep : IndepFun ε Z' Q := indep_of_indep_of_le_right hind hZ'm.comap_le
  have h2 : ∫ ω, ε ω*φ (fun j => f j ω) ∂Q = ∫ ω, ε ω*Z' ω ∂Q :=
    integral_congr_ae (hZZ'.mono fun ω h3 => by dsimp only; rw [h3])
  rw [h2, hindep.integral_fun_mul_eq_mul_integral hε.aestronglyMeasurable
    (hZ'm.mono hm le_rfl).aestronglyMeasurable, hmean, zero_mul]

/-- The information in the shocks up to date `T`. -/
@[instance_reducible] def shockInfo (e : ℤ → Ω → ℝ) (T : ℤ) : MeasurableSpace Ω :=
  ⨆ u ∈ {u : ℤ | u ≤ T}, MeasurableSpace.comap (e u) inferInstance

/-- **Proposition T17.1(iii), any function of the record.** With independent shocks, let `Z` have finite positive
variance and be a measurable function `φ` of the prices and signals at the dates up to the previous close. Then
`Corr(X, Z)² ≤ R_n² ≤ ρ^{2n}/(1-ρ²)`. -/
theorem appendix_T17_1_iii_nonlinear [Nonempty ι] (h : MinuteEconomy a κ q r) (hv : 0 < v) (he : WhiteShocks P e v)
    (hem : ∀ t, Measurable (e t)) (hind : iIndepFun e P)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (ρ : ℝ) (hρ : ρ ∈ Ioo (rmax r) 1)
    (hG : gainAt a κ q r ρ = 1) (t : ℤ) (n : ℕ) (φ : ({s : ℤ // s ≤ t-n} × Option ι → ℝ) → ℝ) (hφ : Measurable φ)
    (Z : Ω → ℝ) (hZeq : ∀ ω, Z ω = φ fun j => j.2.elim (x j.1 ω) fun i => y i j.1 ω) (hZ : MemLp Z 2 P)
    (hvar : 0 < Var[Z; P]) :
    corrSq P (x t) Z ≤ shareR2 a κ q r n ∧ shareR2 a κ q r n ≤ ρ^(2*n)/(1-ρ^2) := by
  refine ⟨corr_bound h hv he hp t n Z hZ hvar fun s hs => ?_, shareR2_le h ρ hρ hG n⟩
  have hl := h.positiveLoop
  have hm : shockInfo e (t-(n:ℤ)) ≤ ‹MeasurableSpace Ω› := iSup₂_le fun u _ => (hem u).comap_le
  have hE (u : ℤ) (hu : u ≤ (t-(n:ℤ))) :
      AEStronglyMeasurable[shockInfo e (t-(n:ℤ))] ((he.memLp u).toLp (e u) : Lp ℝ 2 P) P := by
    have h2 : Measurable[shockInfo e (t-(n:ℤ))] (e u) :=
      (comap_measurable (e u)).mono (le_iSup₂_of_le u hu le_rfl) le_rfl
    exact ⟨e u, h2.stronglyMeasurable, (he.memLp u).coeFn_toLp⟩
  have hfilt (g : ℕ → ℝ) (hg : Summable fun k => ‖g k‖) (u : ℤ) (hu : u ≤ (t-(n:ℤ))) :=
    filt_info (shockInfo e (t-(n:ℤ))) hm (fun t => (he.memLp t).toLp (e t)) he.whiteNoise.norm_le (t-(n:ℤ)) hE hg u hu
  have hrec (j : {s : ℤ // s ≤ (t-(n:ℤ))} × Option ι) :
      AEStronglyMeasurable[shockInfo e (t-(n:ℤ))] (fun ω => j.2.elim (x j.1 ω) fun i => y i j.1 ω) P := by
    obtain ⟨⟨u, hu⟩, o⟩ := j
    cases o with
    | none =>
      have h1 := hfilt _ hl.response_summable u hu
      rw [← (stationary_filters hl he hp u).1] at h1
      exact h1.congr (hp.memx u).coeFn_toLp
    | some i =>
      have h1 := hfilt _ (hl.smooth_summable i) u hu
      rw [← (stationary_filters hl he hp u).2 i] at h1
      exact h1.congr (StationaryLoop.memy' hp i u).coeFn_toLp
  have hindep : Indep (MeasurableSpace.comap (e s) inferInstance) (shockInfo e (t-(n:ℤ))) P := by
    have h1 := indep_iSup_of_disjoint (fun u => (hem u).comap_le) hind (S := {s}) (T := {u : ℤ | u ≤ t-(n:ℤ)}) (by
      rw [Set.disjoint_singleton_left]; simp only [mem_ofPred_eq, not_le]; exact hs)
    rwa [iSup_singleton] at h1
  rw [covariance_eq_sub (he.memLp s) hZ, he.mean, zero_mul, sub_zero]
  have h2 := indep_info (shockInfo e (t-(n:ℤ))) hm _ hrec φ hφ (e s) (hem s) (he.mean s) hindep
  rw [← h2]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; rw [hZeq])

/-- **Proposition T17.1(iii), regressions.** `Z` is the fitted value of any regression of the close `X = x_t` on a
constant, on the closes of `D` earlier days and on the flows of every class over `D` earlier days, with any
coefficients; the flow of a class over the day that ends at date `c` is `∑_{l<n} q_i y_{i,c-l-1}`. Its squared
correlation with `X` is at most `R_n²`. -/
theorem appendix_T17_1_iii_regression [Nonempty ι] (h : MinuteEconomy a κ q r) (hv : 0 < v) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (t : ℤ) (n D : ℕ) (c0 : ℝ) (α : Fin D → ℝ)
    (β : ι → Fin D → ℝ) :
    let Z : Ω → ℝ := fun ω => (∑ d : Fin D, (α d*x (t-n*((d:ℕ)+1)) ω+∑ i, β i d*∑ l ∈ Finset.range n,
      q i*y i (t-n*((d:ℕ)+1)-l-1) ω))+c0
    0 < Var[Z; P] → corrSq P (x t) Z ≤ shareR2 a κ q r n := by
  intro Z hvar
  have hl := h.positiveLoop
  set T := t-(n:ℤ)
  have hT (d : Fin D) : t-n*((d:ℕ)+1) ≤ T := by
    have : (0:ℤ) ≤ n*(d:ℕ) := by positivity
    simp only [T]; linarith
  obtain ⟨m1, m2, -⟩ := recordSpace_mem hp he T
  let Z0 : Ω → ℝ := fun ω => ∑ d : Fin D, (α d*x (t-n*((d:ℕ)+1)) ω+∑ i, β i d*∑ l ∈ Finset.range n,
      q i*y i (t-n*((d:ℕ)+1)-l-1) ω)
  have hm3 (i : ι) (s : ℤ) : MemLp (y i s) 2 P := StationaryLoop.memy' hp i s
  -- each shock after `T` is uncorrelated with each regressor
  have hblindx (s u : ℤ) (hs : T < s) (hu : u ≤ T) : cov[e s, x u; P] = 0 :=
    recordSpace_blind hl he hp T (x u) (hp.memx u) (m1 u hu) s hs
  have hblindy (i : ι) (s u : ℤ) (hs : T < s) (hu : u ≤ T) : cov[e s, y i u; P] = 0 :=
    recordSpace_blind hl he hp T (y i u) (hm3 i u) (m2 i u hu) s hs
  have hZ0 : MemLp Z0 2 P := memLp_finsetSum _ fun d _ => ((hp.memx _).const_mul _).add
    (memLp_finsetSum _ fun i _ => (memLp_finsetSum _ fun l _ => (hm3 i _).const_mul _).const_mul _)
  have hZ : MemLp Z 2 P := hZ0.add (memLp_const _)
  refine corr_bound h hv he hp t n Z hZ hvar fun s hs => ?_
  have hmean (f : Ω → ℝ) (hf : MemLp f 2 P) : cov[e s, f; P] = ∫ ω, e s ω*f ω ∂P := by
    rw [covariance_eq_sub (he.memLp s) hf, he.mean, zero_mul, sub_zero]; rfl
  have i0 (f : Ω → ℝ) (hf : MemLp f 2 P) : Integrable (fun ω => e s ω*f ω) P := (he.memLp s).integrable_mul hf
  have hZ0c : ∫ ω, e s ω*Z0 ω ∂P = 0 := by
    have e1 : (fun ω => e s ω*Z0 ω) = fun ω => ∑ d : Fin D, (α d*(e s ω*x (t-n*((d:ℕ)+1)) ω)+
        ∑ i, ∑ l ∈ Finset.range n, β i d*q i*(e s ω*y i (t-n*((d:ℕ)+1)-l-1) ω)) := by
      funext ω
      simp only [Z0, Finset.mul_sum, mul_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have j1 (d : Fin D) : Integrable (fun ω => α d*(e s ω*x (t-n*((d:ℕ)+1)) ω)) P := (i0 _ (hp.memx _)).const_mul _
    have j2 (d : Fin D) (i : ι) (l : ℕ) :
        Integrable (fun ω => β i d*q i*(e s ω*y i (t-n*((d:ℕ)+1)-l-1) ω)) P := (i0 _ (hm3 i _)).const_mul _
    have j3 (d : Fin D) : Integrable (fun ω => ∑ i, ∑ l ∈ Finset.range n,
        β i d*q i*(e s ω*y i (t-n*((d:ℕ)+1)-l-1) ω)) P :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => j2 d i l
    have j13 (d : Fin D) : Integrable (fun ω => α d*(e s ω*x (t-n*((d:ℕ)+1)) ω)+
        ∑ i, ∑ l ∈ Finset.range n, β i d*q i*(e s ω*y i (t-n*((d:ℕ)+1)-l-1) ω)) P := (j1 d).add (j3 d)
    rw [e1, integral_finsetSum _ fun d _ => j13 d]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [integral_add (j1 d) (j3 d), integral_const_mul, ← hmean _ (hp.memx _), hblindx s _ hs (hT d), mul_zero,
      zero_add,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => j2 d i l]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => j2 d i l]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul, ← hmean _ (hm3 i _), hblindy i s _ hs (by have := hT d; omega), mul_zero]
  rw [hmean Z hZ]
  have e2 : (fun ω => e s ω*Z ω) = fun ω => e s ω*Z0 ω+c0*e s ω := by funext ω; simp only [Z, Z0]; ring
  rw [e2, integral_add (i0 _ hZ0) (((he.memLp s).integrable one_le_two).const_mul _), hZ0c, integral_const_mul, he.mean]
  ring

end Rest

/-- **Proposition T17.1(iv).** For every budget `S ∈ (0,1)`, memory rate `r ∈ [0,1)` and `δ > 0` the economy with `a
= 0`, one class of memory rate `r` and budget `S` is a minute economy with `R_n² < δ` for every large enough `n`. -/
theorem appendix_T17_1_iv (S r δ : ℝ) (hS : S ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1) (hδ : 0 < δ) :
    MinuteEconomy 0 1 (fun _ : Fin 1 => S) (fun _ => r) ∧ 0+1*∑ _i : Fin 1, S = S ∧
      ∃ N, ∀ n ≥ N, shareR2 0 1 (fun _ : Fin 1 => S) (fun _ => r) n < δ := by
  have h : MinuteEconomy 0 1 (fun _ : Fin 1 => S) (fun _ => r) :=
    ⟨le_rfl, fun _ => by rw [one_mul]; exact hS.1, fun _ => hr, by simpa using hS.2⟩
  refine ⟨h, by simp, ?_⟩
  obtain ⟨ρ, hρ, hG, -⟩ := appendix_T17_1_i h
  have hρ0 : 0 ≤ ρ := h.rmax_mem.1.trans hρ.1.le
  have hρ2 : ρ^2 < 1 := by nlinarith [hρ.2]
  have hlim : Tendsto (fun n : ℕ => ρ^(2*n)/(1-ρ^2)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ2).div_const (1-ρ^2)
    rw [zero_div] at h1
    exact h1.congr fun n => by rw [pow_mul]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun n hn => (shareR2_le h ρ hρ hG n).trans_lt (hN n hn)⟩

end Paper1Revision95D
