import PublicationRevision95c1

/-!
# Paper 1, revision 95c, part 2: the inventory variance in Theorem S8.1(iii)

Revision 67 works with `σ_ξ² ∑ h_n²`, where `h` is the response of inventory to a noise trade. This file proves that
this number is the variance of `H_t` in every stationary path of the equilibrium, that stationary paths exist, and the
conditional claim on `|dVar(H_t)/dλ|`.
-/

namespace Paper1Revision95C

open Filter Topology Set MeasureTheory ProbabilityTheory CurrentMM Paper1Revision59 Paper1Revision66 Paper1Revision67
  Paper1Revision82 Paper1Revision84 Paper1Revision88
open scoped NNReal ENNReal

section Paths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} {w r : Fin K → ℝ} {a κ D : ℝ}

theorem norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖^2 = ∫ ω, f ω^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  rw [h]; simp [pow_two]

/-- The state `(H_t, u_{·,t+1})` of a path. -/
def stateOf (H : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : Option (Fin K) → ℂ :=
  fun i => i.elim (H t ω : ℂ) (fun j => (u j (t+1) ω : ℂ))

variable {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}

theorem state_step (hp : StationaryPath P Finset.univ w r a κ D ξ H x u) (hD : D ≠ 0) (t : ℤ) :
    ∀ᵐ ω ∂P, stateOf H u (t+1) ω =
      inventoryTransC κ D a w r (stateOf H u t ω) + (ξ (t+1) ω : ℂ) • shockVec κ D w := by
  have hu : ∀ᵐ ω ∂P, ∀ i : Fin K, u i (t+1+1) ω = r i*u i (t+1) ω+w i*x (t+1) ω :=
    ae_all_iff.mpr fun i => hp.flow i (Finset.mem_univ i) (t+1)
  filter_upwards [hp.inventory t, hp.price (t+1), hu] with ω h1 h2 h3
  rw [← inventoryStepShock_eq]
  have hDC : (D:ℂ) ≠ 0 := by exact_mod_cast hD
  have h1' : (H (t+1) ω : ℂ) = (a:ℂ)*(H t ω:ℂ)-∑ i, (u i (t+1) ω:ℂ)-(ξ (t+1) ω:ℂ) := by rw [h1]; push_cast; rfl
  funext i
  cases i with
  | none => exact h1'
  | some j =>
    show (u j (t+1+1) ω : ℂ) = (r j:ℂ)*(u j (t+1) ω:ℂ)+(w j:ℂ)*((-(κ:ℂ)*((a:ℂ)*(H t ω:ℂ)-∑ k, (u k (t+1) ω:ℂ)-
      (ξ (t+1) ω:ℂ))+(κ:ℂ)*∑ k, (r k:ℂ)*(u k (t+1) ω:ℂ)/((D:ℂ)-(r k:ℂ)))/(D:ℂ))
    rw [← h1', h3 j]
    have h4 : (x (t+1) ω : ℂ) = (-(κ:ℂ)*(H (t+1) ω:ℂ)+(κ:ℂ)*∑ k, (r k:ℂ)*(u k (t+1) ω:ℂ)/((D:ℂ)-(r k:ℂ)))/(D:ℂ) := by
      rw [eq_div_iff hDC]
      have h5 : (D:ℂ)*(x (t+1) ω:ℂ) = -((κ:ℂ)*(H (t+1) ω:ℂ))+
          ∑ i, ((κ:ℂ)/((D:ℂ)-(r i:ℂ))*(r i:ℂ))*(u i (t+1) ω:ℂ) := by exact_mod_cast congrArg (fun z : ℝ => (z:ℂ)) h2
      rw [mul_comm, h5, Finset.mul_sum, neg_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← h4]; push_cast; ring

theorem state_iterate (hp : StationaryPath P Finset.univ w r a κ D ξ H x u) (hD : D ≠ 0) (t : ℤ) (N : ℕ) :
    ∀ᵐ ω ∂P, stateOf H u t ω = (∑ n ∈ Finset.range N, (ξ (t-n) ω : ℂ) •
      (inventoryTransC κ D a w r)^[n] (shockVec κ D w))+(inventoryTransC κ D a w r)^[N] (stateOf H u (t-N) ω) := by
  induction N with
  | zero => exact ae_of_all _ fun ω => by simp
  | succ N ih =>
    have hs := state_step hp hD (t-(N+1:ℕ))
    filter_upwards [ih, hs] with ω h1 h2
    have e : t-((N+1:ℕ):ℤ)+1 = t-(N:ℤ) := by push_cast; ring
    rw [e] at h2
    rw [h1, h2, Finset.sum_range_succ, add_assoc]
    congr 1
    have hlin : ∀ (n : ℕ) (z z' : Option (Fin K) → ℂ) (c : ℂ), (inventoryTransC κ D a w r)^[n] (z+c•z') =
        (inventoryTransC κ D a w r)^[n] z+c•(inventoryTransC κ D a w r)^[n] z' := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ihn =>
        intro z z' c
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ihn]
        congr 1
        have h1 := (inventoryLin κ D a w r).map_add z (c•z')
        have h2 := (inventoryLin κ D a w r).map_smul c z'
        rw [h2] at h1
        exact h1
    rw [hlin, add_comm, Function.iterate_succ_apply]

/-- The response of inventory to a unit noise trade, `n` dates later. -/
noncomputable def invResponse (κ D a : ℝ) (w r : Fin K → ℝ) (n : ℕ) : ℝ :=
  (((inventoryTransC κ D a w r)^[n] (shockVec κ D w)) none).re

theorem response_real (κ D a : ℝ) (w r : Fin K → ℝ) (n : ℕ) (i : Option (Fin K)) :
    (((inventoryTransC κ D a w r)^[n] (shockVec κ D w)) i).im = 0 := by
  have h0 : ∃ v : Option (Fin K) → ℝ, ∀ i, shockVec κ D w i = (v i : ℂ) :=
    ⟨fun i => i.elim (-1) fun j => w j*(κ/D), fun i => by cases i <;> simp [shockVec]⟩
  have hn : ∃ v : Option (Fin K) → ℝ, ∀ i, (inventoryTransC κ D a w r)^[n] (shockVec κ D w) i = (v i : ℂ) := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨fun i => i.elim (a*v none-∑ j, v (some j)) (fun j => r j*v (some j)+w j*((-κ*(a*v none-∑ k, v (some k))+
        κ*∑ k, r k*v (some k)/(D-r k))/D)), fun i => ?_⟩
      rw [Function.iterate_succ_apply']
      cases i with
      | none => simp only [inventoryTransC, Option.elim_none, hv]; push_cast; rfl
      | some j => simp only [inventoryTransC, Option.elim_some, hv]; push_cast; rfl
  obtain ⟨v, hv⟩ := hn
  rw [hv i]; exact Complex.ofReal_im _

theorem response_sq (κ D a : ℝ) (w r : Fin K → ℝ) (n : ℕ) :
    ‖((inventoryTransC κ D a w r)^[n] (shockVec κ D w)) none‖^2 = invResponse κ D a w r n^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, response_real]
  unfold invResponse; ring

theorem sq_sum_bound (n : ℕ) (f : Fin n → ℝ) (b : ℝ) : (|b|+∑ i, |f i|)^2 ≤ (n+1)*(b^2+∑ i, f i^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin n))))
    (f := fun i => i.elim |b| fun j => |f j|)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, sq_abs, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin] at h
  push_cast at h
  exact h

/-- Uncorrelated centered noise trades of variance `σ²`. -/
structure NoiseTrades (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (v : ℝ) : Prop where
  mem : ∀ t, MemLp (ξ t) 2 P
  mean : ∀ t, ∫ ω, ξ t ω ∂P = 0
  cov : ∀ s t, ∫ ω, ξ s ω*ξ t ω ∂P = if s = t then v else 0

theorem noiseTrades_of_gaussian [IsProbabilityMeasure P] {q : ℝ≥0} (h : GaussianShocks P ξ q) :
    NoiseTrades P ξ q := by
  have hm (t : ℤ) : MemLp (ξ t) 2 P := shock_memLp h.law t
  have h0 (t : ℤ) : ∫ ω, ξ t ω ∂P = 0 := by rw [(h.law t).integral_eq]; exact integral_id_gaussianReal
  refine ⟨hm, h0, fun s t => ?_⟩
  split_ifs with hst
  · subst hst
    have h1 : Var[ξ s; P] = q := by rw [(h.law s).variance_eq]; exact variance_id_gaussianReal
    rw [variance_eq_sub (hm s), h0 s] at h1
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
    rw [← h1]; exact integral_congr_ae (ae_of_all _ fun ω => (pow_two _).symm)
  · rw [(h.indep.indepFun hst).integral_fun_mul_eq_mul_integral (hm s).aestronglyMeasurable
      (hm t).aestronglyMeasurable, h0 s, zero_mul]

/-- The second moment of a finite sum of noise trades. -/
theorem partial_second_moment {v : ℝ} (hn : NoiseTrades P ξ v) (c : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    ∫ ω, (∑ n ∈ Finset.range N, c n*ξ (t-n) ω)^2 ∂P = v*∑ n ∈ Finset.range N, c n^2 := by
  have e (ω : Ω) : (∑ n ∈ Finset.range N, c n*ξ (t-n) ω)^2 =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, c n*c m*(ξ (t-n) ω*ξ (t-m) ω) := by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  have hi (n m : ℕ) : Integrable (fun ω => c n*c m*(ξ (t-n) ω*ξ (t-m) ω)) P :=
    ((hn.mem _).integrable_mul (hn.mem _)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi n m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hnN => ?_
  rw [integral_finsetSum _ fun m _ => hi n m]
  simp_rw [integral_const_mul, hn.cov]
  rw [Finset.sum_eq_single n]
  · simp; ring
  · intro m _ hm
    rw [ite_eq_right (by omega), mul_zero]
  · exact fun h => absurd hnN h

/-- The inventory of a stationary path has a second moment bounded over time. -/
theorem inventory_moment_bound (hp : StationaryPath P Finset.univ w r a κ D ξ H x u) (hκ : κ ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, (∫ ω, (|H t ω|+∑ i, |u i (t+1) ω|)^2 ∂P) ≤ M := by
  obtain ⟨C, hx, hu⟩ := hp.bounded
  have hC : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg (x 0 ω)).trans (hx 0)
  have hisq {f : Ω → ℝ} (hf : MemLp f 2 P) : Integrable (fun ω => f ω^2) P := hf.integrable_sq
  have hH (t : ℤ) : (∫ ω, H t ω^2 ∂P) ≤ (K+1)*(D^2*C+∑ i, (κ/(D-r i)*r i)^2*C)/κ^2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
    have h1 : ∀ᵐ ω ∂P, κ^2*H t ω^2 ≤ (K+1)*(D^2*x t ω^2+∑ i, (κ/(D-r i)*r i)^2*u i t ω^2) := by
      filter_upwards [hp.price t] with ω h
      have e : κ*H t ω = -(D*x t ω)+∑ i, (κ/(D-r i)*r i)*u i t ω := by linarith
      calc κ^2*H t ω^2 = |-(D*x t ω)+∑ i, (κ/(D-r i)*r i)*u i t ω|^2 := by rw [← e, sq_abs]; ring
        _ ≤ (|D*x t ω|+∑ i, |(κ/(D-r i)*r i)*u i t ω|)^2 := by
            refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
            rw [abs_neg]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (K+1)*((D*x t ω)^2+∑ i, ((κ/(D-r i)*r i)*u i t ω)^2) := sq_sum_bound K _ _
        _ = _ := by simp only [mul_pow]
    have i1 : Integrable (fun ω => D^2*x t ω^2) P := (hisq (hp.memx t)).const_mul _
    have i2 (i : Fin K) : Integrable (fun ω => (κ/(D-r i)*r i)^2*u i t ω^2) P :=
      (hisq (hp.memu i (Finset.mem_univ i) t)).const_mul _
    have i3 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => i2 i
    refine (integral_mono_ae ((hisq (hp.memH t)).const_mul _) ((i1.add i3).const_mul _) h1).trans ?_
    rw [integral_const_mul]
    gcongr
    show ∫ ω, (D^2*x t ω^2+∑ i, (κ/(D-r i)*r i)^2*u i t ω^2) ∂P ≤ _
    rw [integral_add i1 i3, integral_finsetSum _ fun i _ => i2 i, integral_const_mul]
    simp_rw [integral_const_mul]
    gcongr with i
    · exact hx t
    · exact hu i (Finset.mem_univ i) t
  refine ⟨(K+1)*((K+1)*(D^2*C+∑ i, (κ/(D-r i)*r i)^2*C)/κ^2+∑ _i : Fin K, C), by positivity, fun t => ?_⟩
  have i1 := hisq (hp.memH t)
  have i2 (i : Fin K) := hisq (hp.memu i (Finset.mem_univ i) (t+1))
  have i3 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => i2 i
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) ((i1.add i3).const_mul ((K:ℝ)+1))
    (ae_of_all _ fun ω => sq_sum_bound K (fun i => u i (t+1) ω) (H t ω))).trans ?_
  rw [integral_const_mul]
  gcongr
  show ∫ ω, (H t ω^2+∑ i, u i (t+1) ω^2) ∂P ≤ _
  rw [integral_add i1 i3, integral_finsetSum _ fun i _ => i2 i]
  gcongr with i
  · exact hH t
  · exact hu i (Finset.mem_univ i) (t+1)

/-- **The variance of inventory in a stationary path.** With Schur-stable dynamics and uncorrelated centered noise
trades of variance `σ²`, `H_t` has mean zero and `Var(H_t) = σ² ∑ h_n²`, where `h` is the response of inventory to a
unit noise trade. -/
theorem inventory_variance_eq [IsProbabilityMeasure P] {v : ℝ} (hn : NoiseTrades P ξ v)
    (hp : StationaryPath P Finset.univ w r a κ D ξ H x u) (hD : D ≠ 0) (hκ : κ ≠ 0) (hs : SchurStable κ D a w r)
    (t : ℤ) : (∫ ω, H t ω ∂P) = 0 ∧ Summable (fun n => invResponse κ D a w r n^2) ∧
      Var[H t; P] = v*∑' n, invResponse κ D a w r n^2 := by
  obtain ⟨q, hq0, hq1, hev⟩ := powers_decay_of_eigenvalues_lt_one (inventoryLin κ D a w r)
    (fun ζ ⟨z, hz, h⟩ => hs ζ ⟨z, hz, h⟩)
  obtain ⟨M, hM0, hM⟩ := inventory_moment_bound hp hκ
  set S : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ Finset.range N, invResponse κ D a w r n*ξ (t-n) ω with hS
  have hSm (N : ℕ) : MemLp (S N) 2 P := memLp_finsetSum _ fun n _ => (hn.mem _).const_mul _
  have hbound : ∀ᶠ N : ℕ in atTop, (∫ ω, (H t ω-S N ω)^2 ∂P) ≤ (q^2)^N*M := by
    filter_upwards [hev] with N hN
    have h1 : ∀ᵐ ω ∂P, (H t ω-S N ω)^2 ≤ (q^2)^N*(|H (t-N) ω|+∑ i, |u i (t-N+1) ω|)^2 := by
      filter_upwards [state_iterate hp hD t N] with ω h
      have h2 := congrArg Complex.re (congrFun h none)
      have h3 : (stateOf H u t ω none).re = H t ω := Complex.ofReal_re _
      rw [h3, Pi.add_apply, Complex.add_re, Finset.sum_apply, Complex.re_sum] at h2
      have h4 : ∑ n ∈ Finset.range N, (((ξ (t-n) ω : ℂ)•(inventoryTransC κ D a w r)^[n] (shockVec κ D w)) none).re =
          S N ω := Finset.sum_congr rfl fun n _ => by
        rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]; rfl
      rw [h4] at h2
      have h5 : |H t ω-S N ω| ≤ q^N*(|H (t-N) ω|+∑ i, |u i (t-N+1) ω|) := by
        rw [h2, add_sub_cancel_left]
        refine (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ none).trans ((hN _).trans ?_))
        gcongr
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        rintro (_ | j)
        · show ‖((H (t-N) ω:ℝ):ℂ)‖ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        · show ‖((u j (t-N+1) ω:ℝ):ℂ)‖ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (Finset.single_le_sum (f := fun i => |u i (t-N+1) ω|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _))
      calc (H t ω-S N ω)^2 = |H t ω-S N ω|^2 := (sq_abs _).symm
        _ ≤ (q^N*(|H (t-N) ω|+∑ i, |u i (t-N+1) ω|))^2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        _ = _ := by ring
    have hi : MemLp (fun ω => |H (t-N) ω|+∑ i, |u i (t-N+1) ω|) 2 P :=
      (hp.memH _).abs.add (memLp_finsetSum _ fun i hi => (hp.memu i hi _).abs)
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hi.integrable_sq.const_mul _) h1).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have hgeo : Tendsto (fun N : ℕ => (q^2)^N*M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith : q^2 < 1)).mul_const M
    rwa [zero_mul] at this
  have hL : Tendsto (fun N => (hSm N).toLp (S N)) atTop (𝓝 ((hp.memH t).toLp (H t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun N : ℕ => Real.sqrt ((q^2)^N*M)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hgeo; rwa [Real.sqrt_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [hbound] with N hN
    rw [norm_sub_rev, ← MemLp.toLp_sub]
    exact toLp_norm_le P _ _ _ hN
  have hsum : Summable (fun n => invResponse κ D a w r n^2) := by
    have := impulse_summable_of_schur κ D a w r hs (shockVec κ D w) none
    simpa only [response_sq] using this
  have h2 : Tendsto (fun N => ‖(hSm N).toLp (S N)‖^2) atTop (𝓝 (v*∑' n, invResponse κ D a w r n^2)) := by
    simp_rw [norm_toLp_sq, hS, partial_second_moment hn]
    exact hsum.hasSum.tendsto_sum_nat.const_mul v
  have hsecond : ∫ ω, H t ω^2 ∂P = v*∑' n, invResponse κ D a w r n^2 := by
    rw [← norm_toLp_sq (hp.memH t)]
    exact tendsto_nhds_unique (hL.norm.pow 2) h2
  have hmean : ∫ ω, H t ω ∂P = 0 := by
    have h3 : ∀ᶠ N : ℕ in atTop, (∫ ω, H t ω ∂P)^2 ≤ (q^2)^N*M := by
      filter_upwards [hbound] with N hN
      have h4 : MemLp (fun ω => H t ω-S N ω) 2 P := (hp.memH t).sub (hSm N)
      have h5 := variance_nonneg (fun ω => H t ω-S N ω) P
      rw [variance_eq_sub h4] at h5
      have h6 : ∫ ω, (H t ω-S N ω) ∂P = ∫ ω, H t ω ∂P := by
        rw [integral_sub ((hp.memH t).integrable one_le_two) ((hSm N).integrable one_le_two)]
        have : ∫ ω, S N ω ∂P = 0 := by
          simp only [hS]
          rw [integral_finsetSum _ fun n _ => ((hn.mem _).integrable one_le_two).const_mul _]
          simp_rw [integral_const_mul, hn.mean, mul_zero, Finset.sum_const_zero]
        rw [this, sub_zero]
      rw [h6] at h5
      have h7 : ∫ ω, ((fun ω => H t ω-S N ω)^2) ω ∂P = ∫ ω, (H t ω-S N ω)^2 ∂P := rfl
      rw [h7] at h5
      linarith
    have h4 := ge_of_tendsto hgeo h3
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))
  refine ⟨hmean, hsum, ?_⟩
  rw [variance_eq_sub (hp.memH t), hmean]
  simpa using hsecond

end Paths

/-! ### The clause of Theorem S8.1(iii) on `Var(H_t)` -/

section Clause

variable {K : ℕ} {A sF sXi abar : ℝ} {w r : Fin K → ℝ} {Dc : ℝ}

/-- `Var(H_t)` at the equilibrium with impact `κ_-(D)` and weights `ρ(D) w_i`, as a function of `D`. -/
noncomputable def varAt (A sF sXi abar : ℝ) (w r : Fin K → ℝ) (D : ℝ) : ℝ :=
  sXi^2*∑' n, invResponse (p1_kappaMinus A sF sXi abar D) D abar (fun i => rho A sF sXi abar w r D*w i) r n^2

/-- **Every root in the admissible interval has a stationary path, and `Var(H_t)` is the finite number
`σ_ξ² ∑ h_n²`.** -/
theorem root_inventory_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h : FragilityData A sF sXi abar w r) {D : ℝ} (hD : D ∈ Adm A sF sXi abar r) {ξ : ℤ → Ω → ℝ} {q : ℝ≥0}
    (hq : (q:ℝ) = sXi^2) (hξ : GaussianShocks P ξ q) :
    (∃ (H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ), StationaryPath P Finset.univ
      (fun i => rho A sF sXi abar w r D*w i) r abar (p1_kappaMinus A sF sXi abar D) D ξ H x u) ∧
    ∀ (H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ), StationaryPath P Finset.univ
      (fun i => rho A sF sXi abar w r D*w i) r abar (p1_kappaMinus A sF sXi abar D) D ξ H x u →
      ∀ t, MemLp (H t) 2 P ∧ (∫ ω, H t ω ∂P) = 0 ∧ Var[H t; P] = varAt A sF sXi abar w r D := by
  have hl : 0 ≤ rho A sF sXi abar w r D := div_nonneg (by linarith [hD.2]) (h.gpos hD).le
  have hE := h.equilibrium_of_root hl hD ((root_iff (fun _ hx => h.gpos hx) hD).mpr rfl)
  have hκ := kappaMinus_pos_of_le A sF sXi abar D h.A0 h.F0 h.X0 h.a0 (h.min_lt hD.1).le
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ i, r i ≤ b := by
    have : Nonempty (Fin K) := ⟨⟨0, h.K0⟩⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := r)
    exact ⟨r j, h.r0 j, h.r1 j, fun i => hj ▸ le_ciSup (Set.finite_range r).bddAbove i⟩
  have hc := hE.causalPair hκ.ne' h.r0 h.r1
  refine ⟨stationaryPath_exists_of_causalPair P Finset.univ _ r abar _ D b ξ (shock_memLp hξ.law) _
    (shock_norm hξ.law) hE.root hκ.ne' hE.D_ne (fun i _ => sub_ne_zero.mpr (hE.pole i)) hb1
    (fun i _ => ⟨h.r0 i, hb i⟩) hc, fun H x u hp t => ?_⟩
  obtain ⟨h1, -, h3⟩ := inventory_variance_eq (noiseTrades_of_gaussian hξ) hp hE.D_ne hκ.ne' hE.stable t
  exact ⟨hp.memH t, h1, by rw [h3, hq]; rfl⟩

/-- **Theorem S8.1(iii), the inventory variance.** At `λ_crit` the stationary equilibrium exists and `Var(H_t)` is the
finite number `varAt D_crit`. If `dVar(H_t)/dD` exists near `D_crit` and is continuous and nonzero there, then along the
principal branch `|dVar(H_t)/dλ|` is of exact order `(λ_crit - λ)^{-1/2}` and tends to `+∞`. `Var(H_t)` at `λ` is
`varAt (D(λ))`, by `root_inventory_variance` and `ρ(D(λ)) = λ`. -/
theorem supp_S8_1_iii_variance (h : FragilityData A sF sXi abar w r) (hc : IsCrit A sF sXi abar w r Dc) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ) (q : ℝ≥0),
      (q:ℝ) = sXi^2 → GaussianShocks P ξ q → ∀ lam ∈ Ioc 0 (rho A sF sXi abar w r Dc),
      (∃ (H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ), StationaryPath P Finset.univ (fun i => lam*w i) r abar
        (kappaP A sF sXi abar w r lam) (principal A sF sXi abar w r lam) ξ H x u) ∧
      ∀ (H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ), StationaryPath P Finset.univ (fun i => lam*w i) r abar
        (kappaP A sF sXi abar w r lam) (principal A sF sXi abar w r lam) ξ H x u →
        ∀ t, MemLp (H t) 2 P ∧ Var[H t; P] = varAt A sF sXi abar w r (principal A sF sXi abar w r lam)) ∧
    ∀ v' : ℝ → ℝ, (∀ᶠ D in 𝓝 Dc, HasDerivAt (varAt A sF sXi abar w r) (v' D) D) → ContinuousAt v' Dc → v' Dc ≠ 0 →
      (∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ lam in 𝓝[<] (rho A sF sXi abar w r Dc),
        DifferentiableAt ℝ (fun m => varAt A sF sXi abar w r (principal A sF sXi abar w r m)) lam ∧
        b1/Real.sqrt (rho A sF sXi abar w r Dc-lam) ≤
          |deriv (fun m => varAt A sF sXi abar w r (principal A sF sXi abar w r m)) lam| ∧
        |deriv (fun m => varAt A sF sXi abar w r (principal A sF sXi abar w r m)) lam| ≤
          b2/Real.sqrt (rho A sF sXi abar w r Dc-lam)) ∧
      Tendsto (fun lam => |deriv (fun m => varAt A sF sXi abar w r (principal A sF sXi abar w r m)) lam|)
        (𝓝[<] (rho A sF sXi abar w r Dc)) atTop := by
  refine ⟨fun {Ω} _ P _ ξ q hq hξ lam hl => ?_, fun v' h1 h2 h3 => sensitivity_along_branch h hc _ v' h1 h2 h3⟩
  have h1 := ((h.principal_spec hc).2.2.2.2 lam ⟨hl.1.le, hl.2⟩).2.1
  have h2 := (root_iff (fun _ hx => h.gpos hx) h1.1).mp h1.2
  obtain ⟨h3, h4⟩ := root_inventory_variance h h1.1 hq hξ
  have h5 : rho A sF sXi abar w r (principal A sF sXi abar w r lam) = lam := h2
  rw [h5] at h3 h4
  exact ⟨h3, fun H x u hp t => ⟨(h4 H x u hp t).1, (h4 H x u hp t).2.2⟩⟩

end Clause

end Paper1Revision95C
