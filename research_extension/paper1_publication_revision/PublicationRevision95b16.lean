import PublicationRevision55c
import PublicationRevision95b14

/-!
# Paper 1, Revision 95b16: the condition of statement (c) for large samples, and Corollary `cor:eqdisclosure` (S8.2),
part (i)

* `large_T_path`: if `M_T/T`, `A₁/T`, `A₂/T` converge and `D̄_T/T²` has a positive limit, the condition of statement
  (c) holds for large `T` and both bounds are at most `C (η T)^{-1/2}`.
* `supp_S5_2_large_T`: along almost every path of the stationary closed loop these limits exist; `D̄_T/T² → det Σ > 0`.
* `EqPathZ`, `eqProcess_of_stationary`: equilibrium paths of Revision 55c on the whole time line; the stationary
  equilibrium processes of Revision 82 consist of such paths.
* `eqProcess_loop`: the price of a stationary equilibrium process is the stationary closed loop with the effective
  weights.
* `supp_S8_2_i_clt`, `supp_S8_2_i_bound`, `supp_S8_2_i_finite`, `supp_S8_2_i_large_T`: Proposition `prop:tagged` in
  equilibrium, with the true weights and the price series shifted by one date.
-/

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open Paper1Revision73 Paper1Revision82 Paper1Revision85 Paper1Revision55c

universe u

section Deterministic

/-- The two displayed bounds of statement (c). -/
noncomputable def ivBoundR (σf η r : ℝ) (x u : ℕ → ℝ) (T : ℕ) : ℝ :=
  4*(1+r)*lamEta σf η x T*sumSq x T/|dbar x u T|

/-- The bound for the weight. -/
noncomputable def ivBoundW (σf η r : ℝ) (x u : ℕ → ℝ) (T : ℕ) : ℝ :=
  2*(1+r)*lamEta σf η x T*(|a11 x u T|+|a21 x u T|+2*lamEta σf η x T)/|dbar x u T|

/-- **Large samples along one path.** The constant `C` does not depend on `η`. -/
theorem large_T_path (x u : ℕ → ℝ) {σf r m k d : ℝ} (hσ : 0 ≤ σf) (hr : 0 ≤ r) (hd : 0 < d)
    (hM : ∀ᶠ T : ℕ in atTop, sumSq x T/T ≤ m) (hA : ∀ᶠ T : ℕ in atTop, (|a11 x u T|+|a21 x u T|)/T ≤ k)
    (hD : ∀ᶠ T : ℕ in atTop, d ≤ dbar x u T/(T:ℝ)^2) (hm : 0 ≤ m) (hk : 0 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, dbar x u T ≠ 0 ∧ 4*lamEta σf η x T*sumSq x T ≤ |dbar x u T| ∧
      ivBoundR σf η r x u T ≤ (8*(1+r)*σf*Real.sqrt m*(m+k+4*σf*Real.sqrt m)/d)*(Real.sqrt (η*T))⁻¹ ∧
      ivBoundW σf η r x u T ≤ (8*(1+r)*σf*Real.sqrt m*(m+k+4*σf*Real.sqrt m)/d)*(Real.sqrt (η*T))⁻¹ := by
  have hz : Tendsto (fun T : ℕ => 8*σf*Real.sqrt m*m*(Real.sqrt (η*T))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => η*(T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hη
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul (8*σf*Real.sqrt m*m)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (1/η)
  filter_upwards [hM, hA, hD, hz.eventually_le_const hd, eventually_gt_atTop 0, eventually_ge_atTop T₀]
    with T h1 h2 h3 h4 hT hT1
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hηT : 1 ≤ η*T := by
    have : 1/η < T := hT₀.trans_le (by exact_mod_cast hT1)
    rw [div_lt_iff₀ hη] at this; linarith
  have hηT0 : 0 < η*T := by linarith
  set q := (Real.sqrt (η*T))⁻¹ with hq
  have hsq0 : 0 < Real.sqrt (η*T) := Real.sqrt_pos.mpr hηT0
  have hq0 : 0 < q := inv_pos.mpr hsq0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hηT)
  have hS0 : 0 ≤ sumSq x T := by
    unfold sumSq m0 s22
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [div_le_iff₀ hTr] at h1 h2
  rw [le_div_iff₀ (by positivity)] at h3
  have hdb : 0 < dbar x u T := lt_of_lt_of_le (by positivity) h3
  -- the bound for `λ_η`
  have hlam : lamEta σf η x T ≤ 2*σf*(Real.sqrt m*(T*q)) := by
    unfold lamEta
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hm, hq, inv_pow, Real.sq_sqrt hηT0.le, div_le_iff₀ hη]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hlam0 : 0 ≤ lamEta σf η x T := by unfold lamEta; positivity
  have hsm := Real.sqrt_nonneg m
  have hL : 0 ≤ 2*σf*(Real.sqrt m*(T*q)) := by positivity
  have hE0 : 0 ≤ 4*σf*Real.sqrt m := by positivity
  rw [abs_of_pos hdb]
  refine ⟨hdb.ne', ?_, ?_, ?_⟩
  · calc 4*lamEta σf η x T*sumSq x T ≤ 4*(2*σf*(Real.sqrt m*(T*q)))*(m*T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num)) h1 hS0 (by positivity)
      _ = (8*σf*Real.sqrt m*m*q)*(T:ℝ)^2 := by ring
      _ ≤ d*(T:ℝ)^2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ _ := h3
  · unfold ivBoundR
    rw [abs_of_pos hdb, div_le_iff₀ hdb]
    calc 4*(1+r)*lamEta σf η x T*sumSq x T ≤ 4*(1+r)*(2*σf*(Real.sqrt m*(T*q)))*(m*T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam (by positivity)) h1 hS0 (by positivity)
      _ = (8*(1+r)*σf*Real.sqrt m*q*(T:ℝ)^2)*m := by ring
      _ ≤ (8*(1+r)*σf*Real.sqrt m*q*(T:ℝ)^2)*(m+k+4*σf*Real.sqrt m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8*(1+r)*σf*Real.sqrt m*(m+k+4*σf*Real.sqrt m)/d*q)*(d*(T:ℝ)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · unfold ivBoundW
    rw [abs_of_pos hdb, div_le_iff₀ hdb]
    have h5 : |a11 x u T|+|a21 x u T|+2*lamEta σf η x T ≤ (k+4*σf*Real.sqrt m)*T := by
      have : 2*lamEta σf η x T ≤ 4*σf*Real.sqrt m*T := by
        calc 2*lamEta σf η x T ≤ 2*(2*σf*(Real.sqrt m*(T*q))) := mul_le_mul_of_nonneg_left hlam (by norm_num)
          _ = 4*σf*Real.sqrt m*T*q := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hq1
      linarith
    calc _ ≤ 2*(1+r)*(2*σf*(Real.sqrt m*(T*q)))*((k+4*σf*Real.sqrt m)*T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam (by positivity)) h5 (by positivity) (by positivity)
      _ = (4*(1+r)*σf*Real.sqrt m*q*(T:ℝ)^2)*(k+4*σf*Real.sqrt m) := by ring
      _ ≤ (8*(1+r)*σf*Real.sqrt m*q*(T:ℝ)^2)*(m+k+4*σf*Real.sqrt m) :=
          mul_le_mul (by
            have : 0 ≤ (1+r)*σf*Real.sqrt m*q*(T:ℝ)^2 := by positivity
            linarith) (by linarith) (by positivity) (by positivity)
      _ = (8*(1+r)*σf*Real.sqrt m*(m+k+4*σf*Real.sqrt m)/d*q)*(d*(T:ℝ)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end Deterministic

section AlmostSure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- The four limits and their consequences for a price and a flow of the class `ALin`. -/
theorem large_T_core (hξ : Shocks P ξ v) {X U : ℤ → Ω → ℝ} (hX : ALin P ξ X) (hU : ALin P ξ U) {r w : ℝ} (hr0 : 0 ≤ r)
    {γ : ℕ → ℝ} (hγ : ∀ (t : ℤ) (n : ℕ), ∫ ω, X t ω*X (t+n) ω ∂P = γ n)
    (hm : ∀ t, ∫ ω, X t ω*U t ω ∂P = w*disc r γ 0 ∧ ∫ ω, X (t+1) ω*U t ω ∂P = w*disc r γ 1)
    (hdet : 0 < (instrMat w r γ).det) (σf : ℝ) (hσ : 0 ≤ σf) :
    (∀ᵐ ω ∂P, Tendsto (fun T : ℕ => sumSq (fun t => X t ω) T/T) atTop (𝓝 (2*γ 0)) ∧
      Tendsto (fun T : ℕ => a11 (fun t => X t ω) (fun t => U t ω) T/T) atTop (𝓝 (w*disc r γ 0)) ∧
      Tendsto (fun T : ℕ => a21 (fun t => X t ω) (fun t => U t ω) T/T) atTop (𝓝 (w*disc r γ 1)) ∧
      Tendsto (fun T : ℕ => dbar (fun t => X t ω) (fun t => U t ω) T/(T:ℝ)^2) atTop (𝓝 (instrMat w r γ).det)) ∧
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ T : ℕ in atTop, dbar (fun t => X t ω) (fun t => U t ω) T ≠ 0 ∧
      4*lamEta σf η (fun t => X t ω) T*sumSq (fun t => X t ω) T ≤ |dbar (fun t => X t ω) (fun t => U t ω) T| ∧
      ivBoundR σf η r (fun t => X t ω) (fun t => U t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ ∧
      ivBoundW σf η r (fun t => X t ω) (fun t => U t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ := by
  have g0 : ∫ ω, X 0 ω*X 0 ω ∂P = γ 0 := by simpa using hγ 0 0
  have g1 : ∫ ω, X 0 ω*X (0+1) ω ∂P = γ 1 := by simpa using hγ 0 1
  have g2 : ∫ ω, X (0+1) ω*X (0+1) ω ∂P = γ 0 := by simpa using hγ 1 0
  have e1 := as_mul hξ hX hX
  have e2 := as_mul hξ hX.next hX.next
  have e3 := as_mul hξ hX hX.next
  have e4 := as_mul hξ hX hU
  have e5 := as_mul hξ hX.next hU
  rw [g0] at e1
  rw [g2] at e2
  rw [g1] at e3
  rw [(hm 0).1] at e4
  rw [(hm 0).2] at e5
  have hall : ∀ᵐ ω ∂P, Tendsto (fun T : ℕ => sumSq (fun t => X t ω) T/T) atTop (𝓝 (2*γ 0)) ∧
      Tendsto (fun T : ℕ => a11 (fun t => X t ω) (fun t => U t ω) T/T) atTop (𝓝 (w*disc r γ 0)) ∧
      Tendsto (fun T : ℕ => a21 (fun t => X t ω) (fun t => U t ω) T/T) atTop (𝓝 (w*disc r γ 1)) ∧
      Tendsto (fun T : ℕ => dbar (fun t => X t ω) (fun t => U t ω) T/(T:ℝ)^2) atTop (𝓝 (instrMat w r γ).det) := by
    filter_upwards [e1, e2, e3, e4, e5] with ω f1 f2 f3 f4 f5
    have k1 : Tendsto (fun T : ℕ => m0 (fun t => X t ω) T/T) atTop (𝓝 (γ 0)) :=
      f1.congr fun T => by
        unfold tavg m0; congr 1; exact Finset.sum_congr rfl fun t _ => (pow_two _).symm
    have k2 : Tendsto (fun T : ℕ => s22 (fun t => X t ω) T/T) atTop (𝓝 (γ 0)) :=
      f2.congr fun T => by
        unfold tavg s22; congr 1; exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    have k3 : Tendsto (fun T : ℕ => s12 (fun t => X t ω) T/T) atTop (𝓝 (γ 1)) :=
      f3.congr fun T => by
        unfold tavg s12; congr 1
    have k5 : Tendsto (fun T : ℕ => a21 (fun t => X t ω) (fun t => U t ω) T/T) atTop (𝓝 (w*disc r γ 1)) :=
      f5.congr fun T => by
        unfold tavg a21; congr 1
    refine ⟨?_, f4, k5, ?_⟩
    · have := k1.add k2
      rw [← two_mul] at this
      refine this.congr fun T => ?_
      unfold sumSq; rw [add_div]
    · have h1 := (f4.mul k2).sub (k3.mul k5)
      rw [instrMat, Matrix.det_fin_two_of]
      refine h1.congr fun T => ?_
      show a11 (fun t => X t ω) (fun t => U t ω) T/T*(s22 (fun t => X t ω) T/T)-
        s12 (fun t => X t ω) T/T*(a21 (fun t => X t ω) (fun t => U t ω) T/T) = _
      unfold dbar
      rw [sub_div, div_mul_div_comm, div_mul_div_comm, pow_two]
  refine ⟨hall, ?_⟩
  set d := (instrMat w r γ).det with hd
  have hγ0 : 0 ≤ γ 0 := by rw [← g0]; exact integral_nonneg fun _ => mul_self_nonneg _
  refine ⟨8*(1+r)*σf*Real.sqrt (2*γ 0+1)*((2*γ 0+1)+(|w*disc r γ 0|+|w*disc r γ 1|+1)+4*σf*Real.sqrt (2*γ 0+1))/(d/2),
      ?_⟩
  filter_upwards [hall] with ω ⟨k1, k2, k3, k4⟩ η hη
  refine large_T_path _ _ hσ hr0 (by positivity) (k1.eventually_le_const (by linarith)) ?_
    (k4.eventually_const_le (by linarith)) (by positivity) (by positivity) η hη
  have h1 := k2.abs.add k3.abs
  filter_upwards [h1.eventually_le_const (by linarith : _ < |w*disc r γ 0|+|w*disc r γ 1|+1)] with T h2
  rw [abs_div, abs_div, Nat.abs_cast, ← add_div] at h2
  exact h2

/-- **S5.2, the last sentence.** Along almost every path of the stationary closed loop, `M_T/T → 2 γ(0)`,
`A₁/T → w A₀`, `A₂/T → w A₁` and `D̄_T/T² → det Σ > 0`. There is a constant `C` of the economy such that, along almost
every path and for every `η > 0`, for all large `T` the condition of statement (c) holds and both bounds are at most
`C (η T)^{-1/2}`. -/
theorem supp_S5_2_large_T {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hS : a+κ*∑ i, w i/(1-r i) < 1) (hξ : Shocks P ξ v) (hv : 0 < v)
    {x : ℤ → Ω → ℝ} {y : Fin K → ℤ → Ω → ℝ}
    (hl : StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y) (i : Fin K) (hwi : 0 < w i)
    (σf : ℝ) (hσ : 0 ≤ σf) :
    let u : ℤ → Ω → ℝ := fun t ω => w i/(1-r i)*y i t ω
    let γ : ℕ → ℝ := fun n => ∫ ω, x 0 ω*x n ω ∂P
    0 < (instrMat (w i) (r i) γ).det ∧
    (∀ᵐ ω ∂P, Tendsto (fun T : ℕ => sumSq (fun t => x t ω) T/T) atTop (𝓝 (2*γ 0)) ∧
      Tendsto (fun T : ℕ => a11 (fun t => x t ω) (fun t => u t ω) T/T) atTop (𝓝 (w i*disc (r i) γ 0)) ∧
      Tendsto (fun T : ℕ => a21 (fun t => x t ω) (fun t => u t ω) T/T) atTop (𝓝 (w i*disc (r i) γ 1)) ∧
      Tendsto (fun T : ℕ => dbar (fun t => x t ω) (fun t => u t ω) T/(T:ℝ)^2) atTop
        (𝓝 (instrMat (w i) (r i) γ).det)) ∧
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ T : ℕ in atTop, dbar (fun t => x t ω) (fun t => u t ω) T ≠ 0 ∧
      4*lamEta σf η (fun t => x t ω) T*sumSq (fun t => x t ω) T ≤ |dbar (fun t => x t ω) (fun t => u t ω) T| ∧
      ivBoundR σf η (r i) (fun t => x t ω) (fun t => u t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ ∧
      ivBoundW σf η (r i) (fun t => x t ω) (fun t => u t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ := by
  intro u γ
  obtain ⟨c, l, F⟩ := loop_facts ha hκ hw hr0 hr1 hS hξ hl
  obtain ⟨h1, h2⟩ := moments_core hξ hv F.price_alin.lin (F.flow_alin i).lin (hr0 i) (hr1 i) hwi (F.flow_step i) F.cov
    F.mixture F.coef F.modes F.variance
  exact ⟨h1, large_T_core hξ F.price_alin (F.flow_alin i) (hr0 i) F.cov h2 h1 σf hσ⟩

end AlmostSure

section Equilibrium

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Shocks.scale {ξ : ℤ → Ω → ℝ} {v : ℝ} (h : Shocks P ξ v) (k : ℝ) : Shocks P (fun t ω => k*ξ t ω) (k^2*v) where
  meas t := (h.meas t).const_mul k
  mem := h.mem.const_mul k
  indep := h.indep.comp (fun _ x => k*x) fun _ => by fun_prop
  ident t := (h.ident t).comp (u := fun x => k*x) (by fun_prop)
  mean := by rw [integral_const_mul, h.mean, mul_zero]
  var := by simp only [mul_pow]; rw [integral_const_mul, h.var]

/-- An equilibrium path (`IsEqPath` of Revision 55c) on the whole time line: every date is a starting date. -/
def EqPathZ {K : ℕ} (E : PosEq K) (ξ Hs x : ℤ → ℝ) (u : Fin K → ℤ → ℝ) : Prop :=
  ∀ s : ℤ, IsEqPath E (fun n => ξ (s+n)) (fun n => Hs (s+n)) (fun n => x (s+n)) fun i n => u i (s+n)

theorem EqPathZ.flow {K : ℕ} {E : PosEq K} {ξ Hs x : ℤ → ℝ} {u : Fin K → ℤ → ℝ} (h : EqPathZ E ξ Hs x u) (i : Fin K)
    (t : ℤ) :
    u i (t+1) = E.r i*u i t+E.w i*x t := by simpa using (h t 0).2.2 i

theorem EqPathZ.price {K : ℕ} {E : PosEq K} {ξ Hs x : ℤ → ℝ} {u : Fin K → ℤ → ℝ} (h : EqPathZ E ξ Hs x u) (t : ℤ) :
    x (t+1) = E.astar*x t+E.kstar*(ξ (t+1)+∑ i, (E.D-E.ab)/(E.D-E.r i)*u i (t+1)) := by
  simpa using eqPath_reduced E (h t) 0

/-- A process of equilibrium paths with square-integrable prices and flows and second moments bounded over time. It
only shortens the proofs; the final theorems use `StationaryPath` of Revision 82. -/
structure EqProcess {K : ℕ} (P : Measure Ω) (E : PosEq K) (ξ Hs x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ) : Prop where
  path : ∀ᵐ ω ∂P, EqPathZ E (fun t => ξ t ω) (fun t => Hs t ω) (fun t => x t ω) fun i t => u i t ω
  memx : ∀ t, MemLp (x t) 2 P
  memu : ∀ i t, MemLp (u i t) 2 P
  bounded : ∃ C : ℝ, (∀ t, ∫ ω, (x t ω)^2 ∂P ≤ C) ∧ ∀ i t, ∫ ω, (u i t ω)^2 ∂P ≤ C

/-- The stationary equilibrium process of Revision 82 (inventory, price and flow equations at every date of the time
line) at a positive-impact equilibrium is such a process; the two revisions date the inventory differently by one
period. -/
theorem eqProcess_of_stationary {K : ℕ} {E : PosEq K} {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryPath P Finset.univ E.w E.r E.ab E.κ E.D ξ H x u) : EqProcess P E ξ (fun t => H (t+-1)) x u := by
  refine ⟨?_, h.memx, fun i t => h.memu i (Finset.mem_univ i) t, ?_⟩
  · filter_upwards [ae_all_iff.mpr h.inventory, ae_all_iff.mpr h.price,
      ae_all_iff.mpr fun i => ae_all_iff.mpr (h.flow i (Finset.mem_univ i))] with ω e1 e2 e3 s n
    refine ⟨?_, ?_, fun i => ?_⟩
    · have := e1 (s+n+-1)
      rw [show s+(n:ℤ)+-1+1 = s+n by ring] at this
      show H (s+((n+1 : ℕ):ℤ)+-1) ω = _
      rw [show s+((n+1 : ℕ):ℤ)+-1 = s+n by push_cast; ring]
      exact this
    · show E.D*x (s+n) ω = -E.κ*H (s+((n+1 : ℕ):ℤ)+-1) ω+_
      rw [show s+((n+1 : ℕ):ℤ)+-1 = s+n by push_cast; ring, e2 (s+n), neg_mul]
      rfl
    · show u i (s+((n+1 : ℕ):ℤ)) ω = _
      rw [show s+((n+1 : ℕ):ℤ) = s+n+1 by push_cast; ring]
      exact e3 i (s+n)
  · obtain ⟨C, h1, h2⟩ := h.bounded
    exact ⟨C, h1, fun i t => h2 i (Finset.mem_univ i) t⟩

/-- **The price in equilibrium is the stationary closed loop** with impact `κ*`, persistence `a*`, positive effective
weights `w̃_i`, the same memories, and innovations `κ* ξ`; the budget is below one. -/
theorem eqProcess_loop {K : ℕ} {E : PosEq K} {ξ Hs x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (h : EqProcess P E ξ Hs x u) :
    (∀ i, 0 < E.wt i) ∧ 0 ≤ E.astar ∧ 0 < E.kstar ∧ E.astar+E.kstar*∑ i, E.wt i/(1-E.r i) < 1 ∧
    StationaryLoop P Finset.univ (fun i => E.wt i/(1-E.r i)) (fun i => 1-E.r i) E.astar E.kstar
      (fun t ω => E.kstar*ξ t ω) x (fun i t ω => (1-E.r i)/E.w i*u i (t+1) ω) := by
  refine ⟨E.wt_pos, E.astar_nonneg, E.kstar_pos, E.effective_stable, h.memx,
    fun i _ t => (h.memu i (t+1)).const_mul _, fun t => ?_, fun i _ t => ?_, ?_⟩
  · filter_upwards [h.path] with ω hω
    have e := hω.price t
    rw [e, mul_add, ← add_assoc, add_right_comm]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 1-E.r i ≠ 0 := (sub_pos.mpr (E.hr1 i)).ne'
    have h2 : E.D-E.r i ≠ 0 := (sub_pos.mpr (E.hDr i)).ne'
    have h3 := (E.hw i).ne'
    unfold PosEq.wt; field_simp
  · filter_upwards [h.path] with ω hω
    have e := hω.flow i (t+1)
    have h3 := (E.hw i).ne'
    rw [e]; field_simp; ring
  · obtain ⟨C, h1, h2⟩ := h.bounded
    have hC : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (h1 0)
    refine ⟨C+∑ i, ((1-E.r i)/E.w i)^2*C, fun t => (h1 t).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => by positivity)), fun i _ t => ?_⟩
    simp only [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h2 i (t+1)) (sq_nonneg _)).trans ?_
    exact (Finset.single_le_sum (f := fun i => ((1-E.r i)/E.w i)^2*C) (fun i _ => by positivity)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hC)

variable [IsProbabilityMeasure P] {ξ ε : ℤ → Ω → ℝ} {σ2 : ℝ}

/-- All facts needed in equilibrium: the shifted price, the flow with the true weight, and the modes. -/
theorem eq_facts {K : ℕ} {E : PosEq K} {Hs x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (hξ : Shocks P ξ E.sX2)
    (h : EqProcess P E ξ Hs x u) : ∃ c l : Option (Fin K) → ℝ,
      (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ l j ∧ l j < 1) ∧
      (∀ n : ℕ, ∫ ω, x 0 ω*x n ω ∂P = ∑ j, c j*l j^n) ∧
      (∀ (t : ℤ) (n : ℕ), ∫ ω, x (t+-1) ω*x (t+n+-1) ω ∂P = ∫ ω, x 0 ω*x n ω ∂P) ∧
      E.kstar^2*E.sX2 ≤ ∫ ω, x 0 ω*x (0:ℕ) ω ∂P ∧
      ALin P (fun t ω => E.kstar*ξ t ω) (fun t => x (t+-1)) ∧ (∀ i, ALin P (fun t ω => E.kstar*ξ t ω) (u i)) ∧
      (∀ i t, ∀ᵐ ω ∂P, u i (t+1) ω = E.r i*u i t ω+E.w i*x (t+1+-1) ω) ∧
      ∀ κb Wb rb m : ℝ, E.kstar ≤ κb → ∑ i, E.wt i ≤ Wb → (∀ i, E.r i ≤ rb) → rb < 1 → 0 < m →
        E.astar+E.kstar*∑ i, E.wt i/(1-E.r i) ≤ 1-m → ∀ j, 0 < c j → l j ≤ (decayZ κb Wb rb m)⁻¹ := by
  obtain ⟨hwt, ha, hk, hS, hl⟩ := eqProcess_loop h
  obtain ⟨c, l, F⟩ := loop_facts ha hk (fun i => (hwt i).le) E.hr0 E.hr1 hS (hξ.scale E.kstar) hl
  refine ⟨c, l, F.coef, F.modes, F.mixture, fun t n => ?_, F.variance, F.price_alin.prev, fun i => ?_, fun i t => ?_,
      F.decay⟩
  · rw [← F.cov (t+-1) n, show t+(n:ℤ)+-1 = t+-1+n by ring]
  · refine ((F.flow_alin i).prev.smul ((E.D-E.r i)/(E.D-E.ab))).congr fun t => ae_of_all _ fun ω => ?_
    have h1 : 1-E.r i ≠ 0 := (sub_pos.mpr (E.hr1 i)).ne'
    have h2 : E.D-E.r i ≠ 0 := (sub_pos.mpr (E.hDr i)).ne'
    have h3 := (E.hw i).ne'
    have h4 : E.D-E.ab ≠ 0 := (sub_pos.mpr E.D_gt_ab).ne'
    show u i t ω = (E.D-E.r i)/(E.D-E.ab)*(E.wt i/(1-E.r i)*((1-E.r i)/E.w i*u i (t+-1+1) ω))
    rw [show t+-1+1 = t by ring]
    unfold PosEq.wt; field_simp
  · filter_upwards [h.path] with ω hω
    have e := hω.flow i t
    rw [show t+1+-1 = t by ring]; exact e

/-- **S8.2(i), the limiting law.** A stationary equilibrium process driven by independent, identically distributed,
centered shocks of variance `σ_ξ²`, and reporting errors independent of the whole shock sequence. For every group: the
flow obeys `u_{t+1} = r u_t + w x_t` with the true weight; the matrix `Σ` of the estimator (true weight, price
autocovariances) has a positive determinant; the estimator of Proposition `prop:tagged` computed with the price series
shifted by one date satisfies `√T (β̂ - β) → N(0, V)` with `V = limitCov`. -/
theorem supp_S8_2_i_clt {K : ℕ} {E : PosEq K} {H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (hξ : Shocks P ξ E.sX2)
    (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    (hs : StationaryPath P Finset.univ E.w E.r E.ab E.κ E.D ξ H x u) (i : Fin K) :
    let γ : ℕ → ℝ := fun n => ∫ ω, x 0 ω*x n ω ∂P
    (∀ᵐ ω ∂P, ∀ t, u i (t+1) ω = E.r i*u i t ω+E.w i*x t ω) ∧ 0 < (instrMat (E.w i) (E.r i) γ).det ∧
    TendstoInDistribution (ivError (fun t => x (t+-1)) (u i) ε (E.r i) (E.w i)) atTop id (fun _ => P)
      (multivariateGaussian (0:Vec2) (limitCov σ2 (E.w i) (E.r i) γ)) := by
  intro γ
  have h := eqProcess_of_stationary hs
  obtain ⟨c, l, hc, hl, hmix, hcov, hvar, hX, hU, hflow, -⟩ := eq_facts hξ h
  have hind' : IndepFun (fun ω t => E.kstar*ξ t ω) (fun ω t => ε t ω) P :=
    hind.comp (φ := fun z t => E.kstar*z t) (ψ := id) (by fun_prop) measurable_id
  have key := clt_core (hξ.scale E.kstar) (mul_pos (pow_pos E.kstar_pos 2) E.hsX2) hε hind' hX.lin (hU i).lin (E.hr0 i)
    (E.hr1 i) (E.hw i) (hflow i) hcov hmix hc hl hvar
  refine ⟨?_, key.1, key.2.2⟩
  filter_upwards [h.path] with ω hω t
  exact hω.flow i t

/-- **S8.2(i), no singularity as rates collide.** One constant bounds the limiting covariance for all equilibria whose
effective impact, total effective weight, memories and stability margin are bounded as listed, whose price variance is
at least `γ_min > 0`, for every group with true weight at least `w_min > 0`, for every number of groups and every
configuration of their memories. -/
theorem supp_S8_2_i_bound (κb Wb rb m σ2 γmin wmin : ℝ) (hκb : 0 ≤ κb) (hWb : 0 ≤ Wb) (hrb : rb < 1) (hm : 0 < m)
    (hσ : 0 ≤ σ2) (hγmin : 0 < γmin) (hwmin : 0 < wmin) :
    ∃ B : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (E : PosEq K)
      (ξ H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ), Shocks P ξ E.sX2 →
      StationaryPath P Finset.univ E.w E.r E.ab E.κ E.D ξ H x u → E.kstar ≤ κb →
      ∑ i, E.wt i ≤ Wb → (∀ i, E.r i ≤ rb) → E.astar+E.kstar*∑ i, E.wt i/(1-E.r i) ≤ 1-m →
      γmin ≤ ∫ ω, (x 0 ω)^2 ∂P → ∀ i, wmin ≤ E.w i →
      ∀ j k, |limitCov σ2 (E.w i) (E.r i) (fun n => ∫ ω, x 0 ω*x n ω ∂P) j k| ≤ B := by
  refine ⟨16*σ2*(1+1/wmin)^2/((1-((decayZ κb Wb rb m)⁻¹)^2)^2*γmin), ?_⟩
  intro Ω _ P _ K E ξ H x u hξ hs h1 h2 h3 h4 hγ i hwi j k
  obtain ⟨c, l, hc, hl, hmix, -, -, -, -, -, hdec⟩ := eq_facts hξ (eqProcess_of_stationary hs)
  have hz := decayZ_gt hκb hWb hrb hm
  refine limitCov_bound (γ := fun n => ∫ ω, x 0 ω*x n ω ∂P) hmix hc hl (E.hr0 i) (E.hr1 i) hσ hwmin hwi hγmin ?_
    (hdec κb Wb rb m h1 h2 h3 hrb hm h4) (by positivity) (inv_lt_one_of_one_lt₀ hz) j k
  refine hγ.trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])

omit [IsProbabilityMeasure P] in
/-- **S8.2(i), the finite-sample bound of statement (c)** along a fixed equilibrium path, with the price series shifted
by one date: `x'_t = x_{t-1}` in `M_T`, `A₁`, `A₂`, `D̄_T` and in the instruments. -/
theorem supp_S8_2_i_finite [IsProbabilityMeasure P] {K : ℕ} (E : PosEq K) {ξp Hp xp : ℤ → ℝ} {up : Fin K → ℤ → ℝ}
    (hp : EqPathZ E ξp Hp xp up) (i : Fin K) (ε : ℕ → Ω → ℝ) (σf : ℝ) (hσ : 0 ≤ σf) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (hcov : ∀ s t, ∫ ω, ε s ω*ε t ω ∂P = if s = t then σf^2 else 0) (T : ℕ) (η : ℝ) (hη : 0 < η) :
    let x' : ℕ → ℝ := fun t => xp ((t:ℤ)+-1)
    let u : ℕ → ℝ := fun t => up i t
    dbar x' u T ≠ 0 → 4*lamEta σf η x' T*sumSq x' T ≤ |dbar x' u T| →
      P.real {ω | ¬ GoodIV σf η (E.r i) (E.w i) x' u ε T ω} ≤ η := by
  intro x' u hD hcond
  refine supp_S5_2_c P ε σf hσ hL2 hcov x' u (E.r i) (E.w i) (E.hr0 i) (fun t => ?_) T η hη hD hcond
  have e := hp.flow i t
  simp only [x', u]
  push_cast
  rw [show (t:ℤ)+1+-1 = t by ring]; exact e

/-- **S8.2(i), large samples**: along almost every path of a stationary equilibrium process the condition of statement
(c) holds for large `T` and both bounds are at most `C (η T)^{-1/2}`, with the price series shifted by one date. -/
theorem supp_S8_2_i_large_T {K : ℕ} {E : PosEq K} {H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (hξ : Shocks P ξ E.sX2)
    (hs : StationaryPath P Finset.univ E.w E.r E.ab E.κ E.D ξ H x u) (i : Fin K) (σf : ℝ) (hσ : 0 ≤ σf) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ T : ℕ in atTop,
      dbar (fun t => x ((t:ℤ)+-1) ω) (fun t => u i t ω) T ≠ 0 ∧
      4*lamEta σf η (fun t => x ((t:ℤ)+-1) ω) T*sumSq (fun t => x ((t:ℤ)+-1) ω) T ≤
        |dbar (fun t => x ((t:ℤ)+-1) ω) (fun t => u i t ω) T| ∧
      ivBoundR σf η (E.r i) (fun t => x ((t:ℤ)+-1) ω) (fun t => u i t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ ∧
      ivBoundW σf η (E.r i) (fun t => x ((t:ℤ)+-1) ω) (fun t => u i t ω) T ≤ C*(Real.sqrt (η*T))⁻¹ := by
  obtain ⟨c, l, hc, hl, hmix, hcov, hvar, hX, hU, hflow, -⟩ := eq_facts hξ (eqProcess_of_stationary hs)
  obtain ⟨h1, h2⟩ := moments_core (γ := fun n => ∫ ω, x 0 ω*x n ω ∂P) (hξ.scale E.kstar)
    (mul_pos (pow_pos E.kstar_pos 2) E.hsX2) hX.lin (hU i).lin (E.hr0 i) (E.hr1 i) (E.hw i) (hflow i) hcov hmix hc hl
    hvar
  exact (large_T_core (hξ.scale E.kstar) hX (hU i) (E.hr0 i) hcov h2 h1 σf hσ).2

end Equilibrium

end Paper1Revision95B
