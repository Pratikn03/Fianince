import PublicationRevision95c8

/-!
# Paper 1, revision 95c, part 10: Proposition T19.2 (`prop:repeated`)

The discounted problem behind the proposition. A plan chooses a distance in every normal period as a function of the
past test results. Its value is the limit of the expected discounted payoffs over the first `m` normal periods,
computed by conditioning on the next test. A stationary plan is optimal among all plans if and only if it attains the
maximum in the equation for the values (`stationary_optimal_iff`), which was on paper, and the four parts follow.
-/

namespace Paper1Revision95C

open Filter Topology Set Paper1Revision42 Paper1Revision54 Paper1Revision80

/-! ### The discounted problem -/

/-- `δ_S^T`, read as `0` for a permanent restriction. -/
noncomputable def skip (dS : ℝ) (T : ℕ∞) : ℝ := if T = ⊤ then 0 else dS^T.toNat

/-- `a_T = (1 - δ_S^T)/(1 - δ_S)`; for `T = ∞` this is `1/(1 - δ_S)`. -/
noncomputable def annuity (dS : ℝ) (T : ℕ∞) : ℝ := (1-skip dS T)/(1-dS)

/-- Expected discounted payoff of a plan `σ` over its first `m` normal periods, after the list `h` of past test
results (latest first, `true` = rejected). In a normal period the payoff is `u(d)` at the chosen distance `d` and the
test rejects with probability `p(d)`; without a rejection `T` periods follow in which `R` is lost per period. -/
noncomputable def payoff (dS R : ℝ) (T : ℕ∞) (u p : ℝ → ℝ) (σ : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | m+1, h => u (σ h)+dS*(p (σ h)*payoff dS R T u p σ m (true :: h)+
      (1-p (σ h))*(-R*annuity dS T+skip dS T*payoff dS R T u p σ m (false :: h)))

/-- The value of a plan at the start of a normal period: the limit of `payoff`. -/
noncomputable def value (dS R : ℝ) (T : ℕ∞) (u p : ℝ → ℝ) (σ : List Bool → ℝ) (h : List Bool) : ℝ :=
  limUnder atTop fun m => payoff dS R T u p σ m h

/-- One normal period at distance `d` followed by the value `w`. -/
noncomputable def oneStep (dS R : ℝ) (T : ℕ∞) (u p : ℝ → ℝ) (w d : ℝ) : ℝ :=
  u d+dS*(p d*w+(1-p d)*(-R*annuity dS T+skip dS T*w))

section Plans

variable {dS R M : ℝ} {T : ℕ∞} {u p : ℝ → ℝ} {S : Set ℝ}

theorem skip_mem (h0 : 0 < dS) (h1 : dS < 1) : skip dS T ∈ Icc (0:ℝ) 1 := by
  unfold skip; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by positivity, pow_le_one₀ h0.le h1.le⟩

theorem annuity_nonneg (h0 : 0 < dS) (h1 : dS < 1) : 0 ≤ annuity dS T :=
  div_nonneg (by linarith [(skip_mem (T := T) h0 h1).2]) (by linarith)

theorem annuity_mul (h1 : dS < 1) : annuity dS T*(1-dS) = 1-skip dS T := div_mul_cancel₀ _ (by linarith)

/-- A stage game on the set `S` of distances: bounded payoff and a probability. -/
structure Stage (dS R M : ℝ) (u p : ℝ → ℝ) (S : Set ℝ) : Prop where
  d0 : 0 < dS
  d1 : dS < 1
  R0 : 0 ≤ R
  u_bd : ∀ d ∈ S, |u d| ≤ M
  p_mem : ∀ d ∈ S, p d ∈ Icc (0:ℝ) 1

variable (hS : Stage dS R M u p S)
include hS

theorem payoff_step {σ : List Bool → ℝ} (hσ : ∀ h, σ h ∈ S) (m : ℕ) (h : List Bool) :
    |payoff dS R T u p σ (m+1) h-payoff dS R T u p σ m h| ≤ (M+dS*(R*annuity dS T))*dS^m := by
  obtain ⟨s0, s1⟩ := skip_mem (T := T) hS.d0 hS.d1
  have ha := annuity_nonneg (T := T) hS.d0 hS.d1
  have hRa : 0 ≤ R*annuity dS T := mul_nonneg hS.R0 ha
  induction m generalizing h with
  | zero =>
    obtain ⟨p0, p1⟩ := hS.p_mem _ (hσ h)
    have h1 := hS.u_bd _ (hσ h)
    have e : payoff dS R T u p σ (0+1) h-payoff dS R T u p σ 0 h =
        u (σ h)-dS*((1-p (σ h))*(R*annuity dS T)) := by simp only [payoff]; ring
    rw [e, pow_zero, mul_one]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_of_nonneg (mul_nonneg hS.d0.le (mul_nonneg (by linarith) hRa))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hRa (by linarith)) hS.d0.le
  | succ m ih =>
    obtain ⟨p0, p1⟩ := hS.p_mem _ (hσ h)
    set X := (M+dS*(R*annuity dS T))*dS^m
    have h1 := ih (true :: h)
    have h2 := ih (false :: h)
    have hX : 0 ≤ X := (abs_nonneg _).trans h1
    have e : payoff dS R T u p σ (m+1+1) h-payoff dS R T u p σ (m+1) h =
        dS*(p (σ h)*(payoff dS R T u p σ (m+1) (true :: h)-payoff dS R T u p σ m (true :: h))+
          (1-p (σ h))*skip dS T*(payoff dS R T u p σ (m+1) (false :: h)-payoff dS R T u p σ m (false :: h))) := by
      have hrec (j : ℕ) (g : List Bool) : payoff dS R T u p σ (j+1) g = u (σ g)+
          dS*(p (σ g)*payoff dS R T u p σ j (true :: g)+
            (1-p (σ g))*(-R*annuity dS T+skip dS T*payoff dS R T u p σ j (false :: g))) := rfl
      rw [hrec (m+1) h, hrec m h]; ring
    rw [e, abs_mul, abs_of_pos hS.d0, pow_succ, ← mul_assoc, mul_comm _ dS]
    refine mul_le_mul_of_nonneg_left ?_ hS.d0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (mul_nonneg (by linarith) s0)]
    have h3 := mul_le_mul_of_nonneg_left h1 p0
    have h4 : (1-p (σ h))*skip dS T*|payoff dS R T u p σ (m+1) (false :: h)-payoff dS R T u p σ m (false :: h)| ≤
        (1-p (σ h))*X := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans h2
    linarith

theorem value_tendsto {σ : List Bool → ℝ} (hσ : ∀ h, σ h ∈ S) (h : List Bool) :
    Tendsto (fun m => payoff dS R T u p σ m h) atTop (𝓝 (value dS R T u p σ h)) := by
  refine (cauchySeq_of_le_geometric dS (M+dS*(R*annuity dS T)) hS.d1 fun m => ?_).tendsto_limUnder
  rw [dist_comm, Real.dist_eq]
  exact payoff_step hS hσ m h

/-- If `w` is at least what one period followed by `w` gives at every feasible distance, no plan is worth more than
`w`. -/
theorem value_le {w : ℝ} (hw : ∀ d ∈ S, oneStep dS R T u p w d ≤ w) {σ : List Bool → ℝ} (hσ : ∀ h, σ h ∈ S)
    (h : List Bool) : value dS R T u p σ h ≤ w := by
  obtain ⟨s0, s1⟩ := skip_mem (T := T) hS.d0 hS.d1
  have key (m : ℕ) : ∀ h, payoff dS R T u p σ m h ≤ w+dS^m*|w| := by
    induction m with
    | zero => intro h; simp only [payoff, pow_zero, one_mul]; linarith [neg_abs_le w]
    | succ m ih =>
      intro h
      obtain ⟨p0, p1⟩ := hS.p_mem _ (hσ h)
      have h1 := hw _ (hσ h)
      have hX : 0 ≤ dS^m*|w| := mul_nonneg (pow_nonneg hS.d0.le _) (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left (ih (true :: h)) p0
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (false :: h)) s0)
        (show 0 ≤ 1-p (σ h) by linarith)
      have h4 : (1-p (σ h))*(skip dS T*(dS^m*|w|)) ≤ (1-p (σ h))*(dS^m*|w|) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX s1) (by linarith)
      have h5 : p (σ h)*payoff dS R T u p σ m (true :: h)+
          (1-p (σ h))*(-R*annuity dS T+skip dS T*payoff dS R T u p σ m (false :: h)) ≤
          (p (σ h)*w+(1-p (σ h))*(-R*annuity dS T+skip dS T*w))+dS^m*|w| := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hS.d0.le
      unfold oneStep at h1
      simp only [payoff]
      rw [pow_succ]
      nlinarith
  have hlim : Tendsto (fun m : ℕ => w+dS^m*|w|) atTop (𝓝 w) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hS.d0.le hS.d1).mul_const |w|).const_add w
    simpa using this
  exact le_of_tendsto_of_tendsto' (value_tendsto hS hσ h) hlim fun m => key m h

/-- If one period at `d` followed by `w` gives at least `w`, the plan that always plays `d` is worth at least `w`. -/
theorem le_value {w d : ℝ} (hd : d ∈ S) (hw : w ≤ oneStep dS R T u p w d) (h : List Bool) :
    w ≤ value dS R T u p (fun _ => d) h := by
  obtain ⟨s0, s1⟩ := skip_mem (T := T) hS.d0 hS.d1
  obtain ⟨p0, p1⟩ := hS.p_mem _ hd
  have key (m : ℕ) : ∀ h, w-dS^m*|w| ≤ payoff dS R T u p (fun _ => d) m h := by
    induction m with
    | zero => intro h; simp only [payoff, pow_zero, one_mul]; linarith [le_abs_self w]
    | succ m ih =>
      intro h
      have hX : 0 ≤ dS^m*|w| := mul_nonneg (pow_nonneg hS.d0.le _) (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left (ih (true :: h)) p0
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (false :: h)) s0) (show 0 ≤ 1-p d by linarith)
      have h4 : (1-p d)*(skip dS T*(dS^m*|w|)) ≤ (1-p d)*(dS^m*|w|) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX s1) (by linarith)
      have h5 : (p d*w+(1-p d)*(-R*annuity dS T+skip dS T*w))-dS^m*|w| ≤
          p d*payoff dS R T u p (fun _ => d) m (true :: h)+
          (1-p d)*(-R*annuity dS T+skip dS T*payoff dS R T u p (fun _ => d) m (false :: h)) := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hS.d0.le
      unfold oneStep at hw
      simp only [payoff]
      rw [pow_succ]
      nlinarith
  have hlim : Tendsto (fun m : ℕ => w-dS^m*|w|) atTop (𝓝 w) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hS.d0.le hS.d1).mul_const |w|).const_sub w
    simpa using this
  exact le_of_tendsto_of_tendsto' hlim (value_tendsto hS (fun _ => hd) h) fun m => key m h

theorem denom_pos {d : ℝ} (hd : d ∈ S) : 0 < 1+dS*(1-p d)*annuity dS T := by
  have h1 := (hS.p_mem _ hd).2
  have h2 := annuity_nonneg (T := T) hS.d0 hS.d1
  have := mul_nonneg (mul_nonneg hS.d0.le (show 0 ≤ 1-p d by linarith)) h2
  linarith

/-- The value of playing `d` in every normal period: the closed form, and the equation it solves. -/
theorem stationary_value {d : ℝ} (hd : d ∈ S) (h : List Bool) :
    value dS R T u p (fun _ => d) h = (u d-dS*(1-p d)*R*annuity dS T)/((1-dS)*(1+dS*(1-p d)*annuity dS T)) ∧
    oneStep dS R T u p (value dS R T u p (fun _ => d) h) d = value dS R T u p (fun _ => d) h := by
  set w := (u d-dS*(1-p d)*R*annuity dS T)/((1-dS)*(1+dS*(1-p d)*annuity dS T)) with hw
  have h1 := denom_pos (T := T) hS hd
  have h2 : 0 < 1-dS := by linarith [hS.d1]
  have h3 : w*((1-dS)*(1+dS*(1-p d)*annuity dS T)) = u d-dS*(1-p d)*R*annuity dS T := div_mul_cancel₀ _ (by positivity)
  have hone : oneStep dS R T u p w d = w := by
    unfold oneStep
    have e := annuity_mul (T := T) hS.d1
    linear_combination (-1:ℝ)*h3+w*dS*(1-p d)*e
  have hSd : Stage dS R M u p {d} := ⟨hS.d0, hS.d1, hS.R0, fun x hx => by rw [hx]; exact hS.u_bd _ hd,
    fun x hx => by rw [hx]; exact hS.p_mem _ hd⟩
  have hv : value dS R T u p (fun _ => d) h = w :=
    le_antisymm (value_le hSd (fun x hx => by rw [mem_singleton_iff.mp hx, hone]) (fun _ => mem_singleton d) h)
      (le_value hS hd hone.ge h)
  exact ⟨hv, by rw [hv]; exact hone⟩

/-- If one period at `x` followed by `w` gives more than `w`, always playing `x` is worth more than `w`. -/
theorem improve_stationary {w x : ℝ} (hx : x ∈ S) (hgt : w < oneStep dS R T u p w x) :
    oneStep dS R T u p w x ≤ value dS R T u p (fun _ => x) [] := by
  obtain ⟨s0, s1⟩ := skip_mem (T := T) hS.d0 hS.d1
  obtain ⟨p0, p1⟩ := hS.p_mem _ hx
  refine le_value hS hx ?_ []
  set y := oneStep dS R T u p w x with hy
  have e : oneStep dS R T u p y x-y = dS*(p x+(1-p x)*skip dS T)*(y-w) := by
    nth_rewrite 2 [hy]; unfold oneStep; ring
  have : 0 ≤ dS*(p x+(1-p x)*skip dS T)*(y-w) :=
    mul_nonneg (mul_nonneg hS.d0.le (add_nonneg p0 (mul_nonneg (by linarith) s0))) (by linarith)
  linarith

/-- **A stationary plan is optimal among all plans exactly when it attains the maximum in the equation for the
values.** -/
theorem stationary_optimal_iff {d : ℝ} (hd : d ∈ S) :
    (∀ σ : List Bool → ℝ, (∀ h, σ h ∈ S) → ∀ h, value dS R T u p σ h ≤ value dS R T u p (fun _ => d) h) ↔
    IsMaxOn (oneStep dS R T u p (value dS R T u p (fun _ => d) [])) S d := by
  have hc (h : List Bool) : value dS R T u p (fun _ => d) h = value dS R T u p (fun _ => d) [] := by
    rw [(stationary_value hS hd h).1, (stationary_value hS hd []).1]
  set w := value dS R T u p (fun _ => d) [] with hw
  have hfix : oneStep dS R T u p w d = w := (stationary_value hS hd []).2
  constructor
  · intro hopt x hx
    show oneStep dS R T u p w x ≤ oneStep dS R T u p w d
    rw [hfix]
    by_contra hcon
    have hgt := not_le.mp hcon
    have h2 := improve_stationary (T := T) hS hx hgt
    linarith [hopt (fun _ => x) (fun _ => hx) []]
  · intro hmax σ hσ h
    rw [hc h]
    exact value_le hS (fun x hx => (hmax hx).trans hfix.le) hσ h

/-- The gap between the values of a normal period and of a restriction. -/
theorem gap_formula {d : ℝ} (hd : d ∈ S) :
    let Vn := value dS R T u p (fun _ => d) []
    Vn-(-R*annuity dS T+skip dS T*Vn) = annuity dS T*(R+u d)/(1+dS*(1-p d)*annuity dS T) := by
  intro Vn
  have h1 := denom_pos (T := T) hS hd
  have h2 := (stationary_value (T := T) hS hd []).2
  have e := annuity_mul (T := T) hS.d1
  rw [eq_div_iff h1.ne']
  unfold oneStep at h2
  change u d+dS*(p d*Vn+(1-p d)*(-R*annuity dS T+skip dS T*Vn)) = Vn at h2
  linear_combination (-annuity dS T)*h2-Vn*e

end Plans

/-! ### The repeated surveillance game -/

section Repeated

variable {α k L B δ0 c N n dS : ℝ} {T : ℕ∞}

/-- The rejection probability `Φ(√(2cNδⁿ) - z_α)` of the one-sided Gaussian test at distance `δ`. -/
noncomputable def rejectProb (α c N n δ : ℝ) : ℝ := Pd1 α (c*N*δ^n)

/-- The group's payoff in a normal period: minus the inquiry cost and the distortion cost. -/
noncomputable def groupPayoff (α k L δ0 c N n δ : ℝ) : ℝ := -(L*rejectProb α c N n δ+k*(δ0-δ)^2)

/-- The value of a plan of the group, when a restriction of `T` periods costs it `B` per period. -/
noncomputable def groupValue (dS B : ℝ) (T : ℕ∞) (α k L δ0 c N n : ℝ) (σ : List Bool → ℝ) (h : List Bool) : ℝ :=
  value dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) σ h

/-- `σ` is a plan of the group: distances in `[0, δ₀]`. -/
def IsPlan (δ0 : ℝ) (σ : List Bool → ℝ) : Prop := ∀ h, σ h ∈ Icc 0 δ0

/-- The value of an optimal plan: the supremum over plans. -/
noncomputable def optValue (dS B : ℝ) (T : ℕ∞) (α k L δ0 c N n : ℝ) : ℝ :=
  sSup {x | ∃ σ, IsPlan δ0 σ ∧ x = groupValue dS B T α k L δ0 c N n σ []}

/-- Playing `δ` in every normal period is optimal among all plans. -/
def StationaryOptimal (dS B : ℝ) (T : ℕ∞) (α k L δ0 c N n δ : ℝ) : Prop :=
  δ ∈ Icc 0 δ0 ∧ ∀ σ, IsPlan δ0 σ → ∀ h, groupValue dS B T α k L δ0 c N n σ h ≤ groupValue dS B T α k L δ0 c N n (fun
      _ => δ) h

theorem group_stage (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) :
    Stage dS B (L+k*δ0^2) (groupPayoff α k L δ0 c N n) (rejectProb α c N n) (Icc 0 δ0) := by
  have hp (d : ℝ) : rejectProb α c N n d ∈ Icc (0:ℝ) 1 := ⟨Phi_nonneg _, Phi_le_one _⟩
  refine ⟨h0, h1, hB, fun d hd => ?_, fun d _ => hp d⟩
  have h2 : 0 ≤ L*rejectProb α c N n d := mul_nonneg hL (hp d).1
  have h3 : L*rejectProb α c N n d ≤ L := mul_le_of_le_one_right hL (hp d).2
  have h4 : 0 ≤ k*(δ0-d)^2 := by positivity
  have h5 : k*(δ0-d)^2 ≤ k*δ0^2 := mul_le_mul_of_nonneg_left (by nlinarith [hd.1, hd.2]) hk
  unfold groupPayoff
  rw [abs_neg, abs_of_nonneg (by linarith)]
  linarith

/-- The one-period problem at given values is the one-shot problem at the stake `L - δ_S(V_n - V_p)`. -/
theorem oneStep_eq (w d : ℝ) :
    oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) w d =
      dS*(-B*annuity dS T+skip dS T*w)-
        groupCostR (Pd1 α) k (L-dS*(w-(-B*annuity dS T+skip dS T*w))) δ0 c N n d := by
  unfold oneStep groupPayoff groupCostR rejectProb; ring

/-- **Proposition T19.2(i).** At continuation values `V_n` and `V_p`, the distances that are best in a normal period are
the optimal distances of the one-shot problem of Theorem S9.4 with the inquiry cost `L_eff = L - δ_S(V_n - V_p)`. If the
group plays the same distance in every normal period, with rejection probability `P` and one-period loss `ℓ`, then
`V_n - V_p = a_T(B - ℓ)/(1 + δ_S(1 - P)a_T)`. -/
theorem appendix_T19_2_i (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) :
    (∀ Vn δ, δ ∈ Icc 0 δ0 → let Vp := -B*annuity dS T+skip dS T*Vn
      (IsMaxOn (fun δ => -(L*rejectProb α c N n δ)-k*(δ0-δ)^2+
          dS*(rejectProb α c N n δ*Vn+(1-rejectProb α c N n δ)*Vp)) (Icc 0 δ0) δ ↔
        IsOptimalDistanceR (Pd1 α) k (L-dS*(Vn-Vp)) δ0 c N n δ)) ∧
    ∀ δ ∈ Icc 0 δ0, let Vn := groupValue dS B T α k L δ0 c N n (fun _ => δ) []
      let Vp := -B*annuity dS T+skip dS T*Vn
      Vn-Vp = annuity dS T*(B-(L*rejectProb α c N n δ+k*(δ0-δ)^2))/(1+dS*(1-rejectProb α c N n δ)*annuity dS T) := by
  constructor
  · intro Vn δ hδ Vp
    have e (x : ℝ) : -(L*rejectProb α c N n x)-k*(δ0-x)^2+dS*(rejectProb α c N n x*Vn+(1-rejectProb α c N n x)*Vp) =
        dS*Vp-groupCostR (Pd1 α) k (L-dS*(Vn-Vp)) δ0 c N n x := by
      rw [← oneStep_eq (T := T) (B := B)]; unfold oneStep groupPayoff; ring
    constructor
    · intro h
      refine ⟨hδ, fun x hx => ?_⟩
      have h2 := h hx
      simp only [mem_ofPred_eq, e] at h2
      linarith
    · intro h x hx
      have h2 := h.2 x hx
      simp only [mem_ofPred_eq, e]
      linarith
  · intro δ hδ
    exact gap_formula (group_stage hk hL hB h0 h1) hδ

theorem stationary_iff (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) {δ : ℝ} (hδ : δ ∈ Icc 0 δ0) :
    let Vn := groupValue dS B T α k L δ0 c N n (fun _ => δ) []
    StationaryOptimal dS B T α k L δ0 c N n δ ↔
      IsOptimalDistanceR (Pd1 α) k (L-dS*(Vn-(-B*annuity dS T+skip dS T*Vn))) δ0 c N n δ := by
  intro Vn
  have h2 := stationary_optimal_iff (T := T) (group_stage (α := α) (c := c) (N := N) (n := n) hk hL hB h0 h1) hδ
  have key (x : ℝ) := oneStep_eq (dS := dS) (B := B) (T := T) (α := α) (k := k) (L := L) (δ0 := δ0) (c := c) (N := N)
    (n := n) Vn x
  constructor
  · intro h
    have h3 := h2.mp h.2
    refine ⟨hδ, fun x hx => ?_⟩
    have h4 : oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) Vn x ≤
      oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) Vn δ := h3 hx
    rw [key, key] at h4
    linarith
  · intro h
    refine ⟨hδ, h2.mpr fun x hx => ?_⟩
    have h4 := h.2 x hx
    show oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) Vn x ≤
      oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) Vn δ
    rw [key, key]
    linarith

theorem Pd1_deriv {J : ℝ} (hJ : 0 < J) : ∃ P', 0 < P' ∧ HasDerivAt (Pd1 α) P' J := by
  have h1 : HasDerivAt (fun J : ℝ => Real.sqrt (2*J)) (2/(2*Real.sqrt (2*J))) J := by
    have := ((hasDerivAt_id' J).const_mul 2).sqrt (by positivity)
    simpa using this
  have h2 := (Phi_hasDerivAt (Real.sqrt (2*J)-zq α)).comp J (h1.sub_const (zq α))
  have hs : 0 < Real.sqrt (2*J) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨_, mul_pos (stdPDF_pos _) (by positivity), h2⟩

/-- **Proposition T19.2(ii).** Full separation in every normal period is optimal among all plans if and only if `δ_S
a_T(B - L) ≥ L`; for a permanent restriction this reads `δ_S ≥ L/B`; and it fails when `B ≤ L`. The condition contains
none of `N, α, c, n, c_d`. -/
theorem appendix_T19_2_ii (hk : 0 < k) (hL : 0 < L) (hB : 0 < B) (h0 : 0 < dS) (h1 : dS < 1) (hδ0 : 0 < δ0)
    (hc : 0 < c) (hN : 0 < N) (hn : 0 < n) :
    (StationaryOptimal dS B T α k L δ0 c N n δ0 ↔ L ≤ dS*annuity dS T*(B-L)) ∧
    (L ≤ dS*annuity dS ⊤*(B-L) ↔ L/B ≤ dS) ∧
    (B ≤ L → ¬ L ≤ dS*annuity dS T*(B-L)) := by
  have hmem : δ0 ∈ Icc 0 δ0 := ⟨hδ0.le, le_rfl⟩
  have ha := annuity_nonneg (T := T) h0 h1
  have hst := group_stage (α := α) (c := c) (N := N) (n := n) (δ0 := δ0) hk.le hL.le hB.le h0 h1
  refine ⟨?_, ?_, fun h hcon => ?_⟩
  · refine Iff.trans (stationary_iff (T := T) (α := α) (c := c) (N := N) (n := n) hk.le hL.le hB.le h0 h1 hmem) ?_
    set Vn := groupValue dS B T α k L δ0 c N n (fun _ => δ0) [] with hVn
    have hgap := (appendix_T19_2_i (α := α) (c := c) (N := N) (n := n) (T := T) hk.le hL.le hB.le h0 h1).2 δ0 hmem
    simp only [← hVn, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hgap
    set P1 := rejectProb α c N n δ0 with hP1
    have hden : 0 < 1+dS*(1-P1)*annuity dS T := denom_pos (T := T) hst hmem
    set Leff := L-dS*(Vn-(-B*annuity dS T+skip dS T*Vn)) with hLe
    have hsign : Leff ≤ 0 ↔ L ≤ dS*annuity dS T*(B-L) := by
      rw [hLe, hgap, sub_nonpos, mul_div_assoc', le_div_iff₀ hden]
      constructor <;> intro h <;> nlinarith
    rw [← hsign]
    constructor
    · intro hopt
      by_contra hcon
      obtain ⟨P', hP', hd⟩ := Pd1_deriv (α := α) (J := c*N*δ0^n) (by have := Real.rpow_pos_of_pos hδ0 n; positivity)
      exact lt_irrefl _ (supp_S11_1_i hn hδ0 (not_le.mp hcon) hc hN hd hP' hopt)
    · intro hle
      refine ⟨hmem, fun x hx => ?_⟩
      unfold groupCostR
      have h2 : Pd1 α (c*N*x^n) ≤ Pd1 α (c*N*δ0^n) :=
        Pd1_mono α (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hn.le) (by positivity))
      have h3 := mul_le_mul_of_nonpos_left h2 hle
      have h4 : 0 ≤ k*(δ0-x)^2 := by positivity
      rw [sub_self]; linarith
  · have h2 : 0 < 1-dS := by linarith
    have e : annuity dS ⊤ = 1/(1-dS) := by simp [annuity, skip]
    rw [e, div_le_iff₀ hB, show dS*(1/(1-dS))*(B-L) = dS*(B-L)/(1-dS) by ring, le_div_iff₀ h2]
    constructor <;> intro h <;> linarith
  · have : dS*annuity dS T*(B-L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0.le ha) (by linarith)
    linarith

theorem rejectProb_tendsto (hδ0 : 0 < δ0) (hc : 0 < c) : Tendsto (fun N : ℝ => rejectProb α c N n δ0) atTop (𝓝 1) := by
  have hr := Real.rpow_pos_of_pos hδ0 n
  have h1 : Tendsto (fun N : ℝ => 2*(c*N*δ0^n)) atTop atTop := by
    have := tendsto_id.const_mul_atTop (show 0 < 2*c*δ0^n by positivity)
    refine this.congr fun N => ?_
    simp only [id]; ring
  have h2 := Real.tendsto_sqrt_atTop.comp h1
  exact tendsto_Phi_atTop.comp (tendsto_atTop_add_const_right _ (-zq α) h2)

/-- **Proposition T19.2(iii).** When the group separates in every normal period, the supervisor's value of the rule at
the start of a normal period is the printed `W_n` (`K` per period of a restriction, `v` per normal period); it is
positive if and only if `v > δ_S(1-P₁)K a_T`; `P₁ → 1`, and the value is positive for all large `N` if `V_det(1-α) >
C(α)`. Under high stakes the payoff of committing to `α` in the one-shot game is negative at every best response for
all large `N`. -/
theorem appendix_T19_2_iii {K Vdet Cα : ℝ} (hK : 0 ≤ K) (h0 : 0 < dS) (h1 : dS < 1) (hδ0 : 0 < δ0) (hc : 0 < c) :
    (∀ N v : ℝ, let P1 := rejectProb α c N n δ0
      value dS K T (fun _ => v) (rejectProb α c N n) (fun _ => δ0) [] =
        (v-dS*(1-P1)*K*annuity dS T)/((1-dS)*(1+dS*(1-P1)*annuity dS T)) ∧
      (0 < value dS K T (fun _ => v) (rejectProb α c N n) (fun _ => δ0) [] ↔ dS*(1-P1)*K*annuity dS T < v)) ∧
    Tendsto (fun N : ℝ => rejectProb α c N n δ0) atTop (𝓝 1) ∧
    (Cα < Vdet*(1-α) → ∀ᶠ N : ℝ in atTop,
      0 < value dS K T (fun _ => Vdet*(rejectProb α c N n δ0-α)-Cα) (rejectProb α c N n) (fun _ => δ0) []) ∧
    (0 < α → α < 1/2 → 0 < k → 0 < L → 2 < n → k*δ0^2 < L*(1-α) → 0 ≤ Vdet → 0 < Cα → ∀ᶠ N : ℕ in atTop, ∀ d,
      IsBestResponse (P1meas α) k L δ0 c n N d → Vdet*(P1meas α (snr c n N d)-α)-Cα < 0) := by
  have hval (N v : ℝ) : value dS K T (fun _ => v) (rejectProb α c N n) (fun _ => δ0) [] =
        (v-dS*(1-rejectProb α c N n δ0)*K*annuity dS T)/((1-dS)*(1+dS*(1-rejectProb α c N n δ0)*annuity dS T)) ∧
      (0 < value dS K T (fun _ => v) (rejectProb α c N n) (fun _ => δ0) [] ↔
        dS*(1-rejectProb α c N n δ0)*K*annuity dS T < v) := by
    have hst : Stage dS K |v| (fun _ => v) (rejectProb α c N n) {δ0} :=
      ⟨h0, h1, hK, fun _ _ => le_rfl, fun d _ => ⟨Phi_nonneg _, Phi_le_one _⟩⟩
    have h2 := (stationary_value (T := T) hst (mem_singleton δ0) []).1
    have h3 := denom_pos (T := T) hst (mem_singleton δ0)
    refine ⟨h2, ?_⟩
    rw [h2, div_pos_iff_of_pos_right (mul_pos (by linarith) h3), sub_pos]
  refine ⟨hval, rejectProb_tendsto hδ0 hc, fun h => ?_, fun a1 a2 a3 a4 a5 a6 a7 a8 => ?_⟩
  · have hP := rejectProb_tendsto (α := α) (n := n) hδ0 hc
    have h2 : Tendsto (fun N : ℝ => Vdet*(rejectProb α c N n δ0-α)-Cα-dS*(1-rejectProb α c N n δ0)*K*annuity dS T) atTop
        (𝓝 (Vdet*(1-α)-Cα-dS*(1-1)*K*annuity dS T)) :=
      (((hP.sub_const α).const_mul Vdet).sub_const Cα).sub ((((hP.const_sub 1).const_mul dS).mul_const K).mul_const _)
    filter_upwards [h2.eventually (lt_mem_nhds (show (0:ℝ) < Vdet*(1-α)-Cα-dS*(1-1)*K*annuity dS T by simp; linarith))]
      with N hN
    exact (hval N _).2.mpr (by linarith)
  · filter_upwards [(S11_2_i_oneSided a1 a2 a3 a4 hδ0 hc a5 a6 (show 0 < Cα/(Vdet+1) by positivity)).2] with N hN d hd
    have h2 := (abs_lt.mp (hN α ⟨le_rfl, le_rfl⟩ d hd).2.2.2.2.1).2
    rw [lt_div_iff₀ (by linarith)] at h2
    rcases le_total (P1meas α (snr c n N d)-α) 0 with h3 | h3
    · linarith [mul_nonpos_of_nonneg_of_nonpos a7 h3]
    · nlinarith

/-- Both values of optimal play lie in `[-max(B, L)/(1-δ_S), 0]`. -/
theorem optValue_bounds (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) (hδ0 : 0 ≤ δ0) :
    let Vn := optValue dS B T α k L δ0 c N n
    let Vp := -B*annuity dS T+skip dS T*Vn
    Vn ∈ Icc (-(max B L/(1-dS))) 0 ∧ Vp ∈ Icc (-(max B L/(1-dS))) 0 := by
  intro Vn Vp
  have h2 : 0 < 1-dS := by linarith
  set X := max B L/(1-dS) with hX
  have hm0 : 0 ≤ max B L := hB.trans (le_max_left _ _)
  have hX0 : 0 ≤ X := by positivity
  have hXe : X*(1-dS) = max B L := div_mul_cancel₀ _ h2.ne'
  obtain ⟨s0, s1⟩ := skip_mem (T := T) h0 h1
  have ha := annuity_nonneg (T := T) h0 h1
  have hae := annuity_mul (T := T) h1
  have hst := group_stage (α := α) (c := c) (N := N) (n := n) (δ0 := δ0) hk hL hB h0 h1
  have hup (σ : List Bool → ℝ) (hσ : IsPlan δ0 σ) : groupValue dS B T α k L δ0 c N n σ [] ≤ 0 := by
    refine value_le hst (fun d hd => ?_) hσ []
    obtain ⟨p0, p1⟩ := hst.p_mem d hd
    have h3 : 0 ≤ L*rejectProb α c N n d+k*(δ0-d)^2 := by
      have := mul_nonneg hL p0; positivity
    have h4 : 0 ≤ dS*((1-rejectProb α c N n d)*(B*annuity dS T)) :=
      mul_nonneg h0.le (mul_nonneg (by linarith) (mul_nonneg hB ha))
    unfold oneStep groupPayoff; nlinarith
  have hbase : (groupValue dS B T α k L δ0 c N n (fun _ => δ0) []) ∈
      {x | ∃ σ, IsPlan δ0 σ ∧ x = groupValue dS B T α k L δ0 c N n σ []} := ⟨_, fun _ => ⟨hδ0, le_rfl⟩, rfl⟩
  have hlow : -X ≤ groupValue dS B T α k L δ0 c N n (fun _ => δ0) [] := by
    refine le_value hst (⟨hδ0, le_rfl⟩ : δ0 ∈ Icc 0 δ0) ?_ []
    obtain ⟨p0, p1⟩ := hst.p_mem δ0 ⟨hδ0, le_rfl⟩
    set P1 := rejectProb α c N n δ0
    have h3 : L*P1 ≤ max B L*P1 := mul_le_mul_of_nonneg_right (le_max_right _ _) p0
    have h4 : B*annuity dS T+skip dS T*X ≤ X := by
      have h5 : B*annuity dS T ≤ max B L*annuity dS T := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
      have h6 : max B L*annuity dS T = X*(1-skip dS T) := by rw [← hXe, ← hae]; ring
      linarith
    have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h0.le (show 0 ≤ 1-P1 by linarith))
    have h8 : max B L*P1 ≤ max B L := mul_le_of_le_one_right hm0 p1
    show -X ≤ oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) (-X) δ0
    have e : oneStep dS B T (groupPayoff α k L δ0 c N n) (rejectProb α c N n) (-X) δ0 =
        -(L*P1)-dS*(P1*X)-dS*(1-P1)*(B*annuity dS T+skip dS T*X) := by
      unfold oneStep groupPayoff; ring
    rw [e]
    nlinarith
  have hVn : Vn ∈ Icc (-X) 0 := by
    refine ⟨hlow.trans (le_csSup ⟨0, ?_⟩ hbase), csSup_le ⟨_, hbase⟩ ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩; exact hup σ hσ
    · rintro _ ⟨σ, hσ, rfl⟩; exact hup σ hσ
  refine ⟨hVn, ?_, ?_⟩
  · have h5 : B*annuity dS T ≤ max B L*annuity dS T := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    have h6 : max B L*annuity dS T = X*(1-skip dS T) := by rw [← hXe, ← hae]; ring
    have h7 := mul_le_mul_of_nonneg_left hVn.1 s0
    show -X ≤ -B*annuity dS T+skip dS T*Vn
    linarith
  · have h7 := mul_nonneg hB ha
    have h8 := mul_nonpos_of_nonneg_of_nonpos s0 hVn.2
    show -B*annuity dS T+skip dS T*Vn ≤ 0
    linarith

/-- The effective stake of optimal play, `L - δ_S(V_n - V_p)`. -/
noncomputable def effStake (dS B : ℝ) (T : ℕ∞) (α k L δ0 c N n : ℝ) : ℝ :=
  L-dS*(optValue dS B T α k L δ0 c N n-(-B*annuity dS T+skip dS T*optValue dS B T α k L δ0 c N n))

/-- **Proposition T19.2(iv), the bound and the stakes.** `|δ_S(V_n - V_p)| ≤ δ_S max(B, L)/(1 - δ_S)`; the group's
objectives at the effective stake and at `L` differ by at most this number at every distance; and if `{L - δ_S max(B,
L)/(1 - δ_S)}(1 - α) > c_dδ₀²` the effective stake is high in the sense of Proposition S11.2(i). -/
theorem appendix_T19_2_iv_bound (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) (hδ0 : 0 ≤ δ0)
    (hα : α < 1) :
    |effStake dS B T α k L δ0 c N n-L| ≤ dS*max B L/(1-dS) ∧
    (∀ δ, |groupCostR (Pd1 α) k (effStake dS B T α k L δ0 c N n) δ0 c N n δ-groupCostR (Pd1 α) k L δ0 c N n δ| ≤
      dS*max B L/(1-dS)) ∧
    (k*δ0^2 < (L-dS*max B L/(1-dS))*(1-α) → k*δ0^2 < effStake dS B T α k L δ0 c N n*(1-α)) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := optValue_bounds (T := T) (α := α) (c := c) (N := N) (n := n) hk hL hB h0 h1 hδ0
  set Vn := optValue dS B T α k L δ0 c N n
  set X := max B L/(1-dS) with hX
  have e : dS*max B L/(1-dS) = dS*X := by rw [hX]; ring
  have h2 : |effStake dS B T α k L δ0 c N n-L| ≤ dS*X := by
    have e1 : effStake dS B T α k L δ0 c N n-L = -(dS*(Vn-(-B*annuity dS T+skip dS T*Vn))) := by unfold effStake; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos h0]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [abs_le]; constructor <;> linarith
  rw [e]
  refine ⟨h2, fun δ => ?_, fun h => ?_⟩
  · have e1 : groupCostR (Pd1 α) k (effStake dS B T α k L δ0 c N n) δ0 c N n δ-groupCostR (Pd1 α) k L δ0 c N n δ =
        (effStake dS B T α k L δ0 c N n-L)*Pd1 α (c*N*δ^n) := by unfold groupCostR; ring
    rw [e1, abs_mul, abs_of_nonneg (show 0 ≤ Pd1 α (c*N*δ^n) from Phi_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Pd1_le_one α _)).trans h2
  · have h3 := (abs_le.mp h2).1
    have h4 := mul_le_mul_of_nonneg_right (show L-dS*X ≤ effStake dS B T α k L δ0 c N n by linarith)
      (show 0 ≤ 1-α by linarith)
    linarith

/-- A distance that is optimal in every normal period is optimal in the one-shot problem at the effective stake. -/
theorem optimal_at_effStake (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) {δ : ℝ}
    (hopt : StationaryOptimal dS B T α k L δ0 c N n δ) :
    IsOptimalDistanceR (Pd1 α) k (effStake dS B T α k L δ0 c N n) δ0 c N n δ := by
  have h2 := (stationary_iff hk hL hB h0 h1 hopt.1).mp hopt
  have e : optValue dS B T α k L δ0 c N n = groupValue dS B T α k L δ0 c N n (fun _ => δ) [] := by
    refine IsGreatest.csSup_eq ⟨⟨_, fun _ => hopt.1, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hopt.2 σ hσ []
  unfold effStake
  rw [e]; exact h2

/-- An optimal plan exists: some distance, played in every normal period, is optimal among all plans. -/
theorem exists_stationary_optimal (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (h0 : 0 < dS) (h1 : dS < 1) (hδ0 : 0 ≤ δ0)
    (hn : 0 < n) : ∃ δ, StationaryOptimal dS B T α k L δ0 c N n δ := by
  have hst := group_stage (α := α) (c := c) (N := N) (n := n) (δ0 := δ0) hk hL hB h0 h1
  have hp : Continuous (rejectProb α c N n) := by
    have h2 : Continuous fun δ : ℝ => δ^n := Real.continuous_rpow_const hn.le
    have h3 := continuous_Pd1 α
    unfold rejectProb
    fun_prop
  have hu : Continuous (groupPayoff α k L δ0 c N n) := by unfold groupPayoff; fun_prop
  have hcont : ContinuousOn (fun d => groupValue dS B T α k L δ0 c N n (fun _ => d) []) (Icc 0 δ0) := by
    have h2 : ContinuousOn (fun d => (groupPayoff α k L δ0 c N n d-dS*(1-rejectProb α c N n d)*B*annuity dS T)/
        ((1-dS)*(1+dS*(1-rejectProb α c N n d)*annuity dS T))) (Icc 0 δ0) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun d hd =>
        (mul_pos (show 0 < 1-dS by linarith) (denom_pos (T := T) hst hd)).ne'
    exact h2.congr fun d hd => (stationary_value (T := T) hst hd []).1
  obtain ⟨δ, hδ, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hδ0⟩ hcont
  refine ⟨δ, hδ, (stationary_optimal_iff (T := T) hst hδ).mpr fun x hx => ?_⟩
  have hfix := (stationary_value (T := T) hst hδ []).2
  show oneStep _ _ _ _ _ _ x ≤ oneStep _ _ _ _ _ _ δ
  rw [hfix]
  by_contra hcon
  have h2 := improve_stationary (T := T) hst hx (not_le.mp hcon)
  have h3 : groupValue dS B T α k L δ0 c N n (fun _ => x) [] ≤ groupValue dS B T α k L δ0 c N n (fun _ => δ) [] :=
      hmax hx
  unfold groupValue at h3
  linarith

/-- **Proposition T19.2(iv), the myopic limit.** Along `δ_S → 0` (restriction lengths may vary), the effective stake
tends to `L`, the group's objective converges to the one-shot objective uniformly in the distance, and every limit of
distances that are optimal in a normal period at the values of optimal play is optimal in the one-shot game. By
`optimal_at_effStake` this covers the distances of the stationary optimal plans, which exist by
`exists_stationary_optimal`. -/
theorem appendix_T19_2_iv_limit (hk : 0 ≤ k) (hL : 0 ≤ L) (hB : 0 ≤ B) (hδ0 : 0 ≤ δ0) (hα : α < 1) (hn : 0 < n)
    (ds : ℕ → ℝ) (Ts : ℕ → ℕ∞) (hds : ∀ i, ds i ∈ Ioo (0:ℝ) 1) (hlim : Tendsto ds atTop (𝓝 0)) :
    Tendsto (fun i => effStake (ds i) B (Ts i) α k L δ0 c N n) atTop (𝓝 L) ∧
    TendstoUniformlyOn (fun i δ => groupCostR (Pd1 α) k (effStake (ds i) B (Ts i) α k L δ0 c N n) δ0 c N n δ)
      (groupCostR (Pd1 α) k L δ0 c N n) atTop (Icc 0 δ0) ∧
    ∀ (δs : ℕ → ℝ) (δ : ℝ), (∀ i, IsOptimalDistanceR (Pd1 α) k (effStake (ds i) B (Ts i) α k L δ0 c N n) δ0 c N n (δs
        i)) →
      MapClusterPt δ atTop δs → IsOptimalDistanceR (Pd1 α) k L δ0 c N n δ := by
  set e : ℕ → ℝ := fun i => ds i*max B L/(1-ds i) with he
  have hb (i : ℕ) := appendix_T19_2_iv_bound (T := Ts i) (α := α) (c := c) (N := N) (n :=
      n) hk hL hB (hds i).1 (hds i).2
    hδ0 hα
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => ds i*max B L/(1-ds i)) atTop (𝓝 (0*max B L/(1-0))) :=
      (hlim.mul_const _).div (hlim.const_sub 1) (by norm_num)
    rw [zero_mul, zero_div] at h1
    exact h1
  have hcont : Continuous (groupCostR (Pd1 α) k L δ0 c N n) := by
    have h1 : Continuous fun δ : ℝ => δ^n := Real.continuous_rpow_const hn.le
    have h2 := continuous_Pd1 α
    unfold groupCostR
    fun_prop
  refine ⟨?_, ?_, fun δs δ hopt hcl => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hb i).1) he0
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he0.eventually (gt_mem_nhds hε)] with i hi δ _
    rw [dist_comm, Real.dist_eq]
    exact ((hb i).2.1 δ).trans_lt hi
  · have hmem : δ ∈ Icc 0 δ0 := isClosed_Icc.mem_of_mapClusterPt hcl (Eventually.of_forall fun i => (hopt i).1)
    refine ⟨hmem, fun x hx => ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- frequently the objective at `δs i` is close to the one at `δ`, and `e i` is small
    have h1 : ∃ᶠ i in atTop, groupCostR (Pd1 α) k L δ0 c N n δ < groupCostR (Pd1 α) k L δ0 c N n (δs i)+ε/2 := by
      have h2 : ∀ᶠ y in 𝓝 δ, groupCostR (Pd1 α) k L δ0 c N n δ-ε/2 < groupCostR (Pd1 α) k L δ0 c N n y :=
        hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
      exact (mapClusterPt_iff_frequently.mp hcl _ h2).mono fun i hi => by
        have hi' : groupCostR (Pd1 α) k L δ0 c N n δ-ε/2 < groupCostR (Pd1 α) k L δ0 c N n (δs i) := hi
        linarith
    obtain ⟨i, hi1, hi2⟩ := (h1.and_eventually (he0.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
    have h3 := (hopt i).2 x hx
    have h4 := (abs_le.mp ((hb i).2.1 (δs i))).1
    have h5 := (abs_le.mp ((hb i).2.1 x)).2
    change e i < ε/4 at hi2
    change -(e i) ≤ _ at h4
    change _ ≤ e i at h5
    linarith

end Repeated

end Paper1Revision95C
