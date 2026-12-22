import Mathlib
import Proofs.Formal.MF_NettingAtom
import Proofs.Formal.MF_SmoothClarke

/-!
# `thm:bang_bang_mechanism`, `thm:conservation_law` (inequality and regimes)

Everything is stated over a probability space `(Ω, μ)` with real expectations.

Encoding (read before trusting a statement):
* `u0 : Ω → ℝ` is the firm's other flow, `pAtom μ u0 = μ(u0 = 0)`.
* `Twin μ` is an appended sleeve: an integrable signal `s` with `E|s| > 0`, a gross profit function
  and its right derivative `g` at `0`.
* `netFee`/`grossFee` are the expected incremental fees of exposure `w` on firm-netted and on
  segregated sleeve-level billing.
* `Locked fee k` is the paper's lock: the net objective of `k` has a right derivative at `0` and it
  is `≤ 0`.
* Under a policy `(τ, q)` the firm bills net when `q = 0` (permitted netting) and complies with
  segregated gross billing when `q ≥ 1/m` (`complies_iff` proves that this is exactly the
  no-commingling incentive constraint for `τ > 0`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom

namespace V77BangBang

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An appended sleeve: signal, gross profit, marginal gross profit at dormancy. -/
structure Twin (μ : Measure Ω) where
  s : Ω → ℝ
  Pig : ℝ → ℝ
  g : ℝ
  integrable_s : Integrable s μ
  mu_pos : 0 < ∫ ω, |s ω| ∂μ
  hasDeriv : HasDerivWithinAt Pig g (Ioi 0) 0

/-- `g`-bounded: `|g| ≤ ḡ E|s|`. -/
def Twin.Bounded {μ : Measure Ω} (k : Twin μ) (gbar : ℝ) : Prop :=
  |k.g| ≤ gbar * ∫ ω, |k.s ω| ∂μ

/-- Balanced spread twin: `E[|s| | u0 = 0] = E|s|` and `E[sgn(u0) s] = 0`. -/
structure Twin.Balanced {μ : Measure Ω} (k : Twin μ) (u0 : Ω → ℝ) : Prop where
  spread : ∫ ω, |k.s ω| ∂(μ[|{ω | u0 ω = 0}]) = ∫ ω, |k.s ω| ∂μ
  balanced : ∫ ω, Real.sign (u0 ω) * k.s ω ∂μ = 0

/-- Incremental expected fee under firm-level netting at rate `τ`. -/
noncomputable def netFee (μ : Measure Ω) (u0 : Ω → ℝ) (τ : ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, (τ * |u0 ω + w * s ω| - τ * |u0 ω|) ∂μ

/-- Expected fee under segregated gross billing at rate `τ`. -/
noncomputable def grossFee (μ : Measure Ω) (τ : ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, τ * |w * s ω| ∂μ

/-- The sleeve is locked under fee `C`: `D_+(Pig - C)(0)` exists and is `≤ 0`. -/
def Locked {μ : Measure Ω} (k : Twin μ) (C : ℝ → ℝ) : Prop :=
  ∃ D, HasDerivWithinAt (fun w => k.Pig w - C w) D (Ioi 0) 0 ∧ D ≤ 0

lemma locked_iff {μ : Measure Ω} (k : Twin μ) {C : ℝ → ℝ} {c : ℝ}
    (hC : HasDerivWithinAt C c (Ioi 0) 0) : Locked k C ↔ k.g ≤ c := by
  have h := k.hasDeriv.sub hC
  constructor
  · rintro ⟨D, hD, h0⟩
    have : D = k.g - c := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hD h
    linarith
  · intro hle
    exact ⟨_, h, by linarith⟩

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {u0 : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma netFee_eq {s : Ω → ℝ} (hu0 : Integrable u0 μ) (hs : Integrable s μ) (τ w : ℝ) :
    netFee μ u0 τ s w = τ * netCost μ u0 s w - τ * netCost μ u0 s 0 := by
  unfold netFee netCost
  rw [integral_sub ((integrable_abs_add hu0 hs w).const_mul τ) (hu0.abs.const_mul τ),
    integral_const_mul, integral_const_mul]
  simp

/-- Right derivative of the netted incremental fee, any joint law. -/
lemma netFee_deriv {s : Ω → ℝ} (hm : Measurable u0) (hu0 : Integrable u0 μ) (hs : Integrable s μ)
    (τ : ℝ) : HasDerivWithinAt (netFee μ u0 τ s)
      (τ * (center μ u0 s + atomTerm μ u0 s)) (Ioi 0) 0 := by
  have h := ((netting_rightDeriv hm hu0 hs).const_mul τ).sub_const (τ * netCost μ u0 s 0)
  have e : netFee μ u0 τ s = fun w => τ * netCost μ u0 s w - τ * netCost μ u0 s 0 :=
    funext fun w => netFee_eq hu0 hs τ w
  rw [e]; exact h

omit [IsProbabilityMeasure μ] in
/-- Right derivative of the gross fee: `τ E|s|`. -/
lemma grossFee_deriv (s : Ω → ℝ) (τ : ℝ) :
    HasDerivWithinAt (grossFee μ τ s) (τ * ∫ ω, |s ω| ∂μ) (Ioi 0) 0 := by
  have h : HasDerivWithinAt (fun w : ℝ => w * (τ * ∫ ω, |s ω| ∂μ)) (τ * ∫ ω, |s ω| ∂μ)
      (Ioi 0) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).mul_const (τ * ∫ ω, |s ω| ∂μ)
  refine h.congr (fun w hw => ?_) (by simp [grossFee])
  unfold grossFee
  rw [integral_const_mul]
  simp_rw [abs_mul, abs_of_pos (show (0 : ℝ) < w from hw)]
  rw [integral_const_mul]; ring

/-- **Balanced spread twins pay exactly `p_atom τ E|s|`** at the margin under firm netting. -/
theorem balanced_netFee_deriv (hm : Measurable u0) (hu0 : Integrable u0 μ) (k : Twin μ)
    (hk : k.Balanced u0) (τ : ℝ) :
    HasDerivWithinAt (netFee μ u0 τ k.s) (pAtom μ u0 * τ * ∫ ω, |k.s ω| ∂μ) (Ioi 0) 0 := by
  have h := netFee_deriv hm hu0 k.integrable_s τ
  rw [center_eq, hk.balanced, atomTerm, hk.spread] at h
  convert h using 1; ring

/-- A signal that is mean-zero and independent of `u0` gives a balanced spread twin
(the example named in the theorem), when the atom has positive mass. -/
theorem balanced_of_indep (hm : Measurable u0) (k : Twin μ)
    (hsm : Measurable k.s) (hind : IndepFun u0 k.s μ) (h0 : ∫ ω, k.s ω ∂μ = 0)
    (hp : 0 < pAtom μ u0) : k.Balanced u0 := by
  have hz : MeasurableSet {ω | u0 ω = 0} := measurableSet_zero hm
  constructor
  · have hI : IndepFun (fun ω => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω))
        (fun ω => |k.s ω|) μ :=
      hind.comp (measurable_const.indicator (measurableSet_singleton 0)) measurable_norm
    have h1 := hI.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator (measurableSet_singleton 0)).comp hm).aestronglyMeasurable
      hsm.norm.aestronglyMeasurable
    have e1 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω) ∂μ = pAtom μ u0 := by
      have : (fun ω => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω))
          = {ω | u0 ω = 0}.indicator (fun _ => (1 : ℝ)) := by
        funext ω; simp [Set.indicator]
      rw [this, integral_indicator hz]; simp [pAtom, Measure.real]
    have e2 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u0 ω) * |k.s ω| ∂μ
        = ∫ ω in {ω | u0 ω = 0}, |k.s ω| ∂μ := by
      rw [← integral_indicator hz]; congr 1; funext ω; simp [Set.indicator]
    rw [e1, e2] at h1
    have hne : μ {ω | u0 ω = 0} ≠ 0 := fun h => by simp [pAtom, h] at hp
    rw [ProbabilityTheory.cond, integral_smul_measure, h1, ENNReal.toReal_inv, smul_eq_mul]
    unfold pAtom at hp ⊢
    field_simp
  · have hI : IndepFun (fun ω => Real.sign (u0 ω)) k.s μ :=
      hind.comp measurable_real_sign measurable_id
    rw [hI.integral_fun_mul_eq_mul_integral (measurable_real_sign.comp hm).aestronglyMeasurable
      hsm.aestronglyMeasurable, h0, mul_zero]

/-- The conditioning twin `s 1{u0 ≠ 0}` of a mean-zero independent `s` pays **zero** marginal
netted fee at every rate. -/
theorem conditioning_netFee_deriv (hm : Measurable u0) (hu0 : Integrable u0 μ) {s : Ω → ℝ}
    (hsm : Measurable s) (hs : Integrable s μ) (hind : IndepFun u0 s μ) (h0 : ∫ ω, s ω ∂μ = 0)
    (τ : ℝ) :
    HasDerivWithinAt (netFee μ u0 τ ({ω | u0 ω ≠ 0}.indicator s)) 0 (Ioi 0) 0 := by
  have hz : MeasurableSet {ω | u0 ω = 0} := measurableSet_zero hm
  have hnz : MeasurableSet {ω | u0 ω ≠ 0} := hz.compl
  have h := netFee_deriv hm hu0 (hs.indicator hnz) τ
  have e1 : center μ u0 ({ω | u0 ω ≠ 0}.indicator s) = 0 := by
    rw [center_eq]
    have : (fun ω => Real.sign (u0 ω) * {ω | u0 ω ≠ 0}.indicator s ω)
        = fun ω => Real.sign (u0 ω) * s ω := by
      funext ω
      by_cases hω : u0 ω = 0 <;> simp [Set.indicator, hω]
    rw [this]
    have hI : IndepFun (fun ω => Real.sign (u0 ω)) s μ :=
      hind.comp measurable_real_sign measurable_id
    rw [hI.integral_fun_mul_eq_mul_integral (measurable_real_sign.comp hm).aestronglyMeasurable
      hsm.aestronglyMeasurable, h0, mul_zero]
  have e2 : atomTerm μ u0 ({ω | u0 ω ≠ 0}.indicator s) = 0 := by
    rw [atomTerm_eq hm]
    refine (setIntegral_congr_fun hz (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro ω hω
    simp [Set.indicator, show u0 ω = 0 from hω]
  rw [e1, e2] at h
  simpa using h

/-! ## Policies -/

/-- Expected marginal rate paid by a commingling firm: `[p + q m (1-p)] τ`. -/
def comminglingRate (p m τ q : ℝ) : ℝ := (p + q * m * (1 - p)) * τ

/-- **Incumbent incentive compatibility.** For `τ > 0`, `p < 1`, `m > 0`: segregated billing (rate `τ`) weakly
beats commingling iff `q ≥ 1/m`; so every `q ∈ (0,1/m)` strictly violates it. -/
theorem complies_iff {p m τ q : ℝ} (hp : p < 1) (hm : 0 < m) (hτ : 0 < τ) :
    τ ≤ comminglingRate p m τ q ↔ 1 / m ≤ q := by
  unfold comminglingRate
  rw [div_le_iff₀ hm]
  have hc : 0 < (1 - p) * τ := mul_pos (by linarith) hτ
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hc (sub_pos.2 hlt)]
  · intro h
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 h)]

theorem partial_audit_violates {p m τ q : ℝ} (hp : p < 1) (hm : 0 < m) (hτ : 0 < τ)
    (hq : q ∈ Ioo 0 (1 / m)) : comminglingRate p m τ q < τ := by
  by_contra h
  exact absurd ((complies_iff hp hm hτ).1 (not_lt.1 h)) (not_le.2 hq.2)

omit [IsProbabilityMeasure μ] in
/-- The netted incremental bill never exceeds the segregated bill. -/
lemma netFee_le_grossFee {s : Ω → ℝ} (hu0 : Integrable u0 μ) (hs : Integrable s μ) {τ : ℝ}
    (hτ : 0 ≤ τ) (w : ℝ) : netFee μ u0 τ s w ≤ grossFee μ τ s w := by
  unfold netFee grossFee
  refine integral_mono (((integrable_abs_add hu0 hs w).const_mul τ).sub (hu0.abs.const_mul τ))
    ((hs.const_mul w).abs.const_mul τ) fun ω => ?_
  have := abs_add_le (u0 ω) (w * s ω)
  show τ * |u0 ω + w * s ω| - τ * |u0 ω| ≤ τ * |w * s ω|
  nlinarith [mul_le_mul_of_nonneg_left this hτ]

omit [IsProbabilityMeasure μ] in
/-- **Compliance for every twin (corrected assessment).** The audit assessment is `m` times the fee
actually evaded, i.e. `m (segregated bill - netted bill)`. Then commingling has expected bill
`netted + q m (segregated - netted)`, which is at least the segregated bill when `q ≥ 1/m`
(indifferent firms comply), and strictly below it when `q < 1/m` and some fee is evaded.
This holds bill by bill, for every signal `s` and exposure `w`, not only for spread twins. -/
theorem complies_every_twin {s : Ω → ℝ} (hu0 : Integrable u0 μ) (hs : Integrable s μ)
    {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (w : ℝ) :
    (1 / m ≤ q → grossFee μ τ s w ≤
      netFee μ u0 τ s w + q * m * (grossFee μ τ s w - netFee μ u0 τ s w)) ∧
    (q < 1 / m → netFee μ u0 τ s w < grossFee μ τ s w →
      netFee μ u0 τ s w + q * m * (grossFee μ τ s w - netFee μ u0 τ s w) < grossFee μ τ s w) := by
  have h := netFee_le_grossFee hu0 hs hτ w
  refine ⟨fun hq => ?_, fun hq hlt => ?_⟩
  · rw [div_le_iff₀ hm] at hq
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 h)]
  · rw [lt_div_iff₀ hm] at hq
    nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hlt)]

/-- The fee a twin of a multi-pod firm bears under policy `(τ, q)`. -/
noncomputable def policyFee (μ : Measure Ω) (u0 : Ω → ℝ) (τ q : ℝ) (s : Ω → ℝ) : ℝ → ℝ :=
  open Classical in if q = 0 then netFee μ u0 τ s else grossFee μ τ s

/-- The compliance-enforcing policy set `ℝ₊ × ({0} ∪ [1/m, 1])`. -/
def Enforcing (m τ q : ℝ) : Prop := 0 ≤ τ ∧ (q = 0 ∨ (1 / m ≤ q ∧ q ≤ 1))

/-- `(τ,q)` certifies the class `K`: enforcing and every member locked. -/
def Certifies (μ : Measure Ω) (u0 : Ω → ℝ) (K : Set (Twin μ)) (m τ q : ℝ) : Prop :=
  Enforcing m τ q ∧ ∀ k ∈ K, Locked k (policyFee μ u0 τ q k.s)

/-- The gross kink locks every `ḡ`-bounded twin, whatever its joint law with `u0`. -/
theorem gross_locks_all {gbar τ : ℝ} (hτ : gbar ≤ τ) (k : Twin μ) (hk : k.Bounded gbar) :
    Locked k (grossFee μ τ k.s) := by
  rw [locked_iff k (grossFee_deriv k.s τ)]
  have := mul_le_mul_of_nonneg_right hτ k.mu_pos.le
  exact (le_abs_self _).trans (hk.trans this)

/-- **Lock of a balanced spread twin at the ceiling iff `p_atom τ ≥ ḡ`.** -/
theorem balanced_locked_iff (hm : Measurable u0) (hu0 : Integrable u0 μ) (k : Twin μ)
    (hk : k.Balanced u0) {gbar : ℝ} (hg : k.g = gbar * ∫ ω, |k.s ω| ∂μ) (τ : ℝ) :
    Locked k (netFee μ u0 τ k.s) ↔ gbar ≤ pAtom μ u0 * τ := by
  rw [locked_iff k (balanced_netFee_deriv hm hu0 k hk τ), hg]
  exact mul_le_mul_iff_left₀ k.mu_pos

/-- A class of `ḡ`-bounded balanced spread twins that contains one at the ceiling. -/
structure SpreadClass (μ : Measure Ω) (u0 : Ω → ℝ) (gbar : ℝ) (K : Set (Twin μ)) : Prop where
  bounded : ∀ k ∈ K, k.Bounded gbar
  balanced : ∀ k ∈ K, k.Balanced u0
  ceiling : ∃ k ∈ K, k.g = gbar * ∫ ω, |k.s ω| ∂μ

/-- **The certifying set, exactly.** -/
theorem certifies_iff (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar m τ q : ℝ}
    {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm0 : 0 < m) (hg : 0 < gbar) :
    Certifies μ u0 K m τ q ↔
      (q = 0 ∧ gbar ≤ pAtom μ u0 * τ ∧ 0 ≤ τ) ∨ (1 / m ≤ q ∧ q ≤ 1 ∧ gbar ≤ τ) := by
  have hmi : 0 < 1 / m := by positivity
  constructor
  · rintro ⟨⟨hτ, hq | ⟨hq1, hq2⟩⟩, hl⟩
    · obtain ⟨k, hkK, hkg⟩ := hK.ceiling
      have := hl k hkK
      rw [policyFee, ite_eq_left hq, balanced_locked_iff hm hu0 k (hK.balanced k hkK) hkg] at this
      exact Or.inl ⟨hq, this, hτ⟩
    · obtain ⟨k, hkK, hkg⟩ := hK.ceiling
      have := hl k hkK
      rw [policyFee, ite_eq_right (by linarith : q ≠ 0) , locked_iff k (grossFee_deriv k.s τ), hkg] at this
      exact Or.inr ⟨hq1, hq2, (mul_le_mul_iff_left₀ k.mu_pos).1 this⟩
  · rintro (⟨hq, hl, hτ⟩ | ⟨hq1, hq2, hτ⟩)
    · refine ⟨⟨hτ, Or.inl hq⟩, fun k hk => ?_⟩
      rw [policyFee, ite_eq_left hq,
        locked_iff k (balanced_netFee_deriv hm hu0 k (hK.balanced k hk) τ)]
      exact (le_abs_self _).trans ((hK.bounded k hk).trans
        (mul_le_mul_of_nonneg_right hl k.mu_pos.le))
    · refine ⟨⟨by linarith, Or.inr ⟨hq1, hq2⟩⟩, fun k hk => ?_⟩
      rw [policyFee, ite_eq_right (by linarith : q ≠ 0)]
      exact gross_locks_all hτ k (hK.bounded k hk)

/-- Social loss `½ α τ² + c q`. -/
noncomputable def loss (α c τ q : ℝ) : ℝ := 1 / 2 * α * τ ^ 2 + c * q

/-- **`thm:bang_bang_mechanism` (i).** Over all certifying policies of a balanced-spread class,
the minimum of the social loss is `min(L_seg, L_net)`; both bang-bang policies certify; and any
certifying policy that attains the minimum is `(ḡ, 1/m)` or `(ḡ/p_atom, 0)`. Away from the
threshold `L_seg = L_net` the minimizer is therefore unique. -/
theorem bang_bang_i (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar m α c : ℝ}
    {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm1 : 1 < m) (hg : 0 < gbar)
    (hα : 0 < α) (hc : 0 < c) (hp : 0 < pAtom μ u0) :
    let Lseg := 1 / 2 * α * gbar ^ 2 + c / m
    let Lnet := 1 / 2 * α * (gbar / pAtom μ u0) ^ 2
    Certifies μ u0 K m gbar (1 / m) ∧ loss α c gbar (1 / m) = Lseg ∧
    Certifies μ u0 K m (gbar / pAtom μ u0) 0 ∧ loss α c (gbar / pAtom μ u0) 0 = Lnet ∧
    ∀ τ q, Certifies μ u0 K m τ q →
      min Lseg Lnet ≤ loss α c τ q ∧
      (loss α c τ q = min Lseg Lnet →
        (τ = gbar ∧ q = 1 / m ∧ Lseg ≤ Lnet) ∨
        (τ = gbar / pAtom μ u0 ∧ q = 0 ∧ Lnet ≤ Lseg)) := by
  intro Lseg Lnet
  have hm0 : 0 < m := by linarith
  have h1m : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1.le
  refine ⟨(certifies_iff hm hu0 hK hm0 hg).2 (Or.inr ⟨le_rfl, h1m, le_rfl⟩), ?_,
    (certifies_iff hm hu0 hK hm0 hg).2 (Or.inl ⟨rfl, ?_, by positivity⟩), ?_, ?_⟩
  · simp only [loss, Lseg]; ring
  · rw [mul_div_cancel₀ _ hp.ne']
  · simp [loss, Lnet]
  intro τ q hcert
  rcases (certifies_iff hm hu0 hK hm0 hg).1 hcert with ⟨rfl, hl, hτ⟩ | ⟨hq1, hq2, hτ⟩
  · have hτ' : gbar / pAtom μ u0 ≤ τ := by rw [div_le_iff₀ hp]; linarith
    have h0 : 0 < gbar / pAtom μ u0 := by positivity
    have hle : Lnet ≤ loss α c τ 0 := by
      simp only [loss, Lnet, mul_zero, add_zero]
      gcongr
    refine ⟨(min_le_right _ _).trans hle, fun he => Or.inr ?_⟩
    have h2 : Lnet ≤ Lseg := by
      by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at he
      linarith
    rw [min_eq_right h2] at he
    refine ⟨?_, rfl, h2⟩
    simp only [loss, Lnet, mul_zero, add_zero] at he
    have h3 : τ ^ 2 = (gbar / pAtom μ u0) ^ 2 :=
      mul_left_cancel₀ (by positivity : (1 / 2 * α) ≠ 0) he
    exact (sq_eq_sq₀ hτ h0.le).1 h3
  · have a1 : 1 / 2 * α * gbar ^ 2 ≤ 1 / 2 * α * τ ^ 2 := by gcongr
    have a2 : c / m ≤ c * q := by
      have := mul_le_mul_of_nonneg_left hq1 hc.le
      rwa [mul_one_div] at this
    have hle : Lseg ≤ loss α c τ q := by simp only [loss, Lseg]; linarith
    refine ⟨(min_le_left _ _).trans hle, fun he => Or.inl ?_⟩
    have h2 : Lseg ≤ Lnet := by
      by_contra hlt
      push Not at hlt
      rw [min_eq_right hlt.le] at he
      linarith
    rw [min_eq_left h2] at he
    simp only [loss, Lseg] at he
    have h3 : τ ^ 2 = gbar ^ 2 :=
      mul_left_cancel₀ (by positivity : (1 / 2 * α) ≠ 0) (by linarith)
    have h4 : c * q = c * (1 / m) := by rw [mul_one_div]; linarith
    exact ⟨(sq_eq_sq₀ (by linarith) hg.le).1 h3, mul_left_cancel₀ hc.ne' h4, h2⟩

/-- **`thm:bang_bang_mechanism` (ii), exact threshold.** -/
theorem bang_bang_ii_threshold (α c m gbar p : ℝ) :
    1 / 2 * α * gbar ^ 2 + c / m < 1 / 2 * α * (gbar / p) ^ 2 ↔
      c / m < 1 / 2 * α * gbar ^ 2 * ((p ^ 2)⁻¹ - 1) := by
  rw [div_pow, div_eq_mul_inv (gbar ^ 2) (p ^ 2)]
  constructor <;> intro h <;> nlinarith

/-- **`thm:bang_bang_mechanism` (ii), `Θ(M)` growth.** If `p_M = Θ(M^{-1/2})` with `p_M > 0`, then the right
side of the threshold is `Θ(M)` and the audited policy strictly dominates for all large `M`. -/
theorem bang_bang_ii_growth {α c m gbar : ℝ} (hα : 0 < α) (hg : 0 < gbar) {p : ℕ → ℝ}
    (hp : ∀ M, 0 < p M)
    (hΘ : p =Θ[atTop] fun M : ℕ => (M : ℝ) ^ (-(1 / 2) : ℝ)) :
    (fun M => 1 / 2 * α * gbar ^ 2 * ((p M ^ 2)⁻¹ - 1)) =Θ[atTop] (fun M : ℕ => (M : ℝ)) ∧
    ∀ᶠ M in atTop, 1 / 2 * α * gbar ^ 2 + c / m < 1 / 2 * α * (gbar / p M) ^ 2 := by
  have hinv : (fun M => (p M ^ 2)⁻¹) =Θ[atTop] (fun M : ℕ => (M : ℝ)) := by
    refine (hΘ.pow 2).inv.trans_eventuallyEq ?_
    filter_upwards with M
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    norm_num [Real.rpow_neg_one]
  have htop : Tendsto (fun M => (p M ^ 2)⁻¹) atTop atTop := by
    have h1 := hinv.isBigO_symm.trans_tendsto_norm_atTop
      (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr fun M => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun M => (p M ^ 2)⁻¹) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp htop
  have heq : Asymptotics.IsEquivalent atTop (fun M => (p M ^ 2)⁻¹ - 1) (fun M => (p M ^ 2)⁻¹) :=
    hone.neg_left.congr_left fun M => by simp [Pi.sub_apply]
  have hsub : (fun M => (p M ^ 2)⁻¹ - 1) =Θ[atTop] (fun M : ℕ => (M : ℝ)) :=
    heq.isTheta.trans hinv
  refine ⟨?_, ?_⟩
  · exact hsub.const_mul_left (by positivity)
  · filter_upwards [htop.eventually_gt_atTop (c / m / (1 / 2 * α * gbar ^ 2) + 1)] with M hM
    rw [bang_bang_ii_threshold]
    have hC : 0 < 1 / 2 * α * gbar ^ 2 := by positivity
    have : c / m / (1 / 2 * α * gbar ^ 2) < (p M ^ 2)⁻¹ - 1 := by linarith
    rw [div_lt_iff₀ hC] at this
    linarith

/-- **`thm:bang_bang_mechanism` (iii).** Let `K` be a class of `ḡ`-bounded twins that contains a twin at the
ceiling and a profitable conditioning twin `s 1{u0 ≠ 0}` (`g > 0`, `s` mean-zero and independent of
`u0`). Then `(ḡ, 1/m)` certifies `K`; **no** unaudited rate certifies `K`; and `(ḡ, 1/m)` is the
unique loss minimizer among certifying policies, for every audit cost `c > 0`. No spread or balance
condition is imposed on the other members of `K`. -/
theorem bang_bang_iii (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar m α c : ℝ}
    {K : Set (Twin μ)} (hb : ∀ k ∈ K, k.Bounded gbar)
    (hceil : ∃ k ∈ K, k.g = gbar * ∫ ω, |k.s ω| ∂μ)
    (hcond : ∃ k ∈ K, 0 < k.g ∧ ∃ s : Ω → ℝ, Measurable s ∧ Integrable s μ ∧ IndepFun u0 s μ ∧
      ∫ ω, s ω ∂μ = 0 ∧ k.s = {ω | u0 ω ≠ 0}.indicator s)
    (hm1 : 1 < m) (hg : 0 < gbar) (hα : 0 < α) (hc : 0 < c) :
    Certifies μ u0 K m gbar (1 / m) ∧ (∀ τ, ¬ Certifies μ u0 K m τ 0) ∧
    ∀ τ q, Certifies μ u0 K m τ q → loss α c gbar (1 / m) ≤ loss α c τ q ∧
      (loss α c τ q = loss α c gbar (1 / m) → τ = gbar ∧ q = 1 / m) := by
  have hm0 : 0 < m := by linarith
  have hmi : 0 < 1 / m := by positivity
  have h1m : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm1.le
  have hno : ∀ τ, ¬ Certifies μ u0 K m τ 0 := by
    rintro τ ⟨-, hl⟩
    obtain ⟨k, hkK, hkg, s, hsm, hs, hind, h0, hks⟩ := hcond
    have := hl k hkK
    rw [policyFee, ite_eq_left rfl, hks,
      locked_iff k (conditioning_netFee_deriv hm hu0 hsm hs hind h0 τ)] at this
    linarith
  refine ⟨⟨⟨hg.le, Or.inr ⟨le_rfl, h1m⟩⟩, fun k hk => ?_⟩, hno, ?_⟩
  · rw [policyFee, ite_eq_right hmi.ne']
    exact gross_locks_all le_rfl k (hb k hk)
  intro τ q hcert
  obtain ⟨⟨hτ0, hq | ⟨hq1, hq2⟩⟩, hl⟩ := id hcert
  · subst hq; exact absurd hcert (hno τ)
  obtain ⟨k, hkK, hkg⟩ := hceil
  have hτ := hl k hkK
  rw [policyFee, ite_eq_right (by linarith : q ≠ 0), locked_iff k (grossFee_deriv k.s τ), hkg] at hτ
  replace hτ : gbar ≤ τ := (mul_le_mul_iff_left₀ k.mu_pos).1 hτ
  have a1 : 1 / 2 * α * gbar ^ 2 ≤ 1 / 2 * α * τ ^ 2 := by gcongr
  have a2 : c * (1 / m) ≤ c * q := mul_le_mul_of_nonneg_left hq1 hc.le
  unfold loss
  refine ⟨by linarith, fun he => ?_⟩
  have h3 : τ ^ 2 = gbar ^ 2 :=
    mul_left_cancel₀ (by positivity : (1 / 2 * α) ≠ 0) (by linarith)
  exact ⟨(sq_eq_sq₀ hτ0 hg.le).1 h3, mul_left_cancel₀ hc.ne' (by linarith)⟩

/-! ## `thm:conservation_law`: inequality and regimes -/

/-- `D_liq(τ) = ½ α τ²`. -/
noncomputable def Dliq (α τ : ℝ) : ℝ := 1 / 2 * α * τ ^ 2

/-- **`thm:conservation_law`, eq. (conservation_law).** Every enforcing policy that certifies the
balanced-spread class obeys `(m q + p²) D_liq(τ)/D_0 ≥ 1`. -/
theorem conservation_law (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar m α τ q : ℝ}
    {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm1 : 1 < m) (hg : 0 < gbar)
    (hα : 0 < α) (hcert : Certifies μ u0 K m τ q) :
    1 ≤ (m * q + pAtom μ u0 ^ 2) * (Dliq α τ / Dliq α gbar) := by
  have hm0 : 0 < m := by linarith
  have e : Dliq α τ / Dliq α gbar = τ ^ 2 / gbar ^ 2 := by
    unfold Dliq; field_simp
  rw [e, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  rcases (certifies_iff hm hu0 hK hm0 hg).1 hcert with ⟨rfl, hl, hτ⟩ | ⟨hq1, hq2, hτ⟩
  · have := pow_le_pow_left₀ hg.le hl 2
    nlinarith
  · have h1 : 1 ≤ m * q := by rw [div_le_iff₀ hm0] at hq1; linarith
    have h2 := pow_le_pow_left₀ hg.le hτ 2
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg τ),
      mul_nonneg (sq_nonneg (pAtom μ u0)) (sq_nonneg τ)]

omit [IsProbabilityMeasure μ] in
/-- **The inequality over all audit rates.** If the balanced spread twins are locked at the
*effective* rate `min(1, p + q m (1-p)) τ` (the firm takes the cheaper of complying and
commingling), i.e. `τ min(1, p + q m (1-p)) ≥ ḡ`, then the conservation inequality holds for
**every** `q ≥ 0`, including partial audits `q ∈ (0, 1/m)`. The `min` matters only for `q m > 1`. -/
theorem conservation_all_q {gbar m α τ q p : ℝ} (hg : 0 < gbar) (hm : 0 < m) (hα : 0 < α)
    (hτ : 0 ≤ τ) (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : gbar ≤ min 1 (p + q * m * (1 - p)) * τ) :
    1 ≤ (m * q + p ^ 2) * (Dliq α τ / Dliq α gbar) := by
  have e : Dliq α τ / Dliq α gbar = τ ^ 2 / gbar ^ 2 := by unfold Dliq; field_simp
  rw [e, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  have hx : 0 ≤ q * m := by positivity
  have h1 : gbar ≤ τ := hl.trans (mul_le_of_le_one_left hτ (min_le_left _ _))
  have h2 : gbar ≤ (p + q * m * (1 - p)) * τ :=
    hl.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ)
  rcases le_total 1 (q * m) with h | h
  · have := pow_le_pow_left₀ hg.le h1 2
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg τ), mul_nonneg (sq_nonneg p) (sq_nonneg τ)]
  · have h3 := pow_le_pow_left₀ hg.le h2 2
    have h4 : (p + q * m * (1 - p)) ^ 2 ≤ m * q + p ^ 2 := by
      nlinarith [mul_nonneg hx (mul_nonneg hp0 hp0), mul_nonneg hx (sub_nonneg.2 h),
        mul_nonneg (mul_nonneg hx (sub_nonneg.2 h)) (sq_nonneg (1 - p)),
        mul_nonneg hx (mul_nonneg hp0 (sub_nonneg.2 hp1))]
    rw [mul_pow] at h3
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg τ)]

/-- Without the `min` the all-`q` inequality fails once `q m > 1`: with `p = 1/10`, `m = 4`,
`q = 1`, `ḡ = 1`, `τ = 1/(p + q m (1-p)) = 10/37` the left side is `< 1`. -/
theorem conservation_all_q_needs_min :
    ((4 : ℝ) * 1 + (1 / 10) ^ 2) * (Dliq 1 (10 / 37) / Dliq 1 1) < 1 ∧
      (1 : ℝ) ≤ (1 / 10 + 1 * 4 * (1 - 1 / 10)) * (10 / 37) := by
  unfold Dliq; norm_num

/-- **`thm:conservation_law` (i)–(ii).** The two regimes are exhaustive and mutually exclusive.
Audited: burden `c q ≥ c/m`, `D_liq(τ) ≥ D_0`, with equality iff `τ = ḡ`. Zero audit:
`D_liq(τ)/D_0 ≥ p_atom⁻²`. -/
theorem conservation_regimes (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar m α c τ q : ℝ}
    {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm1 : 1 < m) (hg : 0 < gbar)
    (hα : 0 < α) (hc : 0 < c) (hcert : Certifies μ u0 K m τ q) :
    Xor (1 / m ≤ q ∧ c / m ≤ c * q ∧ Dliq α gbar ≤ Dliq α τ ∧
          (Dliq α τ = Dliq α gbar ↔ τ = gbar))
        (q = 0 ∧ c * q = 0 ∧ (pAtom μ u0 ^ 2)⁻¹ ≤ Dliq α τ / Dliq α gbar) := by
  have hm0 : 0 < m := by linarith
  have hmi : 0 < 1 / m := by positivity
  rcases (certifies_iff hm hu0 hK hm0 hg).1 hcert with ⟨rfl, hl, hτ⟩ | ⟨hq1, hq2, hτ⟩
  · refine Or.inr ⟨⟨rfl, mul_zero _, ?_⟩, fun h => absurd h.1 (not_le.2 hmi)⟩
    have hp : 0 < pAtom μ u0 := by
      rcases (show (0 : ℝ) ≤ pAtom μ u0 from ENNReal.toReal_nonneg).lt_or_eq with h | h
      · exact h
      · rw [← h] at hl; linarith
    have e : Dliq α τ / Dliq α gbar = τ ^ 2 / gbar ^ 2 := by unfold Dliq; field_simp
    rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ hg.le hl 2
    nlinarith
  · refine Or.inl ⟨⟨hq1, ?_, ?_, ?_⟩, fun h => by linarith [h.1]⟩
    · have := mul_le_mul_of_nonneg_left hq1 hc.le
      rwa [mul_one_div] at this
    · unfold Dliq; gcongr
    · refine ⟨fun h => ?_, fun h => by rw [h]⟩
      unfold Dliq at h
      exact (sq_eq_sq₀ (by linarith) hg.le).1
        (mul_left_cancel₀ (by positivity : (1 / 2 * α) ≠ 0) h)

/-- The zero-audit multiplier `p_M⁻²` is `Θ(M)` whenever `p_M = Θ(M^{-1/2})`. -/
theorem zero_audit_multiplier_theta {p : ℕ → ℝ}
    (hΘ : p =Θ[atTop] fun M : ℕ => (M : ℝ) ^ (-(1 / 2) : ℝ)) :
    (fun M => (p M ^ 2)⁻¹) =Θ[atTop] (fun M : ℕ => (M : ℝ)) := by
  refine (hΘ.pow 2).inv.trans_eventuallyEq ?_
  filter_upwards with M
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
  norm_num [Real.rpow_neg_one]

end V77BangBang
