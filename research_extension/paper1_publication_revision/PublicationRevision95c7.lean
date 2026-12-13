import PublicationRevision80
import PublicationRevision54c

/-!
# Paper 1, revision 95c, part 7: Theorems S9.4 (`n:paradox`) and S9.5 (`n:recordvalue`), Proposition S11.1
(`prop:hidegame`)

The optimal distance of the group for every real exponent `n > 2`: positivity, the lower bound, the two-sided rates and
the limits. Earlier revisions have the lower bound and the rates at integer `n` only. Then the value of the price record
in the one-sided and the two-sided case at real exponents, and the four parts of Proposition S11.1.
-/

namespace Paper1Revision95C

open Filter Topology Set MeasureTheory ProbabilityTheory InformationTheory Paper1Revision52 Paper1Revision54
  Paper1Revision80
open scoped ENNReal

/-! ### The group's optimal distance -/

section Distance

variable {P : ℝ → ℝ} {α k L δ0 c N n Jbar ϖ : ℝ}

/-- A power function as in Theorem S9.4: continuous, at least `α`, equal to `α` at zero information, and within the
Pinsker envelope `√(J/2)`. -/
structure PowerCurve (P : ℝ → ℝ) (α : ℝ) : Prop where
  cont : Continuous P
  ge : ∀ J, 0 ≤ J → α ≤ P J
  zero : P 0 = α
  pinsker : ∀ J, 0 ≤ J → P J-α ≤ Real.sqrt (J/2)

/-- **The Pinsker envelope holds for every level-`α` test.** If the test rejects on `A` with probability at most `α`
under the closest null law `P₀`, its power against `P₁` exceeds `α` by at most `√(J/2)`, with `J` the divergence. -/
theorem supp_S9_4_envelope {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] {A : Set Ω} (hA : MeasurableSet A) {α J : ℝ} (hlevel : P0.real A ≤ α)
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal J) : P1.real A-α ≤ Real.sqrt (J/2) :=
  pinsker_envelope P0 P1 hA hlevel hKL

theorem double_rpow {d : ℝ} (hd : 0 ≤ d) (n : ℝ) : (2*d)^n = 2^n*d^n := Real.mul_rpow zero_le_two hd

theorem rpow_split {d : ℝ} (hd : 0 < d) (n : ℝ) : d^n = d^(n-2)*d^2 := by
  rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd]; norm_num

/-- **Theorem S9.4(i).** Against every such test the optimal distance is positive, and
`(δ*)^{n-2} ≥ 2c_d²δ₀²/(2ⁿL²cN)` whenever `δ* ≤ δ₀/3`; every real `n > 2`. -/
theorem supp_S9_4_i (hP : PowerCurve P α) (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c)
    (hN : 0 < N) : (∃ δ, IsOptimalDistanceR P k L δ0 c N n δ) ∧
    ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → 0 < δ ∧
      (δ ≤ δ0/3 → 2*k^2*δ0^2/(2^n*L^2*c*N) ≤ δ^(n-2)) := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n-2 := by linarith
  refine ⟨exists_optimal_real hP.cont k L δ0 c N hn hδ0.le, fun δ hopt => ?_⟩
  -- comparing with a distance `e` gives a bound on `k δ₀ e`
  have hpos : 0 < δ := by
    rcases hopt.1.1.lt_or_eq with h | h
    · exact h
    exfalso
    set M := L^2*c*N/2 with hM
    have hM0 : 0 < M := by positivity
    have hlim : Tendsto (fun e : ℝ => M*e^(n-2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun e : ℝ => M*e^(n-2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (n-2) (Or.inr hn2.le))
      have h2 := h1.tendsto
      simp only [Real.zero_rpow hn2.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hev := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < k^2*δ0^2 by positivity))).and
      (Ioo_mem_nhdsGT hδ0)
    obtain ⟨e, he1, he2⟩ := hev.exists
    have hcmp := hopt.2 e ⟨he2.1.le, he2.2.le⟩
    rw [← h, groupCostR_zero hn0, hP.zero] at hcmp
    unfold groupCostR at hcmp
    have hJ : 0 ≤ c*N*e^n := by have := Real.rpow_nonneg he2.1.le n; positivity
    have h1 : k*δ0*e ≤ L*Real.sqrt (c*N*e^n/2) := by
      have h2 := mul_le_mul_of_nonneg_left (hP.pinsker _ hJ) hL.le
      have h3 : 0 ≤ k*(e*(δ0-e)) := mul_nonneg hk.le (mul_nonneg he2.1.le (by linarith [he2.2]))
      nlinarith
    have h2 := pow_le_pow_left₀ (by have := he2.1; positivity) h1 2
    rw [mul_pow L, Real.sq_sqrt (by positivity), rpow_split he2.1 n] at h2
    have h3 : 0 < e^2 := pow_pos he2.1 2
    have h4 : (k^2*δ0^2)*e^2 ≤ (M*e^(n-2))*e^2 := by rw [hM]; nlinarith
    linarith [le_of_mul_le_mul_right h4 h3]
  refine ⟨hpos, fun h3 => ?_⟩
  have hcmp := hopt.2 (2*δ) ⟨by linarith, by linarith⟩
  unfold groupCostR at hcmp
  have hJ : 0 ≤ c*N*(2*δ)^n := by have := Real.rpow_nonneg (by linarith : 0 ≤ 2*δ) n; positivity
  have hJ' : 0 ≤ c*N*δ^n := by have := Real.rpow_nonneg hpos.le n; positivity
  have h1 : k*δ0*δ ≤ L*Real.sqrt (c*N*(2*δ)^n/2) := by
    have h2 := mul_le_mul_of_nonneg_left (hP.pinsker _ hJ) hL.le
    have h4 := mul_le_mul_of_nonneg_left (hP.ge _ hJ') hL.le
    have h5 : 0 ≤ k*(δ*(δ0-3*δ)) := mul_nonneg hk.le (mul_nonneg hpos.le (by linarith))
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow L, Real.sq_sqrt (by positivity), double_rpow hpos.le, rpow_split hpos n] at h2
  have h4 : 0 < δ^2 := by positivity
  have h2n : (0:ℝ) < 2^n := Real.rpow_pos_of_pos two_pos n
  rw [div_le_iff₀ (by positivity)]
  have h5 : (2*k^2*δ0^2)*δ^2 ≤ (δ^(n-2)*(2^n*L^2*c*N))*δ^2 := by nlinarith
  exact le_of_mul_le_mul_right h5 h4

/-- **Theorem S9.4(ii).** With power at least `α + ϖ min(√J, √J̄)` and `Lϖ√J̄ > c_dδ₀²`, for every `N` the optimal
distance satisfies `(δ*)^{n-2} ≤ 4c_d²δ₀²/(L²ϖ²cN)`. -/
theorem supp_S9_4_ii (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) {δ : ℝ} (hopt : IsOptimalDistanceR P k L δ0 c N n δ) :
    δ^(n-2) ≤ 4*k^2*δ0^2/(L^2*ϖ^2*c*N) :=
  crowding_of_optimal_real hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt

theorem root_rpow {d m : ℝ} (hd : 0 ≤ d) (hm : 0 < m) : (d^m)^(1/m) = d := by
  rw [← Real.rpow_mul hd, mul_one_div, div_self hm.ne', Real.rpow_one]

theorem scale_rpow {A m : ℝ} (hA : 0 < A) {N : ℝ} (hN : 0 < N) : (A/N)^(1/m) = A^(1/m)*N^(-(1/m)) := by
  rw [Real.div_rpow hA.le hN.le, Real.rpow_neg hN.le, div_eq_mul_inv]

/-- The information at a distance of exact order `N^{-1/(n-2)}`. -/
theorem info_scale {A : ℝ} (hA : 0 < A) (hn : 2 < n) {N : ℝ} (hN : 0 < N) :
    N*(A^(1/(n-2))*N^(-(1/(n-2))))^n = A^(n/(n-2))*N^(-(2/(n-2))) := by
  have hn2 : n-2 ≠ 0 := by linarith
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hA.le, ← Real.rpow_mul hN.le]
  have e1 : 1/(n-2)*n = n/(n-2) := by ring
  have e2 : N*N^(-(1/(n-2))*n) = N^(-(2/(n-2))) := by
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1; field_simp; ring
  rw [e1, mul_left_comm, e2]

/-- **Theorem S9.4(iii).** Against such a test, as `N → ∞`, uniformly over optimal distances: `δ*` is of exact order
`N^{-1/(n-2)}` and `J* = cN(δ*)ⁿ` of exact order `N^{-2/(n-2)}`; `J*` tends to zero, the detection probability tends to
`α`, and the distortion cost tends to `c_dδ₀²`. At `n = 4` the exponent of `J*` is `-1`. -/
theorem supp_S9_4_iii (hP : PowerCurve P α) (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ)
    (hc : 0 < c) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) :
    (∃ a1 a2 b1 b2 : ℝ, 0 < a1 ∧ 0 < a2 ∧ 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ N : ℝ in atTop, ∀ δ,
      IsOptimalDistanceR P k L δ0 c N n δ →
      a1*N^(-(1/(n-2))) ≤ δ ∧ δ ≤ a2*N^(-(1/(n-2))) ∧
      b1*N^(-(2/(n-2))) ≤ c*N*δ^n ∧ c*N*δ^n ≤ b2*N^(-(2/(n-2)))) ∧
    (∀ ε > 0, ∀ᶠ N : ℝ in atTop, ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ →
      c*N*δ^n < ε ∧ |P (c*N*δ^n)-α| < ε ∧ |k*(δ0-δ)^2-k*δ0^2| < ε) ∧
    -(2/((4:ℝ)-2)) = -1 := by
  have hn2 : 0 < n-2 := by linarith
  have hn0 : 0 < n := by linarith
  have h2n : (0:ℝ) < 2^n := Real.rpow_pos_of_pos two_pos n
  set A := 2*k^2*δ0^2/(2^n*L^2*c) with hA
  set B := 4*k^2*δ0^2/(L^2*ϖ^2*c) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have he : 0 < 1/(n-2) := by positivity
  have hup (N : ℝ) (hN : 0 < N) (δ : ℝ) (hopt : IsOptimalDistanceR P k L δ0 c N n δ) :
      δ ≤ B^(1/(n-2))*N^(-(1/(n-2))) := by
    have h1 := supp_S9_4_ii hn hk hδ0 hL hϖ hc hN hP.zero henv hstakes hopt
    have h2 : 4*k^2*δ0^2/(L^2*ϖ^2*c*N) = B/N := by rw [hB, div_div]
    rw [h2] at h1
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hopt.1.1 _) h1 he.le
    rwa [root_rpow hopt.1.1 hn2, scale_rpow hB0 hN] at h3
  have hdecay (p : ℝ) (hp : 0 < p) (C : ℝ) : Tendsto (fun N : ℝ => C*N^(-p)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hp).const_mul C; rwa [mul_zero] at this
  have hJ (N : ℝ) (hN : 0 < N) (δ : ℝ) (hopt : IsOptimalDistanceR P k L δ0 c N n δ) :
      c*N*δ^n ≤ c*B^(n/(n-2))*N^(-(2/(n-2))) := by
    have h1 := Real.rpow_le_rpow hopt.1.1 (hup N hN δ hopt) hn0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hc hN).le
    rw [mul_assoc c N ((B^(1/(n-2))*N^(-(1/(n-2))))^n), info_scale hB0 hn hN] at h2
    linarith
  refine ⟨⟨A^(1/(n-2)), B^(1/(n-2)), c*A^(n/(n-2)), c*B^(n/(n-2)), by positivity, by positivity, by positivity,
    by positivity, ?_⟩, fun ε hε => ?_, by norm_num⟩
  · have h3 := (hdecay _ he (B^(1/(n-2)))).eventually (gt_mem_nhds (show (0:ℝ) < δ0/3 by positivity))
    filter_upwards [h3, eventually_gt_atTop 0] with N h3 hN δ hopt
    obtain ⟨hpos, hlow⟩ := (supp_S9_4_i hP hn hk hδ0 hL hc hN).2 δ hopt
    have h4 := hlow ((hup N hN δ hopt).trans h3.le)
    have h5 : 2*k^2*δ0^2/(2^n*L^2*c*N) = A/N := by rw [hA, div_div]
    rw [h5] at h4
    have h6 := Real.rpow_le_rpow (by positivity) h4 he.le
    rw [root_rpow hpos.le hn2, scale_rpow hA0 hN] at h6
    refine ⟨h6, hup N hN δ hopt, ?_, hJ N hN δ hopt⟩
    have h7 := Real.rpow_le_rpow (by positivity) h6 hn0.le
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_pos hc hN).le
    rw [mul_assoc c N, info_scale hA0 hn hN] at h8
    linarith
  · have h2n2 : 0 < 2/(n-2) := by positivity
    have e1 := (hdecay _ h2n2 (c*B^(n/(n-2)))).eventually (gt_mem_nhds (lt_min hε (show (0:ℝ) < 2*ε^2 by positivity)))
    have e2 := (hdecay _ he (B^(1/(n-2)))).eventually (gt_mem_nhds (show (0:ℝ) < ε/(2*k*δ0) by positivity))
    filter_upwards [e1, e2, eventually_gt_atTop 0] with N e1 e2 hN δ hopt
    have hδ := hopt.1.1
    have hJ0 : 0 ≤ c*N*δ^n := by have := Real.rpow_nonneg hδ n; positivity
    have hJ1 := (hJ N hN δ hopt).trans_lt e1
    refine ⟨hJ1.trans_le (min_le_left _ _), ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith [hP.ge _ hJ0])]
      refine (hP.pinsker _ hJ0).trans_lt ?_
      rw [Real.sqrt_lt' hε]
      linarith [hJ1.trans_le (min_le_right _ _)]
    · have h1 := (hup N hN δ hopt).trans_lt e2
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [abs_lt]
      have h2 : 0 ≤ k*(δ*(δ0-δ)) := mul_nonneg hk.le (mul_nonneg hδ (by linarith [hopt.1.2]))
      constructor <;> nlinarith [mul_nonneg hk.le (sq_nonneg δ)]

/-- **Theorem S9.4(iv)**, also S11.1(iii), S11.2(ii) last clause and S22.2(v): if the inquiry probability does not
depend on the distance, `δ* = δ₀` is the unique optimum. -/
theorem supp_S9_4_iv (hk : 0 < k) (hδ0 : 0 ≤ δ0) (π : ℝ) (δ : ℝ) :
    IsOptimalDistanceR (fun _ => π) k L δ0 c N n δ ↔ δ = δ0 := by
  unfold IsOptimalDistanceR groupCostR
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 δ0 ⟨hδ0, le_rfl⟩
    simp only [sub_self] at h3
    have h4 : k*(δ0-δ)^2 ≤ 0 := by linarith
    have h5 : (δ0-δ)^2 = 0 := le_antisymm (by_contra fun h => by nlinarith [not_le.mp h]) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.mp h5]
  · rintro rfl
    refine ⟨⟨hδ0, le_rfl⟩, fun δ' _ => ?_⟩
    have : 0 ≤ k*(δ-δ')^2 := by positivity
    simp only [sub_self]; linarith

/-- The crowding bound against a two-sided envelope, every real `n > 2`: `(δ*)^{n-1} ≤ 2c_dδ₀/(Lϖ₂cN)`. -/
theorem twoSided_crowding_real {ϖ2 : ℝ} (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ2) (hc : 0 < c)
    (hN : 0 < N) (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ2*min J Jbar ≤ P J-α) (hstakes : k*δ0^2 < L*ϖ2*Jbar) {δ : ℝ}
    (hopt : IsOptimalDistanceR P k L δ0 c N n δ) : δ^(n-1) ≤ 2*k*δ0/(L*ϖ2*c*N) := by
  have hn0 : 0 < n := by linarith
  rcases hopt.1.1.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]; positivity
  have hcmp := hopt.2 0 ⟨le_rfl, hδ0.le⟩
  rw [groupCostR_zero hn0, hP0] at hcmp
  unfold groupCostR at hcmp
  have hJ0 : 0 ≤ c*N*δ^n := by have := Real.rpow_nonneg hpos.le n; positivity
  have he := henv _ hJ0
  have hlt : c*N*δ^n < Jbar := by
    by_contra hcon
    rw [min_eq_right (not_lt.mp hcon)] at he
    have h1 := mul_le_mul_of_nonneg_left he hL.le
    nlinarith [mul_nonneg hk.le (sq_nonneg (δ0-δ))]
  rw [min_eq_left hlt.le] at he
  have h1 := mul_le_mul_of_nonneg_left he hL.le
  have h2 : L*ϖ2*(c*N*δ^n) ≤ 2*k*δ0*δ := by nlinarith [mul_nonneg hk.le (sq_nonneg δ)]
  have h3 : δ^n = δ^(n-1)*δ := by
    nth_rewrite 3 [← Real.rpow_one δ]
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [h3] at h2
  rw [le_div_iff₀ (by positivity)]
  have h4 : (δ^(n-1)*(L*ϖ2*c*N))*δ ≤ (2*k*δ0)*δ := by nlinarith
  exact le_of_mul_le_mul_right h4 hpos

end Distance

/-! ### Theorem S9.5 -/

section Record

variable {X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
variable {P : ℝ → ℝ} {α k L δ0 c N n Jbar ϖ ϖ2 : ℝ}

/-- **Theorem S9.5, setting and part (i).** The maxima in `W_∅` and `V*` are attained and `V* ≥ 0`; every policy
chosen from a record gains at most `TV(P₀, P₁)V* ≤ V*√(KL(P₁‖P₀)/2)` over `W_∅`. -/
theorem supp_S9_5_i (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (P0 P1 : Measure X)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (hfin : klDiv P1 P0 ≠ ∞) (pol : X → Θ) (hpol : Measurable pol) :
    (∃ θ, (W0 θ+W1 θ)/2 = welfareNoInfo W0 W1) ∧
    (∃ θ0 θ1, (∀ θ, W0 θ ≤ W0 θ0) ∧ (∀ θ, W1 θ ≤ W1 θ1) ∧ valueOfState W0 W1 = (W0 θ0+W1 θ1)/2-welfareNoInfo W0 W1) ∧
    0 ≤ valueOfState W0 W1 ∧ policyGain W0 W1 P0 P1 pol ≤ tvDist P0 P1*valueOfState W0 W1 ∧
    tvDist P0 P1*valueOfState W0 W1 ≤ valueOfState W0 W1*Real.sqrt ((klDiv P1 P0).toReal/2) := by
  have hV := valueOfState_nonneg W0 W1 hW0 hW1
  obtain ⟨θ, hθ⟩ := exists_eq_iSup_of_compact (fun θ => (W0 θ+W1 θ)/2) (by fun_prop)
  obtain ⟨θ0, h0⟩ := exists_eq_iSup_of_compact W0 hW0
  obtain ⟨θ1, h1⟩ := exists_eq_iSup_of_compact W1 hW1
  refine ⟨⟨θ, hθ⟩, ⟨θ0, θ1, fun θ => h0 ▸ le_iSup_of_compact W0 hW0 θ, fun θ => h1 ▸ le_iSup_of_compact W1 hW1 θ,
      ?_⟩, hV,
    ?_, ?_⟩
  · rw [h0, h1]; rfl
  · exact record_value_le_tv W0 W1 hW0 hW1 P0 P1 pol hpol
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hV
    rw [tvDist_comm]; exact tvDist_le_sqrt_klDiv P1 P0 hfin

theorem bound_order (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ) (hc : 0 < c) (hN : 0 < N) :
    Real.sqrt (c*N*(4*k^2*δ0^2/(L^2*ϖ^2*c*N))^(n/(n-2))/2) =
      Real.sqrt (c*(4*k^2*δ0^2/(L^2*ϖ^2*c))^(n/(n-2))/2)*N^(-(1/(n-2))) := by
  have hn2 : n-2 ≠ 0 := by linarith
  set B := 4*k^2*δ0^2/(L^2*ϖ^2*c) with hB
  have hB0 : 0 < B := by positivity
  have e1 : 4*k^2*δ0^2/(L^2*ϖ^2*c*N) = B/N := by rw [hB, div_div]
  have e2 : c*N*(B/N)^(n/(n-2))/2 = (c*B^(n/(n-2))/2)*(N^(-(1/(n-2))))^2 := by
    rw [Real.div_rpow hB0.le hN.le, ← Real.rpow_natCast (N^(-(1/(n-2)))) 2, ← Real.rpow_mul hN.le]
    have e3 : N^(-(1/(n-2))*((2:ℕ):ℝ)) = N/N^(n/(n-2)) := by
      nth_rewrite 2 [← Real.rpow_one N]
      rw [← Real.rpow_sub hN]; congr 1; push_cast; field_simp; ring
    rw [e3]; ring
  rw [e1, e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hN.le _)]

/-- **Theorem S9.5(ii), one-sided.** The group plays an optimal distance against a test with the power envelope of
S9.4(ii) under its high stakes; the two laws of the record have divergence at most `cNδⁿ`. Then every policy gains at
most `V*{cN B_N^{n/(n-2)}/2}^{1/2}`, which is a constant times `N^{-1/(n-2)}`; at `n = 4` it is the printed
`2√2c_d²δ₀²V*/(L²ϖ²√(cN))`. -/
theorem supp_S9_5_ii_oneSided (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ) (hc : 0 < c)
    (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) {δ : ℝ} (hopt : IsOptimalDistanceR P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (P0 P1 : Measure X) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c*N*δ^n)) (pol : X → Θ) (hpol : Measurable pol) :
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1*Real.sqrt (c*N*(4*k^2*δ0^2/(L^2*ϖ^2*c*N))^(n/(n-2))/2) ∧
    Real.sqrt (c*N*(4*k^2*δ0^2/(L^2*ϖ^2*c*N))^(n/(n-2))/2) =
      Real.sqrt (c*(4*k^2*δ0^2/(L^2*ϖ^2*c))^(n/(n-2))/2)*N^(-(1/(n-2))) ∧
    (n = 4 → policyGain W0 W1 P0 P1 pol ≤ 2*Real.sqrt 2*k^2*δ0^2/(L^2*ϖ^2*Real.sqrt (c*N))*valueOfState W0 W1) := by
  have h1 := (recordvalue_ii_real hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL pol hpol).2
  refine ⟨h1, bound_order hn hk hδ0 hL hϖ hc hN, ?_⟩
  rintro rfl
  refine h1.trans (le_of_eq ?_)
  rw [mul_comm]
  congr 1
  have e1 : ((4:ℝ)/(4-2)) = ((2:ℕ):ℝ) := by norm_num
  rw [e1, Real.rpow_natCast]
  have hs : 0 < Real.sqrt (c*N) := Real.sqrt_pos.mpr (by positivity)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show 0 ≤ c*N by positivity)
  rw [show c*N*(4*k^2*δ0^2/(L^2*ϖ^2*c*N))^2/2 = (2*Real.sqrt 2*k^2*δ0^2/(L^2*ϖ^2*Real.sqrt (c*N)))^2 by
    rw [show (2*Real.sqrt 2*k^2*δ0^2/(L^2*ϖ^2*Real.sqrt (c*N)))^2 =
      4*(Real.sqrt 2)^2*k^4*δ0^4/(L^4*ϖ^4*(Real.sqrt (c*N))^2) by ring, h2, h3]
    field_simp
    ring]
  exact Real.sqrt_sq (by positivity)

/-- **Theorem S9.5(ii), two-sided.** With power at least `α + ϖ₂ min(J, J̄)` and `Lϖ₂J̄ > c_dδ₀²`, the printed
crowding bound and the printed bound on the gain hold at every real `n > 2`; at `n = 4` the exponent of `cN` is
`-1/6`. -/
theorem supp_S9_5_ii_twoSided (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ2) (hc : 0 < c)
    (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ2*min J Jbar ≤ P J-α) (hstakes : k*δ0^2 < L*ϖ2*Jbar) {δ : ℝ}
    (hopt : IsOptimalDistanceR P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (P0 P1 : Measure X) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c*N*δ^n)) (pol : X → Θ) (hpol : Measurable pol) :
    δ^(n-1) ≤ 2*k*δ0/(L*ϖ2*c*N) ∧
    policyGain W0 W1 P0 P1 pol ≤
      valueOfState W0 W1/Real.sqrt 2*(2*k*δ0/(L*ϖ2))^(n/(2*(n-1)))*(c*N)^(-(1/(2*(n-1)))) ∧
    -(1/(2*((4:ℝ)-1))) = -(1/6) := by
  have hcr := twoSided_crowding_real hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt
  refine ⟨hcr, ?_, by norm_num⟩
  have hn1 : 0 < n-1 := by linarith
  have hδ := hopt.1.1
  set G := 2*k*δ0/(L*ϖ2) with hG
  have hG0 : 0 < G := by positivity
  set Y := c*N with hY
  have hY0 : 0 < Y := by positivity
  have e1 : 2*k*δ0/(L*ϖ2*c*N) = G/Y := by rw [hG, hY, div_div]; ring_nf
  rw [e1] at hcr
  have h1 : Y*δ^n ≤ Y*(G/Y)^(n/(n-1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hY0.le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hδ _) hcr (show 0 ≤ n/(n-1) by positivity)
    rwa [← Real.rpow_mul hδ, show (n-1)*(n/(n-1)) = n by field_simp] at h2
  have h3 := policyGain_le_of_kl W0 W1 hW0 hW1 P0 P1 pol hpol hKL h1
  refine h3.trans (le_of_eq ?_)
  have e2 : Y*(G/Y)^(n/(n-1))/2 = (G^(n/(2*(n-1)))*Y^(-(1/(2*(n-1))))/Real.sqrt 2)^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow, ← Real.rpow_natCast (G^_) 2,
      ← Real.rpow_natCast (Y^_) 2, ← Real.rpow_mul hG0.le, ← Real.rpow_mul hY0.le, Real.div_rpow hG0.le hY0.le]
    have e3 : n/(2*(n-1))*((2:ℕ):ℝ) = n/(n-1) := by push_cast; field_simp
    have e4 : Y^(-(1/(2*(n-1)))*((2:ℕ):ℝ)) = Y/Y^(n/(n-1)) := by
      nth_rewrite 2 [← Real.rpow_one Y]
      rw [← Real.rpow_sub hY0]; congr 1; push_cast; field_simp; ring
    rw [e3, e4]; ring
  rw [e2, Real.sqrt_sq (by positivity)]
  ring

/-- **Theorem S9.5(iii).** If `V* > 0` the gain from the price record is strictly below `V*` at every record length
and every exponent; if an owner-linked record costs `F_A < V*`, then at `n = 4` its net gain `V* - F_A` is strictly
larger than the gain from prices once `N` exceeds the printed threshold. -/
theorem supp_S9_5_iii {FA : ℝ} (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ) (hc : 0 < c)
    (hN : 0 < N)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) {δ : ℝ} (hopt : IsOptimalDistanceR P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1) (P0 P1 : Measure X) [IsProbabilityMeasure P0]
    [IsProbabilityMeasure P1] (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c*N*δ^n)) (pol : X → Θ) (hpol : Measurable pol)
    (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧
    (n = 4 → 8*k^4*δ0^4*valueOfState W0 W1^2/(L^4*ϖ^4*c*(valueOfState W0 W1-FA)^2) < N →
      policyGain W0 W1 P0 P1 pol < valueOfState W0 W1-FA) := by
  refine ⟨policyGain_lt_valueOfState W0 W1 hW0 hW1 P0 P1 pol hpol hV (ac_of_klDiv_le hKL), fun h4 hlt => ?_⟩
  refine ((supp_S9_5_ii_oneSided hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL pol hpol).2.2
    h4).trans_lt ?_
  set V := valueOfState W0 W1
  have hD : 0 < V-FA := by linarith
  have hs : 0 < Real.sqrt (c*N) := Real.sqrt_pos.mpr (by positivity)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)] at hlt
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show 0 ≤ c*N by positivity)
  calc (2*Real.sqrt 2*k^2*δ0^2*V)^2 = 4*(Real.sqrt 2)^2*k^4*δ0^4*V^2 := by ring
    _ = 8*k^4*δ0^4*V^2 := by rw [h2]; ring
    _ < N*(L^4*ϖ^4*c*(V-FA)^2) := hlt
    _ = (V-FA)^2*(L^4*ϖ^4*(Real.sqrt (c*N))^2) := by rw [h3]; ring
    _ = _ := by ring

end Record

/-! ### Proposition S11.1 -/

section Hide

variable {P : ℝ → ℝ} {α k L δ0 c N n : ℝ}

/-- **Proposition S11.1(i).** If the power is differentiable at `cNδ₀ⁿ` with positive derivative, no optimal distance is
`δ₀`; every optimal distance is smaller. Any `n > 0`. -/
theorem supp_S11_1_i (hn : 0 < n) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N) {P' : ℝ}
    (hP : HasDerivAt P P' (c*N*δ0^n)) (hP' : 0 < P') {δ : ℝ} (hopt : IsOptimalDistanceR P k L δ0 c N n δ) : δ < δ0 := by
  refine lt_of_le_of_ne hopt.1.2 fun h => ?_
  subst h
  have h1 : HasDerivAt (fun x : ℝ => c*N*x^n) (c*N*(n*δ^(n-1))) δ :=
    (Real.hasDerivAt_rpow_const (Or.inl hδ0.ne')).const_mul _
  have h2 : HasDerivAt (groupCostR P k L δ c N n) (L*(P'*(c*N*(n*δ^(n-1))))) δ := by
    have h3 := (((hasDerivAt_id' δ).const_sub δ).pow 2).const_mul k
    have h4 := (hP.comp δ h1).const_mul L
    refine (h3.add h4).congr_deriv ?_
    simp
  have hpos : 0 < L*(P'*(c*N*(n*δ^(n-1)))) := by have := Real.rpow_pos_of_pos hδ0 (n-1); positivity
  have h5 := (hasDerivAt_iff_tendsto_slope.mp h2).eventually (lt_mem_nhds hpos)
  have h6 : ∀ᶠ y in 𝓝[<] δ, 0 < slope (groupCostR P k L δ c N n) δ y :=
    h5.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  obtain ⟨y, hy, hy2⟩ := (h6.and (Ioo_mem_nhdsLT hδ0)).exists
  rw [slope_def_field, div_pos_iff] at hy
  have h7 := hopt.2 y ⟨hy2.1.le, hy2.2.le⟩
  rcases hy with h | h
  · linarith [h.2, hy2.2]
  · linarith [h.1]

/-- Optimality against the distance at which the information is `bⁿ`. -/
theorem hide_bound (hn : 0 < n) (hk : 0 ≤ k) (hL : 0 < L) (hcont : ContinuousAt P 0) (h0 : P 0 ≤ α)
    (hδ0 : 0 < δ0) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → P (c*N*δ^n) ≤ α+k*δ0^2/L+ε := by
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set b := (η/2)^(1/n) with hb'
  have hb0 : 0 < b := by positivity
  have hbn : b^n = η/2 := by rw [hb', ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one]
  have hP1 : P (b^n) ≤ α+ε := by
    have h1 := hb (x := b^n) (by rw [Real.dist_eq, sub_zero, hbn, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hlim : Tendsto (fun N : ℝ => b*(c*N)^(-(1/n))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < 1/n by positivity)).comp (tendsto_id.const_mul_atTop hc)
    have := h1.const_mul b; rwa [mul_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds hδ0), eventually_gt_atTop 0] with N h1 hN δ hopt
  have hcN : 0 < c*N := by positivity
  have hd0 : 0 ≤ b*(c*N)^(-(1/n)) := by positivity
  have h2 := hopt.2 _ ⟨hd0, h1.le⟩
  have h3 : c*N*(b*(c*N)^(-(1/n)))^n = b^n := by
    rw [Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul hcN.le, neg_mul, one_div_mul_cancel hn.ne',
      Real.rpow_neg_one]
    field_simp
  unfold groupCostR at h2
  rw [h3] at h2
  have h4 : k*(δ0-b*(c*N)^(-(1/n)))^2 ≤ k*δ0^2 := mul_le_mul_of_nonneg_left (by nlinarith) hk
  have h5 : 0 ≤ k*(δ0-δ)^2 := by positivity
  have h6 : L*P (c*N*δ^n) ≤ L*(α+k*δ0^2/L+ε) := by
    have e : L*(α+k*δ0^2/L+ε) = k*δ0^2+L*(α+ε) := by field_simp; ring
    rw [e]; linarith [mul_le_mul_of_nonneg_left hP1 hL.le]
  exact le_of_mul_le_mul_left h6 hL

/-- **Proposition S11.1(ii).** With `P_d` a detection probability, continuous at zero with `P_d(0) ≤ α`,
`lim sup P_d(cNδ*(N)ⁿ) ≤ α + c_dδ₀²/L` along every choice of optimal distances. -/
theorem supp_S11_1_ii (hn : 0 < n) (hk : 0 ≤ k) (hL : 0 < L) (hcont : ContinuousAt P 0) (h0 : P 0 ≤ α)
    (hP0 : ∀ J, 0 ≤ P J) (hδ0 : 0 < δ0) (hc : 0 < c) (δs : ℝ → ℝ)
    (hopt : ∀ N, 0 < N → IsOptimalDistanceR P k L δ0 c N n (δs N)) :
    limsup (fun N : ℝ => P (c*N*δs N^n)) atTop ≤ α+k*δ0^2/L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ⟨0, fun a ha => ?_⟩ ?_
  · obtain ⟨N, hN⟩ := (eventually_map.mp ha).exists
    exact (hP0 _).trans hN
  · filter_upwards [hide_bound hn hk hL hcont h0 hδ0 hc hε, eventually_gt_atTop 0] with N h1 hN
    exact h1 _ (hopt N hN)

/-- The distance from `x` to the nearest position of a group other than `g`. -/
noncomputable def nearest {M : ℕ} (g : Fin M) (p : Fin M → ℝ) (x : ℝ) : ℝ := ⨅ j : {j : Fin M // j ≠ g}, |x-p j|

/-- What group `g` pays at position `x` when the others are at `p`. -/
noncomputable def positionCost {M : ℕ} (P : ℝ → ℝ) (kd L po : Fin M → ℝ) (c N n : ℝ) (p : Fin M →
    ℝ) (g : Fin M) (x : ℝ) : ℝ :=
  kd g*(x-po g)^2+L g*P (c*N*nearest g p x^n)

/-- A pure Nash equilibrium in positions. -/
def IsPositionNash {M : ℕ} (P : ℝ → ℝ) (kd L po : Fin M → ℝ) (c N n : ℝ) (p : Fin M → ℝ) : Prop :=
  ∀ g x, positionCost P kd L po c N n p g (p g) ≤ positionCost P kd L po c N n p g x

/-- **Proposition S11.1(iv).** `M ≥ 2` groups choose positions on the line. Along every family of Nash equilibria,
indexed by the record length, in which the distance `Δ_g` from the preferred position of group `g` to the nearest
other group stays bounded, `lim sup P_d(cNδ_gⁿ) ≤ α + c_{d,g} (lim sup Δ_g²)/L_g`. -/
theorem supp_S11_1_iv {M : ℕ} (hM : 2 ≤ M) (hn : 0 < n) (hcont : ContinuousAt P 0) (hmono : MonotoneOn P (Ici 0))
    (h0 : P 0 ≤ α) (hP0 : ∀ J, 0 ≤ P J) (hc : 0 < c) (kd Lg po : Fin M → ℝ) (g : Fin M) (hk : 0 ≤ kd g) (hL : 0 < Lg g)
    (p : ℝ → Fin M → ℝ) (hp : ∀ N, 0 < N → IsPositionNash P kd Lg po c N n (p N))
    {D : ℝ} (hD : ∀ N, nearest g (p N) (po g) ≤ D) :
    limsup (fun N : ℝ => P (c*N*nearest g (p N) (p N g)^n)) atTop ≤
      α+kd g*limsup (fun N : ℝ => nearest g (p N) (po g)^2) atTop/Lg g := by
  have hne : Nonempty {j : Fin M // j ≠ g} := by
    have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr hM
    obtain ⟨j, hj⟩ := exists_ne g
    exact ⟨⟨j, hj⟩⟩
  have hnn (q : Fin M → ℝ) (x : ℝ) : 0 ≤ nearest g q x := Real.iInf_nonneg fun _ => abs_nonneg _
  have hD0 : 0 ≤ D := (hnn (p 0) (po g)).trans (hD 0)
  set S := limsup (fun N : ℝ => nearest g (p N) (po g)^2) atTop with hS
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun N : ℝ => nearest g (p N) (po g)^2 :=
    isBoundedUnder_of ⟨D^2, fun N => pow_le_pow_left₀ (hnn _ _) (hD N) 2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ⟨0, fun a ha => ?_⟩ ?_
  · obtain ⟨N, hN⟩ := (eventually_map.mp ha).exists
    exact (hP0 _).trans hN
  set e := ε/3 with he
  have he0 : 0 < e := by positivity
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp hcont e he0
  set b := (η/2)^(1/n) with hb'
  have hb0 : 0 < b := by positivity
  have hbn : b^n = η/2 := by rw [hb', ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one]
  have hP1 : P (b^n) ≤ α+e := by
    have h1 := hb (x := b^n) (by rw [Real.dist_eq, sub_zero, hbn, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hlim : Tendsto (fun N : ℝ => b*(c*N)^(-(1/n))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < 1/n by positivity)).comp (tendsto_id.const_mul_atTop hc)
    have := h1.const_mul b; rwa [mul_zero] at this
  have hlim2 : Tendsto (fun N : ℝ => kd g*(2*D*(b*(c*N)^(-(1/n)))+(b*(c*N)^(-(1/n)))^2)) atTop (𝓝 0) := by
    have := ((hlim.const_mul (2*D)).add (hlim.pow 2)).const_mul (kd g); simpa using this
  have hkL : 0 < Lg g/(kd g+1) := by positivity
  have hS2 : ∀ᶠ N : ℝ in atTop, nearest g (p N) (po g)^2 < S+e*(Lg g/(kd g+1)) :=
    eventually_lt_of_limsup_lt (by rw [← hS]; linarith [mul_pos he0 hkL]) hbdd
  filter_upwards [hS2, hlim2.eventually (gt_mem_nhds (mul_pos he0 hL)), eventually_gt_atTop 0] with N h1 h2 hN
  have hcN : 0 < c*N := by positivity
  set h := b*(c*N)^(-(1/n)) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : Fin M // j ≠ g} => |po g-p N j|)
  -- move to the nearest other group, plus `h`
  have h3 := hp N hN g (p N j+h)
  unfold positionCost at h3
  have h4 : nearest g (p N) (p N j+h) ≤ h := by
    refine (ciInf_le (Set.finite_range _).bddBelow j).trans ?_
    rw [add_sub_cancel_left, abs_of_pos hh0]
  have h5 : c*N*nearest g (p N) (p N j+h)^n ≤ b^n := by
    have h6 := Real.rpow_le_rpow (hnn _ _) h4 hn.le
    have h7 : c*N*h^n = b^n := by
      rw [hh, Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul hcN.le, neg_mul, one_div_mul_cancel hn.ne',
        Real.rpow_neg_one]
      field_simp
    rw [← h7]; exact mul_le_mul_of_nonneg_left h6 hcN.le
  have h8 : P (c*N*nearest g (p N) (p N j+h)^n) ≤ α+e :=
    (hmono (mul_nonneg hcN.le (Real.rpow_nonneg (hnn _ _) _)) (Real.rpow_nonneg hb0.le _) h5).trans hP1
  have hdist : |po g-p N j| = nearest g (p N) (po g) := hj
  have h9 : (p N j+h-po g)^2 ≤ nearest g (p N) (po g)^2+(2*D*h+h^2) := by
    have a1 : |p N j+h-po g| ≤ nearest g (p N) (po g)+h := by
      rw [← hdist, abs_sub_comm (po g)]
      calc |p N j+h-po g| = |(p N j-po g)+h| := by congr 1; ring
        _ ≤ |p N j-po g|+|h| := abs_add_le _ _
        _ = _ := by rw [abs_of_pos hh0]
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    rw [sq_abs] at a2
    nlinarith [mul_le_mul_of_nonneg_right (hD N) hh0.le]
  have h10 := mul_le_mul_of_nonneg_left h9 hk
  have h11 := mul_le_mul_of_nonneg_left h8 hL.le
  have h12 : 0 ≤ kd g*(p N g-po g)^2 := by positivity
  have h13 : kd g*(nearest g (p N) (po g)^2) ≤ kd g*S+e*Lg g := by
    have a1 := mul_le_mul_of_nonneg_left h1.le hk
    have a2 : kd g*(e*(Lg g/(kd g+1))) ≤ e*Lg g := by
      rw [show kd g*(e*(Lg g/(kd g+1))) = (e*Lg g)*(kd g/(kd g+1)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  have h14 : Lg g*P (c*N*nearest g (p N) (p N g)^n) ≤ Lg g*(α+kd g*S/Lg g+ε) := by
    have e1 : Lg g*(α+kd g*S/Lg g+ε) = kd g*S+Lg g*(α+3*e) := by rw [he]; field_simp; ring
    rw [e1]
    linarith
  exact le_of_mul_le_mul_left h14 hL

end Hide

end Paper1Revision95C
