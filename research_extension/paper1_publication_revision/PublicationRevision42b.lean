import PublicationRevision24
import Mathlib

/-!
# Revision 42b: uniform crowding and the monitoring game for a family of power functions

The group of Proposition `prop:endogenous_supervisor` chooses a spacing `d ∈ [0, d₀]` and
minimizes `k (d₀ - d)^2 + L · P_α(√(2J))` with `J = c N d^n`.  This file proves, for every
family `P_α` of power functions satisfying the explicit conditions of `PowerFamily` (both Gaussian
power functions satisfy them, see `PublicationRevision42`), the uniform crowding statements, the
low-stakes separation, and the commitment and simultaneous-move conclusions.
-/

open Filter Set
open scoped Topology

namespace Paper1Revision42

/-- The divergence `J = c N d^n` of the record at spacing `d`. -/
noncomputable def info (c n : ℝ) (N : ℕ) (d : ℝ) : ℝ := c * N * d ^ n

/-- The signal-to-noise ratio `√(2J)` of the Gaussian shift experiment. -/
noncomputable def snr (c n : ℝ) (N : ℕ) (d : ℝ) : ℝ := Real.sqrt (2 * info c n N d)

theorem snr_eq {c n : ℝ} (N : ℕ) {d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    snr c n N d = Real.sqrt (2 * c * N) * d ^ (n / 2) := by
  rw [snr, info, show 2 * (c * N * d ^ n) = (2 * c * N) * d ^ n by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (d ^ n), ← Real.rpow_mul hd]
  ring_nf

theorem snr_nonneg (c n : ℝ) (N : ℕ) (d : ℝ) : 0 ≤ snr c n N d := Real.sqrt_nonneg _

theorem snr_zero {c n : ℝ} (N : ℕ) (hn : 0 < n) : snr c n N 0 = 0 := by
  rw [snr, info, Real.zero_rpow hn.ne']; simp

theorem snr_mono {c n : ℝ} (N : ℕ) (hc : 0 ≤ c) (hn : 0 ≤ n) {d d' : ℝ} (hd : 0 ≤ d)
    (hdd : d ≤ d') : snr c n N d ≤ snr c n N d' := by
  unfold snr info
  apply Real.sqrt_le_sqrt
  have := Real.rpow_le_rpow hd hdd hn
  have : 0 ≤ c * N := by positivity
  nlinarith

theorem continuous_snr {c n : ℝ} (N : ℕ) (hn : 0 ≤ n) : Continuous (snr c n N) := by
  unfold snr info
  have := Real.continuous_rpow_const hn
  fun_prop

theorem tendsto_snr {c n d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun N : ℕ => snr c n N d) atTop atTop := by
  unfold snr info
  have hpos : 0 < 2 * c * d ^ n := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hpos
  have h2 := Real.tendsto_sqrt_atTop.comp h
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  ring_nf

/-- The group's expected cost at spacing `d` against the power function `P`. -/
noncomputable def loss (P : ℝ → ℝ) (k L d₀ c n : ℝ) (N : ℕ) (d : ℝ) : ℝ :=
  k * (d₀ - d) ^ 2 + L * P (snr c n N d)

/-- `d` is a global minimizer of the group's cost on `[0, d₀]` (a best response). -/
def IsBestResponse (P : ℝ → ℝ) (k L d₀ c n : ℝ) (N : ℕ) (d : ℝ) : Prop :=
  d ∈ Icc 0 d₀ ∧ ∀ d' ∈ Icc 0 d₀, loss P k L d₀ c n N d ≤ loss P k L d₀ c n N d'

/-- Explicit conditions on a family of power functions `s ↦ P α s` (`s = √(2J)`), indexed by
the level `α` in a set `A`.  Both Gaussian power functions satisfy them
(`PublicationRevision42.oneSided_powerFamily`, `twoSided_powerFamily`). -/
structure PowerFamily (A : Set ℝ) (P : ℝ → ℝ → ℝ) : Prop where
  level : ∀ α ∈ A, P α 0 = α
  mono : ∀ α ∈ A, MonotoneOn (P α) (Ici 0)
  cont : ∀ α ∈ A, ContinuousOn (P α) (Ici 0)
  le_one : ∀ α ∈ A, ∀ s, 0 ≤ s → P α s ≤ 1
  sat : ∀ η > 0, ∃ S, ∀ α ∈ A, ∀ s, S ≤ s → 1 - η ≤ P α s
  gap : ∀ σ > 0, ∃ g > 0, ∀ α ∈ A, g ≤ P α σ - α
  lip : ∀ α ∈ A, ∀ s, 0 ≤ s → P α s - α ≤ s

section Generic

variable {A : Set ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ}

/-- A best response exists for every record length. -/
theorem exists_bestResponse (hF : PowerFamily A P) {α : ℝ} (hα : α ∈ A) (hd₀ : 0 ≤ d₀)
    (hn : 0 ≤ n) (N : ℕ) : ∃ d, IsBestResponse (P α) k L d₀ c n N d := by
  have hcont : ContinuousOn (loss (P α) k L d₀ c n N) (Icc 0 d₀) := by
    unfold loss
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.mul continuousOn_const
    exact (hF.cont α hα).comp (continuous_snr N hn).continuousOn
      fun d _ => (show 0 ≤ snr c n N d from snr_nonneg c n N d)
  obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd₀) hcont
  exact ⟨d, hd, fun d' hd' => hmin hd'⟩

/-- Comparison with zero spacing: the detection premium is at most `2 k d₀ d / L`. -/
theorem bestResponse_premium (hF : PowerFamily A P) {α : ℝ} (hα : α ∈ A) (hk : 0 ≤ k)
    (hL : 0 < L) (hd₀ : 0 ≤ d₀) (hn : 0 < n) {N : ℕ} {d : ℝ}
    (hbr : IsBestResponse (P α) k L d₀ c n N d) :
    P α (snr c n N d) - α ≤ 2 * k * d₀ * d / L := by
  exact Paper1Revision24.best_response_detection_premium L k d₀ d α
    (fun x => P α (snr c n N x)) hL hk
    (by show P α (snr c n N 0) = α; rw [snr_zero N hn, hF.level α hα])
    (by have h := hbr.2 0 ⟨le_rfl, hd₀⟩; unfold loss at h; linarith)

theorem premium_nonneg (hF : PowerFamily A P) {α : ℝ} (hα : α ∈ A) (N : ℕ) (d : ℝ) :
    0 ≤ P α (snr c n N d) - α := by
  have := hF.mono α hα (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
    (show snr c n N d ∈ Ici 0 from snr_nonneg c n N d) (snr_nonneg c n N d)
  rw [hF.level α hα] at this
  linarith

/-- **Uniform crowding.** Under the uniform high-stakes margin, every best response is eventually
below any `ε > 0`, uniformly over the levels in `A`. -/
theorem uniform_crowding (hF : PowerFamily A P) {αbar : ℝ} (hA : ∀ α ∈ A, α ≤ αbar)
    (hk : 0 ≤ k) (hL : 0 < L) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ A, ∀ d, IsBestResponse (P α) k L d₀ c n N d → d < ε := by
  set η := (L * (1 - αbar) - k * d₀ ^ 2) / (2 * L) with hη
  have hηpos : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨S, hS⟩ := hF.sat η hηpos
  filter_upwards [(tendsto_snr (n := n) hc hε).eventually_ge_atTop S] with N hN α hα d hbr
  have hLη : L * η = (L * (1 - αbar) - k * d₀ ^ 2) / 2 := by
    rw [hη]; field_simp
  by_contra hcon
  rw [not_lt] at hcon
  have hd0 : 0 ≤ d := hbr.1.1
  have hfar : 1 - η ≤ P α (snr c n N d) :=
    hS α hα _ (hN.trans (snr_mono N hc.le hn.le hε.le hcon))
  have h := hbr.2 0 ⟨le_rfl, hd0.trans hbr.1.2⟩
  unfold loss at h
  rw [snr_zero N hn, hF.level α hα] at h
  have hαle := hA α hα
  nlinarith [mul_le_mul_of_nonneg_left hfar hL.le, mul_nonneg hk (sq_nonneg (d₀ - d))]

/-- The signal-to-noise ratio at every best response tends to zero uniformly. -/
theorem uniform_snr_small (hF : PowerFamily A P) {αbar : ℝ} (hA : ∀ α ∈ A, α ≤ αbar)
    (hk : 0 ≤ k) (hL : 0 < L) (hd₀ : 0 ≤ d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ A, ∀ d, IsBestResponse (P α) k L d₀ c n N d →
      snr c n N d < σ := by
  obtain ⟨g, hg, hgap⟩ := hF.gap σ hσ
  have hkd : 0 ≤ 2 * k * d₀ := by positivity
  set ε := g * L / (2 * k * d₀ + 1) with hε
  have hεpos : 0 < ε := by positivity
  filter_upwards [uniform_crowding hF hA hk hL hc hn hstake hεpos] with N hN α hα d hbr
  by_contra hcon
  rw [not_lt] at hcon
  have hmono := hF.mono α hα (show σ ∈ Ici 0 from hσ.le)
    (show snr c n N d ∈ Ici 0 from snr_nonneg c n N d) hcon
  have hprem := bestResponse_premium hF hα hk hL hd₀ hn hbr
  have hdlt := hN α hα d hbr
  have hgα := hgap α hα
  have h1 : 2 * k * d₀ * d / L ≤ 2 * k * d₀ * ε / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdlt.le hkd) hL.le
  have h2 : 2 * k * d₀ * ε / L < g := by
    rw [hε, div_lt_iff₀ hL]
    rw [show 2 * k * d₀ * (g * L / (2 * k * d₀ + 1)) = g * L * (2 * k * d₀ / (2 * k * d₀ + 1))
      by field_simp]
    have : 2 * k * d₀ / (2 * k * d₀ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [mul_pos hg hL]
  linarith

/-- The detection premium and the distortion cost at best responses converge uniformly:
`P_α(√(2J*)) - α → 0` and `k (d₀ - d*)^2 → k d₀^2`. -/
theorem uniform_premium_and_distortion (hF : PowerFamily A P) {αbar : ℝ}
    (hA : ∀ α ∈ A, α ≤ αbar) (hk : 0 ≤ k) (hL : 0 < L) (hd₀ : 0 ≤ d₀) (hc : 0 < c)
    (hn : 0 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ A, ∀ d, IsBestResponse (P α) k L d₀ c n N d →
      |P α (snr c n N d) - α| < η ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < η := by
  have hε : 0 < min (η * L / (2 * k * d₀ + 1)) (η / (2 * k * d₀ + 1)) := by
    apply lt_min <;> positivity
  filter_upwards [uniform_crowding hF hA hk hL hc hn hstake hε] with N hN α hα d hbr
  have hdlt := hN α hα d hbr
  have hd0 := hbr.1.1
  have hdd := hbr.1.2
  have hkd : 0 ≤ k * d₀ := by positivity
  constructor
  · rw [abs_of_nonneg (premium_nonneg hF hα N d)]
    have hprem := bestResponse_premium hF hα hk hL hd₀ hn hbr
    have h1 : d < η * L / (2 * k * d₀ + 1) := hdlt.trans_le (min_le_left _ _)
    have h2 : 2 * k * d₀ * d < η * L := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * k * d₀ + 1)).mp h1
      nlinarith [mul_nonneg hkd hd0]
    have h3 : 2 * k * d₀ * d / L < η := (div_lt_iff₀ hL).mpr (by linarith)
    linarith
  · have h1 : d < η / (2 * k * d₀ + 1) := hdlt.trans_le (min_le_right _ _)
    have h2 : d * (2 * k * d₀ + 1) < η := (lt_div_iff₀ (by positivity)).mp h1
    rw [abs_lt]
    constructor
    · nlinarith [mul_nonneg hk hd0, mul_nonneg hkd hd0]
    · nlinarith [mul_le_mul_of_nonneg_left hdd (mul_nonneg hk hd0), mul_nonneg hkd hd0]

/-- **Hiding is never complete.** Every best response is strictly positive (any `N`). -/
theorem bestResponse_pos (hF : PowerFamily A P) {α : ℝ} (hα : α ∈ A) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 ≤ c) (hn : 2 < n) {N : ℕ} {d : ℝ}
    (hbr : IsBestResponse (P α) k L d₀ c n N d) : 0 < d := by
  rcases hbr.1.1.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  set a := Real.sqrt (2 * c * N)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  set q := n / 2 - 1
  have hq : 0 < q := by simp only [q]; linarith
  -- g(x) = k x + L a x^q is continuous with g 0 = 0
  have hg : ContinuousAt (fun x : ℝ => k * x + L * a * x ^ q) 0 := by
    have := Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
    fun_prop
  have hg0 : (fun x : ℝ => k * x + L * a * x ^ q) 0 = 0 := by
    simp [Real.zero_rpow hq.ne']
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), k * x + L * a * x ^ q < 2 * k * d₀ := by
    have h0lt : (fun x : ℝ => k * x + L * a * x ^ q) 0 < 2 * k * d₀ := by
      rw [hg0]; positivity
    exact hg.eventually (gt_mem_nhds h0lt)
  obtain ⟨x, hx1, hx2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hd₀)).exists
  have hxpos : 0 < x := hx2.1
  have hcmp := hbr.2 x ⟨hxpos.le, hx2.2⟩
  unfold loss at hcmp
  rw [snr_zero N (by linarith), hF.level α hα] at hcmp
  have hlip := hF.lip α hα (snr c n N x) (snr_nonneg c n N x)
  rw [snr_eq N hc hxpos.le] at hlip hcmp
  have hpow : x ^ (n / 2) = x * x ^ q := by
    rw [show n / 2 = 1 + q by simp only [q]; ring, Real.rpow_add hxpos, Real.rpow_one]
  rw [hpow] at hlip hcmp
  have hmul := mul_lt_mul_of_pos_left hx1 hxpos
  nlinarith [mul_le_mul_of_nonneg_left hlip hL.le]

/-- For large records every best response is interior: `0 < d < d₀`. -/
theorem eventually_interior (hF : PowerFamily A P) {αbar : ℝ} (hA : ∀ α ∈ A, α ≤ αbar)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ A, ∀ d, IsBestResponse (P α) k L d₀ c n N d →
      0 < d ∧ d < d₀ := by
  filter_upwards [uniform_crowding hF hA hk.le hL hc (by linarith : (0:ℝ) < n) hstake hd₀] with N hN α hα d hbr
  exact ⟨bestResponse_pos hF hα hk hL hd₀ hc.le hn hbr, hN α hα d hbr⟩

/-- **Low-stakes separation.** At a fixed level with `L (1 - α) < k d₀²`, best responses
converge to `d₀` and detection to one. -/
theorem lowStakes_separation (hF : PowerFamily A P) {α : ℝ} (hα : α ∈ A) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n)
    (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P α) k L d₀ c n N d →
      1 - η < P α (snr c n N d)) := by
  have hsep : ∀ ε > 0, ε ≤ d₀ → ∀ᶠ N : ℕ in atTop, ∀ d,
      IsBestResponse (P α) k L d₀ c n N d → d₀ - ε < d := by
    intro ε hε hεd
    set G := k * d₀ ^ 2 + L * α - L with hG
    have hGpos : 0 < G := by rw [hG]; linarith
    set δ := min (ε / 2) (G / (4 * k * d₀)) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδG : δ ≤ G / (4 * k * d₀) := min_le_right _ _
    have hδG' : 4 * k * d₀ * δ ≤ G := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * k * d₀)).mp hδG; linarith
    set η := k * ε ^ 2 / (2 * L) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨S, hS⟩ := hF.sat η hηpos
    filter_upwards [(tendsto_snr (n := n) hc hδpos).eventually_ge_atTop S] with N hN d hbr
    by_contra hcon
    rw [not_lt] at hcon
    have hd0 := hbr.1.1
    have hcmp := hbr.2 d₀ ⟨hd₀.le, le_rfl⟩
    unfold loss at hcmp
    have hP1 := hF.le_one α hα (snr c n N d₀) (snr_nonneg c n N d₀)
    have hlevel : α ≤ P α (snr c n N d) := by
      have := hF.mono α hα (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0)
        (show snr c n N d ∈ Ici 0 from snr_nonneg c n N d) (snr_nonneg c n N d)
      rwa [hF.level α hα] at this
    have hLη : L * η = k * ε ^ 2 / 2 := by rw [hη]; field_simp
    rcases lt_or_ge d δ with hdδ | hdδ
    · have hsq : (d₀ - δ) ^ 2 ≤ (d₀ - d) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) (by linarith)
      have : k * (d₀ - δ) ^ 2 ≥ k * d₀ ^ 2 - 2 * k * d₀ * δ := by nlinarith [sq_nonneg δ]
      nlinarith [mul_le_mul_of_nonneg_left hsq hk.le, mul_le_mul_of_nonneg_left hlevel hL.le,
        mul_le_mul_of_nonneg_left hP1 hL.le]
    · have hfar := hS α hα _ (hN.trans (snr_mono N hc.le hn.le hδpos.le hdδ))
      have hsq : ε ^ 2 ≤ (d₀ - d) ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hk.le, mul_le_mul_of_nonneg_left hfar hL.le,
        mul_le_mul_of_nonneg_left hP1 hL.le]
  refine ⟨fun ε hε => ?_, fun η hη => ?_⟩
  · filter_upwards [hsep (min ε d₀) (lt_min hε hd₀) (min_le_right _ _)] with N hN d hbr
    linarith [hN d hbr, min_le_left ε d₀]
  · obtain ⟨S, hS⟩ := hF.sat (η / 2) (by linarith)
    filter_upwards [hsep (d₀ / 2) (by linarith) (by linarith),
      (tendsto_snr (n := n) hc (half_pos hd₀)).eventually_ge_atTop S] with N hN hS' d hbr
    have hd := hN d hbr
    have := hS α hα _ (hS'.trans (snr_mono N hc.le hn.le (show (0:ℝ) ≤ d₀ / 2 by linarith)
      (show d₀ / 2 ≤ d by linarith)))
    linarith

end Generic

/-! ## The monitoring game of Proposition `prop:endogenous_supervisor`(ii) -/

/-- Detection probability at monitoring size `α` and divergence `J`; size `0` never rejects. -/
noncomputable def detect (P : ℝ → ℝ → ℝ) (α J : ℝ) : ℝ :=
  if α = 0 then 0 else P α (Real.sqrt (2 * J))

/-- The group's cost `L P_d(α, J) + k (d₀ - d)^2`. -/
noncomputable def traderLoss (P : ℝ → ℝ → ℝ) (k L d₀ c n : ℝ) (N : ℕ) (α d : ℝ) : ℝ :=
  k * (d₀ - d) ^ 2 + L * detect P α (info c n N d)

/-- The supervisor's payoff `V_det (P_d(α, J) - α) - C(α)`. -/
noncomputable def supPay (P : ℝ → ℝ → ℝ) (V : ℝ) (C : ℝ → ℝ) (c n : ℝ) (N : ℕ) (α d : ℝ) : ℝ :=
  V * (detect P α (info c n N d) - α) - C α

/-- `d` is a best response of the group to monitoring size `α`. -/
def IsTraderBR (P : ℝ → ℝ → ℝ) (k L d₀ c n : ℝ) (N : ℕ) (α d : ℝ) : Prop :=
  d ∈ Icc 0 d₀ ∧ ∀ d' ∈ Icc 0 d₀, traderLoss P k L d₀ c n N α d ≤ traderLoss P k L d₀ c n N α d'

theorem traderLoss_of_ne {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} {α : ℝ} (hα : α ≠ 0)
    (d : ℝ) : traderLoss P k L d₀ c n N α d = loss (P α) k L d₀ c n N d := by
  simp [traderLoss, loss, detect, hα, snr]

theorem isTraderBR_iff {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} {α : ℝ} (hα : α ≠ 0) (d : ℝ) :
    IsTraderBR P k L d₀ c n N α d ↔ IsBestResponse (P α) k L d₀ c n N d := by
  simp only [IsTraderBR, IsBestResponse, traderLoss_of_ne hα]

theorem detect_zero (P : ℝ → ℝ → ℝ) (J : ℝ) : detect P 0 J = 0 := by simp [detect]

/-- Without monitoring the group does not crowd: its unique best response is `d₀`. -/
theorem traderBR_zero_iff {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} (hk : 0 < k) (hd₀ : 0 ≤ d₀)
    (d : ℝ) : IsTraderBR P k L d₀ c n N 0 d ↔ d = d₀ := by
  constructor
  · rintro ⟨_, h⟩
    have := h d₀ ⟨hd₀, le_rfl⟩
    rw [traderLoss, traderLoss, detect_zero, detect_zero] at this
    have h2 : (d₀ - d) ^ 2 = 0 := by
      have : k * (d₀ - d) ^ 2 ≤ 0 := by nlinarith
      have h3 : (d₀ - d) ^ 2 ≤ 0 := by
        by_contra h4
        rw [not_le] at h4
        nlinarith [mul_pos hk h4]
      exact le_antisymm h3 (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linarith
  · rintro rfl
    refine ⟨⟨hd₀, le_rfl⟩, fun d' _ => ?_⟩
    rw [traderLoss, traderLoss, detect_zero, detect_zero]
    nlinarith [mul_nonneg hk.le (sq_nonneg (d - d'))]

section Game

variable {αmin αbar : ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

/-- **Stackelberg collapse.** Under high stakes, for all large records, every positive monitoring
size yields a strictly negative payoff at every best response of the group, while zero
monitoring yields zero. -/
theorem stackelberg_collapse (hF : PowerFamily (Icc αmin αbar) P) (hαmin : 0 < αmin)
    (hk : 0 ≤ k) (hL : 0 < L) (hd₀ : 0 ≤ d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop,
      (∀ α ∈ Icc αmin αbar, ∀ d, IsTraderBR P k L d₀ c n N α d → supPay P V C c n N α d < 0) ∧
      (∀ d, supPay P V C c n N 0 d = 0) := by
  have hη : 0 < cmin / (V + 1) := by positivity
  filter_upwards [uniform_premium_and_distortion hF (fun α hα => hα.2) hk hL hd₀ hc hn hstake hη]
    with N hN
  refine ⟨fun α hα d hbr => ?_, fun d => by simp [supPay, detect, hC0]⟩
  have hα0 : α ≠ 0 := (hαmin.trans_le hα.1).ne'
  have hbr' := (isTraderBR_iff hα0 d).mp hbr
  have hprem := (abs_lt.mp (hN α hα d hbr').1).2
  have hdet : detect P α (info c n N d) = P α (snr c n N d) := by simp [detect, hα0, snr]
  unfold supPay
  rw [hdet]
  have h1 : V * (P α (snr c n N d) - α) ≤ V * (cmin / (V + 1)) :=
    mul_le_mul_of_nonneg_left hprem.le hV
  have h2 : V * (cmin / (V + 1)) < cmin := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [hC α hα]

/-- **Commitment selects zero monitoring.** For large records and every selection of the
group's best responses, a monitoring size in `{0} ∪ [α_min, ᾱ]` is an optimal commitment iff
it is `0`. -/
theorem commitment_selects_zero (hF : PowerFamily (Icc αmin αbar) P) (hαmin : 0 < αmin)
    (hk : 0 ≤ k) (hL : 0 < L) (hd₀ : 0 ≤ d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ sel : ℝ → ℝ,
      (∀ α ∈ insert 0 (Icc αmin αbar), IsTraderBR P k L d₀ c n N α (sel α)) →
      ∀ α ∈ insert 0 (Icc αmin αbar),
        (IsMaxOn (fun a => supPay P V C c n N a (sel a)) (insert 0 (Icc αmin αbar)) α ↔
          α = 0) := by
  filter_upwards [stackelberg_collapse hF hαmin hk hL hd₀ hc hn hstake hV hcmin hC hC0]
    with N hN sel hsel α hα
  constructor
  · intro hmax
    rcases hα with h | h
    · exact h
    · exfalso
      have h1 : supPay P V C c n N 0 (sel 0) ≤ supPay P V C c n N α (sel α) :=
        hmax (mem_insert 0 _)
      rw [hN.2] at h1
      have h2 := hN.1 α h (sel α) (hsel α (mem_insert_of_mem 0 h))
      linarith
  · rintro rfl a ha
    show supPay P V C c n N a (sel a) ≤ supPay P V C c n N 0 (sel 0)
    rw [hN.2]
    rcases ha with h | h
    · subst h; rw [hN.2]
    · exact (hN.1 a h (sel a) (hsel a (mem_insert_of_mem 0 h))).le

/-- **No pure-strategy equilibrium in the simultaneous game.** Under high stakes and
`V_det (1 - α_min) > C(α_min)`, for all large records no pair `(α, d)` with
`α ∈ {0} ∪ [α_min, ᾱ]`, `d ∈ [0, d₀]` is a pure Nash equilibrium. -/
theorem no_pure_equilibrium (hF : PowerFamily (Icc αmin αbar) P) (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
      (∀ α' ∈ insert 0 (Icc αmin αbar), supPay P V C c n N α' d ≤ supPay P V C c n N α d) ∧
      (∀ d' ∈ Icc 0 d₀, traderLoss P k L d₀ c n N α d ≤ traderLoss P k L d₀ c n N α d') := by
  have hmin_mem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα⟩
  set G := V * (1 - αmin) - C αmin with hG
  have hGpos : 0 < G := by rw [hG]; linarith
  obtain ⟨S, hS⟩ := hF.sat (G / (V + 1)) (by positivity)
  filter_upwards [stackelberg_collapse hF hαmin hk.le hL hd₀.le hc hn hstake hV hcmin hC hC0,
    (tendsto_snr (n := n) hc hd₀).eventually_ge_atTop S] with N hN hSN
  rintro ⟨α, hα, d, hd, hsup, htr⟩
  rcases hα with h | h
  · -- zero monitoring: the group plays d₀, and deviating to α_min pays
    subst h
    have hdd : d = d₀ := (traderBR_zero_iff hk hd₀.le d).mp ⟨hd, htr⟩
    subst hdd
    have hdev := hsup αmin (mem_insert_of_mem 0 hmin_mem)
    rw [hN.2] at hdev
    have hpow := hS αmin hmin_mem _ hSN
    have hα0 : αmin ≠ 0 := hαmin.ne'
    have hdet : detect P αmin (info c n N d) = P αmin (snr c n N d) := by
      simp [detect, hα0, snr]
    unfold supPay at hdev
    rw [hdet] at hdev
    have h1 : V * (1 - G / (V + 1) - αmin) ≤ V * (P αmin (snr c n N d) - αmin) :=
      mul_le_mul_of_nonneg_left (by linarith) hV
    have h2 : V * (G / (V + 1)) < G := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  · -- positive monitoring: zero monitoring is a profitable deviation
    have hneg := hN.1 α h d ⟨hd, htr⟩
    have hdev := hsup 0 (mem_insert 0 _)
    rw [hN.2] at hdev
    linarith

end Game

end Paper1Revision42
