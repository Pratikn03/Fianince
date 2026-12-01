import PublicationRevision42a
import PublicationRevision42b
import Mathlib

/-!
# Revision 42: uniform crowding and monitoring payoff asymptotics in the Gaussian experiment

Paper 1, online supplement, Proposition `prop:endogenous_supervisor` (collected in Theorem
`n:crowding`(ii)–(iii) of the main text), proved in the Gaussian experiment:

* the one-sided power `P_α(s) = Φ(s - z_α)` and the two-sided power
  `P_α(s) = Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`, `s = √(2J)`, `J = c N d^n`, `n > 2`,
  are power families (`oneSided_powerFamily`, `twoSided_powerFamily`);
* every best response is interior for large `N` and satisfies the first-order condition;
* one-sided: `d_N = (4 k d₀ / (n β L))^{2/(n-2)} (c N)^{-1/(n-2)} (1 + o(1))`, `β = √2 φ(z_α)`,
  and `J_N = c N d_N^n = K^n (c N)^{-2/(n-2)} (1 + o(1))`, uniformly in `α ∈ [α_min, ᾱ]`;
* two-sided: `d_N = (2 k d₀ / (n L c₂ c N))^{1/(n-1)} (1 + o(1))`, `c₂ = 2 z_{α/2} φ(z_{α/2})`,
  and `J_N = K₂^n (c N)^{-1/(n-1)} (1 + o(1))`, uniformly in `α`;
* Stackelberg collapse and the absence of a pure-strategy equilibrium for large records.
-/

open Filter Set
open scoped Topology

namespace Paper1Revision42

/-! ## The two Gaussian power functions -/

/-- One-sided power along a known normal direction: `P_α(s) = Φ(s - z_α)`. -/
noncomputable def P1 (α s : ℝ) : ℝ := Phi (s - zq α)

/-- Two-sided power with critical value `z_{α/2}` as a function of the critical value. -/
noncomputable def T2 (z s : ℝ) : ℝ := Phi (s - z) + Phi (-s - z)

/-- Two-sided power: `P_α(s) = Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`. -/
noncomputable def P2 (α s : ℝ) : ℝ := T2 (zq (α / 2)) s

/-- A continuous positive function on a closed interval has a positive lower bound. -/
theorem exists_pos_lower_bound {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ z ∈ Icc a b, 0 < f z) : ∃ g > 0, ∀ z ∈ Icc a b, g ≤ f z := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact absurd hz (Set.notMem_empty z)⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn h hf
    exact ⟨f z₀, hpos z₀ hz₀, fun z hz => hmin hz⟩

theorem zq_mem_Icc {αmin αbar α : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1)
    (hα : α ∈ Icc αmin αbar) : zq α ∈ Icc (zq αbar) (zq αmin) :=
  ⟨zq_antitone (hαmin.trans_le hα.1) hα.2 hαbar,
    zq_antitone hαmin hα.1 (hα.2.trans_lt hαbar)⟩

theorem exists_Phi_ge {η : ℝ} (hη : 0 < η) : ∃ T, ∀ t, T ≤ t → 1 - η ≤ Phi t := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (tendsto_Phi_atTop.eventually (lt_mem_nhds (show 1 - η < 1 by linarith)))
  exact ⟨T, fun t ht => (hT t ht).le⟩

/-- **The one-sided Gaussian power is a power family** on `[α_min, ᾱ] ⊂ (0, 1/2)`. -/
theorem oneSided_powerFamily {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) :
    PowerFamily (Icc αmin αbar) P1 where
  level α hα := by
    simp only [P1, zero_sub]; exact Phi_neg_zq (hαmin.trans_le hα.1) (by linarith [hα.2])
  mono α _ x _ y _ hxy := Phi_strictMono.monotone (by linarith)
  cont α _ := (continuous_Phi.comp (continuous_id.sub continuous_const)).continuousOn
  le_one α _ s _ := Phi_le_one _
  sat η hη := by
    obtain ⟨T, hT⟩ := exists_Phi_ge hη
    refine ⟨T + zq αmin, fun α hα s hs => hT _ ?_⟩
    have := (zq_mem_Icc hαmin (by linarith) hα).2
    linarith
  gap σ hσ := by
    obtain ⟨g, hg, hgb⟩ := exists_pos_lower_bound (a := zq αbar) (b := zq αmin)
      (f := fun z => Phi (σ - z) - Phi (-z))
      ((continuous_Phi.comp (continuous_const.sub continuous_id)).sub
        (continuous_Phi.comp continuous_neg)).continuousOn
      (fun z _ => sub_pos.mpr (Phi_strictMono (by linarith)))
    refine ⟨g, hg, fun α hα => ?_⟩
    have h := hgb (zq α) (zq_mem_Icc hαmin (by linarith) hα)
    have hl : Phi (-zq α) = α := Phi_neg_zq (hαmin.trans_le hα.1) (by linarith [hα.2])
    simp only [P1]
    linarith
  lip α hα s hs := by
    have hl : Phi (-zq α) = α := Phi_neg_zq (hαmin.trans_le hα.1) (by linarith [hα.2])
    have h := Phi_lipschitz (-zq α) (s - zq α)
    rw [show s - zq α - -zq α = s by ring, abs_of_nonneg hs] at h
    simp only [P1]
    linarith [le_abs_self (Phi (s - zq α) - Phi (-zq α))]

theorem T2_hasDerivAt (z s : ℝ) :
    HasDerivAt (T2 z) (stdPDF (s - z) - stdPDF (s + z)) s := by
  have h1 := (Phi_hasDerivAt (s - z)).comp s ((hasDerivAt_id' s).sub_const z)
  have h2 := (Phi_hasDerivAt (-s - z)).comp s ((hasDerivAt_neg' s).sub_const z)
  have h := h1.add h2
  have he : stdPDF (-s - z) = stdPDF (s + z) := by
    rw [show -s - z = -(s + z) by ring, stdPDF_neg]
  have key : stdPDF (s - z) - stdPDF (s + z) = stdPDF (s - z) * 1 + stdPDF (-s - z) * -1 := by
    rw [he]; ring
  rw [key]
  exact h

theorem continuous_T2 (z : ℝ) : Continuous (T2 z) := by
  unfold T2
  have := continuous_Phi
  fun_prop

theorem T2_strictMonoOn {z : ℝ} (hz : 0 < z) : StrictMonoOn (T2 z) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_T2 z).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(T2_hasDerivAt z x).deriv, sub_pos]
  apply stdPDF_lt_of_abs_lt
  rw [abs_of_pos (show 0 < x + z by linarith [mem_Ioi.mp hx]), abs_sub_lt_iff]
  constructor <;> linarith [mem_Ioi.mp hx]

theorem T2_zero (z : ℝ) : T2 z 0 = 2 * Phi (-z) := by
  simp only [T2, zero_sub, neg_zero]; ring

theorem T2_le_one {z : ℝ} (hz : 0 ≤ z) (s : ℝ) : T2 z s ≤ 1 := by
  have h := Phi_neg (s + z)
  rw [show -(s + z) = -s - z by ring] at h
  have := Phi_strictMono.monotone (show s - z ≤ s + z by linarith)
  simp only [T2]
  linarith

theorem twoSided_level {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : P2 α 0 = α := by
  rw [P2, T2_zero, Phi_neg_zq (by linarith) (by linarith)]; ring

/-- **The two-sided Gaussian power is a power family** on `[α_min, ᾱ] ⊂ (0, 1/2)`. -/
theorem twoSided_powerFamily {αmin αbar : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) : PowerFamily (Icc αmin αbar) P2 where
  level α hα := twoSided_level (hαmin.trans_le hα.1) (by linarith [hα.2])
  mono α hα := (T2_strictMonoOn (zq_pos (by linarith [hα.1]) (by linarith [hα.2]))).monotoneOn
  cont α _ := (continuous_T2 _).continuousOn
  le_one α hα s _ := T2_le_one (zq_pos (by linarith [hα.1]) (by linarith [hα.2])).le s
  sat η hη := by
    obtain ⟨T, hT⟩ := exists_Phi_ge hη
    refine ⟨T + zq (αmin / 2), fun α hα s hs => ?_⟩
    have hz := (zq_mem_Icc (αmin := αmin / 2) (αbar := αbar / 2) (α := α / 2)
      (by linarith) (by linarith) ⟨by linarith [hα.1], by linarith [hα.2]⟩).2
    have := hT (s - zq (α / 2)) (by linarith)
    simp only [P2, T2]
    linarith [Phi_nonneg (-s - zq (α / 2))]
  gap σ hσ := by
    have hzlo : 0 < zq (αbar / 2) := zq_pos (by linarith) (by linarith)
    obtain ⟨g, hg, hgb⟩ := exists_pos_lower_bound (a := zq (αbar / 2)) (b := zq (αmin / 2))
      (f := fun z => T2 z σ - T2 z 0)
      (by
        unfold T2
        have := continuous_Phi
        apply Continuous.continuousOn
        fun_prop)
      (fun z hz => sub_pos.mpr (T2_strictMonoOn (hzlo.trans_le hz.1)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσ.le) hσ))
    refine ⟨g, hg, fun α hα => ?_⟩
    have h := hgb (zq (α / 2)) (zq_mem_Icc (αmin := αmin / 2) (αbar := αbar / 2)
      (by linarith) (by linarith) ⟨by linarith [hα.1], by linarith [hα.2]⟩)
    have hl := twoSided_level (hαmin.trans_le hα.1) (by linarith [hα.2])
    simp only [P2] at hl ⊢
    linarith
  lip α hα s hs := by
    have hl := twoSided_level (hαmin.trans_le hα.1) (by linarith [hα.2])
    set z := zq (α / 2)
    have hz : 0 < z := zq_pos (by linarith [hα.1]) (by linarith [hα.2])
    simp only [P2, T2_zero] at hl ⊢
    have h := Phi_lipschitz (-z) (s - z)
    rw [show s - z - -z = s by ring, abs_of_nonneg hs] at h
    have h2 := Phi_strictMono.monotone (show -s - z ≤ -z by linarith)
    simp only [T2]
    linarith [le_abs_self (Phi (s - z) - Phi (-z))]

/-! ## First-order conditions at interior best responses -/

/-- The cost as an explicit function on `[0, ∞)` (`snr = √(2cN) d^{n/2}`). -/
theorem loss_eq_on {Q : ℝ → ℝ} {k L d₀ c n : ℝ} (N : ℕ) (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    loss Q k L d₀ c n N x = k * (d₀ - x) ^ 2 + L * Q (Real.sqrt (2 * c * N) * x ^ (n / 2)) := by
  rw [loss, snr_eq N hc hx]

/-- Generic first-order condition: an interior best response is a critical point. -/
theorem foc_of_bestResponse {Q Q' : ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} (hc : 0 ≤ c) {d : ℝ}
    (hd : 0 < d) (hdd : d < d₀) (hQ : HasDerivAt Q (Q' (Real.sqrt (2 * c * N) * d ^ (n / 2)))
      (Real.sqrt (2 * c * N) * d ^ (n / 2)))
    (hbr : IsBestResponse Q k L d₀ c n N d) :
    L * Q' (snr c n N d) * (Real.sqrt (2 * c * N) * (n / 2 * d ^ (n / 2 - 1))) =
      2 * k * (d₀ - d) := by
  set a := Real.sqrt (2 * c * N)
  set f : ℝ → ℝ := fun x => k * (d₀ - x) ^ 2 + L * Q (a * x ^ (n / 2))
  have hmin : IsMinOn f (Icc 0 d₀) d := by
    intro x hx
    have h := hbr.2 x hx
    rw [loss_eq_on N hc hx.1, loss_eq_on N hc hd.le] at h
    exact h
  have hloc : IsLocalMin f d := hmin.isLocalMin (Icc_mem_nhds hd hdd)
  have h1 : HasDerivAt (fun x : ℝ => k * (d₀ - x) ^ 2) (k * (2 * (d₀ - d) * (-1))) d := by
    have := (((hasDerivAt_id' d).const_sub d₀).pow 2).const_mul k
    convert this using 1
    simp
  have h2 : HasDerivAt (fun x : ℝ => a * x ^ (n / 2)) (a * (n / 2 * d ^ (n / 2 - 1))) d :=
    (Real.hasDerivAt_rpow_const (Or.inl hd.ne')).const_mul a
  have h3 := (hQ.comp d h2).const_mul L
  have hf := h1.add h3
  have h0 := hloc.hasDerivAt_eq_zero hf
  rw [snr_eq N hc hd.le]
  linarith

/-- One-sided first-order condition. -/
theorem oneSided_foc {α k L d₀ c n : ℝ} {N : ℕ} (hc : 0 ≤ c) {d : ℝ} (hd : 0 < d)
    (hdd : d < d₀) (hbr : IsBestResponse (P1 α) k L d₀ c n N d) :
    L * stdPDF (snr c n N d - zq α) * (Real.sqrt (2 * c * N) * (n / 2 * d ^ (n / 2 - 1))) =
      2 * k * (d₀ - d) := by
  have hQ : ∀ s, HasDerivAt (P1 α) (stdPDF (s - zq α)) s := fun s => by
    have h := (Phi_hasDerivAt (s - zq α)).comp s ((hasDerivAt_id' s).sub_const (zq α))
    rw [mul_one] at h
    exact h
  exact foc_of_bestResponse (Q' := fun s => stdPDF (s - zq α)) hc hd hdd (hQ _) hbr

/-- Two-sided first-order condition. -/
theorem twoSided_foc {α k L d₀ c n : ℝ} {N : ℕ} (hc : 0 ≤ c) {d : ℝ} (hd : 0 < d)
    (hdd : d < d₀) (hbr : IsBestResponse (P2 α) k L d₀ c n N d) :
    L * (stdPDF (snr c n N d - zq (α / 2)) - stdPDF (snr c n N d + zq (α / 2))) *
      (Real.sqrt (2 * c * N) * (n / 2 * d ^ (n / 2 - 1))) = 2 * k * (d₀ - d) :=
  foc_of_bestResponse (Q' := fun s => stdPDF (s - zq (α / 2)) - stdPDF (s + zq (α / 2)))
    hc hd hdd (T2_hasDerivAt _ _) hbr

/-! ## Elementary estimates -/

theorem abs_mul_sub_one_lt {u v τ : ℝ} (hτ : τ ≤ 1) (hu : |u - 1| < τ) (hv : |v - 1| < τ) :
    |u * v - 1| < 3 * τ := by
  rw [abs_lt] at hu hv ⊢
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hτ0 : 0 < τ := by linarith
  constructor <;> nlinarith

theorem exists_rpow_near_one (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, |x - 1| < δ → |x ^ p - 1| < ε := by
  have h : ContinuousAt (fun x : ℝ => x ^ p) 1 := Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := hball (show dist x 1 < δ by rwa [Real.dist_eq])
  rwa [Real.dist_eq, Real.one_rpow] at this

/-- Second-order expansion of the two-sided power derivative:
`|φ(s - z) - φ(s + z) - c₂ s| ≤ 2 s²` with `c₂ = 2 z φ(z)`. -/
theorem twoSided_deriv_expansion (z : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |stdPDF (s - z) - stdPDF (s + z) - 2 * z * stdPDF z * s| ≤ 2 * s ^ 2 := by
  have hg : ∀ u, HasDerivAt (fun u => stdPDF (u - z) - stdPDF (u + z) - 2 * z * stdPDF z * u)
      (-(u - z) * stdPDF (u - z) - -(u + z) * stdPDF (u + z) - 2 * z * stdPDF z) u := by
    intro u
    have h1 := (stdPDF_hasDerivAt (u - z)).comp u ((hasDerivAt_id' u).sub_const z)
    have h2 := (stdPDF_hasDerivAt (u + z)).comp u ((hasDerivAt_id' u).add_const z)
    have h3 := (hasDerivAt_id' u).const_mul (2 * z * stdPDF z)
    have h := (h1.sub h2).sub h3
    rw [mul_one, mul_one, mul_one] at h
    exact h
  have hbound : ∀ u ∈ Icc 0 s,
      ‖-(u - z) * stdPDF (u - z) - -(u + z) * stdPDF (u + z) - 2 * z * stdPDF z‖ ≤ 2 * s := by
    intro u hu
    have e1 := stdPDF_deriv_lipschitz (-z) (u - z)
    have e2 := stdPDF_deriv_lipschitz z (u + z)
    rw [show u - z - -z = u by ring, abs_of_nonneg hu.1] at e1
    rw [show u + z - z = u by ring, abs_of_nonneg hu.1] at e2
    have hz : -(-z) * stdPDF (-z) - -z * stdPDF z = 2 * z * stdPDF z := by
      rw [stdPDF_neg]; ring
    have key : -(u - z) * stdPDF (u - z) - -(u + z) * stdPDF (u + z) - 2 * z * stdPDF z =
        ((-(u - z) * stdPDF (u - z)) - (-(-z) * stdPDF (-z))) -
        ((-(u + z) * stdPDF (u + z)) - (-z * stdPDF z)) := by
      rw [← hz]; ring
    rw [Real.norm_eq_abs, key]
    calc _ ≤ |(-(u - z) * stdPDF (u - z)) - (-(-z) * stdPDF (-z))| +
          |(-(u + z) * stdPDF (u + z)) - (-z * stdPDF z)| := abs_sub _ _
      _ ≤ u + u := add_le_add e1 e2
      _ ≤ 2 * s := by linarith [hu.2]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc 0 s) (x := 0) (y := s) (C := 2 * s) (fun u _ => (hg u).hasDerivWithinAt)
    hbound (convex_Icc 0 s) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hmv
  have h0 : stdPDF (0 - z) - stdPDF (0 + z) - 2 * z * stdPDF z * 0 = 0 := by
    rw [zero_sub, zero_add, stdPDF_neg]; ring
  rw [h0, sub_zero] at hmv
  nlinarith

/-! ## One-sided crowding rate -/

/-- The paper's constant `(4 k d₀ / (n β L))^{2/(n-2)}` with `β = √2 φ(z_α)`. -/
noncomputable def K1 (k L d₀ n α : ℝ) : ℝ :=
  (4 * k * d₀ / (n * (Real.sqrt 2 * stdPDF (zq α)) * L)) ^ (2 / (n - 2))

/-- The paper's first-order spacing `δ*_N = K (c N)^{-1/(n-2)}` (one-sided). -/
noncomputable def dstar1 (k L d₀ c n : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  K1 k L d₀ n α * (c * N) ^ (-1 / (n - 2))

/-- The information scale `K^n (c N)^{-2/(n-2)}` (one-sided). -/
noncomputable def Jstar1 (k L d₀ c n : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  K1 k L d₀ n α ^ n * (c * N) ^ (-2 / (n - 2))

theorem sqrt_two_mul (X : ℝ) :
    Real.sqrt (2 * X) = Real.sqrt 2 * X ^ ((1 : ℝ) / 2) := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow X]

/-- Exponent algebra behind `δ*`: with `X = c N`,
`(B^{2/(n-2)} X^{-1/(n-2)})^{(n-2)/2} = B X^{-1/2}`. -/
theorem rpow_identity1 {B X n : ℝ} (hB : 0 ≤ B) (hX : 0 < X) (hn : 2 < n) :
    (B ^ (2 / (n - 2)) * X ^ (-1 / (n - 2))) ^ (n / 2 - 1) * X ^ ((1 : ℝ) / 2) = B := by
  have hn2 : n - 2 ≠ 0 := by linarith
  rw [Real.mul_rpow (Real.rpow_nonneg hB _) (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hB,
    ← Real.rpow_mul hX.le, show 2 / (n - 2) * (n / 2 - 1) = 1 by field_simp,
    show -1 / (n - 2) * (n / 2 - 1) = -(1 / 2) by field_simp, Real.rpow_one,
    Real.rpow_neg hX.le, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hX _).ne', mul_one]

/-- `δ*^{(n-2)/2} · (L φ(z_α) √(2cN) n/2) = 2 k d₀`. -/
theorem dstar1_identity {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) :
    dstar1 k L d₀ c n N α ^ (n / 2 - 1) *
      (L * stdPDF (zq α) * (Real.sqrt (2 * c * N) * (n / 2))) = 2 * k * d₀ := by
  have hφ := stdPDF_pos (zq α)
  have hn0 : 0 < n := by linarith
  have hs2 : 0 < Real.sqrt 2 := by positivity
  set B := 4 * k * d₀ / (n * (Real.sqrt 2 * stdPDF (zq α)) * L) with hBdef
  have hB : 0 < B := by positivity
  have hid := rpow_identity1 hB.le hcN hn
  rw [mul_assoc 2 c, sqrt_two_mul, dstar1, K1]
  rw [← hBdef]
  calc (B ^ (2 / (n - 2)) * (c * N) ^ (-1 / (n - 2))) ^ (n / 2 - 1) *
        (L * stdPDF (zq α) * (Real.sqrt 2 * (c * N) ^ ((1 : ℝ) / 2) * (n / 2)))
      = ((B ^ (2 / (n - 2)) * (c * N) ^ (-1 / (n - 2))) ^ (n / 2 - 1) *
          (c * N) ^ ((1 : ℝ) / 2)) * (L * stdPDF (zq α) * Real.sqrt 2 * (n / 2)) := by ring
    _ = B * (L * stdPDF (zq α) * Real.sqrt 2 * (n / 2)) := by rw [hid]
    _ = 2 * k * d₀ := by rw [hBdef]; field_simp; ring

theorem Jstar1_eq {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) :
    Jstar1 k L d₀ c n N α = c * N * dstar1 k L d₀ c n N α ^ n := by
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn0 : 0 < n := by linarith
  have hφ := stdPDF_pos (zq α)
  have hK : 0 ≤ K1 k L d₀ n α := by rw [K1]; apply Real.rpow_nonneg; positivity
  rw [Jstar1, dstar1, Real.mul_rpow hK (Real.rpow_nonneg hcN.le _), ← Real.rpow_mul hcN.le]
  have : c * N * (c * N) ^ (-1 / (n - 2) * n) = (c * N) ^ (-2 / (n - 2)) := by
    rw [show -2 / (n - 2) = 1 + -1 / (n - 2) * n by field_simp; ring, Real.rpow_add hcN,
      Real.rpow_one]
  rw [← this]; ring

theorem dstar1_pos {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) : 0 < dstar1 k L d₀ c n N α := by
  have hn0 : 0 < n := by linarith
  have hφ := stdPDF_pos (zq α)
  rw [dstar1, K1]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcN _)

/-- **One-sided crowding rate.** Uniformly over `α ∈ [α_min, ᾱ]`, every best response `d_N`
satisfies `d_N / δ*_N → 1`. -/
theorem oneSided_ratio {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε := by
  have hF := oneSided_powerFamily hαmin hαbar
  have hA : ∀ α ∈ Icc αmin αbar, α ≤ αbar := fun α h => h.2
  have hqpos : 0 < n / 2 - 1 := by linarith
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := exists_rpow_near_one (n / 2 - 1)⁻¹ hε
  set τ := min 1 (δ₀ / 3) with hτ
  have hτpos : 0 < τ := lt_min one_pos (by linarith)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτδ : 3 * τ ≤ δ₀ := by have := min_le_right 1 (δ₀ / 3); linarith
  set φm := stdPDF (zq αmin + 1)
  have hφm : 0 < φm := stdPDF_pos _
  filter_upwards [eventually_interior hF hA hk hL hd₀ hc hn hstake,
    uniform_crowding hF hA hk.le hL hc (by linarith : (0 : ℝ) < n) hstake
      (show 0 < τ * d₀ by positivity),
    uniform_snr_small hF hA hk.le hL hd₀.le hc (by linarith : (0 : ℝ) < n) hstake
      (show 0 < min 1 (τ * φm) from lt_min one_pos (by positivity)),
    eventually_ge_atTop 1] with N hint hcrowd hsmall hN1 α hα d hbr
  obtain ⟨hd, hdd⟩ := hint α hα d hbr
  refine ⟨hd, hdd, ?_⟩
  have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN1)
  have hn0 : 0 < n := by linarith
  have hfoc := oneSided_foc hc.le hd hdd hbr
  have hid := dstar1_identity (α := α) hk hL hd₀ hn hcN
  have hds := dstar1_pos (α := α) hk hL hd₀ hn hcN
  have ha : 0 < Real.sqrt (2 * c * N) := Real.sqrt_pos.mpr (by nlinarith)
  have hzI := zq_mem_Icc hαmin (by linarith) hα
  have hz0 : 0 < zq α := zq_pos (hαmin.trans_le hα.1) (by linarith [hα.2])
  have hs0 : 0 ≤ snr c n N d := snr_nonneg c n N d
  have hs1 : snr c n N d < 1 := (hsmall α hα d hbr).trans_le (min_le_left _ _)
  have hsφ : snr c n N d < τ * φm := (hsmall α hα d hbr).trans_le (min_le_right _ _)
  generalize snr c n N d = s at hfoc hs0 hs1 hsφ
  generalize zq α = z at hfoc hid hzI hz0
  generalize Real.sqrt (2 * c * N) = a at hfoc hid ha
  generalize dstar1 k L d₀ c n N α = ds at hid hds ⊢
  have hφs := stdPDF_pos (s - z)
  have hφz := stdPDF_pos z
  -- (d/δ*)^q = ((d₀ - d)/d₀) · (φ(z)/φ(s - z))
  have e1 : d ^ (n / 2 - 1) = 2 * k * (d₀ - d) / (L * stdPDF (s - z) * (a * (n / 2))) := by
    rw [eq_div_iff (by positivity), ← hfoc]; ring
  have e2 : ds ^ (n / 2 - 1) = 2 * k * d₀ / (L * stdPDF z * (a * (n / 2))) := by
    rw [eq_div_iff (by positivity), ← hid]
  have hR : (d / ds) ^ (n / 2 - 1) = ((d₀ - d) / d₀) * (stdPDF z / stdPDF (s - z)) := by
    rw [Real.div_rpow hd.le hds.le, e1, e2]
    field_simp
  -- the two factors are close to one
  have hu : |(d₀ - d) / d₀ - 1| < τ := by
    rw [show (d₀ - d) / d₀ - 1 = -(d / d₀) by field_simp; ring, abs_neg,
      abs_of_nonneg (by positivity), div_lt_iff₀ hd₀]
    linarith [hcrowd α hα d hbr]
  have hlow : φm ≤ stdPDF (s - z) := by
    apply stdPDF_le_of_abs_le
    rw [abs_of_pos (by linarith [hzI.2] : 0 < zq αmin + 1)]
    rw [abs_le]; constructor <;> linarith [hzI.2]
  have hv : |stdPDF z / stdPDF (s - z) - 1| < τ := by
    rw [show stdPDF z / stdPDF (s - z) - 1 = (stdPDF (-z) - stdPDF (s - z)) / stdPDF (s - z) by
      rw [stdPDF_neg]; field_simp, abs_div, abs_of_pos hφs, div_lt_iff₀ hφs]
    have hl := stdPDF_lipschitz (s - z) (-z)
    rw [show -z - (s - z) = -s by ring, abs_neg, abs_of_nonneg hs0] at hl
    nlinarith
  have hRb : |(d / ds) ^ (n / 2 - 1) - 1| < δ₀ := by
    rw [hR]; linarith [abs_mul_sub_one_lt hτ1 hu hv]
  have := hδ₀b _ hRb
  rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hqpos.ne', Real.rpow_one] at this

/-- **One-sided crowding asymptotics (Proposition `prop:endogenous_supervisor`(i)).**
Uniformly over `α ∈ [α_min, ᾱ]`, for all large `N` every best response is interior, and
`d_N = δ*_N (1 + o(1))` with `δ*_N = (4 k d₀/(n β L))^{2/(n-2)} (c N)^{-1/(n-2)}`,
`β = √2 φ(z_α)`; the information `J_N = c N d_N^n = K^n (c N)^{-2/(n-2)} (1 + o(1))`;
detection tends to `α` and the distortion cost to `k d₀²`. -/
theorem oneSided_crowding_asymptotics {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε := by
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := exists_rpow_near_one n hε
  filter_upwards [oneSided_ratio hαmin hαbar hk hL hd₀ hc hn hstake (lt_min hε hδ₁),
    uniform_premium_and_distortion (oneSided_powerFamily hαmin hαbar) (fun α h => h.2) hk.le hL
      hd₀.le hc (by linarith : (0 : ℝ) < n) hstake hε,
    eventually_ge_atTop 1] with N hrat hprem hN1 α hα d hbr
  obtain ⟨hd, hdd, hr⟩ := hrat α hα d hbr
  have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN1)
  refine ⟨hd, hdd, hr.trans_le (min_le_left _ _), ?_, hprem α hα d hbr⟩
  have hds := dstar1_pos (α := α) hk hL hd₀ hn hcN
  rw [Jstar1_eq hk hL hd₀ hn hcN, info,
    show c * N * d ^ n / (c * N * dstar1 k L d₀ c n N α ^ n) =
      (d / dstar1 k L d₀ c n N α) ^ n by
      rw [Real.div_rpow hd.le hds.le]; field_simp]
  exact hδ₁b _ (hr.trans_le (min_le_right _ _))

/-! ## Two-sided crowding rate -/

/-- `c₂ = 2 z_{α/2} φ(z_{α/2})`. -/
noncomputable def c2 (α : ℝ) : ℝ := 2 * zq (α / 2) * stdPDF (zq (α / 2))

/-- `K₂ = (2 k d₀ / (n L c₂))^{1/(n-1)}`. -/
noncomputable def K2 (k L d₀ n α : ℝ) : ℝ := (2 * k * d₀ / (n * L * c2 α)) ^ (1 / (n - 1))

/-- The two-sided first-order spacing `[2 k d₀ / (n L c₂ c N)]^{1/(n-1)} = K₂ (c N)^{-1/(n-1)}`. -/
noncomputable def dstar2 (k L d₀ c n : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  K2 k L d₀ n α * (c * N) ^ (-1 / (n - 1))

/-- The two-sided information scale `K₂^n (c N)^{-1/(n-1)}`. -/
noncomputable def Jstar2 (k L d₀ c n : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  K2 k L d₀ n α ^ n * (c * N) ^ (-1 / (n - 1))

theorem dstar2_eq {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) (hc2 : 0 < c2 α) :
    dstar2 k L d₀ c n N α = (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) := by
  have : 0 < n := by linarith
  rw [dstar2, K2]
  generalize c * N = X at hcN ⊢
  rw [show 2 * k * d₀ / (n * L * c2 α * X) = 2 * k * d₀ / (n * L * c2 α) * X⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hcN.le), Real.inv_rpow hcN.le,
    ← Real.rpow_neg hcN.le, neg_div]

theorem dstar2_pos {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) (hc2 : 0 < c2 α) : 0 < dstar2 k L d₀ c n N α := by
  have : 0 < n := by linarith
  rw [dstar2, K2]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcN _)

theorem dstar2_identity {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) (hc2 : 0 < c2 α) :
    dstar2 k L d₀ c n N α ^ (n - 1) * (n * L * c2 α * (c * N)) = 2 * k * d₀ := by
  have : 0 < n := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  rw [dstar2_eq hk hL hd₀ hn hcN hc2]
  generalize c * N = X at hcN ⊢
  rw [← Real.rpow_mul (by positivity), show 1 / (n - 1) * (n - 1) = 1 by field_simp,
    Real.rpow_one]
  field_simp

theorem Jstar2_eq {k L d₀ c n α : ℝ} {N : ℕ} (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hn : 2 < n) (hcN : 0 < c * N) (hc2 : 0 < c2 α) :
    Jstar2 k L d₀ c n N α = c * N * dstar2 k L d₀ c n N α ^ n := by
  have : 0 < n := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hK : 0 ≤ K2 k L d₀ n α := Real.rpow_nonneg (by positivity) _
  rw [Jstar2, dstar2]
  generalize c * N = X at hcN ⊢
  rw [Real.mul_rpow hK (Real.rpow_nonneg hcN.le _), ← Real.rpow_mul hcN.le]
  have : X * X ^ (-1 / (n - 1) * n) = X ^ (-1 / (n - 1)) := by
    rw [show -1 / (n - 1) = 1 + -1 / (n - 1) * n by field_simp; ring, Real.rpow_add hcN,
      Real.rpow_one]
    congr 2
    field_simp
    ring
  rw [← this]; ring

/-- **Two-sided crowding rate.** Uniformly over `α ∈ [α_min, ᾱ]`, every best response against
the two-sided test satisfies `d_N / [2 k d₀/(n L c₂ c N)]^{1/(n-1)} → 1`. -/
theorem twoSided_ratio {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar2 k L d₀ c n N α - 1| < ε := by
  have hF := twoSided_powerFamily hαmin hαα hαbar
  have hA : ∀ α ∈ Icc αmin αbar, α ≤ αbar := fun α h => h.2
  have hn1 : 0 < n - 1 := by linarith
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := exists_rpow_near_one (n - 1)⁻¹ hε
  set τ := min 1 (δ₀ / 3) with hτ
  have hτpos : 0 < τ := lt_min one_pos (by linarith)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτδ : 3 * τ ≤ δ₀ := by have := min_le_right 1 (δ₀ / 3); linarith
  have hzlo : 0 < zq (αbar / 2) := zq_pos (by linarith) (by linarith)
  set cm := 2 * zq (αbar / 2) * stdPDF (zq (αmin / 2))
  have hcm : 0 < cm := by have := stdPDF_pos (zq (αmin / 2)); positivity
  filter_upwards [eventually_interior hF hA hk hL hd₀ hc hn hstake,
    uniform_crowding hF hA hk.le hL hc (by linarith : (0 : ℝ) < n) hstake
      (show 0 < τ * d₀ by positivity),
    uniform_snr_small hF hA hk.le hL hd₀.le hc (by linarith : (0 : ℝ) < n) hstake
      (show 0 < min (cm / 4) (τ * cm / 4) from lt_min (by positivity) (by positivity)),
    eventually_ge_atTop 1] with N hint hcrowd hsmall hN1 α hα d hbr
  obtain ⟨hd, hdd⟩ := hint α hα d hbr
  refine ⟨hd, hdd, ?_⟩
  have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN1)
  have hn0 : 0 < n := by linarith
  have hzI := zq_mem_Icc (αmin := αmin / 2) (αbar := αbar / 2) (α := α / 2)
    (by linarith) (by linarith) ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hz0 : 0 < zq (α / 2) := hzlo.trans_le hzI.1
  have hc2 : cm ≤ c2 α := by
    simp only [cm, c2]
    have h1 : stdPDF (zq (αmin / 2)) ≤ stdPDF (zq (α / 2)) := stdPDF_le_of_abs_le (by
      rw [abs_of_pos hz0, abs_of_pos (hz0.trans_le hzI.2)]; exact hzI.2)
    have h2 : zq (αbar / 2) ≤ zq (α / 2) := hzI.1
    have := stdPDF_pos (zq (αmin / 2))
    nlinarith
  have hc2pos : 0 < c2 α := hcm.trans_le hc2
  have ha : 0 < Real.sqrt (2 * c * N) := Real.sqrt_pos.mpr (by nlinarith)
  have ha2 : Real.sqrt (2 * c * N) ^ 2 = 2 * (c * N) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hsd : snr c n N d = Real.sqrt (2 * c * N) * d ^ (n / 2) := snr_eq N hc.le hd.le
  have hfoc := twoSided_foc hc.le hd hdd hbr
  have hid := dstar2_identity (α := α) hk hL hd₀ hn hcN hc2pos
  have hds := dstar2_pos (α := α) hk hL hd₀ hn hcN hc2pos
  have hs1 : snr c n N d < cm / 4 := (hsmall α hα d hbr).trans_le (min_le_left _ _)
  have hsτ : snr c n N d < τ * cm / 4 := (hsmall α hα d hbr).trans_le (min_le_right _ _)
  have hexp := twoSided_deriv_expansion (zq (α / 2)) (snr_nonneg c n N d)
  have hc2def : 2 * zq (α / 2) * stdPDF (zq (α / 2)) = c2 α := rfl
  rw [hc2def] at hexp
  have hpowadd : d ^ (n / 2) * d ^ (n / 2 - 1) = d ^ (n - 1) := by
    rw [← Real.rpow_add hd]; congr 1; ring
  generalize snr c n N d = s at hsd hfoc hs1 hsτ hexp
  generalize zq (α / 2) = z at hfoc hexp
  generalize Real.sqrt (2 * c * N) = a at ha ha2 hsd hfoc
  generalize c * (N : ℝ) = X at hcN ha2 hid
  generalize c2 α = C2 at hc2 hc2pos hexp hid
  generalize dstar2 k L d₀ c n N α = ds at hid hds ⊢
  have hs : 0 < s := by rw [hsd]; positivity
  have hDlow : C2 * s / 2 ≤ stdPDF (s - z) - stdPDF (s + z) := by
    have h1 := (abs_le.mp hexp).1
    have h2 := mul_le_mul_of_nonneg_left (show 2 * s ≤ C2 / 2 by linarith) hs.le
    linarith
  generalize stdPDF (s - z) - stdPDF (s + z) = D at hDlow hexp hfoc
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDlow
  -- the first-order condition in the form d^{n-1} · (n L (D/s) X) = 2 k (d₀ - d)
  have hdfoc : d ^ (n - 1) * (n * L * (D / s) * X) = 2 * k * (d₀ - d) := by
    rw [← hfoc, ← hpowadd, hsd]
    field_simp
    rw [← ha2]
  have e1 : d ^ (n - 1) = 2 * k * (d₀ - d) / (n * L * (D / s) * X) := by
    rw [eq_div_iff (by positivity)]; exact hdfoc
  have e2 : ds ^ (n - 1) = 2 * k * d₀ / (n * L * C2 * X) := by
    rw [eq_div_iff (by positivity)]; exact hid
  have hR : (d / ds) ^ (n - 1) = ((d₀ - d) / d₀) * (C2 * s / D) := by
    rw [Real.div_rpow hd.le hds.le, e1, e2]
    field_simp
  have hu : |(d₀ - d) / d₀ - 1| < τ := by
    rw [show (d₀ - d) / d₀ - 1 = -(d / d₀) by field_simp; ring, abs_neg,
      abs_of_nonneg (by positivity), div_lt_iff₀ hd₀]
    linarith [hcrowd α hα d hbr]
  have hv : |C2 * s / D - 1| < τ := by
    rw [show C2 * s / D - 1 = -(D - C2 * s) / D by field_simp; ring, abs_div,
      abs_neg, abs_of_pos hDpos, div_lt_iff₀ hDpos]
    have h4 : 4 * s < τ * C2 := by
      have := mul_le_mul_of_nonneg_left hc2 hτpos.le
      linarith
    have h5 := mul_lt_mul_of_pos_left h4 hs
    have h6 := mul_le_mul_of_nonneg_left hDlow hτpos.le
    have h7 := (abs_le.mp hexp)
    rw [abs_lt]
    constructor <;> linarith
  have hRb : |(d / ds) ^ (n - 1) - 1| < δ₀ := by
    rw [hR]; linarith [abs_mul_sub_one_lt hτ1 hu hv]
  have := hδ₀b _ hRb
  rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn1.ne', Real.rpow_one] at this

/-- **Two-sided crowding asymptotics.** Uniformly over `α ∈ [α_min, ᾱ]`:
`d_N = [2 k d₀/(n L c₂ c N)]^{1/(n-1)} (1 + o(1))` and
`J_N = K₂^n (c N)^{-1/(n-1)} (1 + o(1))`, with detection tending to `α`. -/
theorem twoSided_crowding_asymptotics {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε := by
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := exists_rpow_near_one n hε
  have hzlo : 0 < zq (αbar / 2) := zq_pos (by linarith) (by linarith)
  filter_upwards [twoSided_ratio hαmin hαα hαbar hk hL hd₀ hc hn hstake (lt_min hε hδ₁),
    uniform_premium_and_distortion (twoSided_powerFamily hαmin hαα hαbar) (fun α h => h.2)
      hk.le hL hd₀.le hc (by linarith : (0 : ℝ) < n) hstake hε,
    eventually_ge_atTop 1] with N hrat hprem hN1 α hα d hbr
  obtain ⟨hd, hdd, hr⟩ := hrat α hα d hbr
  have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN1)
  have hzI := zq_mem_Icc (αmin := αmin / 2) (αbar := αbar / 2) (α := α / 2)
    (by linarith) (by linarith) ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hc2pos : 0 < c2 α := by
    have := stdPDF_pos (zq (α / 2))
    have := hzlo.trans_le hzI.1
    simp only [c2]; positivity
  rw [← dstar2_eq hk hL hd₀ hn hcN hc2pos]
  refine ⟨hd, hdd, hr.trans_le (min_le_left _ _), ?_, hprem α hα d hbr⟩
  have hds := dstar2_pos (α := α) hk hL hd₀ hn hcN hc2pos
  rw [Jstar2_eq hk hL hd₀ hn hcN hc2pos, info,
    show c * N * d ^ n / (c * N * dstar2 k L d₀ c n N α ^ n) =
      (d / dstar2 k L d₀ c n N α) ^ n by
      rw [Real.div_rpow hd.le hds.le]; field_simp]
  exact hδ₁b _ (hr.trans_le (min_le_right _ _))

/-! ## Low stakes, and the monitoring game in the Gaussian experiment -/

/-- **Low-stakes separation (one-sided).** At a fixed `α` with `L (1 - α) < k d₀²`, best
responses converge to `d₀` and detection to one. -/
theorem oneSided_lowStakes {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d →
      1 - η < P1 α (snr c n N d)) :=
  lowStakes_separation (oneSided_powerFamily (αmin := α) (αbar := α) hα0 hα1)
    ⟨le_rfl, le_rfl⟩ hk hL hd₀ hc hn hlow

/-- **Stackelberg collapse in the Gaussian experiment (Proposition
`prop:endogenous_supervisor`(ii), first part).** Under high stakes `L (1 - ᾱ) > k d₀²`, for all
large `N`, a monitoring size in `{0} ∪ [α_min, ᾱ]` is an optimal commitment, for every selection
of the group's best responses, if and only if it is zero. -/
theorem gaussian_commitment_selects_zero {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}
    (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V)
    (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ sel : ℝ → ℝ,
      (∀ α ∈ insert 0 (Icc αmin αbar), IsTraderBR P1 k L d₀ c n N α (sel α)) →
      ∀ α ∈ insert 0 (Icc αmin αbar),
        (IsMaxOn (fun a => supPay P1 V C c n N a (sel a)) (insert 0 (Icc αmin αbar)) α ↔
          α = 0) :=
  commitment_selects_zero (oneSided_powerFamily hαmin hαbar) hαmin hk.le hL hd₀.le hc
    (by linarith) hstake hV hcmin hC hC0

/-- **No pure-strategy equilibrium in the Gaussian experiment (Proposition
`prop:endogenous_supervisor`(ii), second part).** Under high stakes and
`V_det (1 - α_min) > C(α_min)`, for all large `N` the simultaneous-move game has no pure-strategy
Nash equilibrium. -/
theorem gaussian_no_pure_equilibrium {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}
    (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    (hV : 0 ≤ V) (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
      (∀ α' ∈ insert 0 (Icc αmin αbar), supPay P1 V C c n N α' d ≤ supPay P1 V C c n N α d) ∧
      (∀ d' ∈ Icc 0 d₀, traderLoss P1 k L d₀ c n N α d ≤ traderLoss P1 k L d₀ c n N α d') :=
  no_pure_equilibrium (oneSided_powerFamily hαmin hαbar) hαmin hαα hk hL hd₀ hc (by linarith)
    hstake hV hcmin hC hC0 hworth

/-- The same two conclusions against the two-sided test. -/
theorem twoSided_no_pure_equilibrium {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}
    (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    (hV : 0 ≤ V) (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
      (∀ α' ∈ insert 0 (Icc αmin αbar), supPay P2 V C c n N α' d ≤ supPay P2 V C c n N α d) ∧
      (∀ d' ∈ Icc 0 d₀, traderLoss P2 k L d₀ c n N α d ≤ traderLoss P2 k L d₀ c n N α d') :=
  no_pure_equilibrium (twoSided_powerFamily hαmin hαα hαbar) hαmin hαα hk hL hd₀ hc
    (by linarith) hstake hV hcmin hC hC0 hworth

/-- Best responses exist (so the statements above are not vacuous). -/
theorem oneSided_exists_bestResponse {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαbar : αbar < 1 / 2) (hd₀ : 0 ≤ d₀) (hn : 0 ≤ n) {α : ℝ} (hα : α ∈ Icc αmin αbar)
    (N : ℕ) : ∃ d, IsBestResponse (P1 α) k L d₀ c n N d :=
  exists_bestResponse (oneSided_powerFamily hαmin hαbar) hα hd₀ hn N

theorem twoSided_exists_bestResponse {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hd₀ : 0 ≤ d₀) (hn : 0 ≤ n) {α : ℝ}
    (hα : α ∈ Icc αmin αbar) (N : ℕ) : ∃ d, IsBestResponse (P2 α) k L d₀ c n N d :=
  exists_bestResponse (twoSided_powerFamily hαmin hαα hαbar) hα hd₀ hn N

end Paper1Revision42
