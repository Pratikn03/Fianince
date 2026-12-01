import PublicationRevision37a

/-!
# Paper 1, Revision 37: the deterministic Stage 2 of the estimator in Main Theorem 7.4(iii)

Revision 37a proves Lemma B from a slit-disk certificate. This file uses it for the deterministic part
of Stage 2 of the adaptive estimator in the proof of Main Theorem 7.4(iii) (Supplement S18).

* `stieltjes_estimate_from_taps`: the Lemma B coefficients `c(z)` depend only on `(z, W, δ)`. For
  every finite population with mass at most `W` and memories in `[0, b]`, and every tap estimate within
  `δ` in `ℓ²` of the first `N` true taps `k_t = Σ_i w_i r_i^t`, the plug-in `Σ_t c_t(z) k̂_t` estimates
  the Stieltjes transform `G(z) = Σ_i w_i/(z - r_i)` within `K W^(1-h(z)) δ^(h(z)) log²(W/δ)`.
* `stieltjes_estimate_window`: the same bound with the exponent replaced by a floor `h₀ ≤ h(z)` on a
  window. This is the uniform residual error that the root step uses.
* `stage_two_root_error`: given that uniform error, the largest root of the estimated cut residual
  (`selectPrincipalRoot`, as in the existing estimators) exists and lies within `2e/m` of the true
  post-cut root.

The probabilistic part of 7.4(iii) is not proved here. That part is the tap-error event at
`δ_T ≍ (log T)^3 (log(log T/β)/T)^(1/2)` from the price record, the pilot window, the passage from
the floor `h₀` to `h(D_θ)`, and the final budget map. See the correspondence note.
-/

open Set
open scoped BigOperators

namespace Paper1Revision37

open Paper1Revision35

variable {b : ℝ}

/-- Cauchy–Schwarz for finite real sums, in square-root form. -/
theorem abs_sum_mul_le_sqrt {N : ℕ} (c d : Fin N → ℝ) :
    |∑ j, c j * d j| ≤ Real.sqrt (∑ j, c j^2) * Real.sqrt (∑ j, d j^2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **Stage 2 Stieltjes estimate.** The Lemma B coefficients at `(z, W, δ)` turn any tap estimate
within `δ` of the true taps into an estimate of the Stieltjes transform at the harmonic-measure rate,
uniformly over finite populations with mass at most `W` and memories in `[0, b]`. -/
theorem stieltjes_estimate_from_taps (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ W δ : ℝ, 0 < δ → δ ≤ W/2 →
      ∃ (N : ℕ) (c : Fin N → ℝ), ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ W →
        ∀ khat : ℕ → ℝ,
          Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2) ≤ δ →
          |∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z| ≤
            K * W^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (W/δ))^2 := by
  obtain ⟨K, hK, hB⟩ := lemmaB_upper_modulus C hb0 hb1 hzlo hzhi
  refine ⟨K, hK, ?_⟩
  intro z hz W δ hδ hδW
  obtain ⟨N, c, ε, herr, hbd⟩ := hB z hz W δ hδ hδW
  refine ⟨N, fun j => c j, ?_⟩
  intro ι s w r hw hr hW khat hk
  have hε0 : 0 ≤ ε := by
    have := herr 0 ⟨le_rfl, hb0⟩
    exact (abs_nonneg _).trans this
  have hsplit : ∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z =
      ∑ j : Fin N, c j * (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ)) +
        ∑ i ∈ s, w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i)) := by
    simp only [Paper1Revision33.finiteStieltjes, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := s)]
    have : ∀ i ∈ s, w i * (1/(z - r i)) = w i/(z - r i) := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    have h2 : ∀ x ∈ s, ∑ y : Fin N, w x * (c y * r x ^ (y:ℕ)) = ∑ y : Fin N, c y * (w x * r x ^ (y:ℕ)) :=
      fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl h2]
    ring
  have hcnorm : Real.sqrt (∑ j : Fin N, c j^2) = ‖c‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have h1 : |∑ j : Fin N, c j * (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))| ≤ ‖c‖ * δ := by
    refine (abs_sum_mul_le_sqrt _ _).trans ?_
    rw [hcnorm]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  have h2 : |∑ i ∈ s, w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i))| ≤ W * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i))|
        ≤ ∑ i ∈ s, w i * ε := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hw i hi), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (herr (r i) (hr i hi)) (hw i hi)
      _ = (∑ i ∈ s, w i) * ε := by rw [Finset.sum_mul]
      _ ≤ W * ε := mul_le_mul_of_nonneg_right hW hε0
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith [hbd]

/-- On a window where the exponent has a floor `h₀ ≤ h(z)`, the Stage 2 bound holds uniformly with
exponent `h₀`. -/
theorem harmonic_power_floor (W δ h h₀ : ℝ) (hδ : 0 < δ) (hδW : δ ≤ W) (hh : h₀ ≤ h) :
    W^(1-h) * δ^h ≤ W^(1-h₀) * δ^h₀ := by
  have hW : 0 < W := hδ.trans_le hδW
  have hr := div_pos hδ hW
  have hr1 : δ/W ≤ 1 := (div_le_one hW).2 hδW
  have heq (g : ℝ) : W^(1-g) * δ^g = W * (δ/W)^g := by
    rw [Real.div_rpow hδ.le hW.le, Real.rpow_sub hW, Real.rpow_one]; field_simp
  rw [heq, heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hh) hW.le

theorem stieltjes_estimate_window (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi h₀ : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1)
    (hfloor : ∀ z ∈ Icc zlo zhi, h₀ ≤ hSlit b z) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ W δ : ℝ, 0 < δ → δ ≤ W/2 →
      ∃ (N : ℕ) (c : Fin N → ℝ), ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ W →
        ∀ khat : ℕ → ℝ,
          Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2) ≤ δ →
          |∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z| ≤
            K * W^(1 - h₀) * δ^h₀ * (Real.log (W/δ))^2 := by
  obtain ⟨K, hK, hB⟩ := stieltjes_estimate_from_taps C hb0 hb1 hzlo hzhi
  refine ⟨K, hK, fun z hz W δ hδ hδW => ?_⟩
  obtain ⟨N, c, hc⟩ := hB z hz W δ hδ hδW
  refine ⟨N, c, fun s w r hw hr hW khat hk => (hc s w r hw hr hW khat hk).trans ?_⟩
  have hp := harmonic_power_floor W δ (hSlit b z) h₀ hδ (by linarith) (hfloor z hz)
  have hl : 0 ≤ (Real.log (W/δ))^2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hp hK.le
  calc K * W^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (W/δ))^2
      = (K * (W^(1 - hSlit b z) * δ^(hSlit b z))) * (Real.log (W/δ))^2 := by ring
    _ ≤ (K * (W^(1 - h₀) * δ^h₀)) * (Real.log (W/δ))^2 := mul_le_mul_of_nonneg_right this hl
    _ = _ := by ring

/-- **Stage 2 root step.** If the estimated Stieltjes transform `Ŝ` is within `E` of the true one on
the search window, the estimated cut residual `z - 1 + θ·impact(z)·Ŝ(z)` is continuous, and the true
residual has slope at least `m`, then the largest estimated root exists and lies within `2e/m` of the
true root, where `e` bounds `|θ·impact|·E`. -/
theorem stage_two_root_error (S Shat impact : ℝ → ℝ) (θ searchLo lo hi D m E e : ℝ)
    (hsearch : searchLo ≤ lo) (hm : 0 < m) (he : 0 ≤ e)
    (hleft : lo ≤ D - 2*e/m) (hright : D + 2*e/m ≤ hi)
    (hroot : D - 1 + θ*impact D*S D = 0)
    (hcont : ContinuousOn (fun z => z - 1 + θ*impact z*Shat z) (Icc lo hi))
    (hS : ∀ z ∈ Icc lo hi, |Shat z - S z| ≤ E)
    (hscale : ∀ z ∈ Icc lo hi, |θ*impact z| * E ≤ e)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y →
      m*(y-x) ≤ (y - 1 + θ*impact y*S y) - (x - 1 + θ*impact x*S x)) :
    ∃ root, Paper1Revision29.selectPrincipalRoot (fun z => z - 1 + θ*impact z*Shat z) searchLo hi =
        some root ∧ |root - D| ≤ 2*e/m := by
  have hfit : ∀ x ∈ Icc lo hi, |(x - 1 + θ*impact x*Shat x) - (x - 1 + θ*impact x*S x)| ≤ e := by
    intro x hx
    rw [show (x - 1 + θ*impact x*Shat x) - (x - 1 + θ*impact x*S x) =
      (θ*impact x)*(Shat x - S x) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hS x hx) (abs_nonneg _)).trans (hscale x hx)
  obtain ⟨root, hsel, _, herr⟩ := Paper1Revision29.principal_root_rule_certified
    (fun z => z - 1 + θ*impact z*S z) (fun z => z - 1 + θ*impact z*Shat z) searchLo lo hi D m e
    hsearch hm he hleft hright hroot hcont hfit hslope
  exact ⟨root, hsel, herr⟩

end Paper1Revision37
