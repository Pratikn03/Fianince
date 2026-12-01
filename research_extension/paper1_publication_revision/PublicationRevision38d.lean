import PublicationRevision38c

/-!
# Paper 1, Revision 38d: class properties of the alternatives of 7.4(ii)

Signed Stieltjes bounds, the alternative populations relative to the reference, the unit-point
transform bound, and the model class `InCutClass` used in the statement of 7.4(ii).
-/

open Set Filter Topology
open Paper1Revision32 Paper1Revision33

namespace Paper1Revision38

/-- Signed finite Stieltjes transform bounds on the dealer branch. -/
theorem signed_stieltjes_bounds {κ : Type*} (s : Finset κ) (d rr : κ → ℝ) (b μ τ : ℝ)
    (hμ : 0 < μ) (hrr : ∀ k ∈ s, rr k ≤ b) (hτ : (∑ k ∈ s, |d k|) ≤ τ) :
    (∀ x, b + μ ≤ x → |∑ k ∈ s, d k / (x - rr k)| ≤ τ / μ) ∧
    (∀ x y, b + μ ≤ x → b + μ ≤ y →
      |(∑ k ∈ s, d k / (x - rr k)) - ∑ k ∈ s, d k / (y - rr k)| ≤ τ / μ ^ 2 * |x - y|) ∧
    (∀ x, b < x → DifferentiableAt ℝ (fun u => ∑ k ∈ s, d k / (u - rr k)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [div_eq_mul_inv τ]
    calc (∑ k ∈ s, |d k / (x - rr k)|) ≤ ∑ k ∈ s, |d k| * μ⁻¹ := by
          apply Finset.sum_le_sum; intro k hk
          have h1 : μ ≤ x - rr k := by linarith [hrr k hk]
          rw [abs_div, abs_of_pos (hμ.trans_le h1), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hμ h1) (abs_nonneg _)
      _ = (∑ k ∈ s, |d k|) * μ⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ τ * μ⁻¹ := mul_le_mul_of_nonneg_right hτ (by positivity)
  · intro x y hx hy
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ k ∈ s, |d k / (x - rr k) - d k / (y - rr k)|)
        ≤ ∑ k ∈ s, |d k| * (|x - y| / μ ^ 2) := by
          apply Finset.sum_le_sum; intro k hk
          have h1 : μ ≤ x - rr k := by linarith [hrr k hk]
          have h2 : μ ≤ y - rr k := by linarith [hrr k hk]
          have hx0 := hμ.trans_le h1
          have hy0 := hμ.trans_le h2
          rw [show d k / (x - rr k) - d k / (y - rr k) = d k * (y - x) / ((x - rr k) * (y - rr k))
            by field_simp; ring, abs_div, abs_mul, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm y x,
            mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          rw [pow_two]; exact mul_le_mul h1 h2 hμ.le hx0.le
      _ = (∑ k ∈ s, |d k|) * (|x - y| / μ ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ τ * (|x - y| / μ ^ 2) := mul_le_mul_of_nonneg_right hτ (by positivity)
      _ = τ / μ ^ 2 * |x - y| := by ring
  · intro x hx
    have hk : ∀ k ∈ s, DifferentiableAt ℝ (fun u => d k / (u - rr k)) x := by
      intro k hk
      exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (by have := hrr k hk; intro h; have h2 : x - rr k = 0 := h; linarith)
    exact DifferentiableAt.fun_sum hk


section Alternative

variable {ι κ : Type*}

/-- Stieltjes identities of an alternative population written relative to the reference. -/
theorem alternative_stieltjes (s0 : Finset ι) (w0 r0 : ι → ℝ) (s : Finset κ)
    (m rr ref : κ → ℝ) (a b μ D : ℝ) (hμ : 0 < μ) (hbD : b + μ ≤ D) (hDa : 0 < D - a)
    (hr0 : ∀ i ∈ s0, r0 i ∈ Icc 0 b) (hrr : ∀ k ∈ s, rr k ∈ Icc 0 b)
    (href : ∀ g : ℝ → ℝ, (∑ k ∈ s, ref k * g (rr k)) =
      ∑ i ∈ s0, effectiveMass w0 r0 D a i * g (r0 i))
    (hmass : (∑ k ∈ s, m k) = ∑ i ∈ s0, effectiveMass w0 r0 D a i) (x : ℝ) (hx : b + μ ≤ x) :
    finiteStieltjes s (popWeight m rr D a) rr x =
      finiteStieltjes s0 w0 r0 x + (D - x) * (∑ k ∈ s, (m k - ref k) / (x - rr k)) / (D - a) := by
  have hxr : ∀ k ∈ s, x - rr k ≠ 0 := fun k hk => by linarith [(hrr k hk).2]
  have hxr0 : ∀ i ∈ s0, x - r0 i ≠ 0 := fun i hi => by linarith [(hr0 i hi).2]
  have hDr0 : ∀ i ∈ s0, D - r0 i ≠ 0 := fun i hi => by linarith [(hr0 i hi).2]
  have h0 : finiteStieltjes s0 w0 r0 x =
      finiteStieltjes s0 (popWeight (effectiveMass w0 r0 D a) r0 D a) r0 x := by
    unfold finiteStieltjes
    apply Finset.sum_congr rfl; intro i hi
    rw [popWeight_effectiveMass w0 r0 D a i hDa.ne' (hDr0 i hi)]
  rw [h0, stieltjes_popWeight s m rr D a x hDa.ne' hxr,
    stieltjes_popWeight s0 _ r0 D a x hDa.ne' hxr0, hmass]
  have hG : finiteStieltjes s m rr x = finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 x +
      ∑ k ∈ s, (m k - ref k) / (x - rr k) := by
    have := href (fun r => 1 / (x - r))
    simp only [mul_one_div] at this
    unfold finiteStieltjes
    rw [← this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hG]; ring

/-- Per-alternative class properties: nonnegative primitive weights, the pre-cut root with a
halved linear margin, the halved post-cut slope, mass control and the effective budget. -/
theorem alternative_class (s0 : Finset ι) (w0 r0 : ι → ℝ) (s : Finset κ)
    (m rr ref : κ → ℝ) (a t c θ b μ f D z0 δ1 ν κp τ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hμ : 0 < μ) (hf : a + t < f)
    (hfμ : b + μ ≤ f) (hD : D ∈ Icc f 1) (hzf : f ≤ z0 - δ1) (hν : 0 < ν) (hτ0 : 0 ≤ τ)
    (hr0 : ∀ i ∈ s0, r0 i ∈ Icc 0 b) (hrr : ∀ k ∈ s, rr k ∈ Icc 0 b) (hm : ∀ k ∈ s, 0 ≤ m k)
    (href : ∀ g : ℝ → ℝ, (∑ k ∈ s, ref k * g (rr k)) =
      ∑ i ∈ s0, effectiveMass w0 r0 D a i * g (r0 i))
    (hmass : (∑ k ∈ s, m k) = ∑ i ∈ s0, effectiveMass w0 r0 D a i)
    (hτ : (∑ k ∈ s, |m k - ref k|) ≤ τ)
    (hpre0 : D - 1 + dealerImpact a t c D * finiteStieltjes s0 w0 r0 D = 0)
    (hpre : ∀ x ∈ Icc D 1, κp * (x - D) ≤ x - 1 + dealerImpact a t c x * finiteStieltjes s0 w0 r0 x)
    (hslope : ∀ x ∈ Ioo (z0 - δ1) 1,
      ν ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes s0 w0 r0 u) x)
    (hsmallpre : (c / t) * (τ / μ) / (D - a) ≤ κp / 2)
    (hsmallpost : θ * (((c / t + c * (1 + 2 / Real.sqrt ((f - a) ^ 2 - t ^ 2)) / t ^ 2) * (τ / μ)
        + (c / t) * (τ / μ + τ / μ ^ 2)) / (D - a)) ≤ ν / 2) :
    let w := popWeight m rr D a
    let S := finiteStieltjes s w rr
    let Δ := fun x => ∑ k ∈ s, (m k - ref k) / (x - rr k)
    (∀ x, f ≤ x → S x = finiteStieltjes s0 w0 r0 x + (D - x) * Δ x / (D - a)) ∧
    (∀ x, f ≤ x → |Δ x| ≤ τ / μ) ∧
    (∀ k ∈ s, 0 ≤ w k) ∧
    D - 1 + dealerImpact a t c D * S D = 0 ∧
    (∀ x ∈ Icc D 1, κp / 2 * (x - D) ≤ x - 1 + dealerImpact a t c x * S x) ∧
    (∀ x ∈ Ioo (z0 - δ1) 1, ν / 2 ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * S u) x) ∧
    |(∑ k ∈ s, w k) - ∑ i ∈ s0, w0 i| ≤ τ / (D - a) ∧
    finiteStieltjes s (effectiveMass w rr D a) rr 1 =
      finiteStieltjes s0 (effectiveMass w0 r0 D a) r0 1 + Δ 1 := by
  intro w S Δ
  have hDa : 0 < D - a := by linarith [hD.1, ht]
  have hbD : b + μ ≤ D := hfμ.trans hD.1
  have hrb : ∀ k ∈ s, rr k ≤ b := fun k hk => (hrr k hk).2
  obtain ⟨hΔb, hΔL, hΔd⟩ := signed_stieltjes_bounds s (fun k => m k - ref k) rr b μ τ hμ hrb hτ
  have hrel : ∀ x, f ≤ x → S x = finiteStieltjes s0 w0 r0 x + (D - x) * Δ x / (D - a) :=
    fun x hx => alternative_stieltjes s0 w0 r0 s m rr ref a b μ D hμ hbD hDa hr0 hrr href hmass x
      (hfμ.trans hx)
  have hmarg := perturbed_residual_margins a t c θ f D z0 δ1 ν κp (τ / μ) (τ / μ ^ 2)
    (finiteStieltjes s0 w0 r0) S Δ ha ht hc hθ hf hν hD hDa hzf (by positivity) (by positivity)
    hrel (fun x hx => hΔb x (hfμ.trans hx.1))
    (fun x hx y hy => hΔL x y (hfμ.trans hx.1) (hfμ.trans hy.1))
    (fun x hx => hΔd x (by linarith [hx.1, hμ]))
    hpre hslope hsmallpre hsmallpost
  refine ⟨hrel, fun x hx => hΔb x (hfμ.trans hx), ?_, ?_, hmarg.2.1, hmarg.2.2, ?_, ?_⟩
  · intro k hk
    exact div_nonneg (mul_nonneg (hm k hk) (by linarith [(hrr k hk).2])) hDa.le
  · rw [hmarg.1, hpre0]
  · have hw0 : (∑ i ∈ s0, w0 i) = ∑ i ∈ s0, effectiveMass w0 r0 D a i * ((D - r0 i) / (D - a)) := by
      apply Finset.sum_congr rfl; intro i hi
      unfold effectiveMass
      have : D - r0 i ≠ 0 := by linarith [(hr0 i hi).2]
      field_simp
    rw [hw0, ← href (fun r => (D - r) / (D - a))]
    have hdiff : (∑ k ∈ s, w k) - ∑ k ∈ s, ref k * ((D - rr k) / (D - a)) =
        ∑ k ∈ s, (m k - ref k) * ((D - rr k) / (D - a)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      simp only [w, popWeight]; ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ k ∈ s, |(m k - ref k) * ((D - rr k) / (D - a))|)
        ≤ ∑ k ∈ s, |m k - ref k| * (1 / (D - a)) := by
          apply Finset.sum_le_sum; intro k hk
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div, abs_of_pos hDa]
          apply div_le_div_of_nonneg_right _ hDa.le
          rw [abs_le]; constructor <;> linarith [(hrr k hk).1, (hrr k hk).2, hD.2, hbD]
      _ = (∑ k ∈ s, |m k - ref k|) * (1 / (D - a)) := (Finset.sum_mul _ _ _).symm
      _ ≤ τ * (1 / (D - a)) := mul_le_mul_of_nonneg_right hτ (by positivity)
      _ = τ / (D - a) := by ring
  · have h1 : finiteStieltjes s (effectiveMass w rr D a) rr 1 = finiteStieltjes s m rr 1 := by
      unfold finiteStieltjes
      apply Finset.sum_congr rfl; intro k hk
      rw [effectiveMass_popWeight m rr D a k hDa.ne' (by linarith [(hrr k hk).2])]
    rw [h1]
    have := href (fun r => 1 / (1 - r))
    simp only [mul_one_div] at this
    unfold finiteStieltjes
    simp only [Δ]
    rw [← this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring

end Alternative


theorem finiteStieltjes_continuousOn {κ : Type*} (s : Finset κ) (w r : κ → ℝ) (b : ℝ)
    (hr : ∀ k ∈ s, r k ≤ b) : ContinuousOn (finiteStieltjes s w r) (Ioi b) := by
  intro x hx
  have h := (signed_stieltjes_bounds s w r b 1 (∑ k ∈ s, |w k|) one_pos hr le_rfl).2.2 x hx
  exact h.continuousAt.continuousWithinAt

/-- The unit-point transform of a signed direction is controlled by its first `N` moments and
the geometric tail: `|G_ν(1)| ≤ √N ‖k(ν)‖₂ + |ν| b^N/(1-b)`. -/
theorem stieltjes_one_bound (S : Finset ℝ) (ν : ℝ → ℝ) (b Bv Kk : ℝ) (N : ℕ) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (hS : ∀ x ∈ S, x ∈ Icc 0 b) (hTV : (∑ x ∈ S, |ν x|) ≤ Bv)
    (hsum : Summable (fun j : ℕ => (∑ x ∈ S, ν x * x ^ j) ^ 2))
    (hK : (∑' j : ℕ, (∑ x ∈ S, ν x * x ^ j) ^ 2) ≤ Kk) :
    |∑ x ∈ S, ν x / (1 - x)| ≤ Real.sqrt N * Real.sqrt Kk + Bv * b ^ N / (1 - b) := by
  set k := fun j : ℕ => ∑ x ∈ S, ν x * x ^ j with hkdef
  have hkb (j : ℕ) : |k j| ≤ Bv * b ^ j := by
    calc |k j| ≤ ∑ x ∈ S, |ν x * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S, |ν x| * b ^ j := Finset.sum_le_sum fun x hx => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hS x hx).1 _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hS x hx).1 (hS x hx).2 j)
            (abs_nonneg _)
      _ = (∑ x ∈ S, |ν x|) * b ^ j := (Finset.sum_mul _ _ _).symm
      _ ≤ Bv * b ^ j := mul_le_mul_of_nonneg_right hTV (pow_nonneg hb0 _)
  have hgeo := summable_geometric_of_lt_one hb0 hb1
  have hks : Summable k := Summable.of_norm_bounded (hgeo.mul_left Bv) (fun j => hkb j)
  have hrep : (∑ x ∈ S, ν x / (1 - x)) = ∑' j, k j := by
    have hx (x : ℝ) (hx : x ∈ S) : ν x / (1 - x) = ∑' j : ℕ, ν x * x ^ j := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (hS x hx).1 ((hS x hx).2.trans_lt hb1),
        div_eq_mul_inv]
    rw [Finset.sum_congr rfl hx, ← Summable.tsum_finsetSum (fun x hx =>
      (summable_geometric_of_lt_one (hS x hx).1 ((hS x hx).2.trans_lt hb1)).mul_left _)]
  rw [hrep, ← hks.sum_add_tsum_nat_add N]
  have hBv : 0 ≤ Bv := (Finset.sum_nonneg fun x _ => abs_nonneg (ν x)).trans hTV
  have hfront : |∑ j ∈ Finset.range N, k j| ≤ Real.sqrt N * Real.sqrt Kk := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1:ℝ)) (fun j => |k j|)
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
      sq_abs] at hcs
    have hpart : (∑ j ∈ Finset.range N, k j ^ 2) ≤ Kk :=
      (hsum.sum_le_tsum _ (fun j _ => sq_nonneg _)).trans hK
    have hKk : 0 ≤ Kk := (tsum_nonneg fun j => sq_nonneg _).trans hK
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Real.le_sqrt_of_sq_le
    exact hcs.trans (mul_le_mul_of_nonneg_left hpart (Nat.cast_nonneg N))
  have htail : |∑' j, k (j + N)| ≤ Bv * b ^ N / (1 - b) := by
    have hmaj : Summable (fun j : ℕ => Bv * b ^ N * b ^ j) := hgeo.mul_left _
    have hb (j : ℕ) : ‖k (j + N)‖ ≤ Bv * b ^ N * b ^ j := by
      rw [Real.norm_eq_abs]
      refine (hkb (j + N)).trans_eq ?_
      rw [pow_add]; ring
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hb).norm).trans ?_
    refine ((Summable.of_norm_bounded hmaj hb).norm.tsum_le_tsum hb hmaj).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hb0 hb1, div_eq_mul_inv]
  exact (abs_add_le _ _).trans (add_le_add hfront htail)

/-- A residual with a positive slope to the right of a root is positive there, so the root
is the largest root on `[R, 1]`. -/
theorem positive_above_root (F : ℝ → ℝ) (R δ ν : ℝ) (hν : 0 < ν) (hδ : 0 < δ)
    (hc : ContinuousOn F (Icc (R - δ) 1))
    (hslope : ∀ x ∈ Ioo (R - δ) 1, ν ≤ deriv F x) (hR : F R = 0) :
    ∀ x ∈ Ioc R 1, 0 < F x := by
  intro x hx
  have hmono : StrictMonoOn F (Icc (R - δ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
      rw [interior_Icc]; intro y hy; linarith [hslope y hy])
  have := hmono ⟨by linarith, (hx.1.le.trans hx.2)⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1
  rw [hR] at this; exact this


/-- The model class of Theorem 7.4 for a finite population `(s, w, r)` at pre-cut root `D`
and post-cut root `R`, with margins `(δ, ν, κp, m)`: nonnegative weights, memories in
`[0, b]`, the pre-cut root `D` is the largest pre-cut root with linear margin `κp`, `R` is the
largest post-cut root with slope at least `ν` on `[R - δ, 1]`, and the effective budget is
at most `1 - m`. -/
def InCutClass (a t c θ b f : ℝ) {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (D R δ ν κp m : ℝ) : Prop :=
  (∀ k ∈ s, 0 ≤ w k) ∧ (∀ k ∈ s, r k ∈ Icc 0 b) ∧ D ∈ Icc f 1 ∧
  D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 ∧
  (∀ x ∈ Icc D 1, κp * (x - D) ≤ x - 1 + dealerImpact a t c x * finiteStieltjes s w r x) ∧
  R ∈ Icc f 1 ∧ f ≤ R - δ ∧
  R - 1 + θ * dealerImpact a t c R * finiteStieltjes s w r R = 0 ∧
  (∀ x ∈ Ioo (R - δ) 1,
    ν ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes s w r u) x) ∧
  (∀ x ∈ Ioc R 1, 0 < x - 1 + θ * dealerImpact a t c x * finiteStieltjes s w r x) ∧
  a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m


theorem dealerImpact_pos (a t c f x : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hf : a + t < f) (hx : x ∈ Icc f 1) :
    0 < dealerImpact a t c x ∧ c / 2 * x ≤ dealerImpact a t c x ∧
      dealerImpact a t c x / x ≤ c / t := by
  have hb := dealer_den_band a t f x ha ht hf hx
  have hden : 0 < dealerDen a t x := ht.trans_le hb.1
  have hx0 : 0 < x := by linarith [hx.1]
  have e : dealerImpact a t c x = x * (c / dealerDen a t x) := rfl
  rw [e]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_comm (c / 2) x]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le hden hb.2) hx0.le
  · rw [show x * (c / dealerDen a t x) / x = c / dealerDen a t x by field_simp]
    exact div_le_div_of_nonneg_left hc.le ht hb.1

theorem postRes_continuousOn {κ : Type*} (s : Finset κ) (w r : κ → ℝ) (a t c θ b f : ℝ)
    (ht : 0 < t) (hf : a + t < f) (hbf : b < f) (hr : ∀ k ∈ s, r k ≤ b) :
    ContinuousOn (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes s w r u)
      (Icc f 1) := by
  have hI := dealerImpact_continuousOn a t c f ht hf
  have hS : ContinuousOn (finiteStieltjes s w r) (Icc f 1) :=
    (finiteStieltjes_continuousOn s w r b hr).mono
      (fun x (hx : x ∈ Icc f 1) => show x ∈ Ioi b from hbf.trans_le hx.1)
  exact ((continuousOn_id.sub continuousOn_const).add
    ((continuousOn_const.mul hI).mul hS))

end Paper1Revision38
