import PublicationRevision40
import PublicationRevision79

/-!
# Paper 1, Revision 82: the law of the records from the equilibrium equations

Main Theorem 7.4 starts from the law of one record of the stationary equilibrium. Earlier revisions take that law as
given: a centered Gaussian vector with the covariance of the causal filter `ψ` of the innovations. This file derives it
from the three equilibrium equations of Theorem 5.1 on the whole time line.

* `EqPath`: inventory accounting, equilibrium price and group recursions in a normed space of random variables.
  `EqPath.reduced` is the reduced form of Theorem 5.3(i).
* `EqPath.eq_filter`: every bounded path has the pricing error `∑_j ψ_j (κ/D) ξ_{t-j}` (uniqueness).
  `eqPath_exists`: there is such a path (existence).
* `StationaryPath`: the same system for processes, with equations that hold almost surely and second moments that do not
  grow over time.
* `StationaryPath.error_record_law`, `StationaryPath.price_record_law`: the Gaussian laws of the two records.
* `StationaryPath.record_pair_law`: the pricing-error record and any observation independent of the flow shocks have a
  product law; with the path of the fundamental this is the fact used for prices in Theorem 7.4(ii).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace Paper1Revision82

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A bounded two-sided sequence that equals a strict contraction of its own past is zero. -/
theorem bounded_homogeneous_zero (φ : ℕ → ℝ) (q C : ℝ) (hφ : Summable (fun k => ‖φ k‖))
    (hq : (∑' k, ‖φ k‖) ≤ q) (hq1 : q < 1) (d : ℤ → E) (hC : ∀ t, ‖d t‖ ≤ C)
    (hd : ∀ t, d t = ∑' k : ℕ, φ k • d (t-1-(k:ℤ))) : ∀ t, d t = 0 := by
  have hq0 : 0 ≤ q := (tsum_nonneg fun _ => norm_nonneg _).trans hq
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hstep (B : ℝ) (hB : ∀ t, ‖d t‖ ≤ B) (t : ℤ) : ‖d t‖ ≤ q*B := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hb (k : ℕ) : ‖φ k • d (t-1-(k:ℤ))‖ ≤ ‖φ k‖*B := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    have hs := (hφ.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hb
    rw [hd t]
    calc ‖∑' k : ℕ, φ k • d (t-1-(k:ℤ))‖ ≤ ∑' k : ℕ, ‖φ k • d (t-1-(k:ℤ))‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' k : ℕ, ‖φ k‖*B := hs.tsum_le_tsum hb (hφ.mul_right B)
      _ = (∑' k, ‖φ k‖)*B := tsum_mul_right
      _ ≤ q*B := mul_le_mul_of_nonneg_right hq hB0
  have hpow (n : ℕ) : ∀ t, ‖d t‖ ≤ q^n*C := by
    induction n with
    | zero => simpa using hC
    | succ n ih => intro t; rw [pow_succ', mul_assoc]; exact hstep _ ih t
  intro t
  have hlim : Tendsto (fun n : ℕ => q^n*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim fun n => hpow n t)

omit [CompleteSpace E] in
theorem filter_term_bound (ψ : ℕ → ℝ) (e : ℤ → E) (K : ℝ) (hK : ∀ t, ‖e t‖ ≤ K) (t : ℤ) (j : ℕ) :
    ‖ψ j • e (t-(j:ℤ))‖ ≤ ‖ψ j‖*K := by
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

theorem filter_summable (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (e : ℤ → E) (K : ℝ)
    (hK : ∀ t, ‖e t‖ ≤ K) (t : ℤ) : Summable (fun j : ℕ => ψ j • e (t-(j:ℤ))) :=
  ((hψ.mul_right K).of_nonneg_of_le (fun _ => norm_nonneg _) (filter_term_bound ψ e K hK t)).of_norm

omit [CompleteSpace E] in
theorem filter_bounded (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (e : ℤ → E) (K : ℝ)
    (hK : ∀ t, ‖e t‖ ≤ K) (t : ℤ) : ‖∑' j : ℕ, ψ j • e (t-(j:ℤ))‖ ≤ (∑' j, ‖ψ j‖)*K := by
  have hs := (hψ.mul_right K).of_nonneg_of_le (fun _ => norm_nonneg _) (filter_term_bound ψ e K hK t)
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (filter_term_bound ψ e K hK t)
    (hψ.mul_right K)).trans_eq tsum_mul_right)

/-- The causal filter with the impulse response of the autoregression solves the autoregression. -/
theorem filter_solves_ar (φ ψ : ℕ → ℝ) (hφ : Summable (fun k => ‖φ k‖))
    (hψ : Summable (fun j => ‖ψ j‖)) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k))
    (e : ℤ → E) (K : ℝ) (hK : ∀ t, ‖e t‖ ≤ K) (t : ℤ) :
    (∑' j : ℕ, ψ j • e (t-(j:ℤ))) =
      e t + ∑' k : ℕ, φ k • ∑' j : ℕ, ψ j • e (t-1-(k:ℤ)-(j:ℤ)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [(filter_summable ψ hψ e K hK t).tsum_eq_zero_add, h0]
  simp only [Nat.cast_zero, sub_zero, one_smul]
  congr 1
  let f : ℕ × ℕ → E := fun p => (φ p.1*ψ p.2) • e (t-1-((p.1+p.2 : ℕ):ℤ))
  have hf : Summable f := by
    have h0 : Summable (fun p : ℕ × ℕ => ‖φ p.1‖*‖ψ p.2‖) :=
      hφ.mul_of_nonneg hψ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hprod : Summable (fun p : ℕ × ℕ => ‖φ p.1‖*‖ψ p.2‖*K) := h0.mul_right K
    have hb (p : ℕ × ℕ) : ‖f p‖ ≤ ‖φ p.1‖*‖ψ p.2‖*K := by
      simp only [f]
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (hprod.of_nonneg_of_le (fun _ => norm_nonneg _) hb).of_norm
  have h1 : (∑' p, f p) = ∑' k : ℕ, φ k • ∑' j : ℕ, ψ j • e (t-1-(k:ℤ)-(j:ℤ)) := by
    rw [hf.tsum_prod]
    refine tsum_congr fun k => ?_
    rw [← (filter_summable ψ hψ e K hK (t-1-(k:ℤ))).tsum_const_smul]
    refine tsum_congr fun j => ?_
    simp only [f, smul_smul, Nat.cast_add]
    congr 2; ring
  rw [← h1, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq f]
  have hs : Summable (fun x => f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  rw [hs.tsum_sigma]
  refine tsum_congr fun n => ?_
  have hcoe : (∑' b : Finset.HasAntidiagonal.antidiagonal n,
      f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, b⟩)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun p => f p)
  rw [hcoe, hrec, Finset.sum_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k + (n-k) = n := by have := Finset.mem_range.mp hk; omega
  simp only [f, hkn]
  congr 2
  push_cast; ring

/-- A bounded solution of the autoregression is the causal filter of its innovations. -/
theorem bounded_ar_unique (φ ψ : ℕ → ℝ) (q C K : ℝ) (hφ : Summable (fun k => ‖φ k‖))
    (hq : (∑' k, ‖φ k‖) ≤ q) (hq1 : q < 1) (hψ : Summable (fun j => ‖ψ j‖)) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k))
    (e x : ℤ → E) (hK : ∀ t, ‖e t‖ ≤ K) (hC : ∀ t, ‖x t‖ ≤ C)
    (hx : ∀ t, x t = e t + ∑' k : ℕ, φ k • x (t-1-(k:ℤ))) (t : ℤ) :
    x t = ∑' j : ℕ, ψ j • e (t-(j:ℤ)) := by
  let X : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  have hXb (t : ℤ) : ‖X t‖ ≤ (∑' j, ‖ψ j‖)*K := filter_bounded ψ hψ e K hK t
  have hsx (z : ℤ → E) (B : ℝ) (hB : ∀ t, ‖z t‖ ≤ B) (t : ℤ) :
      Summable (fun k : ℕ => φ k • z (t-1-(k:ℤ))) := filter_summable φ hφ z B hB (t-1)
  have hd := bounded_homogeneous_zero φ q (C+(∑' j, ‖ψ j‖)*K) hφ hq hq1 (fun t => x t - X t)
    (fun t => (norm_sub_le _ _).trans (add_le_add (hC t) (hXb t))) (fun t => by
      have hX : X t = e t + ∑' k : ℕ, φ k • X (t-1-(k:ℤ)) := filter_solves_ar φ ψ hφ hψ h0 hrec e K hK t
      rw [hx t, hX, add_sub_add_left_eq_sub, ← (hsx x C hC t).tsum_sub (hsx X _ hXb t)]
      exact tsum_congr fun k => (smul_sub _ _ _).symm)
  exact sub_eq_zero.mp (hd t)

/-- A group's bounded flow is the discounted sum of past prices. -/
theorem bounded_flow_unique (r w C B : ℝ) (hr : |r| < 1) (u x : ℤ → E)
    (hC : ∀ t, ‖u t‖ ≤ C) (hB : ∀ t, ‖x t‖ ≤ B)
    (hu : ∀ t, u (t+1) = r • u t + w • x t) (t : ℤ) :
    u (t+1) = ∑' k : ℕ, (w*r^k) • x (t-(k:ℤ)) := by
  let φ : ℕ → ℝ := fun k => if k = 0 then r else 0
  let ψ : ℕ → ℝ := fun k => r^k
  have hφ0 (k : ℕ) (hk : k ≠ 0) : φ k = 0 := by simp [φ, hk]
  have hφs : Summable (fun k => ‖φ k‖) := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk; rw [hφ0 k (by simpa using hk), norm_zero])
  have hφt : (∑' k, ‖φ k‖) = |r| := by
    rw [tsum_eq_single 0 (fun k hk => by rw [hφ0 k hk, norm_zero])]; simp [φ]
  have hψs : Summable (fun j => ‖ψ j‖) := by
    simp only [ψ, norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hr
  have h := bounded_ar_unique φ ψ |r| C (|w| *B) hφs hφt.le hr hψs (by simp [ψ]) (fun j => by
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [hφ0 k hk, zero_mul]) (by simp)]
      simp only [φ, ψ, ite_true, Nat.sub_zero]; ring) (fun t => w • x (t-1)) u
    (fun t => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)) hC
    (fun t => by
      rw [tsum_eq_single 0 (fun k hk => by rw [hφ0 k hk, zero_smul])]
      have := hu (t-1)
      rw [sub_add_cancel] at this
      simp only [φ, ite_true, Nat.cast_zero, sub_zero]
      rw [this, add_comm]) (t+1)
  rw [h]
  refine tsum_congr fun k => ?_
  simp only [ψ, smul_smul]
  rw [mul_comm, show t+1-(k:ℤ)-1 = t-(k:ℤ) by ring]

/-- A stationary equilibrium path of Theorem 5.1 on the whole time line, written in a normed space of random
variables: `H t` is the dealers' inventory, `x t` the pricing error, `u i t` the feedback flow of group `i`, `ξ t`
the flow shock. The three equations are inventory accounting, the equilibrium price and the group recursions, with
`β_i = k/(D - r_i)` (compare `Paper1Revision55c.IsEqPath`, the same system from a starting date). -/
structure EqPath {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a k D : ℝ) (ξ H x : ℤ → E) (u : ι → ℤ → E) :
    Prop where
  inventory : ∀ t, H (t+1) = a • H t - ∑ i ∈ s, u i (t+1) - ξ (t+1)
  price : ∀ t, D • x t = -(k • H t) + ∑ i ∈ s, (k/(D-r i)*r i) • u i t
  flow : ∀ i ∈ s, ∀ t, u i (t+1) = r i • u i t + w i • x t

omit [CompleteSpace E] in
/-- The price in terms of the inventory and the next flows, from the price and group equations. -/
theorem price_next {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {k D : ℝ} {H x : ℤ → E}
    {u : ι → ℤ → E} (hprice : ∀ t, D • x t = -(k • H t) + ∑ i ∈ s, (k/(D-r i)*r i) • u i t)
    (hflow : ∀ i ∈ s, ∀ t, u i (t+1) = r i • u i t + w i • x t)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (t : ℤ) :
    x t = -(k • H t) + ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by
  have h1 : (∑ i ∈ s, (k/(D-r i)) • u i (t+1)) =
      (∑ i ∈ s, (k/(D-r i)*r i) • u i t) + (∑ i ∈ s, k/(D-r i)*w i) • x t := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hflow i hi t, smul_add, smul_smul, smul_smul]
  have h2 : (∑ i ∈ s, k/(D-r i)*w i) = 1-D := by
    have : (∑ i ∈ s, k/(D-r i)*w i) = k*finiteStieltjes s w r D := by
      unfold finiteStieltjes; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  rw [h1, h2, ← add_assoc, ← hprice t, ← add_smul]
  simp

omit [CompleteSpace E] in
/-- The reduced form, date by date (Theorem 5.3(i)). -/
theorem EqPath.reduced {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a k D : ℝ} {ξ H x : ℤ → E}
    {u : ι → ℤ → E} (h : EqPath s w r a k D ξ H x u) (hroot : D-1+k*finiteStieltjes s w r D = 0)
    (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0) (t : ℤ) :
    x (t+1) = (a/D) • x t + (k/D) • ξ (t+1) + ((D-a)/D) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by
  have hp := h.price (t+1)
  have hx := price_next h.price h.flow hroot t
  rw [h.inventory t] at hp
  have h1 : k • (∑ i ∈ s, u i (t+1)) + (∑ i ∈ s, (k/(D-r i)*r i) • u i (t+1)) =
      D • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← add_smul, smul_smul]
    congr 1
    have := hDr i hi
    field_simp; ring
  have h2 : D • x (t+1) = a • x t + k • ξ (t+1) + (D-a) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by
    rw [hp]
    have h3 : (D-a) • (∑ i ∈ s, (k/(D-r i)) • u i (t+1)) =
        (k • (∑ i ∈ s, u i (t+1)) + (∑ i ∈ s, (k/(D-r i)*r i) • u i (t+1))) -
          a • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by rw [h1, sub_smul]
    rw [h3, hx]
    module
  have h4 : x (t+1) = (1/D) • (D • x (t+1)) := by rw [smul_smul, one_div_mul_cancel hD, one_smul]
  rw [h4, h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div_mul_eq_div,
    one_div_mul_eq_div, one_div_mul_eq_div]

/-- The carried price and the feedback flows add up to the autoregression with the equilibrium taps. -/
theorem feedback_taps {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a k D b B : ℝ) (hb1 : b < 1)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (x : ℤ → E) (hB : ∀ t, ‖x t‖ ≤ B) (u : ι → ℤ → E)
    (hu : ∀ i ∈ s, ∀ t, u i (t+1) = ∑' j : ℕ, (w i*r i^j) • x (t-(j:ℤ))) (t : ℤ) :
    (a/D) • x t + ((D-a)/D) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) =
      ∑' j : ℕ, populationTap s w r D a k j • x (t-(j:ℤ)) := by
  have hgeo (i : ι) (hi : i ∈ s) (c : ℝ) : Summable (fun j : ℕ => (c*r i^j) • x (t-(j:ℤ))) := by
    refine filter_summable (fun j => c*r i^j) ?_ x B hB t
    simp only [norm_mul, norm_pow]
    refine (summable_geometric_of_lt_one (norm_nonneg _) ?_).mul_left _
    rw [Real.norm_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1
  let c : ι → ℝ := fun i => (D-a)/D*(k/(D-r i))*w i
  have h1 : ((D-a)/D) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) =
      ∑' j : ℕ, (∑ i ∈ s, c i*r i^j) • x (t-(j:ℤ)) := by
    rw [Finset.smul_sum]
    have hi (i : ι) (hi : i ∈ s) : ((D-a)/D) • ((k/(D-r i)) • u i (t+1)) =
        ∑' j : ℕ, (c i*r i^j) • x (t-(j:ℤ)) := by
      rw [hu i hi t, smul_smul, ← (hgeo i hi (w i)).tsum_const_smul]
      refine tsum_congr fun j => ?_
      rw [smul_smul]; congr 1; simp only [c]; ring
    rw [Finset.sum_congr rfl hi, ← Summable.tsum_finsetSum (fun i hi => hgeo i hi (c i))]
    exact tsum_congr fun j => (Finset.sum_smul).symm
  have hs2 : Summable (fun j : ℕ => (∑ i ∈ s, c i*r i^j) • x (t-(j:ℤ))) := by
    simp_rw [Finset.sum_smul]
    exact summable_sum fun i hi => hgeo i hi (c i)
  let g : ℕ → E := fun j => (if j = 0 then a/D else 0) • x (t-(j:ℤ))
  have hg0 (j : ℕ) (hj : j ≠ 0) : g j = 0 := by simp [g, hj]
  have hs1 : Summable g := summable_of_ne_finset_zero (s := {0}) fun j hj => hg0 j (by simpa using hj)
  have h2 : (a/D) • x t = ∑' j, g j := by
    rw [tsum_eq_single 0 hg0]; simp [g]
  rw [h1, h2, ← hs1.tsum_add hs2]
  refine tsum_congr fun j => ?_
  simp only [g]
  rw [← add_smul]
  congr 1
  unfold populationTap effectiveMass
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring

/-- **Uniqueness.** Every bounded equilibrium path has the pricing error of the causal filter `ψ` of the shocks. -/
theorem EqPath.eq_filter {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a k D : ℝ} {ξ H x : ℤ → E}
    {u : ι → ℤ → E} (h : EqPath s w r a k D ξ H x u) (hroot : D-1+k*finiteStieltjes s w r D = 0)
    (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0) (b q K B C : ℝ) (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hφ : Summable (fun j => ‖populationTap s w r D a k j‖))
    (hq : (∑' j, ‖populationTap s w r D a k j‖) ≤ q) (hq1 : q < 1) (ψ : ℕ → ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ i ∈ Finset.range (j+1), populationTap s w r D a k i*ψ (j-i))
    (hK : ∀ t, ‖ξ t‖ ≤ K) (hB : ∀ t, ‖x t‖ ≤ B) (hC : ∀ i ∈ s, ∀ t, ‖u i t‖ ≤ C) (t : ℤ) :
    x t = ∑' j : ℕ, ψ j • ((k/D) • ξ (t-(j:ℤ))) := by
  have hu (i : ι) (hi : i ∈ s) (t : ℤ) : u i (t+1) = ∑' j : ℕ, (w i*r i^j) • x (t-(j:ℤ)) :=
    bounded_flow_unique (r i) (w i) C B (by
      rw [abs_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1) (u i) x (hC i hi) hB (h.flow i hi) t
  refine bounded_ar_unique (populationTap s w r D a k) ψ q B (‖k/D‖*K) hφ hq hq1 hψ h0 hrec
    (fun t => (k/D) • ξ t) x
    (fun t => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)) hB
    (fun t => ?_) t
  have hred := h.reduced hroot hD hDr (t-1)
  rw [← feedback_taps s w r a k D b B hb1 hr x hB u hu (t-1)]
  rw [sub_add_cancel] at hred ⊢
  rw [hred]
  abel

/-- **Existence.** For every bounded shock sequence there is a bounded equilibrium path. -/
theorem eqPath_exists {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a k D : ℝ) (ξ : ℤ → E)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0)
    (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0) (b K : ℝ) (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hφ : Summable (fun j => ‖populationTap s w r D a k j‖)) (ψ : ℕ → ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ i ∈ Finset.range (j+1), populationTap s w r D a k i*ψ (j-i))
    (hK : ∀ t, ‖ξ t‖ ≤ K) :
    ∃ (H x : ℤ → E) (u : ι → ℤ → E), EqPath s w r a k D ξ H x u ∧
      ∃ C, (∀ t, ‖H t‖ ≤ C) ∧ (∀ t, ‖x t‖ ≤ C) ∧ ∀ i ∈ s, ∀ t, ‖u i t‖ ≤ C := by
  classical
  let e : ℤ → E := fun t => (k/D) • ξ t
  have he (t : ℤ) : ‖e t‖ ≤ ‖k/D‖*K := by
    simp only [e]; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)
  let x : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  let B : ℝ := (∑' j, ‖ψ j‖)*(‖k/D‖*K)
  have hB (t : ℤ) : ‖x t‖ ≤ B := filter_bounded ψ hψ e _ he t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let u : ι → ℤ → E := fun i t => ∑' j : ℕ, (w i*r i^j) • x (t-1-(j:ℤ))
  have hws (i : ι) (hi : i ∈ s) : Summable (fun j : ℕ => ‖w i*r i^j‖) := by
    simp only [norm_mul, norm_pow]
    refine (summable_geometric_of_lt_one (norm_nonneg _) ?_).mul_left _
    rw [Real.norm_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1
  have hub (i : ι) (hi : i ∈ s) (t : ℤ) : ‖u i t‖ ≤ (∑' j, ‖w i*r i^j‖)*B :=
    filter_bounded (fun j => w i*r i^j) (hws i hi) x B hB (t-1)
  have hun (i : ι) (t : ℤ) : u i (t+1) = ∑' j : ℕ, (w i*r i^j) • x (t-(j:ℤ)) := by
    simp only [u, add_sub_cancel_right]
  have hflow (i : ι) (hi : i ∈ s) (t : ℤ) : u i (t+1) = r i • u i t + w i • x t := by
    rw [hun, (filter_summable (fun j => w i*r i^j) (hws i hi) x B hB t).tsum_eq_zero_add, add_comm]
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero]
    congr 1
    simp only [u]
    rw [← (filter_summable (fun j => w i*r i^j) (hws i hi) x B hB (t-1)).tsum_const_smul]
    refine tsum_congr fun j => ?_
    rw [smul_smul, pow_succ]
    congr 1
    · ring
    · congr 1; push_cast; ring
  let H : ℤ → E := fun t => k⁻¹ • ((∑ i ∈ s, (k/(D-r i)*r i) • u i t) - D • x t)
  have hkH (t : ℤ) : k • H t = (∑ i ∈ s, (k/(D-r i)*r i) • u i t) - D • x t := by
    simp only [H]; rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  have hprice (t : ℤ) : D • x t = -(k • H t) + ∑ i ∈ s, (k/(D-r i)*r i) • u i t := by
    rw [hkH]; abel
  have hinv (t : ℤ) : H (t+1) = a • H t - ∑ i ∈ s, u i (t+1) - ξ (t+1) := by
    have hx1 : x (t+1) = e (t+1) + ((a/D) • x t + ((D-a)/D) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1)) := by
      rw [feedback_taps s w r a k D b B hb1 hr x hB u (fun i _ t => hun i t) t]
      have := filter_solves_ar (populationTap s w r D a k) ψ hφ hψ h0 hrec e _ he (t+1)
      simpa only [add_sub_cancel_right] using this
    have hDx : D • x (t+1) = k • ξ (t+1) + (a • x t + (D-a) • ∑ i ∈ s, (k/(D-r i)) • u i (t+1)) := by
      rw [hx1]
      simp only [e, smul_add, smul_smul, mul_div_cancel₀ _ hD]
    have hxt := price_next hprice hflow hroot t
    have h1 : k • (∑ i ∈ s, u i (t+1)) + (∑ i ∈ s, (k/(D-r i)*r i) • u i (t+1)) =
        D • ∑ i ∈ s, (k/(D-r i)) • u i (t+1) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← add_smul, smul_smul]
      congr 1
      have := hDr i hi
      field_simp; ring
    have key : k • H (t+1) = k • (a • H t - ∑ i ∈ s, u i (t+1) - ξ (t+1)) := by
      rw [hkH, hDx, eq_sub_of_add_eq' h1, smul_sub, smul_sub, smul_comm k a,
        show k • H t = -x t + ∑ i ∈ s, (k/(D-r i)) • u i (t+1) by
          conv_rhs => rw [hxt]
          abel]
      module
    have := congrArg (fun z => k⁻¹ • z) key
    simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using this
  let Cu : ℝ := ∑ i ∈ s, (∑' j, ‖w i*r i^j‖)*B
  have hterm (i : ι) : 0 ≤ (∑' j, ‖w i*r i^j‖)*B := mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) hB0
  have hCu (i : ι) (hi : i ∈ s) (t : ℤ) : ‖u i t‖ ≤ Cu :=
    (hub i hi t).trans (Finset.single_le_sum (fun i _ => hterm i) hi)
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg fun i _ => hterm i
  let CH : ℝ := ‖k⁻¹‖*((∑ i ∈ s, ‖k/(D-r i)*r i‖*Cu)+‖D‖*B)
  have hCH (t : ℤ) : ‖H t‖ ≤ CH := by
    simp only [H]
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hCu i hi t) (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0)
  refine ⟨H, x, u, ⟨hinv, hprice, hflow⟩, CH+B+Cu, fun t => ?_, fun t => ?_, fun i hi t => ?_⟩
  · linarith [hCH t]
  · linarith [hB t]
  · linarith [hCu i hi t]

end Linear

section Law

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A stationary equilibrium of Theorem 5.1 as a process.** Square-integrable inventory, pricing error and group
flows on the whole time line that satisfy the three equilibrium equations almost surely at every date, with second
moments that do not grow over time (which weak stationarity implies). -/
structure StationaryPath (P : Measure Ω) {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a k D : ℝ)
    (ξ H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) : Prop where
  memH : ∀ t, MemLp (H t) 2 P
  memx : ∀ t, MemLp (x t) 2 P
  memu : ∀ i ∈ s, ∀ t, MemLp (u i t) 2 P
  inventory : ∀ t, ∀ᵐ ω ∂P, H (t+1) ω = a*H t ω - ∑ i ∈ s, u i (t+1) ω - ξ (t+1) ω
  price : ∀ t, ∀ᵐ ω ∂P, D*x t ω = -(k*H t ω) + ∑ i ∈ s, (k/(D-r i)*r i)*u i t ω
  flow : ∀ i ∈ s, ∀ t, ∀ᵐ ω ∂P, u i (t+1) ω = r i*u i t ω + w i*x t ω
  bounded : ∃ C : ℝ, (∀ t, (∫ ω, (x t ω)^2 ∂P) ≤ C) ∧ ∀ i ∈ s, ∀ t, (∫ ω, (u i t ω)^2 ∂P) ≤ C

theorem toLp_norm_le (P : Measure Ω) (f : Ω → ℝ) (hf : MemLp f 2 P) (C : ℝ)
    (hC : (∫ ω, (f ω)^2 ∂P) ≤ C) : ‖hf.toLp f‖ ≤ Real.sqrt C := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_trans (le_of_eq ?_) hC
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  rw [h]; simp [pow_two]

/-- A process solution is a solution in `L²`. -/
theorem StationaryPath.toEqPath {P : Measure Ω} {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a k D : ℝ}
    {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ} (h : StationaryPath P s w r a k D ξ H x u)
    (hξ : ∀ t, MemLp (ξ t) 2 P) :
    ∃ U : ι → ℤ → Lp ℝ 2 P, EqPath s w r a k D (fun t => (hξ t).toLp (ξ t)) (fun t => (h.memH t).toLp (H t))
      (fun t => (h.memx t).toLp (x t)) U ∧ ∃ C, (∀ t, ‖(h.memx t).toLp (x t)‖ ≤ C) ∧
        ∀ i ∈ s, ∀ t, ‖U i t‖ ≤ C := by
  classical
  let U : ι → ℤ → Lp ℝ 2 P := fun i t => if hi : i ∈ s then (h.memu i hi t).toLp (u i t) else 0
  have hU (i : ι) (hi : i ∈ s) (t : ℤ) : U i t = (h.memu i hi t).toLp (u i t) := by simp [U, hi]
  have hUae (i : ι) (hi : i ∈ s) (t : ℤ) : (U i t : Ω → ℝ) =ᵐ[P] u i t := by
    rw [hU i hi t]; exact (h.memu i hi t).coeFn_toLp
  have hsum (c : ι → ℝ) (t : ℤ) : ((∑ i ∈ s, c i • U i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, c i*u i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => c i • U i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (c i • U i t : Lp ℝ 2 P) ω = c i*u i t ω := by
      rw [Filter.eventually_all_finset]
      intro i hi
      filter_upwards [Lp.coeFn_smul (c i) (U i t), hUae i hi t] with ω h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  refine ⟨U, ⟨fun t => ?_, fun t => ?_, fun i hi t => ?_⟩, ?_⟩
  · apply Lp.ext
    have h1 := hsum (fun _ => 1) (t+1)
    simp only [one_smul, one_mul] at h1
    filter_upwards [h.inventory t, (h.memH (t+1)).coeFn_toLp, (h.memH t).coeFn_toLp, (hξ (t+1)).coeFn_toLp, h1,
      Lp.coeFn_sub (a • (h.memH t).toLp (H t) - ∑ i ∈ s, U i (t+1)) ((hξ (t+1)).toLp (ξ (t+1))),
      Lp.coeFn_sub (a • (h.memH t).toLp (H t)) (∑ i ∈ s, U i (t+1)),
      Lp.coeFn_smul a ((h.memH t).toLp (H t))] with ω e1 e2 e3 e4 e5 e6 e7 e8
    rw [e2, e6, Pi.sub_apply, e7, Pi.sub_apply, e8, Pi.smul_apply, e3, e4, e5, e1, smul_eq_mul]
  · apply Lp.ext
    filter_upwards [h.price t, (h.memH t).coeFn_toLp, (h.memx t).coeFn_toLp,
      hsum (fun i => k/(D-r i)*r i) t, Lp.coeFn_smul D ((h.memx t).toLp (x t)),
      Lp.coeFn_add (-(k • (h.memH t).toLp (H t))) (∑ i ∈ s, (k/(D-r i)*r i) • U i t),
      Lp.coeFn_neg (k • (h.memH t).toLp (H t)), Lp.coeFn_smul k ((h.memH t).toLp (H t))]
      with ω e1 e2 e3 e4 e5 e6 e7 e8
    rw [e5, Pi.smul_apply, e3, e6, Pi.add_apply, e7, Pi.neg_apply, e8, Pi.smul_apply, e2, e4, smul_eq_mul,
      smul_eq_mul, e1]
  · apply Lp.ext
    filter_upwards [h.flow i hi t, hUae i hi (t+1), hUae i hi t, (h.memx t).coeFn_toLp,
      Lp.coeFn_add (r i • U i t) (w i • (h.memx t).toLp (x t)), Lp.coeFn_smul (r i) (U i t),
      Lp.coeFn_smul (w i) ((h.memx t).toLp (x t))] with ω e1 e2 e3 e4 e5 e6 e7
    rw [e2, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, e3, e4, smul_eq_mul, smul_eq_mul, e1]
  · obtain ⟨C, hx, hu⟩ := h.bounded
    refine ⟨Real.sqrt C, fun t => toLp_norm_le P _ _ C (hx t), fun i hi t => ?_⟩
    rw [hU i hi t]; exact toLp_norm_le P _ _ C (hu i hi t)

end Law

end Paper1Revision82

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace Paper1Revision82

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34

section Law

variable {Ω : Type*} [MeasurableSpace Ω]

theorem innovationCovariance_scale (ψ : ℕ → ℝ) (q σ : ℝ) :
    innovationCovariance (fun j => q*ψ j) σ = innovationCovariance ψ (q^2*σ) := by
  funext h
  unfold innovationCovariance
  refine tsum_congr fun j => tsum_congr fun k => ?_
  split <;> [ring; rfl]

/-- The hypotheses on the autoregression that the class bounds imply: nonnegative taps with sum at most `1 - m`
and their summable impulse response. -/
structure StableTaps (φ ψ : ℕ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  summable : Summable (fun j => ‖φ j‖)
  budget : (∑' j, ‖φ j‖) ≤ 1-m
  response : Summable (fun j => ‖ψ j‖)
  zero : ψ 0 = 1
  step : ∀ j, ψ (j+1) = ∑ i ∈ Finset.range (j+1), φ i*ψ (j-i)

/-- **The pricing error of every stationary equilibrium is the causal Gaussian filter of the shocks.** -/
theorem StationaryPath.eq_filter {P : Measure Ω} {ι : Type*} {s : Finset ι} {w r : ι → ℝ}
    {a k D b m : ℝ} {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ} (h : StationaryPath P s w r a k D ξ H x u)
    (hξ : ∀ t, MemLp (ξ t) 2 P) (K : ℝ) (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m) (t : ℤ) :
    x t =ᵐ[P] ((∑' j : ℕ, ((k/D)*ψ j) • (hξ (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) : Ω → ℝ) := by
  obtain ⟨U, hE, C, hx, hU⟩ := h.toEqPath hξ
  have hf := hE.eq_filter hroot hD hDr b (1-m) K C C hb1 hr hst.summable hst.budget
    (by linarith [hst.pos]) ψ hst.response hst.zero hst.step hK hx hU t
  have hf' : (h.memx t).toLp (x t) =
      ∑' j : ℕ, ((k/D)*ψ j) • (hξ (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) := by
    rw [hf]; exact tsum_congr fun j => by rw [smul_smul, mul_comm]
  rw [← hf']
  exact (h.memx t).coeFn_toLp.symm

/-- **Existence as a process.** -/
theorem stationaryPath_exists (P : Measure Ω) {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a k D b m : ℝ) (ξ : ℤ → Ω → ℝ) (hξ : ∀ t, MemLp (ξ t) 2 P) (K : ℝ)
    (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m) :
    ∃ (H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ), StationaryPath P s w r a k D ξ H x u := by
  obtain ⟨H, x, u, hE, C, hH, hx, hu⟩ := eqPath_exists s w r a k D (fun t => (hξ t).toLp (ξ t)) hroot hk hD hDr b K
    hb1 hr hst.summable ψ hst.response hst.zero hst.step hK
  have hsum (c : ι → ℝ) (t : ℤ) : ((∑ i ∈ s, c i • u i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, c i*u i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => c i • u i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (c i • u i t : Lp ℝ 2 P) ω = c i*u i t ω := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (c i) (u i t)] with ω h3
      rw [h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  have hsq (F : Lp ℝ 2 P) (hF : ‖F‖ ≤ C) : (∫ ω, (F ω)^2 ∂P) ≤ C^2 := by
    have h1 : (∫ ω, (F ω)^2 ∂P) = ‖F‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  refine ⟨fun t => H t, fun t => x t, fun i t => u i t, fun t => Lp.memLp _, fun t => Lp.memLp _,
    fun i _ t => Lp.memLp _, fun t => ?_, fun t => ?_, fun i hi t => ?_, C^2, fun t => hsq _ (hx t),
    fun i hi t => hsq _ (hu i hi t)⟩
  · have h1 := hsum (fun _ => 1) (t+1)
    simp only [one_smul, one_mul] at h1
    have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.inventory t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (hξ (t+1)).coeFn_toLp, h1,
      Lp.coeFn_sub (a • H t - ∑ i ∈ s, u i (t+1)) ((hξ (t+1)).toLp (ξ (t+1))),
      Lp.coeFn_sub (a • H t) (∑ i ∈ s, u i (t+1)), Lp.coeFn_smul a (H t)] with ω e1 e4 e5 e6 e7 e8
    rw [e1, e6, Pi.sub_apply, e7, Pi.sub_apply, e8, Pi.smul_apply, e4, e5, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, hsum (fun i => k/(D-r i)*r i) t, Lp.coeFn_smul D (x t),
      Lp.coeFn_add (-(k • H t)) (∑ i ∈ s, (k/(D-r i)*r i) • u i t),
      Lp.coeFn_neg (k • H t), Lp.coeFn_smul k (H t)] with ω e1 e4 e5 e6 e7 e8
    rw [← smul_eq_mul, ← Pi.smul_apply, ← e5, e1, e6, Pi.add_apply, e7, Pi.neg_apply, e8, Pi.smul_apply, e4,
      smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.flow i hi t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add (r i • u i t) (w i • x t),
      Lp.coeFn_smul (r i) (u i t), Lp.coeFn_smul (w i) (x t)] with ω e1 e5 e6 e7
    rw [e1, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Independent `N(0, v)` flow shocks are square-integrable with a common `L²` norm. -/
theorem shock_memLp {P : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (t : ℤ) : MemLp (ξ t) 2 P := by
  apply (hlaw t).memLp
  exact IsGaussian.memLp_two_id

theorem shock_norm {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (t : ℤ) :
    ‖(shock_memLp hlaw t).toLp (ξ t)‖ ≤ Real.sqrt v := by
  apply toLp_norm_le
  have h1 : (∫ ω, ξ t ω ∂P) = 0 := by rw [(hlaw t).integral_eq, integral_id_gaussianReal]
  have h2 : Var[ξ t; P] = v := by rw [(hlaw t).variance_eq]; exact variance_fun_id_gaussianReal
  rw [variance_of_integral_eq_zero (shock_memLp hlaw t).aestronglyMeasurable.aemeasurable h1] at h2
  exact h2.le

theorem lp_shock_law {P : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (t : ℤ) :
    HasLaw ((shock_memLp hlaw t).toLp (ξ t) : Ω → ℝ) (gaussianReal 0 v) P :=
  (hlaw t).congr (shock_memLp hlaw t).coeFn_toLp

theorem lp_shock_indep {P : Measure Ω} {ξ : ℤ → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (hind : iIndepFun ξ P) :
    iIndepFun (fun t => ((shock_memLp hlaw t).toLp (ξ t) : Ω → ℝ)) P :=
  hind.congr fun t => (shock_memLp hlaw t).coeFn_toLp.symm

/-- **The law of the pricing-error record of a stationary equilibrium.** At any `n` consecutive dates the pricing
errors are centered Gaussian with the covariance section used in Main Theorem 7.4. -/
theorem StationaryPath.error_record_law {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
    {w r : ι → ℝ} {a k D b m : ℝ} {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ}
    (h : StationaryPath P s w r a k D ξ H x u) {v : ℝ≥0} (hv : 0 < v)
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (hind : iIndepFun ξ P)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m) (n : ℕ) (offset : ℤ) :
    P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => x (offset+i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ ((k/D)^2*v))) := by
  have hψ : Summable (fun j => ‖(k/D)*ψ j‖) := by
    simp only [norm_mul]; exact hst.response.mul_left _
  have hpos := (Paper1Revision40c.causal_error_section_margins (populationTap s w r D a k) ψ n 0 m
    ((k/D)^2*v) hst.pos (by have : (0:ℝ) < v := hv
                            have := div_ne_zero hk hD
                            positivity) hst.summable hst.response hst.budget hst.zero hst.step).1
  have hlawF := Paper1Revision40.actual_error_record_law P (fun t => (shock_memLp hlaw t).toLp (ξ t)) v
    (lp_shock_indep hlaw hind) (lp_shock_law hlaw) (fun j => (k/D)*ψ j) hψ n offset
    (by rw [innovationCovariance_scale]; exact hpos.posSemidef)
  rw [innovationCovariance_scale] at hlawF
  rw [← hlawF]
  apply Measure.map_congr
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, x (offset+i.val) ω = _ := ae_all_iff.mpr fun i =>
    h.eq_filter (shock_memLp hlaw) _ (shock_norm hlaw) hroot hD hDr hb1 hr hst (offset+i.val)
  filter_upwards [hall] with ω hω
  exact congrArg (WithLp.toLp 2) (funext hω)

end Law

end Paper1Revision82

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace Paper1Revision82

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34

section Price

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The causal filter of the shocks is, up to a null set, a measurable function of the shock process. -/
theorem filter_factor (P : Measure Ω) (ξ : ℤ → Ω → ℝ)
    (hξ : ∀ t, MemLp (ξ t) 2 P) (K : ℝ) (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K) (ψ : ℕ → ℝ)
    (hψ : Summable (fun j => ‖ψ j‖)) (t : ℤ) :
    ∃ g : (ℤ → ℝ) → ℝ, Measurable g ∧
      ((∑' j : ℕ, ψ j • (hξ (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω => g (fun s => ξ s ω) := by
  classical
  let S : Ω → ℤ → ℝ := fun ω s => ξ s ω
  let Z : ℤ → Ω → ℝ := fun s => ((hξ s).toLp (ξ s) : Ω → ℝ)
  have hs := (Paper1Revision29.innovation_filter_L2 P (fun s => (hξ s).toLp (ξ s)) ψ K hψ hK t).2
  let g : (ℤ → ℝ) → ℝ := fun y => limUnder atTop (fun n : ℕ => ∑ j ∈ Finset.range n, ψ j*y (t-(j:ℤ)))
  refine ⟨g, ?_, ?_⟩
  · have hsm (n : ℕ) : StronglyMeasurable (fun y : ℤ → ℝ => ∑ j ∈ Finset.range n, ψ j*y (t-(j:ℤ))) :=
      Measurable.stronglyMeasurable (by fun_prop)
    exact (StronglyMeasurable.limUnder hsm).measurable
  · have hall : ∀ᵐ ω ∂P, ∀ s : ℤ, ((hξ s).toLp (ξ s) : Ω → ℝ) ω = ξ s ω :=
      ae_all_iff.mpr fun s => (hξ s).coeFn_toLp
    filter_upwards [hs, hall] with ω h1 h2
    have h3 := h1.tendsto_sum_nat
    simp only [h2] at h3
    exact h3.limUnder_eq.symm

/-- If the flow shocks are independent of another random element, so is the pricing-error process. -/
theorem StationaryPath.indep_of_shocks {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
    {w r : ι → ℝ} {a k D b m : ℝ} {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ}
    (h : StationaryPath P s w r a k D ξ H x u) {v : ℝ≥0}
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m) {Y : Type*} [MeasurableSpace Y] (N : Ω → Y)
    (hN : IndepFun (fun ω t => ξ t ω) N P) : IndepFun (fun ω t => x t ω) N P := by
  have hψ : Summable (fun j => ‖(k/D)*ψ j‖) := by
    simp only [norm_mul]; exact hst.response.mul_left _
  choose g hg hgx using filter_factor P ξ (shock_memLp hlaw) _ (shock_norm hlaw) (fun j => (k/D)*ψ j) hψ
  have hG : Measurable (fun (y : ℤ → ℝ) (t : ℤ) => g t y) := measurable_pi_iff.mpr hg
  have h1 : IndepFun (fun ω t => g t (fun s => ξ s ω)) N P := hN.comp hG measurable_id
  refine h1.congr ?_ (EventuallyEq.refl _ _)
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ, g t (fun s => ξ s ω) = x t ω := ae_all_iff.mpr fun t => by
    filter_upwards [hgx t, h.eq_filter (shock_memLp hlaw) _ (shock_norm hlaw) hroot hD hDr hb1 hr hst t]
      with ω h1 h2
    rw [h2, h1]
  filter_upwards [hall] with ω hω
  exact funext hω

/-- **The pricing-error record and an independent observation have a product law.** For Main Theorem 7.4(ii) take
the observation to be the path of the fundamental: its law then does not depend on the population. -/
theorem StationaryPath.record_pair_law {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
    {w r : ι → ℝ} {a k D b m : ℝ} {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ}
    (h : StationaryPath P s w r a k D ξ H x u) {v : ℝ≥0} (hv : 0 < v)
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (hind : iIndepFun ξ P)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m) {Y : Type*} [MeasurableSpace Y] (N : Ω → Y)
    (hNm : AEMeasurable N P) (hN : IndepFun (fun ω t => ξ t ω) N P) (n : ℕ) (offset : ℤ) :
    P.map (fun ω => (WithLp.toLp 2 (fun i : Fin n => x (offset+i.val) ω), N ω)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ ((k/D)^2*v)))).prod (P.map N) := by
  have hx := h.indep_of_shocks hlaw hroot hD hDr hb1 hr hst N hN
  let rec' : (ℤ → ℝ) → EuclideanSpace ℝ (Fin n) := fun y => WithLp.toLp 2 (fun i : Fin n => y (offset+i.val))
  have hrec : Measurable rec' := by
    apply (WithLp.measurable_toLp 2 _).comp
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hI : IndepFun (fun ω => WithLp.toLp 2 (fun i : Fin n => x (offset+i.val) ω)) N P :=
    hx.comp hrec measurable_id
  have hxm : AEMeasurable (fun ω => WithLp.toLp 2 (fun i : Fin n => x (offset+i.val) ω)) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => (h.memx _).aestronglyMeasurable.aemeasurable)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hxm hNm).mp hI,
    h.error_record_law hv hlaw hind hroot hk hD hDr hb1 hr hst n offset]

/-- **The law of the price record of a stationary equilibrium.** With i.i.d. Gaussian news about the fundamental,
independent of the flow shocks, `n` consecutive returns `(F_t - F_{t-1}) + (x_t - x_{t-1})` are centered Gaussian
with the covariance section used in Main Theorem 7.4. -/
theorem StationaryPath.price_record_law {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι}
    {w r : ι → ℝ} {a k D b m : ℝ} {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ}
    (h : StationaryPath P s w r a k D ξ H x u) {v vF : ℝ≥0} (hv : 0 < v) (hvF : 0 < vF)
    (hlaw : ∀ t, HasLaw (ξ t) (gaussianReal 0 v) P) (hind : iIndepFun ξ P)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (populationTap s w r D a k) ψ m)
    (news : ℤ → Ω → ℝ) (hnews : ∀ t, HasLaw (news t) (gaussianReal 0 vF) P) (hnind : iIndepFun news P)
    (hcross : IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P) (n : ℕ) (offset : ℤ) :
    P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => observedReturn x news (offset+i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (observedReturnCovariance (innovationCovariance ψ ((k/D)^2*v)) vF)) := by
  have hψ : Summable (fun j => ‖(k/D)*ψ j‖) := by
    simp only [norm_mul]; exact hst.response.mul_left _
  have hpos := (causal_record_spectral_margins (populationTap s w r D a k) ψ n 0 m ((k/D)^2*v) vF hst.pos
    (by have : (0:ℝ) < v := hv
        have := div_ne_zero hk hD
        positivity) hvF hst.summable hst.response hst.budget hst.zero hst.step).2.1
  have hx := h.indep_of_shocks hlaw hroot hD hDr hb1 hr hst _ hcross
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ, x t ω = _ := ae_all_iff.mpr fun t =>
    h.eq_filter (shock_memLp hlaw) _ (shock_norm hlaw) hroot hD hDr hb1 hr hst t
  have hlawF := actual_observed_return_gaussian_law P (fun t => (shock_memLp hlaw t).toLp (ξ t)) v vF
    (lp_shock_indep hlaw hind) (lp_shock_law hlaw) (fun j => (k/D)*ψ j) hψ news hnind hnews n offset
    (by rw [innovationCovariance_scale]; exact hpos.posSemidef)
    (by refine (hx.congr ?_ (EventuallyEq.refl _ _)).symm
        filter_upwards [hall] with ω hω
        exact funext hω)
  rw [innovationCovariance_scale] at hlawF
  rw [← hlawF]
  apply Measure.map_congr
  filter_upwards [hall] with ω hω
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  simp only [observedReturn, Pi.add_apply, Pi.sub_apply, hω]

/-- The class bounds of Main Theorem 7.4 give stable taps. -/
theorem stableTaps_of_class {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a t c b μ f U m D : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1) (hμ : 0 < μ) (hf : a+t < f)
    (hfμ : b+μ ≤ f) (hU : 0 ≤ U) (hm : 0 < m) (hD : D ∈ Icc f 1) (hUw : (∑ i ∈ s, w i) ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hbud : a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m) (ψ : ℕ → ℝ)
    (h0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), populationTap s w r D a (dealerImpact a t c D) k*ψ (j-k)) :
    StableTaps (populationTap s w r D a (dealerImpact a t c D)) ψ m := by
  have hD0 : 0 < D := by linarith [hD.1]
  have hk : 0 < dealerImpact a t c D := mul_pos hD0
    (div_pos hc (ht.trans_le (dealer_den_band a t f D ha ht hf hD).1))
  have hgeo := finite_population_uniform_taps s w r a t c b μ f D U ha ht hc hb hμ hf hfμ hD hUw hw hr
  obtain ⟨ρ, hρ, henv⟩ := uniform_population_inverse_envelope a t c b μ f U m ha ht hc hb hb1 hμ hf hfμ hU hm
  have hψ := henv s w r D ψ hD hUw hw hr hbud h0 hrec
  refine ⟨hm, ?_, ?_, ?_, h0, hrec⟩
  · exact ((summable_geometric_of_lt_one hb hb1).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hgeo
  · rw [finite_population_ar_budget s w r a D _ b hD0 ha (by linarith [hD.1]) hk.le hb1
      (by linarith [hD.1]) hw hr]
    exact hbud
  · exact (summable_geometric_of_lt_one (hb.trans hρ.1.le) hρ.2).of_nonneg_of_le (fun _ => norm_nonneg _) hψ

end Price

end Paper1Revision82
