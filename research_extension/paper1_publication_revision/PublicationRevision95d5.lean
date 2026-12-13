import Mathlib.Analysis.InnerProductSpace.l2Space
import PublicationRevision95d4

/-!
# Paper 1, Revision 95D, part 5: smoothing and autocorrelations; Proposition T17.1(i) and (ii)

* `autocorrelation_mono`: if the response of the price to its shocks is nonnegative and convex, adding nonnegative
  feedback does not lower the first autocorrelation of an exponentially smoothed price.
* `appendix_T17_1_gain`, `appendix_T17_1_i`, `appendix_T17_1_i_equality`, `appendix_T17_1_ii`: the loop gain, its
  root and the rate at which a shock dies out.
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap)

/-! ### Autocorrelations -/

section Autocorrelation

/-- The covariance at lag `k` of the filter `h` of shocks with unit variance. -/
noncomputable def acov (h : ℕ → ℝ) (k : ℕ) : ℝ := ∑' m, h m*h (m+k)

theorem summable_shift_mul {h g : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (hg : Summable fun m => ‖g m‖) (k : ℕ) :
    Summable fun m => h m*g (m+k) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ m, ‖g m‖ ≤ C := ⟨∑' m, ‖g m‖, fun m => hg.le_tsum m fun _ _ => norm_nonneg _⟩
  refine Summable.of_norm_bounded (hh.mul_right C) fun m => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem convexSeq_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m-2*f (m+1)+f (m+2)) (k j : ℕ) (hjk : j ≤ k) :
    2*f k ≤ f (k+j)+f (k-j) := by
  have hd : Monotone fun n => f (n+1)-f n := monotone_nat_of_le_succ fun n => by
    have := hf n; linarith [show f (n+1+1) = f (n+2) from rfl]
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f (k-(j+1)+1)-f (k-(j+1)) ≤ f (k+j+1)-f (k+j) := hd (by omega)
    rw [show k-(j+1)+1 = k-j by omega] at h2
    rw [show k+(j+1) = k+j+1 by ring]
    linarith

variable {ψ : ℕ → ℝ}

theorem acov_nonneg {h : ℕ → ℝ} (h0 : ∀ m, 0 ≤ h m) (k : ℕ) : 0 ≤ acov h k :=
  tsum_nonneg fun _ => mul_nonneg (h0 _) (h0 _)

/-- The covariances of a filter are at most its variance. -/
theorem acov_le_zero {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (k : ℕ) : |acov h k| ≤ acov h 0 := by
  have s0 := summable_shift_mul hh hh 0
  have sk := summable_shift_mul hh hh k
  have s1 : Summable fun m => h (m+k)*h (m+k) := by simpa using (summable_nat_add_iff k).mpr s0
  have h1 : ∑' m, h (m+k)*h (m+k) ≤ acov h 0 := by
    unfold acov
    rw [← s0.sum_add_tsum_nat_add k]
    simp only [add_zero]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h2 (s : ℝ) (hs : s = 1 ∨ s = -1) : s*acov h k ≤ acov h 0 := by
    have h3 : 2*(s*acov h k) ≤ acov h 0+∑' m, h (m+k)*h (m+k) := by
      unfold acov
      rw [← tsum_mul_left, ← tsum_mul_left, ← s0.tsum_add s1]
      refine ((sk.mul_left s).mul_left 2).tsum_le_tsum (fun m => ?_) (s0.add s1)
      have := sq_nonneg (h m-s*h (m+k))
      rcases hs with rfl | rfl <;> simp only [add_zero] <;> nlinarith
    linarith
  rw [abs_le]
  constructor
  · have := h2 (-1) (Or.inr rfl); linarith
  · have := h2 1 (Or.inl rfl); linarith

/-- For a nonnegative convex response the covariances satisfy `2 R(j) R(k) ≤ R(0) (R(j+k) + R(|j-k|))`. -/
theorem acov_convex (hs : Summable fun m => ‖ψ m‖) (h0 : ∀ m, 0 ≤ ψ m) (hc : ∀ m, 0 ≤ ψ m-2*ψ (m+1)+ψ (m+2))
    (j k : ℕ) : 2*acov ψ k*acov ψ j ≤ acov ψ 0*(acov ψ (j+k)+acov ψ ((j:ℤ)-k).natAbs) := by
  have key (j k : ℕ) (hjk : j ≤ k) : 2*acov ψ k ≤ acov ψ (k+j)+acov ψ (k-j) := by
    unfold acov
    rw [← tsum_mul_left, ← (summable_shift_mul hs hs _).tsum_add (summable_shift_mul hs hs _)]
    refine ((summable_shift_mul hs hs k).mul_left 2).tsum_le_tsum (fun m => ?_)
      ((summable_shift_mul hs hs _).add (summable_shift_mul hs hs _))
    have h1 := convexSeq_le hc (m+k) j (by omega)
    rw [show m+(k+j) = m+k+j by ring, show m+(k-j) = m+k-j by omega]
    nlinarith [mul_le_mul_of_nonneg_left h1 (h0 m)]
  have hle (k : ℕ) : acov ψ k ≤ acov ψ 0 := (le_abs_self _).trans (acov_le_zero hs k)
  have hnn := acov_nonneg h0
  rcases le_total j k with h | h
  · rw [show ((j:ℤ)-k).natAbs = k-j by omega, show j+k = k+j by ring]
    calc _ ≤ acov ψ 0*(2*acov ψ k) := by nlinarith [hle j, hnn k, hnn j]
      _ ≤ _ := mul_le_mul_of_nonneg_left (key j k h) (hnn 0)
  · rw [show ((j:ℤ)-k).natAbs = j-k by omega]
    calc _ ≤ acov ψ 0*(2*acov ψ j) := by nlinarith [hle k, hnn k, hnn j]
      _ ≤ _ := mul_le_mul_of_nonneg_left (key k j h) (hnn 0)

/-- A space with orthonormal shocks on the whole time line. -/
theorem whiteNoise_exists : ∃ e : ℤ → lp (fun _ : ℤ => ℝ) 2, WhiteNoise e 1 := by
  refine ⟨fun t => lp.single 2 t (1:ℝ), fun s t => ?_⟩
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem inner_filt_natAbs {e : ℤ → E} {v : ℝ} (he : WhiteNoise e v) {h : ℕ → ℝ} (hh : Summable fun m => ‖h m‖)
    (s t : ℤ) : inner ℝ (filt e h s) (filt e h t) = v*acov h (t-s).natAbs := by
  rcases le_total s t with hst | hst
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hst)
    rw [hk, show t = s+k by omega, inner_filt he hh hh]; rfl
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hst)
    rw [show t-s = -(k:ℤ) by omega, show s = t+k by omega, real_inner_comm, inner_filt he hh hh, Int.natAbs_neg]; rfl

/-- **Averaging with nonnegative weights.** If the covariances `C` of a filter satisfy
`2 C(k) C(j) ≤ C(0) (C(j+k) + C(|j-k|))` for every `j`, then every average of it with nonnegative weights has an
autocorrelation at lag `k` at least as large. -/
theorem acov_average {h p : ℕ → ℝ} (hh : Summable fun m => ‖h m‖) (hp : Summable fun m => ‖p m‖)
    (hp0 : ∀ m, 0 ≤ p m) (k : ℕ)
    (hC : ∀ j : ℕ, 2*acov h k*acov h j ≤ acov h 0*(acov h (j+k)+acov h ((j:ℤ)-k).natAbs)) :
    acov h k*acov (conv p h) 0 ≤ acov h 0*acov (conv p h) k := by
  obtain ⟨e, he⟩ := whiteNoise_exists
  let X := filt e h
  let W := filt e (conv p h)
  have hph := conv_summable hp hh
  have hXB := filt_norm_le he.norm_le hh
  have hWX (t : ℤ) : W t = filt X p t := filt_conv he.norm_le hh hp t
  let B : ℕ → lp (fun _ : ℤ => ℝ) 2 := fun l =>
    (acov h 0) • (X ((k:ℤ)-l)+X (-(k:ℤ)-l))-(2*acov h k) • X (0-l)
  have hXs (t : ℤ) : Summable fun l : ℕ => p l • X (t-l) := filt_summable hXB hp t
  have hB : ∑' l, p l • B l = (acov h 0) • (W k+W (-(k:ℤ)))-(2*acov h k) • W 0 := by
    have h1 : (fun l => p l • B l) = fun l => ((acov h 0) • (p l • X ((k:ℤ)-l))+(acov h 0) • (p l • X (-(k:ℤ)-l)))-
        (2*acov h k) • (p l • X (0-l)) := by
      funext l; simp only [B]; module
    rw [h1, (((hXs _).const_smul _).add ((hXs _).const_smul _)).tsum_sub ((hXs _).const_smul _),
      ((hXs _).const_smul _).tsum_add ((hXs _).const_smul _), (hXs _).tsum_const_smul, (hXs _).tsum_const_smul,
      (hXs _).tsum_const_smul, hWX, hWX, hWX, smul_add]
    rfl
  obtain ⟨CB, hCB⟩ : ∃ CB, ∀ l, ‖B l‖ ≤ CB := by
    refine ⟨‖acov h 0‖*(((∑' m, ‖h m‖)*Real.sqrt 1)+(∑' m, ‖h m‖)*Real.sqrt 1)+‖2*acov h k‖*((∑' m, ‖h m‖)*
      Real.sqrt 1), fun l => ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hXB _) (hXB _))) (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hXB _) (norm_nonneg _)
  have hin (l l' : ℕ) : 0 ≤ inner ℝ (X (0-l)) (B l') := by
    simp only [B, inner_sub_right, inner_smul_right, inner_add_right, X, inner_filt_natAbs he hh, one_mul]
    set j := ((0:ℤ)-l'-(0-l)).natAbs
    have h1 := hC j
    have h2 : acov h ((k:ℤ)-l'-(0-l)).natAbs+acov h (-(k:ℤ)-l'-(0-l)).natAbs =
        acov h (j+k)+acov h ((j:ℤ)-k).natAbs := by
      rcases le_total ((0:ℤ)-l'-(0-l)) 0 with h3 | h3
      · rw [add_comm]; congr 2 <;> omega
      · congr 2 <;> omega
    rw [h2]; linarith
  have h1 := inner_tsum_nonneg (A := fun l => X (0-l)) (B := B) (fun l => hXB _) hCB hp hp0 hin
  rw [hB, show (∑' l, p l • X (0-l)) = W 0 from (hWX 0).symm] at h1
  simp only [inner_sub_right, inner_smul_right, inner_add_right, W, inner_filt_natAbs he hph, one_mul, sub_zero,
    sub_self, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast] at h1
  linarith

/-- The geometric weights of the exponential filter with memory rate `r`. -/
noncomputable def expWeights (r : ℝ) (n : ℕ) : ℝ := (1-r)*r^n

theorem expWeights_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun m => ‖expWeights r m‖ := by
  have : (fun m => ‖expWeights r m‖) = fun m => (1-r)*r^m := by
    funext m; unfold expWeights
    exact Real.norm_of_nonneg (mul_nonneg (by linarith) (pow_nonneg h0 _))
  rw [this]; exact (summable_geometric_of_lt_one h0 h1).mul_left _

theorem conv_comm (f g : ℕ → ℝ) : conv f g = conv g f := mk_injective (by rw [mk_conv, mk_conv, mul_comm])

theorem conv_assoc (f g h : ℕ → ℝ) : conv f (conv g h) = conv (conv f g) h :=
  mk_injective (by simp only [mk_conv, mul_assoc])

theorem expSmooth_step (r : ℝ) (ψ : ℕ → ℝ) (n : ℕ) :
    conv (expWeights r) ψ (n+1) = r*conv (expWeights r) ψ n+(1-r)*ψ (n+1) := by
  unfold conv
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right]; unfold expWeights; ring
  · unfold expWeights; simp

theorem expSmooth_zero (r : ℝ) (ψ : ℕ → ℝ) : conv (expWeights r) ψ 0 = (1-r)*ψ 0 := by
  simp [conv, expWeights]

/-- The covariances of the smoothed price: `(1 + r²) C(j) - r (C(j+1) + C(|j-1|)) = (1-r)² R(j)`. -/
theorem acov_expSmooth {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hs : Summable fun m => ‖ψ m‖) (j : ℕ) :
    let C := acov (conv (expWeights r) ψ)
    (1+r^2)*C j-r*(C (j+1)+C ((j:ℤ)-1).natAbs) = (1-r)^2*acov ψ j := by
  intro C
  obtain ⟨e, he⟩ := whiteNoise_exists
  set h := conv (expWeights r) ψ
  have hh : Summable fun m => ‖h m‖ := conv_summable (expWeights_summable h0 h1) hs
  have hstep (t : ℤ) : filt e h t = r • filt e h (t-1)+(1-r) • filt e ψ t := by
    have s1 := filt_summable he.norm_le hh t
    have s2 := filt_summable he.norm_le hh (t-1)
    have s3 := filt_summable he.norm_le hs t
    have e1 : filt e h t = h 0 • e t+∑' m : ℕ, h (m+1) • e (t-1-m) := by
      unfold filt; rw [s1.tsum_eq_zero_add]
      simp only [Nat.cast_zero, sub_zero]
      congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; omega
    have e2 : filt e ψ t = ψ 0 • e t+∑' m : ℕ, ψ (m+1) • e (t-1-m) := by
      unfold filt; rw [s3.tsum_eq_zero_add]
      simp only [Nat.cast_zero, sub_zero]
      congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; omega
    have s3' : Summable fun m : ℕ => ψ (m+1) • e (t-1-m) := by
      have := (summable_nat_add_iff 1).mpr s3
      refine this.congr fun m => ?_; congr 2; push_cast; omega
    have e3 : ∑' m : ℕ, h (m+1) • e (t-1-m) = r • filt e h (t-1)+(1-r) • ∑' m : ℕ, ψ (m+1) • e (t-1-m) := by
      unfold filt
      rw [← s2.tsum_const_smul, ← s3'.tsum_const_smul, ← (s2.const_smul r).tsum_add (s3'.const_smul (1-r))]
      refine tsum_congr fun m => ?_
      rw [show h (m+1) = r*h m+(1-r)*ψ (m+1) from expSmooth_step r ψ m]; module
    rw [e1, e3, e2, show h 0 = (1-r)*ψ 0 from expSmooth_zero r ψ]; module
  have hX (t : ℤ) : filt e h t-r • filt e h (t-1) = (1-r) • filt e ψ t := by rw [hstep t]; abel
  have hi : inner ℝ (filt e h 0-r • filt e h (0-1)) (filt e h j-r • filt e h (j-1)) =
      (1-r)^2*acov ψ j := by
    rw [hX, hX, inner_smul_left, inner_smul_right, inner_filt_natAbs he hs]
    simp only [conj_trivial, one_mul, sub_zero, Int.natAbs_natCast]; ring
  rw [← hi]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    inner_filt_natAbs he hh, one_mul, sub_zero, Int.natAbs_natCast]
  rw [show ((j:ℤ)-1-(0-1)).natAbs = j by omega, show ((j:ℤ)-(0-1)).natAbs = j+1 by omega]
  simp only [C]; ring

/-- **More positive feedback, more persistence of the smoothed price.** `ψ` is a nonnegative convex response and `p`
nonnegative weights. The first autocorrelation of the exponentially smoothed price does not fall when the response
becomes `p * ψ`. -/
theorem autocorrelation_mono {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hs : Summable fun m => ‖ψ m‖) (hψ0 : ∀ m, 0 ≤ ψ m)
    (hc : ∀ m, 0 ≤ ψ m-2*ψ (m+1)+ψ (m+2)) {p : ℕ → ℝ} (hp : Summable fun m => ‖p m‖) (hp0 : ∀ m, 0 ≤ p m) :
    acov (conv (expWeights r) ψ) 1*acov (conv (expWeights r) (conv p ψ)) 0 ≤
      acov (conv (expWeights r) ψ) 0*acov (conv (expWeights r) (conv p ψ)) 1 := by
  have hw := expWeights_summable h0 h1
  have hw0 (m : ℕ) : 0 ≤ expWeights r m := mul_nonneg (by linarith) (pow_nonneg h0 _)
  have hh := conv_summable hw hs
  rw [show conv (expWeights r) (conv p ψ) = conv p (conv (expWeights r) ψ) by
    rw [conv_assoc, conv_comm (expWeights r) p, ← conv_assoc]]
  refine acov_average hh hp hp0 1 fun j => ?_
  rcases h0.eq_or_lt with rfl | hr
  · have : conv (expWeights 0) ψ = ψ := by
      funext n
      cases n with
      | zero => rw [expSmooth_zero]; ring
      | succ n => rw [expSmooth_step]; ring
    rw [this]; exact acov_convex hs hψ0 hc j 1
  · have hsm := acov_average hs hw hw0 j fun i => acov_convex hs hψ0 hc i j
    have ej := acov_expSmooth h0 h1 hs j
    have e0 := acov_expSmooth h0 h1 hs 0
    set C := acov (conv (expWeights r) ψ)
    dsimp only at ej e0
    rw [show ((0:ℕ):ℤ)-1 = -1 by norm_num, show (-1:ℤ).natAbs = 1 by rfl, zero_add] at e0
    have hpos : 0 < (1-r)^2 := by have : 0 < 1-r := by linarith
                                  positivity
    have h2 : r*(C 0*(C (j+1)+C ((j:ℤ)-1).natAbs)-2*C 1*C j) = (1-r)^2*(acov ψ 0*C j-acov ψ j*C 0) := by
      linear_combination C j*e0-C 0*ej
    have h3 : 0 ≤ r*(C 0*(C (j+1)+C ((j:ℤ)-1).natAbs)-2*C 1*C j) := by
      rw [h2]; exact mul_nonneg hpos.le (by linarith)
    have h4 := nonneg_of_mul_nonneg_right h3 hr
    push_cast; linarith

end Autocorrelation

/-! ### Proposition T17.1(i) and (ii) -/

section Aggregation

variable {ι : Type*} [Fintype ι]

/-- The loop gain `G(z) = a/z + κ ∑_i q_i (1-r_i)/(z-r_i)`. -/
noncomputable def gainAt (a κ : ℝ) (q r : ι → ℝ) (z : ℝ) : ℝ := a/z+κ*∑ i, q i*((1-r i)/(z-r i))

/-- The autoregressive coefficients of the minute economy; `minuteTap j` is the printed `c_{j+1}`. -/
noncomputable def minuteTap (a κ : ℝ) (q r : ι → ℝ) : ℕ → ℝ := passiveAR Finset.univ (fun i => q i*(1-r i)) r a κ

/-- The impulse response of the minute economy. -/
noncomputable def minuteResponse (a κ : ℝ) (q r : ι → ℝ) : ℕ → ℝ := causalInverse (minuteTap a κ q r)

/-- The hypotheses of Section T17 on the economy. -/
structure MinuteEconomy (a κ : ℝ) (q r : ι → ℝ) : Prop where
  carry : 0 ≤ a
  weight : ∀ i, 0 < κ*q i
  memory : ∀ i, r i ∈ Ico (0:ℝ) 1
  budget : a+κ*∑ i, q i < 1

theorem minuteTap_eq_unit (a κ : ℝ) (q r : ι → ℝ) :
    minuteTap a κ q r = passiveAR Finset.univ (fun i => κ*q i*(1-r i)) r a 1 := by
  funext j; unfold minuteTap passiveAR kernelTap
  rw [one_mul, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable [Nonempty ι]

/-- The largest memory rate. -/
noncomputable def rmax (r : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty r

omit [Fintype ι] [Nonempty ι] in
theorem le_rmax [Fintype ι] [Nonempty ι] (r : ι → ℝ) (i : ι) : r i ≤ rmax r := Finset.le_sup' r (Finset.mem_univ i)

theorem rmax_attained (r : ι → ℝ) : ∃ i, rmax r = r i := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r; exact ⟨i, h⟩

variable {a κ : ℝ} {q r : ι → ℝ}

theorem MinuteEconomy.rmax_mem (h : MinuteEconomy a κ q r) : rmax r ∈ Ico (0:ℝ) 1 := by
  obtain ⟨i, hi⟩ := rmax_attained r; rw [hi]; exact h.memory i

theorem MinuteEconomy.tap_nonneg (h : MinuteEconomy a κ q r) (j : ℕ) : 0 ≤ minuteTap a κ q r j := by
  unfold minuteTap passiveAR kernelTap
  have h1 : κ*∑ i, q i*(1-r i)*r i^j = ∑ i, (κ*q i)*((1-r i)*r i^j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  refine add_nonneg (by split_ifs; exacts [h.carry, le_rfl]) (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg (h.weight i).le (mul_nonneg (by linarith [(h.memory i).2]) (pow_nonneg (h.memory i).1 _))

theorem MinuteEconomy.tap_zero_pos (h : MinuteEconomy a κ q r) : 0 < minuteTap a κ q r 0 := by
  unfold minuteTap passiveAR kernelTap
  have h1 : κ*∑ i, q i*(1-r i)*r i^0 = ∑ i, (κ*q i)*(1-r i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  exact add_pos_of_nonneg_of_pos (by simpa using h.carry) (Finset.sum_pos (fun i _ =>
    mul_pos (h.weight i) (by linarith [(h.memory i).2])) Finset.univ_nonempty)

/-- The loop gain is `∑_{j ≥ 1} c_j z^{-j}`, and `G(1) = S`. -/
theorem appendix_T17_1_gain (h : MinuteEconomy a κ q r) :
    (∀ z, rmax r < z → HasSum (fun j => minuteTap a κ q r j/z^(j+1)) (gainAt a κ q r z)) ∧
      gainAt a κ q r 1 = a+κ*∑ i, q i := by
  constructor
  · intro z hz
    have hz0 : 0 < z := h.rmax_mem.1.trans_lt hz
    have h1 : HasSum (fun j : ℕ => (if j = 0 then a else 0)/z^(j+1)) (a/z) := by
      have := hasSum_ite_eq (0:ℕ) (a/z)
      refine this.congr_fun fun j => ?_
      by_cases hj : j = 0 <;> simp [hj]
    have h2 (i : ι) : HasSum (fun j : ℕ => κ*(q i*(1-r i))*(r i^j/z^(j+1))) (κ*(q i*((1-r i)/(z-r i)))) := by
      have hri : r i < z := (le_rmax r i).trans_lt hz
      have hg := hasSum_geometric_of_lt_one (div_nonneg (h.memory i).1 hz0.le) ((div_lt_one hz0).mpr hri)
      have hg2 := hg.mul_left (κ*(q i*(1-r i))*z⁻¹)
      have hne : z-r i ≠ 0 := by linarith
      convert hg2 using 1
      · funext j; rw [div_pow, pow_succ]; field_simp
      · field_simp
    have h3 := h1.add (hasSum_sum fun i (_ : i ∈ Finset.univ) => h2 i)
    convert h3 using 1
    · funext j
      unfold minuteTap passiveAR kernelTap
      rw [add_div, Finset.mul_sum, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    · unfold gainAt; rw [Finset.mul_sum]
  · unfold gainAt
    rw [div_one]; congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [div_self (by linarith [(h.memory i).2]), mul_one]

theorem MinuteEconomy.gain_strictAnti (h : MinuteEconomy a κ q r) : StrictAntiOn (gainAt a κ q r) (Ioi (rmax r)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := h.rmax_mem.1.trans_lt hx
  unfold gainAt
  rw [Finset.mul_sum, Finset.mul_sum]
  refine add_lt_add_of_le_of_lt (div_le_div_of_nonneg_left h.carry hx0 hxy.le)
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_)
  have h1 : r i < x := (le_rmax r i).trans_lt hx
  rw [← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (by linarith [(h.memory i).2]) (by linarith) (by linarith))
    (h.weight i)

theorem MinuteEconomy.gain_continuousOn (h : MinuteEconomy a κ q r) :
    ContinuousOn (gainAt a κ q r) (Ioi (rmax r)) := by
  unfold gainAt
  refine ContinuousOn.add (continuousOn_const.div continuousOn_id fun z hz => (h.rmax_mem.1.trans_lt hz).ne')
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_)))
  have : r i < z := (le_rmax r i).trans_lt hz
  change z-r i ≠ 0; linarith

/-- **Proposition T17.1(i).** The equation `G(z) = 1` has exactly one root in `(r_max, 1)`, and
`max(S, r_max) ≤ ρ ≤ 1 - (1 - S)(1 - r_max)`. -/
theorem appendix_T17_1_i (h : MinuteEconomy a κ q r) :
    ∃ ρ ∈ Ioo (rmax r) 1, gainAt a κ q r ρ = 1 ∧ (∀ z ∈ Ioo (rmax r) 1, gainAt a κ q r z = 1 → z = ρ) ∧
      max (a+κ*∑ i, q i) (rmax r) ≤ ρ ∧ ρ ≤ 1-(1-(a+κ*∑ i, q i))*(1-rmax r) := by
  obtain ⟨i, hi⟩ := rmax_attained r
  have hR := h.rmax_mem
  set c := κ*q i*(1-r i)
  have hc : 0 < c := mul_pos (h.weight i) (by linarith [(h.memory i).2])
  set z1 := rmax r+min c ((1-rmax r)/2)
  have hm : 0 < min c ((1-rmax r)/2) := lt_min hc (by linarith [hR.2])
  have hz1 : rmax r < z1 := by simp only [z1]; linarith
  have hz2 : z1 < 1 := by
    have := min_le_right c ((1-rmax r)/2)
    simp only [z1]; linarith [hR.2]
  have hz0 : 0 < z1 := hR.1.trans_lt hz1
  have hg1 : 1 ≤ gainAt a κ q r z1 := by
    have h1 : 1 ≤ κ*(q i*((1-r i)/(z1-r i))) := by
      have h2 : 0 < z1-r i := by rw [← hi]; linarith
      rw [show κ*(q i*((1-r i)/(z1-r i))) = c/(z1-r i) by simp only [c]; ring, le_div_iff₀ h2, one_mul]
      have := min_le_left c ((1-rmax r)/2)
      simp only [z1]; rw [hi] at this ⊢; linarith
    have h3 : κ*(q i*((1-r i)/(z1-r i))) ≤ ∑ j, κ*(q j*((1-r j)/(z1-r j))) :=
      Finset.single_le_sum (f := fun j => κ*(q j*((1-r j)/(z1-r j)))) (fun j _ => by
        have : r j < z1 := (le_rmax r j).trans_lt hz1
        rw [← mul_assoc]
        exact mul_nonneg (h.weight j).le (div_nonneg (by linarith [(h.memory j).2]) (by linarith)))
        (Finset.mem_univ i)
    unfold gainAt
    rw [Finset.mul_sum]
    have := div_nonneg h.carry hz0.le
    linarith
  have hg2 : gainAt a κ q r 1 < 1 := by rw [(appendix_T17_1_gain h).2]; exact h.budget
  obtain ⟨ρ, hρ, hρ1⟩ := intermediate_value_Icc' hz2.le (h.gain_continuousOn.mono fun z hz => hz1.trans_le hz.1)
    ⟨hg2.le, hg1⟩
  have hρ2 : ρ < 1 := lt_of_le_of_ne hρ.2 fun h' => by rw [h'] at hρ1; linarith
  have hρR : rmax r < ρ := hz1.trans_le hρ.1
  have hρ0 : 0 < ρ := hR.1.trans_lt hρR
  refine ⟨ρ, ⟨hρR, hρ2⟩, hρ1, fun z hz hz' =>
    h.gain_strictAnti.injOn hz.1 hρR (hz'.trans hρ1.symm), max_le ?_ hρR.le, ?_⟩
  all_goals
    have key (f : ι → ℝ) (c' : ℝ) : κ*∑ i, q i*f i = ∑ i, κ*q i*f i ∧ (κ*∑ i, q i)*c' = ∑ i, κ*q i*c' := by
      constructor
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum, Finset.sum_mul]
  · have h1 : (a+κ*∑ i, q i)/ρ ≤ 1 := by
      rw [← hρ1]; unfold gainAt
      rw [add_div, (key (fun i => (1-r i)/(ρ-r i)) 0).1, div_eq_mul_inv (κ*∑ i, q i), (key 0 ρ⁻¹).2]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.weight i).le)
      have h2 : 0 < ρ-r i := by linarith [le_rmax r i]
      rw [inv_eq_one_div, div_le_div_iff₀ hρ0 h2]
      nlinarith [(h.memory i).1]
    rwa [div_le_one hρ0] at h1
  · have hd : 0 < ρ-rmax r := by linarith
    have h1 : gainAt a κ q r ρ ≤ (a+κ*∑ i, q i)*((1-rmax r)/(ρ-rmax r)) := by
      unfold gainAt
      rw [add_mul, (key (fun i => (1-r i)/(ρ-r i)) 0).1, (key 0 _).2]
      refine add_le_add ?_ (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.weight i).le)
      · rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ h.carry
        rw [div_le_div_iff₀ hρ0 hd]; nlinarith [hR.1]
      · have h2 : 0 < ρ-r i := by linarith [le_rmax r i]
        rw [div_le_div_iff₀ h2 hd]; nlinarith [le_rmax r i]
    rw [hρ1, mul_div_assoc', le_div_iff₀ hd] at h1
    linarith

/-- **Proposition T17.1(i), equality.** With `a = 0` and one memory rate the root is `1 - (1 - S)(1 - r)`. -/
theorem appendix_T17_1_i_equality (_h : MinuteEconomy a κ q r) (ha : a = 0) (r0 : ℝ) (hr : ∀ i, r i = r0) (ρ : ℝ)
    (hρ : ρ ∈ Ioo (rmax r) 1) (hG : gainAt a κ q r ρ = 1) :
    ρ = 1-(1-(a+κ*∑ i, q i))*(1-rmax r) ∧ 1-ρ = (1-(a+κ*∑ i, q i))*(1-r0) := by
  have hR : rmax r = r0 := by obtain ⟨i, hi⟩ := rmax_attained r; rw [hi, hr]
  have h1 : gainAt a κ q r ρ = (κ*∑ i, q i)*((1-r0)/(ρ-r0)) := by
    unfold gainAt
    rw [ha, zero_div, zero_add, mul_assoc, Finset.sum_mul]
    simp only [hr]
  rw [hG] at h1
  have hd : ρ-r0 ≠ 0 := by rw [← hR]; have := hρ.1; intro h'; linarith
  field_simp at h1
  rw [hR, ha]
  constructor <;> linarith

theorem MinuteEconomy.hankel (h : MinuteEconomy a κ q r) (m : ℕ) (s t : ℝ) :
    0 ≤ s^2*minuteResponse a κ q r m+2*s*t*minuteResponse a κ q r (m+1)+t^2*minuteResponse a κ q r (m+2) := by
  unfold minuteResponse
  rw [minuteTap_eq_unit]
  exact hankel_nonneg a _ r h.carry (fun i => mul_nonneg (h.weight i).le (by linarith [(h.memory i).2]))
    (fun i => (h.memory i).1) m s t

theorem MinuteEconomy.response_pos (h : MinuteEconomy a κ q r) (m : ℕ) : 0 < minuteResponse a κ q r m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    unfold minuteResponse
    cases m with
    | zero => rw [causalInverse_zero]; exact one_pos
    | succ m =>
      rw [causalInverse_rec]
      exact Finset.sum_pos' (fun k _ => mul_nonneg (h.tap_nonneg k) (ih (m-k) (by omega)).le)
        ⟨0, by simp, mul_pos h.tap_zero_pos (ih m (by omega))⟩

/-- **Proposition T17.1(ii).** With `ρ` the root of part (i), `0 ≤ ψ_m ≤ ρ^m`; the series
`μ = ∑_{j ≥ 1} j c_j ρ^{-j}` converges and `ψ_m ρ^{-m} → 1/μ`. -/
theorem appendix_T17_1_ii (h : MinuteEconomy a κ q r) (ρ : ℝ) (hρ : ρ ∈ Ioo (rmax r) 1)
    (hG : gainAt a κ q r ρ = 1) :
    (∀ m, 0 ≤ minuteResponse a κ q r m ∧ minuteResponse a κ q r m ≤ ρ^m) ∧
      Summable (fun j : ℕ => ((j:ℝ)+1)*minuteTap a κ q r j/ρ^(j+1)) ∧
      Tendsto (fun m => minuteResponse a κ q r m/ρ^m) atTop
        (𝓝 (1/∑' j : ℕ, ((j:ℝ)+1)*minuteTap a κ q r j/ρ^(j+1))) := by
  set φ := minuteTap a κ q r
  set ψ := minuteResponse a κ q r
  have hR := h.rmax_mem
  have hρ0 : 0 < ρ := hR.1.trans_lt hρ.1
  let p : ℕ → ℝ := fun j => φ j/ρ^(j+1)
  have hp0 (j : ℕ) : 0 ≤ p j := div_nonneg (h.tap_nonneg j) (by positivity)
  have hpsum : HasSum p 1 := by rw [← hG]; exact (appendix_T17_1_gain h).1 ρ hρ.1
  let u : ℕ → ℝ := fun m => ψ m/ρ^m
  have hupos (m : ℕ) : 0 < u m := div_pos (h.response_pos m) (by positivity)
  have hu0 : u 0 = 1 := by simp only [u, ψ, minuteResponse, causalInverse_zero]; simp
  have hurec (m : ℕ) : u (m+1) = ∑ j ∈ Finset.range (m+1), p j*u (m-j) := by
    simp only [u, ψ, minuteResponse]
    rw [causalInverse_rec, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [p]
    rw [show ρ^(m+1) = ρ^(j+1)*ρ^(m-j) by rw [← pow_add]; congr 1; omega, mul_div_mul_comm]
  have hule (m : ℕ) : u m ≤ 1 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero => exact hu0.le
      | succ m =>
        rw [hurec]
        calc _ ≤ ∑ j ∈ Finset.range (m+1), p j := Finset.sum_le_sum fun j _ =>
              mul_le_of_le_one_right (hp0 j) (ih (m-j) (by omega))
          _ ≤ 1 := sum_le_hasSum _ (fun j _ => hp0 j) hpsum
  have hψle (m : ℕ) : ψ m ≤ ρ^m := by
    have := hule m; simp only [u] at this; rwa [div_le_one (by positivity)] at this
  -- the sequence decreases
  have hlog (m : ℕ) : ψ (m+1)^2 ≤ ψ m*ψ (m+2) := by
    have h1 := h.hankel m (ψ (m+1)) (-(ψ m))
    have h2 : 0 ≤ ψ m*(ψ m*ψ (m+2)-ψ (m+1)^2) := by
      change 0 ≤ ψ (m+1)^2*ψ m+2*ψ (m+1)*(-(ψ m))*ψ (m+1)+(-(ψ m))^2*ψ (m+2) at h1
      linarith
    have := nonneg_of_mul_nonneg_right h2 (h.response_pos m)
    linarith
  have hdec (m : ℕ) : ψ (m+1) ≤ ρ*ψ m := by
    by_contra hcon
    push Not at hcon
    set g := ψ (m+1)/ψ m
    have hψm := h.response_pos m
    have hg : ρ < g := by rw [lt_div_iff₀ hψm]; exact hcon
    have hg0 : 0 < g := hρ0.trans hg
    have hstep (k : ℕ) : g*ψ (m+k) ≤ ψ (m+k+1) := by
      induction k with
      | zero => simp only [g, add_zero]; rw [div_mul_cancel₀ _ hψm.ne']
      | succ k ih =>
        have h1 := hlog (m+k)
        have h2 := h.response_pos (m+k)
        have h3 := h.response_pos (m+k+1)
        have h4 : ψ (m+k)*(g*ψ (m+k+1)) ≤ ψ (m+k)*ψ (m+k+2) := by
          calc _ = g*ψ (m+k)*ψ (m+k+1) := by ring
            _ ≤ ψ (m+k+1)*ψ (m+k+1) := mul_le_mul_of_nonneg_right ih h3.le
            _ = ψ (m+k+1)^2 := by ring
            _ ≤ _ := h1
        exact le_of_mul_le_mul_left h4 h2
    have hpow (k : ℕ) : g^k*ψ m ≤ ψ (m+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc g^(k+1)*ψ m = g*(g^k*ψ m) := by ring
          _ ≤ g*ψ (m+k) := mul_le_mul_of_nonneg_left ih hg0.le
          _ ≤ _ := hstep k
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ρ^m/ψ m) ((one_lt_div hρ0).mpr hg)
    have h1 := (hpow k).trans (hψle (m+k))
    rw [div_lt_iff₀ hψm, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), ← pow_add] at hk
    linarith
  have hanti : Antitone u := antitone_nat_of_succ_le fun m => by
    simp only [u]; rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [hdec m, pow_pos hρ0 m]
  obtain ⟨L, hL⟩ : ∃ L, Tendsto u atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨m, rfl⟩; exact (hupos m).le⟩⟩
  -- the mean is finite
  have hbound (j : ℕ) : p j ≤ φ 0/ρ*(rmax r/ρ)^j := by
    have h1 : φ j ≤ φ 0*rmax r^j := by
      simp only [φ, minuteTap_eq_unit, passiveAR, kernelTap, one_mul, pow_zero, mul_one, ite_true, add_mul,
        Finset.sum_mul]
      refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
      · split_ifs with hj
        · subst hj; simp
        · exact mul_nonneg h.carry (pow_nonneg hR.1 _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.memory i).1 (le_rmax r i) _)
          (mul_nonneg (h.weight i).le (by linarith [(h.memory i).2]))
    simp only [p]
    rw [div_pow, div_mul_div_comm, ← pow_succ']
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hx0 : 0 ≤ rmax r/ρ := div_nonneg hR.1 hρ0.le
  have hx1 : rmax r/ρ < 1 := (div_lt_one hρ0).mpr hρ.1
  have hmean : Summable fun j : ℕ => ((j:ℝ)+1)*p j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hx0] : ‖rmax r/ρ‖ < 1)
    have h2 := (h1.add (summable_geometric_of_lt_one hx0 hx1)).mul_left (φ 0/ρ)
    refine h2.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hp0 j)) fun j => ?_
    calc _ ≤ ((j:ℝ)+1)*(φ 0/ρ*(rmax r/ρ)^j) := mul_le_mul_of_nonneg_left (hbound j) (by positivity)
      _ = _ := by ring
  have hmean' : Summable fun j : ℕ => ((j:ℝ)+1)*φ j/ρ^(j+1) := hmean.congr fun j => by simp only [p]; ring
  refine ⟨fun m => ⟨(h.response_pos m).le, hψle m⟩, hmean', ?_⟩
  set μ := ∑' j : ℕ, ((j:ℝ)+1)*φ j/ρ^(j+1)
  have hμ : HasSum (fun j : ℕ => ((j:ℝ)+1)*p j) μ := by
    refine hmean'.hasSum.congr_fun fun j => ?_
    simp only [p]; ring
  -- tails of the distribution
  let T : ℕ → ℝ := fun j => 1-∑ i ∈ Finset.range j, p i
  have hT0 (j : ℕ) : 0 ≤ T j := sub_nonneg.mpr (sum_le_hasSum _ (fun i _ => hp0 i) hpsum)
  have hTstep (j : ℕ) : T (j+1) = T j-p j := by simp only [T, Finset.sum_range_succ]; ring
  have hid (m : ℕ) : ∑ j ∈ Finset.range (m+1), T j*u (m-j) = 1 := by
    induction m with
    | zero => simp [T, hu0]
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have h1 : ∑ j ∈ Finset.range (m+1), T (j+1)*u (m+1-(j+1)) =
          ∑ j ∈ Finset.range (m+1), T j*u (m-j)-u (m+1) := by
        rw [hurec, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hTstep, Nat.add_sub_add_right]; ring
      rw [h1, ih]; simp [T]
  have hpart (N : ℕ) : ∑ j ∈ Finset.range N, T j = ∑ j ∈ Finset.range N, ((j:ℝ)+1)*p j+N*T N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hTstep]; push_cast; ring
  have hTtail (N : ℕ) : N*T N ≤ μ-∑ j ∈ Finset.range N, ((j:ℝ)+1)*p j := by
    have h1 := (hasSum_nat_add_iff' N).mpr hpsum
    have h2 := (hasSum_nat_add_iff' N).mpr hμ
    have h3 := h1.mul_left (N:ℝ)
    refine hasSum_le (fun j => ?_) h3 h2
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hp0 _)
  have hTsum : HasSum T μ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hT0]
    have h1 := hμ.tendsto_sum_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_) fun N => ?_
    · rw [hpart]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hT0 N))
    · rw [hpart]; linarith [hTtail N]
  have hlim : Tendsto (fun m => ∑ j ∈ Finset.range (m+1), T j*u (m-j)) atTop (𝓝 (∑' j, T j*L)) := by
    have h1 : (fun m => ∑ j ∈ Finset.range (m+1), T j*u (m-j)) =
        fun m => ∑' j, if j < m+1 then T j*u (m-j) else 0 := by
      funext m
      rw [tsum_eq_sum (s := Finset.range (m+1)) fun j hj => by
        rw [Finset.mem_range] at hj; simp [hj]]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [h1]
    refine tendsto_tsum_of_dominated_convergence hTsum.summable (fun j => ?_) (Eventually.of_forall fun m j => ?_)
    · have h2 : Tendsto (fun m => T j*u (m-j)) atTop (𝓝 (T j*L)) :=
        (hL.comp (tendsto_sub_atTop_nat j)).const_mul _
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop j] with m hm
      simp [Nat.lt_succ_of_le hm]
    · split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (hT0 j) (hupos _).le)]
        exact mul_le_of_le_one_right (hT0 j) (hule _)
      · simpa using hT0 j
  have hLμ : μ*L = 1 := by
    simp only [hid, tsum_mul_right, hTsum.tsum_eq] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have hμne : μ ≠ 0 := fun h' => by rw [h', zero_mul] at hLμ; exact zero_ne_one hLμ
  rw [show 1/μ = L by field_simp; linarith]
  exact hL

end Aggregation

end Paper1Revision95D
