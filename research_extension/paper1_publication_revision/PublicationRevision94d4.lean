import PublicationRevision94d3
import PublicationRevision37a
import PublicationRevision38a

/-!
# Paper 1, Revision 94d4: Lemmas A and B of Supplement Section S17 in the printed form

Both are stated for `ω_z(δ, B)` over finite signed measures on `[0, b]` and for `h` the harmonic measure.

* `lemmaA`: the lower bound at real `z`, from `Paper1Revision38.lemmaA_signed_measure`.
* `lemmaB`: the approximants for every compact subset of the slit disk, non-real points included, from
  `Paper1Revision37.lemmaB_upper_modulus_annulus` and the inverse conformal map of Revision 46.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet hSlit SlitAnnulusCert)
open Paper1Revision46 (slitDisk slitHarmonicMeasure)

variable {b : ℝ}

/-! ## Finite signed measures given by atoms -/

/-- The signed measure with mass `ν r` at each `r ∈ S`. -/
noncomputable def atoms (S : Finset (Icc (0:ℝ) b)) (ν : ℝ → ℝ) : SignedMeasure (Icc (0:ℝ) b) :=
  ∑ r ∈ S, VectorMeasure.dirac r (ν r)

theorem variation_atoms_le (S : Finset (Icc (0:ℝ) b)) (ν : ℝ → ℝ) :
    (atoms S ν).variation univ ≤ ENNReal.ofReal (∑ r ∈ S, |ν r|) := by
  refine (VectorMeasure.variation_finsetSum_le S (fun r => VectorMeasure.dirac r (ν r)) univ).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, Measure.finsetSum_apply]
  refine (Finset.sum_congr rfl fun r _ => ?_).le
  rw [VectorMeasure.variation_dirac]
  simp [Real.enorm_eq_ofReal_abs]

theorem vint_atoms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset (Icc (0:ℝ) b)) (ν : ℝ → ℝ)
    {f : Icc (0:ℝ) b → E} (hf : Continuous f) : ∫ᵛ r, f r ∂<•(atoms S ν) = ∑ r ∈ S, ν r • f r := by
  rw [atoms, VectorMeasure.integral_finsetSum_vectorMeasure]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [VectorMeasure.integral_dirac]
    simp
  · exact fun r _ => integrable_of_continuous _ hf

/-- **Lemma A** for the modulus over finite signed measures on `[0, b]`, with `h` the harmonic measure: for real
`z ∈ (b, 1)` there are `c, δ₀ > 0`, chosen before `B` and `δ`, with
`ω_z(δ, B) ≥ c B^(1 - h(z)) (δ / log^(1/2)(B/δ))^(h(z))` for `0 < δ ≤ δ₀ B`. Also `δ₀ < 1`, so the logarithm is
positive. -/
theorem lemmaA (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ B δ : ℝ, 0 < B → 0 < δ → δ ≤ δ₀ * B →
      c * B ^ (1 - slitHarmonicMeasure b z) *
        (δ / Real.sqrt (Real.log (B / δ))) ^ slitHarmonicMeasure b z ≤ modulus b z δ B := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  obtain ⟨c, hc, x₀, hx0, hx1, h⟩ := Paper1Revision38.lemmaA_signed_measure C hz
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨c / Real.sqrt 2, by positivity, x₀, hx0, hx1, fun B δ hB hδ hδB => ?_⟩
  obtain ⟨S, ν, hS, -, hvar, -, hmom, hlow⟩ := h B δ hB hδ hδB
  rw [Paper1Revision46.slitHarmonicMeasure_eq_hSlit hb hb1 hz]
  set T : Finset (Icc (0:ℝ) b) := S.subtype (· ∈ Icc (0:ℝ) b) with hT
  have hsum : ∀ g : ℝ → ℝ, ∑ r ∈ T, g r = ∑ r ∈ S, g r := fun g => Finset.sum_subtype_of_mem g hS
  set ν' : ℝ → ℝ := fun r => ν r / Real.sqrt 2 with hν'
  have hns := ofReal_notMem_slit hz.1
  have hm : ∀ t, moment (atoms T ν') t = (∑ r ∈ S, ν r * r ^ t) / Real.sqrt 2 := fun t => by
    rw [moment, vint_atoms T ν' (by fun_prop), ← hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [smul_eq_mul, hν']; ring
  have hadm : Admissible δ B (atoms T ν') := by
    refine ⟨(variation_atoms_le T ν').trans (ENNReal.ofReal_le_ofReal ?_), summable_moment_sq hb.le hb1 _, ?_⟩
    · rw [hsum fun r => |ν' r|]
      refine le_trans (Finset.sum_le_sum fun r _ => ?_) hvar
      rw [hν', abs_div, abs_of_pos h2]
      exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by norm_num))
    · rw [Real.sqrt_le_left hδ.le]
      simp_rw [hm, div_pow, h2s]
      rw [tsum_div_const]
      linarith
  have hG : cauchyT (atoms T ν') z = (((∑ r ∈ S, ν r / (z - r)) / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [cauchyT, vint_atoms T ν' (continuous_cauchyKernel hns), ← hsum fun r => ν r / (z - r), Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.real_smul]
    simp only [hν']
    push_cast
    ring
  refine le_trans ?_ (le_modulus hns hB.le hadm)
  rw [hG, Complex.norm_real]
  refine le_trans ?_ (Real.le_norm_self _)
  rw [le_div_iff₀ h2]
  refine le_trans (le_of_eq ?_) hlow
  field_simp

/-! ## Lemma B on compact subsets of the slit disk -/

/-- A polynomial coefficient vector as an element of `ℓ²`. -/
noncomputable def polyL2 (N : ℕ) (c : ℕ → ℂ) : L2C :=
  toL2 (fun t => if t ∈ Finset.range N then c t else 0)
    (summable_of_ne_finset_zero (s := Finset.range N) fun t ht => by rw [ite_eq_right ht]; simp)

theorem polyL2_apply (N : ℕ) (c : ℕ → ℂ) (t : ℕ) : polyL2 N c t = if t ∈ Finset.range N then c t else 0 := rfl

theorem norm_polyL2 (N : ℕ) (c : ℕ → ℂ) : ‖polyL2 N c‖ = Real.sqrt (∑ j ∈ Finset.range N, ‖c j‖ ^ 2) := by
  rw [norm_eq_sqrt, tsum_eq_sum (s := Finset.range N) fun t ht => by rw [polyL2_apply, ite_eq_right ht]; simp]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [polyL2_apply, ite_eq_left ht]

theorem pser_polyL2 (N : ℕ) (c : ℕ → ℂ) (w : ℂ) : pser (polyL2 N c) w = ∑ j ∈ Finset.range N, c j * w ^ j := by
  rw [pser, tsum_eq_sum (s := Finset.range N) fun t ht => by rw [polyL2_apply, ite_eq_right ht]; simp]
  exact Finset.sum_congr rfl fun t ht => by rw [polyL2_apply, ite_eq_left ht]

theorem crit_polyL2_le (hb : 0 ≤ b) {z : ℂ} {N : ℕ} {c : ℕ → ℂ} {A ε δ B M : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hc : (∑ j ∈ Finset.range N, ‖c j‖ ^ 2) ≤ A ^ 2)
    (herr : ∀ r ∈ Icc (0:ℝ) b, ‖(z - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r : ℂ) ^ j‖ ≤ ε)
    (hM : δ * A + B * ε ≤ M) : δ * ‖polyL2 N c‖ + B * gapC b z (polyL2 N c) ≤ M := by
  have h1 : ‖polyL2 N c‖ ≤ A := by
    rw [norm_polyL2]
    exact (Real.sqrt_le_sqrt hc).trans (Real.sqrt_sq hA).le
  have hne : Nonempty (Icc (0:ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
  have h2 : gapC b z (polyL2 N c) ≤ ε := ciSup_le fun r => by
    rw [pser_polyL2, one_div]; exact herr r r.2
  have := mul_le_mul_of_nonneg_left h1 hδ
  have := mul_le_mul_of_nonneg_left h2 hB
  linarith

/-- **Lemma B.** Let `K` be a compact subset of the slit disk. There is `C`, chosen before `z`, `B` and `δ`, such that
for every `z ∈ K`, `B > 0` and `0 < δ ≤ B/2` some `c ∈ ℓ²` satisfies
`δ‖c‖₂ + B sup_{[0, b]} |1/(z - r) - p_c(r)| ≤ C B^(1 - h(z)) δ^(h(z)) log²(B/δ)`, where `h` is the harmonic measure of
the unit circle; and `ω_z(δ, B)` is at most the same bound. At real points `z` the coefficients are real. -/
theorem lemmaB (hb : 0 < b) (hb1 : b < 1) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ slitDisk b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ B δ : ℝ, 0 < B → 0 < δ → δ ≤ B / 2 →
      (∃ c : L2C, δ * ‖c‖ + B * gapC b z c ≤
          C * B ^ (1 - slitHarmonicMeasure b z) * δ ^ slitHarmonicMeasure b z * Real.log (B / δ) ^ 2 ∧
        (z.im = 0 → ∀ t, (c t).im = 0)) ∧
      modulus b z δ B ≤
        C * B ^ (1 - slitHarmonicMeasure b z) * δ ^ slitHarmonicMeasure b z * Real.log (B / δ) ^ 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
  obtain ⟨Cert⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  have hcont : ContinuousOn (fun z => ‖Paper1Revision46.invMap Cert z‖) K :=
    ((Paper1Revision46.invMap_differentiableOn hb hb1 Cert).continuousOn.mono hKΩ).norm
  obtain ⟨zm, hzm, hmin⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨zM, hzM, hmax⟩ := hK.exists_isMaxOn hne hcont
  obtain ⟨C, hC, h⟩ := Paper1Revision37.lemmaB_upper_modulus_annulus Cert hb.le hb1
    (Paper1Revision46.invMap_mem hb hb1 Cert (hKΩ hzm)).1 (Paper1Revision46.invMap_mem hb hb1 Cert (hKΩ hzM)).2
  refine ⟨C, hC, fun z hz B δ hB hδ hδB => ?_⟩
  have key : ∃ c : L2C, δ * ‖c‖ + B * gapC b z c ≤
      C * B ^ (1 - slitHarmonicMeasure b z) * δ ^ slitHarmonicMeasure b z * Real.log (B / δ) ^ 2 ∧
        (z.im = 0 → ∀ t, (c t).im = 0) := by
    obtain ⟨N, c, A, ε, hA, hc, herr, hbd⟩ := h (Paper1Revision46.invMap Cert z) (hmin hz) (hmax hz) B δ hδ hδB
    have hcoord : Paper1Revision37.annularCoord Cert (Paper1Revision46.invMap Cert z) = slitHarmonicMeasure b z :=
      ((Paper1Revision46.slitHarmonicMeasure_spec hb hb1).eqOn
        (Paper1Revision46.annularCoord_isSlitHarmonicMeasure hb hb1 Cert) (hKΩ hz)).symm
    rw [hcoord] at hbd
    rw [Paper1Revision46.Psi_invMap hb hb1 Cert (hKΩ hz)] at herr
    by_cases him : z.im = 0
    · refine ⟨polyL2 N fun j => ((c j).re : ℂ),
        crit_polyL2_le hb.le hδ.le hB.le hA ?_ (fun r hr => ?_) hbd, fun _ t => ?_⟩
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) hc
        rw [Complex.norm_real]
        exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (c j)) 2
      · refine le_trans ?_ (herr r hr)
        have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
        have e : (z - r)⁻¹ - ∑ j ∈ Finset.range N, ((c j).re : ℂ) * (r : ℂ) ^ j =
            (((z - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r : ℂ) ^ j).re : ℂ) := by
          rw [Complex.sub_re, Complex.re_sum]
          push_cast
          congr 1
          · rw [hzr, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
            push_cast
            rfl
        rw [e, Complex.norm_real]
        exact Complex.abs_re_le_norm _
      · rw [polyL2_apply]
        split_ifs <;> simp
    · exact ⟨polyL2 N c, crit_polyL2_le hb.le hδ.le hB.le hA hc herr hbd, fun h => absurd h him⟩
  refine ⟨key, ?_⟩
  obtain ⟨c, hc, -⟩ := key
  exact ((modulus_le_dualC hb.le hb1 (hKΩ hz) hδ.le hB.le).trans
    (ciInf_le (bddBelow_critC z hδ.le hB.le) c)).trans hc

end Paper1Revision94D
