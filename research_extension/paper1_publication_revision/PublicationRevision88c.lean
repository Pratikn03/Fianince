import PublicationRevision88
import PublicationRevision41d

/-!
# Paper 1, Revision 88c: complete reset records, the matching upper bound in equilibrium, degenerate cases

* `full_reset_test_bound`: the testing inequality when each reset experiment records the whole price response, an
  infinite sequence; `main_5_3_iv_full` is Main Theorem 5.3(iv) for such records.
* `supp_S3_2_iv_upper`, `supp_S3_2_iv_sample`: an observer who knows `D` and the dealer primitives recovers the true
  weights from `N ≥ C' σ² (Δη)^{-(4K-2)}` reset experiments.
* `supp_S4_3_i_anchor`, `supp_S4_3_i_zero_rate`: with `a = 0`, or with a memory rate equal to zero, the numerator and
  the denominator of `H` have the common zero `z = 0`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal symmDiff

namespace Paper1Revision88

open CurrentMM (ObservationRecord gaussianRecordLaw)
open Paper1Revision55c (PosEq effQ effRate)

/-! ### Infinite records -/

/-- The nested record of `gaussianRecordLaw` as a vector. -/
def recordVector : (T : ℕ) → ObservationRecord T → Fin T → ℝ
  | 0, _ => fun t => t.elim0
  | T+1, a => Fin.cons a.1 (recordVector T a.2)

theorem measurable_recordVector (T : ℕ) : Measurable (recordVector T) := by
  induction T with
  | zero => exact Measurable.of_eval fun t => t.elim0
  | succ T ih =>
    refine Measurable.of_eval fun t => ?_
    refine Fin.cases ?_ (fun t => ?_) t
    · exact measurable_fst
    · exact (measurable_pi_apply t).comp (ih.comp measurable_snd)

theorem map_recordVector (T : ℕ) (m : Fin T → ℝ) (v : ℝ≥0) :
    (gaussianRecordLaw T m v).map (recordVector T) = Measure.pi fun t => gaussianReal (m t) v := by
  induction T with
  | zero =>
    rw [gaussianRecordLaw, Measure.map_dirac' (measurable_recordVector 0), Measure.pi_of_empty _ (recordVector 0 ())]
  | succ T ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun t => gaussianReal (m t) v) 0).symm
    have e : recordVector (T+1) = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm ∘
        Prod.map id (recordVector T) := by
      funext a
      simp [recordVector, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap (measurable_recordVector T))]
    show Measure.map _ (Measure.map _ ((gaussianReal (m 0) v).prod (gaussianRecordLaw T (fun i => m i.succ) v))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_recordVector T), Measure.map_id, ih]
    exact hmp.map_eq

/-- The testing inequality for independent Gaussian coordinates on a finite index set. -/
theorem pi_test_bound {ι : Type*} [Fintype ι] (m m' : ι → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (α β : ℝ) (hαβ : α+β ≤ 1)
    (S : Set (ι → ℝ)) (hS : MeasurableSet S) (h0 : (Measure.pi fun i => gaussianReal (m i) v).real S ≤ α)
    (h1 : (Measure.pi fun i => gaussianReal (m' i) v).real Sᶜ ≤ β) :
    4*(v:ℝ)*(1-α-β)^2 ≤ ∑ i, (m i-m' i)^2 := by
  let e := (Fintype.equivFin ι).symm
  let F : ObservationRecord (Fintype.card ι) → ι → ℝ := fun x i => recordVector _ x (e.symm i)
  have hF : Measurable F := Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_recordVector _)
  have hmap (m : ι → ℝ) : (gaussianRecordLaw (Fintype.card ι) (fun j => m (e j)) v).map F =
      Measure.pi fun i => gaussianReal (m i) v := by
    have hmp := measurePreserving_piCongrLeft (fun i => gaussianReal (m i) v) e
    have e1 : F = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ∘ recordVector (Fintype.card ι) := by
      funext x i
      obtain ⟨j, rfl⟩ := e.surjective i
      simp only [F, Function.comp_apply, Equiv.symm_apply_apply]
      exact (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e (recordVector _ x) j).symm
    rw [e1, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_recordVector _), map_recordVector]
    exact hmp.map_eq
  have hreal (m : ι → ℝ) (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
      (Measure.pi fun i => gaussianReal (m i) v).real A =
        (gaussianRecordLaw (Fintype.card ι) (fun j => m (e j)) v).real (F ⁻¹' A) := by
    rw [← hmap m, map_measureReal_apply hF hA]
  rw [hreal m S hS] at h0
  rw [hreal m' Sᶜ hS.compl, preimage_compl] at h1
  have htest := CurrentMM.p1_test_error_kl_lower_bound_general _ _ (hF hS) α β hαβ h0 h1
  rw [CurrentMM.gaussian_record_equal_variance_kl _ _ v hv] at htest
  have hvpos : 0 < (v:ℝ) := by positivity
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  rw [← e.sum_comp]
  linarith

/-- `N` independent reset experiments, each recording every price of the response `h` with noise variance `v`. -/
noncomputable def fullResetLaw (N : ℕ) (h : ℕ → ℝ) (v : ℝ≥0) : Measure (Fin N × ℕ → ℝ) :=
  Measure.infinitePi fun i => gaussianReal (h i.2) v

instance (N : ℕ) (h : ℕ → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (fullResetLaw N h v) := by
  unfold fullResetLaw; infer_instance

/-- **The testing inequality for complete records.** -/
theorem full_reset_test_bound (h h' : ℕ → ℝ) (G : ℝ) (N : ℕ)
    (hG : ∀ T, ∑ t ∈ Finset.range T, (h t-h' t)^2 ≤ G^2) (v : ℝ≥0) (hv : v ≠ 0) (α β : ℝ) (hαβ : α+β ≤ 1)
    (S : Set (Fin N × ℕ → ℝ)) (hS : MeasurableSet S) (h0 : (fullResetLaw N h v).real S ≤ α)
    (h1 : (fullResetLaw N h' v).real Sᶜ ≤ β) : 4*(v:ℝ)*(1-α-β)^2 ≤ N*G^2 := by
  classical
  set P := fullResetLaw N h v with hP
  set Q := fullResetLaw N h' v with hQ
  have key (ε : ℝ) (hε : 0 < ε) (hεs : α+β+2*ε ≤ 1) : 4*(v:ℝ)*(1-(α+ε)-(β+ε))^2 ≤ N*G^2 := by
    obtain ⟨A, hA, hAS⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P+Q)
      (C := measurableCylinders fun _ : Fin N × ℕ => ℝ) isSetRing_measurableCylinders
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hS (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
    have hAm : MeasurableSet (cylinder I B : Set (Fin N × ℕ → ℝ)) := hB.cylinder
    have small (μ : Measure (Fin N × ℕ → ℝ)) [IsProbabilityMeasure μ] (hμ : μ ≤ P+Q) :
        μ.real (cylinder I B ∆ S) ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε.le ((hμ _).trans hAS.le)
    have hP1 : P.real (cylinder I B) ≤ α+ε := by
      have hsub : cylinder I B ⊆ S ∪ (cylinder I B ∆ S) := fun x hx => by
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr (Or.inl ⟨hx, hxS⟩)
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add h0 (small P (Measure.le_add_right le_rfl))))
    have hQ1 : Q.real (cylinder I B)ᶜ ≤ β+ε := by
      have hsub : (cylinder I B : Set (Fin N × ℕ → ℝ))ᶜ ⊆ Sᶜ ∪ (cylinder I B ∆ S) := fun x hx => by
        by_cases hxS : x ∈ S
        · exact Or.inr (Or.inr ⟨hxS, hx⟩)
        · exact Or.inl hxS
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add h1 (small Q (Measure.le_add_left le_rfl))))
    have hcyl (h : ℕ → ℝ) (B : Set (I → ℝ)) (hB : MeasurableSet B) :
        (fullResetLaw N h v).real (cylinder I B) =
          (Measure.pi fun i : I => gaussianReal (h i.1.2) v).real B := by
      unfold fullResetLaw
      rw [measureReal_def, measureReal_def, Measure.infinitePi_cylinder _ hB]
    rw [hP, hcyl h B hB] at hP1
    rw [hQ, compl_cylinder, hcyl h' Bᶜ hB.compl] at hQ1
    refine (pi_test_bound (fun i : I => h i.1.2) (fun i : I => h' i.1.2) v hv _ _ (by linarith) B hB hP1 hQ1).trans ?_
    obtain ⟨T, hT⟩ : ∃ T, ∀ i ∈ I, i.2 < T :=
      ⟨I.sup (fun i => i.2+1), fun i hi => Nat.lt_of_succ_le (Finset.le_sup (f := fun i => i.2+1) hi)⟩
    rw [Finset.sum_coe_sort I fun i => (h i.2-h' i.2)^2]
    calc ∑ i ∈ I, (h i.2-h' i.2)^2 ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.range T, (h i.2-h' i.2)^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hT i hi)⟩)
            fun _ _ _ => sq_nonneg _
      _ = N*∑ t ∈ Finset.range T, (h t-h' t)^2 := by
          rw [Finset.sum_product]; simp
      _ ≤ N*G^2 := mul_le_mul_of_nonneg_left (hG T) (Nat.cast_nonneg N)
  rcases hαβ.eq_or_lt with he | hlt
  · have : 1-α-β = 0 := by linarith
    rw [this]; simp; positivity
  · have hlim : Tendsto (fun ε : ℝ => 4*(v:ℝ)*(1-(α+ε)-(β+ε))^2) (𝓝[>] 0) (𝓝 (4*(v:ℝ)*(1-(α+0)-(β+0))^2)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [add_zero, add_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (1-α-β)/2 by linarith)] with ε hε
    exact key ε hε.1 (by linarith [hε.2])

/-- The reset price responses of a `HardPair` differ by a multiple of `(Δη)^{2K-1}` in `ℓ²`. -/
theorem hardPair_response_gap {K : ℕ} {as ks W rc Δ sF sX s : ℝ} {E E' : PosEq K}
    (h : HardPair as ks W rc Δ sF sX E E') (has : 0 ≤ as) (hks : 0 < ks) (hΔ : 0 < Δ) (hlo : 0 ≤ rc-Δ)
    (hhi : rc+Δ < 1) (hst : as+ks*W/(1-(rc+Δ)) ≤ s) (hs1 : s < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (resetPrice E t-resetPrice E' t)^2 ≤
      (2*ks^2*W/((1-(rc+Δ))^(2*K-1+1)*(1-s)^2)*Δ^(2*K-1))^2 := by
  obtain ⟨e1, e2, e3, e4⟩ := h.effective
  have hresp (E : PosEq K) (h1 : E.astar = as) (h2 : E.kstar = ks) (t : ℕ) :
      resetPrice E t = CurrentMM.actualCohortImpulse as ks (effQ E) (effRate E) t := by
    rw [(resetPrice_eq E).2 t, h1, h2]
  simp_rw [hresp E e1 e3, hresp E' e2 e4]
  have hη (E : PosEq K) (i : Fin K) : effQ E i*effRate E i = E.wt i :=
    div_mul_cancel₀ _ (sub_pos.mpr (E.hr1 i)).ne'
  have hnode (r : ℝ) (hr : r ∈ Icc (rc-Δ) (rc+Δ)) : |(-rc)/Δ+1/Δ*r| ≤ 1 := by
    have e : (-rc)/Δ+1/Δ*r = (r-rc)/Δ := by ring
    rw [e, abs_div, abs_of_pos hΔ, div_le_one hΔ, abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hback (r : ℝ) : rc+Δ*((-rc)/Δ+1/Δ*r) = r := by field_simp; ring
  have hm := (shifted_moment E.wt E.r E'.wt E'.r ((-rc)/Δ) (1/Δ) (2*K-1) h.moments).1
  exact matched_response_gap (2*K-1) as ks rc Δ W s (by linarith) hΔ.le (by linarith) hhi
    (by rw [abs_of_nonneg has, abs_of_pos hks, ← mul_div_assoc]; exact hst) hs1 E.wt (fun i => (-rc)/Δ+1/Δ*E.r i)
    E'.wt (fun i => (-rc)/Δ+1/Δ*E'.r i) _ _ _ _ (fun i => (E.wt_pos i).le) (fun i => (E'.wt_pos i).le)
    h.mass.1.le h.mass.2.le (fun i => hnode _ (h.window.1 i)) (fun i => hnode _ (h.window.2 i)) hm
    (fun i => by rw [hback]; unfold effRate; ring) (fun i => by rw [hback]; unfold effRate; ring)
    (hη E) (hη E') T

/-- **Main Theorem 5.3(iv) when each experiment records the whole price response**, with an explicit stability level;
compare `main_5_3_iv_uniform`. -/
theorem main_5_3_iv_full_uniform (K : ℕ) (hK : 2 ≤ K) (as ks W s : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hs1 : s < 1) :
    ∃ c > 0, ∀ rc Δ sF sX : ℝ, 0 < Δ → 0 ≤ rc-Δ → rc+Δ < 1 → as+ks*W/(1-rc-Δ) ≤ s →
      0 < sX → ks*sX < sF →
      ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
        ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (Fin N × ℕ → ℝ), MeasurableSet S →
          (fullResetLaw N (resetPrice E) v).real S ≤ 1/4 → (fullResetLaw N (resetPrice E') v).real Sᶜ ≤ 1/4 →
          c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨c, hc, h⟩ := main_5_3_iv_uniform K hK as ks W s has has1 hks hW hs1
  have h1s : 0 < 1-s := by linarith
  set C : ℝ := 2*ks^2*W/((ks*W)^(2*K)*(1-s)^2) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1/C^2, by positivity, fun rc Δ sF sX hΔ hlo hhi hst hsX hsF => ?_⟩
  obtain ⟨E, E', hpair, -⟩ := h rc Δ sF sX hΔ hlo hhi hst hsX hsF
  refine ⟨E, E', hpair, fun N v hv S hS h0 h1 => ?_⟩
  have hR1 : 0 < 1-(rc+Δ) := by linarith
  have hst' : as+ks*W/(1-(rc+Δ)) ≤ s := by rw [← sub_sub]; exact hst
  have hlow : ks*W ≤ 1-(rc+Δ) := by
    have h2 : ks*W/(1-(rc+Δ)) ≤ 1 := by linarith
    rwa [div_le_one hR1] at h2
  have hgap (T : ℕ) : ∑ t ∈ Finset.range T, (resetPrice E t-resetPrice E' t)^2 ≤ (C*Δ^(2*K-1))^2 := by
    refine (hardPair_response_gap hpair has hks hΔ hlo hhi hst' hs1 T).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [show 2*K-1+1 = 2*K by omega]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) (by positivity))
  have htest := full_reset_test_bound _ _ (C*Δ^(2*K-1)) N hgap v hv (1/4) (1/4) (by norm_num) S hS h0 h1
  have hpow : (C*Δ^(2*K-1))^2 = C^2*Δ^(4*K-2) := by rw [mul_pow, ← pow_mul]; congr 2; omega
  rw [hpow] at htest
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- **Main Theorem 5.3(iv)** in the form of `main_5_3_iv`, for complete records of the price response. -/
theorem main_5_3_iv_full (K : ℕ) (hK : 2 ≤ K) (as ks W rc : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hrc : 0 < rc) (hrc1 : rc < 1) (hst : as+ks*W/(1-rc) < 1) :
    ∃ Δ₀ > 0, ∃ c > 0, ∀ Δ ∈ Ioc 0 Δ₀, 0 < rc-Δ ∧ rc+Δ < 1 ∧ as+ks*W/(1-rc-Δ) < 1 ∧
      ∀ sF sX : ℝ, 0 < sX → ks*sX < sF →
      ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
        ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (Fin N × ℕ → ℝ), MeasurableSet S →
          (fullResetLaw N (resetPrice E) v).real S ≤ 1/4 → (fullResetLaw N (resetPrice E') v).real Sᶜ ≤ 1/4 →
          c*v/Δ^(4*K-2) ≤ N := by
  set s : ℝ := (as+ks*W/(1-rc)+1)/2 with hs
  have hs1 : s < 1 := by linarith
  have h1 : 0 < 1-rc := by linarith
  have h1a : 0 < s-as := by
    have : 0 < ks*W/(1-rc) := by positivity
    linarith
  have hkW : 0 < ks*W := mul_pos hks hW
  obtain ⟨c, hc, h⟩ := main_5_3_iv_full_uniform K hK as ks W s has has1 hks hW hs1
  have hg : 0 < 1-rc-ks*W/(s-as) := by
    rw [sub_pos, div_lt_iff₀ h1a]
    have h2 : ks*W/(1-rc) < s-as := by linarith
    rw [div_lt_iff₀ h1] at h2; linarith
  refine ⟨min (rc/2) (1-rc-ks*W/(s-as)), lt_min (by linarith) hg, c, hc, fun Δ hΔ => ?_⟩
  have hΔ1 : Δ ≤ rc/2 := hΔ.2.trans (min_le_left _ _)
  have hΔ2 : Δ ≤ 1-rc-ks*W/(s-as) := hΔ.2.trans (min_le_right _ _)
  have hpos : 0 < ks*W/(s-as) := by positivity
  have hst2 : as+ks*W/(1-rc-Δ) ≤ s := by
    have h3 : ks*W/(1-rc-Δ) ≤ s-as := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : ks*W/(s-as) ≤ 1-rc-Δ := by linarith
      rw [div_le_iff₀ h1a] at h4; linarith
    linarith
  exact ⟨by linarith, by linarith, hst2.trans_lt hs1, fun sF sX hsX hsF =>
    h rc Δ sF sX hΔ.1 (by linarith) (by linarith) hst2 hsX hsF⟩

/-! ### Degenerate cases of Theorem S4.3(i) -/

open Polynomial in
/-- With no carried price (`a = 0`) the structural zero `z = 0` of `H` is also a zero of the denominator. -/
theorem supp_S4_3_i_anchor {K : ℕ} (κ : ℝ) (w r : Fin K → ℝ) :
    ((CurrentMM.tfTop κ r).map (algebraMap ℝ ℂ)).eval 0 = 0 ∧
      ((CurrentMM.tfBottom 0 κ w r).map (algebraMap ℝ ℂ)).eval 0 = 0 := by
  constructor
  · simp [CurrentMM.tfTop]
  · rw [CurrentMM.p1_bottom_eval_C]; simp

open Polynomial in
/-- With a zero memory rate the numerator has a double zero at `z = 0`, and `z = 0` is a zero of the denominator. -/
theorem supp_S4_3_i_zero_rate {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (i : Fin K) (hi : r i = 0) :
    (X^2 ∣ CurrentMM.tfTop κ r) ∧ ((CurrentMM.tfBottom a κ w r).map (algebraMap ℝ ℂ)).eval 0 = 0 := by
  constructor
  · have h : (X : ℝ[X]) ∣ CurrentMM.tfDen r := by
      unfold CurrentMM.tfDen
      refine (dvd_of_eq ?_).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      simp [hi]
    unfold CurrentMM.tfTop
    rw [pow_two]
    exact mul_dvd_mul (dvd_mul_left _ _) h
  · rw [CurrentMM.p1_bottom_eval_C]
    have : ∏ j, ((0:ℂ)-(r j:ℂ)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [this]; simp

/-! ### The matching upper bound in equilibrium -/

open CurrentMM (deconv observedTaps)
open Paper1Revision41 (PronyClass PronyRecovers)

/-- **Recovery of offsets and weights from averaged reset experiments.** The theorem `prop:esprit` with the bound on
the rescaled rates as well as on the weights. -/
theorem reset_recovery {K : ℕ} (hK : 1 ≤ K) (a κ : ℝ) (hκ : κ ≠ 0) (cls : PronyClass K) (rc : ℝ) (hrc : |rc| < 1) :
    ∃ c₀ > 0, ∃ L > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1-|rc| → ∀ s ∈ cls.S, ∀ ω : Fin K → ℝ,
      (∀ i, ω i ∈ Icc cls.ωmin cls.ωmax) → ∀ h : ℕ → ℝ, h 0 = κ →
      (∀ t, h (t+1) = a*h t+κ*∑ j ∈ Finset.range (t+1), (∑ i, ω i*(rc+Δ*s i)^j)*h (t-j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ} (_hN : 0 < N) (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ β : ℝ, 0 < β → β < 1 →
        Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹ ≤ c₀/Real.sqrt (Real.log (4*K/β)) →
        P.real {ω' | ¬ PronyRecovers K rc Δ (deconv a κ (observedTaps κ h (fun t => (∑ n, ξ n t ω')/N))) s ω
          (L*Real.sqrt (Real.log (4*K/β))*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹))} ≤ β := by
  obtain ⟨c₁, hc₁, L, hL, hdet⟩ := Paper1Revision41.kernel_prony_deterministic cls.S cls.compact cls.γ cls.γpos
    cls.sep cls.box cls.ωmin cls.ωmax cls.ωmin_pos cls.ωle
  set M : ℝ := K*cls.ωmax with hM
  have hωM : 0 ≤ cls.ωmax := cls.ωmin_pos.le.trans cls.ωle
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hωM
  obtain ⟨B, hB0, hBnd⟩ := CurrentMM.p1_response_bound a κ M hM0 (2*K)
  obtain ⟨C, hC0, hCp⟩ := CurrentMM.p1_deconv_perturb a κ M B hκ hM0 hB0 (2*K) (2*K)
  set C1 : ℝ := 2^(2*K)*(C+1)*Real.sqrt 2 with hC1
  have hC1pos : 0 < C1 := by positivity
  refine ⟨min (c₁/C1) (1/Real.sqrt 2), by positivity, L*C1, by positivity, ?_⟩
  intro Δ hΔ0 hΔ1 s hs ω hω h h0 hrec Ω _ P _ N hN ξ v hv hind hsub β hβ hβ1 hεN
  have hΔle1 : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  set lg := Real.log (4*K/β) with hlg
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlg0 : 0 < lg := Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith)
  set lam := Real.sqrt lg with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hlg0
  set D := Δ^(2*K-1) with hD
  have hD0 : 0 < D := pow_pos hΔ0 _
  have hDinv : 1 ≤ D⁻¹ := one_le_inv₀ hD0 |>.mpr (pow_le_one₀ hΔ0.le hΔle1)
  set εN := Real.sqrt v/Real.sqrt N*D⁻¹ with hεNdef
  set e := Real.sqrt 2*lam*Real.sqrt v/Real.sqrt N with he
  have he0 : 0 ≤ e := by positivity
  have hlame : lam*εN ≤ min (c₁/C1) (1/Real.sqrt 2) := by
    have := hεN; rw [le_div_iff₀ hlam0] at this; linarith
  have he_le : e ≤ Real.sqrt 2*(lam*εN) := by
    have hx : 0 ≤ Real.sqrt 2*lam*(Real.sqrt v/Real.sqrt N) := by positivity
    calc e = Real.sqrt 2*lam*(Real.sqrt v/Real.sqrt N) := by rw [he]; ring
      _ ≤ Real.sqrt 2*lam*(Real.sqrt v/Real.sqrt N)*D⁻¹ := le_mul_of_one_le_right hx hDinv
      _ = Real.sqrt 2*(lam*εN) := by rw [hεNdef]; ring
  have he1 : e ≤ 1 := by
    have hs2 : 0 < Real.sqrt 2 := by positivity
    calc e ≤ Real.sqrt 2*(lam*εN) := he_le
      _ ≤ Real.sqrt 2*(1/Real.sqrt 2) := mul_le_mul_of_nonneg_left (hlame.trans (min_le_right _ _)) hs2.le
      _ = 1 := by field_simp
  have hδeq : 2^(2*K)*(C*e)*D⁻¹ = 2^(2*K)*C*Real.sqrt 2*(lam*εN) := by rw [he, hεNdef]; ring
  have hlame0 : 0 ≤ lam*εN := by positivity
  have hδle : 2^(2*K)*(C*e)*D⁻¹ ≤ C1*(lam*εN) := by
    rw [hδeq, hC1]
    gcongr
    linarith
  have hδc : C1*(lam*εN) ≤ c₁ := by
    have := hlame.trans (min_le_left _ _)
    rw [le_div_iff₀ hC1pos] at this; linarith
  refine le_trans (measureReal_mono ?_) (CurrentMM.p1_noise_union P hN ξ v hv hind hsub hK hβ hβ1)
  intro ω' hω'
  by_contra hgood
  apply hω'
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hgood
  have hclose : ∀ t ≤ 2*K, |observedTaps κ h (fun t => (∑ n, ξ n t ω')/N) t-h t| ≤ e := by
    intro t ht
    unfold CurrentMM.observedTaps
    split_ifs with h0t
    · subst h0t; rw [h0, sub_self, abs_zero]; exact he0
    · rw [add_sub_cancel_left]
      exact (hgood t (Finset.mem_Icc.mpr ⟨by omega, ht⟩)).le
  have hr (i : Fin K) : |rc+Δ*s i| ≤ 1 := by
    calc |rc+Δ*s i| ≤ |rc|+|Δ*s i| := abs_add_le _ _
      _ = |rc|+Δ*|s i| := by rw [abs_mul, abs_of_pos hΔ0]
      _ ≤ |rc|+Δ*1 := by have := mul_le_mul_of_nonneg_left (cls.box s hs i) hΔ0.le; linarith
      _ ≤ 1 := by linarith
  have hkM (j : ℕ) : |∑ i, ω i*(rc+Δ*s i)^j| ≤ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |ω i*(rc+Δ*s i)^j| ≤ ∑ _i : Fin K, cls.ωmax := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow, abs_of_pos (cls.ωmin_pos.trans_le (hω i).1)]
          calc ω i*|rc+Δ*s i|^j ≤ cls.ωmax*1 :=
                mul_le_mul (hω i).2 (pow_le_one₀ (abs_nonneg _) (hr i)) (pow_nonneg (abs_nonneg _) _) hωM
            _ = cls.ωmax := mul_one _
      _ = M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdec (j : ℕ) : deconv a κ h j = ∑ i, ω i*(rc+Δ*s i)^j := CurrentMM.p1_deconv_true a κ hκ _ h h0 hrec j
  have hpert (t : ℕ) (ht : t < 2*K) :
      |deconv a κ (observedTaps κ h (fun t => (∑ n, ξ n t ω')/N)) t-Paper1Revision41.atomTaps rc Δ s ω t| ≤ C*e := by
    have := hCp h _ e he0 he1 hclose (hBnd _ h h0 hrec hkM) (fun t _ => by rw [hdec]; exact hkM t) t ht ht
    rw [hdec] at this
    exact this
  obtain ⟨hex, huniq⟩ := hdet rc Δ hrc hΔ0 hΔ1 s hs ω hω _ (C*e) (by positivity) hpert (hδle.trans hδc)
  refine ⟨hex, fun x hxm hxw hxf i => ?_⟩
  have hfin : L*(2^(2*K)*(C*e)*D⁻¹) ≤ L*C1*lam*εN :=
    (mul_le_mul_of_nonneg_left hδle hL.le).trans (le_of_eq (by ring))
  exact ⟨(huniq x hxm hxw hxf i).1.trans hfin, (huniq x hxm hxw hxf i).2.trans hfin⟩

/-- The reset price of an equilibrium satisfies the closed-loop recursion with the effective kernel. -/
theorem resetPrice_recursion {K : ℕ} (E : PosEq K) : resetPrice E 0 = E.kstar ∧
    ∀ t, resetPrice E (t+1) = E.astar*resetPrice E t+
      E.kstar*∑ j ∈ Finset.range (t+1), (∑ i, E.wt i*E.r i^j)*resetPrice E (t-j) := by
  have h := (resetPrice_eq E).2
  refine ⟨by rw [h, CurrentMM.p1_impulse_zero], fun t => ?_⟩
  rw [h, h, CurrentMM.p1_impulse_closed_loop_recursion]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  congr 1
  unfold CurrentMM.cohortKernel
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : effQ E i*effRate E i = E.wt i := div_mul_cancel₀ _ (sub_pos.mpr (E.hr1 i)).ne'
  have e2 : 1-effRate E i = E.r i := by unfold effRate; ring
  rw [e1, e2]

/-- The estimate of the true weight of group `i` from an ordered representation `x` of the estimated effective moments,
for an observer who knows `D` and `ā`. -/
noncomputable def trueWeightEstimate {K : ℕ} (D ab rc Δ : ℝ) (x : CurrentMM.PronyParam K) (i : Fin K) : ℝ :=
  x.2 i*(D-(rc+Δ*x.1 i))/(D-ab)

/-- **Supplement Theorem S3.2(iv), the upper bound in equilibrium.** Fix the class of rescaled effective compositions of
Theorem S4.2, `(a*, κ*)` and the center `r_c ∈ (0,1)`. There are `c₀, L > 0` such that for every spacing and every
equilibrium with these effective parameters under the uniform stability condition, `N` reset experiments with
independent sub-Gaussian noise of variance proxy `σ²` give every true weight `w_i` with error at most
`L √(log(4K/β)) σ N^{-1/2} (Δη)^{-(2K-1)}`, with probability at least `1 - β`, once that scale is below `c₀`. -/
theorem supp_S3_2_iv_upper {K : ℕ} (hK : 1 ≤ K) (as ks : ℝ) (has1 : as < 1) (hks : 0 < ks) (cls : PronyClass K)
    (rc : ℝ) (hrc : 0 < rc) (hrc1 : rc < 1) :
    ∃ c₀ > 0, ∃ L > 0, ∀ Δ : ℝ, 0 < Δ → rc+Δ < 1 → ∀ s ∈ cls.S, ∀ E : PosEq K, E.astar = as → E.kstar = ks →
      (∀ i, E.r i = rc+Δ*s i) → (∀ i, E.wt i ∈ Icc cls.ωmin cls.ωmax) → as+ks*(∑ i, E.wt i)/(1-(rc+Δ)) < 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ} (_hN : 0 < N) (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ β : ℝ, 0 < β → β < 1 →
        Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹ ≤ c₀/Real.sqrt (Real.log (4*K/β)) →
        P.real {ω' | ¬ ((∃ x : CurrentMM.PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧ CurrentMM.momentMap K x =
            Paper1Revision41.kernelMomentEstimate K rc Δ
              (deconv as ks (observedTaps ks (resetPrice E) (fun t => (∑ n, ξ n t ω')/N)))) ∧
          ∀ x : CurrentMM.PronyParam K, StrictMono x.1 → (∀ i, x.2 i ≠ 0) → CurrentMM.momentMap K x =
            Paper1Revision41.kernelMomentEstimate K rc Δ
              (deconv as ks (observedTaps ks (resetPrice E) (fun t => (∑ n, ξ n t ω')/N))) →
            ∀ i, |trueWeightEstimate E.D E.ab rc Δ x i-E.w i| ≤
              L*Real.sqrt (Real.log (4*K/β))*(Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹))} ≤ β := by
  have hrca : |rc| < 1 := by rw [abs_of_pos hrc]; exact hrc1
  have hωM : 0 < cls.ωmax := cls.ωmin_pos.trans_le cls.ωle
  have h1a : 0 < 1-as := by linarith
  obtain ⟨c₀, hc₀, L, hL, hrec⟩ := reset_recovery hK as ks hks.ne' cls rc hrca
  refine ⟨c₀, hc₀, 1/(1-as)*L+(cls.ωmax+L*c₀)/(rc*(1-as))*L, by positivity, ?_⟩
  intro Δ hΔ hΔ1 s hs E has' hks' hr hω hstab Ω _ P _ N hN ξ v hv hind hsub β hβ hβ1 hεN
  obtain ⟨h0, h1⟩ := resetPrice_recursion E
  rw [hks'] at h0
  rw [has', hks'] at h1
  simp only [hr] at h1
  refine le_trans (measureReal_mono ?_) (hrec Δ hΔ (by rw [abs_of_pos hrc]; linarith) s hs E.wt hω (resetPrice E) h0 h1
    P hN ξ v hv hind hsub β hβ hβ1 hεN)
  intro ω' hω' hgood
  apply hω'
  obtain ⟨hex, huniq⟩ := hgood
  refine ⟨hex, fun x hx1 hx2 hx3 i => ?_⟩
  obtain ⟨e1, e2⟩ := huniq x hx1 hx2 hx3 i
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlam0 : 0 < Real.sqrt (Real.log (4*K/β)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith))
  set lam := Real.sqrt (Real.log (4*K/β)) with hlam
  set εN := Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹ with hεNd
  have hεN0 : 0 ≤ εN := by positivity
  have herr : L*lam*εN ≤ L*c₀ := by
    rw [le_div_iff₀ hlam0] at hεN
    rw [mul_assoc, mul_comm lam]; exact mul_le_mul_of_nonneg_left hεN hL.le
  -- the dealer root exceeds `r_c`
  have hD0 := E.D_pos
  have hab : E.ab = as*E.D := by rw [← has']; unfold PosEq.astar; rw [div_mul_cancel₀ _ hD0.ne']
  have hκD : E.κ = ks*E.D := by rw [← hks']; unfold PosEq.kstar; rw [div_mul_cancel₀ _ hD0.ne']
  have hDab : E.D-E.ab = E.D*(1-as) := by rw [hab]; ring
  have hDval : E.D = 1-ks*(∑ i, E.wt i)/(1-as) := by
    have e : ∑ i, E.wt i = E.D*(1-as)*∑ i, E.w i/(E.D-E.r i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold PosEq.wt; rw [hDab]; ring
    have h2 := E.hcoh
    rw [hκD] at h2
    rw [e]
    have h3 : ks*(E.D*(1-as)*∑ i, E.w i/(E.D-E.r i))/(1-as) = ks*E.D*∑ i, E.w i/(E.D-E.r i) := by field_simp
    rw [h3]; exact h2
  have hDrc : rc+Δ < E.D := by
    have h2 : 0 < 1-(rc+Δ) := by linarith
    have h3 : ks*(∑ i, E.wt i)/(1-(rc+Δ)) < 1-as := by linarith
    rw [div_lt_iff₀ h2] at h3
    have h4 : ks*(∑ i, E.wt i)/(1-as) < 1-(rc+Δ) := by rw [div_lt_iff₀ h1a]; linarith
    rw [hDval]; linarith
  have hmap := (supp_S3_2_iv_branch E (sF := Real.sqrt E.sF2) (sX := Real.sqrt E.sX2) (Real.sqrt_pos.mpr E.hsF2)
    (Real.sqrt_pos.mpr E.hsX2) (Real.sq_sqrt E.hsF2.le).symm (Real.sq_sqrt E.hsX2.le).symm).2.2
    E.D E.ab (E.r i) (rc+Δ*x.1 i) (E.wt i) (x.2 i) (cls.ωmax+L*c₀) E.D_gt_ab (E.hr0 i) (E.hDr i).le (by
      have h2 := abs_le.mp e2
      have h3 := (hω i).1
      have h4 := (hω i).2
      have h5 := cls.ωmin_pos
      have h6 : 0 < L*c₀ := mul_pos hL hc₀
      rw [abs_le]; constructor <;> linarith)
  have hw : E.wt i*(E.D-E.r i)/(E.D-E.ab) = E.w i := by
    have h2 := (sub_pos.mpr (E.hDr i)).ne'
    have h3 := (sub_pos.mpr E.D_gt_ab).ne'
    unfold PosEq.wt; field_simp
  rw [hw, abs_sub_comm, abs_sub_comm (E.wt i), abs_sub_comm (E.r i)] at hmap
  refine hmap.trans ?_
  have hΔ2 : Δ ≤ 1 := by linarith
  have q1 : E.D/(E.D-E.ab) = 1/(1-as) := by rw [hDab]; field_simp
  have q2 : |rc+Δ*x.1 i-E.r i| ≤ L*lam*εN := by
    have e : rc+Δ*x.1 i-E.r i = Δ*(x.1 i-s i) := by rw [hr i]; ring
    rw [e, abs_mul, abs_of_pos hΔ]
    calc Δ*|x.1 i-s i| ≤ 1*(L*lam*εN) := mul_le_mul hΔ2 e1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have q3 : (cls.ωmax+L*c₀)/(E.D-E.ab) ≤ (cls.ωmax+L*c₀)/(rc*(1-as)) := by
    rw [hDab]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) h1a.le)
  rw [q1]
  calc 1/(1-as)*|x.2 i-E.wt i|+(cls.ωmax+L*c₀)/(E.D-E.ab)*|rc+Δ*x.1 i-E.r i| ≤
        1/(1-as)*(L*lam*εN)+(cls.ωmax+L*c₀)/(rc*(1-as))*(L*lam*εN) :=
        add_le_add (mul_le_mul_of_nonneg_left e2 (by positivity)) (mul_le_mul q3 q2 (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- **The sample requirement.** For every accuracy `ε` and confidence `1 - β` there is `C'`, fixed before the spacing
and the equilibrium, such that `N ≥ C' σ² (Δη)^{-(4K-2)}` reset experiments recover every true weight within `ε` with
probability at least `1 - β`. With `main_5_3_iv_uniform` this is the order `σ² (Δη)^{-(4K-2)}` of Theorem S3.2(iv). -/
theorem supp_S3_2_iv_sample {K : ℕ} (hK : 1 ≤ K) (as ks : ℝ) (has1 : as < 1) (hks : 0 < ks) (cls : PronyClass K)
    (rc : ℝ) (hrc : 0 < rc) (hrc1 : rc < 1) (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C' > 0, ∀ Δ : ℝ, 0 < Δ → rc+Δ < 1 → ∀ s ∈ cls.S, ∀ E : PosEq K, E.astar = as → E.kstar = ks →
      (∀ i, E.r i = rc+Δ*s i) → (∀ i, E.wt i ∈ Icc cls.ωmin cls.ωmax) → as+ks*(∑ i, E.wt i)/(1-(rc+Δ)) < 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ} (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) → C'*v/Δ^(4*K-2) ≤ N →
        P.real {ω' | ¬ ((∃ x : CurrentMM.PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧ CurrentMM.momentMap K x =
            Paper1Revision41.kernelMomentEstimate K rc Δ
              (deconv as ks (observedTaps ks (resetPrice E) (fun t => (∑ n, ξ n t ω')/N)))) ∧
          ∀ x : CurrentMM.PronyParam K, StrictMono x.1 → (∀ i, x.2 i ≠ 0) → CurrentMM.momentMap K x =
            Paper1Revision41.kernelMomentEstimate K rc Δ
              (deconv as ks (observedTaps ks (resetPrice E) (fun t => (∑ n, ξ n t ω')/N))) →
            ∀ i, |trueWeightEstimate E.D E.ab rc Δ x i-E.w i| ≤ ε)} ≤ β := by
  obtain ⟨c₀, hc₀, L, hL, h⟩ := supp_S3_2_iv_upper hK as ks has1 hks cls rc hrc hrc1
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hlam0 : 0 < Real.sqrt (Real.log (4*K/β)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith))
  set lam := Real.sqrt (Real.log (4*K/β)) with hlam
  set τ := min (c₀/lam) (ε/(L*lam)) with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨1/τ^2, by positivity, ?_⟩
  intro Δ hΔ hΔ1 s hs E has' hks' hr hω hstab Ω _ P _ N ξ v hv hind hsub hN
  have hvr : (0:ℝ) < v := hv
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hscale : Real.sqrt v/Real.sqrt N*(Δ^(2*K-1))⁻¹ ≤ τ := by
    rw [← Real.sqrt_div hvr.le]
    have h1 : (v:ℝ)/N ≤ (τ*Δ^(2*K-1))^2 := by
      rw [mul_pow, ← pow_mul, show (2*K-1)*2 = 4*K-2 by omega, div_le_iff₀ hNr]
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hN
      linarith
    have h2 : Real.sqrt ((v:ℝ)/N) ≤ τ*Δ^(2*K-1) := Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h2
  refine le_trans (measureReal_mono ?_) (h Δ hΔ hΔ1 s hs E has' hks' hr hω hstab P hN0 ξ v hv hind hsub β hβ hβ1
    (hscale.trans (min_le_left _ _)))
  intro ω' hω' hgood
  refine hω' ⟨hgood.1, fun x hx1 hx2 hx3 i => (hgood.2 x hx1 hx2 hx3 i).trans ?_⟩
  have h3 := hscale.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3
  linarith

end Paper1Revision88
