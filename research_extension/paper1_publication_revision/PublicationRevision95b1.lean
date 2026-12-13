import PublicationRevision91e
import CurrentProofs.Paper1PronyUpper

/-!
# Paper 1, Revision 95b1: independent normal records, tests and procedures

Tools for the reset experiments of Online Supplement Section `sec:supervision`.

* `normalLaw m v`: independent normal coordinates with means `m i` and variances `v i`, over any finite index set.
  `normal_two_point`: if a test tells two such laws apart with error probabilities `α, β`, then
  `4 (1-α-β)² ≤ ∑ i, (m i - m' i)² / v i`. The variances may differ between coordinates.
* `recordMean`, `recordLaw`: `N` independent experiments with the price response at dates `t < T` (noise variance `σ²`)
  and the flow responses of the classes `j : J` at dates `t < T'` (noise variance `σ_f²`). With `J = Empty` only prices
  are recorded.
* `Recovers`, `leastCount`: a measurable procedure within `tol` of a target with probability at least `1 - α` over a
  class, and the least number of experiments for which one exists.
* `exists_selector`: a measurable choice of a member of a class whose predicted averages are close to the data.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision91

section Normal

variable {ι : Type*} [Fintype ι]

/-- Independent normal coordinates with means `m i` and variances `v i`. -/
noncomputable def normalLaw (m : ι → ℝ) (v : ι → ℝ≥0) : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (m i) (v i)

instance (m : ι → ℝ) (v : ι → ℝ≥0) : IsProbabilityMeasure (normalLaw m v) := by unfold normalLaw; infer_instance

/-- Every such law is the image of one standard record under a measurable map that does not depend on the means once
they are rescaled. -/
theorem normalLaw_eq_map (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    ∃ g : ObservationRecord (Fintype.card ι) → ι → ℝ, Measurable g ∧ ∀ m : ι → ℝ,
      normalLaw m v = (gaussianRecordLaw (Fintype.card ι)
        (fun k => m ((Fintype.equivFin ι).symm k)/Real.sqrt (v ((Fintype.equivFin ι).symm k))) 1).map g := by
  classical
  set e := Fintype.equivFin ι
  let s : ι → ℝ := fun i => Real.sqrt (v i)
  have hs (i : ι) : s i ≠ 0 := (Real.sqrt_pos.mpr (by have := hv i; positivity)).ne'
  let f : (Fin (Fintype.card ι) → ℝ) → ι → ℝ := fun x i => s i*x (e i)
  have hf : Measurable f := by fun_prop
  refine ⟨f ∘ recordVec _, hf.comp (measurable_recordVec _), fun m => ?_⟩
  rw [← Measure.map_map hf (measurable_recordVec _), map_recordVec]
  have h1 := (measurePreserving_piCongrLeft (fun i => gaussianReal (m i/s i) 1) e.symm).map_eq
  have e2 : f = (fun (x : ι → ℝ) i => s i*x i) ∘ (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) := by
    funext x i
    simp only [f, Function.comp_apply]
    congr 1
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm x (e i)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  rw [e2, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), h1]
  unfold normalLaw
  rw [Measure.pi_map_pi (fun i => by fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · rw [mul_div_cancel₀ _ (hs i)]
  · ext
    simp [s, Real.sq_sqrt]

/-- **Two points, any variances.** A test with error probabilities `α` and `β` needs
`4 (1 - α - β)² ≤ ∑ (m i - m' i)²/v i`. -/
theorem normal_two_point (m m' : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) (A : Set (ι → ℝ)) (hA : MeasurableSet A)
    (α β : ℝ) (hab : α+β ≤ 1) (h0 : (normalLaw m v).real A ≤ α) (h1 : (normalLaw m' v).real Aᶜ ≤ β) :
    4*(1-α-β)^2 ≤ ∑ i, (m i-m' i)^2/v i := by
  obtain ⟨g, hg, hmap⟩ := normalLaw_eq_map v hv
  have h := p1_test_error_kl_lower_bound_general _ _ hA α β hab h0 h1
  rw [hmap m, hmap m'] at h
  have h2 := h.trans (klDiv_map_le _ _ hg)
  rw [gaussian_record_equal_variance_kl _ _ 1 one_ne_zero] at h2
  have hnn : 0 ≤ ∑ i, (m i-m' i)^2/(v i:ℝ) := Finset.sum_nonneg fun i _ => by positivity
  have e : (∑ k, (m ((Fintype.equivFin ι).symm k)/Real.sqrt (v ((Fintype.equivFin ι).symm k))-
      m' ((Fintype.equivFin ι).symm k)/Real.sqrt (v ((Fintype.equivFin ι).symm k)))^2) = ∑ i, (m i-m' i)^2/(v i:ℝ) := by
    rw [← (Fintype.equivFin ι).symm.sum_comp fun i => (m i-m' i)^2/(v i:ℝ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (by positivity)]
  rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  simp only [NNReal.coe_one, mul_one] at h2
  linarith

end Normal

section Experiments

variable {J : Type*} [Fintype J]

/-- Means of one experiment: the price response at dates `t < T`, then the flow responses of the recorded classes at
dates `t < T'`. -/
def recordMean (T T' : ℕ) (υ : ℕ → ℝ) (f : J → ℕ → ℝ) : Fin T ⊕ J × Fin T' → ℝ :=
  Sum.elim (fun t => υ t) (fun q => f q.1 q.2)

/-- Noise variances of one experiment: `σ²` on prices, `σ_f²` on flows. -/
def recordVar (J : Type*) (T T' : ℕ) (σ2 σf2 : ℝ≥0) : Fin T ⊕ J × Fin T' → ℝ≥0 :=
  Sum.elim (fun _ => σ2) (fun _ => σf2)

/-- **The record of `N` independent reset experiments**: prices at dates `0, …, T-1` and the flows of the classes `J`
at dates `0, …, T'-1`, each with independent normal noise. -/
noncomputable def recordLaw (N T T' : ℕ) (υ : ℕ → ℝ) (f : J → ℕ → ℝ) (σ2 σf2 : ℝ≥0) :
    Measure (Fin N × (Fin T ⊕ J × Fin T') → ℝ) :=
  normalLaw (fun p => recordMean T T' υ f p.2) (fun p => recordVar J T T' σ2 σf2 p.2)

instance (N T T' : ℕ) (υ : ℕ → ℝ) (f : J → ℕ → ℝ) (σ2 σf2 : ℝ≥0) :
    IsProbabilityMeasure (recordLaw N T T' υ f σ2 σf2) := by
  unfold recordLaw; infer_instance

/-- **Testing two economies from `N` experiments.** -/
theorem record_two_point (N T T' : ℕ) (υ υ' : ℕ → ℝ) (f f' : J → ℕ → ℝ) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0)
    (A : Set (Fin N × (Fin T ⊕ J × Fin T') → ℝ)) (hA : MeasurableSet A) (α β : ℝ) (hab : α+β ≤ 1)
    (h0 : (recordLaw N T T' υ f σ2 σf2).real A ≤ α) (h1 : (recordLaw N T T' υ' f' σ2 σf2).real Aᶜ ≤ β) :
    4*(1-α-β)^2 ≤ N*((∑ t ∈ Finset.range T, |υ t-υ' t|)^2/σ2+∑ j, (∑ t ∈ Finset.range T', |f j t-f' j t|)^2/σf2) := by
  have hv (p : Fin N × (Fin T ⊕ J × Fin T')) : recordVar J T T' σ2 σf2 p.2 ≠ 0 := by
    rcases p with ⟨n, t | q⟩
    · exact hσ
    · exact hσf
  refine (normal_two_point _ _ _ hv A hA α β hab h0 h1).trans ?_
  have hsq (T : ℕ) (z : ℕ → ℝ) : ∑ t : Fin T, (z t)^2 ≤ (∑ t ∈ Finset.range T, |z t|)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (z t)^2)]
    calc (∑ t ∈ Finset.range T, (z t)^2) = ∑ t ∈ Finset.range T, |z t|^2 :=
          Finset.sum_congr rfl fun t _ => (sq_abs _).symm
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.sum_prod_type]
  simp only []
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [recordMean, recordVar, Sum.elim_inl, Sum.elim_inr]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hsq T fun t => υ t-υ' t) (NNReal.coe_nonneg _)
  · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hsq T' fun t => f j t-f' j t) (NNReal.coe_nonneg _)

/-- The average over the experiments of one coordinate of the record. -/
noncomputable def avg {N : ℕ} {I : Type*} (x : Fin N × I → ℝ) (i : I) : ℝ := (∑ n, x (n, i))/N

theorem measurable_avg {N : ℕ} {I : Type*} (i : I) : Measurable fun x : Fin N × I → ℝ => avg x i := by
  unfold avg; fun_prop

/-- **Tail of an average**: `P(|avg - mean| ≥ e) ≤ 2 exp(-N e²/(2 V))` for every `V` above the variance. -/
theorem avg_tail {N : ℕ} (hN : 0 < N) {I : Type*} [Fintype I] (m : I → ℝ) (v : I → ℝ≥0) (V : ℝ≥0) (i : I) (hV : v i ≤ V)
    (e : ℝ) (he : 0 ≤ e) :
    (normalLaw (fun p : Fin N × I => m p.2) (fun p => v p.2)).real {x | e ≤ |avg x i-m i|} ≤
      2*Real.exp (-(N*e^2)/(2*V)) := by
  classical
  set P := normalLaw (fun p : Fin N × I => m p.2) (fun p => v p.2) with hP
  let ξ : Fin N → (Fin N × I → ℝ) → ℝ := fun n x => x (n, i)-m i
  have hind0 : iIndepFun (fun (p : Fin N × I) (x : Fin N × I → ℝ) => x p) P :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hind : iIndepFun ξ P := (hind0.precomp (g := fun n : Fin N => (n, i)) fun a b h => (Prod.ext_iff.mp h).1).comp
    (fun _ z => z-m i) fun _ => by fun_prop
  have hsub (n : Fin N) : HasSubgaussianMGF (ξ n) V P := by
    have hl : P.map (ξ n) = gaussianReal 0 (v i) := by
      have h1 : P.map (fun x => x (n, i)) = gaussianReal (m i) (v i) := (measurePreserving_eval _ (n, i)).map_eq
      have h2 : ξ n = (fun z => z-m i) ∘ fun x => x (n, i) := rfl
      rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_sub_const, sub_self]
    have h3 := p1_gaussian_hasSubgaussianMGF (v i)
    rw [← hl] at h3
    have h4 : HasSubgaussianMGF (ξ n) (v i) P := h3.of_map (by fun_prop)
    refine ⟨h4.integrable_exp_mul, fun t => (h4.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    have : (v i:ℝ) ≤ V := hV
    gcongr
  have h := p1_mean_noise_tail P hN ξ V hind hsub he
  refine le_trans (measureReal_mono (fun x hx => ?_)) h
  have hNr : (N:ℝ) ≠ 0 := by positivity
  have e1 : (∑ n, ξ n x)/N = avg x i-m i := by
    simp only [ξ, avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simpa only [Set.mem_ofPred_eq, e1] using hx

/-- **All averages of a finite set of coordinates at once.** -/
theorem avg_union {N : ℕ} (hN : 0 < N) {I : Type*} [Fintype I] (m : I → ℝ) (v : I → ℝ≥0) (V : ℝ≥0) (hV : ∀ i, v i ≤ V)
    {H : Type*} (s : Finset H) (c : H → I) (e : ℝ) (he : 0 ≤ e) :
    (normalLaw (fun p : Fin N × I => m p.2) (fun p => v p.2)).real {x | ¬ ∀ h ∈ s, |avg x (c h)-m (c h)| < e} ≤
      s.card*(2*Real.exp (-(N*e^2)/(2*V))) := by
  have hsub : {x : Fin N × I → ℝ | ¬ ∀ h ∈ s, |avg x (c h)-m (c h)| < e} ⊆
      ⋃ h ∈ s, {x | e ≤ |avg x (c h)-m (c h)|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨h, hh, hx⟩ := hx
    exact Set.mem_biUnion hh hx
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun h _ => avg_tail hN m v V (c h) (hV _) e he

end Experiments

section Procedures

/-- One member of a class of economies, as far as an experiment is concerned: the price response, the flow responses of
the recorded classes, and the vector to be recovered. -/
structure Member (J : Type*) (K : ℕ) where
  price : ℕ → ℝ
  flow : J → ℕ → ℝ
  target : Fin K → ℝ

variable {J : Type*} [Fintype J] {K : ℕ}

/-- Some measurable procedure is within `tol` of every coordinate of the target with probability at least `1 - α`, for
every member of the class, from `N` experiments. -/
def Recovers (N T T' : ℕ) (σ2 σf2 : ℝ≥0) (tol α : ℝ) (P : Set (Member J K)) : Prop :=
  ∃ est : (Fin N × (Fin T ⊕ J × Fin T') → ℝ) → Fin K → ℝ, Measurable est ∧
    ∀ p ∈ P, (recordLaw N T T' p.price p.flow σ2 σf2).real {x | ¬ ∀ i, |est x i-p.target i| ≤ tol} ≤ α

/-- The least number of experiments for which a procedure exists. -/
noncomputable def leastCount (T T' : ℕ) (σ2 σf2 : ℝ≥0) (tol α : ℝ) (P : Set (Member J K)) : ℕ :=
  sInf {N | Recovers N T T' σ2 σf2 tol α P}

theorem leastCount_le {N T T' : ℕ} {σ2 σf2 : ℝ≥0} {tol α : ℝ} {P : Set (Member J K)}
    (h : Recovers N T T' σ2 σf2 tol α P) :
    leastCount T T' σ2 σf2 tol α P ≤ N := Nat.sInf_le h

theorem leastCount_mem {N T T' : ℕ} {σ2 σf2 : ℝ≥0} {tol α : ℝ} {P : Set (Member J K)}
    (h : Recovers N T T' σ2 σf2 tol α P) :
    Recovers (leastCount T T' σ2 σf2 tol α P) T T' σ2 σf2 tol α P :=
        Nat.sInf_mem (s := {N | Recovers N T T' σ2 σf2 tol α P}) ⟨N, h⟩

/-- **Recovery decides between two members.** If a coordinate of their targets differs by more than `2 tol`, then
`4 (1-2α)² ≤ N I`, where `I` bounds the squared absolute sums of the differences of the mean responses over the noise
variances. -/
theorem recovers_lower {N T T' : ℕ} {σ2 σf2 : ℝ≥0} (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) {tol α : ℝ} (hα : α ≤ 1/2)
    {P : Set (Member J K)} (h : Recovers N T T' σ2 σf2 tol α P) (p p' : Member J K) (hp : p ∈ P) (hp' : p' ∈ P)
    (i : Fin K)
    (hgap : 2*tol < |p.target i-p'.target i|) :
    4*(1-2*α)^2 ≤ N*((∑ t ∈ Finset.range T, |p.price t-p'.price t|)^2/σ2+
      ∑ j, (∑ t ∈ Finset.range T', |p.flow j t-p'.flow j t|)^2/σf2) := by
  obtain ⟨est, hest, hall⟩ := h
  let A : Set (Fin N × (Fin T ⊕ J × Fin T') → ℝ) := {x | ¬ ∀ i, |est x i-p.target i| ≤ tol}
  have hm (q : Fin K → ℝ) : MeasurableSet {x | ¬ ∀ i, |est x i-q i| ≤ tol} := by
    have : {x | ∀ i, |est x i-q i| ≤ tol} = ⋂ i, {x | |est x i-q i| ≤ tol} := by ext; simp
    refine MeasurableSet.compl (s := {x | ∀ i, |est x i-q i| ≤ tol}) ?_
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp (((measurable_pi_apply i).comp hest).sub_const _)) measurable_const
  have hsub : Aᶜ ⊆ {x | ¬ ∀ i, |est x i-p'.target i| ≤ tol} := by
    intro x hx hx'
    have h1 : ∀ i, |est x i-p.target i| ≤ tol := not_not.mp hx
    have h2 := abs_sub_le (p.target i) (est x i) (p'.target i)
    rw [abs_sub_comm (p.target i) (est x i)] at h2
    linarith [h1 i, hx' i]
  have := record_two_point N T T' p.price p'.price p.flow p'.flow σ2 σf2 hσ hσf A (hm _) α α (by linarith) (hall p hp)
    ((measureReal_mono hsub).trans (hall p' hp'))
  rwa [show 1-α-α = 1-2*α by ring] at this

/-- **A measurable choice.** For every class `Θ` and prediction map `F` there is a measurable map from data to targets
that, whenever the data are within `e` of the prediction of some member, returns the target of a member whose
prediction is within `e` of the data. -/
theorem exists_selector {X A : Type*} [MeasurableSpace X] {n : ℕ} (Θ : Set A) (F : A → Fin n → ℝ) (τ : A → Fin K → ℝ)
    (D : X → Fin n → ℝ) (hD : Measurable D) (e : ℝ) :
    ∃ est : X → Fin K → ℝ, Measurable est ∧
      ∀ x, (∃ θ ∈ Θ, dist (D x) (F θ) < e) → ∃ θ ∈ Θ, dist (D x) (F θ) < e ∧ est x = τ θ := by
  classical
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · exact ⟨fun _ => 0, measurable_const, fun x ⟨θ, hθ, _⟩ => absurd hθ (Set.notMem_empty _)⟩
  obtain ⟨c, hcs, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (F '' Θ)).exists_countable_dense_subset
  have hcne : c.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcd
    exact hcd ⟨θ₀, hθ₀, rfl⟩
  obtain ⟨y, hy⟩ := hcc.exists_eq_range hcne
  have hmem (k : ℕ) : ∃ θ ∈ Θ, F θ = y k := hcs (hy ▸ Set.mem_range_self k)
  choose u hu hFu using hmem
  let p : X → ℕ → Prop := fun x k => dist (D x) (F (u k)) < e ∨ ∀ m, ¬ dist (D x) (F (u m)) < e
  have hp (x : X) : ∃ k, p x k := by
    by_cases h : ∃ k, dist (D x) (F (u k)) < e
    · obtain ⟨k, hk⟩ := h; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr (not_exists.mp h)⟩
  have hball (k : ℕ) : MeasurableSet {x | dist (D x) (F (u k)) < e} :=
    measurableSet_lt (hD.dist measurable_const) measurable_const
  have hpm (k : ℕ) : MeasurableSet {x | p x k} := by
    have : {x | p x k} = {x | dist (D x) (F (u k)) < e} ∪ ⋂ m, {x | dist (D x) (F (u m)) < e}ᶜ := by ext; simp [p]
    rw [this]
    exact (hball k).union (MeasurableSet.iInter fun m => (hball m).compl)
  refine ⟨fun x => τ (u (Nat.find (hp x))), (measurable_from_top (f := fun k => τ (u k))).comp
      (measurable_find hp hpm), ?_⟩
  rintro x ⟨θ, hθ, hθe⟩
  have hex : ∃ k, dist (D x) (F (u k)) < e := by
    obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.mp (hcd ⟨θ, hθ, rfl⟩) (e-dist (D x) (F θ)) (by linarith)
    rw [hy] at hz
    obtain ⟨k, rfl⟩ := hz
    refine ⟨k, ?_⟩
    rw [hFu]
    linarith [dist_triangle (D x) (F θ) (y k)]
  refine ⟨_, hu _, ?_, rfl⟩
  rcases Nat.find_spec (hp x) with h | h
  · exact h
  · obtain ⟨k, hk⟩ := hex; exact absurd hk (h k)

end Procedures

end Paper1Revision95B
