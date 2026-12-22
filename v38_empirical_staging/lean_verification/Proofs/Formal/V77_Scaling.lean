import Proofs.Formal.V77_LocalLimit

/-!
# thm:unified_netting_scaling — how the netting atom shrinks with pods and billing periods

Steps are integers (lots); the lot size `δ > 0` multiplies them.

* (i) `scaling_i`: i.i.d. mean-zero increments, any maximal span `d ≥ 1` (the paper: `d ∈ {1,2}`).
* (ii) `scaling_ii_uniform`, `scaling_ii`: inventory-targeting pods.
* (iii) in `V77_Crowding.lean`.
* (iv) `scaling_iv`: drift, Chernoff.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped Real

namespace V77Scaling
open V77LocalLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Maximal span -/

/-- `d` is the maximal lattice span of `X`: `X ∈ a + dℤ` a.s. for some `a`, and no larger span
works. -/
def MaxSpan (P : Measure Ω) (X : Ω → ℤ) (d : ℕ) : Prop :=
  0 < d ∧ (∃ a : ℤ, ∀ᵐ ω ∂P, (d : ℤ) ∣ X ω - a) ∧
    ∀ (d' : ℕ) (a : ℤ), d < d' → ¬ ∀ᵐ ω ∂P, (d' : ℤ) ∣ X ω - a

/-- Inside the dual cell the characteristic function has modulus `< 1` except at `0`. -/
theorem cf_lt_one {X : Ω → ℤ} (hX : Measurable X) {d : ℕ} (hd : MaxSpan P X d) {t : ℝ}
    (ht0 : t ≠ 0) (ht : |t| ≤ π / d) : ‖cf P X t‖ < 1 := by
  refine lt_of_le_of_ne (cf_norm_le X t) fun h1 => ?_
  set u := cf P X t
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  -- `e^{itX}` is a.s. constant
  have hc : ∀ᵐ ω ∂P, cexp (t * (X ω : ℝ) * I) = u := by
    have hi := cf_int (P := P) hX t
    have hz : ∫ ω, (1 - (starRingEnd ℂ u * cexp (t * (X ω : ℝ) * I)).re) ∂P = 0 := by
      have h2 : Integrable (fun ω => (starRingEnd ℂ u * cexp (t * (X ω : ℝ) * I)).re) P :=
        (hi.const_mul _).re
      rw [integral_sub (integrable_const _) h2]
      have h3 : ∫ ω, (starRingEnd ℂ u * cexp (t * (X ω : ℝ) * I)).re ∂P
          = (starRingEnd ℂ u * u).re := by
        have := integral_re (𝕜 := ℂ) (hi.const_mul (starRingEnd ℂ u))
        simp only [RCLike.re_to_complex] at this
        rw [this, integral_const_mul]; rfl
      rw [h3, mul_comm, mul_conj, ofReal_re, normSq_eq_norm_sq, h1]; simp
    have hnn : ∀ ω, (starRingEnd ℂ u * cexp (t * (X ω : ℝ) * I)).re ≤ 1 := fun ω => by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_e, mul_one, RCLike.norm_conj, h1]
    have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hnn ω))
      ((integrable_const _).sub (hi.const_mul _).re)).1 hz
    filter_upwards [h4] with ω hω
    have h5 : (starRingEnd ℂ u * cexp (t * (X ω : ℝ) * I)).re = 1 := by
      simp only [Pi.zero_apply] at hω; linarith
    set y := cexp (t * (X ω : ℝ) * I) with hy
    have h6 : ‖y - u‖ ^ 2 = 0 := by
      have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := normSq_eq_norm_sq u; rw [h1, normSq_apply] at this; nlinarith
      have hy2 : y.re ^ 2 + y.im ^ 2 = 1 := by
        have := normSq_eq_norm_sq y; rw [hy, norm_e, ← hy, normSq_apply] at this; nlinarith
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_re, conj_re, conj_im, sub_re, sub_im] at h5 ⊢
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h6))
  obtain ⟨ω0, h0⟩ := hc.exists
  let H : AddSubgroup ℤ :=
    { carrier := {k | ∃ n : ℤ, t * k = 2 * π * n}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by push_cast; linear_combination hn + hm⟩
      neg_mem' := fun {a} ⟨n, hn⟩ => ⟨-n, by push_cast; linear_combination -hn⟩ }
  have hH : ∀ᵐ ω ∂P, X ω - X ω0 ∈ H := by
    filter_upwards [hc] with ω hω
    have : cexp (t * ((X ω - X ω0 : ℤ) : ℝ) * I) = 1 := by
      have e : (t * ((X ω - X ω0 : ℤ) : ℝ) * I : ℂ) = t * (X ω : ℝ) * I - t * (X ω0 : ℝ) * I := by
        push_cast; ring
      rw [e, exp_sub, hω, h0, div_self]
      rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
    refine ⟨n, ?_⟩
    have h7 : (t * ((X ω - X ω0 : ℤ) : ℝ) : ℂ) = 2 * π * n := by
      apply mul_right_cancel₀ I_ne_zero; rw [hn]; ring
    exact_mod_cast h7
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic H
  have hdvd : ∀ᵐ ω ∂P, g ∣ X ω - X ω0 := by
    filter_upwards [hH] with ω hω
    rw [hg, AddSubgroup.mem_closure_singleton] at hω
    obtain ⟨j, hj⟩ := hω
    exact ⟨j, by rw [← hj]; simp [mul_comm]⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · refine hd.2.2 (d + 1) (X ω0) (Nat.lt_succ_self d) ?_
    filter_upwards [hdvd] with ω hω
    rw [zero_dvd_iff.1 hω]; exact dvd_zero _
  · have hgH : g ∈ H := by rw [hg]; exact AddSubgroup.subset_closure rfl
    obtain ⟨n, hn⟩ := hgH
    have hn0 : n ≠ 0 := by
      rintro rfl
      have : t * (g : ℝ) = 0 := by rw [hn]; simp
      rcases mul_eq_zero.1 this with h | h
      · exact ht0 h
      · exact hg0 (by exact_mod_cast h)
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have habs : |t| * |(g : ℝ)| = 2 * π * |(n : ℝ)| := by
      rw [← abs_mul, hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have hgd : (d : ℝ) < |(g : ℝ)| := by
      by_contra hle
      push Not at hle
      have : |t| * |(g : ℝ)| ≤ π / d * d := by gcongr
      rw [div_mul_cancel₀ _ hd0.ne', habs] at this
      nlinarith [Real.pi_pos]
    have hgd' : d < g.natAbs := by
      have : (d : ℝ) < ((g.natAbs : ℤ) : ℝ) := by
        rw [Int.natCast_natAbs]; push_cast; exact hgd
      exact_mod_cast this
    refine hd.2.2 g.natAbs (X ω0) hgd' ?_
    filter_upwards [hdvd] with ω hω
    exact Int.natAbs_dvd.2 hω

/-- Gap below one away from zero, by compactness. -/
theorem cf_gap {X : Ω → ℤ} (hX : Measurable X) {d : ℕ} (hd : MaxSpan P X d) {η : ℝ} (hη : 0 < η) :
    ∃ r < 1, ∀ t, η ≤ |t| → |t| ≤ π / d → ‖cf P X t‖ ≤ r := by
  have hK : IsCompact {t : ℝ | η ≤ |t| ∧ |t| ≤ π / d} := by
    refine (isCompact_Icc (a := -(π / d)) (b := π / d)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · exact fun t ht => abs_le.1 ht.2
  rcases ({t : ℝ | η ≤ |t| ∧ |t| ≤ π / d}).eq_empty_or_nonempty with h | h
  · exact ⟨0, one_pos, fun t h1 h2 => by
      have : t ∈ {t : ℝ | η ≤ |t| ∧ |t| ≤ π / d} := ⟨h1, h2⟩
      rw [h] at this; exact this.elim⟩
  · obtain ⟨t0, ht0, hmax⟩ := hK.exists_isMaxOn h (cf_continuous hX (P := P)).norm.continuousOn
    refine ⟨‖cf P X t0‖, cf_lt_one hX hd (fun h0 => ?_) ht0.2, fun t h1 h2 => hmax ⟨h1, h2⟩⟩
    have := ht0.1; rw [h0, abs_zero] at this; linarith

/-! ## Sums -/

lemma cf_eq_charFun {X : Ω → ℤ} (hX : Measurable X) (t : ℝ) :
    cf P X t = charFun (P.map fun ω => (X ω : ℝ)) t := by
  have hm : Measurable fun ω => (X ω : ℝ) := (measurable_of_countable fun k : ℤ => (k : ℝ)).comp hX
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]; rfl

lemma cf_sum {ι : Type*} {u : ι → Ω → ℤ} (hm : ∀ i, Measurable (u i)) (hi : iIndepFun u P)
    (i0 : ι) (hid : ∀ i, IdentDistrib (u i) (u i0) P P) (s : Finset ι) (t : ℝ) :
    cf P (fun ω => ∑ i ∈ s, u i ω) t = cf P (u i0) t ^ s.card := by
  have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
  have hi' : iIndepFun (fun i ω => (u i ω : ℝ)) P := hi.comp (fun _ k => (k : ℝ)) fun _ => hc
  rw [cf_eq_charFun (Finset.measurable_sum _ fun i _ => hm i)]
  have h2 := iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := s) (X := fun i ω => (u i ω : ℝ))
    (P := P) (fun i _ => (hc.comp (hm i)).aemeasurable) (hi'.restrict _)
  have e : (fun ω => ((∑ i ∈ s, u i ω : ℤ) : ℝ)) = fun ω => ∑ i ∈ s, (u i ω : ℝ) := by
    funext ω; push_cast; rfl
  rw [e, h2, Finset.prod_apply]
  refine Finset.prod_eq_pow_card fun i _ => ?_
  rw [cf_eq_charFun (hm i0)]
  exact congrArg (fun ν => charFun ν t) ((hid i).comp hc).map_eq

/-- `S_{M,B} = Σ_{m<M} Σ_{t<B} u_{m,t}` in lots. -/
def SMB (u : ℕ × ℕ → Ω → ℤ) (M B : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range M ×ˢ Finset.range B, u i ω

lemma SMB_eq (u : ℕ × ℕ → Ω → ℤ) (M B : ℕ) (ω : Ω) :
    SMB u M B ω = ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range B, u (m, t) ω :=
  Finset.sum_product _ _ _

/-- The netting atom `P(δ·S_{M,B} = 0)`. -/
noncomputable def atom (P : Measure Ω) (δ : ℝ) (S : Ω → ℤ) : ℝ := P.real {ω | δ * (S ω : ℝ) = 0}

lemma atom_eq {δ : ℝ} (hδ : 0 < δ) (S : Ω → ℤ) : atom P δ S = P.real {ω | S ω = 0} := by
  unfold atom; congr 1; ext ω; simp [hδ.ne']

/-- **(i) Diffusive baseline.**  I.i.d. increments with mean zero, positive variance, finite third
absolute moment and maximal span `d`, `X ∈ a + dℤ`.  With `σ² = Var(δ u)`:
* along admissible `(M,B)` (`d ∣ MBa`), `p_atom = dδ/(√(2πMB) σ)·(1 + ε)`, `|ε| ≤ C/√(MB)`;
* otherwise `p_atom = 0`;
* `p_atom` lies between `c₁/√(MB)` and `c₂/√(MB)` for admissible pairs with `MB` large. -/
theorem scaling_i {u : ℕ × ℕ → Ω → ℤ} (hm : ∀ i, Measurable (u i)) (hi : iIndepFun u P)
    (hid : ∀ i, IdentDistrib (u i) (u (0, 0)) P P)
    (h3 : Integrable (fun ω => |(u (0, 0) ω : ℝ)| ^ 3) P) (h0 : ∫ ω, (u (0, 0) ω : ℝ) ∂P = 0)
    {δ : ℝ} (hδ : 0 < δ) (hvar : 0 < Var[fun ω => δ * (u (0, 0) ω : ℝ); P])
    {d : ℕ} (hd : MaxSpan P (u (0, 0)) d) {a : ℤ} (ha : ∀ᵐ ω ∂P, (d : ℤ) ∣ u (0, 0) ω - a) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ M B : ℕ, 1 ≤ M → 1 ≤ B → (d : ℤ) ∣ M * B * a →
      ∃ ε : ℝ, |ε| ≤ C / √(M * B) ∧ atom P δ (SMB u M B) =
        d * δ / (√(2 * π * M * B) * √(Var[fun ω => δ * (u (0, 0) ω : ℝ); P])) * (1 + ε)) ∧
    (∀ M B : ℕ, ¬ (d : ℤ) ∣ M * B * a → atom P δ (SMB u M B) = 0) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N0 : ℕ, ∀ M B : ℕ, 1 ≤ M → 1 ≤ B → N0 ≤ M * B →
      (d : ℤ) ∣ M * B * a → c₁ / √(M * B) ≤ atom P δ (SMB u M B) ∧
        atom P δ (SMB u M B) ≤ c₂ / √(M * B)) := by
  have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
  have hmr : Measurable fun ω => (u (0, 0) ω : ℝ) := hc.comp (hm _)
  set v := ∫ ω, (u (0, 0) ω : ℝ) ^ 2 ∂P with hv
  set β := ∫ ω, |(u (0, 0) ω : ℝ)| ^ 3 ∂P
  have hβ : 0 ≤ β := integral_nonneg fun _ => by positivity
  have hsq : MemLp (fun ω => (u (0, 0) ω : ℝ)) 2 P := by
    rw [memLp_two_iff_integrable_sq hmr.aestronglyMeasurable]
    refine h3.mono' (hmr.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    rcases eq_or_ne (u (0, 0) ω) 0 with h | h
    · simp [h]
    · exact pow_le_pow_right₀ (by exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hVar : Var[fun ω => δ * (u (0, 0) ω : ℝ); P] = δ ^ 2 * v := by
    rw [variance_const_mul, variance_eq_sub hsq, h0]; simp [hv]
  rw [hVar] at hvar ⊢
  have hv0 : 0 < v := by
    by_contra h; push Not at h; nlinarith [sq_nonneg δ]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  obtain ⟨r, hr, hgap⟩ := cf_gap (hm (0, 0)) hd (rad_pos hv0 hv0.le hβ)
  obtain ⟨C, hC, hllt⟩ := llt_uniform (P := P) hv0 hv0.le hβ hr d
  have hS : ∀ M B, Measurable (SMB u M B) := fun M B =>
    Finset.measurable_sum _ fun i _ => hm i
  have hcong : ∀ᵐ ω ∂P, ∀ i, (d : ℤ) ∣ u i ω - a := by
    rw [ae_all_iff]; intro i
    have hset : MeasurableSet {k : ℤ | (d : ℤ) ∣ k - a} := trivial
    exact (hid i).symm.ae_mem_snd hset ha
  have hScong : ∀ M B, ∀ᵐ ω ∂P, (d : ℤ) ∣ SMB u M B ω - M * B * a := fun M B => by
    filter_upwards [hcong] with ω hω
    have : SMB u M B ω - M * B * a =
        ∑ i ∈ Finset.range M ×ˢ Finset.range B, (u i ω - a) := by
      rw [Finset.sum_sub_distrib]; simp [SMB]
    rw [this]; exact Finset.dvd_sum fun i _ => hω i
  have key : ∀ M B : ℕ, 1 ≤ M → 1 ≤ B → (d : ℤ) ∣ M * B * a →
      |atom P δ (SMB u M B) - d / √(2 * π * (M * B) * v)| ≤ C / (M * B) := by
    intro M B hM hB hadm
    have := hllt (u (0, 0)) d (hm _) hd.1 le_rfl h3 h0 le_rfl le_rfl le_rfl hgap (M * B)
      (SMB u M B) (Nat.mul_pos hM hB) (hS M B)
      (fun t => by
        have := cf_sum hm hi (0, 0) hid (Finset.range M ×ˢ Finset.range B) t
        rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
        exact this)
      (by filter_upwards [hScong M B] with ω hω
          exact (dvd_iff_dvd_of_dvd_sub hω).2 hadm)
    rw [atom_eq hδ]; push_cast at this; exact this
  set A := d / √(2 * π * v) with hA
  have hA0 : 0 < A := by positivity
  have hmain : ∀ M B : ℕ, (d : ℝ) / √(2 * π * (M * B) * v) = A / √(M * B) := fun M B => by
    rw [hA, show 2 * π * (M * B) * v = 2 * π * v * (M * B) by ring,
      Real.sqrt_mul (by positivity)]; field_simp
  have hn : ∀ M B : ℕ, 1 ≤ M → 1 ≤ B → (1 : ℝ) ≤ M * B := fun M B hM hB => by
    exact_mod_cast Nat.mul_pos hM hB
  refine ⟨⟨C / A, by positivity, fun M B hM hB hadm => ?_⟩, fun M B hadm => ?_, ?_⟩
  · have hN := hn M B hM hB
    set s := √((M : ℝ) * B) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hss : s * s = M * B := Real.mul_self_sqrt (by linarith)
    have hk := key M B hM hB hadm
    rw [hmain, ← hs, ← hss] at hk
    set p := atom P δ (SMB u M B)
    refine ⟨p * s / A - 1, ?_, ?_⟩
    · have e : p * s / A - 1 = (p - A / s) * (s / A) := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < s / A)]
      calc _ ≤ C / (s * s) * (s / A) := by gcongr
        _ = _ := by field_simp
    · have e1 : d * δ / (√(2 * π * M * B) * √(δ ^ 2 * v)) = A / s := by
        rw [← hmain, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le,
          show 2 * π * (M * B) * v = (2 * π * M * B) * v by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * M * B)]
        have : 0 < √(2 * π * M * B) := by
          apply Real.sqrt_pos.2
          have : 0 < 2 * π * (M * B : ℝ) := by positivity
          linarith [this, mul_assoc (2 * π) (M : ℝ) (B : ℝ)]
        field_simp
      rw [e1]; field_simp; ring
  · rw [atom_eq hδ, measureReal_def, show P {ω | SMB u M B ω = 0} = 0 from ?_]; · simp
    rw [← nonpos_iff_eq_zero, ← (ae_iff.1 (hScong M B))]
    refine measure_mono fun ω hω => ?_
    simp only [mem_setOf_eq] at hω ⊢
    rw [hω, zero_sub, dvd_neg]; exact hadm
  · obtain ⟨N0, hN0⟩ := exists_nat_ge ((2 * C / A) ^ 2)
    refine ⟨A / 2, A + C, by positivity, by positivity, N0, fun M B hM hB hbig hadm => ?_⟩
    have hN := hn M B hM hB
    have hk := key M B hM hB hadm
    have hbig' : (N0 : ℝ) ≤ M * B := by exact_mod_cast hbig
    set s := √((M : ℝ) * B) with hs
    have hs1 : 1 ≤ s := by rw [hs]; simpa using Real.sqrt_le_sqrt hN
    have hss : s * s = M * B := Real.mul_self_sqrt (by linarith)
    have hsC : 2 * C / A ≤ s := Real.le_sqrt_of_sq_le (hN0.trans hbig')
    rw [hmain, ← hs, ← hss, abs_le] at hk
    have h1 : C / (s * s) ≤ A / 2 / s := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ hA0] at hsC; nlinarith
    have h2 : C / (s * s) ≤ C / s := by gcongr; nlinarith
    constructor
    · have : A / s = A / 2 / s + A / 2 / s := by ring
      linarith [hk.1]
    · rw [add_div]; linarith [hk.2]

/-! ## (iv) Drift -/

/-- **(iv) Nonzero drift.**  I.i.d. increments with mean `μ ≠ 0` and a finite moment generating
function near `0`: `|E S_{M,B}| = |μ| MB` and `p_atom ≤ e^{-cMB}` for every `M, B`. -/
theorem scaling_iv {u : ℕ × ℕ → Ω → ℤ} (hm : ∀ i, Measurable (u i)) (hi : iIndepFun u P)
    (hid : ∀ i, IdentDistrib (u i) (u (0, 0)) P P) {δ : ℝ} (hδ : 0 < δ)
    (hmgf : ∃ η > 0, ∀ l, |l| < η → Integrable (fun ω => Real.exp (l * (δ * (u (0, 0) ω : ℝ)))) P)
    (hμ : ∫ ω, δ * (u (0, 0) ω : ℝ) ∂P ≠ 0) :
    (∀ M B : ℕ, |∫ ω, δ * (SMB u M B ω : ℝ) ∂P| = |∫ ω, δ * (u (0, 0) ω : ℝ) ∂P| * M * B) ∧
    ∃ c > 0, ∀ M B : ℕ, atom P δ (SMB u M B) ≤ Real.exp (-c * M * B) := by
  have hc : Measurable fun k : ℤ => δ * (k : ℝ) := measurable_of_countable _
  set X : ℕ × ℕ → Ω → ℝ := fun i ω => δ * (u i ω : ℝ) with hX
  have hXm : ∀ i, Measurable (X i) := fun i => hc.comp (hm i)
  have hXi : iIndepFun X P := hi.comp (fun _ k => δ * (k : ℝ)) fun _ => hc
  have hXid : ∀ i, IdentDistrib (X i) (X (0, 0)) P P := fun i => (hid i).comp hc
  obtain ⟨η, hη, hint⟩ := hmgf
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (X (0, 0)) P) := by
    rw [mem_interior]
    exact ⟨Metric.ball 0 η, fun l hl => hint l (by simpa using hl), Metric.isOpen_ball,
      Metric.mem_ball_self hη⟩
  have hsum : ∀ M B ω, δ * (SMB u M B ω : ℝ) =
      (∑ i ∈ Finset.range M ×ˢ Finset.range B, X i) ω := fun M B ω => by
    simp [SMB, hX, Finset.mul_sum]
  have hint1 : Integrable (X (0, 0)) P := integrable_of_mem_interior_integrableExpSet h0
  refine ⟨fun M B => ?_, ?_⟩
  · simp only [hsum, Finset.sum_apply]
    rw [integral_finset_sum _ fun i _ => (hXid i).integrable_iff.2 hint1,
      Finset.sum_congr rfl fun i _ => (hXid i).integral_eq]
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, abs_mul]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) * B)]
    simp only [hX]; ring
  · -- pick `l` with mgf < 1
    have hder := (hasDerivAt_mgf h0)
    simp only [zero_mul, Real.exp_zero, mul_one] at hder
    set m := ∫ ω, X (0, 0) ω ∂P with hmdef
    have hm0 : m ≠ 0 := hμ
    obtain ⟨l, hl, hl1⟩ : ∃ l, |l| < η ∧ mgf (X (0, 0)) P l < 1 := by
      have hd2 : HasDerivAt (fun s => mgf (X (0, 0)) P (-m * s)) (-(m ^ 2)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => -m * s) (-m) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-m)
        have h2 : HasDerivAt (mgf (X (0, 0)) P) m (-m * 0) := by simpa using hder
        have := h2.comp (0 : ℝ) h1
        exact this.congr_deriv (by ring)
      have hslope := hd2.tendsto_slope_zero_right
      have hneg : -(m ^ 2) < 0 := by have := pow_pos (abs_pos.2 hm0) 2; rw [sq_abs] at this; linarith
      have e1 := hslope.eventually (gt_mem_nhds hneg)
      have e2 : ∀ᶠ s : ℝ in 𝓝[>] 0, |(-m) * s| < η := by
        have : Tendsto (fun s : ℝ => |(-m) * s|) (𝓝[>] 0) (𝓝 0) := by
          have h : Continuous fun s : ℝ => |(-m) * s| := by fun_prop
          have := h.tendsto 0
          simp only [mul_zero, abs_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact this.eventually (gt_mem_nhds hη)
      obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
      refine ⟨-m * s, hs2, ?_⟩
      have hs0' : (0 : ℝ) < s := hs0
      simp only [zero_add, mul_zero, mgf_zero, smul_eq_mul] at hs1
      have : mgf (X (0, 0)) P (-m * s) - 1 < 0 := by
        by_contra h
        push Not at h
        have : 0 ≤ s⁻¹ * (mgf (X (0, 0)) P (-m * s) - 1) := by positivity
        linarith
      linarith
    have hpos : 0 < mgf (X (0, 0)) P l := mgf_pos (hint l hl)
    refine ⟨-Real.log (mgf (X (0, 0)) P l), by linarith [Real.log_neg hpos hl1], fun M B => ?_⟩
    set s := Finset.range M ×ˢ Finset.range B
    have hms := mgf_sum_of_identDistrib₀ (s := s) (j := (0, 0)) (X := X) (μ := P)
      (fun i => (hXm i).aemeasurable) hXi
      (fun i _ j _ => (hXid i).trans (hXid j).symm)
    have hmgfS : mgf (∑ i ∈ s, X i) P l = mgf (X (0, 0)) P l ^ (M * B) := by
      rw [hXi.mgf_sum₀ (fun i => (hXm i).aemeasurable)]
      rw [Finset.prod_eq_pow_card fun i _ => mgf_congr_of_identDistrib (X i) (X (0, 0)) (hXid i) l]
      simp [s]
    have hintS : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, X i) ω)) P := by
      refine hXi.integrable_exp_mul_sum hXm fun i _ => ?_
      exact ((hXid i).comp (measurable_const_mul l).exp).integrable_iff.2 (hint l hl)
    have hset : MeasurableSet {ω | δ * (SMB u M B ω : ℝ) = 0} := by
      have : Measurable fun ω => δ * (SMB u M B ω : ℝ) :=
        hc.comp (Finset.measurable_sum _ fun i _ => hm i)
      exact this (measurableSet_singleton 0)
    have hle : atom P δ (SMB u M B) ≤ mgf (∑ i ∈ s, X i) P l := by
      unfold atom mgf
      rw [← integral_indicator_one hset]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hset) hintS fun ω => ?_
      by_cases h : ω ∈ {ω | δ * (SMB u M B ω : ℝ) = 0}
      · rw [indicator_of_mem h]
        have h' : (∑ i ∈ s, X i) ω = 0 := by rw [← hsum]; exact h
        simp [h']
      · rw [indicator_of_notMem h]; positivity
    refine hle.trans (le_of_eq ?_)
    rw [hmgfS, neg_neg, mul_assoc, ← Nat.cast_mul, mul_comm (Real.log _), Real.exp_nat_mul,
      Real.exp_log hpos]

/-! ## (ii) Inventory targeting -/

lemma maxSpan_unique {X : Ω → ℤ} {d d' : ℕ} (h : MaxSpan P X d) (h' : MaxSpan P X d') : d = d' := by
  rcases lt_trichotomy d d' with hlt | he | hlt
  · obtain ⟨a, ha⟩ := h'.2.1; exact (h.2.2 d' a hlt ha).elim
  · exact he
  · obtain ⟨a, ha⟩ := h.2.1; exact (h'.2.2 d a hlt ha).elim

/-- A bounded integer variable that is `0` with positive probability but not a.s. has a maximal
span `d ≤ L`, and it is a.s. a multiple of `d`. -/
lemma exists_maxSpan {X : Ω → ℤ} {L : ℕ} (hL : ∀ᵐ ω ∂P, |X ω| ≤ L)
    (h0 : P {ω | X ω = 0} ≠ 0) (hn : ¬ ∀ᵐ ω ∂P, X ω = 0) :
    ∃ d, MaxSpan P X d ∧ d ≤ L ∧ ∀ᵐ ω ∂P, (d : ℤ) ∣ X ω := by
  classical
  set Q : ℕ → Prop := fun d => ∀ᵐ ω ∂P, (d : ℤ) ∣ X ω
  have hbound : ∀ d, Q d → d ≤ L := by
    intro d hd
    by_contra hlt
    apply hn
    filter_upwards [hd, hL] with ω h1 h2
    by_contra h3
    have := Int.le_of_dvd (abs_pos.2 h3) ((dvd_abs _ _).2 h1)
    omega
  have hQ1 : Q 1 := Eventually.of_forall fun ω => by simp
  have hL1 : 1 ≤ L := hbound 1 hQ1
  have hspec : Q (Nat.findGreatest Q L) := Nat.findGreatest_spec hL1 hQ1
  refine ⟨Nat.findGreatest Q L, ⟨?_, ⟨0, by simpa using hspec⟩, fun d' a hlt had => ?_⟩,
    Nat.findGreatest_le L, hspec⟩
  · exact lt_of_lt_of_le one_pos (Nat.le_findGreatest hL1 hQ1)
  · have hex : ∃ ω, X ω = 0 ∧ (d' : ℤ) ∣ X ω - a := by
      by_contra hno
      push Not at hno
      apply h0
      rw [← nonpos_iff_eq_zero, ← ae_iff.1 had]
      exact measure_mono fun ω hω => hno ω hω
    obtain ⟨ω, h1, h2⟩ := hex
    have ha : (d' : ℤ) ∣ a := by rw [h1, zero_sub, dvd_neg] at h2; exact h2
    have hQ : Q d' := had.mono fun ω h => (dvd_sub_left ha).1 h
    exact absurd (Nat.le_findGreatest (hbound d' hQ) hQ) (not_le.2 hlt)

/-- Uniform two-sided `M^{-1/2}` bounds over a family of i.i.d. bounded mean-zero integer
sequences. -/
theorem atom_uniform (L : ℕ) {v q : ℝ} (hv : 0 < v) (hq : 0 < q) (F : Set (ℕ → Ω → ℤ))
    (hm : ∀ D ∈ F, ∀ m, Measurable (D m)) (hi : ∀ D ∈ F, iIndepFun D P)
    (hid : ∀ D ∈ F, ∀ m, IdentDistrib (D m) (D 0) P P)
    (hL : ∀ D ∈ F, ∀ᵐ ω ∂P, |D 0 ω| ≤ L) (h0 : ∀ D ∈ F, ∫ ω, (D 0 ω : ℝ) ∂P = 0)
    (hvar : ∀ D ∈ F, v ≤ ∫ ω, (D 0 ω : ℝ) ^ 2 ∂P)
    (hzero : ∀ D ∈ F, q ≤ P.real {ω | D 0 ω = 0})
    (hgap : ∀ η > 0, ∃ r < 1, ∀ D ∈ F, ∀ d, MaxSpan P (D 0) d → ∀ t, η ≤ |t| → |t| ≤ π / d →
      ‖cf P (D 0) t‖ ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ D ∈ F, ∀ M : ℕ, 1 ≤ M →
      c₁ / √M ≤ P.real {ω | ∑ m ∈ Finset.range M, D m ω = 0} ∧
      P.real {ω | ∑ m ∈ Finset.range M, D m ω = 0} ≤ c₂ / √M := by
  have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨r, hr, hgap'⟩ := hgap (rad v (L ^ 2) (L ^ 3)) (rad_pos hv (by positivity) (by positivity))
  obtain ⟨C, hC, hllt⟩ := llt_uniform (P := P) (V := (L : ℝ) ^ 2) (β := (L : ℝ) ^ 3) hv
    (by positivity) (by positivity) hr L
  set A1 := 1 / √(2 * π * (L ^ 2 + 1))
  set A2 := L / √(2 * π * v)
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_ge ((2 * C / A1) ^ 2)
  set q' := min q 1
  have hq' : 0 < q' := lt_min hq one_pos
  refine ⟨min (A1 / 2) (q' ^ M0), A2 + C + 1, by positivity, by positivity,
    fun D hD M hM => ?_⟩
  have hbd : ∀ᵐ ω ∂P, |(D 0 ω : ℝ)| ≤ L := (hL D hD).mono fun ω h => by exact_mod_cast h
  have hmr : Measurable fun ω => (D 0 ω : ℝ) := hc.comp (hm D hD 0)
  have hi3 : Integrable (fun ω => |(D 0 ω : ℝ)| ^ 3) P :=
    Integrable.of_bound (hmr.abs.pow_const 3).aestronglyMeasurable ((L : ℝ) ^ 3)
      (hbd.mono fun ω h => by
        rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (abs_nonneg _) h 3)
  have hi2 : Integrable (fun ω => (D 0 ω : ℝ) ^ 2) P :=
    Integrable.of_bound (hmr.pow_const 2).aestronglyMeasurable ((L : ℝ) ^ 2)
      (hbd.mono fun ω h => by
        rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hV : ∫ ω, (D 0 ω : ℝ) ^ 2 ∂P ≤ (L : ℝ) ^ 2 := by
    have := integral_mono_ae hi2 (integrable_const ((L : ℝ) ^ 2)) (hbd.mono fun ω h => by
      show (D 0 ω : ℝ) ^ 2 ≤ (L : ℝ) ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    simpa using this
  have hB : ∫ ω, |(D 0 ω : ℝ)| ^ 3 ∂P ≤ (L : ℝ) ^ 3 := by
    have := integral_mono_ae hi3 (integrable_const ((L : ℝ) ^ 3)) (hbd.mono fun ω h =>
      pow_le_pow_left₀ (abs_nonneg _) h 3)
    simpa using this
  have hz0 : P {ω | D 0 ω = 0} ≠ 0 := fun h => by
    have := hzero D hD; rw [measureReal_def, h] at this; simp at this; linarith
  have hnz : ¬ ∀ᵐ ω ∂P, D 0 ω = 0 := fun h => by
    have h2 := hvar D hD
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h.mono fun ω hω => by simp [hω])] at h2
    simp at h2; linarith
  obtain ⟨d, hd, hdL, hdiv⟩ := exists_maxSpan (hL D hD) hz0 hnz
  set S : Ω → ℤ := fun ω => ∑ m ∈ Finset.range M, D m ω
  have hS : Measurable S := Finset.measurable_sum _ fun m _ => hm D hD m
  have hdall : ∀ᵐ ω ∂P, ∀ m, (d : ℤ) ∣ D m ω := by
    rw [ae_all_iff]; intro m
    have hset : MeasurableSet {k : ℤ | (d : ℤ) ∣ k} := trivial
    exact (hid D hD m).symm.ae_mem_snd hset hdiv
  have key := hllt (D 0) d (hm D hD 0) hd.1 hdL hi3 (h0 D hD) (hvar D hD) hV hB
    (hgap' D hD d hd) M S hM hS
    (fun t => by
      have := cf_sum (hm D hD) (hi D hD) 0 (hid D hD) (Finset.range M) t
      rw [Finset.card_range] at this; exact this)
    (hdall.mono fun ω h => Finset.dvd_sum fun m _ => h m)
  set σ2 := ∫ ω, (D 0 ω : ℝ) ^ 2 ∂P
  have hσv : v ≤ σ2 := hvar D hD
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set s := √(M : ℝ) with hs
  have hs1 : 1 ≤ s := by rw [hs]; simpa using Real.sqrt_le_sqrt hM1
  have hss : s * s = M := Real.mul_self_sqrt (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
  have hdLr : (d : ℝ) ≤ L := by exact_mod_cast hdL
  have hmain : (d : ℝ) / √(2 * π * M * σ2) = d / √(2 * π * σ2) / s := by
    rw [show 2 * π * M * σ2 = 2 * π * σ2 * M by ring, Real.sqrt_mul (by positivity), div_div]
  have hlow : A1 ≤ d / √(2 * π * σ2) := by
    have hσ0 : 0 < σ2 := hv.trans_le hσv
    have : 0 < √(2 * π * σ2) := Real.sqrt_pos.2 (by positivity)
    simp only [A1]; gcongr; linarith
  have hup : (d : ℝ) / √(2 * π * σ2) ≤ A2 := by simp only [A2]; gcongr
  rw [hmain, ← hss, abs_le] at key
  have hCs : C / (s * s) ≤ C / s := by gcongr; nlinarith
  constructor
  · by_cases hbig : M0 ≤ M
    · have hsC : 2 * C / A1 ≤ s := Real.le_sqrt_of_sq_le (hM0.trans (by exact_mod_cast hbig))
      have h1 : C / (s * s) ≤ A1 / 2 / s := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_le_iff₀ hA1] at hsC; nlinarith
      have h2 : A1 / s ≤ d / √(2 * π * σ2) / s := by gcongr
      have h3 : A1 / s = A1 / 2 / s + A1 / 2 / s := by ring
      have h4 : min (A1 / 2) (q' ^ M0) / s ≤ A1 / 2 / s := by gcongr; exact min_le_left _ _
      linarith [key.1]
    · push Not at hbig
      have hind : P (⋂ m ∈ Finset.range M, D m ⁻¹' {0}) = ∏ m ∈ Finset.range M, P (D m ⁻¹' {0}) :=
        (hi D hD).measure_inter_preimage_eq_mul (Finset.range M) fun _ _ => measurableSet_singleton 0
      have heach : ∀ m, P (D m ⁻¹' {0}) = P (D 0 ⁻¹' {0}) := fun m =>
        (hid D hD m).measure_mem_eq (measurableSet_singleton 0)
      have h5 : P.real {ω | D 0 ω = 0} ^ M ≤ P.real {ω | S ω = 0} := by
        have h6 : P (⋂ m ∈ Finset.range M, D m ⁻¹' {0}) ≤ P {ω | S ω = 0} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_iInter, mem_preimage, mem_singleton_iff] at hω
          exact Finset.sum_eq_zero hω
        rw [hind, Finset.prod_congr rfl fun m _ => heach m, Finset.prod_const,
          Finset.card_range] at h6
        have := ENNReal.toReal_mono (measure_ne_top _ _) h6
        rw [ENNReal.toReal_pow] at this; exact this
      have h7 : q' ^ M0 ≤ P.real {ω | D 0 ω = 0} ^ M :=
        (pow_le_pow_of_le_one hq'.le (min_le_right _ _) hbig.le).trans
          (pow_le_pow_left₀ hq'.le ((min_le_left _ _).trans (hzero D hD)) M)
      calc _ ≤ q' ^ M0 / s := by gcongr; exact min_le_right _ _
        _ ≤ q' ^ M0 := div_le_self (by positivity) hs1
        _ ≤ _ := h7.trans h5
  · have h2 : d / √(2 * π * σ2) / s ≤ A2 / s := by gcongr
    have h3 : (A2 + C + 1) / s = A2 / s + C / s + 1 / s := by ring
    have h4 : 0 < 1 / s := by positivity
    linarith [key.2]

/-- Increments of an inventory process `I_{m,t}`. -/
def invStep (I : ℕ → ℕ → Ω → ℤ) (i : ℕ × ℕ) (ω : Ω) : ℤ := I i.1 (i.2 + 1) ω - I i.1 i.2 ω

/-- Telescoping: `S_{M,B} = Σ_m (I_{m,B} - I_{m,0})`. -/
lemma SMB_inv (I : ℕ → ℕ → Ω → ℤ) (M B : ℕ) (ω : Ω) :
    SMB (invStep I) M B ω = ∑ m ∈ Finset.range M, (I m B ω - I m 0 ω) := by
  rw [SMB_eq]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_range_sub (fun t => I m t ω) B

/-- I.i.d. pods, each holding a stationary bounded lattice inventory. -/
structure Pods (P : Measure Ω) (I : ℕ → ℕ → Ω → ℤ) (L : ℕ) : Prop where
  meas : ∀ m t, Measurable (I m t)
  indep : iIndepFun (fun m ω t => I m t ω) P
  ident : ∀ m, IdentDistrib (fun ω t => I m t ω) (fun ω t => I 0 t ω) P P
  stationary : ∀ t, IdentDistrib (I 0 t) (I 0 0) P P
  bdd : ∀ t, ∀ᵐ ω ∂P, |I 0 t ω| ≤ L

/-- `D_m = I_{m,B} - I_{m,0}`. -/
def disp (I : ℕ → ℕ → Ω → ℤ) (B m : ℕ) (ω : Ω) : ℤ := I m B ω - I m 0 ω

lemma Pods.disp_facts {I : ℕ → ℕ → Ω → ℤ} {L : ℕ} (h : Pods P I L) (B : ℕ) :
    (∀ m, Measurable (disp I B m)) ∧ iIndepFun (disp I B) P ∧
    (∀ m, IdentDistrib (disp I B m) (disp I B 0) P P) ∧
    (∀ᵐ ω ∂P, |disp I B 0 ω| ≤ (2 * L : ℕ)) ∧ ∫ ω, (disp I B 0 ω : ℝ) ∂P = 0 := by
  have hg : Measurable fun x : ℕ → ℤ => x B - x 0 := (measurable_pi_apply B).sub (measurable_pi_apply 0)
  refine ⟨fun m => (h.meas m B).sub (h.meas m 0), h.indep.comp (fun _ x => x B - x 0) fun _ => hg,
    fun m => (h.ident m).comp hg, ?_, ?_⟩
  · filter_upwards [h.bdd B, h.bdd 0] with ω h1 h2
    unfold disp; push_cast
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
    have hint : ∀ t, Integrable (fun ω => (I 0 t ω : ℝ)) P := fun t =>
      Integrable.of_bound (hc.comp (h.meas 0 t)).aestronglyMeasurable (L : ℝ)
        ((h.bdd t).mono fun ω hω => by rw [Real.norm_eq_abs]; exact_mod_cast hω)
    simp only [disp, Int.cast_sub]
    rw [integral_sub (hint B) (hint 0)]
    have := ((h.stationary B).comp hc).integral_eq
    simp only [Function.comp_def] at this
    rw [this, sub_self]

/-- **(ii), uniform in the horizon.**  Inventory-targeting i.i.d. pods.  If the variance of the
displacement and its probability of being zero are bounded below uniformly in `B`, and the
displacements are uniformly non-lattice beyond their span (eq. (uniform_nonlattice)), then
`p_atom(M,B)` lies between `c₁ M^{-1/2}` and `c₂ M^{-1/2}` with constants free of `B`. -/
theorem scaling_ii_uniform {I : ℕ → ℕ → Ω → ℤ} {L : ℕ} (h : Pods P I L) {δ : ℝ} (hδ : 0 < δ)
    {v q : ℝ} (hv : 0 < v) (hq : 0 < q)
    (hvar : ∀ B, 1 ≤ B → v ≤ Var[fun ω => (disp I B 0 ω : ℝ); P])
    (hzero : ∀ B, 1 ≤ B → q ≤ P.real {ω | I 0 B ω = I 0 0 ω})
    (hgap : ∀ η > 0, ∃ r < 1, ∀ B, 1 ≤ B → ∀ d, MaxSpan P (disp I B 0) d → ∀ t, η ≤ |t| →
      |t| ≤ π / d → ‖cf P (disp I B 0) t‖ ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ B, 1 ≤ B → ∀ M : ℕ, 1 ≤ M →
      c₁ / √M ≤ atom P δ (SMB (invStep I) M B) ∧ atom P δ (SMB (invStep I) M B) ≤ c₂ / √M := by
  have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
  have hf := h.disp_facts
  obtain ⟨c₁, c₂, h1, h2, H⟩ := atom_uniform (P := P) (2 * L) hv hq
    {D | ∃ B, 1 ≤ B ∧ D = disp I B}
    (by rintro _ ⟨B, -, rfl⟩; exact (hf B).1) (by rintro _ ⟨B, -, rfl⟩; exact (hf B).2.1)
    (by rintro _ ⟨B, -, rfl⟩; exact (hf B).2.2.1)
    (by rintro _ ⟨B, -, rfl⟩; exact (hf B).2.2.2.1)
    (by rintro _ ⟨B, -, rfl⟩; exact (hf B).2.2.2.2)
    (by
      rintro _ ⟨B, hB, rfl⟩
      refine (hvar B hB).trans (le_of_eq ?_)
      exact variance_of_integral_eq_zero (hc.comp ((hf B).1 0)).aemeasurable (hf B).2.2.2.2)
    (by
      rintro _ ⟨B, hB, rfl⟩
      refine (hzero B hB).trans (le_of_eq ?_)
      congr 1; ext ω; simp [disp, sub_eq_zero])
    (fun η hη => by
      obtain ⟨r, hr, H⟩ := hgap η hη
      exact ⟨r, hr, by rintro _ ⟨B, hB, rfl⟩; exact H B hB⟩)
  refine ⟨c₁, c₂, h1, h2, fun B hB M hM => ?_⟩
  rw [atom_eq hδ]
  simp only [SMB_inv]
  exact H _ ⟨B, hB, rfl⟩ M hM

/-- **(ii), fixed horizon.**  For each `B`: `p_atom(M,B) = Θ(M^{-1/2})`. -/
theorem scaling_ii {I : ℕ → ℕ → Ω → ℤ} {L : ℕ} (h : Pods P I L) {δ : ℝ} (hδ : 0 < δ) (B : ℕ)
    (hvar : 0 < Var[fun ω => (disp I B 0 ω : ℝ); P])
    (hzero : 0 < P.real {ω | I 0 B ω = I 0 0 ω}) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ M : ℕ, 1 ≤ M →
      c₁ / √M ≤ atom P δ (SMB (invStep I) M B) ∧ atom P δ (SMB (invStep I) M B) ≤ c₂ / √M := by
  have hc : Measurable fun k : ℤ => (k : ℝ) := measurable_of_countable _
  have hf := h.disp_facts B
  have hv2 : Var[fun ω => (disp I B 0 ω : ℝ); P] = ∫ ω, (disp I B 0 ω : ℝ) ^ 2 ∂P :=
    variance_of_integral_eq_zero (hc.comp (hf.1 0)).aemeasurable hf.2.2.2.2
  have hz : P.real {ω | I 0 B ω = I 0 0 ω} = P.real {ω | disp I B 0 ω = 0} := by
    congr 1; ext ω; simp [disp, sub_eq_zero]
  rw [hz] at hzero
  rw [hv2] at hvar
  obtain ⟨c₁, c₂, h1, h2, H⟩ := atom_uniform (P := P) (2 * L) hvar hzero {disp I B}
    (by rintro _ rfl; exact hf.1) (by rintro _ rfl; exact hf.2.1)
    (by rintro _ rfl; exact hf.2.2.1) (by rintro _ rfl; exact hf.2.2.2.1)
    (by rintro _ rfl; exact hf.2.2.2.2) (by rintro _ rfl; exact le_rfl)
    (by rintro _ rfl; exact le_rfl)
    (fun η hη => by
      by_cases hex : ∃ d, MaxSpan P (disp I B 0) d
      · obtain ⟨d, hd⟩ := hex
        obtain ⟨r, hr, H⟩ := cf_gap (hf.1 0) hd hη
        exact ⟨r, hr, by rintro _ rfl d' hd'; rw [← maxSpan_unique hd hd']; exact H⟩
      · exact ⟨0, one_pos, by rintro _ rfl d' hd'; exact (hex ⟨d', hd'⟩).elim⟩)
  refine ⟨c₁, c₂, h1, h2, fun M hM => ?_⟩
  rw [atom_eq hδ]
  simp only [SMB_inv]
  exact H _ rfl M hM

end V77Scaling
