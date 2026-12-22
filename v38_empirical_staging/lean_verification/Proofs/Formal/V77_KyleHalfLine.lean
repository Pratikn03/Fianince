import Proofs.Formal.V77_KyleVerification

/-!
# Deterministic part of the no-fee Kyle uniqueness theorem (Online Supplement, `sec:kyle_unique`)

From the first-order condition at every `v`, monotonicity of the aggregate order `Q`, and the potential
inequality on the range of `Q`, to: `𝒥 ≤ 0` forces `Q(v) = √N v` a.e.
-/

open Real MeasureTheory Set Filter Topology

namespace V77KyleU

/-- The potential `Φ(v,q) = q v - q p̄(q)/N - (N-1)/N ∫₀^q p̄`. -/
noncomputable def Phi (N : ℕ) (P : ℝ → ℝ) (v q : ℝ) : ℝ :=
  q * v - q * P q / N - (N - 1) / N * ∫ t in (0:ℝ)..q, P t

/-- The pointwise problem: `P` is the smoothed price, `Pd > 0` its derivative, the first-order condition holds at
every `v`, and `Q v` maximizes the potential among the orders between two values of `Q`. -/
structure Reduced (N : ℕ) (Q P Pd : ℝ → ℝ) : Prop where
  hN : 1 ≤ N
  hP : ∀ t, HasDerivAt P (Pd t) t
  hPd : ∀ t, 0 < Pd t
  mono : Monotone Q
  foc : ∀ v, P (Q v) + Q v * Pd (Q v) / N = v
  loc : ∀ v w, ∀ s ∈ uIcc (Q v) (Q w), Phi N P v s ≤ Phi N P v (Q v)

/-- unnormalized Gaussian weight -/
noncomputable def E (v : ℝ) : ℝ := exp (-v ^ 2 / 2)

lemma E_pos (v : ℝ) : 0 < E v := exp_pos _
lemma E_le_one (v : ℝ) : E v ≤ 1 := by
  unfold E; rw [exp_le_one_iff]; nlinarith [sq_nonneg v]
lemma E_neg (v : ℝ) : E (-v) = E v := by unfold E; ring_nf
lemma E_cont : Continuous E := by unfold E; fun_prop
lemma hasDerivAt_E (v : ℝ) : HasDerivAt E (-v * E v) v := by
  have h : HasDerivAt (fun w : ℝ => -w ^ 2 / 2) (-v) v := by
    refine ((hasDerivAt_pow 2 v).neg.div_const 2).congr_deriv ?_
    push_cast; ring
  refine h.exp.congr_deriv ?_
  unfold E; ring

/-- The integrand of `𝒥` : `a² - m u + μ_N (Q u - a)`. -/
noncomputable def jf (N : ℕ) (Q P Pd : ℝ → ℝ) (v : ℝ) : ℝ :=
  Pd (Q v) ^ 2 - P (Q v) * (v - P (Q v)) + √N / (N + 1) * (Q v * (v - P (Q v)) - Pd (Q v))

/-- `I = Q^N u` -/
noncomputable def If (N : ℕ) (Q P : ℝ → ℝ) (v : ℝ) : ℝ := Q v ^ N * (v - P (Q v))
/-- `y`, defined by `I = N^{N/2}/(N+1) y^{N+1}` -/
noncomputable def yf (N : ℕ) (Q P : ℝ → ℝ) (v : ℝ) : ℝ :=
  ((N + 1) / √N ^ N * If N Q P v) ^ (1 / ((N:ℝ) + 1))
/-- `x = (√N y / Q)^N` -/
noncomputable def xf (N : ℕ) (Q P : ℝ → ℝ) (v : ℝ) : ℝ := (√N * yf N Q P v / Q v) ^ N

/-! ### General lemmas -/

lemma le_deriv_of_increment {f : ℝ → ℝ} {d c v : ℝ} (hf : HasDerivAt f d v)
    (h : ∀ w, v < w → c * (w - v) ≤ f w - f v) : c ≤ d := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE v)
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : 0 < w - v := sub_pos.2 hw
  rw [slope_def_field, le_div_iff₀ hw']
  exact h w hw

/-- Fundamental inequality for a function whose slopes are bounded below. -/
lemma integral_le_of_slope {h F0 l : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hs : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → -K * (t - s) ≤ h t - h s)
    (hl : IntegrableOn l (Icc a b)) (hF0 : ∀ v, v ∈ Ioo a b → 0 ≤ F0 v) (hFm : Measurable F0)
    (hd : ∀ᵐ v, v ∈ Ioo a b → ∃ d, HasDerivAt h d v ∧ F0 v - l v ≤ d) :
    IntegrableOn F0 (Ioo a b) ∧ ∫ v in Ioo a b, F0 v ≤ (∫ v in Ioo a b, l v) + h b - h a := by
  set f : ℝ → ℝ := fun v => h v + K * v with hf
  have hmono : MonotoneOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro s hs' t ht' hst
    have := hs s hs' t ht' hst
    simp only [hf]; linarith
  have hint := hmono.intervalIntegrable_deriv
  have hle : ∫ v in a..b, deriv f v ≤ f b - f a := by
    have h1 := hmono.intervalIntegral_deriv_mem_uIcc
    have h2 : 0 ≤ f b - f a := by
      have := hmono (by simp) (by simp) hab
      linarith
    rw [uIcc_of_le h2] at h1
    exact h1.2
  have hint' : IntegrableOn (deriv f) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint).mono_set Ioo_subset_Ioc_self
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hle
  have hl' := hl.mono_set (Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b)
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioo a b) := by simp
  have hG : IntegrableOn (fun v => l v + deriv f v - K) (Ioo a b) := (hl'.add hint').sub hK
  have hae : ∀ᵐ v ∂(volume.restrict (Ioo a b)), F0 v ≤ l v + deriv f v - K := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hd] with v hv hmem
    obtain ⟨d, h1, h2⟩ := hv hmem
    have : HasDerivAt f (d + K) v := by
      refine (h1.add ((hasDerivAt_id v).const_mul K)).congr_deriv ?_
      ring
    rw [this.deriv]; linarith
  have hae0 : ∀ᵐ v ∂(volume.restrict (Ioo a b)), 0 ≤ F0 v := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall hF0
  have hFi : IntegrableOn F0 (Ioo a b) := by
    refine Integrable.mono' hG hFm.aestronglyMeasurable ?_
    filter_upwards [hae, hae0] with v h1 h2
    rwa [Real.norm_of_nonneg h2]
  refine ⟨hFi, ?_⟩
  have h1 := integral_mono_ae hFi hG hae
  have h2 : ∫ v in Ioo a b, (l v + deriv f v - K)
      = (∫ v in Ioo a b, l v) + (∫ v in Ioo a b, deriv f v) - K * (b - a) := by
    have e1 := integral_sub (μ := volume.restrict (Ioo a b)) (f := fun v => l v + deriv f v)
      (g := fun _ => K) (hl'.add hint') hK
    have e2 := integral_add (μ := volume.restrict (Ioo a b)) (f := l) (g := deriv f) hl' hint'
    rw [e1, e2]
    simp [hab, mul_comm]
  rw [h2] at h1
  simp only [hf] at hle h1 ⊢
  linarith

/-! ### Slopes of the verification function -/

lemma G_left_cont {η : ℝ} (hη : 0 < η) : Continuous fun w => G w η := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have e : (fun w => G w η) =ᶠ[𝓝 0] fun w => if w ≤ 0 then (η - w) * (1 + w ^ 2 / 2)
        else 2 * η * (η - w) / (2 * η + w ^ 2 * (η - w)) := by
      filter_upwards [Iio_mem_nhds hη] with w hw
      unfold G
      have : ¬ η ≤ w := not_le.2 hw
      simp only [this, ite_false]
    have hG0 : G 0 η = η := by unfold G; simp
    change Tendsto (fun w => G w η) (𝓝 0) (𝓝 (G 0 η))
    rw [hG0]
    refine Tendsto.congr' e.symm ?_
    apply Tendsto.if'
    · have : ContinuousAt (fun w : ℝ => (η - w) * (1 + w ^ 2 / 2)) 0 := by fun_prop
      simpa [ContinuousAt] using this
    · have : ContinuousAt (fun w : ℝ => 2 * η * (η - w) / (2 * η + w ^ 2 * (η - w))) 0 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        simp [hη.ne']
      have h2 : 2 * η * (η - 0) / (2 * η + 0 ^ 2 * (η - 0)) = η := by field_simp; ring
      unfold ContinuousAt at this
      simp only [h2] at this
      exact this
  · exact (hasDerivAt_G_comp (y := fun _ => η) hw hη (hasDerivAt_const w η)).continuousAt

lemma Gv_sub_ge {w η B D : ℝ} (hη : 0 < η) (hD : η ≤ D) (hB : |w| ≤ B) :
    -(1 + 5 * B ^ 2 + 5 * B * D) ≤ Gv w η - w * G w η := by
  obtain ⟨h1, h2⟩ := abs_le.1 hB
  have hB0 : 0 ≤ B := (abs_nonneg w).trans hB
  have hD0 : 0 < D := hη.trans_le hD
  have hw2 : w ^ 2 ≤ B ^ 2 := sq_le_sq' h1 h2
  have hBD : 0 ≤ B * D := by positivity
  unfold Gv G
  split_ifs with c1 c2
  · have a1 : 0 ≤ (-w) * ((η - w) * (1 + w ^ 2 / 2)) := by
      have : 0 ≤ -w := by linarith
      have : 0 ≤ η - w := by linarith
      positivity
    have a2 : (-w) * η ≤ B * D := by gcongr; linarith
    nlinarith
  · have c1' := not_le.1 c1
    have a1 : 0 ≤ w * (w - η) := by
      have : 0 ≤ w - η := by linarith
      positivity
    have a2 : 0 ≤ w * (w / 2 * (η - w) ^ 2) := by positivity
    have a3 : (η - w) ^ 2 ≤ w ^ 2 := by nlinarith
    have a4 : w * (w - η) ≤ w ^ 2 := by nlinarith
    nlinarith
  · have c1' := not_le.1 c1
    have c2' := not_le.1 c2
    have hd : 0 < η - w := by linarith
    have a1 : w * (2 * η * (η - w) / (2 * η + w ^ 2 * (η - w))) ≤ B * D := by
      have : 2 * η * (η - w) / (2 * η + w ^ 2 * (η - w)) ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hη c1', mul_pos (mul_pos hη (sq_pos_of_pos c1')) hd]
      gcongr
      exact this.trans hD
    have a2 : (4 * η ^ 2 + 4 * η * w * (η - w) ^ 2) / (2 * η + w ^ 2 * (η - w)) ^ 2 ≤ 1 + B * D := by
      rw [div_le_iff₀ (by positivity)]
      have b1 : (2 * η) ^ 2 ≤ (2 * η + w ^ 2 * (η - w)) ^ 2 := by
        gcongr; have : 0 ≤ w ^ 2 * (η - w) := by positivity
        linarith
      have b2 : (η - w) ^ 2 ≤ η * D := by nlinarith
      have b3 : 4 * η * w * (η - w) ^ 2 ≤ (2 * η) ^ 2 * (B * D) := by
        calc 4 * η * w * (η - w) ^ 2 ≤ 4 * η * B * (η * D) := by gcongr
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_right b1 hBD]
    rw [neg_div]
    nlinarith [sq_nonneg B]

/-- Slopes of `v ↦ E(v) G(v, y(v))`, `y` nondecreasing, are bounded below on compact intervals. -/
lemma slope_EG {y : ℝ → ℝ} {a b : ℝ} (hy : MonotoneOn y (Icc a b)) (ha : 0 < y a) :
    ∃ K, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      -K * (t - s) ≤ E t * G t (y t) - E s * G s (y s) := by
  set B := max |a| |b|
  have hB0 : 0 ≤ B := (abs_nonneg a).trans (le_max_left _ _)
  refine ⟨1 + 5 * B ^ 2 + 5 * B * y b, fun s hs t ht hst => ?_⟩
  set K := 1 + 5 * B ^ 2 + 5 * B * y b with hK
  have hab : a ≤ b := hs.1.trans hs.2
  have hη : 0 < y s := ha.trans_le (hy (left_mem_Icc.2 hab) hs hs.1)
  have hηb : y s ≤ y b := hy hs (right_mem_Icc.2 hab) hs.2
  have hyb : 0 < y b := hη.trans_le hηb
  have hK0 : 0 ≤ K := by positivity
  set ψ : ℝ → ℝ := fun w => E w * G w (y s) + K * w with hψ
  have hcont : Continuous ψ := (E_cont.mul (G_left_cont hη)).add (by fun_prop)
  have hder : ∀ w, w ≠ 0 → HasDerivAt ψ (E w * (Gv w (y s) - w * G w (y s)) + K) w := by
    intro w hw
    have h1 := hasDerivAt_G_comp (y := fun _ => y s) hw hη (hasDerivAt_const w (y s))
    refine (((hasDerivAt_E w).mul h1).add ((hasDerivAt_id w).const_mul K)).congr_deriv ?_
    ring
  have hnn : ∀ w ∈ Icc a b, 0 ≤ E w * (Gv w (y s) - w * G w (y s)) + K := by
    intro w hw
    have hwB : |w| ≤ B := by
      apply abs_le.2
      constructor
      · have := neg_abs_le a; have := le_max_left |a| |b|; have := hw.1; simp only [B]; linarith
      · have := le_abs_self b; have := le_max_right |a| |b|; have := hw.2; simp only [B]; linarith
    have h1 := Gv_sub_ge hη hηb hwB
    rw [← hK] at h1
    nlinarith [E_pos w, E_le_one w, mul_le_mul_of_nonneg_left h1 (E_pos w).le]
  have step : ∀ p q, p ∈ Icc a b → q ∈ Icc a b → p ≤ q → (q ≤ 0 ∨ 0 ≤ p) → ψ p ≤ ψ q := by
    intro p q hp hq hpq h0
    have : MonotoneOn ψ (Icc p q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p q) hcont.continuousOn ?_ ?_
      · intro w hw
        rw [interior_Icc] at hw
        exact (hder w (by rcases h0 with h | h
                          · exact (hw.2.trans_le h).ne
                          · exact (h.trans_lt hw.1).ne')).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        rw [(hder w (by rcases h0 with h | h
                        · exact (hw.2.trans_le h).ne
                        · exact (h.trans_lt hw.1).ne')).deriv]
        exact hnn w ⟨hp.1.trans hw.1.le, hw.2.le.trans hq.2⟩
    exact this (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  have hψst : ψ s ≤ ψ t := by
    rcases le_total t 0 with h | h
    · exact step s t hs ht hst (Or.inl h)
    rcases le_total 0 s with h' | h'
    · exact step s t hs ht hst (Or.inr h')
    · have h0 : (0:ℝ) ∈ Icc a b := ⟨hs.1.trans h', h.trans ht.2⟩
      exact (step s 0 hs h0 h' (Or.inl le_rfl)).trans (step 0 t h0 ht h (Or.inr le_rfl))
  have hGm : G t (y s) ≤ G t (y t) := G_mono (hy hs ht hst)
  have := mul_le_mul_of_nonneg_left hGm (E_pos t).le
  simp only [hψ] at hψst
  linarith

/-! ### Consequences of the pointwise problem -/

variable {N : ℕ} {Q P Pd : ℝ → ℝ}

namespace Reduced

/-- The reflected problem. -/
lemma reflect (h : Reduced N Q P Pd) :
    Reduced N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) := by
  have hPhi : ∀ v s, Phi N (fun t => -P (-t)) v s = Phi N P (-v) (-s) := by
    intro v s
    unfold Phi
    have : ∫ t in (0:ℝ)..s, -P (-t) = ∫ t in (0:ℝ)..(-s), P t := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun t => P t), neg_zero,
        intervalIntegral.integral_symm, neg_neg]
    rw [this]; ring
  refine ⟨h.hN, fun t => ?_, fun t => h.hPd _, fun a b hab => ?_, fun v => ?_, fun v w s hs => ?_⟩
  · have := ((h.hP (-t)).comp t (hasDerivAt_neg t)).neg
    refine this.congr_deriv ?_
    ring
  · exact neg_le_neg (h.mono (neg_le_neg hab))
  · have := h.foc (-v)
    simp only [neg_neg]
    have e : -Q (-v) * Pd (Q (-v)) / (N:ℝ) = -(Q (-v) * Pd (Q (-v)) / N) := by ring
    rw [e]; linarith
  · rw [hPhi, hPhi, neg_neg]
    refine h.loc (-v) (-w) (-s) ?_
    rw [mem_uIcc] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith

lemma Npos (h : Reduced N Q P Pd) : (0:ℝ) < N := by exact_mod_cast h.hN

lemma P_strictMono (h : Reduced N Q P Pd) : StrictMono P :=
  strictMono_of_hasDerivAt_pos h.hP h.hPd

lemma u_eq (h : Reduced N Q P Pd) (v : ℝ) : v - P (Q v) = Q v * Pd (Q v) / N := by
  linarith [h.foc v]

/-- The order vanishes exactly at `v₀ = p̄(0)`: `sup{Q ≤ 0} = inf{Q ≥ 0} = p̄(0)`. -/
lemma Q_zero (h : Reduced N Q P Pd) : Q (P 0) = 0 := by
  have hN := h.Npos
  have hu := h.u_eq (P 0)
  rcases lt_trichotomy (Q (P 0)) 0 with h1 | h1 | h1
  · have h2 := h.P_strictMono h1
    have : Q (P 0) * Pd (Q (P 0)) / N < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 (h.hPd _)) hN
    linarith
  · exact h1
  · have h2 := h.P_strictMono h1
    have : 0 < Q (P 0) * Pd (Q (P 0)) / N := div_pos (mul_pos h1 (h.hPd _)) hN
    linarith

lemma Q_pos (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) : 0 < Q v := by
  have h1 : 0 ≤ Q v := by rw [← h.Q_zero]; exact h.mono hv.le
  refine lt_of_le_of_ne h1 fun h0 => ?_
  have := h.foc v
  rw [← h0] at this
  simp at this
  linarith

lemma u_pos (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) : 0 < v - P (Q v) := by
  rw [h.u_eq]; exact div_pos (mul_pos (h.Q_pos hv) (h.hPd _)) h.Npos

lemma I_pos (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) : 0 < If N Q P v :=
  mul_pos (pow_pos (h.Q_pos hv) N) (h.u_pos hv)

lemma hasDerivAt_Phi (h : Reduced N Q P Pd) (v s : ℝ) :
    HasDerivAt (Phi N P v) (v - P s - s * Pd s / N) s := by
  have hN := h.Npos.ne'
  have hc : Continuous P := continuous_iff_continuousAt.2 fun t => (h.hP t).continuousAt
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 := (((hasDerivAt_id s).mul_const v).sub (((hasDerivAt_id s).mul (h.hP s)).div_const (N:ℝ))).sub
    (h1.const_mul (((N:ℝ) - 1) / N))
  refine h2.congr_deriv ?_
  simp only [id]; field_simp; ring

/-- **The integrated inequality** `d(Q^N u) ≥ Q^N dv`. -/
lemma I_increment (h : Reduced N Q P Pd) {v v' : ℝ} (hv : P 0 < v) (hvv : v ≤ v') :
    Q v ^ N * (v' - v) ≤ If N Q P v' - If N Q P v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := h.hN; omega⟩
  set q := Q v
  set q' := Q v'
  have hq : 0 < q := h.Q_pos hv
  have hqq : q ≤ q' := h.mono hvv
  set M := Phi (n + 1) P v' q' with hM
  have hle : ∀ s ∈ Icc q q', Phi (n + 1) P v' s ≤ M := by
    intro s hs
    exact h.loc v' v s (by rw [uIcc_comm, uIcc_of_le hqq]; exact hs)
  set K : ℝ → ℝ := fun s => s ^ (n + 1) * (v' - P s) - (n + 1) * s ^ n * (Phi (n + 1) P v' s - M) with hK
  have hder : ∀ s, HasDerivAt K (-((n + 1) * (n * s ^ (n - 1)) * (Phi (n + 1) P v' s - M))) s := by
    intro s
    have h1 := (hasDerivAt_pow (n + 1) s).mul ((h.hP s).const_sub v')
    have h2 := ((hasDerivAt_pow n s).const_mul ((n:ℝ) + 1)).mul ((h.hasDerivAt_Phi v' s).sub_const M)
    refine (h1.sub h2).congr_deriv ?_
    push_cast
    have : ((n:ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hmono : MonotoneOn K (Icc q q') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc q q')
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hder s).deriv]
    have a1 := hle s ⟨hs.1.le, hs.2.le⟩
    have a2 : 0 < s := hq.trans hs.1
    have a3 : 0 ≤ ((n:ℝ) + 1) * (n * s ^ (n - 1)) := by positivity
    nlinarith
  have h1 := hmono (left_mem_Icc.2 hqq) (right_mem_Icc.2 hqq) hqq
  have h2 := hle q (left_mem_Icc.2 hqq)
  have h3 : 0 ≤ ((n:ℝ) + 1) * q ^ n * (M - Phi (n + 1) P v' q) := by
    have : 0 ≤ M - Phi (n + 1) P v' q := by linarith
    positivity
  simp only [hK] at h1
  rw [← hM, sub_self, mul_zero, sub_zero] at h1
  unfold If
  change q ^ (n + 1) * (v' - v) ≤ q' ^ (n + 1) * (v' - P q') - q ^ (n + 1) * (v - P q)
  linarith

lemma I_mono (h : Reduced N Q P Pd) : MonotoneOn (If N Q P) (Ioi (P 0)) := by
  intro v hv v' _ hvv
  have h1 := h.I_increment hv hvv
  have : 0 ≤ Q v ^ N * (v' - v) := mul_nonneg (pow_nonneg (h.Q_pos hv).le N) (by linarith)
  linarith

lemma sqrtN_pos (h : Reduced N Q P Pd) : 0 < √(N:ℝ) := Real.sqrt_pos.2 h.Npos

lemma y_pos (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) : 0 < yf N Q P v := by
  have := h.I_pos hv; have := h.sqrtN_pos
  unfold yf; positivity

lemma y_mono (h : Reduced N Q P Pd) : MonotoneOn (yf N Q P) (Ioi (P 0)) := by
  intro v hv v' hv' hvv
  have := h.I_pos hv; have := h.sqrtN_pos
  have := h.I_mono hv hv' hvv
  unfold yf; gcongr

lemma y_pow (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) :
    yf N Q P v ^ (N + 1) = (N + 1) / √N ^ N * If N Q P v := by
  have := h.I_pos hv; have := h.sqrtN_pos
  unfold yf
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]

lemma x_pos (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) : 0 < xf N Q P v := by
  have := h.y_pos hv; have := h.sqrtN_pos; have := h.Q_pos hv
  unfold xf; positivity

/-- `dy ≥ (1/x) dv` at a.e. point. -/
lemma ae_deriv_y (h : Reduced N Q P Pd) :
    ∀ᵐ v, P 0 < v → ∃ d, HasDerivAt (yf N Q P) d v ∧ 1 / xf N Q P v ≤ d := by
  filter_upwards [h.y_mono.ae_differentiableWithinAt_of_mem] with v hv hv0
  have hd := ((hv hv0).differentiableAt (Ioi_mem_nhds hv0)).hasDerivAt
  refine ⟨_, hd, ?_⟩
  set d := deriv (yf N Q P) v
  have hs := h.sqrtN_pos
  have hy := h.y_pos hv0
  have hq := h.Q_pos hv0
  have hI : HasDerivAt (If N Q P) (√N ^ N * yf N Q P v ^ N * d) v := by
    have e : If N Q P =ᶠ[𝓝 v] fun w => √N ^ N / (N + 1) * yf N Q P w ^ (N + 1) := by
      filter_upwards [Ioi_mem_nhds hv0] with w hw
      rw [h.y_pow hw]; field_simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine ((hd.fun_pow (N + 1)).const_mul (√N ^ N / ((N:ℝ) + 1))).congr_deriv ?_
    push_cast; field_simp
  have hle := le_deriv_of_increment hI fun w hw => h.I_increment hv0 (le_of_lt hw)
  unfold xf
  rw [div_pow, mul_pow, one_div_div, div_le_iff₀ (by positivity)]
  linarith

/-- `u = y x/(N+1)` -/
lemma u_eq_yx (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) :
    v - P (Q v) = yf N Q P v * xf N Q P v / (N + 1) := by
  have hs := h.sqrtN_pos
  have hq := h.Q_pos hv
  have h1 := h.y_pow hv
  have h2 : yf N Q P v * xf N Q P v = √N ^ N * yf N Q P v ^ (N + 1) / Q v ^ N := by
    unfold xf; rw [div_pow, mul_pow, pow_succ]; ring
  rw [h2, h1]; unfold If; field_simp

/-- The identity between the integrand of `𝒥` and `L`. -/
lemma jf_eq (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) :
    jf N Q P Pd v = (1 + 1 / (N:ℝ)) * N / (N + 1) ^ 2 * Lf (1 / N) v (yf N Q P v) (xf N Q P v) := by
  have hN := h.Npos
  have hs := h.sqrtN_pos
  have hs2 : √(N:ℝ) ^ 2 = N := Real.sq_sqrt hN.le
  have hq := h.Q_pos hv
  have hy := h.y_pos hv
  have hu := h.u_eq_yx hv
  have ha : Pd (Q v) = N * (v - P (Q v)) / Q v := by rw [h.u_eq v]; field_simp
  have hm : P (Q v) = v - yf N Q P v * xf N Q P v / (N + 1) := by linarith
  unfold jf
  rw [ha, hu, hm]
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := h.hN; omega⟩
  set r := √N * yf N Q P v / Q v with hr
  have hr0 : 0 < r := by positivity
  have hx : xf N Q P v = r ^ N := rfl
  have hQ : Q v = √N * yf N Q P v / r := by rw [hr]; field_simp
  rw [hx, hQ]
  set y := yf N Q P v
  have p1 : (r ^ N) ^ (1 - 1 / (N:ℝ)) = r ^ n := by
    rw [← Real.rpow_natCast r N, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r n]
    congr 1; rw [hn]; push_cast; field_simp; ring
  have p2 : (r ^ N) ^ (1 + 1 / (N:ℝ)) = r ^ (N + 1) := by
    rw [← Real.rpow_natCast r N, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r (N + 1)]
    congr 1; push_cast; field_simp
  have p3 : (r ^ N) ^ (2 * (1 + 1 / (N:ℝ))) = (r ^ (N + 1)) ^ 2 := by
    rw [← p2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  unfold Lf sF cF
  rw [p1, p2, p3]
  have p4 : r ^ N = r * r ^ n := by rw [hn, pow_succ]; ring
  have p5 : r ^ (N + 1) = r ^ 2 * r ^ n := by rw [pow_succ, p4]; ring
  rw [p5, p4]
  generalize r ^ n = z
  set s := √(N:ℝ)
  rw [← hs2]
  field_simp
  ring

/-! ### Measurability -/

lemma meas_P (h : Reduced N Q P Pd) : Measurable P :=
  (continuous_iff_continuousAt.2 fun t => (h.hP t).continuousAt).measurable

lemma meas_y (h : Reduced N Q P Pd) : Measurable (yf N Q P) := by
  have h1 := h.mono.measurable
  have h2 := h.meas_P.comp h1
  unfold yf If
  exact (((h1.pow_const N).mul (measurable_id.sub h2)).const_mul _).pow_const _

lemma meas_x (h : Reduced N Q P Pd) : Measurable (xf N Q P) := by
  have h1 := h.mono.measurable
  unfold xf
  exact ((h.meas_y.const_mul _).div h1).pow_const N

lemma meas_cert (h : Reduced N Q P Pd) (e : ℝ) :
    Measurable fun v => E v * Fcert e v (yf N Q P v) (xf N Q P v) := by
  have hy := h.meas_y
  have hx := h.meas_x
  have m0 : MeasurableSet {v : ℝ | v ≤ 0} := measurableSet_Iic
  have m1 : MeasurableSet {v : ℝ | yf N Q P v ≤ v} := measurableSet_le hy measurable_id
  refine E_cont.measurable.mul ?_
  have hG : Measurable fun v => G v (yf N Q P v) := by
    unfold G
    exact Measurable.ite m0 (by fun_prop) (Measurable.ite m1 (by fun_prop) (by fun_prop))
  have hGv : Measurable fun v => Gv v (yf N Q P v) := by
    unfold Gv
    exact Measurable.ite m0 (by fun_prop) (Measurable.ite m1 (by fun_prop) (by fun_prop))
  have hGy : Measurable fun v => Gy v (yf N Q P v) := by
    unfold Gy
    exact Measurable.ite m0 (by fun_prop) (Measurable.ite m1 (by fun_prop) (by fun_prop))
  have hL : Measurable fun v => Lf e v (yf N Q P v) (xf N Q P v) := by
    unfold Lf sF cF
    fun_prop
  unfold Fcert
  exact ((hL.add hGv).add (hGy.div hx)).sub (measurable_id.mul hG)

/-! ### Integration of the certificate on a compact interval -/

/-- The certificate along the order. -/
noncomputable def cert (N : ℕ) (Q P : ℝ → ℝ) (v : ℝ) : ℝ :=
  E v * Fcert (1 / N) v (yf N Q P v) (xf N Q P v)

/-- normalizing constant `(N+1)²/(k N)` -/
noncomputable def cN (N : ℕ) : ℝ := (N + 1) ^ 2 / ((1 + 1 / (N:ℝ)) * N)

lemma cN_pos (h : Reduced N Q P Pd) : 0 < cN N := by have := h.Npos; unfold cN; positivity

lemma E_L_eq (h : Reduced N Q P Pd) {v : ℝ} (hv : P 0 < v) :
    E v * Lf (1 / N) v (yf N Q P v) (xf N Q P v) = cN N * (E v * jf N Q P Pd v) := by
  have := h.Npos
  rw [h.jf_eq hv]; unfold cN; field_simp

lemma cert_interval (h : Reduced N Q P Pd)
    (hF : ∀ v y x : ℝ, v ≠ 0 → 0 < y → 0 < x → 0 ≤ Fcert (1 / N) v y x)
    (hj : Integrable fun v => E v * jf N Q P Pd v) {a b : ℝ} (ha : P 0 < a) (hab : a ≤ b) :
    IntegrableOn (cert N Q P) (Ioo a b) ∧
      ∫ v in Ioo a b, cert N Q P v ≤ cN N * (∫ v in Ioo a b, E v * jf N Q P Pd v)
        + E b * G b (yf N Q P b) - E a * G a (yf N Q P a) := by
  have hsub : Icc a b ⊆ Ioi (P 0) := fun v hv => ha.trans_le hv.1
  obtain ⟨K, hK⟩ := slope_EG (h.y_mono.mono hsub) (h.y_pos ha)
  -- change the integrand at the single point `0`, where nothing is claimed
  set F0 : ℝ → ℝ := fun v => if v = 0 then 0 else cert N Q P v with hF0
  have hae : F0 =ᵐ[volume] cert N Q P := by
    have : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with v hv
    simp [hF0, hv]
  have key := integral_le_of_slope (h := fun v => E v * G v (yf N Q P v)) (F0 := F0)
    (l := fun v => cN N * (E v * jf N Q P Pd v)) hab hK (hj.const_mul _).integrableOn ?_ ?_ ?_
  · obtain ⟨k1, k2⟩ := key
    refine ⟨k1.congr_fun_ae (ae_restrict_of_ae hae), ?_⟩
    rw [integral_congr_ae (ae_restrict_of_ae hae), integral_const_mul] at k2
    exact k2
  · intro v hv
    simp only [hF0]
    split_ifs with h0
    · exact le_rfl
    · have hv0 := ha.trans hv.1
      exact mul_nonneg (E_pos v).le (hF v _ _ h0 (h.y_pos hv0) (h.x_pos hv0))
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const (h.meas_cert _)
  · have : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
    filter_upwards [h.ae_deriv_y, this] with v hd h0 hv
    have hv0 := ha.trans hv.1
    obtain ⟨d, h1, h2⟩ := hd hv0
    have hy := h.y_pos hv0
    refine ⟨_, (hasDerivAt_E v).mul (hasDerivAt_G_comp h0 hy h1), ?_⟩
    simp only [hF0, ite_eq_right h0, cert]
    rw [← h.E_L_eq hv0]
    have h3 : Gy v (yf N Q P v) / xf N Q P v ≤ Gy v (yf N Q P v) * d := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 (Gy_nonneg hy.le)
    have h4 := mul_le_mul_of_nonneg_left h3 (E_pos v).le
    unfold Fcert
    linarith

/-! ### The boundary term at infinity -/

/-- `E(R) y(R)` is arbitrarily small for some arbitrarily large `R`. -/
lemma boundary (h : Reduced N Q P Pd) (hQu : Integrable fun v => E v * (Q v * (v - P (Q v))))
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : ∃ b, R < b ∧ P 0 < b ∧ E b * yf N Q P b < δ := by
  by_contra hcon
  push Not at hcon
  have hN := h.Npos
  have hs := h.sqrtN_pos
  set R1 := max R (P 0) + 1 with hR1
  have hR : ∀ v, R1 ≤ v → R < v ∧ P 0 < v := fun v hv =>
    ⟨by have := le_max_left R (P 0); linarith, by have := le_max_right R (P 0); linarith⟩
  have hR10 := (hR R1 le_rfl).2
  set I1 := If N Q P R1
  have hI1 : 0 < I1 := h.I_pos hR10
  set β : ℝ := 1 / ((N:ℝ) + 1) ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  set γ : ℝ := 1 / ((N:ℝ) + 1) with hγ
  set θ : ℝ := γ - ((N:ℝ) - 1) * β with hθ
  have hθ0 : 0 ≤ θ := by
    have : θ = 2 / ((N:ℝ) + 1) ^ 2 := by rw [hθ, hγ, hβ]; field_simp; ring
    rw [this]; positivity
  set c1 := I1 ^ θ
  have hc1 : 0 < c1 := by positivity
  set c2 := min 1 c1
  have hc2 : 0 < c2 := lt_min one_pos hc1
  -- `A` and `B`
  set A : ℝ → ℝ := fun v => Q v * (v - P (Q v)) * If N Q P v ^ (-γ) with hA
  set B : ℝ → ℝ := fun v => Q v ^ N * If N Q P v ^ (-(1 + β)) with hB
  have hAB : ∀ v, R1 ≤ v → c2 ≤ A v + B v := by
    intro v hv
    have hv0 := (hR v hv).2
    have hq := h.Q_pos hv0
    have hu := h.u_pos hv0
    have hI := h.I_pos hv0
    have hA0 : 0 < A v := by simp only [hA]; positivity
    have hB0 : 0 < B v := by simp only [hB]; positivity
    by_contra hc
    push Not at hc
    have hAc : A v < c2 := by linarith
    have hBc : B v < 1 := by have := min_le_left 1 c1; linarith
    obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := h.hN; omega⟩
    have prod : A v ^ N * B v ^ n = If N Q P v ^ θ := by
      have e1 : (Q v * (v - P (Q v))) ^ N * (Q v ^ N) ^ n = If N Q P v ^ N := by
        unfold If; rw [mul_pow, mul_pow, hn]; ring
      have e2 : A v ^ N * B v ^ n = ((Q v * (v - P (Q v))) ^ N * (Q v ^ N) ^ n)
          * ((If N Q P v ^ (-γ)) ^ N * (If N Q P v ^ (-(1 + β))) ^ n) := by
        simp only [hA, hB]; rw [mul_pow, mul_pow]; ring
      rw [e2, e1, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ _) N, ← Real.rpow_natCast (_ ^ _) n,
        ← Real.rpow_mul hI.le, ← Real.rpow_mul hI.le, ← Real.rpow_add hI, ← Real.rpow_add hI]
      congr 1
      have hnn : (n:ℝ) = N - 1 := by rw [hn]; push_cast; ring
      rw [hnn, hθ, hγ, hβ]; field_simp; ring
    have low : c1 ≤ If N Q P v ^ θ :=
      Real.rpow_le_rpow hI1.le (h.I_mono hR10 hv0 hv) hθ0
    have up : A v ^ N * B v ^ n < c2 := by
      have a1 : A v ^ N ≤ A v := by
        have : A v ≤ 1 := by have := min_le_left 1 c1; linarith
        calc A v ^ N ≤ A v ^ 1 := pow_le_pow_of_le_one hA0.le this h.hN
          _ = A v := pow_one _
      have a2 : B v ^ n ≤ 1 := pow_le_one₀ hB0.le hBc.le
      calc A v ^ N * B v ^ n ≤ A v * 1 := mul_le_mul a1 a2 (by positivity) hA0.le
        _ < c2 := by linarith
    have := min_le_right 1 c1
    linarith
  -- `A ≤ C · E Q u`
  set κ : ℝ := (((N:ℝ) + 1) / √N ^ N) ^ γ with hκ
  have hκ0 : 0 < κ := by positivity
  have hAle : ∀ v, R1 ≤ v → A v ≤ κ / δ * (E v * (Q v * (v - P (Q v)))) := by
    intro v hv
    obtain ⟨hv1, hv0⟩ := hR v hv
    have hq := h.Q_pos hv0
    have hu := h.u_pos hv0
    have hI := h.I_pos hv0
    have h1 := hcon v hv1 hv0
    have hy : yf N Q P v = κ * If N Q P v ^ γ := by
      unfold yf; rw [Real.mul_rpow (by positivity) hI.le]
    rw [hy] at h1
    have h2 : If N Q P v ^ (-γ) ≤ κ / δ * E v := by
      rw [Real.rpow_neg hI.le, inv_le_iff_one_le_mul₀ (by positivity)]
      have : κ / δ * E v * If N Q P v ^ γ = (E v * (κ * If N Q P v ^ γ)) / δ := by field_simp
      rw [this, le_div_iff₀ hδ]; linarith
    simp only [hA]
    calc Q v * (v - P (Q v)) * If N Q P v ^ (-γ) ≤ Q v * (v - P (Q v)) * (κ / δ * E v) := by gcongr
      _ = _ := by ring
  -- `B ≤ ψ' / β`
  set ψ : ℝ → ℝ := fun v => -If N Q P v ^ (-β) with hψ
  have hψm : MonotoneOn ψ (Ioi (P 0)) := by
    intro v hv w hw hvw
    simp only [hψ]
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos (h.I_pos hv) (h.I_mono hv hw hvw) (by linarith))
  have hBle : ∀ᵐ v, P 0 < v → B v ≤ 1 / β * deriv ψ v := by
    filter_upwards [h.I_mono.ae_differentiableWithinAt_of_mem] with v hv hv0
    have hd := ((hv hv0).differentiableAt (Ioi_mem_nhds hv0)).hasDerivAt
    have hI := h.I_pos hv0
    have hle := le_deriv_of_increment hd fun w hw => h.I_increment hv0 (le_of_lt hw)
    have hψd : HasDerivAt ψ (-(deriv (If N Q P) v * (-β) * If N Q P v ^ (-β - 1))) v :=
      (hd.rpow_const (Or.inl hI.ne')).neg
    rw [hψd.deriv]
    have e : 1 / β * -(deriv (If N Q P) v * (-β) * If N Q P v ^ (-β - 1))
        = deriv (If N Q P) v * If N Q P v ^ (-(1 + β)) := by
      rw [show -(1 + β) = -β - 1 by ring]; field_simp
    rw [e]; simp only [hB]; gcongr
  -- contradiction with the length of a long interval
  set S : ℝ := κ / δ * ∫ v, E v * (Q v * (v - P (Q v))) ∂(volume.restrict (Ioi (P 0))) with hS
  set M : ℝ := 1 / β * I1 ^ (-β) with hM
  have hbound : ∀ T, R1 ≤ T → c2 * (T - R1) ≤ S + M := by
    intro T hT
    have hsub : uIcc R1 T ⊆ Ioi (P 0) := by
      rw [uIcc_of_le hT]; exact fun v hv => hR10.trans_le hv.1
    have hm := hψm.mono hsub
    have i1 := hm.intervalIntegrable_deriv
    have i2 := hm.intervalIntegral_deriv_mem_uIcc
    have hψle : ψ R1 ≤ ψ T := hψm hR10 (hR T hT).2 hT
    rw [uIcc_of_le (by linarith)] at i2
    have hψT : ψ T ≤ 0 := by
      have := h.I_pos (hR T hT).2
      simp only [hψ]; have : 0 < If N Q P T ^ (-β) := by positivity
      linarith
    have i3 : IntervalIntegrable (fun v => κ / δ * (E v * (Q v * (v - P (Q v))))) volume R1 T :=
      (hQu.const_mul _).intervalIntegrable
    have i4 : ∫ v in R1..T, c2 ≤ ∫ v in R1..T, (κ / δ * (E v * (Q v * (v - P (Q v)))) + 1 / β * deriv ψ v) := by
      refine intervalIntegral.integral_mono_ae_restrict hT (by simp) (i3.add (i1.const_mul _)) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [hBle] with v hv hvm
      have := hAB v hvm.1
      have := hAle v hvm.1
      have := hv (hR v hvm.1).2
      linarith
    rw [intervalIntegral.integral_add i3 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at i4
    have i5 : ∫ v in R1..T, E v * (Q v * (v - P (Q v)))
        ≤ ∫ v, E v * (Q v * (v - P (Q v))) ∂(volume.restrict (Ioi (P 0))) := by
      rw [intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_set hQu.integrableOn ?_ (Eventually.of_forall fun v hv => hR10.trans hv.1)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have := h.Q_pos hv; have := h.u_pos hv; have := E_pos v
      positivity
    have i6 := mul_le_mul_of_nonneg_left i5 (by positivity : 0 ≤ κ / δ)
    have i7 := mul_le_mul_of_nonneg_left (i2.2.trans (by linarith : ψ T - ψ R1 ≤ I1 ^ (-β)))
      (by positivity : 0 ≤ 1 / β)
    linarith
  have hT := hbound (R1 + (|S + M| + 1) / c2) (by have : 0 ≤ (|S + M| + 1) / c2 := by positivity
                                                  linarith)
  have : c2 * (R1 + (|S + M| + 1) / c2 - R1) = |S + M| + 1 := by field_simp; ring
  rw [this] at hT
  linarith [le_abs_self (S + M)]

/-! ### The half-line inequality -/

/-- `-E(v₀) G(v₀, 0)` -/
noncomputable def bd (v : ℝ) : ℝ := E v * (v * (1 + v ^ 2 / 2))

lemma bd_neg (v : ℝ) : bd (-v) = -bd v := by unfold bd; rw [E_neg]; ring

lemma half_line (h : Reduced N Q P Pd)
    (hF : ∀ v y x : ℝ, v ≠ 0 → 0 < y → 0 < x → 0 ≤ Fcert (1 / N) v y x)
    (hj : Integrable fun v => E v * jf N Q P Pd v)
    (hQu : Integrable fun v => E v * (Q v * (v - P (Q v)))) {a b : ℝ} (ha : P 0 < a) (hab : a ≤ b) :
    ∫ v in Ioo a b, cert N Q P v
      ≤ cN N * (∫ v in Ioi (P 0), E v * jf N Q P Pd v) + bd (P 0) := by
  -- endpoints
  have hb : ∀ n : ℕ, ∃ t, b + n < t ∧ P 0 < t ∧ E t * yf N Q P t < 1 / ((n:ℝ) + 1) := fun n =>
    h.boundary hQu (by positivity) _
  choose t ht1 ht0 ht2 using hb
  set s : ℕ → ℝ := fun n => P 0 + (a - P 0) / ((n:ℝ) + 1) with hs
  have hs0 : ∀ n, P 0 < s n := fun n => by
    have : 0 < (a - P 0) / ((n:ℝ) + 1) := div_pos (by linarith) (by positivity)
    simp only [hs]; linarith
  have hsa : ∀ n, s n ≤ a := fun n => by
    have : (a - P 0) / ((n:ℝ) + 1) ≤ a - P 0 := div_le_self (by linarith) (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    simp only [hs]; linarith
  have hinv : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hslim : Tendsto s atTop (𝓝 (P 0)) := by
    have := (hinv.const_mul (a - P 0)).const_add (P 0)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [hs]; ring
  have htlim : Tendsto t atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => b + (n:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => (ht1 n).le) h1
  set g : ℝ → ℝ := fun v => E v * jf N Q P Pd v with hg
  have cover : AECover (volume.restrict (Ioi (P 0))) atTop fun n => Ioo (s n) (t n) := by
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_),
      fun n => measurableSet_Ioo⟩
    filter_upwards [hslim.eventually_lt_const hv, htlim.eventually_gt_atTop v] with n h1 h2
    exact ⟨h1, h2⟩
  have hlim : Tendsto (fun n => ∫ v in Ioo (s n) (t n), g v) atTop (𝓝 (∫ v in Ioi (P 0), g v)) := by
    have := cover.integral_tendsto_of_countably_generated (f := g) hj.integrableOn
    refine this.congr fun n => ?_
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2]
    exact fun v hv => (hs0 n).trans hv.1
  have hbd : Tendsto (fun n => bd (s n)) atTop (𝓝 (bd (P 0))) := by
    have : Continuous bd := by unfold bd; exact E_cont.mul (by fun_prop)
    exact (this.tendsto _).comp hslim
  have hall := ((hlim.const_mul (cN N)).add hinv).add hbd
  rw [add_zero] at hall
  refine ge_of_tendsto hall ?_
  filter_upwards [htlim.eventually_gt_atTop 0] with n hn
  have hst : s n ≤ t n := (hsa n).trans (hab.trans (by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith [ht1 n]))
  obtain ⟨c1, c2⟩ := h.cert_interval hF hj (hs0 n) hst
  have c3 : ∫ v in Ioo a b, cert N Q P v ≤ ∫ v in Ioo (s n) (t n), cert N Q P v := by
    refine setIntegral_mono_set c1 ?_ (Eventually.of_forall ?_)
    · have : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [this] with v h0 hv
      have hv0 := (hs0 n).trans hv.1
      exact mul_nonneg (E_pos v).le (hF v _ _ h0 (h.y_pos hv0) (h.x_pos hv0))
    · intro v hv
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨(hsa n).trans_lt hv.1, hv.2.trans (by linarith [ht1 n])⟩
  have c4 : E (t n) * G (t n) (yf N Q P (t n)) ≤ E (t n) * yf N Q P (t n) :=
    mul_le_mul_of_nonneg_left (G_le hn) (E_pos _).le
  have c5 : -(E (s n) * G (s n) (yf N Q P (s n))) ≤ bd (s n) := by
    have := mul_le_mul_of_nonneg_left (G_mono (v := s n) (h.y_pos (hs0 n)).le) (E_pos (s n)).le
    rw [G_zero] at this
    unfold bd; linarith
  linarith [ht2 n]

lemma jf_reflect (v : ℝ) :
    jf N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) v = jf N Q P Pd (-v) := by
  unfold jf; simp only [neg_neg]; ring

/-- On the side where the order is positive, `𝒥 ≤ 0` forces `v > 0` and `Q v = √N v`. -/
lemma right_side (h : Reduced N Q P Pd)
    (hF : ∀ v y x : ℝ, v ≠ 0 → 0 < y → 0 < x →
      0 ≤ Fcert (1 / N) v y x ∧ (Fcert (1 / N) v y x = 0 → 0 < v ∧ y = v ∧ x = 1))
    (hj : Integrable fun v => E v * jf N Q P Pd v)
    (hQu : Integrable fun v => E v * (Q v * (v - P (Q v))))
    (hJ : ∫ v, E v * jf N Q P Pd v ≤ 0) :
    ∀ᵐ v, P 0 < v → 0 < v ∧ Q v = √N * v := by
  have hF' := fun v y x hv hy hx => (hF v y x hv hy hx).1
  have hne : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
  -- the reflected half-line
  have hj' : Integrable fun v => E v *
      jf N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) v := by
    refine hj.comp_neg.congr (Eventually.of_forall fun v => ?_)
    simp only [jf_reflect, E_neg]
  have hQu' : Integrable fun v => E v * ((fun v => -Q (-v)) v * (v - (fun t => -P (-t)) ((fun v => -Q (-v)) v))) := by
    refine hQu.comp_neg.congr (Eventually.of_forall fun v => ?_)
    simp only [E_neg, neg_neg]; ring
  have left := h.reflect.half_line hF' hj' hQu' (a := (fun t => -P (-t)) 0 + 1)
    (b := (fun t => -P (-t)) 0 + 1) (by simp) le_rfl
  simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, neg_zero, jf_reflect] at left
  have e1 : ∫ v in Ioi (-P 0), E v * jf N Q P Pd (-v) = ∫ v in Iic (P 0), E v * jf N Q P Pd v := by
    have := integral_comp_neg_Ioi (-P 0) (fun v => E v * jf N Q P Pd v)
    simpa only [E_neg, neg_neg] using this
  rw [e1, bd_neg] at left
  have split : (∫ v in Iic (P 0), E v * jf N Q P Pd v) + ∫ v in Ioi (P 0), E v * jf N Q P Pd v
      = ∫ v, E v * jf N Q P Pd v := by
    have := integral_add_compl (μ := volume) (measurableSet_Iic (a := P 0)) hj
    rwa [compl_Iic] at this
  have hc := h.cN_pos
  have zero : ∀ a b, P 0 < a → a ≤ b → ∀ᵐ v, v ∈ Ioo a b → cert N Q P v = 0 := by
    intro a b ha hab
    have r1 := h.half_line hF' hj hQu ha hab
    have r2 : ∫ v in Ioo a b, cert N Q P v ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hc.le hJ
      rw [← split, mul_add] at this
      linarith
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] cert N Q P := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [hne] with v h0 hv
      have hv0 := ha.trans hv.1
      exact mul_nonneg (E_pos v).le (hF' v _ _ h0 (h.y_pos hv0) (h.x_pos hv0))
    have r3 := le_antisymm r2 (integral_nonneg_of_ae hnn)
    have r4 := (integral_eq_zero_iff_of_nonneg_ae hnn (h.cert_interval hF' hj ha hab).1).1 r3
    exact (ae_restrict_iff' measurableSet_Ioo).1 r4
  have zero' : ∀ᵐ v, ∀ n : ℕ, v ∈ Ioo (P 0 + 1 / ((n:ℝ) + 1)) (P 0 + 1 / ((n:ℝ) + 1) + n) → cert N Q P v = 0 := by
    rw [ae_all_iff]; intro n
    refine zero _ _ ?_ ?_
    · have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  filter_upwards [zero', hne] with v hv h0 hv0
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, 1 / ((n:ℝ) + 1) < v - P 0 ∧ v - P 0 < n := by
    obtain ⟨n1, h1⟩ := exists_nat_one_div_lt (sub_pos.2 hv0)
    obtain ⟨n2, h2⟩ := exists_nat_gt (v - P 0)
    refine ⟨max n1 n2, lt_of_le_of_lt ?_ h1, h2.trans_le (by exact_mod_cast le_max_right _ _)⟩
    have : (n1:ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left _ _
    gcongr
  have hp : 0 < 1 / ((n:ℝ) + 1) := by positivity
  have hz := hv n ⟨by linarith, by linarith⟩
  have hz' : Fcert (1 / N) v (yf N Q P v) (xf N Q P v) = 0 := by
    unfold cert at hz
    exact (mul_eq_zero.1 hz).resolve_left (E_pos v).ne'
  obtain ⟨q1, q2, q3⟩ := (hF v _ _ h0 (h.y_pos hv0) (h.x_pos hv0)).2 hz'
  refine ⟨q1, ?_⟩
  have hq := h.Q_pos hv0
  unfold xf at q3
  rw [q2] at q3
  have q4 := (pow_eq_one_iff_of_nonneg (by positivity) (by have := h.hN; omega)).1 q3
  rw [div_eq_one_iff_eq hq.ne'] at q4
  exact q4.symm

/-- **Deterministic conclusion.** Under the pointwise problem and the certificate, `𝒥 ≤ 0` (with integrability)
forces the linear order. -/
theorem linear_of_J (h : Reduced N Q P Pd)
    (hF : ∀ v y x : ℝ, v ≠ 0 → 0 < y → 0 < x →
      0 ≤ Fcert (1 / N) v y x ∧ (Fcert (1 / N) v y x = 0 → 0 < v ∧ y = v ∧ x = 1))
    (hj : Integrable fun v => E v * jf N Q P Pd v)
    (hQu : Integrable fun v => E v * (Q v * (v - P (Q v))))
    (hJ : ∫ v, E v * jf N Q P Pd v ≤ 0) :
    ∀ᵐ v, Q v = √N * v := by
  have r := h.right_side hF hj hQu hJ
  have hj' : Integrable fun v => E v *
      jf N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) v := by
    refine hj.comp_neg.congr (Eventually.of_forall fun v => ?_)
    simp only [jf_reflect, E_neg]
  have hQu' : Integrable fun v => E v * ((fun v => -Q (-v)) v * (v - (fun t => -P (-t)) ((fun v => -Q (-v)) v))) := by
    refine hQu.comp_neg.congr (Eventually.of_forall fun v => ?_)
    simp only [E_neg, neg_neg]; ring
  have hJ' : ∫ v, E v * jf N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) v ≤ 0 := by
    have : ∫ v, E v * jf N (fun v => -Q (-v)) (fun t => -P (-t)) (fun t => Pd (-t)) v
        = ∫ v, E v * jf N Q P Pd v := by
      rw [← integral_neg_eq_self]
      simp only [jf_reflect, E_neg, neg_neg]
    rw [this]; exact hJ
  have l := h.reflect.right_side hF hj' hQu' hJ'
  simp only [neg_zero] at l
  have l' : ∀ᵐ v, -P 0 < -v → 0 < -v ∧ -Q v = √N * -v := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae l
    simpa using this
  have hne : ∀ᵐ v : ℝ, v ≠ P 0 := by simp [ae_iff]
  filter_upwards [r, l', hne] with v h1 h2 h3
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · have := (h2 (by linarith)).2; linarith
  · exact (h1 h4).2

end Reduced

end V77KyleU

#print axioms V77KyleU.Reduced.I_increment
#print axioms V77KyleU.Reduced.half_line
#print axioms V77KyleU.Reduced.linear_of_J
