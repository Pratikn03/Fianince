import Proofs.Formal.V77_ReactRate

/-!
# thm:gab_audit: the advantage of audits, and the firm's own distortion

`firmLoss b c y x` is eq:gab_loss with `z = x - y`: friction `b` on the firm's net order, `c` on each pod's.
`SepOpt b c r y x`, `NetOpt b c τ y x`: `x` minimizes the loss plus the fee, billed separately or netted, given
the pods' no-fee flows `y`.  `tauBC P Y ḡ b c M` is `τ_M` (net friction `b_M = b + c/M`).

* Text before the theorem: `commingling_deterred`; `V77Rate.netted_unit` is the reduction to `b_M`.
* (i) `audit_i` (reacting unit), `audit_i_fixed` (flow that does not react); the table: `row_fixed`, `row_net`,
  `row_own`.
* (ii) `sep_lower` (state by state), `ell_pos`, `sep_cost` (at least `ℓ' M (1 + o(1))`, uniformly in the rate
  `r ≥ ḡ`); `net_cost_order`, `net_cost_own`; `sep_upper`, `net_cost_exact`.
* (iii) `net_wins`, `sep_wins`.
* Existence of the optima: `sep_exists`, `net_exists`; `sep_unique_cont`.
* Remark "Drift": `drift`.

Differences from print.
* Losses are expectations of `firmLoss` at any selection of minimizers, one for each state.
* `row_fixed` is along the `M` for which `0` is attainable, with `v = δ² s2`, as in `V77Rate.fixed_rate_sq`.
* `net_wins` and `sep_wins` compare with the policies that lock the class, written as `r ≥ ḡ`, `q ≥ 1/m` and
  `τ ≥ τ_M`; by `audit_i` these are exactly the locking policies (print also has `q ≤ 1`).
* `drift` follows from `cap_limit`, a truncated second-moment limit, in place of the third-moment inequality.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped Real NNReal BoundedContinuousFunction

namespace V77NetAudit
open V77React V77Window V77Rate

/-! ## The firm's loss and its two problems, state by state -/

/-- eq:gab_loss: the firm's loss before the fee, `z = x - y`. -/
noncomputable def firmLoss {M : ℕ} (b c : ℝ) (y x : Fin M → ℝ) : ℝ :=
  b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2

/-- `x` is optimal under separate billing at rate `r`. -/
def SepOpt {M : ℕ} (b c r : ℝ) (y x : Fin M → ℝ) : Prop :=
  IsMinOn (fun x => firmLoss b c y x + r * ∑ m, |x m|) univ x

/-- `x` is optimal under netted billing at rate `τ`. -/
def NetOpt {M : ℕ} (b c τ : ℝ) (y x : Fin M → ℝ) : Prop :=
  IsMinOn (fun x => firmLoss b c y x + τ * |∑ m, x m|) univ x

lemma firmLoss_nonneg {M : ℕ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (y x : Fin M → ℝ) : 0 ≤ firmLoss b c y x := by
  unfold firmLoss; positivity

lemma firmLoss_cont {M : ℕ} (b c : ℝ) : Continuous fun p : (Fin M → ℝ) × (Fin M → ℝ) => firmLoss b c p.1 p.2 := by
  unfold firmLoss; fun_prop

/-- Existence under separate billing. -/
theorem sep_exists {M : ℕ} {b c r : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r) (y : Fin M → ℝ) :
    ∃ x, SepOpt b c r y x := by
  have hcont : Continuous fun x : Fin M → ℝ => firmLoss b c y x + r * ∑ m, |x m| := by
    unfold firmLoss; fun_prop
  have hlim : Tendsto (fun x : Fin M → ℝ => firmLoss b c y x + r * ∑ m, |x m|) (cocompact _) atTop := by
    refine tendsto_atTop_mono (fun x => ?_) ((tendsto_norm_cocompact_atTop (E := Fin M → ℝ)).const_mul_atTop hr)
    have h1 : ‖x‖ ≤ ∑ m, |x m| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun m => ?_
      exact Finset.single_le_sum (f := fun m => |x m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    have := firmLoss_nonneg hb hc y x
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  obtain ⟨x, hx⟩ := hcont.exists_forall_le hlim
  exact ⟨x, fun z _ => hx z⟩

/-- One-coordinate deviations. -/
lemma sep_dev {M : ℕ} {b c r : ℝ} {y x : Fin M → ℝ} (h : SepOpt b c r y x) (m : Fin M) (t : ℝ) :
    0 ≤ (b * ∑ k, (x k - y k) + c * (x m - y m)) * t + (b + c) / 2 * t ^ 2 + r * (|x m + t| - |x m|) := by
  classical
  have h1 := h (mem_univ (x + Pi.single m t))
  simp only [mem_ofPred_eq, firmLoss, Pi.add_apply] at h1
  have s0 : ∀ f : Fin M → ℝ → ℝ, ∑ k, f k ((Pi.single m t : Fin M → ℝ) k) =
      ∑ k, f k 0 + (f m t - f m 0) := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase (a := m) (f := fun k => f k 0) _ (Finset.mem_univ m)]
    rw [Pi.single_eq_same, Finset.sum_congr rfl fun k hk => by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]]
    ring
  have s1 := s0 fun k z => x k + z - y k
  have s2 := s0 fun k z => (x k + z - y k) ^ 2
  have s3 := s0 fun k z => |x k + z|
  simp only [add_zero] at s1 s2 s3
  rw [s1, s2, s3] at h1
  nlinarith

/-- `q t + a t² ≥ 0` near `0` forces `q = 0`. -/
lemma lin_zero {q a e : ℝ} (he : 0 < e) (h : ∀ t, |t| < e → 0 ≤ q * t + a * t ^ 2) : q = 0 := by
  by_contra hq
  have hd : HasDerivAt (fun t : ℝ => q * t + a * t ^ 2) q 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul q).fun_add (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul a)
    simpa using this
  have hm : IsLocalMin (fun t : ℝ => q * t + a * t ^ 2) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) he] with t ht
    have : |t| < e := by simpa using ht
    simpa using h t this
  exact hq (hm.hasDerivAt_eq_zero hd)

/-- First-order condition at a pod that trades. -/
lemma sep_foc {M : ℕ} {b c r : ℝ} {y x : Fin M → ℝ} (h : SepOpt b c r y x) (m : Fin M) :
    (0 < x m → b * ∑ k, (x k - y k) + c * (x m - y m) + r = 0) ∧
    (x m < 0 → b * ∑ k, (x k - y k) + c * (x m - y m) - r = 0) := by
  constructor
  · intro hx
    refine lin_zero (a := (b + c) / 2) hx fun t ht => ?_
    have := sep_dev h m t
    rw [abs_of_pos hx, abs_of_pos (by linarith [(abs_lt.1 ht).1])] at this
    linarith
  · intro hx
    refine lin_zero (a := (b + c) / 2) (neg_pos.2 hx) fun t ht => ?_
    have := sep_dev h m t
    rw [abs_of_neg hx, abs_of_neg (by linarith [(abs_lt.1 ht).2])] at this
    linarith

/-- **Every pod on the right side of the common price loses.** -/
lemma sep_pod {M : ℕ} {b c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) {y x : Fin M → ℝ} (h : SepOpt b c r y x) (m : Fin M) :
    (0 ≤ b * ∑ k, (x k - y k) → 0 < y m → min (y m ^ 2) ((r / c) ^ 2) ≤ (x m - y m) ^ 2) ∧
    (b * ∑ k, (x k - y k) ≤ 0 → y m < 0 → min (y m ^ 2) ((r / c) ^ 2) ≤ (x m - y m) ^ 2) := by
  obtain ⟨f1, f2⟩ := sep_foc h m
  set l := b * ∑ k, (x k - y k)
  have hrc : 0 ≤ r / c := by positivity
  constructor
  · intro hl hy
    rcases lt_trichotomy (x m) 0 with hx | hx | hx
    · refine (min_le_left _ _).trans ?_; nlinarith
    · rw [hx]; refine (min_le_left _ _).trans (le_of_eq (by ring))
    · have e := f1 hx
      refine (min_le_right _ _).trans ?_
      have : r / c ≤ -(x m - y m) := by rw [div_le_iff₀ hc]; linarith
      nlinarith
  · intro hl hy
    rcases lt_trichotomy (x m) 0 with hx | hx | hx
    · have e := f2 hx
      refine (min_le_right _ _).trans ?_
      have : r / c ≤ x m - y m := by rw [div_le_iff₀ hc]; linarith
      nlinarith
    · rw [hx]; refine (min_le_left _ _).trans (le_of_eq (by ring))
    · refine (min_le_left _ _).trans ?_; nlinarith

/-- `min{y², k²} 1{y > 0}`. -/
noncomputable def cutP (k y : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun y => min (y ^ 2) (k ^ 2)) y
/-- `min{y², k²} 1{y < 0}`. -/
noncomputable def cutN (k y : ℝ) : ℝ := (Iio (0 : ℝ)).indicator (fun y => min (y ^ 2) (k ^ 2)) y

lemma cut_bd (k y : ℝ) : (0 ≤ cutP k y ∧ cutP k y ≤ k ^ 2) ∧ (0 ≤ cutN k y ∧ cutN k y ≤ k ^ 2) := by
  have h0 : 0 ≤ min (y ^ 2) (k ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  unfold cutP cutN
  refine ⟨⟨indicator_nonneg (fun z _ => le_min (sq_nonneg _) (sq_nonneg _)) _, ?_⟩,
    ⟨indicator_nonneg (fun z _ => le_min (sq_nonneg _) (sq_nonneg _)) _, ?_⟩⟩ <;>
  exact indicator_apply_le' (fun _ => min_le_right _ _) (fun _ => sq_nonneg _)

lemma cut_meas (k : ℝ) : Measurable (cutP k) ∧ Measurable (cutN k) :=
  ⟨((measurable_id.pow_const 2).min measurable_const).indicator measurableSet_Ioi,
    ((measurable_id.pow_const 2).min measurable_const).indicator measurableSet_Iio⟩

/-- **Pointwise lower bound for separate billing**, uniform in the rate `r ≥ ḡ`. -/
theorem sep_lower {M : ℕ} {b c r gbar : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hg : 0 < gbar) (hr : gbar ≤ r)
    {y x : Fin M → ℝ} (h : SepOpt b c r y x) :
    c / 2 * min (∑ m, cutP (gbar / c) (y m)) (∑ m, cutN (gbar / c) (y m)) ≤ firmLoss b c y x := by
  have hr0 : 0 ≤ r := hg.le.trans hr
  have hk : (gbar / c) ^ 2 ≤ (r / c) ^ 2 := by gcongr
  have key : min (∑ m, cutP (gbar / c) (y m)) (∑ m, cutN (gbar / c) (y m)) ≤ ∑ m, (x m - y m) ^ 2 := by
    rcases le_total 0 (b * ∑ k, (x k - y k)) with hl | hl
    · refine (min_le_left _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      refine indicator_apply_le' (fun hy => ?_) (fun _ => sq_nonneg _)
      exact (min_le_min_left _ hk).trans ((sep_pod hc hr0 h m).1 hl hy)
    · refine (min_le_right _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      refine indicator_apply_le' (fun hy => ?_) (fun _ => sq_nonneg _)
      exact (min_le_min_left _ hk).trans ((sep_pod hc hr0 h m).2 hl hy)
  unfold firmLoss
  have : 0 ≤ b / 2 * (∑ m, (x m - y m)) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ c / 2)]

/-- **Separate billing with friction on the net order only** costs at most `r²/(2b)` in every state. -/
theorem sep_upper {M : ℕ} {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) {y x : Fin M → ℝ} (h : SepOpt b 0 r y x) :
    firmLoss b 0 y x ≤ r ^ 2 / (2 * b) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [firmLoss]; positivity
  set l := b * ∑ k, (x k - y k) with hl
  have key : ∀ t : ℝ, 0 ≤ l * t + b / 2 * t ^ 2 + r * |t| := fun t => by
    have := sep_dev h ⟨0, hM⟩ t
    have h2 := abs_add_le (x ⟨0, hM⟩) t
    have h3 : r * (|x ⟨0, hM⟩ + t| - |x ⟨0, hM⟩|) ≤ r * |t| := mul_le_mul_of_nonneg_left (by linarith) hr
    simp only [zero_mul, add_zero] at this
    linarith
  have hlr : |l| ≤ r := by
    by_contra hn; push Not at hn
    set e := (|l| - r) / b
    have he : 0 < e := div_pos (by linarith) hb
    have hbe : b * e = |l| - r := by simp only [e]; field_simp
    rcases le_total 0 l with h0 | h0
    · have := key (-e); rw [abs_neg, abs_of_pos he] at this
      rw [abs_of_nonneg h0] at hbe hn; nlinarith
    · have := key e; rw [abs_of_pos he] at this
      rw [abs_of_nonpos h0] at hbe hn; nlinarith
  have e1 : firmLoss b 0 y x = l ^ 2 / (2 * b) := by unfold firmLoss; rw [hl]; field_simp; ring
  rw [e1]
  have : l ^ 2 ≤ r ^ 2 := by rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg _) hlr 2
  gcongr

/-! ## The separate optimum is a continuous function of the flows if `c > 0` -/

lemma sep_strong {M : ℕ} {b c r : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) {y x : Fin M → ℝ} (h : SepOpt b c r y x)
    (w : Fin M → ℝ) :
    firmLoss b c y x + r * ∑ m, |x m| + firmLoss b c x w ≤ firmLoss b c y w + r * ∑ m, |w m| := by
  -- compare with `x + t (w - x)` and let `t → 0`
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, firmLoss b c y x + r * ∑ m, |x m| + (1 - t) * firmLoss b c x w ≤
      firmLoss b c y w + r * ∑ m, |w m| := by
    rintro t ⟨t0, t1⟩
    have h1 := h (mem_univ fun m => x m + t * (w m - x m))
    simp only [mem_ofPred_eq] at h1
    have a1 : ∑ m, |x m + t * (w m - x m)| ≤ (1 - t) * ∑ m, |x m| + t * ∑ m, |w m| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [show x m + t * (w m - x m) = (1 - t) * x m + t * w m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos t0, abs_of_pos (by linarith : 0 < 1 - t)]
    set A := ∑ m, (x m - y m)
    set B := ∑ m, (w m - x m) with hB
    set A2 := ∑ m, (x m - y m) ^ 2
    set B2 := ∑ m, (w m - x m) ^ 2 with hB2
    set AB := ∑ m, (x m - y m) * (w m - x m)
    have e1 : ∑ m, (x m + t * (w m - x m) - y m) = A + t * B := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ m, (x m + t * (w m - x m) - y m) ^ 2 = A2 + 2 * t * AB + t ^ 2 * B2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ m, (w m - y m) = A + B := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e4 : ∑ m, (w m - y m) ^ 2 = A2 + 2 * AB + B2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold firmLoss at h1 ⊢
    rw [e1, e2] at h1
    rw [e3, e4]
    have a2 := mul_le_mul_of_nonneg_left a1 hr
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith
  have hlim : Tendsto (fun t : ℝ => firmLoss b c y x + r * ∑ m, |x m| + (1 - t) * firmLoss b c x w) (𝓝[>] 0)
      (𝓝 (firmLoss b c y x + r * ∑ m, |x m| + (1 - 0) * firmLoss b c x w)) := by
    refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    fun_prop
  rw [sub_zero, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht

lemma sep_lip {M : ℕ} {b c r : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hr : 0 ≤ r) {y y' x x' : Fin M → ℝ}
    (h : SepOpt b c r y x) (h' : SepOpt b c r y' x') :
    c * ∑ m, (x m - x' m) ^ 2 ≤ b * (∑ m, (y m - y' m)) ^ 2 + c * ∑ m, (y m - y' m) ^ 2 := by
  have h1 := sep_strong hb hc.le hr h x'
  have h2 := sep_strong hb hc.le hr h' x
  set D := fun m => x m - x' m
  set E := fun m => y m - y' m
  set SD := ∑ m, D m; set SE := ∑ m, E m
  set DD := ∑ m, D m ^ 2; set EE := ∑ m, E m ^ 2; set DE := ∑ m, D m * E m
  have q : firmLoss b c y x' + firmLoss b c y' x - firmLoss b c y x - firmLoss b c y' x' = b * (SD * SE) + c * DE := by
    unfold firmLoss
    have e1 : ∑ m, (x' m - y m) = ∑ m, (x m - y m) - SD := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [D]; ring
    have e2 : ∑ m, (x m - y' m) = ∑ m, (x m - y m) + SE := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [E]; ring
    have e3 : ∑ m, (x' m - y' m) = ∑ m, (x m - y m) - SD + SE := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [D, E]; ring
    have e4 : ∑ m, (x' m - y m) ^ 2 + ∑ m, (x m - y' m) ^ 2 - ∑ m, (x m - y m) ^ 2 - ∑ m, (x' m - y' m) ^ 2 = 2 * DE := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [D, E]; ring
    rw [e1, e2, e3]
    linear_combination c / 2 * e4
  have p1 : firmLoss b c x x' = b / 2 * SD ^ 2 + c / 2 * DD := by
    unfold firmLoss
    have e1 : ∑ m, (x' m - x m) = -SD := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [D]; ring
    have e2 : ∑ m, (x' m - x m) ^ 2 = DD := Finset.sum_congr rfl fun _ _ => by simp only [D]; ring
    rw [e1, e2]; ring
  have p2 : firmLoss b c x' x = b / 2 * SD ^ 2 + c / 2 * DD := rfl
  have hDE : 2 * DE ≤ DD + EE := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => by nlinarith [sq_nonneg (D m - E m)]
  have h3 : b * SD ^ 2 + c * DD ≤ b * (SD * SE) + c * DE := by linarith
  have h4 : b * (SD * SE) ≤ b * SD ^ 2 + b * SE ^ 2 / 4 := by nlinarith [mul_nonneg hb (sq_nonneg (SD - SE / 2))]
  have h5 := mul_le_mul_of_nonneg_left hDE hc.le
  have h6 : 0 ≤ b * SE ^ 2 := by positivity
  nlinarith

/-- For `c > 0` the optimum is unique and continuous in the flows. -/
theorem sep_unique_cont {M : ℕ} {b c r : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hr : 0 < r) :
    ∃ X : (Fin M → ℝ) → Fin M → ℝ, Continuous X ∧ ∀ y x, SepOpt b c r y x ↔ x = X y := by
  choose X hX using sep_exists (M := M) hb hc.le hr
  refine ⟨X, ?_, fun y x => ⟨fun h => ?_, fun h => h ▸ hX y⟩⟩
  · rw [continuous_pi_iff]; intro m
    rw [continuous_iff_continuousAt]; intro y0
    have hc1 : Continuous fun y : Fin M → ℝ => √((b * (∑ m, (y m - y0 m)) ^ 2 + c * ∑ m, (y m - y0 m) ^ 2) / c) := by fun_prop
    have h0 := hc1.tendsto y0
    simp only [sub_self, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div, Real.sqrt_zero] at h0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0)
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, le_div_iff₀ hc, mul_comm]
    refine le_trans ?_ (sep_lip hb hc hr.le (hX y) (hX y0))
    gcongr
    exact Finset.single_le_sum (f := fun m => (X y m - X y0 m) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  · have := sep_lip hb hc hr.le h (hX y)
    simp only [sub_self, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    have h0 : ∑ m, (x m - X y m) ^ 2 = 0 := le_antisymm (by
      by_contra hn; push Not at hn; nlinarith [mul_pos hc hn]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext m
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 m (Finset.mem_univ m)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! ## Netted billing -/

/-- Existence under netted billing. -/
theorem net_exists {M : ℕ} (hM : 0 < M) {b c τ : ℝ} (hc : 0 ≤ c) (hbc : 0 < b + c / M) (hτ : 0 ≤ τ)
    (y : Fin M → ℝ) : ∃ x, NetOpt b c τ y x := by
  obtain ⟨x, hx, he⟩ := (least_friction hM hc y (b := b) (resp (quadV (b + c / M) (∑ m, y m)) τ)).1
  refine ⟨x, fun w _ => ?_⟩
  have h1 := (least_friction hM hc y (b := b) (∑ m, w m)).2 ⟨w, rfl, rfl⟩
  have h2 := resp_isMax (quad_strict hbc (∑ m, y m)) (quad_max hbc _) hτ (mem_univ (∑ m, w m))
  have hx' : ∑ m, x m = resp (quadV (b + c / M) (∑ m, y m)) τ := hx
  simp only [mem_ofPred_eq, obj, quadV] at h1 h2 he
  show firmLoss b c y x + τ * |∑ m, x m| ≤ firmLoss b c y w + τ * |∑ m, w m|
  unfold firmLoss
  rw [he, hx']
  nlinarith

/-- The firm's loss under netted billing is `½ b_M min{f², (τ/b_M)²}`, `b_M = b + c/M`. -/
theorem net_loss {M : ℕ} (hM : 0 < M) {b c τ : ℝ} (hc : 0 ≤ c) (hbc : 0 < b + c / M) (hτ : 0 ≤ τ)
    {y x : Fin M → ℝ} (h : NetOpt b c τ y x) :
    firmLoss b c y x = (b + c / M) / 2 * min ((∑ m, y m) ^ 2) ((τ / (b + c / M)) ^ 2) := by
  obtain ⟨h1, h2⟩ := netted_unit hM hc hbc hτ y h
  unfold firmLoss
  rw [h2, h1, quad_resp hbc hτ]
  set f := ∑ m, y m
  set H := τ / (b + c / M)
  have hH : 0 ≤ H := by positivity
  have key : (Real.sign f * max (|f| - H) 0 - f) ^ 2 = min (f ^ 2) (H ^ 2) := by
    rcases le_total |f| H with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by rw [← sq_abs f]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by rw [← sq_abs f]; exact pow_le_pow_left₀ hH h 2)]
      rcases lt_trichotomy f 0 with h0 | h0 | h0
      · rw [Real.sign_of_neg h0, abs_of_neg h0]; ring
      · rw [h0, abs_zero] at h; have : H = 0 := le_antisymm h hH
        rw [h0, this]; simp
      · rw [Real.sign_of_pos h0, abs_of_pos h0]; ring
  rw [key]; ring

/-- Commingling when `qm ≥ 1` costs at least the separate bill, for every realization. -/
theorem commingling_deterred {M : ℕ} {τ q m : ℝ} (hτ : 0 ≤ τ) (hq : 1 ≤ q * m) (x : Fin M → ℝ) :
    τ * ∑ k, |x k| ≤ τ * |∑ k, x k| + q * m * (τ * ∑ k, |x k| - τ * |∑ k, x k|) := by
  have h := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs x Finset.univ) hτ
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {v gbar b c : ℝ}

/-- The flows of the first `M` pods in state `ω`. -/
def pod (Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : Fin M → ℝ := fun m => Y m ω

omit [MeasurableSpace Ω] in
lemma sum_pod (Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) (g : ℝ → ℝ) :
    ∑ m, g (pod Y M ω m) = ∑ m ∈ Finset.range M, g (Y m ω) :=
  Fin.sum_univ_eq_sum_range (fun m => g (Y m ω)) M

omit [MeasurableSpace Ω] in
lemma sum_pod_flow (Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ∑ m, pod Y M ω m = flow Y M ω :=
  sum_pod Y M ω id

omit [IsProbabilityMeasure P] in
lemma pod_meas (h : Pods P Y v) (M : ℕ) : Measurable (pod Y M) := measurable_pi_iff.2 fun m => h.meas m

/-! ## (i) The loss of Main thm:bang_bang_mechanism -/

/-- Social loss `½ α τ² + c_a q`. -/
noncomputable def loss (α ca τ q : ℝ) : ℝ := 1 / 2 * α * τ ^ 2 + ca * q

/-- Netted policies `(τ, 0)` that lock the class (which may depend on the rate). -/
def NetPol (P : Measure Ω) (V : Ω → ℝ → ℝ) (K : ℝ → Set ((Ω → ℝ) × ℝ)) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2 = 0 ∧ ∀ k ∈ K p.1, k.2 ≤ MFNettingAtom.rightDeriv
    (V77Jump.charge P (fun x => p.1 * |x|) (fun ω => resp (V ω) p.1) k.1)}

/-- Separate policies `(τ, q)`, `1/m ≤ q ≤ 1`, that lock the class; each strategy is billed alone. -/
def SepPol (P : Measure Ω) (K : ℝ → Set ((Ω → ℝ) × ℝ)) (m : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 1 / m ≤ p.2 ∧ p.2 ≤ 1 ∧ ∀ k ∈ K p.1, k.2 ≤ MFNettingAtom.rightDeriv
    (V77Jump.charge P (fun x => p.1 * |x|) (fun _ => 0) k.1)}

omit [IsProbabilityMeasure P] in
lemma alone_deriv {τ : ℝ} (hτ : 0 ≤ τ) {s : Ω → ℝ} (hs : Integrable s P) :
    MFNettingAtom.rightDeriv (V77Jump.charge P (fun x => τ * |x|) (fun _ => 0) s) = τ * ∫ ω, |s ω| ∂P := by
  rw [net_right hτ aemeasurable_const hs]; simp

lemma sep_iff {V : Ω → ℝ → ℝ} {K : ℝ → Set ((Ω → ℝ) × ℝ)} (hK : ∀ τ, 0 ≤ τ → Class P V gbar τ (K τ)) {m : ℝ}
    {p : ℝ × ℝ} : p ∈ SepPol P K m ↔ 0 ≤ p.1 ∧ gbar ≤ p.1 ∧ 1 / m ≤ p.2 ∧ p.2 ≤ 1 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨k, hk, hp, he⟩ := (hK _ h0).ceiling
    have := h3 k hk
    rw [alone_deriv h0 ((hK _ h0).int k hk), he] at this
    exact ⟨h0, le_of_mul_le_mul_right this hp, h1, h2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h2, h3, fun k hk => ?_⟩
    rw [alone_deriv h0 ((hK _ h0).int k hk)]
    exact ((hK _ h0).bounded k hk).trans (mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ => abs_nonneg _))

/-- **thm:gab_audit (i), corners and threshold.** `V`, `f` is any reacting unit, `τ_N` its least locking rate. -/
theorem audit_i {V : Ω → ℝ → ℝ} {f : Ω → ℝ} (H : Desk V f) (hg : 0 < gbar) {K : ℝ → Set ((Ω → ℝ) × ℝ)}
    (hK : ∀ τ, 0 ≤ τ → Class P V gbar τ (K τ)) {α ca m : ℝ} (hα : 0 < α) (hca : 0 ≤ ca) (hm : 1 ≤ m) :
    ((gbar, 1 / m) ∈ SepPol P K m ∧ IsLeast ((fun p => loss α ca p.1 p.2) '' SepPol P K m)
      (1 / 2 * α * gbar ^ 2 + ca / m)) ∧
    ((tauN (F P V) gbar, 0) ∈ NetPol P V K ∧ IsLeast ((fun p => loss α ca p.1 p.2) '' NetPol P V K)
      (1 / 2 * α * tauN (F P V) gbar ^ 2)) ∧
    (1 / 2 * α * gbar ^ 2 + ca / m < 1 / 2 * α * tauN (F P V) gbar ^ 2 ↔
      ca / m < 1 / 2 * α * (tauN (F P V) gbar ^ 2 - gbar ^ 2)) := by
  have hm0 : 0 < m := by linarith
  have hD := F_dist (μ := P) H
  have ht : 0 < tauN (F P V) gbar := hg.trans_le (hD.tauN_ge hg)
  have hn : ∀ p : ℝ × ℝ, p ∈ NetPol P V K ↔ 0 ≤ p.1 ∧ p.2 = 0 ∧ tauN (F P V) gbar ≤ p.1 := fun p => by
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, (hD.tauN_iff hg).1 ((lock_iff H h0 (hK _ h0)).1 h2)⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, (lock_iff H h0 (hK _ h0)).2 ((hD.tauN_iff hg).2 h2)⟩
  have m1 : (gbar, 1 / m) ∈ SepPol P K m := (sep_iff hK).2 ⟨hg.le, le_rfl, le_rfl, by rw [div_le_one hm0]; exact hm⟩
  have m2 : (tauN (F P V) gbar, (0 : ℝ)) ∈ NetPol P V K := (hn _).2 ⟨ht.le, rfl, le_rfl⟩
  refine ⟨⟨m1, ⟨_, m1, by simp only [loss]; ring⟩, ?_⟩, ⟨m2, ⟨_, m2, by simp only [loss]; ring⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, h2, _⟩ := (sep_iff hK).1 hp
    have a1 := mul_le_mul_of_nonneg_left h2 hca
    have a2 : 1 / 2 * α * gbar ^ 2 ≤ 1 / 2 * α * p.1 ^ 2 := by gcongr
    simp only [loss]; rw [mul_one_div] at a1; linarith
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, h2⟩ := (hn _).1 hp
    have a2 : 1 / 2 * α * tauN (F P V) gbar ^ 2 ≤ 1 / 2 * α * p.1 ^ 2 := by gcongr
    simp only [loss, h1]; linarith
  · constructor <;> intro h <;> linarith

/-- **thm:gab_audit (i) for flow that does not react**: the same corners and threshold with
`τ_N = ḡ/P(u₀ = 0)`; if `P(u₀ = 0) = 0` no netted policy locks. -/
theorem audit_i_fixed {u : Ω → ℝ} (hu : Measurable u) (hg : 0 < gbar) {K : Set ((Ω → ℝ) × ℝ)}
    (hK : FixedClass P u gbar K) {α ca m : ℝ} (hα : 0 < α) (hca : 0 ≤ ca) (hm : 1 ≤ m) :
    ((gbar, 1 / m) ∈ SepPol P (fun _ => K) m ∧ IsLeast ((fun p => loss α ca p.1 p.2) '' SepPol P (fun _ => K) m)
      (1 / 2 * α * gbar ^ 2 + ca / m)) ∧
    (0 < P.real {ω | u ω = 0} → IsLeast ((fun τ => loss α ca τ 0) '' lockRates P u K)
      (1 / 2 * α * (gbar / P.real {ω | u ω = 0}) ^ 2)) ∧
    (P.real {ω | u ω = 0} = 0 → lockRates P u K = ∅) := by
  have hm0 : 0 < m := by linarith
  have hi : ∀ p : ℝ × ℝ, p ∈ SepPol P (fun _ => K) m ↔ 0 ≤ p.1 ∧ gbar ≤ p.1 ∧ 1 / m ≤ p.2 ∧ p.2 ≤ 1 := fun p => by
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      obtain ⟨k, hk, hp, he⟩ := hK.ceiling
      have := h3 k hk
      rw [alone_deriv h0 (hK.int k hk), he] at this
      exact ⟨h0, le_of_mul_le_mul_right this hp, h1, h2⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h0, h2, h3, fun k hk => ?_⟩
      rw [alone_deriv h0 (hK.int k hk)]
      exact (hK.bounded k hk).trans (mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ => abs_nonneg _))
  have m1 : (gbar, 1 / m) ∈ SepPol P (fun _ => K) m := (hi _).2 ⟨hg.le, le_rfl, le_rfl, by rw [div_le_one hm0]; exact hm⟩
  obtain ⟨l1, l2⟩ := fixed_least hu hg hK
  refine ⟨⟨m1, ⟨_, m1, by simp only [loss]; ring⟩, ?_⟩, fun hp => ⟨⟨_, (l1 hp).1, by simp only [loss]; ring⟩, ?_⟩, l2⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, h2, _⟩ := (hi p).1 hp
    have a1 := mul_le_mul_of_nonneg_left h2 hca
    have a2 : 1 / 2 * α * gbar ^ 2 ≤ 1 / 2 * α * p.1 ^ 2 := by gcongr
    simp only [loss]; rw [mul_one_div] at a1; linarith
  · rintro _ ⟨τ, hτ, rfl⟩
    have h1 := (l1 hp).2 hτ
    have a2 : 1 / 2 * α * (gbar / P.real {ω | u ω = 0}) ^ 2 ≤ 1 / 2 * α * τ ^ 2 := by gcongr
    simp only [loss]; linarith

/-- `Δ_M = ½ α (τ² - ḡ²)`. -/
noncomputable def Del (α gbar τ : ℝ) : ℝ := 1 / 2 * α * (τ ^ 2 - gbar ^ 2)

lemma inv_sqrt_zero : Tendsto (fun M : ℕ => 1 / √(M : ℝ)) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1

/-- **Table, first row.** Flow that does not react: `Δ_M = α π ḡ² vM/(dδ)² (1 + O(M^{-1/2}))` along the `M`
for which `0` is attainable; `v = δ² s2`. -/
theorem row_fixed {X : ℕ → Ω → ℤ} {d : ℕ} {a : ℤ} {s2 δ α : ℝ} (h : Lattice P X d a s2) (hδ : 0 < δ)
    (hg : 0 < gbar) (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, 0 < P.real {ω | lflow δ X M ω = 0} →
      |Del α gbar (gbar / P.real {ω | lflow δ X M ω = 0}) / (α * π * gbar ^ 2 * (δ ^ 2 * s2) * M / (d * δ) ^ 2) - 1| ≤
        C / √M := by
  obtain ⟨C, hC, hr⟩ := fixed_rate_sq h hδ hg
  have hs := h.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.span.1
  set A := 2 * π * (δ ^ 2 * s2) / (d * δ) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C + 1 / A, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop 1] with M hM hM1 hpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have h1 := hM hpos
  set T := (gbar / P.real {ω | lflow δ X M ω = 0}) ^ 2
  have e1 : gbar ^ 2 * (2 * π * (δ ^ 2 * s2) * M) / (d * δ) ^ 2 = gbar ^ 2 * (A * M) := by rw [hA]; ring
  have e2 : α * π * gbar ^ 2 * (δ ^ 2 * s2) * M / (d * δ) ^ 2 = 1 / 2 * α * (gbar ^ 2 * (A * M)) := by rw [hA]; ring
  rw [e1] at h1
  have e3 : Del α gbar (gbar / P.real {ω | lflow δ X M ω = 0}) / (1 / 2 * α * (gbar ^ 2 * (A * M))) - 1 =
      (T / (gbar ^ 2 * (A * M)) - 1) - 1 / (A * M) := by
    unfold Del; show 1 / 2 * α * (T - gbar ^ 2) / _ - 1 = _; field_simp; ring
  rw [e2, e3]
  refine (abs_sub _ _).trans ?_
  have hsM : 1 ≤ √(M : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hM1)
  have h2 : |1 / (A * M)| ≤ 1 / A / √M := by
    rw [abs_of_pos (by positivity), div_div]
    have : √(M : ℝ) ≤ M := by nlinarith [Real.mul_self_sqrt hM0.le]
    gcongr
  rw [add_div]; exact add_le_add h1 h2

/-- Friction on the net order: `b_M = b + c/M` (and `b + c` at `M = 0`, never used). -/
noncomputable def bM (b c : ℝ) (M : ℕ) : ℝ := if M = 0 then b + c else b + c / M

lemma bM_eq {M : ℕ} (hM : 1 ≤ M) : bM b c M = b + c / M := by unfold bM; rw [ite_eq_right (by omega)]

lemma bM_pos (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b + c) (M : ℕ) : 0 < bM b c M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa [bM] using hbc
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [bM_eq hM]
    rcases hb.eq_or_lt with h | h
    · have : 0 < c := by linarith
      rw [← h, zero_add]; positivity
    · positivity

lemma bM_tendsto (b c : ℝ) : Tendsto (bM b c) atTop (𝓝 b) := by
  have h1 : Tendsto (fun M : ℕ => b + c / (M : ℝ)) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM using (bM_eq hM).symm

/-- `τ_M` for the desk with frictions `b` (net order) and `c` (each pod). -/
noncomputable def tauBC (P : Measure Ω) (Y : ℕ → Ω → ℝ) (gbar b c : ℝ) (M : ℕ) : ℝ := tauM P Y gbar (bM b c M) M

lemma sqrt_vM (hv : 0 < v) : Tendsto (fun M : ℕ => √(v * M)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hv)

lemma sqrt_vM_littleo (hv : 0 < v) : (fun M : ℕ => √(v * M)) =o[atTop] fun M : ℕ => (M : ℝ) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop 1] with M hM h0
    have : (0 : ℝ) < M := by exact_mod_cast hM
    exact absurd h0 this.ne')]
  have := inv_sqrt_zero.const_mul √v
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.sqrt_mul hv.le]
  nth_rewrite 3 [← Real.mul_self_sqrt hM0.le]
  field_simp

/-- `τ_M² = ḡ b √(πvM/2) (1 + o(1))` when `b > 0`, `c ≥ 0`. -/
theorem tauBC_sq (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ => tauBC P Y gbar b c M ^ 2 / (gbar * b * √(π * v * M / 2))) atTop (𝓝 1) := by
  have hv := h.pos
  have hbp := bM_pos hb.le hc (by linarith)
  have hbt := bM_tendsto b c
  have h1 := rate_general h hg hbp (hbt.pos_mul_atTop hb (sqrt_vM hv)) (by
    have : (bM b c) =O[atTop] fun _ : ℕ => (1 : ℝ) := hbt.isBigO_one ℝ
    simpa using this.mul_isLittleO (sqrt_vM_littleo hv))
  have h2 := h1.mul (hbt.div_const b)
  rw [div_self hb.ne', one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have := hbp M
  rw [show π * v * M / 2 = π / 2 * (v * M) by ring, Real.sqrt_mul (by positivity : 0 ≤ π / 2) (v * M)]
  unfold tauBC; field_simp

/-- **Table, second row.** `Δ_M = ½ α ḡ b √(πvM/2) (1 + o(1))`. -/
theorem row_net {α : ℝ} (h : Pods P Y v) (hg : 0 < gbar) (hα : 0 < α) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun M : ℕ => Del α gbar (tauBC P Y gbar b c M) / (1 / 2 * α * gbar * b * √(π * v * M / 2)))
      atTop (𝓝 1) := by
  have hv := h.pos
  have h2 : Tendsto (fun M : ℕ => gbar ^ 2 / (gbar * b * √(π * v * M / 2))) atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ _
    refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_sqrt_atTop.comp ?_)
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < π * v)).atTop_div_const (by norm_num)
  have := (tauBC_sq h hg hb hc).sub h2
  rw [sub_zero] at this
  refine this.congr fun M => ?_
  rw [← sub_div]; unfold Del
  rw [show 1 / 2 * α * gbar * b * √(π * v * M / 2) = 1 / 2 * α * (gbar * b * √(π * v * M / 2)) by ring,
    mul_div_mul_left _ _ (by positivity)]

/-- **Table, third row.** `b = 0`, `c > 0`: `0 ≤ Δ_M ≤ α c² v/M (1 + o(1))`, so `Δ_M → 0`. -/
theorem row_own {α : ℝ} (h : Pods P Y v) (hg : 0 < gbar) (hα : 0 < α) (hc : 0 < c) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ M : ℕ in atTop, 0 ≤ Del α gbar (tauBC P Y gbar 0 c M) ∧
      Del α gbar (tauBC P Y gbar 0 c M) ≤ α * c ^ 2 * v / M * (1 + e M)) ∧
    Tendsto (fun M : ℕ => Del α gbar (tauBC P Y gbar 0 c M)) atTop (𝓝 0) := by
  have hv := h.pos
  set u : ℕ → ℝ := fun M => c ^ 2 * v / (M * gbar ^ 2) with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ _
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have he : Tendsto (fun M => (1 - u M / 2) / (1 - u M) ^ 2 - 1) atTop (𝓝 0) := by
    have := (((hu0.div_const 2).const_sub 1).div ((hu0.const_sub 1).pow 2) (by norm_num)).sub_const 1
    simpa using this
  have key : ∀ᶠ M : ℕ in atTop, 0 ≤ Del α gbar (tauBC P Y gbar 0 c M) ∧
      Del α gbar (tauBC P Y gbar 0 c M) ≤ α * c ^ 2 * v / M * (1 + ((1 - u M / 2) / (1 - u M) ^ 2 - 1)) := by
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_gt_atTop (c ^ 2 * v / gbar ^ 2)] with M hM hbig
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    obtain ⟨h1, h2⟩ := rate_own h hg hc hbig
    have e : tauBC P Y gbar 0 c M = tauM P Y gbar (c / M) M := by unfold tauBC; rw [bM_eq hM, zero_add]
    rw [← e] at h1 h2
    have hu1 : 0 < 1 - u M := by
      rw [sub_pos, hu]; show c ^ 2 * v / (M * gbar ^ 2) < 1
      rw [div_lt_one (by positivity)]; rwa [div_lt_iff₀ (by positivity)] at hbig
    have h3 : tauBC P Y gbar 0 c M ^ 2 ≤ (gbar * (1 - u M)⁻¹) ^ 2 := pow_le_pow_left₀ (hg.le.trans h1) h2 2
    have h4 : gbar ^ 2 ≤ tauBC P Y gbar 0 c M ^ 2 := pow_le_pow_left₀ hg.le h1 2
    constructor
    · unfold Del; exact mul_nonneg (by positivity) (by linarith)
    · have e2 : α * c ^ 2 * v / M = α * gbar ^ 2 * u M := by simp only [hu]; field_simp
      have e3 : 1 / 2 * α * ((gbar * (1 - u M)⁻¹) ^ 2 - gbar ^ 2) =
          α * gbar ^ 2 * u M * (1 + ((1 - u M / 2) / (1 - u M) ^ 2 - 1)) := by field_simp; ring
      rw [e2, ← e3]; unfold Del; gcongr
  refine ⟨⟨_, he, key⟩, ?_⟩
  have hz : Tendsto (fun M : ℕ => α * c ^ 2 * v / M * (1 + ((1 - u M / 2) / (1 - u M) ^ 2 - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => α * c ^ 2 * v / (M : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.mul (he.const_add 1)
  exact squeeze_zero' (key.mono fun _ h => h.1) (key.mono fun _ h => h.2) hz

/-! ## (ii) The firm's own distortion: separate billing -/

/-- `ℓ' = (c/2) min_± E[min{Y₁², (ḡ/c)²} 1{±Y₁ > 0}]`. -/
noncomputable def ell' (P : Measure Ω) (Y : ℕ → Ω → ℝ) (gbar c : ℝ) : ℝ :=
  c / 2 * min (∫ ω, cutP (gbar / c) (Y 0 ω) ∂P) (∫ ω, cutN (gbar / c) (Y 0 ω) ∂P)

lemma cut_int (h : Pods P Y v) (k : ℝ) (m : ℕ) : Integrable (fun ω => cutP k (Y m ω)) P ∧ Integrable (fun ω => cutN k (Y m ω)) P := by
  constructor
  · refine Integrable.of_bound (C := k ^ 2) ((cut_meas k).1.comp (h.meas m)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (cut_bd _ _).1.1]; exact (cut_bd _ _).1.2
  · refine Integrable.of_bound (C := k ^ 2) ((cut_meas k).2.comp (h.meas m)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (cut_bd _ _).2.1]; exact (cut_bd _ _).2.2

/-- `ℓ' > 0`. -/
theorem ell_pos (h : Pods P Y v) (hg : 0 < gbar) (hc : 0 < c) : 0 < ell' P Y gbar c := by
  have hk : 0 < gbar / c := by positivity
  have hY : Integrable (Y 0) P := (moments (h.meas 0) h.third).1
  -- a mean-zero variable of one sign vanishes
  have key : ∀ Z : Ω → ℝ, Integrable Z P → ∫ ω, Z ω ∂P = 0 → (∀ᵐ ω ∂P, 0 ≤ Z ω) → (∀ ω, Z ω ^ 2 = Y 0 ω ^ 2) → False := by
    intro Z hZ h0 hn hs
    have := (integral_eq_zero_iff_of_nonneg_ae hn hZ).1 h0
    have h1 : ∫ ω, Y 0 ω ^ 2 ∂P = 0 := integral_eq_zero_of_ae (by
      filter_upwards [this] with ω hω; rw [← hs, hω]; simp)
    rw [h.var] at h1; exact h.pos.ne' h1
  unfold ell'
  refine mul_pos (by positivity) (lt_min ?_ ?_)
  · refine lt_of_le_of_ne (integral_nonneg fun _ => (cut_bd _ _).1.1) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => (cut_bd _ _).1.1) (cut_int h _ 0).1).1 h0.symm
    refine key (fun ω => -Y 0 ω) hY.neg (by rw [integral_neg, h.mean, neg_zero]) ?_ (fun ω => by ring)
    filter_upwards [h1] with ω hω
    by_contra hn
    have hp : 0 < Y 0 ω := by linarith
    have : cutP (gbar / c) (Y 0 ω) = 0 := hω
    rw [cutP, indicator_of_mem (show Y 0 ω ∈ Ioi (0 : ℝ) from hp)] at this
    exact absurd this (lt_min (pow_pos hp 2) (by positivity)).ne'
  · refine lt_of_le_of_ne (integral_nonneg fun _ => (cut_bd _ _).2.1) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => (cut_bd _ _).2.1) (cut_int h _ 0).2).1 h0.symm
    refine key (Y 0) hY h.mean ?_ (fun ω => rfl)
    filter_upwards [h1] with ω hω
    by_contra hn
    have hp : Y 0 ω < 0 := not_le.1 hn
    have : cutN (gbar / c) (Y 0 ω) = 0 := hω
    rw [cutN, indicator_of_mem (show Y 0 ω ∈ Iio (0 : ℝ) from hp)] at this
    have h2 : 0 < Y 0 ω ^ 2 := by nlinarith
    exact absurd this (lt_min h2 (by positivity)).ne'

lemma sep_integrable (h : Pods P Y v) {M : ℕ} (hb : 0 ≤ b) (hc : 0 < c) {r : ℝ} (hr : 0 < r) {x : Ω → Fin M → ℝ}
    (hx : ∀ ω, SepOpt b c r (pod Y M ω) (x ω)) : Integrable (fun ω => firmLoss b c (pod Y M ω) (x ω)) P := by
  obtain ⟨X, hX, hu⟩ := sep_unique_cont (M := M) hb hc hr
  have e : x = fun ω => X (pod Y M ω) := funext fun ω => (hu _ _).1 (hx ω)
  have hm : Measurable fun ω => firmLoss b c (pod Y M ω) (x ω) := by
    rw [e]
    exact ((firmLoss_cont b c).comp (continuous_id.prodMk hX)).measurable.comp (pod_meas h M)
  have hY : ∀ m, Integrable (Y m) P := fun m =>
    (h.ident m).integrable_iff.2 (moments (h.meas 0) h.third).1
  have hd : Integrable (fun ω => r * ∑ m : Fin M, |Y m ω|) P :=
    (integrable_finsetSum (Finset.univ : Finset (Fin M)) (f := fun m ω => |Y m ω|) fun m _ => (hY m).abs).const_mul r
  refine hd.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (firmLoss_nonneg hb hc.le _ _)]
  have h1 := hx ω (mem_univ (pod Y M ω))
  simp only [mem_ofPred_eq] at h1
  have h2 : firmLoss b c (pod Y M ω) (pod Y M ω) = 0 := by simp [firmLoss]
  rw [h2, zero_add] at h1
  have h3 : 0 ≤ r * ∑ m, |x ω m| := by positivity
  exact (by linarith : firmLoss b c (pod Y M ω) (x ω) ≤ r * ∑ m, |pod Y M ω m|)

/-- **thm:gab_audit (ii), separate billing, `c > 0`.** At any rate `r ≥ ḡ` (it may depend on `M`) the
firm's expected loss is at least `ℓ' M (1 + e_M)`, `e_M → 0`, uniformly in `r`. -/
theorem sep_cost (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ M : ℕ, 1 ≤ M → ∀ r, gbar ≤ r → ∀ x : Ω → Fin M → ℝ,
      (∀ ω, SepOpt b c r (pod Y M ω) (x ω)) →
      ell' P Y gbar c * M * (1 + e M) ≤ ∫ ω, firmLoss b c (pod Y M ω) (x ω) ∂P := by
  set k := gbar / c
  set A : ℕ → Ω → ℝ := fun M ω => (∑ m ∈ Finset.range M, cutP k (Y m ω)) / M
  set B : ℕ → Ω → ℝ := fun M ω => (∑ m ∈ Finset.range M, cutN k (Y m ω)) / M
  have hAm : ∀ M, Measurable (A M) := fun M =>
    (Finset.measurable_sum _ fun m _ => (cut_meas k).1.comp (h.meas m)).div_const _
  have hBm : ∀ M, Measurable (B M) := fun M =>
    (Finset.measurable_sum _ fun m _ => (cut_meas k).2.comp (h.meas m)).div_const _
  have sA : ∀ᵐ ω ∂P, Tendsto (fun M => A M ω) atTop (𝓝 (∫ ω, cutP k (Y 0 ω) ∂P)) :=
    strong_law_ae_real (fun m ω => cutP k (Y m ω)) (cut_int h k 0).1
      (fun i j hij => (h.indep.indepFun hij).comp (cut_meas k).1 (cut_meas k).1) fun i => (h.ident i).comp (cut_meas k).1
  have sB : ∀ᵐ ω ∂P, Tendsto (fun M => B M ω) atTop (𝓝 (∫ ω, cutN k (Y 0 ω) ∂P)) :=
    strong_law_ae_real (fun m ω => cutN k (Y m ω)) (cut_int h k 0).2
      (fun i j hij => (h.indep.indepFun hij).comp (cut_meas k).2 (cut_meas k).2) fun i => (h.ident i).comp (cut_meas k).2
  have bd : ∀ (g : ℝ → ℝ), (∀ y, 0 ≤ g y ∧ g y ≤ k ^ 2) → ∀ (M : ℕ) ω,
      0 ≤ (∑ m ∈ Finset.range M, g (Y m ω)) / M ∧ (∑ m ∈ Finset.range M, g (Y m ω)) / M ≤ k ^ 2 := by
    intro g hg M ω
    have h0 : 0 ≤ ∑ m ∈ Finset.range M, g (Y m ω) := Finset.sum_nonneg fun _ _ => (hg _).1
    refine ⟨by positivity, div_le_of_le_mul₀ (Nat.cast_nonneg M) (sq_nonneg k) ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ _ fun m _ => (hg _).2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  have hmin : ∀ M ω, |min (A M ω) (B M ω)| ≤ k ^ 2 := fun M ω => by
    have a1 := bd _ (fun y => (cut_bd k y).1) M ω
    have a2 := bd _ (fun y => (cut_bd k y).2) M ω
    rw [abs_of_nonneg (le_min a1.1 a2.1)]; exact (min_le_left _ _).trans a1.2
  have hlim : Tendsto (fun M => c / 2 * ∫ ω, min (A M ω) (B M ω) ∂P) atTop (𝓝 (ell' P Y gbar c)) := by
    refine Tendsto.const_mul _ ?_
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun M ω => min (A M ω) (B M ω))
      (f := fun _ => min (∫ ω, cutP k (Y 0 ω) ∂P) (∫ ω, cutN k (Y 0 ω) ∂P)) (fun _ => k ^ 2)
      (fun M => ((hAm M).min (hBm M)).aestronglyMeasurable) (integrable_const _)
      (fun M => Eventually.of_forall fun ω => hmin M ω)
      (by filter_upwards [sA, sB] with ω h1 h2 using h1.min h2)
    simpa using this
  have hl := ell_pos (P := P) h hg hc
  refine ⟨fun M => (c / 2 * ∫ ω, min (A M ω) (B M ω) ∂P) / ell' P Y gbar c - 1, ?_, fun M hM r hr x hx => ?_⟩
  · have := (hlim.div_const (ell' P Y gbar c)).sub_const 1
    rwa [div_self hl.ne', sub_self] at this
  · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have e1 : ell' P Y gbar c * M * (1 + ((c / 2 * ∫ ω, min (A M ω) (B M ω) ∂P) / ell' P Y gbar c - 1)) =
        ∫ ω, M * (c / 2 * min (A M ω) (B M ω)) ∂P := by
      rw [integral_const_mul, integral_const_mul]; field_simp; ring
    rw [e1]
    have hmi : Integrable (fun ω => min (A M ω) (B M ω)) P :=
      Integrable.of_bound (C := k ^ 2) ((hAm M).min (hBm M)).aestronglyMeasurable (Eventually.of_forall fun ω => hmin M ω)
    refine integral_mono ((hmi.const_mul _).const_mul _) (sep_integrable h hb hc (hg.trans_le hr) hx) fun ω => ?_
    have h1 := sep_lower hb hc hg hr (hx ω)
    rw [sum_pod Y M ω (cutP (gbar / c)), sum_pod Y M ω (cutN (gbar / c))] at h1
    refine le_trans (le_of_eq ?_) h1
    show (M : ℝ) * (c / 2 * min (A M ω) (B M ω)) = _
    simp only [A, B]
    rw [min_div_div_right hM0.le]; field_simp; rfl

/-! ## The second moment of `f_M` below a growing level -/

/-- `z ↦ min{z², K}` as a bounded continuous function. -/
noncomputable def capSq (K : ℝ) (hK : 0 ≤ K) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min (z ^ 2) K) (by fun_prop) K fun z => by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg z) hK)]; exact min_le_right _ _

/-- By the central limit theorem `f_M²/M` loses no mass at infinity: if `H_M²/M → ∞` then
`E min{f_M², H_M²}/M → v`. -/
theorem cap_limit (h : Pods P Y v) {H : ℕ → ℝ} (hH : Tendsto (fun M : ℕ => H M ^ 2 / M) atTop atTop) :
    Tendsto (fun M : ℕ => (∫ ω, min (flow Y M ω ^ 2) (H M ^ 2) ∂P) / M) atTop (𝓝 v) := by
  have hv := h.pos
  have hL0 : MemLp (Y 0) 2 P := (memLp_two_iff_integrable_sq (h.meas 0).aestronglyMeasurable).2
    (moments (h.meas 0) h.third).2
  have hvar : Var[Y 0; P] = v := by rw [variance_eq_sub hL0, h.mean]; simp [h.var]
  set w := v.toNNReal
  have hw : (w : ℝ) = v := Real.coe_toNNReal _ hv.le
  set ν := gaussianReal 0 w
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Y 0; P].toNNReal) ν := by rw [hvar]; exact HasLaw.id
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw hL0 h.indep h.ident
  have clt2 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ clt.forall_aemeasurable clt.aemeasurable_limit).1 clt
  have hsq : Integrable (fun z : ℝ => z ^ 2) ν := (memLp_id_gaussianReal 2).integrable_sq
  have hint : ∫ z, z ^ 2 ∂ν = v := by
    have h1 := variance_eq_sub (μ := ν) (X := id) (memLp_id_gaussianReal 2)
    rw [variance_id_gaussianReal] at h1
    have h2 : ∫ z, id z ∂ν = 0 := integral_id_gaussianReal
    rw [h2, hw] at h1
    simpa using h1.symm
  have hcap : Tendsto (fun K : ℕ => ∫ z, min (z ^ 2) (K : ℝ) ∂ν) atTop (𝓝 v) := by
    rw [← hint]
    refine tendsto_integral_of_dominated_convergence (fun z => z ^ 2) (fun K => by fun_prop) hsq
      (fun K => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg z) (Nat.cast_nonneg K))]; exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (z ^ 2)] with K hK
      exact (min_eq_left hK).symm
  have hmi : ∀ M : ℕ, Integrable (fun ω => min (flow Y M ω ^ 2) (H M ^ 2)) P := fun M => by
    refine (pods_moment h M).1.mono' (((h.flow_meas M).pow_const 2).min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_left _ _
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨K, hK⟩ := (hcap.eventually (lt_mem_nhds ha)).exists
    have h1 := clt2 (capSq K (Nat.cast_nonneg K))
    filter_upwards [h1.eventually (lt_mem_nhds hK), hH.eventually_ge_atTop (K : ℝ), eventually_ge_atTop 1] with M h2 h3 hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine h2.trans_le ?_
    rw [← integral_div]
    refine integral_mono ((capSq K (Nat.cast_nonneg K)).integrable _ |>.comp_aemeasurable (clt.forall_aemeasurable M)) ((hmi M).div_const _) fun ω => ?_
    show min (((√(M : ℝ))⁻¹ * (∑ k ∈ Finset.range M, Y k ω - M * ∫ ω, Y 0 ω ∂P)) ^ 2) (K : ℝ) ≤ min (flow Y M ω ^ 2) (H M ^ 2) / M
    rw [h.mean, mul_zero, sub_zero, mul_pow, inv_pow, Real.sq_sqrt hM0.le, ← min_div_div_right hM0.le]
    refine min_le_min (le_of_eq ?_) h3
    unfold flow; ring
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine lt_of_le_of_lt ?_ ha
    rw [div_le_iff₀ hM0, ← (pods_moment h M).2]
    exact integral_mono (hmi M) (pods_moment h M).1 fun ω => min_le_left _ _

/-! ## (ii) Netted billing -/

/-- Expected loss under netted billing, for any optimal selection. -/
lemma net_expected (h : Pods P Y v) {M : ℕ} (hM : 1 ≤ M) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b + c) {τ : ℝ}
    (hτ : 0 ≤ τ) {x : Ω → Fin M → ℝ} (hx : ∀ ω, NetOpt b c τ (pod Y M ω) (x ω)) :
    ∫ ω, firmLoss b c (pod Y M ω) (x ω) ∂P =
      bM b c M / 2 * ∫ ω, min (flow Y M ω ^ 2) ((τ / bM b c M) ^ 2) ∂P := by
  have hp := bM_pos hb hc hbc M
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  rw [bM_eq hM] at hp ⊢
  have := net_loss hM hc hp hτ (hx ω)
  rw [sum_pod_flow] at this; exact this

lemma cap_le (h : Pods P Y v) (M : ℕ) (H : ℝ) :
    Integrable (fun ω => min (flow Y M ω ^ 2) (H ^ 2)) P ∧ ∫ ω, min (flow Y M ω ^ 2) (H ^ 2) ∂P ≤ H ^ 2 ∧
      0 ≤ ∫ ω, min (flow Y M ω ^ 2) (H ^ 2) ∂P := by
  have hmi : Integrable (fun ω => min (flow Y M ω ^ 2) (H ^ 2)) P := by
    refine (pods_moment h M).1.mono' (((h.flow_meas M).pow_const 2).min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_left _ _
  refine ⟨hmi, ?_, integral_nonneg fun ω => le_min (sq_nonneg _) (sq_nonneg _)⟩
  have := integral_mono hmi (integrable_const (H ^ 2)) fun ω => min_le_right _ _
  simpa using this

/-- An optimal selection under netted billing at `τ_M` for every `M ≥ 1`. -/
def NetSel (P : Measure Ω) (Y : ℕ → Ω → ℝ) (gbar b c : ℝ) (x : (M : ℕ) → Ω → Fin M → ℝ) : Prop :=
  ∀ M, 1 ≤ M → ∀ ω, NetOpt b c (tauBC P Y gbar b c M) (pod Y M ω) (x M ω)

lemma tauBC_ge (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b + c) (M : ℕ) :
    gbar ≤ tauBC P Y gbar b c M := (FQ_dist (h.flow_meas M) (bM_pos hb hc hbc M)).tauN_ge hg

/-- **thm:gab_audit (ii), netted billing, `b > 0`.** The loss at `τ_M` is `O(√M)`. -/
theorem net_cost_order (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 < b) (hc : 0 ≤ c)
    {x : (M : ℕ) → Ω → Fin M → ℝ} (hx : NetSel P Y gbar b c x) :
    (fun M : ℕ => ∫ ω, firmLoss b c (pod Y M ω) (x M ω) ∂P) =O[atTop] fun M : ℕ => √(M : ℝ) := by
  have hv := h.pos
  have hbc : 0 < b + c := by linarith
  have h1 := (tauBC_sq h hg hb hc).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine IsBigO.of_bound (gbar * √(π * v / 2)) ?_
  filter_upwards [h1, eventually_ge_atTop 1] with M h2 hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hτ := hg.le.trans (tauBC_ge h hg hb.le hc hbc M)
  have hp := bM_pos hb.le hc hbc M
  rw [net_expected h hM hb.le hc hbc hτ (hx M hM)]
  obtain ⟨_, c1, c2⟩ := cap_le h M (tauBC P Y gbar b c M / bM b c M)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hbb : b ≤ bM b c M := by rw [bM_eq hM, le_add_iff_nonneg_right]; positivity
  have e : √(π * v * M / 2) = √(π * v / 2) * √(M : ℝ) := by
    rw [show π * v * M / 2 = π * v / 2 * M by ring, Real.sqrt_mul (by positivity)]
  rw [div_lt_iff₀ (by positivity), e] at h2
  calc _ ≤ bM b c M / 2 * (tauBC P Y gbar b c M / bM b c M) ^ 2 := by gcongr
    _ = tauBC P Y gbar b c M ^ 2 / (2 * bM b c M) := by field_simp
    _ ≤ tauBC P Y gbar b c M ^ 2 / (2 * b) := by gcongr
    _ ≤ (2 * (gbar * b * (√(π * v / 2) * √(M : ℝ)))) / (2 * b) := by gcongr
    _ = _ := by field_simp

/-- **thm:gab_audit (ii), netted billing, `b = 0 < c`.** The loss at `τ_M` tends to `½ c v`. -/
theorem net_cost_own (h : Pods P Y v) (hg : 0 < gbar) (hc : 0 < c)
    {x : (M : ℕ) → Ω → Fin M → ℝ} (hx : NetSel P Y gbar 0 c x) :
    Tendsto (fun M : ℕ => ∫ ω, firmLoss 0 c (pod Y M ω) (x M ω) ∂P) atTop (𝓝 (1 / 2 * c * v)) := by
  have hbc : 0 < 0 + c := by linarith
  have hge := tauBC_ge h hg le_rfl hc.le hbc
  have hH : Tendsto (fun M : ℕ => (tauBC P Y gbar 0 c M / bM 0 c M) ^ 2 / M) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < gbar ^ 2 / c ^ 2))
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [bM_eq hM, zero_add]
    have : gbar ^ 2 ≤ tauBC P Y gbar 0 c M ^ 2 := pow_le_pow_left₀ hg.le (hge M) 2
    calc gbar ^ 2 / c ^ 2 * M ≤ tauBC P Y gbar 0 c M ^ 2 / c ^ 2 * M := by gcongr
      _ = _ := by field_simp
  have := (cap_limit h hH).const_mul (c / 2)
  rw [show c / 2 * v = 1 / 2 * c * v by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [net_expected h hM le_rfl hc.le hbc (hg.le.trans (hge M)) (hx M hM), bM_eq hM]
  ring

/-- **thm:gab_audit (ii), netted billing, `c = 0 < b`.** The loss at `τ_M` is
`½ ḡ √(πvM/2) (1 + O(M^{-1/4}))`. -/
theorem net_cost_exact (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 < b)
    {x : (M : ℕ) → Ω → Fin M → ℝ} (hx : NetSel P Y gbar b 0 x) :
    (fun M : ℕ => (∫ ω, firmLoss b 0 (pod Y M ω) (x M ω) ∂P) / (1 / 2 * gbar * √(π * v * M / 2)) - 1) =O[atTop]
      fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ) := by
  have hv := h.pos
  have hbc : 0 < b + 0 := by linarith
  have hbM : ∀ M, bM b 0 M = b := fun M => by unfold bM; split_ifs <;> simp
  have et : ∀ M, tauBC P Y gbar b 0 M = tauM P Y gbar b M := fun M => by unfold tauBC; rw [hbM]
  obtain ⟨r1, -, r3⟩ := rate_sqrt h hg hb
  -- the loss relative to `τ²/(2b)` is between `1 - p` and `1`
  have hp : ∀ M : ℕ, P.real {ω | resp (quadV b (flow Y M ω)) (tauM P Y gbar b M) = 0} =
      P.real {ω | |flow Y M ω| ≤ tauM P Y gbar b M / b} := fun M => by
    have h0 := hg.le.trans ((FQ_dist (P := P) (h.flow_meas M) hb).tauN_ge hg)
    have := atom_eq (μ := P) (quad_desk hb (h.flow_meas M)) h0
    rw [← FQ_eq _ hb]; exact this
  have key : ∀ᶠ M : ℕ in atTop, |(∫ ω, firmLoss b 0 (pod Y M ω) (x M ω) ∂P) / (1 / 2 * gbar * √(π * v * M / 2)) - 1| ≤
      |tauM P Y gbar b M ^ 2 / (gbar * b * √(π * v * M / 2)) - 1| +
      (1 + |tauM P Y gbar b M ^ 2 / (gbar * b * √(π * v * M / 2)) - 1|) *
        P.real {ω | resp (quadV b (flow Y M ω)) (tauM P Y gbar b M) = 0} := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hτ : 0 < tauM P Y gbar b M := hg.trans_le ((FQ_dist (h.flow_meas M) hb).tauN_ge hg)
    rw [hp, net_expected h hM hb.le le_rfl hbc (by rw [et]; exact hτ.le) (hx M hM), hbM, et]
    set τ := tauM P Y gbar b M
    set S := √(π * v * M / 2)
    have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
    obtain ⟨i1, c1, c2⟩ := cap_le h M (τ / b)
    set I := ∫ ω, min (flow Y M ω ^ 2) ((τ / b) ^ 2) ∂P
    set p := P.real {ω | |flow Y M ω| ≤ τ / b}
    have hm : MeasurableSet {ω | |flow Y M ω| ≤ τ / b} := measurableSet_le (h.flow_meas M).abs measurable_const
    have hH : 0 < τ / b := by positivity
    have low : (τ / b) ^ 2 * (1 - p) ≤ I := by
      have e1 : (τ / b) ^ 2 * (1 - p) = ∫ ω, {ω | |flow Y M ω| ≤ τ / b}ᶜ.indicator (fun _ => (τ / b) ^ 2) ω ∂P := by
        rw [integral_indicator hm.compl, setIntegral_const, probReal_compl_eq_one_sub hm, smul_eq_mul, mul_comm]
      rw [e1]
      refine integral_mono ((integrable_const _).indicator hm.compl) i1 fun ω => ?_
      refine indicator_apply_le' (fun hω => ?_) (fun _ => le_min (sq_nonneg _) (sq_nonneg _))
      have hω' : τ / b < |flow Y M ω| := not_le.1 hω
      refine le_min ?_ le_rfl
      rw [← sq_abs (flow Y M ω)]; exact pow_le_pow_left₀ hH.le hω'.le 2
    have hp0 : 0 ≤ p := measureReal_nonneg
    set y := τ ^ 2 / (gbar * b * S) - 1 with hy
    have hy1 : 0 ≤ 1 + y := by rw [hy]; have : 0 ≤ τ ^ 2 / (gbar * b * S) := by positivity
                               linarith
    set z := I / (τ / b) ^ 2 with hz
    have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; exact c1
    have hz0 : 1 - p ≤ z := by rw [hz, le_div_iff₀ (by positivity)]; linarith
    have e : b / 2 * I / (1 / 2 * gbar * S) - 1 = y - (1 + y) * (1 - z) := by
      rw [hy, hz]; field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hy1, abs_of_nonneg (by linarith : 0 ≤ 1 - z)]
    exact mul_le_mul (by linarith [le_abs_self y]) (by linarith) (by linarith) (by positivity)
  have hq1 : (fun M : ℕ => 1 + |tauM P Y gbar b M ^ 2 / (gbar * b * √(π * v * M / 2)) - 1|) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
    have hq : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h2 := ((r1.trans_tendsto hq).abs.const_add 1)
    exact h2.isBigO_one ℝ
  have hq2 := hq1.mul r3.1
  simp only [one_mul] at hq2
  have hsum := r1.norm_left.add hq2
  refine (IsBigO.of_bound 1 ?_).trans hsum
  filter_upwards [key] with M hM
  rw [one_mul, Real.norm_eq_abs]
  exact hM.trans (le_abs_self _)

/-! ## (iii) Counting the firm's distortion -/

/-- **thm:gab_audit (iii), `c > 0`.** For all large `M`, netted billing at `τ_M` has a lower social loss than
every separate policy `(r, q)` that locks the class (`r ≥ ḡ`, `q ≥ 1/m`). -/
theorem net_wins (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 ≤ b) (hc : 0 < c) {α κ ca m : ℝ} (hα : 0 < α)
    (hκ : 0 < κ) (hca : 0 ≤ ca) (hm : 0 < m) {x : (M : ℕ) → Ω → Fin M → ℝ} (hx : NetSel P Y gbar b c x) :
    ∀ᶠ M : ℕ in atTop, ∀ r q, gbar ≤ r → 1 / m ≤ q → ∀ z : Ω → Fin M → ℝ, (∀ ω, SepOpt b c r (pod Y M ω) (z ω)) →
      loss α ca (tauBC P Y gbar b c M) 0 + κ * ∫ ω, firmLoss b c (pod Y M ω) (x M ω) ∂P <
        loss α ca r q + κ * ∫ ω, firmLoss b c (pod Y M ω) (z ω) ∂P := by
  have hv := h.pos
  have hbc : 0 < b + c := by linarith
  -- the netted loss is `O(√M) = o(M)`
  have hsM : (fun M : ℕ => √(M : ℝ)) =o[atTop] fun M : ℕ => (M : ℝ) := by
    simpa using sqrt_vM_littleo one_pos
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun M : ℕ => (M : ℝ) := by
    rw [isLittleO_one_left_iff]
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hN : (fun M : ℕ => loss α ca (tauBC P Y gbar b c M) 0 + κ * ∫ ω, firmLoss b c (pod Y M ω) (x M ω) ∂P)
      =o[atTop] fun M : ℕ => (M : ℝ) := by
    refine IsLittleO.add ?_ (IsLittleO.const_mul_left ?_ κ)
    · simp only [loss, mul_zero, add_zero]
      refine IsLittleO.const_mul_left ?_ _
      rcases hb.eq_or_lt with h0 | h0
      · subst h0
        have h1 := (row_own h hg one_pos hc).2
        have h2 : Tendsto (fun M : ℕ => tauBC P Y gbar 0 c M ^ 2) atTop (𝓝 (gbar ^ 2)) := by
          have := (h1.const_mul 2).add_const (gbar ^ 2)
          rw [mul_zero, zero_add] at this
          exact this.congr fun M => by unfold Del; ring
        exact (h2.isBigO_one ℝ).trans_isLittleO hone
      · have h1 := tauBC_sq h hg h0 hc.le
        have h2 : (fun M : ℕ => tauBC P Y gbar b c M ^ 2) =O[atTop] fun M : ℕ => √(v * M) := by
          have h3 := (h1.isBigO_one ℝ).mul (isBigO_refl (fun M : ℕ => gbar * b * √(π * v * M / 2)) atTop)
          simp only [one_mul] at h3
          have h4 : (fun M : ℕ => gbar * b * √(π * v * M / 2)) =O[atTop] fun M : ℕ => √(v * M) := by
            have : (fun M : ℕ => gbar * b * √(π * v * M / 2)) = fun M : ℕ => gbar * b * √(π / 2) * √(v * M) := by
              funext M
              rw [show π * v * M / 2 = π / 2 * (v * M) by ring, Real.sqrt_mul (by positivity : 0 ≤ π / 2) (v * M)]; ring
            rw [this]; exact (isBigO_refl _ _).const_mul_left _
          refine (IsBigO.congr' h3 ?_ EventuallyEq.rfl).trans h4
          filter_upwards [eventually_ge_atTop 1] with M hM
          have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
          have : 0 < √(π * v * M / 2) := Real.sqrt_pos.2 (by positivity)
          field_simp
        exact h2.trans_isLittleO (sqrt_vM_littleo hv)
    · rcases hb.eq_or_lt with h0 | h0
      · subst h0
        exact ((net_cost_own h hg hc hx).isBigO_one ℝ).trans_isLittleO hone
      · exact (net_cost_order h hg h0 hc.le hx).trans_isLittleO hsM
  obtain ⟨e, he, hsep⟩ := sep_cost h hg hb hc
  have hl := ell_pos (P := P) h hg hc
  have h1 := hN.bound (show 0 < κ * ell' P Y gbar c / 4 by positivity)
  filter_upwards [h1, he.eventually (lt_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)), eventually_ge_atTop 1] with M hM1 hM2 hM r q hr hq z hz
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.norm_of_nonneg hM0.le] at hM1
  have a1 := (le_abs_self _).trans hM1
  have a2 := hsep M hM r hr z hz
  have a3 : ell' P Y gbar c * M * (1 / 2) ≤ ell' P Y gbar c * M * (1 + e M) := by gcongr; linarith
  have a4 := mul_le_mul_of_nonneg_left (a3.trans a2) hκ.le
  have a5 : 0 ≤ loss α ca r q := by
    have : 0 ≤ q := (by positivity : 0 ≤ 1 / m).trans hq
    unfold loss; positivity
  have a6 : 0 < κ * ell' P Y gbar c * M := by positivity
  nlinarith

/-- **thm:gab_audit (iii), `c = 0 < b`.** For all large `M`, separate billing at `(ḡ, 1/m)` has a lower social
loss than every netted policy that locks the class (`τ ≥ τ_M`). -/
theorem sep_wins (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 < b) {α κ ca m : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∀ᶠ M : ℕ in atTop, ∀ τ, tauBC P Y gbar b 0 M ≤ τ → ∀ x z : Ω → Fin M → ℝ,
      (∀ ω, NetOpt b 0 τ (pod Y M ω) (x ω)) → (∀ ω, SepOpt b 0 gbar (pod Y M ω) (z ω)) →
      loss α ca gbar (1 / m) + κ * ∫ ω, firmLoss b 0 (pod Y M ω) (z ω) ∂P <
        loss α ca τ 0 + κ * ∫ ω, firmLoss b 0 (pod Y M ω) (x ω) ∂P := by
  have hv := h.pos
  have h1 := tauBC_sq h hg hb le_rfl
  have hinf : Tendsto (fun M : ℕ => tauBC P Y gbar b 0 M ^ 2) atTop atTop := by
    have h2 : Tendsto (fun M : ℕ => gbar * b * √(π * v * M / 2)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_sqrt_atTop.comp ?_)
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < π * v)).atTop_div_const (by norm_num)
    refine (h1.pos_mul_atTop one_pos h2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have : 0 < √(π * v * M / 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  filter_upwards [hinf.eventually_gt_atTop ((loss α ca gbar (1 / m) + κ * (gbar ^ 2 / (2 * b))) / (1 / 2 * α)), eventually_ge_atTop 1]
    with M hM hM1 τ hτ x z hx hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h0 : 0 < tauBC P Y gbar b 0 M := hg.trans_le (tauBC_ge h hg hb.le le_rfl (by linarith) M)
  have a1 : tauBC P Y gbar b 0 M ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ h0.le hτ 2
  have a2 : ∫ ω, firmLoss b 0 (pod Y M ω) (z ω) ∂P ≤ gbar ^ 2 / (2 * b) := by
    by_cases hi : Integrable (fun ω => firmLoss b 0 (pod Y M ω) (z ω)) P
    · have := integral_mono hi (integrable_const (gbar ^ 2 / (2 * b))) fun ω => sep_upper hb hg.le (hz ω)
      simpa using this
    · rw [integral_undef hi]; positivity
  have a3 : 0 ≤ ∫ ω, firmLoss b 0 (pod Y M ω) (x ω) ∂P := integral_nonneg fun ω => firmLoss_nonneg hb.le le_rfl _ _
  have a4 := mul_le_mul_of_nonneg_left a2 hκ.le
  have a5 := mul_nonneg hκ.le a3
  have a6 : loss α ca τ 0 = 1 / 2 * α * τ ^ 2 := by simp [loss]
  have a7 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 1 / 2 * α)
  rw [a6]; linarith

/-! ## Remark "Drift" -/

/-- If the pods' common mean is `μ₀ ≠ 0` (`Y_m = μ₀ + Z_m`), then `τ_M/(b|μ₀|M) → 1`. -/
theorem drift (h : Pods P Y v) (hg : 0 < gbar) (hb : 0 < b) {μ₀ : ℝ} (hμ : μ₀ ≠ 0) :
    Tendsto (fun M : ℕ => tauM P (fun m ω => μ₀ + Y m ω) gbar b M / (b * |μ₀| * M)) atTop (𝓝 1) := by
  have hμ0 := abs_pos.2 hμ
  have hf : ∀ (M : ℕ) ω, flow (fun m ω => μ₀ + Y m ω) M ω = M * μ₀ + flow Y M ω := fun M ω => by
    unfold flow; rw [Finset.sum_add_distrib]; simp
  have hm : ∀ M, Measurable (flow (fun m ω => μ₀ + Y m ω) M) := fun M => by
    rw [show flow (fun m ω => μ₀ + Y m ω) M = fun ω => M * μ₀ + flow Y M ω from funext (hf M)]
    exact (h.flow_meas M).const_add _
  have hD : ∀ M, Dist (FQ P (flow (fun m ω => μ₀ + Y m ω) M) b) := fun M => FQ_dist (hm M) hb
  -- `M P(|f_M - E f_M| ≥ aM) → 0`
  have tail : ∀ a : ℝ, 0 < a → Tendsto (fun M : ℕ => M * P.real {ω | a * M ≤ |flow Y M ω|}) atTop (𝓝 0) := by
    intro a ha
    have hH : Tendsto (fun M : ℕ => (a * M / 2) ^ 2 / M) atTop atTop := by
      refine (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < a ^ 2 / 4)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      field_simp; ring
    have h1 := ((cap_limit h hH).const_sub v).const_mul (4 / (3 * a ^ 2))
    rw [sub_self, mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    obtain ⟨i1, _, _⟩ := cap_le h M (a * M / 2)
    obtain ⟨i2, e2⟩ := pods_moment h M
    have hms : MeasurableSet {ω | a * M ≤ |flow Y M ω|} := measurableSet_le measurable_const (h.flow_meas M).abs
    have key : 3 / 4 * (a * M) ^ 2 * P.real {ω | a * M ≤ |flow Y M ω|} ≤
        v * M - ∫ ω, min (flow Y M ω ^ 2) ((a * M / 2) ^ 2) ∂P := by
      rw [← e2, ← integral_sub i2 i1]
      have e1 : 3 / 4 * (a * M) ^ 2 * P.real {ω | a * M ≤ |flow Y M ω|} =
          ∫ ω, {ω | a * M ≤ |flow Y M ω|}.indicator (fun _ => 3 / 4 * (a * M) ^ 2) ω ∂P := by
        rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_comm]
      rw [e1]
      refine integral_mono ((integrable_const _).indicator hms) (i2.sub i1) fun ω => ?_
      refine indicator_apply_le' (fun hω => ?_) (fun _ => sub_nonneg.2 (min_le_left _ _))
      have hω' : a * M ≤ |flow Y M ω| := hω
      have h3 : (a * M) ^ 2 ≤ flow Y M ω ^ 2 := by
        rw [← sq_abs (flow Y M ω)]; exact pow_le_pow_left₀ (by positivity) hω' 2
      have h4 := min_le_right (flow Y M ω ^ 2) ((a * M / 2) ^ 2)
      show 3 / 4 * (a * (M : ℝ)) ^ 2 ≤ flow Y M ω ^ 2 - min (flow Y M ω ^ 2) ((a * M / 2) ^ 2)
      nlinarith
    set I := ∫ ω, min (flow Y M ω ^ 2) ((a * M / 2) ^ 2) ∂P
    set q := P.real {ω | a * M ≤ |flow Y M ω|}
    have e3 : 4 / (3 * a ^ 2) * (v - I / M) = (v * M - I) * (4 / (3 * a ^ 2 * M)) := by field_simp
    rw [e3]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right key (by positivity))
    field_simp
  refine tendsto_order.2 ⟨fun k hk => ?_, fun k hk => ?_⟩
  · -- `κ < 1`
    set κ := max k 0
    have hκ1 : κ < 1 := max_lt hk one_pos
    have hκ0 : 0 ≤ κ := le_max_right _ _
    have h1 := (tail ((1 - κ) * |μ₀|) (mul_pos (by linarith) hμ0)).const_mul (κ * b * |μ₀|)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hg), eventually_ge_atTop 1] with M h2 hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    refine (le_max_left k 0).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    by_contra hc; push Not at hc
    have h3 := ((hD M).tauN_iff hg).2 hc
    have h4 : FQ P (flow (fun m ω => μ₀ + Y m ω) M) b (κ * (b * |μ₀| * M)) ≤ P.real {ω | (1 - κ) * |μ₀| * M ≤ |flow Y M ω|} := by
      rw [FQ_eq _ hb]
      refine measureReal_mono fun ω hω => ?_
      have hω' : |flow (fun m ω => μ₀ + Y m ω) M ω| ≤ κ * (b * |μ₀| * M) / b := hω
      rw [hf, show κ * (b * |μ₀| * M) / b = κ * |μ₀| * M by field_simp] at hω'
      show (1 - κ) * |μ₀| * M ≤ |flow Y M ω|
      have h5 : |(M : ℝ) * μ₀| ≤ |M * μ₀ + flow Y M ω| + |flow Y M ω| := by
        have := abs_sub (M * μ₀ + flow Y M ω) (flow Y M ω); rwa [add_sub_cancel_right] at this
      rw [abs_mul, abs_of_pos hM0] at h5
      nlinarith
    have h5 : κ * (b * |μ₀| * M) * FQ P (flow (fun m ω => μ₀ + Y m ω) M) b (κ * (b * |μ₀| * M)) ≤
        κ * b * |μ₀| * (M * P.real {ω | (1 - κ) * |μ₀| * M ≤ |flow Y M ω|}) := by
      calc _ ≤ κ * (b * |μ₀| * M) * P.real {ω | (1 - κ) * |μ₀| * M ≤ |flow Y M ω|} := by gcongr
        _ = _ := by ring
    linarith [h3.trans h5]
  · -- `κ > 1`
    set κ := (1 + k) / 2
    have hκ1 : 1 < κ := by simp only [κ]; linarith
    have hκk : κ < k := by simp only [κ]; linarith
    have h1 := tail ((κ - 1) / 2 * |μ₀|) (mul_pos (by linarith) hμ0)
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * gbar / (b * |μ₀|))] with M h2 hM hbig
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    refine lt_of_le_of_lt ?_ hκk
    rw [div_le_iff₀ (by positivity)]
    refine ((hD M).tauN_iff hg).1 ?_
    have hms : MeasurableSet {ω | |flow (fun m ω => μ₀ + Y m ω) M ω| ≤ κ * (b * |μ₀| * M) / b} :=
      measurableSet_le (hm M).abs measurable_const
    have h4 : 1 - P.real {ω | (κ - 1) / 2 * |μ₀| * M ≤ |flow Y M ω|} ≤
        FQ P (flow (fun m ω => μ₀ + Y m ω) M) b (κ * (b * |μ₀| * M)) := by
      rw [FQ_eq _ hb]
      have : P.real {ω | |flow (fun m ω => μ₀ + Y m ω) M ω| ≤ κ * (b * |μ₀| * M) / b}ᶜ ≤
          P.real {ω | (κ - 1) / 2 * |μ₀| * M ≤ |flow Y M ω|} := by
        refine measureReal_mono fun ω hω => ?_
        have hω' : κ * (b * |μ₀| * M) / b < |flow (fun m ω => μ₀ + Y m ω) M ω| := not_le.1 hω
        rw [hf, show κ * (b * |μ₀| * M) / b = κ * |μ₀| * M by field_simp] at hω'
        show (κ - 1) / 2 * |μ₀| * M ≤ |flow Y M ω|
        have h5 := abs_add_le ((M : ℝ) * μ₀) (flow Y M ω)
        rw [abs_mul (M : ℝ) μ₀, abs_of_pos hM0] at h5
        have h6 : 0 < (κ - 1) * |μ₀| * M := mul_pos (mul_pos (by linarith) hμ0) hM0
        nlinarith
      rw [probReal_compl_eq_one_sub hms] at this; linarith
    have h5 : P.real {ω | (κ - 1) / 2 * |μ₀| * M ≤ |flow Y M ω|} ≤ 1 / 2 := by
      refine le_trans ?_ h2.le
      exact le_mul_of_one_le_left measureReal_nonneg hM1
    rw [div_le_iff₀ (by positivity)] at hbig
    have h6 : 1 / 2 ≤ FQ P (flow (fun m ω => μ₀ + Y m ω) M) b (κ * (b * |μ₀| * M)) := by linarith
    have h7 : 2 * gbar ≤ κ * (b * |μ₀| * M) := by
      have : 0 < b * |μ₀| * M := by positivity
      nlinarith
    nlinarith

end V77NetAudit

#print axioms V77NetAudit.commingling_deterred
#print axioms V77NetAudit.sep_exists
#print axioms V77NetAudit.net_exists
#print axioms V77NetAudit.net_loss
#print axioms V77NetAudit.sep_lower
#print axioms V77NetAudit.sep_upper
#print axioms V77NetAudit.sep_unique_cont
#print axioms V77NetAudit.audit_i
#print axioms V77NetAudit.audit_i_fixed
#print axioms V77NetAudit.row_fixed
#print axioms V77NetAudit.tauBC_sq
#print axioms V77NetAudit.row_net
#print axioms V77NetAudit.row_own
#print axioms V77NetAudit.ell_pos
#print axioms V77NetAudit.sep_cost
#print axioms V77NetAudit.cap_limit
#print axioms V77NetAudit.net_cost_order
#print axioms V77NetAudit.net_cost_own
#print axioms V77NetAudit.net_cost_exact
#print axioms V77NetAudit.net_wins
#print axioms V77NetAudit.sep_wins
#print axioms V77NetAudit.drift
