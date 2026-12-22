import Proofs.Formal.V77_BorelFee

/-!
# prop:net_nonconvex — charges on net flow without convexity

`act b f x = -(b/2)(x-f)²` is the active strategy's profit, `dorm g c y = g y - (c/2)y²` the dormant
one's.  Charges in (ii) and (iii) take values in `EReal`, so bans and quotas are included.

* Part (i): `dG_isLeast`, `saw_grid`, `saw_near`, `saw_kink` (the grid charge and its marginal kink),
  `incumbent_iff`, `incumbent_exists`, `marginal_fee`, `grid_locks`, `small_trade_locked`,
  `full_step`, `grid_no_lock_density`.
* Part (ii): `spacing`, `Locks.spacing`, `Locks.worst_loss`, `Locks.mean_loss_ge`,
  `Locks.mean_loss_liminf`; attainment `grid_best_iff`, `grid_out`, `grid_locks_all`, `grid_worst`,
  `grid_mean`; all in one statement: `part_ii`.  `frictionless_single` is the case `c = 0`.
* Part (iii): `coordinated`, `coordinated_strict`, `coordinated_random`, `quota_attains`,
  `ban_example`.

Differences from print.
* (ii) needs a charge that is finite somewhere (`Locks.proper`).  Under `T ≡ +∞` every trade is a best
  trade and every twin stays out, so the printed conclusion fails: `infinite_charge`.
* (ii) also contains the average loss `bḡ²/(6c²)`, which is not in the printed proposition.
* (iii) is proved as `v₀ + ḡ²/(2(b+c)) ≤ v` in `[-∞,∞]`, for every charge, without assuming that
  `v₀` is finite.  `coordinated_random` is about one given plan with a square-integrable trade.
* In the last sentence of (i) the density of `u₀` is a hypothesis; that a sum of the optimal trade and
  independent noise has such a density is not proved.
-/

open Set Filter Topology MeasureTheory

namespace V77Net

/-! ## The grid charge `ḡ · dist(n, εℤ)` -/

/-- Index of a nearest multiple of `ε`. -/
noncomputable def near (ε x : ℝ) : ℤ := round (x / ε)

/-- Distance to `εℤ` (`dG_isLeast`: it is the printed minimum). -/
noncomputable def dG (ε x : ℝ) : ℝ := |x - near ε x * ε|

/-- The charge of part (i). -/
noncomputable def saw (g ε x : ℝ) : ℝ := g * dG ε x

/-- The active strategy's profit from trading `x`. -/
noncomputable def act (b f x : ℝ) : ℝ := -(b / 2) * (x - f) ^ 2

/-- The dormant strategy's profit from trading `y`. -/
noncomputable def dorm (g c y : ℝ) : ℝ := g * y - c / 2 * y ^ 2

variable {g ε b c f : ℝ}

lemma dG_le (hε : 0 < ε) (x : ℝ) (k : ℤ) : dG ε x ≤ |x - k * ε| := by
  have e : ∀ j : ℤ, |x - j * ε| = ε * |x / ε - j| := fun j => by
    have : x - j * ε = ε * (x / ε - j) := by field_simp
    rw [this, abs_mul, abs_of_pos hε]
  unfold dG near
  rw [e, e]
  exact mul_le_mul_of_nonneg_left (round_le _ _) hε.le

/-- `dG` is the minimum over multiples of `ε` in the statement. -/
theorem dG_isLeast (hε : 0 < ε) (x : ℝ) : IsLeast (range fun k : ℤ => |x - k * ε|) (dG ε x) :=
  ⟨⟨near ε x, rfl⟩, by rintro _ ⟨k, rfl⟩; exact dG_le hε x k⟩

lemma dG_nonneg (x : ℝ) : 0 ≤ dG ε x := abs_nonneg _

lemma dG_half (hε : 0 < ε) (x : ℝ) : dG ε x ≤ ε / 2 := by
  have e : x - round (x / ε) * ε = ε * (x / ε - round (x / ε)) := by field_simp
  unfold dG near
  rw [e, abs_mul, abs_of_pos hε]
  nlinarith [abs_sub_round (x / ε)]

lemma dG_lip (hε : 0 < ε) (x y : ℝ) : |dG ε x - dG ε y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, dG ε x - dG ε y ≤ |x - y| := fun x y => by
    have h1 := dG_le hε x (near ε y)
    have h2 := abs_sub_le x y (near ε y * ε)
    have h3 : dG ε y = |y - near ε y * ε| := rfl
    linarith
  rw [abs_le]
  have := key y x
  rw [abs_sub_comm] at this
  exact ⟨by linarith, key x y⟩

lemma dG_cont (hε : 0 < ε) : Continuous (dG ε) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [Real.dist_eq] using dG_lip hε x y

lemma saw_cont (hε : 0 < ε) : Continuous (saw g ε) := (dG_cont hε).const_mul g

/-- Near a multiple of `ε` the distance is `|h|`. -/
lemma dG_near (hε : 0 < ε) (k : ℤ) {h : ℝ} (hh : |h| ≤ ε / 2) : dG ε (k * ε + h) = |h| := by
  refine le_antisymm (by simpa using dG_le hε (k * ε + h) k) ?_
  unfold dG
  set j := near ε (k * ε + h)
  rcases eq_or_ne k j with e | e
  · rw [← e]; simp
  · have h1 : (1 : ℝ) ≤ |((k - j : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 e)
    have h2 : ε ≤ |(k * ε - j * ε : ℝ)| := by
      rw [← sub_mul, abs_mul, abs_of_pos hε]; push_cast at h1; nlinarith
    have h3 := abs_sub_abs_le_abs_sub (k * ε - j * ε : ℝ) (-h)
    rw [abs_neg] at h3
    have e2 : (k * ε - j * ε - -h : ℝ) = k * ε + h - j * ε := by ring
    rw [e2] at h3; linarith

lemma dG_grid (hε : 0 < ε) (k : ℤ) : dG ε (k * ε) = 0 := by
  simpa using dG_near hε k (h := 0) (by simp; positivity)

/-- **(i)** The charge vanishes at multiples of `ε`. -/
theorem saw_grid (hε : 0 < ε) (k : ℤ) : saw g ε (k * ε) = 0 := by simp [saw, dG_grid hε]

/-- **(i)** Within half a step of a multiple of `ε` the charge is exactly `ḡ|h|`. -/
theorem saw_near (hε : 0 < ε) (k : ℤ) {h : ℝ} (hh : |h| ≤ ε / 2) :
    saw g ε (k * ε + h) = g * |h| := by rw [saw, dG_near hε k hh]

/-- From a multiple of `ε` a trade `h` never costs more than `ḡ|h|`. -/
lemma saw_le (hg : 0 ≤ g) (hε : 0 < ε) (k : ℤ) (h : ℝ) : saw g ε (k * ε + h) ≤ g * |h| :=
  mul_le_mul_of_nonneg_left (by simpa using dG_le hε (k * ε + h) k) hg

/-- **(i)** The marginal charge at every multiple of `ε` is `ḡ` for purchases and `ḡ` for sales. -/
theorem saw_kink (hε : 0 < ε) (k : ℤ) :
    HasDerivWithinAt (saw g ε) g (Ici (k * ε)) (k * ε) ∧
      HasDerivWithinAt (saw g ε) (-g) (Iic (k * ε)) (k * ε) := by
  have hev : ∀ᶠ x in 𝓝 (k * ε : ℝ), |x - k * ε| ≤ ε / 2 := by
    have : Tendsto (fun x : ℝ => |x - k * ε|) (𝓝 (k * ε)) (𝓝 |(k * ε - k * ε : ℝ)|) :=
      ((continuous_id.sub continuous_const).abs).tendsto _
    rw [sub_self, abs_zero] at this
    exact (this.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h => h.le
  have hs : ∀ x : ℝ, |x - k * ε| ≤ ε / 2 → saw g ε x = g * |x - k * ε| := fun x hx => by
    have := saw_near (g := g) hε k hx
    rwa [add_sub_cancel] at this
  have l1 : HasDerivAt (fun x : ℝ => g * (x - k * ε)) g (k * ε) := by
    simpa using ((hasDerivAt_id (k * ε : ℝ)).sub_const (k * ε)).const_mul g
  have l2 : HasDerivAt (fun x : ℝ => -g * (x - k * ε)) (-g) (k * ε) := by
    simpa using ((hasDerivAt_id (k * ε : ℝ)).sub_const (k * ε)).const_mul (-g)
  constructor
  · refine l1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [saw_grid hε])
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with x h1 h2
    rw [hs x h1, abs_of_nonneg (sub_nonneg.2 h2)]
  · refine l2.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [saw_grid hε])
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with x h1 h2
    rw [hs x h1, abs_of_nonpos (sub_nonpos.2 h2)]; ring

/-- Off the grid, some multiple of `ε` is strictly better for the active strategy. -/
lemma off_grid_worse (hb : 0 < b) (hε : 0 < ε) (hεg : ε < 2 * g / b) {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ k * ε) : ∃ k : ℤ, act b f x - saw g ε x < act b f (k * ε) := by
  rw [lt_div_iff₀ hb] at hεg
  have hg : 0 < g := by nlinarith [mul_pos hε hb]
  set k := near ε x with hk
  set u := x - k * ε with hu
  have hd : dG ε x = |u| := rfl
  have hle : |u| ≤ ε / 2 := hd ▸ dG_half hε x
  have hu0 : u ≠ 0 := sub_ne_zero.2 (hx k)
  have ex : x = k * ε + u := by rw [hu]; ring
  unfold saw act; rw [hd]
  rcases lt_or_gt_of_ne hu0 with h | h
  · rw [abs_of_neg h] at hle ⊢
    by_cases hc : 0 < g - b * u / 2 + b * (f - k * ε)
    · refine ⟨k, ?_⟩
      rw [ex]
      nlinarith [mul_pos (neg_pos.2 h) hc]
    · refine ⟨k - 1, ?_⟩
      push_cast; rw [ex]
      have h1 : 0 < ε + u := by linarith
      have h2 : 0 < b * (-(f - k * ε) * 2 + u - ε) := by nlinarith
      nlinarith [mul_pos h1 h2, mul_pos hg (neg_pos.2 h)]
  · rw [abs_of_pos h] at hle ⊢
    by_cases hc : 0 < g + b * u / 2 - b * (f - k * ε)
    · refine ⟨k, ?_⟩
      rw [ex]
      nlinarith [mul_pos h hc]
    · refine ⟨k + 1, ?_⟩
      push_cast; rw [ex]
      have h1 : 0 < ε - u := by linarith
      have h2 : 0 < b * ((f - k * ε) * 2 - u - ε) := by nlinarith
      nlinarith [mul_pos h1 h2, mul_pos hg h]

lemma near_best (hε : 0 < ε) (f : ℝ) (j : ℤ) : |(near ε f * ε - f : ℝ)| ≤ |(j * ε - f : ℝ)| := by
  rw [abs_sub_comm, abs_sub_comm (j * ε : ℝ)]; exact dG_le hε f j

lemma act_le_iff (hb : 0 < b) {x y : ℝ} : act b f y ≤ act b f x ↔ |x - f| ≤ |y - f| := by
  unfold act; rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

/-- **(i)** When `0 < ε < 2ḡ/b`, the active strategy's best trades under the grid charge are exactly
the multiples of `ε` nearest to `f`. -/
theorem incumbent_iff (hb : 0 < b) (hε : 0 < ε) (hεg : ε < 2 * g / b) (x : ℝ) :
    IsMaxOn (fun x => act b f x - saw g ε x) univ x ↔
      ∃ k : ℤ, x = k * ε ∧ ∀ j : ℤ, |(k * ε - f : ℝ)| ≤ |(j * ε - f : ℝ)| := by
  constructor
  · intro h
    have h' : ∀ y, act b f y - saw g ε y ≤ act b f x - saw g ε x := fun y => h (mem_univ y)
    by_cases hx : ∃ k : ℤ, x = k * ε
    · obtain ⟨k, rfl⟩ := hx
      refine ⟨k, rfl, fun j => (act_le_iff hb).1 ?_⟩
      have := h' (j * ε)
      simpa [saw_grid hε] using this
    · push Not at hx
      obtain ⟨k, hk⟩ := off_grid_worse (f := f) hb hε hεg hx
      have := h' (k * ε)
      rw [saw_grid hε] at this; linarith
  · rintro ⟨k, rfl, hk⟩ y _
    show act b f y - saw g ε y ≤ act b f (k * ε) - saw g ε (k * ε)
    rw [saw_grid hε, sub_zero]
    by_cases hy : ∃ j : ℤ, y = j * ε
    · obtain ⟨j, rfl⟩ := hy
      rw [saw_grid hε, sub_zero]; exact (act_le_iff hb).2 (hk j)
    · push Not at hy
      obtain ⟨j, hj⟩ := off_grid_worse (f := f) hb hε hεg hy
      exact hj.le.trans ((act_le_iff hb).2 (hk j))

/-- A best trade exists, it moves the active strategy by at most `ε/2`, and it is free. -/
theorem incumbent_exists (hb : 0 < b) (hε : 0 < ε) (hεg : ε < 2 * g / b) (f : ℝ) :
    ∃ x, IsMaxOn (fun x => act b f x - saw g ε x) univ x ∧ |x - f| ≤ ε / 2 ∧ saw g ε x = 0 :=
  ⟨near ε f * ε, (incumbent_iff hb hε hεg _).2 ⟨_, rfl, near_best hε f⟩,
    by rw [abs_sub_comm]; exact dG_half hε f, saw_grid hε _⟩

section Random
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **(i)** Marginal fee of a dormant flow `w s`: it is `ḡ E|s|`, whatever the joint law of the
grid-valued trade `u₀` and `s`. -/
theorem marginal_fee (hg : 0 ≤ g) (hε : 0 < ε) {u0 s : Ω → ℝ} (hu : AEStronglyMeasurable u0 P)
    (hs : Integrable s P) (hgrid : ∀ᵐ ω ∂P, ∃ k : ℤ, u0 ω = k * ε) :
    MFSmoothClarke.HasRightDerivZero
      (fun w => ∫ ω, (saw g ε (u0 ω + w * s ω) - saw g ε (u0 ω)) ∂P) (g * ∫ ω, |s ω| ∂P) := by
  unfold MFSmoothClarke.HasRightDerivZero
  simp only [zero_mul, add_zero, sub_self, integral_zero, sub_zero]
  simp_rw [← integral_div, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => g * |s ω|) ?_ ?_
    (hs.abs.const_mul g) ?_
  · refine Eventually.of_forall fun w => ?_
    have h1 := (saw_cont (g := g) hε).comp_aestronglyMeasurable
      (hu.add (hs.aestronglyMeasurable.const_mul w))
    have h2 := (saw_cont (g := g) hε).comp_aestronglyMeasurable hu
    simpa [div_eq_mul_inv] using (h1.sub h2).mul_const w⁻¹
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : (0 : ℝ) < w := hw
    filter_upwards [hgrid] with ω ⟨k, hk⟩
    rw [hk, saw_grid hε, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw,
      abs_of_nonneg (show 0 ≤ saw g ε (k * ε + w * s ω) from mul_nonneg hg (dG_nonneg _))]
    refine (saw_le hg hε k _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hw]; ring
  · filter_upwards [hgrid] with ω ⟨k, hk⟩
    refine tendsto_const_nhds.congr' ?_
    have h0 : Tendsto (fun w : ℝ => |w * s ω|) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun w : ℝ => |w * s ω| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with w h1 hw
    have hw : (0 : ℝ) < w := hw
    rw [hk, saw_grid hε, sub_zero, saw_near hε k h1.le, abs_mul, abs_of_pos hw]
    field_simp

/-- **(i), the lock.** If the active strategy chooses best trades at each history, every dormant
strategy whose gross marginal profit is at most `ḡ E|s|` stays at zero exposure under Main
Assumption `ass:mf_profit_seeking`. -/
theorem grid_locks (hb : 0 < b) (hε : 0 < ε) (hεg : ε < 2 * g / b) {f u0 s : Ω → ℝ}
    (hu : AEStronglyMeasurable u0 P) (hs : Integrable s P)
    (hbest : ∀ᵐ ω ∂P, IsMaxOn (fun x => act b (f ω) x - saw g ε x) univ (u0 ω))
    {gross : ℝ → ℝ} {π : ℝ} (hπ : MFSmoothClarke.HasRightDerivZero gross π)
    (hbd : |π| ≤ g * ∫ ω, |s ω| ∂P) {w : ℝ}
    (hps : MFSmoothClarke.ProfitSeeking (fun w => gross w -
      ∫ ω, (saw g ε (u0 ω + w * s ω) - saw g ε (u0 ω)) ∂P) w) : w = 0 := by
  have hg : 0 ≤ g := by rw [lt_div_iff₀ hb] at hεg; nlinarith [mul_pos hε hb]
  have hm := marginal_fee hg hε hu hs (hbest.mono fun ω h => by
    obtain ⟨k, hk, _⟩ := (incumbent_iff hb hε hεg _).1 h; exact ⟨k, hk⟩)
  refine (hps (π - g * ∫ ω, |s ω| ∂P) ?_).stay (by linarith [le_abs_self π])
  unfold MFSmoothClarke.HasRightDerivZero at *
  refine (hπ.sub hm).congr fun w => ?_
  ring

variable [IsProbabilityMeasure P] in
/-- **(i), last sentence.** If the other flow `u₀` has a density as in thm:attr_proof(ii-b), one
twin of every sign pair awakens under the grid charge.  `D` lists the conditions on the density. -/
theorem grid_no_lock_density (hg : 0 < g) (hε : 0 < ε) {f f' : ℝ → ℝ}
    (D : V77BorelFee.Setup (fun _ => 0) f f' 0) {u0 sp sm : Ω → ℝ} (hu : Measurable u0)
    (hlaw : P.map u0 = volume.withDensity fun x => ENNReal.ofReal (f x))
    (mp : Measurable sp) (mm : Measurable sm) (ip : ProbabilityTheory.IndepFun u0 sp P)
    (im : ProbabilityTheory.IndepFun u0 sm P)
    (h2p : Integrable (fun ω => sp ω ^ 2) P) (h2m : Integrable (fun ω => sm ω ^ 2) P)
    (hp : ∀ᵐ ω ∂P, 0 ≤ sp ω) (hm : ∀ᵐ ω ∂P, sm ω ≤ 0)
    (pp : 0 < ∫ ω, |sp ω| ∂P) (pm : 0 < ∫ ω, |sm ω| ∂P) :
    (∃ D, HasDerivAt (V77BillingUnits.mergeFee P u0 (saw g ε) sp) D 0 ∧ D < g * ∫ ω, |sp ω| ∂P) ∨
    (∃ D, HasDerivAt (V77BillingUnits.mergeFee P u0 (saw g ε) sm) D 0 ∧
      D < g * ∫ ω, |sm ω| ∂P) := by
  have S : V77BorelFee.Setup (saw g ε) f f' (g * (ε / 2)) :=
    { D with
      meas_φ := (saw_cont hε).measurable
      growth := fun x => by
        have h0 : 0 ≤ saw g ε x := mul_nonneg hg.le (dG_nonneg x)
        rw [abs_of_nonneg h0]
        have h1 : saw g ε x ≤ g * (ε / 2) := mul_le_mul_of_nonneg_left (dG_half hε x) hg.le
        nlinarith [abs_nonneg x, mul_pos hg (half_pos hε)] }
  exact V77BorelFee.borel_pair_awakens S hu hlaw hg mp mm ip im h2p h2m hp hm pp pm

end Random

/-- **(i)** Small trades of a twin with `|g'| ≤ ḡ` do not pay at a multiple of `ε`. -/
theorem small_trade_locked (hc : 0 ≤ c) (hε : 0 < ε) (k : ℤ) {g' y : ℝ} (hg' : |g'| ≤ g)
    (hy : |y| ≤ ε / 2) : dorm g' c y - (saw g ε (k * ε + y) - saw g ε (k * ε)) ≤ 0 := by
  rw [saw_near hε k hy, saw_grid hε, dorm]
  have h1 : g' * y ≤ g * |y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  nlinarith [mul_nonneg hc (sq_nonneg y)]

/-- **(i)** A trade of one full step is free, and it pays for the twin when `ε < 2ḡ/c`. -/
theorem full_step (hc : 0 < c) (hε : 0 < ε) (hεc : ε < 2 * g / c) (k : ℤ) :
    saw g ε (k * ε + ε) = 0 ∧ saw g ε (k * ε + -ε) = 0 ∧
      dorm g c ε = g * ε - c * ε ^ 2 / 2 ∧ dorm (-g) c (-ε) = g * ε - c * ε ^ 2 / 2 ∧
      0 < g * ε - c * ε ^ 2 / 2 := by
  refine ⟨?_, ?_, by unfold dorm; ring, by unfold dorm; ring, ?_⟩
  · have := saw_grid (g := g) hε (k + 1); push_cast at this; rwa [add_mul, one_mul] at this
  · have := saw_grid (g := g) hε (k - 1); push_cast at this
    rwa [sub_mul, one_mul, sub_eq_add_neg] at this
  · rw [lt_div_iff₀ hc] at hεc; nlinarith

/-! ## Part (ii): trades of any size -/

/-- `x` is a best trade of the active strategy under the charge `T`. -/
def Best (T : ℝ → EReal) (b f x : ℝ) : Prop :=
  ∀ x', (act b f x' : EReal) - T x' ≤ (act b f x : EReal) - T x

/-- `y = 0` is a best response of a dormant strategy with gain `g` when the rest of the unit trades
`n`. -/
def Out (T : ℝ → EReal) (g c n : ℝ) : Prop :=
  ∀ y, (dorm g c y : EReal) - T (n + y) ≤ ((0 : ℝ) : EReal) - T n

lemma real_of_le {A B : ℝ} {p q : EReal} (hp : p ≠ ⊤) (hpb : p ≠ ⊥) (hq : q ≠ ⊥)
    (h : (A : EReal) - p ≤ (B : EReal) - q) :
    q ≠ ⊤ ∧ A - p.toReal ≤ B - q.toReal := by
  lift p to ℝ using ⟨hp, hpb⟩
  induction q using EReal.rec with
  | bot => exact absurd rfl hq
  | top => rw [EReal.sub_top, le_bot_iff, ← EReal.coe_sub] at h; exact absurd h (EReal.coe_ne_bot _)
  | coe q => exact ⟨EReal.coe_ne_top _, by simpa using (by exact_mod_cast h : A - p ≤ B - q)⟩

variable {T : ℝ → EReal} {n : ℝ → ℝ}

lemma best_fin (hbot : ∀ x, T x ≠ ⊥) (hfin : ∃ x, T x ≠ ⊤) {x : ℝ} (h : Best T b f x) :
    T x ≠ ⊤ := by
  obtain ⟨x0, h0⟩ := hfin
  exact (real_of_le h0 (hbot _) (hbot _) (h x0)).1

/-- **(ii), spacing.** Two different nets at which both twins stay out are at least `2ḡ/c` apart. -/
theorem spacing (hc : 0 < c) (hbot : ∀ x, T x ≠ ⊥) {p q : ℝ} (hp : T p ≠ ⊤)
    (hq : T q ≠ ⊤) (h1 : Out T g c p) (h1' : Out T (-g) c p) (h2 : Out T g c q)
    (h2' : Out T (-g) c q) (hne : p ≠ q) : 2 * g / c ≤ |p - q| := by
  have key : ∀ p q : ℝ, T p ≠ ⊤ → T q ≠ ⊤ → Out T g c p → Out T (-g) c q → p < q →
      2 * g / c ≤ q - p := by
    intro p q hp hq a b' hlt
    have e1 := a (q - p); have e2 := b' (p - q)
    rw [add_sub_cancel] at e1 e2
    have r1 := (real_of_le hq (hbot _) (hbot _) e1).2
    have r2 := (real_of_le hp (hbot _) (hbot _) e2).2
    unfold dorm at r1 r2
    rw [div_le_iff₀ hc]
    have h3 : 0 < q - p := sub_pos.2 hlt
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos h3 (sub_pos.2 hcon)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]; exact key p q hp hq h1 h2' h
  · rw [abs_of_pos (sub_pos.2 h)]; exact key q p hq hp h2 h1' h

/-- The hypotheses of part (ii).  `n f` is the best trade chosen by the active strategy with
no-fee trade `f`.  `proper` (some net is allowed) is implicit in the print: under `T ≡ +∞` every
trade is "best" and the conclusion fails. -/
structure Locks (T : ℝ → EReal) (b c g : ℝ) (n : ℝ → ℝ) : Prop where
  bot : ∀ x, T x ≠ ⊥
  proper : ∃ x, T x ≠ ⊤
  best : ∀ f, Best T b f (n f)
  buy : ∀ f, Out T g c (n f)
  sell : ∀ f, Out T (-g) c (n f)

lemma Locks.fin (H : Locks T b c g n) (f : ℝ) : T (n f) ≠ ⊤ := best_fin H.bot H.proper (H.best f)

/-- Without `proper` part (ii) is false: under `T ≡ +∞` every trade is best and every twin stays out. -/
theorem infinite_charge (b f x g c : ℝ) : Best (fun _ => ⊤) b f x ∧ Out (fun _ => ⊤) g c x :=
  ⟨fun _ => by simp, fun _ => by simp⟩

/-- **(ii)** Chosen nets are `2ḡ/c`-separated. -/
theorem Locks.spacing (H : Locks T b c g n) (hc : 0 < c) {f f' : ℝ} (hne : n f ≠ n f') :
    2 * g / c ≤ |n f - n f'| :=
  V77Net.spacing hc H.bot (H.fin f) (H.fin f') (H.buy f) (H.sell f) (H.buy f') (H.sell f') hne

/-- A `Δ`-separated nonempty set leaves some point at distance at least `Δ/2`. -/
lemma far_point {N : Set ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hN : N.Nonempty)
    (hsep : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → Δ ≤ |p - q|) : ∃ f, ∀ p ∈ N, Δ / 2 ≤ |p - f| := by
  obtain ⟨p, hp⟩ := hN
  by_cases hA : (N ∩ Ioi p).Nonempty
  · have hbdd : BddBelow (N ∩ Ioi p) := ⟨p, fun x hx => le_of_lt hx.2⟩
    obtain ⟨q, hq, hqlt⟩ := exists_lt_of_csInf_lt hA
      (show sInf (N ∩ Ioi p) < sInf (N ∩ Ioi p) + Δ by linarith)
    have hmin : ∀ r ∈ N, p < r → q ≤ r := by
      intro r hr hpr
      by_contra hcon
      push Not at hcon
      have h1 := hsep q hq.1 r hr hcon.ne'
      rw [abs_of_pos (sub_pos.2 hcon)] at h1
      have h2 := csInf_le hbdd (show r ∈ N ∩ Ioi p from ⟨hr, hpr⟩)
      linarith
    have hpq : p < q := hq.2
    have h1 := hsep q hq.1 p hp hpq.ne'
    rw [abs_of_pos (sub_pos.2 hpq)] at h1
    refine ⟨(p + q) / 2, fun r hr => ?_⟩
    rcases le_or_gt r p with h | h
    · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith [hmin r hr h]) (le_abs_self _)
  · refine ⟨p + Δ, fun r hr => ?_⟩
    have : r ≤ p := not_lt.1 fun h => hA ⟨r, hr, h⟩
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- **(ii)** Some active strategy is moved by at least `ḡ/c` and loses at least `bḡ²/(2c²)` before
the charge. -/
theorem Locks.worst_loss (H : Locks T b c g n) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) :
    ∃ f, g / c ≤ |n f - f| ∧ b * g ^ 2 / (2 * c ^ 2) ≤ act b f f - act b f (n f) := by
  obtain ⟨f, hf⟩ := far_point (N := range n) (Δ := 2 * g / c) (by positivity) (range_nonempty n)
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact H.spacing hc h)
  have h1 := hf (n f) ⟨f, rfl⟩
  have h2 : g / c ≤ |n f - f| := by rwa [show 2 * g / c / 2 = g / c by ring] at h1
  refine ⟨f, h2, ?_⟩
  have h3 : (g / c) ^ 2 ≤ (n f - f) ^ 2 := by
    rw [← sq_abs (n f - f)]; exact pow_le_pow_left₀ (by positivity) h2 2
  have e : b * g ^ 2 / (2 * c ^ 2) = b / 2 * (g / c) ^ 2 := by field_simp
  rw [e]; unfold act; nlinarith

/-- With no friction (`c = 0`) all active strategies are moved to the same net. -/
theorem frictionless_single (hg : 0 < g) (hbot : ∀ x, T x ≠ ⊥) {p q : ℝ} (hp : T p ≠ ⊤)
    (hq : T q ≠ ⊤) (h1 : Out T g 0 p) (h1' : Out T (-g) 0 p) (h2 : Out T g 0 q)
    (h2' : Out T (-g) 0 q) : p = q := by
  have key : ∀ p q : ℝ, T p ≠ ⊤ → T q ≠ ⊤ → Out T g 0 p → Out T (-g) 0 q → ¬ p < q := by
    intro p q hp hq a b' hlt
    have e1 := a (q - p); have e2 := b' (p - q)
    rw [add_sub_cancel] at e1 e2
    have r1 := (real_of_le hq (hbot _) (hbot _) e1).2
    have r2 := (real_of_le hp (hbot _) (hbot _) e2).2
    unfold dorm at r1 r2
    nlinarith [mul_pos hg (sub_pos.2 hlt)]
  exact le_antisymm (not_lt.1 (key q p hq hp h2 h1')) (not_lt.1 (key p q hp hq h1 h2'))

/-! ### Average loss -/

/-- A `Δ`-separated set has at most `ℓ/Δ + 1` points in an interval of length `ℓ`. -/
lemma sep_card {F : Finset ℝ} {Δ a ℓ : ℝ} (hΔ : 0 < Δ) (hℓ : 0 ≤ ℓ)
    (hF : ∀ p ∈ F, a ≤ p ∧ p ≤ a + ℓ) (hsep : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Δ ≤ |p - q|) :
    (F.card : ℝ) ≤ ℓ / Δ + 1 := by
  have h1 : F.card ≤ (Finset.range (⌊ℓ / Δ⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(p - a) / Δ⌋₊) (fun p hp => ?_) ?_
    · obtain ⟨h1, h2⟩ := hF p hp
      simp only [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (by gcongr; linarith)
    · intro p hp q hq hpq
      by_contra hne
      have h := hsep p hp q hq hne
      have hp0 : 0 ≤ (p - a) / Δ := div_nonneg (by linarith [(hF p hp).1]) hΔ.le
      have hq0 : 0 ≤ (q - a) / Δ := div_nonneg (by linarith [(hF q hq).1]) hΔ.le
      have a1 := Nat.floor_le hp0; have a2 := Nat.lt_floor_add_one ((p - a) / Δ)
      have b1 := Nat.floor_le hq0; have b2 := Nat.lt_floor_add_one ((q - a) / Δ)
      simp only at hpq
      rw [hpq] at a1 a2
      have h3 : |(p - a) / Δ - (q - a) / Δ| < 1 := by rw [abs_lt]; constructor <;> linarith
      have e : (p - a) / Δ - (q - a) / Δ = (p - q) / Δ := by ring
      rw [e, abs_div, abs_of_pos hΔ, div_lt_one hΔ] at h3
      linarith
  rw [Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ (⌊ℓ / Δ⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le (div_nonneg hℓ hΔ.le)]

/-- The same bound gives finiteness. -/
lemma sep_finite {N : Set ℝ} {Δ a ℓ : ℝ} (hΔ : 0 < Δ) (hℓ : 0 ≤ ℓ)
    (hsep : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → Δ ≤ |p - q|) : (N ∩ Icc a (a + ℓ)).Finite := by
  by_contra hinf
  obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊ℓ / Δ + 1⌋₊ + 1)
  have h := sep_card (F := F) (a := a) hΔ hℓ (fun p hp => (hF hp).2)
    (fun p hp q hq => hsep p (hF hp).1 q (hF hq).1)
  rw [hc] at h; push_cast at h
  linarith [Nat.lt_floor_add_one (ℓ / Δ + 1)]

/-- The bump `(Δ²/4 - (x-p)²)₊`. -/
noncomputable def bump (Δ p x : ℝ) : ℝ := max (Δ ^ 2 / 4 - (x - p) ^ 2) 0

lemma bump_cont (Δ p : ℝ) : Continuous (bump Δ p) := by unfold bump; fun_prop

lemma bump_int {Δ : ℝ} (hΔ : 0 < Δ) (p : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in (-L)..L, bump Δ p x ≤ Δ ^ 3 / 6 := by
  have hsq : ∀ x, x ∈ Icc (p - Δ / 2) (p + Δ / 2) → 0 ≤ Δ ^ 2 / 4 - (x - p) ^ 2 := fun x hx => by
    have h1 := hx.1; have h2 := hx.2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have e : bump Δ p = (Icc (p - Δ / 2) (p + Δ / 2)).indicator
      fun x => Δ ^ 2 / 4 - (x - p) ^ 2 := by
    funext x
    by_cases hx : x ∈ Icc (p - Δ / 2) (p + Δ / 2)
    · rw [indicator_of_mem hx, bump, max_eq_left (hsq x hx)]
    · rw [indicator_of_notMem hx, bump, max_eq_right]
      by_contra hcon
      push Not at hcon
      refine hx ⟨?_, ?_⟩ <;> nlinarith
  have hc : Continuous fun x : ℝ => Δ ^ 2 / 4 - (x - p) ^ 2 := by fun_prop
  have hi : Integrable (bump Δ p) := by
    rw [e, integrable_indicator_iff measurableSet_Icc]
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x => le_max_right _ _)).trans ?_
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∫ x in (p - Δ / 2)..(p + Δ / 2), (Δ ^ 2 / 4 - (x - p) ^ 2) =
      ∫ x in (-(Δ / 2))..(Δ / 2), (Δ ^ 2 / 4 - x ^ 2) := by
    have := intervalIntegral.integral_comp_sub_right (a := p - Δ / 2) (b := p + Δ / 2)
      (fun x : ℝ => Δ ^ 2 / 4 - x ^ 2) p
    rw [this]; congr 1 <;> ring
  rw [h2, intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  simp; apply le_of_eq; ring

/-- The chosen net rises with the no-fee trade `f`. -/
lemma Locks.mono (H : Locks T b c g n) (hb : 0 < b) : Monotone n := by
  intro f f' hff
  rcases eq_or_lt_of_le hff with rfl | hlt
  · exact le_rfl
  have h1 := (real_of_le (H.fin f') (H.bot _) (H.bot _) (H.best f (n f'))).2
  have h2 := (real_of_le (H.fin f) (H.bot _) (H.bot _) (H.best f' (n f))).2
  unfold act at h1 h2
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hb (mul_pos (sub_pos.2 hlt) (sub_pos.2 hcon))]

lemma loss_int (hn : Monotone n) (u v : ℝ) :
    IntervalIntegrable (fun f => (n f - f) ^ 2) volume u v := by
  have hm : Measurable fun f => (n f - f) ^ 2 := (hn.measurable.sub measurable_id).pow_const 2
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (|n (min u v)| + |n (max u v)| + |u| + |v|) ^ 2)
    (by simp) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc, mem_Ioc] at hx
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h1 := hn hx.1.le; have h2 := hn hx.2
  have a1 : |n x| ≤ |n (min u v)| + |n (max u v)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (n (min u v)), abs_nonneg (n (max u v))]
    · linarith [le_abs_self (n (max u v)), abs_nonneg (n (min u v))]
  have a2 : |x| ≤ |u| + |v| := by
    rw [abs_le]
    have m1 : -(|u| + |v|) ≤ min u v := le_min
      (by linarith [neg_abs_le u, abs_nonneg v]) (by linarith [neg_abs_le v, abs_nonneg u])
    have m2 : max u v ≤ |u| + |v| := max_le
      (by linarith [le_abs_self u, abs_nonneg v]) (by linarith [le_abs_self v, abs_nonneg u])
    exact ⟨m1.trans hx.1.le, hx.2.trans m2⟩
  linarith [abs_sub (n x) x]

/-- **(ii), average loss, finite range.** For every `L > 0` the mean loss over `f ∈ [-L,L]` is at
least `bḡ²/(6c²) - (2bḡ³/(3c³))/L`. -/
theorem Locks.mean_loss_ge (H : Locks T b c g n) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {L : ℝ}
    (hL : 0 < L) : b * g ^ 2 / (6 * c ^ 2) - 2 * b * g ^ 3 / (3 * c ^ 3) / L ≤
      (∫ f in (-L)..L, (act b f f - act b f (n f))) / (2 * L) := by
  set Δ := 2 * g / c with hΔd
  have hΔ : 0 < Δ := by positivity
  have hsep : ∀ p ∈ range n, ∀ q ∈ range n, p ≠ q → Δ ≤ |p - q| := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact H.spacing hc h
  have hfin := sep_finite (N := range n) (a := -L - Δ / 2) (ℓ := 2 * L + Δ) hΔ (by positivity) hsep
  set F := hfin.toFinset with hF
  have hmem : ∀ p, p ∈ F ↔ p ∈ range n ∩ Icc (-L - Δ / 2) (-L - Δ / 2 + (2 * L + Δ)) :=
    fun p => hfin.mem_toFinset
  have hcard : (F.card : ℝ) ≤ (2 * L + Δ) / Δ + 1 :=
    sep_card (a := -L - Δ / 2) hΔ (by positivity) (fun p hp => ((hmem p).1 hp).2)
      (fun p hp q hq => hsep p ((hmem p).1 hp).1 q ((hmem q).1 hq).1)
  have hpt : ∀ f ∈ Icc (-L) L, Δ ^ 2 / 4 - ∑ p ∈ F, bump Δ p f ≤ (n f - f) ^ 2 := by
    intro f hf
    have hnn : ∀ p ∈ F, 0 ≤ bump Δ p f := fun p _ => le_max_right _ _
    by_cases hd : |n f - f| ≤ Δ / 2
    · have hd' := abs_le.1 hd
      have hin : n f ∈ F := (hmem _).2 ⟨⟨f, rfl⟩, by linarith [hf.1], by linarith [hf.2]⟩
      have h1 := Finset.single_le_sum hnn hin
      have h2 : Δ ^ 2 / 4 - (f - n f) ^ 2 ≤ bump Δ (n f) f := le_max_left _ _
      nlinarith
    · push Not at hd
      have h1 := Finset.sum_nonneg hnn
      have h2 : (Δ / 2) ^ 2 ≤ (n f - f) ^ 2 := by
        rw [← sq_abs (n f - f)]; exact pow_le_pow_left₀ (by positivity) hd.le 2
      nlinarith
  have hbi : ∀ p ∈ F, IntervalIntegrable (bump Δ p) volume (-L) L :=
    fun p _ => (bump_cont Δ p).intervalIntegrable _ _
  have hsumi : IntervalIntegrable (fun f => ∑ p ∈ F, bump Δ p f) volume (-L) L :=
    (continuous_finsetSum _ fun p _ => bump_cont Δ p).intervalIntegrable _ _
  have hI := intervalIntegral.integral_mono_on (by linarith : -L ≤ L)
    (intervalIntegrable_const.sub hsumi) (loss_int (H.mono hb) (-L) L) hpt
  rw [intervalIntegral.integral_sub intervalIntegrable_const hsumi,
    intervalIntegral.integral_finsetSum hbi, intervalIntegral.integral_const, smul_eq_mul] at hI
  have hS : ∑ p ∈ F, ∫ x in (-L)..L, bump Δ p x ≤ ((2 * L + Δ) / Δ + 1) * (Δ ^ 3 / 6) := by
    refine (Finset.sum_le_sum fun p _ => bump_int hΔ p hL.le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  have e1 : ∫ f in (-L)..L, (act b f f - act b f (n f)) =
      b / 2 * ∫ f in (-L)..L, (n f - f) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext f; unfold act; ring
  rw [e1, le_div_iff₀ (by positivity)]
  have e2 : (b * g ^ 2 / (6 * c ^ 2) - 2 * b * g ^ 3 / (3 * c ^ 3) / L) * (2 * L) =
      b / 2 * ((L - -L) * (Δ ^ 2 / 4) - ((2 * L + Δ) / Δ + 1) * (Δ ^ 3 / 6)) := by
    rw [hΔd]; field_simp; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **(ii), average loss.** The lower limit of the mean loss over `f ∈ [-L,L]`, `L → ∞`, is at least
`bḡ²/(6c²)`. -/
theorem Locks.mean_loss_liminf (H : Locks T b c g n) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ L in atTop, b * g ^ 2 / (6 * c ^ 2) - η ≤
      (∫ f in (-L)..L, (act b f f - act b f (n f))) / (2 * L) := by
  have h0 : Tendsto (fun L : ℝ => 2 * b * g ^ 3 / (3 * c ^ 3) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h0.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with L h1 hL
  linarith [H.mean_loss_ge hb hc hg hL]

/-! ### Attainment by the grid rule -/

open Classical in
/-- Zero on multiples of `Δ`, `Φ` elsewhere (`Φ = ⊤` is a ban on all other nets). -/
noncomputable def grid (Δ : ℝ) (Φ : EReal) (x : ℝ) : EReal := if ∃ k : ℤ, x = k * Δ then 0 else Φ

lemma grid_on (Δ : ℝ) (Φ : EReal) (k : ℤ) : grid Δ Φ (k * Δ) = 0 := ite_eq_left ⟨k, rfl⟩

lemma grid_off {Δ : ℝ} {Φ : EReal} {x : ℝ} (h : ¬ ∃ k : ℤ, x = k * Δ) : grid Δ Φ x = Φ := ite_eq_right h

lemma sub_lt_of_lt {A B : ℝ} {Φ : EReal} (h : ((A - B : ℝ) : EReal) < Φ) :
    (A : EReal) - Φ < (B : EReal) := by
  induction Φ using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | top => rw [EReal.sub_top]; exact EReal.bot_lt_coe _
  | coe q => rw [EReal.coe_lt_coe_iff] at h; exact_mod_cast (by linarith : A - q < B)

/-- **(ii), attainment.** With `Δ = 2ḡ/c` and `Φ > max{ḡ²/(2c), bḡ²/(2c²)}`: the best trades are
exactly the multiples of `Δ` nearest to `f`. -/
theorem grid_best_iff (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (hΦ : ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ) (f x : ℝ) :
    Best (grid (2 * g / c) Φ) b f x ↔
      ∃ k : ℤ, x = k * (2 * g / c) ∧
        ∀ j : ℤ, |(k * (2 * g / c) - f : ℝ)| ≤ |(j * (2 * g / c) - f : ℝ)| := by
  set Δ := 2 * g / c with hΔd
  have hΔ : 0 < Δ := by positivity
  have hloss : -(b * g ^ 2 / (2 * c ^ 2)) ≤ act b f (near Δ f * Δ) := by
    have h1 := dG_half hΔ f
    have h2 : (near Δ f * Δ - f) ^ 2 ≤ (Δ / 2) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e : b * g ^ 2 / (2 * c ^ 2) = b / 2 * (Δ / 2) ^ 2 := by rw [hΔd]; field_simp
    rw [e]; unfold act; nlinarith
  have hoff : ∀ x, (¬ ∃ k : ℤ, x = k * Δ) →
      (act b f x : EReal) - grid Δ Φ x < (act b f (near Δ f * Δ) : EReal) := fun x hx => by
    rw [grid_off hx]
    refine sub_lt_of_lt (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) hΦ)
    have : act b f x ≤ 0 := by unfold act; nlinarith [mul_nonneg hb.le (sq_nonneg (x - f))]
    linarith
  constructor
  · intro h
    by_cases hx : ∃ k : ℤ, x = k * Δ
    · obtain ⟨k, rfl⟩ := hx
      refine ⟨k, rfl, fun j => (act_le_iff hb).1 ?_⟩
      have := h (j * Δ)
      rw [grid_on, grid_on, sub_zero, sub_zero] at this
      exact_mod_cast this
    · have := h (near Δ f * Δ)
      rw [grid_on, sub_zero] at this
      exact absurd (hoff x hx) (not_lt.2 this)
  · rintro ⟨k, rfl, hk⟩ y
    rw [grid_on, sub_zero]
    by_cases hy : ∃ j : ℤ, y = j * Δ
    · obtain ⟨j, rfl⟩ := hy
      rw [grid_on, sub_zero]; exact_mod_cast (act_le_iff hb).2 (hk j)
    · exact (hoff y hy).le.trans (by exact_mod_cast (act_le_iff hb).2 (hk _))

/-- **(ii), attainment.** At every multiple of `Δ` every twin with `|g'| ≤ ḡ` stays out. -/
theorem grid_out (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (hΦ : ((g ^ 2 / (2 * c) : ℝ) : EReal) < Φ) {g' : ℝ} (hg' : |g'| ≤ g) (k : ℤ) :
    Out (grid (2 * g / c) Φ) g' c (k * (2 * g / c)) := by
  intro y
  rw [grid_on, sub_zero]
  have hy1 : g' * y ≤ g * |y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  by_cases hy : ∃ j : ℤ, k * (2 * g / c) + y = j * (2 * g / c)
  · obtain ⟨j, hj⟩ := hy
    rw [hj, grid_on, sub_zero, EReal.coe_le_coe_iff]
    have e : y = ((j - k : ℤ) : ℝ) * (2 * g / c) := by push_cast; linarith
    rcases eq_or_ne (j - k) 0 with h0 | h0
    · rw [e, h0]; simp [dorm]
    · have h1 : (1 : ℝ) ≤ |((j - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : 2 * g / c ≤ |y| := by
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * g / c)]
        exact le_mul_of_one_le_left (by positivity) h1
      rw [div_le_iff₀ hc] at h2
      unfold dorm
      nlinarith [mul_nonneg (abs_nonneg y) (sub_nonneg.2 h2), sq_abs y]
  · rw [grid_off hy]
    refine (sub_lt_of_lt (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) hΦ)).le
    rw [sub_zero, le_div_iff₀ (by positivity)]
    unfold dorm
    have a1 := sq_nonneg (g - c * |y|)
    have a2 : (c * |y|) ^ 2 = c ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
    have a3 := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ 2 * c)
    nlinarith

/-- The grid rule meets the hypotheses of part (ii). -/
theorem grid_locks_all (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (h1 : ((g ^ 2 / (2 * c) : ℝ) : EReal) < Φ) (h2 : ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ)
    (hn : ∀ f, Best (grid (2 * g / c) Φ) b f (n f)) : Locks (grid (2 * g / c) Φ) b c g n where
  bot x := by
    unfold grid; split_ifs
    · simp
    · exact (lt_of_le_of_lt bot_le h1).ne'
  proper := ⟨((0 : ℤ) : ℝ) * (2 * g / c), by rw [grid_on]; simp⟩
  best := hn
  buy f := by
    obtain ⟨k, hk, _⟩ := (grid_best_iff hb hc hg h2 f _).1 (hn f)
    rw [hk]; exact grid_out hc hg h1 (abs_of_pos hg).le k
  sell f := by
    obtain ⟨k, hk, _⟩ := (grid_best_iff hb hc hg h2 f _).1 (hn f)
    rw [hk]; exact grid_out hc hg h1 (by rw [abs_neg, abs_of_pos hg]) k

/-- Under any best selection of the grid rule the active strategy is moved by `dist(f, Δℤ)`. -/
lemma grid_moved (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (h2 : ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ)
    (hn : ∀ f, Best (grid (2 * g / c) Φ) b f (n f)) (f : ℝ) : |n f - f| = dG (2 * g / c) f := by
  have hΔ : 0 < 2 * g / c := by positivity
  obtain ⟨k, hk, hj⟩ := (grid_best_iff hb hc hg h2 f _).1 (hn f)
  refine le_antisymm ?_ ?_
  · rw [hk]; refine (hj (near (2 * g / c) f)).trans (le_of_eq ?_); rw [abs_sub_comm]; rfl
  · rw [hk, abs_sub_comm]; exact dG_le hΔ f k

/-- **(ii), attainment of the worst case.** Under the grid rule no active strategy loses more than
`bḡ²/(2c²)`, and the one with `f = ḡ/c` loses exactly that and is moved by exactly `ḡ/c`. -/
theorem grid_worst (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (h2 : ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ)
    (hn : ∀ f, Best (grid (2 * g / c) Φ) b f (n f)) :
    (∀ f, act b f f - act b f (n f) ≤ b * g ^ 2 / (2 * c ^ 2)) ∧ |n (g / c) - g / c| = g / c ∧
      act b (g / c) (g / c) - act b (g / c) (n (g / c)) = b * g ^ 2 / (2 * c ^ 2) := by
  have hΔ : 0 < 2 * g / c := by positivity
  have hm := grid_moved hb hc hg h2 hn
  have hl : ∀ f, act b f f - act b f (n f) = b / 2 * dG (2 * g / c) f ^ 2 := fun f => by
    rw [← hm f, sq_abs]; unfold act; ring
  have h3 : dG (2 * g / c) (g / c) = g / c := by
    have hp : 0 < g / c := by positivity
    have h := dG_near hΔ 0 (h := g / c) (by rw [abs_of_pos hp]; exact le_of_eq (by ring))
    simp only [Int.cast_zero, zero_mul, zero_add] at h
    rw [h, abs_of_pos hp]
  refine ⟨fun f => ?_, by rw [hm, h3], ?_⟩
  · rw [hl]
    have h1 := pow_le_pow_left₀ (dG_nonneg f) (dG_half hΔ f) 2
    have e : b * g ^ 2 / (2 * c ^ 2) = b / 2 * (2 * g / c / 2) ^ 2 := by field_simp
    rw [e]; gcongr
  · rw [hl, h3]; field_simp

lemma dG_periodic {Δ : ℝ} (hΔ : 0 < Δ) : Function.Periodic (fun x => dG Δ x ^ 2) Δ := by
  intro x
  have : dG Δ (x + Δ) = dG Δ x := by
    unfold dG near
    rw [add_div, div_self hΔ.ne', round_add_one]; push_cast; congr 1; ring
  simp only [this]

lemma dG_sq_int {Δ : ℝ} (hΔ : 0 < Δ) (L : ℝ) :
    ∫ x in (-L)..L, dG Δ x ^ 2 ≤ (2 * L / Δ + 2) * (Δ ^ 3 / 12) := by
  have hc : Continuous fun x => dG Δ x ^ 2 := (dG_cont hΔ).pow 2
  have hi : ∀ u v, IntervalIntegrable (fun x => dG Δ x ^ 2) volume u v :=
    fun u v => hc.intervalIntegrable u v
  have hcell : ∫ x in (-(Δ / 2))..(-(Δ / 2) + Δ), dG Δ x ^ 2 = Δ ^ 3 / 12 := by
    rw [show -(Δ / 2) + Δ = Δ / 2 by ring]
    rw [intervalIntegral.integral_congr (g := fun x => x ^ 2) (fun x hx => ?_), integral_pow]
    · simp; ring
    · rw [uIcc_of_le (by linarith)] at hx
      have := dG_near hΔ 0 (h := x) (abs_le.2 hx)
      simp only [Int.cast_zero, zero_mul, zero_add] at this
      simp only [this, sq_abs]
  set N : ℤ := ⌈2 * L / Δ⌉ with hN
  have hN1 : 2 * L / Δ ≤ N := Int.le_ceil _
  have hN2 : (N : ℝ) < 2 * L / Δ + 1 := Int.ceil_lt_add_one _
  have hcov : L ≤ -L + N • Δ := by
    rw [zsmul_eq_mul]; rw [div_le_iff₀ hΔ] at hN1; linarith
  have h1 : ∫ x in (-L)..L, dG Δ x ^ 2 ≤ ∫ x in (-L)..(-L + N • Δ), dG Δ x ^ 2 := by
    have h0 := intervalIntegral.integral_add_adjacent_intervals (hi (-L) L) (hi L (-L + N • Δ))
    have := intervalIntegral.integral_nonneg (μ := volume) hcov
      (fun x _ => sq_nonneg (dG Δ x))
    linarith
  rw [(dG_periodic hΔ).intervalIntegral_add_zsmul_eq N (-L) hi,
    (dG_periodic hΔ).intervalIntegral_add_eq (-L) (-(Δ / 2)), hcell, zsmul_eq_mul] at h1
  refine h1.trans ?_
  gcongr; linarith

/-- **(ii), attainment of the average.** Under the grid rule the mean loss over `f ∈ [-L,L]` tends to
`bḡ²/(6c²)`. -/
theorem grid_mean (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) {Φ : EReal}
    (h1 : ((g ^ 2 / (2 * c) : ℝ) : EReal) < Φ) (h2 : ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ)
    (hn : ∀ f, Best (grid (2 * g / c) Φ) b f (n f)) :
    Tendsto (fun L => (∫ f in (-L)..L, (act b f f - act b f (n f))) / (2 * L)) atTop
      (𝓝 (b * g ^ 2 / (6 * c ^ 2))) := by
  have H := grid_locks_all hb hc hg h1 h2 hn
  have hm := grid_moved hb hc hg h2 hn
  have hΔ : 0 < 2 * g / c := by positivity
  have t : ∀ C : ℝ, Tendsto (fun L : ℝ => C / L) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop tendsto_id
  have lo : Tendsto (fun L : ℝ => b * g ^ 2 / (6 * c ^ 2) - 2 * b * g ^ 3 / (3 * c ^ 3) / L) atTop
      (𝓝 (b * g ^ 2 / (6 * c ^ 2))) := by simpa using tendsto_const_nhds.sub (t _)
  have hi : Tendsto (fun L : ℝ => b * g ^ 2 / (6 * c ^ 2) + b * g ^ 3 / (3 * c ^ 3) / L) atTop
      (𝓝 (b * g ^ 2 / (6 * c ^ 2))) := by simpa using tendsto_const_nhds.add (t _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL using H.mean_loss_ge hb hc hg hL
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have e1 : ∫ f in (-L)..L, (act b f f - act b f (n f)) =
        b / 2 * ∫ f in (-L)..L, dG (2 * g / c) f ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext f
      rw [← hm f, sq_abs]; unfold act; ring
    rw [e1, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (dG_sq_int hΔ L) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

/-- **Part (ii) of prop:net_nonconvex in one statement.** -/
theorem part_ii (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) :
    (∀ T n, Locks T b c g n →
      (∀ f f', n f ≠ n f' → 2 * g / c ≤ |n f - n f'|) ∧
      (∃ f, g / c ≤ |n f - f| ∧ b * g ^ 2 / (2 * c ^ 2) ≤ act b f f - act b f (n f)) ∧
      ∀ η > 0, ∀ᶠ L in atTop, b * g ^ 2 / (6 * c ^ 2) - η ≤
        (∫ f in (-L)..L, (act b f f - act b f (n f))) / (2 * L)) ∧
    ∀ Φ : EReal, ((g ^ 2 / (2 * c) : ℝ) : EReal) < Φ →
      ((b * g ^ 2 / (2 * c ^ 2) : ℝ) : EReal) < Φ →
      ∃ n, Locks (grid (2 * g / c) Φ) b c g n ∧
        (∀ f, act b f f - act b f (n f) ≤ b * g ^ 2 / (2 * c ^ 2)) ∧
        Tendsto (fun L => (∫ f in (-L)..L, (act b f f - act b f (n f))) / (2 * L)) atTop
          (𝓝 (b * g ^ 2 / (6 * c ^ 2))) := by
  refine ⟨fun T n H => ⟨fun f f' h => H.spacing hc h, H.worst_loss hb hc hg,
    fun η hη => H.mean_loss_liminf hb hc hg hη⟩, fun Φ h1 h2 => ?_⟩
  have hΔ : 0 < 2 * g / c := by positivity
  have hn : ∀ f, Best (grid (2 * g / c) Φ) b f (near (2 * g / c) f * (2 * g / c)) := fun f =>
    (grid_best_iff hb hc hg h2 f _).2 ⟨_, rfl, near_best hΔ f⟩
  exact ⟨_, grid_locks_all hb hc hg h1 h2 hn, (grid_worst hb hc hg h2 hn).1,
    grid_mean hb hc hg h1 h2 hn⟩

/-! ## Part (iii): a firm that chooses both trades -/

section Firm
variable {M : Type*}

/-- The firm's payoff from messages `m` and trades `x`, `y` under a charge on messages and the net. -/
noncomputable def pay (C : M → ℝ → EReal) (b f c g : ℝ) (m : M) (x y : ℝ) : EReal :=
  ((act b f x + dorm g c y : ℝ) : EReal) - C m (x + y)

/-- Best value with `y = 0`; it does not depend on the twin's gain. -/
noncomputable def v0 (C : M → ℝ → EReal) (b f : ℝ) : EReal :=
  ⨆ (m : M) (x : ℝ), (act b f x : EReal) - C m x

/-- Best value when the firm also trades the dormant strategy with gain `g`. -/
noncomputable def v (C : M → ℝ → EReal) (b f c g : ℝ) : EReal :=
  ⨆ (m : M) (x : ℝ) (y : ℝ), pay C b f c g m x y

lemma ereal_shift (A G : ℝ) (t : EReal) :
    ((A : ℝ) : EReal) - t + (G : EReal) = ((A + G : ℝ) : EReal) - t := by
  induction t using EReal.rec with
  | bot => simp
  | top => simp
  | coe q => norm_cast; ring

/-- The swap `(x-w, w)` for the twin `+ḡ`, or `(x+w, -w)` for the twin `-ḡ`, leaves the net
unchanged; at the best `w` for the better twin it gains at least `ḡ²/(2(b+c))`. -/
lemma swap (hb : 0 < b) (hc : 0 < c) (hg : 0 ≤ g) (f x : ℝ) :
    (∃ w, 0 ≤ w ∧ act b f x + g ^ 2 / (2 * (b + c)) ≤ act b f (x - w) + dorm g c w) ∨
      ∃ w, 0 ≤ w ∧ act b f x + g ^ 2 / (2 * (b + c)) ≤ act b f (x + w) + dorm (-g) c (-w) := by
  have hbc : 0 < b + c := by positivity
  have hw : 0 ≤ g / (b + c) := by positivity
  have e : g ^ 2 / (2 * (b + c)) = g * (g / (b + c)) - (b + c) / 2 * (g / (b + c)) ^ 2 := by
    field_simp; ring
  rcases le_total 0 (b * (x - f)) with h | h
  · refine Or.inl ⟨g / (b + c), hw, ?_⟩
    rw [e]; unfold act dorm; nlinarith [mul_nonneg h hw]
  · refine Or.inr ⟨g / (b + c), hw, ?_⟩
    rw [e]; unfold act dorm; nlinarith [mul_nonneg (neg_nonneg.2 h) hw]

/-- **(iii).** For every charge on messages and the net, with values in `[-∞, ∞]`, and every `f`,
one of the two twins raises the firm's value by at least `ḡ²/(2(b+c))`. -/
theorem coordinated (hb : 0 < b) (hc : 0 < c) (hg : 0 ≤ g) (C : M → ℝ → EReal) (f : ℝ) :
    v0 C b f + ((g ^ 2 / (2 * (b + c)) : ℝ) : EReal) ≤ v C b f c g ∨
      v0 C b f + ((g ^ 2 / (2 * (b + c)) : ℝ) : EReal) ≤ v C b f c (-g) := by
  set G := g ^ 2 / (2 * (b + c))
  rw [← le_max_iff]
  have hle : ∀ g' m x y, pay C b f c g' m x y ≤ v C b f c g' := fun g' m x y =>
    le_iSup_of_le m (le_iSup_of_le x (le_iSup_of_le y le_rfl))
  have key : ∀ m x, (act b f x : EReal) - C m x + (G : EReal) ≤
      max (v C b f c g) (v C b f c (-g)) := by
    intro m x
    rw [ereal_shift]
    rcases swap hb hc hg f x with ⟨w, _, h⟩ | ⟨w, _, h⟩
    · refine le_trans ?_ ((hle g m (x - w) w).trans (le_max_left _ _))
      unfold pay; rw [sub_add_cancel]
      exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 h) le_rfl
    · refine le_trans ?_ ((hle (-g) m (x + w) (-w)).trans (le_max_right _ _))
      unfold pay; rw [add_neg_cancel_right]
      exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 h) le_rfl
  have hG : (G : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hG' : (G : EReal) ≠ ⊤ := EReal.coe_ne_top _
  rw [← EReal.le_sub_iff_add_le (Or.inl hG) (Or.inl hG')]
  exact iSup_le fun m => iSup_le fun x =>
    (EReal.le_sub_iff_add_le (Or.inl hG) (Or.inl hG')).2 (key m x)

/-- **(iii), finite form.** When the best value without the twin is a real number, one of the twins
strictly raises it: no net charge, ban or quota keeps both twins out. -/
theorem coordinated_strict (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) (C : M → ℝ → EReal) (f : ℝ)
    {r : ℝ} (hr : v0 C b f = r) : v0 C b f < v C b f c g ∨ v0 C b f < v C b f c (-g) := by
  have hG : 0 < g ^ 2 / (2 * (b + c)) := by positivity
  have h1 : v0 C b f < v0 C b f + ((g ^ 2 / (2 * (b + c)) : ℝ) : EReal) := by
    rw [hr, ← EReal.coe_add]; exact EReal.coe_lt_coe_iff.2 (by linarith)
  exact (coordinated hb hc hg.le C f).imp h1.trans_le h1.trans_le

open Classical in
/-- A quota (or, with `q = 0`, a ban): the net must be `q`. -/
noncomputable def quota (q : ℝ) (_ : Unit) (x : ℝ) : EReal := if x = q then 0 else ⊤

lemma quota_v0 (q f : ℝ) : v0 (quota q) b f = act b f q := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun x => ?_)
    (le_iSup_of_le () (le_iSup_of_le q (by simp [quota])))
  by_cases h : x = q
  · simp [quota, h]
  · simp [quota, h]

/-- Value of a quota at `q`: the optimum is `y = (g + b(q-f))/(b+c)`. -/
lemma quota_v (hb : 0 < b) (hc : 0 < c) (q f g : ℝ) :
    v (quota q) b f c g = ((act b f q + (g + b * (q - f)) ^ 2 / (2 * (b + c)) : ℝ) : EReal) := by
  have hbc : 0 < b + c := by positivity
  have hid : ∀ y, act b f (q - y) + dorm g c y = act b f q + (g + b * (q - f)) ^ 2 / (2 * (b + c)) -
      (b + c) / 2 * (y - (g + b * (q - f)) / (b + c)) ^ 2 := fun y => by
    unfold act dorm; field_simp; ring
  refine le_antisymm (iSup_le fun _ => iSup_le fun x => iSup_le fun y => ?_) ?_
  · unfold pay
    by_cases h : x + y = q
    · have hx : x = q - y := by linarith
      rw [show quota q () (x + y) = 0 from ite_eq_left h, sub_zero, EReal.coe_le_coe_iff, hx, hid]
      have : 0 ≤ (b + c) / 2 * (y - (g + b * (q - f)) / (b + c)) ^ 2 := by positivity
      linarith
    · rw [show quota q () (x + y) = ⊤ from ite_eq_right h]; simp
  · set y := (g + b * (q - f)) / (b + c) with hy
    refine le_iSup_of_le () (le_iSup_of_le (q - y) (le_iSup_of_le y ?_))
    unfold pay
    rw [show quota q () (q - y + y) = 0 from ite_eq_left (by ring), sub_zero, EReal.coe_le_coe_iff, hid]
    simp

/-- **(iii), the bound is attained** by a quota at `n = f`, for both twins. -/
theorem quota_attains (hb : 0 < b) (hc : 0 < c) (f g : ℝ) :
    v0 (quota f) b f = 0 ∧ v (quota f) b f c g = ((g ^ 2 / (2 * (b + c)) : ℝ) : EReal) ∧
      v (quota f) b f c (-g) = ((g ^ 2 / (2 * (b + c)) : ℝ) : EReal) := by
  refine ⟨by rw [quota_v0]; simp [act], ?_, ?_⟩ <;> rw [quota_v hb hc] <;> simp [act]

/-- **The example.** `f = 3`, `b = c = 1`, the twin sells at unit profit `2`, and all net trade is
banned.  Without the twin the firm's value is `-4.5`; with it `1.75`, so it rises by `6.25`.  The
only optimal plan buys `2.5` and sells `2.5`; its net is zero, so the charge is zero. -/
theorem ban_example :
    v0 (quota 0) 1 3 = ((-4.5 : ℝ) : EReal) ∧ v (quota 0) 1 3 1 (-2) = ((1.75 : ℝ) : EReal) ∧
      (1.75 : ℝ) - (-4.5) = 6.25 ∧
      pay (quota 0) 1 3 1 (-2) () 2.5 (-2.5) = ((1.75 : ℝ) : EReal) ∧
      ∀ x y : ℝ, pay (quota 0) 1 3 1 (-2) () x y = ((1.75 : ℝ) : EReal) → x = 2.5 ∧ y = -2.5 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · rw [quota_v0]; congr 1; unfold act; norm_num
  · rw [quota_v one_pos one_pos]; congr 1; unfold act; norm_num
  · unfold pay
    rw [show quota 0 () ((2.5 : ℝ) + -2.5) = 0 from ite_eq_left (by norm_num), sub_zero]
    congr 1; unfold act dorm; norm_num
  · intro x y h
    unfold pay at h
    by_cases h0 : x + y = 0
    · rw [show quota 0 () (x + y) = 0 from ite_eq_left h0, sub_zero, EReal.coe_eq_coe_iff] at h
      have hy : y = -x := by linarith
      subst hy
      unfold act dorm at h
      have : (x - 2.5) ^ 2 = 0 := by linarith
      have hx : x = 2.5 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
      exact ⟨hx, by rw [hx]⟩
    · rw [show quota 0 () (x + y) = ⊤ from ite_eq_right h0] at h
      simp at h

/-- **(iii), random rules and plans.** `x` is the (random) trade of a plan with `y = 0` and
`C ω` the realized charge as a function of the net.  Swaps that leave the net unchanged in every
realization raise the expected payoff by at least `ḡ²/(2(b+c))` for one of the twins. -/
theorem coordinated_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hb : 0 < b) (hc : 0 < c) (hg : 0 ≤ g) (f : ℝ) {x : Ω → ℝ} (hx : Measurable x)
    (hx2 : MemLp x 2 P) (C : Ω → ℝ → ℝ) : ∃ w₁ w₂ : Ω → ℝ, Measurable w₁ ∧ Measurable w₂ ∧
      (g ^ 2 / (2 * (b + c)) ≤ ∫ ω, ((act b f (x ω - w₁ ω) + dorm g c (w₁ ω) -
          C ω (x ω - w₁ ω + w₁ ω)) - (act b f (x ω) - C ω (x ω))) ∂P ∨
        g ^ 2 / (2 * (b + c)) ≤ ∫ ω, ((act b f (x ω + w₂ ω) + dorm (-g) c (-w₂ ω) -
          C ω (x ω + w₂ ω + -w₂ ω)) - (act b f (x ω) - C ω (x ω))) ∂P) := by
  have hbc : 0 < b + c := by positivity
  have hbc' := hbc.ne'
  set a₁ : Ω → ℝ := fun ω => max (g + b * (x ω - f)) 0
  set a₂ : Ω → ℝ := fun ω => max (g - b * (x ω - f)) 0
  have l1 : MemLp (fun ω => b * (x ω - f)) 2 P := (hx2.sub (memLp_const f)).const_mul b
  have m1 : MemLp a₁ 2 P := ((memLp_const g).add l1).pos_part
  have m2 : MemLp a₂ 2 P := ((memLp_const g).sub l1).pos_part
  have i1 : Integrable (fun ω => a₁ ω ^ 2 / (2 * (b + c))) P := m1.integrable_sq.div_const _
  have i2 : Integrable (fun ω => a₂ ω ^ 2 / (2 * (b + c))) P := m2.integrable_sq.div_const _
  refine ⟨fun ω => a₁ ω / (b + c), fun ω => a₂ ω / (b + c), by fun_prop, by fun_prop, ?_⟩
  have sq_max : ∀ t : ℝ, max t 0 * t = max t 0 ^ 2 := fun t => by
    rcases le_total t 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h]; ring
  have e1 : ∀ ω, (act b f (x ω - a₁ ω / (b + c)) + dorm g c (a₁ ω / (b + c)) -
      C ω (x ω - a₁ ω / (b + c) + a₁ ω / (b + c))) - (act b f (x ω) - C ω (x ω)) =
      a₁ ω ^ 2 / (2 * (b + c)) := fun ω => by
    rw [sub_add_cancel]
    have h := sq_max (g + b * (x ω - f))
    change a₁ ω * _ = a₁ ω ^ 2 at h
    have : act b f (x ω - a₁ ω / (b + c)) + dorm g c (a₁ ω / (b + c)) - act b f (x ω) =
        (a₁ ω * (g + b * (x ω - f))) / (b + c) - a₁ ω ^ 2 / (2 * (b + c)) := by
      unfold act dorm; field_simp; ring
    rw [h] at this
    have e : a₁ ω ^ 2 / (b + c) - a₁ ω ^ 2 / (2 * (b + c)) = a₁ ω ^ 2 / (2 * (b + c)) := by
      field_simp; ring
    linarith
  have e2 : ∀ ω, (act b f (x ω + a₂ ω / (b + c)) + dorm (-g) c (-(a₂ ω / (b + c))) -
      C ω (x ω + a₂ ω / (b + c) + -(a₂ ω / (b + c)))) - (act b f (x ω) - C ω (x ω)) =
      a₂ ω ^ 2 / (2 * (b + c)) := fun ω => by
    rw [add_neg_cancel_right]
    have h := sq_max (g - b * (x ω - f))
    change a₂ ω * _ = a₂ ω ^ 2 at h
    have : act b f (x ω + a₂ ω / (b + c)) + dorm (-g) c (-(a₂ ω / (b + c))) - act b f (x ω) =
        (a₂ ω * (g - b * (x ω - f))) / (b + c) - a₂ ω ^ 2 / (2 * (b + c)) := by
      unfold act dorm; field_simp; ring
    rw [h] at this
    have e : a₂ ω ^ 2 / (b + c) - a₂ ω ^ 2 / (2 * (b + c)) = a₂ ω ^ 2 / (2 * (b + c)) := by
      field_simp; ring
    linarith
  simp_rw [e1, e2]
  have hpt : ∀ ω, g ^ 2 / (b + c) ≤ a₁ ω ^ 2 / (2 * (b + c)) + a₂ ω ^ 2 / (2 * (b + c)) := by
    intro ω
    have h1 : g + b * (x ω - f) ≤ a₁ ω := le_max_left _ _
    have h2 : g - b * (x ω - f) ≤ a₂ ω := le_max_left _ _
    have h3 : 0 ≤ a₁ ω := le_max_right _ _
    have h4 : 0 ≤ a₂ ω := le_max_right _ _
    rw [← add_div, div_le_div_iff₀ hbc (by positivity)]
    have : 2 * g ^ 2 ≤ a₁ ω ^ 2 + a₂ ω ^ 2 := by
      nlinarith [sq_nonneg (a₁ ω - a₂ ω), mul_self_le_mul_self (by linarith : 0 ≤ 2 * g)
        (by linarith : 2 * g ≤ a₁ ω + a₂ ω)]
    nlinarith
  have hI := integral_mono (μ := P) (integrable_const (g ^ 2 / (b + c))) (i1.add i2) hpt
  simp only [Pi.add_apply] at hI
  rw [integral_add i1 i2, integral_const, probReal_univ, one_smul] at hI
  have e3 : g ^ 2 / (b + c) = 2 * (g ^ 2 / (2 * (b + c))) := by field_simp
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

end Firm

end V77Net
