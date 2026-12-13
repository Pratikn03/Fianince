import PublicationRevision88
import PublicationRevision95b4

/-!
# Paper 1, Revision 95b9: the value of tags in the dealer equilibrium (Online Supplement Corollary `cor:eqdisclosure`,
S8.2(ii))

An equilibrium is a `PosEq` of Revision 55c: positive impact, positive weights, `D > max r_i`. The experiment is the
response of the equilibrium path to one unit of flow from the rest state: prices (`resetPrice` of Revision 88) and each
group's flow at the following dates (`resetFlow`).

* `resetPrice_resp`, `resetFlow_resp`: prices are the response of the closed loop at the effective parameters
  `(ā/D, κ/D, w̃)`; the flows are `w_i ∑_{u ≤ t} r_i^{t-u} υ_u` with the true weights.
* `EqClass`: equilibria with given dealer primitives `(A, σ_F², σ_ξ², ā)`, memories `r_c + Δ s_i`, `s ∈ S`, effective
  weights in one and true weights in another compact positive interval. `D` and the impact are not known to the
  observer and vary over the class.
* `supp_S8_2_ii_weights`, `supp_S8_2_ii_rates`: Theorem S5.3 in equilibrium.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41
open Paper1Revision55c (PosEq IsEqPath eqState effQ effRate)
open Paper1Revision88 (resetPrice resetPrice_eq)

section Responses

variable {K : ℕ}

/-- The flow of group `i` at date `t` on the path of `resetPrice`. -/
noncomputable def resetFlow (E : PosEq K) (i : Fin K) (t : ℕ) : ℝ :=
  (eqState E (fun t => if t = 0 then 1 else 0) 0 0 t).2 i

theorem resetPrice_resp (E : PosEq K) : resetPrice E = priceResp E.astar E.kstar E.wt E.r := by
  rw [priceResp_eq_cohort _ _ _ _ fun i => (E.hr1 i).ne]
  funext t
  exact (resetPrice_eq E).2 t

/-- **The equilibrium record.** The flow that group `i` trades at date `t + 1` is `w_i ∑_{u ≤ t} r_i^{t-u} υ_u`, with
its true weight and the equilibrium price response. -/
theorem resetFlow_resp (E : PosEq K) (i : Fin K) (t : ℕ) :
    resetFlow E i (t+1) = taggedFlowImpulse (E.w i) (E.r i) (resetPrice E) t := by
  have h := Paper1Revision55c.eqPath_exists E (fun t => if t = 0 then 1 else 0) 0 0
  have h1 := (Paper1Revision55c.eqPath_reset E h rfl (fun i => rfl) t).2 i
  have hne : 1-E.r i ≠ 0 := by have := E.hr1 i; intro h; linarith
  rw [show resetFlow E i (t+1) = _ from h1, p1_impulse_memory_closed, taggedFlowImpulse, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(resetPrice_eq E).2 u]
  unfold effRate
  rw [sub_sub_cancel]
  field_simp

end Responses

section Dealer

variable {K : ℕ}

/-- The dealers' equation in the effective impact. -/
theorem dealer_eff (E : PosEq K) : E.kstar*(E.D-E.ab) = E.A*(E.sF2+E.kstar^2*E.sX2) := by
  have hD := E.D_pos
  have h := E.hdeal
  rw [E.hV] at h
  unfold PosEq.kstar
  have : E.κ/E.D*(E.D-E.ab) = (E.κ*(E.D-E.ab))/E.D := by ring
  rw [this, h]
  field_simp

theorem kstar_band (E : PosEq K) : E.A*E.sF2 ≤ E.kstar ∧ E.kstar ≤ 1/(E.A*E.sX2) := by
  have hk := E.kstar_pos
  have hA := E.hA; have h1 := E.hsF2; have h2 := E.hsX2
  have hD : E.D-E.ab ≤ 1 := by linarith [E.D_le_one, E.hab0]
  have h := dealer_eff E
  have h3 : E.kstar*(E.D-E.ab) ≤ E.kstar := mul_le_of_le_one_right hk.le hD
  have h4 : 0 ≤ E.A*(E.kstar^2*E.sX2) := by positivity
  have h5 : 0 ≤ E.A*E.sF2 := by positivity
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h6 : E.kstar*(E.kstar*(E.A*E.sX2)) ≤ E.kstar*1 := by nlinarith
  exact le_of_mul_le_mul_left h6 hk

/-- `D` as a function of the primitives and the effective impact. -/
theorem D_of_kstar (E : PosEq K) : E.D = E.ab+E.A*(E.sF2/E.kstar+E.kstar*E.sX2) := by
  have hk := E.kstar_pos
  have h := dealer_eff E
  have : E.D-E.ab = E.A*(E.sF2/E.kstar+E.kstar*E.sX2) := by
    rw [← mul_right_inj' hk.ne', h]; field_simp
  linarith

theorem wt_inv (E : PosEq K) (i : Fin K) : E.w i = E.wt i*(E.D-E.r i)/(E.D-E.ab) := by
  have h1 : E.D-E.r i ≠ 0 := (sub_pos.mpr (E.hDr i)).ne'
  have h2 : E.D-E.ab ≠ 0 := (sub_pos.mpr E.D_gt_ab).ne'
  unfold PosEq.wt
  field_simp

/-- Two equilibria with the same primitives: `D` is a Lipschitz function of the effective impact, and `D - ā` is bounded
below. -/
theorem D_lip (E E' : PosEq K) (hA : E'.A = E.A) (hF : E'.sF2 = E.sF2) (hX : E'.sX2 = E.sX2) (hab : E'.ab = E.ab) :
    |E'.D-E.D| ≤ E.A*(E.sF2/(E.A*E.sF2)^2+E.sX2) * |E'.kstar-E.kstar| ∧ E.A*(E.A*E.sF2*E.sX2) ≤ E.D-E.ab := by
  have hA0 := E.hA; have h1 := E.hsF2; have h2 := E.hsX2
  have hk := E.kstar_pos; have hk' := E'.kstar_pos
  have b := (kstar_band E).1
  have b' := (kstar_band E').1
  rw [hA, hF] at b'
  have hb0 : 0 < E.A*E.sF2 := by positivity
  constructor
  · have e1 : E'.D-E.D = E.A*((E.sX2-E.sF2/(E.kstar*E'.kstar))*(E'.kstar-E.kstar)) := by
      rw [D_of_kstar E, D_of_kstar E', hA, hF, hX, hab]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos hA0, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hA0.le
    have h3 : E.sF2/(E.kstar*E'.kstar) ≤ E.sF2/(E.A*E.sF2)^2 := by
      refine div_le_div_of_nonneg_left h1.le (by positivity) ?_
      rw [pow_two]; exact mul_le_mul b b' hb0.le hk.le
    have h4 : 0 < E.sF2/(E.kstar*E'.kstar) := by positivity
    rw [abs_le]; constructor <;> linarith
  · have h3 := D_of_kstar E
    have h4 : 0 < E.sF2/E.kstar := by positivity
    have h5 : E.A*E.sF2*E.sX2 ≤ E.kstar*E.sX2 := mul_le_mul_of_nonneg_right b h2.le
    have h6 : E.A*(E.A*E.sF2*E.sX2) ≤ E.A*(E.sF2/E.kstar+E.kstar*E.sX2) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0.le
    linarith

end Dealer

section Class

variable {K : ℕ}

/-- The equilibria at spacing `Δ`: primitives `(A, σ_F², σ_ξ², ā)`, memories `r_c + Δ s_i` with `s ∈ S`, effective
weights in `[ω_min, ω_max]`, true weights in `[v_min, v_max]`. -/
def EqClass (C : PronyClass K) (A sF2 sX2 ab vmin vmax rc Δ : ℝ) : Set (PosEq K) :=
  {E | E.A = A ∧ E.sF2 = sF2 ∧ E.sX2 = sX2 ∧ E.ab = ab ∧ (∃ s ∈ C.S, E.r = rate rc Δ s) ∧
    (∀ i, E.wt i ∈ Icc C.ωmin C.ωmax) ∧ ∀ i, E.w i ∈ Icc vmin vmax}

/-- Price records of a class of equilibria, with target `τ`. -/
def eqPriceRecords (Q : Set (PosEq K)) (τ : PosEq K → Fin K → ℝ) : Set (Member Empty K) :=
  {p | ∃ E ∈ Q, p = ⟨resetPrice E, fun e => e.elim, τ E⟩}

/-- Tagged records of a class of equilibria: prices at dates `t = 0, 1, …` and every group's flow at dates `t + 1`. -/
def eqTagRecords (Q : Set (PosEq K)) (τ : PosEq K → Fin K → ℝ) : Set (Member (Fin K) K) :=
  {p | ∃ E ∈ Q, p = ⟨resetPrice E, fun i t => resetFlow E i (t+1), τ E⟩}

/-- The same class in the notation of Revision 95b3. -/
def eqEcon (C : PronyClass K) (A sF2 sX2 ab vmin vmax rc Δ : ℝ) : Set (Econ K) :=
  {x | ∃ E ∈ EqClass C A sF2 sX2 ab vmin vmax rc Δ, x.s ∈ C.S ∧ E.r = rate rc Δ x.s ∧ x.ω = E.wt ∧ x.a = E.astar ∧
    x.κ = E.kstar ∧ x.φ = E.w}

theorem eqEcon_price {rc Δ : ℝ} {x : Econ K} {E : PosEq K}
    (h : E.r = rate rc Δ x.s ∧ x.ω = E.wt ∧ x.a = E.astar ∧ x.κ = E.kstar ∧ x.φ = E.w) : x.price rc Δ = resetPrice E :=
    by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  rw [resetPrice_resp, Econ.price, h1, h2, h3, h4]

theorem priceFamily_eq (C : PronyClass K) (A sF2 sX2 ab vmin vmax rc Δ : ℝ) (τ : Econ K → Fin K → ℝ)
    (τ' : PosEq K → Fin K → ℝ) (hτ : ∀ x E, E.r = rate rc Δ x.s → x.φ = E.w → τ x = τ' E) :
    priceFamily rc Δ (eqEcon C A sF2 sX2 ab vmin vmax rc Δ) τ =
      eqPriceRecords (EqClass C A sF2 sX2 ab vmin vmax rc Δ) τ' := by
  ext p; constructor
  · rintro ⟨x, ⟨E, hE, -, h⟩, rfl⟩
    exact ⟨E, hE, by rw [eqEcon_price h,
      hτ x E h.1 h.2.2.2.2]⟩
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨s, hs, hr⟩ := hE.2.2.2.2.1
    refine ⟨⟨s, E.wt, E.astar, E.kstar, E.w⟩, ⟨E, hE, hs, hr, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [eqEcon_price (E := E)
      ⟨hr, rfl, rfl, rfl, rfl⟩, hτ _ E hr rfl]

theorem tagFamily_eq (C : PronyClass K) (A sF2 sX2 ab vmin vmax rc Δ : ℝ) (τ : Econ K → Fin K → ℝ)
    (τ' : PosEq K → Fin K → ℝ) (hτ : ∀ x E, E.r = rate rc Δ x.s → x.φ = E.w → τ x = τ' E) :
    tagFamily rc Δ (eqEcon C A sF2 sX2 ab vmin vmax rc Δ) τ =
      eqTagRecords (EqClass C A sF2 sX2 ab vmin vmax rc Δ) τ' := by
  have key (x : Econ K) (E : PosEq K) (h : E.r = rate rc Δ x.s ∧ x.ω = E.wt ∧ x.a = E.astar ∧ x.κ = E.kstar ∧ x.φ =
      E.w) :
      (fun i => taggedFlowImpulse (x.φ i) (rate rc Δ x.s i) (x.price rc Δ)) = fun i t => resetFlow E i (t+1) := by
    funext i t
    rw [resetFlow_resp, h.1, ← h.2.2.2.2,
      eqEcon_price h]
  ext p; constructor
  · rintro ⟨x, ⟨E, hE, -, h⟩, rfl⟩
    exact ⟨E, hE, by rw [key x E h, eqEcon_price h, hτ x E h.1 h.2.2.2.2]⟩
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨s, hs, hr⟩ := hE.2.2.2.2.1
    refine ⟨⟨s, E.wt, E.astar, E.kstar, E.w⟩, ⟨E, hE, hs, hr, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [key _ E ⟨hr, rfl, rfl, rfl, rfl⟩, eqEcon_price (E := E) ⟨hr, rfl, rfl, rfl, rfl⟩, hτ _ E hr rfl]

/-- Dealer primitives that support effective parameters `(a*, κ*)` and total effective weight `W` (Theorem S3.2(iv)):
`D = 1 - κ* W/(1-a*)`, `ā = a* D`, `A = κ* D (1-a*)/(σ_F² + κ*² σ_ξ²)`. -/
noncomputable def pairD (as ks W : ℝ) : ℝ := 1-ks*W/(1-as)

/-- The dealers' risk aversion of Theorem S3.2(iv). -/
noncomputable def pairA (as ks W sF sX : ℝ) : ℝ := ks*pairD as ks W*(1-as)/(sF^2+ks^2*sX^2)

/-- The true weight that belongs to the effective weight `u` at memory `z`. -/
noncomputable def trueWeight (as ks W u z : ℝ) : ℝ := u*(pairD as ks W-z)/(pairD as ks W-as*pairD as ks W)

/-- A member of the class with given effective weights of total `W`. -/
theorem realize (C : PronyClass K) (as ks W sF sX rc Δm vmin vmax : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hsF : 0 < sF) (hsX : 0 < sX) (hΔm : Δm ≤ rc) (hwin : rc+Δm < 1) (hst : as+ks*W/(1-rc-Δm) < 1)
    (s ω : Fin K → ℝ) (hs : s ∈ C.S) (hω : ∀ i, ω i ∈ Icc C.ωmin C.ωmax) (hsum : ∑ i, ω i = W)
    (hv : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (ω i) z ∈ Icc vmin vmax) (Δ : ℝ) (hΔ : Δ ∈ Ioc 0 Δm) :
    (⟨s, ω, as, ks, fun i => trueWeight as ks W (ω i) (rate rc Δ s i)⟩ : Econ K) ∈
      eqEcon C (pairA as ks W sF sX) (sF^2) (sX^2) (as*pairD as ks W) vmin vmax rc Δ := by
  have hΔ0 : 0 < Δm := hΔ.1.trans_le hΔ.2
  have hr (i : Fin K) := rate_mem hΔ.1 hΔ.2 hΔm (C.box s hs) i
  obtain ⟨E, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ :=
      Paper1Revision88.supp_S3_2_iv_realization as ks W
    (rc+Δm) sF sX ω (rate rc Δ s) has has1 hks hW hsF hsX (by linarith) hwin (by rw [← sub_sub]; exact hst)
    (fun i => C.ωmin_pos.trans_le (hω i).1) hsum (fun i => (hr i).1) (fun i => (hr i).2)
  have eD : E.D = pairD as ks W := e1
  have ew (i : Fin K) : E.w i = trueWeight as ks W (ω i) (rate rc Δ s i) := by
    rw [e8 i, e2, eD]; rfl
  have ewt : E.wt = ω := funext e13
  refine ⟨E, ⟨?_, e5, e6, by rw [e2, eD], ⟨s, hs, e7⟩, fun i => by rw [ewt]; exact hω i, fun i => ?_⟩, hs, e7, ewt.symm,
    e11.symm, e12.symm, funext fun i => (ew i).symm⟩
  · rw [e4, eD]; rfl
  · rw [ew]
    refine hv i _ ?_
    have h1 := abs_le.mp (C.box s hs i)
    have h2 := hΔ.1; have h3 := hΔ.2
    unfold rate; constructor <;> nlinarith

/-- The setting of Corollary S8.2(ii). -/
noncomputable def eqSetting (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (as ks W sF sX rc Δm vmin vmax : ℝ) (has : 0 ≤ as) (hks : 0 < ks) (hW : 0 < W)
    (hsF : 0 < sF) (hsX : 0 < sX) (hΔm0 : 0 < Δm) (hΔm : Δm < rc) (hwin : Δm < 1-rc) (hst : as+ks*W/(1-rc-Δm) < 1)
    (hSG : sG ∈ C.S) (hSR : sR ∈ C.S) (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (hvmin : 0 < vmin) (hvle : vmin ≤ vmax)
    (hvG : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωG i) z ∈ Icc vmin vmax)
    (hvR : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωR i) z ∈ Icc vmin vmax) : DiscSetting K :=
  have has1 : as < 1 := by have : 0 < ks*W/(1-rc-Δm) := div_pos (mul_pos hks hW) (by linarith)
                           linarith
  have hsumG : ∑ i, W*ωG i = W := by rw [← Finset.mul_sum, (rules_match hG hR).1, mul_one]
  have hsumR : ∑ i, W*ωR i = W := by rw [← Finset.mul_sum, (rules_match hG hR).2.1, mul_one]
  have hA0 : 0 < pairA as ks W sF sX := by
    obtain ⟨E, hE, -⟩ := realize C as ks W sF sX rc Δm vmin vmax has has1 hks hW hsF hsX hΔm.le (by linarith) hst sG
      (fun i => W*ωG i) hSG hωG hsumG hvG Δm ⟨hΔm0, le_rfl⟩
    rw [← hE.1]; exact E.hA
  { C := C
    rc := rc
    Δm := Δm
    κm := pairA as ks W sF sX*sF^2
    κM := max (pairA as ks W sF sX*sF^2) (1/(pairA as ks W sF sX*sX^2))
    La := pairA as ks W sF sX*(sF^2/(pairA as ks W sF sX*sF^2)^2+sX^2)/
      (pairA as ks W sF sX*(pairA as ks W sF sX*sF^2*sX^2))
    vmin := vmin
    vmax := vmax
    a₀ := as
    κ₀ := ks
    W := W
    Θ := fun Δ => eqEcon C (pairA as ks W sF sX) (sF^2) (sX^2) (as*pairD as ks W) vmin vmax rc Δ
    sx := sG
    ωx := fun i => W*ωG i
    sy := sR
    ωy := fun i => W*ωR i
    φx := fun Δ i => trueWeight as ks W (W*ωG i) (rate rc Δ sG i)
    φy := fun Δ i => trueWeight as ks W (W*ωR i) (rate rc Δ sR i)
    Kpos := by omega
    κmpos := by positivity
    κle := le_max_left _ _
    Lanonneg := by positivity
    vminpos := hvmin
    vle := hvle
    Δmpos := hΔm0
    left := hΔm.le
    right := by linarith
    Wpos := hW
    stable := by rw [abs_of_nonneg has, abs_of_pos hks, ← sub_sub, ← mul_div_assoc]; exact hst
    sumx := hsumG
    sumy := hsumR
    moments := fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [(rules_match hG hR).2.2 j hj]
    mem := by
      rintro Δ - z ⟨E, ⟨c1, c2, c3, c4, -, c6, c7⟩, hs, -, h2, h3, h4, h5⟩
      have hb := kstar_band E
      rw [c1, c2, c3] at hb
      refine ⟨⟨hs, fun i => by rw [h2]; exact c6 i,
          ⟨by rw [h4]; exact hb.1, by rw [h4]; exact hb.2.trans (le_max_right _ _)⟩,
        ?_⟩, fun i => by rw [h5]; exact c7 i⟩
      rw [h3, abs_of_nonneg E.astar_nonneg]; exact E.astar_lt_one.le
    pers := by
      rintro Δ - x ⟨E, ⟨c1, c2, c3, c4, -, -, -⟩, -, -, -, h3, h4, -⟩ y
          ⟨E', ⟨c1', c2', c3', c4', -, -, -⟩, -, -, -, h3', h4', -⟩
      obtain ⟨g1, g2⟩ := D_lip E E' (c1'.trans c1.symm) (c2'.trans c2.symm) (c3'.trans c3.symm) (c4'.trans c4.symm)
      have g3 := (D_lip E' E (c1.trans c1'.symm) (c2.trans c2'.symm) (c3.trans c3'.symm) (c4.trans c4'.symm)).2
      rw [c1, c2, c3] at g1 g2
      rw [c1', c2', c3'] at g3
      rw [h3, h3', h4, h4']
      have hD := E.D_pos; have hD' := E'.D_pos
      set d₀ := pairA as ks W sF sX*(pairA as ks W sF sX*sF^2*sX^2) with hd₀
      have hd0 : 0 < d₀ := by positivity
      have hab := E.hab0
      have eab : E'.ab = E.ab := c4'.trans c4.symm
      have e1 : E'.astar-E.astar = E.ab/E.D*((E.D-E'.D)/E'.D) := by
        unfold PosEq.astar; rw [eab]; field_simp
      rw [e1, abs_mul, abs_div (E.D-E'.D), abs_of_pos hD', abs_of_nonneg (div_nonneg hab hD.le), abs_sub_comm]
      have h6 : E.ab/E.D ≤ 1 := by rw [div_le_one hD]; exact E.D_gt_ab.le
      have h7 : d₀ ≤ E'.D := by linarith [E'.hab0]
      calc E.ab/E.D*(|E'.D-E.D|/E'.D) ≤ 1*(|E'.D-E.D|/d₀) :=
            mul_le_mul h6 (div_le_div_of_nonneg_left (abs_nonneg _) hd0 h7) (by positivity) zero_le_one
        _ ≤ 1*((pairA as ks W sF sX*(sF^2/(pairA as ks W sF sX*sF^2)^2+sX^2) * |E'.kstar-E.kstar|)/d₀) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right g1 hd0.le) zero_le_one
        _ = _ := by ring
    memx := fun Δ hΔ => realize C as ks W sF sX rc Δm vmin vmax has has1 hks hW hsF hsX hΔm.le (by linarith) hst sG
      (fun i => W*ωG i) hSG hωG hsumG hvG Δ hΔ
    memy := fun Δ hΔ => realize C as ks W sF sX rc Δm vmin vmax has has1 hks hW hsF hsX hΔm.le (by linarith) hst sR
      (fun i => W*ωR i) hSR hωR hsumR hvR Δ hΔ }

/-- **Corollary S8.2(ii), weights.** Dealer primitives `A, σ_F², σ_ξ², ā` as in Theorem S3.2(iv), so that the Gauss and
Gauss-Radau pair of total effective weight `W` belongs to the class. The observer knows the primitives, not `D` or the
impact. The accuracy is below half the largest difference of the true weights of the two equilibria, at every spacing.
Then, with `N_p, N_t` the least numbers of reset experiments in equilibrium, without and with tags, that recover all
true weights over the class: `c ≤ N_t ≤ A'`, `c Δ^{-(4K-2)} ≤ N_p ≤ A' Δ^{-(4K-2)}` and the same for `N_p/N_t`. -/
theorem supp_S8_2_ii_weights (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (as ks W sF sX rc Δm vmin vmax : ℝ) (has : 0 ≤ as) (hks : 0 < ks) (hW : 0 < W)
    (hsF : 0 < sF) (hsX : 0 < sX) (hΔm0 : 0 < Δm) (hΔm : Δm < rc) (hwin : Δm < 1-rc) (hst : as+ks*W/(1-rc-Δm) < 1)
    (hSG : sG ∈ C.S) (hSR : sR ∈ C.S) (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (hvmin : 0 < vmin) (hvle : vmin ≤ vmax)
    (hvG : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωG i) z ∈ Icc vmin vmax)
    (hvR : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωR i) z ∈ Icc vmin vmax)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (tol α : ℝ) (htol : 0 < tol)
    (hgap : ∀ Δ ∈ Ioc 0 Δm, ∃ i, 2*tol < |trueWeight as ks W (W*ωG i) (rate rc Δ sG i)-
      trueWeight as ks W (W*ωR i) (rate rc Δ sR i)|) (hα : 0 < α) (hα1 : α < 1/2) :
    ∃ c > 0, ∃ A' > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      let Q := EqClass C (pairA as ks W sF sX) (sF^2) (sX^2) (as*pairD as ks W) vmin vmax rc Δ
      CountsWeights K Δ c A' (fun N => Recovers N T T' σ2 σf2 tol α (eqPriceRecords Q fun E => E.w))
        (fun N => Recovers N T T' σ2 σf2 tol α (eqTagRecords Q fun E => E.w)) := by
  let S := eqSetting hK C hG hR as ks W sF sX rc Δm vmin vmax has hks hW hsF hsX hΔm0 hΔm hwin hst hSG hSR hωG hωR hvmin
    hvle hvG hvR
  have hA0 : 0 < pairA as ks W sF sX := by
    have h := S.κmpos
    have h2 : S.κm = pairA as ks W sF sX*sF^2 := rfl
    rw [h2] at h
    exact pos_of_mul_pos_left h (by positivity)
  set d₀ : ℝ := pairA as ks W sF sX*(pairA as ks W sF sX*sF^2*sX^2) with hd₀
  have hd0 : 0 < d₀ := by positivity
  set LD : ℝ := pairA as ks W sF sX*(sF^2/(pairA as ks W sF sX*sF^2)^2+sX^2) with hLD
  have hLD0 : 0 < LD := by positivity
  have hωM : 0 ≤ C.ωmax := C.ωmin_pos.le.trans C.ωle
  set Lw : ℝ := 1/d₀+C.ωmax*((LD+1)/d₀+LD/d₀^2) with hLw
  have hLw0 : 0 < Lw := by positivity
  obtain ⟨c, hc, A', hA', h⟩ := S.weights tol (tol/Lw) htol (by positivity) (by
    rintro Δ hΔ x ⟨E, ⟨c1, c2, c3, c4, -, c6, -⟩, hs, h1, h2, h3, h4, h5⟩
      y ⟨E', ⟨c1', c2', c3', c4', -, c6', -⟩, hs', h1', h2', h3', h4', h5'⟩ hcl hκ i
    set acc := tol/Lw with hacc
    have hacc0 : 0 < acc := by positivity
    obtain ⟨g1, g2⟩ := D_lip E' E (c1.trans c1'.symm) (c2.trans c2'.symm) (c3.trans c3'.symm) (c4.trans c4'.symm)
    have g3 := (D_lip E E' (c1'.trans c1.symm) (c2'.trans c2.symm) (c3'.trans c3.symm) (c4'.trans c4.symm)).2
    rw [c1', c2', c3'] at g1 g2
    rw [c1, c2, c3] at g3
    rw [h4, h4'] at hκ
    have eab : E'.ab = E.ab := c4'.trans c4.symm
    rw [eab] at g2
    have hDD : |E.D-E'.D| ≤ LD*acc := g1.trans (mul_le_mul_of_nonneg_left hκ hLD0.le)
    have hΔ1 : Δ ≤ 1 := (S.spacing hΔ).2.2
    have hrr : |E.r i-E'.r i| ≤ acc := by
      rw [h1, h1']; unfold rate
      rw [show rc+Δ*x.s i-(rc+Δ*y.s i) = Δ*(x.s i-y.s i) by ring, abs_mul, abs_of_pos hΔ.1]
      calc Δ * |x.s i-y.s i| ≤ 1*acc := mul_le_mul hΔ1 (hcl i).1 (abs_nonneg _) zero_le_one
        _ = acc := one_mul _
    have hww : |E.wt i-E'.wt i| ≤ acc := by have := (hcl i).2; rwa [h2, h2'] at this
    have q1 : 0 < E.D-E.ab := hd0.trans_le g3
    have q2 : 0 < E'.D-E.ab := hd0.trans_le g2
    have n1 : 0 < E.D-E.r i := sub_pos.mpr (E.hDr i)
    have n2 : E.D-E.r i ≤ 1 := by linarith [E.D_le_one, E.hr0 i]
    have n3 : 0 < E'.D-E'.r i := sub_pos.mpr (E'.hDr i)
    have n4 : E'.D-E'.r i ≤ 1 := by linarith [E'.D_le_one, E'.hr0 i]
    show |x.φ i-y.φ i| ≤ tol
    rw [h5, h5', wt_inv E i, wt_inv E' i, eab]
    have e1 : E.wt i*(E.D-E.r i)/(E.D-E.ab)-E'.wt i*(E'.D-E'.r i)/(E'.D-E.ab) =
        (E.wt i-E'.wt i)*((E.D-E.r i)/(E.D-E.ab))+E'.wt i*(((E.D-E'.D)-(E.r i-E'.r i))/(E.D-E.ab)-
          (E'.D-E'.r i)*((E.D-E'.D)/((E.D-E.ab)*(E'.D-E.ab)))) := by field_simp; ring
    rw [e1]
    have t1 : |(E.wt i-E'.wt i)*((E.D-E.r i)/(E.D-E.ab))| ≤ acc*(1/d₀) := by
      rw [abs_mul, abs_of_pos (div_pos n1 q1)]
      exact mul_le_mul hww (div_le_div₀ zero_le_one n2 hd0 g3) (by positivity) hacc0.le
    have t2 : |((E.D-E'.D)-(E.r i-E'.r i))/(E.D-E.ab)| ≤ (LD*acc+acc)/d₀ := by
      rw [abs_div, abs_of_pos q1]
      exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hDD hrr)) hd0 g3
    have t3 : |(E'.D-E'.r i)*((E.D-E'.D)/((E.D-E.ab)*(E'.D-E.ab)))| ≤ 1*(LD*acc/d₀^2) := by
      rw [abs_mul, abs_of_pos n3, abs_div, abs_of_pos (mul_pos q1 q2)]
      exact mul_le_mul n4 (div_le_div₀ (by positivity) hDD (by positivity) (by
        rw [pow_two]; exact mul_le_mul g3 g2 hd0.le q1.le)) (by positivity) zero_le_one
    have hwt' : |E'.wt i| ≤ C.ωmax := by rw [abs_of_pos (E'.wt_pos i)]; exact (c6' i).2
    calc _ ≤ acc*(1/d₀)+C.ωmax*((LD*acc+acc)/d₀+1*(LD*acc/d₀^2)) := by
          refine (abs_add_le _ _).trans (add_le_add t1 ?_)
          rw [abs_mul]
          exact mul_le_mul hwt' ((abs_sub _ _).trans (add_le_add t2 t3)) (abs_nonneg _) hωM
      _ = Lw*acc := by rw [hLw]; ring
      _ = tol := by rw [hacc]; field_simp) hgap α hα hα1 σ2 σf2 hσ hσf
  refine ⟨c, hc, A', hA', fun Δ hΔ0 hΔ1 T T' hT hT' => ?_⟩
  have := h Δ ⟨hΔ0, hΔ1⟩ T T' hT hT'
  rw [show priceFamily S.rc Δ (S.Θ Δ) (fun x => x.φ) = _ from
      priceFamily_eq C _ _ _ _ vmin vmax rc Δ (fun x => x.φ) (fun E => E.w) (fun x E _ h => h),
    show tagFamily S.rc Δ (S.Θ Δ) (fun x => x.φ) = _ from
      tagFamily_eq C _ _ _ _ vmin vmax rc Δ (fun x => x.φ) (fun E => E.w) (fun x E _ h => h)] at this
  exact this

/-- **Corollary S8.2(ii), memory rates** at accuracy `c₀ Δη`, with `c₀` as in Theorem S5.3(ii):
`c Δ^{-2} ≤ N_t ≤ A' Δ^{-2}`, `c Δ^{-(4K-2)} ≤ N_p ≤ A' Δ^{-(4K-2)}`, `c Δ^{-(4K-4)} ≤ N_p/N_t ≤ A' Δ^{-(4K-4)}`. -/
theorem supp_S8_2_ii_rates (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (as ks W sF sX rc Δm vmin vmax : ℝ) (has : 0 ≤ as) (hks : 0 < ks) (hW : 0 < W)
    (hsF : 0 < sF) (hsX : 0 < sX) (hΔm0 : 0 < Δm) (hΔm : Δm < rc) (hwin : Δm < 1-rc) (hst : as+ks*W/(1-rc-Δm) < 1)
    (hSG : sG ∈ C.S) (hSR : sR ∈ C.S) (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (hvmin : 0 < vmin) (hvle : vmin ≤ vmax)
    (hvG : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωG i) z ∈ Icc vmin vmax)
    (hvR : ∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωR i) z ∈ Icc vmin vmax)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (c₀ α : ℝ) (hc₀ : 0 < c₀) (sc : Fin K → ℝ) (ϱ : ℝ)
    (hball : {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ C.S) (hϱ : c₀ < ϱ) (hgap : ∃ i, 2*c₀ < |sG i-sR i|)
    (hα : 0 < α) (hα1 : α < 1/2) :
    ∃ c > 0, ∃ A' > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      let Q := EqClass C (pairA as ks W sF sX) (sF^2) (sX^2) (as*pairD as ks W) vmin vmax rc Δ
      CountsRates K Δ c A' (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (eqPriceRecords Q fun E => E.r))
        (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (eqTagRecords Q fun E => E.r)) := by
  let S := eqSetting hK C hG hR as ks W sF sX rc Δm vmin vmax has hks hW hsF hsX hΔm0 hΔm hwin hst hSG hSR hωG hωR hvmin
    hvle hvG hvR
  have has1 : as < 1 := by
    have : 0 < ks*W/(1-rc-Δm) := div_pos (mul_pos hks hW) (by linarith)
    linarith
  obtain ⟨s, hs, s', hs', i, hi⟩ := ball_points (by omega) C.S sc ϱ c₀ hc₀ hϱ hball
  have hmem (z : Fin K → ℝ) (hz : z ∈ C.S) (Δ : ℝ) (hΔ : Δ ∈ Ioc 0 S.Δm) :=
      realize C as ks W sF sX rc Δm vmin vmax has has1
    hks hW hsF hsX hΔm.le (by linarith) hst z (fun i => W*ωG i) hz hωG S.sumx hvG Δ hΔ
  have hDa : 0 < pairD as ks W-as*pairD as ks W := by
    obtain ⟨E, hE, -⟩ := hmem s hs Δm ⟨hΔm0, le_rfl⟩
    obtain ⟨E', e1, e2, -⟩ := Paper1Revision88.supp_S3_2_iv_realization as ks W (rc+Δm) sF sX (fun i => W*ωG i)
      (rate rc Δm s) has has1 hks hW hsF hsX (by linarith) (by linarith) (by rw [← sub_sub]; exact hst)
      (fun i => mul_pos hW (hG.pos i)) S.sumx (fun i => (rate_mem hΔm0 le_rfl hΔm.le (C.box s hs) i).1)
      (fun i => (rate_mem hΔm0 le_rfl hΔm.le (C.box s hs) i).2)
    have h1 : E'.D = pairD as ks W := e1
    have h2 := E'.D_gt_ab
    rw [e2, h1] at h2
    linarith
  set d := pairD as ks W-as*pairD as ks W with hd
  obtain ⟨c, hc, A', hA', h⟩ := S.memories c₀ hc₀ hgap s s' (fun i => W*ωG i)
    (fun Δ i => trueWeight as ks W (W*ωG i) (rate rc Δ s i)) (fun Δ i => trueWeight as ks W (W*ωG i) (rate rc Δ s' i))
    (2*C.ωmax/d) (by have := C.ωmin_pos.le.trans C.ωle; positivity) S.sumx (hmem s hs) (hmem s' hs') (fun Δ hΔ i => by
      unfold trueWeight rate
      rw [← hd, show W*ωG i*(pairD as ks W-(rc+Δ*s i))/d-W*ωG i*(pairD as ks W-(rc+Δ*s' i))/d =
        W*ωG i/d*(Δ*(s' i-s i)) by ring, abs_mul, abs_mul, abs_of_pos hΔ.1,
            abs_of_pos (div_pos (mul_pos hW (hG.pos i)) hDa)]
      have h1 := abs_le.mp (C.box s hs i); have h2 := abs_le.mp (C.box s' hs' i)
      have h3 : |s' i-s i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc W*ωG i/d*(Δ * |s' i-s i|) ≤ C.ωmax/d*(Δ*2) := mul_le_mul (div_le_div_of_nonneg_right (hωG i).2 hDa.le)
            (mul_le_mul_of_nonneg_left h3 hΔ.1.le) (mul_nonneg hΔ.1.le (abs_nonneg _))
            (div_nonneg (C.ωmin_pos.le.trans C.ωle) hDa.le)
        _ = _ := by ring) i hi α hα hα1 σ2 σf2 hσ hσf
  refine ⟨c, hc, A', hA', fun Δ hΔ0 hΔ1 T T' hT hT' => ?_⟩
  have := h Δ ⟨hΔ0, hΔ1⟩ T T' hT hT'
  rw [show priceFamily S.rc Δ (S.Θ Δ) (fun x => rate S.rc Δ x.s) = _ from
      priceFamily_eq C _ _ _ _ vmin vmax rc Δ (fun x => rate rc Δ x.s) (fun E => E.r) (fun x E h _ => h.symm),
    show tagFamily S.rc Δ (S.Θ Δ) (fun x => rate S.rc Δ x.s) = _ from
      tagFamily_eq C _ _ _ _ vmin vmax rc Δ (fun x => rate rc Δ x.s) (fun E => E.r) (fun x E h _ => h.symm)] at this
  exact this

end Class

end Paper1Revision95B
