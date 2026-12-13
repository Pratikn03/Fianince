import PublicationRevision48c
import PublicationRevision95a13
import PublicationRevision95a15
import PublicationRevision95a16

/-!
# Paper 1, Revision 95a17: Supplement Theorem S13.2 (recovery within a shrinking cluster of linear rules)

The class `shapeClass` is the printed `𝒵`, a compact set of ordered, separated rescaled types and weights. The kernel of
`z = (s, w)` is `k_m = ∑ w_i g_m(θ_c + Δ s_i)`, the response `loopResponse` is the closed loop with that kernel, the
record is `resetRecord N (L + 1)`, and an exact minimum-distance estimator (`IsMinDistance`) is any map into the class
that minimizes the Euclidean distance between the averaged response `υ̂_0, …, υ̂_L` and the response of the model.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision41 CurrentMM

/-- The class `𝒵` of Theorem S13.2. -/
def shapeClass (K : ℕ) (γ ωmin ωmax : ℝ) : Set (PronyParam K) :=
  {z | (∀ i, z.1 i ∈ Icc (-1) 1) ∧ (∀ i j : Fin K, (i:ℕ)+1 = j → γ ≤ z.1 j-z.1 i) ∧ ∀ i, z.2 i ∈ Icc ωmin ωmax}

section ClassFacts

variable {K : ℕ} {γ ωmin ωmax : ℝ}

theorem shapeClass_sep (hγ : 0 < γ) {z : PronyParam K} (hz : z ∈ shapeClass K γ ωmin ωmax) (i j : Fin K) (hij : i < j) :
    γ ≤ z.1 j-z.1 i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hij' : i < j := hij
  induction j, hij' using Nat.le_induction with
  | base => exact hz.2.1 ⟨i, hi⟩ ⟨i+1, hj⟩ rfl
  | succ j h ih =>
    have h1 := ih (by omega) (Fin.mk_lt_mk.mpr h)
    have h2 := hz.2.1 ⟨j, by omega⟩ ⟨j+1, hj⟩ rfl
    linarith

theorem shapeClass_compact : IsCompact (shapeClass K γ ωmin ωmax) := by
  have hbox : IsCompact ((Set.univ.pi fun _ : Fin K => Icc (-1:ℝ) 1) ×ˢ (Set.univ.pi fun _ : Fin K => Icc ωmin ωmax)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hclosed : IsClosed {z : PronyParam K | ∀ i j : Fin K, (i:ℕ)+1 = j → γ ≤ z.1 j-z.1 i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have e : shapeClass K γ ωmin ωmax = ((Set.univ.pi fun _ : Fin K => Icc (-1:ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin K => Icc ωmin ωmax)) ∩ {z : PronyParam K | ∀ i j : Fin K, (i:ℕ)+1 = j → γ ≤ z.1 j-z.1 i}
          := by
    ext z; simp only [shapeClass, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        true_implies]
    tauto
  rw [e]; exact hbox.inter_right hclosed

/-- **The moment map has a Lipschitz inverse on the class.** -/
theorem momentMap_lower (hγ : 0 < γ) (hωmin : 0 < ωmin) :
    ∃ c > 0, ∀ z ∈ shapeClass K γ ωmin ωmax, ∀ z' ∈ shapeClass K γ ωmin ωmax,
      c*dist z z' ≤ dist (momentMap K z) (momentMap K z') := by
  set Q := shapeClass K γ ωmin ωmax
  have hmono (z : PronyParam K) (hz : z ∈ Q) : StrictMono z.1 := fun i j hij => by
    have := shapeClass_sep hγ hz i j hij; linarith
  have hinj : ∀ z ∈ Q, Function.Injective (fderiv ℝ (momentMap K) z) := fun z hz =>
    p1_momentMap_fderiv_injective z (hmono z hz).injective fun i => (hωmin.trans_le (hz.2.2 i).1).ne'
  have hdim : Module.finrank ℝ (PronyParam K) = Module.finrank ℝ (Fin (2*K) → ℝ) := by
    simp [Module.finrank_prod, two_mul]
  obtain ⟨ρ₀, hρ₀, L, hL, hinv⟩ := p1_uniform_local_inverse (p1_momentMap_contDiff K) hdim shapeClass_compact hinj
  obtain ⟨R, hR⟩ := (shapeClass_compact (K := K) (γ := γ) (ωmin := ωmin) (ωmax := ωmax)).isBounded.exists_norm_le
  set d₀ := min ρ₀ (min (γ/(4*L)) (ωmin/(2*L))) with hd₀
  have hd₀p : 0 < d₀ := by positivity
  set R' := max R 1 with hR'
  have hR'p : 0 < R' := lt_max_of_lt_right one_pos
  refine ⟨min (1/L) (d₀/(2*R')), by positivity, fun z hz z' hz' => ?_⟩
  set D := dist (momentMap K z) (momentMap K z') with hD
  have hD0 : 0 ≤ D := dist_nonneg
  rcases le_total D d₀ with h | h
  · obtain ⟨x, hx, hfx⟩ := hinv z hz (momentMap K z') (by rw [dist_comm]; exact h.trans (min_le_left _ _))
    rw [dist_comm (momentMap K z'), ← hD] at hx
    have h1 : L*D ≤ γ/4 := by
      have := h.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h2 : L*D ≤ ωmin/2 := by
      have := h.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have hx1 (i : Fin K) : |x.1 i-z.1 i| ≤ L*D := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist x.1 z.1 i).trans ((le_max_left _ _).trans hx)
    have hx2 (i : Fin K) : |x.2 i-z.2 i| ≤ L*D := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist x.2 z.2 i).trans ((le_max_right _ _).trans hx)
    have hxm : StrictMono x.1 := fun i j hij => by
      have := shapeClass_sep hγ hz i j hij
      have := abs_le.mp (hx1 i); have := abs_le.mp (hx1 j); linarith
    have hxe : x = z' := p1_ordered_representation_unique x z' hxm (hmono z' hz')
      (fun i => by have := abs_le.mp (hx2 i); have := (hz.2.2 i).1; intro h0; linarith)
      (fun i => (hωmin.trans_le (hz'.2.2 i).1).ne') hfx
    rw [hxe, dist_comm] at hx
    calc _ ≤ 1/L*dist z z' := mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
      _ ≤ 1/L*(L*D) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = D := by field_simp
  · have h1 : dist z z' ≤ 2*R' := by
      calc dist z z' ≤ ‖z‖+‖z'‖ := dist_le_norm_add_norm _ _
        _ ≤ 2*R' := by linarith [(hR z hz).trans (le_max_left R 1), (hR z' hz').trans (le_max_left R 1)]
    calc _ ≤ d₀/(2*R')*(2*R') := mul_le_mul (min_le_right _ _) h1 dist_nonneg (by positivity)
      _ = d₀ := by field_simp
      _ ≤ D := h

end ClassFacts

section Kernel

/-- The kernel of `z = (s, w)` in the family `g`. -/
noncomputable def shapeKernel {K : ℕ} (g : ℕ → ℝ → ℝ) (θc Δ : ℝ) (z : PronyParam K) (m : ℕ) : ℝ :=
  ∑ i, z.2 i*g m (θc+Δ*z.1 i)

/-- The Taylor remainder of order `2K` and its slope. -/
theorem remainder_slope (g : ℝ → ℝ) (θc r : ℝ) (n : ℕ) (hr : 0 < r)
    (hg : ContDiffOn ℝ (n+2 : ℕ) g (Ioo (θc-r) (θc+r))) :
    ∃ M ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ r/2 → ∀ s s' : ℝ, |s| ≤ 1 → |s'| ≤ 1 →
      let ρ := fun u : ℝ => g (θc+u)-∑ k ∈ Finset.range (n+2), iteratedDeriv k g θc/(k.factorial:ℝ)*u^k
      |ρ (Δ*s)| ≤ M*Δ^(n+2) ∧ |ρ (Δ*s)-ρ (Δ*s')| ≤ M*Δ^(n+2)*|s-s'| := by
  set J := Ioo (θc-r) (θc+r) with hJ
  have hJo : IsOpen J := isOpen_Ioo
  have hd : ContDiffOn ℝ (n+1 : ℕ) (deriv g) J := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := ((n+1 : ℕ) : WithTop ℕ∞)) hJo).mp (by exact_mod_cast hg)
    exact this.2.2
  have hcont : ContinuousOn (iteratedDeriv (n+1) (deriv g)) J := by
    have h1 := hd.continuousOn_iteratedDerivWithin le_rfl hJo.uniqueDiffOn
    exact h1.congr fun x hx => (iteratedDerivWithin_of_isOpen hJo hx).symm
  have hsub : Icc (θc-r/2) (θc+r/2) ⊆ J := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θc ⟨by linarith, by linarith⟩)
  refine ⟨M, hM0, fun Δ hΔ hΔr s s' hs hs' => ?_⟩
  intro ρ
  have hdiff (x : ℝ) (hx : x ∈ J) : HasDerivAt g (deriv g x) x :=
    ((hg.differentiableOn (by norm_num)).differentiableAt (hJo.mem_nhds hx)).hasDerivAt
  -- the slope of the remainder is the remainder of the slope
  have hslope (t : ℝ) (ht : |t| ≤ 1) : HasDerivAt ρ (deriv g (θc+Δ*t)-
      ∑ k ∈ Finset.range (n+1), iteratedDeriv k (deriv g) θc/(k.factorial:ℝ)*(Δ*t)^k) (Δ*t) := by
    have hmem : θc+Δ*t ∈ J := by
      obtain ⟨h1, h2⟩ := abs_le.mp ht; constructor <;> nlinarith
    have h1 : HasDerivAt (fun u => g (θc+u)) (deriv g (θc+Δ*t)) (Δ*t) := by
      exact (hdiff _ hmem).comp_const_add θc (Δ*t)
    have h2 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (n+2), iteratedDeriv k g θc/(k.factorial:ℝ)*u^k)
        (∑ k ∈ Finset.range (n+2), iteratedDeriv k g θc/(k.factorial:ℝ)*((k:ℝ)*(Δ*t)^(k-1))) (Δ*t) :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k (Δ*t)).const_mul _
    refine (h1.sub h2).congr_deriv ?_
    congr 1
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel, iteratedDeriv_succ', Nat.factorial_succ]
    have : ((k.factorial:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    push_cast; field_simp
  have hbound (t : ℝ) (ht : |t| ≤ 1) : |deriv g (θc+Δ*t)-
      ∑ k ∈ Finset.range (n+1), iteratedDeriv k (deriv g) θc/(k.factorial:ℝ)*(Δ*t)^k| ≤ M*Δ^(n+1) := by
    have hsub2 : Icc (θc-Δ) (θc+Δ) ⊆ Icc (θc-r/2) (θc+r/2) := Icc_subset_Icc (by linarith) (by linarith)
    have h1 := taylor_center (deriv g) θc Δ M n hΔ (by exact_mod_cast hd.mono (hsub2.trans hsub))
      (fun θ hθ => hM θ (hsub2 (Ioo_subset_Icc_self hθ))) t ht
    refine h1.trans ?_
    have : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    exact div_le_self (by positivity) this
  have hLip (t t' : ℝ) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) : |ρ (Δ*t)-ρ (Δ*t')| ≤ M*Δ^(n+2)*|t-t'| := by
    have h1 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => ρ (Δ*t))
      (f' := fun t => (deriv g (θc+Δ*t)-
        ∑ k ∈ Finset.range (n+1), iteratedDeriv k (deriv g) θc/(k.factorial:ℝ)*(Δ*t)^k)*Δ) (C := M*Δ^(n+1)*Δ)
      (fun t ht => by
        have h2 := (hslope t (abs_le.mpr ht)).comp t ((hasDerivAt_id' t).const_mul Δ)
        rw [mul_one] at h2; exact h2.hasDerivWithinAt)
      (fun t ht => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hΔ.le]
        exact mul_le_mul_of_nonneg_right (hbound t (abs_le.mpr ht)) hΔ.le) (abs_le.mp ht') (abs_le.mp ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    calc _ ≤ M*Δ^(n+1)*Δ*|t-t'| := h1
      _ = _ := by ring
  refine ⟨?_, hLip s s' hs hs'⟩
  have h0 : ρ (Δ*0) = 0 := by
    simp only [ρ, mul_zero, add_zero]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]]
    simp
  have h1 := hLip s 0 hs (by simp)
  rw [h0, sub_zero, sub_zero] at h1
  exact h1.trans (mul_le_of_le_one_right (by positivity) hs)

/-- **The kernel determines the parameters at rate `Δ^{2K-1}`.** Some recorded kernel value separates two members of the
class by at least `c Δ^{2K-1}` times their distance. -/
theorem shapeKernel_lower {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (g : ℕ → ℝ → ℝ) (θc r γ ωmin ωmax : ℝ) (hr : 0 < r)
    (hγ : 0 < γ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax)
    (hg : ∀ m < L, ContDiffOn ℝ (2*K : ℕ) (g m) (Ioo (θc-r) (θc+r)))
    (hind : LinearIndependent ℝ fun (j : Fin (2*K)) (m : Fin L) => iteratedDeriv (j:ℕ) (g m) θc) :
    ∃ Δ₀ > 0, ∃ c > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → ∀ z ∈ shapeClass K γ ωmin ωmax, ∀ z' ∈ shapeClass K γ ωmin ωmax,
      ∃ m < L, c*Δ^(2*K-1)*dist z z' ≤ |shapeKernel g θc Δ z m-shapeKernel g θc Δ z' m| := by
  obtain ⟨n, hn⟩ : ∃ n, 2*K = n+2 := ⟨2*K-2, by omega⟩
  obtain ⟨cF, hcF, hF⟩ := momentMap_lower (K := K) (ωmax := ωmax) hγ hωmin
  -- the remainders of all recorded kernel values
  have hrem : ∃ M ≥ 0, ∀ m < L, ∀ Δ : ℝ, 0 < Δ → Δ ≤ r/2 → ∀ s s' : ℝ, |s| ≤ 1 → |s'| ≤ 1 →
      let ρ := fun u : ℝ => g m (θc+u)-∑ k ∈ Finset.range (n+2), iteratedDeriv k (g m) θc/(k.factorial:ℝ)*u^k
      |ρ (Δ*s)| ≤ M*Δ^(n+2) ∧ |ρ (Δ*s)-ρ (Δ*s')| ≤ M*Δ^(n+2)*|s-s'| := by
    have h1 (m : Fin L) := remainder_slope (g m) θc r n hr (by have := hg m m.2; rwa [hn] at this)
    choose M hM0 hM using h1
    refine ⟨∑ m, M m, Finset.sum_nonneg fun m _ => hM0 m, fun m hm Δ hΔ hΔr s s' hs hs' => ?_⟩
    obtain ⟨h2, h3⟩ := hM ⟨m, hm⟩ Δ hΔ hΔr s s' hs hs'
    have h4 : M ⟨m, hm⟩ ≤ ∑ m, M m := Finset.single_le_sum (fun m _ => hM0 m) (Finset.mem_univ _)
    exact ⟨h2.trans (by gcongr), h3.trans (by gcongr)⟩
  obtain ⟨M, hM0, hM⟩ := hrem
  -- the linear map of the derivative vectors
  let T : (Fin (2*K) → ℝ) →ₗ[ℝ] (Fin L → ℝ) := Fintype.linearCombination ℝ fun j (m : Fin L) => iteratedDeriv (j:ℕ)
      (g m) θc
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (linearIndependent_iff_injective_fintypeLinearCombination (R := ℝ)).mp hind
  obtain ⟨κT, hκT, hanti⟩ := T.exists_antilipschitzWith hT
  have hκT' : (0:ℝ) < κT := hκT
  have hfact : (0:ℝ) < ((2*K-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  set c₁ := cF/(κT*((2*K-1).factorial:ℝ)) with hc₁
  have hc₁p : 0 < c₁ := by positivity
  have hωmax : 0 < ωmax := hωmin.trans_le hωle
  set M₂ := K*(1+ωmax)*M with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨min (min 1 (r/2)) (c₁/(2*(M₂+1))), by positivity, c₁/2, by positivity, fun Δ hΔ hΔ₀ z hz z' hz' => ?_⟩
  obtain ⟨h12, hΔ3⟩ := le_min_iff.mp hΔ₀
  obtain ⟨hΔ1, hΔ2⟩ := le_min_iff.mp h12
  set D := dist z z' with hDd
  have hD0 : 0 ≤ D := dist_nonneg
  have hzs (i : Fin K) : |z.1 i| ≤ 1 := abs_le.mpr (hz.1 i)
  have hzs' (i : Fin K) : |z'.1 i| ≤ 1 := abs_le.mpr (hz'.1 i)
  have hd1 (i : Fin K) : |z.1 i-z'.1 i| ≤ D := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist z.1 z'.1 i).trans (le_max_left _ _)
  have hd2 (i : Fin K) : |z.2 i-z'.2 i| ≤ D := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist z.2 z'.2 i).trans (le_max_right _ _)
  -- the rescaled moment differences
  let τ : Fin (2*K) → ℝ := fun j => Δ^(j:ℕ)/((j:ℕ).factorial:ℝ)*(momentMap K z j-momentMap K z' j)
  let Rm : Fin L → ℝ := fun m => ∑ i, (z.2 i*(g m (θc+Δ*z.1 i)-
      ∑ k ∈ Finset.range (n+2), iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*z.1 i)^k)-
    z'.2 i*(g m (θc+Δ*z'.1 i)-∑ k ∈ Finset.range (n+2), iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*z'.1 i)^k))
  have hdecomp (m : Fin L) : shapeKernel g θc Δ z m-shapeKernel g θc Δ z' m = T τ m+Rm m := by
    have hpoly (x : PronyParam K) : ∑ i, x.2 i*∑ k ∈ Finset.range (n+2),
        iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*x.1 i)^k =
        ∑ j : Fin (2*K), Δ^(j:ℕ)/((j:ℕ).factorial:ℝ)*momentMap K x j*iteratedDeriv (j:ℕ) (g m) θc := by
      rw [← hn]
      have e0 (i : Fin K) := Fin.sum_univ_eq_sum_range
        (fun k => iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*x.1 i)^k) (2*K)
      simp only [← e0, momentMap, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    have e1 : T τ m = ∑ j : Fin (2*K), Δ^(j:ℕ)/((j:ℕ).factorial:ℝ)*momentMap K z j*iteratedDeriv (j:ℕ) (g m) θc-
        ∑ j : Fin (2*K), Δ^(j:ℕ)/((j:ℕ).factorial:ℝ)*momentMap K z' j*iteratedDeriv (j:ℕ) (g m) θc := by
      simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, τ]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, ← hpoly, ← hpoly]
    simp only [Rm, shapeKernel, mul_sub, Finset.sum_sub_distrib]; ring
  have hRm (m : Fin L) : |Rm m| ≤ M₂*Δ^(2*K)*D := by
    calc |Rm m| ≤ ∑ _i : Fin K, (1+ωmax)*M*Δ^(2*K)*D := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          obtain ⟨h1, h2⟩ := hM m m.2 Δ hΔ hΔ2 (z.1 i) (z'.1 i) (hzs i) (hzs' i)
          simp only at h1 h2
          rw [← hn] at h1 h2 ⊢
          set x := g m (θc+Δ*z.1 i)-∑ k ∈ Finset.range (2*K), iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*z.1 i)^k
          set x' := g m (θc+Δ*z'.1 i)-∑ k ∈ Finset.range (2*K), iteratedDeriv k (g m) θc/(k.factorial:ℝ)*(Δ*z'.1 i)^k
          rw [show z.2 i*x-z'.2 i*x' = (z.2 i-z'.2 i)*x+z'.2 i*(x-x') by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (hωmin.trans_le (hz'.2.2 i).1)]
          have h3 : |z.2 i-z'.2 i| * |x| ≤ D*(M*Δ^(2*K)) := mul_le_mul (hd2 i) h1 (abs_nonneg _) hD0
          have h4 : z'.2 i*|x-x'| ≤ ωmax*(M*Δ^(2*K)*D) :=
            mul_le_mul (hz'.2.2 i).2 (h2.trans (mul_le_mul_of_nonneg_left (hd1 i) (by positivity))) (abs_nonneg _)
                hωmax.le
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM₂]; ring
  -- the lower bound on the main term
  have hτlow : Δ^(2*K-1)/((2*K-1).factorial:ℝ)*(cF*D) ≤ ‖τ‖ := by
    have h1 := hF z hz z' hz'
    have h2 : dist (momentMap K z) (momentMap K z') ≤ ((2*K-1).factorial:ℝ)/Δ^(2*K-1)*‖τ‖ := by
      rw [dist_pi_le_iff (by positivity)]
      intro j
      rw [Real.dist_eq]
      have h3 : |τ j| ≤ ‖τ‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm τ j
      have hj : (j:ℕ) ≤ 2*K-1 := by have := j.2; omega
      have hjf : (0:ℝ) < ((j:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
      have h4 : |momentMap K z j-momentMap K z' j| = ((j:ℕ).factorial:ℝ)/Δ^(j:ℕ)*|τ j| := by
        simp only [τ]; rw [abs_mul, abs_of_pos (by positivity : 0 < Δ^(j:ℕ)/((j:ℕ).factorial:ℝ))]; field_simp
      rw [h4]
      refine mul_le_mul (div_le_div₀ hfact.le ?_ (by positivity) (pow_le_pow_of_le_one hΔ.le hΔ1 hj)) h3 (abs_nonneg _)
        (by positivity)
      exact_mod_cast Nat.factorial_le hj
    have h5 := h1.trans h2
    have hDJ : 0 < Δ^(2*K-1) := pow_pos hΔ _
    calc _ ≤ Δ^(2*K-1)/((2*K-1).factorial:ℝ)*(((2*K-1).factorial:ℝ)/Δ^(2*K-1)*‖τ‖) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = ‖τ‖ := by field_simp
  have hTτ : ‖τ‖ ≤ κT*‖T τ‖ := by
    have := hanti.le_mul_dist τ 0
    simpa using this
  have hTlow : c₁*Δ^(2*K-1)*D ≤ ‖T τ‖ := by
    have h1 := hτlow.trans hTτ
    calc c₁*Δ^(2*K-1)*D = 1/κT*(Δ^(2*K-1)/((2*K-1).factorial:ℝ)*(cF*D)) := by rw [hc₁]; field_simp
      _ ≤ 1/κT*(κT*‖T τ‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖T τ‖ := by field_simp
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun m => |T τ m|) hne
  have hmnorm : ‖T τ‖ ≤ |T τ m| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun m' => by
    rw [Real.norm_eq_abs]; exact hm m' (Finset.mem_univ _)
  refine ⟨m, m.2, ?_⟩
  rw [hdecomp]
  have h6 : |T τ m|-|Rm m| ≤ |T τ m+Rm m| := by
    have := abs_sub_abs_le_abs_sub (T τ m) (-Rm m); rwa [abs_neg, sub_neg_eq_add] at this
  have h7 : M₂*Δ^(2*K)*D ≤ c₁/2*Δ^(2*K-1)*D := by
    have e1 : Δ^(2*K) = Δ*Δ^(2*K-1) := by rw [← pow_succ']; congr 1; omega
    rw [e1]
    have h8 : M₂*Δ ≤ c₁/2 := by
      rw [le_div_iff₀ (by positivity)] at hΔ3; nlinarith
    calc M₂*(Δ*Δ^(2*K-1))*D = M₂*Δ*(Δ^(2*K-1)*D) := by ring
      _ ≤ c₁/2*(Δ^(2*K-1)*D) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring
  linarith [hRm m]

end Kernel

section Response

/-- The unit-impulse response of the closed loop with kernel `k`: `υ_0 = κ`, `υ_{t+1} = a υ_t + κ ∑_{j ≤ t} k_j
υ_{t-j}`. -/
noncomputable def loopResponse (a κ : ℝ) (k : ℕ → ℝ) : ℕ → ℝ
  | 0 => κ
  | t+1 => a*loopResponse a κ k t+κ*∑ j : Fin (t+1), k j*loopResponse a κ k (t-j)

theorem loopResponse_zero (a κ : ℝ) (k : ℕ → ℝ) : loopResponse a κ k 0 = κ := by rw [loopResponse]

theorem loopResponse_step (a κ : ℝ) (k : ℕ → ℝ) (t : ℕ) : loopResponse a κ k (t+1) =
    a*loopResponse a κ k t+κ*∑ j ∈ Finset.range (t+1), k j*loopResponse a κ k (t-j) := by
  rw [loopResponse]
  rw [Fin.sum_univ_eq_sum_range (fun j => k j*loopResponse a κ k (t-j))]

/-- The response through lag `L` depends on the first `L` kernel values only. -/
theorem loopResponse_congr (a κ : ℝ) (k k' : ℕ → ℝ) (L : ℕ) (h : ∀ m < L, k m = k' m) :
    ∀ t ≤ L, loopResponse a κ k t = loopResponse a κ k' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases t with _ | t
    · rw [loopResponse_zero, loopResponse_zero]
    · rw [loopResponse_step, loopResponse_step, ih t (by omega) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [h j (by omega), ih (t-j) (by omega) (by omega)]

/-- **Deconvolution is Lipschitz on bounded kernels.** -/
theorem deconv_lipschitz (a κ A : ℝ) (hκ : κ ≠ 0) (hA : 0 ≤ A) (L : ℕ) :
    ∃ C > 0, ∀ k k' : ℕ → ℝ, (∀ m < L, |k m| ≤ A) → (∀ m < L, |k' m| ≤ A) → ∀ e : ℝ, 0 ≤ e →
      (∀ t ≤ L, |loopResponse a κ k t-loopResponse a κ k' t| ≤ e) → ∀ m < L, |k m-k' m| ≤ C*e := by
  obtain ⟨B, hB0, hB⟩ := p1_response_bound a κ A hA L
  obtain ⟨Cd, hCd, hCp⟩ := p1_deconv_perturb a κ A B hκ hA hB0 L L
  refine ⟨Cd+2*A+1, by positivity, fun k k' hk hk' e he0 hclose m hm => ?_⟩
  rcases le_total e 1 with he1 | he1
  · -- cut the kernels at `L`, which does not change the recorded responses
    let c : (ℕ → ℝ) → ℕ → ℝ := fun k m => if m < L then k m else 0
    have hc (k : ℕ → ℝ) : ∀ t ≤ L, loopResponse a κ (c k) t = loopResponse a κ k t :=
      loopResponse_congr a κ _ _ L fun m hm => by simp only [c, hm, ↓reduceIte]
    have hcA (k : ℕ → ℝ) (hk : ∀ m < L, |k m| ≤ A) (j : ℕ) : |c k j| ≤ A := by
      simp only [c]; split_ifs with h
      · exact hk j h
      · rw [abs_zero]; exact hA
    have hd (k : ℕ → ℝ) := p1_deconv_true a κ hκ (c k) (loopResponse a κ (c k)) (loopResponse_zero _ _ _)
      (loopResponse_step _ _ _)
    have h1 := hCp (loopResponse a κ (c k')) (loopResponse a κ (c k)) e he0 he1
      (fun t ht => by rw [hc k t ht, hc k' t ht]; exact hclose t ht)
      (hB (c k') _ (loopResponse_zero _ _ _) (loopResponse_step _ _ _) (hcA k' hk'))
      (fun t _ => by rw [hd]; exact hcA k' hk' t) m hm hm
    rw [hd, hd] at h1
    simp only [c, hm, ↓reduceIte] at h1
    nlinarith
  · calc |k m-k' m| ≤ |k m|+|k' m| := abs_sub _ _
      _ ≤ 2*A := by linarith [hk m hm, hk' m hm]
      _ ≤ (Cd+2*A+1)*e := by nlinarith

end Response

section Noise

/-- The law of the normalized averaged errors of the dates `0, …, L`: independent standard normal. -/
theorem averaged_errors_law (N L : ℕ) (hN : 0 < N) (υ : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (resetRecord N ((L+1:ℕ):ℕ∞) υ v).map (fun y (t : Fin (L+1)) => (tapMean y t-υ t)*(Real.sqrt N/Real.sqrt v)) =
      Measure.pi fun _ => gaussianReal 0 1 := by
  set T : ℕ∞ := ((L+1:ℕ):ℕ∞) with hT
  have hvp : (0:ℝ) < v := by positivity
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hlt (t : Fin (L+1)) : ((t:ℕ):ℕ∞) < T := by rw [hT]; exact_mod_cast t.2
  let X : Fin (L+1) → (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → ℝ := fun t y =>
    ∑ n, (Real.sqrt N*Real.sqrt v)⁻¹*(y (n, ⟨t, hlt t⟩)-υ t)
  have hX : (fun y (t : Fin (L+1)) => (tapMean y t-υ t)*(Real.sqrt N/Real.sqrt v)) = fun y t => X t y := by
    funext y t
    have hsN := Real.sqrt_pos.mpr hNp
    have hsv := Real.sqrt_pos.mpr hvp
    have hsq := Real.mul_self_sqrt hNp.le
    simp only [X, tapMean, hlt t, ↓reduceDIte, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    set S := ∑ n, y (n, ⟨(t:ℕ), hlt t⟩)
    set sN := Real.sqrt (N:ℝ)
    rw [← hsq]; field_simp
  rw [hX]
  have hXm (t : Fin (L+1)) : Measurable (X t) := by fun_prop
  have hind : iIndepFun X (resetRecord N T υ v) := by
    have h1 := blocks_second (fun (_ : Fin N) (q : {t : ℕ // (t:ℕ∞) < T}) => gaussianReal (υ q) v)
      (fun q z => ∑ n, (Real.sqrt N*Real.sqrt v)⁻¹*(z n-υ q)) fun _ => by fun_prop
    exact h1.precomp (g := fun t : Fin (L+1) => (⟨t, hlt t⟩ : {t : ℕ // (t:ℕ∞) < T})) fun t t' h => by
      simpa [Fin.ext_iff] using h
  have hlaw (t : Fin (L+1)) : (resetRecord N T υ v).map (X t) = gaussianReal 0 1 := by
    have h1 : (resetRecord N T υ v).map (fun y (n : Fin N) => y (n, ⟨t, hlt t⟩)) =
        Measure.pi fun _ : Fin N => gaussianReal (υ t) v := by
      unfold resetRecord
      rw [infinitePi_reindex (fun n : Fin N => ((n, ⟨t, hlt t⟩) : Fin N × {t : ℕ // (t:ℕ∞) < T}))
        (fun n n' h => by simpa using h), Measure.infinitePi_eq_pi]
    have h2 := linear_law (fun _ : Fin N => (Real.sqrt N*Real.sqrt v)⁻¹) (fun _ => υ t) v
    have h3 := gaussianReal_map_sub_const (μ := ∑ _n : Fin N, (Real.sqrt N*Real.sqrt v)⁻¹*υ t)
      (v := ∑ _n : Fin N, Real.toNNReal ((Real.sqrt N*Real.sqrt v)⁻¹^2)*v)
          (∑ _n : Fin N, (Real.sqrt N*Real.sqrt v)⁻¹*υ t)
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), sub_self]
        at h3
    have e1 : (∑ _n : Fin N, Real.toNNReal ((Real.sqrt N*Real.sqrt v)⁻¹^2)*v) = 1 := by
      apply NNReal.coe_injective
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [Real.coe_toNNReal _ (sq_nonneg _), inv_pow, mul_pow, Real.sq_sqrt hNp.le, Real.sq_sqrt hvp.le]; field_simp
    rw [e1] at h3
    rw [← h3]
    congr 1; funext y
    simp only [X, Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun t => (hXm t).aemeasurable).mp hind]
  congr 1; funext t; exact hlaw t

/-- The tail of a chi-square sum: `P(∑ z_i² ≥ 2(d + 2l)) ≤ e^{-l}`. -/
theorem weighted_chi_tail_std (d : ℕ) (l : ℝ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).real {z | 2*((d:ℝ)+2*l) ≤ ∑ i, z i^2} ≤ Real.exp (-l) := by
  have h := Paper1Revision48.weighted_chi_upper_tail (fun _ : Fin d => (1:ℝ)) (1/4) (d+4*l) (by norm_num)
    (fun _ => by norm_num)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_sub_distrib] at h
  have e : -(1/4:ℝ)*(d+4*l)+4*(1/4)^2*d = -l := by ring
  rw [e] at h
  refine (measureReal_mono fun z hz => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hz ⊢
  linarith

/-- With probability at least `1 - δ` the averaged responses of the dates `0, …, L` are within
`√2 √v N^{-1/2} (√(L+1) + √(2 log(1/δ)))` of the truth in Euclidean norm. -/
theorem averaged_error_norm (N L : ℕ) (hN : 0 < N) (υ : ℕ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    :
    (resetRecord N ((L+1:ℕ):ℕ∞) υ v).real {y | ¬ Real.sqrt (∑ t ∈ Finset.range (L+1), (tapMean y t-υ t)^2) ≤
      Real.sqrt 2*(Real.sqrt v/Real.sqrt N*(Real.sqrt (L+1)+Real.sqrt (2*Real.log (1/δ))))} ≤ δ := by
  have hvp : (0:ℝ) < v := by positivity
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log (1/δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  set l := Real.log (1/δ) with hl
  have h1 := weighted_chi_tail_std (L+1) l
  rw [← averaged_errors_law N L hN υ v hv] at h1
  have hmeas : Measurable fun (y : Fin N × {t : ℕ // (t:ℕ∞) < ((L+1:ℕ):ℕ∞)} → ℝ) (t : Fin (L+1)) =>
      (tapMean y t-υ t)*(Real.sqrt N/Real.sqrt v) := by
    refine Measurable.of_eval fun t => ?_
    have hlt : ((t:ℕ):ℕ∞) < ((L+1:ℕ):ℕ∞) := by exact_mod_cast t.2
    simp only [tapMean, hlt, ↓reduceDIte]; fun_prop
  rw [map_measureReal_apply hmeas (measurableSet_le measurable_const (by fun_prop))] at h1
  have hexp : Real.exp (-l) = δ := by rw [hl, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  rw [hexp] at h1
  refine (measureReal_mono fun y hy => ?_).trans h1
  simp only [Set.mem_ofPred_eq, not_le] at hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  set S := ∑ t ∈ Finset.range (L+1), (tapMean y t-υ t)^2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : ∑ t : Fin (L+1), ((tapMean y t-υ t)*(Real.sqrt N/Real.sqrt v))^2 = S*(N/v) := by
    rw [hS, ← Fin.sum_univ_eq_sum_range (fun t => (tapMean y t-υ t)^2) (L+1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by
      rw [mul_pow, div_pow, Real.sq_sqrt hNp.le, Real.sq_sqrt hvp.le]
  rw [e1]
  have h2 : 2*(v/N*(Real.sqrt (L+1)+Real.sqrt (2*l))^2) < S := by
    have h3 := pow_lt_pow_left₀ hy (by positivity) two_ne_zero
    rw [Real.sq_sqrt hS0, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hvp.le,
        Real.sq_sqrt hNp.le] at h3
    exact h3
  have h4 : (L+1:ℝ)+2*l ≤ (Real.sqrt (L+1)+Real.sqrt (2*l))^2 := by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have := mul_nonneg (Real.sqrt_nonneg ((L:ℝ)+1)) (Real.sqrt_nonneg (2*l)); linarith
  have h5 : 2*((L+1:ℝ)+2*l)*v ≤ S*N := by
    have h6 : 2*(v/N*((L+1:ℝ)+2*l)) ≤ S := le_trans (by gcongr) h2.le
    calc 2*((L+1:ℝ)+2*l)*v = 2*(v/N*((L+1:ℝ)+2*l))*N := by field_simp
      _ ≤ S*N := mul_le_mul_of_nonneg_right h6 hNp.le
  rw [← mul_div_assoc, le_div_iff₀ hvp]; push_cast; linarith

end Noise

section Main

/-- An exact minimum-distance estimator over `Z`: a map into `Z` whose response is at least as close to the averaged
response, in Euclidean norm over the dates `0, …, L`, as the response of any other member. (The sum of squared distances
to the `N` single records is minimized at the same points.) -/
def IsMinDistance {K N : ℕ} (L : ℕ) (resp : PronyParam K → ℕ → ℝ) (Z : Set (PronyParam K))
    (zh : (Fin N × {t : ℕ // (t:ℕ∞) < ((L+1:ℕ):ℕ∞)} → ℝ) → PronyParam K) : Prop :=
  ∀ y, zh y ∈ Z ∧ ∀ z ∈ Z, ∑ t ∈ Finset.range (L+1), (tapMean y t-resp (zh y) t)^2 ≤
    ∑ t ∈ Finset.range (L+1), (tapMean y t-resp z t)^2

/-- Euclidean distance of two parameter vectors `(s, w)`. -/
noncomputable def paramDist {K : ℕ} (z z' : PronyParam K) : ℝ :=
  Real.sqrt (∑ i, (z.1 i-z'.1 i)^2+∑ i, (z.2 i-z'.2 i)^2)

theorem paramDist_le {K : ℕ} (z z' : PronyParam K) : paramDist z z' ≤ Real.sqrt (2*K)*dist z z' := by
  unfold paramDist
  have hd1 (i : Fin K) : (z.1 i-z'.1 i)^2 ≤ dist z z'^2 := by
    rw [← sq_abs, ← Real.dist_eq]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_pi_dist z.1 z'.1 i).trans (le_max_left _ _)) 2
  have hd2 (i : Fin K) : (z.2 i-z'.2 i)^2 ≤ dist z z'^2 := by
    rw [← sq_abs, ← Real.dist_eq]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_pi_dist z.2 z'.2 i).trans (le_max_right _ _)) 2
  have h : ∑ i, (z.1 i-z'.1 i)^2+∑ i, (z.2 i-z'.2 i)^2 ≤ 2*K*dist z z'^2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hd1 i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hd2 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    linarith
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]

/-- **Supplement Theorem S13.2.** `g_0, …, g_{L-1}` are `C^{2K}` near `θ_c` and their derivative vectors of orders `0,
…, 2K - 1` are linearly independent at `θ_c`. Every exact minimum-distance estimator over the class recovers `(s, w)`
with the printed error bound, with probability at least `1 - δ`, for all `0 < Δ ≤ Δ₀`. -/
theorem supp_S13_2 {K L : ℕ} (hK : 2 ≤ K) (hL : 2*K ≤ L) (a κ θc γ ωmin ωmax r : ℝ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (hr : 0 < r) (g : ℕ → ℝ → ℝ)
    (hg : ∀ m < L, ContDiffOn ℝ (2*K : ℕ) (g m) (Ioo (θc-r) (θc+r)))
    (hind : LinearIndependent ℝ fun (j : Fin (2*K)) (m : Fin L) => iteratedDeriv (j:ℕ) (g m) θc) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → ∀ z ∈ shapeClass K γ ωmin ωmax, ∀ (N : ℕ) (v : ℝ≥0) (δ : ℝ), 0 < N →
      v ≠ 0 → 0 < δ → δ < 1 → ∀ zh : (Fin N × {t : ℕ // (t:ℕ∞) < ((L+1:ℕ):ℕ∞)} → ℝ) → PronyParam K,
        IsMinDistance L (fun z => loopResponse a κ (shapeKernel g θc Δ z)) (shapeClass K γ ωmin ωmax) zh →
        (resetRecord N ((L+1:ℕ):ℕ∞) (loopResponse a κ (shapeKernel g θc Δ z)) v).real {y | ¬ paramDist (zh y) z ≤
          C*Real.sqrt v*(Real.sqrt (L+1)+Real.sqrt (2*Real.log (1/δ)))*(Real.sqrt N)⁻¹*(Δ^(2*K-1))⁻¹} ≤ δ := by
  obtain ⟨Δ₁, hΔ₁, c, hc, hlow⟩ := shapeKernel_lower (by omega : 1 ≤ K) (by omega : 1 ≤ L)
      g θc r γ ωmin ωmax hr hγ hωmin hωle hg
    hind
  have hωmax : 0 < ωmax := hωmin.trans_le hωle
  -- a bound for the kernels of the class
  have hA : ∃ A ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ r/2 → ∀ z ∈ shapeClass K γ ωmin ωmax, ∀ m < L, |shapeKernel g θc Δ z m| ≤ A :=
      by
    have hsub : Icc (θc-r/2) (θc+r/2) ⊆ Ioo (θc-r) (θc+r) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 (m : Fin L) := isCompact_Icc.exists_bound_of_continuousOn ((hg m m.2).continuousOn.mono hsub)
    choose M hM using h1
    have hM0 (m : Fin L) : 0 ≤ M m := (norm_nonneg _).trans (hM m θc ⟨by linarith, by linarith⟩)
    refine ⟨K*(ωmax*∑ m, M m), mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hωmax.le (Finset.sum_nonneg fun m _ => hM0 m)),
      fun Δ hΔ hΔr z hz m hm => ?_⟩
    calc _ ≤ ∑ _i : Fin K, ωmax*∑ m, M m := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_pos (hωmin.trans_le (hz.2.2 i).1)]
          have h2 := hz.1 i
          have h3 := hM ⟨m, hm⟩ (θc+Δ*z.1 i) ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
          rw [Real.norm_eq_abs] at h3
          exact mul_le_mul (hz.2.2 i).2 (h3.trans (Finset.single_le_sum (fun m _ => hM0 m)
              (Finset.mem_univ (⟨m, hm⟩ : Fin L))))
            (abs_nonneg _) hωmax.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨A, hA0, hA⟩ := hA
  obtain ⟨Cd, hCd, hdec⟩ := deconv_lipschitz a κ A hκ.ne' hA0 L
  have hKp : (0:ℝ) < Real.sqrt (2*K) := Real.sqrt_pos.mpr (by have : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
                                                              positivity)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨min Δ₁ (r/2), by positivity, Real.sqrt (2*K)*(Cd*(2*Real.sqrt 2)/c), by positivity, ?_⟩
  intro Δ hΔ hΔ₀ z hz N v δ hN hv hδ hδ1 zh hmin
  obtain ⟨hΔa, hΔb⟩ := le_min_iff.mp hΔ₀
  set υ := fun z : PronyParam K => loopResponse a κ (shapeKernel g θc Δ z) with hυ
  refine le_trans (measureReal_mono fun y hy => ?_) (averaged_error_norm N L hN (υ z) v hv δ hδ hδ1)
  simp only [Set.mem_ofPred_eq] at hy ⊢
  intro hgood
  refine hy ?_
  set E := Real.sqrt 2*(Real.sqrt v/Real.sqrt N*(Real.sqrt (L+1)+Real.sqrt (2*Real.log (1/δ)))) with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨hmem, hopt⟩ := hmin y
  -- the two responses are close
  have hresp (t : ℕ) (ht : t ≤ L) : |υ (zh y) t-υ z t| ≤ 2*E := by
    have hone (x : ℕ → ℝ) (hx : ∑ t ∈ Finset.range (L+1), x t^2 ≤ E^2) : |x t| ≤ E := by
      refine abs_le_of_sq_le_sq (le_trans ?_ hx) hE0
      exact Finset.single_le_sum (f := fun t => x t^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have h1 : ∑ t ∈ Finset.range (L+1), (tapMean y t-υ z t)^2 ≤ E^2 := (Real.sqrt_le_left hE0).mp hgood
    have h2 := hone (fun t => tapMean y t-υ z t) h1
    have h3 := hone (fun t => tapMean y t-υ (zh y) t) ((hopt z hz).trans h1)
    have h4 := abs_sub_le (υ (zh y) t) (tapMean y t) (υ z t)
    rw [abs_sub_comm (υ (zh y) t) (tapMean y t)] at h4
    linarith
  obtain ⟨m, hm, hlow'⟩ := hlow Δ hΔ hΔa (zh y) hmem z hz
  have hker := hdec (shapeKernel g θc Δ (zh y)) (shapeKernel g θc Δ z) (hA Δ hΔ hΔb _ hmem) (hA Δ hΔ hΔb _ hz) (2*E)
    (by positivity) hresp m hm
  have hDJ : 0 < Δ^(2*K-1) := pow_pos hΔ _
  have h5 : dist (zh y) z ≤ Cd*(2*E)/(c*Δ^(2*K-1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hlow'.trans hker]
  calc paramDist (zh y) z ≤ Real.sqrt (2*K)*dist (zh y) z := paramDist_le _ _
    _ ≤ Real.sqrt (2*K)*(Cd*(2*E)/(c*Δ^(2*K-1))) := mul_le_mul_of_nonneg_left h5 hKp.le
    _ = _ := by rw [hE]; field_simp

/-- The rank condition holds for exponential memory `g_m(θ) = θ^m` (the kernel of merged weights) at every center, so
the hypotheses of Theorem S13.2 can be met for every `L ≥ 2K`. -/
theorem rank_condition_powers (n L : ℕ) (hL : n ≤ L) (θc : ℝ) :
    LinearIndependent ℝ fun (j : Fin n) (m : Fin L) => iteratedDeriv (j:ℕ) (fun θ : ℝ => θ^(m:ℕ)) θc := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨j, hj⟩ := j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := congrFun hc ⟨j, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n) (fun i _ hi => ?_) (by simp)] at h
    · have hv : iteratedDeriv j (fun θ : ℝ => θ^j) θc ≠ 0 := by
        rw [iteratedDeriv_pow]
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact_mod_cast (Nat.descFactorial_pos.mpr le_rfl).ne'
      exact (mul_eq_zero.mp h).resolve_right hv
    · rcases lt_or_gt_of_ne (fun h : (i:ℕ) = j => hi (Fin.ext h)) with hlt | hgt
      · rw [ih i hlt i.2, zero_mul]
      · rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

end Main

end Paper1Revision95A
