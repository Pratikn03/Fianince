import PublicationRevision32
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Revision 33: price-record confidence and slit-disk estimates

The price-record results identify the population quantities behind the
finite-sample constants of Revision 32. The slit-disk results establish
geometric and duality steps for Theorem 7.4.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix InnerProductSpace

namespace Paper1Revision33

open Paper1Revision29 Paper1Revision30 Paper1Revision31 Paper1Revision32

/-- Stieltjes transform of the manuscript's finite nonnegative population. -/
noncomputable def finiteStieltjes {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (z : ℝ) : ℝ := ∑ i ∈ s, w i / (z - r i)

theorem finite_stieltjes_mass_bounds {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (b μ z : ℝ) (hμ : 0 < μ) (hz : b+μ ≤ z) (hz1 : z ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    (∑ i ∈ s, w i) ≤ finiteStieltjes s w r z ∧
      finiteStieltjes s w r z ≤ (∑ i ∈ s, w i)/μ := by
  unfold finiteStieltjes
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have hs : 0 < z-r i := by linarith [(hr i hi).2]
    apply (le_div_iff₀ hs).2
    exact mul_le_of_le_one_right (hw i hi) (by linarith [(hr i hi).1])
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_left (hw i hi) hμ (by linarith [(hr i hi).2])

theorem finite_stieltjes_lipschitz {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (b μ x y : ℝ) (hμ : 0 < μ)
    (hx : b+μ ≤ x) (hy : b+μ ≤ y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ≤ b) :
    |finiteStieltjes s w r x-finiteStieltjes s w r y| ≤
      ((∑ i ∈ s, w i)/μ^2)*|x-y| := by
  unfold finiteStieltjes
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hxi : μ ≤ x-r i := by linarith [hr i hi]
  have hyi : μ ≤ y-r i := by linarith [hr i hi]
  have ha := hμ.trans_le hxi
  have hb := hμ.trans_le hyi
  have hprod : μ^2 ≤ (x-r i)*(y-r i) := by
    rw [pow_two]
    exact mul_le_mul hxi hyi hμ.le ha.le
  rw [show w i/(x-r i)-w i/(y-r i) = w i*(y-x)/((x-r i)*(y-r i)) by
    field_simp [ha.ne',hb.ne']; ring, abs_div, abs_mul, abs_of_nonneg (hw i hi),
    abs_of_pos (mul_pos ha hb), abs_sub_comm y x]
  calc
    _ ≤ (w i*|x-y|)/μ^2 :=
      div_le_div_of_nonneg_left (mul_nonneg (hw i hi) (abs_nonneg _)) (sq_pos_of_pos hμ) hprod
    _ = _ := by ring

/-- The smaller dealer branch in rationalized form. Here c is the positive
numerator after rationalization and t is the discriminant threshold. -/
noncomputable def dealerDen (a t z : ℝ) : ℝ :=
  (z-a)+Real.sqrt ((z-a)^2-t^2)

noncomputable def dealerImpact (a t c z : ℝ) : ℝ := z * (c/dealerDen a t z)

theorem dealer_impact_rationalization (u t : ℝ) (ht : 0 < t) (hu : t ≤ u) :
    u-Real.sqrt (u^2-t^2) = t^2/(u+Real.sqrt (u^2-t^2)) := by
  have hp : 0 < u+Real.sqrt (u^2-t^2) := add_pos_of_pos_of_nonneg
    (ht.trans_le hu) (Real.sqrt_nonneg _)
  apply (eq_div_iff hp.ne').2
  have hs := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hu 2))
  nlinarith only [hs]

theorem dealer_den_band (a t floor z : ℝ) (ha : 0 ≤ a) (ht : 0 < t)
    (hf : a+t < floor) (hz : z ∈ Icc floor 1) :
    t ≤ dealerDen a t z ∧ dealerDen a t z ≤ 2 := by
  have hu : t ≤ z-a := by linarith [hz.1]
  have hv := ht.le.trans hu
  have hs : Real.sqrt ((z-a)^2-t^2) ≤ z-a := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hv, sub_le_self _ (sq_nonneg _)⟩
  unfold dealerDen
  constructor <;> linarith [Real.sqrt_nonneg ((z-a)^2-t^2),hz.2]

/-- The reconstruction denominator is uniformly separated from zero on
the compact dealer branch, as a consequence of the actual impact formula. -/
theorem dealer_reconstruction_den_band (a t c floor z : ℝ) (ha : 0 ≤ a)
    (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor) (hz : z ∈ Icc floor 1) :
    c*t/2 ≤ (dealerImpact a t c z/z)*(z-a) ∧
      (dealerImpact a t c z/z)*(z-a) ≤ c/t := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hb := dealer_den_band a t floor z ha ht hf hz
  have hden : 0 < dealerDen a t z := ht.trans_le hb.1
  have hza : t ≤ z-a := by linarith [hz.1]
  have hi : dealerImpact a t c z/z = c/dealerDen a t z := by
    rw [dealerImpact, mul_comm, mul_div_cancel_right₀ _ hz0.ne']
  rw [hi]
  constructor
  · have hdiv := div_le_div_of_nonneg_left hc.le hden hb.2
    have h := mul_le_mul hdiv hza ht.le (div_nonneg hc.le hden.le)
    convert h using 1; ring
  · exact mul_le_of_le_one_right (div_nonneg hc.le hden.le) (by linarith [hz.2])
      |>.trans (div_le_div_of_nonneg_left hc.le ht hb.1)

/-- Uniformly bounded population covariance and geometrically decaying AR taps
give the omitted term in the finite Yule–Walker equations. -/
theorem population_yule_walker_tail (l : ℕ) (γ : ℤ → ℝ)
    (φ : ℕ → ℝ) (A C r : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hγ : ∀ k, |γ k| ≤ C) (hφ : ∀ j, |φ j| ≤ A*r^j)
    (heven : ∀ k, γ (-k) = γ k)
    (hrec : ∀ i : Fin l, γ ((i.val : ℤ)+1) =
      ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun i => φ i.val)
    let tail : EuclideanSpace ℝ (Fin l) :=
      WithLp.toLp 2 (fun i => ∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ)))
    lagVector l (fun k => γ (k : ℤ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k => γ (k : ℤ))) taps+tail ∧
      ‖tail‖ ≤ Real.sqrt l*(A*C*r^l/(1-r)) := by
  intro taps tail
  have hs (i : ℤ) : Summable (fun j : ℕ => φ j*γ (i-j)) :=
    ((summable_geometric_of_lt_one hr hr1).mul_left (A*C)).of_norm_bounded (fun j => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
      exact mul_le_mul (hφ j) (hγ _) (abs_nonneg _) (mul_nonneg hA (pow_nonneg hr _)))
  constructor
  · ext i
    change γ ((i.val+1 : ℕ) : ℤ) =
      (lagGram l (fun k => γ (k : ℤ))*ᵥ (fun j => φ j.val)) i +
        ∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))
    rw [Nat.cast_add, Nat.cast_one, hrec i, ← (hs (i.val : ℤ)).sum_add_tsum_nat_add l]
    congr 1
    simp only [Matrix.mulVec, dotProduct, lagGram]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => γ ((max i.val j-min i.val j : ℕ) : ℤ)*φ j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j ≤ i.val
    · rw [max_eq_left hij,min_eq_right hij,Nat.cast_sub hij,mul_comm]
    · have hji := (lt_of_not_ge hij).le
      rw [max_eq_right hji,min_eq_left hji,Nat.cast_sub hji,mul_comm]
      congr 1
      rw [← heven ((j : ℤ)-i.val)]
      congr 1
      ring
    all_goals simp only [Nat.add_comm]
  · have hcap : 0 ≤ A*C*r^l/(1-r) := by positivity
    have ht (i : Fin l) : |tail i| ≤ A*C*r^l/(1-r) := by
      have hb (j : ℕ) : ‖φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))‖ ≤ (A*C*r^l)*r^j := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc
          _ ≤ (A*r^(l+j))*C :=
            mul_le_mul (hφ _) (hγ _) (abs_nonneg _) (mul_nonneg hA (pow_nonneg hr _))
          _ = _ := by rw [pow_add]; ring
      have hsum := (summable_geometric_of_lt_one hr hr1).mul_left (A*C*r^l)
      have hc := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
      change |∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))| ≤ _
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hc).trans ((hc.tsum_le_tsum hb hsum).trans_eq ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1, div_eq_mul_inv]
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hcap)
    rw [← pow_two, ← pow_two, EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin l, (A*C*r^l/(1-r))^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
      _ = _ := by simp

/-- The finite Gram matrix used in the fit is exactly a section of the
stationary covariance and inherits the model's lower Fourier band. -/
theorem population_lag_gram_lower_band (T : ℝ) [Fact (0 < T)] (l : ℕ)
    (γ : ℤ → ℝ) (a : C(AddCircle T, ℝ)) (m M : ℝ)
    (hγ : Summable (fun k => ‖γ k‖)) (heven : ∀ k, γ (-k) = γ k)
    (ha : ∀ x, covarianceFourier T γ x = (a x : ℂ)) (hband : ∀ x, a x ∈ Icc m M)
    (x : EuclideanSpace ℝ (Fin l)) :
    m*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k => γ (k : ℤ))) x,x⟫_ℝ := by
  have hG : lagGram l (fun k => γ (k : ℤ)) = Paper1Revision27.covarianceSection l γ := by
    ext i j
    simp only [lagGram, Paper1Revision27.covarianceSection]
    by_cases h : j.val ≤ i.val
    · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h]
    · have hh := (lt_of_not_ge h).le
      rw [max_eq_right hh,min_eq_left hh,Nat.cast_sub hh,← heven ((j.val : ℤ)-i.val)]
      congr 1
      ring
  rw [hG, real_inner_comm x, Matrix.inner_toEuclideanCLM, EuclideanSpace.real_norm_sq_eq]
  exact (covariance_quadratic_spectral_bounds γ hγ a ha m M hband (fun i => x i)).1

/-- Squared modulus of the Joukowski map along a ray. -/
theorem joukowski_ray_modulus (a ρ : ℝ) (hρ : 0 < ρ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖exteriorJoukowski a ((ρ : ℂ)*u)‖^2 =
      a^2/4*(ρ^2+(ρ⁻¹)^2+2*(u^2).re) := by
  have hz : u ≠ 0 := by intro h; simp [h] at hu
  have huSq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq,hu,one_pow]
  have huInv : u⁻¹ = star u := by
    apply (mul_right_cancel₀ hz)
    rw [inv_mul_cancel₀ hz, mul_comm (star u), Complex.star_def, Complex.mul_conj, huSq, Complex.ofReal_one]
  have hnorm : Complex.normSq (star u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star,hu,one_pow]
  unfold exteriorJoukowski
  rw [mul_inv, ← Complex.ofReal_inv,huInv, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.normSq_ofReal, Complex.normSq_add]
  rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal, Complex.normSq_ofReal,huSq,hnorm]
  have hcross :
      (((ρ : ℂ)*u)*star (((ρ⁻¹ : ℝ) : ℂ)*star u)).re = (u^2).re := by
    rw [star_mul,star_star,Complex.star_def,Complex.conj_ofReal]
    have hmul : (ρ : ℂ)*((ρ⁻¹ : ℝ) : ℂ)=1 := by
      rw [← Complex.ofReal_mul,mul_inv_cancel₀ hρ.ne',Complex.ofReal_one]
    rw [show (ρ : ℂ)*u*(u*((ρ⁻¹ : ℝ) : ℂ)) =
      ((ρ : ℂ)*((ρ⁻¹ : ℝ) : ℂ))*u^2 by ring,hmul,one_mul]
  rw [show (↑ρ * u * (starRingEnd ℂ) (↑ρ⁻¹ * star u)).re = (u^2).re from hcross]
  ring

/-- The centered slit disk becomes a radial annular domain after applying
the inverse Joukowski map. This formula specifies its outer boundary. -/
noncomputable def joukowskiOuterRadius (a : ℝ) (u : ℂ) : ℝ :=
  let B := 4/a^2-2*(u^2).re
  Real.sqrt ((B+Real.sqrt (B^2-4))/2)

theorem joukowski_outer_boundary (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (u : ℂ) (hu : ‖u‖ = 1) :
    1 < joukowskiOuterRadius a u ∧
      ‖exteriorJoukowski a ((joukowskiOuterRadius a u : ℂ)*u)‖ = 1 := by
  let B := 4/a^2-2*(u^2).re
  let X := (B+Real.sqrt (B^2-4))/2
  have hunit : (u^2).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_pow, hu, one_pow]
  have hB : 2 < B := by
    have h := (lt_div_iff₀ (sq_pos_of_pos ha)).2
      (show 4*a^2 < 4 by nlinarith only [mul_pos (sub_pos.mpr ha1) (add_pos zero_lt_one ha)])
    dsimp [B]
    linarith
  have hdisc : 0 ≤ B^2-4 := by nlinarith
  have hsq := Real.sq_sqrt hdisc
  have hX : 1 < X := by dsimp [X]; linarith [Real.sqrt_nonneg (B^2-4)]
  have hpoly : X^2-B*X+1 = 0 := by dsimp [X]; nlinarith only [hsq]
  have hX0 := zero_lt_one.trans hX
  let ρ := Real.sqrt X
  have hρ : 1 < ρ := by
    change 1 < Real.sqrt X
    exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by simpa using hX)
  have hρsq : ρ^2 = X := Real.sq_sqrt hX0.le
  have hb : X+X⁻¹ = B := by
    apply (mul_right_cancel₀ hX0.ne')
    rw [add_mul,inv_mul_cancel₀ hX0.ne']
    nlinarith only [hpoly]
  refine ⟨hρ, ?_⟩
  change ‖exteriorJoukowski a ((ρ : ℂ)*u)‖ = 1
  have hc := joukowski_ray_modulus a ρ (zero_lt_one.trans hρ) u hu
  rw [inv_pow,hρsq, hb] at hc
  have he : a^2/4*(B+2*(u^2).re)=1 := by
    dsimp [B]
    field_simp [ha.ne']
    ring
  rw [he] at hc
  nlinarith only [hc, norm_nonneg (exteriorJoukowski a ((ρ : ℂ)*u))]

theorem dealer_den_lipschitz (a t floor x y : ℝ) (ha : 0 ≤ a) (ht : 0 < t)
    (hf : a+t < floor) (hx : x ∈ Icc floor 1) (hy : y ∈ Icc floor 1) :
    |dealerDen a t x-dealerDen a t y| ≤
      (1+2/Real.sqrt ((floor-a)^2-t^2))*|x-y| := by
  let g := fun z : ℝ => (z-a)^2-t^2
  let d := Real.sqrt (g floor)
  have hf0 : 0 < floor-a := by linarith
  have hg0 : 0 < g floor := by
    dsimp [g]
    nlinarith only [mul_pos (show 0 < floor-a-t by linarith)
      (show 0 < floor-a+t by linarith)]
  have hd : 0 < d := Real.sqrt_pos.2 hg0
  have hg (z : ℝ) (hz : floor ≤ z) : g floor ≤ g z :=
    sub_le_sub_right (pow_le_pow_left₀ hf0.le (by linarith) 2) _
  have hs (z : ℝ) (hz : floor ≤ z) : d ≤ Real.sqrt (g z) := Real.sqrt_le_sqrt (hg z hz)
  have hdiff : |g x-g y| ≤ 2*|x-y| := by
    rw [show g x-g y = (x-y)*(x+y-2*a) by simp [g]; ring, abs_mul,
      abs_of_nonneg (show 0 ≤ x+y-2*a by linarith [hx.1,hy.1])]
    exact (mul_le_mul_of_nonneg_left (by linarith [hx.2,hy.2] : x+y-2*a ≤ 2)
      (abs_nonneg _)).trans_eq (by ring)
  have hden : d ≤ Real.sqrt (g x)+Real.sqrt (g y) := by
    linarith [hs x hx.1,Real.sqrt_nonneg (g y)]
  have heq : |Real.sqrt (g x)-Real.sqrt (g y)| =
      |g x-g y|/(Real.sqrt (g x)+Real.sqrt (g y)) := by
    apply (eq_div_iff (hd.trans_le hden).ne').2
    rw [← abs_of_pos (hd.trans_le hden), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hg0.le.trans (hg x hx.1)),
      Real.sq_sqrt (hg0.le.trans (hg y hy.1))]
  have hroot : |Real.sqrt (g x)-Real.sqrt (g y)| ≤ 2*|x-y|/d := by
    rw [heq]
    exact div_le_div₀ (by positivity) hdiff hd hden
  change |(x-a+Real.sqrt (g x))-(y-a+Real.sqrt (g y))| ≤ (1+2/d)*|x-y|
  rw [add_sub_add_comm, sub_sub_sub_cancel_right]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl hroot).trans_eq (by ring))

theorem dealer_reconstruction_den_lipschitz (a t c floor x y : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor)
    (hx : x ∈ Icc floor 1) (hy : y ∈ Icc floor 1) :
    |(dealerImpact a t c x/x)*(x-a)-(dealerImpact a t c y/y)*(y-a)| ≤
      (c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2)*|x-y| := by
  have hform (z : ℝ) (hz : z ∈ Icc floor 1) :
      (dealerImpact a t c z/z)*(z-a) = (c*(z-a))/dealerDen a t z := by
    have hz0 : 0 < z := by linarith [hz.1]
    rw [dealerImpact, mul_comm z, mul_div_cancel_right₀ _ hz0.ne']
    ring
  rw [hform x hx,hform y hy]
  have hB : |c*(y-a)| ≤ c := by
    rw [abs_of_nonneg (mul_nonneg hc.le (by linarith [hy.1]))]
    exact mul_le_of_le_one_right hc.le (by linarith [hy.2])
  have hn : |c*(x-a)-c*(y-a)| ≤ c*|x-y| := by
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hc]
  have h := fitted_budget_ratio_error (c*(x-a)) (c*(y-a)) (dealerDen a t x) (dealerDen a t y)
    t c (c*|x-y|) ((1+2/Real.sqrt ((floor-a)^2-t^2))*|x-y|)
    ht (dealer_den_band a t floor x ha ht hf hx).1 (dealer_den_band a t floor y ha ht hf hy).1
    hB hn (dealer_den_lipschitz a t floor x y ha ht hf hx hy)
  exact h.trans_eq (by ring)

/-- The preimage of the centered disk along each exterior ray is precisely
the interval between the unit circle and the explicitly computed outer radius. -/
theorem joukowski_radial_domain (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (u : ℂ)
    (hu : ‖u‖ = 1) (ρ : ℝ) (hρ : 1 < ρ) :
    ‖exteriorJoukowski a ((ρ : ℂ)*u)‖ < 1 ↔ ρ < joukowskiOuterRadius a u := by
  have houter := joukowski_outer_boundary a ha ha1 u hu
  have hmono : StrictMonoOn (fun s : ℝ => ‖exteriorJoukowski a ((s : ℂ)*u)‖) (Ioi 1) := by
    intro x hx y hy hxy
    have hx1 : 1 < x := hx
    have hy1 : 1 < y := hy
    have hx0 := zero_lt_one.trans hx1
    have hy0 := zero_lt_one.trans hy1
    have hxy2 : 0 < y^2-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hxy) (add_pos hy0 hx0)]
    have hprod : 1 < x^2*y^2 := by
      have hh : 1 < x*y := by nlinarith only [mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1),hx1,hy1]
      rw [← mul_pow]
      nlinarith only [mul_pos (sub_pos.mpr hh) (show 0 < x*y+1 by positivity)]
    have hdiff : x^2+(x⁻¹)^2 < y^2+(y⁻¹)^2 := by
      have hpos := mul_pos hxy2 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hprod))
      rw [show (y^2-x^2)*(1-(x^2*y^2)⁻¹) =
        (y^2+(y⁻¹)^2)-(x^2+(x⁻¹)^2) by field_simp [hx0.ne',hy0.ne']; ring] at hpos
      linarith
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [joukowski_ray_modulus _ _ hx0 _ hu,joukowski_ray_modulus _ _ hy0 _ hu]
    exact mul_lt_mul_of_pos_left (add_lt_add_left hdiff _) (by positivity)
  rw [← houter.2]
  exact hmono.lt_iff_lt hρ houter.1

/-- The finite equilibrium's effective masses and autoregression. -/
noncomputable def effectiveMass {ι : Type*} (w r : ι → ℝ) (D a : ℝ) (i : ι) : ℝ :=
  w i*(D-a)/(D-r i)

noncomputable def populationTap {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (D a k : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a/D else 0)+(k/D)*(∑ i ∈ s, effectiveMass w r D a i * (r i)^j)

/-- The actual equilibrium taps are geometrically bounded uniformly in the
number and spacing of the memories. -/
theorem population_tap_geometric {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (D a k b μ : ℝ) (hD : 0 < D) (hDa : a ≤ D)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hDb : b+μ ≤ D) (hμ : 0 < μ) (hb : 0 ≤ b)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (j : ℕ) :
    |populationTap s w r D a k j| ≤
      (a/D+(k/D)*((∑ i ∈ s, w i)*(D-a)/μ))*b^j := by
  have hp (i : ι) (hi : i ∈ s) : 0 ≤ effectiveMass w r D a i := by
    exact div_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr hDa)) (by linarith [(hr i hi).2])
  have hu (i : ι) (hi : i ∈ s) : effectiveMass w r D a i ≤ w i*(D-a)/μ :=
    div_le_div_of_nonneg_left (mul_nonneg (hw i hi) (sub_nonneg.mpr hDa)) hμ
      (by linarith [(hr i hi).2])
  have ht : (∑ i ∈ s, effectiveMass w r D a i * (r i)^j) ≤
      ((∑ i ∈ s, w i)*(D-a)/μ)*b^j := by
    rw [Finset.sum_mul,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul (hu i hi) (pow_le_pow_left₀ (hr i hi).1 (hr i hi).2 _)
      (pow_nonneg (hr i hi).1 _) ((hp i hi).trans (hu i hi))
  unfold populationTap
  have hsum : 0 ≤ ∑ i ∈ s, effectiveMass w r D a i * (r i)^j :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (pow_nonneg (hr i hi).1 _)
  rw [abs_of_nonneg (add_nonneg (by split <;> positivity) (mul_nonneg (div_nonneg hk hD.le) hsum))]
  rw [add_mul, mul_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ht (div_nonneg hk hD.le))
  by_cases hj : j=0
  · simp [hj]
  · rw [ite_eq_right hj]
    positivity

/-- The Stieltjes reconstruction is the exact partial-fraction identity
for the pre-cut equilibrium, evaluated away from the memory support. -/
theorem population_reconstruction_exact {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (impact : ℝ → ℝ) (a D z : ℝ) (hD : D ≠ 0)
    (hk : impact D ≠ 0) (hDa : D-a ≠ 0)
    (hDmem : ∀ i ∈ s, D-r i ≠ 0) (hzmem : ∀ i ∈ s, z-r i ≠ 0) :
    reconstructedStieltjes a impact (populationTap s w r D a (impact D) 0) D
      (a/D/z+(impact D/D)*(finiteStieltjes s (effectiveMass w r D a) r z)) z =
      finiteStieltjes s w r z := by
  have hden : impact D/D*(D-a) ≠ 0 := mul_ne_zero (div_ne_zero hk hD) hDa
  unfold reconstructedStieltjes populationTap finiteStieltjes
  simp only [ite_true,pow_zero,mul_one,add_sub_cancel_left]
  apply (div_eq_iff hden).2
  simp_rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold effectiveMass
  field_simp [hD,hDmem i hi,hzmem i hi]
  ring

/-- The infinite AR transform sums to the effective Stieltjes transform. -/
theorem infinite_population_ar_transform {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (D a k z : ℝ) (hz : 0 < z) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i < z) :
    (∑' j : ℕ, populationTap s w r D a k j / z^(j+1)) =
      a/D/z+(k/D)*finiteStieltjes s (effectiveMass w r D a) r z := by
  let f := fun j : ℕ => if j=0 then a/D/z else 0
  let g := fun (i : ι) (j : ℕ) => (k/D)*(effectiveMass w r D a i/z)*(r i/z)^j
  have hg (i : ι) (hi : i ∈ s) : Summable (g i) :=
    (summable_geometric_of_lt_one (div_nonneg (hr i hi).1 hz.le)
      ((div_lt_one hz).2 (hr i hi).2)).mul_left _
  have hf : Summable f := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton (0 : ℕ)).subset ?_
    intro j hj
    by_contra h
    exact hj (by simp [f, show j ≠ 0 from h])
  have ht (j : ℕ) : populationTap s w r D a k j/z^(j+1) = f j+∑ i ∈ s, g i j := by
    unfold populationTap
    rw [add_div,Finset.mul_sum,Finset.sum_div]
    congr 1
    · by_cases hj : j=0 <;> simp [f,hj]
    · apply Finset.sum_congr rfl
      intro i _
      dsimp [g]
      rw [pow_succ,div_pow]
      field_simp [hz.ne']
  simp_rw [ht]
  rw [hf.tsum_add (summable_sum hg),Summable.tsum_finsetSum hg]
  have hfs : (∑' j, f j) = a/D/z := by simp [f]
  rw [hfs,finiteStieltjes,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [g]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (div_nonneg (hr i hi).1 hz.le)
    ((div_lt_one hz).2 (hr i hi).2)]
  have hzri : z-r i ≠ 0 := (sub_pos.mpr (hr i hi).2).ne'
  have hden : 1-r i/z ≠ 0 := (sub_pos.mpr ((div_lt_one hz).2 (hr i hi).2)).ne'
  field_simp [hz.ne',hzri,hden]

/-- A positive lower slope in the manuscript's class is the secant bound
needed for the certified principal-root search. -/
theorem residual_secant_of_derivative (F : ℝ → ℝ) (lo hi ν : ℝ)
    (hc : ContinuousOn F (Icc lo hi)) (hd : DifferentiableOn ℝ F (interior (Icc lo hi)))
    (hν : ∀ z ∈ interior (Icc lo hi), ν ≤ deriv F z) :
    ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → ν*(y-x) ≤ F y-F x :=
  (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv hc hd hν

/-- At positive retained feedback, the right endpoint is uniformly above
the branch root; the explicit bound uses the actual dealer and mass margins. -/
theorem finite_cut_right_endpoint_gap {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c θ b μ floor M R K : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ) (hR : R ∈ Icc floor 1)
    (hM : M ≤ ∑ i ∈ s, w i) (hM0 : 0 ≤ M)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hK : 0 < K)
    (hroot : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R = 0)
    (hLip : |(1-1+θ*dealerImpact a t c 1*finiteStieltjes s w r 1) -
      (R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R)| ≤ K*|1-R|) :
    θ*(c/2)*M/K ≤ 1-R := by
  have hOne : (1:ℝ) ∈ Icc floor 1 := ⟨hR.1.trans hR.2,le_rfl⟩
  have hb := dealer_den_band a t floor 1 ha ht hf hOne
  have hi : c/2 ≤ dealerImpact a t c 1 := by
    unfold dealerImpact
    rw [one_mul]
    exact div_le_div_of_nonneg_left hc.le (ht.trans_le hb.1) hb.2
  have hm := hM.trans (finite_stieltjes_mass_bounds s w r b μ 1 hμ (hfμ.trans hOne.1)
    le_rfl hw hr).1
  have hf1 : θ*(c/2)*M ≤ θ*dealerImpact a t c 1*finiteStieltjes s w r 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hi hθ.le) hm hM0
      (mul_nonneg hθ.le ((by positivity : 0 ≤ c/2).trans hi))
  have hf1pos : 0 ≤ θ*dealerImpact a t c 1*finiteStieltjes s w r 1 :=
    (by positivity : 0 ≤ θ*(c/2)*M).trans hf1
  rw [hroot,sub_zero,sub_self,zero_add,abs_of_nonneg hf1pos,
    abs_of_nonneg (sub_nonneg.mpr hR.2)] at hLip
  exact (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hf1.trans hLip)

/-- A genuine uniform collar at the inner circle of the radial preimage.
It stays inside the centered disk with an explicit positive clearance. -/
theorem joukowski_inner_collar (a ρ : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hρ : 1 ≤ ρ) (hhi : ρ ≤ (1+a⁻¹)/2) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖exteriorJoukowski a ((ρ : ℂ)*u)‖ ≤ (1+a)/2 ∧ (1+a)/2 < 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hn : ‖(ρ : ℂ)*u‖ = ρ := by rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]
  have hi : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ).trans hρ
  constructor
  · unfold exteriorJoukowski
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    have htwo : ‖(2:ℂ)‖=2 := by norm_num
    rw [htwo]
    have hbd := norm_add_le ((ρ : ℂ)*u) (((ρ : ℂ)*u)⁻¹)
    rw [norm_inv,hn] at hbd
    calc
      _ ≤ a/2*(ρ+ρ⁻¹) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ a/2*(2*ρ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = a*ρ := by ring
      _ ≤ a*((1+a⁻¹)/2) := mul_le_mul_of_nonneg_left hhi ha.le
      _ = _ := by field_simp [ha.ne']; ring
  · linarith

theorem joukowski_outer_radius_continuous (a : ℝ) : Continuous (joukowskiOuterRadius a) := by
  unfold joukowskiOuterRadius
  fun_prop

/-- The pre-cut root equation fixes the first AR tap, including its
nonfeedback contribution. -/
theorem population_first_tap_from_root {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (D a k : ℝ) (hD : D ≠ 0)
    (hroot : D-1+k*finiteStieltjes s w r D=0) :
    populationTap s w r D a k 0 = 1+a-D := by
  unfold populationTap
  simp only [ite_true,pow_zero,mul_one,effectiveMass]
  have hsum : (∑ i ∈ s, w i*(D-a)/(D-r i)) = (D-a)*finiteStieltjes s w r D := by
    unfold finiteStieltjes
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, show k/D*((D-a)*finiteStieltjes s w r D) =
    (D-a)/D*(k*finiteStieltjes s w r D) by ring,
    show k*finiteStieltjes s w r D=1-D by linarith]
  field_simp [hD]
  ring

/-- The finite autoregression omits only the geometric tail of the actual
population transform, uniformly on the entire fitting interval. -/
theorem population_ar_transform_tail {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (D a k b floor A : ℝ) (l : ℕ) (hb : 0 ≤ b) (hf : b < floor) (hA : 0 ≤ A)
    (hmem : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hφ : ∀ j, |populationTap s w r D a k j| ≤ A*b^j)
    (z : ℝ) (hz : floor ≤ z) :
    let φ : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => populationTap s w r D a k j.val)
    |fittedARTransform φ z-(a/D/z+(k/D)*finiteStieltjes s (effectiveMass w r D a) r z)| ≤
      A/floor*(b/floor)^l/(1-b/floor) := by
  intro φ
  have hz0 : 0 < z := hb.trans_lt (hf.trans_le hz)
  have hf0 : 0 < floor := hb.trans_lt hf
  let p := populationTap s w r D a k
  have hsz : Summable (fun j : ℕ => p j/z^(j+1)) := by
    have h := summable_geometric_of_lt_one (div_nonneg hb hz0.le) ((div_lt_one hz0).2 (hf.trans_le hz))
    apply (h.mul_left (A/z)).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hz0 _)]
    calc
      _ ≤ A*b^j/z^(j+1) := div_le_div_of_nonneg_right (hφ j) (by positivity)
      _ = _ := by rw [pow_succ,div_pow]; field_simp [hz0.ne']
  have hsplit := hsz.sum_add_tsum_nat_add l
  rw [infinite_population_ar_transform s w r D a k z hz0
    (fun i hi => ⟨(hmem i hi).1,(hmem i hi).2.trans_lt (hf.trans_le hz)⟩)] at hsplit
  have hfinite : fittedARTransform φ z = ∑ j ∈ Finset.range l, p j/z^(j+1) := by
    unfold fittedARTransform
    change (∑ j : Fin l, p j.val*(z^(j.val+1))⁻¹) = _
    simp_rw [← div_eq_mul_inv]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => p j/z^(j+1)) l
  rw [hfinite,← hsplit,show ∀ u v : ℝ, u-(u+v) = -v from fun u v => by ring,abs_neg]
  simp_rw [Nat.add_comm _ l]
  refine (ar_transform_geometric_tail p l A b z hb (hf.trans_le hz) hφ).trans ?_
  have hbq : b/z ≤ b/floor := div_le_div_of_nonneg_left hb hf0 hz
  apply div_le_div₀ (by positivity) ?_ (sub_pos.mpr ((div_lt_one hf0).2 hf)) (by linarith)
  exact mul_le_mul (div_le_div_of_nonneg_left hA hf0 hz)
    (pow_le_pow_left₀ (div_nonneg hb hz0.le) hbq _) (by positivity) (by positivity)

/-- Quantitative Cauchy contour estimate for the actual complex integral.
The speed integral is the contour length for a smooth parametrization. -/
theorem cauchy_power_contour_length_bound (curve velocity : ℝ → ℂ) (Φ : ℂ → ℂ)
    (z : ℂ) (n : ℕ) (R d length : ℝ) (hR : 0 ≤ R) (hd : 0 < d)
    (hI : IntervalIntegrable (fun t => Φ (curve t)^n/(curve t-z)*velocity t) volume 0 1)
    (hv : IntervalIntegrable (fun t => ‖velocity t‖) volume 0 1)
    (hl : (∫ t in (0:ℝ)..1, ‖velocity t‖) ≤ length)
    (hcurve : ∀ t ∈ Icc (0:ℝ) 1, ‖Φ (curve t)‖ ≤ R ∧ d ≤ ‖curve t-z‖) :
    ‖∫ t in (0:ℝ)..1, Φ (curve t)^n/(curve t-z)*velocity t‖ ≤ R^n/d*length := by
  have hcoeff : 0 ≤ R^n/d := div_nonneg (pow_nonneg hR _) hd.le
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖Φ (curve t)^n/(curve t-z)*velocity t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, (R^n/d)*‖velocity t‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) hI.norm (hv.const_mul _)
      intro t ht
      rw [norm_mul,norm_div,norm_pow]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (pow_nonneg hR _)
        (pow_le_pow_left₀ (norm_nonneg _) (hcurve t ht).1 _) hd (hcurve t ht).2) (norm_nonneg _)
    _ = (R^n/d)*(∫ t in (0:ℝ)..1, ‖velocity t‖) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hcoeff

/-- Subtracting the signed mass at one admissible memory enforces the
pre-cut root's mass constraint. The change in any weighted functional
is exactly the correction mass times its value at that memory. -/
theorem center_finite_signed_direction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (δ : ι → ℝ) (i₀ : ι) (hi : i₀ ∈ s) :
    let μ := ∑ i ∈ s, δ i
    let centered := fun i => δ i-(if i=i₀ then μ else 0)
    (∑ i ∈ s, centered i) = 0 ∧
      (∑ i ∈ s, |centered i|) ≤ (∑ i ∈ s, |δ i|)+|μ| ∧
      ∀ f : ι → ℝ, (∑ i ∈ s, centered i*f i)=(∑ i ∈ s, δ i*f i)-μ*f i₀ := by
  intro μ centered
  have hc (f : ι → ℝ) : (∑ i ∈ s, (if i=i₀ then μ else 0)*f i) = μ*f i₀ := by
    simp [ite_mul,hi]
  have hsum (f : ι → ℝ) : (∑ i ∈ s, centered i*f i)=(∑ i ∈ s, δ i*f i)-μ*f i₀ := by
    simp only [centered,sub_mul,Finset.sum_sub_distrib,hc]
  refine ⟨?_,?_,hsum⟩
  · simpa [μ] using hsum (fun _ => (1:ℝ))
  · calc
      _ ≤ ∑ i ∈ s, (|δ i|+|(if i=i₀ then μ else 0)|) :=
        Finset.sum_le_sum fun _ _ => abs_sub _ _
      _ = _ := by rw [Finset.sum_add_distrib]; simp [apply_ite,hi]

/-- The weighted AR budget implies a geometric envelope for every
coefficient of its causal inverse, by the convolution recurrence. -/
theorem causal_inverse_geometric_envelope (φ ψ : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hψ0 : ψ 0=1)
    (hrec : ∀ n, ψ (n+1) = ∑ j ∈ Finset.range (n+1), φ j*ψ (n-j))
    (hbudget : ∀ n, (∑ j ∈ Finset.range n, |φ j|/ρ^(j+1)) ≤ 1) :
    ∀ n, |ψ n| ≤ ρ^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [hψ0]
    | succ n =>
      rw [hrec n]
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), |φ j*ψ (n-j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n+1), |φ j| *ρ^(n-j) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _)
        _ = ρ^(n+1)*(∑ j ∈ Finset.range (n+1), |φ j|/ρ^(j+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hle : j ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          conv_rhs => rw [show n+1=(n-j)+(j+1) by omega,pow_add]
          field_simp [hρ.ne']
        _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hρ.le _) (hbudget (n+1))

/-- Covariance decay of the constructed stationary process follows
from decay of its impulse coefficients. -/
theorem innovation_covariance_geometric_decay (ψ : ℕ → ℝ) (σ ρ : ℝ)
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (h : ℕ) :
    |innovationCovariance ψ σ (h : ℤ)| ≤ σ/(1-ρ^2)*ρ^h := by
  classical
  have hs : Summable (fun p : ℕ × ℕ => ρ^p.1*(σ*ρ^p.2)) :=
    (summable_geometric_of_lt_one hρ hρ1).mul_of_nonneg
      ((summable_geometric_of_lt_one hρ hρ1).mul_left σ)
      (fun _ => pow_nonneg hρ _) (fun _ => mul_nonneg hσ (pow_nonneg hρ _))
  have ht (j k : ℕ) : ‖ψ j * (ψ k * σ)‖ ≤ ρ^j*(σ*ρ^k) := by
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_of_nonneg hσ,mul_comm σ]
    exact mul_le_mul (hψ _) (mul_le_mul_of_nonneg_right (hψ _) hσ)
      (mul_nonneg (abs_nonneg _) hσ) (pow_nonneg hρ _)
  let f := fun (j k : ℕ) => if (j : ℤ)-k = (h : ℤ) then ψ j*(ψ k*σ) else 0
  have hf : Summable (Function.uncurry f) := hs.of_norm_bounded (fun p => by
    dsimp [Function.uncurry,f]
    split
    · exact ht _ _
    · simp only [abs_zero]; positivity)
  have hcollapse (k : ℕ) : (∑' j, f j k) = ψ (k+h)*(ψ k*σ) := by
    rw [tsum_eq_single (k+h)]
    · simp [f]
    · intro j hj
      have hh : (j : ℤ)-(k:ℤ) ≠ (h:ℤ) := by omega
      simp [f,hh]
  change |∑' j, ∑' k, f j k| ≤ _
  rw [← hf.tsum_comm]
  simp_rw [hcollapse]
  have hsq : ρ^2 < 1 := by
    have hh := mul_pos (sub_pos.mpr hρ1) (show 0 < 1+ρ by positivity)
    nlinarith only [hh]
  have hmaj := (summable_geometric_of_lt_one (sq_nonneg ρ) hsq).mul_left (σ*ρ^h)
  have hb (k : ℕ) : ‖ψ (k+h)*(ψ k*σ)‖ ≤ (σ*ρ^h)*(ρ^2)^k := by
    refine (ht _ _).trans_eq ?_
    rw [pow_add, ← pow_mul, mul_comm (2:ℕ),pow_mul]
    ring
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmaj
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hb hmaj).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg ρ) hsq]
  ring

/-- The uniform stability slack and the common geometric tap bound supply
one contraction radius for the whole manuscript class. -/
theorem uniform_weighted_ar_budget (A b m : ℝ) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hb1 : b < 1) (hm : 0 < m) :
    ∃ ρ ∈ Ioo b 1, ∀ φ : ℕ → ℝ, Summable (fun j => |φ j|) →
      (∑' j, |φ j|) ≤ 1-m → (∀ j, |φ j| ≤ A*b^j) →
      ∀ n, (∑ j ∈ Finset.range n, |φ j|/ρ^(j+1)) ≤ 1 := by
  let g := (1+b)/2
  have hg : b < g := by dsimp [g]; linarith
  have hg0 := hb.trans_lt hg
  have hg1 : g < 1 := by dsimp [g]; linarith
  let ρ := fun n : ℕ => 1-(1-g)*(1/((n:ℝ)+1))
  have hρ (n : ℕ) : g ≤ ρ n ∧ ρ n < 1 := by
    have hpos : 0 < 1/((n:ℝ)+1) := by positivity
    have hbnd : 1/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity : 0 < (n:ℝ)+1)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hh := mul_le_of_le_one_right (sub_nonneg.mpr hg1.le) hbnd
    have hh' := mul_pos (sub_pos.mpr hg1) hpos
    dsimp [ρ]
    constructor <;> linarith
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1-g)*(1/((n:ℝ)+1))) atTop (𝓝 ((1-g)*0)))
  let term := fun (n j : ℕ) => A*b^j*((ρ n^(j+1))⁻¹-1)
  have hdom (n j : ℕ) : ‖term n j‖ ≤ A/g*(b/g)^j := by
    have hpow0 : 0 < ρ n^(j+1) := pow_pos (hg0.trans_le (hρ n).1) _
    have hinv : 1 ≤ (ρ n^(j+1))⁻¹ := (one_le_inv₀ hpow0).2
      (pow_le_one₀ (hg0.le.trans (hρ n).1) (hρ n).2.le)
    have hu : (ρ n^(j+1))⁻¹ ≤ (g^(j+1))⁻¹ :=
      (inv_le_inv₀ hpow0 (pow_pos hg0 _)).2 (pow_le_pow_left₀ hg0.le (hρ n).1 _)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hA (pow_nonneg hb _)) (sub_nonneg.mpr hinv))]
    calc
      _ ≤ A*b^j*(g^(j+1))⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith only [hu]) (mul_nonneg hA (pow_nonneg hb _))
      _ = _ := by
        have rearrange (x y z : ℝ) (hz : z ≠ 0) :
            x*y^j*(z^(j+1))⁻¹ = x/z*(y/z)^j := by
          rw [pow_succ,div_pow]
          field_simp
        exact rearrange A b g hg0.ne'
  have hbound : Summable (fun j : ℕ => A/g*(b/g)^j) :=
    (summable_geometric_of_lt_one (div_nonneg hb hg0.le) ((div_lt_one hg0).2 hg)).mul_left _
  have hlim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 0) := by
    have hi := (hρlim.pow (j+1)).inv₀ (by simp : (1:ℝ)^(j+1) ≠ 0)
    simpa only [one_pow,inv_one,sub_self,mul_zero] using
      tendsto_const_nhds.mul (hi.sub tendsto_const_nhds :
        Tendsto (fun n => (ρ n^(j+1))⁻¹-1) atTop (𝓝 (((1:ℝ)^(j+1))⁻¹-1)))
  have ht : Tendsto (fun n => ∑' j, term n j) atTop (𝓝 (0:ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hbound hlim
      (Eventually.of_forall hdom)
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hm)).exists
  refine ⟨ρ N,⟨hg.trans_le (hρ N).1,(hρ N).2⟩,?_⟩
  intro φ hsum hφ htap n
  have hd : Summable (term N) := hbound.of_norm_bounded (hdom N)
  have hpos (j : ℕ) : 0 ≤ (ρ N^(j+1))⁻¹-1 := by
    apply sub_nonneg.mpr
    exact (one_le_inv₀ (pow_pos (hg0.trans_le (hρ N).1) (j+1))).2
      (pow_le_one₀ (hg0.le.trans (hρ N).1) (hρ N).2.le)
  calc
    _ ≤ ∑ j ∈ Finset.range n, (|φ j|+term N j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [div_eq_mul_inv,show |φ j| *(ρ N^(j+1))⁻¹ =
        |φ j|+|φ j| *((ρ N^(j+1))⁻¹-1) by ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (htap j) (hpos j))
    _ = (∑ j ∈ Finset.range n, |φ j|)+(∑ j ∈ Finset.range n, term N j) :=
      Finset.sum_add_distrib
    _ ≤ (∑' j, |φ j|)+(∑' j, term N j) :=
      add_le_add (hsum.sum_le_tsum _ (fun _ _ => abs_nonneg _))
        (hd.sum_le_tsum _ (fun j _ => mul_nonneg (mul_nonneg hA (pow_nonneg hb _)) (hpos j)))
    _ ≤ _ := by linarith

/-- A single stability radius controls the causal covariance for the full
geometric tap class. The covariance is the innovation convolution. -/
theorem uniform_causal_covariance_decay (A b m : ℝ) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hb1 : b < 1) (hm : 0 < m) :
    ∃ ρ ∈ Ioo b 1, ∀ (φ ψ : ℕ → ℝ) (σ : ℝ), 0 ≤ σ →
      Summable (fun j => |φ j|) → (∑' j, |φ j|) ≤ 1-m →
      (∀ j, |φ j| ≤ A*b^j) → ψ 0 = 1 →
      (∀ n, ψ (n+1) = ∑ j ∈ Finset.range (n+1), φ j*ψ (n-j)) →
      ∀ h : ℕ, |innovationCovariance ψ σ (h : ℤ)| ≤ σ/(1-ρ^2)*ρ^h := by
  obtain ⟨ρ,hρ,hbudget⟩ := uniform_weighted_ar_budget A b m hA hb hb1 hm
  refine ⟨ρ,hρ,?_⟩
  intro φ ψ σ hσ hsum hslack hφ hψ0 hrec h
  have hpos := hb.trans_lt hρ.1
  exact innovation_covariance_geometric_decay ψ σ ρ hσ hpos.le hρ.2
    (causal_inverse_geometric_envelope φ ψ ρ hpos hψ0 hrec (hbudget φ hsum hslack hφ)) h

/-- The norm of the finite section of the taps has a bound independent of
its order. A square-summable majorant avoids a spurious logarithmic loss. -/
theorem finite_tap_norm (l : ℕ) (φ : ℕ → ℝ) (A r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hφ : ∀ j, |φ j| ≤ A*r^j) :
    ‖(WithLp.toLp 2 (fun i : Fin l => φ i.val) : EuclideanSpace ℝ (Fin l))‖ ≤
      Real.sqrt (A^2/(1-r^2)) := by
  have hr2 : r^2 < 1 := by
    have hp := mul_pos (sub_pos.mpr hr1) (show 0 < 1+r by positivity)
    nlinarith only [hp]
  have hsum := (summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (A^2)
  apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
  rw [← pow_two, ← pow_two, EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by positivity : 0 ≤ A^2/(1-r^2))]
  calc
    _ = ∑ j ∈ Finset.range l, (φ j)^2 := Fin.sum_univ_eq_sum_range (fun j => (φ j)^2) l
    _ ≤ ∑ j ∈ Finset.range l, A^2*(r^2)^j := by
      apply Finset.sum_le_sum
      intro j _
      rw [← pow_mul, mul_comm 2 j, pow_mul, ← mul_pow]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ j) 2
    _ ≤ ∑' j : ℕ, A^2*(r^2)^j := hsum.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2, div_eq_mul_inv]

/-- The covariance event controls the concrete Yule–Walker fit relative to
the actual AR taps, with an explicit tail and an order-independent tap norm. -/
theorem price_yule_walker_tap_envelope (n depth l : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (γ : ℤ → ℝ) (φ : ℕ → ℝ) (A C r m e : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hγ : ∀ k, |γ k| ≤ C) (hφ : ∀ j, |φ j| ≤ A*r^j)
    (heven : ∀ k, γ (-k) = γ k)
    (hrec : ∀ i : Fin l, γ ((i.val : ℤ)+1) =
      ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j))
    (he : 0 ≤ e) (hm : (l : ℝ)*e < m)
    (hG : ∀ x, m*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      (lagGram l (fun k : ℕ => γ k)) x,x⟫_ℝ)
    (hrecord : ∀ h ≤ l, |recordCovariance n h (depth-h) y-γ (h : ℤ)| ≤ e) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun i => φ i.val)
    (lagGram l (fun h => recordCovariance n h (depth-h) y)).PosDef ∧
      ‖recordYuleWalker n depth l y-taps‖ ≤
        (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-r^2))+
          Real.sqrt l*(A*C*r^l/(1-r)))/(m-l*e) := by
  intro taps
  obtain ⟨htrue,htail⟩ := population_yule_walker_tail l γ φ A C r
    hA hC hr hr1 hγ hφ heven hrec
  have hfit := (record_yule_walker_certified n depth l y (fun k : ℕ => γ k)
    taps _ m e he hm hG htrue hrecord).2
  refine ⟨fitted_lag_gram_posDef n depth l y (fun k : ℕ => γ k) m e he hm hG hrecord,
    hfit.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hm.le))⟩
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (finite_tap_norm l φ A r hr hr1 hφ) (by positivity))) htail

/-- The impact function has an explicit uniform Lipschitz constant away
from the dealer fold. -/
theorem dealer_impact_lipschitz (a t c floor x y : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hf : a+t < floor)
    (hx : x ∈ Icc floor 1) (hy : y ∈ Icc floor 1) :
    |dealerImpact a t c x-dealerImpact a t c y| ≤
      (c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2)*|x-y| := by
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hB : |c*y| ≤ c := by
    rw [abs_of_nonneg (mul_nonneg hc.le hy0)]
    exact mul_le_of_le_one_right hc.le hy.2
  have hn : |c*x-c*y| ≤ c*|x-y| := by
    rw [← mul_sub,abs_mul,abs_of_pos hc]
  have h := fitted_budget_ratio_error (c*x) (c*y) (dealerDen a t x) (dealerDen a t y)
    t c (c*|x-y|) ((1+2/Real.sqrt ((floor-a)^2-t^2))*|x-y|)
    ht (dealer_den_band a t floor x ha ht hf hx).1 (dealer_den_band a t floor y ha ht hf hy).1
    hB hn (dealer_den_lipschitz a t floor x y ha ht hf hx hy)
  simp only [dealerImpact,mul_div_assoc,mul_comm c] at h ⊢
  exact h.trans_eq (by ring)

/-- The positive-weight population bounds and dealer margin supply a
uniform Lipschitz constant for the cut residual on the search interval. -/
theorem finite_cut_residual_lipschitz {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c θ b μ floor U x y : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ)
    (hx : x ∈ Icc floor 1) (hy : y ∈ Icc floor 1)
    (hU : ∑ i ∈ s, w i ≤ U) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    let F := fun z => z-1+θ*dealerImpact a t c z*finiteStieltjes s w r z
    let B := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    |F x-F y| ≤ (1+θ*((c/t)*(U/μ^2)+B*(U/μ)))*|x-y| := by
  intro F B
  have hm : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hd := (dealer_den_band a t floor x ha ht hf hx).1
  have hIx : |dealerImpact a t c x| ≤ c/t := by
    unfold dealerImpact
    rw [abs_of_nonneg (mul_nonneg hx0 (div_nonneg hc.le (ht.le.trans hd)))]
    exact (mul_le_of_le_one_left (div_nonneg hc.le (ht.le.trans hd)) hx.2).trans
      (div_le_div_of_nonneg_left hc.le ht hd)
  have hSy := finite_stieltjes_mass_bounds s w r b μ y hμ (hfμ.trans hy.1) hy.2 hw hr
  have hSy' : |finiteStieltjes s w r y| ≤ U/μ := by
    rw [abs_of_nonneg (hm.trans hSy.1)]
    exact hSy.2.trans (div_le_div_of_nonneg_right hU hμ.le)
  have hS :=
    (finite_stieltjes_lipschitz s w r b μ x y hμ (hfμ.trans hx.1) (hfμ.trans hy.1) hw (fun i hi => (hr i hi).2)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU (by positivity)) (abs_nonneg _))
  have hI := dealer_impact_lipschitz a t c floor x y ha ht hc hf hx hy
  let I := dealerImpact a t c
  let S := finiteStieltjes s w r
  have hp : |I x*S x-I y*S y| ≤ ((c/t)*(U/μ^2)+B*(U/μ))*|x-y| := by
    rw [show I x*S x-I y*S y = I x*(S x-S y)+(I x-I y)*S y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hIx hS (abs_nonneg _) (by positivity))
      (mul_le_mul hI hSy' (abs_nonneg _) (hI.trans' (abs_nonneg _)))).trans_eq (by ring)
  change |x-1+θ*I x*S x-(y-1+θ*I y*S y)| ≤ _
  rw [show x-1+θ*I x*S x-(y-1+θ*I y*S y) = x-y+θ*(I x*S x-I y*S y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hθ]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hθ)).trans_eq (by ring)

/-- Interior room for the principal-root bracket follows from the
manuscript's left slope interval and the positive-mass endpoint. -/
theorem finite_cut_branch_margins {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c θ b μ floor M U R δ : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ) (hδ : 0 < δ)
    (hR : R ∈ Icc floor 1) (hleft : floor ≤ R-δ)
    (hM : M ≤ ∑ i ∈ s, w i) (hM0 : 0 < M) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hroot : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R = 0) :
    let B := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    let K := 1+θ*((c/t)*(U/μ^2)+B*(U/μ))
    let gap := min δ (θ*(c/2)*M/K)
    0 < gap ∧ ∀ Δ ≤ gap, R-δ ≤ R-Δ ∧ floor ≤ R-Δ ∧ R+Δ ≤ 1 := by
  intro B K gap
  have hU0 : 0 ≤ U := hM0.le.trans (hM.trans hU)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hOne : (1:ℝ) ∈ Icc floor 1 := ⟨hR.1.trans hR.2,le_rfl⟩
  have hgap := finite_cut_right_endpoint_gap s w r a t c θ b μ floor M R K
    ha ht hc hθ hf hfμ hμ hR hM hM0.le hw hr hK hroot
    (finite_cut_residual_lipschitz s w r a t c θ b μ floor U 1 R
      ha ht hc hθ.le hf hfμ hμ hOne hR hU hw hr)
  refine ⟨lt_min hδ (by positivity), ?_⟩
  intro Δ hΔ
  have hl := hΔ.trans (min_le_left δ (θ*(c/2)*M/K))
  have hu := (hΔ.trans (min_le_right δ (θ*(c/2)*M/K))).trans hgap
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A finite signed perturbation has a geometric moment tail. Centering it
at one admissible memory changes each moment and the target transform by
controlled amounts. -/
theorem centered_signed_moment_bounds {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (δ r : ι → ℝ) (i₀ : ι) (hi : i₀ ∈ s) (b z B η : ℝ)
    (hb : 0 ≤ b) (hz : b < z) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hB : (∑ i ∈ s, |δ i|) ≤ B) (hη : |∑ i ∈ s, δ i| ≤ η) :
    let μ := ∑ i ∈ s, δ i
    let centered := fun i => δ i-(if i=i₀ then μ else 0)
    (∑ i ∈ s, centered i) = 0 ∧
      (∀ j : ℕ, |∑ i ∈ s, centered i*(r i)^j| ≤ (B+η)*b^j) ∧
      |finiteStieltjes s δ r z|-η/(z-b) ≤ |finiteStieltjes s centered r z| := by
  intro μ centered
  obtain ⟨hm,hvariation,hchange⟩ := center_finite_signed_direction s δ i₀ hi
  have hv : (∑ i ∈ s, |centered i|) ≤ B+η := hvariation.trans (add_le_add hB hη)
  refine ⟨hm, ?_, ?_⟩
  · intro j
    calc
      _ ≤ ∑ i ∈ s, |centered i*(r i)^j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, |centered i| *b^j := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (pow_nonneg (hr i hi).1 _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i hi).1 (hr i hi).2 _) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hv (pow_nonneg hb _)
  · have ht : finiteStieltjes s centered r z =
        finiteStieltjes s δ r z-μ/(z-r i₀) := by
      simpa only [finiteStieltjes,div_eq_mul_inv] using hchange (fun i => (z-r i)⁻¹)
    have hd : 0 < z-r i₀ := sub_pos.mpr ((hr i₀ hi).2.trans_lt hz)
    have hcorr : |μ/(z-r i₀)| ≤ η/(z-b) := by
      rw [abs_div,abs_of_pos hd]
      exact (div_le_div_of_nonneg_right hη hd.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hη) (sub_pos.mpr hz)
          (sub_le_sub_left (hr i₀ hi).2 _))
    have ha := abs_sub_abs_le_abs_sub (finiteStieltjes s δ r z) (μ/(z-r i₀))
    rw [← ht] at ha
    linarith only [ha,hcorr]

/-- A transform separation at one of the alternative roots produces a
budget separation if the variation in the unit-point transform is small. -/
theorem alternative_budget_gap_of_transform (F G q : ℝ → ℝ)
    (R S θ U V K κ η E L : ℝ)
    (hθ : 0 < θ) (hU : 0 ≤ U) (hK : 0 < K) (hκ : 0 ≤ κ)
    (hF : F R = 0) (hG : G S = 0)
    (hsep : η ≤ |F S-G S|)
    (hLip : |F S-F R| ≤ K*|S-R|)
    (hq : κ*|S-R| ≤ |q S-q R|)
    (hunit : |V-U| ≤ E) (hqmax : |q S| ≤ L) :
    θ*(U*κ*(η/K)-E*L) ≤ |(1-θ*V*q S)-(1-θ*U*q R)| := by
  have hroot : η/K ≤ |S-R| := by
    rw [div_le_iff₀ hK,mul_comm]
    rw [hG] at hsep
    rw [hF] at hLip
    exact hsep.trans hLip
  have hmain : U*κ*(η/K) ≤ |U*(q S-q R)| := by
    rw [abs_mul,abs_of_nonneg hU,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hroot hκ).trans hq) hU
  have herr : |(V-U)*q S| ≤ E*L := by
    rw [abs_mul]
    exact mul_le_mul hunit hqmax (abs_nonneg _) ((abs_nonneg _).trans hunit)
  have hdiff : U*κ*(η/K)-E*L ≤ |V*q S-U*q R| := by
    have ht := abs_sub_abs_le_abs_sub (U*(q S-q R)) (-(V-U)*q S)
    rw [show -(V-U)*q S = -((V-U)*q S) by ring,abs_neg,
      show U*(q S-q R)- -((V-U)*q S) = V*q S-U*q R by ring] at ht
    linarith only [hmain,herr,ht]
  rw [show 1-θ*V*q S-(1-θ*U*q R) = -(θ*(V*q S-U*q R)) by ring,
    abs_neg,abs_mul,abs_of_pos hθ]
  exact mul_le_mul_of_nonneg_left hdiff hθ.le

set_option maxHeartbeats 500000 in
/-- The entire population transform is bounded on the extrapolation
interval by the same geometric majorant as its tap sequence. -/
theorem population_ar_transform_bound {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (D a k b floor A : ℝ) (hb : 0 ≤ b) (hf : b < floor) (hA : 0 ≤ A)
    (hmem : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hφ : ∀ j, |populationTap s w r D a k j| ≤ A*b^j)
    (z : ℝ) (hz : floor ≤ z) :
    |a/D/z+(k/D)*finiteStieltjes s (effectiveMass w r D a) r z| ≤ A/(floor-b) := by
  have hz0 : 0 < z := hb.trans_lt (hf.trans_le hz)
  have hh := hf.trans_le hz
  rw [← infinite_population_ar_transform s w r D a k z hz0
    (fun i hi => ⟨(hmem i hi).1,(hmem i hi).2.trans_lt hh⟩)]
  let v := fun j : ℕ => populationTap s w r D a k j/z^(j+1)
  have hs := (summable_geometric_of_lt_one (div_nonneg hb hz0.le) ((div_lt_one hz0).2 hh)).mul_left (A/z)
  have hmaj (j : ℕ) : ‖v j‖ ≤ (A/z)*(b/z)^j := by
    dsimp [v]
    rw [abs_div,abs_of_pos (pow_pos hz0 _)]
    calc
      _ ≤ A*b^j/z^(j+1) := div_le_div_of_nonneg_right (hφ j) (by positivity)
      _ = _ := by rw [pow_succ,div_pow]; field_simp [hz0.ne']
  have hsum := hs.of_norm_bounded hmaj
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hmaj hs).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (div_nonneg hb hz0.le) ((div_lt_one hz0).2 hh)]
  calc
    _ = A/(z-b) := by field_simp [hz0.ne', (sub_pos.mpr hh).ne']
    _ ≤ A/(floor-b) := div_le_div_of_nonneg_left hA (sub_pos.mpr hf) (sub_le_sub_right hz _)

set_option maxHeartbeats 1200000 in
/-- The exact-real fit and root selector succeed on a single tap event for
the finite-population model. All margins in the radius come from the search
interval, dealer primitives, population mass bounds and branch slope. -/
theorem price_cut_finite_population_fit {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    {l : ℕ} (hl : 0 < l) (fit : EuclideanSpace ℝ (Fin l))
    (a t c θ b μ floor D R δ ν M U A e : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 ≤ b)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ)
    (hD : D ∈ Icc floor 1) (hR : R ∈ Icc floor 1) (hδ : 0 < δ) (hleft : floor ≤ R-δ)
    (hν : 0 < ν) (hM : 0 < M) (hA : 0 ≤ A)
    (hMlow : M ≤ ∑ i ∈ s, w i) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hPost : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0)
    (hSlope : ∀ z ∈ interior (Icc (R-δ) 1),
      ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z) :
    let I := dealerImpact a t c
    let S := finiteStieltjes s w r
    let φ := populationTap s w r D a (I D)
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    let tail := A/floor*(b/floor)^l/(1-b/floor)
    let q := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    let K := θ*(c/t)
    let L := U/μ^2
    let H := U/μ
    let E := reconstructionRadius l a floor e tail (c*t/2) q
      (A/(floor-b)+1+a/floor^2) ((c/t)*H)
    let Δ := 2*(K*E)/ν
    (∀ j, |φ j| ≤ A*b^j) → ‖fit-taps‖ ≤ e →
    Real.sqrt l*(floor^l)⁻¹*e+tail ≤ 1 →
    E ≤ M/2 → Δ ≤ min δ (θ*(c/2)*M/(1+θ*((c/t)*L+q*H))) →
    ∃ est, priceCutFromFit hl fit a θ floor I = some est ∧
      |est-priceCutBudget a R (S 1) (S R)| ≤
        (|a| *Δ/floor^2)*((H+E)/(M/2))+
          (1+|a|/floor)*(E/(M/2)+H*(E+L*Δ)/(M/2)^2) := by
  intro I S φ taps tail q K L H E Δ hφ hfit htr hsmall hΔ
  have hf0 : 0 < floor := by linarith
  have hbf : b < floor := by linarith
  have hU0 : 0 ≤ U := hM.le.trans (hMlow.trans hU)
  have hOne : (1:ℝ) ∈ Icc floor 1 := ⟨hD.1.trans hD.2,le_rfl⟩
  have hband := finite_cut_branch_margins s w r a t c θ b μ floor M U R δ
    ha ht hc hθ hf hfμ hμ hδ hR hleft hMlow hM hU hw hr hPost
  have hbr := hband.2 Δ hΔ
  let Ψ := fun z => a/D/z+(I D/D)*finiteStieltjes s (effectiveMass w r D a) r z
  let den := fun z => (I z/z)*(z-a)
  have hi (z : ℝ) (hz : z ∈ Icc floor 1) : 0 < I z := mul_pos (hf0.trans_le hz.1)
    (div_pos hc (ht.trans_le (dealer_den_band a t floor z ha ht hf hz).1))
  have hid (z : ℝ) (hz : z ∈ Icc floor 1) :
      S z = reconstructedStieltjes a I (φ 0) D (Ψ z) z :=
    (population_reconstruction_exact s w r I a D z (hf0.trans_le hD.1).ne' (hi D hD).ne'
      (show 0 < D-a by linarith [hD.1]).ne'
      (fun i hm => (show 0 < D-r i by linarith [(hr i hm).2,hD.1]).ne')
      (fun i hm => (show 0 < z-r i by linarith [(hr i hm).2,hz.1]).ne')).symm
  have hSbound (z : ℝ) (hz : z ∈ Icc floor 1) : M ≤ S z ∧ S z ≤ H := by
    have h := finite_stieltjes_mass_bounds s w r b μ z hμ (hfμ.trans hz.1) hz.2 hw hr
    exact ⟨hMlow.trans h.1,h.2.trans (div_le_div_of_nonneg_right hU hμ.le)⟩
  have hτ (z : ℝ) (hz : z ∈ Icc floor 1) : |fittedARTransform taps z-Ψ z| ≤ tail :=
    population_ar_transform_tail s w r D a (I D) b floor A l hb hbf hA hr hφ z hz.1
  have hW (z : ℝ) (hz : z ∈ Icc floor 1) :
      |fittedARTransform fit z-(a/fittedDealerRoot a floor 1 (fit ⟨0,hl⟩))/z| ≤
        A/(floor-b)+1+a/floor^2 := by
    have hh := fitted_ar_transform_error fit taps z (floor^l)⁻¹ e (by positivity)
      (ar_transform_weights_of_floor floor z hf0 hOne.1 hz.1) hfit
    have hbnd : |fittedARTransform fit z| ≤ A/(floor-b)+1 := by
      have h1 := abs_sub_abs_le_abs_sub (fittedARTransform fit z) (fittedARTransform taps z)
      have h2 := abs_sub_abs_le_abs_sub (fittedARTransform taps z) (Ψ z)
      have h3 := hτ z hz
      have h4 := population_ar_transform_bound s w r D a (I D) b floor A hb hbf hA hr hφ z hz.1
      change |Ψ z| ≤ _ at h4
      linarith only [hh,h1,h2,h3,h4,htr]
    have hd : floor ≤ fittedDealerRoot a floor 1 (fit ⟨0,hl⟩) := by
      unfold fittedDealerRoot
      exact le_max_left _ _
    apply (abs_sub _ _).trans
    apply add_le_add hbnd
    rw [div_div, abs_of_nonneg (div_nonneg ha
      (mul_nonneg (hf0.le.trans hd) (hf0.le.trans hz.1)))]
    exact div_le_div_of_nonneg_left ha (sq_pos_of_pos hf0) (by
      rw [pow_two]
      exact mul_le_mul hd hz.1 hf0.le (hf0.le.trans hd))
  have hn (z : ℝ) (hz : z ∈ Icc floor 1) :
      |φ 0-a/D+(D-z)*(Ψ z-(a/D)/z)| ≤ (c/t)*H := by
    have hden := dealer_reconstruction_den_band a t c floor D ha ht hc hf hD
    change c*t/2 ≤ den D ∧ den D ≤ c/t at hden
    have hp : 0 < den D := (by positivity : 0 < c*t/2).trans_le hden.1
    have heq := hid z hz
    change S z = (φ 0-a/D+(D-z)*(Ψ z-(a/D)/z))/den D at heq
    rw [eq_div_iff hp.ne'] at heq
    rw [← heq,abs_mul,abs_of_nonneg (hM.le.trans (hSbound z hz).1),abs_of_pos hp,mul_comm]
    exact mul_le_mul hden.2 (hSbound z hz).2 (hM.le.trans (hSbound z hz).1) (by positivity)
  have hI : ContinuousOn I (Icc (R-δ) 1) := by
    intro z hz
    have hd := (dealer_den_band a t floor z ha ht hf ⟨hleft.trans hz.1,hz.2⟩).1
    unfold I dealerImpact dealerDen
    fun_prop (disch := exact (ht.trans_le hd).ne')
  have hFs : DifferentiableOn ℝ (fun z => z-1+θ*I z*S z) (Icc (R-δ) 1) := by
    intro z hz
    have hzf : floor ≤ z := hleft.trans hz.1
    have hdisc : 0 < (z-a)^2-t^2 := by
      have hza : t < z-a := by linarith
      nlinarith only [mul_pos (sub_pos.mpr hza) (show 0 < z-a+t by linarith)]
    have hd := (ht.trans_le (dealer_den_band a t floor z ha ht hf ⟨hzf,hz.2⟩).1).ne'
    have hmem (i : ι) (hi : i ∈ s) : z-r i ≠ 0 :=
      (show 0 < z-r i by linarith [(hr i hi).2]).ne'
    have hSt : DifferentiableAt ℝ S z := by
      unfold S finiteStieltjes
      exact DifferentiableAt.fun_sum fun i hi => (differentiableAt_const (c := w i)).div
        (differentiableAt_id.sub_const (r i)) (hmem i hi)
    have hIt : DifferentiableAt ℝ I z := by
      unfold I dealerImpact dealerDen
      fun_prop (disch := first | exact hd | exact hdisc.ne')
    exact ((differentiableAt_id.sub_const 1).add
      ((hIt.const_mul θ).mul hSt)).differentiableWithinAt
  refine price_cut_fit_from_tap_event hl fit taps I Ψ S a θ floor D (R-δ) R (M/2)
    (c*t/2) q (A/(floor-b)+1+a/floor^2) ((c/t)*H) ν K L H e tail
    hf0 hleft hD ?_ hfit hθ.ne' (by positivity) ?_ (by positivity) hν (by positivity)
    (by positivity) hτ hid
    (fun z hz => (dealer_reconstruction_den_band a t c floor z ha ht hc hf hz).1)
    (fun z hz => dealer_reconstruction_den_lipschitz a t c floor z D ha ht hc hf hz hD)
    hW hn hI ?_ (by exact ⟨by linarith,hR.2⟩) hPost ?_ ?_ ?_ ?_ hsmall hbr.1 hbr.2.2
  · have ht0 := population_first_tap_from_root s w r D a (I D)
      (hf0.trans_le hD.1).ne' hPre
    change D = 1+a-φ 0
    linarith [ht0]
  · dsimp [q]; positivity
  · intro z hz
    have hz' : z ∈ Icc floor 1 := ⟨hleft.trans hz.1,hz.2⟩
    have hd := (dealer_den_band a t floor z ha ht hf hz').1
    rw [abs_mul,abs_of_pos hθ,abs_of_pos (hi z hz')]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    exact (mul_le_of_le_one_left (div_nonneg hc.le (ht.le.trans hd)) hz.2).trans
      (div_le_div_of_nonneg_left hc.le ht hd)
  · exact residual_secant_of_derivative _ (R-δ) 1 ν hFs.continuousOn
      (hFs.mono interior_subset) hSlope
  · intro z hz
    convert (hSbound z hz).1 using 1
    ring
  · rw [abs_of_pos (hM.trans_le (hSbound 1 hOne).1)]
    exact (hSbound 1 hOne).2
  · intro z hz
    exact (finite_stieltjes_lipschitz s w r b μ z R hμ (hfμ.trans hz.1)
      (hfμ.trans hR.1) hw (fun i hm => (hr i hm).2)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU (by positivity)) (abs_nonneg _))

/-- Extend causal impulse coefficients by zero before time zero. -/
def causalImpulse (ψ : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ψ k.toNat else 0

/-- Reindex the innovation convolution as an overlap of the two causal
impulse responses. This form is valid at positive and negative lags. -/
theorem innovation_covariance_overlap (ψ : ℕ → ℝ) (σ : ℝ)
    (hψ : Summable (fun k => ‖ψ k‖)) (h : ℤ) :
    innovationCovariance ψ σ h =
      ∑' k : ℕ, causalImpulse ψ ((k : ℤ)+h)*(ψ k*σ) := by
  classical
  let f := fun j k : ℕ => if (j : ℤ)-k=h then ψ j*(ψ k*σ) else 0
  have hprod := hψ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hf : Summable (Function.uncurry f) := hprod.of_norm_bounded (fun p => by
    change ‖f p.1 p.2‖ ≤ _
    unfold f
    split
    · change ‖ψ p.1*(ψ p.2*σ)‖ ≤ ‖ψ p.1‖*(‖ψ p.2‖*‖σ‖)
      rw [norm_mul,norm_mul]
    · change ‖(0:ℝ)‖ ≤ ‖ψ p.1‖*(‖ψ p.2‖*‖σ‖)
      rw [norm_zero]
      positivity)
  change (∑' j, ∑' k, f j k) = _
  rw [← hf.tsum_comm]
  apply tsum_congr
  intro k
  by_cases hk : 0 ≤ (k : ℤ)+h
  · have hnat := Int.toNat_of_nonneg hk
    rw [tsum_eq_single ((k : ℤ)+h).toNat]
    · simp only [causalImpulse,ite_eq_left hk,f,hnat,add_sub_cancel_left,ite_true]
    · intro j hj
      have hne : (j : ℤ)-k ≠ h := by
        intro he
        apply hj
        exact_mod_cast (show (j : ℤ) = (↑((k : ℤ)+h).toNat : ℤ) by omega)
      simp only [f,ite_eq_right hne]
  · have hz (j : ℕ) : (j : ℤ)-k ≠ h := by omega
    simp only [f,hz,ite_false,tsum_zero,causalImpulse,ite_eq_right hk,zero_mul]

set_option maxHeartbeats 650000 in
/-- The stationary covariance generated by a causal inverse satisfies the
population normal equations at every positive lag. -/
theorem innovation_covariance_ar_equation (φ ψ : ℕ → ℝ) (σ : ℝ)
    (hφ : Summable (fun k => ‖φ k‖)) (hψ : Summable (fun k => ‖ψ k‖))
    (hb : ∀ k, ‖ψ k‖ ≤ 1)
    (hrec : ∀ n, ψ (n+1)=∑ j ∈ Finset.range (n+1), φ j*ψ (n-j)) (h : ℕ) :
    innovationCovariance ψ σ ((h : ℤ)+1) =
      ∑' j : ℕ, φ j*innovationCovariance ψ σ ((h : ℤ)-j) := by
  classical
  have hC (k : ℤ) : ‖causalImpulse ψ k‖ ≤ 1 := by
    unfold causalImpulse
    split
    · exact hb _
    · simp
  let f := fun (j k : ℕ) =>
    φ j*(causalImpulse ψ ((k : ℤ)+(h-j : ℤ))*(ψ k*σ))
  let g := fun k : ℕ => ‖ψ k‖*‖σ‖
  have hfg (j k : ℕ) : ‖f j k‖ ≤ ‖φ j‖*g k := by
    have hh := hC ((k : ℤ)+(h-j : ℤ))
    simp only [f,norm_mul,g]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) hh) (norm_nonneg _)
  have hprod := hφ.mul_of_nonneg (hψ.mul_right ‖σ‖) (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hf : Summable (Function.uncurry f) := hprod.of_norm_bounded (fun p => hfg p.1 p.2)
  have hrhs (j : ℕ) : φ j*innovationCovariance ψ σ ((h : ℤ)-j) = ∑' k, f j k := by
    rw [innovation_covariance_overlap ψ σ hψ,tsum_mul_left]
  simp_rw [hrhs]
  rw [← hf.tsum_comm, innovation_covariance_overlap ψ σ hψ]
  apply tsum_congr
  intro k
  have hzero (j : ℕ) (hj : j ∉ Finset.range (k+h+1)) : f j k=0 := by
    have hn : ¬ (0:ℤ) ≤ (k:ℤ)+(h-j:ℤ) := by
      simp only [Finset.mem_range] at hj
      omega
    simp only [f,causalImpulse,ite_eq_right hn,zero_mul,mul_zero]
  rw [tsum_eq_sum hzero]
  have hidx : ((k : ℤ)+((h:ℤ)+1)).toNat = (k+h)+1 := by omega
  rw [causalImpulse,ite_eq_left (by omega : 0 ≤ (k : ℤ)+((h:ℤ)+1)),hidx,hrec,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hn : 0 ≤ (k:ℤ)+(h-j:ℤ) := by omega
  have hval : ((k:ℤ)+(h-j:ℤ)).toNat = k+h-j := by omega
  simp only [f,causalImpulse,ite_eq_left hn,hval,mul_assoc]

/-- The causal recurrence gives the actual identity between the stationary
filter and the autoregressive transfer function on the unit circle. -/
theorem causal_transfer_identity (φ ψ : ℕ → ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (hφ : Summable fun j => ‖φ j‖) (hψ : Summable fun j => ‖ψ j‖) (h0 : ψ 0 = 1)
    (hrec : ∀ n, ψ (n+1) = ∑ j ∈ Finset.range (n+1), φ j*ψ (n-j)) :
    (1-(∑' j : ℕ, (φ j : ℂ)*w^(j+1)))*(∑' j : ℕ, (ψ j : ℂ)*w^j)=1 ∧
      ‖∑' j : ℕ, (φ j : ℂ)*w^(j+1)‖ ≤ ∑' j : ℕ, ‖φ j‖ := by
  let f := fun j : ℕ => (φ j : ℂ)*w^(j+1)
  let g := fun j : ℕ => (ψ j : ℂ)*w^j
  have hf (j : ℕ) : ‖f j‖ = ‖φ j‖ := by simp [f,norm_pow,hw]
  have hg (j : ℕ) : ‖g j‖ = ‖ψ j‖ := by simp [g,norm_pow,hw]
  have hfn : Summable (fun j => ‖f j‖) := by simpa only [hf] using hφ
  have hgn : Summable (fun j => ‖g j‖) := by simpa only [hg] using hψ
  have hprod := hφ.mul_of_nonneg hψ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfg : Summable (fun x : ℕ × ℕ => f x.1*g x.2) :=
    hprod.of_norm_bounded (fun x => by rw [norm_mul,hf,hg])
  have hp := hfn.of_norm.tsum_mul_tsum_eq_tsum_sum_range hgn.of_norm hfg
  have hsum (n : ℕ) : (∑ j ∈ Finset.range (n+1), f j*g (n-j)) = g (n+1) := by
    have hr : (ψ (n+1) : ℂ) = ∑ j ∈ Finset.range (n+1), (φ j:ℂ)*(ψ (n-j):ℂ) := by
      exact_mod_cast hrec n
    simp only [g,hr,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have he : (j+1)+(n-j) = n+1 := by have := Finset.mem_range.mp hj; omega
    unfold f
    rw [← he,pow_add]
    ring
  simp_rw [hsum] at hp
  have hshift := hgn.of_norm.sum_add_tsum_nat_add 1
  simp only [Finset.range_one,Finset.sum_singleton] at hshift
  have hz : g 0 = 1 := by simp [g,h0]
  have hshift' : 1+(∑' j : ℕ, g (j+1)) = ∑' j : ℕ, g j := by
    simpa only [hz, Nat.add_comm 1] using hshift
  change (1-(∑' j, f j))*(∑' j, g j)=1 ∧ ‖∑' j, f j‖ ≤ _
  constructor
  · rw [sub_mul,one_mul,hp]
    linear_combination hshift'.symm
  · simpa only [hf] using norm_tsum_le_tsum_norm hfn

open scoped Matrix.Norms.L2Operator in
/-- The population input to Yule–Walker and the observed return covariance
inherit uniform lower and upper bounds from the actual causal recurrence. -/
theorem causal_record_spectral_margins (φ ψ : ℕ → ℝ) (n l : ℕ)
    (m σ σF : ℝ) (hm : 0 < m) (hσ : 0 < σ) (hF : 0 < σF)
    (hφ : Summable fun j => ‖φ j‖) (hψ : Summable fun j => ‖ψ j‖)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1-m) (hψ0 : ψ 0=1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j)) :
    let γ := innovationCovariance ψ σ
    let S := Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)
    (∀ x, (σ/4)*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      (lagGram l (fun k : ℕ => γ k)) x,x⟫_ℝ) ∧
    S.PosDef ∧ ‖S‖ ≤ σF+4*σ/m^2 := by
  intro γ S
  let : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  let P := fun x : AddCircle (1:ℝ) => ∑' j : ℕ, (φ j : ℂ)*(fourier 1 x)^(j+1)
  have hpower (x : AddCircle (1:ℝ)) (j : ℕ) : fourier (j : ℤ) x = (fourier 1 x)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, fourier_add, ih,pow_succ]
  have hw (x : AddCircle (1:ℝ)) : ‖fourier 1 x‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hP (x : AddCircle (1:ℝ)) : ‖P x‖ ≤ 1-m :=
    (causal_transfer_identity φ ψ (fourier 1 x) (hw x) hφ hψ hψ0 hrec).2.trans hbudget
  have hH (x : AddCircle (1:ℝ)) :
      (1-P x)*(∑' j : ℕ, (ψ j : ℂ)*fourier (j : ℤ) x)=1 := by
    simp_rw [hpower]
    exact (causal_transfer_identity φ ψ (fourier 1 x) (hw x) hφ hψ hψ0 hrec).1
  constructor
  · let a : C(AddCircle (1:ℝ), ℝ) := ⟨fun x => (covarianceFourier 1 γ x).re,
      Complex.continuous_re.comp (covarianceFourier 1 γ).continuous⟩
    have ha (x : AddCircle (1:ℝ)) : covarianceFourier 1 γ x = (a x : ℂ) := by
      change _ = ((covarianceFourier 1 γ x).re : ℂ)
      rw [innovation_covariance_fourier ψ σ hψ, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hb (x : AddCircle (1:ℝ)) : a x ∈ Icc (σ/4) (σ/m^2) := by
      change (covarianceFourier 1 γ x).re ∈ _
      rw [innovation_covariance_fourier ψ σ hψ, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      let H := ∑' j : ℕ, (ψ j : ℂ)*fourier (j : ℤ) x
      change σ*‖H‖^2 ∈ _
      have hnorm := congrArg norm (hH x)
      rw [norm_mul,norm_one] at hnorm
      change ‖1-P x‖*‖H‖ = 1 at hnorm
      have hlo : m ≤ ‖1-P x‖ := by
        have hh := norm_sub_norm_le (1:ℂ) (P x)
        rw [norm_one] at hh
        linarith [hP x]
      have hhi : ‖1-P x‖ ≤ 2 := by
        have hh := norm_sub_le (1:ℂ) (P x)
        rw [norm_one] at hh
        linarith [hP x]
      have hL : 1/2 ≤ ‖H‖ := by
        have hh := mul_le_mul_of_nonneg_right hhi (norm_nonneg H)
        rw [hnorm] at hh
        linarith
      have hU : ‖H‖ ≤ 1/m := by
        apply (le_div_iff₀ hm).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hlo (norm_nonneg H)).trans_eq hnorm
      constructor
      · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 2
        nlinarith only [mul_le_mul_of_nonneg_left hh hσ.le]
      · have hh := pow_le_pow_left₀ (norm_nonneg H) hU 2
        rw [div_pow,one_pow] at hh
        simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hh hσ.le
    exact population_lag_gram_lower_band 1 l γ a (σ/4) (σ/m^2)
      (innovation_covariance_summable ψ σ hψ) (innovation_covariance_even ψ σ hψ) ha hb
  · let γobs := observedReturnCovariance γ σF
    let a : C(AddCircle (1:ℝ), ℝ) := ⟨fun x => (covarianceFourier 1 γobs x).re,
      Complex.continuous_re.comp (covarianceFourier 1 γobs).continuous⟩
    obtain ⟨ha,hform,_⟩ := observed_innovation_filter_symbol ψ hψ P m σ σF hm hσ.le hP hH
    have hS : S.IsHermitian := by
      unfold Matrix.IsHermitian
      ext i j
      change γobs ((j.val : ℤ)-i.val) = γobs ((i.val : ℤ)-j.val)
      rw [← neg_sub]
      exact observed_return_covariance_even γ σF (innovation_covariance_even ψ σ hψ) _
    have h := observed_return_section_spectral_band γobs
      (observed_return_covariance_summable γ σF (innovation_covariance_summable ψ σ hψ))
      a P m σ σF hm hσ.le hF hP ha hform hS
    refine ⟨h.1,?_⟩
    have hspec := hS.spectral_theorem
    rw [hspec,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    exact (Real.norm_of_nonneg (hF.le.trans (h.2 i).1)).trans_le (h.2 i).2

open scoped Matrix.Norms.L2Operator in
/-- On the actual Gaussian return law, one lag event controls the
finite-order Yule–Walker fit with explicit covariance, inversion and
truncation constants. The conclusion is passed directly to the plug-in. -/
theorem causal_gaussian_price_cut_confidence (n depth l : ℕ) (hl : 0 < l)
    (φ ψ : ℕ → ℝ) (A b ρ m σ σF x e a θ floor truth radius : ℝ) (impact : ℝ → ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hb1 : b < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hσ : 0 < σ) (hF : 0 < σF) (hx : 0 < x)
    (hdepth : depth < n) (hld : l ≤ depth) (hθ : θ ≠ 0) (he : 0 ≤ e)
    (hφ : ∀ j, |φ j| ≤ A*b^j) (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0=1)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k)) :
    let γ := innovationCovariance ψ σ
    let K := σF+4*σ/m^2
    let C := σ/(1-ρ^2)
    let S := Paper1Revision27.covarianceSection n (observedReturnCovariance γ σF)
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    let tapRadius := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
    let η := 4*(K/Real.sqrt (2*((n-depth : ℕ):ℝ)))*Real.sqrt x+4*(K/((n-depth : ℕ):ℝ))*x
    (l:ℝ)*e < σ/4 → (depth:ℝ)^2*η+C*((2*(depth:ℝ)+1)*ρ^depth) ≤ e →
    (∀ fit : EuclideanSpace ℝ (Fin l), ‖fit-taps‖ ≤ tapRadius →
      ∃ est, priceCutFromFit hl fit a θ floor impact = some est ∧ |est-truth| ≤ radius) →
    P.real {y | ¬ ∃ est, priceCutFromReturns n depth l hl y a θ floor impact = some est ∧
      |est-truth| ≤ radius} ≤ (Finset.Icc 1 depth).card*(2*Real.exp (-x)) := by
  intro γ K C S P taps tapRadius η hsmall hlag hfit
  have hps : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hψ j)
  have hfs : Summable (fun j => ‖φ j‖) :=
    ((summable_geometric_of_lt_one hb hb1).mul_left A).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => hφ j)
  have ⟨hG,hS,hK⟩ := causal_record_spectral_margins φ ψ n l m σ σF hm hσ hF
    hfs hps hbudget hψ0 hrec
  have hc (j : ℕ) : |γ (j : ℤ)| ≤ C*ρ^j :=
    innovation_covariance_geometric_decay ψ σ ρ hσ.le hρ hρ1 hψ j
  have heven := innovation_covariance_even ψ σ hps
  have hρ2 : ρ^2 < 1 := by
    have hh := mul_pos (sub_pos.mpr hρ1) (show 0 < 1+ρ by positivity)
    nlinarith only [hh]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCb (j : ℤ) : |γ j| ≤ C := by
    have hB (j : ℕ) : |γ (j : ℤ)| ≤ C := (hc j).trans
      (mul_le_of_le_one_right hC (pow_le_one₀ hρ hρ1.le))
    cases j with
    | ofNat j => exact hB j
    | negSucc j =>
      change |innovationCovariance ψ σ (-(↑(j+1):ℤ))| ≤ C
      rw [heven]
      exact hB (j+1)
  have hψb (j : ℕ) : ‖ψ j‖ ≤ 1 := (hψ j).trans (pow_le_one₀ hρ hρ1.le)
  have hY (i : Fin l) : γ ((i.val : ℤ)+1) = ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j) :=
    innovation_covariance_ar_equation φ ψ σ hfs hps hψb hrec i.val
  obtain ⟨htrue,htail⟩ := population_yule_walker_tail l γ φ A C b hA hC hb hb1
    hCb hφ heven hY
  have hη : 0 ≤ η := by
    have hK0 : 0 < K := by dsimp [K]; positivity
    dsimp [η]
    positivity
  refine observed_price_cut_confidence n depth l hl γ σF K C ρ x (σ/4) e a θ floor truth radius
    taps _ impact heven hx hdepth hld (by dsimp [K]; positivity) hθ he hsmall hc
    hS.posSemidef hK ?_ hG htrue ?_
  · intro j hj
    exact (uniform_lag_inversion_radius depth j C ρ η (hj.trans hld) hC hρ hρ1.le hη).trans hlag
  · intro fit h
    apply hfit fit (h.trans ?_)
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hsmall.le)
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (finite_tap_norm l φ A b hb hb1 hφ) (by positivity))) htail

/-- The geometric AR majorant has a constant independent of the
population and the pre-cut equilibrium point. -/
theorem finite_population_uniform_taps {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a t c b μ floor D U : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hμ : 0 < μ)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hD : D ∈ Icc floor 1)
    (hU : ∑ i ∈ s, w i ≤ U) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    ∀ j, |populationTap s w r D a (dealerImpact a t c D) j| ≤
      (1+(c/t)*(U/μ))*b^j := by
  intro j
  have hW : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hD0 : 0 < D := by linarith [hD.1]
  have htD : a ≤ D := by linarith [hD.1]
  have hd := (dealer_den_band a t floor D ha ht hf hD).1
  have hI : 0 ≤ dealerImpact a t c D := mul_nonneg hD0.le (div_nonneg hc.le (ht.le.trans hd))
  have h := population_tap_geometric s w r D a (dealerImpact a t c D) b μ
    hD0 htD ha hI (hfμ.trans hD.1) hμ hb hw hr j
  have hi : dealerImpact a t c D/D ≤ c/t := by
    rw [dealerImpact,mul_comm D,mul_div_cancel_right₀ _ hD0.ne']
    exact div_le_div_of_nonneg_left hc.le ht hd
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  exact add_le_add ((div_le_one hD0).2 htD)
    (mul_le_mul hi (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right hW (by linarith [hD.2])).trans hU) hμ.le)
        (by positivity) (by positivity))

/-- The manuscript's effective budget is exactly the absolute tap sum for
a nonnegative population. Therefore its strict slack is the AR slack used
in the covariance argument. -/
theorem finite_population_ar_budget {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a D k b : ℝ) (hD : 0 < D) (ha : 0 ≤ a) (hDa : a ≤ D) (hk : 0 ≤ k)
    (hb1 : b < 1) (hDb : b < D) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    (∑' j : ℕ, ‖populationTap s w r D a k j‖) =
      a/D+(k/D)*finiteStieltjes s (effectiveMass w r D a) r 1 := by
  have hp (j : ℕ) : 0 ≤ populationTap s w r D a k j := by
    unfold populationTap
    apply add_nonneg
    · split <;> positivity
    · apply mul_nonneg (div_nonneg hk hD.le)
      apply Finset.sum_nonneg
      intro i hi
      unfold effectiveMass
      exact mul_nonneg (div_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr hDa))
        (sub_nonneg.mpr ((hr i hi).2.trans hDb.le))) (pow_nonneg (hr i hi).1 _)
  simp_rw [Real.norm_of_nonneg (hp _)]
  simpa using infinite_population_ar_transform s w r D a k 1 zero_lt_one
    (fun i hi => ⟨(hr i hi).1,(hr i hi).2.trans_lt hb1⟩)

/-- Finite-sample confidence for the concrete price-only restriction fit.
The numerical premises compare explicit radii with the model margins. -/
theorem finite_population_gaussian_price_cut {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (n depth l : ℕ) (hl : 0 < l) (ψ : ℕ → ℝ)
    (a t c θ b μ floor D R δ ν M U ρ m σ σF x e : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : a+t < floor) (hfμ : b+μ ≤ floor) (hμ : 0 < μ)
    (hD : D ∈ Icc floor 1) (hR : R ∈ Icc floor 1) (hδ : 0 < δ) (hleft : floor ≤ R-δ)
    (hν : 0 < ν) (hM : 0 < M) (hMlow : M ≤ ∑ i ∈ s, w i) (hU : ∑ i ∈ s, w i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hPre : D-1+dealerImpact a t c D*finiteStieltjes s w r D=0)
    (hPost : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R=0)
    (hSlope : ∀ z ∈ interior (Icc (R-δ) 1),
      ν ≤ deriv (fun u => u-1+θ*dealerImpact a t c u*finiteStieltjes s w r u) z)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (hσ : 0 < σ) (hF : 0 < σF)
    (hx : 0 < x) (he : 0 ≤ e) (hdepth : depth < n) (hld : l ≤ depth)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0=1)
    (hrec : let φ := populationTap s w r D a (dealerImpact a t c D)
      ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*ψ (j-k))
    (hbudget : a/D+(dealerImpact a t c D/D)*
      finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m) :
    let I := dealerImpact a t c
    let S := finiteStieltjes s w r
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Paper1Revision27.covarianceSection n (observedReturnCovariance (innovationCovariance ψ σ) σF))
    let C := σ/(1-ρ^2)
    let Kobs := σF+4*σ/m^2
    let A := 1+(c/t)*(U/μ)
    let q := c/t+c*(1+2/Real.sqrt ((floor-a)^2-t^2))/t^2
    let K := θ*(c/t)
    let L := U/μ^2
    let H := U/μ
    let η := 4*(Kobs/Real.sqrt (2*((n-depth : ℕ):ℝ)))*Real.sqrt x+4*(Kobs/((n-depth : ℕ):ℝ))*x
    let tap := (Real.sqrt l*e+l*e*Real.sqrt (A^2/(1-b^2))+
      Real.sqrt l*(A*C*b^l/(1-b)))/(σ/4-l*e)
    let tail := A/floor*(b/floor)^l/(1-b/floor)
    let E := reconstructionRadius l a floor tap tail (c*t/2) q
      (A/(floor-b)+1+a/floor^2) ((c/t)*H)
    let Δ := 2*(K*E)/ν
    let radius := (|a| * Δ/floor^2)*((H+E)/(M/2))+
      (1+|a|/floor)*(E/(M/2)+H*(E+L*Δ)/(M/2)^2)
    (l:ℝ)*e < σ/4 → (depth:ℝ)^2*η+C*((2*(depth:ℝ)+1)*ρ^depth) ≤ e →
    Real.sqrt l*(floor^l)⁻¹*tap+tail ≤ 1 →
    E ≤ M/2 → Δ ≤ min δ (θ*(c/2)*M/(1+θ*((c/t)*L+q*H))) →
    P.real {y | ¬ ∃ est, priceCutFromReturns n depth l hl y a θ floor I = some est ∧
      |est-priceCutBudget a R (S 1) (S R)| ≤ radius} ≤ (Finset.Icc 1 depth).card*(2*Real.exp (-x)) := by
  intro I S P C Kobs A q K L H η tap tail E Δ radius hsmall hlag htr hE hΔ
  have hU0 : 0 ≤ U := hM.le.trans (hMlow.trans hU)
  have hD0 : 0 < D := by linarith [hD.1]
  have hI : 0 ≤ I D := mul_nonneg hD0.le
    (div_nonneg hc.le (ht.le.trans (dealer_den_band a t floor D ha ht hf hD).1))
  let φ := populationTap s w r D a (I D)
  have hφ : ∀ j, |φ j| ≤ A*b^j :=
    finite_population_uniform_taps s w r a t c b μ floor D U ha ht hc hb hμ hf hfμ hD hU hw hr
  have hslack : (∑' j, ‖φ j‖) ≤ 1-m := by
    change (∑' j, ‖populationTap s w r D a (I D) j‖) ≤ 1-m
    rw [finite_population_ar_budget s w r a D (I D) b hD0 ha (by linarith [hD.1]) hI hb1
      (by linarith [hD.1]) hw hr]
    exact hbudget
  refine causal_gaussian_price_cut_confidence n depth l hl φ ψ A b ρ m σ σF x e a θ floor
    (priceCutBudget a R (S 1) (S R)) radius I (by dsimp [A]; positivity) hb hb1 hρ hρ1
    hm hσ hF hx hdepth hld hθ.ne' he hφ hψ hψ0 hslack hrec hsmall hlag ?_
  intro fit hfit
  exact price_cut_finite_population_fit s w r hl fit a t c θ b μ floor D R δ ν M U A tap
    ha ht hc hθ hb hf hfμ hμ hD hR hδ hleft hν hM (by dsimp [A]; positivity) hMlow hU hw hr
    hPre hPost hSlope hφ hfit htr hE hΔ

set_option maxHeartbeats 750000 in
/-- Finite-dimensional dual certificate for a lower approximation bound.
The signed weights are obtained by norming the payoff vector in the
quotient by the regression graph. -/
theorem finite_signed_approximation_dual {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : E →ₗ[ℝ] (ι → ℝ)) (g : ι → ℝ) (L : ℝ)
    (hL : ∀ p : E, L ≤ max ‖g-M p‖ ‖p‖) :
    ∃ δ : ι → ℝ, (∑ i, |δ i|) ≤ 1 ∧
      (∀ p, |∑ i, δ i*M p i| ≤ ‖p‖) ∧ L ≤ ∑ i, δ i*g i := by
  classical
  let E' := (ι → ℝ) × E
  let G : E →ₗ[ℝ] E' := M.prod LinearMap.id
  let V := LinearMap.range G
  have : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range G
  let : IsClosed (V : Set E') := V.closed_of_finiteDimensional
  let mk : E' →ₗ[ℝ] (E' ⧸ V) := V.mkQ
  let x : E' := (g,0)
  have hx : L ≤ ‖mk x‖ := by
    by_contra! h
    obtain ⟨u,hu,hun⟩ := Submodule.Quotient.norm_mk_lt (mk x) (sub_pos.mpr h)
    change mk u=mk x at hu
    have hk : x-u ∈ V := by
      rw [← V.ker_mkQ]
      change mk (x-u) = 0
      rw [map_sub,hu,sub_self]
    obtain ⟨p,hp⟩ := hk
    have he : u = x-G p := by rw [hp,sub_sub_cancel]
    have hn : ‖u‖ = max ‖g-M p‖ ‖p‖ := by
      rw [he]
      change max ‖g-M p‖ ‖0-p‖ = _
      rw [zero_sub,norm_neg]
    linarith only [hL p,hn,hun]
  obtain ⟨f,hf,hfx⟩ := exists_dual_vector'' ℝ (mk x)
  let F : E' →ₗ[ℝ] ℝ := f.toLinearMap.comp mk
  have hF (u : E') : ‖F u‖ ≤ ‖u‖ := by
    calc
      _ ≤ ‖f‖ * ‖mk u‖ := f.le_opNorm _
      _ ≤ ‖mk u‖ := mul_le_of_le_one_left (norm_nonneg _) hf
      _ ≤ ‖u‖ := Submodule.Quotient.norm_mk_le V u
  let J : (ι → ℝ) →ₗ[ℝ] ℝ := F.comp (LinearMap.inl ℝ (ι → ℝ) E)
  let δ := fun i => J (Pi.single i 1)
  have hJ (v : ι → ℝ) : J v = ∑ i, δ i*v i := by
    have he : (∑ i, v i • Pi.single i (1:ℝ)) = v := by
      simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
      exact Finset.univ_sum_single v
    conv_lhs => rw [← he]
    simp_rw [map_sum,map_smul,smul_eq_mul,δ,mul_comm]
  have hJnorm (v : ι → ℝ) : |J v| ≤ ‖v‖ := by
    unfold J
    rw [LinearMap.comp_apply,LinearMap.inl_apply]
    have h := hF (v,0)
    change |F (v,0)| ≤ max ‖v‖ ‖(0:E)‖ at h
    simpa only [norm_zero,max_eq_left (norm_nonneg v)] using h
  refine ⟨δ,?_,?_,?_⟩
  · let v := fun i => if 0 ≤ δ i then (1:ℝ) else -1
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
      unfold v
      split <;> simp)
    have he : J v = ∑ i, |δ i| := by
      rw [hJ]
      apply Finset.sum_congr rfl
      intro i _
      unfold v
      split
      · rw [mul_one,abs_of_nonneg ‹0 ≤ δ i›]
      · rw [mul_neg,mul_one,abs_of_neg (lt_of_not_ge ‹¬0 ≤ δ i›)]
    rw [← he]
    exact (le_abs_self _).trans ((hJnorm v).trans hv)
  · intro p
    have hzero : F (G p) = 0 := by
      change f (V.mkQ (G p)) = 0
      rw [show V.mkQ (G p) = 0 from (Submodule.Quotient.mk_eq_zero V).mpr ⟨p,rfl⟩,map_zero]
    have hp : (M p, (0:E)) + (0,p) = G p := by
      change (M p+0,(0:E)+p) = (M p,p)
      simp
    have he : J (M p) = -F (0,p) := by
      have he' := congrArg F hp
      rw [map_add,hzero] at he'
      change J (M p)+F (0,p)=0 at he'
      linarith only [he']
    rw [← hJ,he,abs_neg]
    have h := hF (0,p)
    change |F (0,p)| ≤ max ‖(0:ι → ℝ)‖ ‖p‖ at h
    simpa only [norm_zero,max_eq_right (norm_nonneg p)] using h
  · rw [← hJ]
    exact hx.trans_eq hfx.symm

/-- The confidence parameter chosen from the number of positive return
lags gives exactly the requested failure probability. -/
theorem price_lag_failure_level (depth : ℕ) (β : ℝ)
    (hd : 0 < depth) (hβ : 0 < β) (hβ1 : β < 1) :
    let x := Real.log (2*(depth:ℝ)/β)
    0 < x ∧ (Finset.Icc 1 depth).card*(2*Real.exp (-x)) = β := by
  intro x
  have hd1 : (1:ℝ) ≤ depth := by exact_mod_cast hd
  have hpos : 0 < 2*(depth:ℝ)/β := by positivity
  constructor
  · apply Real.log_pos
    apply (one_lt_div hβ).2
    linarith
  · have hcard : (Finset.Icc 1 depth).card = depth := by simp [Nat.card_Icc]
    rw [hcard]
    dsimp [x]
    rw [Real.exp_neg,Real.exp_log hpos]
    field_simp

set_option maxHeartbeats 500000 in
/-- A lower bound on weighted polynomial approximation on a finite grid
gives atomic signed weights with small finite moment norm and a large
Stieltjes value. -/
theorem finite_stieltjes_signed_certificate {ι : Type*} [Fintype ι]
    (N : ℕ) (r : ι → ℝ) (z B ε L : ℝ) (hB : 0 < B) (he : 0 < ε)
    (hLower : ∀ p : EuclideanSpace ℝ (Fin N), L ≤
      max ‖fun i => B/(z-r i)-(B/ε)*(∑ j : Fin N, p j*(r i)^j.val)‖ ‖p‖) :
    ∃ ω : ι → ℝ, (∑ i, |ω i|) ≤ B ∧
      ‖(WithLp.toLp 2 (fun j : Fin N => ∑ i, ω i*(r i)^j.val) :
        EuclideanSpace ℝ (Fin N))‖ ≤ ε ∧ L ≤ finiteStieltjes Finset.univ ω r z := by
  let M : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun p i => (B/ε)*(∑ j : Fin N, p j*(r i)^j.val)
    map_add' := fun p q => by
      ext i
      simp only [Pi.add_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
    map_smul' := fun x p => by
      ext i
      simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul, RingHom.id_apply]
      simp_rw [mul_assoc,← Finset.mul_sum]
      ring }
  obtain ⟨δ,hTV,hMom,hTarget⟩ := finite_signed_approximation_dual M
    (fun i => B/(z-r i)) L hLower
  let ω := fun i => B*δ i
  refine ⟨ω,?_,?_,?_⟩
  · simp only [ω,abs_mul,abs_of_pos hB,← Finset.mul_sum]
    exact mul_le_of_le_one_right hB.le hTV
  · let μ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j : Fin N => ∑ i, ω i*(r i)^j.val)
    change ‖μ‖ ≤ ε
    have hd : (∑ i, δ i*M μ i) = ‖μ‖^2/ε := by
      unfold M
      change (∑ i, δ i*((B/ε)*(∑ j : Fin N, μ j*(r i)^j.val))) = _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      have hterm (i : ι) : δ i*(B/ε*(μ j*(r i)^j.val)) = (μ j/ε)*(ω i*(r i)^j.val) := by
        unfold ω
        ring
      simp_rw [hterm,← Finset.mul_sum]
      change μ j/ε*μ j = (μ j)^2/ε
      ring
    have hh := hMom μ
    rw [hd,abs_of_nonneg (by positivity)] at hh
    have ht := (div_le_iff₀ he).1 hh
    by_contra! hn
    nlinarith only [ht,mul_pos (sub_pos.mpr hn) (he.trans hn)]
  · refine hTarget.trans_eq ?_
    unfold finiteStieltjes
    apply Finset.sum_congr rfl
    intro i _
    unfold ω
    ring

/-- Atomic signed weights with a bounded support and variation have an
explicit squared moment tail, as needed for Gaussian spectral comparison. -/
theorem finite_signed_moment_tail {ι : Type*} [Fintype ι]
    (r ω : ι → ℝ) (N : ℕ) (B b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1)
    (hr : ∀ i, r i ∈ Icc 0 b) (hB : ∑ i, |ω i| ≤ B) :
    let q := fun j : ℕ => ∑ i, ω i*(r i)^j
    Summable (fun j => (q (N+j))^2) ∧
      (∑' j : ℕ, (q (N+j))^2) ≤ B^2*b^(2*N)/(1-b^2) := by
  intro q
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun i _ => abs_nonneg (ω i)).trans hB
  have hq (j : ℕ) : |q j| ≤ B*b^j := by
    calc
      _ ≤ ∑ i, |ω i*(r i)^j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |ω i| * b^j := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (pow_nonneg (hr i).1 _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).1 (hr i).2 j) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hB (pow_nonneg hb _)
  have hb2 : b^2 < 1 := by
    have hh := mul_pos (sub_pos.mpr hb1) (show 0 < 1+b by positivity)
    nlinarith only [hh]
  have hs := (summable_geometric_of_lt_one (sq_nonneg b) hb2).mul_left (B^2*b^(2*N))
  have ht (j : ℕ) : (q (N+j))^2 ≤ (B^2*b^(2*N))*(b^2)^j := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hq (N+j)) 2
    rw [sq_abs,mul_pow, ← pow_mul, Nat.add_mul, pow_add, mul_comm j 2, mul_comm N 2, pow_mul b 2 j,
      ← mul_assoc] at hh
    exact hh
  have h := hs.of_nonneg_of_le (fun _ => sq_nonneg _) ht
  refine ⟨h,(h.tsum_le_tsum ht hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg b) hb2,div_eq_mul_inv]

end Paper1Revision33
