import PublicationRevision95c3
import PublicationRevision95c7

/-!
# Paper 1, Revision 95c, part 11: two clauses restated as printed

* `supp_S11_1_iv_along`, `supp_S11_1_iv_lengths`: Proposition S11.1(iv) along any sequence of Nash equilibria at growing record
  lengths. No equilibrium is assumed at other lengths.
* `supp_S8_4_ii_order`: in Theorem S8.4(ii) the gap between the price paths is `O(|d|³)` without any condition on the dealer's
  kernel. The printed bound itself needs its two denominators to be positive (`supp_S8_4_ii_counterexample`).
-/

namespace Paper1Revision95C

section Hide

open Filter Topology Set MeasureTheory ProbabilityTheory InformationTheory Paper1Revision52 Paper1Revision54

variable {P : ℝ → ℝ} {α k L δ0 c N n : ℝ}

/-- **Proposition S11.1(iv).** `M ≥ 2` groups choose positions on the line. Take Nash equilibria `p i` at record lengths
`R i` that grow without bound along `l` (a sequence, or any other index), in which the distance from the preferred position
of group `g` to the nearest other group stays bounded. Then `lim sup P_d(cNδ_gⁿ) ≤ α + c_{d,g} (lim sup Δ_g²)/L_g`. -/
theorem supp_S11_1_iv_along {κ : Type*} (l : Filter κ) [l.NeBot] (R : κ → ℝ) (hR : Tendsto R l atTop) {M : ℕ} (hM : 2 ≤ M) (hn : 0 < n) (hcont : ContinuousAt P 0) (hmono : MonotoneOn P (Ici 0))
    (h0 : P 0 ≤ α) (hP0 : ∀ J, 0 ≤ P J) (hc : 0 < c) (kd Lg po : Fin M → ℝ) (g : Fin M) (hk : 0 ≤ kd g) (hL : 0 < Lg g)
    (p : κ → Fin M → ℝ)
    (hp : ∀ᶠ i in l, IsPositionNash P kd Lg po c (R i) n (p i)) {D : ℝ}
    (hD : ∀ᶠ i in l, nearest g (p i) (po g) ≤ D) :
    limsup (fun i => P (c*R i*nearest g (p i) (p i g)^n)) l ≤
      α+kd g*limsup (fun i => nearest g (p i) (po g)^2) l/Lg g := by
  have hne : Nonempty {j : Fin M // j ≠ g} := by
    have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr hM
    obtain ⟨j, hj⟩ := exists_ne g
    exact ⟨⟨j, hj⟩⟩
  have hnn (q : Fin M → ℝ) (x : ℝ) : 0 ≤ nearest g q x := Real.iInf_nonneg fun _ => abs_nonneg _
  have hD0 : 0 ≤ D := by
    obtain ⟨i, hi⟩ := hD.exists
    exact (hnn (p i) (po g)).trans hi
  set S := limsup (fun i => nearest g (p i) (po g)^2) l with hS
  have hbdd : IsBoundedUnder (· ≤ ·) l fun i => nearest g (p i) (po g)^2 :=
    isBoundedUnder_of_eventually_le (a := D^2) (hD.mono fun i hi => pow_le_pow_left₀ (hnn _ _) hi 2)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ⟨0, fun a ha => ?_⟩ ?_
  · obtain ⟨N, hN⟩ := (eventually_map.mp ha).exists
    exact (hP0 _).trans hN
  set e := ε/3 with he
  have he0 : 0 < e := by positivity
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp hcont e he0
  set b := (η/2)^(1/n) with hb'
  have hb0 : 0 < b := by positivity
  have hbn : b^n = η/2 := by rw [hb', ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one]
  have hP1 : P (b^n) ≤ α+e := by
    have h1 := hb (x := b^n) (by rw [Real.dist_eq, sub_zero, hbn, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hlim : Tendsto (fun N : ℝ => b*(c*N)^(-(1/n))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < 1/n by positivity)).comp (tendsto_id.const_mul_atTop hc)
    have := h1.const_mul b; rwa [mul_zero] at this
  have hlim2 : Tendsto (fun N : ℝ => kd g*(2*D*(b*(c*N)^(-(1/n)))+(b*(c*N)^(-(1/n)))^2)) atTop (𝓝 0) := by
    have := ((hlim.const_mul (2*D)).add (hlim.pow 2)).const_mul (kd g); simpa using this
  have hkL : 0 < Lg g/(kd g+1) := by positivity
  have hS2 : ∀ᶠ i in l, nearest g (p i) (po g)^2 < S+e*(Lg g/(kd g+1)) :=
    eventually_lt_of_limsup_lt (by rw [← hS]; linarith [mul_pos he0 hkL]) hbdd
  filter_upwards [hS2, hR.eventually (hlim2.eventually (gt_mem_nhds (mul_pos he0 hL))), hR.eventually (eventually_gt_atTop 0),
    hp, hD] with i h1 h2 hN hpi hDi
  set N := R i with hNdef
  have hcN : 0 < c*N := by positivity
  set h := b*(c*N)^(-(1/n)) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : Fin M // j ≠ g} => |po g-p i j|)
  -- move to the nearest other group, plus `h`
  have h3 := hpi g (p i j+h)
  unfold positionCost at h3
  have h4 : nearest g (p i) (p i j+h) ≤ h := by
    refine (ciInf_le (Set.finite_range _).bddBelow j).trans ?_
    rw [add_sub_cancel_left, abs_of_pos hh0]
  have h5 : c*N*nearest g (p i) (p i j+h)^n ≤ b^n := by
    have h6 := Real.rpow_le_rpow (hnn _ _) h4 hn.le
    have h7 : c*N*h^n = b^n := by
      rw [hh, Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul hcN.le, neg_mul, one_div_mul_cancel hn.ne',
        Real.rpow_neg_one]
      field_simp
    rw [← h7]; exact mul_le_mul_of_nonneg_left h6 hcN.le
  have h8 : P (c*N*nearest g (p i) (p i j+h)^n) ≤ α+e :=
    (hmono (mul_nonneg hcN.le (Real.rpow_nonneg (hnn _ _) _)) (Real.rpow_nonneg hb0.le _) h5).trans hP1
  have hdist : |po g-p i j| = nearest g (p i) (po g) := hj
  have h9 : (p i j+h-po g)^2 ≤ nearest g (p i) (po g)^2+(2*D*h+h^2) := by
    have a1 : |p i j+h-po g| ≤ nearest g (p i) (po g)+h := by
      rw [← hdist, abs_sub_comm (po g)]
      calc |p i j+h-po g| = |(p i j-po g)+h| := by congr 1; ring
        _ ≤ |p i j-po g|+|h| := abs_add_le _ _
        _ = _ := by rw [abs_of_pos hh0]
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    rw [sq_abs] at a2
    nlinarith [mul_le_mul_of_nonneg_right hDi hh0.le]
  have h10 := mul_le_mul_of_nonneg_left h9 hk
  have h11 := mul_le_mul_of_nonneg_left h8 hL.le
  have h12 : 0 ≤ kd g*(p i g-po g)^2 := by positivity
  have h13 : kd g*(nearest g (p i) (po g)^2) ≤ kd g*S+e*Lg g := by
    have a1 := mul_le_mul_of_nonneg_left h1.le hk
    have a2 : kd g*(e*(Lg g/(kd g+1))) ≤ e*Lg g := by
      rw [show kd g*(e*(Lg g/(kd g+1))) = (e*Lg g)*(kd g/(kd g+1)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  have h14 : Lg g*P (c*N*nearest g (p i) (p i g)^n) ≤ Lg g*(α+kd g*S/Lg g+ε) := by
    have e1 : Lg g*(α+kd g*S/Lg g+ε) = kd g*S+Lg g*(α+3*e) := by rw [he]; field_simp; ring
    rw [e1]
    linarith
  exact le_of_mul_le_mul_left h14 hL

/-- **Proposition S11.1(iv) along the record lengths `N = 1, 2, …`**, or along any subsequence of them. -/
theorem supp_S11_1_iv_lengths {M : ℕ} (hM : 2 ≤ M) (hn : 0 < n) (hcont : ContinuousAt P 0) (hmono : MonotoneOn P (Ici 0))
    (h0 : P 0 ≤ α) (hP0 : ∀ J, 0 ≤ P J) (hc : 0 < c) (kd Lg po : Fin M → ℝ) (g : Fin M) (hk : 0 ≤ kd g) (hL : 0 < Lg g)
    (len : ℕ → ℕ) (hlen : Tendsto len atTop atTop) (p : ℕ → Fin M → ℝ)
    (hp : ∀ i, IsPositionNash P kd Lg po c (len i) n (p i)) {D : ℝ} (hD : ∀ i, nearest g (p i) (po g) ≤ D) :
    limsup (fun i : ℕ => P (c*len i*nearest g (p i) (p i g)^n)) atTop ≤
      α+kd g*limsup (fun i : ℕ => nearest g (p i) (po g)^2) atTop/Lg g :=
  supp_S11_1_iv_along atTop (fun i => (len i:ℝ)) (tendsto_natCast_atTop_atTop.comp hlen) hM hn hcont hmono h0 hP0 hc kd Lg
    po g hk hL p (Eventually.of_forall hp) (Eventually.of_forall hD)

end Hide

section Halt

open Finset Paper1Revision55b

/-- A discrete growth bound: `a_t ≤ A + q Σ_{j<t} a_j` for `t < T` gives `a_t ≤ A (1+q)^t`. -/
theorem discrete_growth {A q : ℝ} (hq : 0 ≤ q) {T : ℕ} {a : ℕ → ℝ} (h : ∀ t < T, a t ≤ A+q*∑ j ∈ range t, a j) :
    ∀ t < T, a t ≤ A*(1+q)^t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have h1 : ∑ j ∈ range t, a j ≤ ∑ j ∈ range t, A*(1+q)^j :=
      sum_le_sum fun j hj => ih j (mem_range.mp hj) ((mem_range.mp hj).trans ht)
    have h2 : q*∑ j ∈ range t, (1+q)^j = (1+q)^t-1 := by
      have := mul_geom_sum (1+q) t; rwa [add_sub_cancel_left] at this
    calc a t ≤ A+q*∑ j ∈ range t, a j := h t ht
      _ ≤ A+q*∑ j ∈ range t, A*(1+q)^j := by linarith [mul_le_mul_of_nonneg_left h1 hq]
      _ = A+A*(q*∑ j ∈ range t, (1+q)^j) := by rw [← mul_sum]; ring
      _ = _ := by rw [h2]; ring

theorem conv_bound {t : ℕ} {a s : ℕ → ℝ} {Q : ℝ} (h : ∀ m < t, |a m| ≤ Q) :
    |∑ m ∈ range t, a m*s (t-1-m)| ≤ Q*∑ j ∈ range t, |s j| := by
  calc |∑ m ∈ range t, a m*s (t-1-m)| ≤ ∑ m ∈ range t, |a m*s (t-1-m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range t, Q*|s (t-1-m)| := sum_le_sum fun m hm => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h m (mem_range.mp hm)) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, sum_range_reflect (fun j => |s j|) t]

/-- **Theorem S8.4(ii), the order in `d`.** For every dealer rule `(λ, k̂)`, center `c`, number of dates and weight there is one
`C` such that the price paths of the Gauss and the Radau economy differ by at most `C |d|³` times the largest exogenous order,
for every spacing with `|c| + |d| ≤ 1`. -/
theorem supp_S8_4_ii_order (W c σ lam : ℝ) (khat : ℕ → ℝ) (T : ℕ) (hW : 0 ≤ W) (hσ : σ^2 = 1/3) (hσ0 : 0 ≤ σ)
    (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, |c|+|d| ≤ 1 → ∀ (x z sG sR : ℕ → ℝ) (E : ℝ),
      IsDealerPath lam (kG W c d σ) khat x z T sG → IsDealerPath lam (kR W c d) khat x z T sR →
      (∀ t < T, |x t+z t| ≤ E) → ∀ t < T, |pricePath sG t-pricePath sR t| ≤ C*|d|^3*E := by
  set H : ℝ := ∑ m ∈ range T, |khat m| with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => abs_nonneg _
  set q : ℝ := lam*(W+H) with hq
  have hq0 : 0 ≤ q := by positivity
  set B : ℝ := lam*(2*W*2^T)*(T*(lam*(1+q)^T)) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨T*(B*(1+q)^T), by positivity, fun d hd x z sG sR E hG hR hE => ?_⟩
  have hσ1 : σ ≤ 1 := by nlinarith
  have hnode (y : ℝ) (hy : |y| ≤ 1) (m : ℕ) : |(c+d*y)^m| ≤ 1 := by
    rw [abs_pow]
    refine pow_le_one₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_)
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg d)]
  have hkG (m : ℕ) : |kG W c d σ m| ≤ W := by
    unfold kG
    have a1 := hnode σ (by rw [abs_of_nonneg hσ0]; exact hσ1) m
    have a2 := hnode (-σ) (by rw [abs_neg, abs_of_nonneg hσ0]; exact hσ1) m
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ W/2 by positivity)]
    nlinarith
  have hkR (m : ℕ) : |kR W c d m| ≤ W := by
    unfold kR
    have a1 := hnode (-1) (by norm_num) m
    have a2 := hnode (1/3) (by norm_num [abs_of_pos]) m
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ W/4 by positivity), abs_of_nonneg (show 0 ≤ 3*W/4 by positivity)]
    nlinarith
  have hkh (m : ℕ) (hm : m < T) : |khat m| ≤ H :=
    single_le_sum (f := fun m => |khat m|) (fun _ _ => abs_nonneg _) (mem_range.mpr hm)
  have hgap (m : ℕ) (hm : m < T) : |kG W c d σ m-kR W c d m| ≤ 2*W*2^T*|d|^3 := by
    refine (kernel_gap_le_all W c d σ hW hσ hσ0 m).trans ?_
    have a1 : ((m.choose 3:ℕ):ℝ) ≤ 2^T := by
      calc ((m.choose 3:ℕ):ℝ) ≤ ((2^m:ℕ):ℝ) := by exact_mod_cast Nat.choose_le_two_pow m 3
        _ = 2^m := by push_cast; ring
        _ ≤ 2^T := pow_le_pow_right₀ (by norm_num) hm.le
    have a2 : (|c|+|d|)^(m-3) ≤ 1 := pow_le_one₀ (by positivity) hd
    calc 2*W*(m.choose 3:ℝ)*|d|^3*(|c|+|d|)^(m-3) ≤ 2*W*(m.choose 3:ℝ)*|d|^3*1 :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
      _ ≤ 2*W*2^T*|d|^3 := by rw [mul_one]; gcongr
  have hstep (k s : ℕ → ℝ) (h : IsDealerPath lam k khat x z T s) (t : ℕ) (ht : t < T) :
      s t = lam*(x t+z t+∑ m ∈ range t, (k m-khat m)*s (t-1-m)) := by
    rw [h t ht, add_sub_assoc, ← sum_sub_distrib]
    congr 2; exact sum_congr rfl fun _ _ => by ring
  -- size of the order flow in the Radau economy
  have hsR : ∀ t < T, |sR t| ≤ lam*E*(1+q)^t := by
    refine discrete_growth hq0 fun t ht => ?_
    rw [hstep _ _ hR t ht, abs_mul, abs_of_nonneg hlam]
    have a1 := conv_bound (t := t) (a := fun m => kR W c d m-khat m) (s := sR) (Q := W+H) fun m hm =>
      (abs_sub _ _).trans (add_le_add (hkR m) (hkh m (hm.trans ht)))
    have a2 := (abs_add_le (x t+z t) (∑ m ∈ range t, (kR W c d m-khat m)*sR (t-1-m))).trans (add_le_add (hE t ht) a1)
    have := mul_le_mul_of_nonneg_left a2 hlam
    rw [hq]; linarith
  intro t ht
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE t ht)
  have h1q : 1 ≤ 1+q := by linarith
  have hsum (u : ℕ) (hu : u < T) : ∑ j ∈ range u, |sR j| ≤ T*(lam*(1+q)^T)*E := by
    calc ∑ j ∈ range u, |sR j| ≤ ∑ _j ∈ range u, lam*(1+q)^T*E := sum_le_sum fun j hj => by
          refine (hsR j ((mem_range.mp hj).trans hu)).trans ?_
          have := pow_le_pow_right₀ h1q ((mem_range.mp hj).trans hu).le
          have := mul_le_mul_of_nonneg_left this (mul_nonneg hlam hE0)
          linarith
      _ = u*(lam*(1+q)^T*E) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ T*(lam*(1+q)^T*E) := mul_le_mul_of_nonneg_right (by exact_mod_cast hu.le) (by positivity)
      _ = _ := by ring
  -- the gap between the order flows
  have hgs : ∀ u < T, |sG u-sR u| ≤ B*|d|^3*E*(1+q)^u := by
    refine discrete_growth hq0 fun u hu => ?_
    have e : sG u-sR u = lam*(∑ m ∈ range u, (kG W c d σ m-khat m)*(fun j => sG j-sR j) (u-1-m)+
        ∑ m ∈ range u, (kG W c d σ m-kR W c d m)*sR (u-1-m)) := by
      rw [hstep _ _ hG u hu, hstep _ _ hR u hu, ← mul_sub, ← sum_add_distrib, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [e, abs_mul, abs_of_nonneg hlam]
    have a1 := conv_bound (t := u) (a := fun m => kG W c d σ m-khat m) (s := fun j => sG j-sR j) (Q := W+H) fun m hm =>
      (abs_sub _ _).trans (add_le_add (hkG m) (hkh m (hm.trans hu)))
    have a2 := conv_bound (t := u) (a := fun m => kG W c d σ m-kR W c d m) (s := sR) (Q := 2*W*2^T*|d|^3)
      fun m hm => hgap m (hm.trans hu)
    have a3 := mul_le_mul_of_nonneg_left (hsum u hu) (show 0 ≤ 2*W*2^T*|d|^3 by positivity)
    have a4 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a1 (a2.trans a3))) hlam
    refine a4.trans (le_of_eq ?_)
    rw [hB, hq]; ring
  have e2 : pricePath sG t-pricePath sR t = ∑ j ∈ range (t+1), (sG j-sR j) := by unfold pricePath; rw [sum_sub_distrib]
  rw [e2]
  calc |∑ j ∈ range (t+1), (sG j-sR j)| ≤ ∑ j ∈ range (t+1), |sG j-sR j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (t+1), B*|d|^3*E*(1+q)^T := sum_le_sum fun j hj => by
        have hj' : j < T := by have := mem_range.mp hj; omega
        refine (hgs j hj').trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1q hj'.le) (by positivity))
    _ = ((t+1:ℕ):ℝ)*(B*|d|^3*E*(1+q)^T) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ T*(B*|d|^3*E*(1+q)^T) := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ = _ := by ring

end Halt

end Paper1Revision95C
