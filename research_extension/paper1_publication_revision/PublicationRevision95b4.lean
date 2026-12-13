import PublicationRevision41j
import PublicationRevision95b3

/-!
# Paper 1, Revision 95b4: the value of class-tagged disclosure (Online Supplement Theorem `thm:discvalue`, S5.3) and
the last part of Main Theorem 7.1 (`n:separation`, item (iv))

* `IsGaussRule`, `IsRadauRule`, `rules_exist`, `rules_match`: the `K`-point Gauss and left Gauss-Radau rules for the
  uniform law on `[-1, 1]`, defined by their nodes' order and their exactness, exist and match all moments below
  `2K - 1`.
* `CountsWeights`, `CountsRates`: the printed conclusions at one spacing, written out.
* `DiscSetting`: the data shared by Theorem S5.3 (fixed impact) and Corollary S8.2 (dealer equilibrium). It only
  shortens the proofs; the final theorems list their hypotheses.
* `price_counts`, `tag_weight_counts`, `tag_rate_counts`: numbers of experiments that suffice and that are necessary.
* `supp_S5_3_i`, `supp_S5_3_ii`: Theorem S5.3. `main_7_1_iv`: Main Theorem 7.1(iv), flows recorded at two dates only.
* A class that satisfies all hypotheses, for every `K ≥ 2`, is in Revision 95b17.
-/

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41

/-- A bound on the failure probability of a stronger event bounds that of a weaker one. -/
theorem real_le_of_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {p q : Ω → Prop} {α : ℝ}
    (h : μ.real {x | ¬ q x} ≤ α) (hpq : ∀ x, q x → p x) : μ.real {x | ¬ p x} ≤ α :=
  (measureReal_mono (fun x (hx : ¬ p x) (hq : q x) => hx (hpq x hq)) (measure_ne_top _ _)).trans h

section Rules

/-- The `K`-point Gauss rule of the uniform probability on `[-1, 1]`: increasing nodes, positive weights, exact for
polynomials of degree at most `2K - 1`. -/
structure IsGaussRule {K : ℕ} (s ω : Fin K → ℝ) : Prop where
  mono : StrictMono s
  pos : ∀ i, 0 < ω i
  exact : ∀ p : ℝ[X], p.natDegree ≤ 2*K-1 → ∑ i, ω i*p.eval (s i) = (∫ x in (-1:ℝ)..1, p.eval x)/2

/-- The left `K`-point Gauss-Radau rule: the first node is `-1`, exact for polynomials of degree at most `2K - 2`. -/
structure IsRadauRule {K : ℕ} (s ω : Fin K → ℝ) : Prop where
  mono : StrictMono s
  pos : ∀ i, 0 < ω i
  first : ∀ i : Fin K, i.val = 0 → s i = -1
  exact : ∀ p : ℝ[X], p.natDegree ≤ 2*K-2 → ∑ i, ω i*p.eval (s i) = (∫ x in (-1:ℝ)..1, p.eval x)/2

theorem polyDefInt_eq_integral (p : ℝ[X]) : polyDefInt p = ∫ x in (-1:ℝ)..1, p.eval x := by
  have hd : (polyAnti p).derivative = p := polyAnti_derivative p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (polyAnti p).eval x)
    (fun x _ => by have := (polyAnti p).hasDerivAt x; rwa [hd] at this) (p.continuous.intervalIntegrable _ _)]
  rfl

/-- The two rules exist for every `K ≥ 2`, with nodes in `[-1, 1]`. -/
theorem rules_exist (K : ℕ) (hK : 2 ≤ K) : ∃ sG ωG sR ωR : Fin K → ℝ, IsGaussRule sG ωG ∧ IsRadauRule sR ωR ∧
    (∀ i, |sG i| ≤ 1) ∧ ∀ i, |sR i| ≤ 1 := by
  obtain ⟨sG, ωG, sR, ωR, h1, h2, h3, -, h5, h6, h7, h8, h9, h10, -⟩ := prop_7_2_iii_horizon_gauss_paper K hK
  refine ⟨sG, ωG, sR, ωR, ⟨h1, h9, fun p hp => ?_⟩, ⟨h2, h10, fun i hi => ?_, fun p hp => ?_⟩, h7, h8⟩
  · rw [h5 p hp, polyDefInt_eq_integral]
  · rw [← h3]; congr 1; exact Fin.ext hi
  · rw [h6 p hp, polyDefInt_eq_integral]

theorem rule_sum {K : ℕ} {s ω : Fin K → ℝ}
    (h : ∀ p : ℝ[X], p.natDegree ≤ 2*K-2 → ∑ i, ω i*p.eval (s i) = (∫ x in (-1:ℝ)..1, p.eval x)/2) : ∑ i, ω i = 1 := by
  have := h 1 (by simp)
  rw [← polyDefInt_eq_integral, polyDefInt_one] at this
  simpa using this

theorem rules_match {K : ℕ} {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG) (hR : IsRadauRule sR ωR) :
    (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧ ∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j := by
  refine ⟨rule_sum fun p hp => hG.exact p (by omega), rule_sum hR.exact, fun j hj => ?_⟩
  have e1 := hG.exact (X^j) (by rw [natDegree_X_pow]; omega)
  have e2 := hR.exact (X^j) (by rw [natDegree_X_pow]; omega)
  simp only [eval_pow, eval_X] at e1 e2
  rw [e1, e2]

end Rules

section Ratios

/-- The two least counts and their ratio. `R` is the price-only recovery, `R'` the recovery with tags. -/
theorem ratio_bounds {R R' : ℕ → Prop} {c A c' A' Δ : ℝ} {m n : ℕ} (hmn : n ≤ m) (hc : 0 < c) (hA : 0 < A)
    (hc' : 0 < c')
    (hA' : 0 < A') (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (h1 : ∀ N : ℕ, A/Δ^m ≤ N → R N) (h2 : ∀ N : ℕ, R N → c/Δ^m ≤ N)
    (h3 : ∀ N : ℕ, A'/Δ^n ≤ N → R' N) (h4 : ∀ N : ℕ, R' N → c'/Δ^n ≤ N) :
    R (sInf {N | R N}) ∧ R' (sInf {N | R' N}) ∧
      c/Δ^m ≤ (sInf {N | R N} : ℕ) ∧ ((sInf {N | R N} : ℕ) : ℝ) ≤ (A+1)/Δ^m ∧
      c'/Δ^n ≤ (sInf {N | R' N} : ℕ) ∧ ((sInf {N | R' N} : ℕ) : ℝ) ≤ (A'+1)/Δ^n ∧
      c/(A'+1)/Δ^(m-n) ≤ ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ) ∧
      ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ) ≤ (A+1)/c'/Δ^(m-n) := by
  obtain ⟨a1, a2, a3⟩ := count_bounds R A c Δ m hA hΔ hΔ1 h1 h2
  obtain ⟨b1, b2, b3⟩ := count_bounds R' A' c' Δ n hA' hΔ hΔ1 h3 h4
  have hp : Δ^m = Δ^n*Δ^(m-n) := by rw [← pow_add]; congr 1; omega
  have hn0 : 0 < Δ^n := pow_pos hΔ n
  have hk0 : 0 < Δ^(m-n) := pow_pos hΔ _
  have ht : (0:ℝ) < (sInf {N | R' N} : ℕ) := lt_of_lt_of_le (by positivity) b2
  refine ⟨a1, b1, a2, a3, b2, b3, ?_, ?_⟩
  · rw [le_div_iff₀ ht]
    calc c/(A'+1)/Δ^(m-n)*((sInf {N | R' N} : ℕ) : ℝ) ≤ c/(A'+1)/Δ^(m-n)*((A'+1)/Δ^n) :=
          mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = c/Δ^m := by rw [hp]; field_simp
      _ ≤ _ := a2
  · rw [div_le_iff₀ ht]
    calc ((sInf {N | R N} : ℕ) : ℝ) ≤ (A+1)/Δ^m := a3
      _ = (A+1)/c'/Δ^(m-n)*(c'/Δ^n) := by rw [hp]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)

/-- Conclusion of Theorem S5.3(i) at one spacing: `R N` says that `N` price records suffice, `R' N` that `N` tagged
records do; `N_p` and `N_t` are the least such numbers, and both are attained. -/
structure CountsWeights (K : ℕ) (Δ c A : ℝ) (R R' : ℕ → Prop) : Prop where
  attained : R (sInf {N | R N})
  attained_tags : R' (sInf {N | R' N})
  suffices_tags : ∀ N : ℕ, A ≤ N → R' N
  suffices_prices : ∀ N : ℕ, A/Δ^(4*K-2) ≤ N → R N
  tags_lower : c ≤ (sInf {N | R' N} : ℕ)
  tags_upper : ((sInf {N | R' N} : ℕ) : ℝ) ≤ A
  prices_lower : c/Δ^(4*K-2) ≤ (sInf {N | R N} : ℕ)
  prices_upper : ((sInf {N | R N} : ℕ) : ℝ) ≤ A/Δ^(4*K-2)
  ratio_lower : c/Δ^(4*K-2) ≤ ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ)
  ratio_upper : ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ) ≤ A/Δ^(4*K-2)

/-- Conclusion of Theorem S5.3(ii) at one spacing. -/
structure CountsRates (K : ℕ) (Δ c A : ℝ) (R R' : ℕ → Prop) : Prop where
  attained : R (sInf {N | R N})
  attained_tags : R' (sInf {N | R' N})
  suffices_tags : ∀ N : ℕ, A/Δ^2 ≤ N → R' N
  suffices_prices : ∀ N : ℕ, A/Δ^(4*K-2) ≤ N → R N
  tags_lower : c/Δ^2 ≤ (sInf {N | R' N} : ℕ)
  tags_upper : ((sInf {N | R' N} : ℕ) : ℝ) ≤ A/Δ^2
  prices_lower : c/Δ^(4*K-2) ≤ (sInf {N | R N} : ℕ)
  prices_upper : ((sInf {N | R N} : ℕ) : ℝ) ≤ A/Δ^(4*K-2)
  ratio_lower : c/Δ^(4*K-4) ≤ ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ)
  ratio_upper : ((sInf {N | R N} : ℕ) : ℝ)/(sInf {N | R' N} : ℕ) ≤ A/Δ^(4*K-4)

end Ratios

section Setting

/-- Data shared by the fixed-impact and the equilibrium version of Theorem S5.3: a separated class `C`, the centre
`r_c`, spacings up to `Δm`, the members `Θ Δ` of the class at spacing `Δ` with bounds on impacts and flow weights, and
a pair with one stable closed loop `(a₀, κ₀)` and total price weight `W` that matches the moments below `2K - 1`. -/
structure DiscSetting (K : ℕ) where
  C : PronyClass K
  (rc Δm κm κM La vmin vmax a₀ κ₀ W : ℝ)
  Θ : ℝ → Set (Econ K)
  (sx ωx sy ωy : Fin K → ℝ)
  (φx φy : ℝ → Fin K → ℝ)
  Kpos : 1 ≤ K
  κmpos : 0 < κm
  κle : κm ≤ κM
  Lanonneg : 0 ≤ La
  vminpos : 0 < vmin
  vle : vmin ≤ vmax
  Δmpos : 0 < Δm
  left : Δm ≤ rc
  right : rc+Δm < 1
  Wpos : 0 < W
  stable : |a₀|+|κ₀| * (W/(1-(rc+Δm))) < 1
  sumx : ∑ i, ωx i = W
  sumy : ∑ i, ωy i = W
  moments : ∀ j < 2*K-1, ∑ i, ωx i*sx i^j = ∑ i, ωy i*sy i^j
  mem : ∀ Δ ∈ Ioc 0 Δm, ∀ z ∈ Θ Δ, (z.s ∈ C.S ∧ (∀ i, z.ω i ∈ Icc C.ωmin C.ωmax) ∧ z.κ ∈ Icc κm κM ∧ |z.a| ≤ 1) ∧
    ∀ i, z.φ i ∈ Icc vmin vmax
  pers : ∀ Δ ∈ Ioc 0 Δm, ∀ x ∈ Θ Δ, ∀ y ∈ Θ Δ, |y.a-x.a| ≤ La * |y.κ-x.κ|
  memx : ∀ Δ ∈ Ioc 0 Δm, ⟨sx, ωx, a₀, κ₀, φx Δ⟩ ∈ Θ Δ
  memy : ∀ Δ ∈ Ioc 0 Δm, ⟨sy, ωy, a₀, κ₀, φy Δ⟩ ∈ Θ Δ

namespace DiscSetting

variable {K : ℕ} {S : DiscSetting K}

/-- The first member of the pair at spacing `Δ`. -/
def ex (S : DiscSetting K) (Δ : ℝ) : Econ K := ⟨S.sx, S.ωx, S.a₀, S.κ₀, S.φx Δ⟩

/-- The second member of the pair at spacing `Δ`. -/
def ey (S : DiscSetting K) (Δ : ℝ) : Econ K := ⟨S.sy, S.ωy, S.a₀, S.κ₀, S.φy Δ⟩

theorem rates {Δ : ℝ} (hΔ : Δ ∈ Ioc 0 S.Δm) {z : Econ K} (hz : z ∈ S.Θ Δ) (i : Fin K) :
    rate S.rc Δ z.s i ∈ Icc 0 (S.rc+S.Δm) :=
  rate_mem hΔ.1 hΔ.2 S.left (S.C.box z.s (S.mem Δ hΔ z hz).1.1) i

theorem spacing {Δ : ℝ} (hΔ : Δ ∈ Ioc 0 S.Δm) : |S.rc| < 1 ∧ Δ ≤ 1-|S.rc| ∧ Δ ≤ 1 := by
  have h1 := S.Δmpos; have h2 := S.left; have h3 := S.right; have h4 := hΔ.2
  rw [abs_of_nonneg (by linarith : 0 ≤ S.rc)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem respBound (S : DiscSetting K) : ∃ H ≥ 0, ∃ G ≥ 0, RespBound S.a₀ S.κ₀ (S.W/(1-(S.rc+S.Δm))) H G :=
  respBound_stable S.a₀ S.κ₀ _ _ le_rfl S.stable

/-- **Prices alone.** For a target that is a Lipschitz function of memories, weights and impact, with accuracy `tol Δ`,
and that the pair separates by more than `2 tol Δ`: the numbers of experiments that suffice and that are necessary are
both of order `Δ^{-(4K-2)}`. The constants do not depend on the spacing or on the numbers of dates. -/
theorem price_counts (S : DiscSetting K) (τ : ℝ → Econ K → Fin K → ℝ) (tol : ℝ → ℝ) (acc : ℝ) (hacc : 0 < acc)
    (hτ : ∀ Δ ∈ Ioc 0 S.Δm, ∀ x ∈ S.Θ Δ, ∀ y ∈ S.Θ Δ, (∀ i, |x.s i-y.s i| ≤ acc ∧ |x.ω i-y.ω i| ≤ acc) →
      |x.κ-y.κ| ≤ acc → ∀ i, |τ Δ x i-τ Δ y i| ≤ tol Δ)
    (hgap : ∀ Δ ∈ Ioc 0 S.Δm, ∃ i, 2*tol Δ < |τ Δ (S.ex Δ) i-τ Δ (S.ey Δ) i|) (α : ℝ) (hα : 0 < α) (hα1 : α < 1/2)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ c > 0, ∃ A > 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' : ℕ, 2*K+1 ≤ T →
      (∀ N : ℕ, A/Δ^(4*K-2) ≤ N → Recovers N T T' σ2 σf2 (tol Δ) α (priceFamily S.rc Δ (S.Θ Δ) (τ Δ))) ∧
      ∀ N : ℕ, Recovers N T T' σ2 σf2 (tol Δ) α (priceFamily S.rc Δ (S.Θ Δ) (τ Δ)) → c/Δ^(4*K-2) ≤ N := by
  obtain ⟨e₀, he₀, hup⟩ := price_recovers S.C S.κm S.κM S.La S.κmpos S.κle S.Lanonneg acc hacc
  obtain ⟨H, -, G, -, hR⟩ := S.respBound
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast S.Kpos
  have hσp : (0:ℝ) < σ2 := by positivity
  set ℓ := Real.log (2*(2*(K:ℝ)+1)/α) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  set Q := (G*(2*S.W/(1-(S.rc+S.Δm))^(2*K-1+1)))^2/(σ2:ℝ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h12 : 0 < 1-2*α := by linarith
  refine ⟨4*(1-2*α)^2/(Q+1), by positivity, 2*σ2*ℓ/e₀^2, by positivity, ?_⟩
  intro Δ hΔ T T' hT
  obtain ⟨b1, b2, b3⟩ := S.spacing hΔ
  have hp : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
  have hpp : 0 < Δ^(4*K-2) := pow_pos hΔ.1 _
  refine ⟨fun N hN => ?_, fun N hrec => ?_⟩
  · have hNr : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
    refine hup S.rc Δ b1 hΔ.1 b2 (S.Θ Δ) (τ Δ) (tol Δ) α (fun z hz => (S.mem Δ hΔ z hz).1) (S.pers Δ hΔ) (hτ Δ hΔ) N T
        T'
      σ2 σf2 (by exact_mod_cast hNr) hT ?_
    rw [neg_div]
    refine tail_small (by positivity) hα ?_
    rw [← hℓ, le_div_iff₀ (by positivity), mul_pow, hp]
    rw [div_div, div_le_iff₀ (by positivity)] at hN
    linarith
  · obtain ⟨i, hi⟩ := hgap Δ hΔ
    have hmx := (S.mem Δ hΔ _ (S.memx Δ hΔ)).1
    have hmy := (S.mem Δ hΔ _ (S.memy Δ hΔ)).1
    have hl := price_lower hR T T' S.rc Δ S.Δm S.W hΔ.1 hΔ.2 S.left S.right S.Wpos.le le_rfl S.sx S.sy S.ωx S.ωy
        (S.φx Δ)
      (S.φy Δ) (S.C.box _ hmx.1) (S.C.box _ hmy.1) (fun i => S.C.ωmin_pos.le.trans (hmx.2.1 i).1)
      (fun i => S.C.ωmin_pos.le.trans (hmy.2.1 i).1) S.sumx S.sumy S.moments (S.Θ Δ) (τ Δ) (S.memx Δ hΔ) (S.memy Δ hΔ)
      N σ2 σf2
      hσ hσf (tol Δ) α hα1.le i hi hrec
    rw [hp, ← hQ] at hl
    rw [div_div, div_le_iff₀ (by positivity)]
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_nonneg hN0 hpp.le]

/-- A bound on the ratio of the first two price responses over the class. -/
noncomputable def ratioBound (S : DiscSetting K) : ℝ := 1+S.κM*(K*S.C.ωmax)

theorem ratio_le {Δ : ℝ} (hΔ : Δ ∈ Ioc 0 S.Δm) {z : Econ K} (hz : z ∈ S.Θ Δ) :
    |z.price S.rc Δ 1| ≤ S.ratioBound*z.price S.rc Δ 0 := by
  obtain ⟨⟨-, hω, hκ, ha⟩, -⟩ := S.mem Δ hΔ z hz
  have hκ0 : 0 < z.κ := S.κmpos.trans_le hκ.1
  unfold Econ.price
  rw [priceResp_one, (priceResp_loop _ _ _ _).1, abs_mul, abs_of_pos hκ0, mul_comm]
  unfold ratioBound
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha ?_)) hκ0.le
  rw [abs_mul, abs_of_pos hκ0]
  refine mul_le_mul hκ.2 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (hκ0.le.trans hκ.2)
  calc (∑ i, |z.ω i|) ≤ ∑ _i : Fin K, S.C.ωmax := Finset.sum_le_sum fun i _ => by
        rw [abs_of_nonneg (S.C.ωmin_pos.le.trans (hω i).1)]; exact (hω i).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Tags, upper side.** With accuracy `e ≤ ē` in the averages, flow weights and memories are within `L e`. -/
theorem tag_upper (S : DiscSetting K) : ∃ L > 0, ∃ ebar > 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ (α : ℝ), 0 < α → α < 1/2 →
    ∀ (σ2 σf2 V : ℝ≥0), σ2 ≤ V → σf2 ≤ V → 0 < V → ∀ (N T T' : ℕ) (e : ℝ), 0 < e → e ≤ ebar → 2 ≤ T → 2 ≤ T' →
    2*V*Real.log (2*(2*(K:ℝ)+2)/α) ≤ N*e^2 →
    Recovers N T T' σ2 σf2 (L*e) α (tagFamily S.rc Δ (S.Θ Δ) fun x => x.φ) ∧
    Recovers N T T' σ2 σf2 (L*e) α (tagFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s) := by
  have hκ := S.κmpos
  have hκM := S.κmpos.trans_le S.κle
  have hvmin := S.vminpos
  have hωM := S.C.ωmin_pos.le.trans S.C.ωle
  have hU : 0 ≤ S.ratioBound := by unfold ratioBound; positivity
  refine ⟨tagLip S.κm S.vmin S.vmax S.ratioBound, tagLip_pos hκ hvmin (hvmin.le.trans S.vle) hU,
    min (S.κm/2) (S.κm*S.vmin/2), by positivity, ?_⟩
  intro Δ hΔ α hα hα1 σ2 σf2 V hσ hσf hV N T T' e he hee hT hT' hN
  have hVp : (0:ℝ) < V := hV
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast S.Kpos
  have hℓ0 : 0 < Real.log (2*(2*(K:ℝ)+2)/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hN
      exact absurd hN (not_le.mpr (by positivity))
    · exact h
  have key : ∀ z ∈ S.Θ Δ, _ := fun z hz => tag_recovers (J := Fin K) hκ hvmin he (hee.trans (min_le_left _ _))
    (hee.trans (min_le_right _ _)) hN0 hT hT' hσ hσf (z.price S.rc Δ)
    (by rw [show z.price S.rc Δ 0 = z.κ from (priceResp_loop _ _ _ _).1]; exact (S.mem Δ hΔ z hz).1.2.2.1.1)
    (S.ratio_le hΔ hz) z.φ (rate S.rc Δ z.s) (S.mem Δ hΔ z hz).2
    (fun i => ⟨(S.rates hΔ hz i).1, (S.rates hΔ hz i).2.trans S.right.le⟩)
  have htail : (2*(Fintype.card (Fin K):ℝ)+2)*(2*Real.exp (-(N*e^2)/(2*V))) ≤ α := by
    rw [Fintype.card_fin, neg_div]
    refine tail_small (by positivity) hα ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  constructor
  · refine ⟨fun x i => wHat hT hT' i x, Measurable.of_eval fun i => measurable_wHat hT hT' i, ?_⟩
    rintro p ⟨z, hz, rfl⟩
    exact real_le_of_imp ((key z hz).trans htail) fun x hx i => (hx.2 i).1
  · refine ⟨fun x i => rHat hT hT' i x, Measurable.of_eval fun i => measurable_rHat hT hT' i, ?_⟩
    rintro p ⟨z, hz, rfl⟩
    exact real_le_of_imp ((key z hz).trans htail) fun x hx i => (hx.2 i).2

/-- **Tags and weights.** A number of experiments free of the spacing suffices; at least one is necessary. -/
theorem tag_weight_counts (S : DiscSetting K) (tol : ℝ) (htol : 0 < tol)
    (hgap : ∀ Δ ∈ Ioc 0 S.Δm, ∃ i, 2*tol < |S.φx Δ i-S.φy Δ i|) (α : ℝ)
    (hα : 0 < α) (hα1 : α < 1/2) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ A > (0:ℝ), ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' : ℕ, 2 ≤ T → 2 ≤ T' →
      (∀ N : ℕ, A ≤ N → Recovers N T T' σ2 σf2 tol α (tagFamily S.rc Δ (S.Θ Δ) fun x => x.φ)) ∧
      ∀ N : ℕ, Recovers N T T' σ2 σf2 tol α (tagFamily S.rc Δ (S.Θ Δ) fun x => x.φ) → 1 ≤ N := by
  obtain ⟨L, hL, ebar, hebar, hup⟩ := S.tag_upper
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast S.Kpos
  have hℓ0 : 0 < Real.log (2*(2*(K:ℝ)+2)/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  set e := min ebar (tol/L) with he
  have he0 : 0 < e := lt_min hebar (by positivity)
  refine ⟨2*V*Real.log (2*(2*(K:ℝ)+2)/α)/e^2, by positivity, fun Δ hΔ T T' hT hT' => ⟨fun N hN => ?_, fun N hrec => ?_⟩⟩
  · rw [div_le_iff₀ (by positivity)] at hN
    obtain ⟨est, h1, h2⟩ := (hup Δ hΔ α hα hα1 σ2 σf2 V (le_max_left _ _) (le_max_right _ _) hV N T T' e he0
      (min_le_left _ _) hT hT' hN).1
    have hle : L*e ≤ tol := by
      calc L*e ≤ L*(tol/L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = tol := by field_simp
    exact ⟨est, h1, fun p hp => real_le_of_imp (h2 p hp) fun x hx i => (hx i).trans hle⟩
  · by_contra h0
    have h0 : N = 0 := by omega
    subst h0
    obtain ⟨i, hi⟩ := hgap Δ hΔ
    have := recovers_lower hσ hσf hα1.le hrec _ _ ⟨_, S.memx Δ hΔ, rfl⟩ ⟨_, S.memy Δ hΔ, rfl⟩ i hi
    rw [Nat.cast_zero, zero_mul] at this
    have h12 : 0 < 1-2*α := by linarith
    exact absurd this (not_le.mpr (by positivity))

/-- **Tags and memories at accuracy `c₀ Δ`.** `s, s'` are two admissible vectors of rescaled memories, with one vector
of price weights of total `W` and flow weights that differ by at most `Lf Δ`, that differ by more than `2 c₀` in some
coordinate. -/
theorem tag_rate_counts (S : DiscSetting K) (c₀ : ℝ) (hc₀ : 0 < c₀) (s s' ω : Fin K → ℝ) (φ φ' : ℝ → Fin K → ℝ) (Lf : ℝ)
    (_hLf : 0 ≤ Lf) (hω : ∑ i, ω i = S.W) (hs : ∀ Δ ∈ Ioc 0 S.Δm, ⟨s, ω, S.a₀, S.κ₀, φ Δ⟩ ∈ S.Θ Δ)
    (hs' : ∀ Δ ∈ Ioc 0 S.Δm, ⟨s', ω, S.a₀, S.κ₀, φ' Δ⟩ ∈ S.Θ Δ)
    (hφ : ∀ Δ ∈ Ioc 0 S.Δm, ∀ i, |φ Δ i-φ' Δ i| ≤ Lf*Δ) (i : Fin K) (hi : 2*c₀ < |s i-s' i|) (α : ℝ) (hα : 0 < α)
    (hα1 : α < 1/2) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ c > 0, ∃ A > 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' : ℕ, 2 ≤ T → 2 ≤ T' →
      (∀ N : ℕ, A/Δ^2 ≤ N → Recovers N T T' σ2 σf2 (c₀*Δ) α (tagFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s)) ∧
      ∀ N : ℕ, Recovers N T T' σ2 σf2 (c₀*Δ) α (tagFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s) → c/Δ^2 ≤ N := by
  obtain ⟨L, hL, ebar, hebar, hup⟩ := S.tag_upper
  obtain ⟨H, hH, G, hG, hR⟩ := S.respBound
  set V := max σ2 σf2 with hVdef
  have hV : 0 < V := lt_max_of_lt_left (pos_iff_ne_zero.mpr hσ)
  have hVp : (0:ℝ) < V := hV
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast S.Kpos
  have hℓ0 : 0 < Real.log (2*(2*(K:ℝ)+2)/α) := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  set e := min ebar (c₀/L) with he
  have he0 : 0 < e := lt_min hebar (by positivity)
  obtain ⟨Q, hQ, hlow⟩ : ∃ Q ≥ 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' N : ℕ,
      Recovers N T T' σ2 σf2 (c₀*Δ) α (tagFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s) →
        4*(1-2*α)^2 ≤ N*(Q*Δ^2) := by
    have h1ρ : 0 < 1-(S.rc+S.Δm) := by linarith [S.right]
    have hW0 := S.Wpos
    have hv0 : 0 < S.vmax := S.vminpos.trans_le S.vle
    refine ⟨(G*(2*S.W/(1-(S.rc+S.Δm))^2))^2/σ2+K*((S.vmax/(1-(S.rc+S.Δm))*(G*(2*S.W/(1-(S.rc+S.Δm))^2))+
      (Lf/(1-(S.rc+S.Δm))+2*S.vmax/(1-(S.rc+S.Δm))^2)*H)^2/σf2), by positivity, fun Δ hΔ T T' N hrec => ?_⟩
    · have hm := S.mem Δ hΔ _ (hs Δ hΔ)
      have hm' := S.mem Δ hΔ _ (hs' Δ hΔ)
      have hab (v : ℝ) (hv : v ∈ Icc S.vmin S.vmax) : |v| ≤ S.vmax := by
        rw [abs_of_nonneg (S.vminpos.le.trans hv.1)]; exact hv.2
      exact rate_lower hR T T' S.vmax Lf S.rc Δ S.Δm S.W hΔ.1 hΔ.2 S.left S.right le_rfl
        s s' ω (φ Δ) (φ' Δ) (S.C.box _ hm.1.1) (S.C.box _ hm'.1.1) (fun i => S.C.ωmin_pos.le.trans (hm.1.2.1 i).1) hω
        (fun i => hab _ (hm.2 i)) (fun i => hab _ (hm'.2 i)) (hφ Δ hΔ) (S.Θ Δ) (fun x => rate S.rc Δ x.s)
        (hs Δ hΔ) (hs' Δ hΔ) N σ2 σf2 hσ hσf (c₀*Δ) α hα1.le i (by
          unfold rate
          rw [show S.rc+Δ*s i-(S.rc+Δ*s' i) = Δ*(s i-s' i) by ring, abs_mul, abs_of_pos hΔ.1]
          nlinarith [hΔ.1]) hrec
  have h12 : 0 < 1-2*α := by linarith
  refine ⟨4*(1-2*α)^2/(Q+1), by positivity, 2*V*Real.log (2*(2*(K:ℝ)+2)/α)/e^2, by positivity, ?_⟩
  refine fun Δ hΔ T T' hT hT' => ⟨fun N hN => ?_, fun N hrec => ?_⟩
  · have hΔ0 := hΔ.1
    have hΔ1 := (S.spacing hΔ).2.2
    rw [div_div, div_le_iff₀ (by positivity), ← mul_pow] at hN
    obtain ⟨est, h1, h2⟩ := (hup Δ hΔ α hα hα1 σ2 σf2 V (le_max_left _ _) (le_max_right _ _) hV N T T' (e*Δ)
        (by positivity)
      ((mul_le_of_le_one_right he0.le hΔ1).trans (min_le_left _ _)) hT hT' hN).2
    have hle : L*(e*Δ) ≤ c₀*Δ := by
      calc L*(e*Δ) ≤ L*(c₀/L*Δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ0.le) hL.le
        _ = c₀*Δ := by field_simp
    exact ⟨est, h1, fun p hp => real_le_of_imp (h2 p hp) fun x hx i => (hx i).trans hle⟩
  · have h := hlow Δ hΔ T T' N hrec
    have hpp : 0 < Δ^2 := pow_pos hΔ.1 2
    rw [div_div, div_le_iff₀ (by positivity)]
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_nonneg hN0 hpp.le]

/-- **Weights, with and without tags**: the least counts and their ratio. -/
theorem weights (S : DiscSetting K) (tol acc : ℝ) (htol : 0 < tol) (hacc : 0 < acc)
    (hτ : ∀ Δ ∈ Ioc 0 S.Δm, ∀ x ∈ S.Θ Δ, ∀ y ∈ S.Θ Δ, (∀ i, |x.s i-y.s i| ≤ acc ∧ |x.ω i-y.ω i| ≤ acc) →
      |x.κ-y.κ| ≤ acc → ∀ i, |x.φ i-y.φ i| ≤ tol)
    (hgap : ∀ Δ ∈ Ioc 0 S.Δm, ∃ i, 2*tol < |S.φx Δ i-S.φy Δ i|) (α : ℝ)
    (hα : 0 < α) (hα1 : α < 1/2) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ c > 0, ∃ A > 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      CountsWeights K Δ c A (fun N => Recovers N T T' σ2 σf2 tol α (priceFamily S.rc Δ (S.Θ Δ) fun x => x.φ))
        (fun N => Recovers N T T' σ2 σf2 tol α (tagFamily S.rc Δ (S.Θ Δ) fun x => x.φ)) := by
  obtain ⟨c, hc, A, hA, hp⟩ := S.price_counts (fun _ x => x.φ) (fun _ => tol) acc hacc hτ hgap α hα hα1 σ2 σf2 hσ hσf
  obtain ⟨A', hA', ht⟩ := S.tag_weight_counts tol htol hgap α hα hα1 σ2 σf2 hσ hσf
  refine ⟨min 1 (min c (c/(A'+1))), by positivity, max (A+1) (A'+1), by positivity, ?_⟩
  intro Δ hΔ T T' hT hT'
  have hΔ0 := hΔ.1
  have hle1 : Δ ≤ 1 := (S.spacing hΔ).2.2
  obtain ⟨p1, p2⟩ := hp Δ hΔ T T' hT
  have hK := S.Kpos
  have ht' := ht Δ hΔ T T' (by omega) hT'
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := ratio_bounds (m := 4*K-2) (n := 0) (Nat.zero_le _) hc hA one_pos hA' hΔ0
      hle1
    p1 p2 (fun N hN => ht'.1 N (by simpa using hN)) (fun N hN => by simpa using ht'.2 N hN)
  have hpp : 0 < Δ^(4*K-2) := pow_pos hΔ0 _
  simp only [pow_zero, div_one, Nat.sub_zero] at q5 q6 q7 q8
  exact
   { attained := q1
     attained_tags := q2
     suffices_tags := fun N hN => ht'.1 N (le_trans (by linarith) ((le_max_right _ _).trans hN))
     suffices_prices := fun N hN => p1 N
       (le_trans (div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hpp.le) hN)
     tags_lower := (min_le_left _ _).trans q5
     tags_upper := q6.trans (le_max_right _ _)
     prices_lower := le_trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hpp.le) q3
     prices_upper := q4.trans (div_le_div_of_nonneg_right (le_max_left _ _) hpp.le)
     ratio_lower := le_trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hpp.le) q7
     ratio_upper := q8.trans (div_le_div_of_nonneg_right (le_max_left _ _) hpp.le) }

/-- **Memory rates at accuracy `c₀ Δ`, with and without tags**: the least counts and their ratio. -/
theorem memories (S : DiscSetting K) (c₀ : ℝ) (hc₀ : 0 < c₀) (hgap : ∃ i, 2*c₀ < |S.sx i-S.sy i|) (s s' ω : Fin K → ℝ)
    (φ φ' : ℝ → Fin K → ℝ) (Lf : ℝ) (hLf : 0 ≤ Lf) (hω : ∑ i, ω i = S.W)
    (hs : ∀ Δ ∈ Ioc 0 S.Δm, ⟨s, ω, S.a₀, S.κ₀, φ Δ⟩ ∈ S.Θ Δ) (hs' : ∀ Δ ∈ Ioc 0 S.Δm, ⟨s', ω, S.a₀, S.κ₀, φ' Δ⟩ ∈ S.Θ Δ)
    (hφ : ∀ Δ ∈ Ioc 0 S.Δm, ∀ i, |φ Δ i-φ' Δ i| ≤ Lf*Δ) (i : Fin K) (hi : 2*c₀ < |s i-s' i|) (α : ℝ) (hα : 0 < α)
    (hα1 : α < 1/2) (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) :
    ∃ c > 0, ∃ A > 0, ∀ Δ ∈ Ioc 0 S.Δm, ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      CountsRates K Δ c A
        (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (priceFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s))
        (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (tagFamily S.rc Δ (S.Θ Δ) fun x => rate S.rc Δ x.s)) := by
  have hrate (Δ : ℝ) (x y : Fin K → ℝ) (i : Fin K) (hΔ : 0 < Δ) :
      |rate S.rc Δ x i-rate S.rc Δ y i| = |x i-y i| * Δ := by
    unfold rate; rw [show S.rc+Δ*x i-(S.rc+Δ*y i) = (x i-y i)*Δ by ring, abs_mul, abs_of_pos hΔ]
  obtain ⟨c, hc, A, hA, hp⟩ := S.price_counts (fun Δ x => rate S.rc Δ x.s) (fun Δ => c₀*Δ) c₀ hc₀
    (fun Δ hΔ x _ y _ h _ i => by rw [hrate Δ _ _ i hΔ.1]; exact mul_le_mul_of_nonneg_right (h i).1 hΔ.1.le)
    (fun Δ hΔ => by
      obtain ⟨i, hi⟩ := hgap
      refine ⟨i, ?_⟩
      rw [hrate Δ _ _ i hΔ.1]
      have h3 := mul_lt_mul_of_pos_right hi hΔ.1
      show 2*(c₀*Δ) < |S.sx i-S.sy i| * Δ
      linarith) α hα hα1 σ2 σf2 hσ hσf
  obtain ⟨c', hc', A', hA', hr⟩ := S.tag_rate_counts c₀ hc₀ s s' ω φ φ' Lf hLf hω hs hs' hφ i hi α hα hα1 σ2 σf2 hσ hσf
  refine ⟨min c' (min c (c/(A'+1))), by positivity, max (max (A+1) (A'+1)) ((A+1)/c'), by positivity, ?_⟩
  intro Δ hΔ T T' hT hT'
  have hΔ0 := hΔ.1
  have hle1 : Δ ≤ 1 := (S.spacing hΔ).2.2
  obtain ⟨p1, p2⟩ := hp Δ hΔ T T' hT
  have hK := S.Kpos
  have hr' := hr Δ hΔ T T' (by omega) hT'
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := ratio_bounds (m := 4*K-2) (n := 2) (by omega) hc hA hc' hA' hΔ0 hle1
    p1 p2 hr'.1 hr'.2
  rw [show 4*K-2-2 = 4*K-4 by omega] at q7 q8
  have e1 : min c' (min c (c/(A'+1))) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : min c' (min c (c/(A'+1))) ≤ c/(A'+1) := (min_le_right _ _).trans (min_le_right _ _)
  have e3 : A+1 ≤ max (max (A+1) (A'+1)) ((A+1)/c') := (le_max_left _ _).trans (le_max_left _ _)
  have e4 : A'+1 ≤ max (max (A+1) (A'+1)) ((A+1)/c') := (le_max_right _ _).trans (le_max_left _ _)
  have mono (k : ℕ) {u v : ℝ} (h : u ≤ v) : u/Δ^k ≤ v/Δ^k := div_le_div_of_nonneg_right h (pow_pos hΔ0 k).le
  exact
   { attained := q1
     attained_tags := q2
     suffices_tags := fun N hN => hr'.1 N ((mono 2 (by linarith)).trans hN)
     suffices_prices := fun N hN => p1 N ((mono _ (by linarith)).trans hN)
     tags_lower := (mono 2 (min_le_left _ _)).trans q5
     tags_upper := q6.trans (mono 2 e4)
     prices_lower := (mono _ e1).trans q3
     prices_upper := q4.trans (mono _ e3)
     ratio_lower := (mono _ e2).trans q7
     ratio_upper := q8.trans (mono _ (le_max_right _ _)) }

end DiscSetting

end Setting

section Main

variable {K : ℕ}

/-- Price records of the class at fixed impact: rescaled memories `s ∈ S`, weights `w_i ∈ [ω_min, ω_max]`, target
`τ s w`. -/
def priceRecords (C : PronyClass K) (a κ rc Δ : ℝ) (τ : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) : Set (Member Empty K) :=
  {p | ∃ s ∈ C.S, ∃ w : Fin K → ℝ, (∀ i, w i ∈ Icc C.ωmin C.ωmax) ∧
    p = ⟨priceResp a κ w (rate rc Δ s), fun e => e.elim, τ s w⟩}

/-- Tagged records of the class at fixed impact: the price response `υ` and, for every class, the flow response
`f_{i,t} = w_i ∑_{u ≤ t} r_i^{t-u} υ_u`, `r_i = r_c + Δ s_i`. -/
def classRecords (C : PronyClass K) (a κ rc Δ : ℝ) (τ : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) :
    Set (Member (Fin K) K) :=
  {p | ∃ s ∈ C.S, ∃ w : Fin K → ℝ, (∀ i, w i ∈ Icc C.ωmin C.ωmax) ∧ p = ⟨priceResp a κ w (rate rc Δ s),
    fun i => taggedFlowImpulse (w i) (rate rc Δ s i) (priceResp a κ w (rate rc Δ s)), τ s w⟩}

/-- The members of the class at fixed impact. -/
def fixedClass (C : PronyClass K) (a κ : ℝ) : Set (Econ K) :=
  {x | ∃ s ∈ C.S, ∃ w : Fin K → ℝ, (∀ i, w i ∈ Icc C.ωmin C.ωmax) ∧ x = ⟨s, w, a, κ, w⟩}

theorem priceFamily_fixed (C : PronyClass K) (a κ rc Δ : ℝ) (τ : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) :
    priceFamily rc Δ (fixedClass C a κ) (fun x => τ x.s x.φ) = priceRecords C a κ rc Δ τ := by
  ext p; constructor
  · rintro ⟨_, ⟨s, hs, w, hw, rfl⟩, rfl⟩; exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨s, hs, w, hw, rfl⟩; exact ⟨_, ⟨s, hs, w, hw, rfl⟩, rfl⟩

theorem tagFamily_fixed (C : PronyClass K) (a κ rc Δ : ℝ) (τ : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) :
    tagFamily rc Δ (fixedClass C a κ) (fun x => τ x.s x.φ) = classRecords C a κ rc Δ τ := by
  ext p; constructor
  · rintro ⟨_, ⟨s, hs, w, hw, rfl⟩, rfl⟩; exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨s, hs, w, hw, rfl⟩; exact ⟨_, ⟨s, hs, w, hw, rfl⟩, rfl⟩

/-- The setting of Theorem S5.3. -/
def fixedImpact (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (a κ rc Δm W : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔm : 0 < Δm) (h1 : Δm < rc)
    (h2 : Δm < 1-rc) (hst : a+κ*W/(1-rc-Δm) < 1) (hSG : sG ∈ C.S) (hSR : sR ∈ C.S)
    (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) : DiscSetting K where
  C := C
  rc := rc
  Δm := Δm
  κm := κ
  κM := κ
  La := 0
  vmin := C.ωmin
  vmax := C.ωmax
  a₀ := a
  κ₀ := κ
  W := W
  Θ := fun _ => fixedClass C a κ
  sx := sG
  ωx := fun i => W*ωG i
  sy := sR
  ωy := fun i => W*ωR i
  φx := fun _ i => W*ωG i
  φy := fun _ i => W*ωR i
  Kpos := by omega
  κmpos := hκ
  κle := le_rfl
  Lanonneg := le_rfl
  vminpos := C.ωmin_pos
  vle := C.ωle
  Δmpos := hΔm
  left := h1.le
  right := by linarith
  Wpos := hW
  stable := by rw [abs_of_nonneg ha, abs_of_pos hκ, ← sub_sub, ← mul_div_assoc]; exact hst
  sumx := by simp only [← Finset.mul_sum, (rules_match hG hR).1, mul_one]
  sumy := by simp only [← Finset.mul_sum, (rules_match hG hR).2.1, mul_one]
  moments := fun j hj => by
    simp only [mul_assoc, ← Finset.mul_sum]; rw [(rules_match hG hR).2.2 j hj]
  mem := by
    rintro Δ - _ ⟨s, hs, w, hw, rfl⟩
    have h3 : 0 < κ*W/(1-rc-Δm) := div_pos (mul_pos hκ hW) (by linarith)
    exact ⟨⟨hs, hw, ⟨le_rfl, le_rfl⟩, by rw [abs_of_nonneg ha]; linarith⟩, hw⟩
  pers := by
    rintro Δ - _ ⟨s, hs, w, hw, rfl⟩ _ ⟨s', hs', w', hw', rfl⟩
    simp
  memx := fun _ _ => ⟨sG, hSG, _, hωG, rfl⟩
  memy := fun _ _ => ⟨sR, hSR, _, hωR, rfl⟩

/-- **Theorem S5.3(i), weights.** A rich class that contains the Gauss and Gauss-Radau pair of total weight `W`; the
pair is stable at the largest spacing `Δm < min(r_c, 1 - r_c)`. The accuracy `tol` is below half the largest weight
difference of the pair, the confidence `1 - α` above one half. `R N` and `R' N` say that some measurable procedure
recovers all weights within `tol` with probability at least `1 - α` over the whole class from `N` experiments, from the
prices at `T ≥ 2K + 1` dates and, for `R'`, also the flows of every class at `T' ≥ 2` dates. `CountsWeights` then says:
`c ≤ N_t ≤ A`, `c Δ^{-(4K-2)} ≤ N_p ≤ A Δ^{-(4K-2)}` and the same for `N_p/N_t`. The constants do not depend on
`Δ, T, T'`. -/
theorem supp_S5_3_i (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (a κ rc Δm W : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔm : 0 < Δm) (h1 : Δm < rc)
    (h2 : Δm < 1-rc) (hst : a+κ*W/(1-rc-Δm) < 1) (hSG : sG ∈ C.S) (hSR : sR ∈ C.S)
    (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (tol α : ℝ) (htol : 0 < tol) (hgap : ∃ i, 2*tol < |W*ωG i-W*ωR i|)
    (hα : 0 < α) (hα1 : α < 1/2) :
    ∃ c > 0, ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      CountsWeights K Δ c A (fun N => Recovers N T T' σ2 σf2 tol α (priceRecords C a κ rc Δ fun _ w => w))
        (fun N => Recovers N T T' σ2 σf2 tol α (classRecords C a κ rc Δ fun _ w => w)) := by
  let S := fixedImpact hK C hG hR a κ rc Δm W ha hκ hW hΔm h1 h2 hst hSG hSR hωG hωR
  obtain ⟨c, hc, A, hA, h⟩ := S.weights tol tol htol htol (by
    rintro Δ - _ ⟨s, hs, w, hw, rfl⟩ _ ⟨s', hs', w', hw', rfl⟩ h - i
    exact (h i).2) (fun _ _ => hgap) α hα hα1 σ2 σf2 hσ hσf
  refine ⟨c, hc, A, hA, fun Δ hΔ0 hΔ1 T T' hT hT' => ?_⟩
  have := h Δ ⟨hΔ0, hΔ1⟩ T T' hT hT'
  rw [show priceFamily S.rc Δ (S.Θ Δ) (fun x => x.φ) = priceRecords C a κ rc Δ fun _ w => w from
      priceFamily_fixed C a κ rc Δ fun _ w => w,
    show tagFamily S.rc Δ (S.Θ Δ) (fun x => x.φ) = classRecords C a κ rc Δ fun _ w => w from
      tagFamily_fixed C a κ rc Δ fun _ w => w] at this
  exact this

/-- Two points of a Euclidean ball on a line through its centre, more than `2 c₀` apart. -/
theorem ball_points (hK : 0 < K) (S : Set (Fin K → ℝ)) (sc : Fin K → ℝ) (ϱ c₀ : ℝ) (hc₀ : 0 < c₀) (hϱ : c₀ < ϱ)
    (hball : {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ S) :
    ∃ s ∈ S, ∃ s' ∈ S, ∃ i, 2*c₀ < |s i-s' i| := by
  let i0 : Fin K := ⟨0, hK⟩
  set t := (c₀+ϱ)/2 with ht
  have ht1 : c₀ < t := by rw [ht]; linarith
  have ht2 : t < ϱ := by rw [ht]; linarith
  have hmem (u : ℝ) (hu : |u| = t) : Function.update sc i0 (sc i0+u) ∈ S := by
    apply hball
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [Function.update_of_ne hj]; ring) (by simp), Function.update_self,
      add_sub_cancel_left, ← sq_abs, hu]
    exact pow_lt_pow_left₀ ht2 (by linarith) two_ne_zero
  refine ⟨_, hmem t (abs_of_pos (by linarith)), _, hmem (-t) (by rw [abs_neg, abs_of_pos (by linarith)]), i0, ?_⟩
  rw [Function.update_self, Function.update_self, show sc i0+t-(sc i0+-t) = 2*t by ring, abs_of_pos (by linarith)]
  linarith

/-- **Theorem S5.3(ii), memory rates at accuracy `c₀ Δη`.** As in (i), for the rates `r_c + Δ s_i`. `c₀` is smaller
than the radius `ϱ` of a ball of rescaled memories contained in the class (the Euclidean ball here; a sup-norm ball of
that radius contains it, so the statement also covers that reading) and than half the largest distance between
corresponding rescaled nodes of the pair. `CountsRates`: `c Δ^{-2} ≤ N_t ≤ A Δ^{-2}`,
`c Δ^{-(4K-2)} ≤ N_p ≤ A Δ^{-(4K-2)}` and `c Δ^{-(4K-4)} ≤ N_p/N_t ≤ A Δ^{-(4K-4)}`. -/
theorem supp_S5_3_ii (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (a κ rc Δm W : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔm : 0 < Δm) (h1 : Δm < rc)
    (h2 : Δm < 1-rc) (hst : a+κ*W/(1-rc-Δm) < 1) (hSG : sG ∈ C.S) (hSR : sR ∈ C.S)
    (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (c₀ α : ℝ) (hc₀ : 0 < c₀) (sc : Fin K → ℝ) (ϱ : ℝ)
    (hball : {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ C.S) (hϱ : c₀ < ϱ) (hgap : ∃ i, 2*c₀ < |sG i-sR i|)
    (hα : 0 < α) (hα1 : α < 1/2) :
    ∃ c > 0, ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T T' : ℕ, 2*K+1 ≤ T → 2 ≤ T' →
      CountsRates K Δ c A (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (priceRecords C a κ rc Δ fun s _ => rate rc Δ s))
        (fun N => Recovers N T T' σ2 σf2 (c₀*Δ) α (classRecords C a κ rc Δ fun s _ => rate rc Δ s)) := by
  let S := fixedImpact hK C hG hR a κ rc Δm W ha hκ hW hΔm h1 h2 hst hSG hSR hωG hωR
  obtain ⟨s, hs, s', hs', i, hi⟩ := ball_points (by omega) C.S sc ϱ c₀ hc₀ hϱ hball
  obtain ⟨c, hc, A, hA, h⟩ := S.memories c₀ hc₀ hgap s s' (fun i => W*ωG i) (fun _ i => W*ωG i) (fun _ i => W*ωG i) 0
      le_rfl
    S.sumx (fun _ _ => ⟨s, hs, _, hωG, rfl⟩) (fun _ _ => ⟨s', hs', _, hωG, rfl⟩) (fun _ _ _ => by simp) i hi α hα hα1 σ2
    σf2 hσ hσf
  refine ⟨c, hc, A, hA, fun Δ hΔ0 hΔ1 T T' hT hT' => ?_⟩
  have := h Δ ⟨hΔ0, hΔ1⟩ T T' hT hT'
  rw [show priceFamily S.rc Δ (S.Θ Δ) (fun x => rate S.rc Δ x.s) = priceRecords C a κ rc Δ fun s _ => rate rc Δ s from
      priceFamily_fixed C a κ rc Δ fun s _ => rate rc Δ s,
    show tagFamily S.rc Δ (S.Θ Δ) (fun x => rate S.rc Δ x.s) = classRecords C a κ rc Δ fun s _ => rate rc Δ s from
      tagFamily_fixed C a κ rc Δ fun s _ => rate rc Δ s] at this
  exact this

/-- **Main Theorem 7.1(iv).** Every class's flow is recorded at the first two response dates only (`T' = 2`), prices at
`T ≥ 2K + 1` dates. Over the classes of Theorem S5.3, the least number of experiments that recovers the class weights
to a fixed accuracy below half the weight gap of the hard pair is at most `A` for every spacing; recovering the memory
rates to accuracy `c₀ Δ` takes a number between `c Δ^{-2}` and `A Δ^{-2}`. -/
theorem main_7_1_iv (hK : 2 ≤ K) (C : PronyClass K) {sG ωG sR ωR : Fin K → ℝ} (hG : IsGaussRule sG ωG)
    (hR : IsRadauRule sR ωR) (a κ rc Δm W : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔm : 0 < Δm) (h1 : Δm < rc)
    (h2 : Δm < 1-rc) (hst : a+κ*W/(1-rc-Δm) < 1) (hSG : sG ∈ C.S) (hSR : sR ∈ C.S)
    (hωG : ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hωR : ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (σ2 σf2 : ℝ≥0) (hσ : σ2 ≠ 0) (hσf : σf2 ≠ 0) (tol c₀ α : ℝ) (htol : 0 < tol)
    (hgap : ∃ i, 2*tol < |W*ωG i-W*ωR i|) (hc₀ : 0 < c₀) (sc : Fin K → ℝ) (ϱ : ℝ)
    (hball : {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ C.S) (hϱ : c₀ < ϱ) (hgap' : ∃ i, 2*c₀ < |sG i-sR i|)
    (hα : 0 < α) (hα1 : α < 1/2) :
    ∃ c > 0, ∃ A > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δm → ∀ T : ℕ, 2*K+1 ≤ T →
      let Pw := classRecords C a κ rc Δ fun _ w => w
      let Pr := classRecords C a κ rc Δ fun s _ => rate rc Δ s
      let Nw := leastCount T 2 σ2 σf2 tol α Pw
      let Nr := leastCount T 2 σ2 σf2 (c₀*Δ) α Pr
      Recovers Nw T 2 σ2 σf2 tol α Pw ∧ Recovers Nr T 2 σ2 σf2 (c₀*Δ) α Pr ∧
      (Nw:ℝ) ≤ A ∧ c/Δ^2 ≤ Nr ∧ Nr ≤ A/Δ^2 := by
  obtain ⟨c, -, A, hA, h⟩ := supp_S5_3_i hK C hG hR a κ rc Δm W ha hκ hW hΔm h1 h2 hst hSG hSR hωG hωR σ2 σf2 hσ hσf tol
    α htol hgap hα hα1
  obtain ⟨c', hc', A', hA', h'⟩ := supp_S5_3_ii hK C hG hR a κ rc Δm W ha hκ hW hΔm h1 h2 hst hSG hSR hωG hωR σ2 σf2 hσ
    hσf c₀ α hc₀ sc ϱ hball hϱ hgap' hα hα1
  refine ⟨c', hc', max A A', lt_max_of_lt_left hA, fun Δ hΔ0 hΔ1 T hT => ?_⟩
  have q := h Δ hΔ0 hΔ1 T 2 hT le_rfl
  have r := h' Δ hΔ0 hΔ1 T 2 hT le_rfl
  exact ⟨q.attained_tags, r.attained_tags, q.tags_upper.trans (le_max_left _ _), r.tags_lower,
    r.tags_upper.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Main

end Paper1Revision95B
