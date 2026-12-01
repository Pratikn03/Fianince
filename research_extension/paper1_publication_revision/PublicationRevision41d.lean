import PublicationRevision41

/-!
# Paper 1, Theorem 7.5(iii) for general group counts on each side of the cut

Theorem 7.5(iii): "On the compact classes of Theorem 6.1(iii), `M_{R̄}` is recovered from the pilot taps and `M_R`
from the difference, each at the rate of Theorem 6.1(iii) for its own number of groups: the exponent `4K − 2` falls
to `max{4K_R − 2, 4K_{R̄} − 2}`."

The Prony step of Theorem 6.1(iii) is machine-checked in `CurrentProofs/Paper1PronyUpper.lean`
(`p1_prony_deterministic`) for impulse-response records. Theorem 7.5 records kernel taps, and the removed side is a
*difference* of two regimes' taps, which is not the tap sequence of any single record; so this file restates the
Prony core for estimated kernel moments (`kernel_prony_deterministic`, same proof: centring, rescaling, uniform
inverse function theorem on the compact class, uniqueness of the ordered representation) and then:

* `pilot_composition_succeeds`: if every baseline and pilot tap average is within `u` of the truth, both the
  retained measure (from the pilot taps, error `u`) and the removed measure (from the difference, error `2u`) are
  recovered, each with its own `K` and its own spacing;
* `thm_7_5_iii_general`: with Gaussian / sub-Gaussian tap noise, independent within each regime and with any joint
  law across regimes, both recoveries hold simultaneously with probability at least `1 − β`, with
  `u = √2 √(log(4T₀/β)) √v / √N`, `T₀ = 2 max(K_R, K_{R̄})` taps and `N ≤ N₀, N₁`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Paper1Revision41

open CurrentMM

/-- Centred and rescaled moments of an estimated kernel: `Δ^{-m} Σ_j C(m, j) (−r_c)^{m−j} k̂_j`. -/
noncomputable def kernelMomentEstimate (K : ℕ) (rc Δ : ℝ) (khat : ℕ → ℝ) : Fin (2 * K) → ℝ :=
  fun m => (Δ ^ (m : ℕ))⁻¹ * ∑ j ∈ range ((m : ℕ) + 1), ((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) * khat j

/-- Kernel taps of a `K`-atom measure at memories `r_c + Δ s_i`. -/
noncomputable def atomTaps {K : ℕ} (rc Δ : ℝ) (s ω : Fin K → ℝ) (j : ℕ) : ℝ := ∑ i, ω i * (rc + Δ * s i) ^ j

theorem kernel_centring_true {K : ℕ} (rc Δ : ℝ) (hΔ : Δ ≠ 0) (s ω : Fin K → ℝ) :
    kernelMomentEstimate K rc Δ (atomTaps rc Δ s ω) = momentMap K (s, ω) := by
  funext m
  simp only [kernelMomentEstimate, momentMap, atomTaps]
  have hpow : ∀ i, ∑ j ∈ range ((m : ℕ) + 1), ((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) *
      (ω i * (rc + Δ * s i) ^ j) = ω i * (Δ ^ (m : ℕ) * s i ^ (m : ℕ)) := by
    intro i
    have e := add_pow (rc + Δ * s i) (-rc) (m : ℕ)
    rw [show rc + Δ * s i + -rc = Δ * s i by ring, mul_pow] at e
    rw [e, mul_sum]
    refine sum_congr rfl (fun j _ => by ring)
  have hswap : ∑ j ∈ range ((m : ℕ) + 1), ((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) *
      ∑ i, ω i * (rc + Δ * s i) ^ j = ∑ i, ω i * (Δ ^ (m : ℕ) * s i ^ (m : ℕ)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => hpow i)
  rw [hswap, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  field_simp

theorem kernel_centring_perturb {K : ℕ} (rc Δ : ℝ) (hrc : |rc| ≤ 1) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (k k' : ℕ → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη : ∀ j < 2 * K, |k' j - k j| ≤ η) :
    dist (kernelMomentEstimate K rc Δ k') (kernelMomentEstimate K rc Δ k) ≤
      2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).mpr (fun m => ?_)
  have hm := m.isLt
  rw [Real.dist_eq]
  simp only [kernelMomentEstimate]
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_inv, abs_of_pos (pow_pos hΔ0 _)]
  have hsum : |∑ j ∈ range ((m : ℕ) + 1), (((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) * k' j -
      ((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) * k j)| ≤ 2 ^ (2 * K) * η := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range ((m : ℕ) + 1), |((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) * k' j -
          ((m : ℕ).choose j : ℝ) * (-rc) ^ ((m : ℕ) - j) * k j|
        ≤ ∑ j ∈ range ((m : ℕ) + 1), 1 ^ j * |rc| ^ ((m : ℕ) - j) * ((m : ℕ).choose j : ℝ) * η := by
          refine sum_le_sum (fun j hj => ?_)
          rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast, one_pow, one_mul]
          have := hη j (by have := mem_range.mp hj; omega)
          calc ((m : ℕ).choose j : ℝ) * |rc| ^ ((m : ℕ) - j) * |k' j - k j|
              ≤ ((m : ℕ).choose j : ℝ) * |rc| ^ ((m : ℕ) - j) * η := by gcongr
            _ = |rc| ^ ((m : ℕ) - j) * ((m : ℕ).choose j : ℝ) * η := by ring
      _ = (1 + |rc|) ^ (m : ℕ) * η := by rw [add_pow, sum_mul]
      _ ≤ 2 ^ (2 * K) * η := by
          gcongr
          calc (1 + |rc|) ^ (m : ℕ) ≤ 2 ^ (m : ℕ) := by gcongr; linarith
            _ ≤ 2 ^ (2 * K) := pow_le_pow_right₀ (by norm_num) hm.le
  have hinv : (Δ ^ (m : ℕ))⁻¹ ≤ (Δ ^ (2 * K - 1))⁻¹ :=
    inv_anti₀ (pow_pos hΔ0 _) (pow_le_pow_of_le_one hΔ0.le hΔ1 (by omega))
  calc (Δ ^ (m : ℕ))⁻¹ * |_| ≤ (Δ ^ (2 * K - 1))⁻¹ * (2 ^ (2 * K) * η) := by
        gcongr
    _ = 2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ := by ring

/-- **Prony core for estimated kernel moments** (Theorem 6.1(iii), deterministic step). On a compact class of
`γ`-separated rescaled nodes in `[-1, 1]` and weights in `[ω_min, ω_max]`, there are `c₁, L > 0` such that if every
estimated tap `j < 2K` is within `η` of the truth and `δ = 2^{2K} η Δ^{-(2K−1)} ≤ c₁`, an ordered representation with
nonzero weights matching the estimated moments exists, is unique, and its nodes and weights are within `L δ`. -/
theorem kernel_prony_deterministic {K : ℕ} (S : Set (Fin K → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (_hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (_hωle : ωmin ≤ ωmax) :
    ∃ c₁ > 0, ∃ L > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
      ∀ s ∈ S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc ωmin ωmax) →
      ∀ (khat : ℕ → ℝ) (η : ℝ), 0 ≤ η → (∀ j < 2 * K, |khat j - atomTaps rc Δ s ω j| ≤ η) →
      2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ ≤ c₁ →
      (∃ x : PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧
          momentMap K x = kernelMomentEstimate K rc Δ khat) ∧
      ∀ x : PronyParam K, StrictMono x.1 → (∀ i, x.2 i ≠ 0) →
          momentMap K x = kernelMomentEstimate K rc Δ khat →
          ∀ i, |x.1 i - s i| ≤ L * (2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹) ∧
            |x.2 i - ω i| ≤ L * (2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹) := by
  classical
  set Q : Set (PronyParam K) := S ×ˢ Set.pi Set.univ (fun _ => Set.Icc ωmin ωmax) with hQ
  have hQc : IsCompact Q := hS.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hmono : ∀ s ∈ S, StrictMono s := fun s hs i j hij => by
    have := hSsep s hs i j hij; linarith
  have hinjQ : ∀ x ∈ Q, Function.Injective (fderiv ℝ (momentMap K) x) := by
    rintro ⟨s, ω⟩ ⟨hs, hω⟩
    exact p1_momentMap_fderiv_injective (s, ω) (hmono s hs).injective
      (fun i => (lt_of_lt_of_le hωmin (hω i (Set.mem_univ i)).1).ne')
  have hdim : Module.finrank ℝ (PronyParam K) = Module.finrank ℝ (Fin (2 * K) → ℝ) := by
    simp [Module.finrank_prod, two_mul]
  obtain ⟨ρ₀, hρ₀, L, hL, hinv⟩ := p1_uniform_local_inverse (p1_momentMap_contDiff K) hdim hQc hinjQ
  refine ⟨min ρ₀ (min (γ / (4 * L)) (ωmin / (2 * L))), by positivity, L, hL, ?_⟩
  intro rc Δ hrc hΔ0 hΔ1 s hs ω hω khat η hη0 hclose hδ
  have hΔle1 : Δ ≤ 1 := hΔ1.trans (by linarith [abs_nonneg rc])
  set δ := 2 ^ (2 * K) * η * (Δ ^ (2 * K - 1))⁻¹ with hδdef
  have hdist : dist (kernelMomentEstimate K rc Δ khat) (momentMap K (s, ω)) ≤ δ := by
    rw [← kernel_centring_true rc Δ hΔ0.ne' s ω]
    exact kernel_centring_perturb rc Δ hrc.le hΔ0 hΔle1 _ khat η hη0 hclose
  have hx0 : (s, ω) ∈ Q := ⟨hs, fun i _ => hω i⟩
  obtain ⟨z, hz, hfz⟩ := hinv (s, ω) hx0 _ (hdist.trans (hδ.trans (min_le_left _ _)))
  have hzδ : dist z (s, ω) ≤ L * δ := hz.trans (mul_le_mul_of_nonneg_left hdist hL.le)
  have hδγ : δ ≤ γ / (4 * L) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδω : δ ≤ ωmin / (2 * L) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLγ : L * δ ≤ γ / 4 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L)] at hδγ
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith
  have hLω : L * δ ≤ ωmin / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)] at hδω
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  have hzδ' : max (dist z.1 s) (dist z.2 ω) ≤ L * δ := hzδ
  have hz1 : ∀ i, |z.1 i - s i| ≤ L * δ := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist z.1 s i).trans ((le_max_left _ _).trans hzδ')
  have hz2 : ∀ i, |z.2 i - ω i| ≤ L * δ := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist z.2 ω i).trans ((le_max_right _ _).trans hzδ')
  have hzmono : StrictMono z.1 := by
    intro i j hij
    have hsep := hSsep s hs i j hij
    have hi := abs_le.mp (hz1 i)
    have hj := abs_le.mp (hz1 j)
    linarith
  have hzpos : ∀ i, 0 < z.2 i := by
    intro i
    have hi := abs_le.mp (hz2 i)
    linarith [(hω i).1]
  refine ⟨⟨z, hzmono, fun i => (hzpos i).ne', hfz⟩, fun x hxm hxw hxf i => ?_⟩
  have hxz : x = z := p1_ordered_representation_unique x z hxm hzmono hxw (fun i => (hzpos i).ne')
    (hxf.trans hfz.symm)
  rw [hxz]
  exact ⟨hz1 i, hz2 i⟩

/-- The recorded tap sequence of a record with `T₀` taps (zero beyond the record). -/
noncomputable def tapSeq {N T₀ : ℕ} (y : Fin N × Fin T₀ → ℝ) (j : ℕ) : ℝ :=
  if h : j < T₀ then tapAvg y ⟨j, h⟩ else 0

/-- The joint class data of one side of the cut. -/
structure PronyClass (K : ℕ) where
  S : Set (Fin K → ℝ)
  compact : IsCompact S
  γ : ℝ
  γpos : 0 < γ
  sep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i
  box : ∀ s ∈ S, ∀ i, |s i| ≤ 1
  ωmin : ℝ
  ωmax : ℝ
  ωmin_pos : 0 < ωmin
  ωle : ωmin ≤ ωmax

/-- The Prony recovery statement for one side: an estimate exists, and every ordered estimate with nonzero weights
is within `err` of the truth in every node and weight. -/
def PronyRecovers (K : ℕ) (rc Δ : ℝ) (khat : ℕ → ℝ) (s ω : Fin K → ℝ) (err : ℝ) : Prop :=
  (∃ x : PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧ momentMap K x = kernelMomentEstimate K rc Δ khat) ∧
  ∀ x : PronyParam K, StrictMono x.1 → (∀ i, x.2 i ≠ 0) → momentMap K x = kernelMomentEstimate K rc Δ khat →
    ∀ i, |x.1 i - s i| ≤ err ∧ |x.2 i - ω i| ≤ err

/-- **Theorem 7.5(iii), deterministic composition across the cut.** The removed groups form a `K_R`-atom measure
(class `CR`, centring `r_c^R`, spacing `Δ_R`), the retained groups a `K_B`-atom measure (class `CB`, `r_c^B`,
`Δ_B`). Baseline taps are the sum of the two kernels, pilot taps the retained kernel. If every recorded tap average
`j < T₀` (`T₀ ≥ 2K_R, 2K_B`) is within `u` of the truth in both regimes, the retained measure is recovered from the
pilot taps and the removed measure from the difference of taps, each at its own Prony rate. -/
theorem pilot_composition_succeeds {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ (pre post : ℕ → ℝ) (T₀ : ℕ) (u : ℝ), 0 ≤ u → 2 * KR ≤ T₀ → 2 * KB ≤ T₀ →
      (∀ j < T₀, |pre j - (atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j)| ≤ u) →
      (∀ j < T₀, |post j - atomTaps rcB ΔB sB ωB j| ≤ u) →
      2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      PronyRecovers KR rcR ΔR (fun j => pre j - post j) sR ωR
        (LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
      PronyRecovers KB rcB ΔB post sB ωB (LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹)) := by
  obtain ⟨cR, hcR, LR, hLR, hR⟩ := kernel_prony_deterministic CR.S CR.compact CR.γ CR.γpos CR.sep CR.box
    CR.ωmin CR.ωmax CR.ωmin_pos CR.ωle
  obtain ⟨cB, hcB, LB, hLB, hB⟩ := kernel_prony_deterministic CB.S CB.compact CB.γ CB.γpos CB.sep CB.box
    CB.ωmin CB.ωmax CB.ωmin_pos CB.ωle
  refine ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, ?_⟩
  intro rcR ΔR rcB ΔB hrcR hΔR hΔR1 hrcB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB pre post T₀ u hu hTR hTB
    hpre hpost hsmR hsmB
  constructor
  · have hclose : ∀ j < 2 * KR, |(fun j => pre j - post j) j - atomTaps rcR ΔR sR ωR j| ≤ 2 * u := by
      intro j hj
      have h1 := abs_le.1 (hpre j (by omega))
      have h2 := abs_le.1 (hpost j (by omega))
      exact abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
    obtain ⟨hex, huniq⟩ := hR rcR ΔR hrcR hΔR hΔR1 sR hsR ωR hωR _ (2 * u) (by positivity) hclose hsmR
    exact ⟨hex, huniq⟩
  · have hclose : ∀ j < 2 * KB, |post j - atomTaps rcB ΔB sB ωB j| ≤ u := fun j hj => hpost j (by omega)
    obtain ⟨hex, huniq⟩ := hB rcB ΔB hrcB hΔB hΔB1 sB hsB ωB hωB post u hu hclose hsmB
    exact ⟨hex, huniq⟩

/-- **Theorem 7.5(iii) (`n:pilot`), general group counts, end to end.** Records: `N₀` baseline and `N₁` pilot
experiments, each recording kernel taps `0, …, T₀ − 1` (`T₀ = 2 max(K_R, K_B)`) with noise that is sub-Gaussian with
variance proxy `v` (e.g. `N(0, σ²)`), independent within each regime, any joint law across regimes. With
`N ≤ N₀, N₁` and `u = √2 √(log(4T₀/β)) √v/√N`, if the Prony smallness conditions of both sides hold at error `u`,
then with probability at least `1 − β` the removed measure `M_R` (from the difference of taps) and the retained
measure `M_{R̄}` (from the pilot taps) are both recovered, with node and weight errors
`L_R 2^{2K_R} (2u) Δ_R^{-(2K_R−1)}` and `L_B 2^{2K_B} u Δ_B^{-(2K_B−1)}`: each side at the Prony rate for its own
number of groups. The constants depend only on the two classes. -/
theorem thm_7_5_iii_general {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N N₀ N₁ : ℕ),
      0 < N → N ≤ N₀ → N ≤ N₁ →
      ∀ (ξ₀ : Fin N₀ × Fin (2 * max KR KB) → Ω → ℝ) (ξ₁ : Fin N₁ × Fin (2 * max KR KB) → Ω → ℝ) (v : ℝ≥0),
      0 < v → iIndepFun ξ₀ P → (∀ q, HasSubgaussianMGF (ξ₀ q) v P) →
      iIndepFun ξ₁ P → (∀ q, HasSubgaussianMGF (ξ₁ q) v P) →
      ∀ β : ℝ, 0 < β → β < 1 → 1 ≤ max KR KB →
      let u := Real.sqrt 2 * Real.sqrt (Real.log (4 * ((2 * max KR KB : ℕ) : ℝ) / β)) * Real.sqrt v / Real.sqrt N
      2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      P.real {ω | ¬ (PronyRecovers KR rcR ΔR
          (fun j => tapSeq (observedRecord (fun j => atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j) ξ₀ ω) j -
            tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω) j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω)) sB ωB
          (LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹)))} ≤ β := by
  obtain ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, hdet⟩ := pilot_composition_succeeds CR CB
  refine ⟨cR, hcR, LR, hLR, cB, hcB, LB, hLB, ?_⟩
  intro rcR ΔR rcB ΔB hrcR hΔR hΔR1 hrcB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB Ω _ P _ N N₀ N₁ hN hN₀ hN₁
    ξ₀ ξ₁ v hv hind₀ hsub₀ hind₁ hsub₁ β hβ hβ1 hK u hsmR hsmB
  have hT₀1 : (1 : ℝ) ≤ ((2 * max KR KB : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * max KR KB by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  set lg := Real.log (4 * ((2 * max KR KB : ℕ) : ℝ) / β) with hlg
  have hlg0 : 0 < lg := Real.log_pos (by rw [lt_div_iff₀ hβ]; nlinarith)
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (N : ℝ) * u ^ 2 = 2 * v * lg := by
    show (N : ℝ) * (Real.sqrt 2 * Real.sqrt lg * Real.sqrt v / Real.sqrt N) ^ 2 = 2 * v * lg
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hlg0.le,
      Real.sq_sqrt hvr.le, Real.sq_sqrt hNr.le]
    field_simp
  -- failure bound of one tap of one record
  have hone : ∀ {Nk : ℕ}, 0 < Nk → N ≤ Nk → ∀ (ξ : Fin Nk × Fin (2 * max KR KB) → Ω → ℝ), iIndepFun ξ P →
      (∀ q, HasSubgaussianMGF (ξ q) v P) → ∀ j : Fin (2 * max KR KB),
      P.real {ω | u < |(∑ n : Fin Nk, ξ (n, j) ω) / Nk|} ≤ β / (2 * ((2 * max KR KB : ℕ) : ℝ)) := by
    intro Nk hNk hle ξ hi hs j
    refine (tap_noise_failure P hNk ξ v hi hs j hu0).trans ?_
    have hNkr : (N : ℝ) ≤ Nk := by exact_mod_cast hle
    have hexp : Real.exp (-(Nk * u ^ 2) / (2 * v)) ≤ Real.exp (-(N * u ^ 2) / (2 * v)) := by
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (N : ℝ) * u ^ 2 ≤ Nk * u ^ 2 := mul_le_mul_of_nonneg_right hNkr (by positivity)
      linarith
    have hval : Real.exp (-(N * u ^ 2) / (2 * v)) = β / (4 * ((2 * max KR KB : ℕ) : ℝ)) := by
      rw [hu2, show -(2 * (v : ℝ) * lg) / (2 * v) = -lg by field_simp, Real.exp_neg, hlg,
        Real.exp_log (by positivity), inv_div]
    rw [hval] at hexp
    have : β / (4 * ((2 * max KR KB : ℕ) : ℝ)) * 2 = β / (2 * ((2 * max KR KB : ℕ) : ℝ)) := by field_simp; ring
    linarith
  -- union of the failure events of both records
  set F₀ := fun j : Fin (2 * max KR KB) => {ω | u < |(∑ n : Fin N₀, ξ₀ (n, j) ω) / N₀|}
  set F₁ := fun j : Fin (2 * max KR KB) => {ω | u < |(∑ n : Fin N₁, ξ₁ (n, j) ω) / N₁|}
  have hsub : {ω | ¬ (PronyRecovers KR rcR ΔR
          (fun j => tapSeq (observedRecord (fun j => atomTaps rcR ΔR sR ωR j + atomTaps rcB ΔB sB ωB j) ξ₀ ω) j -
            tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω) j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * u) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (tapSeq (observedRecord (atomTaps rcB ΔB sB ωB) ξ₁ ω)) sB ωB
          (LB * (2 ^ (2 * KB) * u * (ΔB ^ (2 * KB - 1))⁻¹)))} ⊆
      (⋃ j ∈ (univ : Finset (Fin (2 * max KR KB))), F₀ j) ∪ (⋃ j ∈ (univ : Finset (Fin (2 * max KR KB))), F₁ j) := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, F₀, F₁, Set.mem_ofPred_eq,
      not_lt, mem_univ, true_and, exists_prop] at hc
    obtain ⟨g₀, g₁⟩ := hc
    apply hω
    refine hdet rcR ΔR rcB ΔB hrcR hΔR hΔR1 hrcB hΔB hΔB1 sR hsR ωR hωR sB hsB ωB hωB _ _ (2 * max KR KB) u hu0
      (by omega) (by omega) (fun j hj => ?_) (fun j hj => ?_) hsmR hsmB
    · simp only [tapSeq, hj, ↓reduceDIte, tapAvg_observed (lt_of_lt_of_le hN hN₀)]
      have := g₀ ⟨j, hj⟩
      simpa only [add_sub_cancel_left] using this
    · simp only [tapSeq, hj, ↓reduceDIte, tapAvg_observed (lt_of_lt_of_le hN hN₁)]
      have := g₁ ⟨j, hj⟩
      simpa only [add_sub_cancel_left] using this
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans ?_)
  have h0 := measureReal_biUnion_finset_le (μ := P) (univ : Finset (Fin (2 * max KR KB))) F₀
  have h1 := measureReal_biUnion_finset_le (μ := P) (univ : Finset (Fin (2 * max KR KB))) F₁
  have hs0 : ∑ j ∈ (univ : Finset (Fin (2 * max KR KB))), P.real (F₀ j) ≤ β / 2 := by
    refine (sum_le_sum fun j _ => hone (lt_of_lt_of_le hN hN₀) hN₀ ξ₀ hind₀ hsub₀ j).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hs1 : ∑ j ∈ (univ : Finset (Fin (2 * max KR KB))), P.real (F₁ j) ≤ β / 2 := by
    refine (sum_le_sum fun j _ => hone (lt_of_lt_of_le hN hN₁) hN₁ ξ₁ hind₁ hsub₁ j).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  linarith

end Paper1Revision41
