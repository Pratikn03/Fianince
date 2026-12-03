# PublicationRevision64.lean: correspondence note

Subject: Online Supplement, Corollary S8.2(ii) (`cor:eqdisclosure`), the reduction from recovery to the pair test and
the composed ratio. Namespace `Paper1Revision64`. The file imports `PublicationRevision55c` and
`PublicationRevision62`.

## Paper statement (quoted)

Online Supplement, Corollary S8.2 (`Paper1_JEDC_online_supplement.tex`):

> (ii) On classes in which both the true and the effective weights lie in compact positive intervals,
> Theorem S5.3 holds in equilibrium. Tagging cuts the experiments needed by a factor of order
> $(\Delta\eta)^{-(4K-2)}$ for weights and $(\Delta\eta)^{-(4K-4)}$ for rates.

Revision 55c proves the price-only divergence bound on the hard pair, the tagged sample sizes and the arithmetic of
the ratio. The registers listed "the reduction from recovery to the pair test, the composition of the bounds into
the ratio and the matching upper bounds" as proved on paper only.

## Lean statements (verbatim)

```lean
theorem posEq_D_eq {K : ℕ} (P : PosEq K) : P.D = 1 - P.kstar * (∑ i, P.wt i) / (1 - P.astar)

theorem posEq_w_eq {K : ℕ} (P : PosEq K) (i : Fin K) :
    P.w i = P.wt i * (P.D - P.r i) / (P.D * (1 - P.astar))

def IsHardPair {L : ℕ} (as ks : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (P P' : PosEq (L + 1)) : Prop :=
  P.astar = as ∧ P.kstar = ks ∧ P'.astar = as ∧ P'.kstar = ks ∧
  (∀ i, P.r i = 1 - rate i) ∧ (∀ i, P'.r i = 1 - rate' i) ∧
  (∀ i, P.wt i = qtilde i * rate i) ∧ (∀ i, P'.wt i = qtilde' i * rate' i)

theorem hardPair_exists (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    ∃ P P' : PosEq (L + 1),
      P.A = P'.A ∧ P.sF2 = P'.sF2 ∧ P.sX2 = P'.sX2 ∧ P.ab = P'.ab ∧ P.κ = P'.κ ∧ P.D = P'.D ∧
      IsHardPair as ks qtilde rate qtilde' rate' P P'

theorem hardPair_D {L : ℕ} (as ks W : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    ∑ i, P.wt i = W ∧ ∑ i, P'.wt i = W ∧ P.D = 1 - ks * W / (1 - as) ∧ P'.D = 1 - ks * W / (1 - as)

theorem hardPair_price_record {L : ℕ} (as ks : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    (∀ (Hs x : ℕ → ℝ) (u : Fin (L + 1) → ℕ → ℝ), IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u →
      Hs 0 = 0 → (∀ i, u i 0 = 0) → ∀ t, x t = actualCohortImpulse as ks qtilde rate t) ∧
    (∀ (Hs x : ℕ → ℝ) (u : Fin (L + 1) → ℕ → ℝ), IsEqPath P' (fun t => if t = 0 then 1 else 0) Hs x u →
      Hs 0 = 0 → (∀ i, u i 0 = 0) → ∀ t, x t = actualCohortImpulse as ks qtilde' rate' t)

theorem hardPair_weight_gap (L : ℕ) (hL : 1 ≤ L) (as ks c d W : ℝ) (has1 : as < 1) (hd : 0 ≤ d) (hW : 0 < W)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    2 * L * W * (P.D - c) / (4 ^ L * P.D * (1 - as)) ≤ P.w 0 - P'.w 0

theorem hardPair_rate_gap (L : ℕ) (as ks c d : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    P.r 0 - P'.r 0 = 2 * d / (2 * L + 1)

theorem recovery_decides {n L : ℕ} (μA μB : Measure (ObservationRecord n)) [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (est : ObservationRecord n → Fin (L + 1) → ℝ)
    (hest : ∀ i, Measurable fun x => est x i) (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ)
    (hgap : 2 * tol < vA 0 - vB 0)
    (hA : 1 - α₀ ≤ μA.real (recoverEvent est vA tol)) (hB : 1 - α₀ ≤ μB.real (recoverEvent est vB tol)) :
    MeasurableSet (recoverEvent est vB tol) ∧ μA.real (recoverEvent est vB tol) ≤ α₀ ∧
      μB.real (recoverEvent est vB tol)ᶜ ≤ α₀

theorem price_only_recovery_lower (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hgap : 2 * tol < vA 0 - vB 0) (hα : α₀ < 1 / 2)
    (Pcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (vA, actualCohortImpulse as ks qtilde rate) ∈ Pcls)
    (hPB : (vB, actualCohortImpulse as ks qtilde' rate') ∈ Pcls)
    (hrec : RecoversWeights N T L variance tol α₀ Pcls) :
    4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        d ^ (4 * (L + 1) - 2) ≤ N

noncomputable def taggedLaw {K : ℕ} (N : ℕ) (m : Fin K → ℝ) (vf : ℝ≥0) : Measure (Fin K → Fin N → ℝ) :=
  Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (m i) vf

def TaggedRecovers {K : ℕ} (Cls : Set (PosEq K)) (N : ℕ) (vf : ℝ≥0) (ε β : ℝ) : Prop :=
  ∃ est : (Fin K → Fin N → ℝ) → Fin K → ℝ, (∀ i, Measurable fun X => est X i) ∧
    ∀ P ∈ Cls, ∀ (Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ),
      IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u → Hs 0 = 0 → (∀ i, u i 0 = 0) →
      taggedLaw N (fun i => u i 1) vf (⋃ i : Fin K, {X | ε ≤ |est X i - P.w i|}) ≤ ENNReal.ofReal β

noncomputable def minTaggedCount {K : ℕ} (Cls : Set (PosEq K)) (vf : ℝ≥0) (ε β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRecovers Cls N vf ε β}

theorem tagged_recovers {K : ℕ} (Cls : Set (PosEq K)) (ks : ℝ) (hks : ∀ P ∈ Cls, P.kstar = ks) (N : ℕ)
    (hN : 0 < N) (vf : ℝ≥0) (ε β : ℝ) (hε : 0 < ε) (hsize : K * (vf : ℝ) ≤ N * ks ^ 2 * ε ^ 2 * β) :
    TaggedRecovers Cls N vf ε β

theorem minTaggedCount_spec {K : ℕ} (hK : 0 < K) (Cls : Set (PosEq K)) (ks : ℝ) (hks0 : 0 < ks)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (vf : ℝ≥0) (hvf : vf ≠ 0) (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    0 < minTaggedCount Cls vf ε β ∧
      minTaggedCount Cls vf ε β ≤ ⌈K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊

noncomputable def rateLip (ks ωmin ωmax B : ℝ) : ℝ :=
  (2 * (ωmax * |ks| + ωmax * (|ks| + B)) / (ωmin ^ 2 * |ks|) + 1) / |ks|

def TaggedRateRecovers {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (N : ℕ) (vf : ℝ≥0) (tol β : ℝ) : Prop :=
  ∃ est : (Fin 3 → Fin N → ℝ) → ℝ, Measurable est ∧
    ∀ P ∈ Cls, ∀ (Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ),
      IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u → Hs 0 = 0 → (∀ j, u j 0 = 0) →
      (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) vf)
        {X | tol < |est X - P.r i|} ≤ ENNReal.ofReal β

noncomputable def minTaggedRateCount {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (vf : ℝ≥0) (tol β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRateRecovers Cls i N vf tol β}

theorem tagged_rate_recovers {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (ks ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (hw1 : ∀ P ∈ Cls, ωmin ≤ P.w i) (hw2 : ∀ P ∈ Cls, P.w i ≤ ωmax)
    (hB : ∀ P ∈ Cls, |P.astar * P.kstar + P.kstar ^ 2 * ∑ j, P.wt j| ≤ B)
    (N : ℕ) (hN : 0 < N) (vf : ℝ≥0) (e β : ℝ) (he0 : 0 < e) (he : e ≤ ωmin * |ks| / 2)
    (hsize : 3 * (vf : ℝ) ≤ N * e ^ 2 * β) :
    TaggedRateRecovers Cls i N vf (rateLip ks ωmin ωmax B * e) β

theorem minTaggedRateCount_spec {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (ks ωmin ωmax B : ℝ) (hks0 : 0 < ks)
    (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (hB0 : 0 ≤ B)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (hw1 : ∀ P ∈ Cls, ωmin ≤ P.w i) (hw2 : ∀ P ∈ Cls, P.w i ≤ ωmax)
    (hB : ∀ P ∈ Cls, |P.astar * P.kstar + P.kstar ^ 2 * ∑ j, P.wt j| ≤ B)
    (vf : ℝ≥0) (hvf : vf ≠ 0) (τ β : ℝ) (hτ : 0 < τ) (hβ : 0 < β)
    (hτle : τ ≤ rateLip ks ωmin ωmax B * ωmin * |ks| / 2) :
    0 < minTaggedRateCount Cls i vf τ β ∧
      minTaggedRateCount Cls i vf τ β ≤ ⌈3 * (vf : ℝ) * rateLip ks ωmin ωmax B ^ 2 / (τ ^ 2 * β)⌉₊

theorem cor_eqdisclosure_ii_weights (L : ℕ) (hL : 1 ≤ L) (as ks c d W s sF2 sX2 : ℝ) (T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P')
    (tol α₀ ε β : ℝ) (htol : 2 * tol < 2 * L * W * (P.D - c) / (4 ^ L * P.D * (1 - as))) (hα : α₀ < 1 / 2)
    (hε : 0 < ε) (hβ : 0 < β) (Pcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (P.w, actualCohortImpulse as ks qtilde rate) ∈ Pcls)
    (hPB : (P'.w, actualCohortImpulse as ks qtilde' rate') ∈ Pcls) :
    (∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N) ∧
    0 < minTaggedCount {P, P'} vf ε β ∧
    minTaggedCount {P, P'} vf ε β ≤ ⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ ∧
    (∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ : ℝ) / d ^ (4 * (L + 1) - 2) ≤
        (N : ℝ) / minTaggedCount {P, P'} vf ε β) ∧
    ENNReal.ofReal (4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ : ℝ) / d ^ (4 * (L + 1) - 2)) *
        (minTaggedCount {P, P'} vf ε β : ℝ≥0∞) ≤ minRecoveryCountE T L variance tol α₀ Pcls

theorem cor_eqdisclosure_ii_rates (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P')
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hw1 : ωmin ≤ P.w 0) (hw2 : P.w 0 ≤ ωmax) (hw1' : ωmin ≤ P'.w 0)
    (hw2' : P'.w 0 ≤ ωmax)
    (φ α₀ β : ℝ) (hφ0 : 0 < φ) (hφ : φ < 1 / (2 * L + 1)) (hα : α₀ < 1 / 2) (hβ : 0 < β)
    (hφd : φ * d ≤ rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) * ωmin * |ks| / 2)
    (Rcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (P.r, actualCohortImpulse as ks qtilde rate) ∈ Rcls)
    (hPB : (P'.r, actualCohortImpulse as ks qtilde' rate') ∈ Rcls) :
    (∀ N : ℕ, RecoversWeights N T L variance (φ * d) α₀ Rcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N) ∧
    0 < minTaggedRateCount {P, P'} 0 vf (φ * d) β ∧
    minTaggedRateCount {P, P'} 0 vf (φ * d) β ≤
      ⌈3 * (vf : ℝ) * rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) ^ 2 / ((φ * d) ^ 2 * β)⌉₊ ∧
    (∀ N : ℕ, RecoversWeights N T L variance (φ * d) α₀ Rcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (3 * (vf : ℝ) * rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) ^ 2 / (φ ^ 2 * β) + 1) / d ^ (4 * L) ≤
        (N : ℝ) / minTaggedRateCount {P, P'} 0 vf (φ * d) β)
```

`PosEq`, `actualCohortImpulse`, `gridNode` and `cor_eqdisclosure_ii_pair` are those of Revision 55c and of the main
project; `RecoversWeights` and `minRecoveryCountE` those of Revision 62.

## Correspondence

| Paper | Lean |
|---|---|
| a positive-impact equilibrium with positive weights and $D>\max_ir_i$ | `P : PosEq K` |
| two equilibria with the same primitives whose prices are the hard pair | `IsHardPair as ks qtilde rate qtilde' rate' P P'`; they exist (`hardPair_exists`) |
| the price record of a reset experiment | `tapLaw N T (actualCohortImpulse as ks qtilde rate) variance` (`hardPair_price_record`) |
| recovering the true weights to a fixed accuracy, from prices | `RecoversWeights N T L variance tol α₀ Pcls` on a class `Pcls` that contains both equilibria |
| the tagged record: each group's flow response with independent noise | `taggedLaw` |
| experiments needed with tagging | `minTaggedCount`, `minTaggedRateCount`: least counts at which the tagged estimator recovers on the class |
| the factor $(\Delta\eta)^{-(4K-2)}$ for weights | `cor_eqdisclosure_ii_weights`: `c₀ / N_t / d ^ (4 * (L + 1) - 2) ≤ N / minTaggedCount` for every recovering `N`, and the product form against `minRecoveryCountE` |
| the factor $(\Delta\eta)^{-(4K-4)}$ for rates | `cor_eqdisclosure_ii_rates`: `c₀ / (…) / d ^ (4 * L) ≤ N / minTaggedRateCount` |

## What is established

* `posEq_D_eq`, `posEq_w_eq`, `hardPair_D`, `hardPair_weight_gap`, `hardPair_rate_gap`: in the two equilibria the
  true weight of the first group differs by at least $2(K-1)W(D-c)/\{4^{K-1}D(1-a^*)\}$ and its rate by
  $2d/(2K-1)$.
* `recovery_decides`: a procedure that recovers a coordinate to accuracy below half its gap, with confidence
  $1-\alpha_0$ on both economies, is a test between them with both error probabilities at most $\alpha_0$.
* `price_only_recovery_lower`: so every price-only procedure that recovers the weights needs at least
  $c_0\,d^{-(4K-2)}$ experiments.
* `tagged_recovers`, `minTaggedCount_spec`, `tagged_rate_recovers`, `minTaggedRateCount_spec`: the least tagged
  counts are positive and at most the explicit sample sizes of Revision 55c.
* `cor_eqdisclosure_ii_weights`, `cor_eqdisclosure_ii_rates`: the ratio of any recovering price-only count to the
  least tagged count is at least the stated power of the spacing; for weights also against the least price-only
  count, in `ℝ≥0∞`.

## Proof

The two equilibria produce the price records of the hard pair, so Revision 55c bounds any test between them. A
recovering procedure is such a test (`recovery_decides`), which gives the price-only bound. The tagged estimator of
Revision 55c succeeds at an explicit count, so the least tagged count is at most that. Dividing gives the ratio.

## Hypotheses and scope

The hard pair is the binomial-grid pair. $\kappa^*$ is known to the tagged estimators. The tagged weight estimate
uses each group's first flow; the tagged rate estimate uses the first two flows of group 0 and the second price.
Estimators are deterministic. For rates: tolerance $\phi d$ with $\phi<1/(2K-1)$, $d\le1$, the true weight of
group 0 in $[\omega_{\min},\omega_{\max}]$ in both equilibria, and `hφd`.

## What is not formalized

The matching upper bounds on the ratio: that a price-only procedure succeeds on the equilibrium class at order
$(\Delta\eta)^{-(4K-2)}$ experiments, and lower bounds on the tagged counts. The stationary-record limit theorems
of Proposition S5.2, which part (i) cites.

## Axioms

`PublicationRevision64Axioms.lean` prints the axioms of all 15 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
