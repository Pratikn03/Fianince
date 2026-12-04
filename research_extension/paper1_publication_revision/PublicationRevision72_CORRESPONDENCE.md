# PublicationRevision72.lean: correspondence note

Subject: Online Supplement, Theorem S5.3(i) (`thm:discvalue`), the two-sided count of price-only experiments and
the two-sided ratio to the tagged count, for the weights. Namespace `Paper1Revision72`. The file imports
`PublicationRevision62`, `CurrentProofs.Paper1PronyUpper`, `CurrentProofs.Paper1GeneralLevel` and
`CurrentProofs.Paper1Tagged`.

## Paper statement (quoted)

Online Supplement, Theorem S5.3 (`Paper1_JEDC_online_supplement.tex`):

> Let $N_p$ and $N_t$ be the numbers of experiments needed, without and with tagging, for a fixed accuracy and
> confidence. There are constants $0<c\le C<\infty$, depending on $(\sigma,\sigma_f)$ and the class but not on
> $\Delta\eta$, such that (i) to recover the weights to a fixed accuracy smaller than half the weight difference
> between the Gauss and Gauss--Radau economies (so that recovering the weights decides between them),
> $c\le N_t\le C$, so $N_p/N_t\asymp(\Delta\eta)^{-(4K-2)}$.

Revisions 52d, 62 and 64 prove the lower bound on $N_p$, the tagged sample size and the one-sided ratio. The
registers listed "composing the upper bounds into the two-sided ratio" as proved on paper only.

## Lean statements (verbatim)

```lean
def RecoversAny (N T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : Prop :=
  ∃ est : ObservationRecord (N * T) → Fin (L + 1) → ℝ,
    ∀ p ∈ P, tapLaw N T p.2 σ2 (recoverEvent est p.1 tol)ᶜ ≤ ENNReal.ofReal α

theorem recoversAny_of_recoversWeights {N T L : ℕ} {σ2 : ℝ≥0} {tol α : ℝ}
    {P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))} (h : RecoversWeights N T L σ2 tol α P) :
    RecoversAny N T L σ2 tol α P

theorem any_recovery_decides {X : Type*} [MeasurableSpace X] (μA μB : Measure X) {L : ℕ}
    (est : X → Fin (L + 1) → ℝ) (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hα₀ : 0 ≤ α₀)
    (hgap : 2 * tol < vA 0 - vB 0)
    (hA : μA {x | ∀ i, |est x i - vA i| ≤ tol}ᶜ ≤ ENNReal.ofReal α₀)
    (hB : μB {x | ∀ i, |est x i - vB i| ≤ tol}ᶜ ≤ ENNReal.ofReal α₀) :
    ∃ S : Set X, MeasurableSet S ∧ μA.real S ≤ α₀ ∧ μB.real Sᶜ ≤ α₀

theorem price_only_any_lower (L : ℕ) (a κ c d W H : ℝ) (N T : ℕ) (q rate q' rate' : Fin (L + 1) → ℝ)
    (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), q i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), q' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (hh' : ∀ t, t < T → |actualCohortImpulse a κ q' rate' t| ≤ H)
    (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hα0 : 0 ≤ α₀) (hα : α₀ ≤ 1 / 2) (hgap : 2 * tol < vA 0 - vB 0)
    (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (vA, actualCohortImpulse a κ q rate) ∈ P) (hPB : (vB, actualCohortImpulse a κ q' rate') ∈ P)
    (hrec : RecoversAny N T L σ2 tol α₀ P) :
    4 * (σ2 : ℝ) * (1 - 2 * α₀) ^ 2 ≤
      N * T * ((2 * W * 2 ^ T * d ^ (2 * L + 1)) * p1GapConst a |κ| W H T) ^ 2

def priceClass (L : ℕ) (a κ : ℝ) (S : Set (Fin (L + 1) → ℝ)) (ωmin ωmax rc Δ : ℝ) :
    Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)) :=
  {p | ∃ s ∈ S, (∀ i, p.1 i ∈ Set.Icc ωmin ωmax) ∧ p.2 0 = κ ∧
    ∀ t, p.2 (t + 1) = a * p.2 t + κ * ∑ j ∈ range (t + 1), (∑ i, p.1 i * (rc + Δ * s i) ^ j) * p.2 (t - j)}

theorem impulse_mem_priceClass (L : ℕ) (a κ : ℝ) (S : Set (Fin (L + 1) → ℝ)) (ωmin ωmax rc Δ : ℝ)
    (w s q rate : Fin (L + 1) → ℝ) (hs : s ∈ S) (hw : ∀ i, w i ∈ Set.Icc ωmin ωmax)
    (hr : ∀ i, 1 - rate i = rc + Δ * s i) (hq : ∀ i, q i * rate i = w i) :
    (w, actualCohortImpulse a κ q rate) ∈ priceClass L a κ S ωmin ωmax rc Δ

noncomputable def tapMean (N T t : ℕ) : ObservationRecord (N * T) → ℝ :=
  linEstimate N T (fun s => if s = t then 1 else 0)

theorem tapMean_tail (N T : ℕ) (hN : 0 < N) (k : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (t : ℕ) (ht : t < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (tapLaw N T k σ2).real {x | ε ≤ |tapMean N T t x - k t|} ≤ Real.exp (-((N : ℝ) * ε ^ 2) / (2 * σ2))

theorem price_only_recovers (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc : |rc| < 1)
    (tol : ℝ) (htol : 0 < tol) :
    ∃ e₀ > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - |rc| → ∀ (N T : ℕ) (σ2 : ℝ≥0) (α : ℝ),
      0 < N → 2 * (L + 1) < T → σ2 ≠ 0 → 0 < α →
      2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) ≤ N * (e₀ * Δ ^ (2 * (L + 1) - 1)) ^ 2 →
      RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ)

theorem thm_discvalue_i_price_two_sided (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc0 : 0 ≤ rc) (hrc1 : rc < 1)
    (W : ℝ) (hW : 0 < W) (hSA : pairNodeA L ∈ S) (hSB : pairNodeB L ∈ S)
    (hwA : ∀ i, pairWeightA L W i ∈ Set.Icc ωmin ωmax) (hwB : ∀ i, pairWeightB L W i ∈ Set.Icc ωmin ωmax)
    (tol : ℝ) (htol : 0 < tol) (hgap : tol < L * W / 4 ^ L) (T : ℕ) (hT : 2 * (L + 1) < T) :
    ∃ e₀ > 0, ∃ Clow ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ < 1 - rc → ∀ (σ2 : ℝ≥0) (α : ℝ), σ2 ≠ 0 → 0 < α → α ≤ 1 / 2 →
      (∀ N : ℕ, RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) →
        4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤ Clow * N * Δ ^ (4 * L + 2)) ∧
      (∀ N : ℕ, 0 < N → 2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) ≤ N * e₀ ^ 2 * Δ ^ (4 * L + 2) →
        RecoversAny N T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ))

noncomputable def minPriceCount (T L : ℕ) (σ2 : ℝ≥0) (tol α : ℝ) (P : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ))) : ℕ :=
  sInf {N | 0 < N ∧ RecoversAny N T L σ2 tol α P}

def TaggedRecoversRF (K N : ℕ) (a κ : ℝ) (vf : ℝ≥0) (tol β : ℝ) : Prop :=
  ∃ est : (Fin K → Fin N → ℝ) → Fin K → ℝ, ∀ q rate : Fin K → ℝ,
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N =>
        gaussianReal (q i * cohortImpulseMemory a κ q rate i 0) vf)
      {x | ¬ ∀ i, |est x i - q i * rate i| ≤ tol} ≤ ENNReal.ofReal β

theorem tagged_recovers_rf (K N : ℕ) (hN : 0 < N) (a κ : ℝ) (hκ : κ ≠ 0) (vf : ℝ≥0) (tol β : ℝ)
    (htol : 0 < tol) (hsize : K * (vf : ℝ) ≤ N * κ ^ 2 * tol ^ 2 * β) : TaggedRecoversRF K N a κ vf tol β

noncomputable def minTaggedCountRF (K : ℕ) (a κ : ℝ) (vf : ℝ≥0) (tol β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRecoversRF K N a κ vf tol β}

theorem minTaggedCountRF_spec (K : ℕ) (hK : 0 < K) (a κ : ℝ) (hκ : κ ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (tol β : ℝ) (htol : 0 < tol) (hβ : 0 < β) :
    0 < minTaggedCountRF K a κ vf tol β ∧
      minTaggedCountRF K a κ vf tol β ≤ ⌈K * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊

theorem thm_discvalue_i_ratio (L : ℕ) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin (L + 1) → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (rc : ℝ) (hrc0 : 0 ≤ rc) (hrc1 : rc < 1)
    (W : ℝ) (hW : 0 < W) (hSA : pairNodeA L ∈ S) (hSB : pairNodeB L ∈ S)
    (hwA : ∀ i, pairWeightA L W i ∈ Set.Icc ωmin ωmax) (hwB : ∀ i, pairWeightB L W i ∈ Set.Icc ωmin ωmax)
    (tol : ℝ) (htol : 0 < tol) (hgap : tol < L * W / 4 ^ L) (T : ℕ) (hT : 2 * (L + 1) < T)
    (vf : ℝ≥0) (hvf : vf ≠ 0) (β : ℝ) (hβ : 0 < β) :
    ∃ e₀ > 0, ∃ Clow ≥ 0, ∀ Δ : ℝ, 0 < Δ → Δ < 1 - rc → ∀ (σ2 : ℝ≥0) (α : ℝ), σ2 ≠ 0 → 0 < α → α ≤ 1 / 2 →
      0 < minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) ∧
      0 < minTaggedCountRF (L + 1) a κ vf tol β ∧
      minTaggedCountRF (L + 1) a κ vf tol β ≤ ⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ ∧
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤
        Clow * (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) * Δ ^ (4 * L + 2) ∧
      (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) ≤
        2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) / (e₀ ^ 2 * Δ ^ (4 * L + 2)) + 1 ∧
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤
        Clow * (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (κ ^ 2 * tol ^ 2 * β)⌉₊ : ℝ) *
          ((minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
            minTaggedCountRF (L + 1) a κ vf tol β) * Δ ^ (4 * L + 2) ∧
      (minPriceCount T L σ2 tol α (priceClass L a κ S ωmin ωmax rc Δ) : ℝ) /
          minTaggedCountRF (L + 1) a κ vf tol β ≤
        2 * (σ2 : ℝ) * Real.log (2 * ((L : ℝ) + 1) / α) / (e₀ ^ 2 * Δ ^ (4 * L + 2)) + 1

theorem ratio_hypotheses_hold (L : ℕ) (hL : 1 ≤ L) (W : ℝ) (hW : 0 < W) :
    IsCompact ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)) ∧
    (0 : ℝ) < 4 / (2 * (L : ℝ) + 1) ∧
    (∀ s ∈ ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)), ∀ i j, i < j →
      4 / (2 * (L : ℝ) + 1) ≤ s j - s i) ∧
    (∀ s ∈ ({pairNodeA L, pairNodeB L} : Set (Fin (L + 1) → ℝ)), ∀ i, |s i| ≤ 1) ∧
    0 < W / 2 ^ (2 * L) ∧ W / 2 ^ (2 * L) ≤ 2 * W ∧
    (∀ i, pairWeightA L W i ∈ Set.Icc (W / 2 ^ (2 * L)) (2 * W)) ∧
    (∀ i, pairWeightB L W i ∈ Set.Icc (W / 2 ^ (2 * L)) (2 * W)) ∧
    0 < L * W / (2 * 4 ^ L) ∧ L * W / (2 * 4 ^ L) < L * W / 4 ^ L
```

## Correspondence

| Paper | Lean |
|---|---|
| $K$ groups | `L + 1`; the exponent $4K-2$ is `4 * L + 2` |
| $\Delta\eta$, $r_c$ | `Δ`, `rc` |
| the class: rates $r_c+\Delta\eta\,s$, $s$ in a compact set of $\vartheta$-separated ordered points; weights in $[\omega_{\min},\omega_{\max}]$ | `priceClass L a κ S ωmin ωmax rc Δ`, with `hS`, `hSsep` (separation `γ`), `hSbox` |
| the price response to a unit impulse | the second component `p.2` of a member, defined by the closed-loop recursion |
| $N$ reset experiments of $T$ taps with independent $N(0,\sigma^2)$ noise | `tapLaw N T k σ2` |
| a procedure that recovers the weights to accuracy `tol` with confidence $1-\alpha$ | `RecoversAny N T L σ2 tol α P`: the outer probability of the failure set is at most `α`; the procedure need not be measurable |
| $N_p$ | `minPriceCount T L σ2 tol α (priceClass …)` |
| the tagged experiment: each class's flow response at the first date, with $N(0,\sigma_f^2)$ noise | `TaggedRecoversRF K N a κ vf tol β` |
| $N_t$ | `minTaggedCountRF (L + 1) a κ vf tol β` |
| $c\le N_t\le C$ | `0 < N_t ∧ N_t ≤ ⌈(L+1) vf / (κ² tol² β)⌉₊` |
| $N_p/N_t\asymp(\Delta\eta)^{-(4K-2)}$ | the last two lines of `thm_discvalue_i_ratio` |

## What is established

`thm_discvalue_i_price_two_sided`: constants `e₀ > 0` and `Clow ≥ 0`, depending on the class but not on `Δ`, `σ²`
or `α`, such that (a) every `N` at which some procedure recovers the weights satisfies
`4 σ² (1 - 2α)² ≤ Clow N Δ^(4L+2)`, and (b) every `N` with `2 σ² log(2(L+1)/α) ≤ N e₀² Δ^(4L+2)` admits a
recovering procedure. `thm_discvalue_i_ratio`: the least price-only count `N_p` and the least tagged count `N_t`
are positive, `N_t` is bounded by a constant free of `Δ`, and `N_p / N_t` is bounded below by a positive multiple
of `Δ^(-(4L+2))` and above by `2 σ² log(2(L+1)/α) / (e₀² Δ^(4L+2)) + 1`. `ratio_hypotheses_hold` exhibits a class
that satisfies all the hypotheses, for every `L ≥ 1`.

## Proof

Lower bound: a recovering procedure decides between the two members of the hard pair on a measurable hull of its
failure set (`any_recovery_decides`), and Revision 52d bounds the Gaussian divergence of the pair. Upper bound: the
procedure averages each of the first `2(L+1)` taps over the `N` experiments (`tapMean_tail` is the Gaussian tail
bound) and inverts the moments with the Prony map, whose error bound is `CurrentMM.p1_prony_deterministic`. The
tagged count uses `p1_thm_tagged_recovery_all_classes`. The ratio composes the two.

## Hypotheses and scope

Gaussian tap noise; `κ ≠ 0`; `0 ≤ rc < 1` and `0 < Δ < 1 - rc`; a compact set `S` of ordered, `γ`-separated
rescaled nodes in `[-1, 1]` that contains both members of the hard pair; weights in `[ωmin, ωmax]`, `0 < ωmin`; the
accuracy `tol` below `L W / 4^L` (half the weight gap of the pair); `2(L+1) < T`; `0 < α ≤ 1/2`. The tagged
experiment is the reduced form: one noisy observation per class of that class's first flow response. The bounds are
for the weights, part (i) of the theorem.

## What is not formalized

Part (ii), the two-sided ratio for the rates: the lower bound on `N_p` and the one-sided ratio are in Revision 64;
the matching price-only upper bound for the rates (the node error of the Prony map) is proved on paper. The
equilibrium version, Corollary S8.2(ii), has its lower bound and one-sided ratio in Revision 64; its matching upper
bound is proved on paper.

## Axioms

`PublicationRevision72Axioms.lean` prints the axioms of eleven declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
