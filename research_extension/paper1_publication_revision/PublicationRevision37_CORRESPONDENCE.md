# PublicationRevision37: correspondence note (Main Theorem 7.4(iii), Stage 2)

## Paper statement (Paper1_JEDC_main.tex, Theorem n:exactrate, quoted)

(iii) *The exponent $h(D_\theta)/2$ is attained.* An estimator computed from either record has $|\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^5\, T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$. Since $\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$, the truncation bound of Theorem~\ref{n:eqcut}(iv) has a strictly smaller exponent.

The proof is in S18, "Proof of Main Theorem 7.4(iii)". It has these steps:
* **Taps.** The record gives a tap error `E_φ ≤ δ_T` with probability `1-β/2`, and the effective taps `k̂` follow from it.
* **Stage 1.** A pilot root gives the window `W_T`.
* **Stage 2.** `Ĝ(z) = Σ_{t<L} c_t(z) k̂_t`, with `c(z)` from Lemma B at `δ = δ_T`, on a grid with linear interpolation. Then `Ŝ_M` and the largest root on `W_T` are formed, and `1-θŜ_M(1)Q(D̂_θ)` is evaluated.
* **Error.** The key display is `|Ĝ(z)-G_M̃(z)| ≤ ‖c(z)‖₂(Cδ_T+CT^{-1/2}) + W̃ sup|g-p_{c(z)}| ≤ Cδ_T^{h(z)} log²T`.

## Lean statements (verbatim)

```lean
theorem stieltjes_estimate_from_taps (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ W δ : ℝ, 0 < δ → δ ≤ W/2 →
      ∃ (N : ℕ) (c : Fin N → ℝ), ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ W →
        ∀ khat : ℕ → ℝ,
          Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2) ≤ δ →
          |∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z| ≤
            K * W^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (W/δ))^2
```

```lean
theorem stieltjes_estimate_window (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi h₀ : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1)
    (hfloor : ∀ z ∈ Icc zlo zhi, h₀ ≤ hSlit b z) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ W δ : ℝ, 0 < δ → δ ≤ W/2 →
      ∃ (N : ℕ) (c : Fin N → ℝ), ∀ {ι : Type} (s : Finset ι) (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ W →
        ∀ khat : ℕ → ℝ,
          Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2) ≤ δ →
          |∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z| ≤
            K * W^(1 - h₀) * δ^h₀ * (Real.log (W/δ))^2
```

```lean
theorem stage_two_root_error (S Shat impact : ℝ → ℝ) (θ searchLo lo hi D m E e : ℝ)
    (hsearch : searchLo ≤ lo) (hm : 0 < m) (he : 0 ≤ e)
    (hleft : lo ≤ D - 2*e/m) (hright : D + 2*e/m ≤ hi)
    (hroot : D - 1 + θ*impact D*S D = 0)
    (hcont : ContinuousOn (fun z => z - 1 + θ*impact z*Shat z) (Icc lo hi))
    (hS : ∀ z ∈ Icc lo hi, |Shat z - S z| ≤ E)
    (hscale : ∀ z ∈ Icc lo hi, |θ*impact z| * E ≤ e)
    (hslope : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y →
      m*(y-x) ≤ (y - 1 + θ*impact y*S y) - (x - 1 + θ*impact x*S x)) :
    ∃ root, Paper1Revision29.selectPrincipalRoot (fun z => z - 1 + θ*impact z*Shat z) searchLo hi =
        some root ∧ |root - D| ≤ 2*e/m
```

## What corresponds

* `stieltjes_estimate_from_taps` is the paper's key Stage 2 display. The coefficients `c(z)` depend only on `(z, W, δ)`, so they can be computed by the estimator. The bound holds uniformly over all finite populations with mass `≤ W` and memories in `[0,b]`. The constant is free of the number and the spacing of the atoms, as the paper requires.
* The paper's split `‖c‖(Cδ_T + CT^{-1/2})` is covered: the user supplies `δ` as any bound on the `ℓ²` distance between the first `N` estimated and true taps. Estimated taps beyond the fitted order `L` are set to zero, so the tail `Σ_{t≥L} k_t²` is part of that distance.
* `stieltjes_estimate_window` replaces `h(z)` by a floor `h₀` on the window. `stage_two_root_error` is the step "the estimated residual changes sign at `D_θ ± 2Cε_T/m`, and every estimated root is within `Cε_T/m`". It uses the existing `selectPrincipalRoot` rule (Revision 29).

## Differences and what remains open

Item 3, deliverable 2, is **NOT closed**. The following are not formalized:

1. **Probability.** The tap-error event `‖k̂ - k_{0:L-1}‖₂ ≤ Cδ_T` with probability `≥ 1-β/2` is not formalized. The existing Revision 32–34 lemmas (`record_yule_walker_certified`, `record_covariance_failure`, `uniform_finite_population_price_rate`) prove such an event only inside the `priceCutFromReturns` estimator. They would have to be refactored to expose the tap event, together with the `a*`, `κ*` plug-in map from `φ̂` to `k̂`.
2. **Stage 1.** The pilot and the window `W_T = [D̂⁽¹⁾ ± τ_T]`, with its inclusion test and fallback, are not formalized. This is Revision 34's rate at `(log T)^4 T^{-γ/2}`, used at confidence `1-β/2`.
3. **Exponent.** The passage from the floor `h₀` to `h(D_θ)` up to a constant factor requires `|h(z) - h(D_θ)| log(1/δ_T) = O(1)` on `W_T`. That is a Lipschitz modulus for `hSlit` near `D_θ`, which belongs to workstream W1 (item 4). With it, `stieltjes_estimate_window` at `h₀ = min_{W_T} h` gives the paper's `C δ_T^{h(D_θ)} log² T`.
4. **Construction.** The grid of mesh `T^{-1}` with linear interpolation (the `O(T^{-2})` term from the second derivative of `G_M̃`) is not formalized. Neither is the affine map `G_M̃ ↦ Ŝ_M` of (SMfromphi), the estimate of `S_M(1)` at `(log T)^{7/2}T^{-1/2}`, or the Lipschitz final map `1-θŜ_M(1)Q(·)`.
5. **The other record.** The pricing-error-record version depends on Theorem 7.3(iv), which is W5's workstream. Neither record version is assembled here.

The deterministic content of Stage 2 is machine-checked, relative to a certificate:
* the Lemma B plug-in error, uniform over populations;
* the windowed exponent floor;
* the root localization.

Compile commands:
* `check.sh PublicationRevision37.lean -o /home/claude/leanbuild/olean/PublicationRevision37.olean`: exit 0.
* `PublicationRevision37Axioms.lean`: all 5 theorems use only the three standard axioms.
