# Revision 40d correspondence note: Theorem 6.2 (i) and (ii)

Per the coordinator's decision, the manuscript adopts the Lean constants of
`Paper1Revision40.passive_record_rate`: with probability at least `1 - 2β`, for any `β > 0` and
`T ≥ 128L²/(m⁴β)`,
`‖k̂ - k_(0:L-1)‖₂ ≤ (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`, `|Ŝ - S| ≤ κ√L‖k̂ - k_(0:L-1)‖₂ + ρ_L`,
`ρ_L = κW̄r̄^L/(1-r̄)`. Parts (i) and (ii) below are derived from that theorem. `T` is the number
of regression rows; the record `x_(1-L), …, x_T` has length `n = T + L`. File:
`PublicationRevision40d.lean` (imports Revision 40 and Revision 41d), audited by
`PublicationRevision40dAxioms.lean` (all six theorems: `propext, Classical.choice, Quot.sound`).

## Part (i): the budget

Paper (current wording): "With `L` of order `log(1/(εβ))`, `|Ŝ - S| ≤ ε` with probability at least
`1 - 3β` once `T ≥ C ε^(-2) β^(-1) log²(1/(εβ))`."

**Exact formula proved (for the manuscript).** Put `ℓ = log(1/r̄)`, `A = 8κW̄/((1-r̄)m²)`,
`B = κW̄/(1-r̄)`. If

  `L ≥ (2/ℓ) · log( 2(2A/ℓ + B)/ε )`  and  `T ≥ max{ 128 L²/(m⁴β), 2048 L²/(m⁴ β ε²) }`,

then `|Ŝ - S| ≤ ε` with probability at least `1 - 2β`, for every `ε > 0`, `β > 0`, whatever the
number of groups and the spacing (`passive_budget_record_length`). The depth needed is
`O(log(1/ε))` (no `β`), and the record length is `O(ε^(-2) β^(-1) log²(1/ε))` (for `ε ≤ 4` the
second term of the maximum dominates). The underlying statement with an arbitrary depth is
`passive_budget_accuracy`: it needs `ρ_L(8L/m² + 1) ≤ ε/2` and the same two bounds on `T`.

Suggested wording: "(i) With `L ≥ (2/ℓ)log(2(2A/ℓ+B)/ε)`, `ℓ = log(1/r̄)`, `A = 8κW̄/((1-r̄)m²)`,
`B = κW̄/(1-r̄)`, `|Ŝ - S| ≤ ε` with probability at least `1 - 2β` once
`T ≥ max{128L²/(m⁴β), 2048L²/(m⁴βε²)}`, whatever the number of groups and the spacing of their
memories."

```lean
theorem passive_budget_accuracy {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (hTε : 2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ ((n-L : ℕ) : ℝ))
    (hdepth : κ*Wbar*rbar^L/(1-rbar) * (8*L/m^2 + 1) ≤ ε/2)
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ |a + ∑ j, passiveThetaFit n L hL a y j - (a + κ * ∑ i ∈ s, w i / (1 - r i))| ≤ ε}
        ≤ 2*β
```

```lean
theorem passive_budget_record_length {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 < rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β) (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n)
    (hdepth : 2 * Real.log ((2*(8*κ*Wbar/((1-rbar)*m^2))/Real.log (1/rbar) +
      κ*Wbar/(1-rbar))/(ε/2)) / Real.log (1/rbar) ≤ L)
    (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ))
    (hTε : 2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), passiveAR s w r a κ k * ψ (j-k)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ |a + ∑ j, passiveThetaFit n L hL a y j - (a + κ * ∑ i ∈ s, w i / (1 - r i))| ≤ ε}
        ≤ 2*β
```

Supporting: ```lean
theorem geometric_depth (r A B y : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : 0 < y) (L : ℕ)
    (hL : 2 * Real.log ((2*A/Real.log (1/r) + B)/y) / Real.log (1/r) ≤ L) :
    (A*L + B) * r^L ≤ y
```

## Part (ii): composition by Prony's method

Paper (current wording): "On the compact class of Theorem 6.1(iii) (rates `r_c + Δη s` with `s`
`γ`-separated, weights in `[w_min, w_max]`, `w_min > 0`, spacing `Δη ≤ Δη_0`), Prony's method applied
to `k̂_0, …, k̂_(2K-1)` recovers every weight to accuracy `ε ∈ (0, ε_0]` with probability at least
`1 - 3β` once `L` is of order `log(1/(εβΔη))` and `T ≥ C ε^(-2) β^(-1) (Δη)^(-(4K-2)) log(1/(εβΔη))`."

Lean model: the population is `K` atoms at memories `r_c + Δ s_i` with weights `ω_i`
(`ι = Fin K`, `w = ω`, `r i = r_c + Δ s_i` in `passive_record_rate`); the class is Revision 41d's
`PronyClass K` (compact set `S` of rescaled offsets, `γ`-separated and in `[-1,1]`, weights in
`[ω_min, ω_max]`, `ω_min > 0`). Prony's method is `kernel_prony_deterministic` (Revision 41d) on the
centred, rescaled moments of `k̂_0, …, k̂_(2K-1)`, `k̂ = θ̂/κ`:

```lean
def passiveKernelSeq (n L : ℕ) (hL : 0 < L) (a κ : ℝ) (y : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < L then (κ⁻¹ • passiveThetaFit n L hL a y) ⟨j, h⟩ else 0
```

`PronyRecovers K rc Δ k̂ s ω err` (Revision 41d) means: an ordered estimate with nonzero weights
matching the estimated moments exists, and every such estimate is within `err` of every true
offset `s_i` and weight `ω_i`.

```lean
theorem passive_prony_recovery {K : ℕ} (C : PronyClass K) :
    ∃ c₁ > 0, ∃ LP > 0, ∀ (rc Δ : ℝ), |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
    ∀ sv ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
    ∀ (a κ m rbar Wbar σ β : ℝ) (n L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ → 0 < β →
      (∀ i, rc + Δ * sv i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
      a + κ * ∑ i, ω i / (1 - (rc + Δ * sv i)) ≤ 1 - m →
      2 * K ≤ L → L < n → 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ) →
      ∀ ψ : ℕ → ℝ, ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        passiveAR Finset.univ ω (fun i => rc + Δ * sv i) a κ k * ψ (j-k)) →
      let E := 8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-L : ℕ) : ℝ)*β)) +
        κ*Wbar*rbar^L/(1-rbar)/m^2)
      2^(2*K) * E * (Δ^(2*K-1))⁻¹ ≤ c₁ →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ PronyRecovers K rc Δ (passiveKernelSeq n L hL a κ y) sv ω
          (LP * (2^(2*K) * E * (Δ^(2*K-1))⁻¹))} ≤ 2*β
```

**Exact formula proved (for the manuscript).** There are `ε_0 > 0` and `L_P > 0` depending only on
the class (`ε_0 = L_P c_1`). For `ε ∈ (0, ε_0]` put `τ = ε Δ^(2K-1)/(L_P 2^(2K))`, `ℓ = log(1/r̄)`,
`A' = 8W̄/((1-r̄)m²)`. If

  `L ≥ max{ 2K, (2/ℓ)·log( 4A'/(ℓτ) ) }`  and  `T ≥ max{ 128 L²/(m⁴β), 2048 L/(κ² m⁴ β τ²) }`,

then every offset and weight is recovered within `ε` with probability at least `1 - 2β`
(`passive_prony_record_length`). Since `τ^(-2) = L_P² 4^(2K) ε^(-2) Δ^(-(4K-2))`, the second bound is
`T ≥ 2048 L_P² 16^K L ε^(-2) β^(-1) κ^(-2) m^(-4) Δ^(-(4K-2))`, with `L = O(log(1/(εΔ)))`: the
paper's order `ε^(-2) β^(-1) (Δη)^(-(4K-2)) log(1/(εΔη))` (without `β` inside the logarithm), up to
the first term `128L²/(m⁴β)`, which is of lower order.

```lean
theorem passive_prony_record_length {K : ℕ} (C : PronyClass K) :
    ∃ ε₀ > 0, ∃ LP > 0, ∀ (rc Δ : ℝ), |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
    ∀ sv ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
    ∀ (a κ m rbar Wbar σ β ε : ℝ) (n L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 < rbar → rbar < 1 → 0 < σ → 0 < β → 0 < ε → ε ≤ ε₀ →
      (∀ i, rc + Δ * sv i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
      a + κ * ∑ i, ω i / (1 - (rc + Δ * sv i)) ≤ 1 - m →
      2 * K ≤ L → L < n →
      let τ := ε * Δ^(2*K-1) / (LP * 2^(2*K))
      2 * Real.log ((2*(8*Wbar/((1-rbar)*m^2))/Real.log (1/rbar) + 0)/(τ/2)) /
        Real.log (1/rbar) ≤ L →
      128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ) →
      2048*(L:ℝ)/(κ^2*m^4*β*τ^2) ≤ ((n-L : ℕ) : ℝ) →
      ∀ ψ : ℕ → ℝ, ψ 0 = 1 →
      (∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1),
        passiveAR Finset.univ ω (fun i => rc + Δ * sv i) a κ k * ψ (j-k)) →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
        {y | ¬ PronyRecovers K rc Δ (passiveKernelSeq n L hL a κ y) sv ω ε} ≤ 2*β
```

### Differences from the current manuscript wording

1. Probability `1 - 2β` instead of `1 - 3β`; any `β > 0`.
2. Explicit depth and record-length formulas replace "of order"; the depths do not involve `β`.
3. (ii) recovers memory offsets `s_i` and weights `ω_i` (both, on the rescaled scale of the class);
   the memory itself is `r_c + Δ s_i`, so its error is `Δ` times the offset error. The paper states
   weights only.
4. (ii) The spacing condition `Δη ≤ Δη_0` of the paper appears as `0 < Δ ≤ 1 - |r_c|` plus
   memories in `[0, r̄]`; `r̄` and `W̄` are explicit parameters (on the class one may take
   `r̄ = r_c + Δ`, `W̄ = K ω_max`). `ε_0 = L_P c_1` and `L_P` are the existential constants of
   `kernel_prony_deterministic`; they depend only on the class (not on `Δ`, `r_c`, `T`, `β`).
5. The memories must be nonnegative (`r_c + Δ s_i ∈ [0, r̄]`), as in the positive model of 6.2.

Status: **Theorem 6.2 FULLY closed** (with the Lean constants adopted by the manuscript):
main bound `passive_record_rate`, (i) `passive_budget_record_length`, (ii)
`passive_prony_recovery` / `passive_prony_record_length`.
