# PublicationRevision48: correspondence note (Theorem 7.1(ii) decision step; Theorem 7.5(iii) general K from passive records)

Files (all new; no existing file was edited):

| File | Content |
| --- | --- |
| `PublicationRevision48a.lean` | Theorem 7.1(ii), "and hence to decide": plug-in decision rule, deterministic decision step, probabilistic decision theorem (confidence factor `1/β`) |
| `PublicationRevision48b.lean` | Theorem 7.5(iii), general group counts, one stationary passive record per regime (finite-sample form and uniform rate) |
| `PublicationRevision48c.lean` | Exponential tail of centred Gaussian quadratic forms: chi-square MGF, Chernoff bound, tail `2e^{-ℓ}` |
| `PublicationRevision48d.lean` | Theorem 6.2 (`passive_record_rate`) redone with exponential failure probabilities |
| `PublicationRevision48e.lean` | Theorem 7.1(ii) upper bound and decision with confidence factor `(1 + log(2(L²+L)/β))²` instead of `1/β` |
| `PublicationRevision48f.lean` | Theorem 7.1(ii) on the hard pair of Proposition 7.2(ii): uniform decision margin, so the plug-in rule decides at the matching length |
| `PublicationRevision48{a,b,c,d,e,f}Axioms.lean` | `#print axioms` for every theorem of the corresponding file |

Every file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`), oleans are in
`/home/claude/leanbuild/olean/`, and all 41 theorems print only `[propext, Classical.choice, Quot.sound]`. The new
files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque` or `set_option`.
All new declarations are in namespace `Paper1Revision48`.

Paper source: `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.tex`, Theorem 7.1 `\label{n:separation}`,
Theorem 7.5 `\label{n:pilot}`, Theorem 6.2 `\label{n:passiveupper}`, Proposition 7.2 `\label{n:target}`; proofs in
Appendix `\label{app:proofs}` of the main file.

Reused, not re-proved: `thm_7_1_ii_upper_log`, `log_depth_exists`, `pronyRecovers_mono`, `div_sqrt_le` (41k);
`passive_prony_recovery`, `passiveTapSeq`, `recordLaw`, `marginal_fst_le`, `marginal_snd_le` (41f);
`PronyClass`, `PronyRecovers`, `kernel_prony_deterministic`, `pilot_composition_succeeds`, `atomTaps` (41d);
`econBudget` (41b); `budgetEffect` (41a); `lemma_everyK` (41c); `Paper1Revision40.passive_record_rate` and its
helpers (40); `causal_error_section_margins`, `yule_walker_tail_of_summable`, `ols_error_of_events`, the window and
residual matrices and their Frobenius bounds (40b, 40c); `Paper1Revision25.gaussian_quadratic_diagonal_law`,
`Paper1Revision40a.whitened_energy_le`; `CurrentMM.p1_targetK_separation`, `p1TargetKMargin`, `p1_sup_close`.

---

## Task 1: Theorem 7.1(ii), the decision step

### Paper statement (quoted, main text)

> (ii) *Targeted restrictions need composition.* For halting the largest group, and for halting every group whose
> memory lies below a cutoff, there are pairs of $K$-group economies with memory rates in an interval of length
> $3\Delta\eta$ on which, over a nonempty interval of ceilings, the restriction meets $\bar s$ in one economy and
> breaches it in the other. Deciding which, with both error probabilities at most $1/4$, requires
> $T \ge c\,(\Delta\eta)^{-(4K-2)}$; on the compact classes of Theorem 6.1(iii), a record of that length up to a
> logarithm suffices to recover the composition to any fixed accuracy, and hence to decide.

Proof in the paper: "The matching upper bound is Theorem 6.2(ii)." The decision step itself is not written out.

### The decision rule formalized

The plug-in rule: run Prony's method on the fitted kernel taps of the passive record, compute the post-restriction
budget of the recovered composition, and say "the restriction meets `s̄`" iff that number is at most `s̄`.

* `pronyEstimate K rc Δ khat`: an ordered representation (increasing nodes, nonzero weights) whose moments equal the
  centred, rescaled moments of the taps, if one exists (chosen by `Classical.choice`), else `0`. On the event
  `PronyRecovers` it exists and is unique, so it is Prony's solution (`pronyEstimate_close`). It is not a
  definition that trivializes the claim: the recovery event is the one proved in 41k from the record.
* `groupLoad rc Δ x i = x.2 i / (1 − (rc + Δ x.1 i))`, the group's budget contribution `ω_i/(1 − r_i)`.
* `haltLargestBudget hne a κ rc Δ x = a + κ Σ_i groupLoad − κ max_i groupLoad`; by `haltLargestBudget_eq_econ` this
  is the paper's `R = S − κ max_i q_i` (`econBudget` of 41b).
* `horizonBudget a κ rc Δ rcut x = a + κ Σ_{i : rcut ≤ r_i} groupLoad`; by `horizonBudget_eq_budgetEffect` this is
  the budget minus the restriction's budget effect (`budgetEffect` of 41a, removed groups `r_i < rcut`).
* `loadLip r̄ W̄ = 2/(1 − r̄) + 2W̄/(1 − r̄)²`, the Lipschitz constant of `ω/(1 − r)` (`groupLoad_close`).

### The margin, stated honestly (deterministic step, verbatim)

```lean
theorem halt_decision_of_recovery {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) {a κ rc Δ rbar Wbar e sbar : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e)
    (hm : κ * ((K : ℝ) + 1) * loadLip rbar Wbar * e < |haltLargestBudget hne a κ rc Δ (s, ω) - sbar|) :
    (haltLargestBudget hne a κ rc Δ x ≤ sbar ↔ haltLargestBudget hne a κ rc Δ (s, ω) ≤ sbar)
```

```lean
theorem horizon_decision_of_recovery {K : ℕ} {a κ rc Δ rcut rbar Wbar e sbar : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e)
    (hsep : ∀ i, Δ * e < |rc + Δ * s i - rcut|)
    (hm : κ * (K : ℝ) * loadLip rbar Wbar * e < |horizonBudget a κ rc Δ rcut (s, ω) - sbar|) :
    (horizonBudget a κ rc Δ rcut x ≤ sbar ↔ horizonBudget a κ rc Δ rcut (s, ω) ≤ sbar)
```

So the decision margin is:

* **largest-group halt**: the true post-halt budget must be farther than `κ (K + 1) Λ e` from the ceiling
  (`K Λ e` for the sum, `Λ e` for the maximum, which is 1-Lipschitz; the estimated largest group need not be the
  true one, only the value matters);
* **horizon rule**: the true post-restriction budget must be farther than `κ K Λ e` from the ceiling **and** every
  true memory must be farther than `Δ e` from the cutoff (rescaled distance `e`), so that every recovered memory is on
  the same side of the cutoff as the true one. Without the second condition the rule is not stable (a memory at the
  cutoff can be misclassified by an arbitrarily small error).

`e ≤ (1 − r̄)/2` keeps the recovered denominators `1 − r̂_i ≥ (1 − r̄)/2`.

### The probabilistic theorem (verbatim)

```lean
theorem thm_7_1_ii_decide {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β μd ν : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β)
    (hμd : 0 < μd) (hν : 0 < ν) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ n : ℕ, (L : ℝ) + B * L / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (∀ (hne : (univ : Finset (Fin K)).Nonempty) (sbar : ℝ),
        μd ≤ |haltLargestBudget hne a κ rc Δ (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (haltLargestBudget hne a κ rc Δ
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          haltLargestBudget hne a κ rc Δ (sn, ω) ≤ sbar)} ≤ 2 * β) ∧
      (∀ rcut sbar : ℝ, (∀ i, ν * Δ ≤ |rc + Δ * sn i - rcut|) →
        μd ≤ |horizonBudget a κ rc Δ rcut (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (horizonBudget a κ rc Δ rcut
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          horizonBudget a κ rc Δ rcut (sn, ω) ≤ sbar)} ≤ 2 * β)
```

Reading: fix a decision margin `μ_d > 0` and a node margin `ν > 0`. The recovery accuracy is set internally to
`ε = min((1 − r̄)/2, ν/2, μ_d/(2κ(K + 1)Λ))` (`decisionAccuracy`, `decisionAccuracy_spec`), and 41k's
`thm_7_1_ii_upper_log` at that accuracy gives the record length. The probability is `≥ 1 − 2β`, as asked.

### The confidence factor: improved from `1/β` to `(1 + log(2(L² + L)/β))²` (files 48c–48e)

The paper itself says, after Theorem 6.2: "The factor $\beta^{-1}$ in the record length comes from Chebyshev's
inequality [...]; Gaussian concentration for quadratic forms (Hanson–Wright) would replace it by a power of
$\log(1/\beta)$." This is now proved.

48c, the concentration inequality (verbatim):

```lean
theorem gaussian_quadratic_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hS : S.PosSemidef) (hA : A.IsHermitian) (K F ℓ : ℝ) (hK : ‖S‖ ≤ K)
    (hF : 0 < F) (hKF : K ^ 2 * Paper1Revision40a.frobSq A ≤ F ^ 2) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
      {y | F * (1 + 4 * ℓ) ≤ |y ⬝ᵥ A *ᵥ y - (S * A).trace|} ≤ 2 * Real.exp (-ℓ)
```

Proof chain, all in Lean: chi-square MGF `E exp(c(Z² − 1)) = e^{-c}/√(1 − 2c)` for `c < 1/2` (`chi_integral`, from
`integral_gaussian`); `e^{-c}/√(1 − 2c) ≤ e^{4c²}` for `|c| ≤ 1/4` (`chiFactor_le`, from
`Real.abs_log_sub_add_sum_range_le`); Chernoff for `Σ λ_i(Z_i² − 1)` under the product Gaussian
(`weighted_chi_upper_tail`, via `integral_fintype_prod_eq_prod` and `measure_ge_le_exp_mul_mgf`); transfer to
`yᵀAy` by the existing diagonal law, at `t = 1/(4F)`. This is a sub-exponential tail at the Frobenius scale, weaker
than Hanson–Wright (which separates Frobenius and operator scales) but enough for a polylogarithmic factor.

48d, Theorem 6.2 with exponential failure (verbatim):

```lean
theorem passive_record_rate_exp {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ ℓ : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hℓ : 0 ≤ ℓ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 8 * L * (1 + 4 * ℓ) ≤ m ^ 2 * Real.sqrt ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), Paper1Revision40.passiveAR s w r a κ k * ψ (j-k)) :
    let T : ℝ := ((n-L : ℕ) : ℝ)
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a + κ * ∑ i ∈ s, w i / (1 - r i)
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => Paper1Revision40.kernelTap s w r j.val)
    let khat := fun y : EuclideanSpace ℝ (Fin n) => κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y
    let Shat := fun y : EuclideanSpace ℝ (Fin n) => a + ∑ j, Paper1Revision40.passiveThetaFit n L hL a y j
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ (‖khat y - k‖ ≤ 8*Real.sqrt L/κ*(2*(1 + 4*ℓ)/(m^2*Real.sqrt T) + ρL/m^2) ∧
        |Shat y - S| ≤ κ*Real.sqrt L*‖khat y - k‖ + ρL)} ≤ 2 * ((L : ℝ) ^ 2 + L) * Real.exp (-ℓ)
```

Compared with Revision 40: `2√2/√(Tβ)` becomes `2(1 + 4ℓ)/√T`, the Gram condition `T ≥ 128L²/(m⁴β)` becomes
`8L(1 + 4ℓ) ≤ m²√T`, and the failure probability `2β` becomes `2(L² + L)e^{-ℓ}` (union bound over `L²` Gram entries
and `L` score entries). With `ℓ = confLog L β = log(2(L² + L)/β)` the failure probability is exactly `β`
(`confLog_spec`).

48e, Theorem 7.1(ii) upper bound with log-confidence (verbatim):

```lean
theorem thm_7_1_ii_upper_logconf {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω ε} ≤ β
```

`thm_7_1_ii_decide_logconf` (48e) is `thm_7_1_ii_decide` with the same change: `A, B` free of `β`, the record
length `L + B L (1 + confLog L β)² Δ^{-(4K−2)}`, failure probability `β` for each decision.

Honest accounting of the improvement:

1. `A` and `B` do not depend on `β`; the `β`-dependence of the record length is
   `(1 + log(2(L² + L)) + log(1/β))²` (`confLog_eq`), a square of `log(1/β)`, as the paper's remark anticipates.
2. The price is a factor `(1 + log(2(L² + L)))²` with `L ≍ log(1/Δ)`, i.e. an extra `(log log(1/Δ))²` in the
   spacing dependence: the length is `Δ^{-(4K−2)} log(1/Δ) (log log(1/Δ) + log(1/β))²` instead of
   `Δ^{-(4K−2)} log(1/Δ) β^{-1}`. Both are "that length up to a logarithm"; the second is better in `β`, the first in
   `Δ` at fixed `β`. Both versions are kept.
3. Only Theorem 7.1(ii) (recovery and decision) was carried to the log version. Theorem 6.2(i) / 7.1(i) (budget),
   7.5(ii) and 7.5(iii) with passive records still use the Chebyshev factor; `passive_record_rate_exp` is the
   ingredient for those, but the rate arithmetic was not redone.

### On the paper's own hard pair: the margin is uniform in `Δ` (file 48f)

`thm_7_1_ii_decide(_logconf)` assumes a fixed decision margin. File 48f shows this is satisfiable on the pair of
Proposition 7.2(ii) used for the lower bound, uniformly in `Δ` (verbatim):

```lean
theorem thm_7_1_ii_hard_pair_decides (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      ∀ (a κ m rbar W rc : ℝ), 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < W → |rc| < 1 →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ 1 - |rc| →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ (hne : (univ : Finset (Fin K)).Nonempty),
        haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i) <
          haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) ∧
        ∀ β : ℝ, 0 < β → β ≤ 1 →
        ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
        ∀ (σ : ℝ), 0 < σ → 0 ≤ a →
        ∀ (ψ₁ ψ₂ : ℕ → ℝ),
          (∀ i, rc + Δ * s₁ i ∈ Icc 0 rbar) → (∀ i, rc + Δ * s₂ i ∈ Icc 0 rbar) →
          a + κ * ∑ i, W * ω₁ i / (1 - (rc + Δ * s₁ i)) ≤ 1 - m →
          a + κ * ∑ i, W * ω₂ i / (1 - (rc + Δ * s₂ i)) ≤ 1 - m →
          ψ₁ 0 = 1 → (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ω₁ i) (fun i => rc + Δ * s₁ i) a κ k * ψ₁ (j - k)) →
          ψ₂ 0 = 1 → (∀ j, ψ₂ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ω₂ i) (fun i => rc + Δ * s₂ i) a κ k * ψ₂ (j - k)) →
          (recordLaw n ψ₁ σ).real {y | haltLargestBudget hne a κ rc Δ
              (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
            (haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) +
              haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i)) / 2} ≤ β ∧
          (recordLaw n ψ₂ σ).real {y | ¬ haltLargestBudget hne a κ rc Δ
              (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤
            (haltLargestBudget hne a κ rc Δ (s₁, fun i => W * ω₁ i) +
              haltLargestBudget hne a κ rc Δ (s₂, fun i => W * ω₂ i)) / 2} ≤ β
```

Ingredients: `pair_in_class` puts both rules (merged weights `W ω`) in one `PronyClass` (finite node set, `γ` the
least gap, weights in `[W min ω, W]`); `targetK_margin_eventually_half` and `p1_targetK_separation` give
`R¹ − R² > κW(max ω² − max ω¹)/(2(1 − r_c))` for all small `Δ`; at the midpoint ceiling both economies are at
distance `≥ κW(max ω² − max ω¹)/(4(1 − r_c))`, a constant free of `Δ`. With `β = 1/4` both error probabilities are
at most `1/4`, at record length `Δ^{-(4K−2)}` times a polylogarithm, matching the lower bound of
`prop_7_2_ii_halt_everyK_stationary` (41e) up to that factor.

### Differences from the paper (Task 1)

1. The paper's "hence to decide" is now an explicit rule with an explicit margin. The decision is guaranteed only
   for economies at distance `≥ μ_d` from the ceiling (and, for the horizon rule, memories at rescaled distance
   `≥ ν` from the cutoff). This is unavoidable: no rule decides correctly for economies arbitrarily close to the
   ceiling with a fixed record length. On the hard pair of 7.2(ii) the margin is a fixed constant (48f).
2. Confidence: 48a keeps the Chebyshev factor `1/β` (via 41k); 48e replaces it by `(1 + log(2(L²+L)/β))²` at the
   cost of an extra `(log log(1/Δ))²`. The paper's claim fixes the error level (`1/4`), so neither changes the order
   in `Δ` claimed.
3. The supervisor is assumed to know the class centring `r_c` and spacing `Δ` (as in 41d/41f/41k): the Prony moments
   are centred and rescaled with them. This is the modelling of Theorem 6.1(iii)'s compact classes in the existing
   chain, not something introduced here.
4. `K ≥ 1`, `Δ ≤ 1`, the economy hypotheses of Theorem 6.2 (positive weights, memories in `[0, r̄]`, budget
   `≤ 1 − m`, `a ≥ 0`). For the horizon hard pair (Proposition 7.2(iii)) the analogue of 48f was **not**
   formalized; the node margin there is the fixed rescaled distance of the Gauss and Gauss–Radau nodes from the
   cutoff, which is positive for the explicit construction but was not extracted in Lean.
5. The lower bound (41e) is stated for `stationaryRecordLaw a κ q rate σ n`, the upper bound for `recordLaw n ψ σ`.
   Both are proved to be the law of the actual stationary process for their filters
   (`cohort_stationary_record_law`, `Paper1Revision40.actual_error_record_law`), but Lean does not contain a lemma
   identifying the two filters for the same economy, so "matching" is stated as two theorems, not one.

---

## Task 2: Theorem 7.5(iii), general group counts, one passive record per regime

### Paper statement (quoted)

Preamble: "The supervisor records $N_0$ experiments before the restriction and $N_1$ during a pilot, each recording
kernel taps with independent $N(0, \sigma^2)$ noise (or, by Theorem~\ref{n:passiveupper}, one passive record in each
regime)."

> (iii) *Composition across the cut.* From tap records, on the compact classes of Theorem 6.1(iii), $M_{\bar R}$ is
> recovered from the pilot taps and $M_R$ from the difference, each at the rate of Theorem 6.1(iii) for its own
> number of groups: the exponent $4K - 2$ falls to $\max\{4K_R - 2, 4K_{\bar R} - 2\}$, where $K_R$ and
> $K_{\bar R}$ count the removed and retained groups.

Proof in the paper: "Apply Theorem 6.1(iii) separately to $M_{\bar R}$ and $M_R$, whose taps are estimated with
errors $O_P(\sigma N_1^{-1/2})$ and $O_P(\sigma (N_0^{-1/2} + N_1^{-1/2}))$."

Note: the printed (iii) says "From tap records"; the passive-record version proved here is the preamble's
alternative applied to (iii). It is an extension of the printed clause, not a restatement.

### Model

Baseline population on `Fin K_R ⊕ Fin K_{R̄}`: `cutWeights ωR ωB = Sum.elim ωR ωB`,
`cutMemories … = Sum.elim (r_c^R + Δ_R s^R) (r_c^B + Δ_B s^B)`; the restriction removes the left groups
(`removedSide i := i.isLeft = true`). The pilot record is the stationary record of the restricted population
`univ.filter (¬ removedSide)` with the same `(a, κ)` (impact and persistence unchanged, as in (i)–(iii)).
`kernelTap_cut_full` / `kernelTap_cut_pilot`: the baseline taps are `atomTaps R + atomTaps R̄`, the pilot taps
`atomTaps R̄`.

### Finite-sample form (verbatim)

```lean
theorem pilot_passive_composition {KR KB : ℕ} (CR : PronyClass KR) (CB : PronyClass KB) :
    ∃ cR > 0, ∃ LR > 0, ∃ cB > 0, ∃ LB > 0,
    ∀ rcR ΔR rcB ΔB : ℝ, |rcR| < 1 → 0 < ΔR → ΔR ≤ 1 - |rcR| → |rcB| < 1 → 0 < ΔB → ΔB ≤ 1 - |rcB| →
    ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
    ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
    ∀ (a κ m rbar Wbar σ₀ σ₁ β : ℝ) (n₀ n₁ L : ℕ) (hL : 0 < L),
      0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ₀ → 0 < σ₁ → 0 < β →
      (∀ i, rcR + ΔR * sR i ∈ Icc 0 rbar) → (∀ i, rcB + ΔB * sB i ∈ Icc 0 rbar) →
      ∑ i, ωR i + ∑ i, ωB i ≤ Wbar →
      a + κ * (∑ i, ωR i / (1 - (rcR + ΔR * sR i)) + ∑ i, ωB i / (1 - (rcB + ΔB * sB i))) ≤ 1 - m →
      2 * KR ≤ L → 2 * KB ≤ L → L < n₀ → L < n₁ →
      128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₀ - L : ℕ) : ℝ) →
      128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n₁ - L : ℕ) : ℝ) →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ (cutWeights ωR ωB) (cutMemories rcR ΔR sR rcB ΔB sB) a κ k *
            ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
            (cutMemories rcR ΔR sR rcB ΔB sB) a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
      2 ^ (2 * KR) * (2 * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
          (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ))) * (ΔR ^ (2 * KR - 1))⁻¹ ≤ cR →
      2 ^ (2 * KB) * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
          (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ)) * (ΔB ^ (2 * KB - 1))⁻¹ ≤ cB →
      P.real {y | ¬ (PronyRecovers KR rcR ΔR
          (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR
          (LR * (2 ^ (2 * KR) * (2 * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
            (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ))) * (ΔR ^ (2 * KR - 1))⁻¹)) ∧
        PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ y.2) sB ωB
          (LB * (2 ^ (2 * KB) * max (tapRadius κ m rbar Wbar β L ((n₀ - L : ℕ) : ℝ))
            (tapRadius κ m rbar Wbar β L ((n₁ - L : ℕ) : ℝ)) * (ΔB ^ (2 * KB - 1))⁻¹)))} ≤ 4 * β
```

`tapRadius κ m r̄ W̄ β L T = (8√L/κ)(2√2/(m²√(Tβ)) + κW̄r̄^L/((1 − r̄)m²))`, the tap radius of Theorem 6.2.
Proof: `passive_tap_failure` (per record, from `Paper1Revision40.passive_record_rate`, probability `2β`) for the
baseline and the pilot population; marginals by `marginal_fst_le`/`marginal_snd_le`; union bound; on the
intersection, 41d's deterministic `pilot_composition_succeeds` with `u = max(R₀, R₁)`.

### Uniform rate (verbatim)

```lean
theorem thm_7_5_iii_general_passive {KR KB : ℕ} (hKR : 1 ≤ KR) (hKB : 1 ≤ KB)
    (CR : PronyClass KR) (CB : PronyClass KB) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ ΔR ΔB : ℝ, 0 < ΔR → ΔR ≤ 1 → 0 < ΔB → ΔB ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * KR ≤ L ∧ 2 * KB ≤ L ∧
        (L : ℝ) ≤ A * (1 + Real.log (1 / ΔR) + Real.log (1 / ΔB)) ∧
      ∀ n₀ n₁ : ℕ,
        (L : ℝ) + B * L * max (1 / ΔR ^ (4 * KR - 2)) (1 / ΔB ^ (4 * KB - 2)) ≤ n₀ →
        (L : ℝ) + B * L * max (1 / ΔR ^ (4 * KR - 2)) (1 / ΔB ^ (4 * KB - 2)) ≤ n₁ →
      ∀ rcR rcB : ℝ, |rcR| < 1 → ΔR ≤ 1 - |rcR| → |rcB| < 1 → ΔB ≤ 1 - |rcB| →
      ∀ sR ∈ CR.S, ∀ ωR : Fin KR → ℝ, (∀ i, ωR i ∈ Set.Icc CR.ωmin CR.ωmax) →
      ∀ sB ∈ CB.S, ∀ ωB : Fin KB → ℝ, (∀ i, ωB i ∈ Set.Icc CB.ωmin CB.ωmax) →
      ∀ (a σ₀ σ₁ : ℝ), 0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i, rcR + ΔR * sR i ∈ Icc 0 rbar) → (∀ i, rcB + ΔB * sB i ∈ Icc 0 rbar) →
        ∑ i, ωR i + ∑ i, ωB i ≤ Wbar →
        a + κ * (∑ i, ωR i / (1 - (rcR + ΔR * sR i)) + ∑ i, ωB i / (1 - (rcB + ΔB * sB i))) ≤ 1 - m →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ (cutWeights ωR ωB) (cutMemories rcR ΔR sR rcB ΔB sB) a κ k *
            ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (univ.filter fun i => ¬ removedSide i) (cutWeights ωR ωB)
            (cutMemories rcR ΔR sR rcB ΔB sB) a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
        P.real {y | ¬ (PronyRecovers KR rcR ΔR
            (fun j => passiveTapSeq n₀ L hL a κ y.1 j - passiveTapSeq n₁ L hL a κ y.2 j) sR ωR ε ∧
          PronyRecovers KB rcB ΔB (passiveTapSeq n₁ L hL a κ y.2) sB ωB ε)} ≤ 4 * β
```

`thm_7_5_iii_passive_common_spacing` is the same with `Δ_R = Δ_B = Δ`, record length
`L + B L / Δ^{max(4K_R − 2, 4K_{R̄} − 2)}` and `L ≤ A(1 + 2 log(1/Δ))`, the paper's exponent verbatim
(`max_one_div_pow`).

"Uniformly as in the paper": `A, B` depend only on the two classes and `(κ, m, r̄, W̄, β, ε)`; not on the spacings,
centrings, weights and nodes in the classes, the news variances `σ₀, σ₁`, or the joint law of the two records.

### Differences from the paper (Task 2)

1. **Probability `1 − 4β`** (two records, each `2β` from Theorem 6.2); rescale `β` for `1 − β`.
2. **Confidence factor `1/β`** inside `B` (Chebyshev, inherited from Revision 40). The rate in the spacings is the
   paper's: `max(Δ_R^{-(4K_R−2)}, Δ_B^{-(4K_{R̄}−2)})` times the logarithmic depth. The log-confidence ingredient
   (`passive_record_rate_exp`, 48d) exists but the 7.5(iii) arithmetic was not redone with it.
3. Rate of Theorem 6.2(ii) (passive), not of Theorem 6.1(iii) (reset); this is what "by Theorem 6.2, one passive
   record in each regime" means.
4. The pilot regime is the stationary record of the retained population with the same `(a, κ)`; the pilot is
   assumed long enough to be in that stationary state (the record law is the exact stationary law).
5. The removed and retained sides are atom measures in their own classes, with their own centrings and spacings
   (more general than the paper's single spacing); `K_R, K_{R̄} ≥ 1`. Each side's centring and spacing is assumed
   known to the supervisor (as in 41d).
6. Any joint law of the two records with the stationary marginals (stronger than the paper, which does not discuss
   dependence across regimes).

### Satisfiability

* `PronyClass` is inhabited by explicit construction in `pair_in_class` (48f), e.g. for the rules of
  `lemma_everyK`; a singleton class `{s₀}` with any strictly increasing `s₀ ∈ [−1, 1]^K` also works.
* The economy hypotheses are Theorem 6.2's: e.g. `a = 0`, memories in `[0, r̄]`, total weight small enough that
  `κ Σ ω_i/(1 − r_i) ≤ 1 − m`. The filter recursions for `ψ` are always solvable (`Paper1Revision40.causalInverse`,
  `causal_inverse_spec`), and `recordLaw` is the law of the actual stationary process
  (`Paper1Revision40.actual_error_record_law`).
* Joint laws with the required marginals exist (the product measure `recordLaw n₀ ψ₀ σ₀ ⊗ recordLaw n₁ ψ₁ σ₁`); this
  instance is argued, not constructed in Lean.
* The decision margins `μ_d, ν` are satisfiable uniformly in `Δ` on the hard pair of 7.2(ii) (48f, proved).

---

## Status

| Target | Status |
| --- | --- |
| 7.1(ii) decision step (largest-group halt and horizon rule), probability `≥ 1 − 2β` | **Closed** (48a), with the explicit margin above |
| 7.1(ii) confidence factor `1/β → log(1/β)` | **Closed** as `(1 + log(2(L²+L)/β))²` with `A, B` free of `β` (48c–48e); costs `(log log(1/Δ))²` |
| 7.1(ii) decision on the paper's hard pair (7.2(ii)), uniform margin | **Closed** (48f) |
| 7.1(ii) decision on the horizon hard pair (7.2(iii)), uniform node margin | **Not formalized** (general theorem applies once the node margin is supplied) |
| 7.5(iii) general `K_R, K_{R̄}` from one passive record per regime, uniform, explicit probability `4β` | **Closed** (48b), confidence factor `1/β` |
| 7.5(iii) passive with log-confidence | **Not done** (ingredient available in 48d) |

## check.sh commands run (final exit status)

All with `/home/claude/leanbuild/check.sh`, from `research_extension/paper1_publication_revision`. Each source file
was compiled first without `-o` while fixing errors (non-zero exits during development: 48a once, 48b once, 48c
twice, 48d once, 48e once, 48f once; all were fixed). After a container restart all six oleans were rebuilt in
dependency order. Final runs:

```
check.sh PublicationRevision48a.lean -o /home/claude/leanbuild/olean/PublicationRevision48a.olean   # exit 0
check.sh PublicationRevision48b.lean -o /home/claude/leanbuild/olean/PublicationRevision48b.olean   # exit 0
check.sh PublicationRevision48c.lean -o /home/claude/leanbuild/olean/PublicationRevision48c.olean   # exit 0
check.sh PublicationRevision48d.lean -o /home/claude/leanbuild/olean/PublicationRevision48d.olean   # exit 0
check.sh PublicationRevision48e.lean -o /home/claude/leanbuild/olean/PublicationRevision48e.olean   # exit 0
check.sh PublicationRevision48f.lean -o /home/claude/leanbuild/olean/PublicationRevision48f.olean   # exit 0
check.sh PublicationRevision48aAxioms.lean   # exit 0, 13 theorems, [propext, Classical.choice, Quot.sound]
check.sh PublicationRevision48bAxioms.lean   # exit 0,  8 theorems, same
check.sh PublicationRevision48cAxioms.lean   # exit 0,  7 theorems, same
check.sh PublicationRevision48dAxioms.lean   # exit 0,  3 theorems, same
check.sh PublicationRevision48eAxioms.lean   # exit 0,  6 theorems, same
check.sh PublicationRevision48fAxioms.lean   # exit 0,  4 theorems, same
```

Scratch files (signature checks only): `/home/claude/leanbuild/scratch_W48/T0.lean`–`T3.lean`.
