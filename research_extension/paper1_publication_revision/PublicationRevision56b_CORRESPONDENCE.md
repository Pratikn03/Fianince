# PublicationRevision56b — correspondence note

Target: online supplement `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.tex`,
Theorem S8.3, label `thm:rents` ("Rents from a misjudged aggregate response"), and the market defined in the
paragraph "A misjudged dealer and a targeted halt" directly above it.

Lean file: `research_extension/paper1_publication_revision/PublicationRevision56b.lean`
(namespace `Paper1Revision56b`), axioms file `PublicationRevision56bAxioms.lean`.

## Paper statement (quoted)

Market:

> Dates are $t=0,\ldots,T-1$ and the price change is $s_t=p_t-p_{t-1}$, with $p_{-1}=0$.
> The dealer moves the price by $s_t=\lambda(y_t-\hat f_t)$, with $\lambda>0$, where
> $\hat f_t=\sum_{m<t}\hat k_ms_{t-1-m}$ is the feedback flow it predicts from its kernel $\hat k$.
> The insider, with value $v$ of mean zero and variance $\Sigma_0$ independent of the noise, commits to a
> schedule $x=bv$, $b\in\R^T$. Schedules may change sign, so pump-and-dump patterns are allowed.
> The kernel error is $\Delta k=k-\hat k$, with $\varepsilon=\sum_{m\le T-2}|\Delta k_m|$.
> Let $C$ be the lower-triangular matrix of ones and $L$ the strictly lower Toeplitz matrix with
> $L_{t,t-1-m}=\Delta k_m$.

Theorem:

> (i) The insider's expected profit is $J(b)=\Sigma_0\bigl(\mathbf 1^\top b-b^\top A b\bigr)$, with
> $A=\lambda C(I-\lambda L)^{-1}$. If $Q=\tfrac12(A+A^\top)\succ0$, the optimal schedule is
> $b^*=\tfrac12Q^{-1}\mathbf1$ and the value is $V(\Delta k)=\tfrac{\Sigma_0}4\mathbf1^\top Q^{-1}\mathbf1$.
>
> (ii) If $\lambda T\varepsilon\le\tfrac14(1-\lambda\varepsilon)$, then $Q\succ0$ and
> $|V(\Delta k)-V(0)|\le\frac{2\Sigma_0T^2\varepsilon}{1-\lambda\varepsilon}$.
>
> (iii) To first order, $V(\Delta k)=V(0)-\Sigma_0\sum_m\omega_m\Delta k_m+O(\varepsilon^2)$, with
> $\omega_m=\frac{(T-m)(T-m-1)}{2(T+1)^2}>0$ and $V(0)=\frac{\Sigma_0T}{2\lambda(T+1)}$. The rent is therefore
> of exact order $\varepsilon$. The insider gains when the dealer overstates the feedback ($\Delta k<0$) and
> loses when it understates it.
>
> (iv) If the dealer estimates the aggregate kernel from $n$ observations with error
> $\varepsilon_n=O_p(n^{-1/2})$, the rent is $O_p(n^{-1/2})$. Separating the groups behind the same kernel
> still needs order $(\Delta\eta)^{-(4K-2)}$ experiments (Theorem `thm:kcohort`).

The paper's proof of (i) uses: total flow $y=x+z+f$ with $f_t=\sum_{m<t}k_ms_{t-1-m}$, $p=Cs$, realized profit
$\sum_t(v-p_t)x_t$, "$E[v]=0$ and $v$ independent of $z$".

## Lean definitions (verbatim)

```lean
def onesVec (T : ℕ) : Fin T → ℝ := fun _ => 1

def onesLower (T : ℕ) : Matrix (Fin T) (Fin T) ℝ := fun t u => if u ≤ t then 1 else 0

def errToeplitz (T : ℕ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun t u => if u < t then dk ((t : ℕ) - 1 - u) else 0

def kernelErr (T : ℕ) (dk : ℕ → ℝ) : ℝ := ∑ m ∈ range (T - 1), |dk m|

def rentM (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ := 1 - lam • errToeplitz T dk

noncomputable def rentA (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (lam • onesLower T) * (rentM T lam dk)⁻¹

noncomputable def rentQ (T : ℕ) (lam : ℝ) (dk : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (1 / 2 : ℝ) • (rentA T lam dk + (rentA T lam dk)ᵀ)

noncomputable def rentValue (T : ℕ) (Sig0 lam : ℝ) (dk : ℕ → ℝ) : ℝ :=
  Sig0 / 4 * (onesVec T ⬝ᵥ ((rentQ T lam dk)⁻¹ *ᵥ onesVec T))

def kernelFlow (k : ℕ → ℝ) (s : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ u : Fin T, if u < t then k ((t : ℕ) - 1 - u) * s u else 0

def IsDealerPath (lam : ℝ) (k kh : ℕ → ℝ) (x z s : Fin T → ℝ) : Prop :=
  ∀ t, s t = lam * ((x t + z t + kernelFlow k s t) - kernelFlow kh s t)

def pricePath (s : Fin T → ℝ) (t : Fin T) : ℝ := ∑ u : Fin T, if u ≤ t then s u else 0

def insiderProfit (v : ℝ) (x s : Fin T → ℝ) : ℝ := ∑ t, (v - pricePath s t) * x t

noncomputable def rentWeight (T m : ℕ) : ℝ := ((T : ℝ) - m) * ((T : ℝ) - m - 1) / (2 * ((T : ℝ) + 1) ^ 2)

noncomputable def firstOrderTerm (T : ℕ) (dk : ℕ → ℝ) : ℝ := ∑ m ∈ range (T - 1), rentWeight T m * dk m
```

## Lean statements (verbatim)

Part (i):

```lean
theorem rents_part_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ) (k kh : ℕ → ℝ) (Sig0 : ℝ) (hSig : 0 < Sig0) (v : Ω → ℝ) (z : Ω → Fin T → ℝ)
    (s : (Fin T → ℝ) → Ω → Fin T → ℝ)
    (hv : Integrable v P) (hv2 : Integrable (fun ω => v ω ^ 2) P)
    (hmean : ∫ ω, v ω ∂P = 0) (hvar : ∫ ω, v ω ^ 2 ∂P = Sig0)
    (hz : ∀ t, Integrable (fun ω => z ω t) P) (hind : IndepFun v z P)
    (hs : ∀ b ω, IsDealerPath lam k kh (v ω • b) (z ω) (s b ω)) :
    (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
        Sig0 * (onesVec T ⬝ᵥ b - b ⬝ᵥ (rentA T lam (k - kh) *ᵥ b))) ∧
    ((rentQ T lam (k - kh)).PosDef →
      let bs := (1 / 2 : ℝ) • ((rentQ T lam (k - kh))⁻¹ *ᵥ onesVec T)
      (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P ≤
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P) ∧
      (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P → b = bs) ∧
      ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P =
        Sig0 / 4 * (onesVec T ⬝ᵥ ((rentQ T lam (k - kh))⁻¹ *ᵥ onesVec T))) := by
```

(Its two ingredients are `rents_expected_profit` and `rents_optimum`; the dealer rule in matrix form is
`isDealerPath_iff : IsDealerPath lam k kh x z s ↔ s = lam • ((rentM T lam (k - kh))⁻¹ *ᵥ (x + z))`, and
`rentM_det : (rentM T lam dk).det = 1`.)

Part (ii):

```lean
theorem rents_part_ii (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    (rentQ T lam dk).PosDef ∧
    |rentValue T Sig0 lam dk - rentValue T Sig0 lam 0| ≤
      2 * Sig0 * T ^ 2 * kernelErr T dk / (1 - lam * kernelErr T dk) := by
```

Part (iii):

```lean
theorem rents_part_iii (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    rentValue T Sig0 lam 0 = Sig0 * T / (2 * lam * (T + 1)) ∧
    (∀ m ∈ range (T - 1), 0 < rentWeight T m) ∧
    |rentValue T Sig0 lam dk -
        (rentValue T Sig0 lam 0 - Sig0 * ∑ m ∈ range (T - 1), rentWeight T m * dk m)| ≤
      Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2 := by

theorem rents_remainder_bound (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    |rentValue T Sig0 lam dk - (rentValue T Sig0 lam 0 - Sig0 * firstOrderTerm T dk)| ≤
      Sig0 * lam * kernelErr T dk ^ 2 *
        (1 / (1 - lam * kernelErr T dk) + 4 * T / (1 - lam * kernelErr T dk) ^ 2) := by

theorem rents_exact_order (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hcond : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    ((∀ m ∈ range (T - 1), dk m ≤ 0) →
      Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2 - Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2 ≤
        rentValue T Sig0 lam dk - rentValue T Sig0 lam 0) ∧
    ((∀ m ∈ range (T - 1), 0 ≤ dk m) →
      rentValue T Sig0 lam dk - rentValue T Sig0 lam 0 ≤
        -(Sig0 * kernelErr T dk / ((T : ℝ) + 1) ^ 2) +
          Sig0 * lam * (25 * T + 5) / 4 * kernelErr T dk ^ 2) := by
```

Part (iv):

```lean
theorem rents_bound_of_err_le (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (e : ℝ)
    (he : kernelErr T dk ≤ e) (hsmall : lam * (4 * T + 1) * e ≤ 1) :
    |rentValue T Sig0 lam dk - rentValue T Sig0 lam 0| ≤ 5 / 2 * Sig0 * T ^ 2 * e := by

theorem rents_part_iv_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Sig0 lam : ℝ)
    (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (dk : Ω → ℕ → ℝ) (e : ℝ) (hsmall : lam * (4 * T + 1) * e ≤ 1)
    (p : ENNReal) (hp : p ≤ P {ω | kernelErr T (dk ω) ≤ e}) :
    p ≤ P {ω | |rentValue T Sig0 lam (dk ω) - rentValue T Sig0 lam 0| ≤ 5 / 2 * Sig0 * T ^ 2 * e} :=

theorem rents_part_iv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Sig0 lam : ℝ)
    (hSig : 0 ≤ Sig0) (hlam : 0 < lam) (dk : ℕ → Ω → ℕ → ℝ)
    (hOp : ∀ η : ℝ, 0 < η → ∃ (M : ℝ) (N : ℕ), ∀ n ≥ N,
      ENNReal.ofReal (1 - η) ≤ P {ω | kernelErr T (dk n ω) ≤ M / Real.sqrt n}) :
    ∀ η : ℝ, 0 < η → ∃ (M' : ℝ) (N' : ℕ), ∀ n ≥ N',
      ENNReal.ofReal (1 - η) ≤
        P {ω | |rentValue T Sig0 lam (dk n ω) - rentValue T Sig0 lam 0| ≤ M' / Real.sqrt n} := by
```

Satisfiability of the hypotheses:

```lean
theorem rents_market_exists (lam : ℝ) (k kh : ℕ → ℝ) (Sig0 : ℝ) (hSig : 0 ≤ Sig0) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (v : Bool → ℝ) (z : Bool → Fin T → ℝ)
      (s : (Fin T → ℝ) → Bool → Fin T → ℝ),
      Integrable v P ∧ Integrable (fun ω => v ω ^ 2) P ∧ ∫ ω, v ω ∂P = 0 ∧ ∫ ω, v ω ^ 2 ∂P = Sig0 ∧
      (∀ t, Integrable (fun ω => z ω t) P) ∧ IndepFun v z P ∧
      ∀ b ω, IsDealerPath lam k kh (v ω • b) (z ω) (s b ω) := by

theorem rents_condition_zero (lam : ℝ) :
    lam * T * kernelErr T 0 ≤ (1 - lam * kernelErr T 0) / 4 := by

theorem rents_condition_iff (lam : ℝ) (dk : ℕ → ℝ) :
    lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4 ↔
      lam * (4 * T + 1) * kernelErr T dk ≤ 1 := by
```

## Differences from the paper (all of them)

1. **Indexing.** Dates are `Fin T`; kernels are `ℕ → ℝ` (only entries `m ≤ T-2` matter);
   `L_{t,u} = Δk_{t-1-u}` for `u < t`, which is the paper's `L_{t,t-1-m} = Δk_m`.
   `ε = ∑ m ∈ range (T-1), |Δk m|` is `∑_{m ≤ T-2}` (empty when `T ≤ 1`). `T` is any natural number,
   including `0` and `1`.
2. **(i) is derived from the model**, not assumed: the hypothesis `hs` says the price changes obey the dealer
   rule `s_t = λ(x_t + z_t + f_t − f̂_t)` pathwise; `A = λC(I−λL)⁻¹` then comes out of `isDealerPath_iff`.
   The price changes are a family `s b ω` indexed by the schedule `b` (each schedule generates its own path;
   by `isDealerPath_iff` the path is unique, and `dealerPath_exists` shows it exists).
3. **Probability hypotheses of (i).** `v` integrable and square integrable with `E v = 0`, `E v² = Σ₀`; each
   noise coordinate `z_t` integrable; `v` independent of the noise vector `z` (`IndepFun v z P`). The noise is
   **not** assumed to have mean zero (it is not needed: `E[v z_t] = E[v] E[z_t] = 0`), and no joint law or
   independence across dates is assumed. The paper says "independent of the noise" without stating
   integrability; integrability of `z_t` is the implicit regularity needed for the expectation to exist.
4. **(i), optimum.** Lean assumes `Σ₀ > 0` (for `Σ₀ = 0` every schedule is optimal, so uniqueness fails) and
   proves more than the paper states: `b*` is the *unique* maximizer. The value is stated as
   `(Σ₀/4) 𝟏ᵀ Q⁻¹ 𝟏` literally.
5. **Matrix inverse / definiteness.** `⁻¹` is Mathlib's `Matrix.nonsing_inv`; it is the true inverse for
   `I−λL` (determinant 1, `rentM_det`) and for `Q` whenever `Q.PosDef`. `≻ 0` is `Matrix.PosDef`.
6. **(ii)** is the paper's statement verbatim, with the standing assumptions `λ > 0` and `Σ₀ ≥ 0`. (The proof
   actually yields the bound with an extra factor `1/(T+1)`; the paper's weaker bound is what is stated.)
   The operator-norm steps (`‖L‖ ≤ ε`, `‖C‖ ≤ T`) are proved by a Schur test (`schur_test`), not taken from
   a library.
7. **(iii): the `O(ε²)` is explicit and non-asymptotic.** Under the condition of (ii),
   `|R| ≤ Σ₀ λ ε² (1/(1−λε) + 4T/(1−λε)²)` (`rents_remainder_bound`), hence `|R| ≤ Σ₀ λ (25T+5)/4 · ε²`
   (`rents_part_iii`; uses `λε ≤ 1/5`). The paper gives no constant. `ω_m > 0` is stated for `m ≤ T−2`
   (the range of the sum; for `m = T−1, T` the formula gives `0`).
8. **(iii): "exact order ε" and the sign statement** are proved in the form `rents_exact_order`: if
   `Δk_m ≤ 0` for all `m ≤ T−2`, then `V(Δk) − V(0) ≥ Σ₀ ε/(T+1)² − Cε²`; if `Δk_m ≥ 0` for all `m`, then
   `V(Δk) − V(0) ≤ −Σ₀ ε/(T+1)² + Cε²` (`C = Σ₀λ(25T+5)/4`). So the gain/loss is of exact order `ε` for
   sign-definite errors and is strictly signed once `ε < 4/(λ(25T+5)(T+1)²)`. For errors of mixed sign the
   first-order term `∑ ω_m Δk_m` can cancel, so "exact order ε" does not hold for every `Δk`; the paper's
   sentence should be read for one-signed errors (this is a remark about the paper's wording, not a gap in
   the Lean statement).
9. **(iv): `O_p` is spelled out** as: for every `η > 0` there are `M, N` with
   `P(ε_n ≤ M n^{-1/2}) ≥ 1 − η` for all `n ≥ N`. Conclusion: the same for `|V(Δk_n) − V(0)|`, with
   `M' = (5/2) Σ₀ T² max(M,0)`, the same `η`, and `N' = max(N, ⌈(λ(4T+1)max(M,0))²⌉+1)` (the sample size
   after which `M n^{-1/2}` satisfies the condition of (ii)). `rents_part_iv_event` is the single-`n`
   version with constant `C' = (5/2) Σ₀ T²`. Probabilities are outer measures of the events, so no
   measurability of the estimator is assumed; `P` is any measure. As in the paper, the rate of `ε_n` is an
   assumption on the dealer's estimator and is not proved.
10. **(iv), second sentence** ("Separating the groups behind the same kernel still needs order
    `(Δη)^{-(4K-2)}` experiments (Theorem `thm:kcohort`)") is a cross-reference to another theorem and is
    **not** restated or proved in this file.
11. **Satisfiability.** `rents_market_exists` exhibits the hypotheses of `rents_part_i` on a two-point
    probability space with zero noise (a deliberately simple instance; any product of a centered
    square-integrable `v` and an integrable noise vector also satisfies them). The condition of (ii) holds at
    `Δk = 0` (`rents_condition_zero`) and is equivalent to `λ(4T+1)ε ≤ 1` (`rents_condition_iff`).

## What remains open

Nothing in parts (i)–(iv) as stated in items 1–9. Not covered: the cross-reference in the second sentence
of (iv) (item 10), and the paper's unqualified "exact order ε" for mixed-sign errors, which is false as a
general statement and is proved only for one-signed errors (item 8).

## Checks (run 2 December 2026)

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision56b.lean -o /home/claude/leanbuild/olean/PublicationRevision56b.olean     # exit 0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision56bAxioms.lean                                                          # exit 0
```

`PublicationRevision56bAxioms.lean` prints the axioms of all 83 theorems and of the instance
`twoPt_isProbabilityMeasure` (84 lines); every line is `[propext, Classical.choice, Quot.sound]`.
No `sorry`, `axiom`, `native_decide` or `set_option`.

## Update (2 December 2026)

The paper's Theorem S8.3(iii) now reads "When the kernel error has one sign, the rent is therefore of exact order
$\varepsilon$" (difference 8), and the supplement's summary says the same.
