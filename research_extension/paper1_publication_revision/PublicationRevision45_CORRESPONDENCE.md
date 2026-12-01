# Revision 45 correspondence note (W4, second half: Stein/Chernoff exponents, `prop:passive` (i)–(ii), Theorem 5.4(iv))

Files (all new; no existing file was edited):

| File | Content | Imports |
| --- | --- | --- |
| `PublicationRevision45a.lean` | Chernoff bound: finite-record bound, tilt limit, `c(λ) ≤ (1-λ)I`, `I/(2B(B+1)²) ≤ c(½)`. This is the drafted `PublicationRevision39h.lean`, which **does not compile** against the pinned Mathlib (6 errors: `Matrix.det_nonsing_inv_mul_det` now takes the matrix explicitly; two `positivity`/`field_simp` steps; one `apply mul_le_mul_of_nonneg_left` mismatch). Statements unchanged, proofs repaired, namespace `Paper1Revision45`. | `PublicationRevision39g` |
| `PublicationRevision45b.lean` | Part 1: the drafted `PublicationRevision39i.lean` (packaging `LRTestExponents`; it could not compile because it imports 39h), rebuilt on 45a. Part 2 (new): exact Stein exponent, Chernoff information, `PassiveErrorExponents` for the model class and for the pairs of `prop:passive` (i), (ii), (iii). | `PublicationRevision45a` |
| `PublicationRevision45c.lean` | Finite-record KL bound `≤ C n ε²` for the stationary passive records of the model class; Pinsker sample-size bounds for the δ pair, the τ pair, the Gauss/Gauss–Radau pair; explicit Theorem 5.4(iv) corollary (reset experiments and one passive record). | `PublicationRevision45b` |
| `PublicationRevision45{a,b,c}Axioms.lean` | `#print axioms` for every `theorem`/`def` (35 in total). | |

All six files compile with `-DwarningAsError=true` through `/home/claude/leanbuild/check.sh`; oleans are in
`/home/claude/leanbuild/olean/PublicationRevision45{a,b,c}.olean`. No `sorry`/`admit`/`axiom`/`native_decide`/
`implemented_by`/`unsafe`/`opaque`/`set_option` (grep-checked). Every one of the 35 receipts is exactly
`[propext, Classical.choice, Quot.sound]` (Section 7). The two `private` helpers of 45a (`llr_tilt`, `cont_int'`) are
covered transitively by the public theorems that use them.

## 1. Manuscript sentences that depend on Stein/Chernoff exponents (task 1)

A search of `Paper1_JEDC_main.tex`, `Paper1_JEDC_online_supplement.tex`, `Paper1_Technical_Appendix.tex` and
`Paper1_Lean_Statements.tex` (and the `_anon` copies, which carry the same text) for Stein, Chernoff, error exponent,
exponential rate and type-I/type-II finds exactly two places, both in the supplement. The main text contains none:
its uses of "exponent" refer to the polynomial exponent `4K−2` or to `h/2`. The matches for "Stein" in the reference
list (J.C. Stein 2009) and for the Hunt–Stein theorem are unrelated.

**S1. Supplement, Theorem `prop:passive`, statement** (`Paper1_JEDC_online_supplement.tex` line 321):

> (a) "For each fixed pair, at fixed type-I error the likelihood-ratio test's type-II error decays at exponential rate
> $I$ (Stein's lemma),
> (b) and both errors decay at the Chernoff-information rate,
> (c) which is of the same order in the separation.
> (d) So the orders are the right ones. We do not claim that this attainment is uniform as the separation shrinks."
> ... (e) "the lower bounds on $I$ and the fixed-pair error exponents are separate statements."

**S2. Supplement, proof of `prop:passive`** (line 688):

> "For a fixed pair, $T^{-1}\KL(P_1^T\|P_0^T)\to I$ and Stein's lemma (one error fixed) and the Chernoff bound (both
> errors vanishing) give the error exponents of the likelihood-ratio test, of the same order in the separation; that
> statement is pointwise in the pair."

Related sentences that the exponents are used to support (same theorem, line 321), handled in Section 3:
"Hence any test based on $T$ passive observations with worst-case error at most $\alpha<1/4$ needs $T=\Omega(\delta^{-4})$,
$T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ and $T=\Omega((\Delta\eta)^{-(4K-2)})$ respectively" and "The testing conclusions use
a finite-record bound $\KL(P_1^T\|P_0^T)\le C\,T\,\varepsilon^2$".

### What is proved for S1/S2

| Clause | Lean | Status |
| --- | --- | --- |
| `T⁻¹KL(P₁ᵀ‖P₀ᵀ) → I` (fixed pair) | Revision 39 (`passive_class_whittle_limit`), restated in the pair theorems of 39c/39e | proved (earlier) |
| (a) at fixed type-I error `α`, the optimal type-II error has exponent exactly `I` | `stein_exponent_limit` and clause 1 of `PassiveErrorExponents`: `-(1/n) log β*_n(α) → I` for every `α ∈ (0,1)`; achieved by the likelihood-ratio test with threshold `n(I-ε)` (`LRTestExponents` clause 1); `llrStat` is the log Radon–Nikodym derivative (`gaussian_record_density`, 39f) | **proved** |
| (b) both errors of the LR test decay at the Chernoff-information rate | clause 3 of `PassiveErrorExponents`: for every `ε > 0`, eventually both errors of the zero-threshold LR test are `≤ exp(-n(C-ε))`, `C = sup_{λ∈(0,1)} c(λ)` | **proved as an upper bound (achievability)**; the converse (no test has both errors below `exp(-n(C+ε))`) is **not** proved |
| (c) the Chernoff information has the same order in the separation | clause 2: `I/(2B(B+1)²) ≤ C ≤ I`, `B = ((1+s)/(1-s))²` fixed by the stability index; with the pair theorems `I = Θ(ε²)` this gives `C = Θ(ε²)` with separation-free constants | **proved** |
| (d)/(e) "pointwise in the pair", not uniform | the limits are for each fixed pair; nothing uniform is claimed | consistent |

Two-sided information about the LR test's own errors (not only the optimum) is also available:
`continuous_symbol_lr_bracket` (45b, Part 1) gives, when `I > 0`, eventually
`¼ exp(-n(I+ε)) ≤ P₀(accept 1)` and `¼ exp(-n(I'+ε)) ≤ P₁(reject 1)` with `I' = I(0‖1)`, so each error exponent of the
zero-threshold LR test lies between `C` and `I` (resp. `I'`).

**Recommendation on wording (b).** "decay at the Chernoff-information rate" is true in the sense machine-checked here
(both errors are `≤ exp(-n(C - ε))` eventually, and `C` is the best exponent the Chernoff bound gives). If the sentence is
read as Chernoff's theorem (the minimal Bayes error has exponent *exactly* `C`), the lower-bound half is not
formalized. Safe wording that is fully covered: "both errors decay at least at the Chernoff-information rate $C$, and
$I/(2B(B+1)^2)\le C\le I$, so $C$ is of the same order in the separation." No other wording change is needed for S1/S2.

## 2. Notation

`P₀ⁿ = N(0, covarianceSection n (innovationCovariance g₀ σ))`, `P₁ⁿ` likewise: the laws of `n` consecutive observations of
the stationary passive records `x_t = Σ_j g_j ξ_{t-j}`, `ξ ~ N(0,σ)` i.i.d., with `g = h/κ` the normalized closed-loop
impulse response (that these are the actual record laws is `stationary_filter_record_law`, Revision 39).
`I = ½∫(f₁/f₀ − 1 − log(f₁/f₀)) dHaar` (= the paper's `(4π)⁻¹∫_{-π}^{π}`, `half_haar_eq_paper`, Revision 39).
Type-I error = `P₁(reject P₁)`, type-II error = `P₀(accept P₁)` (convention for `I = I(θ₁‖θ₀)`). The model class is the
existing Lean class (memories `1 − rate_i = c + d s_i`, `|s_i| ≤ 1`, merged weights `w_i = q_i rate_i ≥ 0`, `Σ w_i ≤ W`,
`|a| + κ W/(1−c−d) ≤ s < 1`, `κ > 0`): `c = r_c`, `d = Δη` (or `δ`), `m = 1 − s` the stability margin.

## 3. `prop:passive` parts (i)–(ii) and the finite-record testing bounds (task 2)

**Paper (supplement line 321):** "(i) For a single group at $\bar\eta$ against the symmetric pair at $\bar\eta\pm\delta$ with
the same total weight, $I=\Theta(\delta^4)$. (ii) For the moment-matched two-group economies $\theta_0,\theta_1$ ..., holding
$\tau\ne0$ fixed as $\Delta\eta\to0$, $I=\Theta(\tau^2(\Delta\eta)^6)$. ... Hence any test based on $T$ passive observations
with worst-case error at most $\alpha<1/4$ needs $T=\Omega(\delta^{-4})$, $T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ ... All
constants depend only on $K$, the stability margin of the family, the rate interval, the total weight and the
moment-matched construction ... The testing conclusions use a finite-record bound $\KL(P_1^T\|P_0^T)\le C\,T\,\varepsilon^2$".

**Lean.**
* `I = Θ(·)`: `passive_delta_pair_order`, `passive_tau_pair_order` (Revision 39e, already compiled, unchanged), now
  bundled with the error exponents in `passive_delta_pair_exponents`, `passive_tau_pair_exponents` (45b).
* finite-record bound for the **stationary** record, every `n`: `passive_class_record_kl_le` (45c),
  `KL(P₁ⁿ‖P₀ⁿ) ≤ 512/(1-s)¹⁰ · n · (κE)²`, `E = 2W d^J/(1-c-d)^{J+1}` when the merged-measure moments agree below
  order `J` (so `ε = d^J`). Previously only the burn-in law `obsLaw M T` had such a bound in the class form.
* testing: `passive_class_sample_bound` (Pinsker via `p1_test_error_kl_lower_bound_general`): any test with error
  probabilities `α₀, β₀` has `2(1-α₀-β₀)² ≤ 512/(1-s)¹⁰ · n · (κE)²`; instances
  `passive_delta_pair_sample_bound` (`… κ²C² n δ⁴`, `C = 2q/(1-c-δ)³`), `passive_tau_pair_sample_bound`
  (`… κ²C² n (Δη)⁶`, `C = 2q/(1-c-Δη)⁴`), `passive_gauss_radau_sample_bound` (`n ≥ 2(1-2α)²(1-s)¹⁰/(512κ²C²) ·
  (Δη)^{-(4K-2)}`, `C = 2W/(1-c-Δη)^{2K}`), and the grid pair inside `eqreduced_iv_explicit`.

**Differences.**
1. Pinsker is used instead of Bretagnolle–Huber; it covers every `α₀ + β₀ ≤ 1`, in particular worst-case error
   `α < 1/4` (and any `α < 1/2`). Constants are explicit and depend only on `κ`, `q`/`W`, `1−c−d`, `1−s` (and `K`):
   not on `δ`, `Δη` or `n`.
2. (i) The Lean pair is in memory coordinates: economy 0 is one group of merged weight `q` at memory `c`, economy 1 two
   groups of weight `q/2` at memories `c ∓ δ`; since memory = `1 − η`, this is the paper's single group at `η̄` against
   `η̄ ± δ`, same total weight. Moment gaps: orders 0, 1 agree, order 2 differs by `q δ²`.
3. (ii) **The τ factor.** The upper bounds (`I ≤ …(Δη)⁶` and the finite-record bound) do **not** carry the factor `τ²`;
   the lower bound on `I` does (`(1-s)²κ²(4τp₋p₊)²(Δη)⁶/64`). So the Lean statement gives `I = Θ((Δη)⁶)` and
   `T = Ω((Δη)^{-6})` with constants independent of `Δη` but, in the lower bound on `I`, dependent on `τ`. This is the
   paper's claim *at fixed `τ`* ("In part (ii) $\tau$ is held fixed as $\Delta\eta\to0$"), which is how the paper states
   it; but the displayed `T=\Omega(\tau^{-2}(\Delta\eta)^{-6})`, read with a constant uniform in `τ`, is stronger than
   what is proved. Closing that would need a kernel-gap ℓ¹ bound with a factor `τ` (all moment gaps of the τ pair are
   `q p₋p₊(p₋^{j-1} − p₊^{j-1})(1 − (−1)^j)`, hence `O(jτ)`), not done. Suggested wording if not closed: drop `τ^{-2}`
   from the sample bound or say "with constants depending on τ".
4. The record laws are the stationary Toeplitz Gaussians; the passage from the burn-in law (`M → ∞`) is not needed for
   these statements and is not formalized.

## 4. Theorem 5.4(iv), explicit corollary (task 3)

**Paper (main text, `n:thm_eqreduced`(iv)):** "*Minimax rate preservation.* Under the uniform stability condition
$a^* + \kappa^* W / (1 - r_c - \Delta\eta) < 1$ of Theorem~\ref{n:cost}, two inventory equilibria with identical primitives
$(A, \sigma_F^2, \sigma_\xi^2, \bar{a})$ that differ only in their feedback-trader composition form a pair requiring
$N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ reset experiments to distinguish, each recording the equilibrium price response to a
probe with Gaussian noise of variance $\sigma^2$." Following remark: "the finite-record bound in the proof of
Theorem~\ref{n:cost} gives the same order for one passive record."

**Lean:** `eqreduced_iv_explicit` (45c). From the reduced forms `(a*, κ*) = (as, ks)` of the two grid compositions
(`K = L+1` groups, spacing `d = Δη`, total weight `W`), it constructs one set of primitives `D = 1 − κ*W/(1−a*)`,
`ā = a*D`, `κ = κ*D`, `A = κ*D(1−a*)/V`, `V = σ_F² + κ*²σ_ξ²` (the same expressions for both equilibria), proves the
equilibrium equations, `D > r_i`, positivity of the primitive weights `w, w'` (via the existing
`p1_eqreduced_minimax_lower_bound_uniform`), and then, for every `α < 1/2`:
* reset experiments: any measurable test with both errors `≤ α` has
  `4(1-2α)²/C_U² · σ² / (Δη^{2K-1})² ≤ N`, `C_U = 2κ*²W/((1-c-d)^{2K}(1-s)²)`;
* one passive record (news variance `σ₀ > 0`): any test on `n` observations with both errors `≤ α` has
  `2(1-2α)²(1-s)¹⁰/(512 κ*² C²) / (Δη^{2K-1})² ≤ n`, `C = 2W/(1-c-d)^{2K}`.

**Differences.** (1) The equilibrium records are represented by the reduced form (Theorem 5.4(i), `p1_eq_reduced_form`,
already formalized); "identical primitives" is realized by the same `D, ā, κ, A`; `σ_F², σ_ξ²` are inputs common to both.
(2) Hard pair = the binomial grid compositions (as in the existing 5.4 Lean), not Gauss/Gauss–Radau; both match moments
through `2K−2`. (3) The stability condition is the Lean `|a*| + |κ*| W/(1−(c+d)) ≤ s < 1` with `0 ≤ a* < 1`, `κ* > 0`.
(4) `σ²` of the paper is `variance` (an `NNReal`, `≠ 0`). (5) The record of `T` taps per experiment is arbitrary; the
bound is uniform in `T`.

## 5. Satisfiability

* `LRTestExponents`, `PassiveErrorExponents` are conclusions, never hypotheses.
* The class hypotheses are exactly those of the existing, already-instantiated `passive_class_whittle_order` (39c);
  the pair hypotheses (`hr₀ hr₁ hq₀ hq₁`) are those of `passive_delta_pair_order`/`passive_tau_pair_order` (39e) and are
  satisfied, e.g. `a = 0, κ = 1, c = δ = 0.1, q = 0.1, s = 1/8, σ = 1`, `rate₀ = 0.9, q₀ = q/0.9`,
  `rate₁ = (1.0, 0.8)`, `q₁ = (q/2, q/1.6)`; check `|a| + κ q/(1−c−δ) = 0.125 ≤ s`.
* `passive_gauss_radau_*` produce their witnesses from `p1_gauss_radau_general_K_exists` (proved); the residual
  hypotheses on `q, rate` are solved by `rate_i = 1 − c − d s_i`, `q_i = W w_i / rate_i`.
* `eqreduced_iv_explicit` has exactly the hypotheses of the existing `p1_eqreduced_minimax_lower_bound_uniform` plus
  `σ₀ > 0` and `α < 1/2`.

## 6. What remains open

1. **Chernoff converse.** That no test has both errors below `exp(-n(C+ε))` (Chernoff's theorem, lower half) is not
   formalized. A route: tilted Gaussian `N(0, ((1−λ*)S⁻¹ + λ*T⁻¹)⁻¹)` at the maximizing tilt, differentiation of `c(λ)`
   under the integral, and the 39g converse applied twice. Without it, S1(b) holds as "at least at rate C".
2. **τ-uniformity in (ii)** (Section 3, difference 3).
3. **Separation-uniform exponents** are not claimed by the paper and not proved.
4. `M → ∞` from the burn-in law `obsLaw M T` to the stationary law (not needed for the statements above).

## 7. Commands run (final status)

```
/home/claude/leanbuild/check.sh .../PublicationRevision45a.lean -o /home/claude/leanbuild/olean/PublicationRevision45a.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision45b.lean -o /home/claude/leanbuild/olean/PublicationRevision45b.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision45c.lean -o /home/claude/leanbuild/olean/PublicationRevision45c.olean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision45aAxioms.lean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision45bAxioms.lean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision45cAxioms.lean   # exit 0
/home/claude/leanbuild/check.sh .../PublicationRevision39h.lean -o /home/claude/leanbuild/scratch_W4/olean_tmp/PublicationRevision39h.olean   # exit 1 (reason for 45a)
```
(`...` = `/home/claude/fianince/research_extension/paper1_publication_revision`.)

## 8. Lean statements (verbatim)

```lean
noncomputable def steinOpt {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun E => P₀.real E) '' {E : Set X | MeasurableSet E ∧ P₁.real Eᶜ ≤ α})
```

```lean
theorem stein_exponent_limit (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (I : ℝ) (c : ℝ → ℝ)
    (h : LRTestExponents S T I c) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => -Real.log (steinOpt
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)) α) / n) atTop (𝓝 I)
```

```lean
noncomputable def chernoffInfo (a₀ a₁ : C(AddCircle T, ℝ)) : ℝ :=
  ⨆ l : Ioo (0 : ℝ) 1, chernoffExponent a₀ a₁ l
```

```lean
theorem continuous_symbol_chernoff_info (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    let C := chernoffInfo a₀ a₁
    I / (2 * (M / m) * (M / m + 1)^2) ≤ C ∧ C ≤ I ∧
    (∀ l, 0 < l → l < 1 → chernoffExponent a₀ a₁ l ≤ C) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
          {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
        Real.exp (-(n * (C - ε))) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
          {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ≤
        Real.exp (-(n * (C - ε))))
```

```lean
def PassiveErrorExponents (T : ℝ) [Fact (0 < T)] (g₀ g₁ : ℕ → ℝ) (σ B I : ℝ) : Prop :=
  (∀ α, 0 < α → α < 1 → Tendsto (fun n : ℕ => -Real.log (steinOpt
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance g₀ σ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance g₁ σ)))
      α) / n) atTop (𝓝 I)) ∧
  I / (2 * B * (B + 1) ^ 2) ≤ chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) ∧
  chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) ≤ I ∧
  (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real
        {y | 0 ≤ llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y} ≤
      Real.exp (-(n * (chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) - ε))) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real
        {y | llrStat (covarianceSection n (innovationCovariance g₀ σ))
          (covarianceSection n (innovationCovariance g₁ σ)) y < 0} ≤
      Real.exp (-(n * (chernoffInfo (filterSymbol (T := T) g₀ σ) (filterSymbol g₁ σ) - ε))))
```

```lean
theorem passive_class_error_exponents {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I
```

```lean
theorem passive_gauss_radau_exponents (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧ 0 < gK ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
            Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
              ∂(AddCircle.haarAddCircle (T := T))
        PassiveErrorExponents T g₀ g₁ σ ((1 + s) ^ 2 / (1 - s) ^ 2) I ∧
          I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (d ^ (2 * K - 1))^2 ∧
          (κ * C^2 * d ^ (2 * K - 1) ≤ (1 - s)^2 * W * gK / 2 →
            (1 - s)^2 / 64 * κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 ≤ I)
```

```lean
def LRTestExponents (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ) (I : ℝ) (c : ℝ → ℝ) : Prop :=
  (∀ ε > 0,
    Tendsto (fun n => (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
      {y | llrStat (S n) (T n) y < n * (I - ε)}) atTop (𝓝 0) ∧
    ∀ n : ℕ, (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real
      {y | n * (I - ε) ≤ llrStat (S n) (T n) y} ≤ Real.exp (-(n * (I - ε)))) ∧
  (∀ α < 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ E : Set (EuclideanSpace ℝ (Fin n)),
    MeasurableSet E →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real Eᶜ ≤ α →
    (1 - α) / 2 * Real.exp (-(n * (I + ε))) ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real E) ∧
  (∀ l, 0 < l → l < 1 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (S n)).real
        {y | 0 ≤ llrStat (S n) (T n) y} ≤ Real.exp (-(n * (c l - ε))) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n)).real
        {y | llrStat (S n) (T n) y < 0} ≤ Real.exp (-(n * (c l - ε))))
```

```lean
noncomputable def chernoffLog {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : ℝ :=
  (l * Real.log S.det + (1 - l) * Real.log T.det - Real.log (l • S + (1 - l) • T).det) / 2
```

```lean
theorem gaussian_chernoff_bound (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real {y | 0 ≤ llrStat S T y} ≤
        Real.exp (chernoffLog S T l) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T).real {y | llrStat S T y < 0} ≤
        Real.exp (chernoffLog S T l)
```

```lean
noncomputable def chernoffExponent (a₀ a₁ : C(AddCircle T, ℝ)) (l : ℝ) : ℝ :=
  (1 / 2) * ∫ x, (Real.log (l * a₀ x + (1 - l) * a₁ x) - l * Real.log (a₀ x) -
    (1 - l) * Real.log (a₁ x)) ∂AddCircle.haarAddCircle
```

```lean
theorem continuous_symbol_chernoff (a₀ a₁ : C(AddCircle T, ℝ))
    (h₀ : ∀ x, a₀ (-x) = a₀ x) (h₁ : ∀ x, a₁ (-x) = a₁ x)
    {m M : ℝ} (hm : 0 < m) (hb₀ : ∀ x, a₀ x ∈ Icc m M) (hb₁ : ∀ x, a₁ x ∈ Icc m M) :
    let I := (1 / 2) * ∫ x, (a₁ x / a₀ x - 1 - Real.log (a₁ x / a₀ x)) ∂AddCircle.haarAddCircle
    (∀ l, 0 < l → l < 1 → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₀)).real
          {y | 0 ≤ llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y} ≤
        Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε))) ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (toeplitzSection n a₁)).real
          {y | llrStat (toeplitzSection n a₀) (toeplitzSection n a₁) y < 0} ≤
        Real.exp (-(n * (chernoffExponent a₀ a₁ l - ε)))) ∧
    (∀ l, 0 < l → l < 1 → chernoffExponent a₀ a₁ l ≤ (1 - l) * I) ∧
    I / (2 * (M / m) * (M / m + 1)^2) ≤ chernoffExponent a₀ a₁ (1 / 2)
```

```lean
theorem passive_class_record_kl_le {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) (n : ℕ) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ))) ≤
      ENNReal.ofReal (512 / (1 - s)^10 * n * (κ * E)^2)
```

```lean
theorem passive_class_sample_bound {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) (n : ℕ)
    (α₀ β₀ : ℝ) (hab : α₀ + β₀ ≤ 1) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
    2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * n * (κ * E)^2
```

```lean
theorem passive_delta_pair_sample_bound (a κ c δ q s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hcd : c + δ < 1) (hq0 : 0 ≤ q) (hs : |a| + κ * (q / (1 - (c + δ))) ≤ s)
    (hs1 : s < 1) (hσ : 0 < σ) (q₀ rate₀ : Fin 1 → ℝ) (q₁ rate₁ : Fin 2 → ℝ)
    (hr₀ : ∀ i, 1 - rate₀ i = c + δ * 0)
    (hr₁ : ∀ i, 1 - rate₁ i = c + δ * ![-1, 1] i)
    (hq₀ : ∀ i, q₀ i * rate₀ i = q) (hq₁ : ∀ i, q₁ i * rate₁ i = q / 2)
    (n : ℕ) (α₀ β₀ : ℝ) (hab : α₀ + β₀ ≤ 1) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : MeasurableSet A) :
    let g₁ := fun j => actualCohortImpulse a κ q₁ rate₁ j / κ
    let g₀ := fun j => actualCohortImpulse a κ q₀ rate₀ j / κ
    let C := 2 * q * (1 / (1 - (c + δ)) ^ 3)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α₀ →
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ β₀ →
    2 * (1 - α₀ - β₀)^2 ≤ 512 / (1 - s)^10 * κ^2 * C^2 * n * δ^4
```

```lean
theorem passive_gauss_radau_sample_bound (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 < d)
    (hcd : c + d < 1) (hW : 0 < W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1)) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        ∀ (n : ℕ) (α : ℝ), α < 1 / 2 → ∀ (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ))).real A ≤ α →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₀ σ))).real Aᶜ ≤ α →
        2 * (1 - 2 * α)^2 * (1 - s)^10 / (512 * κ^2 * C^2) / (d ^ (2 * K - 1))^2 ≤ n
```

```lean
theorem eqreduced_iv_explicit
    (L : ℕ) (as ks c d W s sF2 sX2 σ₀ : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ₀ : 0 < σ₀)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (α : ℝ) (hα : α < 1 / 2) :
    let D := 1 - ks * W / (1 - as)
    let ab := as * D
    let κ := ks * D
    let V := sF2 + ks ^ 2 * sX2
    let A := ks * D * (1 - as) / V
    let w := fun i => (qtilde i * rate i) * (D - (1 - rate i)) / (D - ab)
    let w' := fun i => (qtilde' i * rate' i) * (D - (1 - rate' i)) / (D - ab)
    let CU := 2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)
    let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * L + 2))
    let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    0 < D ∧ (∀ i, 1 - rate i < D) ∧ (∀ i, 1 - rate' i < D) ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    D + κ * ∑ i, w i / (D - (1 - rate i)) = 1 ∧
    D + κ * ∑ i, w' i / (D - (1 - rate' i)) = 1 ∧
    κ * (D - ab) = A * V * D ∧
    (∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde rate))
          variance).real Ev ≤ α →
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde' rate'))
          variance).real Evᶜ ≤ α →
        4 * (1 - 2 * α) ^ 2 / CU ^ 2 * (variance : ℝ) / (d ^ (2 * L + 1)) ^ 2 ≤ N) ∧
    (∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet E →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₁ σ₀))).real E ≤ α →
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (covarianceSection n (innovationCovariance g₀ σ₀))).real Eᶜ ≤ α →
        2 * (1 - 2 * α) ^ 2 * (1 - s) ^ 10 / (512 * ks ^ 2 * C ^ 2) / (d ^ (2 * L + 1)) ^ 2 ≤ n)
```

## 9. Axiom receipt

```
'Paper1Revision45.chernoffLog' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.gaussian_chernoff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.chernoffExponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.symbolCoeff_lincomb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.toeplitzSection_lincomb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.chernoffLog_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.bhattacharyya_integrand_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.chernoffExponent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.chernoffExponent_half_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.continuous_symbol_chernoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.LRTestExponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.continuous_symbol_lr_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.continuous_symbol_lr_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.stable_filter_lr_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_class_lr_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.steinOpt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.steinOpt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.le_steinOpt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.stein_exponent_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.whittle_rate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.chernoffInfo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.continuous_symbol_chernoff_info' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.PassiveErrorExponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_class_error_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_delta_pair_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_tau_pair_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_gauss_radau_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.tsum_sq_le_sq_tsum'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_class_record_kl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_class_sample_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.samples_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_delta_pair_sample_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_tau_pair_sample_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.passive_gauss_radau_sample_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper1Revision45.eqreduced_iv_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
```
