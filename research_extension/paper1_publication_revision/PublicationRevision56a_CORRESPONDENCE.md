# PublicationRevision56a — correspondence note

Target: online supplement `ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.tex`,
Lemma S7.1, label `lem:cm` ("Positive price-response geometry").

Lean file: `research_extension/paper1_publication_revision/PublicationRevision56a.lean`
(namespace `Paper1Revision56`), axioms file `PublicationRevision56aAxioms.lean`.

## Paper statement (quoted)

> **Lemma (Positive price-response geometry).** In the positive, stable economy the impulse response is a
> nonnegative mixture of decaying exponentials,
> $$h_j=\sum_\ell \omega_\ell\lambda_\ell^j,\qquad \omega_\ell\ge0,\quad \sum_\ell\omega_\ell=\kappa,\quad 0\le\lambda_\ell<1 .$$
> It is completely monotone and nonincreasing; its peak is the direct impact $\kappa$, even though $J$ is
> non-normal. In price/memory coordinates the price-only gain is $\sup_t\|e_x^\top J^t\|_2=1$.

Context from the supplement (around equation (J)): "In the *positive economy* ($q_i\ge0$), $J$ is entrywise
nonnegative, its price row sums to $S$, and the economy is Schur stable iff $S<1$."

## Lean definitions used in the statement (verbatim)

```lean
def rateDiag (η : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim 0 (fun i => 1 - η i)

def inVec (η : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim 1 η

def feedVec (a κ : ℝ) (q : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim a (fun j => κ * q j)

def cohortMatrix (a κ : ℝ) (q η : Fin n → ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  diagonal (rateDiag η) + vecMulVec (inVec η) (feedVec a κ q)

noncomputable def priceRow (a κ : ℝ) (q η : Fin n → ℝ) (t : ℕ) : EuclideanSpace ℝ (Option (Fin n)) :=
  WithLp.toLp 2 (fun k => (cohortMatrix a κ q η ^ t) none k)

def negDiff (f : ℕ → ℝ) : ℕ → ℝ := fun j => f j - f (j + 1)

def CompletelyMonotoneSeq (f : ℕ → ℝ) : Prop := ∀ N j, 0 ≤ negDiff^[N] f j
```

`actualCohortImpulse a κ q η j` is the existing `CurrentMM.actualCohortImpulse`
(`CurrentProofs/CohortConvolution.lean`): the price coordinate of `J^j b` for the state-space model;
`cohortKernel q η m = ∑_i q_i η_i (1 − η_i)^m` is the existing `CurrentMM.cohortKernel`.

## Lean statements (verbatim)

```lean
theorem lem_cm_positive_price_response (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (hS : a + κ * ∑ i, q i < 1) :
    (∃ ω lam : Fin (n + 2) → ℝ, (∀ ℓ, 0 ≤ ω ℓ) ∧ ∑ ℓ, ω ℓ = κ ∧ (∀ ℓ, 0 ≤ lam ℓ ∧ lam ℓ < 1) ∧
        ∀ j, actualCohortImpulse a κ q η j = ∑ ℓ, ω ℓ * lam ℓ ^ j) ∧
    CompletelyMonotoneSeq (actualCohortImpulse a κ q η) ∧
    Antitone (actualCohortImpulse a κ q η) ∧
    actualCohortImpulse a κ q η 0 = κ ∧ (∀ j, actualCohortImpulse a κ q η j ≤ κ) ∧
    (⨆ t : ℕ, ‖priceRow a κ q η t‖) = 1 := by

theorem lem_cm_of_recursion (a κ : ℝ) (q η : Fin n → ℝ) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hq : ∀ i, 0 ≤ q i) (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (hS : a + κ * ∑ i, q i < 1)
    (h : ℕ → ℝ) (h0 : h 0 = κ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ m ∈ Finset.range (t + 1), cohortKernel q η m * h (t - m)) :
    (∃ ω lam : Fin (n + 2) → ℝ, (∀ ℓ, 0 ≤ ω ℓ) ∧ ∑ ℓ, ω ℓ = κ ∧ (∀ ℓ, 0 ≤ lam ℓ ∧ lam ℓ < 1) ∧
        ∀ j, h j = ∑ ℓ, ω ℓ * lam ℓ ^ j) ∧
    CompletelyMonotoneSeq h ∧ Antitone h ∧ (∀ j, h j ≤ h 0) := by

theorem cohortMatrix_nonnormal_example :
    (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 2 + 1 / 4 * ∑ _i : Fin 1, (1 : ℝ) / 2 < 1 ∧
    cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2) *
        (cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2))ᵀ ≠
      (cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2))ᵀ *
        cohortMatrix (1 / 2) (1 / 4) (fun _ : Fin 1 => 1 / 2) (fun _ => 1 / 2) := by
```

Supporting statements that tie the Lean objects to the paper's:
`impulse_eq_matrix` (the impulse response is `e_xᵀ J^j (κ c)` for `J = cohortMatrix`),
`cohortMatrix_entries` (the entries of `J` are those of the displayed matrix),
`symTransition_intertwines` (`J' T = T J`), `symTransition_posSemidef` (`J' ⪰ 0`),
`one_sub_symTransition_posDef_iff` (`I − J' ≻ 0 ↔ S < 1`), `budget_eq`
(`a + κ ∑ w_i/(1−r_i) = a + κ ∑ q_i`).

## Differences from the paper (all of them)

1. **"Positive, stable economy" is made explicit** as: `a ≥ 0`, `κ > 0`, `q_i ≥ 0`, `0 < η_i < 1`, and
   budget `S = a + κ ∑ q_i < 1` (the supplement's own characterization of Schur stability in the positive
   economy; `one_sub_symTransition_posDef_iff` proves `I − J' ≻ 0 ↔ S < 1` for the symmetrized matrix).
   Parametrization is by `q_i` and adjustment speeds `η_i` (memory rates `r_i = 1 − η_i`, merged weights
   `w_i = q_i η_i`), as in the existing Lean model. The rates are therefore `r_i ∈ (0,1)` strictly; a rate
   `r_i = 0` (`η_i = 1`) is excluded.
2. **Number of atoms.** The mixture is over `Fin (n+2)` for `n` groups: the `n+1` eigenvalues of `J'` plus
   one extra atom at rate `0` with weight `κ(1 − wᵀu) ≥ 0`. The paper does not state the number of terms;
   for `a > 0` the extra atom has weight `0` (so there are `n+1` effective atoms, as in the paper's proof).
   Atoms are not claimed distinct and weights may be zero.
3. **`a = 0` and zero-weight groups.** The paper treats `a = 0` "by continuity" and omits zero-weight
   groups. Lean covers `a = 0` directly (explicit preimage vector, `exists_preimage_symVec`) and allows
   `q_i = 0`; no limiting argument is used.
4. **`J' = T J T⁻¹`** is stated as the intertwining `J' T = T J` (`symTransition_intertwines`), which is
   valid also when `T` is singular (`a = 0` or `q_i = 0`).
5. **"Completely monotone"** is `CompletelyMonotoneSeq`: `(−Δ)^N h_j ≥ 0` for all `N, j`, with
   `(−Δ h)_j = h_j − h_{j+1}` (the sequence, Hausdorff sense). "Nonincreasing" is `Antitone`. "Peak is the
   direct impact `κ`" is `h_0 = κ` and `h_j ≤ κ` for all `j`.
6. **"Even though `J` is non-normal"** is rendered as: the conclusions hold with no normality hypothesis, and
   `cohortMatrix_nonnormal_example` exhibits one positive, stable economy (`a = 1/2`, `κ = 1/4`, one group,
   `q = η = 1/2`) with `J Jᵀ ≠ Jᵀ J`. Lean does not claim `J` is non-normal for every parameter value (it
   is not, e.g. with no groups).
7. **Price-only gain.** `⨆ t, ‖priceRow a κ q η t‖ = 1`, where `priceRow t` is the row `e_xᵀ J^t` in
   `EuclideanSpace ℝ (Option (Fin n))` (price coordinate `none` first). Proved from `‖·‖₂ ≤ ‖·‖₁ ≤ 1`
   (nonnegative `J` with row sums `≤ 1`) and equality at `t = 0`. This part needs only `S ≤ 1`.
8. **Which object is `h`.** `lem_cm_positive_price_response` is about the model's impulse response
   `actualCohortImpulse`; `lem_cm_of_recursion` transfers the mixture, complete monotonicity, monotonicity
   and the peak to any sequence satisfying the paper's scalar recursion `h₀ = κ`,
   `h_{t+1} = a h_t + κ ∑_{m ≤ t} k_m h_{t−m}`. The gain statement is only in the first theorem (it is about
   `J`, not about `h`).
9. The symbol `λ_ℓ` of the paper is `lam ℓ` in Lean (unrelated to price impact).

## What remains open

Nothing in the lemma as stated, for every number of groups `n` (including `n = 0`), under the reading of
"positive, stable economy" in item 1. Not covered: rates `r_i = 0` exactly (`η_i = 1`), and mixed-sign
(contrarian) economies, which the lemma does not claim.

## Checks (2 December 2026)

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision56a.lean -o /home/claude/leanbuild/olean/PublicationRevision56a.olean     # olean built by the previous agent (2 Dec 16:47); source recompiled in this session without -o: exit 0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision56aAxioms.lean                                                          # rerun in this session: exit 0
```

`PublicationRevision56aAxioms.lean` prints the axioms of all 48 theorems of the file; every line is
`[propext, Classical.choice, Quot.sound]`.
