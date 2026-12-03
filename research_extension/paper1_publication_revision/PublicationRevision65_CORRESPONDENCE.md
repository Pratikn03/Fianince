# PublicationRevision65.lean: correspondence note

Subject: Online Supplement, Theorem S8.4(ii) (`thm:eqhalt`), the insider's unconstrained values. Namespace
`Paper1Revision65`. The file imports `PublicationRevision55b` and `PublicationRevision56b`.

## Paper statement (quoted)

Online Supplement, Theorem S8.4(ii), as revised on 3 December 2026 (`lean_1203c.py`):

> If both economies satisfy the condition of Theorem S8.3(ii), with kernel errors $\varepsilon_G$ and
> $\varepsilon_R$, the insider's values differ by at most
> $8\Sigma_0T^2W|d|^3/\{(1-\rho)^4(1-\lambda\varepsilon_G)(1-\lambda\varepsilon_R)\}$.

Before the revision the sentence read "The insider's values differ by $O(|d|^3)$", with no condition. The value
$V(\Delta k)=\tfrac{\Sigma_0}{4}\mathbf 1^\top Q^{-1}\mathbf 1$ exists only when $Q\succ0$, which the condition of
Theorem S8.3(ii) guarantees. Revision 55b proves the comparison for schedules bounded by a constant $B$; the
registers listed "that unconstrained optimal schedules exist and are bounded uniformly in $d$" as proved on paper
only.

## Lean statements (verbatim)

```lean
theorem errToeplitz_sub (dk₁ dk₂ : ℕ → ℝ) :
    errToeplitz T dk₁ - errToeplitz T dk₂ = errToeplitz T (fun m => dk₁ m - dk₂ m)

theorem rentA_mulVec_sub2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (y : Fin T → ℝ) :
    rentA T lam dk₁ *ᵥ y - rentA T lam dk₂ *ᵥ y =
      (lam ^ 2) • (onesLower T *ᵥ ((rentM T lam dk₁)⁻¹ *ᵥ
        (errToeplitz T (fun m => dk₁ m - dk₂ m) *ᵥ ((rentM T lam dk₂)⁻¹ *ᵥ y))))

theorem rentA_bilin_bound2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hlam : 0 ≤ lam)
    (h1 : lam * kernelErr T dk₁ < 1) (h2 : lam * kernelErr T dk₂ < 1) (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentA T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentA T lam dk₂ *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) * (nrm x * nrm y)

theorem rentQ_bilin_bound2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hlam : 0 ≤ lam)
    (h1 : lam * kernelErr T dk₁ < 1) (h2 : lam * kernelErr T dk₂ < 1) (x y : Fin T → ℝ) :
    |x ⬝ᵥ (rentQ T lam dk₁ *ᵥ y) - x ⬝ᵥ (rentQ T lam dk₂ *ᵥ y)| ≤
      lam ^ 2 * T * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂)) * (nrm x * nrm y)

theorem value_diff_identity2 (lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hQ1 : (rentQ T lam dk₁).PosDef)
    (hQ2 : (rentQ T lam dk₂).PosDef) :
    onesVec T ⬝ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T) - onesVec T ⬝ᵥ ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) =
      ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam dk₂ *ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T)) -
      ((rentQ T lam dk₂)⁻¹ *ᵥ onesVec T) ⬝ᵥ (rentQ T lam dk₁ *ᵥ ((rentQ T lam dk₁)⁻¹ *ᵥ onesVec T))

theorem rentValue_diff_le (Sig0 lam : ℝ) (dk₁ dk₂ : ℕ → ℝ) (hSig : 0 ≤ Sig0) (hlam : 0 < lam)
    (hc1 : lam * T * kernelErr T dk₁ ≤ (1 - lam * kernelErr T dk₁) / 4)
    (hc2 : lam * T * kernelErr T dk₂ ≤ (1 - lam * kernelErr T dk₂) / 4) :
    |rentValue T Sig0 lam dk₁ - rentValue T Sig0 lam dk₂| ≤
      4 * Sig0 * T ^ 2 * kernelErr T (fun m => dk₁ m - dk₂ m) /
        ((1 - lam * kernelErr T dk₁) * (1 - lam * kernelErr T dk₂))

theorem optimal_schedule_bounded (Sig0 lam : ℝ) (dk : ℕ → ℝ) (hSig : 0 < Sig0) (hlam : 0 < lam)
    (hc : lam * T * kernelErr T dk ≤ (1 - lam * kernelErr T dk) / 4) :
    (∀ b, rentObjective T Sig0 lam dk b ≤
      rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T))) ∧
    (∀ b, rentObjective T Sig0 lam dk b =
      rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) →
      b = (1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) ∧
    rentObjective T Sig0 lam dk ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) =
      rentValue T Sig0 lam dk ∧
    nrm ((1 / 2 : ℝ) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)) ≤ 2 / lam * nrm (onesVec T) ∧
    nrm (onesVec T) * nrm (onesVec T) = T

theorem eqhalt_ii_unconstrained (W c d σ lam Sig0 : ℝ) (khat : ℕ → ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3)
    (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 < lam) (hSig : 0 < Sig0)
    (hG : lam * T * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m)) / 4)
    (hR : lam * T * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m)) / 4) :
    (∀ b, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) b ≤
      rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m)) ∧
    (∀ b, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) b ≤
      rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m)) ∧
    (∃ bG : Fin T → ℝ, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) bG =
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) ∧
      nrm bG ≤ 2 / lam * nrm (onesVec T)) ∧
    (∃ bR : Fin T → ℝ, rentObjective T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) bR =
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m) ∧
      nrm bR ≤ 2 / lam * nrm (onesVec T)) ∧
    |rentValue T Sig0 lam (fun m => Paper1Revision55b.kG W c d σ m - khat m) -
        rentValue T Sig0 lam (fun m => Paper1Revision55b.kR W c d m - khat m)| ≤
      4 * Sig0 * T ^ 2 * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) /
        ((1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - khat m)) *
          (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - khat m)))

theorem eqhalt_ii_condition_example (W c d σ lam : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hsmall : lam * (4 * T + 1) * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) ≤ 1) :
    lam * T * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kG W c d σ m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kG W c d σ m - Paper1Revision55b.kG W c d σ m)) / 4 ∧
    lam * T * kernelErr T (fun m => Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m) ≤
      (1 - lam * kernelErr T (fun m => Paper1Revision55b.kR W c d m - Paper1Revision55b.kG W c d σ m)) / 4
```

`rentM`, `rentA`, `rentQ`, `rentValue`, `rentObjective`, `kernelErr`, `errToeplitz`, `onesLower`, `onesVec` and `nrm`
(the Euclidean norm) are those of Revision 56b; `kG`, `kR` those of Revision 55b.

## Correspondence

| Paper | Lean |
|---|---|
| kernel error $\Delta k=k-\hat k$, $\varepsilon=\sum_{m\le T-2}\lvert\Delta k_m\rvert$ | `dk`, `kernelErr T dk` |
| $A=\lambda C(I-\lambda L)^{-1}$, $Q=\tfrac12(A+A^\top)$ | `rentA T lam dk`, `rentQ T lam dk` |
| $J(b)$, $V(\Delta k)$, $b^*=\tfrac12Q^{-1}\mathbf 1$ | `rentObjective`, `rentValue`, `(1 / 2) • ((rentQ T lam dk)⁻¹ *ᵥ onesVec T)` |
| the condition of Theorem S8.3(ii), $\lambda T\varepsilon\le\tfrac14(1-\lambda\varepsilon)$ | `hG`, `hR` |
| the Gauss and Radau kernels on rates $c+ds$, total weight $W$, $\rho=\lvert c\rvert+\lvert d\rvert$ | `kG W c d σ` with `σ ^ 2 = 1 / 3`, `kR W c d` |
| norm of the optimal schedule at most $2\sqrt T/\lambda$ (Technical Appendix register; not in the theorem's sentence) | `nrm b ≤ 2 / lam * nrm (onesVec T)` and `nrm (onesVec T) * nrm (onesVec T) = T` |
| the bound on the difference of the values | last conjunct of `eqhalt_ii_unconstrained` |

## What is established

* `rentA_mulVec_sub2`, `rentA_bilin_bound2`, `rentQ_bilin_bound2`: for two kernel errors,
  $|x^\top(Q_1-Q_2)y|\le\lambda^2T\|\Delta k_1-\Delta k_2\|_1\|x\|\|y\|/\{(1-\lambda\varepsilon_1)(1-\lambda\varepsilon_2)\}$.
* `value_diff_identity2`, `rentValue_diff_le`: under the condition for both,
  $|V(\Delta k_1)-V(\Delta k_2)|\le4\Sigma_0T^2\|\Delta k_1-\Delta k_2\|_1/\{(1-\lambda\varepsilon_1)(1-\lambda\varepsilon_2)\}$.
* `optimal_schedule_bounded`: under the condition, $b^*$ maximizes $J$ over all schedules, is the only maximizer,
  attains $V(\Delta k)$ and has $\|b^*\|\le(2/\lambda)\sqrt T$. The bound does not involve the kernels, so it is
  uniform in $d$.
* `eqhalt_ii_unconstrained`: the statement of the paper for the Gauss and Radau economies, together with the
  existence and the bound of both optimal schedules.
* `eqhalt_ii_condition_example`: the condition holds in both economies when the dealer uses the Gauss kernel and
  $\lambda(4T+1)\cdot2W|d|^3/(1-\rho)^4\le1$, so the hypotheses are satisfiable.

## Proof

The perturbation argument of Theorem S8.3(ii) with base point $\Delta k_2$ instead of $0$:
$A_1-A_2=\lambda^2C(I-\lambda L_1)^{-1}(L_1-L_2)(I-\lambda L_2)^{-1}$, and
$\mathbf 1^\top Q_1^{-1}\mathbf 1-\mathbf 1^\top Q_2^{-1}\mathbf 1=g_2^\top(Q_2-Q_1)g_1$ with $g_j=Q_j^{-1}\mathbf 1$ and
$\|g_j\|\le(4/\lambda)\sqrt T$ (coercivity of $Q_j$, Revision 56b). The kernel gap is that of Revision 55b.

## Hypotheses and scope

$\lambda>0$, $\Sigma_0>0$, $W\ge0$, $\rho<1$, and the condition of Theorem S8.3(ii) in both economies. The norm is
Euclidean over the $T$ dates.

## What is not formalized

Nothing in part (ii) is left on paper.

## Axioms

`PublicationRevision65Axioms.lean` prints the axioms of all 9 theorems of the file. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and compiles with warnings as errors.
