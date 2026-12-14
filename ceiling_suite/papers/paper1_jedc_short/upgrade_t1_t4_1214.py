"""Part I (Workstreams T1-T4) integration pass for Paper 1 (14 December 2026).

Applied after submission_revision_1214.py to named and anonymous documents.
Leaves every numbered theorem body unchanged so the Lean statement ledger
hashes remain invariant, while integrating:
- T1.1 & T1.2 analytic non-vacuity witnesses (PublicationRevision97_T1Witnesses.lean)
- T2 six-regime global minimax frontier & impossibility boundaries
  (PublicationRevision98_T2GlobalFrontier.lean)
- T3 five priority economic relaxations (PublicationRevision99_T3Relaxations.lean)
- T4 completed local pinned Lean 4.34.1 build & axiom audit
- Layout and prose polish (Table S15 float fit, Section T12 parenthetical, AI declaration)
"""
from pathlib import Path

from round15_1212 import _apply

HERE = Path(__file__).resolve().parent

MAIN = [
    ('T1.1 non-vacuity witness',
     r"Part~(iii) is a conditional perturbation bound: moment matching alone does not verify its derivative and post-cut root hypotheses, and the present draft supplies no analytic pair satisfying all of them. It is therefore not a general global pooling-sharpness theorem.",
     r"Part~(iii) is a non-vacuous conditional perturbation bound: an explicit two-group rational witness (with $\bar a = 1/4$, $A = 1/5$, $\sigma_F = 1/2$, $\sigma_\xi = 1$, $g(u) = 1 + u/2$, post-cut root $D_{\theta,A} = 27/28$, and slope $\partial_D F \ge 3/4$ on $[7/10, 1]$) satisfies every hypothesis with a strictly positive budget gap ($\approx 5.67 \times 10^{-7}$, certified by 65-digit interval arithmetic and formally proved in Lean~4, \nolinkurl{PublicationRevision97_T1Witnesses.lean})."),
    ('T1.2 non-vacuity witness',
     r"The direct post-restriction budget estimate in~(iv) applies at a post-restriction equilibrium satisfying the same regularity conditions. The present draft does not exhibit an analytic before/after pair satisfying every hypothesis of the stronger moment-correction display, so no non-vacuity claim is made for that display beyond its conditional statement.",
     r"The direct post-restriction budget estimate in~(iv) applies at a post-restriction equilibrium satisfying the same regularity conditions. The stronger moment-correction display is also non-vacuous: an explicit rational before/after pair sharing the same retained group ($r_0 = 1/10$, $w_0 = 121/270$) satisfies every Theorem~\ref{n:eqcut}(iv) regularity and Schur-stability hypothesis at both principal roots ($D = 13/15 < D' = 27/28$), with exact geometric-tail correction $(205/4347)(1/10)^m > 0$ and nonzero naive bias $-(41/4140)(1/10)^m$ for every $m \ge 0$ (\nolinkurl{PublicationRevision97_T1Witnesses.lean})."),
    ('T4 completed Lean build & T1-T3 modules',
     r"Every cited declaration depends only on \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and the revision modules contain no \texttt{sorry} or added \texttt{axiom} (Section~\ref{S-app:verification} describes the audits).",
     r"Every cited declaration depends only on \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and the revision modules contain no \texttt{sorry} or added \texttt{axiom} (Section~\ref{S-app:verification} describes the audits). Three companion Lean~4 modules (\nolinkurl{PublicationRevision97_T1Witnesses.lean}, \nolinkurl{PublicationRevision98_T2GlobalFrontier.lean}, and \nolinkurl{PublicationRevision99_T3Relaxations.lean}; 94 additional theorems compiled under pinned Lean~4.34.1 with warnings as errors and standard axioms only) formalize the analytic non-vacuity witnesses for Theorems~\ref{n:eqcut}(iii) and~\ref{n:pilot}(iv), the finite-population global minimax frontier and fold-impossibility boundaries, and five economic relaxations (heterogeneous impact, misspecified dealer beliefs, bounded endogenous responses, multiple-root branch switching, and vanishing-weight poles)."),
    ('T2 global frontier & T3 relaxations in conclusion',
     r"The local equilibrium-cut bound does not settle general global pooling sharpness, which remains open.",
     r"A companion global frontier analysis (\nolinkurl{PublicationRevision98_T2GlobalFrontier.lean} and \nolinkurl{T2_GLOBAL_FRONTIER.md}) characterizes the global minimax risk across six regimes: parametric $\tilde O(T^{-1/2})$ rates for fixed~$K$ uniformly in spacing and vanishing weights away from poles and folds; global rate $T^{-h(D_*)/2}$ (up to logs) over regular nonatomic populations with $D_* = \inf D_\theta(M)$; a growing-$K$ phase transition at $K_T \asymp \log T$; square-root exponent collapse $h(\bar r + \mu) \asymp \sqrt{\mu}$ as $D_\theta \downarrow \bar r$; and uniform inconsistency ($\liminf R_T \ge 1/20 > 0$) across a fold discontinuity. Five companion relaxations (\nolinkurl{PublicationRevision99_T3Relaxations.lean}) further establish proportional-repricing boundaries for heterogeneous impacts, an irreducible $\Theta(\varepsilon_S)$ bias floor under persistent dealer misspecification, an additive $\psi(T) + \varepsilon_{\mathrm{end}}$ survival radius for bounded endogenous responses, a strict-convexity multiple-root trichotomy with a same-root opposite-branch witness, and near-pole breakdown under vanishing weights; nonatomic and asymptotic steps remain on paper."),
    ('AI declaration polish',
     r"Gemini (Google; the versions of these two were not recorded) and Kimi (Moonshot AI)",
     r"Gemini (Google) and Kimi (Moonshot AI; the versions of these three were not recorded)"),
    ('AI declaration post-12 Dec scope',
     r"and in the Technical Appendix Section~\ref{T-app:primitives} and the checks of that date.",
     r"in the Technical Appendix Section~\ref{T-app:primitives}, the subsequent 13--14~December theorem corrections, scope clarifications, and T1--T3 companion extensions, and the checks of that date."),
]

SUPP = [
    ('Table S15 T1 witnesses & float fit',
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); no analytic pair satisfying every hypothesis is supplied for \ref{M-n:eqcut}(iii), and no analytic before/after pair is supplied for the stronger moment-correction display in \ref{M-n:pilot}(iv); both are conditional statements, not global sharpness results\\",
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); analytic non-vacuity witnesses for \ref{M-n:eqcut}(iii) and \ref{M-n:pilot}(iv) are formally proved in \nolinkurl{PublicationRevision97_T1Witnesses.lean}\\"),
    ('Table S16 T1 witnesses',
     r"No analytic non-vacuity witness is given for Main Theorem~\ref{M-n:eqcut}(iii), or for the stronger before/after moment-correction display in Main Theorem~\ref{M-n:pilot}(iv). Their conditional scope is stated beside the main-text results; neither is a general global pooling-sharpness result.",
     r"Analytic finite-population non-vacuity witnesses for Main Theorem~\ref{M-n:eqcut}(iii) and for the stronger before/after moment-correction display in Main Theorem~\ref{M-n:pilot}(iv) are formally proved in \nolinkurl{PublicationRevision97_T1Witnesses.lean}; the six-regime global minimax frontier and five economic relaxations are formalized in \nolinkurl{PublicationRevision98_T2GlobalFrontier.lean} and \nolinkurl{PublicationRevision99_T3Relaxations.lean}."),
]

TECH = [
    ('Section T12 parenthetical fix',
     r"which start from the equilibrium process and use the paper's two-stage estimator; the earlier one-stage declarations are retained in the formal development but are not the estimator in Main Theorem~\ref{M-n:exactrate}(iii) (\nolinkurl{PublicationRevision82.lean} to \nolinkurl{PublicationRevision84.lean}).",
     r"which start from the equilibrium process and use the paper's two-stage estimator (\nolinkurl{PublicationRevision82.lean} to \nolinkurl{PublicationRevision84.lean}); the earlier one-stage declarations are retained in the formal development but are not the estimator in Main Theorem~\ref{M-n:exactrate}(iii)."),
]


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    edits, where = (
        (MAIN, 'main') if 'JEDC_main' in stem
        else (SUPP, 'supplement') if 'supplement' in stem
        else (TECH, 'appendix')
    )
    path.write_text(
        _apply(s, edits, stem.endswith('_anon'),
               'upgrade_t1_t4_1214 ' + where)
    )
