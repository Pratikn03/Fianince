"""Corrections of 13 December 2026, applied after lean17_1212.py to the named and the anonymous documents.

The comparison of every numbered result with Lean (validation/paper1/lean_full) found ten results whose printed words say more than is
true or leave a condition out. Each edit below is the smallest change that makes the sentence agree with what is proved.
False as printed: S2.3(ii), S7.1 (an aside), S8.1(i) at lambda = 0, S8.4(ii), T21.1(iii) (the fold).
A condition or a word missing: 5.1(iii) and S3.1(iii), S2.1(ii), S4.4, S20.1, T21.1(iii) (a carry share of zero).
"""
from pathlib import Path

from round15_1212 import _apply

HERE = Path(__file__).resolve().parent

MAIN = [
    ('5.1(iii)', r"\emph{Invariance.} The equilibrium tuple $(\kappa, D, V)$ and the resulting price process",
     r"\emph{Invariance.} For $D$ that is not a memory rate, as in~(i), the equilibrium tuple $(\kappa, D, V)$ and the resulting price process"),
]

SUPP = [
    ('S3.1(iii)', r"\emph{Invariance.} The coefficients $(\kappa,D,V)$, and hence the price process,",
     r"\emph{Invariance.} For $D$ that is not a memory rate, as in~(i), the coefficients $(\kappa,D,V)$, and hence the price process,"),
    ('S2.1(ii)', r"The `only if' direction needs a rule that can produce an impulse signal. It fails, for example, for $S\equiv0$,",
     r"The `only if' direction holds, for $T\ge1$, exactly when the rule gives a nonzero first signal $s_0$ on some price path. It fails, for example, for $S\equiv0$,"),
    ('S2.1(ii) proof', r"a rule such as $S\equiv0$ never produces the impulse.",
     r"a rule such as $S\equiv0$ never produces the impulse. Under a fixed rule with $s_0\ne0$ on some path, equal flows along that path give $f_{m+1}=k_ms_0+\sum_{j<m}k_js_{m-j}$ in both markets and determine $k_0,k_1,\ldots,k_{T-1}$ in turn. If $s_0=0$ on every path, $k_{T-1}$ enters no flow up to date $T$ and is not determined."),
    ('S2.3(ii)', r"against two groups with rates $\bar\eta\pm\delta$ and the same total weight,",
     r"against two groups with rates $\bar\eta\pm\delta$ and half of its activity each,"),
    ('S4.4', r"the total weight and the moment-matched construction; they do not depend on $\delta$, $\Delta\eta$ or $T$.",
     r"the total weight and the moment-matched construction, and, for the lower bounds on $I$, also on the impact $\kappa$, through a factor $\kappa^2$; they do not depend on $\delta$, $\Delta\eta$ or $T$."),
    ('S7.1', r"even though $J$ is non-normal.", r"even though $J$ need not be normal."),
    ('S8.1(i)', r"Since $F_-(\cdot; \lambda) = D - 1 + \lambda\kappa_-(D)S_M(D)$ is strictly convex on $(\max(D_{\min}, \max_i r_i), 1]$, it has at most two roots there,",
     r"Since $F_-(\cdot; \lambda) = D - 1 + \lambda\kappa_-(D)S_M(D)$ is strictly convex on $(\max(D_{\min}, \max_i r_i), 1]$ for $\lambda > 0$ and has the single root $1$ for $\lambda = 0$, it has at most two roots there,"),
    ('S8.4(ii)', r"divided by $(1-\lambda\|k^G-\hat k\|_1)(1-\lambda\|k^R-\hat k\|_1)$, which is $O(|d|^3)$.",
     r"divided by $(1-\lambda\|k^G-\hat k\|_1)(1-\lambda\|k^R-\hat k\|_1)$ when both factors are positive. With everything but $d$ fixed, the difference is $O(|d|^3)$ in any case."),
    ('S8.4(ii) proof', r"Bound each factor as in the proof of Theorem~\ref{thm:rents}. The value comparison",
     r"When $\lambda\|k^G-\hat k\|_1$ and $\lambda\|k^R-\hat k\|_1$ are below one, bound each factor as in the proof of Theorem~\ref{thm:rents}. In general $L_G$ and $L_R$ are strictly lower triangular of order $T$, so both inverses are finite sums of powers with bounded entries for $|d|\le1-|c|$, and the factor $L_G-L_R$ is $O(|d|^3)$ by part~(i). The value comparison"),
    ('S20.1 setting', r"away from kinks, with memories in $[r_{\min}, \bar{r}]$ ($r_{\min} > 0$) when $(a, \kappa)$ are estimated jointly or $[0, \bar{r}]$ when $a$ is known. Consider either the benchmark experiment of $N$ Gaussian impulse-response records (with known $\kappa$) plus an independent length-$n$ reference sample, or a single passive stationary pricing-error record of length $n$ from~main-text~\eqref{M-eq:baseline} with known $a$, $S \le \bar{S} < 1$, and innovation variance bounded above and away from zero.",
     r"away from kinks, with memories in $[0, \bar{r}]$ and $S \le \bar{S} < 1$. Consider either the benchmark experiment of $N$ Gaussian impulse-response records (with known $a$ and $\kappa$) plus an independent length-$n$ reference sample whose covariances decay geometrically and whose spectrum is bounded away from zero, or a single passive stationary pricing-error record of length $n$ from~main-text~\eqref{M-eq:baseline} with known $a$ and innovation variance bounded above and away from zero."),
]

TECH = [
    ('T21.1 candidate', r"Call a pair with $\varrho > 1$ and $\max\{0, \max_i r_i - (1 - \phi_0)\} < \bar a \le \bar a_{\max}",
     r"Call a pair with $\varrho > 1$, $\bar a \ge 0$ and $\max_i r_i - (1 - \phi_0) < \bar a \le \bar a_{\max}"),
    ('T21.1 fold', r"Equality is a fold, at which the slope condition of Main Theorem~\ref{M-n:eqcut}(iv) fails.",
     r"Equality is a fold: the slope of $F(\cdot\,; 1)$ at $D$ is zero."),
]


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    edits, where = ((MAIN, 'main') if 'JEDC_main' in stem else (SUPP, 'supplement') if 'supplement' in stem else (TECH, 'appendix'))
    path.write_text(_apply(s, edits, stem.endswith('_anon'), 'true1213 ' + where))
