"""Audit of Main Theorem 7.4 (label n:exactrate) against its Lean statements (master plan of 4 December 2026, Fix 3).

One source for the hypothesis table. It is printed in the Technical Appendix (section app:thm74audit, through
master_1204.fix3_audit) and written as Markdown into the correspondence note
research_extension/paper1_publication_revision/PublicationRevisionTheorem74Audit_CORRESPONDENCE.md and into
REVISION_LOG.md (python thm74_audit_1204.py).

Row text uses $...$ for mathematics, `...` for Lean names (ASCII only) and [[KEY]] for a cross-reference.
Verdict codes: same, wider (the Lean statement assumes less or proves more), narrower (the Lean statement assumes
more or covers less), reading (printed words read as a quantitative Lean hypothesis; the reading is argued on paper),
other (a different object that proves the same printed claim).
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_DIR = HERE.parents[2] / 'research_extension' / 'paper1_publication_revision'
AUDIT_LEAN = LEAN_DIR / 'PublicationRevisionTheorem74Audit.lean'
NOTE = LEAN_DIR / 'PublicationRevisionTheorem74Audit_CORRESPONDENCE.md'

# The four statements the table is read against, by part of the theorem.
STATEMENTS = (('(i)', 'Paper1Revision34.uniform_finite_population_price_rate', 'PublicationRevision34.lean'),
              ('(ii)', 'Paper1Revision80.main_theorem_7_4_ii_harmonic_band', 'PublicationRevision80.lean'),
              ('(iii), price record', 'Paper1Revision50.price_record_exact_rate_harmonic', 'PublicationRevision50.lean'),
              ('(iii), pricing-error record', 'Paper1Revision50.error_record_exact_rate_harmonic',
               'PublicationRevision50.lean'))

REFS = {  # key: (LaTeX in the Technical Appendix, aux file, label, Markdown prefix)
    'T73': (r'Main Theorem~\ref{M-n:eqcut}', 'Paper1_JEDC_main.aux', 'n:eqcut', 'Theorem '),
    'T74': (r'Main Theorem~\ref{M-n:exactrate}', 'Paper1_JEDC_main.aux', 'n:exactrate', 'Theorem '),
    'T54': (r'Main Theorem~\ref{M-n:thm_eqreduced}', 'Paper1_JEDC_main.aux', 'n:thm_eqreduced', 'Theorem '),
    'SEC': (r'Section~\ref{S-sec:exactrate}', 'Paper1_JEDC_online_supplement.aux', 'sec:exactrate', 'Section '),
    'EQ': (r'equation~\eqref{S-eq:exactdual}', 'Paper1_JEDC_online_supplement.aux', 'eq:exactdual', 'supplement equation '),
    'REG': (r'Table~\ref{tab:claims_full}', 'Paper1_Technical_Appendix.aux', 'tab:claims_full', 'Table '),
}

GROUPS = (
    ('S', 'Setting of [[T73]](iv), which [[T74]] keeps'),
    ('I', 'Part (i): prices suffice'),
    ('II', 'Part (ii): no method is faster'),
    ('III', 'Part (iii): the exponent is attained'),
    ('H', 'The function $h$'),
    ('C', 'Constants'),
)

VERDICTS = {'same': 'Same', 'wider': 'Lean wider', 'narrower': 'Lean narrower', 'reading': 'Reading',
            'other': 'Other estimator'}

ROWS = (
    ('S', 1, 'same',
     r'Dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$, and the impact branch '
     r'$\kappa_-(D) = D\{(D - \bar a) - [(D - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2]^{1/2}\}/(2A\sigma_\xi^2)$.',
     r'Reals $a \ge 0$, $t > 0$, $c > 0$ (`ha`, `ht`, `hc`) and `dealerImpact`, the function '
     r'$\kappa_-(z) = z\,c/\{(z - a) + [(z - a)^2 - t^2]^{1/2}\}$; $a + t < f < 1$ (`hf`, `hf1`).',
     r'The same function, with $a = \bar a$, $t = 2A\sigma_F\sigma_\xi$ and $c = 2A\sigma_F^2$ (multiply and divide '
     r'by the conjugate; `dealer_impact_rationalization`). $\Lambda_0 > 0$ is $a + t < 1$. In Lean $t$ and $c$ are '
     r'any positive numbers; every such pair arises from some primitives ($\sigma_F = 1$, $A = c/2$, '
     r'$\sigma_\xi = t/c$), so the two classes are the same.'),
    ('S', 2, 'narrower',
     r'A positive population ($w_i > 0$) with memory rates at most $\bar r \in (0, 1)$.',
     r'A finite family: an index set `s`, weights `w` and memories `r` with $w_i \ge 0$ and $r_i \in [0, b]$ for '
     r'$i \in s$, and $b > 0$ (`hb`); $b < 1$ follows from $b + \mu \le f < 1$.',
     r'$b = \bar r$. Lean is narrower in one respect: the population has finitely many groups (any number). '
     r'If the printed statement is read for a merged measure $M$ that is not finitely supported, '
     r'Lean does not cover that case, and the paper does not claim part~(ii) for it ([[SEC]]). Lean is wider in one respect: (i) and (iii) allow zero '
     r'weights and zero memories.'),
    ('S', 3, 'narrower',
     r'One stationary record of the pricing error of the pre-cut principal equilibrium, with Gaussian news.',
     r'The record $y \in \mathbb{R}^n$ has the centered Gaussian law whose covariance is the $n \times n$ section of '
     r'`innovationCovariance`: innovation variance $\sigma$ and moving-average coefficients $\psi_0 = 1$, '
     r'$\psi_{j+1} = \sum_{k \le j} \phi_k \psi_{j-k}$. Here $\phi$ (`populationTap`) are the autoregressive '
     r'coefficients of the reduced form at the pre-cut root $D$, and $D - 1 + \kappa_-(D) S_M(D) = 0$ with '
     r'$S_M(z) = \sum_{i \in s} w_i/(z - r_i)$ (`finiteStieltjes`).',
     r'The same law, given the reduced form of the equilibrium ([[T54]](i)). Lean is narrower: its statements start '
     r'from the law of the record, and the step from the recursion to that law is argued on paper. Lean is wider in '
     r'one respect: in (i) and (iii) it does not ask that $D$ be the largest pre-cut root.'),
    ('S', 4, 'same',
     r'Effective budget at most $1 - \mathfrak{m}$.',
     r'$a/D + \{\kappa_-(D)/D\}\sum_{i \in s} \tilde w_i/(1 - r_i) \le 1 - m$ with $m > 0$ (`hm`) and '
     r'$\tilde w_i = w_i (D - a)/(D - r_i)$ (`effectiveMass`).',
     r'The left side is the budget of the reduced form.'),
    ('S', 5, 'same',
     r'Primitive weight in $[W_{\min}, \bar W]$.',
     r'$M \le \sum_{i \in s} w_i \le U$ with $0 < M \le U$ (`hM`, `hU`).',
     r'$W_{\min} = M$ and $\bar W = U$.'),
    ('S', 6, 'wider',
     r'Pre-cut root $D \ge \max(D_{\min}, \bar r) + \mu$, where $D_{\min} = \bar a + 2A\sigma_F\sigma_\xi$.',
     r'$D \in [f, 1]$ with $a + t < f$ (`hf`), $b + \mu \le f$ and $\mu > 0$.',
     r'The floor $f$ stands for $\max(D_{\min}, \bar r) + \mu$, and $D_{\min} = a + t$. In Lean $f$ must exceed '
     r'$D_{\min}$, but not by $\mu$.'),
    ('S', 7, 'wider',
     r'$\partial_D F \ge \nu$ on $[D_\theta - \delta_1, 1]$, with $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$.',
     r'A number $R \in [f, 1]$ with $f \le R - \delta_1$ and $R - 1 + \theta\kappa_-(R)S_M(R) = 0$, such that the '
     r'derivative of $x \mapsto x - 1 + \theta\kappa_-(x)S_M(x)$ is at least $\nu$ on the open interval '
     r'$(R - \delta_1, 1)$; $\delta_1 > 0$ and $\nu > 0$.',
     r'The same, with $R = D_\theta$. The slope bound makes $R$ the largest root, which is the principal one. Lean '
     r'asks for the bound on the open interval only.'),
    ('S', 8, 'narrower',
     r'$0 < \beta < 1$ and $\theta \in [0, 1)$; at $\theta = 0$ the known budget is $\bar a$.',
     r'$0 < \beta < 1$. In (i) and (iii), $\theta > 0$. In (ii), $0 < \theta < 1$.',
     r'The declarations of (i) and (iii) exclude $\theta = 0$ (and allow $\theta \ge 1$). At $\theta = 0$ the Lean '
     r'estimator of (i) returns $a$ (`full_cut_budget`, true by construction); that the target there is $\bar a$, '
     r'the budget of [[T73]](i) at $D_\theta = 1$, is argued on paper.'),
    ('I', 9, 'same',
     r'The supervisor sees only the prices $p_0, \dots, p_T$; the fundamental is unobserved.',
     r'The record is the vector of $n$ returns. Its law is centered Gaussian with covariance the section of '
     r'`observedReturnCovariance`: the variance $\sigma_F^2 > 0$ of fundamental news (written $\sigma_F$ in Lean) at lag $0$, minus the second '
     r'difference of the autocovariance of the pricing error. The innovation variance lies in a band, '
     r'$\sigma \in [\sigma_{Lo}, \sigma_{Hi}]$ with $0 < \sigma_{Lo} \le \sigma_{Hi}$.',
     r'The same law of the record. The declaration cited in [[REG]] takes a band for $\sigma$ as a hypothesis; '
     r'it enters the constants only, and the estimator does not take the band as an input. For an innovation variance of the form '
     r'$\{\kappa_-(D)/D\}^2\xi$, `population_innovation_variance_band` proves the band '
     r'$[(c/2)^2\xi, (c/t)^2\xi]$ for every $D \in [f, 1]$, and `price_rate_equilibrium_variance` composes the two: '
     r'with $\sigma$ the equilibrium value, the band is derived, not assumed (for part~(iii), '
     r'`price_record_exact_rate_equilibrium_variance`).'),
    ('I', 10, 'same',
     r"The estimator of [[T73]](iv) built from the return-based $\hat\phi$: $\hat d_i$ for $1 \le i \le L'$, "
     r"$\hat c_u = -\sum_{i=u+1}^{L'} (i - u)\hat d_i$, the Yule--Walker equations of order $L$, and the largest "
     r'root of the plug-in equation on the search interval.',
     r'`priceCutFromReturns`, with $L = \lceil \log n/(2\log(1/b)) \rceil$ (`fitOrder`), '
     r"$L' = \max(L + 1, \lceil \log n/(2\log(1/\rho)) \rceil)$ (`inversionDepth`, with $\rho \in (b, 1)$ the radius of row 11), $\hat c$ = `recordCovariance`, "
     r'$\hat\phi$ = `recordYuleWalker`, and the largest root on $[f, 1]$ (`selectPrincipalRoot`).',
     r"Both clip $\hat D$ to the search interval (`fittedDealerRoot`). The construction is the paper's, in exact real "
     r"arithmetic. Where the plug-in is undefined or no root is found, the "
     r'paper uses a fixed fallback; Lean returns no value and counts that event as an error, so the Lean bound '
     r'implies the printed one. The numerical implementation (fast Fourier transform, linear solve, root search) '
     r'is tested, not formalized.'),
    ('I', 11, 'wider',
     r'With probability at least $1 - \beta$ and for $T \ge T_0$, '
     r'$\lvert\hat S^*_\theta - S^*_\theta\rvert \le C(\log T)^4 T^{-\gamma(\bar r + \mu)/2}$.',
     r'`uniform_finite_population_price_rate`: there are $\rho \in (b, 1)$ and $J > 0$ such that, for all large $n$ '
     r'and every population of rows 2--7, the probability that the estimator has no value or errs by more than '
     r'$J(\log n)^4 n^{-\gamma/2}$ is at most $\beta$. Here $\gamma = \log(f/b)/\log(1/b)$, and the target is '
     r'$1 - (1 - a/R)S_M(1)/S_M(R)$ (`priceCutBudget`).',
     r'The Lean exponent is taken at the floor $f \ge \bar r + \mu$, so it is at least the printed '
     r'$\gamma(\bar r + \mu)$ (`search_floor_exponent_mono`) and the bound is no weaker. The target is the formula '
     r'of [[T73]](i).'),
    ('II', 12, 'same',
     r'$0 < \theta < 1$, and the population $M_0$ meets the hypotheses of [[T73]](iv) with positive margins '
     r'$\mu, \nu, \delta_1, \mathfrak{m} > 0$.',
     r'`main_theorem_7_4_ii_harmonic_band`: $0 < \theta < 1$; and `InCutClassBand` '
     r'(`hcls`) with weight band $[W_{\min}, W_{\max}]$, strictly positive weights on $(0, b]$, and margins '
     r'$\delta_1, \nu, \kappa_p, m > 0$. `InCutClassBand` holds rows 2, 4, 5, 6 and 7 for $M_0$ and adds '
     r'$F(x; \theta) > 0$ for $x \in (z_0, 1]$, where $z_0 = D_\theta(M_0)$.',
     r'`InCutClassBand` includes the printed weight band of row 5 together with strictly positive weights on '
     r'$(0, b]$. Its margins are the printed ones, with $\mu$ entering through the floor $f$ (row 6), and it also '
     r'holds the margin $\kappa_p$ (row 14); $F > 0$ on $(z_0, 1]$ follows from the slope bound of row 7.'),
    ('II', 13, 'same',
     r'Its memory rates are not all equal to $\bar r$.',
     r'Some group has $r_{j_1} < b$ (`hrj`), and every group has $r_i \in (0, b]$ (part of `InCutClassBand`).',
     r'`hrj` is the printed hypothesis; `InCutClassBand` places every memory rate $r_i = 1 - \eta_i$ in $(0, b]$.'),
    ('II', 14, 'same',
     r'For some $\kappa_p > 0$, $F(x; 1) \ge \kappa_p (x - D)$ on $[D, 1]$ (the pre-cut principal root is simple).',
     r'$\kappa_p (x - D) \le x - 1 + \kappa_-(x) S_M(x)$ for $x \in [D, 1]$, with $\kappa_p > 0$ (part of '
     r'`InCutClass`).',
     r'The printed margin is the Lean one.'),
    ('II', 15, 'same',
     r"$Q'(D_\theta) \ne 0$, where $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$.",
     r'`hQ`: the derivative of `cutQ` at $z_0$ is not zero, where `cutQ` is $(1 - a/D)\,\kappa_-(D)/(1 - D)$.',
     r''),
    ('II', 16, 'same',
     r'For every $T \ge T_0$ there are two populations $M_\pm$ with positive weights on $(0, \bar r]$ and the '
     r'pre-cut principal root $D$ of $M_0$, meeting the hypotheses of [[T73]](iv) and the '
     r'bound on $F(\cdot\,; 1)$ with $(\nu, \delta_1, \mathfrak{m}, \kappa_p)$ halved, within total variation $C(\log T)^{-4}$ of $M_0$; their number of '
     r'groups is not restricted.',
     r'For every $T \ge T_0$ there is a finite support `Uset` containing `s0.image r0` with subsets `TP`, `TM` and '
     r'weights $w_P, w_M$ on `(0, b]` (zero outside `TP`, `TM`) matching `refPush s0 w0 r0` in total variation up to '
     r'$C_{tv}/(\log T)^4$ (`main_theorem_7_4_ii_harmonic_band` via `band_pair_alternatives`). Both `(TP, wP)` and '
     r'`(TM, wM)` satisfy `InCutClassBand` with the weight band $[W_{\min}, W_{\max}]$, margins halved, and the same pre-cut root $D$.',
     r'The alternatives are built by `shift_and_balance_measure` and `effective_pair_two_moment` on `(0, b]` with '
     r'strictly positive weights on their supports `TP` and `TM`, genuine total variation to `refPush s0 w0 r0` '
     r'on `Uset` containing `s0.image r0`, and total weight equal to $M_0$ inside $[W_{\min}, W_{\max}]$.'),
    ('II', 17, 'wider',
     r'Every measurable estimator $\hat S$ computed from the pricing-error record $x_0, \dots, x_T$ or the price '
     r'record $p_0, \dots, p_T$ has $\max_\pm P_{M_\pm}(\lvert\hat S - S^*_\theta(M_\pm)\rvert \ge '
     r'c\,T^{-h(D_\theta)/2}(\log T)^{-5}) \ge 1/12$, where $D_\theta = D_\theta(M_0)$.',
     r'For every measurable function of the record in $\mathbb{R}^{T+1}$, the larger of the two probabilities of an '
     r"error of at least $c' T^{-h(z_0)/2}/(\log T)^5$ is at least $1/12$, with $c' > 0$. The same holds for every "
     r'measurable function of any measurable observation of the pair formed by the pricing-error record and an '
     r'independent variable with any law.',
     r'The price record $p_t = F_t + x_t$ is one such observation. Estimators are measurable in both statements. '
     r'Lean quantifies over every common innovation variance '
     r'$\sigma > 0$; the model gives the two populations a common one because they share the pre-cut root.'),
    ('III', 18, 'other',
     r'An estimator computed from either record, using $\theta$, $\beta$, the dealer primitives and the class bounds '
     r'$\mu$, $\nu$, $\delta_1$, $W_{\min}$, $\bar W$, $\mathfrak{m}$ and $\bar r$, has '
     r'$\lvert\hat S^*_\theta - S^*_\theta\rvert \le C(\log T)^5 T^{-h(D_\theta)/2}$ with probability at least '
     r'$1 - \beta$ for $T \ge T_0$.',
     r'`error_record_exact_rate_harmonic` (pricing-error record, any $\sigma > 0$) and '
     r'`price_record_exact_rate_harmonic` (price record, $\sigma$ in a band as in row 9, $\sigma_F > 0$): there '
     r'are coefficients and $J > 0$, fixed before $n$ and the population, such that for all large $n$ and every '
     r'population of rows 2--7 the probability that the estimator has no value or errs by more than '
     r'$J(\log n)^5 n^{-h(R)/2}$ is at most $\beta$.',
     r'The printed claim is that some estimator attains the bound, and Lean proves it with a different estimator: '
     r'one search on a grid of $n$ cells (`adaptiveCutFromErrors`, `adaptivePriceCutFromReturns`), not the '
     r"two-stage estimator constructed in [[SEC]]. The paper's construction is not formalized, and the Lean table of "
     r'coefficients is chosen non-constructively (an existence statement of Lemma~B). For the price record the '
     r'first-named Lean statement lets the table depend also on the band for $\sigma$; in the composed statement '
     r'`price_record_exact_rate_equilibrium_variance` the band is derived from the dealer primitives (row 9), so the '
     r'table depends on them alone.'),
    ('III', 19, 'same',
     r'$\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$.',
     r'`slitHarmonicMeasure_gt_gamma`: $\log(z/b)/\log(1/b) < h(z)$ for $z \in (b, 1)$ and $0 < b < 1$.',
     r''),
    ('H', 20, 'same',
     r'$h$ is the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the '
     r'circle and $0$ at every point of the slit.',
     r'`slitHarmonicMeasure`, a function with these four properties: harmonic near every point of the slit disk, '
     r'bounded, and the two boundary limits, taken within the slit disk. `slitHarmonicMeasure_existsUnique` proves '
     r'that one function has them and that any two agree on the slit disk.',
     r'The description by Brownian motion (Kakutani, 1944) is quoted, not formalized, and no proof '
     r'uses it.'),
    ('C', 21, 'same',
     r'The constants $C$ and $T_0$ in (i) and (iii) depend only on $\theta$ and the bounds and primitives of '
     r'[[T73]](iv), not otherwise on the population; those in (ii) may also depend on $M_0$.',
     r'In (i) and (iii), $\rho$, $J$, the coefficients and the threshold for $n$ are fixed before the population. '
     r"In (ii), $C_{tv}$, $c'$ and $T_0$ are fixed after $M_0$.",
     r''),
)

NOT_COVERED = (
    r'Populations that are not finitely supported (row 2); the paper does not claim part~(ii) for them.',
    r'The two-stage estimator of [[SEC]] (row 18).',
    r'Two steps of the proof in [[SEC]] that the Lean proof does not use: the duality equality [[EQ]] and Lemma~B '
    r'at non-real points.',
    r"Kakutani's theorem (row 20).",
    r'The step from the model to the law of the record (row 3): Lean proves the pathwise reduced form of [[T54]](i); '
    r'the step from the recursion to the stationary Gaussian law of the record is argued on paper; so is the fact, '
    r'used for the price record in part~(ii), that the fundamental path is independent of the pricing-error record '
    r'and has the same law under both alternatives (row 17; Lean proves the bound for any independent variable '
    r'whose law is the same under both).',
    r'The target at $\theta = 0$ (row 8).',
    r'The match itself. It was made by reading the printed statement and the Lean statements side by side. Lean '
    r'checks each Lean statement, not this table. The correspondence note archived with the Lean files is generated '
    r'from this table; it is a copy, not a second check.',
)


def audited_names():
    """The declarations the audit file prints axioms for, in order."""
    return re.findall(r'^#print axioms (\S+)$', AUDIT_LEAN.read_text(), re.M)


def counts():
    out = {k: 0 for k in VERDICTS}
    for _group, _number, code, *_ in ROWS:
        out[code] = out.get(code, 0) + 1
    return out


def _tt(name):
    name = re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '\x00', name)  # a line may break inside a camel-case name
    return r'\texttt{' + name.replace('_', r'\_\allowbreak{}').replace('\x00', r'\allowbreak{}') + '}'


def _tex(text):
    text = re.sub(r'\[\[(\w+)\]\]', lambda m: REFS[m.group(1)][0], text)
    return re.sub(r'`([^`]+)`', lambda m: _tt(m.group(1)), text)


def _number(key):
    _, aux, label, prefix = REFS[key]
    m = re.search(r'\\newlabel\{' + re.escape(label) + r'\}\{\{([^}]*)\}', (HERE / aux).read_text())
    number = m.group(1) if m else '?'
    return '(%s) of the supplement' % number if key == 'EQ' else prefix + number


def _md(text):
    text = re.sub(r'\[\[(\w+)\]\]', lambda m: _number(m.group(1)), text)
    text = re.sub(r'\\emph\{([^}]*)\}', r'*\1*', text).replace('~', ' ').replace('--', '–')
    return text.replace('|', r'\|')


def summary_tex():
    c = counts()
    w = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six', 7: 'seven', 8: 'eight', 9: 'nine', 10: 'ten',
         11: 'eleven', 12: 'twelve', 13: 'thirteen', 21: 'twenty-one'}
    return (r'Each of the %s printed items has a Lean counterpart. %s agree as stated. In %s the Lean statement is '
            r'wider: it assumes less or proves more. In %s it is narrower: it assumes more or covers less. In %s Lean '
            r'proves the printed claim with a different estimator. A row counts as agreeing when the Lean statement adds '
            r'only a hypothesis that the model implies (row 13).'
            % (w[len(ROWS)], w[c['same']].capitalize(), w[c['wider']], w[c['narrower']], w[c['other']]))


def tex_section():
    """The section of the Technical Appendix (placed before its reference list)."""
    names = audited_names()
    assert len(names) == 36, len(names)
    rows = []
    for prefix, title in GROUPS:
        rows.append(r'\multicolumn{4}{l}{\emph{' + _tex(title) + r'}}\\')
        for group, number, code, printed, lean, note in ROWS:
            if group == prefix:
                rows.append('%d & %s & %s & \\textbf{%s.} %s\\\\' % (number, _tex(printed), _tex(lean),
                                                                    VERDICTS[code], _tex(note)))
                rows[-1] = rows[-1].replace(r'.} \\', r'.}\\')
    head = r'Row & Printed statement & Lean statement & Agreement\\\midrule'
    stmts = '; '.join('%s: %s' % (part, _tt(name.split('.', 1)[1])) for part, name, _ in STATEMENTS)
    return '\n'.join([
        r'\section{Audit of the Lean statements of Main Theorem~\ref{M-n:exactrate}}\label{app:thm74audit}',
        '',
        r'\noindent Main Theorem~\ref{M-n:exactrate} and its proof were first drafted with an AI tool. This section '
        r'records an audit, made on 4~December 2026 and extended on 5 and 6~December 2026, of the Lean~4 declarations that Table~\ref{tab:claims_full} cites '
        r'for that theorem. Rows 12--17 of Table~\ref{tab:thm74audit} were matched again after those dates, against '
        r'the present Lean statement of part~(ii) (' + _tt('main_theorem_7_4_ii_harmonic_band') + r'), which was '
        r'added later. The audit was run with an AI tool; it is not independent review. It has two parts.',
        '',
        r'\paragraph{Axioms.} The file \nolinkurl{PublicationRevisionTheorem74Audit.lean} names the ' + str(len(names)) + r' declarations of '
        r'that row and prints the axioms each one depends on, through everything it uses. Each depends only on '
        r'\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and none uses \texttt{sorry}. The file '
        r'does not compile if a name is missing or if any declaration depends on another axiom. It is compiled with '
        r'the other revision files. Table~\ref{tab:thm74audit} also cites seven supporting theorems and two estimators '
        r'that are not in that row (the other names it cites are definitions that the statements of the row use, and '
        r'their axioms are printed with those statements): ' + _tt('dealer_impact_rationalization') + r', ' + _tt('full_cut_budget') + r', ' + _tt('population_innovation_variance_band') + r' and '
        r'' + _tt('search_floor_exponent_mono') + r' (theorems); ' + _tt('shift_and_balance_measure') + r', '
        + _tt('effective_pair_two_moment') + r' and ' + _tt('band_pair_alternatives') + r' (theorems, cited in row 16); '
        r'and the estimators ' + _tt('adaptiveCutFromErrors') + r' and '
        r'' + _tt('adaptivePriceCutFromReturns') + r' (definitions). A separate run of \texttt{\#print axioms} on 5~December 2026 '
        r'found that each of the first four theorems and each estimator depends only on the same three axioms; its '
        r'output is archived beside the audit file. The three theorems of row 16 are used in the proof of '
        + _tt('main_theorem_7_4_ii_band') + r', from which ' + _tt('main_theorem_7_4_ii_harmonic_band') + r' follows, '
        r'so the axiom lists of those two declarations cover them; \nolinkurl{PublicationRevision80Axioms.lean} also '
        r'prints their axioms one by one.',
        '',
        r'\paragraph{Hypotheses.} Table~\ref{tab:thm74audit} matches each hypothesis and each conclusion of the printed '
        r'statement to the Lean hypothesis or conclusion that stands for it. The Lean statements are: ' + stmts + '. '
        r'For (i) and for the price record of (iii), ' + _tt('price_rate_equilibrium_variance') + r' and '
        + _tt('price_record_exact_rate_equilibrium_variance') + r' compose these with the derivation of the band '
        r'for $\sigma$ (row 9). '
        r'In the Lean column, $b$ is $\bar r$, $n$ is the record length, $R$ and $z_0$ are post-cut roots, and $f$ is '
        r'the floor of the search interval. ' + summary_tex(),
        '',
        r'{\footnotesize',
        r'\begin{longtable}{>{\raggedright\arraybackslash}p{0.045\textwidth}>{\raggedright\arraybackslash}p{0.225\textwidth}'
        r'>{\raggedright\arraybackslash}p{0.32\textwidth}>{\raggedright\arraybackslash}p{0.29\textwidth}}',
        r'\caption{Main Theorem~\ref{M-n:exactrate}: each printed hypothesis and conclusion, the Lean hypothesis or '
        r'conclusion that stands for it, and whether the two agree.}\label{tab:thm74audit}\\',
        r'\toprule', head, r'\endfirsthead', r'\toprule', head, r'\endhead',
        '\n'.join(rows),
        r'\bottomrule', r'\end{longtable}', '}', '',
        r'\paragraph{What the audit does not cover.} ' + ' '.join(
            '(%s)~%s' % (chr(ord('a') + i), _tex(item)) for i, item in enumerate(NOT_COVERED)),
        '', ''])


def markdown_table():
    lines = ['| Row | Printed statement | Lean statement | Agreement |', '| --- | --- | --- | --- |']
    for prefix, title in GROUPS:
        lines.append('| | **%s** | | |' % _md(title))
        for group, number, code, printed, lean, note in ROWS:
            if group == prefix:
                lines.append('| %d | %s | %s | **%s.** %s |' % (number, _md(printed), _md(lean), VERDICTS[code],
                                                             _md(note)))
    return '\n'.join(lines)


def markdown_not_covered():
    return '\n'.join('%d. %s' % (i + 1, _md(item)) for i, item in enumerate(NOT_COVERED))


def summary_md():
    return _md(summary_tex())


def note_text(receipt):
    """The correspondence note beside the audit file. `receipt` is the output of compiling the audit file."""
    stmts = '\n'.join('| %s | `%s` | `%s` |' % row for row in STATEMENTS)
    return '\n'.join([
        '# Theorem 7.4 audit: correspondence note',
        '',
        'File: `PublicationRevisionTheorem74Audit.lean`. It states and proves no theorem. It names the 36 Lean',
        'declarations that the claims register (Technical Appendix, %s, row of Theorem 7.4) cites, prints the' % _number('REG'),
        'axioms each one depends on, and fails to compile if a name is missing or if any of them depends on an axiom',
        'other than `propext`, `Classical.choice` and `Quot.sound`. The audit was made on 4 December 2026 with an AI',
        'tool and extended on 5 and 6 December 2026. Rows 12–17 were matched again after those dates, against the',
        'present Lean statement of part (ii), `main_theorem_7_4_ii_harmonic_band`, which was added later. It is not',
        'independent review.',
        '',
        'This note is generated by `ceiling_suite/papers/paper1_jedc_short/thm74_audit_1204.py`; the same table is',
        'printed in the Technical Appendix (section "Audit of the Lean statements of Main Theorem 7.4").',
        '',
        '## 1. Axiom receipt',
        '',
        'Output of compiling the file with warnings as errors (exit code 0):',
        '',
        '```',
        receipt.strip(),
        '```',
        '',
        '`#print axioms` is transitive: each line covers every declaration the theorem depends on.',
        '',
        '## 2. Statements the table is read against',
        '',
        '| Part | Lean declaration | File |',
        '| --- | --- | --- |',
        stmts,
        '',
        'The Lean statements are in `PublicationRevision80.lean` (part (ii)), `PublicationRevision50.lean` (part (iii)) and `PublicationRevision34.lean`',
        '(part (i)); `PublicationRevision50_CORRESPONDENCE.md` quotes the wording of the paper at Revision 50, which is',
        'superseded. The printed statement is Theorem 7.4 of the main text, which keeps the',
        'setting of Theorem 7.3(iv).',
        '',
        '## 3. Hypothesis table',
        '',
        summary_md(),
        '',
        'In the Lean column, $b$ is $\\bar r$, $n$ is the record length, $R$ and $z_0$ are post-cut roots and $f$ is the',
        'floor of the search interval.',
        '',
        markdown_table(),
        '',
        '## 4. What the audit does not cover',
        '',
        markdown_not_covered(),
        ''])


if __name__ == '__main__':
    import sys
    receipt_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    if receipt_path is None:
        raise SystemExit('usage: python thm74_audit_1204.py <receipt of the audit file>')
    NOTE.write_text(note_text(receipt_path.read_text()))
    print('wrote', NOTE)
