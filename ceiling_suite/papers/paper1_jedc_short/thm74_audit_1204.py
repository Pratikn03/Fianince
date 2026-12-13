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
STATEMENTS = (('(i)', 'Paper1Revision84.price_rate_on_equilibrium', 'PublicationRevision84.lean'),
              ('(ii)', 'Paper1Revision84.lower_bound_on_equilibrium', 'PublicationRevision84.lean'),
              ('(iii), price record', 'Paper1Revision84.price_record_two_stage_on_equilibrium',
               'PublicationRevision84.lean'),
              ('(iii), pricing-error record', 'Paper1Revision84.error_record_two_stage_on_equilibrium',
               'PublicationRevision84.lean'))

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
     r'$\sigma_\xi = t/c$), so the two classes are the same. `dealer_condition` proves that this impact solves the '
     r"dealers' condition of the equilibrium, $\kappa(D - \bar a) = A V D$."),
    ('S', 2, 'narrower',
     r'A positive population ($w_i > 0$) with memory rates at most $\bar r \in (0, 1)$.',
     r'A finite family: an index set `s`, weights `w` and memories `r` with $w_i \ge 0$ and $r_i \in [0, b]$ for '
     r'$i \in s$, and $b > 0$ (`hb`); $b < 1$ follows from $b + \mu \le f < 1$.',
     r'$b = \bar r$. Lean is narrower in one respect: the population has finitely many groups (any number). '
     r'If the printed statement is read for a merged measure $M$ that is not finitely supported, '
     r'Lean does not cover that case, and the paper does not claim part~(ii) for it ([[SEC]]). Lean is wider in one respect: (i) and (iii) allow zero '
     r'weights and zero memories.'),
    ('S', 3, 'wider',
     r'One stationary record of the pricing error of the pre-cut principal equilibrium, with Gaussian news.',
     r'`StationaryPath`: processes on the whole time line for the inventory, the pricing error and the flow of each '
     r'group that satisfy inventory accounting, the equilibrium price and the group recursions almost surely at every '
     r'date, with second moments that stay bounded; the flow shocks are independent $N(0, \sigma_\xi^2)$ '
     r'(`GaussianShocks`); and $D - 1 + \kappa_-(D) S_M(D) = 0$ with $S_M(z) = \sum_{i \in s} w_i/(z - r_i)$ '
     r'(`finiteStieltjes`). `errorRecord_law`: any $n$ consecutive pricing errors are then centered Gaussian with '
     r'covariance the $n \times n$ section of `innovationCovariance`, with innovation variance '
     r'$\{\kappa_-(D)/D\}^2\sigma_\xi^2$ and coefficients $\psi_0 = 1$, $\psi_{j+1} = \sum_{k \le j} \phi_k \psi_{j-k}$, '
     r'where $\phi$ (`populationTap`) are the autoregressive coefficients of the reduced form ([[T54]](i)).',
     r'The law is derived, not assumed, and `equilibrium_process_exists` proves that such a process exists. Lean is '
     r'wider in two respects: bounded second moments replace stationarity, and (i) and (iii) do not ask that $D$ be the '
     r'largest pre-cut root.'),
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
    ('S', 8, 'wider',
     r'$0 < \beta < 1$ and $\theta \in [0, 1)$; at $\theta = 0$ the known budget is $\bar a$.',
     r'$0 < \beta < 1$. In (i) and (iii), $\theta \ge 0$. In (ii), $0 < \theta < 1$.',
     r'In (i) and (iii) Lean also allows $\theta \ge 1$. At $\theta = 0$ the post-cut root is one, the target, the budget of '
     r'[[T73]](i), is $\bar a$ (`full_cut_target`), and the estimators return $\bar a$.'),
    ('I', 9, 'same',
     r'The supervisor sees only the prices $p_0, \dots, p_T$; the fundamental is unobserved.',
     r'The record is the vector of $n$ returns (`returnRecord`): news about the fundamental, independent '
     r'$N(0, \sigma_F^2)$ with $\sigma_F^2 > 0$ and independent of the flow shocks, plus the change of the pricing error. '
     r'`errorRecord_law` proves that it is centered Gaussian with covariance the section of `observedReturnCovariance`: '
     r'$\sigma_F^2$ at lag $0$, minus the second difference of the autocovariance of the pricing error.',
     r'The same record. The earlier statement under the law of the record (`uniform_finite_population_price_rate`) takes a '
     r'band for the innovation variance as a hypothesis; here the variance is the equilibrium value '
     r'$\{\kappa_-(D)/D\}^2\sigma_\xi^2$, and its band is derived (`population_innovation_variance_band`, '
     r'`price_rate_equilibrium_variance`).'),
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
     r'`price_rate_on_equilibrium`: there are $\rho \in (b, 1)$ and $J > 0$ such that, for all large $n$ '
     r'and every population of rows 2--7, the probability that the estimator has no value or errs by more than '
     r'$J(\log n)^4 n^{-\gamma/2}$ is at most $\beta$. Here $\gamma = \log(f/b)/\log(1/b)$, and the target is '
     r'$1 - (1 - a/R)S_M(1)/S_M(R)$ (`priceCutBudget`).',
     r'The Lean exponent is taken at the floor $f \ge \bar r + \mu$, so it is at least the printed '
     r'$\gamma(\bar r + \mu)$ (`search_floor_exponent_mono`) and the bound is no weaker. The target is the formula '
     r'of [[T73]](i).'),
    ('II', 12, 'same',
     r'$0 < \theta < 1$, and the population $M_0$ meets the hypotheses of [[T73]](iv) with positive margins '
     r'$\mu, \nu, \delta_1, \mathfrak{m} > 0$.',
     r'`lower_bound_on_equilibrium`: $0 < \theta < 1$; and `InCutClassBand` '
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
     r'$C_{tv}/(\log T)^4$ (`lower_bound_on_equilibrium`, from `main_theorem_7_4_ii_harmonic_band` and `band_pair_alternatives`). Both `(TP, wP)` and '
     r'`(TM, wM)` satisfy `InCutClassBand` with the weight band $[W_{\min}, W_{\max}]$, margins halved, and the same pre-cut root $D$.',
     r'The alternatives are built by `shift_and_balance_measure` and `effective_pair_two_moment` on `(0, b]` with '
     r'strictly positive weights on their supports `TP` and `TM`, genuine total variation to `refPush s0 w0 r0` '
     r'on `Uset` containing `s0.image r0`, and total weight equal to $M_0$ inside $[W_{\min}, W_{\max}]$.'),
    ('II', 17, 'wider',
     r'Every measurable estimator $\hat S$ computed from the pricing-error record $x_0, \dots, x_T$ or the price '
     r'record $p_0, \dots, p_T$ has $\max_\pm P_{M_\pm}(\lvert\hat S - S^*_\theta(M_\pm)\rvert \ge '
     r'c\,T^{-h(D_\theta)/2}(\log T)^{-5}) \ge 1/12$, where $D_\theta = D_\theta(M_0)$.',
     r'Take any two equilibrium processes driven by the two populations, with the same shock variance, and in each economy a '
     r'variable independent of the flow shocks whose law is the same in both. For every measurable function of the '
     r'pricing-error record of $T + 1$ dates and this variable, the larger of the two probabilities of an '
     r"error of at least $c' T^{-h(z_0)/2}/(\log T)^5$ is at least $1/12$, with $c' > 0$.",
     r'With a constant variable this is the pricing-error record; with the path of the fundamental, $p_t = F_t + x_t$ is such '
     r'a function. That the fundamental is independent of the flow shocks and has the same law in both economies is the '
     r'model. Estimators are measurable in both statements. Lean is wider: the variable may have any law.'),
    ('III', 18, 'same',
     r'An estimator computed from either record, using $\theta$, $\beta$, the dealer primitives and the class bounds '
     r'$\mu$, $\nu$, $\delta_1$, $W_{\min}$, $\bar W$, $\mathfrak{m}$ and $\bar r$, has '
     r'$\lvert\hat S^*_\theta - S^*_\theta\rvert \le C(\log T)^5 T^{-h(D_\theta)/2}$ with probability at least '
     r'$1 - \beta$ for $T \ge T_0$.',
     r'`error_record_two_stage_on_equilibrium` and `price_record_two_stage_on_equilibrium`: there are coefficients, a window '
     r'constant $C_\tau > 0$ and $J > 0$, fixed before $n$ and the population, such that for all large $n$ and every '
     r'population of rows 2--7 the probability that the estimator has no value or errs by more than '
     r'$J(\log n)^5 n^{-h(R)/2}$ is at most $\beta$.',
     r'The estimator is the one constructed in [[SEC]] (`twoStageCut`): the pilot root, the window of half-width '
     r'$C_\tau(\log n)^4n^{-\gamma/2}$ tested for inclusion in the search interval, a grid of mesh at most $1/n$, linear '
     r"interpolation (`gridInterp_cell`), the largest root on the window, and the output $1 - \theta\hat S_M(1)Q(\hat D_\theta)$. "
     r'The division by $\hat\kappa^*$ cancels, and Lean leaves it out. The coefficients come from Lemma~B, which proves that '
     r'they exist, in Lean and on paper. Lean returns no value where the paper uses a fallback and counts that event as an '
     r'error. The earlier statements with a one-stage estimator (`error_record_exact_rate_harmonic`, '
     r'`price_record_exact_rate_harmonic`) are kept.'),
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
    r'Two steps of the proof in [[SEC]] that the Lean proof does not use: the duality equality [[EQ]] and Lemma~B '
    r'at non-real points.',
    r"Kakutani's theorem (row 20).",
    r'The numerical implementation of the estimators (row 10), which is tested, not formalized.',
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
         11: 'eleven', 12: 'twelve', 13: 'thirteen', 14: 'fourteen', 21: 'twenty-one'}
    assert c['reading'] == c['other'] == 0 and c['narrower'] == 1
    return (r'Each of the %s printed items has a Lean counterpart. %s agree as stated. In %s the Lean statement is '
            r'wider: it assumes less or proves more. In one, row~2, it is narrower: it covers populations with finitely many '
            r'groups only. A row counts as agreeing when the Lean statement adds only a hypothesis that the model implies '
            r'(row 13).' % (w[len(ROWS)], w[c['same']].capitalize(), w[c['wider']]))


def tex_section():
    """The section of the Technical Appendix (placed before its reference list)."""
    names = audited_names()
    assert len(names) == 46, len(names)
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
        r'for that theorem. On 12~December 2026 every row of Table~\ref{tab:thm74audit} was matched again, against '
        r'statements added on that date, which start from the equilibrium process and use the two-stage estimator of the paper '
        r'(\nolinkurl{PublicationRevision82.lean} to \nolinkurl{PublicationRevision84.lean}). The audit was run with an AI tool; it is not independent review. It has two parts.',
        '',
        r'\paragraph{Axioms.} The file \nolinkurl{PublicationRevisionTheorem74Audit.lean} names the ' + str(len(names)) + r' declarations of '
        r'that row and prints the axioms each one depends on, through everything it uses. Each depends only on '
        r'\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and none uses \texttt{sorry}. The file '
        r'does not compile if a name is missing or if any declaration depends on another axiom. It is compiled with '
        r'the other revision files. Table~\ref{tab:thm74audit} also cites seven supporting theorems that are not in that '
        r'row: ' + ', '.join(_tt(x) for x in ('dealer_impact_rationalization', 'population_innovation_variance_band',
                                               'search_floor_exponent_mono', 'gridInterp_cell', 'shift_and_balance_measure',
                                               'effective_pair_two_moment')) + r' and ' + _tt('band_pair_alternatives')
        + r'; a check of every theorem of the revision modules covers their axioms '
        r'(\nolinkurl{PublicationRevisionClosureAudit.lean}; one by one in the files \nolinkurl{PublicationRevision80Axioms.lean} '
        r'and \nolinkurl{PublicationRevision83Axioms.lean} for the last four). The other names the table cites are definitions '
        r'that the statements use.',
        '',
        r'\paragraph{Hypotheses.} Table~\ref{tab:thm74audit} matches each hypothesis and each conclusion of the printed '
        r'statement to the Lean hypothesis or conclusion that stands for it. The Lean statements are: ' + stmts + '. '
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
        'File: `PublicationRevisionTheorem74Audit.lean`. It states and proves no theorem. It names the 46 Lean',
        'declarations that the claims register (Technical Appendix, %s, row of Theorem 7.4) cites, prints the' % _number('REG'),
        'axioms each one depends on, and fails to compile if a name is missing or if any of them depends on an axiom',
        'other than `propext`, `Classical.choice` and `Quot.sound`. The audit was made on 4 December 2026 with an AI',
        'tool and extended on 5 and 6 December 2026. On 12 December 2026 every row was matched again, against statements',
        'added on that date, which start from the equilibrium process and use the two-stage estimator of the paper. It is',
        'not independent review.',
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
        'The four statements are in `PublicationRevision84.lean`. They rest on the laws of the records',
        '(`PublicationRevision82.lean`), the two-stage estimator (`PublicationRevision83.lean`), the price rate',
        '(`PublicationRevision34.lean`, `PublicationRevision79.lean`) and the lower bound (`PublicationRevision80.lean`).',
        'The printed statement is Theorem 7.4 of the main text, which keeps the setting of Theorem 7.3(iv).',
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
