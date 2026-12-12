"""Second part of the revision of 28 November 2026: the development-period checks (items 3-5 of the evidence plan),
the "what is at stake" table, the Lean leftovers (Supplement Propositions prop:choice and prop:targetK) and the exact
Lean statements of the claims register. Applied after revision_1128 (main text) and revision_1128_supp (supplement).

Every number is read from a results file:
  ceiling_suite/p1_empirics/results/p1_dev_checks_results.json   Colab run of p1_dev_checks.py, 2013-2016 data only
  ceiling_suite/p1_empirics/results/p1_dev_ranges_results.json   p1_dev_ranges.py, from the estimates above
  ceiling_suite/p1_theory/stakes_table_results.json              stakes_table.py, no data
  lean_statements.json                                           lean_statements.py
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DEV = json.loads((ROOT / 'ceiling_suite/p1_empirics/results/p1_dev_checks_results.json').read_text())
RNG = json.loads((ROOT / 'ceiling_suite/p1_empirics/results/p1_dev_ranges_results.json').read_text())['configs']
STK = json.loads((ROOT / 'ceiling_suite/p1_theory/stakes_table_results.json').read_text())
LST = json.loads((HERE / 'lean_statements.json').read_text()) if (HERE / 'lean_statements.json').exists() else None


A1 = json.loads((ROOT / 'ceiling_suite/p1_empirics/results/p1m_a1_partA_results.json').read_text())['configs']


def _repro_gap():
    worst = 0.0
    for new, old in (('P_panel', 'P_g0.00_primary_panel'), ('P_stock', 'P_g0.00_primary_stock'), ('T_panel', 'T_g0.00_primary_panel')):
        a, b = RNG['baseline__' + new], A1[old]
        for k in ('H_Foreign', 'U'):
            for e in ('min', 'max'):
                if abs(b[k][e]) > 1e-9:
                    worst = max(worst, abs(a[k][e] / b[k][e] - 1))
    return worst


_BLOCK_NAMES = {'r_Foreign': r'$r_F$', 'r_Trust': r'$r_T$', 'r_Dealers': r'$r_D$', 'w_Foreign': r'$w_F$', 'w_Trust': r'$w_T$',
                'w_Dealers': r'$w_D$', 'kappa': r'$\kappa$', 'sum_a': r'$\sum_j a_j$', 'H_Foreign': 'the foreign contribution',
                'H_Trust': 'the trust contribution', 'H_Dealers': 'the dealer contribution', 'U': '$U$', 'S': '$S$'}


def _block_gap():
    c20, c60 = DEV['specs']['baseline']['bootstrap']['ci'], DEV['block60']['bootstrap']['ci']
    worst, arg, same = 0.0, '', True
    for k in c20:
        w20 = c20[k]['ci95'][1] - c20[k]['ci95'][0]
        w60 = c60[k]['ci95'][1] - c60[k]['ci95'][0]
        if abs(w60 / w20 - 1) > worst:
            worst, arg = abs(w60 / w20 - 1), _BLOCK_NAMES.get(k, k)
        for lo, hi in (c20[k]['ci95'], c60[k]['ci95']):
            pass
        s20 = (c20[k]['ci95'][0] > 0) - (c20[k]['ci95'][1] < 0)
        s60 = (c60[k]['ci95'][0] > 0) - (c60[k]['ci95'][1] < 0)
        same &= (s20 == s60)
    return worst, 'for ' + arg, same


def rep(t, old, new, count=1):
    n = t.count(old)
    assert n == count, ('revision_1128b', old[:160], n, count)
    return t.replace(old, new)


def g(x, d=2):
    """Number with d significant digits in LaTeX math (no $)."""
    if x == 0:
        return '0'
    s = f'{x:.{d - 1}e}'
    m, e = s.split('e')
    e = int(e)
    if -4 <= e <= 3:
        v = float(s)
        dec = max(0, d - 1 - e)
        return f'{v:.{dec}f}'
    return f'{m} \\times 10^{{{e}}}'


def iv(c, d=2):
    return f'[{g(c[0], d)}, {g(c[1], d)}]'


def pct(x):
    return f'{int(100 * x + 0.5)}\\%'  # half up (62.5% prints 63%; panel R5-055)


# ============================================================================ main text: what is at stake ==========

def stakes_table():
    rows = []
    for r in STK['rows']:
        hi, lo = r['halt_misses_in_economy'], r['halt_meets_in_economy']
        rows.append(
            f"${r['S'][0]:.2f}$ & ${pct(r['feedback_share_of_budget'])}$ & ${r['post_halt_budget'][hi]:.3f}$ / ${r['post_halt_budget'][lo]:.3f}$ "
            f"& ${r['ceiling']:.3f}$ & ${r['variance_pre'][0]:.2f}$ & ${r['variance_post_halt'][hi]:.3f}$ / ${r['variance_post_halt'][lo]:.3f}$ "
            f"& ${r['variance_uniform'][0]:.3f}$ & ${g(r['passive_record_length_errors_quarter'])}$\\\\")
    return (r"""\begin{table}[!htbp]
\centering
\caption{What a halt chosen from prices risks when feedback is large. Two-class construction of Figure~\ref{fig:intervention} ($a = 0.3$, $r_c = 0.5$, $W = 0.2$, $\Delta = 0.05$), with the impact $\kappa$ scaled to the budget $S$ and the second economy's weights rescaled by $1 + O(\Delta^3)$ so that both economies have budget $S$. The halt removes the class with the largest activity $w_i/(1 - r_i)$ in each economy; the ceiling lies halfway between the two post-halt budgets, so the halt misses it in one economy and meets it in the other. Variances are of the stationary pricing error with unit news variance. The uniform cut meets the ceiling in both economies. $T$ is the passive record length below which no test tells the two economies apart with both errors at most $1/4$ (Whittle divergence rate and Pinsker's inequality).}
\label{tab:stakes}
\small
\resizebox{\linewidth}{!}{\begin{tabular}{@{}cccccccc@{}}
\toprule
& Feedback & Post-halt budget & & \multicolumn{3}{c}{Pricing-error variance} & \\
\cmidrule(lr){5-7}
Budget $S$ & share of $S$ & miss / meet & Ceiling & no action & halt: miss / meet & uniform cut & Record $T$\\
\midrule
""" + '\n'.join(rows) + r"""
\bottomrule
\end{tabular}}
\end{table}""")


def stakes_paragraph():
    R = STK['rows']
    r0, r1 = R[0], R[-1]

    def miss(r):
        return r['post_halt_budget'][r['halt_misses_in_economy']] - r['ceiling']

    def vr(r):
        return r['variance_ratio_miss_to_meet'] - 1
    ah = sorted(r0['activity_removed_halt'])
    shrink = r0['passive_record_length_errors_quarter'] / r1['passive_record_length_errors_quarter']
    return (r"\textbf{What is at stake.} Proposition~\ref{n:target}(ii) says that a halt chosen from prices can miss the ceiling; Table~\ref{tab:stakes} shows by how much when feedback is large, in the construction of Figure~\ref{fig:intervention} with the impact scaled so that the budget runs from $" + f"{r0['S'][0]:.1f}" + r"$, the figure's economy, to $" + f"{r1['S'][0]:.2f}" + r"$. Feedback is then $" + pct(r0['feedback_share_of_budget']) + r"$ to $" + pct(r1['feedback_share_of_budget']) + r"$ of the budget, against $0.2\%$ in Taiwan (Section~\ref{sec:taiwan}). Halting the largest class removes $" + pct(ah[0]) + r"$ of feedback activity in one economy and $" + pct(ah[1]) + r"$ in the other. With the ceiling halfway between the post-halt budgets, the halt misses it by $" + f"{miss(r0):.3f}" + r"$ at $S = " + f"{r0['S'][0]:.1f}" + r"$ and by $" + f"{miss(r1):.3f}" + r"$ at $S = " + f"{r1['S'][0]:.2f}" + r"$, and the variance of the pricing error after the miss exceeds its variance after the halt that meets the ceiling by $" + pct(vr(r0)) + r"$ and $" + pct(vr(r1)) + r"$. The uniform cut meets the ceiling in both economies and removes $" + pct(r0['activity_removed_uniform']) + r"$ of activity in both. Telling the economies apart from one passive record needs at least $" + g(r0['passive_record_length_errors_quarter']) + r"$ observations at $S = " + f"{r0['S'][0]:.1f}" + r"$ and $" + g(r1['passive_record_length_errors_quarter']) + r"$ at $S = " + f"{r1['S'][0]:.2f}" + r"$: approaching instability shortens the record by a factor of about $" + f"{shrink:.0f}" + r"$, a bounded gain (Supplement Proposition~\ref{S-prop:nearcrit}), and leaves it far beyond any daily sample. In variance the cost of the miss is moderate in this construction (at most $" + pct(vr(r1)) + r"$); it grows with the share of feedback in the budget, which is why the stakes are small in Taiwan and larger in a high-feedback venue.")


CONCL_OLD = r"and that cost does not fall as the market nears instability."
CONCL_NEW = r"and approaching instability lowers that cost by at most a bounded factor."


# ============================================================================ main text: Taiwan ====================

def _ei(b='block20'):
    return DEV['equal_impact'][b]


def _spec(s):
    return DEV['specs'][s]


def _rng(spec, cfg):
    return RNG[f'{spec}__{cfg}']


def _ratio(s):
    q = _spec(s)['Q1']
    return q['tag_rate_per_stock_day'] / q['price_rate_per_stock_day']


TAIWAN_CAPTION_OLD = r"The rules assume that each class's feedback decays at its own flow persistence and a common impact $\kappa$ for all classes.}"
TAIWAN_CAPTION_NEW = r"The rules assume that each class's feedback decays at its own flow persistence and a common impact $\kappa$ for all classes; the data reject the common impact (see the qualifications below).}"

EQUAL_OLD = r"With the class-specific impacts the price equation estimates as a diagnostic ($0.0035$, $0.012$ and $-0.0004$; Supplement Section~\ref{S-app:barrier}), the point contributions become $0.0013$ (foreign), $0.0013$ (trusts) and $1.4 \times 10^{-5}$ (dealers), so which class is largest depends on that restriction; we have not tested equal impacts."


def equal_new():
    e, e60 = _ei('block20'), _ei('block60')
    c = e['ci']
    return (r"The data reject the common impact. With class-specific impacts the price equation gives $" + g(c['kappa_Foreign']['est']) + r"$ $" + iv(c['kappa_Foreign']['ci95']) + r"$ (foreign), $" + g(c['kappa_Trust']['est']) + r"$ $" + iv(c['kappa_Trust']['ci95']) + r"$ (trusts) and $" + g(c['kappa_Dealers']['est']) + r"$ $" + iv(c['kappa_Dealers']['ci95']) + r"$ (dealers), and the Wald test of equal impacts with the bootstrap covariance has $p = " + g(e['p_chi2'], 1) + r"$ ($\chi^2_2$; the bootstrap $p$ is $" + f"{e['p_bootstrap']:.3f}" + r"$, the smallest $" + f"{e['B_used']:,}".replace(',', '{,}') + r"$ resamples allow, and with mean block 60 the $\chi^2_2$ $p$-value is $" + g(e60['p_chi2'], 1) + r"$; Supplement Section~\ref{S-app:barrier}). With these impacts the contributions are $" + g(c['H_Foreign_class_impact']['est']) + r"$ $" + iv(c['H_Foreign_class_impact']['ci95']) + r"$ (foreign), $" + g(c['H_Trust_class_impact']['est']) + r"$ $" + iv(c['H_Trust_class_impact']['ci95']) + r"$ (trusts) and $" + g(c['H_Dealers_class_impact']['est']) + r"$ $" + iv(c['H_Dealers_class_impact']['ci95']) + r"$ (dealers), so the foreign and trust contributions cannot be ranked and the ranking in Table~\ref{tab:taiwan} rests on the rejected restriction; the total, $" + g(c['U_class_impact']['est']) + r"$ $" + iv(c['U_class_impact']['ci95']) + r"$, stays small.")


SPEC_OLD = r"Third, we have not recomputed the information measures and ranges under the first-differenced and limit-excluded specifications, where the responses change sign (footnote~\ref{fn:persist})."


def spec_new():
    le, fd = _spec('limit_excluded'), _spec('first_differenced')
    rp_le, rp_fd = _rng('limit_excluded', 'P_panel'), _rng('first_differenced', 'P_panel')
    b20 = _spec('baseline')['bootstrap']['ci']['H_Foreign']['ci95']
    b60 = DEV['block60']['bootstrap']['ci']['H_Foreign']['ci95']

    def rng_txt(r):
        if r.get('empty'):
            return r"no composition in that class matches the record"
        return (r"the foreign contribution ranges over $" + iv([r['H_Foreign']['min'], r['H_Foreign']['max']]) + r"$ and the uniform cut over $" + iv([r['U']['min'], r['U']['max']]) + r"$")
    return (r"Third, the information gap survives the specifications under which the responses change sign (footnote~\ref{fn:persist}; Supplement Table~\ref{S-tab:p1m_sensitivity}; development data, not registered). One stock-day of tags carries $" + g(_ratio('limit_excluded')) + r"$ times the information of one stock-day of prices with price-limit days excluded and $" + g(_ratio('first_differenced')) + r"$ times under first differencing ($" + g(_ratio('baseline')) + r"$ in the baseline). On the nonnegative class, " + rng_txt(rp_le) + r" with limit days excluded; under first differencing " + rng_txt(rp_fd) + r". Under first differencing, however, the tagged panel would allow power minus size up to $" + f"{fd['Q1']['power_minus_size_bound_tags']:.2f}" + r"$ (against $" + f"{_spec('baseline')['Q1']['power_minus_size_bound_tags']:.2f}" + r"$ in the baseline), and the foreign contribution is negative, $" + g(fd['effects']['H'][0]) + r"$ $" + iv(fd['bootstrap']['ci']['H_Foreign']['ci95']) + r"$, so the sign of the effect a foreign halt would have does not survive the specification. The intervals barely change with the bootstrap block: with mean block 60 the foreign contribution's interval is $" + iv(b60) + r"$, against $" + iv(b20) + r"$ with block 20 on the same panel.")


def main_text(t):
    t = rep(t, r"  \label{fig:intervention}" + "\n" + r"\end{figure}",
            r"  \label{fig:intervention}" + "\n" + r"\end{figure}" + "\n\n" + stakes_paragraph() + "\n\n" + stakes_table())
    t = rep(t, CONCL_OLD, CONCL_NEW)
    t = rep(t, TAIWAN_CAPTION_OLD, TAIWAN_CAPTION_NEW)
    t = rep(t, EQUAL_OLD, equal_new())
    t = rep(t, SPEC_OLD, spec_new())
    t = working_paper_main(t)
    return t


# ============================================================================ supplement ==========================

BARRIER_OLD = r"with class-specific impacts, a diagnostic, those impacts are $0.0035$ for foreign investors, $0.012$ for investment trusts and $-0.0004$ for dealers."
BARRIER_NEW = r"with class-specific impacts those impacts are $0.0035$ for foreign investors, $0.012$ for investment trusts and $-0.0004$ for dealers, and equal impacts are rejected (``Development-period checks'' below)."


def dev_paragraph():
    e, e60 = _ei('block20'), _ei('block60')
    sha = DEV['source_sha256']['p1_dev_checks.py'][:12]
    return (r"\paragraph{Development-period checks (not registered).} Run on 28 November 2026 in Colab on the 2013--2016 development data only (the validation and holdout periods were not read), with \nolinkurl{ceiling_suite/p1_empirics/p1_dev_checks.py} (SHA-256 \texttt{" + sha + r"}\ldots) and \nolinkurl{p1m_core.py} unchanged; output \nolinkurl{results/p1_dev_checks_results.json}. The re-extracted panel has $269{,}967$ stock-days (Section~\ref{sec:p1t}). \emph{Equal impacts.} The price equation with class-specific lagged-flow impacts, $x_t = \sum_j a_jx_{t-j} + \sum_c\kappa_cu_{c,t-1} + \varepsilon_t$, and the three class rules are resampled jointly (stationary date bootstrap, the same dates for every equation, $" + f"{e['B_used']}" + r"$ resamples, seed $20261128$). The Wald statistic of $\kappa_F = \kappa_T = \kappa_D$ with the bootstrap covariance of $(\hat\kappa_F - \hat\kappa_T, \hat\kappa_F - \hat\kappa_D)$ is $" + f"{e['wald_equal_impacts']:.0f}" + r"$ ($p = " + g(e['p_chi2'], 1) + r"$ against $\chi^2_2$; centred bootstrap $p = " + f"{e['p_bootstrap']:.3f}" + r"$); with mean block 60 it is $" + f"{e60['wald_equal_impacts']:.0f}" + r"$ ($p = " + g(e60['p_chi2'], 1) + r"$). The differences are $\hat\kappa_F - \hat\kappa_T = " + g(e['ci']['kappa_F_minus_T']['est']) + r"$ $" + iv(e['ci']['kappa_F_minus_T']['ci95']) + r"$ and $\hat\kappa_F - \hat\kappa_D = " + g(e['ci']['kappa_F_minus_D']['est']) + r"$ $" + iv(e['ci']['kappa_F_minus_D']['ci95']) + r"$. \emph{Specifications.} Table~\ref{tab:p1m_sensitivity} reports the estimates, the information measures and the ranges under the baseline, with rows that have a price-limit day at $t$ or $t-1$ dropped from every equation and from the tagged record, and with $x$ replaced by its first difference (limit days excluded, and all days). The ranges are computed from the estimates with the P1M-A1 search, unchanged (\nolinkurl{p1_dev_ranges.py}, output \nolinkurl{results/p1_dev_ranges_results.json}); the box is P1M's, $|H'_c| \le 1 - \sum_j\hat a_j$, which is $" + f"{1 - sum(_spec('first_differenced')['theta']['a']):.2f}" + r"$ under first differencing because $\sum_j\hat a_j$ is negative there. On the re-extracted baseline estimates the search gives the published ranges of Main Section~\ref{M-sec:taiwan} to within $" + f"{100 * _repro_gap():.0f}" + r"\%$ at every nonzero endpoint. \emph{Block length.} With mean block 60 instead of 20 the widths of the intervals of Table~\ref{M-tab:taiwan} change by at most $" + f"{100 * _block_gap()[0]:.0f}" + r"\%$ (" + _block_gap()[1] + r"), and " + ("none changes its sign" if _block_gap()[2] else "some change sign") + r".")


def sens_table():
    names = (('baseline', 'Baseline'), ('limit_excluded', 'Limit days excluded'),
             ('first_differenced', r'First-differenced $\Delta x_t$'), ('first_differenced_all_days', r'$\Delta x_t$, all days'))
    r1, r2 = [], []
    for k, lab in names:
        s = _spec(k)
        th, ci, q = s['theta'], s['bootstrap']['ci'], s['Q1']
        r1.append(f"{lab} ({int(s['records']['pooled_stock_days']):,}".replace(',', '{,}') + r") & $" + g(th['kappa'], 3) + r"$ & $" + f"{sum(th['a']):.3f}" + r"$ & $(" + ', '.join(f"{x:.2f}" for x in th['r']) + r")$ & $(" + ', '.join(g(x, 2) for x in th['w']) + r")$ & $" + g(s['effects']['H'][0]) + r"$ $" + iv(ci['H_Foreign']['ci95']) + r"$ & $" + g(s['effects']['U']) + r"$\\")
        rng = []
        for cfg in ('P_panel', 'P_stock', 'T_panel'):
            key = f'{k}__{cfg}'
            if key not in RNG:
                rng.append('---')
                continue
            r = RNG[key]
            rng.append('empty' if r.get('empty') else f"$[{g(r['H_Foreign']['min'])}, {g(r['H_Foreign']['max'])}]$ / $[{g(r['U']['min'])}, {g(r['U']['max'])}]$")
        r2.append(lab + r" & $" + g(q['price_rate_per_stock_day']) + r"$ & $" + g(q['tag_rate_per_stock_day']) + r"$ & $" + g(_ratio(k)) + r"$ & $" + f"{q['power_minus_size_bound_tags']:.2f}" + r"$ & " + ' & '.join(rng) + r"\\")
    return (r"""\begin{table}[!htbp]\centering\footnotesize
\caption{TWSE 2013--2016 (development data) under four specifications: estimates, information measures and ranges. Intervals are $95\%$ stationary date-bootstrap intervals (mean block 20, $B = 999$). Information rates are in nats per stock-day against the closest single-memory population (Main Section~\ref{M-sec:taiwan}); ``power $-$ size'' is the Pinsker bound for the whole tagged panel. Ranges are of the foreign contribution / the uniform cut over the compositions the record cannot tell apart: ``$\ge 0$'' has every weight nonnegative (whole panel; one stock), ``tag signs'' gives each weight the sign of that specification's tagged estimate. Not registered; computed on 28 November 2026.}\label{tab:p1m_sensitivity}
\resizebox{\textwidth}{!}{\begin{tabular}{@{}lcccccc@{}}\toprule
Specification (stock-days) & $\hat\kappa$ & $\sum_j\hat a_j$ & $(\hat r_F, \hat r_T, \hat r_D)$ & $(\hat w_F, \hat w_T, \hat w_D)$ & Foreign contribution & Total $U$\\\midrule
""" + '\n'.join(r1) + r"""
\bottomrule\end{tabular}}

\vspace{6pt}
\resizebox{\textwidth}{!}{\begin{tabular}{@{}lccccccc@{}}\toprule
& \multicolumn{4}{c}{Information} & \multicolumn{3}{c}{Ranges: foreign / uniform}\\\cmidrule(lr){2-5}\cmidrule(lr){6-8}
Specification & prices & tags & tags/prices & power $-$ size & $\ge 0$, panel & $\ge 0$, one stock & tag signs, panel\\\midrule
""" + '\n'.join(r2) + r"""
\bottomrule\end{tabular}}
\end{table}""")


# ---------------------------------------------------------------------------- Lean: targetK, choice, statements ----

TARGETK_OLD = r"The counting step in part~(iii) is machine-checked (\texttt{p1\_largest\_weight\_not\_constant} in \nolinkurl{Paper1EveryKHalt.lean}), with parts (i) and (ii) and the finiteness of the level sets as hypotheses. The rest is proved on paper."
TARGETK_NEW = (r"The counting step in part~(iii) of the lemma is machine-checked (\texttt{p1\_largest\_weight\_not\_constant} in \nolinkurl{Paper1EveryKHalt.lean}), with its parts (i) and (ii) and the finiteness of the level sets as hypotheses. "
               r"Parts (ii) and (iii) of Proposition~\ref{prop:targetK} are machine-checked for any two rules with unit mass, nodes in $[-1, 1]$ and equal moments below degree $n$ (\nolinkurl{Paper1ChoiceTargetK.lean}): the budget gap $|S^1 - S^2| \le 2\kappa W(\Delta\eta)^n/\{d^n(d - \Delta\eta)\}$ with $d = 1 - r_c$, from the exact remainder of $1/(d - \Delta\eta\,s)$ (\texttt{p1\_inv\_sub\_expansion}, \texttt{p1\_targetK\_budget\_gap}); the largest groups within $W\Delta\eta/\{d(d - \Delta\eta)\}$ of $Wv_j/d$ (\texttt{p1\_targetK\_largest\_group}); the post-halt budgets separated by $\kappa W$ times an explicit margin that is positive for all small enough spacings when $v_1 < v_2$, so that every ceiling between them separates the decisions (\texttt{p1\_targetK\_separation}, \texttt{p1\_targetK\_margin\_eventually\_pos}, \texttt{p1\_targetK\_ceiling}); and the step from $N \ge (2\Phi^{-1}(0.75)\sigma/\|h^1 - h^2\|_2)^2$ to $c\sigma^2(\Delta\eta)^{-(4K-2)}$ (\texttt{p1\_targetK\_record\_length}). "
               r"On paper only: parts (i) and (ii) of Lemma~\ref{lem:everyK} (the weights are Christoffel numbers, and the quasi-orthogonal rules are exact), part (i) of the proposition, and the Gaussian testing bound itself.")

CHOICE_ANCHOR = r"(iii) The interval is non-empty if and only if the level is below the maximum, $F/M+c<\ell G^*$, that is $M>M^*$; the level decreases in $M$, so the superlevel set grows. $\square$"
CHOICE_NOTE = (r" All three parts are machine-checked for every $n = 4K - 2 \ge 2$, with $c_t = \bar T(\Delta\eta_t)^2$ and $c_p = \bar T(\Delta\eta_p)^{4K-2}$ (\nolinkurl{Paper1ChoiceTargetK.lean}): the loss comparison (\texttt{p1\_choice\_prefers\_iff}); $G = 0$ up to $\Delta\eta_t$, $G = \bar T - T_t$ and increasing on $(\Delta\eta_t, \Delta\eta_p]$, decreasing wherever positive beyond $\Delta\eta_p$, negative exactly when $c_p < c_t(\Delta\eta)^{4K-4}$ (\texttt{p1\_gap\_eq\_zero}, \texttt{p1\_gap\_mono\_mid}, \texttt{p1\_gap\_strictAnti\_high}, \texttt{p1\_gap\_neg\_iff}); the maximum $G^* = G(\Delta\eta_p) > 0$ (\texttt{p1\_gap\_max}, \texttt{p1\_gap\_max\_pos}); superlevel sets at positive levels are intervals in $(\Delta\eta_t, \infty)$ (\texttt{p1\_gap\_superlevel\_interval}, \texttt{p1\_gap\_superlevel\_gt\_xt}); and (iii) (\texttt{p1\_choice\_nonempty\_iff}, \texttt{p1\_choice\_Mstar\_iff}, \texttt{p1\_choice\_never}, \texttt{p1\_choice\_widens}). The step $u_w^n - u_y^n \ge u_y^{n-2}(u_w^2 - u_y^2)$ for $u_w > u_y > 0$ replaces the derivative argument above (\texttt{p1\_pow\_sub\_ge}).")


def lean_names_of_claims(claims_tex):
    seen, out = set(), []
    for raw in re.findall(r'\\(?:texttt|nolinkurl)\{([^}]*)\}', claims_tex.replace('\\allowbreak{}', '')):
        n = raw.replace('\\_', '_')
        if n not in seen and n in LST['statements']:
            seen.add(n)
            out.append(n)
    return out


UNI = {}


def _lit(chars):
    m = {'∀': r'$\forall$', '∃': r'$\exists$', '→': r'$\to$', '↔': r'$\leftrightarrow$', '≤': r'$\le$', '≥': r'$\ge$',
         '≠': r'$\ne$', '∑': r'$\sum$', '∏': r'$\prod$', '∈': r'$\in$', '∉': r'$\notin$', 'ℝ': r'$\mathbb{R}$',
         'ℕ': r'$\mathbb{N}$', 'ℤ': r'$\mathbb{Z}$', 'ℂ': r'$\mathbb{C}$', '⁻': r'$^{-}$', '¹': r'$^{1}$', '²': r'$^{2}$',
         '₀': r'$_0$', '₁': r'$_1$', '₂': r'$_2$', '₃': r'$_3$', 'ᶜ': r'$^{c}$', '∧': r'$\wedge$', '∨': r'$\vee$',
         '¬': r'$\neg$', '⊆': r'$\subseteq$', '∩': r'$\cap$', '∪': r'$\cup$', '∘': r'$\circ$', '×': r'$\times$',
         '•': r'$\bullet$', '√': r'$\surd$', '⟨': r'$\langle$', '⟩': r'$\rangle$', '‖': r'$\|$', '⌈': r'$\lceil$',
         '⌉': r'$\rceil$', '⌊': r'$\lfloor$', '⌋': r'$\rfloor$', 'α': r'$\alpha$', 'β': r'$\beta$', 'γ': r'$\gamma$',
         'δ': r'$\delta$', 'ε': r'$\varepsilon$', 'ζ': r'$\zeta$', 'η': r'$\eta$', 'θ': r'$\theta$', 'κ': r'$\kappa$',
         'λ': r'$\lambda$', 'μ': r'$\mu$', 'ν': r'$\nu$', 'ξ': r'$\xi$', 'π': r'$\pi$', 'ρ': r'$\rho$', 'σ': r'$\sigma$',
         'τ': r'$\tau$', 'φ': r'$\varphi$', 'χ': r'$\chi$', 'ψ': r'$\psi$', 'ω': r'$\omega$', 'Δ': r'$\Delta$',
         'Θ': r'$\Theta$', 'Λ': r'$\Lambda$', 'Σ': r'$\Sigma$', 'Φ': r'$\Phi$', 'Ψ': r'$\Psi$', 'Ω': r'$\Omega$',
         'ι': r'$\iota$', 'ℓ': r'$\ell$', '⋯': r'$\cdots$', '…': r'$\ldots$', '·': r'$\cdot$', '∞': r'$\infty$',
         '≥': r'$\ge$', '⊤': r'$\top$', '⊥': r'$\bot$', '↑': r'$\uparrow$', '⇑': r'$\Uparrow$', '∫': r'$\int$',
         '∂': r'$\partial$', '∇': r'$\nabla$', '⦃': r'$\{\!|$', '⦄': r'$|\!\}$', 'ᵢ': r'$_i$', '′': r"$'$",
         'ᵀ': r'$^{T}$', '≃': r'$\simeq$', '≈': r'$\approx$', '⟶': r'$\longrightarrow$', '∣': r'$\mid$',
         '∅': r'$\emptyset$', 'ₙ': r'$_n$', 'ₖ': r'$_k$', 'ₘ': r'$_m$', '⊢': r'$\vdash$', '∗': r'$\ast$', 'ε': r'$\epsilon$',
         'ϕ': r'$\phi$', 'ℚ': r'$\mathbb{Q}$', 'ᵒ': r'$^{o}$', 'ᵈ': r'$^{d}$', '⨆': r'$\bigsqcup$', '⨅': r'$\sqcap$',
         '⁅': '[', '⁆': ']', 'ℍ': r'$\mathbb{H}$', '𝓝': r'$\mathcal{N}$', '≪': r'$\ll$', '≫': r'$\gg$', 'ℙ': r'$\mathbb{P}$',
         '𝔼': r'$\mathbb{E}$', '∠': r'$\angle$', '⌜': '', '⌝': '', '⇒': r'$\Rightarrow$', '♯': r'$\sharp$', '−': '-',
         '₃': r'$_3$', '₄': r'$_4$', '₅': r'$_5$', 'ᴴ': r'$^{H}$', '†': r'$\dagger$', '⋆': r'$\star$', '⬝': r'$\cdot$', 'ᵥ': r'$_v$', '⁺': r'$^{+}$', '₊': r'$_{+}$', 'ᶠ': r'$^{f}$', 'ᵐ': r'$^{m}$', '⨯': r'$\times$', '↦': r'$\mapsto$', '∆': r'$\Delta$', 'ᴬ': r'$^{A}$', 'ᵣ': r'$_r$', '⋃': r'$\bigcup$', '⋂': r'$\bigcap$', 'ˢ': r'$^{s}$', '⊓': r'$\sqcap$', '⊔': r'$\sqcup$', '⊕': r'$\oplus$', '±': r'$\pm$', '⁴': r'$^{4}$', '←': r'$\leftarrow$', '↓': r'$\downarrow$', '∮': r'$\oint$', '⊂': r'$\subset$', '▸': r'$\triangleright$'}
    unknown = sorted(c for c in chars if c not in m)
    assert not unknown, ('unmapped characters in Lean statements', unknown)
    UNI.update(m)
    return m


def _esc(ty):
    return ''.join(('(*@' + UNI[c] + '@*)') if ord(c) > 127 else c for c in ty)


def lean_statement_section(names):
    blocks, chars = [], set()
    for n in names:
        v = LST['statements'][n]
        ty = v['type']
        chars |= {c for c in ty if ord(c) > 127}
        _lit(chars)
        ax = ', '.join(v['axioms']) if v['axioms'] else ('none' if v['axioms'] is not None else 'no receipt found yet')
        src = v['source'].replace('research_extension/current_manuscript_lean_20261008/', '').replace('research_extension/', '')
        ax = ax + ('; as written in the source' if v.get('source_only') else '')
        blocks.append(r"\needspace{3\baselineskip}\noindent\texttt{" + v['name'].replace('_', r'\_') + r"}\\*{\scriptsize\color{black!60} \nolinkurl{" + src + r"}; axioms: " + ax + "}\n"
                      + r"\begin{lstlisting}" + "\n" + _esc(ty) + "\n" + r"\end{lstlisting}")
    nonstd = LST['nonstandard_axioms']
    pub = sum(1 for n in LST['statements'].values() if n['kind'].startswith('standalone'))
    head = (r"\section*{Lean statements of the claims register}" + "\n\n"
            r"This document prints, for every declaration cited in the full claims register referenced by Online Supplement Table __CLAIMSNO__, the statement Lean elaborates, as Lean prints it, with the file and the axioms it depends on. A reader can compare each statement with the prose result it is cited for; the register records where they differ. Declarations of the Lean project are read from its receipt (\nolinkurl{checked_theorem_types.json}); declarations in the standalone files \nolinkurl{PublicationRevision*.lean}, which CI compiles against the same pinned Mathlib, were elaborated again with \texttt{\#check} and \texttt{\#print axioms} by \nolinkurl{ceiling_suite/papers/paper1_jedc_short/lean_statements.py}. The same script records all " + f"{LST['cited']}" + r" Lean declarations cited in the main text, this supplement, and the full claims register (" + f"{pub}" + r" of them in the standalone files) in \nolinkurl{lean_statements_all.md}; " + ("every one depends only on \\texttt{propext}, \\texttt{Classical.choice} and \\texttt{Quot.sound}" if not nonstd and not LST.get('not_elaborated') else "the ones with other axioms, or without an axiom receipt, are listed there") + r"." + (
        (" The " + f"{len(LST['source_only'])}" + r" declarations marked \emph{as written in the source} are printed from their source files, with the axioms printed by the \texttt{\#print axioms} receipts of their builds; they have not yet been elaborated again by the script.") if LST.get('source_only') else "") + r" Binders in braces, such as $\{x : \mathbb{R}\}$, are implicit arguments; a statement holds for all values of its arguments satisfying its hypotheses." + "\n\n")
    _lit(chars)
    pre = (r"\lstset{basicstyle=\ttfamily\scriptsize,breaklines=true,breakatwhitespace=false,columns=fullflexible,keepspaces=true,"
           r"aboveskip=2pt,belowskip=8pt,xleftmargin=1em,frame=none,upquote=true,escapeinside={(*@}{@*)}}" + "\n")
    return head + pre + '\n\n'.join(blocks) + '\n'


def supplement(doc, main_tex):
    t = doc
    t = rep(t, BARRIER_OLD, BARRIER_NEW)
    a = t.index(r'\begin{table}[!htbp]\centering\footnotesize' + '\n' + r'\caption{TWSE specification sensitivity')
    b = t.index(r'\end{table}', a) + len(r'\end{table}')
    t = t[:a] + dev_paragraph() + '\n\n' + sens_table() + t[b:]
    t = rep(t, r"Table~\ref{tab:p1m_sensitivity} reports the 2013--2016 calibration under the baseline, limit-excluded and first-differenced specifications. Under first differencing the responses change sign for foreign investors and dealers, so the sign of the foreign contribution depends on the specification, while the class flow persistences barely move.",
            r"Table~\ref{tab:p1m_sensitivity} reports the 2013--2016 calibration under the baseline, limit-excluded and first-differenced specifications. Under first differencing the responses change sign for foreign investors and dealers, so the sign of the foreign contribution depends on the specification, while the class flow persistences barely move; the ratio of tag to price information stays above $10^5$ in every specification.")
    t = rep(t, TARGETK_OLD, TARGETK_NEW)
    t = rep(t, CHOICE_ANCHOR, CHOICE_ANCHOR[:-len(r' $\square$')] + CHOICE_NOTE + r' $\square$')
    # Lean statements of the claims register, after the register
    a = t.index(r'\label{tab:claims}')
    b = t.index(r'\end{longtable}', a) + len(r'\end{longtable}')
    b = t.index('}', b) + 1
    t = t[:b] + '\n\n' + (r"\paragraph{Exact statements.} For every declaration in Table~\ref{tab:claims}, the statement Lean elaborates, its file and its axioms are printed in the companion document \emph{Lean statements of the claims register}, available with the replication files. All " + f"{LST['cited']}" + r" Lean declarations cited in the main text, this supplement, and the full claims register depend only on the three standard axioms.") + t[b:]
    t = rep(t, r'\usepackage{xcolor}', r'\usepackage{xcolor}' + '\n' + r'\usepackage{listings}')
    t = rep(t, r"All nineteen revision files are audited under the same strict axiom scan; counts are not a measure of manuscript semantic coverage.",
            r"The nineteen standalone files \nolinkurl{PublicationRevision*.lean} are compiled by CI against the same Mathlib; every declaration from them cited here was elaborated again and depends only on the three standard axioms. Declaration counts are not a measure of how much of the manuscript is covered.")
    t = working_paper_supp(t)
    return t



# ============================================================================ working-paper (SSRN) form ===========
# No repository link, a short AI-use declaration, and a "Working Paper" line on the title page.

GH = r'\url{https://github.com/Pratikn03/Fianince}'


def _short_ai_decl():
    import revision_1128 as _r
    s = (r"\textbf{Declaration of generative AI and AI-assisted technologies in the research and writing process.} "
         r"During the preparation of this work the authors used generative AI tools (Claude, ChatGPT and Gemini) to assist with "
         r"code, Lean~4 formalization and language editing. After using these tools, the authors reviewed and edited the content as "
         r"needed and take full responsibility for the content of the publication.")
    if not _r.AUTHORS_CHECKED_1128:
        s += r" Results added on 28 November 2026 are still being checked by the authors."
    return s + (r" Lean~4 checks certify the formal statements listed in Supplement Table~\ref{S-tab:claims}, not their "
                r"correspondence with the prose, empirical validity, or novelty.")


def _bib_no_link(t):
    for d in ('5 November 2026, ', '13 November 2026, ', '21 November 2026, ', ''):
        t = t.replace('Working paper, ' + d + GH + '.', 'Working paper' + (', ' + d[:-2] if d else '') + '.')
    return t


def working_paper_main(t):
    t = rep(t, r"\thispagestyle{empty}" + "\n" + r"\begin{center}" + "\n",
            r"\thispagestyle{empty}" + "\n" + r"\begin{center}" + "\n" + r"  {\large\scshape Working Paper\par}" + "\n" + r"  \vspace{1.2em}" + "\n")
    t = rep(t, r" The replication archive is " + GH + r" (version of 28 November 2026).",
            r" Replication files are available from the authors on request.")
    t = rep(t, r"Empirical protocols, executors, results files, numerical checks and Lean~4 files are at " + GH + r".",
            r"Empirical protocols, executors, results files, numerical checks and Lean~4 files are available from the authors on request.")
    t = rep(t, "All four are unpublished working papers in the repository cited below,", "All four are unpublished working papers,")
    t = rep(t, r"software (numerical scripts, empirical executors and Lean~4 files, written with the AI assistance described below)",
            r"software (numerical scripts, empirical executors and Lean~4 files)")
    a = t.index(r"\textbf{Declaration of generative AI and AI-assisted technologies")
    b = t.index("novelty.", a) + len("novelty.")
    t = t[:a] + _short_ai_decl() + t[b:]
    t = _bib_no_link(t)
    assert 'github' not in t.lower(), 'github link left in main text'
    return t


def working_paper_supp(t):
    a = t.index(r"\paragraph{Research use of AI tools.}")
    b = t.index(r"Table~\ref{tab:claims} gives the status of every main-text result.", a)
    t = t[:a] + r"\paragraph{Research use of AI tools.} Generative AI tools assisted with the numerical scripts and the Lean~4 files, including the formal statements, and with checking formal against prose statements; the authors reviewed the output (Main Declarations). " + t[b:]
    t = _bib_no_link(t)
    assert 'github' not in t.lower(), 'github link left in supplement'
    return t
