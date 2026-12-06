"""Fix 8 of the master plan of 4 December 2026: trading rules that respond to policy (the Lucas critique).

Adds Technical Appendix Section app:lucas (Proposition prop:lucas with its proof, a numerical check and the Lean
coverage), a row of Table tab:newlean, a row of the archive table lean_mapping_table.tex, and pointers in the
supplement and the main text. Every number is read from ceiling_suite/p1_theory/lucas_critique_results.json, which
lucas_critique_check.py writes; none is typed here. The Lean statements are in
research_extension/paper1_publication_revision/PublicationRevision74.lean.
"""
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
RES = THEORY / 'lucas_critique_results.json'

LEAN_NAMES = ('chargeScale_optimal', 'taxScale_optimal', 'prepolicy_scale', 'prepolicy_ratio_only',
              'charge_retention', 'charge_retention_realizable', 'tax_retention_realizable',
              'lucas_nonidentification', 'lucas_budget_any', 'knife_edge', 'uniform_cut_of_common_elasticity',
              'rigid_bound', 'rigid_bound_four', 'rigid_limit')


def load():
    return json.loads(RES.read_text())


def sci(x, n=2):
    if x == 0:
        return '0'
    m, e = f'{x:.{n - 1}e}'.split('e')
    return m if int(e) == 0 else rf'{m} \times 10^{{{int(e)}}}'


def lam_tex(lam):
    if lam == float('inf'):
        return r'\infty'
    e = round(math.log10(lam))
    return '1' if e == 0 else rf'10^{{{e}}}'


def pair(v, fmt):
    return '(' + ', '.join(format(x, fmt) for x in v) + ')'


def strings(d=None):
    """Every number of the section, as printed. Tests T8.1 and T8.2 compare these with a fresh run."""
    d = d or load()
    p, a8, b8, c = d['parameters'], d['T8_1'], d['T8_2'], d['part_c']
    eA, eB = b8['economies']['A'], b8['economies']['B']
    if b8['pre_policy_kl_rate'] != 0.0 or b8['pre_policy_kernel_difference'] != 0.0:
        raise SystemExit('lucas_1204: the two pre-policy laws are not identical')
    if a8['largest_at_infinity'] != 0.0 or not all(r['bound_holds'] for r in a8['rows']):
        raise SystemExit('lucas_1204: the rigid limit is not exact, or the bound fails')
    k = c['knife_edge']
    return {
        'a': f"{p['a']:g}", 'kappa': f"{p['kappa']:g}", 'sigma': f"{p['sigma']:g}", 'nu': f"{p['nu']:g}",
        'r': pair(p['r'], 'g'), 'q0': pair(p['q0'], 'g'), 'S0': f"{eA['budget_pre']:.1f}",
        'bA': pair(eA['b'], 'g'), 'bB': pair(eB['b'], 'g'),
        'phiA': pair(eA['retention'], '.3f'), 'phiB': pair(eB['retention'], '.3f'),
        'SA': f"{eA['budget_post']:.3f}", 'SB': f"{eB['budget_post']:.3f}", 'gap': f"{b8['budget_gap']:.3f}",
        'kl_post': f"{b8['post_policy_kl_rate']:.3f}",
        'bbar': pair(a8['bbar'], 'g'),
        'rows': [(lam_tex(r['lam']), sci(r['max_abs_phi_minus_1']), sci(r['bound_4nu_over_b']), sci(r['largest']))
                 for r in a8['rows']],
        'at13': sci(a8['largest_at_1e13']),
        'grid': ', '.join(f'{x:g}' for x in c['grid']), 'grid_n': str(len(c['grid']) ** 2),
        'grid_err': sci(c['largest_retention_error']),
        'Smin': f"{c['budget_min']:.2f}", 'Smax': f"{c['budget_max']:.2f}",
        'knife_b': pair(k['b'], '.3f'), 'theta': f"{k['theta']:g}", 'knife_S': f"{k['budget_post']:.3f}",
        'equal_b': pair(c['equal_b']['b'], 'g'), 'equal_phi': pair(c['equal_b']['retention'], '.3f'),
    }


def tt(name):
    return r'\texttt{' + name.replace('_', r'\_\allowbreak{}') + '}'


def tex_section():
    s = strings()
    rows = '\n'.join(rf'${lam}$ & ${phi}$ & ${bound}$ & ${big}$\\' for lam, phi, bound, big in s['rows'])
    return rf"""\section{{Trading rules that respond to policy}}\label{{app:lucas}}

\noindent The main text holds every group's rule $(q_i, r_i)$ fixed when a policy changes. Lucas (1976) objected to that step in general: a rule fitted under one policy need not survive another. This section lets each class choose its scale. The limits on what prices reveal get tighter, not looser. Before a policy, prices reveal the kernel and nothing about how each class will respond. A charge that treats every desk alike is then a targeted cut whose targets are unknown, and class tags do not help. A price record made under the policy does.

\paragraph{{Setting.}} Take the economy of main-text~\eqref{{M-eq:baseline}} under passive observation, with $K$ classes, distinct memory rates $r_i \in (0, 1)$, $a \in [0, 1)$, $\kappa > 0$ and news variance $\sigma^2 > 0$. Class $i$ is a unit mass of the desks of Section~\ref{{S-app:instruments}}, with daily revisions and no cap, and with belief and risk parameters $\beta_i > 0$ and $b_i > 0$ that differ across classes and that the supervisor does not observe. Each desk takes the price law as given and picks its scale $q \ge 0$ to maximize
\[
  (\beta_i V_i - \tau T_i)\,q - \tfrac12 (b_i V_i + \nu D_i)\,q^2,
  \qquad V_i = \operatorname{{Var}}(y_{{i,t}}),\quad D_i = \operatorname{{Var}}(y_{{i,t}} - y_{{i,t-1}}),\quad T_i = \sqrt{{2 D_i / \pi}},
\]
where $\tau \ge 0$ is a proportional tax and $\nu \ge 0$ a quadratic charge. The class's activity weight is the scale its desks choose, $q_i = (\beta_i V_i - \tau T_i)_+ / (b_i V_i + \nu D_i)$. Before the policy this is $q_i^0 = \beta_i / b_i$, whatever the moments; write $S_0 = a + \kappa \sum_i q_i^0$. The \emph{{retention}} of class $i$ is $\varphi_i = q_i / q_i^0$. Under a charge alone,
\[
  \varphi_i = \frac{{1}}{{1 + \nu e_i}}, \qquad e_i = \frac{{D_i}}{{b_i V_i}},
\]
and under a tax alone $\varphi_i = (1 - \tau T_i / (\beta_i V_i))_+$. We call $e_i$ the class's \emph{{elasticity}}: with the moments held fixed, $-\partial \log q_i / \partial \nu = e_i$ at $\nu = 0$. The moments can be read in two ways. In the \emph{{partial}} reading they are the pre-policy moments, as in Proposition~\ref{{S-thm:instruments}}. In the \emph{{self-consistent}} reading they are the moments of the stationary law that the chosen scales produce, so that the scales solve a fixed-point problem. In both, the kernel and the budget under the policy are $k_m(\nu) = \sum_i \varphi_i q_i^0 (1 - r_i) r_i^m$ and $S_\nu = a + \kappa \sum_i \varphi_i q_i^0$.

\begin{{proposition}}[Endogenous rules]\label{{prop:lucas}}
Fix $(a, \kappa, \sigma^2)$, the memory rates, pre-policy scales $q_i^0 > 0$ with $S_0 < 1$, and a charge $\nu > 0$.
\begin{{enumerate}}
  \item[(i)] \emph{{Existence.}} For every $(b_i) \in (0, \infty)^K$ a self-consistent equilibrium exists. In every self-consistent equilibrium, and in the partial reading, $0 < \varphi_i < 1$ for each class and $a < S_\nu < S_0$.
  \item[(ii)] \emph{{The response is not identified.}} The pre-policy law of prices and of every class's flow depends on $(\beta_i, b_i)$ only through the ratios $q_i^0 = \beta_i / b_i$. For every $\varphi \in (0, 1)^K$ there are parameters $(\beta_i, b_i)$ with these ratios under which the charge has retentions $\varphi$, in the partial reading and in a self-consistent equilibrium. Hence every number in $(a, S_0)$ is the budget under the charge of some economy with the given pre-policy law of prices and of tagged flows, and two such economies with retentions $\varphi$ and $\varphi'$ differ in that budget by $\kappa \sum_i (\varphi_i - \varphi'_i) q_i^0$. The same holds for a proportional tax $\tau > 0$.
  \item[(iii)] \emph{{The knife-edge.}} The charge is a uniform cut, $\varphi_i = \theta$ for every $i$, if and only if the elasticities $e_i$ are equal. Then $\theta = 1 / (1 + \nu e)$ for the common value $e$, $k_m(\nu) = \theta k_m(0)$ for every $m$ and $S_\nu = a + \theta (S_0 - a)$, so that Main Theorem~\ref{{M-n:separation}}(i) applies to a cut of size $\theta$. By~(ii), pre-policy prices do not reveal $\theta$. Equal risk parameters $b_i$ give equal elasticities only if $D_i / V_i$ is the same for every class.
  \item[(iv)] \emph{{The rigid limit.}} For every class, $0 < 1 - \varphi_i \le \nu e_i \le 4 \nu / b_i$. Hence $|k_m(\nu) - k_m(0)| \le 4 \nu \sum_i (q_i^0 / b_i)(1 - r_i) r_i^m$ and $0 < S_0 - S_\nu \le 4 \nu \kappa \sum_i q_i^0 / b_i$. As $\min_i b_i \to \infty$ at fixed ratios $\beta_i / b_i$, every class keeps its pre-policy scale and the economy under the charge is the fixed-rule economy of the main text.
  \item[(v)] \emph{{A record under the policy.}} In each reading, the economy under the charge has the form of main-text~\eqref{{M-eq:baseline}} with constant scales $\varphi_i q_i^0$, and it meets the hypotheses of Main Theorem~\ref{{M-n:passiveupper}}(i) whenever the pre-policy economy does (the charge raises neither the budget, nor a memory rate, nor the total weight). With Gaussian news and known $(a, \kappa)$, one passive pricing-error record made under the charge therefore estimates $S_\nu$ at the rate of Main Theorem~\ref{{M-n:passiveupper}}(i), whatever the elasticities.
\end{{enumerate}}
\end{{proposition}}

\begin{{proof}}
\emph{{Moments.}} Let $B = \prod_i [0, q_i^0]$. For $q \in B$ the scales are nonnegative and the budget $a + \kappa \sum_i q_i$ is at most $S_0 < 1$, so the economy with scales $q$ is Schur stable (Main Section~\ref{{M-sec:model}}) and has one stationary law. The covariance matrix of $(x_t, y_{{1,t}}, \dots, y_{{K,t}})$ under that law solves a linear equation whose coefficients are polynomials in $q$ and whose solution is unique at every $q \in B$, so $V_i(q)$ and $D_i(q)$ are continuous on $B$. Since $y_{{i,t}} = r_i y_{{i,t-1}} + (1 - r_i) x_t$ and $y_{{i,t}} - y_{{i,t-1}} = (1 - r_i)(x_t - y_{{i,t-1}})$, and $x_t$ is $\varepsilon_t$ plus a function of the past, $V_i(q) \ge (1 - r_i)^2 \sigma^2$ and $D_i(q) \ge (1 - r_i)^2 \sigma^2$. By stationarity the standard deviation of $y_{{i,t}} - y_{{i,t-1}}$ is at most twice that of $y_{{i,t}}$, so $D_i \le 4 V_i$.

\emph{{The desk.}} The surplus is a concave quadratic in $q$, maximized on the line at $(\beta_i V_i - \tau T_i) / (b_i V_i + \nu D_i)$ and hence on $q \ge 0$ at the positive part of that ratio. With $\tau = \nu = 0$ the maximizer is $\beta_i / b_i$; with $\tau = 0$ it is $(\beta_i / b_i) / (1 + \nu e_i)$.

\emph{{(i).}} In the partial reading $e_i$ is positive and finite, so $0 < \varphi_i < 1$. In the self-consistent reading, the map $q \mapsto \bigl(q_i^0 / \{{1 + \nu D_i(q) / (b_i V_i(q))\}}\bigr)_i$ is continuous from $B$ into $\prod_i (0, q_i^0) \subset B$, and Brouwer's theorem gives a fixed point. In any self-consistent equilibrium the moments are those of a stationary law, hence positive and finite, so again $0 < \varphi_i < 1$. In both readings $a < S_\nu < S_0$.

\emph{{(ii).}} The pre-policy scale $\beta_i / b_i$ does not involve the moments, which gives the first claim. Given $\varphi \in (0, 1)^K$, put $q_i = \varphi_i q_i^0$, let $(V_i, D_i)$ be the pre-policy moments (partial reading) or the moments at $q$ (self-consistent reading), and set
\[
  b_i = \frac{{\nu D_i\, \varphi_i}}{{V_i\, (1 - \varphi_i)}}, \qquad \beta_i = q_i^0\, b_i .
\]
Then $\nu e_i = (1 - \varphi_i) / \varphi_i$, so the desks of class $i$ choose $q_i^0 \varphi_i$; in the self-consistent reading $q$ is a fixed point by construction. The budget under the charge is $a + \kappa \sum_i \varphi_i q_i^0$, which takes every value in $(a, S_0)$ as $\varphi$ ranges over $(0, 1)^K$, and the difference of two such budgets is as stated. For a tax, take $\beta_i = \tau T_i / \{{V_i (1 - \varphi_i)\}}$ and $b_i = \beta_i / q_i^0$; then $1 - \tau T_i / (\beta_i V_i) = \varphi_i$.

\emph{{(iii).}} The retention $1 / (1 + \nu e_i)$ is strictly decreasing in $e_i$, so the retentions are equal exactly when the elasticities are. With common retention $\theta$, $k_m(\nu) = \theta k_m(0)$ and $S_\nu - a = \theta (S_0 - a)$. The last sentence restates $e_i = D_i / (b_i V_i)$.

\emph{{(iv).}} $1 - \varphi_i = \nu e_i / (1 + \nu e_i) \le \nu e_i$, and $e_i = D_i / (b_i V_i) \le 4 / b_i$. The two bounds follow by summing over classes.

\emph{{(v).}} In a stationary equilibrium the scales are constants, the weights $\varphi_i q_i^0 (1 - r_i)$ are positive and smaller than before the policy, the memory rates are unchanged and $S_\nu < S_0$.
\end{{proof}}

\paragraph{{What the proposition changes.}} Main Theorem~\ref{{M-n:separation}} separates policies by what they need: a uniform cut needs the budget, a targeted restriction needs the composition. That sorting is by the policy's \emph{{effect}} on scales. When rules respond, an instrument that is uniform across desks has an effect that is uniform only on the knife-edge of part~(iii). Off it the instrument is a targeted cut. Its targets are set by the elasticities $e_i$, which leave no trace in pre-policy prices or in pre-policy tagged flows. Composition, the object that class tags reveal, is no longer enough either: two economies can agree on every class's weight and memory and disagree on the budget under the charge by any amount below $S_0 - a$. Main Theorem~\ref{{M-n:instruments}}(i) evaluates a small quadratic charge from one passive record. It rests on Proposition~\ref{{S-thm:instruments}}, which takes $(\beta, b)$ as common and known; part~(ii) shows what that assumption carries. What survives without it is part~(v), the logic of Main Theorem~\ref{{M-n:pilot}}: a record made under the policy measures the budget under the policy, and it does so at a rate that does not depend on the number of classes or on the spacing of their memories. The proposition holds impact and persistence $(a, \kappa)$ fixed. In the dealer equilibrium of Main Theorem~\ref{{M-n:thm_inventory}} they move with the policy as well, which adds to what the supervisor must know and removes nothing from part~(ii).

\paragraph{{Numerical check.}} Table~\ref{{tab:lucas}} reports an example with two classes: $a = {s['a']}$, $\kappa = {s['kappa']}$, $\sigma = {s['sigma']}$, memory rates ${s['r']}$, pre-policy scales ${s['q0']}$, so that $S_0 = {s['S0']}$, and a charge $\nu = {s['nu']}$. The parameters are design choices of an example; nothing is estimated. Every equilibrium is self-consistent and is the one reached by iterating the desks' responses from the pre-policy scales. In Panel~A, economies~A and~B have the same pre-policy scales and memory rates, hence the same pre-policy price law: the divergence rate between the two laws is exactly zero. They differ in which class is elastic. Under the charge their budgets differ by ${s['gap']}$, and the divergence rate between their price laws is ${s['kl_post']}$ per observation (the law of economy~A relative to that of economy~B; the rate depends on the direction). On the grid $\{{{s['grid']}\}}^2$ of target retentions, the risk parameters of part~(ii) reproduce each of the ${s['grid_n']}$ targets to within ${s['grid_err']}$ when the equilibrium is solved forward from them, and the budgets under the charge range from ${s['Smin']}$ to ${s['Smax']}$. On the knife-edge, $b = {s['knife_b']}$ gives the common retention $\theta = {s['theta']}$ and the budget ${s['knife_S']} = a + \theta (S_0 - a)$; equal risk parameters $b = {s['equal_b']}$ give the retentions ${s['equal_phi']}$. Panel~B scales both classes' $(\beta_i, b_i)$ by $\lambda$ from $b = {s['bbar']}$ and reports the largest difference from the fixed-rule economy over five objects: the kernel and the price impulse response at lags $0$ to $199$, the budget, the divergence rate between the two price laws, and the post-cut budget of Main Theorem~\ref{{M-n:eqcut}}(i) for a $50\%$ cut in the dealer equilibrium of Section~\ref{{S-sec:eqcut}}, with retentions computed there from pre-policy moments. The difference is ${s['at13']}$ at $\lambda = 10^{{13}}$ and exactly zero at $\lambda = \infty$, and the bound of part~(iv) holds in every row. The script is \nolinkurl{{lucas_critique_check.py}}.

\begin{{table}}[!htbp]
\centering
\caption{{Rules that respond to a quadratic charge: two economies with the same pre-policy price law, and the rigid limit.}}
\label{{tab:lucas}}
\small
\begin{{tabular}}{{@{{}}lcccc@{{}}}}
\toprule
\multicolumn{{5}}{{@{{}}l}}{{\emph{{Panel A: the same pre-policy law, different elasticities}}}}\\
Economy & $(b_1, b_2)$ & Pre-policy scales & Retentions $(\varphi_1, \varphi_2)$ & Budget under the charge\\
\midrule
A & ${s['bA']}$ & ${s['q0']}$ & ${s['phiA']}$ & ${s['SA']}$\\
B & ${s['bB']}$ & ${s['q0']}$ & ${s['phiB']}$ & ${s['SB']}$\\
\bottomrule
\end{{tabular}}

\vspace{{8pt}}
\begin{{tabular}}{{@{{}}lccc@{{}}}}
\toprule
\multicolumn{{4}}{{@{{}}l}}{{\emph{{Panel B: the rigid limit}}}}\\
$\lambda$ & $\max_i (1 - \varphi_i)$ & Bound $\max_i 4\nu / (\lambda b_i)$ & Largest difference from fixed rules\\
\midrule
{rows}
\bottomrule
\end{{tabular}}
\end{{table}}

\paragraph{{What is machine-checked.}} The Lean file of this section proves fourteen statements in Lean~4, each from the axioms \texttt{{propext}}, \texttt{{Classical.choice}} and \texttt{{Quot.sound}} alone and with no \texttt{{sorry}} (Table~\ref{{tab:newlean}}). They take the moments as arbitrary positive numbers and so cover both readings. They are: the desk's optimal scale under a charge and under a tax; the pre-policy scale and its dependence on $\beta_i / b_i$ alone; the retention formula; that every retention in $(0, 1)$ is produced by some $(\beta_i, b_i)$ with the given pre-policy scale, for a charge and for a tax; part~(ii) for a charge and $K$ classes, with the budget difference and the statement that every number in $(a, S_0)$ is a budget under the charge; part~(iii); and the bounds and the limit of part~(iv), given $D_i \le 4 V_i$. Proved on paper only: the existence of a self-consistent equilibrium in part~(i), the positivity and continuity of the moments and the inequality $D_i \le 4 V_i$, that the moments used in part~(ii) are those of a stationary law, the tax in part~(ii) for several classes (which follows class by class from the checked statement), the summed bounds of part~(iv), and part~(v).

"""


SUPP_OLD = (r"A policy of finite size moves $(V, D_h)$, and through Theorem~\ref{M-n:thm_inventory} also "
            r"$(\kappa, D, a^*)$.")
SUPP_NEW = (SUPP_OLD + r" Section~\ref{T-app:lucas} lets the moments move with the policy and gives each class its "
            r"own unobserved $(\beta, b)$: the effect of the charge on the budget is then not identified from "
            r"pre-policy prices, with or without tags (Proposition~\ref{T-prop:lucas}).")

# Main text, Section 7.8. The main text is at its cap of 40 pages: the pointer costs one line, and the shorter wording
# of part (iii) of Theorem 7.8 gives one back.
MAIN_OLD_HOLD = (r"Hold $(V, D, a, \kappa)$ at their pre-policy values, under the conditions of "
                 r"Proposition~\ref{S-thm:instruments}.")
MAIN_NEW_HOLD = (r"Hold $(\Sigma_y, \Sigma_\Delta, a, \kappa)$ at their pre-policy values and let $(\beta_{\mathrm{d}}, b)$ be common and known, "
                 r"under the conditions of Proposition~\ref{S-thm:instruments}.")
MAIN_OLD_CAP = r"and the bound of~(ii) holds for estimating the reduction and for deciding whether the cap binds."
MAIN_NEW_CAP = r"and the bound of~(ii) holds for the reduction and for deciding whether it binds."
MAIN_OLD_PAPER = r"the sampling rate in~(i) is proved on paper (Table~\ref{S-tab:claims})."
MAIN_NEW_PAPER = (MAIN_OLD_PAPER + r" If $(\beta_{\mathrm{d}}, b)$ differ by class and are unobserved, pre-policy prices do not "
                  r"identify the effect of even the smooth charge; a record under it does "
                  r"(Proposition~\ref{T-prop:lucas}).")

NEWLEAN_ANCHOR = ('\\bottomrule\n\\end{longtable}}\n\n'
                  r'\section{Claims register with Lean declaration names}\label{app:claims_full}')


def newlean_row():
    n = {x: tt(x) for x in LEAN_NAMES}
    return (r"Proposition~\ref{prop:lucas} & the desk's optimal scale under a charge and under a tax ("
            + n['chargeScale_optimal'] + ', ' + n['taxScale_optimal'] + r"); the pre-policy scale, which depends on "
            r"$(\beta, b)$ through $\beta / b$ alone (" + n['prepolicy_scale'] + ', ' + n['prepolicy_ratio_only']
            + r"); the retention under a charge (" + n['charge_retention'] + r"); every retention in $(0, 1)$ is "
            r"produced by some $(\beta, b)$ with the given pre-policy scale (" + n['charge_retention_realizable']
            + ', ' + n['tax_retention_realizable'] + r"); part~(ii) for a charge, $K$ classes and given positive moments, "
            r"with the budget difference, and every number in $(a, S_0)$ as a budget under the charge ("
            + n['lucas_nonidentification'] + ', ' + n['lucas_budget_any'] + r"); part~(iii) (" + n['knife_edge']
            + ', ' + n['uniform_cut_of_common_elasticity'] + r"); the bounds and the limit of part~(iv), given "
            r"$D \le 4V$ (" + n['rigid_bound'] + ', ' + n['rigid_bound_four'] + ', ' + n['rigid_limit']
            + r") (\nolinkurl{PublicationRevision74.lean}, with a correspondence note) & part~(i), the existence of "
            r"a self-consistent equilibrium (Brouwer's theorem); positivity and continuity of the moments and "
            r"$D_i \le 4V_i$; that the moments of part~(ii) are those of a stationary law; the tax in part~(ii) for "
            r"several classes; the summed bounds of part~(iv); part~(v)\\" + '\n')


MAPPING_ROW_74 = (
    r"""Revision 74 (4 December 2026) & Technical Appendix Proposition T15.1, trading rules that respond to policy: """
    r"""the desk's optimal scale under a charge and under a tax, the retention formula, part (ii) for given positive """
    r"""moments, the knife-edge of part (iii) and the bounds and limit of part (iv) """
    r"""(\nolinkurl{PublicationRevision74.lean}, with a correspondence note) & part (i), existence of a """
    r"""self-consistent equilibrium; the bound $D\le4V$; part (v)\\""")


def mapping_table():
    """One more row of the archive table lean_mapping_table.tex, which the earlier passes rewrite on every build."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if t.count(end) != 1 or 'Revisions 68--73' not in t or 'Revision 74' in t:
        raise SystemExit('lucas_1204 [mapping_table]: unexpected state of lean_mapping_table.tex')
    p.write_text(t.replace(end, MAPPING_ROW_74 + '\n' + end))


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
