"""Fix 10 of the master plan of 4 December 2026: daily estimates and feedback inside the day.

Adds Technical Appendix Section app:aggregation (Proposition prop:aggregation with its proof, the exact population
value of the daily estimator on a grid, the simulated panel of test T10.1, a calibration at the fold of Supplement
Theorem S8.1 and the Lean coverage), a row of Table tab:newlean, a row of the archive table lean_mapping_table.tex,
and pointers in the supplement and the main text. Every number is read from
ceiling_suite/p1_theory/temporal_aggregation_results.json, which temporal_aggregation_check.py writes; none is typed
here, except the Taiwan figure the paper already prints (TAIWAN_U; test T10.1 checks the paper still prints it).
The Lean statements are in research_extension/paper1_publication_revision/PublicationRevision76.lean.
"""
import json
import math
from pathlib import Path

from lucas_1204 import sci, tt

import panel17_1212  # edits of 12 December 2026 to the section this module writes

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
RES = THEORY / 'temporal_aggregation_results.json'

LEAN_NAMES = ('memory_term_lower', 'memory_term_upper', 'loopGain_lower', 'loopGain_upper', 'root_bracket',
              'one_class_root', 'impulse_le_pow', 'geom_partial_le', 'tail_energy_le', 'corr_sq_le_share')

# The daily Taiwan feedback as the main text prints it (Section 8.2).
TAIWAN_U = 0.0017
PRINTED_MAIN = r"feedback contributes $0.0017$ to a budget of $0.97$"
WORDS = ('zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten')


def load():
    return json.loads(RES.read_text())


def sig(x, n=2):
    """x to n significant digits in fixed notation, trailing zeros kept."""
    if x == 0:
        return '0'
    d = n - 1 - math.floor(math.log10(abs(x)))
    return f'{x:.{max(d, 0)}f}'


def small(x, n=2):
    """Fixed notation down to 1e-4, powers of ten below."""
    return sig(x, n) if abs(x) >= 1e-4 else sci(x, n)


def big(x):
    return f'{x:,.0f}'.replace(',', '{,}') if x < 1e5 else sci(x)


def listing(v):
    v = [str(x) for x in v]
    return v[0] if len(v) == 1 else ', '.join(v[:-1]) + ' and ' + v[-1]


def strings(d=None):
    """Every number of the section, as printed. Test T10.1 compares these with a fresh run."""
    d = d or load()
    if d['dry']:
        raise SystemExit('aggregation_1204: the results file is a dry run')
    a, b, c, f = d['part_a'], d['part_b'], d['part_c'], d['part_d']
    if not (a['passed'] and f['passed']):
        raise SystemExit('aggregation_1204: a deterministic check of the results file failed')
    budgets = sorted({row['S'] for row in b})
    lives = sorted({row['half_life'] for row in b})
    cell = {(row['S'], row['half_life']): row for row in b}
    n = c['minutes_per_day']
    mid = c['primary']['S']
    out = {'n': str(n), 'budgets': [f'{s:g}' for s in budgets], 'mid': f'{mid:g}',
           'lives': listing(lives), 'n_lives': len(lives)}
    out['rows'] = [(str(h), f"{cell[(mid, h)]['rho']:.5f}", sci(cell[(mid, h)]['R2_n']),
                    *[small(cell[(s, h)]['U_hat']) for s in budgets], big(cell[(mid, h)]['attenuation']))
                   for h in lives]
    inside = [h for h in lives if cell[(mid, h)]['in_window']]
    out['inside'] = listing(inside)
    above_edge = [h for h in lives if h > max(inside)]
    edge = above_edge[0] if above_edge else None
    out['edge'] = (f" (at {edge} minutes $\\hat U = {cell[(mid, edge)]['U_hat']:.5f}$, just above the window's upper end)"
                   if edge is not None and cell[(mid, edge)]['U_hat'] - c['window'][1] < 1e-4 else '')
    out['below'] = listing([h for h in lives if cell[(mid, h)]['U_hat'] < c['window'][0]])
    out['above'] = listing([h for h in lives if cell[(mid, h)]['U_hat'] > c['window'][1]])
    out['window'] = f"[{c['window'][0]:g}, {c['window'][1]:g}]"
    att = {h: cell[(mid, h)]['attenuation'] for h in lives}
    out['att_inside'] = listing([f'${big(att[h])}$' for h in inside])
    out['att_short'] = listing([f'${big(att[h])}$' for h in lives if h < min(inside)])
    out['lives_short'] = listing([h for h in lives if h < min(inside)])
    longer = [h for h in lives if h > max(inside)]
    out['att_long'] = (big(min(att[h] for h in longer)), big(max(att[h] for h in longer)))
    out['first_long'] = str(min(longer))
    out['plateau'] = listing([f"{cell[(s, lives[-1])]['U_hat'] * (1 - s) * n / s:.2f}" for s in budgets])
    out['longest'] = f'{lives[-1]:,}'.replace(',', '{,}')
    plateau_lives = [h for h in lives if h >= n]
    pv = [cell[(mid, h)]['U_hat'] for h in plateau_lives]
    out['plateau_range'] = (sig(min(pv), 3), sig(max(pv), 3), str(plateau_lives[0]),
                            f'{plateau_lives[-1]:,}'.replace(',', '{,}'))
    brackets = []
    for s in budgets:                                              # where the grid crosses the Taiwan figure
        for h1, h2 in zip(lives, lives[1:]):
            if cell[(s, h1)]['U_hat'] <= TAIWAN_U <= cell[(s, h2)]['U_hat']:
                brackets.append((f'{s:g}', str(h1), str(h2), small(cell[(s, h1)]['U_hat']),
                                 small(cell[(s, h2)]['U_hat'])))
                break
    if len(brackets) != len(budgets):
        raise SystemExit('aggregation_1204: the grid does not bracket the Taiwan figure at every budget')
    out['brackets'] = brackets
    out['taiwan'] = f'{TAIWAN_U:g}'
    # part A
    out.update(a_trials=str(a['trials']), a_impulse=sci(max(a['max_impulse_excess'], 0.0)),
               a_identity=sci(a['max_identity_gap']), a_slack=sci(max(-a['min_upper_minus_rho'], 0.0)),
               a_equal=sci(abs(a['one_class_equality_gap'])),
               a_two=sci(a['max_gap_between_two_impulse_computations']))
    # part C
    p = c['primary']
    out.update(seed=str(c['seed']), stocks=str(c['n_stocks']), days=f"{c['n_days']:,}".replace(',', '{,}'),
               burn=str(c['burn_days']), boot=str(c['bootstrap']),
               stock_days=f"{p['stock_days']:,}".replace(',', '{,}'), p_life=str(p['half_life']),
               p_panel=sig(p['panel']['U_hat'], 3), p_se=sig(p['bootstrap_se'], 2),
               p_pop=sig(p['population']['U_hat'], 3), p_z=f"{p['z_vs_population']:.2f}",
               p_in=bool(p['in_window']), passed=bool(c['passed']),
               p_med=sig(p['single_stock']['median'], 2), p_q05=sig(p['single_stock']['q05'], 2),
               p_q95=sig(p['single_stock']['q95'], 2),
               p_share=f"{100 * p['single_stock']['share_in_window']:.0f}",
               p_neg=f"{100 * p['single_stock']['share_negative']:.0f}",
               p_asum=sig(p['population']['a_sum'], 1), p_r2n=sci(p['population']['R2_n']),
               p_r2price=sci(p['population']['R2_price']), p_att=big(p['attenuation']))
    comps = []
    for comp in c['companions']:
        where = 'inside' if comp['in_window'] else ('below' if comp['panel']['U_hat'] < c['window'][0] else 'above')
        three = lambda x: sig(x, 3) if abs(x) >= 1e-4 else small(x)   # the plan quotes the day-long case as 0.0117
        comps.append(dict(life=str(comp['half_life']), panel=three(comp['panel']['U_hat']),
                          se=small(comp['bootstrap_se']), pop=three(comp['population']['U_hat']), where=where,
                          z=f"{comp['z_vs_population']:.2f}"))
    out['companions'] = comps
    # part D
    pr = f['primitives']
    rows = {row['frac']: row for row in f['rows']}
    shown = [x for x in (0.0, 0.5, 0.9, 0.99, 0.999, 1.0) if x in rows]
    fold = rows[1.0]
    out.update(d_abar=f"{pr['abar']:g}", d_A=f"{pr['A']:g}", d_sF2=f"{pr['sF2']:g}", d_sX2=f"{pr['sX2']:g}",
               d_r=f"{pr['r'][0]:g}", d_w=f"{pr['w'][0]:g}", d_lam=f"{f['lam_crit']:.3f}",
               d_upper=f"{f['lam_upper']:.2f}", d_Dcrit=f"{f['D_crit']:.3f}", d_Dmin=f"{f['D_min']:g}",
               d_fracs=listing([f'{x:g}' for x in shown]),
               d_V=listing([f"{rows[x]['V_over_sF2']:.3f}" for x in shown]),
               d_S=listing([f"{rows[x]['S_star']:.3f}" for x in shown]),
               d_depth=listing([f"{rows[x]['depth']:.2f}" for x in shown]),
               d_Vmax=f"{max(row['V_over_sF2'] for row in f['rows']):.3f}", d_Sfold=f"{fold['S_star']:.3f}",
               d_sqrt=listing([f'{x:.3f}' for x in f['sqrt_ratios_near_fold']]),
               d_rho=f"{fold['rho']:.3f}", d_r2=sci(fold['R2_n'], 1))
    return out


def within(x):
    return 'zero in floating point' if x == '0' else f'${x}$'


@panel17_1212.in_section('aggregation_1204')
def tex_section():
    s = strings()
    b = s['budgets']
    rows = '\n'.join(' & '.join([r[0]] + [f'${x}$' for x in r[1:]]) + r'\\' for r in s['rows'])
    comp = {c['where']: c for c in s['companions']}
    if set(comp) != {'below', 'above'} or not (s['passed'] and s['p_in']):
        raise SystemExit('aggregation_1204: the saved run is not the outcome the text describes')
    lo, hi = comp['below'], comp['above']
    impulse_check = (r'$\psi_m \le \rho^m$ at every lag computed' if s['a_impulse'] == '0'
                     else rf"$\psi_m$ exceeds $\rho^m$ by at most ${s['a_impulse']}$")
    br = '; '.join(rf"at $S = {x[0]}$ between half-lives of {x[1]} and {x[2]} minutes (${x[3]}$ and ${x[4]}$)"
                   for x in s['brackets'])
    return rf"""\section{{Daily estimates and feedback inside the day}}\label{{app:aggregation}}

\noindent Supplement Theorem~\ref{{S-thm:fragility}} describes a market whose liquidity collapses as the feedback load rises. The Taiwan estimates of Main Section~\ref{{M-sec:taiwan}} put daily feedback at ${s['taiwan']}$ of a budget of $0.97$. The two statements are about different loops. The daily estimator measures a loop that closes across days: flows that respond to the previous day's close, and a close that responds to the previous day's flows. This section asks what that estimator returns when the loop closes within the day. It returns little, and how little depends on the traders' memory and not on the budget alone, so that no fixed factor links the two scales. A daily estimate therefore does not bound feedback inside the day. Nothing in this section says that feedback inside the day is large in Taiwan.

\paragraph{{Setting.}} The minute economy is main-text~\eqref{{M-eq:baseline}} with a period of one minute and no probe,
\[
  x_t = a x_{{t-1}} + \kappa \sum_{{i=1}}^K q_i y_{{i,t-1}} + \varepsilon_t,
  \qquad y_{{i,t}} = r_i y_{{i,t-1}} + (1 - r_i) x_t,
\]
with $a \ge 0$, $\kappa q_i > 0$ and $r_i \in [0, 1)$ for every class, budget $S = a + \kappa \sum_i q_i < 1$, and shocks $\varepsilon_t$ that are uncorrelated, with mean zero and variance $\sigma^2$. The record is stationary. Write $r_{{\max}} = \max_i r_i$, $w_i = q_i (1 - r_i)$, $k_m = \sum_i w_i r_i^m$, and $c_1 = a + \kappa k_0$, $c_j = \kappa k_{{j-1}}$ for $j \ge 2$, so that $x_t = \sum_{{j \ge 1}} c_j x_{{t-j}} + \varepsilon_t$ with $c_j \ge 0$. The impulse response is $\psi_0 = 1$, $\psi_m = \sum_{{j=1}}^m c_j \psi_{{m-j}}$. The \emph{{loop gain}} at a real $z > r_{{\max}}$ is
\[
  G(z) = \sum_{{j \ge 1}} c_j z^{{-j}} = \frac{{a}}{{z}} + \kappa \sum_{{i=1}}^K q_i\, \frac{{1 - r_i}}{{z - r_i}},
  \qquad G(1) = S .
\]
A day has $n$ periods. The daily record holds the close $X_d = x_{{dn}}$ and each class's flow over the day, $F_{{i,d}} = \sum_{{t=(d-1)n+1}}^{{dn}} q_i y_{{i,t-1}}$.

\begin{{proposition}}[Temporal aggregation]\label{{prop:aggregation}}
In this setting:
\begin{{enumerate}}
  \item[(i)] \emph{{Persistence.}} The equation $G(z) = 1$ has exactly one root $\rho$ in $(r_{{\max}}, 1)$, and
  \[
    \max(S, r_{{\max}}) \le \rho \le 1 - (1 - S)(1 - r_{{\max}}) .
  \]
  The right-hand inequality is an equality when $a = 0$ and the classes share one memory rate $r$. Then $1 - \rho = (1 - S)(1 - r)$: the loop lengthens the classes' memory by the factor $1 / (1 - S)$.
  \item[(ii)] \emph{{Impulse response.}} $0 \le \psi_m \le \rho^m$ for every $m$, and $\psi_m \rho^{{-m}} \to 1 / \mu$ with $\mu = \sum_{{j \ge 1}} j c_j \rho^{{-j}} < \infty$. So $\rho$ is the rate at which a shock dies out.
  \item[(iii)] \emph{{What a daily record can contain.}} Let $Z$ have finite positive variance and be a linear function of the minute record up to the close of day $d - 1$ (any function of it, if the shocks are independent). Then
  \[
    \operatorname{{Corr}}(X_d, Z)^2 \;\le\; R^2_n := \frac{{\sum_{{m \ge n}} \psi_m^2}}{{\sum_{{m \ge 0}} \psi_m^2}} \;\le\; \frac{{\rho^{{2n}}}}{{1 - \rho^2}},
  \]
  with equality on the left for the best linear predictor of $X_d$ from that record. In particular the population $R^2$ of every regression of the close on earlier closes and earlier daily flows, with any number of lags and of classes, is at most $R^2_n$.
  \item[(iv)] \emph{{No bound on the budget.}} For every $S \in (0, 1)$, every $r \in [0, 1)$ and every $\delta > 0$, the economy with $a = 0$, one class of memory rate $r$ and budget $S$ has $R^2_n < \delta$ for every $n$ large enough. A daily record without detectable feedback is compatible with every budget below one inside the day.
\end{{enumerate}}
\end{{proposition}}

\begin{{proof}}
\emph{{(i).}} $G$ is continuous and strictly decreasing on $(r_{{\max}}, \infty)$. As $z \downarrow r_{{\max}}$ it tends to $+\infty$: if $r_{{\max}} > 0$ the term of a class with $r_i = r_{{\max}}$ does, and if $r_{{\max}} = 0$ then $G(z) = S / z$. Since $G(1) = S < 1$, there is exactly one root in $(r_{{\max}}, 1)$. For $0 \le r < z \le 1$ we have $z (1 - r) - (z - r) = r (1 - z) \ge 0$, so $(1 - r)/(z - r) \ge 1/z$; and $(1 - r)/(z - r)$ increases in $r$, so it is at most $(1 - r_{{\max}})/(z - r_{{\max}})$, which is also at least $1/z$. Hence $S / z \le G(z) \le S (1 - r_{{\max}}) / (z - r_{{\max}})$ for $r_{{\max}} < z \le 1$. At $z = \rho$ the left inequality gives $S \le \rho$ and the right one $\rho - r_{{\max}} \le S (1 - r_{{\max}})$. With $a = 0$ and one memory rate, $G(z) = S (1 - r)/(z - r)$ exactly.

\emph{{(ii).}} Put $p_j = c_j \rho^{{-j}} \ge 0$, so that $\sum_{{j \ge 1}} p_j = G(\rho) = 1$, and $u_m = \psi_m \rho^{{-m}}$. Then $u_0 = 1$ and $u_m = \sum_{{j=1}}^m p_j u_{{m-j}}$: $u$ is the renewal sequence of the probability distribution $p$. By induction $0 \le u_m \le \sum_{{j \le m}} p_j \le 1$. Since $p_1 > 0$ the distribution is aperiodic, and its mean $\mu$ is finite because $c_j \le \kappa k_0 r_{{\max}}^{{j-1}}$ for $j \ge 2$ and $r_{{\max}} < \rho$. The renewal theorem gives $u_m \to 1 / \mu$.

\emph{{(iii).}} In the stationary record $x_t = \sum_{{m \ge 0}} \psi_m \varepsilon_{{t-m}}$, and each shock is a linear function of the record up to its own date. Split the close as $X_d = \sum_{{m < n}} \psi_m \varepsilon_{{dn-m}} + P_d$ with $P_d = \sum_{{m \ge n}} \psi_m \varepsilon_{{dn-m}}$. The first part is built from the shocks of day $d$: it is uncorrelated with every linear function of the record up to the previous close, and independent of that record if the shocks are independent. So $\operatorname{{Cov}}(X_d, Z) = \operatorname{{Cov}}(P_d, Z)$, and by the Cauchy--Schwarz inequality $\operatorname{{Cov}}(X_d, Z)^2 \le \operatorname{{Var}}(P_d) \operatorname{{Var}}(Z)$. Dividing by $\operatorname{{Var}}(X_d) \operatorname{{Var}}(Z)$ gives the first inequality, because $\operatorname{{Var}}(P_d) / \operatorname{{Var}}(X_d) = R^2_n$; $Z = P_d$, the best linear predictor, attains it. The second follows from~(ii): $\sum_{{m \ge n}} \psi_m^2 \le \rho^{{2n}} / (1 - \rho^2)$ and $\sum_{{m \ge 0}} \psi_m^2 \ge \psi_0^2 = 1$. The fitted value of a regression of $X_d$ on earlier closes and earlier daily flows is a linear function of the record up to the previous close, and the population $R^2$ is its squared correlation with $X_d$.

\emph{{(iv).}} By~(i), $\rho = 1 - (1 - S)(1 - r) < 1$, which does not depend on $n$; by~(iii), $R^2_n \le \rho^{{2n}} / (1 - \rho^2) \to 0$.
\end{{proof}}

\paragraph{{The daily estimator in the minute economy.}} The estimator of Section~\ref{{S-app:barrier}} fits one rule per class and one price equation to daily data, $F_{{i,d}} = r^{{\mathrm d}}_i F_{{i,d-1}} + w^{{\mathrm d}}_i X_{{d-1}} + \text{{error}}$ and $X_d = \sum_{{j=1}}^5 a^{{\mathrm d}}_j X_{{d-j}} + \kappa^{{\mathrm d}} U_{{d-1}} + \text{{error}}$ with $U_d = \sum_i F_{{i,d}}$, and reports the feedback $\hat U = \hat\kappa^{{\mathrm d}} \sum_i \hat w^{{\mathrm d}}_i / (1 - \hat r^{{\mathrm d}}_i)$. Here it is applied to the model's own pricing error. Its population value, the limit as the number of days grows, is computed without simulation from the state-space form of the minute economy. The price equation is a regression of the kind in part~(iii), so its $R^2$ is at most $R^2_n$. Table~\ref{{tab:aggregation}} gives the population value for one class with $a = 0$ and a day of $n = {s['n']}$ minutes, on a grid fixed before any value was computed: budgets ${b[0]}$, ${b[1]}$ and ${b[2]}$ and memory half-lives of {s['lives']} minutes. (A session of six and a half hours has {s['n']} minutes. The Taiwan session is shorter, and the grid was not run at its length.)

\begin{{table}}[!htbp]
\centering
\caption{{Population value of the daily feedback estimate $\hat U$ when the loop closes inside the day (one class, $a = 0$, $n = {s['n']}$ minutes).}}
\label{{tab:aggregation}}
\small
\begin{{tabular}}{{@{{}}rcccccc@{{}}}}
\toprule
 & \multicolumn{{2}}{{c}}{{$S = {s['mid']}$}} & \multicolumn{{3}}{{c}}{{Daily estimate $\hat U$ at budget}} & $S / \hat U$\\
\cmidrule(lr){{2-3}}\cmidrule(lr){{4-6}}
Half-life (minutes) & $\rho$ & $R^2_n$ & $S = {b[0]}$ & $S = {b[1]}$ & $S = {b[2]}$ & at $S = {s['mid']}$\\
\midrule
{rows}
\bottomrule
\end{{tabular}}

\vspace{{2pt}}\parbox{{\linewidth}}{{\footnotesize The half-life is that of the class's memory, $\ln 2 / (-\ln r)$. $\rho$ is the persistence of part~(i) and $R^2_n$ the largest $R^2$ that any regression of the close on variables known at the previous close can have (part~(iii)). The estimate is the population limit of the estimator of Section~\ref{{S-app:barrier}} applied to the model's pricing error.}}
\end{{table}}

\paragraph{{Two regimes and no fixed factor.}} When the memory is short relative to the day the estimate is zero for every practical purpose: at $S = {s['mid']}$ and half-lives of {s['lives_short']} minutes the ratio $S / \hat U$ is {s['att_short']}. When the memory is as long as the day or longer the estimate levels off: at $S = {s['mid']}$ it is between ${s['plateau_range'][0]}$ and ${s['plateau_range'][1]}$ for half-lives from {s['plateau_range'][2]} to {s['plateau_range'][3]} minutes, and at the longest half-life of the grid $\hat U (1 - S) n / S$ is {s['plateau']} for the three budgets. The second statement is an observation on this grid and not a result. Between the regimes, at $S = {s['mid']}$, the ratio is {s['att_inside']} at half-lives of {s['inside']} minutes, and between ${s['att_long'][0]}$ and ${s['att_long'][1]}$ from {s['first_long']} minutes on. A factor between $10^2$ and $10^3$ is therefore one case among several and not a law of aggregation.

\paragraph{{A simulated panel.}} A specification written on 4~December 2026, before the simulation was run, set a test: simulate a stationary one-minute market with budget ${s['mid']}$ over {s['days']} trading days, aggregate it to days, run the daily estimator, and find the estimate inside ${s['window']}$. The test fixes the budget and leaves the memory free. Design and rule were fixed in the script before it was run: one class with $a = 0$; a half-life of {s['p_life']} minutes as the primary design and of {lo['life']} and {hi['life']} minutes as companions; {s['stocks']} independent stocks, {s['days']} days after a burn-in of {s['burn']}, Gaussian shocks, seed {s['seed']}; the estimator with stock fixed effects; and a pass if the panel estimate of the primary design lies inside the window. In the primary design the panel estimate is ${s['p_panel']}$ (standard error ${s['p_se']}$ from {s['boot']} bootstrap draws over stocks; population value ${s['p_pop']}$; ${s['stock_days']}$ stock-days), inside the window. The companions fall outside it: ${lo['panel']}$ (standard error ${lo['se']}$, population value ${lo['pop']}$) at {lo['life']} minutes, below, and ${hi['panel']}$ (standard error ${hi['se']}$, population value ${hi['pop']}$) at {hi['life']} minutes, above. On the grid at $S = {s['mid']}$ the population value is inside the window at half-lives of {s['inside']} minutes only{s['edge']}. The test passes in the primary design, and whether it passes depends on the memory, which the test does not fix. One stock does not determine the estimate either: over {s['days']} days the single-stock estimates of the primary design have median ${s['p_med']}$ and a 5\%--95\% range of $[{s['p_q05']}, {s['p_q95']}]$; ${s['p_share']}\%$ lie inside the window and ${s['p_neg']}\%$ are negative. The script is \nolinkurl{{temporal_aggregation_check.py}}; the saved results are its first run with this rule.

\paragraph{{What this says about the Taiwan estimate.}} The grid brackets the Taiwan figure of ${s['taiwan']}$ {br}. A loop that closes across days with a contribution of ${s['taiwan']}$ gives the same figure. The daily feedback estimate does not tell these economies apart. Two limits of the comparison should be kept in view. The supervisor of this section observes the model's pricing error, whereas the Taiwan estimator uses a proxy, the stock's basis against the index minus its trailing 60-day mean. And in these designs $a = 0$, so the daily closes are close to white noise (the five daily autoregressive coefficients sum to ${s['p_asum']}$ in the primary design), whereas the Taiwan proxy has a daily persistence of $0.97$. The section shows that the daily estimate does not bound feedback inside the day. Whether such feedback is present in Taiwan is a question for tagged intraday data, which this paper does not have.

\paragraph{{Near the fold.}} Supplement Theorem~\ref{{S-thm:fragility}} concerns the dealers' equilibrium: as the feedback load $\lambda$ rises to $\lambda_{{\mathrm{{crit}}}}$ the equilibrium on the principal branch is lost. It does not say that the budget reaches one. Its part~(iii) gives a budget below one and $V < 2 \sigma_F^2$ at the threshold. A calibration shows the sizes. Its primitives are illustrative parameters, not empirical estimates (they are stated design choices, and no intraday data enter): $\bar a = {s['d_abar']}$, $A = {s['d_A']}$, $\sigma_F^2 = {s['d_sF2']}$, $\sigma_\xi^2 = {s['d_sX2']}$, and one group with memory rate ${s['d_r']}$ and weight ${s['d_w']}$, scaled by $\lambda$. Then $\lambda_{{\mathrm{{crit}}}} = {s['d_lam']}$ (the theorem's upper bound is ${s['d_upper']}$) and $D_{{\mathrm{{crit}}}} = {s['d_Dcrit']} > D_{{\min}} = {s['d_Dmin']}$. Along the branch, at $\lambda / \lambda_{{\mathrm{{crit}}}}$ of {s['d_fracs']}, the conditional variance $V / \sigma_F^2$ is {s['d_V']}; the reduced-form budget $S^*$ is {s['d_S']}; and the depth $D / \kappa$ is {s['d_depth']}. The variance stays below $2 \sigma_F^2$ throughout (its largest value is ${s['d_Vmax']}\, \sigma_F^2$, at the threshold), the budget at the threshold is ${s['d_Sfold']}$, and $(D - D_{{\mathrm{{crit}}}}) / \sqrt{{\lambda_{{\mathrm{{crit}}}} - \lambda}}$ is {s['d_sqrt']} at $\lambda / \lambda_{{\mathrm{{crit}}}} = 0.99$, $0.999$ and $0.9999$, the square-root law of part~(ii) of that theorem. Read with a period of one minute, the economy at the threshold has $\rho = {s['d_rho']}$ and $R^2_n = {s['d_r2']}$ for $n = {s['n']}$: a market at the edge of a liquidity collapse inside the day would show no feedback in a daily record. This is a calibration of the model. It is not evidence that any market is in that state.

\paragraph{{Numerical check of the proposition.}} The root $\rho$ is the spectral radius of the economy's state matrix: for $|z| \ge \rho$ and $z \ne \rho$, $|\sum_j c_j z^{{-j}}| < \sum_j c_j \rho^{{-j}} = 1$, because $c_1 > 0$. The check computes $\rho$ that way. Over {s['a_trials']} random economies with one to four classes, half of them with $a = 0$, the spectral radius lies inside the bracket of part~(i) (largest violation of the upper end {within(s['a_slack'])}, rounding), {impulse_check}, the predictable share of the close computed from the state covariance agrees with $R^2_n$ computed from the impulse response to within {within(s['a_identity'])}, two computations of the impulse response agree to within {within(s['a_two'])}, and for one class with $a = 0$ the spectral radius differs from $1 - (1 - S)(1 - r)$ by {within(s['a_equal'])}.

\paragraph{{What is machine-checked.}} The Lean file of this section proves ten statements in Lean~4, each from the axioms \texttt{{propext}}, \texttt{{Classical.choice}} and \texttt{{Quot.sound}} alone and with no \texttt{{sorry}} (Table~\ref{{tab:newlean}}): the two inequalities for $(1 - r)/(z - r)$; the lower and upper bounds on the loop gain; the bracket of part~(i) for a root of $G = 1$ above the memory rates; the root for one class with $a = 0$; the bound $0 \le \psi_m \le \rho^m$ of part~(ii), from the recursion and $\sum_{{j \le m}} c_j \rho^{{-j}} \le 1$; the geometric bound on every partial sum of $\sum_{{m \ge n}} \psi_m^2$; and the Cauchy--Schwarz step of part~(iii). Proved on paper only: that the root exists and is unique, the limit $\psi_m \rho^{{-m}} \to 1 / \mu$, the split of the close into the day's shocks and a part known at the previous close, the equality case of part~(iii), and that $\rho$ is the spectral radius. The numbers of this section are computed, not proved.

"""


# Supplement, Section S15 (development-period checks), after the pointer of Fix 9: one sentence. The supplement is
# at its cap of 82 pages; a longer pointer after Theorem S8.1 took it to 83.
SUPP_OLD = (r"prices then identify the impact-weighted kernel and not impacts and weights separately "
            r"(Proposition~\ref{T-prop:hetimpact}).")
SUPP_NEW = (SUPP_OLD + r" Section~\ref{T-app:aggregation} shows that a daily estimate does not bound feedback that "
            r"closes within the day.")

# Main text, Section 8.2, "Scale and the registered holdout". The main text is at its cap of 40 pages.
MAIN_OLD = (r"we do not claim that daily institutional flows destabilize Taiwanese equities.")
MAIN_NEW = (r"we do not claim that daily institutional flows destabilize Taiwanese equities. Nor does a daily "
            r"estimate bound feedback that closes within the day (Proposition~\ref{T-prop:aggregation}).")

NEWLEAN_ANCHOR = ('\\bottomrule\n\\end{longtable}}\n\n'
                  r'\section{Claims register with Lean declaration names}\label{app:claims_full}')


def newlean_row():
    n = {x: tt(x) for x in LEAN_NAMES}
    return (r"Proposition~\ref{prop:aggregation} & part~(i), the bounds on $(1 - r)/(z - r)$ ("
            + n['memory_term_lower'] + ', ' + n['memory_term_upper'] + r"), on the loop gain ("
            + n['loopGain_lower'] + ', ' + n['loopGain_upper'] + r"), the bracket for a root of $G = 1$ above the "
            r"memory rates (" + n['root_bracket'] + r") and the root for one class with $a = 0$ ("
            + n['one_class_root'] + r"); part~(ii), $0 \le \psi_m \le \rho^m$ (" + n['impulse_le_pow']
            + r"); part~(iii), the geometric bound on the tail of $\sum_m \psi_m^2$ (" + n['geom_partial_le'] + ', '
            + n['tail_energy_le'] + r") and the Cauchy--Schwarz step (" + n['corr_sq_le_share']
            + r") (\nolinkurl{PublicationRevision76.lean}, with a correspondence note) & existence and uniqueness "
            r"of the root; the limit $\psi_m \rho^{-m} \to 1/\mu$ (renewal theorem); the split of the close into "
            r"the day's shocks and a part known at the previous close; the equality case of part~(iii); every "
            r"number of the section\\" + '\n')


MAPPING_ROW_76 = (
    r"""Revision 76 (4 December 2026) & Technical Appendix Proposition T17.1, temporal aggregation: the bracket """
    r"""for the persistence in part (i), the bound on the impulse response in part (ii), and the tail bound and """
    r"""Cauchy--Schwarz step of part (iii) (\nolinkurl{PublicationRevision76.lean}, with a correspondence note) """
    r"""& existence and uniqueness of the root; the renewal limit; the split of the close; the equality case; """
    r"""the numbers of the section, which are computed, not proved\\""")


def mapping_table():
    """One more row of the archive table lean_mapping_table.tex, after the row of Revision 75."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if t.count(end) != 1 or 'Revision 75 ' not in t or 'Revision 76' in t:
        raise SystemExit('aggregation_1204 [mapping_table]: unexpected state of lean_mapping_table.tex')
    p.write_text(t.replace(end, MAPPING_ROW_76 + '\n' + end))


if __name__ == '__main__':
    print(json.dumps(strings(), indent=1))
