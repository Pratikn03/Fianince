"""Fix 11 of the master plan of 4 December 2026: the trailing-mean filter and the sign of the foreign response.

Adds Technical Appendix Section app:stationarity, a post hoc analysis that leaves the registered specification and
every reported table as they are, and one pointer each in the supplement and the main text. Every number is read
from files that scripts wrote; none is typed here:
  ceiling_suite/p1_empirics/results/p1_stationarity_local.json    placebo and over-differencing (p1_stationarity_checks.py)
  ceiling_suite/p1_empirics/results/p1_stationarity_horizon.json  simulation at the saved distributed-lag estimates
  ceiling_suite/p1_empirics/results/p1_dev_checks_results.json    saved development-period specifications (28 November)
  ceiling_suite/p1_empirics/results/p1m_a1_partB_results.json     saved development-period distributed lags (22 November)
The per-stock tests of the plan need the development panel and were not run; the section says so.
"""
import json
import math
from pathlib import Path

from aggregation_1204 import small

HERE = Path(__file__).resolve().parent
EMP = HERE.parents[1] / 'p1_empirics'
LOC = EMP / 'results' / 'p1_stationarity_local.json'
HOR = EMP / 'results' / 'p1_stationarity_horizon.json'
DEV = EMP / 'results' / 'p1_dev_checks_results.json'
DL = EMP / 'results' / 'p1m_a1_partB_results.json'
BOUND = 0.02                                   # the plan's bound on the placebo's sum of price coefficients
CLASSES = ('Foreign', 'Trust', 'Dealers')
NAMES = {'Foreign': 'Foreign', 'Trust': 'Investment trusts', 'Dealers': 'Dealers'}


def load():
    return tuple(json.loads(p.read_text()) for p in (LOC, HOR, DEV, DL))


def f(x, n):
    """x with n decimals, with a true minus sign in math mode."""
    return f'{x:.{n}f}'


def ci(v, n):
    return f'[{v[0]:.{n}f}, {v[1]:.{n}f}]'


def msd(v, n=4):
    return rf"${f(v['mean'], n)}$ (${f(v['sd'], n)}$)"


def msd_small(mean, sd):
    return rf"${small(mean)}$ (${small(sd)}$)"


def strings(loc=None, hor=None):
    """Every number of the section, as printed. Test T11.1 compares these with a fresh run of the scripts."""
    l0, h0, dev, dl = load()
    loc, hor = loc or l0, hor or h0
    if loc['smoke'] or hor['smoke']:
        raise SystemExit('stationarity_1204: a results file is a smoke run')
    a1, a2 = loc['A1'], loc['A2']
    base, fd, fdl = (dev['specs'][k] for k in ('baseline', 'first_differenced_all_days', 'first_differenced'))
    bci, fci, lci = (s['bootstrap']['ci'] for s in (base, fd, fdl))
    s = {'stocks': str(hor['stocks']), 'days': str(hor['days']), 'panels': str(a1['rw_trailing']['panels']),
         'bound': f'{BOUND:g}'}
    assert hor['panels'] == a1['rw_trailing']['panels'] == a2['simulated_level_spec']['panels']
    assert dev['period'] == ['20130102', '20161230'] and dl['period'] == ['20130102', '20161230']

    # placebo
    rows = []
    for key, name in (('rw_trailing', 'Random walk; registered proxy'),
                      ('rw_differenced', 'Random walk; first-differenced proxy'),
                      ('wn_trailing', 'White noise; registered proxy')):
        d = a1[key]
        rows.append((name, msd(d['sum_a']), rf"${f(d['w']['mean'][0], 4)}$ (${f(d['w']['sd'][0], 4)}$)",
                     msd_small(d['kappa']['mean'], d['kappa']['sd']), msd_small(d['U']['mean'], d['U']['sd'])))
    s['placebo_rows'] = rows
    s['dev_rows'] = [('Development estimate; registered proxy', f(bci['sum_a']['est'], 4), f(bci['w_Foreign']['est'], 4),
                      f(bci['kappa']['est'], 4), f(bci['U']['est'], 4)),
                     ('Development estimate; first-differenced proxy', f(fci['sum_a']['est'], 4),
                      f(fci['w_Foreign']['est'], 4), f(fci['kappa']['est'], 4), f(fci['U']['est'], 4))]
    s['rw_sum'], s['rd_sum'], s['wn_sum'] = (f(a1[k]['sum_a']['mean'], 4) for k in
                                             ('rw_trailing', 'rw_differenced', 'wn_trailing'))
    s['first_order'] = f(a1['random_walk_first_order_value'], 4)
    s['dev_sum'], s['dev_sum_ci'] = f(bci['sum_a']['est'], 4), ci(bci['sum_a']['ci95'], 4)
    s['placebo_inside_dev'] = bci['sum_a']['ci95'][0] <= a1['rw_trailing']['sum_a']['mean'] <= bci['sum_a']['ci95'][1]
    s['wn_meets'] = abs(a1['wn_trailing']['sum_a']['mean']) < BOUND
    s['rd_meets'] = abs(a1['rw_differenced']['sum_a']['mean']) < BOUND
    s['rw_meets'] = abs(a1['rw_trailing']['sum_a']['mean']) < BOUND
    assert s['rd_meets'] == a1['T11_1_passed']
    s['rw_w'] = (f(a1['rw_trailing']['w']['mean'][0], 3), f(a1['rw_trailing']['w']['sd'][0], 3))
    s['rd_w'] = (f(a1['rw_differenced']['w']['mean'][0], 3), f(a1['rw_differenced']['w']['sd'][0], 3))
    umax = max(abs(a1[k]['U']['mean']) for k in ('rw_trailing', 'rw_differenced', 'wn_trailing'))
    s['u_bound'] = rf'10^{{{math.ceil(math.log10(umax))}}}'
    s['dev_U'] = f(bci['U']['est'], 4)
    s['dev_w'], s['dev_w_ci'] = f(bci['w_Foreign']['est'], 3), ci(bci['w_Foreign']['ci95'], 3)
    s['dev_wd'], s['dev_wd_ci'] = f(fci['w_Foreign']['est'], 3), ci(fci['w_Foreign']['ci95'], 3)
    s['dev_wl'], s['dev_wl_ci'] = f(lci['w_Foreign']['est'], 3), ci(lci['w_Foreign']['ci95'], 3)
    s['seed1'], s['seed2'], s['seed3'] = '20261204', '20261205', str(hor['seed'])

    # over-differencing
    lev, dif = a2['simulated_level_spec'], a2['simulated_first_differenced_spec']
    s['a2_truth'] = f(a2['truth']['w'][0], 3)
    s['a2_lev'] = (f(lev['w']['mean'][0], 3), f(lev['w']['sd'][0], 3))
    s['a2_dif'] = (f(dif['w']['mean'][0], 3), f(dif['w']['sd'][0], 3))
    s['a2_ratio'] = f'{100 * a2["ratio_to_level_response"]:.0f}'
    s['a2_same_sign'] = not a2['sign_change_is_what_over_differencing_produces']

    # two horizons
    by = hor['by_class']
    s['h_rows'], s['sim_rows'] = [], []
    for c in CLASSES:
        r = by[c]
        est = lambda v, iv: rf"${f(v, 3)}$ ${ci(iv, 3)}$"
        sim = lambda d: rf"${f(d['simulated_mean'], 3)}$ (${f(d['simulated_sd'], 3)}$)"
        fdr, lvr = r['first_differenced'], r['level']
        s['h_rows'].append((NAMES[c], rf"${f(r['beta_1'], 3)}$", est(r['sum_beta'], r['sum_beta_ci95']),
                            rf"${f(r['implied_response_to_last_change'], 3)}$", est(fdr['saved'], fdr['saved_ci95'])))
        s['sim_rows'].append((NAMES[c], sim(lvr), est(lvr['saved'], lvr['saved_ci95']), sim(fdr),
                              est(fdr['saved'], fdr['saved_ci95'])))
        s[c] = {'b1': f(r['beta_1'], 3), 'sum': f(r['sum_beta'], 3), 'sum_ci': ci(r['sum_beta_ci95'], 3),
                'imp': f(r['implied_response_to_last_change'], 3),
                'imp_inside': r['implied_inside_first_differenced_ci95'],
                'fd': f(r['first_differenced']['saved'], 3), 'fd_ci': ci(r['first_differenced']['saved_ci95'], 3),
                'lev': f(r['level']['saved'], 3), 'lev_ci': ci(r['level']['saved_ci95'], 3),
                'sim_lev': f(r['level']['simulated_mean'], 3), 'sim_lev_sd': f(r['level']['simulated_sd'], 3),
                'sim_fd': f(r['first_differenced']['simulated_mean'], 3),
                'sim_fd_sd': f(r['first_differenced']['simulated_sd'], 3),
                'lev_inside': r['level']['inside_saved_ci95'], 'fd_inside': r['first_differenced']['inside_saved_ci95'],
                'lev_sign': r['level']['same_sign'], 'fd_sign': r['first_differenced']['same_sign'],
                'lev_side': 'below' if r['level']['simulated_mean'] < r['level']['saved_ci95'][0] else
                            ('above' if r['level']['simulated_mean'] > r['level']['saved_ci95'][1] else 'inside'),
                'fd_end': f(r['first_differenced']['saved_ci95'][1], 3)}
    fo = by['Foreign']
    imp, sums = fo['implied_response_other_runs'], fo['sum_beta_other_runs']
    s['imp_range'] = (f(min(imp.values()), 2), f(max(imp.values()), 2))
    s['sum_range'] = (f(min(sums.values()), 3), f(max(sums.values()), 3))
    s['n_runs'] = len(imp)
    s['signs_all'] = all(by[c][k]['same_sign'] for c in CLASSES for k in ('level', 'first_differenced'))
    s['rule_met'] = hor['two_horizon_reading_accounts_for_the_foreign_estimates']
    econ = hor['economy']
    s['econ_U'] = f(econ['kappa'] * sum(sum(b) for b in econ['beta']), 4)
    s['sim_fd_U'] = (f(hor['simulated_first_differenced_spec']['U']['mean'], 4),
                     f(hor['simulated_first_differenced_spec']['U']['sd'], 4))
    s['dev_fd_U'], s['dev_fd_U_ci'] = f(fci['U']['est'], 4), ci(fci['U']['ci95'], 4)

    # reading
    prim = dl['runs']['primary']['bootstrap']['ci']['H_Foreign']
    s['dl_H'], s['dl_H_ci'] = f(prim['est'], 4), ci(prim['ci95'], 4)
    s['dl_H_positive_all'] = all(r['bootstrap']['ci']['H_Foreign']['ci95'][0] > 0 for r in dl['runs'].values())
    s['dev_fdl_H'], s['dev_fdl_H_ci'] = f(lci['H_Foreign']['est'], 4), ci(lci['H_Foreign']['ci95'], 4)
    s['sum_excludes_zero'] = fo['sum_beta_ci95'][0] > 0
    s['pooled_r'] = [f(bci[f'r_{c}']['est'], 2) for c in CLASSES]
    return s


def _yes(flag, a, b):
    return a if flag else b


def tex_section():
    s = strings()
    F, T, D = s['Foreign'], s['Trust'], s['Dealers']
    if not (s['a2_same_sign'] and s['signs_all'] and s['sum_excludes_zero'] and s['dl_H_positive_all']
            and s['placebo_inside_dev'] and s['wn_meets'] and s['rd_meets'] and not s['rw_meets']
            and F['imp_inside'] and T['imp_inside'] and not D['imp_inside'] and not s['rule_met']
            and F['fd_inside'] and not F['lev_inside'] and T['lev_inside'] and T['fd_inside']
            and not D['lev_inside'] and not D['fd_inside']):
        raise SystemExit('stationarity_1204: a result differs from what the section text says; rewrite the text')
    prow = '\n'.join(rf'{n} & {a} & {w} & {k} & {u}\\' for n, a, w, k, u in s['placebo_rows'])
    drow = '\n'.join(rf'{n} & ${a}$ & ${w}$ & ${k}$ & ${u}$\\' for n, a, w, k, u in s['dev_rows'])
    hrow = '\n'.join(' & '.join(row) + r'\\' for row in s['h_rows'])
    srow = '\n'.join(' & '.join(row) + r'\\' for row in s['sim_rows'])
    t = r"""\section{The trailing-mean filter and the sign of the foreign response: a post hoc analysis}\label{app:stationarity}

The Taiwan calibration (Main Section~\ref{M-sec:taiwan}; Section~\ref{S-app:barrier}) measures a stock's pricing error by a proxy: its basis against the index minus the trailing 60-day mean of that basis. Two limits of the calibration are stated where it is reported. The proxy's persistence is close to what the filter gives a random walk (main-text footnote~\ref{M-fn:persist}), and under first differencing the foreign response changes sign (Table~\ref{S-tab:p1m_sensitivity}). This section reports checks of both. They were written and run on 4~December~2026, after the calibration and the registered holdout were reported. They are post hoc and not registered, and they leave the registered specification and every reported table as they are. No market data were opened for them: they use synthetic panels and development-period estimates (2013--2016) that were already saved. The tests that need the development panel itself were not run; the last paragraph lists them.

\paragraph{Panels with no feedback through the pipeline.} Synthetic panels of the development panel's size (<<stocks>> stocks, <<days>> days) are passed through the preprocessing and the estimator of the calibration, unchanged. In every panel the three classes' flows are noise that is independent of prices, with the standard deviations of the calibration's flow residuals, so there is no feedback to find. Three designs were fixed in the script before any value was computed, each with <<panels>> panels (seed <<seed1>>): the log price is a random walk and the proxy is the registered one; the same panels with the proxy replaced by its first difference; and the log price is white noise around a constant, with the registered proxy. Table~\ref{tab:nofeedback} gives the mean and the standard deviation over panels.

\begin{table}[!htbp]
\centering
\caption{Synthetic panels with no feedback through the preprocessing and the estimator of the Taiwan calibration: flows independent of prices (mean over <<panels>> panels, standard deviation in parentheses).}
\label{tab:nofeedback}
\resizebox{\linewidth}{!}{%
\begin{tabular}{@{}lcccc@{}}
\toprule
Design & $\sum_{j \le 5} \hat a_j$ & $\hat w_{\mathrm F}$ & $\hat\kappa$ & $\hat U$\\
\midrule
<<prow>>
\midrule
<<drow>>
\bottomrule
\end{tabular}}

\vspace{2pt}\parbox{\linewidth}{\footnotesize $\sum_{j \le 5} \hat a_j$ is the sum of the five price coefficients, $\hat w_{\mathrm F}$ the foreign response, $\hat\kappa$ the lagged-flow impact and $\hat U$ the feedback. The last two rows are the saved development-period estimates (2013--2016) under the same two proxies, for comparison; the first-differenced row uses all days.}
\end{table}

Four things follow. First, the filter does not create persistence out of white noise: the five price coefficients then sum to $<<wn_sum>>$. Second, given a random walk it returns $<<rw_sum>>$, close to the first-order value $118/121 = <<first_order>>$ of footnote~\ref{M-fn:persist}. The development estimate is $<<dev_sum>>$ $<<dev_sum_ci>>$, and the value for the random walk lies inside that interval. The estimated persistence is therefore what a basis with a unit root and no feedback returns. It does not separate a slowly corrected pricing error from a permanent change in a stock's value relative to the index, which is why Main Section~\ref{M-sec:taiwan} does not read the budget of $0.97$ as closeness to instability. Third, the revision plan set a bound of $<<bound>>$ on the absolute value of this sum when the input is pure noise. White noise through the registered proxy meets it, a random walk through the registered proxy does not, and a random walk through the first-differenced proxy does ($<<rd_sum>>$). Fourth, in no design does the pipeline create a response or a feedback where there is none. The foreign response has mean $<<rw_w0>>$ (standard deviation $<<rw_w1>>$) with the registered proxy and $<<rd_w0>>$ ($<<rd_w1>>$) with the first-differenced one, against development estimates of $<<dev_w>>$ and $<<dev_wd>>$; the feedback $\hat U$ has a mean below $<<u_bound>>$ in absolute value in each design, against $<<dev_U>>$. The flows of these panels are independent of prices at every lead and lag. It shows that the filter alone produces neither estimate. It does not show that the Taiwan estimates are free of other biases.

\paragraph{Is the change of sign produced by differencing?} If flows respond to the level of the proxy and the rule is estimated on its first difference, the regressor is over-differenced. To see what that does, the level model was simulated at the saved development estimates (the five price coefficients, $\kappa$, the three rules and the residual variances; <<stocks>> stocks, <<days>> days after a burn-in of 300, <<panels>> panels, seed <<seed2>>), and both specifications were estimated on it. Estimated in levels, the foreign response is $<<a2_lev0>>$ (standard deviation $<<a2_lev1>>$ over panels; the value simulated is $<<a2_truth>>$). Estimated in first differences it is $<<a2_dif0>>$ ($<<a2_dif1>>$): $<<a2_ratio>>\%$ of the level response, with the same sign. The development estimate under first differencing is $<<dev_wd>>$ $<<dev_wd_ci>>$ on all days and $<<dev_wl>>$ $<<dev_wl_ci>>$ with price-limit days excluded. Differencing a level response attenuates it and does not reverse it. The negative estimate is not an effect of over-differencing.

\paragraph{Two horizons in the saved estimates.} The distributed-lag estimates of Section~\ref{S-app:barrier} (development period; ten lags of the proxy and second-order autoregressive errors for each class; run on 22~November~2026 under their own protocol) let the response differ by lag. For any coefficients,
\[
  \sum_{j=1}^{J} \beta_j x_{t-j} = \Big(\sum_{j=1}^{J} \beta_j\Big) x_{t-1} - \sum_{j=2}^{J} \Big(\sum_{k=j}^{J} \beta_k\Big) (x_{t-j+1} - x_{t-j}),
\]
so the response to a standing deviation is $\sum_j \beta_j$ and the response to the previous day's change $x_{t-1} - x_{t-2}$ is $-\sum_{k \ge 2} \beta_k$. The upper panel of Table~\ref{tab:horizons} applies the identity to the saved estimates. For foreign investors the first coefficient is $<<F.b1>>$ and the sum is $<<F.sum>>$ $<<F.sum_ci>>$: a response of $<<F.imp>>$ to the previous day's change and of $<<F.sum>>$ to a standing deviation. The first-differenced specification, which has the change alone, gives $<<F.fd>>$ $<<F.fd_ci>>$, and the implied value lies inside that interval. The same holds for investment trusts ($<<T.imp>>$ against $<<T.fd>>$ $<<T.fd_ci>>$). For dealers the signs agree and the implied value, $<<D.imp>>$, lies outside the interval ($<<D.fd>>$ $<<D.fd_ci>>$). In the <<n_runs_word>> saved runs (five, ten and twenty lags; first- and second-order errors) the foreign implied response is between $<<imp_lo>>$ and $<<imp_hi>>$ and the foreign sum between $<<sum_lo>>$ and $<<sum_hi>>$. The two regressions differ in their error terms (autoregressive errors in one, the lagged flow in the other), so this is a comparison and not an identity, and the implied response has no interval of its own because none was saved.

\begin{table}[!htbp]
\centering
\caption{Two horizons in the saved development-period estimates (2013--2016), and a simulation at the saved distributed-lag estimates.}
\label{tab:horizons}
\resizebox{\linewidth}{!}{%
\begin{tabular}{@{}lcccc@{}}
\toprule
\multicolumn{5}{@{}l}{\emph{Saved estimates}}\\
Class & $\hat\beta_1$ & $\sum_j \hat\beta_j$ [95\%] & $-\sum_{k \ge 2} \hat\beta_k$ & First-differenced $\hat w$ [95\%]\\
\midrule
<<hrow>>
\midrule
\multicolumn{5}{@{}l}{\emph{Simulation at the saved distributed-lag estimates}}\\
Class & Level, simulated & Level, saved & First-differenced, simulated & First-differenced, saved\\
\midrule
<<srow>>
\bottomrule
\end{tabular}}

\vspace{2pt}\parbox{\linewidth}{\footnotesize Upper panel: $\hat\beta_j$ are the ten-lag distributed-lag coefficients (second-order autoregressive errors); $-\sum_{k \ge 2} \hat\beta_k$ is the response to the previous day's change that they imply; the last column is the response in the first-differenced specification, all days. Lower panel: the response $\hat w$ of the level and of the first-differenced specification, estimated on <<panels>> panels simulated from the saved distributed-lag estimates (mean, with the standard deviation over panels in parentheses), beside the saved estimate. Intervals are the saved date-block bootstrap intervals.}
\end{table}

\paragraph{A simulation at the saved distributed-lag estimates.} As a check of this reading, the saved distributed-lag estimates were taken as the economy (the calibration's price equation; ten-lag rules with second-order autoregressive errors for the three classes; <<stocks>> stocks, <<days>> days after a burn-in of 300, <<panels>> panels, seed <<seed3>>), and the level and the first-differenced specifications were estimated on it. The rule was fixed in the script before the run: the reading accounts for the two foreign estimates if the simulated response has the sign of the development estimate in both specifications and lies inside its 95\% interval in both. The signs are reproduced in both specifications for all three classes (Table~\ref{tab:horizons}, lower panel). For foreign investors the first-differenced response is $<<F.sim_fd>>$ (standard deviation $<<F.sim_fd_sd>>$ over panels), inside the interval $<<F.fd_ci>>$ at its edge, and the level response is $<<F.sim_lev>>$ ($<<F.sim_lev_sd>>$), <<F.lev_side>> the interval $<<F.lev_ci>>$ around $<<F.lev>>$. The rule is therefore not met. The ten-lag form reproduces the change of sign and the size of the first-differenced estimate; it does not reproduce the size of the level estimate. For investment trusts both simulated responses lie inside their intervals, and for dealers neither does. The simulated economy's contribution to the budget is positive, $\kappa \sum_c \sum_j \beta_{c,j} = <<econ_U>>$, and on it the first-differenced specification returns a feedback of $<<sim_fd_U0>>$ ($<<sim_fd_U1>>$). The development estimate under that specification is $<<dev_fd_U>>$ $<<dev_fd_U_ci>>$.

\paragraph{Reading.} In the development data the foreign response has two horizons: negative to the previous day's price change and positive to a standing deviation. The level specification reports mostly the second and the first-differenced specification the first. Neither figure alone is the foreign feedback, and the change of sign between them is a difference of horizon and not an effect of the filter or of differencing. The budget $S$ is the loop gain at frequency zero, where only the sum of the responses enters. In the specification that has both horizons the foreign contribution to it is $<<dl_H>>$ $<<dl_H_ci>>$ (Section~\ref{S-app:barrier}), and its interval lies above zero in each of the <<n_runs_word>> saved runs. The figure of $<<dev_fdl_H>>$ $<<dev_fdl_H_ci>>$ under first differencing (Main Section~\ref{M-sec:taiwan}) is the contribution in a model where flows respond to changes only. That model sets the response to a standing deviation to zero, and the saved interval for that response, $<<F.sum_ci>>$, excludes zero. Three things stay open. The saved estimates do not say whether the first-day response is contrarian trading, the splitting of parent orders or something else. The ten-lag form does not account for the size of the level estimate. And a kernel that is negative at the first lag and positive after it is not a mixture of exponential memories with positive weights: for the foreign class the statements for weights of both signs apply, under which a budget below one excludes a root at frequency zero and is not sufficient for stability (Proposition~\ref{prop:hetimpact}(vi)).

\paragraph{What was not run.} The revision plan also asks for unit-root and stationarity tests (augmented Dickey--Fuller and KPSS) on every stock's class flows, for the share of stocks whose own persistence estimate is below one in absolute value, and for the response at lags 0, 1, 2, 3 and 5. These need the development panel stock by stock. The replication files hold the saved estimates and not the assembled panel, and the tests were not run. They are written: \nolinkurl{p1_stationarity_checks.py} has the per-stock tests, a pooled rule with the level and the last change together, local projections at the five lags and the rules on the innovations of the proxy, each with its pass rule fixed in the script, and \nolinkurl{P1_Stationarity_Colab.ipynb} runs them on 2013--2016 only and requests nothing later. Offline tests on synthetic economies check the code. No statement in this paper rests on these tests. The pooled persistence estimates of the calibration are $<<r0>>$, $<<r1>>$ and $<<r2>>$ for the three classes. The per-stock instrumental-variable estimates of the registered test (Table~\ref{S-tab:p1t_all}) come from a different estimator; they are erratic in the fit period and in the holdout, and they are reported there as registered.

"""
    words = ('zero', 'one', 'two', 'three', 'four', 'five')
    rep = {'prow': prow, 'drow': drow, 'hrow': hrow, 'srow': srow,
           'rw_w0': s['rw_w'][0], 'rw_w1': s['rw_w'][1], 'rd_w0': s['rd_w'][0], 'rd_w1': s['rd_w'][1],
           'a2_lev0': s['a2_lev'][0], 'a2_lev1': s['a2_lev'][1], 'a2_dif0': s['a2_dif'][0], 'a2_dif1': s['a2_dif'][1],
           'imp_lo': s['imp_range'][0], 'imp_hi': s['imp_range'][1], 'sum_lo': s['sum_range'][0],
           'sum_hi': s['sum_range'][1], 'n_runs_word': words[s['n_runs']],
           'sim_fd_U0': s['sim_fd_U'][0], 'sim_fd_U1': s['sim_fd_U'][1],
           'r0': s['pooled_r'][0], 'r1': s['pooled_r'][1], 'r2': s['pooled_r'][2]}
    for k, v in s.items():
        if isinstance(v, str):
            rep[k] = v
    for c, short in (('Foreign', 'F'), ('Trust', 'T'), ('Dealers', 'D')):
        for k, v in s[c].items():
            if isinstance(v, str):
                rep[f'{short}.{k}'] = v
    for k, v in rep.items():
        t = t.replace(f'<<{k}>>', v)
    if 'placebo' in t.lower():
        raise SystemExit('stationarity_1204: audit check 58 forbids the word placebo in the papers')
    if '<<' in t:
        raise SystemExit('stationarity_1204: unfilled placeholder ' + t[t.index('<<'):t.index('<<') + 30])
    return t


SUPP_OLD = r"the ratio of tag to price information stays above $10^5$ in every specification."
SUPP_NEW = SUPP_OLD + r" Section~\ref{T-app:stationarity} reads the change of sign as a difference of horizon."
MAIN_OLD = r"and no composition with nonnegative weights matches the record."
MAIN_NEW = (r"and no composition with nonnegative weights matches the record (the two specifications measure the "
            r"response at different horizons; Section~\ref{T-app:stationarity}).")
