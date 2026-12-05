"""Fix 5 of the master plan of 4 December 2026: the sample requirement without the Gaussian draw.

Reads the two saved runs of ceiling_suite/p1_injection/posthoc_noise_robustness.py and, since the 21 days of the
registered test were recovered from the authors' archive of the registered run, the saved run 3 of
posthoc_noise_registered_days.py with its description of that archive. Writes, from them alone, the Technical
Appendix section (text and table) and the sentences added to the Online Supplement. No number is typed here:
every figure in the output is formatted from the saved results or from the registered specification. The registered
test and its table are not touched.
"""
import json
from pathlib import Path

import numpy as np

INJ = Path(__file__).resolve().parents[2] / 'p1_injection'
RUN1 = INJ / 'results' / 'I1_posthoc_noise_robustness.json'
RUN2 = INJ / 'results' / 'I1_posthoc_noise_robustness_centred.json'
RUN3 = INJ / 'results' / 'I1_posthoc_noise_registered_days.json'
ARCH3 = INJ / 'results' / 'I1_posthoc_noise_registered_days_archive.json'
RUN4 = INJ / 'results' / 'I1_posthoc_noise_stationary.json'
STATIONARY = ('sb12', 'sb60')
REGISTERED = INJ / 'results' / 'I1_injection_test.json'
HEAVY = ('windows', 'block12', 'block60', 'garch_t3', 'garch_t4', 'garch_t5')
EMPIRICAL = ('windows', 'block12', 'block60')
THEORY = {'K2': -6.0, 'K3': -10.0}
LABEL = {'gaussian': 'Gaussian control', 'windows': 'Independent windows', 'block12': 'Moving blocks of 12',
         'block60': 'Moving blocks of 60', 'garch_t3': r'GARCH, $\nu=3$',
         'garch_t4': r'GARCH, $\nu=4$', 'garch_t5': r'GARCH, $\nu=5$',
         'sb12': 'Stationary, mean 12', 'sb60': 'Stationary, mean 60'}
ORDER = ('windows', 'block12', 'block60', 'garch_t3', 'garch_t4', 'garch_t5', 'gaussian')


def load():
    return json.loads(RUN1.read_text()), json.loads(RUN2.read_text())


def load3():
    return json.loads(RUN3.read_text()), json.loads(ARCH3.read_text())


def load4():
    return json.loads(RUN4.read_text())


def num(x, d=2):
    s = f'{abs(x):.{d}f}'
    return ('-' if x < 0 and float(s) != 0 else '') + s


def integer(n):
    return f'{int(round(n)):,}'.replace(',', '{,}')


def ols_se(d_eta, ns):
    x, y = np.log(np.array(d_eta)), np.log(np.array(ns))
    b, a = np.polyfit(x, y, 1)
    res = y - (a + b * x)
    return float(np.sqrt(res @ res / (len(x) - 2) / ((x - x.mean()) @ (x - x.mean()))))


def facts():
    """Everything the text states, computed from the two saved runs."""
    r1, r2 = load()
    f = {'pool': r2['noise_pool'], 'garch': r2['design']['garch'], 'seeds': (r1['seed'], r2['seed']),
         'reps': r2['design']['reps'], 'n_boot': r2['design']['n_boot']}
    f['grid_end'] = float(np.unique(np.round(2.0 ** (np.arange(60) / 2)))[-1])
    for tag, run in (('run1', r1), ('run2', r2)):
        arms = run['arms']
        g = {}
        for K in ('K2', 'K3'):
            sl = {a: arms[a].get(f'{K}_price_slope') for a in HEAVY if f'{K}_price_slope_ci95' in arms[a]}
            ci = {a: arms[a][f'{K}_price_slope_ci95'] for a in sl}
            g[K] = dict(slopes=sl, ci=ci, lo=min(sl.values()), hi=max(sl.values()),
                        within10=[a for a in sl if abs(sl[a] - THEORY[K]) <= 0.1 * abs(THEORY[K])],
                        covers=[a for a in sl if ci[a][0] <= THEORY[K] <= ci[a][1]],
                        se=[ols_se(arms[a][f'{K}_price_d_eta'], arms[a][f'{K}_price_N_star']) for a in sl],
                        missing=[a for a in HEAVY if a not in sl])
            ratios = [n / m for a in sl for n, m in zip(arms[a][f'{K}_price_N_star'],
                                                        arms['gaussian'][f'{K}_price_N_star'])]
            g[K]['ratio_to_gaussian'] = (min(ratios), max(ratios))
        tg = [n for a in HEAVY for n in arms[a]['K2_tagged_N_star']]
        g['tagged'] = (min(tg), max(tg), max(arms[a]['K2_tagged_max_over_min'] for a in HEAVY))
        ke = [v for a in EMPIRICAL for v in arms[a]['draw_excess_kurtosis'].values()]
        g['kurt_empirical'] = (min(ke), max(ke))
        g['kurt'] = {a: arms[a]['draw_excess_kurtosis'] for a in HEAVY}
        g['n_intervals'] = sum(len(g[K]['slopes']) for K in ('K2', 'K3'))
        g['n_cover'] = sum(len(g[K]['covers']) for K in ('K2', 'K3'))
        g['not_cover'] = [(K, a) for K in ('K2', 'K3') for a in g[K]['slopes'] if a not in g[K]['covers']]
        f[tag] = g
    w1 = r1['arms']['windows']
    f['run1_windows_missing'] = {K: [d for d, n in zip(w1[f'{K}_price_d_eta'], w1[f'{K}_price_N_star']) if n is None]
                                 for K in ('K2', 'K3')}
    f['run1_windows_last_rate'] = {K: [p[-1] for p, n in zip(w1[f'{K}_price_failure_paths'], w1[f'{K}_price_N_star'])
                                       if n is None] for K in ('K2', 'K3')}
    diag = r2['diagnosis_of_run_1_windows_arm']
    f['diag'] = diag
    f['diag_matches'] = all([d for d, bad in zip(diag[f'windows_{K}']['d_eta'], diag[f'windows_{K}']['fails_at_limit'])
                             if bad] == f['run1_windows_missing'][K] for K in ('K2', 'K3'))
    f['diag_blocks_ok'] = not any(any(diag[f'{a}_{K}']['fails_at_limit']) for a in ('block12', 'block60')
                                  for K in ('K2', 'K3'))
    f['mean_windows_max'] = max(abs(v) for K in ('K2', 'K3') for v in diag[f'windows_{K}']['window_mean'])
    bm = [abs(v) for a in ('block12', 'block60') for K in ('K2', 'K3') for v in diag[f'{a}_{K}']['window_mean']]
    f['mean_blocks'] = (min(bm), max(bm))
    regfile = json.loads(REGISTERED.read_text())
    reg = regfile['metrics']
    f['registered'] = dict(n_changes=reg['n_changes'], days=len(reg['days']),
                           K2=reg['arms']['real']['slope_K2_price'], K3=reg['arms']['real']['slope_K3_price'],
                           date=regfile['timestamp_utc'][:10])
    r3, arch = load3()
    arms = r3['arms']
    g = {'pool': r3['noise_pool'], 'seed': r3['seed'], 'arch': arch, 'diag': r3['diagnosis_uncentred_limit']}
    assert r3['noise_pool']['check_against_registered_result']['passed'] and r3['centred'] and not r3['smoke']
    for K in ('K2', 'K3'):
        sl = {a: arms[a][f'{K}_price_slope'] for a in EMPIRICAL if f'{K}_price_slope_ci95' in arms[a]}
        ci = {a: arms[a][f'{K}_price_slope_ci95'] for a in sl}
        g[K] = dict(slopes=sl, ci=ci, lo=min(sl.values()), hi=max(sl.values()),
                    within10=[a for a in sl if abs(sl[a] - THEORY[K]) <= 0.1 * abs(THEORY[K])],
                    covers=[a for a in sl if ci[a][0] <= THEORY[K] <= ci[a][1]],
                    se=[ols_se(arms[a][f'{K}_price_d_eta'], arms[a][f'{K}_price_N_star']) for a in sl],
                    missing=[a for a in EMPIRICAL if a not in sl])
    tg = [n for a in EMPIRICAL for n in arms[a]['K2_tagged_N_star']]
    g['tagged'] = (min(tg), max(tg), max(arms[a]['K2_tagged_max_over_min'] for a in EMPIRICAL))
    g['kurt'] = {a: arms[a]['draw_excess_kurtosis'] for a in EMPIRICAL}
    g['n_intervals'] = sum(len(g[K]['slopes']) for K in ('K2', 'K3'))
    g['n_cover'] = sum(len(g[K]['covers']) for K in ('K2', 'K3'))
    g['not_cover'] = [(K, a) for K in ('K2', 'K3') for a in g[K]['slopes'] if a not in g[K]['covers']]
    f['run3'] = g
    r4 = load4()
    arms4 = r4['arms']
    assert (r4['noise_pool']['check_against_registered_result']['passed'] and not r4['smoke'] and r4['run'] == 4
            and r4['noise_pool']['files_sha256'] == r3['noise_pool']['files_sha256'])
    h = {'pool': r4['noise_pool'], 'seed': r4['seed'], 'design': r4['design']}
    for K in ('K2', 'K3'):
        sl = {a: arms4[a][f'{K}_price_slope'] for a in STATIONARY if f'{K}_price_slope_ci95' in arms4[a]}
        ci = {a: arms4[a][f'{K}_price_slope_ci95'] for a in sl}
        h[K] = dict(slopes=sl, ci=ci, lo=min(sl.values()), hi=max(sl.values()),
                    within10=[a for a in sl if abs(sl[a] - THEORY[K]) <= 0.1 * abs(THEORY[K])],
                    covers=[a for a in sl if ci[a][0] <= THEORY[K] <= ci[a][1]],
                    steeper=[a for a in sl if ci[a][1] < THEORY[K]],
                    missing=[a for a in STATIONARY if a not in sl])
    tg4 = [n for a in STATIONARY for n in arms4[a]['K2_tagged_N_star']]
    h['tagged'] = (min(tg4), max(tg4))
    h['kurt'] = {a: arms4[a]['draw_excess_kurtosis'] for a in STATIONARY}
    h['kurt_below'] = {a: [n for n, v in arms4[a]['draw_excess_kurtosis'].items() if v <= 15] for a in STATIONARY}
    f['run4'] = h
    return f


def _cell(arm, K):
    if f'{K}_price_slope_ci95' not in arm:
        return r'none$^{\ddagger}$'
    lo, hi = arm[f'{K}_price_slope_ci95']
    return f"${num(arm[f'{K}_price_slope'])}$ $[{num(lo)}, {num(hi)}]$"


def _rows(run, order=ORDER):
    out = []
    for a in order:
        arm = run['arms'][a]
        tg = arm['K2_tagged_N_star']
        k = arm['draw_excess_kurtosis']
        kur = ', '.join(num(k[n], 1) for n in ('10000', '100000', '1000000'))
        out.append(f"{LABEL[a]} & {_cell(arm, 'K2')} & {_cell(arm, 'K3')} & {integer(min(tg))}--{integer(max(tg))} "
                   f"& {kur}\\\\")
    return '\n'.join(out)


def _spacings(v):
    v = [f'${x:g}$' for x in v]
    return v[0] if len(v) == 1 else ', '.join(v[:-1]) + ' and ' + v[-1]


def tex_section():
    r1, r2 = load()
    r3, arch = load3()
    r4 = load4()
    f = facts()
    p, g, a2, a1, a3, a4 = f['pool'], f['garch'], f['run2'], f['run1'], f['run3'], f['run4']
    assert not a4['K2']['missing'] and not a4['K3']['missing']
    assert len(a4['K2']['within10']) == 2 and len(a4['K3']['within10']) == 2
    # run 4 as it came out: both three-group intervals contain -10; both two-group intervals lie below -6; the
    # drawn kurtosis is above 15 at the three N with the mean block of 60 and not at 10^4 and 10^5 with 12
    assert a4['K3']['covers'] == ['sb12', 'sb60'] and a4['K2']['steeper'] == ['sb12', 'sb60']
    assert a4['kurt_below'] == {'sb12': ['10000', '100000'], 'sb60': []}
    assert a4['design']['mean_block_windows'] == {'sb12': 12, 'sb60': 60} and a4['design']['exact_up_to_windows'] == 2 ** 17
    k4 = {a: ', '.join(f"${num(a4['kurt'][a][n], 1)}$" for n in ('10000', '100000', '1000000')) for a in STATIONARY}
    k4 = {a: v.rsplit(', ', 1)[0] + ' and ' + v.rsplit(', ', 1)[1] for a, v in k4.items()}
    sl4 = {K: {a: f"${num(a4[K]['slopes'][a])}$ $[{num(a4[K]['ci'][a][0])}, {num(a4[K]['ci'][a][1])}]$"
               for a in STATIONARY} for K in ('K2', 'K3')}
    share4 = f"{100 * arch['ten_largest_share_of_fourth_moment']:.0f}"
    joins4 = a4['pool']['joins_between_days']
    p3, d3 = a3['pool'], a3['diag']
    chk = p3['check_against_registered_result']
    assert max(chk['lag1_autocorr_gap'].values()) < 1e-12 and not a3['K2']['missing'] and not a3['K3']['missing']
    assert len(a3['K2']['within10']) == 3 and len(a3['K3']['within10']) == 3
    assert not any(any(d3[f'{a}_{K}']['fails_at_limit']) for a in ('block12', 'block60') for K in ('K2', 'K3'))
    assert all(d3['windows_K3']['fails_at_limit'])
    w3_fail = [d for d, bad in zip(d3['windows_K2']['d_eta'], d3['windows_K2']['fails_at_limit']) if bad]
    months = ('January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October',
              'November', 'December')
    y_, m_, d_ = f['registered']['date'].split('-')
    reg_date = f'{int(d_)}~{months[int(m_) - 1]} {y_}'
    words = ('zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten')
    kw = [v for v in a3['kurt']['windows'].values()]
    kb = [v for a in ('block12', 'block60') for v in a3['kurt'][a].values()]
    cw = arch['excess_kurtosis_coverage_weights']
    assert f['diag_matches'] and f['diag_blocks_ok']
    assert a1['K2']['missing'] == ['windows'] and a1['K3']['missing'] == ['windows'] and not a2['K2']['missing']
    names = {'windows': 'independent windows', 'block12': 'blocks of 12', 'block60': 'blocks of 60',
             'garch_t3': r'$\nu=3$', 'garch_t4': r'$\nu=4$', 'garch_t5': r'$\nu=5$'}

    def misses(run):
        assert all(K == 'K2' and run[K]['slopes'][a] < THEORY[K] for K, a in run['not_cover'])
        v = [f"{names[a]} ($[{num(run[K]['ci'][a][0])}, {num(run[K]['ci'][a][1])}]$)" for K, a in run['not_cover']]
        return v[0] if len(v) == 1 else ', '.join(v[:-1]) + ' and ' + v[-1]
    kur4 = ', '.join(num(r2['arms']['garch_t4']['draw_excess_kurtosis'][n], 1) for n in ('10000', '100000', '1000000'))
    kur4_1 = ', '.join(num(r1['arms']['garch_t4']['draw_excess_kurtosis'][n], 1) for n in ('10000', '100000', '1000000'))
    t5 = [v for run in (r1, r2) for v in run['arms']['garch_t5']['draw_excess_kurtosis'].values()]
    t3 = [v for run in (r1, r2) for v in run['arms']['garch_t3']['draw_excess_kurtosis'].values()]
    return rf"""\section{{The sample requirement without the Gaussian draw: a post hoc analysis}}\label{{app:noiseposthoc}}

The registered noise-injection test (Section~\ref{{S-sec:injection}}, Table~\ref{{S-tab:injection}}) resamples averages of $N$ noise windows exactly only up to $N = 4{{,}}096$. Above that it draws them as Gaussian vectors with the windows' covariance, so its large-$N$ points carry the variance of the real noise but not its tails. This section reports an analysis written and run after that test was reported. It is post hoc and not registered. It leaves the registered table as it is. Runs~1 and~2 use a different noise archive; runs~3 and~4 use the registered one.

\paragraph{{Design.}} The economies, noise levels, estimators, failure rule, grid and rule for $N^*$ are those of the registered specification. The noise archive is every day of January to March 2025 of Binance BTCUSDT one-minute prices: {p['days']} days and ${integer(p['n_changes'])}$ within-day changes, with excess kurtosis ${num(p['excess_kurtosis'], 1)}$. The registered test used {f['registered']['days']} other days (${integer(f['registered']['n_changes'])}$ changes); three of them lie inside this archive. They were not held locally when runs~1 and~2 were made; run~3 below uses them. A draw of $N$ windows consists of whole blocks of $B$ consecutive windows, and the sum over the blocks is drawn through multinomial counts over all block starts. This has the same distribution as drawing the blocks one at a time, so the average is exact at every $N$ and no Gaussian draw is used. Three arms resample the archive: independent non-overlapping windows ($B=1$, the registered scheme), moving blocks of 12 consecutive windows (60 to 84 minutes, any starting minute), and moving blocks of 60 windows (5 to 7 hours), which keep the clustering of volatility within a block. Three further arms replace the archive by a simulated GARCH(1,1) path of ${integer(g['days'] * g['per_day'])}$ changes with coefficients ${g['alpha']:g}$ and ${g['beta']:g}$ and unit-variance Student-$t$ innovations with $\nu = 3$, $4$ and $5$ degrees of freedom, resampled in blocks of 60 windows. A control arm uses i.i.d.\ Gaussian noise. Each point uses {f['reps']} replications. For the intervals, the {f['reps']} failure indicators at every grid point are resampled, $N^*$ is found again and the slope refitted, ${integer(f['n_boot'])}$ times; the interval is the 2.5 to 97.5 percentile range.

\paragraph{{Runs 1 and 2.}} Run~1 used the design as first written (seed {f['seeds'][0]}). In it the arm with independent windows found no $N^*$ at the finest spacings, $\Delta\eta$ of {_spacings(f['run1_windows_missing']['K2'])} for two groups and of {_spacings(f['run1_windows_missing']['K3'])} for three: the failure rate was still one at the end of the grid, $N = {integer(f['grid_end'])}$. The cause is the finite archive and not the tails. The average of $N$ resampled windows converges to the archive's mean window, which is not zero position by position (up to ${num(f['mean_windows_max'], 3)}$ standard deviations for non-overlapping windows). With no sampling noise at all, the estimator fails on that vector at exactly those spacings and at no other. Moving blocks place every minute in every window position, so their mean window is nearly constant (between ${num(f['mean_blocks'][0], 4)}$ and ${num(f['mean_blocks'][1], 4)}$), and the estimator does not fail on it. Run~2 (seed {f['seeds'][1]}) subtracts each archive's mean window, so that the resampled noise has mean zero in every position, and changes nothing else. Each run was made once. Table~\ref{{tab:noiseposthoc}} reports every run in full.

\begin{{table}}[!htbp]\centering\footnotesize\setlength{{\tabcolsep}}{{4pt}}
\begin{{threeparttable}}
\caption{{Sample requirement with exact resampling at every $N$ (post hoc, not registered): fitted slope of $\log N^*$ in $\log\Delta\eta$}}\label{{tab:noiseposthoc}}
\begin{{tabular}}{{@{{}}lcccc@{{}}}}
\toprule
 & Price only, $K=2$: & Price only, $K=3$: & Tagged, $K=2$: & Excess kurtosis,\\
Noise arm & slope [95\% interval] & slope [95\% interval] & range of $N^*$ & $N = 10^4, 10^5, 10^6$\\
\midrule
Theory & $-6$ & $-10$ & bounded & \\
\midrule
\multicolumn{{5}}{{@{{}}l}}{{\emph{{Run 2: each archive's mean window subtracted}}}}\\
{_rows(r2)}
\midrule
\multicolumn{{5}}{{@{{}}l}}{{\emph{{Run 1: as first written}}}}\\
{_rows(r1)}
\midrule
\multicolumn{{5}}{{@{{}}l}}{{\emph{{Run 3: the registered archive ({p3['days']} days), mean window subtracted}}}}\\
{_rows(r3, EMPIRICAL)}
\midrule
\multicolumn{{5}}{{@{{}}l}}{{\emph{{Run 4: the registered archive, stationary bootstrap with the mean block length shown (nothing subtracted)}}}}\\
{_rows(r4, STATIONARY)}
\bottomrule
\end{{tabular}}
\begin{{tablenotes}}\footnotesize\item Economies, noise levels, estimators, failure rule and grid as in Table~\ref{{S-tab:injection}}; {f['reps']} replications per point. The interval reflects replication noise only: each $N^*$ is read off a grid with steps of $\sqrt2$. GARCH arms: Student-$t$ innovations with $\nu$ degrees of freedom. The last column is the sample excess kurtosis of the one-minute changes in one draw of $N$ windows of length five. $^{{\ddagger}}$No $N^*$ at $\Delta\eta$ of {_spacings(f['run1_windows_missing']['K2'])} ($K=2$) and of {_spacings(f['run1_windows_missing']['K3'])} ($K=3$): the failure rate is one to the end of the grid, for the reason given in the text.\end{{tablenotes}}
\end{{threeparttable}}
\end{{table}}

\paragraph{{What runs 1 and 2 show.}} First, the tails stay in the draws. In the three arms that resample the archive, the excess kurtosis of the drawn noise lies between ${num(min(a1['kurt_empirical'][0], a2['kurt_empirical'][0]), 1)}$ and ${num(max(a1['kurt_empirical'][1], a2['kurt_empirical'][1]), 1)}$ at $N = 10^4$, $10^5$ and $10^6$, in both runs. Second, the slopes stay near the theoretical exponents. In run~2 the six heavy-tailed arms give slopes between ${num(a2['K2']['lo'])}$ and ${num(a2['K2']['hi'])}$ for two groups and between ${num(a2['K3']['lo'])}$ and ${num(a2['K3']['hi'])}$ for three, all within 10\% of $-6$ and $-10$; at every spacing $N^*$ is between ${num(min(a2['K2']['ratio_to_gaussian'][0], a2['K3']['ratio_to_gaussian'][0]), 2)}$ and ${num(max(a2['K2']['ratio_to_gaussian'][1], a2['K3']['ratio_to_gaussian'][1]), 2)}$ times the Gaussian control's. In run~1 the five arms that reach $N^*$ everywhere give ${num(a1['K2']['lo'])}$ to ${num(a1['K2']['hi'])}$ and ${num(a1['K3']['lo'])}$ to ${num(a1['K3']['hi'])}$. Third, not every interval contains the exponent: {a2['n_cover']} of {a2['n_intervals']} do in run~2 and {a1['n_cover']} of {a1['n_intervals']} in run~1. The exceptions, all for two groups and all steeper than $-6$, are {misses(a2)} in run~2, and {misses(a1)} in run~1. The intervals leave out the rounding of $N^*$ to the grid; the ordinary least-squares standard errors of the slopes, which include it, lie between ${num(min(a2['K2']['se'] + a1['K2']['se']))}$ and ${num(max(a2['K2']['se'] + a1['K2']['se']))}$ for two groups and between ${num(min(a2['K3']['se'] + a1['K3']['se']))}$ and ${num(max(a2['K3']['se'] + a1['K3']['se']))}$ for three. Fourth, the tagged requirement stays bounded: between ${integer(min(a1['tagged'][0], a2['tagged'][0]))}$ and ${integer(max(a1['tagged'][1], a2['tagged'][1]))}$ experiments in every heavy-tailed arm of both runs, with largest ratio of maximum to minimum ${num(max(a1['tagged'][2], a2['tagged'][2]), 1)}$.

\paragraph{{Run 3: the registered archive.}} The {p3['days']} days of the registered test were later recovered from the cache that the registered run wrote on {reg_date}. They were checked against the registered result before use: the same days, ${integer(p3['n_changes'])}$ changes, and the lag-one autocorrelations of the windows recorded there, reproduced to within $10^{{-12}}$. The three days that also lie in the archive of runs~1 and~2 are identical in both. The excess kurtosis of this archive is ${num(p3['excess_kurtosis'], 1)}$. Run~3 (seed {a3['seed']}, made once) repeats run~2 on it for the three arms that resample the archive; the simulated arms do not use an archive and are not repeated. All six slopes are within 10\% of the exponents: between ${num(a3['K2']['lo'])}$ and ${num(a3['K2']['hi'])}$ for two groups and between ${num(a3['K3']['lo'])}$ and ${num(a3['K3']['hi'])}$ for three. {words[a3['n_cover']].capitalize()} of the {words[a3['n_intervals']]} intervals contain the exponent; the exception is {misses(a3)}, for two groups and steeper than $-6$. The tagged requirement is between ${integer(a3['tagged'][0])}$ and ${integer(a3['tagged'][1])}$ experiments. The drawn excess kurtosis is ${num(min(kw), 1)}$ to ${num(max(kw), 1)}$ with independent windows and ${num(min(kb), 1)}$ to ${num(max(kb), 1)}$ with moving blocks. Moving blocks draw less than the archive's ${num(p3['excess_kurtosis'], 1)}$ because a block inside a day covers the minutes near either end of the day in fewer positions, and {words[arch['ten_largest_in_first_hour_of_one_day']]} of the ten largest changes of this archive fall in the first hour of one day. With the blocks' coverage weights the archive's excess kurtosis is ${num(cw['block12']['value'], 1)}$ and ${num(cw['block60']['value'], 1)}$ for the two block lengths. The mean window is subtracted, as in run~2, for the reason found there: without the subtraction the estimator fails on this archive's mean window alone at $\Delta\eta$ of {_spacings(w3_fail)} for two groups and at every spacing for three when windows are drawn independently, and at no spacing with moving blocks.

\paragraph{{Run 4: the stationary bootstrap.}} The moving blocks of run~3 give the ends of a day less weight. Run~4 (seed {a4['seed']}, made once, designed after runs~1 to~3 had been read) resamples the registered archive with the stationary bootstrap of Politis and Romano (1994, \emph{{Journal of the American Statistical Association}} 89, 1303--1313). The {a4['pool']['days']} days are joined end to end on a circle. A block starts at a minute drawn uniformly from the circle and holds a geometric number of consecutive windows, with mean 12 or 60, and blocks are drawn until $N$ windows are reached. Every minute then has the same weight in every window position, so the mean window is constant and nothing is subtracted. Of the ${integer(a4['pool']['n_changes'])}$ joins between consecutive changes on the circle, {joins4 + 1} join the end of one day to the start of another. Up to $2^{{17}}$ windows a draw holds exactly $N$ windows. Above that the number of blocks has the law it has in a sequence of $N$ windows and the block lengths are not conditioned on their sum, so a draw holds $N$ windows up to a random factor with a standard deviation below $2.2\%$, and the average is over the windows drawn. No Gaussian draw is used at any $N$. All four slopes are within 10\% of the exponents. For three groups they are {sl4['K3']['sb12']} and {sl4['K3']['sb60']}, and both intervals contain $-10$. For two groups they are {sl4['K2']['sb12']} and {sl4['K2']['sb60']}: both are steeper than $-6$ and neither interval contains it. The tagged requirement is between ${integer(a4['tagged'][0])}$ and ${integer(a4['tagged'][1])}$ experiments. The law that is resampled has the archive's excess kurtosis, ${num(a4['pool']['excess_kurtosis'], 1)}$, in both arms, since every minute has the same weight. The value in one draw varies, because ten changes carry {share4}\% of the archive's fourth moment: at $N = 10^4$, $10^5$ and $10^6$ it is {k4['sb60']} with a mean block of 60 windows and {k4['sb12']} with a mean block of 12. The revision plan asked for a value above 15 at the three $N$. That holds for the mean block of 60 and fails for the mean block of 12 at $10^4$ and $10^5$, as it fails for the moving blocks of run~3.

\paragraph{{Slopes steeper than the exponent.}} In the four runs every interval that misses the exponent is for two groups and lies below $-6$: with heavy-tailed, clustered noise the simulated requirement grows somewhat faster than $(\Delta\eta)^{{-6}}$ over this range of spacings. Theorem~\ref{{M-n:cost}} gives a lower bound, so a steeper slope does not contradict it; the price-only requirement in these simulations is at least as large as the bound says. It is not evidence for a larger exponent either: $N^*$ is read off a grid with steps of $\sqrt2$, and the intervals leave that rounding out.

\paragraph{{What they do not show.}} The archive of runs~1 and~2 is not the registered one. All four runs were designed after the registered result was known; run~2 was added after run~1 had been read, run~3 after both, and run~4 after the three. A finite archive has all moments, whatever the process behind it, so no arm tests noise with infinite variance. The simulated paths are not uniformly heavy-tailed either: the drawn excess kurtosis is between ${num(min(t3), 0)}$ and ${num(max(t3), 0)}$ for $\nu=3$, but ${kur4}$ (run~2) and ${kur4_1}$ (run~1) for $\nu=4$ and between ${num(min(t5), 1)}$ and ${num(max(t5), 1)}$ for $\nu=5$. The mean-window effect of run~1 is a property of resampling a short archive at large $N$; a design that resamples a short archive needs either a centred archive or, as in the registered test, another draw at large $N$.

"""


def supp_sentences():
    f = facts()
    a2 = f['run2']
    return (rf" A post hoc analysis, not registered and on a different archive of {f['pool']['days']} days "
            rf"(excess kurtosis ${num(f['pool']['excess_kurtosis'], 1)}$), removes the Gaussian draw "
            rf"(Section~\ref{{T-app:noiseposthoc}}). It resamples the averages exactly at every $N$, by independent "
            rf"windows, by moving blocks and from Student-$t$ GARCH paths. With each archive's mean window "
            rf"subtracted, the fitted slopes lie between ${num(a2['K2']['lo'])}$ and ${num(a2['K2']['hi'])}$ for two "
            rf"groups and between ${num(a2['K3']['lo'])}$ and ${num(a2['K3']['hi'])}$ for three, and "
            rf"{a2['n_cover']} of the {a2['n_intervals']} resampling intervals contain the theoretical exponent. "
            rf"Without that subtraction, resampling independent windows finds no $N^*$ at the finest spacings, "
            rf"because the mean window of a finite archive is not zero. On the registered archive itself, recovered "
            rf"later (run~3), the three resampling arms give slopes between ${num(f['run3']['K2']['lo'])}$ and "
            rf"${num(f['run3']['K2']['hi'])}$ for two groups and between ${num(f['run3']['K3']['lo'])}$ and "
            rf"${num(f['run3']['K3']['hi'])}$ for three, and {f['run3']['n_cover']} of the "
            rf"{f['run3']['n_intervals']} intervals contain the exponent; a stationary bootstrap of the same "
            rf"archive (run~4) gives ${num(f['run4']['K2']['lo'])}$ and ${num(f['run4']['K2']['hi'])}$ for two groups, "
            rf"both steeper than $-6$, and ${num(f['run4']['K3']['lo'])}$ and ${num(f['run4']['K3']['hi'])}$ for three.")


if __name__ == '__main__':
    print(json.dumps(facts(), indent=1, default=float)[:6000])
