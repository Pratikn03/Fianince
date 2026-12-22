"""Writes RESULTS.md from the json files. Run: python -I report.py"""
import json, os
h = os.path.dirname(os.path.abspath(__file__)); L = lambda n: json.load(open(os.path.join(h, n))); r, x, a6, ck = L('results.json'), L('results_extra.json'), L('results_extra_a6.json'), L('check_independent.json')
P = lambda v: f'{100 * v:.0f}%' if v is not None else '-'
R = lambda v: 'never' if v is None else (f'<= {v:,.0f}' if v <= 1000 else f'{float(f"{v:.2g}"):,.0f}')
at = lambda o, k, n: min(o['by_R'], key=lambda q: abs(q['R'] - n))[k]
def row(l, o, lim=None):
    m = lim or o.get('limit') or o['by_R'][-1]
    return f"| {l} | {P(at(o, 'count', 1e4))} | {P(at(o, 'count', 1e5))} | {P(m['count'])} | {P(at(o, 'size01', 1e5))} | {P(m['size01'])} | {P(m['size025'])} | {m['mean_abs_count_err']:.2f} | {R(o['R90_count'])} | {R(o['R90_size01'])} |"
F = lambda n: [o for o in r['B_analytic'] if o['name'] == n]; T = []
for o in F('baseline'): T.append(row(f"B0 no departure, noise {o['par']['sigma']:g}", o))
T.append(row('B1 full reset before each test, noise 1', r['B_market']['full_reset']['at_test']))
for G in (20, 10, 5, 2):
    o = r['B_market'][f'price_reset_every_{G}']; T.append(row(f"B1 price-only reset every {G}; sizes at the tests", o['at_test'])); T.append(row(f"  same; sizes after a full reset (flows {100 * (o['flow_at_test_over_rest'] - 1):.0f}% larger at tests)", o['at_rest']))
nm = dict(proportional='shade by {s} at every rate', only_when_taxed='shade by {s} only when the rate is positive', own_impact='internalise own impact')
for o in F('shade'): p = o['par']; T.append(row(f"B2 {P(p['phi'])} of units {nm[p['mode']].format(s=P(p['s']))}", o))
for o in F('curvature'): p = o['par']; T.append(row(f"B3 friction log-s.d. {p['v']:g}" if p['mode'] == 'hetero' else f"B3 common friction {p['v']:g}, assumed 1", o))
for k, o in r['B_heavy'].items(): T.append(row(f"B4 {'Gaussian control' if k == 'normal' else 'Student t(' + k + ')'}", o))
for o in F('grid'): T.append(row(f"B5 rate step {o['par']['delta']:g}", o))
for o in F('drift'): p = o['par']; T.append(row(f"B6 flows vary {P(p['v'])} per record, {p['mode']}", o))
for o in F('netted'): T.append(row(f"B7 firms of {o['par']['m']}: firms' net sizes", o))
for k, l in (('mild_all', 'B8 mild, all together'), ('strong_all', 'B8 strong, all together')): T.append(row(l, r['B_market'][k]['at_test'])); T.append(row(l + ', pairs netted: net sizes', r['B_market'][k + '_netted_pairs']['net_at_test'])); T.append(row(l + ', pairs netted: strategies', r['B_market'][k + '_netted_pairs']['at_test']))
E = r['A_exact']; n = sum(v['pop'] for v in E.values()); s = lambda k: sum(v[k] for v in E.values()); full = lambda k: f"{s(k):,} of {n:,}"
A = r['A_bound']; pa = r['B_passive']; ps = lambda k: f"| {k.replace('_', ' ')} | {100 * pa[k]['share_kept']:.1f}% | {P(pa[k]['noisy']['count'])} | {P(pa[k]['noisy']['size01'])} | {P(pa[k]['no_news_noise']['count'])} | {P(pa[k]['no_news_noise']['size01'])} |"
net = '\n'.join(f"| {o['par']['m']} | {100 * o['noise_free_net_exact']:.0f}% | {o['mean_buying_strategies']:.1f} | {o['mean_count_found']:.1f} | {P(o['mean_count_ratio'])} | {100 * o['noise_free_count_equals_buying_strategies']:.1f}% | {P(o['found_volume_over_gross_volume'])} |" for o in F('netted'))
cl = {(o['K'], o['d_eta'], o['mode']): o for o in r['C_closed']}; ei = {(o['K'], o['d_eta']): o for o in x['exact_information']}; cr = []
for o in r['C_ideal']:
    k = (o['K'], o['d_eta']); c = cl.get((*k, 'none'), {}); d = c.get('N_quarter_direct') or (x['direct_d_eta_.05']['N_quarter_direct'] if k == (2, .05) else None); e = ei.get(k); g = r['C_kink_first'][o['K'] - 2]; q = cl.get((*k, 'pooled'))
    cr.append(f"| {o['K']} | {o['d_eta']:g} | {o['N_quarter']:,} | {o['N_5pct']:,} | {f'{d:,.0f}' if d else '-'} | {'{:,.0f}'.format(e['N_quarter']) if e else '-'} | {'{:,.0f}'.format(e['N_5pct']) if e else '-'} | {g['N_quarter']} | {g['N_5pct']} | {('none found' if q['N_quarter_info'] > 1e20 else '{:.0e}'.format(q['N_quarter_info'])) if q else '-'} |")
hb = '\n'.join(f"| {o['df'] if o['df'] == 'normal' else 't(%s)' % o['df']} | {o['n0']} | {100 * o['miss']['0.05']:.2f}% | {100 * o['miss']['0.01']:.2f}% | {100 * o['miss']['0.001']:.3f}% |" for o in r['B_heavy_bound'])
nl = '\n'; fz = open(os.path.join(h, 'SPEC.sha256')).readline().strip(); d5 = x['direct_d_eta_.05']; kz = r['C_kink_first'][0]
open(os.path.join(h, 'RESULTS.md'), 'w').write(f"""# Results: simulation of "what a kink reveals"

Specification: `SPEC.md`, {fz}. Full run started {r['started_utc']} and took {r['runtime_s']:.0f} s. All numbers come from `results.json`, `results_extra*.json` and
`check_independent.json`. Files: `sim.py` (simulation), `check_independent.py` (second check), `extra_*.py` (amendments), `figure.py`, `report.py`.

## In short
* No claim of the theorem, the corollary's first-response part or the base-order theorem was contradicted under its own assumptions.
* The method is fragile outside them. More records do not repair shading that starts when the rate turns positive, unequal or misjudged friction, a
  coarse rate grid, or netting. A market that is never reset did not work at all.
* The paper's 2.03 million is reproduced under the noise the supplement states for reset records: independent observation noise at each lag. If the noise is
  instead news that feeds back through the market, as in the paper's price equation, the same test needs about {ei[(2, .05)]['N_5pct'] / 1e6:.2f} million, 3.3 times as many.

## A. The theorem under its own assumptions ({n:,} random populations, 1-50 units, ties and near-ties included)
| claim | result |
|---|---|
| (i) buy sweep gives number and sizes exactly | {full('buy_exact')} |
| (i) sell side | {full('sell_exact')} |
| (i) sweep stopped at Theta: sizes below, number at or above | {full('trunc_exact')} |
| (ii) pooled base returns exactly the net sizes | {full('pooled_net_exact')} |
| (ii) pooled base also gives the right number of buyers (not claimed) | {full('pooled_count_equals_units')} |
| (ii) equal nets at every history: largest gap between the two tapes | {r['A_tape']['max_abs_tape_gap_pooled']:.0e} (billed separately: {r['A_tape']['max_abs_tape_gap_fine']:.1f}); {r['A_tape']['pops']} pairs, {r['A_tape']['T']} periods |
| (iii) equal rates: slope is minus the difference of counts | {full('sym_slope_is_difference')} |
| (iii) an added pair (g,-g) is invisible | {full('sym_pair_invisible')} |
| (iii) equal rates give a wrong number of buyers | {full('sym_count_wrong')}: every population with a seller |
| (v) dormant units change the count found | {s('dormant_seen')} of {s('has_dormant'):,} populations that have them |
| base order (ii): firm-by-firm rates at the fine base give firm nets | {full('separate_rates_give_nets')} |
| other frictions: bend at m_i with jump 1/c_i | {full('curv_jump_ok')} |
| rule: flow moved inside a shared unit is invisible / between separate units is seen by the two sweeps | {r['A_rule']['shared_unit_confounded']:,} / {a6['separated_by_two_sweeps_or_same_multiset']:,} of 2,000 |

(iv) Noise bound, 9,000 populations, 4,000 draws each, noise 0.1, 1 and 10:

| beta | mean coverage | worst population | needed | rounding right at the stated n0: mean, worst | at half the stated n0: mean, worst |
|---|---|---|---|---|---|
{nl.join(f"| {b} | {100 * v['coverage_mean']:.2f}% | {100 * v['coverage_min']:.2f}% | {100 * v['required']:.0f}% | {100 * v['rounding_success_at_1.0_of_stated_n0'][0]:.1f}%, {100 * v['rounding_success_at_1.0_of_stated_n0'][1]:.1f}% | {100 * v['rounding_success_at_0.5_of_stated_n0'][0]:.1f}%, {100 * v['rounding_success_at_0.5_of_stated_n0'][1]:.1f}% |" for b, v in A.items())}

No population fell below the stated level. The bound is conservative: at beta = 0.05 about half the stated records already give 95% on average.

## B. Departures
Share of populations recovered. "Count" = right number of buyers; "sizes" = right number and every size within 0.1 (or 0.25) of the truth; sizes run from 0.3 to 2.5.
"Limit" = no noise, or, for B1, B4 and B8, the largest number of records run (about 316,000; 1,000,000 for B4). Records are totals over all rates.
R90 = records at which 90% of populations are recovered; "never" = not within the range run (1e7; for B1, B4, B8 as above).
B1, B4 and B8 use 200 populations (standard error up to 3.5 points), the others 2,000 (up to 1.1).

| departure | count, 1e4 | count, 1e5 | count, limit | sizes .1, 1e5 | sizes .1, limit | sizes .25, limit | mean count error, limit | R90 count | R90 sizes .1 |
|---|---|---|---|---|---|---|---|---|---|
{nl.join(T)}

**B1, no resets.** One continuing market, {pa['periods_per_population']:,} periods, rate redrawn every period, 100 populations. Flows are then small: noise relative to flow size is on
average {pa['noise_over_mean_size_scale']:.0f} times that in the reset design. Even with the news noise removed from the records, conditioning on the last one or two prices leaves too much variation in
history.

| records used | share kept | count | sizes .1 | count, news noise removed | sizes .1, news noise removed |
|---|---|---|---|---|---|
{ps('all_periods')}
{ps('last_price_within_10pct')}
{ps('last_two_prices_within_10pct')}

**B4, bound (iv) with heavy tails.** Miss rates (nominal beta in the header; 400,000 draws). The bound assumes Gaussian noise. With t(3) and t(5) noise it fails at
beta = 0.001 for small n0. Recovery rates barely change.

| noise | n0 | 5% | 1% | 0.1% |
|---|---|---|---|---|
{hb}

**B7, netting inside firms (no noise).**

| strategies per firm | net sizes exact | buying strategies | units found | mean ratio | count equal | net buy volume / gross buy volume |
|---|---|---|---|---|---|---|
{net}

With noise the count estimator misses some net sizes, because a net can be smaller than the assumed smallest size 0.3.

**Reading the table.**
* The count estimator is helped by knowing that no buyer is smaller than 0.3. Without that knowledge it would have to use closer rates and more records.
* Price-only resets do not harm the count, but the sizes are those at the disturbed history, not after a full reset.
* Shading at every rate leaves the count nearly intact and returns the shaded sizes. Shading only when taxed ruins the count, because the drop at the first positive rate looks like extra units.
* The strong joint case has a better count than some single departures because its wider rate step averages out noise. Its sizes are poor.

## C. Hard pair
Smallest number of records with both errors at most 1/4 (or 5%).

| K | spacing | no kink, idealised, 1/4 | same, 5% | no kink, closed loop, 1/4, simulated | same, exact information | closed loop, 5%, exact information | kink, 1/4 | kink, 5% | pooled kink, closed loop, 1/4 (information-based) |
|---|---|---|---|---|---|---|---|---|---|
{nl.join(cr)}

* Paper: 2.03e6 at 5% (K=2, spacing 0.05). Simulated: {[o for o in r['C_ideal'] if o['K'] == 2 and o['d_eta'] == .05][0]['N_5pct']:,}.
* Paper: 7 tests at 5% with the per-unit kink. Simulated: {kz['N_5pct']} (error {100 * kz['errors_by_N'][6]:.2f}% at 7, {100 * kz['errors_by_N'][5]:.2f}% at 6). At 1/4: {kz['N_quarter']} (one record gives {100 * kz['errors_by_N'][0]:.1f}%).
  First responses do not involve the memory rates, so these numbers are simulated once and hold at every spacing.
* Exponent of the spacing between 0.1 and the smallest spacing run: {r['C_slope_K2']:.2f} for K=2 (paper: -6) and {r['C_slope_K3']:.2f} for K=3 (paper: -10).
* Pooled kink: first responses have equal means, so they carry no information. Over 30 periods the information is positive but tiny, and it comes from rare large shocks,
  so the simulated values are rough; at spacings of 0.1 and below none was found in 800,000 records. This is for the one rate W/u_K.
* Closed loop, spacing 0.05: errors {d5['err_M1'][2]:.3f} and {d5['err_M2'][2]:.3f} at {d5['N'][2]:,} records ({d5['reps']} experiments per population). The fitted {d5['N_quarter_direct']:,.0f} has a standard error of roughly 15%.
* The two columns differ only in the noise. The supplement defines reset records by independent N(0, sigma^2) noise on every lag, so 2.03 million is right as defined;
  the paragraph that derives it (the DGP of the intervention figure) does not repeat this. The rate in the spacing is the same in both.

## Second check
Separately written estimator: same count in {ck['estimator_same_count_of_300']} of 300 noisy samples, sizes equal to {ck['estimator_max_size_gap']:.0e}. A scan of every integer rate agrees in {ck['exact_scan_agrees_of_200']} of 200 populations. A unit's
problem solved numerically matches the soft threshold to {ck['unit_problem_max_gap']:.0e}. Record-by-record noise gives recovery rates within |z| = {max(abs(v['z']) for v in ck['against_sim'].values()):.1f} of the main run. Closed-form nodes give {ck['hard_pair_formula']['0.05']['five']:,.0f} for the 2.03 million.
Both checks were written by the same author (an AI agent), so they protect against coding slips, not against a shared misreading.

## Amendments after the full run
1. `extra_c3.py`: the specified direct closed-loop run at spacing 0.05 without a kink was skipped by a cost guard in `sim.py`. It was run afterwards, first with 150 and then with the
   specified 300 experiments (the first 150 are included). The exact information calculation was added to explain the gap to 2.03 million; it was not in the specification.
2. `extra_a6.py`: the check that flow moved between separate units is seen looked only at the buy sweep, and reported {r['A_rule']['alone_separated']:,} of 2,000. In all {a6['buy_sweep_blind']} others both
   units were sellers. The rule asks for both sweeps; with both, all 2,000 are separated.
The frozen files were not changed (`shasum -a 256 -c SPEC.sha256`).
""")
