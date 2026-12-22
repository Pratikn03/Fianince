"""POST HOC, written after the Step A estimates were seen. Descriptive only; enters no verdict.
Timing: daily treated-minus-control difference around the step, 7 days each side; and weekly means."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, pandas as pd, run
from design import WIN, TREATED, CONTROL, D
step = sys.argv[1]; mk = pd.read_pickle(f'{run.OUT()}/mk_{step}.pkl'); o = {}
for y in ('wallets', 'smalltr', 'spread'):
    m = mk.copy(); m['day'] = m.t0//D*D; a = m.groupby(['day', 'asset', 'fam'])[y].mean().unstack('fam')
    d = (a[TREATED[step]] - a[CONTROL[step]]).groupby('day').mean(); fam = a.groupby('day').mean(); w = {}
    for co, ws in WIN[step].items():
        for k in 'ELP':
            for h in (0, 1):
                t = ws[k] + 7*h*D; i = (d.index >= t) & (d.index < t + 7*D); w[f'{co}_{k}{h+1}'] = dict(diff=float(d[i].mean()), treated=float(fam[TREATED[step]][i].mean()), control=float(fam[CONTROL[step]][i].mean()))
    L2 = d[(d.index >= WIN[step]['real']['L'] + 7*D) & (d.index < WIN[step]['real']['L'] + 14*D)]; P1 = d[(d.index >= WIN[step]['real']['P']) & (d.index < WIN[step]['real']['P'] + 7*D)]
    o[y] = dict(weekly=w, last7_to_first7=run.est(P1.mean() - L2.mean(), np.sqrt(run.nwvar(P1.values) + run.nwvar(L2.values))))
json.dump(o, open(f'{run.OUT()}/posthoc_{step}.json', 'w'), indent=1)
for y, v in o.items():
    print(y, {k: round(x, 3) for k, x in v['last7_to_first7'].items()})
    for k, x in v['weekly'].items(): print('  ', k, {a: round(b, 3) for a, b in x.items()})
