"""Second implementation of estimate (a), written separately: plain loops over markets, cell means, wallet bootstrap.
Shares no code with run.py or design.py. Usage: second.py DATA_DIR A|B"""
import sys, json, os, bisect, collections, datetime as dt, random
import numpy as np
root, step = sys.argv[1:3]
def day(s): return int(dt.datetime.strptime(s + ' +0000', '%Y-%m-%d %z').timestamp())
SPEC = {'A': ('15m', ['2025-12-09', '2025-12-23', '2026-01-08'], ['2025-11-11', '2025-11-25', '2025-12-11']),
        'B': ('1h', ['2026-02-05', '2026-02-19', '2026-03-07'], ['2026-01-08', '2026-01-22', '2026-02-07'])}[step]
LEN = 14*24*3600
def charged(fam, t):  # which markets should carry the fee flag
    if fam == '15m': return t >= day('2026-01-08')
    return t >= day('2026-03-07')
acc = {}  # (cohort, family, window) -> wallet -> [n, markets, notional, gain, fee]
for slug, v in json.load(open(f'{root}/meta_{step}.json')).items():
    where = [(c, k) for c in (0, 1) for k in range(3) if day(SPEC[1 + c][k]) <= v['t0'] < day(SPEC[1 + c][k]) + LEN]
    if v['status'] != 'ok' or bool(v['fees']) != charged(v['fam'], v['t0']): continue
    z = np.load(f'{root}/trades/{slug}.npz')
    rows = [r for r in zip(z['ts'].tolist(), z['out'].tolist(), z['side'].tolist(), z['price'].tolist(), z['size'].tolist(), z['w'].tolist()) if r[1] in (0, 1)]
    rows.sort(key=lambda r: r[0]); times = [r[0] for r in rows]; upq = [r[3] if r[1] == 0 else 1 - r[3] for r in rows]
    loc = {}
    for t, o, s, p, n, w in rows:
        if t + 60 >= v['t1']: m = v['up']
        else:
            i, j = bisect.bisect_left(times, t + 60), bisect.bisect_right(times, t + 120)
            tot = sum(rows[k][4] for k in range(i, j))
            m = sum(rows[k][4]*upq[k] for k in range(i, j))/tot if tot > 0 else upq[j - 1]
        m = m if o == 0 else 1 - m
        x = loc.setdefault(w, [0, 1, 0., 0., 0.]); x[0] += 1; x[2] += n*p; x[3] += s*n*(m - p); x[4] += .25*n*p*(p - p*p)**2
    for c, k in where:
        A = acc.setdefault((c, v['fam'], k), {})
        for w, x in loc.items():
            y = A.setdefault(w, [0, 0, 0., 0., 0.])
            for i in range(5): y[i] += x[i]
rec = collections.defaultdict(list)  # wallet -> [(cell, below, Y)]
for c in (0, 1):
    for fam in ('15m', '1h'):
        E, L, P = (acc[(c, fam, k)] for k in range(3))
        for w, x in E.items():
            if x[0] >= 20 and x[1] >= 5 and w in L: rec[w].append(((fam == SPEC[0]), c == 0, (x[3] - x[4])/x[2] < 0, w in P))
def beta(weight):
    s = collections.defaultdict(float); n = collections.defaultdict(float)
    for w, k in weight.items():
        for t, r, b, y in rec[w]: s[t, r, b] += k*y; n[t, r, b] += k
    a = lambda t, r: s[t, r, True]/n[t, r, True] - s[t, r, False]/n[t, r, False]
    return (a(1, 1) - a(0, 1)) - (a(1, 0) - a(0, 0)), n
W = list(rec); point, n = beta({w: 1 for w in W}); random.seed(20261221)
bs = sorted(beta(collections.Counter(random.choices(W, k=len(W))))[0] for _ in range(999))
o = dict(step=step, beta=point, boot_se=float(np.std(bs)), lo=bs[24], hi=bs[974], cells={f'treated{int(k[0])}_real{int(k[1])}_below{int(k[2])}': int(x) for k, x in n.items()})
json.dump(o, open(f'{root}/derived/second_{step}.json', 'w'), indent=1); print(json.dumps(o, indent=1))
