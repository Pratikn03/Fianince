"""Collects estimates into the results files, the download manifest and the planned plot. Aggregates only, no wallet identifiers."""
import sys, os, json, hashlib, collections, platform, datetime as dt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, design, run
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
H = os.path.dirname(os.path.abspath(__file__)); res, fig = sys.argv[1:3]; Q = design.DATA
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
L = {}
for s in 'AB':
    for l in open(f'{Q}/log_{s}.jsonl'): r = json.loads(l); L[(r['slug'], r['taker_only'])] = r
bad = [k for k, r in L.items() if sha(f"{Q}/{'trades' if k[1] else 'maker'}/{k[0]}.npz") != r['sha256']]
man = dict(metadata_query='GET https://gamma-api.polymarket.com/events?slug=<slug>', trades_query='GET https://data-api.polymarket.com/v2/trades?condition=<cond>&limit=1000&taker_only=<true|false>&cursor=...',
           metadata={f'meta_{s}.json': sha(f'{Q}/meta_{s}.json') for s in 'AB'}, files=sorted(L.values(), key=lambda r: (r['slug'], r['taker_only'])))
json.dump(man, open(f'{Q}/MANIFEST.json', 'w'))
e = {s: json.load(open(f'{Q}/derived/est_{s}.json')) for s in 'AB'}; sec = {s: json.load(open(f'{Q}/derived/second_{s}.json')) for s in 'AB'}; ph = {s: json.load(open(f'{Q}/derived/posthoc_{s}.json')) for s in 'AB'}
for s in 'AB':
    b = e[s]['a_primary']['beta']; e[s]['second_implementation'] = sec[s]; e[s]['realised_mde_from_beta_se'] = 2.8*b['se']; e[s]['post_hoc_timing'] = ph[s]
    m = json.load(open(f'{Q}/meta_{s}.json')); e[s]['sample']['frame'] = len(m); e[s]['sample']['used'] = sum(run.usable(s, v) for v in m.values())
    e[s]['sample']['dropped'] = dict(collections.Counter(v['status'] if v['status'] != 'ok' else 'fee_flag_mismatch' for v in m.values() if not run.usable(s, v)))
    assert abs(sec[s]['beta'] - b['est']) < 1e-9
vB = run.verdict_a(e['B']['a_primary'], e['A']['mde'])
out = dict(status='exploratory, frozen plan, not registered', plan_sha256=open(f'{H}/PLAN.sha256').read().split()[0], frozen_at=open(f'{H}/PLAN_FROZEN_AT_UTC.txt').read().strip(),
           generated=dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds'), download=dict(files=len(L), rows=sum(r['rows'] for r in L.values()), pages=sum(r['pages'] for r in L.values()), checksum_failures=len(bad), manifest_sha256=sha(f'{Q}/MANIFEST.json')),
           headline=e['A']['a_verdict'], step_B_verdict_own_numbers=e['B']['a_verdict'], step_B_verdict_with_step_A_mde=vB, replicates=bool(e['A']['a_verdict'] == 'SUPPORTS' and e['B']['a_verdict'] == 'SUPPORTS'), steps=e)
json.dump(out, open(f'{res}/polymarket_fee.json', 'w'), indent=1)
f, ax = plt.subplots(1, 2, figsize=(8, 3.2), sharey=True); lab = ['<-.2', '-.2', '-.1', '-.05', '-.03', '-.015', '0', '.015', '.03', '.05', '.1', '>.2']
for a, s, t in zip(ax, 'AB', ['Step A: 15-minute markets charged', 'Step B: hourly markets charged']):
    for tr, r, c, mk, nm in [(1, 1, '#1f4e9c', 'o', 'charged markets, real date'), (1, 0, '#8fb0dd', 'o', 'charged markets, placebo date'), (0, 1, '#c25a00', 's', 'comparison markets, real date'), (0, 0, '#e9b184', 's', 'comparison markets, placebo date')]:
        x = [b for b in e[s]['bins'] if b['treated'] == tr and b['real'] == r and b['n'] >= 30]
        a.errorbar([b['bin'] + .12*(tr*2 + r - 1.5) for b in x], [b['Y'] for b in x], [1.96*np.sqrt(b['Y']*(1 - b['Y'])/b['n']) for b in x], fmt=mk, ms=3.5, lw=.8, color=c, label=nm)
    a.axvline(5.5, color='#555', lw=.8, ls='--'); a.set_xticks(range(12), lab, fontsize=7); a.set_title(t, fontsize=9); a.set_xlabel('unit edge minus fee (lower edge of bin)', fontsize=8); a.spines[['top', 'right']].set_visible(False)
ax[0].set_ylabel('share still taking', fontsize=8); ax[0].legend(fontsize=6, frameon=False); f.tight_layout(); f.savefig(fig)
print(json.dumps({k: v for k, v in out.items() if k != 'steps'}, indent=1)); print({s: (e[s]['sample'], e[s]['realised_mde_from_beta_se']) for s in 'AB'})
