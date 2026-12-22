"""Synthetic data with a planted deadband (and one without), pushed through the same files and code as the real run."""
import sys, os, json, tempfile, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, design, run
def make(root, drop, seed, nw=5000, step='A'):
    design.DATA = root; os.makedirs(root + '/trades'); os.makedirs(root + '/derived'); r = np.random.default_rng(seed); meta = {}
    W = r.integers(1, 2**63, nw).astype('u8'); skill = r.uniform(-.06, .08, nw); W2 = design.WIN[step]
    quit_ = r.random((nw, 2)); alive = r.random((nw, 2, 6))
    # wallet i trades family f in half the markets on 'its' days; planted exit: treated, real P, true edge below fee at p near .5
    for slug, a, fam, t0, t1 in design.slots(step):
        if a != 'btc' or (t0//3600) % 2: continue
        cw = [(c, w) for c, ws in W2.items() for w, t in ws.items() if t <= t0 < t + 14*design.D]
        fees = design.fee_expected(step, *cw[0], fam); f = int(fam == design.TREATED[step])
        n = 1500; ts = np.sort(r.integers(t0, t1, n)); path = np.clip(.5 + np.cumsum(r.normal(0, .004, t1 - t0 + 400)), .3, .7)
        q = path[ts - t0]; fut = path[np.minimum(ts - t0 + 90, len(path) - 1)]; res = float(r.random() < path[t1 - t0])
        k = ('real', 'P') in cw; per = 2*(('real', 'P') in cw) + (('placebo', 'P') in cw)
        out_rate = .15 + .2*(skill < .0)                       # losers leave more often everywhere
        ok = ~((alive[:, f, per] < out_rate) & (per > 0))
        if k and f: ok &= ~((skill < .0156) & (quit_[:, 0] < drop))
        i = r.choice(np.flatnonzero(ok), n); sgn = np.where(r.random(n) < .5, 1, -1)
        # price paid is set so that expected mark profit per dollar equals the wallet's skill
        price_up = np.clip(q - sgn*skill[i]*.5, .01, .99); o = (sgn < 0).astype('i1'); p = np.where(o == 0, price_up, 1 - price_up)
        np.savez(f'{root}/trades/{slug}.npz', ts=ts.astype('i4'), out=o, side=np.ones(n, 'i1'), price=p, size=np.full(n, 20.), w=W[i], tx=np.arange(n).astype('u8'))
        meta[slug] = dict(asset=a, fam=fam, t0=t0, t1=t1, status='ok', up=res, fees=bool(fees))
    json.dump(meta, open(f'{root}/meta_{step}.json', 'w'))
def brute():
    r = np.random.default_rng(1); ts = np.sort(r.integers(0, 900, 300)); q = r.random(300); s = r.random(300); m = run.mark(ts, q, s, 900, 1., 60, 120)
    for i, t in enumerate(ts):
        k = (ts >= t + 60) & (ts <= t + 120); e = 1. if t + 60 >= 900 else (q[k]@s[k]/s[k].sum() if k.any() else q[ts <= t + 120][-1]); assert abs(e - m[i]) < 1e-9
if __name__ == '__main__':
    brute(); assert abs(.25*(.78*.22)**2*13.5 - .0993) < 2e-4
    for drop in (.5, 0.):
        with tempfile.TemporaryDirectory() as d:
            root = d + '/x'; os.makedirs(root); make(root, drop, 7); md = run.mde('A'); g, mk = run.build('A'); o = run.estimate('A', g, mk)
            s = json.loads(subprocess.run([sys.executable, '-I', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'second.py'), root, 'A'], capture_output=True, text=True, check=True).stdout)
            b = o['a_primary']['beta']; print(f"planted {drop}: beta {b['est']:.3f} [{b['lo']:.3f},{b['hi']:.3f}] {o['a_verdict']} MDE {md['MDE']:.3f} rel {md['reliability']['m60']['spearman_brown']:.2f}; second {s['beta']:.3f} [{s['lo']:.3f},{s['hi']:.3f}]; jump {o['a_jump']['est']:.3f}")
            assert abs(b['est'] - s['beta']) < 1e-9; assert (b['hi'] < 0 and b['est'] < -.05) if drop else (b['lo'] < 0 < b['hi'])
    print('selftest passed')
