"""Remaining checks: 118/121 (l.2946), the four untraced checks (l.1667, 2243, 2493, 2612), and closed-form
numbers near the Kyle section (l.4412-4424). The archived scripts are run as they are, from a scratch directory."""
import json, os, re, subprocess, sys, tempfile
from fractions import Fraction as Fr
import numpy as np
from scipy.stats import norm
from scipy.optimize import minimize_scalar
HERE = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(os.path.dirname(HERE)); OUT = {}
# random walk minus the mean of its previous 60 values: x_t = sum_{j=0}^{L-1} (1-j/L) e_{t-j}
def ac1(L, incl):
    w = [Fr(L-1-j, L) for j in range(L-1)] if incl else [Fr(L-j, L) for j in range(L)]
    return sum(a*b for a, b in zip(w, w[1:]))/sum(a*a for a in w)
OUT['demeaning'] = dict(previous_60_excluding_today=str(ac1(60, False)), trailing_60_including_today=str(ac1(60, True)),
                        closed_form='2(L-1)/(2L+1)', check=str(Fr(2*59, 121)), decimal=float(ac1(60, False)))
# l.1667 first claim: u0 in {0,+1,-1} w.p. .5,.25,.25, tau(u)=.1|u|, twin s=-sgn(u0), zero gross margin on {u0 != 0}
OUT['conditioning_twin_D+Pi'] = -sum(p*.1*np.sign(u)*(-np.sign(u)) for u, p in ((0, .5), (1, .25), (-1, .25)))
# thm:all_n(iv)(a): x_n = sgn v + .5 sgn sin(nv), v ~ N(0,1) on [-1,1], N = 2, y = .5
m = (norm.pdf(0)-norm.pdf(1))/(norm.cdf(1)-.5); ph = norm.pdf; y = .5
def post(at): f = lambda s: sum(w*ph(y-s*q) for q, w in at); return m*(f(1)-f(-1))/(f(1)+f(-1))
OUT['weak_star'] = dict(lim_p_mu_n=post([(1, .5), (3, .5)]), p_mu=post([(1, .25), (2, .5), (3, .25)]), variance_gap=float(np.var([1, 3])-2*np.var([.5, 1.5])))
# thm:all_n(ii): 3.4523 = min_a B(a) + 1/(sqrt(2 pi)(2 Phi(a)-1))
F = lambda a: 1/(2*(ph(a)-a*norm.sf(a)))+1/(np.sqrt(2*np.pi)*(2*norm.cdf(a)-1)); r = minimize_scalar(F, bounds=(.1, 1), method='bounded', options=dict(xatol=1e-10))
OUT['envelope_constant'] = dict(a=r.x, value=r.fun, at_a_0_390=F(.39)); OUT['3/sqrt(2pi)'] = 3/np.sqrt(2*np.pi)
base = os.path.join(R, 'v38_empirical_staging', 'scripts')
with tempfile.TemporaryDirectory() as d:
    run = lambda f: subprocess.run([sys.executable, '-I', os.path.join(base, f)], cwd=d, capture_output=True, text=True)
    c = run('theory_weaker_conditions/check_C_atom.py'); e = run('theory_h1/check_dynamic.py')
OUT['check_C_atom'] = dict(exit=c.returncode, line=[l for l in c.stdout.splitlines() if 'max |FD' in l])
keys = ('budget-critical', '400 random', '200 draws', 'reproduces static', 'calibrated Wbar=4.7', 'calibrated Wbar=4.3', 'calibrated Wbar=3.6', 'tail signal 1', 'rule(theta', 'locks copycat for every', 'awakens for every', 'kink locks twin', 'ALL PASS', 'FAIL')
OUT['check_dynamic'] = dict(exit=e.returncode, lines=[l.strip() for l in e.stdout.splitlines() if any(k in l for k in keys)])
json.dump(OUT, open(os.path.join(HERE, 'out_small_checks.json'), 'w'), indent=1, default=float); print(json.dumps(OUT, indent=1, default=float))
