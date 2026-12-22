"""Second, separately written check of the core estimator and of the headline numbers. Shares no estimator or population code with sim.py;
sim.py is loaded only to compare outputs. Run: python -I check_independent.py [results.json]"""
import sys, os, json, math, random, importlib.util
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sp = importlib.util.spec_from_file_location('sim', os.path.join(here, 'sim.py')); sim = importlib.util.module_from_spec(sp); sp.loader.exec_module(sim)
random.seed(4711); out = {}

def order(f, tp, tm):                           # numerical minimiser of the unit's problem, by ternary search
    g = lambda x: .5 * (x - f) ** 2 + tp * max(x, 0) + tm * max(-x, 0); lo, hi = -10., 10.
    for _ in range(120):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if g(a) < g(b): hi = b
        else: lo = a
    return (lo + hi) / 2
bad = 0.
for _ in range(500):
    f, tp, tm = random.gauss(0, 2), random.random() * 2, random.random() * 2; bad = max(bad, abs(order(f, tp, tm) - (max(f - tp, 0) - max(-f - tm, 0))))
out['unit_problem_max_gap'] = bad

# exact recovery: scan every integer rate (no tangent shortcuts)
agree = 0
for _ in range(200):
    f = [random.randint(-40, 40) for _ in range(random.randint(1, 50))]; B = [sum(max(v - t, 0) for v in f) for t in range(0, 45)]
    scan = Counter({t: B[t - 1] - 2 * B[t] + B[t + 1] for t in range(1, 44) if B[t - 1] - 2 * B[t] + B[t + 1]}); agree += scan == Counter(v for v in f if v > 0) == sim.exact_sweep(lambda t: sum(max(v - t, 0) for v in f), 42)
out['exact_scan_agrees_of_200'] = agree

def mine(y, d, kc):                             # pool-adjacent-violators with a stack; sizes by integrating the fitted count level by level
    n = math.floor((y[0] - y[kc]) / (kc * d) + .5); st = []
    for j in range(len(y) - 1):
        st.append([(y[j] - y[j + 1]) / d, 1])
        while len(st) > 1 and st[-2][0] < st[-1][0]:
            v, w = st.pop(); st[-1] = [(st[-1][0] * st[-1][1] + v * w) / (st[-1][1] + w), st[-1][1] + w]
    size = []
    for k in range(1, 61):
        tot = 0.
        for v, w in st: tot += w * d * (1. if v >= k else (v - k + 1 if v > k - 1 else 0.))
        size.append(tot)
    return n, size
def draw():                                     # population of SPEC section B, by rejection
    def sz():
        while True:
            z = .3 + random.expovariate(1 / .7)
            if z <= 2.5: return z
    return sorted((sz() for _ in range(random.randint(1, 10))), reverse=True), [sz() for _ in range(random.randint(0, 10))]
worst = 0.; same = 0
for _ in range(300):
    b, s = draw(); y = [sum(max(v - .1 * j, 0) for v in b) - sum(s) + random.gauss(0, .05) for j in range(41)]
    n, z = mine(y, .1, 3); n2, z2 = sim.estimate(np.array([y]), .1, 3); same += n == n2[0]; worst = max(worst, float(np.abs(np.array(z) - z2[0]).max()))
out['estimator_same_count_of_300'] = same; out['estimator_max_size_gap'] = worst

# recovery rate, drawing every single record
rng = np.random.default_rng(99); rec = {}
for R, P in ((10_000, 1500), (31_622, 1000), (100_000, 500)):
    c = s1 = 0; n0 = R // 41
    for _ in range(P):
        b, s = draw(); y = [sum(max(v - .1 * j, 0) for v in b) - sum(s) + float(np.mean(rng.standard_normal(n0))) for j in range(41)]
        n, z = mine(y, .1, 3); ok = n == len(b); c += ok; s1 += ok and max(abs(z[k] - (b[k] if k < len(b) else 0)) for k in range(25)) <= .1
    rec[R] = dict(P=P, count=c / P, size01=s1 / P)
out['recovery'] = rec

# hard pair, K=2, closed-form nodes and weights
def h(ws, rs):
    x = [1.]
    for t in range(1, 31): x.append(.3 * x[-1] + .1 * sum(w * sum(r ** j * x[t - 1 - j] for j in range(t)) for w, r in zip(ws, rs)))
    return x[1:]
hp = {}
for de in (.3, .2, .1, .05, .025):
    a = h((.5, .5), (.5 - de / 3 ** .5, .5 + de / 3 ** .5)); b = h((.25, .75), (.5 - de, .5 + de / 3)); g2 = sum((u - v) ** 2 for u, v in zip(a, b)); hp[de] = dict(quarter=4 * (.6744897502 * .02) ** 2 / g2, five=4 * (1.644853627 * .02) ** 2 / g2)
out['hard_pair_formula'] = hp
out['kink_gap'] = .1 * abs(sum(max(w - .5, 0) for w in (.5, .5)) - sum(max(w - .5, 0) for w in (.25, .75)))
if len(sys.argv) > 1:
    r = json.load(open(sys.argv[1])); base = [o for o in r['B_analytic'] if o['name'] == 'baseline' and o['par']['sigma'] == 1][0]; cmpz = {}
    for R, v in rec.items():
        m = min(base['by_R'], key=lambda q: abs(q['R'] - R))
        for k in ('count', 'size01'): p = (m[k] * base['P'] + v[k] * v['P']) / (base['P'] + v['P']); se = math.sqrt(max(p * (1 - p), 1e-9) * (1 / base['P'] + 1 / v['P'])); cmpz[f'{R}_{k}'] = dict(sim=m[k], check=v[k], z=(m[k] - v[k]) / se)
    out['against_sim'] = cmpz; out['hard_pair_sim'] = {o['d_eta']: [o['N_quarter'], o['N_5pct']] for o in r['C_ideal'] if o['K'] == 2}
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), 'check_independent.json'), 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
