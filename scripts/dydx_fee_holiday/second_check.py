"""Second implementation of P1 and P2, straight from the raw files. Shares no code with panel.py, estim.py or run.py.
Uses Python sets and a regular-structure byte reader instead of arrays. usage: second_check.py [MAIN.json]"""
import gzip, json, math, os, sys, itertools
from collections import defaultdict
R = os.path.expanduser('~/Downloads/Machine_Markets_Local_Backups/dydx_fee_holiday/raw/'); HERE = os.path.dirname(os.path.abspath(__file__))
c = json.load(open(HERE + '/controls.json')); P1 = [0, 5] + c['controls']; P2 = [5] + [m for m in c['controls_p2'] if m != 47]; ALL = sorted(set(P1 + P2))
def rd(b, i):
    n = shift = 0
    while b[i] >= 128: n += (b[i] - 128) << shift; shift += 7; i += 1
    return n + (b[i] << shift), i + 1
def msg(b):
    d = defaultdict(list); i = 0
    while i < len(b):
        tag, i = rd(b, i); v, i = rd(b, i)
        if tag % 8 == 2: v, i = b[i:i + v], i + v
        d[tag // 8].append(v)
    return d
def snap(k):
    out = defaultdict(dict)
    for s in msg(gzip.open(f'{R}subaccounts/{k:+06d}.pb.gz').read())[1]:
        s = msg(s); a = msg(s[1][0]); who = NAME.setdefault(a[1][0], a[1][0]); num = a[2][0] if a[2] else 0
        for p in s[3]:
            p = msg(p); m = p[1][0] if p[1] else 0
            if m in WANT and len(p[2][0]) > 1: out[m][(who, num)] = p[2][0]
    return out
WANT = set(ALL); NAME = {}
import base64, urllib.request as u     # vault owners, from the chain's own list
r = json.load(u.urlopen(u.Request('https://dydx-ops-archive-rpc.kingnodes.com/abci_query?path="/dydxprotocol.vault.Query/AllVaults"&height=62396481', headers={'User-Agent': 'python-client'}), timeout=60))
VAULT = {msg(msg(v)[2][0])[1][0] for v in msg(base64.b64decode(r['result']['response']['value']))[1]}
hold = {m: defaultdict(set) for m in ALL}      # hold[m][k] owners
chg = {m: defaultdict(set) for m in ALL}; prev = None
for k in range(-592, 453):
    s = snap(k)
    for m in ALL:
        hold[m][k] = {w for w, _ in s[m]} - VAULT
        if prev is not None:
            a, b = prev[m], s[m]; chg[m][k] = {z[0] for z in a.keys() | b.keys() if a.get(z) != b.get(z)} - VAULT
    prev = s
E0 = 1762543057; act = defaultdict(set)
for f in os.listdir(R + 'stats'):
    d = msg(gzip.open(R + 'stats/' + f).read())
    if not d[1]: continue      # hour with no trades on the chain: empty record
    end = msg(d[1][0])[1][0]; k = math.ceil((end - E0) / 21600)
    for x in d[2]:
        x = msg(x)
        if x[2] and sum(v[0] for v in msg(x[2][0]).values()) > 0: act[k].add(NAME.setdefault(x[1][0], x[1][0]))
U = lambda d, a, b: set().union(*(d[k] for k in range(a, b + 1)))
def haz(m, wk):
    n = r = 0
    for w in wk:
        s = 28 * w; risk = (U(act, s - 111, s) - VAULT) - U(hold[m], s - 112, s); r += len(risk); n += len(risk & U(hold[m], s + 1, s + 28))
    return n, r
def rank(v, g):
    n = len(v); f = lambda S: sum(v[i] for i in S) / g - sum(v[i] for i in range(n) if i not in S) / (n - g)
    t = f(set(range(g))); z = [abs(f(set(S))) >= abs(t) - 1e-12 for S in itertools.combinations(range(n), g)]; return t, sum(z) / len(z)
d = []; cnt = {}
for m in P1:
    a, b = haz(m, range(0, 4)), haz(m, range(-8, 0)); d.append(math.log((a[0] + .5) / a[1]) - math.log((b[0] + .5) / b[1])); cnt[m] = (b, a)
t1, p1 = rank(d, 2)
def cell(m, e, r):
    base = U(chg[m], r - 111, r); inc = U(hold[m], e - 112, e); on = U(chg[m], r + 29, r + 112); A, I = base - inc, base & inc
    return len(A), len(I), len(A - on) / max(1, len(A)) - len(I - on) / max(1, len(I))
x = []; used = []
for m in P2:
    a, b = cell(m, 0, 340), cell(m, -452, -112)
    if min(a[0], a[1], b[0], b[1]) >= 20: x.append(a[2] - b[2]); used.append(m)
assert used[0] == 5; t2, p2 = rank(x, 1)
print('P1', t1, p1, 'counts', cnt[0], cnt[5]); print('P2', t2, p2, 'controls', len(used) - 1)
if len(sys.argv) > 1:
    M = json.load(open(sys.argv[1])); a, b = M['primary_removal'], M['primary_reversal']
    ok = abs(a['theta'] - t1) < 1e-9 and abs(a['p_two'] - p1) < 1e-9 and abs(b['theta'] - t2) < 1e-9 and abs(b['p_two'] - p2) < 1e-9
    print('AGREES with main' if ok else f"DIFFERS from main: {a['theta']} {a['p_two']} {b['theta']} {b['p_two']}")
    M['second_implementation'] = dict(P1=[t1, p1], P2=[t2, p2], agrees=ok); json.dump(M, open(sys.argv[1], 'w'), indent=1)
