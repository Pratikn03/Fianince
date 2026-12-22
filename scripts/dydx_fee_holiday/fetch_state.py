"""Download historical dYdX Chain state from a public archive node (free, no account needed).

usage: fetch_state.py subaccounts K0 K1   every subaccount and its open positions at E + 6h*k, k in [K0, K1)
       fetch_state.py stats K0 K1         hourly traded notional by address (all markets), for the hours in [E+6h*K0, E+6h*K1)
E = 2025-11-07T19:17:37Z, the block time at which governance proposal 307 took effect. Snapshots are taken at the last
known block at or before E - 1 s + 6h*k, so k = 0 is the last state before the event.
Any request for k > 0 is refused until FREEZE.txt exists in this folder.
Both queries are versioned: the node answers from the state at the requested height. (The similar "/subspace" store query
is NOT versioned; it silently returns current state and must not be used.)
"""
import sys, os, json, gzip, base64, time, hashlib, bisect, urllib.request as u
from datetime import datetime, timezone
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.expanduser('~/Downloads/Machine_Markets_Local_Backups/dydx_fee_holiday/raw')
NODE = 'https://dydx-ops-archive-rpc.kingnodes.com'
E = int(datetime(2025, 11, 7, 19, 17, 37, tzinfo=timezone.utc).timestamp())
STEP = 6 * 3600
EPOCH0 = None  # set in stats mode

def get(path, tries=9):
    for i in range(tries):
        try:
            r = u.urlopen(u.Request(NODE + path, headers={'User-Agent': 'python-client', 'Accept-Encoding': 'gzip'}), timeout=60)
            b = r.read()
            if r.headers.get('Content-Encoding') == 'gzip': b = gzip.decompress(b)
            d = json.loads(b)
            if 'error' in d: raise RuntimeError(str(d['error'])[:200])
            return d['result']
        except Exception as e:
            err = e; time.sleep(min(60, 2 * 2 ** i))
    raise RuntimeError(f'{path[:80]}: {err}')

def vi(n):
    o = b''
    while n > 127: o += bytes([n & 127 | 128]); n >>= 7
    return o + bytes([n])

def flds(b):
    i = 0; L = len(b)
    while i < L:
        x = s = 0
        while True:
            c = b[i]; i += 1; x |= (c & 127) << s; s += 7
            if c < 128: break
        w = x & 7; t = x >> 3; x = s = 0
        while True:
            c = b[i]; i += 1; x |= (c & 127) << s; s += 7
            if c < 128: break
        if w == 0: yield t, x
        else: yield t, b[i:i + x]; i += x

def abci(path, data, h):
    r = get(f'/abci_query?path="{path}"&data=0x{data.hex()}&height={h}')['response']
    if r.get('code', 0): raise RuntimeError(r['log'][:200])
    assert int(r['height']) == h or path.startswith('/store') is False, 'node answered at another height'
    return base64.b64decode(r.get('value') or '')

def btime(h):
    t = get(f'/header?height={h}')['header']['time'][:19]
    return int(datetime.fromisoformat(t).replace(tzinfo=timezone.utc).timestamp())

ANCH = {}
def height_at(t):
    if not ANCH:
        for h in (35000000, 45000000, 62396482, 119000000): ANCH[btime(h)] = h
    for it in range(80):
        ks = sorted(ANCH); i = bisect.bisect_right(ks, t)
        a, b = ks[i - 1], ks[min(i, len(ks) - 1)]
        ha, hb = ANCH[a], ANCH[b]
        if t - a <= 90 or hb - ha <= 1: return ha, a   # second case: chain halt, take the last block before t
        h = min(max(ha + int((hb - ha) * (t - a - 30) / (b - a)), ha + 1), hb - 1)
        if it > 6: h = (ha + hb) // 2   # bisect when interpolation is slow
        ANCH[btime(h)] = h
    raise RuntimeError('height search failed')

def snapshot(h):
    """All subaccounts at height h: concatenated length-delimited Subaccount messages (field 1)."""
    key = b''; out = []
    for _ in range(400):
        r = (b'\x0a' + vi(len(key)) + key if key else b'') + b'\x18' + vi(1000)
        v = abci('/dydxprotocol.subaccounts.Query/SubaccountAll', b'\x0a' + vi(len(r)) + r, h)
        key = b''
        for f, y in flds(v):
            if f == 1: out.append(b'\x0a' + vi(len(y)) + y)
            else: key = dict(flds(y)).get(1, b'')
        if not key: return b''.join(out)
    raise RuntimeError('too many pages')

def save(f, raw):
    with open(f + '.tmp', 'wb') as o: o.write(gzip.compress(raw, 6, mtime=0))
    os.replace(f + '.tmp', f)

def main():
    store, k0, k1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if k1 > (1 if store == 'subaccounts' else 0) and not os.path.exists(os.path.join(HERE, 'FREEZE.txt')): sys.exit('refused: plan not frozen')
    d = os.path.join(RAW, store); os.makedirs(d, exist_ok=True)
    if store == 'subaccounts':
        items = [(k, E - 1 + STEP * k) for k in range(k0, k1)]
        name = lambda k: os.path.join(d, f'{k:+06d}.pb.gz')
    else:  # epoch n covers the hour ending at its stored end time; end(n) = E15400 + 3600*(n-15400)
        v = abci('/store/stats/key', b'Epoch:' + (15400).to_bytes(4, 'big'), 51542984); e0 = dict(flds(dict(flds(v))[1]))[1]
        n0 = 15400 + -(-(E + STEP * k0 - e0) // 3600) + 1; n1 = 15400 + (E + STEP * k1 - e0) // 3600
        items = [(n, e0 + 3600 * (n - 15400) + 600) for n in range(n0, n1 + 1)]
        name = lambda n: os.path.join(d, f'{n}.pb.gz')
    todo = [x for x in items if not os.path.exists(name(x[0]))]
    def one(j):
        k, tgt, h, t = j
        raw = snapshot(h) if store == 'subaccounts' else abci('/store/stats/key', b'Epoch:' + k.to_bytes(4, 'big'), h)
        save(name(k), raw)
        return json.dumps(dict(k=k, height=h, block_time=t, target=tgt, bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest()))
    with ThreadPoolExecutor(3) as ex, open(os.path.join(RAW, f'manifest_{store}.jsonl'), 'a') as man:
        for i in range(0, len(todo), 12):
            for line in ex.map(one, [(k, t) + height_at(t) for k, t in todo[i:i + 12]]): man.write(line + '\n'); man.flush()
            print(time.strftime('%H:%M:%S'), min(i + 12, len(todo)), '/', len(todo), flush=True)
if __name__ == '__main__': main()
