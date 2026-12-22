"""Parse raw snapshots into one position-event table. usage: panel.py K0 K1 OUT.npz   (reads raw/, writes outside the repo)

Output arrays: owners are integer codes only (order of first appearance); no address is written.
 pk, po, ps, pm, pq : one row per (snapshot k, owner, subaccount, market) with a non-zero position: k, own, sub, mkt, qty
 ex     : owner existence intervals as rows (k, own) at every 4th snapshot (daily)
 tr     : per owner and 6h interval ending at snapshot k: traded taker and maker notional, USDC, all markets
"""
import sys, os, gzip, base64, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fetch_state import flds, RAW, E, STEP, abci

def parse_snapshot(raw):
    for f, y in flds(raw):
        o = b''; s = 0; ps = []
        for a, b in flds(y):
            if a == 1:
                for c, d in flds(b):
                    if c == 1: o = d
                    else: s = d
            elif a == 3:
                m = 0; q = 0
                for c, d in flds(b):
                    if c == 1: m = d
                    elif c == 2: q = int.from_bytes(d[1:], 'big') * (-1 if d[0] & 1 else 1)
                if q: ps.append((m, q))
        yield o, s, ps

def vault_owners():
    v = abci('/dydxprotocol.vault.Query/AllVaults', b'', 62396481); out = set()
    for f, y in flds(v):
        if f == 1:
            for a, b in flds(y):
                if a == 2: out.add(dict(flds(b))[1])
    return out

def main():
    k0, k1, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    code = {}; vo = vault_owners(); P = []; X = []; T = []
    for k in range(k0, k1):
        fn = f'{RAW}/subaccounts/{k:+06d}.pb.gz'
        if not os.path.exists(fn):
            if 453 <= k < 828: continue   # planned gap
            sys.exit(f'missing snapshot {k}')
        raw = gzip.open(fn).read(); seen = set()
        for o, s, ps in parse_snapshot(raw):
            if o in vo: continue
            i = code.setdefault(o, len(code)); seen.add(i)
            for m, q in ps: P.append((k, i, s, m, float(q)))
        if (k % 4) == 0: X.append(np.array([(k, i) for i in sorted(seen)], dtype=np.int32))
        if len(P) > 2_000_000 or k == k1 - 1:
            a = np.array(P, dtype=np.float64).reshape(-1, 5); P = []
            T.append((a[:, 0].astype(np.int16), a[:, 1].astype(np.int32), a[:, 2].astype(np.int32), a[:, 3].astype(np.int16), a[:, 4]))
    pos = [np.concatenate([t[i] for t in T]) for i in range(5)]; X = np.concatenate(X)
    acc = {}
    for fn in sorted(os.listdir(f'{RAW}/stats')):
        if not fn.endswith('.pb.gz'): continue
        d = {}; us = []
        for a, b in flds(gzip.open(f'{RAW}/stats/{fn}').read()):
            if a == 1: end = dict(flds(b))[1]
            elif a == 2: us.append(b)
        k = -((E - end) // STEP)            # interval (k-1, k] that contains the hour's end
        if not (k0 <= k < k1): continue
        for b in us:
            z = dict(flds(b)); o = z[1]
            if o in vo: continue
            st = dict(flds(z.get(2, b''))); i = code.setdefault(o, len(code))
            a = acc.setdefault((k, i), [0, 0]); a[0] += st.get(1, 0); a[1] += st.get(2, 0)
    tr = np.array([(k, i, a / 1e6, b / 1e6) for (k, i), (a, b) in acc.items() if a + b > 0], dtype=np.float64).reshape(-1, 4)
    np.savez_compressed(out, pk=pos[0], po=pos[1], ps=pos[2], pm=pos[3], pq=pos[4], ex=X, tr=tr, n=len(code), k0=k0, k1=k1, n_vault=len(vo))
    print('owners', len(code), 'positions', len(pos[0]), 'trade rows', len(tr), 'vault owners', len(vo))
if __name__ == '__main__': main()
