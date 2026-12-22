"""Pre-event check of what 6-hourly snapshots miss. For one pre-event week, draw blocks that contain a SOL-USD (or BTC-USD)
trade (public trade list, no addresses), read the match events in those blocks from the archive node, and ask what share of the
owners seen trading also show a position (or a position change) in that market in the week's 28 snapshots.
usage: validate.py N_BLOCKS OUT.json     (week -8, i.e. 12-19 September 2025)"""
import sys, os, json, random, gzip, time, urllib.request as u
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fetch_state import get, E, RAW
from panel import parse_snapshot, vault_owners
from datetime import datetime, timezone, timedelta
iso = lambda t: datetime.fromtimestamp(t, timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
def trade_blocks(tick, t0, t1):
    """all heights with a trade in [t0, t1), paging backwards by height"""
    hs = {}; q = f'createdBeforeOrAt={iso(t1)}'
    while True:
        for i in range(6):
            try: d = json.load(u.urlopen(u.Request(f'https://indexer.dydx.trade/v4/trades/perpetualMarket/{tick}?limit=1000&{q}', headers={'User-Agent': 'python-client'}), timeout=60))['trades']; break
            except Exception as e: err = e; time.sleep(5 * 2 ** i)
        else: raise err
        time.sleep(.25)
        if not d: break
        for x in d:
            if x['createdAt'] >= iso(t0)[:19]: hs[int(x['createdAtHeight'])] = hs.get(int(x['createdAtHeight']), 0) + 1
        if min(x['createdAt'] for x in d) < iso(t0): break
        q = 'createdBeforeOrAt=' + (datetime.fromisoformat(min(x['createdAt'] for x in d).replace('Z', '+00:00')) - timedelta(milliseconds=1)).strftime('%Y-%m-%dT%H:%M:%S.%f')[:23] + 'Z'
    return hs
def matches(h):
    r = get(f'/block_results?height={h}'); out = []
    for t in r.get('txs_results') or []:
        for e in t.get('events') or []:
            if e['type'] == 'match':
                a = {x['key']: x['value'] for x in e['attributes']}; out.append((a['taker_subaccount'], a['maker_subaccount'], int(a['perpetual_id']), int(a['taker_order_fee_quote_quantums']), int(a['maker_order_fee_quote_quantums'])))
    return out
if __name__ == '__main__':
    n = int(sys.argv[1]); vo = {x.decode() for x in vault_owners()}; W0 = -8 * 28; t0 = E + 21600 * W0; t1 = t0 + 7 * 86400; assert t1 < E
    held, chg, prev = {}, {}, None
    for k in range(W0, W0 + 29):
        cur = {}
        for o, s, ps in parse_snapshot(gzip.open(f'{RAW}/subaccounts/{k:+06d}.pb.gz').read()):
            for m, q in ps: cur[(o, s, m)] = q
        if k > W0:
            for o, s, m in cur: held.setdefault(m, set()).add(o.decode())
            for z in set(cur) | set(prev):
                if cur.get(z) != prev.get(z): chg.setdefault(z[2], set()).add(z[0].decode())
        prev = cur
    R = {}
    for tick, m in (('SOL-USD', 5), ('BTC-USD', 0)):
        hs = trade_blocks(tick, t0, t1); samp = random.Random(20251107).sample(sorted(hs), min(n, len(hs))); own = {}
        with ThreadPoolExecutor(3) as ex:
            for z in ex.map(matches, samp):
                for a, b, pid, _, _ in z:
                    if pid == m:
                        for w in (a, b):
                            if w not in vo: own[w] = own.get(w, 0) + 1
        one = [w for w in own if own[w] == 1]
        f = lambda S, D: round(sum(w in D.get(m, ()) for w in S) / max(1, len(S)), 4)
        R[tick] = dict(trades=sum(hs.values()), blocks_with_trades=len(hs), blocks_sampled=len(samp), owners_seen=len(own), share_held=f(own, held), share_changed=f(own, chg), owners_seen_once=len(one), share_held_seen_once=f(one, held), owners_changed_in_snapshots=len(chg.get(m, ())))
        print(tick, R[tick], flush=True)
    json.dump(R, open(sys.argv[2], 'w'), indent=1)
