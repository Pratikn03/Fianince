"""Download metadata and taker trades (and maker rows for the subsample). Resumable. Usage: collect.py meta|trades A|B [cap_seconds]"""
import sys, os, json, time, threading, hashlib, datetime as dt, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, requests
from design import *
G = 'https://gamma-api.polymarket.com/events'; V = 'https://data-api.polymarket.com/v2/trades'
loc = threading.local(); lock = threading.Lock(); nxt = [0.0]; RATE = 20.0; cnt = [0]
def get(url, p):
    if not hasattr(loc, 's'): loc.s = requests.Session(); loc.s.headers['User-Agent'] = 'research-client/1.0'
    for k in range(12):
        with lock:
            t = max(time.time(), nxt[0]); nxt[0] = t + 1/RATE; cnt[0] += 1
        time.sleep(max(0, t - time.time()))
        try:
            r = loc.s.get(url, params=p, timeout=90)
            if r.status_code == 200: return r.json()
            if r.status_code == 400: raise ValueError(r.text[:200])
            time.sleep(float(r.headers.get('Retry-After') or 1) + 0.5*k)
        except (requests.RequestException, json.JSONDecodeError): time.sleep(1 + k)
    raise RuntimeError(f'gave up {url} {p}')
def meta(step):
    f = f'{DATA}/meta_{step}.json'; done = json.load(open(f)) if os.path.exists(f) else {}
    def one(s):
        slug, a, fam, t0, t1 = s
        if slug in done and done[slug]['status'] != 'missing': return slug, done[slug]
        e = get(G, {'slug': slug})
        if not e and fam == '1h': y = dt.datetime.fromtimestamp(t0, ET).year; q = slug.rsplit('-', 2); e = get(G, {'slug': f'{q[0]}-{y}-{q[1]}-{q[2]}'})
        base = dict(asset=a, fam=fam, t0=t0, t1=t1)
        if not e: return slug, dict(base, status='missing')
        m = e[0]['markets'][0]; end = int(dt.datetime.fromisoformat(m['endDate'].replace('Z', '+00:00')).timestamp())
        op = json.loads(m.get('outcomePrices') or '[]'); tok = json.loads(m.get('clobTokenIds') or '[]'); oc = json.loads(m.get('outcomes') or '[]')
        st = 'ok'
        if len(e[0]['markets']) != 1 or end != t1: st = 'time_mismatch'
        elif oc != ['Up', 'Down'] or sorted(map(float, op)) != [0.0, 1.0]: st = 'no_clear_resolution'
        return slug, dict(base, status=st, cond=m['conditionId'], tok=tok, up=float(op[0]) if len(op) == 2 else None, created=m.get('createdAt'), end=end,
                          fees=bool(m.get('feesEnabled')), sched=m.get('feeSchedule'), tick=m.get('orderPriceMinTickSize'))
    with cf.ThreadPoolExecutor(16) as ex: res = dict(ex.map(one, slots(step)))
    json.dump(res, open(f, 'w')); 
    import collections; print(step, len(res), collections.Counter((v['fam'], v['status']) for v in res.values()))
def fetch(cond, tok, taker):
    p = dict(condition=cond, limit=1000, taker_only='true' if taker else 'false'); rows = []; pages = 0
    while True:
        j = get(V, p); pages += 1
        for r in j['data']:
            if r['condition_id'].lower() != cond.lower(): raise ValueError('wrong market in response')
            rows.append((r['timestamp'], tok.index(r['token_id']) if r['token_id'] in tok else 9, 1 if r['side'] == 'BUY' else -1,
                         r['price'], r['size'], int(r['proxy_wallet'][2:18], 16), int(r['transaction_hash'][2:18], 16)))
        c = j['pagination'].get('next_cursor')
        if not c: break
        p['cursor'] = c
    rows.reverse()  # API serves newest first
    z = list(zip(*rows)) if rows else [[]]*7
    return dict(ts=np.array(z[0], 'i4'), out=np.array(z[1], 'i1'), side=np.array(z[2], 'i1'), price=np.array(z[3], 'f8'),
                size=np.array(z[4], 'f8'), w=np.array(z[5], 'u8'), tx=np.array(z[6], 'u8')), pages
def trades(step, cap):
    M = json.load(open(f'{DATA}/meta_{step}.json')); os.makedirs(f'{DATA}/trades', exist_ok=True); os.makedirs(f'{DATA}/maker', exist_ok=True)
    jobs = [(s, v, True) for s, v in M.items() if v['status'] == 'ok']
    if step == 'A': jobs += [(s, v, False) for s, v, _ in list(jobs) if maker_sub(s)]
    jobs.sort(key=lambda j: hashlib.sha256((j[0]+str(j[2])).encode()).hexdigest()); t0 = time.time(); n = [0, 0, 0]
    log = open(f'{DATA}/log_{step}.jsonl', 'a')
    def one(j):
        s, v, tk = j; f = f"{DATA}/{'trades' if tk else 'maker'}/{s}.npz"
        if os.path.exists(f): return 'have'
        if cap and time.time() - t0 > cap: return 'cap'
        d, pg = fetch(v['cond'], v['tok'], tk); np.savez_compressed(f[:-4] + '.part.npz', **d); os.replace(f[:-4] + '.part.npz', f)
        with lock:
            log.write(json.dumps(dict(slug=s, taker_only=tk, cond=v['cond'], rows=len(d['ts']), pages=pg, at=int(time.time()), sha256=hashlib.sha256(open(f, 'rb').read()).hexdigest())) + '\n'); log.flush()
            n[0] += 1; n[1] += len(d['ts']); n[2] += pg
            if n[0] % 250 == 0: print(f'{n[0]}/{len(jobs)} rows {n[1]} pages {n[2]} {time.time()-t0:.0f}s', flush=True)
        return 'new'
    import collections
    with cf.ThreadPoolExecutor(20) as ex: print(step, 'DONE', collections.Counter(ex.map(one, jobs)), n, f'{time.time()-t0:.0f}s')
if __name__ == '__main__':
    os.makedirs(DATA, exist_ok=True)
    if sys.argv[1] == 'meta': meta(sys.argv[2])
    else: trades(sys.argv[2], float(sys.argv[3]) if len(sys.argv) > 3 else 0)
