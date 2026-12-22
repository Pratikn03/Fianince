"""change in log realised volatility, 4 post weeks minus 8 pre weeks, from the indexer's public daily candles (no addresses involved)"""
import json, time, math, urllib.request as u
def vols(ms, MK):
    out = {}
    for m in ms:
        q = f"https://indexer.dydx.trade/v4/candles/perpetualMarkets/{MK['ticker'][str(m)]}?resolution=1DAY&fromISO=2025-09-12T00:00:00Z&toISO=2025-12-06T00:00:00Z&limit=100"
        c = json.load(u.urlopen(u.Request(q, headers={'User-Agent': 'python-client'}), timeout=60))['candles']; time.sleep(.3)
        c = sorted((x['startedAt'][:10], float(x['close'])) for x in c); r = [(b[0], math.log(b[1] / a[1]) ** 2) for a, b in zip(c, c[1:])]
        a = [z for d, z in r if d <= '2025-11-07']; b = [z for d, z in r if d > '2025-11-07']
        out[str(m)] = .5 * math.log((sum(b) / len(b)) / (sum(a) / len(a)))
    return out
