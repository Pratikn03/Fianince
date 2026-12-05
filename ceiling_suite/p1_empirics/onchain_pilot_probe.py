"""Fix 12 of the master revision plan (4 December 2026): can a post hoc high-frequency on-chain pilot be built
from public endpoints? This script asks the endpoints what they serve and writes down the answer. It downloads no
data set and analyses nothing.

The pilot the plan describes needs, for 7 to 30 days and at least 100,000 fills: (a) every fill with its time,
price, size and side; (b) for every fill, WHO traded, so that fills can be put into trader classes (a market-making
vault, fast arbitrageurs, directional wallets); (c) a reference price. The probe checks (a) and (b) on the two
venues the plan names.

dYdX v4 (public indexer, no key):
  1. the market-wide tape of BTC-USD: which fields a trade carries, and how many trades a day;
  2. the fills endpoint without an address: whether fills with trader identity are served for the whole market;
  3. the vault that makes markets: how much equity it holds in each market.

Hyperliquid:
  4. the public archive of historical fills: whether it can be read without an account (one request for the
     bucket listing, no object is requested). NO request for Hyperliquid trades is made here: the public endpoint
     serves only the most recent trades, which fall inside the collection window of the registered Test H1, and
     no trade of that window may be read before the test opens.

Nothing here is a test of the model. The record is results/onchain_pilot_probe_20261204.json; it holds field
names, counts, time stamps and status codes, and no trade.

    python3 onchain_pilot_probe.py            # writes the record (refuses to overwrite it)
    python3 onchain_pilot_probe.py --print    # probes again and prints, writes nothing
"""
import datetime
import json
import sys
import urllib.error
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / 'results' / 'onchain_pilot_probe_20261204.json'
DYDX = 'https://indexer.dydx.trade/v4'
HL_ARCHIVE = 'https://hyperliquid-archive.s3.amazonaws.com/'


def get(url):
    req = urllib.request.Request(url, headers={'User-Agent': 'research-probe'})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()


def parse_time(s):
    return datetime.datetime.fromisoformat(s.replace('Z', '+00:00'))


def main():
    rec = {'made': datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
           'purpose': 'what the public endpoints serve; no data set downloaded, nothing analysed'}

    # 1. the market-wide tape
    url = DYDX + '/trades/perpetualMarket/BTC-USD?limit=1000'
    code, body = get(url)
    trades = json.loads(body)['trades'] if code == 200 else []
    if trades:
        first, last = parse_time(trades[-1]['createdAt']), parse_time(trades[0]['createdAt'])
        hours = (last - first).total_seconds() / 3600
        rec['dydx_tape'] = {'url': url, 'status': code, 'trades_returned': len(trades),
                            'fields': sorted(trades[0]), 'span_hours': round(hours, 2),
                            'trades_per_day_at_this_rate': round(len(trades) / hours * 24),
                            'trader_identity_field': any(k in trades[0] for k in
                                                         ('address', 'owner', 'subaccount', 'subaccountId',
                                                          'maker', 'taker', 'user', 'users'))}
    else:
        rec['dydx_tape'] = {'url': url, 'status': code}

    # 2. fills with identity, for the whole market
    url = DYDX + '/fills?market=BTC-USD&marketType=PERPETUAL&limit=5'
    code, body = get(url)
    rec['dydx_fills_without_address'] = {'url': url, 'status': code, 'answer': body.decode(errors='replace')[:300]}

    # 3. the market-making vault
    url = DYDX + '/vault/v1/megavault/positions'
    code, body = get(url)
    if code == 200:
        pos = json.loads(body)['positions']
        eq = sorted(float(p.get('equity', 0)) for p in pos)
        btc = [float(p.get('equity', 0)) for p in pos if p.get('ticker') == 'BTC-USD']
        rec['dydx_vault'] = {'url': url, 'status': code, 'markets': len(pos),
                             'equity_usd_median': round(eq[len(eq) // 2], 2), 'equity_usd_max': round(eq[-1], 2),
                             'equity_usd_total': round(sum(eq), 2),
                             'equity_usd_btc': round(btc[0], 2) if btc else None,
                             'address_field': any('address' in k.lower() for p in pos[:5] for k in p)}
    else:
        rec['dydx_vault'] = {'url': url, 'status': code}

    # 4. the Hyperliquid archive: listing only, no object
    code, body = get(HL_ARCHIVE)
    rec['hyperliquid_archive'] = {'url': HL_ARCHIVE, 'status': code, 'answer': body.decode(errors='replace')[:200],
                                  'note': 'bucket listing requested without an account; no trade requested'}
    rec['hyperliquid_trades'] = 'not requested (the recent trades are inside the window of the registered Test H1)'

    text = json.dumps(rec, indent=1) + '\n'
    if '--print' in sys.argv:
        print(text)
        return
    if OUT.exists():
        raise SystemExit(f'{OUT} exists; the record is made once (use --print to probe again)')
    OUT.write_text(text)
    print(text)


if __name__ == '__main__':
    main()
