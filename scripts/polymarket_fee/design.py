"""Windows, sample frame and paths fixed by PLAN.md."""
import datetime as dt, hashlib, os
from zoneinfo import ZoneInfo
U = dt.timezone.utc
def T(y, m, d): return int(dt.datetime(y, m, d, tzinfo=U).timestamp())
D = 86400
WIN = {  # step -> cohort -> window -> start (each lasts 14 days)
 'A': {'real': dict(E=T(2025,12,9), L=T(2025,12,23), P=T(2026,1,8)), 'placebo': dict(E=T(2025,11,11), L=T(2025,11,25), P=T(2025,12,11))},
 'B': {'real': dict(E=T(2026,2,5), L=T(2026,2,19), P=T(2026,3,7)), 'placebo': dict(E=T(2026,1,8), L=T(2026,1,22), P=T(2026,2,7))}}
TREATED = {'A': '15m', 'B': '1h'}
CONTROL = {'A': '1h', 'B': '15m'}
ASSETS = {'btc': 'bitcoin', 'eth': 'ethereum'}
DATA = os.path.expanduser('~/Downloads/Machine_Markets_Local_Backups/polymarket_fee')
ET = ZoneInfo('America/New_York')
def fee_expected(step, cohort, w, fam):
    if step == 'A': return fam == '15m' and cohort == 'real' and w == 'P'
    return True if fam == '15m' else (cohort == 'real' and w == 'P')
def days(step):
    s = set()
    for c in WIN[step].values():
        for t0 in c.values(): s |= {t0 + i*D for i in range(14)}
    return sorted(s)
def slots(step):
    """All sampled markets of a step: (slug, asset, family, start, end)."""
    out = []
    for d in days(step):
        for h in range(24):
            t = d + 3600*h
            for a, full in ASSETS.items():
                k = hashlib.sha256(f'20261221|{a}|{t}'.encode()).digest()[0] % 4
                out.append((f'{a}-updown-15m-{t+900*k}', a, '15m', t+900*k, t+900*k+900))
                e = dt.datetime.fromtimestamp(t, ET)
                hr = e.strftime('%I').lstrip('0') + e.strftime('%p').lower()
                out.append((f"{full}-up-or-down-{e.strftime('%B').lower()}-{e.day}-{hr}-et", a, '1h', t, t+3600))
    return out
def maker_sub(slug): return hashlib.sha256(f'maker|{slug}'.encode()).digest()[0] % 4 == 0
