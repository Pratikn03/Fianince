"""Confirm from match events that fees were charged or zero around each switch. Prints counts only."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from validate import matches, vault_owners
from fetch_state import height_at
from datetime import datetime, timezone
from concurrent.futures import ThreadPoolExecutor
T = lambda s: int(datetime.fromisoformat(s).replace(tzinfo=timezone.utc).timestamp())
out = {}
for lab, t in (('removal 2025-11-07T19:17:37', '2025-11-07T19:17:37'), ('SOL return / BONK start 2026-02-01', '2026-02-01T00:00:00'), ('BTC, BONK return 2026-07-01', '2026-07-01T00:00:00')):
    h0 = 62396482 if lab.startswith('rem') else height_at(T(t))[0]
    for side, rg in (('before', range(h0 - 500, h0 - 100, 2)), ('after', range(h0 + 200, h0 + 600, 2))):
        r = {}
        with ThreadPoolExecutor(3) as ex:
            for z in ex.map(matches, rg):
                for _, _, pid, tf, mf in z:
                    k = {0: 'BTC', 5: 'SOL', 47: 'BONK'}.get(pid, 'other'); a = r.setdefault(k, [0, 0]); a[0] += 1; a[1] += (tf != 0 or mf != 0)
        out[f'{lab} {side}'] = {k: f'{v[1]}/{v[0]} fills with a non-zero fee' for k, v in sorted(r.items())}; print(lab, side, out[f'{lab} {side}'], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fee_check.json'), 'w'), indent=1)
