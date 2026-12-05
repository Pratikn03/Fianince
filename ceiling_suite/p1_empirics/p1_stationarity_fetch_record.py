"""Record of the exchange responses behind results/p1_stationarity_results.json (Fix 11 of the master plan, 4 December
2026; post hoc, not registered). Reads the manifest that the notebook cell of P1_Stationarity_Colab.ipynb wrote while
it fetched the responses (one line per response: path, url, sha256, utc) and writes a summary without any market data:
how many responses, from which host, which calendar dates were requested, and the hash of the manifest.

The responses themselves are the exchange's public daily files; they are not redistributed with the repository. The
record shows that no date after 30 December 2016 was requested (the holdout of the registered test starts in 2019).

    python3 p1_stationarity_fetch_record.py MANIFEST.jsonl     # writes results/p1_stationarity_fetch_20261204.json once
"""
import collections
import hashlib
import json
import re
import sys
from pathlib import Path

OUT = Path(__file__).resolve().parent / 'results' / 'p1_stationarity_fetch_20261204.json'
LAST_DEVELOPMENT_DAY = '20161230'


def main():
    man = Path(sys.argv[1])
    raw = man.read_bytes()
    rows = [json.loads(line) for line in raw.decode().splitlines() if line.strip()]
    dates = sorted(d for r in rows for d in re.findall(r'(?<!\d)(\d{8})(?!\d)', r['url']))
    by_kind = collections.Counter(r['path'].split('/')[0] for r in rows)
    rec = {'purpose': 'summary of the manifest of exchange responses fetched for the Fix 11 per-stock tests; no market data',
           'manifest_sha256': hashlib.sha256(raw).hexdigest(),
           'responses': len(rows), 'distinct_paths': len({r['path'] for r in rows}),
           'by_endpoint': dict(sorted(by_kind.items())),
           'hosts': sorted({re.match(r'https://[^/]+', r['url']).group(0) for r in rows}),
           'first_date_requested': dates[0], 'last_date_requested': dates[-1],
           'dates_after_development_period': sum(d > '20161231' for d in dates),
           'dates_before_2013': sum(d < '20130101' for d in dates),
           'fetched_utc': [min(r['utc'] for r in rows), max(r['utc'] for r in rows)]}
    if OUT.exists():
        raise SystemExit(f'{OUT} exists; the record is made once')
    OUT.write_text(json.dumps(rec, indent=1) + '\n')
    print(json.dumps(rec, indent=1))


if __name__ == '__main__':
    main()
