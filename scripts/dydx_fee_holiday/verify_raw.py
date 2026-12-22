"""Check every raw file: it decompresses and its sha256 equals the manifest line written at download."""
import os, json, gzip, hashlib
R = os.path.expanduser('~/Downloads/Machine_Markets_Local_Backups/dydx_fee_holiday/raw/')
for st in ('subaccounts', 'stats'):
    man = {}
    for l in open(f'{R}manifest_{st}.jsonl'):
        try: x = json.loads(l); man[x['k']] = x['sha256']
        except ValueError: print('bad manifest line', l[:60])
    bad = []; no = []; n = 0
    for f in sorted(os.listdir(R + st)):
        if not f.endswith('.pb.gz'): print('leftover', f); continue
        n += 1; k = int(f[:-6])
        try: h = hashlib.sha256(gzip.open(f'{R}{st}/{f}').read()).hexdigest()
        except Exception as e: bad.append(k); continue
        if k not in man: no.append(k)
        elif man[k] != h: bad.append(k)
    print(st, 'files', n, 'bad', bad, 'without manifest line', no)
