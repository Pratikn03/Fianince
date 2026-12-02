"""Check the facts of main Section 8.3 against the official documents they come from.

Downloads each source listed in evidence_sources_1202.json (trying its URLs in order), extracts the text, and checks
that every fact's source strings occur in it. Writes evidence_sources_verified.json with, for each source, the URL
used, the SHA-256 of the downloaded file, and, for each fact, whether every string was found. Needs network access
(GitHub Actions or Colab); the session workspace cannot reach these sites.

Usage: python verify_episode_sources.py [--out evidence_sources_verified.json]
"""
import argparse
import hashlib
import io
import json
import re
import sys
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
UA = 'Paper1-replication research script (github.com/Pratikn03/Fianince)'


def fetch(url):
    req = urllib.request.Request(url, headers={'User-Agent': UA, 'Accept': '*/*'})
    with urllib.request.urlopen(req, timeout=120) as r:
        return r.read()


def text_of(raw):
    if raw[:5] == b'%PDF-':
        from pypdf import PdfReader
        reader = PdfReader(io.BytesIO(raw))
        return '\n'.join((p.extract_text() or '') for p in reader.pages)
    html = raw.decode('utf-8', 'replace')
    html = re.sub(r'(?is)<(script|style).*?</\1>', ' ', html)
    return re.sub(r'<[^>]+>', ' ', html)


def norm(s):
    s = s.replace('–', '-').replace('—', '-').replace(' ', ' ').replace('‑', '-')
    return re.sub(r'\s+', ' ', s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=str(HERE / 'evidence_sources_verified.json'))
    args = ap.parse_args()
    spec = json.loads((HERE / 'evidence_sources_1202.json').read_text())
    out = {'checked_at_utc': datetime.now(timezone.utc).isoformat(timespec='seconds'), 'sources': {}, 'facts': {}}
    texts = {}
    for key, src in spec['sources'].items():
        rec = {'citation': src['citation'], 'url_used': None, 'sha256': None, 'errors': []}
        for url in src['urls']:
            try:
                raw = fetch(url)
                t = norm(text_of(raw))
                if len(t) < 2000:
                    raise ValueError(f'only {len(t)} characters of text')
                rec.update(url_used=url, sha256=hashlib.sha256(raw).hexdigest(), characters=len(t))
                texts[key] = t
                break
            except Exception as e:  # try the next copy
                rec['errors'].append(f'{url}: {type(e).__name__}: {e}'[:300])
        out['sources'][key] = rec
    ok = True
    for f in spec['facts']:
        if f['source'] not in spec['sources']:
            out['facts'][f['id']] = {'checked': False, 'note': f.get('note', 'not a downloadable source')}
            continue
        t = texts.get(f['source'])
        found = {s: (t is not None and norm(s) in t) for s in f['source_strings']}
        out['facts'][f['id']] = {'checked': t is not None, 'found': found, 'all_found': t is not None and all(found.values())}
        ok &= out['facts'][f['id']]['all_found']
    out['all_found'] = ok
    Path(args.out).write_text(json.dumps(out, indent=1))
    for k, v in out['facts'].items():
        print(k, 'OK' if v.get('all_found') else ('SKIPPED' if not v.get('checked') and 'note' in v else 'MISSING'), v.get('found', ''))
    print('all facts found in their sources:', ok)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
