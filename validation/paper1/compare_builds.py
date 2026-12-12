"""Compare the seven delivered PDFs of two checkouts: hash, pages, metadata, and text in both extraction modes.

Identical files are reported as such. Otherwise the extracted text is compared word by word and symbol by symbol, minus
signs, exponents and captions included; every difference is printed. Differences in file metadata alone are harmless
(the build time). The anonymous file is also scanned for names in its text, links, bookmarks, attachments and metadata.

Usage: python validation/paper1/compare_builds.py OTHER_CHECKOUT [--out report.json]
"""
import difflib
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[2]
NAMES = ('JEDC_main', 'JEDC_online_supplement', 'Technical_Appendix', 'Lean_Statements', 'JEDC_main_and_supplement', 'SSRN',
         'JEDC_anonymous_submission')
IDENTITY = re.compile('niroula|pratik|prashant|khatiwada|sujan|mnsu|fianince|minnesota|tribhuvan', re.I)


def text(path, *mode):
    return subprocess.run(['pdftotext', *mode, str(path), '-'], capture_output=True, check=True).stdout.decode('utf-8', 'replace')


def titles(outline):
    for x in outline:
        if isinstance(x, list):
            yield from titles(x)
        else:
            yield x.title


def identity(path):
    r = PdfReader(path)
    links = {str(a.get_object().get('/A', {}).get('/URI', '')) for p in r.pages for a in p.get('/Annots') or []}
    places = {'text': text(path), 'links': ' '.join(links), 'bookmarks': ' '.join(titles(r.outline)), 'attachments': ' '.join(r.attachments),
              'metadata': ' '.join(map(str, (r.metadata or {}).values()))}
    return {k: sorted(set(m.lower() for m in IDENTITY.findall(v))) for k, v in places.items() if IDENTITY.search(v)}


def main():
    other = Path(sys.argv[1])
    out, ok = {}, True
    for name in NAMES:
        a, b = (root / f'pdf_delivered/Paper1_{name}.pdf' for root in (ROOT, other))
        ha, hb = (hashlib.sha256(x.read_bytes()).hexdigest() for x in (a, b))
        ra, rb = PdfReader(a), PdfReader(b)
        row = dict(sha256=ha, rebuilt_sha256=hb, identical_file=ha == hb, pages=[len(ra.pages), len(rb.pages)],
                   title=[str(ra.metadata.title), str(rb.metadata.title)], author=[str(ra.metadata.author), str(rb.metadata.author)], differences={})
        for mode in ((), ('-layout',)):
            x, y = text(a, *mode).split(), text(b, *mode).split()
            diff = [' '.join(x[i1:i2])[:200] + ' -> ' + ' '.join(y[j1:j2])[:200] for tag, i1, i2, j1, j2 in
                    difflib.SequenceMatcher(None, x, y, autojunk=False).get_opcodes() if tag != 'equal'] if x != y else []
            row['differences']['layout' if mode else 'plain'] = diff
        row['same_content'] = row['pages'][0] == row['pages'][1] and row['title'][0] == row['title'][1] and row['author'][0] == row['author'][1] \
            and not any(row['differences'].values())
        ok &= row['same_content']
        out[f'Paper1_{name}.pdf'] = row
        print(f"{name}: pages {row['pages'][0]}/{row['pages'][1]}, " + ('identical file' if ha == hb else 'same content, different bytes' if row['same_content']
              else f"DIFFERENT {sum(map(len, row['differences'].values()))}"))
    found = identity(ROOT / 'pdf_delivered/Paper1_JEDC_anonymous_submission.pdf')
    print('anonymous file, identifying words:', found or 'none')
    ok &= not found
    if '--out' in sys.argv:
        Path(sys.argv[sys.argv.index('--out') + 1]).write_text(json.dumps(dict(files=out, anonymous_identifiers=found, all_same=ok), indent=1) + '\n')
    raise SystemExit(0 if ok else 1)


if __name__ == '__main__':
    main()
