"""Check every number in the GMX v2 evidence of Paper 1 against the saved result files.

Scope: the GMX paragraph of Supplement Section sec:evidence (on-chain description) (from \\label{sec:gmx_natural_exp} to the start of Section 9) and
Technical Appendix Section T20 (from \\label{app:gmx_natural_exp} to the reference list), which since blind panel
round 14 holds the figure caption, the four exercises and the summary table.

gmx_numbers_1211.json lists the claims in the format of taiwan_numbers_1202.json (see verify_taiwan_numbers.py, whose
tokenizer and matching rule are used here): each claim names a document ("main" or "tech"), an exact text snippet and
one value per number in the snippet, in order:
  "K:path/to/leaf"   a value in a saved result file (K names the file in "sources", relative to the repository root);
  "=expression"      a value computed from saved values, with v("K:path") and raw("K:path") inside the expression;
  "#reason"          not a data value (a date, a design constant such as a leverage cap or a threshold, a year).
Several values joined by " && " must all agree with the one printed number; "~N" after a value means the printed
number is rounded to N significant figures. The script also requires that every number in the scope lies inside some
claim. It writes gmx_numbers_verified.json and exits non-zero on any failure.

The study is unregistered and exploratory; this check ties the printed numbers to the result files and
says nothing about the design.

Usage: python verify_gmx_numbers.py
"""
import json
import math
import re
import sys
from pathlib import Path

import verify_taiwan_numbers as V

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DOCS = {'main': HERE / 'Paper1_JEDC_main.tex', 'tech': HERE / 'Paper1_Technical_Appendix.tex'}
SPEC = HERE / 'gmx_numbers_1211.json'


def main():
    spec = json.loads(SPEC.read_text())
    data = {key: json.loads((ROOT / rel).read_text()) for key, rel in spec['sources'].items()}

    def raw(ref):
        key, path = ref.split(':', 1)
        return V._get(data[key], path)

    def v(ref):
        return float(raw(ref))

    env = {'v': v, 'raw': raw, 'math': math, 'sqrt': math.sqrt, 'abs': abs, 'min': min, 'max': max, 'len': len,
           'sum': sum, 'round': round}

    def check_one(spec_v, mant, exp, dec):
        sig = None
        sv = spec_v
        m = re.search(r'~(\d)$', sv)
        if m:
            sig = int(m.group(1))
            sv = sv[:m.start()]
        for part in sv.split(' && '):
            try:
                value = eval(part[1:], dict(env)) if part.startswith('=') else v(part)
            except Exception as ex:  # noqa: BLE001
                return f'{part}: {type(ex).__name__}: {ex}'
            if not V._matches(value, mant, exp, dec, sig):
                return f'printed {mant}e{exp} but value {value!r} ({part})'
        return None

    import blind_1204  # the named sources carry a blind-review switch around commit identifiers
    texts = {k: blind_1204.named_reading(p.read_text()) for k, p in DOCS.items()}
    import round15_1212
    texts['evid'] = round15_1212.evidence_text()  # text that round 15 moved from the main text to the supplement
    covered = {k: set() for k in texts}
    report = {'claims': [], 'uncovered': [], 'all_ok': True}
    ok = True
    for c in spec['claims']:
        doc = texts[c['doc']]
        snippet = c['text']
        rec = {'text': snippet[:120], 'doc': c['doc'], 'ok': True, 'problems': []}
        if doc.find(snippet) < 0:
            rec['ok'] = False
            rec['problems'].append('snippet not found')
            report['claims'].append(rec)
            ok = False
            continue
        toks = V.tokens(snippet)
        if len(toks) != len(c['values']):
            rec['ok'] = False
            rec['problems'].append(f'{len(toks)} numbers in snippet, {len(c["values"])} values: '
                                   + str([t[2] for t in toks]))
        for (a, e, mant, exp, val, dec), spec_v in zip(toks, c['values']):
            for occ in [m.start() for m in re.finditer(re.escape(snippet), doc)]:
                covered[c['doc']].add(occ + a)
            if spec_v.startswith('#'):
                continue
            problem = check_one(spec_v, mant, exp, dec)
            if problem:
                rec['ok'] = False
                rec['problems'].append(problem)
        ok &= rec['ok']
        report['claims'].append(rec)
    for doc_key, start_pat, end_pat in spec['scope']:
        t = texts[doc_key]
        i = t.index(start_pat)
        j = t.index(end_pat, i + len(start_pat))
        for (a, e, mant, exp, val, dec) in V.tokens(t[i:j]):
            if i + a not in covered[doc_key]:
                report['uncovered'].append({'doc': doc_key, 'number': mant, 'context': t[i + a - 60:i + e + 30]})
    if report['uncovered']:
        ok = False
    values = [x for c in spec['claims'] for x in c['values']]
    report['n_claims'] = len(spec['claims'])
    report['n_numbers_checked'] = len(values)
    report['n_data_values'] = sum(1 for x in values if not x.startswith('#'))
    report['n_not_data'] = sum(1 for x in values if x.startswith('#'))
    report['all_ok'] = ok
    (HERE / 'gmx_numbers_verified.json').write_text(json.dumps(report, indent=1))
    for r in report['claims']:
        if not r['ok']:
            print('FAIL', r['doc'], repr(r['text'][:80]), r['problems'])
    for u in report['uncovered']:
        print('UNCOVERED', u['doc'], u['number'], repr(u['context']))
    print(f"claims {report['n_claims']}, numbers {report['n_numbers_checked']} "
          f"(data values {report['n_data_values']}), uncovered {len(report['uncovered'])}, all ok: {ok}")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
