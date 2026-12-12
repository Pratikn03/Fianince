"""Check every number in the Taiwan evidence of Paper 1 against the saved result files.

Scope: main Section 8.2 (sec:taiwan), Supplement Section sec:evidence_taiwan and
Supplement Tables tab:p1m_sensitivity and tab:p1t_all.

taiwan_numbers_1202.json lists claims. Each claim names a document ("main" or "supp"), an exact text snippet, and one
value per number in the snippet, in order; the document "evid" is Supplement Section sec:evidence, which round 15
moved from the main text, read with the main text's reference prefixes:
  "K:path/to/leaf"   a value in a saved result file (K names the file in "sources"; list indices as [i]; a source
                     may be a member of a zip, "archive.zip::member", and a .jsonl source is a list of records);
  "=expression"      a value computed from saved values, with v("K:path") (numbers), raw("K:path") (any value) and
                     ledger_rows() (the rows of EMPIRICAL_LEDGER.md) inside the expression;
  "@P:text"          a constant fixed by a protocol file (P names it in "texts"), checked to contain the text;
  "#reason"          not a data value (a year, a date, a lag index, a design constant), with the reason.
Several values joined by " && " must all agree with the one printed number.
A printed number matches a value if they agree to the printed precision (half a unit in the last printed digit;
"5{,}700" and "19" count as rounded to two significant figures, written as "~2" after the value).
The script also requires that every number in the scope lies inside some claim. It writes
taiwan_numbers_verified.json and exits non-zero on any failure.

Usage: python verify_taiwan_numbers.py
"""
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
EMP = HERE.parents[1] / 'p1_empirics'
DOCS = {'main': HERE / 'Paper1_JEDC_main.tex', 'supp': HERE / 'Paper1_JEDC_online_supplement.tex'}
SPEC_EXTRA = ['taiwan_numbers_supp_1202.json']

# ----------------------------------------------------------------------------------------------- tokenizer ---
_MASK_GROUP = re.compile(r'(\\(?:ref|label|cite|citep|citet|eqref|includegraphics|nolinkurl|url|texttt)\*?(?:\[[^\]]*\])?\{)')
_NUM = re.compile(r'(?<![\w\\.])(-?\d+(?:\{,\}\d{3}|,\d{3}(?!\d))*(?:\.\d+)?)')
_TIMES = re.compile(r'\s*\\times\s*10\^(?:\{(-?\d+)\}|(\d))')
_POW = re.compile(r'\^(?:\{(-?\d+)\}|(\d))')


def _brace_end(s, i):
    """Index just after the brace group that starts at s[i] == '{'."""
    depth = 0
    for k in range(i, len(s)):
        if s[k] == '{':
            depth += 1
        elif s[k] == '}':
            depth -= 1
            if depth == 0:
                return k + 1
    return len(s)


def _mask(s):
    """Character mask of places whose digits are not reported numbers: command arguments (\\ref, \\label, ...),
    superscripts and subscripts (except a power of ten after \\times), column specs and widths."""
    m = [False] * len(s)
    for g in _MASK_GROUP.finditer(s):
        e = _brace_end(s, g.end() - 1)
        for k in range(g.start(), e):
            m[k] = True
    for g in re.finditer(r'\[width=[^\]]*\]|\{@\{\}[^}]*\}|p\{[^}]*\\linewidth\}|\\multicolumn\{\d+\}|\\begin\{tabular\}\{[^}]*\}|\\resizebox\{[^}]*\}\{[^}]*\}|\\cmidrule\([^)]*\)\{[^}]*\}|\\vspace\{[^}]*\}', s):
        for k in range(g.start(), g.end()):
            m[k] = True
    for g in re.finditer(r'[\^_]', s):
        i = g.start()
        if s[max(0, i - 3):i] == '10' or re.search(r'\\times\s*10$', s[max(0, i - 20):i]):
            continue  # power of ten of a reported number
        j = i + 1
        if j < len(s) and s[j] == '{':
            e = _brace_end(s, j)
        else:
            e = min(len(s), j + 1)
        for k in range(i, e):
            m[k] = True
    return m


def tokens(s):
    """Reported numbers in s: [(start, end, mantissa string, exponent, value, decimals)]."""
    mask = _mask(s)
    out = []
    consumed = 0
    for g in _NUM.finditer(s):
        a = g.start()
        if a < consumed or mask[a] or (g.group(1).startswith('-') and a + 1 < len(s) and mask[a + 1]):
            continue
        mant = g.group(1)
        if mant.startswith('-') and a > 0 and s[a - 1] == '-':
            mant = mant[1:]  # an en dash, as in 2013--2016
            a += 1
        e = g.end()
        exp = 0
        t = _TIMES.match(s, e)
        if t:
            exp = int(t.group(1) if t.group(1) is not None else t.group(2))
            e = t.end()
        elif mant in ('10', '-10'):
            t = _POW.match(s, e)
            if t:  # a bare power of ten, as in p < 10^{-4}
                exp = int(t.group(1) if t.group(1) is not None else t.group(2))
                mant = mant[:-1]
                e = t.end()
        consumed = e
        digits = mant.replace('{,}', '').replace(',', '')
        dec = len(digits.split('.')[1]) if '.' in digits else 0
        out.append((a, e, mant, exp, float(digits) * 10 ** exp, dec))
    return out


# ------------------------------------------------------------------------------------------------- values ---
def _get(obj, path):
    for part in re.findall(r'[^/\[\]]+|\[\d+\]', path):
        if part.startswith('['):
            obj = obj[int(part[1:-1])]
        else:
            obj = obj[part]
    return obj


def _read(rel):
    """Text of a file under ceiling_suite/p1_empirics, or of a member of a zip there ('archive.zip::member')."""
    if '::' in rel:
        import zipfile
        archive, member = rel.split('::', 1)
        with zipfile.ZipFile(EMP / archive) as z:
            return z.read(member).decode()
    return (EMP / rel).read_text()


def ledger_rows():
    """Rows of the outcome table of EMPIRICAL_LEDGER.md as lists of stripped cells (0 ID, 1 observation, 4 result)."""
    return [[c.strip() for c in line.strip().strip('|').split('|')]
            for line in (EMP / 'EMPIRICAL_LEDGER.md').read_text().splitlines() if line.startswith('| E')]


def _num(mant):
    return float(mant.replace('{,}', '').replace(',', ''))


def _matches(value, mant, exp, dec, sig=None):
    if sig is not None:  # rounded to `sig` significant figures
        if value == 0:
            return _num(mant) == 0
        r = round(value, sig - 1 - int(math.floor(math.log10(abs(value)))))
        return abs(r - _num(mant) * 10 ** exp) <= 1e-9 * max(1.0, abs(r))
    x = value / 10 ** exp
    return abs(x - _num(mant)) <= 0.5 * 10 ** (-dec) * (1 + 1e-9) + 1e-12


def main():
    spec = json.loads((HERE / 'taiwan_numbers_1202.json').read_text())
    for extra in SPEC_EXTRA:  # further claim files extend the scope (same format)
        p = HERE / extra
        if p.exists():
            more = json.loads(p.read_text())
            if more.get('complete') is not True:  # a claim file still being written is not loaded
                continue
            spec['sources'].update(more.get('sources', {}))
            spec.setdefault('texts', {}).update(more.get('texts', {}))
            spec['scope'] += more.get('scope', [])
            spec['claims'] += more.get('claims', [])
    data = {key: json.loads(_read(rel)) if not rel.endswith('.jsonl') else
            [json.loads(line) for line in _read(rel).splitlines() if line.strip()]
            for key, rel in spec['sources'].items()}

    def raw(ref):
        key, path = ref.split(':', 1)
        return _get(data[key], path)

    def v(ref):
        return float(raw(ref))

    protocols = {k: _read(rel) for k, rel in spec.get('texts', {}).items()}
    env = {'v': v, 'raw': raw, 'math': math, 'sqrt': math.sqrt, 'Fraction': Fraction, 'ledger_rows': ledger_rows}

    def check_one(spec_v, mant, exp, dec):
        """Returns a problem string, or None if the printed number agrees with spec_v."""
        if spec_v.startswith('@'):
            key, needle = spec_v[1:].split(':', 1)
            return None if needle in protocols[key] else f'{key} does not contain {needle!r}'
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
            if not _matches(value, mant, exp, dec, sig):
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
        pos = doc.find(snippet)
        rec = {'text': snippet[:120], 'doc': c['doc'], 'ok': True, 'problems': []}
        if pos < 0:
            rec['ok'] = False
            rec['problems'].append('snippet not found')
            report['claims'].append(rec)
            ok = False
            continue
        toks = tokens(snippet)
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
    # coverage of every number in scope
    for doc_key, start_pat, end_pat in spec['scope']:
        t = texts[doc_key]
        i = t.index(start_pat)
        j = t.index(end_pat, i + len(start_pat))
        for (a, e, mant, exp, val, dec) in tokens(t[i:j]):
            if i + a not in covered[doc_key]:
                report['uncovered'].append({'doc': doc_key, 'number': mant, 'context': t[i + a - 60:i + e + 30]})
    if report['uncovered']:
        ok = False
    report['n_claims'] = len(spec['claims'])
    report['n_numbers_checked'] = sum(len(c['values']) for c in spec['claims'])
    report['n_data_values'] = sum(1 for c in spec['claims'] for x in c['values'] if not x.startswith(('#', '@')))
    report['n_protocol_values'] = sum(1 for c in spec['claims'] for x in c['values'] if x.startswith('@'))
    report['n_not_data'] = sum(1 for c in spec['claims'] for x in c['values'] if x.startswith('#'))
    report['all_ok'] = ok
    (HERE / 'taiwan_numbers_verified.json').write_text(json.dumps(report, indent=1))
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
