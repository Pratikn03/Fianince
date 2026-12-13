"""Ledger of every mathematical claim of Paper 1 against the Lean files.

  python ledger.py            write inventory.json and LEDGER.csv and print the counts
  python ledger.py --check    fail if the TeX, the obligations or the written files disagree

inventory.json   every numbered theorem, proposition, lemma and corollary with the SHA-256 of its statement and the statement cut
                 into clauses, and the named claims outside the numbering (EXTRA below). Nothing in it is typed by hand.
obligations/     one JSON file per group of results, written by the people or tools that did the proofs. One row per clause:
                   id        document/label/clause, e.g. main/n:suff/a
                   says      what the clause claims, in a few words
                   lean      fully qualified names of the Lean theorems that state the clause
                   status    PROVED   the Lean theorems state the clause as printed, or more
                             PARTIAL  something printed is missing or an unprinted hypothesis is used; `open` says what
                             OPEN     no Lean theorem states the clause
                             REFUTED  the clause as printed is false or cannot be stated; `open` says why
                             MODEL    a modeling assumption, a definition or a convention, not a claim
                   open      what is missing (empty only for PROVED and MODEL)
A result counts as proved only when every printed part (i), (ii), ... has a row, all rows are PROVED or MODEL and at least one is
PROVED. The counts say how many statements
have a Lean proof. They do not say that the model is right, that a person has compared the statements, or how likely
the paper is to be accepted.
"""
import csv
import hashlib
import io
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
P = ROOT / 'ceiling_suite/papers/paper1_jedc_short'
DOCS = {'main': 'Paper1_JEDC_main', 'supplement': 'Paper1_JEDC_online_supplement', 'appendix': 'Paper1_Technical_Appendix'}
EXPECTED = {'main': 12, 'supplement': 43, 'appendix': 28}
STATUS = ('PROVED', 'MODEL', 'PARTIAL', 'OPEN', 'REFUTED')
KINDS = r'\\begin\{(theorem|proposition|lemma|corollary|remark|conjecture)\}'
EXTRA = (  # id, document, first words, last words
    ('extra/duality', 'supplement', r'\emph{Duality.} For real $z', r'These factors tend to one.'),
    ('extra/lemmaA', 'supplement', r'\paragraph{Lemma A (lower bound on the modulus).}', r'\qed'),
    ('extra/lemmaB', 'supplement', r'\paragraph{Lemma B (approximants that attain it).}', r'\emph{Proof.}'),
    ('extra/harmonic', 'main', r'Let $h(z)$ be the harmonic measure of the unit circle', r'Write $\gamma(z)'),
    ('extra/sniping', 'appendix', r'\emph{Sniping under the two clocks', r'total merged weight).'))


def squeeze(s):
    return re.sub(r'\s+', ' ', s).strip()


ROMAN = ('i', 'ii', 'iii', 'iv', 'v', 'vi', 'vii', 'viii', 'ix', 'x')


def parts(body):
    """The labels (i), (ii), ... printed by the outer enumerate lists of a statement; items of inner lists do not count."""
    n, stack = 0, []
    for m in re.finditer(r'\\(begin|end)\{(enumerate|itemize)\}|\\item\b', body):
        if m.group(1) == 'begin':
            stack.append(m.group(2))
        elif m.group(1) == 'end':
            stack.pop()
        else:
            n += stack == ['enumerate']
    return list(ROMAN[:n])


def sha(s):
    return hashlib.sha256(squeeze(s).encode()).hexdigest()


def clauses(body):
    """Text before the first item, each item (nested ones included), and the text after the list."""
    marks = [m.start() for m in re.finditer(r'\\item\b', body)]
    if not marks:
        return [squeeze(body)]
    end = max((m.end() for m in re.finditer(r'\\end\{(?:enumerate|itemize)\}', body)), default=len(body))
    cuts = [0, *marks, end, len(body)]
    parts = (squeeze(re.sub(r'\\(?:begin|end)\{(?:enumerate|itemize)\}(?:\[[^\]]*\])?', '', body[a:b])) for a, b in zip(cuts, cuts[1:]))
    return [c for c in parts if c]


def inventory():
    rows = []
    for doc, stem in DOCS.items():
        t = (P / (stem + '.tex')).read_text()
        num = dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^{}]*)\}', (P / (stem + '.aux')).read_text(errors='replace')))
        for m in re.finditer(KINDS, t):
            body = t[m.end():t.index(r'\end{%s}' % m.group(1), m.end())]
            title = re.match(r'\[((?:[^\[\]]|\[[^\]]*\])*)\]', body)
            labels = re.findall(r'\\label\{([^}]*)\}', body[:700])
            rest = re.sub(r'\\label\{[^}]*\}', '', body[title.end() if title else 0:])
            rows.append({'id': f'{doc}/{labels[0]}', 'document': doc, 'kind': m.group(1), 'number': num.get(labels[0], ''),
                         'title': squeeze(title.group(1)) if title else '', 'statement_sha256': sha(rest), 'parts': parts(rest), 'clauses': clauses(rest)})
        for key, d, first, last in EXTRA:
            if d == doc:
                i = t.index(first)
                text = t[i:t.index(last, i) + len(last)]
                rows.append({'id': key, 'document': doc, 'kind': 'named claim', 'number': '', 'title': squeeze(first)[:60],
                             'statement_sha256': sha(text), 'parts': [], 'clauses': [squeeze(text)]})
    return rows


def numbered(inv):
    return [r for r in inv if r['kind'] in ('theorem', 'proposition', 'lemma', 'corollary')]


def obligations():
    rows = []
    for f in sorted((HERE / 'obligations').glob('*.json')):
        for r in json.loads(f.read_text()):
            rows.append({**r, 'file': f.name})
    return rows


def parent(oid):
    return oid.rsplit('/', 1)[0]


def problems(inv, obl):
    out, ids = [], {r['id'] for r in inv}
    for d, n in EXPECTED.items():
        got = sum(r['document'] == d for r in numbered(inv))
        if got != n:
            out.append(f'{d}: {got} numbered results, {n} expected')
    if len(ids) != len(inv):
        out.append('two results with one id')
    seen = set()
    for r in obl:
        if set(r) - {'file'} != {'id', 'says', 'lean', 'status', 'open'}:
            out.append(f"{r.get('id')}: wrong fields {sorted(r)}")
            continue
        if r['id'] in seen:
            out.append(f"{r['id']}: listed twice")
        seen.add(r['id'])
        if parent(r['id']) not in ids:
            out.append(f"{r['id']}: no such result")
        if r['status'] not in STATUS:
            out.append(f"{r['id']}: status {r['status']}")
        if r['status'] == 'PROVED' and (not r['lean'] or r['open']):
            out.append(f"{r['id']}: PROVED needs Lean names and nothing open")
        if r['status'] in ('PARTIAL', 'OPEN', 'REFUTED') and not r['open']:
            out.append(f"{r['id']}: says nothing about what is open")
        if r['status'] == 'OPEN' and r['lean']:
            out.append(f"{r['id']}: OPEN with Lean names")
    return out


def unrecorded(result, rows):
    """Printed parts without a row. A row belongs to part (iv) when its clause is iv or starts with iv-."""
    have = {re.match(r'[a-z]+', parent_free(r['id'])).group(0) for r in rows if re.match(r'[a-z]+', parent_free(r['id']))}
    return [p for p in result['parts'] if p not in have]


def parent_free(oid):
    return oid.rsplit('/', 1)[1]


def state(rows, missing=()):
    s = {r['status'] for r in rows}
    if not rows:
        return 'NOT REVIEWED'
    if missing:
        return 'INCOMPLETE'
    if 'REFUTED' in s:
        return 'REFUTED'
    if s <= {'PROVED', 'MODEL'}:
        return 'PROVED' if 'PROVED' in s else 'MODEL'
    return 'PARTIAL' if s & {'PROVED', 'PARTIAL'} else 'OPEN'


def table(inv, obl):
    by = {}
    for r in obl:
        by.setdefault(parent(r['id']), []).append(r)
    rows = []
    for r in inv:
        o = by.get(r['id'], [])
        rows.append({'id': r['id'], 'kind': r['kind'], 'number': r['number'], 'title': r['title'], 'state': state(o, unrecorded(r, o)), 'clauses': len(o),
                     'proved': sum(x['status'] == 'PROVED' for x in o), 'partial': sum(x['status'] == 'PARTIAL' for x in o),
                     'open': sum(x['status'] == 'OPEN' for x in o), 'statement_sha256': r['statement_sha256'],
                     'missing': ' | '.join([f'{p}: no row' for p in unrecorded(r, o) if o] + [f"{x['id'].rsplit('/', 1)[1]}: {x['open']}" for x in o if x['open']])})
    return rows


def as_csv(rows):
    f = io.StringIO()
    w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    return f.getvalue()


def main():
    inv, obl = inventory(), obligations()
    bad = problems(inv, obl)
    t = table(inv, obl)
    files = {'inventory.json': json.dumps(inv, indent=1, ensure_ascii=False) + '\n', 'LEDGER.csv': as_csv(t)}
    if '--check' in sys.argv:
        bad += [f'{n} differs from the sources; run ledger.py' for n, s in files.items()
                if not (HERE / n).exists() or (HERE / n).read_text() != s]
    else:
        for n, s in files.items():
            (HERE / n).write_text(s)
    num = {r['id'] for r in numbered(inv)}
    for d in DOCS:
        states = [r['state'] for r in t if r['id'] in num and r['id'].startswith(d + '/')]
        print(f'{d:11s}', ', '.join(f'{k} {states.count(k)}' for k in ('PROVED', 'PARTIAL', 'OPEN', 'REFUTED', 'INCOMPLETE', 'NOT REVIEWED')), f'of {len(states)}')
    rest = [r for r in t if r['id'] not in num]
    print('outside the numbering:', ', '.join(f"{r['id']} {r['state']}" for r in rest))
    print('problems:', bad or 'none')
    raise SystemExit(1 if bad else 0)


if __name__ == '__main__':
    main()
