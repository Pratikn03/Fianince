"""Damaged copies that ledger.py and release.py must reject, each next to an undamaged copy that passes.

  python test_release.py

The labels M01, M02, ... are those of the revision plan. Every case changes one thing in a temporary copy. The Lean side (a missing
or weakened theorem, an extra axiom) is represented by the receipt that Lean would print.
"""
import json
import re
import shutil
import tempfile
from pathlib import Path

import ledger
import release

RESULTS = []


def case(label, what, problems, expect):
    hit = any(expect in p for p in problems) if expect else not problems
    RESULTS.append(hit)
    print('ok  ' if hit else 'FAIL', label, what, '' if hit else f'-> {problems}')


def receipt(stored):
    return ''.join(f"@@ {n} | {'definition' if v['axioms'] is None else '[' + ', '.join(v['axioms']) + ']'} |\n{v['statement']}\n"
                   for n, v in stored.items())


def files_case(label, what, change, expect):
    """check_files on a copy of the revision folder, the obligations and statements.json."""
    keep = {k: getattr(release, k) for k in ('REV', 'ORDER', 'BUILD', 'CONSUMER', 'AUDIT', 'STATEMENTS', 'HERE', 'cited', 'modules', 'sources')}
    with tempfile.TemporaryDirectory() as d:
        rev, here = Path(d) / 'rev', Path(d) / 'here'
        rev.mkdir()
        for p in [*release.REV.glob('*.lean'), release.ORDER, release.BUILD]:
            shutil.copy(p, rev)
        shutil.copytree(release.HERE / 'obligations', here / 'obligations')
        for p in release.HERE.glob('*.json'):
            shutil.copy(p, here)
        release.REV, release.HERE = rev, here
        release.ORDER, release.CONSUMER = rev / keep['ORDER'].name, rev / keep['CONSUMER'].name
        release.AUDIT, release.BUILD = rev / keep['AUDIT'].name, rev / keep['BUILD'].name
        release.STATEMENTS = here / 'statements.json'
        release.cited = lambda: keep['cited'](here)
        release.modules = lambda: keep['modules'](rev)
        try:
            change(rev, here)
            try:
                found = release.check_files()
            except SystemExit as e:
                found = [str(e)]
        finally:
            for k, v in keep.items():
                setattr(release, k, v)
    case(label, what, found, expect)


def edit(path, pattern, new):
    s = path.read_text()
    t = re.sub(pattern, new, s, count=1, flags=re.M)
    assert s != t, f'{path.name}: the pattern of this test is gone'
    path.write_text(t)


def statements():
    stored = json.loads(release.STATEMENTS.read_text())
    names = [n for n, v in stored.items() if v['axioms'] is not None]
    defs = [n for n, v in stored.items() if v['axioms'] is None]

    def run(label, what, change, expect):
        s = {n: dict(v) for n, v in stored.items()}
        change(s)
        case(label, what, release.compare(release.printed(receipt(s)), stored), expect)

    many = next(n for n in names if '∧' in stored[n]['statement'])
    run('M00', 'undamaged statements', lambda s: None, '')
    run('M01', 'a theorem is gone', lambda s: s.pop(names[0]), 'missing')
    run('M01', 'the last clause of a theorem is gone',
        lambda s: s[many].update(statement=s[many]['statement'].rsplit('∧', 1)[0]), 'changed')
    for old, new in (('< ', '≤ '), ('/ 4', '/ 3'), ('∃ C', '∀ C'), ('4 * K - 2', '4 * K - 1')):
        n = next(n for n in names if old in stored[n]['statement'])
        run('M02', f'{old.strip()} becomes {new.strip()}', lambda s, n=n, old=old, new=new:
            s[n].update(statement=s[n]['statement'].replace(old, new, 1)), 'changed')
    run('M03', 'one more hypothesis', lambda s: s[names[2]].update(statement='(h : budget = fitted) → ' + s[names[2]]['statement']), 'changed')
    run('M04', 'a statement replaced by True', lambda s: s[names[0]].update(statement='True'), 'changed')
    run('M04', 'a definition replaced by True', lambda s: s[defs[0]].update(statement='Prop := True'), 'changed')
    run('M05', 'an admitted helper', lambda s: s[names[0]].update(axioms=['propext', 'sorryAx']), 'rests on')
    run('M06', 'compiler trust', lambda s: s[names[0]].update(axioms=['Lean.ofReduceBool']), 'rests on')
    run('M20', 'two statements swapped', lambda s: s.update({names[0]: stored[names[1]], names[1]: stored[names[0]]}), 'changed')


def sources():
    last = release.ORDER.read_text().split()[-1]
    files_case('M00', 'undamaged sources', lambda r, h: None, '')
    files_case('M05', 'sorry in a proof', lambda r, h: edit(r / 'PublicationRevision86.lean', r':= by\n', ':= by\n  sorry\n'), 'forbidden')
    files_case('M06', 'native_decide', lambda r, h: edit(r / 'PublicationRevision86.lean', r':= by\n', ':= by native_decide\n'), 'forbidden')
    files_case('M07', 'a module left out of the order', lambda r, h: edit(r / release.ORDER.name, rf'^{last}$\n', ''), 'order')
    files_case('M07', 'a module file is gone', lambda r, h: (r / 'PublicationRevision86d.lean').unlink(), 'not found')
    files_case('M07', 'a new module nobody lists', lambda r, h: (r / 'PublicationRevision90zz.lean').write_text('theorem x : 1 = 1 := rfl\n'), 'order')
    files_case('M07', 'a module left out of the audit', lambda r, h: edit(r / release.AUDIT.name, r'^  `.*,\n', ''), 'ClosureAudit')
    files_case('M07', 'a library module left out of the CI build', lambda r, h: edit(r / release.BUILD.name, r'^Mathlib\..*\n', ''), 'imports differs')
    files_case('M08', 'an axiom line is gone', lambda r, h: edit(r / 'PublicationRevision86Axioms.lean', r'^#print axioms .*\n', ''), 'no axiom line')
    files_case('M20', 'a claim left out of the consumer', lambda r, h: edit(r / release.CONSUMER.name, r'^  `.*,\n', ''), 'differs from the ledger')
    files_case('M20', 'a claim cites a name that does not exist', lambda r, h:
               edit(h / 'obligations/rev86.json', r'Paper1Revision86\.main_6_2_i"', 'Paper1Revision86.main_6_2_one"'), 'not found')


def receipts():
    def run(label, what, change, expect):
        with tempfile.TemporaryDirectory() as d:
            rev, out = Path(d) / 'rev', Path(d) / 'out'
            rev.mkdir(), out.mkdir()
            for p in release.REV.glob('PublicationRevision86*Axioms.lean'):
                shutil.copy(p, rev)
                names = re.findall(r'#print axioms (\S+)', p.read_text())
                (out / f"revision{p.stem.removeprefix('PublicationRevision').removesuffix('Axioms')}-axioms.txt").write_text(
                    ''.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names))
            (out / 'new-closure-audit.txt').write_text('modules audited: 0; theorems audited: 0; nonstandard axioms: #[]')
            (out / 'claims-statements.txt').write_text(receipt(json.loads(release.STATEMENTS.read_text())))
            change(out / 'revision86-axioms.txt', out)
            case(label, what, release.check_receipts(out, rev), expect)

    run('M00', 'undamaged receipts', lambda p, d: None, '')
    run('M08', 'a receipt is gone', lambda p, d: p.unlink(), 'receipts and axiom files differ')
    run('M08', 'a receipt is empty', lambda p, d: p.write_text(''), 'results for')
    run('M08', 'a receipt is cut', lambda p, d: p.write_text(''.join(p.read_text().splitlines(True)[:-1])), 'results for')
    run('M08', 'a receipt too many', lambda p, d: shutil.copy(p, d / 'revision99-axioms.txt'), 'receipts and axiom files differ')
    run('M08', "a name that differs by a prime", lambda p, d: p.write_text(p.read_text().replace("' depends", "'' depends", 1)), 'results for')
    run('M05', 'sorryAx in a receipt', lambda p, d: p.write_text(p.read_text().replace('propext', 'sorryAx', 1)), 'axioms')
    run('M07', 'the audit left a module out', lambda p, d: (d / 'new-closure-audit.txt').write_text('modules audited: 1; nonstandard axioms: #[]'), 'closure audit')
    run('M08', 'the statements were not printed', lambda p, d: (d / 'claims-statements.txt').unlink(), 'missing')


def claims():
    inv, obl = ledger.inventory(), ledger.obligations()

    def run(label, what, change, expect):
        i, o = json.loads(json.dumps(inv)), json.loads(json.dumps(obl))
        change(i, o)
        case(label, what, ledger.problems(i, o), expect)

    run('M00', 'undamaged ledger', lambda i, o: None, '')
    run('M01', 'a printed result disappears', lambda i, o: i.pop(0), 'expected')
    run('M18', 'the conjecture becomes a theorem', lambda i, o:
        next(r for r in i if r['kind'] == 'conjecture').update(kind='theorem'), 'expected')
    run('M18', 'an open claim counts as proved', lambda i, o:
        next(r for r in o if r['status'] in ('REFUTED', 'OPEN', 'PARTIAL')).update(status='PROVED'), 'nothing open')
    run('M20', 'a clause listed twice', lambda i, o: o.append(dict(o[0])), 'listed twice')
    run('M20', 'a clause of no result', lambda i, o: o[0].update(id='main/n:none/i'), 'no such result')


def incomplete():
    """A result with a printed part that has no row is not counted as proved."""
    result = next(r for r in ledger.inventory() if r['id'] == 'main/n:target')
    rows = [r for r in ledger.obligations() if ledger.parent(r['id']) == 'main/n:target']
    whole = ledger.state(rows, ledger.unrecorded(result, rows))
    cut = [r for r in rows if not r['id'].endswith('/iii')]
    case('M01', 'a part without a row', [whole, ledger.state(cut, ledger.unrecorded(result, cut))], 'INCOMPLETE')
    case('M00', 'every part has a row', [whole] if whole != 'PROVED' else [], '')


def workflow():
    ci = (release.ROOT / '.github/workflows/ci.yml').read_text()
    block = ci[ci.index("lake env bash"):ci.index('\n          LEAN_CHECK\n')] if "<<'LEAN_CHECK'" in ci else ci
    need = {'bash -e <<': 'a failing command would pass', 'set -o pipefail': 'a failing command before tee would pass', 'revisions86_96.order': 'the new modules are not built',
            'release.py check': 'the receipts are not checked'}
    case('M10', 'the CI job stops at a failing command and checks every receipt', [v for k, v in need.items() if k not in block], '')


if __name__ == '__main__':
    statements(), sources(), receipts(), claims(), incomplete(), workflow()
    print(f'{sum(RESULTS)} of {len(RESULTS)} as expected')
    raise SystemExit(0 if all(RESULTS) else 1)
