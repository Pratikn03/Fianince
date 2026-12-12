"""Collect exact Lean statements cited in the Paper 1 manuscript and its full claims register.

Run from the repository root after a build:  python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py

* Declarations of the Lean project (research_extension/current_manuscript_lean_20261008): the elaborated statement
  and axioms are read from its receipt, checked_theorem_types.json, written by verify_formalization.py.
* Declarations in the standalone files research_extension/paper1_publication_revision/PublicationRevision*.lean and
  Paper1Decision.lean (compiled by CI against the same pinned Mathlib): each file is compiled once more with
  `#check @Name` and `#print axioms Name` appended for its cited declarations, and the printed statement and axioms
  are recorded.

A code-font token counts as a cited name if it contains an underscore; inside the two Lean tables of the Technical
Appendix, which print no other code-font words, a name without one (`absorption`) counts too (12 December 2026).

Writes lean_statements.json (every cited name) and lean_statements_all.md (the same, readable). A cited name with no
declaration anywhere is recorded as missing; the build fails if any is missing.

With --no-lean nothing is compiled (use it while another build holds the Lean lock). A standalone declaration that is
not already in lean_statements.json with an elaborated statement is then recorded from its source file: the statement
as written there, and the axioms printed by the `#print axioms` receipt of the file's build (searched in RECEIPTS).
Such entries are listed under 'source_only'; one whose receipt is not found has no axioms and counts as not
elaborated. Run the script again without --no-lean to replace them by elaborated statements.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / 'research_extension/current_manuscript_lean_20261008'
PUB = ROOT / 'research_extension/paper1_publication_revision'
DOCS = ('Paper1_JEDC_main.tex', 'Paper1_JEDC_online_supplement.tex')
# axiom receipts of builds of the standalone files (outputs of `lean PublicationRevisionXAxioms.lean`)
RECEIPTS = [Path(p) for p in os.environ.get('PAPER1_LEAN_RECEIPTS', '').split(':') if p] or [
    ROOT.parent / 'leanbuild/fresh', ROOT.parent / 'leanbuild/olean', *sorted((ROOT.parent / 'leanbuild').glob('scratch_*'))]


# Lean keywords and attributes that Section 9 names when it says the audited files contain none of them: they are
# typeset like declaration names but are not declarations, so they are not looked up (11 December 2026).
NOT_DECLARATIONS = {'native_decide', 'implemented_by'}


def cited_names():
    names = set()
    technical = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    regions = []
    for label in (r'\label{tab:claims_full}', r'\label{tab:newlean}'):  # the two Lean tables of the Technical Appendix
        if label in technical:
            start = technical.index(label)
            regions.append(technical[start:technical.index(r'\end{longtable}', start)])
    documents = [(HERE / name).read_text() for name in DOCS]
    for t, lean_table in [*((d, False) for d in documents), *((r, True) for r in regions)]:
        for raw in re.findall(r'\\(?:texttt|nolinkurl)\{([^}]*)\}', t.replace('\\allowbreak{}', '')):
            n = raw.replace('\\_', '_')
            if re.fullmatch(r"[A-Za-z][\w']*", n) and ('_' in n or lean_table) and n not in NOT_DECLARATIONS:
                names.add(n)
    return sorted(names)


def pub_declarations():
    out = {}
    for f in [*sorted(PUB.glob('PublicationRevision*.lean')), PUB / 'Paper1Decision.lean']:
        text = f.read_text()
        ns = re.findall(r'^namespace\s+(\S+)', text, re.M)
        for m in re.finditer(r'^(?:theorem|lemma)\s+([A-Za-z_][\w\']*)', text, re.M):
            out.setdefault(m.group(1), []).append((f, ns[0] if ns else ''))
    return out


FRESH_OLEANS = Path(os.environ['LEAN_OLEAN']) if os.environ.get('LEAN_OLEAN') else ROOT.parent / 'leanbuild/fresh/olean'
LAKE_DIR = Path(os.environ['PAPER1_LAKE_DIR']) if os.environ.get('PAPER1_LAKE_DIR') else LEAN


def pub_closure(f):
    """The standalone revision files that `f` imports, directly or through other revisions, in build order."""
    order, seen = [], set()

    def visit(g):
        for dep in re.findall(r'^import (PublicationRevision\w*)\s*$', g.read_text(), re.M):
            if dep not in seen and (PUB / (dep + '.lean')).exists():
                seen.add(dep)
                visit(PUB / (dep + '.lean'))
                order.append(dep)
    visit(f)
    return order


def closure_sha(f):
    """Hash of `f` and of every revision file it imports transitively, so a cached statement is refreshed whenever a
    definition it is built from changes."""
    h = hashlib.sha256(f.read_bytes())
    for dep in pub_closure(f):
        h.update(dep.encode())
        h.update((PUB / (dep + '.lean')).read_bytes())
    return h.hexdigest()


def elaborate(f, ns, names):
    """Elaborate `#check`/`#print axioms` for `names` by importing the already compiled module `f`.

    The module and its dependencies must be compiled into FRESH_OLEANS (the from-scratch chain build); otherwise the
    file is compiled from source together with its numbered dependencies, as before."""
    checks = '\n\nset_option pp.proofs false\n' + ''.join(
        f'#check @{ns + "." if ns else ""}{n}\n#print axioms {ns + "." if ns else ""}{n}\n' for n in names)
    env = dict(os.environ, PATH=str(Path.home() / '.elan/bin') + ':' + os.environ['PATH'])
    if (FRESH_OLEANS / (f.stem + '.olean')).exists():
        with tempfile.TemporaryDirectory(prefix='paper1-lean-') as tmp:
            path = Path(tmp) / 'Check.lean'
            path.write_text(f'import {f.stem}' + checks)
            r = subprocess.run(
                ['lake', 'env', 'bash', '-e', '-c', 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$2"', 'lean-statements',
                 str(FRESH_OLEANS), str(path)], cwd=LAKE_DIR, capture_output=True, text=True, timeout=1800, env=env)
    else:
        src = f.read_text() + checks
        dependencies = pub_closure(f)  # transitive, in build order
        with tempfile.TemporaryDirectory(prefix='paper1-lean-') as tmp:
            path = Path(tmp) / 'Check.lean'
            path.write_text(src)
            r = subprocess.run(
                ['lake', 'env', 'bash', '-e', '-c', r'''proof_dir=$1
shift
fresh_dir=$1
shift
source_file=$1
shift
pub=$1
shift
export LEAN_PATH="$proof_dir:$fresh_dir:$LEAN_PATH"
for dep in "$@"; do
    if [ ! -f "$fresh_dir/$dep.olean" ]; then
        lean --root="$pub" -o "$proof_dir/$dep.olean" "$pub/$dep.lean"
    fi
done
lean "$source_file"''', 'lean-statements', tmp, str(FRESH_OLEANS), str(path), str(PUB), *dependencies],
                cwd=LAKE_DIR, capture_output=True, text=True, timeout=1800, env=env)
    out = r.stdout
    res = {}
    for n in names:
        full = (ns + '.' if ns else '') + n
        m = re.search(r'^@?' + re.escape(full) + r'(?:\.\{[^}]*\})? : (.*?)\n(?=\S)', out, re.M | re.S)
        # Lean wraps the axiom list over several lines when the name is long
        a = re.search(r"^'" + re.escape(full) + r"' (?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)", out,
                      re.M | re.S)
        res[n] = {'name': full, 'type': m.group(1).rstrip() if m else None,
                  'axioms': ([x.strip() for x in a.group(1).split(',')] if a and a.group(1) else []) if a else None,
                  'source': str(f.relative_to(ROOT)), 'kind': 'standalone file compiled by CI'}
    errors = [l for l in out.splitlines() if ': error' in l]
    if r.returncode and not errors:
        errors = [r.stderr.strip() or f'Lean exited with status {r.returncode}']
    return res, errors


def _source_statement(text, name):
    """The declaration `theorem name ...` as written, up to the `:=` that starts its proof."""
    m = re.search(r'^(?:theorem|lemma)\s+' + re.escape(name) + r'(?![\w\'])', text, re.M)
    if not m:
        return None
    i = m.end()
    for k in re.finditer(r':=', text[i:]):
        j = i + k.start()
        line = text[text.rfind('\n', 0, j) + 1:j]
        if re.search(r'\blet\s+[^\s:]+(?:\s*:[^=]*)?\s*$', line) or re.search(r'\b(?:let|have)\b', line):
            continue
        return ' '.join(text[i:j].split())
    return None


def _receipt_axioms(full):
    pat = re.compile(r"^'" + re.escape(full) + r"' (?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)",
                     re.M | re.S)
    for d in RECEIPTS:
        if not d.is_dir():
            continue
        for f in sorted(d.iterdir()):
            if f.suffix not in ('.txt', '.log', '.out') or not f.is_file() or f.stat().st_size > 5_000_000:
                continue
            a = pat.search(f.read_text(errors='replace'))
            if a:
                return ([x.strip() for x in a.group(1).split(',')] if a.group(1) else []), str(f)
    return None, None


def from_source(f, ns, names):
    text = f.read_text()
    res = {}
    for n in names:
        full = (ns + '.' if ns else '') + n
        axioms, receipt = _receipt_axioms(full)
        res[n] = {'name': full, 'type': _source_statement(text, n), 'axioms': axioms,
                  'source': str(f.relative_to(ROOT)), 'source_only': True, 'receipt': receipt,
                  'kind': 'standalone file compiled by CI; statement as written in the source, axioms from the build receipt'}
    return res


def main():
    no_lean = '--no-lean' in sys.argv[1:]
    names = cited_names()
    receipt = {x['name'].split('.')[-1]: x for x in json.loads((LEAN / 'checked_theorem_types.json').read_text())}
    srcs = {x['name'].split('.')[-1]: x['source'] for x in json.loads((LEAN / 'named_declarations.json').read_text())}
    pub = pub_declarations()
    out, todo, missing = {}, {}, []
    for n in names:
        if n in receipt:
            x = receipt[n]
            out[n] = {'name': x['name'], 'type': x['type'], 'axioms': x['axioms'],
                      'source': 'research_extension/current_manuscript_lean_20261008/' + srcs.get(n, ''),
                      'kind': 'Lean project (receipt)'}
        elif n in pub:
            f, ns = pub[n][0]
            todo.setdefault((f, ns), []).append(n)
        else:
            missing.append(n)
    all_errors = {}
    old = json.loads((HERE / 'lean_statements.json').read_text())['statements'] if (HERE / 'lean_statements.json').exists() else {}
    for (f, ns), ns_names in sorted(todo.items()):
        sha = hashlib.sha256(f.read_bytes()).hexdigest()
        csha = closure_sha(f)
        # An entry is reused only if neither its file nor any revision it imports has changed. Entries written before the
        # closure hash existed carry only the file hash; they were re-elaborated independently on 3 December 2026 and
        # matched, so they are accepted once and stamped with the closure hash below.
        cached = {n: old[n] for n in ns_names if n in old and old[n].get('source_sha256') == sha and old[n].get('type')
                  and old[n].get('axioms') is not None  # an entry whose axioms were not read is elaborated again
                  and old[n].get('closure_sha256', csha) == csha and not old[n].get('source_only')}
        for n in cached:
            cached[n] = dict(cached[n], closure_sha256=csha)
        rest = [n for n in ns_names if n not in cached]
        out.update(cached)
        if not rest:
            continue
        if no_lean:
            print('from source (no Lean)', f.name, len(rest), flush=True)
            res, errs = from_source(f, ns, rest), []
        else:
            print('elaborating', f.name, len(rest), flush=True)
            res, errs = elaborate(f, ns, rest)
        for v in res.values():
            v['source_sha256'] = sha
            v['closure_sha256'] = csha
        out.update(res)
        if errs:
            all_errors[f.name] = errs
    bad = [n for n, v in out.items() if v['type'] is None or v['axioms'] is None]
    nonstd = {n: v['axioms'] for n, v in out.items()
              if v['axioms'] and not set(v['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}}
    source_only = sorted(n for n, v in out.items() if v.get('source_only'))
    rec = {'cited': len(names), 'missing': missing, 'not_elaborated': bad, 'nonstandard_axioms': nonstd,
           'source_only': source_only, 'compile_errors': all_errors, 'statements': out}
    (HERE / 'lean_statements.json').write_text(json.dumps(rec, indent=1, ensure_ascii=False))
    md = ['# Lean statements cited by Paper 1 and its full claims register', '',
          f'Generated by `lean_statements.py`. {len(names)} cited names; missing: {missing or "none"}; '
          f'not elaborated: {bad or "none"}; non-standard axioms: {nonstd or "none"}.', '']
    if source_only:
        md += [f'{len(source_only)} declarations are printed as written in their source files, with the axioms of their '
               'build receipts; they have not been elaborated again by this script: ' + ', '.join(source_only) + '.', '']
    for n in names:
        if n in out:
            v = out[n]
            md += [f'## `{v["name"]}`', '', f'{v["kind"]}: `{v["source"]}`; axioms: {", ".join(v["axioms"] or []) or "none"}',
                   '', '```lean', v['type'] or '(not elaborated)', '```', '']
    (HERE / 'lean_statements_all.md').write_text('\n'.join(md))
    print(f'{len(names)} cited; {len(out)} found; missing {missing}; not elaborated {bad}; nonstandard {nonstd}; '
          f'from source only {len(source_only)}')
    if all_errors:
        print('compile errors:', json.dumps(all_errors, indent=1)[:3000])
    return int(bool(missing or bad or nonstd or all_errors))


if __name__ == '__main__':
    sys.exit(main())
