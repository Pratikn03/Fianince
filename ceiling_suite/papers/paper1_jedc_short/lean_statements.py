"""Collect exact Lean statements cited in the Paper 1 manuscript and its full claims register.

Run from the repository root after a build:  python3 ceiling_suite/papers/paper1_jedc_short/lean_statements.py

* Declarations of the Lean project (research_extension/current_manuscript_lean_20261008): the elaborated statement
  and axioms are read from its receipt, checked_theorem_types.json, written by verify_formalization.py.
* Declarations in the standalone files research_extension/paper1_publication_revision/PublicationRevision*.lean
  (compiled by CI against the same pinned Mathlib): each file is compiled once more with `#check @Name` and
  `#print axioms Name` appended for its cited declarations, and the printed statement and axioms are recorded.

Writes lean_statements.json (every cited name) and lean_statements_all.md (the same, readable). A cited name with no
declaration anywhere is recorded as missing; the build fails if any is missing.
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


def cited_names():
    names = set()
    technical = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    start = technical.index(r'\label{tab:claims_full}')
    end = technical.index(r'\end{longtable}', start)
    documents = [(HERE / name).read_text() for name in DOCS]
    for t in [*documents, technical[start:end]]:
        for raw in re.findall(r'\\(?:texttt|nolinkurl)\{([^}]*)\}', t.replace('\\allowbreak{}', '')):
            n = raw.replace('\\_', '_')
            if re.fullmatch(r"[A-Za-z][\w']*", n) and '_' in n:
                names.add(n)
    return sorted(names)


def pub_declarations():
    out = {}
    for f in sorted(PUB.glob('PublicationRevision*.lean')):
        text = f.read_text()
        ns = re.findall(r'^namespace\s+(\S+)', text, re.M)
        for m in re.finditer(r'^(?:theorem|lemma)\s+([A-Za-z_][\w\']*)', text, re.M):
            out.setdefault(m.group(1), []).append((f, ns[0] if ns else ''))
    return out


def elaborate(f, ns, names):
    src = f.read_text() + '\n\nset_option pp.proofs false\n' + ''.join(
        f'#check @{ns + "." if ns else ""}{n}\n#print axioms {ns + "." if ns else ""}{n}\n' for n in names)
    env = dict(os.environ, PATH=str(Path.home() / '.elan/bin') + ':' + os.environ['PATH'])
    dependencies = re.findall(r'^import (PublicationRevision\d*)$', src, re.M)
    with tempfile.TemporaryDirectory(prefix='paper1-lean-') as tmp:
        path = Path(tmp) / 'Check.lean'
        path.write_text(src)
        r = subprocess.run(
            ['lake', 'env', 'bash', '-e', '-c', r'''proof_dir=$1
shift
source_file=$1
shift
pub=$1
shift
export LEAN_PATH="$proof_dir:$LEAN_PATH"
for dep in "$@"; do
    lean --root="$pub" -o "$proof_dir/$dep.olean" "$pub/$dep.lean"
done
lean "$source_file"''', 'lean-statements', tmp, str(path), str(PUB), *dependencies],
            cwd=LEAN, capture_output=True, text=True, timeout=1800, env=env)
    out = r.stdout
    res = {}
    for n in names:
        full = (ns + '.' if ns else '') + n
        m = re.search(r'^@?' + re.escape(full) + r'(?:\.\{[^}]*\})? : (.*?)\n(?=\S)', out, re.M | re.S)
        a = re.search(r"^'" + re.escape(full) + r"' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", out, re.M)
        res[n] = {'name': full, 'type': m.group(1).rstrip() if m else None,
                  'axioms': ([x.strip() for x in a.group(1).split(',')] if a and a.group(1) else []) if a else None,
                  'source': str(f.relative_to(ROOT)), 'kind': 'standalone file compiled by CI'}
    errors = [l for l in out.splitlines() if ': error' in l]
    if r.returncode and not errors:
        errors = [r.stderr.strip() or f'Lean exited with status {r.returncode}']
    return res, errors


def main():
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
        cached = {n: old[n] for n in ns_names if n in old and old[n].get('source_sha256') == sha and old[n].get('type')}
        rest = [n for n in ns_names if n not in cached]
        out.update(cached)
        if not rest:
            continue
        print('elaborating', f.name, len(rest), flush=True)
        res, errs = elaborate(f, ns, rest)
        for v in res.values():
            v['source_sha256'] = sha
        out.update(res)
        if errs:
            all_errors[f.name] = errs
    bad = [n for n, v in out.items() if v['type'] is None or v['axioms'] is None]
    nonstd = {n: v['axioms'] for n, v in out.items()
              if v['axioms'] and not set(v['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}}
    rec = {'cited': len(names), 'missing': missing, 'not_elaborated': bad, 'nonstandard_axioms': nonstd,
           'compile_errors': all_errors, 'statements': out}
    (HERE / 'lean_statements.json').write_text(json.dumps(rec, indent=1, ensure_ascii=False))
    md = ['# Lean statements cited by Paper 1 and its full claims register', '',
          f'Generated by `lean_statements.py`. {len(names)} cited names; missing: {missing or "none"}; '
          f'not elaborated: {bad or "none"}; non-standard axioms: {nonstd or "none"}.', '']
    for n in names:
        if n in out:
            v = out[n]
            md += [f'## `{v["name"]}`', '', f'{v["kind"]}: `{v["source"]}`; axioms: {", ".join(v["axioms"] or []) or "none"}',
                   '', '```lean', v['type'] or '(not elaborated)', '```', '']
    (HERE / 'lean_statements_all.md').write_text('\n'.join(md))
    print(f'{len(names)} cited; {len(out)} found; missing {missing}; not elaborated {bad}; nonstandard {nonstd}')
    if all_errors:
        print('compile errors:', json.dumps(all_errors, indent=1)[:3000])
    return int(bool(missing or bad or nonstd or all_errors))


if __name__ == '__main__':
    sys.exit(main())
