"""Release checks for the Lean Revisions 86 to 96 and for every declaration the ledger cites.

  python release.py write            write revisions86_96.order, revisions86_96.imports, PublicationRevision96.lean and the closure audit
  python release.py freeze RECEIPT   store the statements printed by PublicationRevision96.lean in statements.json
  python release.py check            fail if the order file or the consumer file differs from the sources
  python release.py check DIRECTORY  also check the receipts of a full build: one receipt per axiom file, every theorem of
                                     Revisions 86 to 96 in its receipt, only the three standard axioms, and the printed
                                     statements equal to statements.json

PublicationRevision96.lean is generated. It imports the modules that hold the cited declarations, and nothing else of the paper, and
prints for each of them its axioms and its full statement, and then every definition and structure of the project that those
statements use, directly or through other definitions. It fails if a declaration is missing, is not a theorem or
rests on another axiom. statements.json is the reviewed text of these statements and definitions: a changed hypothesis, a weaker
conclusion or an altered definition shows up as a difference there even when the proof still compiles.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REV = ROOT / 'research_extension/paper1_publication_revision'
CORE = ROOT / 'research_extension/current_manuscript_lean_20261008'
ORDER = REV / 'revisions86_96.order'
BUILD = REV / 'revisions86_96.imports'
CONSUMER = REV / 'PublicationRevision96.lean'
AUDIT = REV / 'PublicationRevisionNewClosureAudit.lean'
STATEMENTS = HERE / 'statements.json'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = r'\b(sorry|admit|native_decide|implemented_by|unsafe|extern|ofReduceBool)\b|^\s*axiom\s|debug\.skipKernelTC'


CONSUMER_CODE = r'''#eval show CommandElabM Unit from do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => let m := env.header.moduleNames[i.toNat]!.toString
                m.startsWith "PublicationRevision" || m.startsWith "CurrentProofs" || m.startsWith "Paper1"
    | none => false
  let mut todo : Array Name := #[]
  for c in citedInLedger do
    let some info := env.find? c | throwError "missing: {c}"
    let .thmInfo _ := info | throwError "not a theorem: {c}"
    let axs ← liftCoreM (Lean.collectAxioms c)
    for a in axs do
      if !([`propext, `Classical.choice, `Quot.sound].contains a) then throwError "{c} rests on {a}"
    let t ← liftTermElabM (ppExpr info.type)
    IO.println s!"@@ {c} | {axs.toList} |\\n{t.pretty 120}"
    todo := todo ++ info.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut defs : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c || !ours c then continue
    seen := seen.insert c
    match env.find? c with
    | some (.defnInfo d) => defs := defs.push c; todo := todo ++ d.type.getUsedConstants ++ d.value.getUsedConstants
    | some (.inductInfo d) =>
      defs := defs.push c
      todo := todo ++ d.type.getUsedConstants
      for k in d.ctors do
        if let some (.ctorInfo i) := env.find? k then todo := todo ++ i.type.getUsedConstants
    | some (.ctorInfo d) => todo := todo.push d.induct
    | _ => pure ()
  for c in defs.qsort (fun a b => a.toString < b.toString) do
    let text ← liftTermElabM <| match env.find? c with
      | some (.defnInfo d) => return s!"{(← ppExpr d.type).pretty 120} := {(← ppExpr d.value).pretty 120}"
      | some (.inductInfo d) => do
        let mut out := (← ppExpr d.type).pretty 120
        for k in d.ctors do
          if let some i := env.find? k then out := out ++ s!" ; {k} : {(← ppExpr i.type).pretty 120}"
        return out
      | _ => return ""
    IO.println s!"@@ {c} | definition |\\n{text}"
'''.replace('\\\\n', '\\n')


def code(text):
    return re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)


def number(module):
    m = re.fullmatch(r'PublicationRevision(\d+)\w*', module)
    return int(m.group(1)) if m else 0


def modules(rev=REV):
    return {p.stem: p for p in rev.glob('PublicationRevision*.lean')
            if 86 <= number(p.stem) <= 96 and not p.stem.endswith('Axioms') and p.stem != CONSUMER.stem}


def imports(path):
    return re.findall(r'^import (\S+)', path.read_text(), re.M)


def order(mods):
    """Dependency order, ties by name."""
    out, left = [], dict(mods)
    while left:
        ready = sorted(m for m, p in left.items() if not any(i in left for i in imports(p)))
        if not ready:
            raise SystemExit(f'import cycle among {sorted(left)}')
        out.append(ready[0])
        del left[ready[0]]
    return out


def library(rev=REV):
    """Modules of Mathlib and of the core project that the new files import; CI builds them first."""
    files = [p for p in rev.glob('PublicationRevision*.lean') if 86 <= number(p.stem) <= 96]
    return sorted({i for p in files for i in imports(p) if not i.startswith('PublicationRevision')})


def cited(here=HERE):
    """Lean names of the ledger, of the printed numbers and of the decision checker, each with the claims that cite it."""
    names = {}
    for f in [*sorted((here / 'obligations').glob('*.json')), *(here / n for n in ('numerical.json', 'checker.json') if (here / n).exists())]:
        for r in json.loads(f.read_text()):
            for n in r['lean']:
                names.setdefault(n, []).append(r['id'])
    return dict(sorted(names.items()))


def declared(text):
    """Fully qualified names of the theorems and lemmas of a file, from its namespace, section and end lines."""
    out, stack = [], []
    for line in code(text).splitlines():
        if m := re.match(r'\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)', line):
            stack.append((m.group(1), m.group(2)))
        elif re.match(r'\s*end\b', line) and stack:
            stack.pop()
        elif m := re.match(r'\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)', line):
            if 'private' not in line.split('theorem')[0].split('lemma')[0]:
                out.append('.'.join([n for k, n in stack if k == 'namespace' and n] + [m.group(1)]))
    return out


def sources():
    files = {p.stem: p for p in REV.glob('*.lean') if not re.search(r'Axioms$|Audit$', p.stem) and p != CONSUMER}
    files |= {'CurrentProofs.' + p.stem: p for p in (CORE / 'CurrentProofs').glob('*.lean')}
    return files


def consumer_text(names):
    where = {}
    for module, path in sources().items():
        for n in declared(path.read_text()):
            where.setdefault(n, module)
    missing = [n for n in names if n not in where]
    if missing:
        raise SystemExit(f'cited in the ledger but not found in the sources: {missing}')
    lines = ['-- Generated by validation/paper1/lean_full/release.py; do not edit.', '-- Prints the statement and the axioms of every '
             'declaration that the ledger cites, and fails if one is missing.']
    lines += [f'import {m}' for m in sorted({where[n] for n in names})]
    lines += ['', 'open Lean Meta Elab Command', '', 'def citedInLedger : List Name := [']
    lines += [',\n'.join(f'  `{n}' for n in names) + ']', '', 'set_option maxHeartbeats 0 in', 'set_option pp.fullNames true in',
              'set_option pp.deepTerms true in', 'set_option pp.maxSteps 1000000 in', 'set_option pp.funBinderTypes true in',
              'set_option pp.piBinderTypes true in', 'set_option pp.coercions.types true in',
              CONSUMER_CODE]
    return '\n'.join(lines)


AUDIT_CODE = r'''open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut count : NameMap Nat := {}
  let mut bad : Array String := #[]
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    if audited.contains m then
      if let .axiomInfo _ := info then bad := bad.push s!"axiom {c}"
      if let .thmInfo _ := info then
        if !c.isInternal then
          count := count.insert m (count.getD m 0 + 1)
          for a in ← liftCoreM (Lean.collectAxioms c) do
            if !([`propext, `Classical.choice, `Quot.sound].contains a) then bad := bad.push s!"{c}: {a}"
  for m in audited do
    if count.getD m 0 = 0 then bad := bad.push s!"{m}: no theorem"
  if !bad.isEmpty then throwError s!"closure audit of Revisions 86 to 96 failed: {bad}"
  let total := audited.foldl (fun n m => n + count.getD m 0) 0
  logInfo s!"modules audited: {audited.length}; theorems audited: {total}; nonstandard axioms: {bad}"
'''


def audit_text(mods):
    """The closure audit of Revisions 86 to 96. The one of Revisions 35 to 85 is a separate file that the paper cites."""
    names = order(mods)
    lines = ['-- Generated by validation/paper1/lean_full/release.py; do not edit.', '-- Every theorem of Revisions 86 to 96 depends only on '
             'propext, Classical.choice and Quot.sound.'] + [f'import {m}' for m in names]
    return '\n'.join([*lines, '', 'def audited : List Lean.Name := [', ',\n'.join(f'  `{m}' for m in names) + ']', '', AUDIT_CODE])


def printed(receipt):
    out = {}
    for block in re.split(r'^@@ ', receipt, flags=re.M)[1:]:
        head, _, body = block.partition('|\n')
        name, axioms = head.split(' | ')
        out[name.strip()] = {'axioms': None if axioms.strip() == 'definition' else sorted(re.findall(r'[\w.]+', axioms)), 'statement': re.sub(r'\s+', ' ', body).strip()}
    return out


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def axiom_files(m):
    """The files that may hold the #print axioms lines of a module, the most specific first."""
    names = [m, re.sub(r'(?<=[a-z])[0-9]+$', '', m), f'PublicationRevision{number(m)}']
    return [REV / f'{n}Axioms.lean' for n in dict.fromkeys(names)]


def complete_axiom_files(mods):
    """Add the missing #print axioms lines, so that every theorem of every new module has one."""
    for m, p in mods.items():
        files = [a for a in axiom_files(m) if a.exists()]
        listed = set().union(*(re.findall(r'#print axioms (\S+)', a.read_text()) for a in files))
        lost = [n for n in declared(p.read_text()) if n not in listed]
        if lost and not files:
            raise SystemExit(f'{m}: no axiom file')
        if lost:
            t = files[0].read_text()
            if f'import {m}\n' not in t:
                t = f'import {m}\n' + t
            files[0].write_text(t.rstrip('\n') + '\n' + ''.join(f'#print axioms {n}\n' for n in lost))


def check_files():
    bad = []
    mods = modules()
    if not ORDER.exists() or ORDER.read_text().split() != [m.removeprefix('PublicationRevision') for m in order(mods)]:
        bad.append('revisions86_96.order differs from the imports')
    if not BUILD.exists() or BUILD.read_text().split() != library(REV):
        bad.append('revisions86_96.imports differs from the imports')
    if not CONSUMER.exists() or CONSUMER.read_text() != consumer_text(cited()):
        bad.append('PublicationRevision96.lean differs from the ledger')
    if not AUDIT.exists() or AUDIT.read_text() != audit_text(mods):
        bad.append('PublicationRevisionNewClosureAudit.lean differs from the modules')
    for m, p in mods.items():
        listed = set().union(*(re.findall(r'#print axioms (\S+)', a.read_text()) for a in axiom_files(m) if a.exists()))
        if lost := set(declared(p.read_text())) - listed:
            bad.append(f'{m}: no axiom line for {sorted(lost)[:5]}')
        if re.search(FORBIDDEN, code(p.read_text()), re.M):
            bad.append(f'{m}: forbidden token')
    if not STATEMENTS.exists():
        return bad + ['statements.json is missing']
    if {n for n, v in json.loads(STATEMENTS.read_text()).items() if v['axioms'] is not None} != set(cited()):
        bad.append('statements.json does not cover the cited declarations')
    return bad


def check_receipts(directory, rev=REV):
    bad = []
    want = {re.sub('Axioms$', '', p.stem).removeprefix('PublicationRevision'): p for p in rev.glob('PublicationRevision*Axioms.lean')}
    want = {k: p for k, p in want.items() if number('PublicationRevision' + k) >= 27}
    have = {p.name.removeprefix('revision').removesuffix('-axioms.txt'): p for p in directory.glob('revision*-axioms.txt')}
    if set(want) != set(have):
        bad.append(f'receipts and axiom files differ: {sorted(set(want) ^ set(have))}')
    for k in sorted(set(want) & set(have)):
        text = have[k].read_text()
        listed = set(re.findall(r'#print axioms (\S+)', want[k].read_text()))
        got = set(re.findall(r"^'(\S+)' (?:depends on axioms|does not depend on any axioms)", text, re.M))
        used = {a.strip() for g in re.findall(r'axioms:\s*\[([^\]]*)\]', text) for a in g.split(',') if a.strip()}
        # an axiom file that opens its namespace lists short names; the receipt always has the full ones
        open_names = {n for n in listed if n not in got and sum(g.endswith('.' + n) for g in got) == 1}
        full = (listed - open_names) | {g for g in got for n in open_names if g.endswith('.' + n)}
        if not got or got != full or len(got) != len(listed):
            bad.append(f'receipt {k}: {len(got)} results for {len(listed)} lines; differ in {sorted(got ^ full)[:5]}')
        if not used <= STANDARD or 'sorryAx' in text:
            bad.append(f'receipt {k}: axioms {sorted(used - STANDARD)}')
    a = directory / 'new-closure-audit.txt'
    if not a.exists() or f'modules audited: {len(modules(rev))};' not in a.read_text() or 'nonstandard axioms: #[]' not in a.read_text():
        bad.append('the closure audit of Revisions 86 to 96 is missing or incomplete')
    f = directory / 'claims-statements.txt'
    if not f.exists():
        return bad + ['claims-statements.txt is missing']
    return bad + compare(printed(f.read_text()), json.loads(STATEMENTS.read_text()))


def compare(got, want):
    bad = [f'statement of {n} missing' for n in sorted(set(want) - set(got))] + [f'{n} not reviewed' for n in sorted(set(got) - set(want))]
    for n in sorted(set(got) & set(want)):
        if sha(got[n]['statement']) != want[n]['sha256']:
            bad.append(f'statement of {n} changed')
        if not set(got[n]['axioms'] or ()) <= STANDARD:
            bad.append(f"{n} rests on {got[n]['axioms']}")
    return bad


def main(argv):
    if argv[:1] == ['write']:
        complete_axiom_files(modules())
        ORDER.write_text('\n'.join(m.removeprefix('PublicationRevision') for m in order(modules())) + '\n')
        CONSUMER.write_text(consumer_text(cited()))
        BUILD.write_text('\n'.join(library()) + '\n')
        AUDIT.write_text(audit_text(modules()))
        print(f'{len(modules())} modules, {len(cited())} cited declarations')
        return 0
    if argv[:1] == ['freeze']:
        got = printed(Path(argv[1]).read_text())
        if {n for n, v in got.items() if v['axioms'] is not None} != set(cited()):
            raise SystemExit(f"receipt and ledger differ: {sorted({n for n, v in got.items() if v['axioms'] is not None} ^ set(cited()))[:5]}")
        STATEMENTS.write_text(json.dumps({n: {'sha256': sha(v['statement']), **v} for n, v in got.items()}, indent=1, ensure_ascii=False) + '\n')
        print(f'{len(got)} statements stored')
        return 0
    bad = check_files() + (check_receipts(Path(argv[1])) if len(argv) > 1 else [])
    print('problems:', bad or 'none')
    return 1 if bad else 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
