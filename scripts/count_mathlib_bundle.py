#!/usr/bin/env python3
"""Count modules and declarations in the Mathlib bundle v38_empirical_staging/lean_verification and write its
lean_counts.json. Audit and root files (AxiomAudit, V77_Audit, Proofs.lean, CurrentProofs.lean) are files, not
modules. Run with --check to fail if the stored file is stale."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1] / "v38_empirical_staging" / "lean_verification"
PUB = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+|noncomputable\s+)*(theorem|lemma)\s", re.M)
PRIV = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?private\s+(theorem|lemma)\s", re.M)
DEF = re.compile(r"^\s*def\s", re.M)   # plain definitions, as in the earlier stored counts
NOT_MODULES = {"AxiomAudit.lean", "CurrentProofs.lean", "Proofs.lean", "Proofs/Formal/V77_Audit.lean"}
GROUPS = {"Proofs_root": "Proofs", "Proofs_Formal": "Proofs/Formal", "CurrentProofs": "CurrentProofs"}
def strip(t):
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--.*", "", t)
files = sorted(p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts)
per = {}
for p in files:
    t = strip(p.read_text())
    per[p.relative_to(ROOT).as_posix()] = {"public_theorems": len(PUB.findall(t)), "private_theorems": len(PRIV.findall(t)), "defs": len(DEF.findall(t))}
mods = [k for k in per if k not in NOT_MODULES]
groups = {}
for g, d in GROUPS.items():
    ks = [k for k in mods if str(Path(k).parent) == d]
    groups[g] = {"modules": len(ks), "public_theorems": sum(per[k]["public_theorems"] for k in ks), "private_theorems": sum(per[k]["private_theorems"] for k in ks)}
out = {"total_lean_files": len(per), "modules": len(mods), "public_theorems": sum(per[k]["public_theorems"] for k in mods),
       "private_theorems": sum(per[k]["private_theorems"] for k in mods), "defs": sum(per[k]["defs"] for k in mods),
       "groups": groups, "per_file": per}
path = ROOT / "lean_counts.json"
if "--check" in sys.argv:
    assert json.loads(path.read_text()) == out, "lean_counts.json is stale; run scripts/count_mathlib_bundle.py"
else:
    path.write_text(json.dumps(out, indent=2) + "\n")
print({k: v for k, v in out.items() if k != "per_file"})
