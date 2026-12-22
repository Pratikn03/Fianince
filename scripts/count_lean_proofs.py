#!/usr/bin/env python3
"""Count modules and declarations in lean_proofs/ and write lean_proofs/lean_counts.json (comments are stripped).
Run with --check to compare with the committed file instead of writing."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1] / "lean_proofs"
ATTR = r"^\s*(?:@\[[^\]]*\]\s*)?"
def strip(s): return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S))
per = {}
for p in sorted(q for q in ROOT.rglob("*.lean") if ".lake" not in q.parts):
    s = strip(p.read_text(encoding="utf-8"))
    per[str(p.relative_to(ROOT))] = {
        "public_theorems": len(re.findall(ATTR + r"(?:theorem|lemma)\s", s, re.M)),
        "private_theorems": len(re.findall(ATTR + r"private\s+(?:theorem|lemma)\s", s, re.M)),
        "defs": len(re.findall(ATTR + r"(?:def|abbrev)\s", s, re.M))}
out = {"modules": len(per), **{k: sum(v[k] for v in per.values()) for k in ("public_theorems", "private_theorems", "defs")}, "per_file": per}
path = ROOT / "lean_counts.json"
if "--check" in sys.argv:
    assert json.loads(path.read_text()) == out, "lean_counts.json is stale; run scripts/count_lean_proofs.py"
else:
    path.write_text(json.dumps(out, indent=2) + "\n")
print({k: v for k, v in out.items() if k != "per_file"})
