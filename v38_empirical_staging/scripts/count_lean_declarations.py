#!/usr/bin/env python3
"""Compute Lean module and declaration counts from the sources (single source of truth for the text).
Writes lean_verification/lean_counts.json.
  bundle:    this replication bundle (lean_verification/Proofs and CurrentProofs), public theorem/lemma
             declarations (private helpers excluded), counted from source;
  core:      the repository's core manuscript project, read from its named_declarations.json and
             formal_verification_receipt.json (if the repository is present next to this bundle);
  revision:  the repository's publication-revision Lean files, counted from source."""
import json, re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
PAT = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s", re.M)
PRIV = re.compile(r"^\s*private\s+(theorem|lemma)\s", re.M)
def count_dir(paths):
    files = [p for d in paths for p in sorted(d.glob("*.lean"))]
    pub = sum(len(PAT.findall(p.read_text())) for p in files)
    priv = sum(len(PRIV.findall(p.read_text())) for p in files)
    return files, pub, priv
out = {}
bf, bp, bv = count_dir([ROOT / "lean_verification" / "Proofs", ROOT / "lean_verification" / "Proofs" / "Formal", ROOT / "lean_verification" / "CurrentProofs"])
out["bundle"] = {"modules": len(bf), "public_theorems": bp, "private_helpers": bv,
                 "modules_list": [str(p.relative_to(ROOT / "lean_verification")) for p in bf]}
core = REPO / "research_extension" / "current_manuscript_lean_20261008"
if (core / "named_declarations.json").exists():
    nd = json.loads((core / "named_declarations.json").read_text())
    srcs = {e["source"] for e in nd}
    out["core"] = {"named_declarations": len(nd), "modules": len(srcs), "source": "research_extension/current_manuscript_lean_20261008/named_declarations.json"}
rev = REPO / "research_extension" / "paper1_publication_revision"
if rev.exists():
    rf = [p for p in rev.rglob("*.lean") if ".lake" not in p.parts]
    out["revision"] = {"lean_files": len(rf), "theorem_lemma_declarations_in_source": sum(len(PAT.findall(p.read_text())) for p in rf),
                       "source": "research_extension/paper1_publication_revision"}
(ROOT / "lean_verification" / "lean_counts.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "modules_list"} for k, v in out.items()}, indent=1))
