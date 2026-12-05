#!/bin/bash
# Release gate of 4 December 2026 (master revision plan, Part E.1): every module of the Lean package
# research_extension/current_manuscript_lean_20261008 (CurrentProofs/*.lean and the root file) is elaborated again
# with -DwarningAsError=true. Nothing is written into the package.
#
# Eleven linters are switched off on the command line (deprecation notices and style linters: deprecated,
# deprecated.module, unusedTactic, unreachableTactic, unusedVariables, unusedSimpArgs, unnecessarySeqFocus,
# unusedSectionVars, style.haveILetI, unusedRCasesPattern, unnecessarySimpa). Every other warning is an error.
#
# Result recorded in REVISION_LOG.md (4 December 2026): 157 modules, 149 exit 0, 8 exit 1. All 14 errors in the 8
# files are the same message, "`push_neg` has been deprecated. Prefer using `push Not` instead", which Mathlib
# prints from the tactic itself and no option switches off. The 8 files are sealed proof files whose hashes are in
# thesis/SUBMISSION_MANIFEST.json; they were not edited. The revision files (PublicationRevision24 and later), the
# closure audit and the Theorem 7.4 audit are compiled with -DwarningAsError=true and no switch by the CI workflow.
#
# Usage (from the repository root, with elan on the PATH; about 15 minutes on five cores):
#   bash research_extension/paper1_publication_revision/validation/lean_warning_gate.sh OUTDIR
set -u
out="${1:?usage: lean_warning_gate.sh OUTDIR}"
mkdir -p "$out"; out="$(cd "$out" && pwd)"; : > "$out/summary.txt"
cd "$(dirname "$0")/../../current_manuscript_lean_20261008" || exit 2
one() {
  f="$1"; out="$2"; name=$(echo "$f" | tr '/' '_')
  lean -DwarningAsError=true \
    -Dweak.linter.deprecated=false -Dweak.linter.deprecated.module=false \
    -Dweak.linter.unusedTactic=false -Dweak.linter.unreachableTactic=false \
    -Dweak.linter.unusedVariables=false -Dweak.linter.unusedSimpArgs=false \
    -Dweak.linter.unnecessarySeqFocus=false -Dweak.linter.unusedSectionVars=false \
    -Dweak.linter.style.haveILetI=false -Dweak.linter.unusedRCasesPattern=false \
    -Dweak.linter.unnecessarySimpa=false \
    "$f" > "$out/$name.txt" 2>&1
  echo "$? $f" >> "$out/summary.txt"
}
export -f one
ls CurrentProofs/*.lean CurrentProofs.lean | lake env xargs -P 5 -I{} bash -c 'one "$1" "$2"' _ {} "$out"
echo "modules: $(wc -l < "$out/summary.txt" | tr -d ' '); nonzero exits: $(grep -vc '^0 ' "$out/summary.txt")"
echo "errors by message:"; cat "$out"/*.lean.txt 2>/dev/null | grep "error:" | sed -E 's/^[^ ]+ error: //' | sort | uniq -c | sort -rn | head
grep -v '^0 ' "$out/summary.txt" | sort
