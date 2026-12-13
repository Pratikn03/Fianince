# Reproducing the 14 December 2026 submission revision

Run commands from the repository root in a disposable checkout. The historical build scripts regenerate tracked TeX files. Do not run any prospective-outcome command.

## 1. Build every manuscript variant

With Python, `pypdf`, Poppler, and either TeX Live (`pdflatex`) or Tectonic available:

```bash
python ceiling_suite/papers/paper1_jedc_short/build_submission_revision.py
```

This entry point runs the established build, then applies `submission_revision_1214.py` after `true1213.py` to named and anonymous main texts, supplements, and technical appendices. It also builds the Lean-statement companion, SSRN working paper, and anonymous submission PDF. Exact-match replacements fail loudly if upstream source text has changed.

Expected PDF destinations include `pdf_delivered/` at repository root. Build timestamps can change PDF bytes; compare extracted text and page images rather than requiring byte-identical files.

## 2. Regenerate and check the statement ledger

The build must run first because `ledger.py` reads theorem numbers from generated `.aux` files:

```bash
python validation/paper1/lean_full/ledger.py
python validation/paper1/lean_full/ledger.py --check
python validation/paper1/lean_full/release.py check
python validation/paper1/lean_full/test_release.py
```

Expected current ledger: 91 rows—88 `PROVED`, one `MODEL`, one `OPEN`, and one `PARTIAL`. The open conjecture and partial external-theorem dependency are preserved results, not failures of the checker. The 42 damaged-artifact tests must all pass.

If a numbered theorem statement changes, inspect the changed statement hash and clause mapping before regenerating obligations or receipts. Never silence a mismatch by accepting a new hash without reading it.

## 3. Visual PDF inspection

Render every page of every delivered PDF and inspect contact sheets, low-content pages, clipping, overlaps, missing glyphs, and blank or orphan pages. A successful TeX exit code and page count are not visual verification. Recheck after every layout-changing edit.

## 4. Formal Lean build (separate gate)

No fresh Lean build is implied by the document checks above. To make that claim, install and run the exact pinned toolchain in `research_extension/current_manuscript_lean_20261008/`, retain its complete logs, and run the repository's formalization and axiom checks. If the toolchain cannot run, report `NOT_RUN`, not `VERIFIED_PASS`.

## 5. Historical empirical and numerical suites

Use `final_scientific_closure/REPRODUCTION.md` for the archived commands. Its historical expected failures and skips must remain visible. Number checks compare printed values with saved results; they do not re-estimate those results from raw data.

Do not open H1/P1H outcome files. Taiwan raw files require `P1T_RAW_DIR`; their absence is a data-access limitation, not an empty result. Public candles and address logs do not supply beneficial-owner, leverage, liquidation-ownership, or welfare variables.

## Current local check record

On 14 December 2026 the three named documents compiled with Tectonic; the ledger check, release consistency check, and all 42 damaged-artifact tests passed after the statement-preserving revision. Full named/anonymous build and visual-inspection results belong in the final build receipt only after they actually complete.
