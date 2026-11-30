# Paper 1 Lean closure plan (30 November 2026)

**Goal.** Machine-check every open item in the 30 November list, end to end, before the PDF is rebuilt. A result is
called machine-checked only when a Lean theorem states the paper's claim and passes the audits.

## Audit rule

A file passes only if all of the following hold.
1. It compiles with `-DwarningAsError=true` through `/home/claude/leanbuild/check.sh`.
2. It contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.
3. Its `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for every theorem.
4. A correspondence note sets the paper statement beside the Lean statement.
5. An independent second agent rechecks items 1–4 and the correspondence.
6. CI compiles the file.

## Shared infrastructure

- **Olean chain.** Revisions 14 and 20–34 are built into `/home/claude/leanbuild/olean`, mirroring CI.
- **Compilation.** All Lean compilation goes through one lock, `/home/claude/leanbuild/lean.lock`. The machine has 2 CPUs and 7 GB of RAM.
- **Revision 35, the interface.** It defines `slitSet`, the elliptic-formula exponent `hSlit` and the structure `SlitAnnulusCert b`. The structure holds:
  - a holomorphic map Ψ from a round annulus onto the slit disk, analytic across both circles;
  - the facts that Ψ is injective and has nonzero derivative;
  - the collar and slit-distance bounds;
  - preimages ζ₀(z) of the real points, with |ζ₀(z)| = R^(1−hSlit(z)).

## Workstreams

The open items below are numbered as in the 30 November list (items 1–22).

| Workstream | Items | File(s) | Depends on |
| --- | --- | --- | --- |
| W1. Certificate construction | 2 (map, identification with h), 4 (formula and monotonicity of h) | `PublicationRevision36*.lean` | Revision 35 |
| W2. Lemma B and the 7.4(iii) estimator | 3 | `PublicationRevision37*.lean` | Revisions 35 and 34 |
| W3. The 7.4(ii) lower bound | 2 (slit approximation lower bound, duality, branch and KL margins, separation) | `PublicationRevision38*.lean` | Revisions 35 and 34; W2's Lemma B |
| W4. Toeplitz and Whittle KL limit, and 5.4 | 14 | `PublicationRevision39*.lean` | Revision 27 and earlier |
| W5. Stationary Gaussian record, 6.2 and 7.3(iv) | 12, 6 | `PublicationRevision40*.lean` | Revisions 23 and 33–34 |
| W6. Pilot and targeted comparator | 8, 10 | `PublicationRevision41*.lean` | Earlier revisions |
| W7. Monitoring and crowding asymptotics | 16 | `PublicationRevision42*.lean` | Earlier revisions |
| W8. Scope items | 1, 17, 19 | none (paper wording) | none |
| W9. Infrastructure | 20, 21, 22 | CI, companion, register | W1–W7 |

**Item 1.** The paper's Theorem 7.4 concerns finite populations with constants free of the number of groups, so a general-measure version is not claimed. Floating-point arithmetic is covered by regression tests plus differential tests against a Lean-mirroring evaluator.

**Items 17 and 19.** They are not claimed in the paper, and the paper's wording is checked to keep it so.

## Final verification

The PDF is rebuilt only after this whole sequence passes.
1. Every new file passes the audit rule.
2. A fresh agent independently rechecks each correspondence note against the manuscript.
3. Grep checks confirm the absence of the forbidden tokens, and the axiom receipts are parsed.
4. The full olean chain is rebuilt from scratch.
5. The manuscript's machine-checked wording is updated only for items that pass.
6. The claims register, the Lean companion and the audit runner are updated.
7. The PDFs are rebuilt and the audit is run.

Any item that does not pass is reported as open, not claimed.
