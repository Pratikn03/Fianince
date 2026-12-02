"""Pass of 2 December 2026 (third): a shorter Online Supplement (applied in build_short.py after closure_1202b.registers).

Nothing is deleted. Material that no main-text argument needs, and the declaration-by-declaration Lean table, move to
the Technical Appendix (part of the replication archive), which already holds the other extensions and the full claims
register; every cross-reference is rewritten to the document that now holds its target.

Moved to the Technical Appendix:
- Table tab:newlean (machine-checked steps of further results, eight pages of Lean declaration names);
- Section app:incoming (detection and forecast comparisons: Theorems n:dual, n:irr, n:uniformlog and their proofs); the
  proof of Theorem n:shape, which sat in that section, stays in the supplement, after the proof of Theorem n:univ;
- Section app:microfoundations (rounding to the tick grid, Theorem thm:mpv);
- Subsection sec:latency_batch (continuous double auctions and frequent batch auctions, a conjecture).
Kept in the supplement on purpose: the real-noise test (a registered test), the instrument incidence sections (the
main text uses Proposition thm:instruments), the smooth-family theorems (in the main text's list of contributions),
the Taiwan protocol and every proof of a main-text result.

Claims register (Table tab:claims): the results Lean checks in full, with no added hypothesis and no step left on
paper, are listed in one first row; the other rows are unchanged. Table tab:claims_full keeps every row.
"""
import re

import stage3_1129

REF_CMDS = stage3_1129.REF_CMDS
STATS = {}


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'cut_1202c: expected {count} occurrence(s), found {n}: {old[:110]!r}')
    return t.replace(old, new)


def _labels(text):
    return set(re.findall(r'\\label\{([^}]+)\}', text))


def _swap(text, labels, old_prefix, new_prefix):
    for lab in labels:
        for cmd in REF_CMDS:
            text = text.replace('\\' + cmd + '{' + old_prefix + lab + '}', '\\' + cmd + '{' + new_prefix + lab + '}')
    return text


def _cut(doc, start, end):
    """Remove doc[a:b], where a is the unique position of `start` and b the next position of `end` after it."""
    if doc.count(start) != 1:
        raise SystemExit(f'cut_1202c: block start not unique: {start[:80]!r}')
    a = doc.index(start)
    b = doc.index(end, a + len(start))
    return doc[:a] + doc[b:], doc[a:b]


# ------------------------------------------------------------------------------------------- blocks to move ---
NEWLEAN_HEAD = '{\\footnotesize\n\\begin{longtable}{>{\\raggedright\\arraybackslash}p{0.17\\textwidth}'
NEWLEAN_TAIL = '\\end{longtable}}\n'
NEWLEAN_SECTION = (r'\section{Machine-checked steps of further results}\label{app:newlean}' + '\n\n'
                   r'\noindent Table~\ref{tab:newlean} lists, for results of the Online Supplement and of this appendix '
                   r'that are not rows of Table~\ref{tab:claims_full}, and for earlier steps of results that are, what is '
                   r'machine-checked in Lean~4 and what is proved on paper only.' + '\n')
INCOMING_START = r'\section{Detection, local-cluster recovery, and uniform log-loss}\label{app:incoming}'
SHAPE_PROOF_START = r'\begin{proof}[Proof of Theorem~\ref{n:shape}]'
BARRIER_START = r'\section{The barrier in a real market: protocol and sensitivity}'
DECISION_START = r'\section{Intervention loss: proof and a two-class construction}'
TICK_START = r'\section{Rounding to the tick grid}\label{app:microfoundations}'
BATCH_START = r'\subsection{Continuous double auctions, latency preemption, and frequent batch auctions}\label{sec:latency_batch}'
PROOFS_START = r'\section{Proofs of the main results}\label{app:proofs}'
TECH_ANCHOR = r'\section{Claims register with Lean declaration names}\label{app:claims_full}'

S13_TITLE_OLD = r'\section{Smooth-family lower bounds and forecast comparisons}\label{app:univirr}'
S13_TITLE_NEW = r'\section{Smooth-family lower bounds}\label{app:univirr}'
FRONT_PROOFS_OLD = (r'''The proofs of the other main-text results, extended derivations, and the exact mapping between '''
                    r'''deterministic proof steps and Lean~4 formalizations appear in the Online Supplement '''
                    r'''(Sections~\ref{S-app:proofs} and~\ref{S-app:verification} and Table~\ref{T-tab:newlean}).''')
FRONT_PROOFS_NEW = (r'''The proofs of the other main-text results and extended derivations appear in the Online Supplement '''
                    r'''(Section~\ref{S-app:proofs}); Section~\ref{S-app:verification} and Table~\ref{T-tab:claims_full} '''
                    r'''map the results to their Lean~4 formalizations.''')


def _move_bib(doc, tech, moved):
    """Give the Technical Appendix the references its new sections cite, then drop uncited entries from both."""
    def bib_of(t):
        a = t.index(r'\begin{thebibliography}')
        b = t.index(r'\end{thebibliography}', a)
        return a, b, stage3_1129._bib_split(t[a:b])
    sa, sb, (s_head, s_items) = bib_of(doc)
    ta, tb, (t_head, t_items) = bib_of(tech)
    key = lambda item: re.match(r'\\bibitem\[[^\]]*\]\{([^}]+)\}', item.strip()).group(1)  # noqa: E731
    have = {key(i) for i in t_items}
    cited = {k.strip() for m in stage3_1129.CITE_CMD.finditer(moved) for k in m.group(1).split(',')}
    # entries cited by key or, as elsewhere in the supplement, by author and year in the text
    add = [i.rstrip() for i in s_items if key(i) not in have and stage3_1129._used(i, moved, cited)]
    missing = cited - have - {key(i) for i in s_items}
    if missing:
        raise SystemExit(f'cut_1202c: citations without a bibliography entry: {sorted(missing)}')
    merged = sorted([i.rstrip() for i in t_items] + add, key=lambda i: re.sub(r'[^a-z]', '', key(i).lower()))
    tech = tech[:ta] + t_head + '\n'.join(merged) + '\n' + tech[tb:]
    doc, n_s = stage3_1129._filter_bib(doc)
    tech, n_t = stage3_1129._filter_bib(tech)
    STATS.update(bib_added_to_tech=len(add), s_bib_dropped=n_s, t_bib_dropped=n_t)
    return doc, tech


def _compress_claims(doc):
    """Table tab:claims: one first row for the results checked in full; the other rows unchanged."""
    a = doc.index(r'\label{tab:claims}')
    head_end = doc.index(r'\endhead', a) + len(r'\endhead')
    b = doc.index(r'\bottomrule', head_end)
    rows = [r for r in doc[head_end:b].split('\n') if r.strip()]
    full, rest = [], []
    for r in rows:
        cells = re.split(r'(?<!\\)&', r.rstrip().removesuffix(r'\\'))
        if len(cells) != 4:
            raise SystemExit(f'cut_1202c: unexpected claims row: {r[:80]!r}')
        if cells[2].strip() == '---' and cells[3].strip() in ('---', 'none beyond the model'):
            full.append(cells[0].strip())
        else:
            rest.append(r)
    if len(full) < 6:
        raise SystemExit(f'cut_1202c: only {len(full)} fully checked rows found')
    first = (r'\multicolumn{4}{>{\raggedright\arraybackslash}p{0.9\textwidth}}{Checked in full, with no added hypothesis '
             r'and no step left on paper (what is proved for each is in Table~\ref{T-tab:claims_full}): '
             + '; '.join(full) + r'.}\\' + '\n' + r'\midrule')
    STATS['claims_rows_merged'] = len(full)
    return doc[:head_end] + '\n' + first + '\n' + '\n'.join(rest) + '\n' + doc[b:]


MAINMAP_ROW = r"""Theorem~\ref{T-thm:mpv} & Section~\ref{T-sec:mpv_supp} \\""" + '\n'
KINDS = r'(Sections?|Theorems?|Propositions?|Tables?|Corollary|Lemma)'


def _wording(doc, tech, main_tex):
    """Names of the document a reference points to, after this move and the split of 29 November."""
    # the supplement's map of its own results no longer lists a result that now sits in the Technical Appendix
    doc = _rep(doc, MAINMAP_ROW, '')
    # a T-number already names the Technical Appendix; "Supplement" in front of it is wrong
    doc, n1 = re.subn(r'Supplement ' + KINDS + r'(~\\ref\{T-)', r'\1\2', doc)
    main_tex, n2 = re.subn(r'Supplement ' + KINDS + r'(~\\ref\{T-)', r'\1\2', main_tex)
    # inside the Technical Appendix, its own results are not "Supplement" results
    tech, n3 = re.subn(r'Supplement ' + KINDS + r'(~\\ref\{(?![SM]-))', r'\1\2', tech)
    tech = _rep(tech, 'The numerical checks reported in this supplement are produced by',
                'The numerical checks reported in the Online Supplement and in this appendix are produced by')
    STATS['wording_fixes'] = n1 + n2 + n3
    return doc, tech, main_tex


def split(doc, tech, main_tex):
    old_t_labels = _labels(tech)
    # the proof of Theorem n:shape stays in the supplement, at the end of the section that states the theorem
    pa = doc.index(SHAPE_PROOF_START)
    pb = doc.index(r'\end{proof}', pa) + len(r'\end{proof}')
    if not doc.index(INCOMING_START) < pa < doc.index(BARRIER_START):
        raise SystemExit('cut_1202c: the proof of Theorem n:shape is not where it was')
    shape_proof = doc[pa:pb]
    doc = doc[:pa] + doc[pb:].lstrip('\n')
    da = doc.index(DECISION_START)
    doc = doc[:da] + shape_proof + '\n\n' + doc[da:]
    doc = _rep(doc, S13_TITLE_OLD, S13_TITLE_NEW)
    # blocks
    doc, incoming = _cut(doc, INCOMING_START, BARRIER_START)
    doc, tick = _cut(doc, TICK_START, r'\begin{thebibliography}')
    doc, batch = _cut(doc, BATCH_START, PROOFS_START)
    batch = batch.replace(r'\subsection{', r'\section{', 1)
    if doc.count(NEWLEAN_HEAD) != 1:
        raise SystemExit('cut_1202c: Table tab:newlean not found')
    na = doc.index(NEWLEAN_HEAD)
    nb = doc.index(NEWLEAN_TAIL, na) + len(NEWLEAN_TAIL)
    newlean = doc[na:nb]
    if r'\label{tab:newlean}' not in newlean:
        raise SystemExit('cut_1202c: the table found is not tab:newlean')
    doc = doc[:na] + doc[nb:]
    moved = batch + incoming + tick + NEWLEAN_SECTION + newlean + '\n'
    moved_labels = _labels(moved)
    s_labels = _labels(doc)
    if moved_labels & old_t_labels or moved_labels & s_labels:
        raise SystemExit(f'cut_1202c: label clash: {sorted((moved_labels & old_t_labels) | (moved_labels & s_labels))[:5]}')
    # cross-references
    doc = _swap(doc, moved_labels, '', 'T-')
    moved = _swap(moved, s_labels, '', 'S-')
    moved = _swap(moved, old_t_labels, 'T-', '')
    tech = _swap(tech, moved_labels, 'S-', '')
    main_tex = _swap(main_tex, moved_labels, 'S-', 'T-')
    tech = _rep(tech, TECH_ANCHOR, moved + TECH_ANCHOR)
    main_tex = _rep(main_tex, FRONT_PROOFS_OLD, FRONT_PROOFS_NEW)
    doc, tech = _move_bib(doc, tech, moved)
    doc = _compress_claims(doc)
    doc, tech, main_tex = _wording(doc, tech, main_tex)
    STATS.update(moved_labels=len(moved_labels), moved_chars=len(moved))
    return doc, tech, main_tex
