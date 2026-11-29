"""Stage 3 of the master revision plan (29 November 2026): split the supplement.

The Online Supplement keeps what the main argument needs: the full statements of Sections S1-S9, the proofs,
the real-noise test, the Taiwan protocol and registered test, the uniform cut in equilibrium and a condensed
claims register. Extensions that no main-text argument needs, the declaration-by-declaration Lean tables and
the dated log of pre-specified tests move to a Technical Appendix (numbers T1, T2, ...), which is part of the
replication archive. Nothing is deleted: every moved section is printed in the Technical Appendix, and every
cross-reference is rewritten to the document that now holds its target.
"""
import re

TECH = "Paper1_Technical_Appendix"
SUPP = "Paper1_JEDC_online_supplement"

MOVE = ("app:decisionfull", "app:openres", "app:restored_policy", "app:relabel", "app:mc")

PRESPEC_HEAD = r"\subsection{Every pre-specified test tied to the model}"
PRESPEC_SUMMARY = r"""\subsection{Every pre-specified test tied to the model}\label{sec:prespec_summary}
None of these tests is a direct test of a theorem in this paper; ``registered'' means a specification committed to the public repository before the test data were read. CFTC Commitments of Traders positions (8 tests, 6 registered before the data): class positions pin down persistence that prices leave open in 8 of 8 and 12 of 12 markets; the trend-following class fails in 4 of 8 and passes in 11 of 12; the less persistent class passes in 6 of 8 and fails in 3 of 12. Noise injection with real Bitcoin price noise (2 tests): price-only requirement slopes $-6.01$ for $K=2$ (pass) and $-9.81$ for $K=3$ (holds). Binance class ratios (13 tests): 7 pass or hold, 8 fail and 1 is not supported (11 of 23 recorded outcomes pass). Taiwan holdout: primary statistic supportive, pre-specified reverse-causality check not supportive; read together, no evidence of feedback beyond reverse causality (Section~\ref{sec:p1t}). Binance perpetuals: inconclusive, with a prospective replication after 14 February 2027. Binance futures metrics: the retrospective window is void (0 of 30 symbols met the coverage rule) and the prospective window is open until 14 January 2027. Hyperliquid wallets (2 tests): collecting; the analysis opens no earlier than 10 December 2026. A Korea short-sale-ban design, never registered, failed its power check on 2015--2019 data, and no 2020--2025 data were read. Table~\ref{T-tab:prespec} gives the data and dates of every test.
"""

FRONT_OLD = r"Sections~\ref{sec:model}--\ref{sec:scope} state every result in full"
FRONT_NEW = (r"Extensions that no main-text argument needs, the declaration-by-declaration Lean tables and the dated log of "
             r"pre-specified tests are in the Technical Appendix, part of the replication archive; its sections, results and "
             r"tables are numbered T1, T2, \ldots. Sections~\ref{sec:model}--\ref{sec:scope} state the results the main "
             r"text uses in full")

TECH_TITLE = (r"\begin{center}{\Large Technical Appendix}\\[4pt]{\large Observationally Equivalent Algorithms}\\[2pt]"
              r"{\normalsize Niroula, Niroula and Khatiwada, November 2026}\end{center}" + "\n\n"
              r"\noindent This appendix is part of the replication archive. It collects extensions that no argument of the main "
              r"text needs, the declaration-by-declaration Lean~4 tables and the dated log of pre-specified tests. Numbers "
              r"beginning with S refer to the Online Supplement and numbers prefixed Main to the main text." + "\n\n")

REF_CMDS = ("ref", "eqref", "pageref")


def _sections(doc):
    end = doc.index(r"\begin{thebibliography}")
    heads = [(m.start(), m.group(1)) for m in re.finditer(r"\\section\{[^}]*\}\\label\{([^}]*)\}", doc[:end])]
    out = {}
    for (a, lab), nxt in zip(heads, heads[1:] + [(end, None)]):
        out[lab] = (a, nxt[0])
    return out


def _labels(text):
    return set(re.findall(r"\\label\{([^}]+)\}", text))


def _retarget(text, labels, prefix):
    for lab in labels:
        for cmd in REF_CMDS:
            text = text.replace("\\" + cmd + "{" + lab + "}", "\\" + cmd + "{" + prefix + lab + "}")
    return text


def _bib_split(bib):
    head_end = bib.index(r"\bibitem")
    parts = [p for p in re.split(r"\n(?=\\bibitem)", bib[head_end:].replace(r"\end{thebibliography}", "")) if p.strip()]
    return bib[:head_end], parts


CITE_CMD = re.compile(r"\\cite[a-z]*\*?(?:\[[^\]]*\])*\{([^}]+)\}")


def _used(item, body, cited):
    m = re.match(r"\\bibitem\[([^\]]*)\]\{([^}]+)\}", item.strip())
    if not m:
        return True
    if m.group(2) in cited:
        return True
    lab = m.group(1)
    y = re.search(r"\((\d{4}[a-z]?)\)", lab)
    first = re.split(r"\s(?:et|and)[~\s]", lab)[0].split("(")[0].strip().split()[-1] if lab else ""
    return bool(y and first and re.search(re.escape(first) + r"[\s\S]{0,80}?" + re.escape(y.group(1)), body))


def _filter_bib(doc):
    a = doc.index(r"\begin{thebibliography}")
    b = doc.index(r"\end{thebibliography}", a)
    body = doc[:a]
    cited = set()
    for m in CITE_CMD.finditer(body):
        cited |= {k.strip() for k in m.group(1).split(",")}
    head, items = _bib_split(doc[a:b])
    keep = [p.rstrip() for p in items if _used(p, body, cited)]
    return doc[:a] + head + "\n".join(keep) + "\n" + doc[b:], len(items) - len(keep)


def _condensed_claims(block):
    """Claims register without declaration names (those stay in the Technical Appendix)."""
    t = re.sub(r"\s*\((?:\\texttt\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}(?:,\s*|;\s*|\s+and\s+)?)+\)", "", block)
    t = re.sub(r"\s*\\texttt\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}", "", t)
    return t


def split(doc, main_tex):
    secs = _sections(doc)
    moved_blocks = []
    for lab in MOVE:
        a, b = secs[lab]
        moved_blocks.append(doc[a:b])
    # the pre-specified test log
    pa = doc.index(PRESPEC_HEAD)
    pb = min(i for i in (doc.find(r"\section{", pa), doc.find(r"\subsection{", pa + 10)) if i > 0)
    prespec = doc[pa:pb].replace(PRESPEC_HEAD, r"\section{Every pre-specified test tied to the model}\label{app:prespec}", 1)
    # the full claims register
    ca = doc.index(r"\caption{Claims register:")
    la = doc.rfind(r"{\footnotesize", 0, ca)
    lb = doc.index(r"\end{longtable}", ca)
    lb = doc.index("}", lb + len(r"\end{longtable}")) + 1
    full_reg = doc[la:lb]
    full_reg_t = (r"\section{Claims register with Lean declaration names}\label{app:claims_full}" + "\n" +
                  full_reg.replace(r"\label{tab:claims}", r"\label{tab:claims_full}") + "\n")
    cond = _condensed_claims(full_reg)
    cond = cond.replace(r"\caption{Claims register:", r"\caption{Claims register (declaration names are in Table~\ref{T-tab:claims_full}):", 1)
    # build the supplement
    s = doc
    s = s[:la] + cond + s[lb:]
    pa = s.index(PRESPEC_HEAD)
    pb = min(i for i in (s.find(r"\section{", pa), s.find(r"\subsection{", pa + 10)) if i > 0)
    s = s[:pa] + PRESPEC_SUMMARY + s[pb:]
    for blk in moved_blocks:
        s = s.replace(blk, "", 1)
    s = s.replace(FRONT_OLD, FRONT_NEW, 1)
    # build the technical appendix body
    t_body = "".join(moved_blocks) + prespec + full_reg_t
    t_labels = _labels(t_body)
    s_labels = _labels(s)
    assert not (t_labels & s_labels), sorted(t_labels & s_labels)[:5]
    s = _retarget(s, t_labels, "T-")
    t_body = _retarget(t_body, s_labels, "S-")
    # technical appendix document
    pre = doc[:doc.index(r"\begin{document}")]
    pre = pre.replace(r"\externaldocument[M-]{Paper1_JEDC_main}",
                      r"\externaldocument[M-]{Paper1_JEDC_main}" + "\n" + r"\externaldocument[S-]{" + SUPP + "}")
    s = s.replace(r"\externaldocument[M-]{Paper1_JEDC_main}",
                  r"\externaldocument[M-]{Paper1_JEDC_main}" + "\n" + r"\externaldocument[T-]{" + TECH + "}", 1)
    numbering = (r"\setcounter{page}{1}\renewcommand{\thepage}{T-\arabic{page}}\renewcommand{\thesection}{T\arabic{section}}"
                 r"\setcounter{table}{0}\renewcommand{\thetable}{T\arabic{table}}\setcounter{figure}{0}\renewcommand{\thefigure}{T\arabic{figure}}"
                 r"\renewcommand{\theequation}{T\arabic{equation}}")
    bib = doc[doc.index(r"\begin{thebibliography}"):doc.index(r"\end{thebibliography}") + len(r"\end{thebibliography}")]
    t_doc = (pre + "\\begin{document}\n\\singlespacing\\small\\sloppy\n" + numbering + "\n" + TECH_TITLE + t_body +
             "\n" + bib + "\n\\end{document}\n")
    s = _post(s)
    s, n_s = _filter_bib(s)
    t_doc, n_t = _filter_bib(t_doc)
    # main text: references to moved targets
    main_tex = _retarget_prefixed(main_tex, t_labels)
    main_tex = main_tex.replace(r"\externaldocument[S-]{" + SUPP + "}",
                                r"\externaldocument[S-]{" + SUPP + "}" + "\n" + r"\externaldocument[T-]{" + TECH + "}", 1)
    main_tex = main_tex.replace(
        r"are in the Online Supplement, which contains all proofs.",
        r"are in the Online Supplement, which contains the proofs; numbers beginning with T refer to its Technical Appendix, part of the replication archive.", 1)
    STATS.update(moved=len(MOVE), s_bib_dropped=n_s, t_bib_dropped=n_t, t_labels=len(t_labels))
    return s, t_doc, main_tex


def _retarget_prefixed(main_tex, t_labels):
    for lab in t_labels:
        for cmd in REF_CMDS:
            main_tex = main_tex.replace("\\" + cmd + "{S-" + lab + "}", "\\" + cmd + "{T-" + lab + "}")
    return main_tex


STATS = {}

S_POST = [
    (r"Its complete local rebuild and strict axiom scan are recorded in the repository. The nineteen standalone files \nolinkurl{PublicationRevision*.lean} are compiled by CI against the same Mathlib; every declaration from them cited here was elaborated again and depends only on the three standard axioms.",
     r"Its complete rebuild and axiom scan are in the replication archive; every declaration cited here was elaborated again and depends only on the three standard axioms."),
    (r"the receipt, which records the SHA-256 hash of every source file, is recorded in \nolinkurl{formal_verification_receipt.json}.",
     r"the build receipt, which records the SHA-256 hash of every source file, is in the replication archive."),
    (r"(1,454 named declarations; axiom audit in \nolinkurl{formal_verification_receipt.json})",
     r"(1,454 named declarations; the axiom audit is in the replication archive)"),
    (r"The full table, mapping each earlier result to the Lean~4 declarations that check it and to what is proved only on paper, is in the replication files; Table~\ref{T-tab:newlean} covers the remaining results, and Table~\ref{tab:claims} gives the status of every main-text result.",
     r"Table~\ref{T-tab:claims_full} lists the declarations behind each row of Table~\ref{tab:claims}, and Table~\ref{T-tab:newlean} covers the remaining results."),
    (r" the authors reviewed the output (Main Declarations). Table~\ref{tab:claims} gives the status of every main-text result.",
     r" the authors reviewed the output (Main Declarations)."),
]


def _post(s):
    for old, new in S_POST:
        if s.count(old) != 1:  # a target that stayed in the supplement is referenced without the T- prefix
            old, new = old.replace("T-tab:newlean", "tab:newlean"), new.replace("T-tab:newlean", "tab:newlean")
        assert s.count(old) == 1, old[:60]
        s = s.replace(old, new)
    return s
