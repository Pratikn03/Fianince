"""Author approval of the exact version, recorded by each author, and the sentences of the paper that depend on it.

  python author_signoff.py status                      who has approved the version now in this folder
  python author_signoff.py sign "Pratik Niroula"       the named author answers four questions at the keyboard
  python author_signoff.py check                       exit 0 only if all three approvals are complete and current

An approval is for one content digest: the LaTeX of the main text, the supplement and the appendix with the two sentences
that depend on approval taken out. Any other change of the text makes every approval out of date. When the three
approvals are complete and current, the next build (plan16_1212.py) replaces
  * "Each author's approval of the final version ... to be recorded before submission."  by PRINTED, and
  * the list of material "still being checked by the authors" by CHECKED.

The tool cannot sign for anybody: `sign` needs a terminal and the author's own typed answers. An AI tool, a script or a
co-author must not run it in another person's name. The records are in docs/submission_package/JEDC/approvals.json.
"""
import datetime
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECORDS = ROOT / 'docs/submission_package/JEDC/approvals.json'
AUTHORS = ('Pratik Niroula', 'Prashant Niroula', 'Sujan Khatiwada')
DOCS = ('Paper1_JEDC_main.tex', 'Paper1_JEDC_online_supplement.tex', 'Paper1_Technical_Appendix.tex')
PENDING = (r"Each author's approval of the final version, and the validation checks credited above, are to be recorded "
           r"before submission.")
PRINTED = r"All authors have read and approved the final version."
CHECKING = re.compile(r" Material added or changed on and after 12~December 2026 was drafted with an AI tool and is still being "
                      r"checked by the authors:.*?and the checks of that date\.", re.S)
CHECKED = (r" Material added or changed on and after 12~December 2026 was drafted with an AI tool; each author has since "
           r"checked the parts recorded in the approval register.")
QUESTIONS = (
    ('read', 'Have you yourself read the main text, the Online Supplement and the Technical Appendix of this version?'),
    ('checked', 'Have you checked the material that the AI declaration lists as still being checked?'),
    ('roles', 'Is your part of the contribution statement correct, including any validation you are credited with?'),
    ('approve', 'Do you approve this exact version for submission, with the declarations it contains?'))


def neutral(text):
    for a in (PENDING, PRINTED, CHECKED):
        text = text.replace(a, '')
    return CHECKING.sub('', text)


def digest(folder=HERE):
    h = hashlib.sha256()
    for d in DOCS:
        h.update(neutral((folder / d).read_text()).encode())
    return h.hexdigest()


def records():
    return json.loads(RECORDS.read_text())['approvals'] if RECORDS.exists() else {}


def state(recs=None, now=None):
    """author -> 'approved' | 'out of date' | 'incomplete' | 'none'."""
    recs = records() if recs is None else recs
    now = now or digest()
    out = {}
    for a in AUTHORS:
        r = recs.get(a)
        out[a] = ('none' if not r else 'incomplete' if not all(r['answers'].get(k) for k, _ in QUESTIONS)
                  else 'approved' if r['content_digest'] == now else 'out of date')
    return out


def printed_text(main_tex, recs=None, now=None):
    """The main text with the approval sentences that the records support."""
    if set(state(recs, now).values()) != {'approved'}:
        return main_tex
    assert main_tex.count(PENDING) <= 1 == len(CHECKING.findall(main_tex))   # the anonymous text has no author statement
    return CHECKING.sub(lambda m: CHECKED, main_tex.replace(PENDING, PRINTED))


def sign(author):
    if author not in AUTHORS:
        raise SystemExit(f'unknown author {author!r}; one of {AUTHORS}')
    if not sys.stdin.isatty():
        raise SystemExit('an approval has to be typed by the author at a terminal')
    now = digest()
    head = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    pdf = ROOT / 'pdf_delivered/Paper1_SSRN.pdf'
    print(f'Version: commit {head}\ncontent digest {now}\nfull PDF: {pdf}\n')
    print('This records an approval in a public repository. Continue only if you are ' + author + '.')
    if input('Type your full name: ').strip() != author:
        raise SystemExit('the name does not match; nothing recorded')
    answers = {k: input(f'{q} (yes/no) ').strip().lower() == 'yes' for k, q in QUESTIONS}
    checks = input('Which items did you check, and how? (free text; leave empty if none) ').strip()
    recs = records()
    recs[author] = dict(answers=answers, checks=checks, date=datetime.date.today().isoformat(), commit=head, content_digest=now,
                        ssrn_pdf_sha256=hashlib.sha256(pdf.read_bytes()).hexdigest())
    RECORDS.write_text(json.dumps({'_about': 'Each entry was typed by the author it names (author_signoff.py).', 'approvals': recs}, indent=1) + '\n')
    print('recorded:', state(recs, now)[author])


def test():
    """The sentences change only when all three approvals are complete and current."""
    main = (HERE / DOCS[0]).read_text()
    now = digest()
    full = {a: dict(answers={k: True for k, _ in QUESTIONS}, content_digest=now) for a in AUTHORS}
    assert printed_text(main, {}, now) == main
    for a in AUTHORS:
        assert printed_text(main, {k: v for k, v in full.items() if k != a}, now) == main
        for k, _ in QUESTIONS:
            one = {**full, a: dict(full[a], answers={**full[a]['answers'], k: False})}
            assert printed_text(main, one, now) == main and state(one, now)[a] == 'incomplete'
        assert state({**full, a: dict(full[a], content_digest='0')}, now)[a] == 'out of date'
    done = printed_text(main, full, now)
    assert PRINTED in done and PENDING not in done and 'still being checked by the authors' not in done
    assert neutral(done) == neutral(main)      # so recording an approval does not make it out of date


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'status'
    if cmd == 'sign' and len(sys.argv) == 3:
        sign(sys.argv[2])
    elif cmd in ('status', 'check'):
        test()
        s = state()
        print(f'content digest {digest()}')
        for a, v in s.items():
            print(f'  {a}: {v}')
        if cmd == 'check':
            raise SystemExit(0 if set(s.values()) == {'approved'} else 1)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
