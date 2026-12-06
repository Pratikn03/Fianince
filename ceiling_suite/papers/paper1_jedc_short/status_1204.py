"""Fixes 4 and 12 of the master revision plan, second instruction of 4 December 2026: a status for every row.

The authors' decision: no pre-specified test is removed from the paper. Table T3 of the Technical Appendix (every
pre-specified test tied to the model, label tab:prespec) keeps its nine rows, and each row now carries one of three
labels, in a new column:

  Completed                       the test or measurement was run on its registered data and is reported;
  Inconclusive / Underpowered     it was run and does not decide its question, or its design lacked power;
  Pending --- Not Yet Collected   its data are still being collected (or its window is still open) and nothing
                                  has been analyzed.

Nothing else in the table changes: the four existing cells of every row are kept word for word. The labels are an
editorial classification made on 4 December 2026, after the outcomes were known; the caption says so.

The main text gets one clause, in the paragraph on the registered holdout of Section 8.3: the holdout is
underpowered against feedback of the estimated size (the power figures were already printed there). The sentence
with the power figures is kept whole, because the Taiwan number verifier matches it as a snippet.

Applied by master_1204.apply after the earlier fixes. Tests: master_1204_tests.t4_1 and t12_2.
"""

import json
from pathlib import Path

COMPLETED = 'Completed'
INCONCLUSIVE = 'Inconclusive / Underpowered'
PENDING = 'Pending --- Not Yet Collected'
LABELS = (COMPLETED, INCONCLUSIVE, PENDING)

# first cell of the row (as it stands in the table) -> label
STATUS = {
    'CFTC positions (8 tests)': COMPLETED,
    'Noise injection (2 tests)': COMPLETED,
    'Binance class ratios (11 registered tests; 2 exploratory checks)': COMPLETED,
    'Taiwan holdout': INCONCLUSIVE,
    'Binance perpetuals': INCONCLUSIVE,
    'Binance futures metrics': PENDING,
    'Hyperliquid wallets (2 tests)': PENDING,
    'Korea short-sale ban': INCONCLUSIVE,
    'Taiwan calibration': COMPLETED,
}

OLD_COLS = (r"\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.2\textwidth}>{\raggedright\arraybackslash}p{0.22\textwidth}"
            r">{\raggedright\arraybackslash}p{0.19\textwidth}>{\raggedright\arraybackslash}p{0.39\textwidth}@{}}\toprule" "\n"
            r"Test & Data & Registered & Outcome\\\midrule" "\n")
NEW_COLS = (r"\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.15\textwidth}>{\raggedright\arraybackslash}p{0.15\textwidth}"
            r">{\raggedright\arraybackslash}p{0.15\textwidth}>{\raggedright\arraybackslash}p{0.12\textwidth}"
            r">{\raggedright\arraybackslash}p{0.43\textwidth}@{}}\toprule" "\n"
            r"Test & Data & Registered & Status & Outcome\\\midrule" "\n")

OLD_CAPTION_END = (r"``registered'' means a specification committed to the public repository before the test data "
                   r"were read.}\label{tab:prespec}")
NEW_CAPTION_END = (r"``registered'' means a specification committed to the authors' time-stamped repository (history available on request) before the test data "
                   r"were read. The Status column was added on 4~December 2026, after the outcomes shown were known, "
                   r"and has three labels. \emph{Completed}: run on its data and reported. "
                   r"\emph{Inconclusive / Underpowered}: run without deciding its question, or built on a design "
                   r"that lacked power. \emph{Pending --- Not Yet Collected}: the data are still being collected or "
                   r"the window is still open, and nothing has been analyzed. No row is omitted, and no statement "
                   r"in the main text or the Online Supplement relies on a pending or void row.}\label{tab:prespec}")

OLD_MAIN = r"their power was therefore about $10\%$ and $4\%$."
NEW_MAIN = (r"their power was therefore about $10\%$ and $4\%$. The holdout is underpowered against feedback of "
            r"this size.")


PROBE = Path(__file__).resolve().parents[2] / 'p1_empirics' / 'results' / 'onchain_pilot_probe_20261204.json'


def probe_facts():
    """What the public endpoints answered on 4 December 2026 (onchain_pilot_probe.py), as printed in the paragraph."""
    d = json.loads(PROBE.read_text())
    tape, vault = d['dydx_tape'], d['dydx_vault']
    f = dict(per_day=int(round(tape['trades_per_day_at_this_rate'], -2)), identity=tape['trader_identity_field'],
             fields=tape['fields'], fills_status=d['dydx_fills_without_address']['status'],
             btc_equity=int(round(vault['equity_usd_btc'], -2)), markets=vault['markets'],
             archive_status=d['hyperliquid_archive']['status'],
             requester_pays='Requester Pays' in d['hyperliquid_archive']['answer'])
    assert f['identity'] is False and f['fills_status'] == 400 and f['archive_status'] == 403 and f['requester_pays']
    assert f['fields'] == ['createdAt', 'createdAtHeight', 'id', 'price', 'side', 'size', 'type']
    return f


def pilot_paragraph():
    f = probe_facts()
    return (r"\paragraph{A high-frequency on-chain illustration that was not run.} A post hoc illustration on public "
            r"on-chain order-book data, with fills grouped by trader class, was considered on 4~December 2026 and "
            r"not run: the public endpoints do not serve what it needs. The public trade tape of dYdX~v4 gives the "
            r"time, price, size and side of each trade (about $" + f"{f['per_day']:,}".replace(',', '{,}') +
            r"$ a day in the BTC market) and no trader identity; fills with identity are served for one address at "
            r"a time; and the venue's market-making vault held about \$$" +
            f"{f['btc_equity']:,}".replace(',', '{,}') + r"$ in that market, so a vault-against-rest split would "
            r"carry almost no tagged flow. Hyperliquid's archive of historical fills cannot be read without a "
            r"paying account, and its recent trades fall inside the collection window of the registered wallet "
            r"test of Table~\ref{tab:prespec} and may not be analyzed before it opens. No on-chain result enters the "
            r"paper. Its "
            r"empirical part remains the 2013--2016 calibration and the registered holdout, reported as "
            r"registered." "\n\n")


def _sub(text, old, new, who):
    if text.count(old) != 1:
        raise SystemExit(f'status_1204 [{who}]: expected 1 of {old[:70]!r}, found {text.count(old)}')
    return text.replace(old, new)


def appendix(t):
    t = _sub(t, OLD_CAPTION_END, NEW_CAPTION_END, 'caption')
    t = _sub(t, OLD_COLS, NEW_COLS, 'columns')
    a = t.index(NEW_COLS) + len(NEW_COLS)
    b = t.index(r'\bottomrule', a)
    rows = [r for r in t[a:b].split('\\\\\n') if r.strip()]
    if len(rows) != len(STATUS):
        raise SystemExit(f'status_1204: {len(rows)} rows in Table T3, {len(STATUS)} expected')
    out = []
    for row in rows:
        cells = row.split(' & ')
        if len(cells) != 4 or cells[0] not in STATUS:
            raise SystemExit(f'status_1204: row not recognised: {row[:80]!r}')
        out.append(' & '.join(cells[:3] + [STATUS[cells[0]], cells[3]]))
    t = t[:a] + '\\\\\n'.join(out) + '\\\\\n' + t[b:]
    end = t.index(r'\end{table}', b) + len(r'\end{table}') + 1
    return t[:end] + '\n' + pilot_paragraph() + t[end:].lstrip('\n')


def main_text(t):
    return _sub(t, OLD_MAIN, NEW_MAIN, 'main')


def facts(tech_tex):
    """The rows of Table T3 as (test, status), read back from the built Technical Appendix."""
    a = tech_tex.index(NEW_COLS) + len(NEW_COLS)
    b = tech_tex.index(r'\bottomrule', a)
    rows = [r.split(' & ') for r in tech_tex[a:b].split('\\\\\n') if r.strip()]
    return [(r[0], r[3]) for r in rows]
