"""Pass of 2 December 2026: evidence beyond Taiwan (applied after theorems_1202.main_text).

Adds main Section 8.3: (a) a balanced summary of the pre-specified class-report tests already reported in Supplement
Section S-sec:prespec_summary (CFTC Commitments of Traders, Binance class ratios; 11 of 23 outcomes pass), and (b) two
supervisory episodes in which the aggregate was visible in prices and the composition took account-level records.
Every fact in (b) was checked on 2 December 2026 against the official sources cited:
- CFTC and SEC (2010), Findings Regarding the Market Events of May 6, 2010 (30 September 2010): 75,000 E-mini contracts,
  about $4.1 billion, 9% of the previous minute's volume without regard to price or time, executed in 20 minutes;
  more than 15,000 trading accounts classified into six categories; HFTs traded over 27,000 contracts (about 49% of
  volume) between 2:45:13 and 2:45:27 p.m. while buying only about 200 contracts net.
- Joint Staff Report (13 July 2015), The U.S. Treasury Market on October 15, 2014: the 10-year yield fell 16 bp from
  9:33 to 9:39 a.m. ET and reversed by 9:45; staff used non-public transaction-level data identifying participants,
  grouped into five types; PTFs' share rose to about 73.5% (cash) and 68.4% (futures) in 9:33-9:39; the data did not
  cover the dealer-to-customer market.
- Brain et al. (2018), FEDS Notes: FINRA members began reporting Treasury cash transactions to TRACE on 10 July 2017,
  a step the note ties to the joint staff report.
Also: three small consistency fixes flagged by the clarity checks (autoregressive coefficients are kappa times the
taps; "nats" defined; "reset contract" -> "reset experiments" in Proposition 7.2(ii), the term Theorem 6.1 uses).
"""


def _rep(t, old, new):
    n = t.count(old)
    if n != 1:
        raise SystemExit(f'evidence_1202: expected 1 occurrence, found {n}: {old[:100]!r}')
    return t.replace(old, new)


SECTION = r'''\subsection{Evidence beyond Taiwan}\label{sec:beyond}

\textbf{Class reports.} Pre-specified tests on two sets of trader-class reports, the CFTC's weekly Commitments of Traders and Binance's class ratios in $30$ perpetual markets, bear on the half of the separation that concerns who trades (Section~\ref{S-sec:prespec_summary}). Class positions pin down persistence that prices leave open in $8$ of $8$ and $12$ of $12$ CFTC markets. These are not direct tests of the theorems. They use class positions or account ratios, not flow tagged by class, and the persistence of positions can also reflect turnover or reporting aggregation. Other predictions fail as often as they pass: of $23$ recorded outcomes, $11$ pass, and all are reported. Registered tests on Hyperliquid's wallet-level trades are collecting data; their analysis opens no earlier than 10 December 2026.

\textbf{Supervisory episodes.} Two episodes show the separation in supervisory practice. Neither is a test of the model. On 6 May 2010 U.S. equity index futures and stocks fell sharply and recovered within minutes. Prices recorded how violent the feedback was, not who produced it. To reconstruct the event, the CFTC and SEC staffs classified more than $15{,}000$ trading accounts in the E-mini future into six trader categories (CFTC and SEC, 2010; Kirilenko et al., 2017). The decline began with an automated program that sold $75{,}000$ contracts, about \$$4.1$ billion, at $9\%$ of the previous minute's volume, without regard to price or time. The account-level records also showed high-frequency traders passing contracts among themselves: over $27{,}000$ contracts, about $49\%$ of volume, in fourteen seconds, while their net purchases were only about $200$ contracts. The SEC adopted the Consolidated Audit Trail two years later (Securities and Exchange Commission, 2012).

On 15 October 2014 the ten-year Treasury yield fell $16$ basis points in six minutes, and the move nearly reversed in the next six. The joint staff report attributed the trading with non-public transaction data that identified participants, grouped into five types. Principal trading firms carried about $73.5\%$ of cash and $68.4\%$ of futures volume in the ten-year contracts during the decline (U.S. Department of the Treasury et al., 2015). The report's data did not cover the large dealer-to-customer market. FINRA members have reported Treasury cash transactions to TRACE since July 2017, a step that Federal Reserve staff tie to the report (Brain et al., 2018). In both episodes the aggregate was visible in prices, and the composition took account-level records: the division the theorems formalize.

'''

TAKEAWAY_OLD = r'''which is the gap the separation is about.'''
TAKEAWAY_NEW = r'''which is the gap the separation is about. In the 2010 and 2014 episodes the aggregate was visible in prices, and the composition took account-level records.'''

INTRO_OLD = r'''A registered out-of-sample test of the feedback premise does not separate feedback from prices revealing past flow.'''
INTRO_NEW = (INTRO_OLD + r''' Section~\ref{sec:beyond} adds the class-report tests and two supervisory episodes, the 2010 flash crash and the 2014 Treasury flash rally, in which the aggregate was visible in prices and the composition took account-level records.''')

REFS = [
    (r'''\item CFTC and SEC (Commodity Futures Trading Commission and Securities and Exchange Commission), 2010. Findings regarding the market events of May 6, 2010. Report of the staffs of the CFTC and SEC to the Joint Advisory Committee on Emerging Regulatory Issues, 30 September 2010.''', 'C'),
    (r'''\item Brain, D., De Pooter, M., Dobrev, D., Fleming, M., Johansson, P., Jones, C., Keane, F., Puglia, M., Reiderman, L., Rodrigues, T., Shachar, O., 2018. Unlocking the Treasury market through TRACE. \emph{FEDS Notes}, Board of Governors of the Federal Reserve System, 28 September 2018.''', 'B'),
    (r'''\item U.S. Department of the Treasury, Board of Governors of the Federal Reserve System, Federal Reserve Bank of New York, U.S. Securities and Exchange Commission, U.S. Commodity Futures Trading Commission, 2015. Joint staff report: The U.S. Treasury market on October 15, 2014. 13 July 2015.''', 'U'),
]


def _insert_reference(t, entry):
    """Insert a bibliography item in alphabetical order of its text after '\\item '."""
    a = t.index(r'\section*{References}')
    key = entry[len(r'\item '):].lower()
    pos = a
    while True:
        i = t.find('\n\\item ', pos)
        if i == -1:
            raise SystemExit('evidence_1202: no reference sorts after ' + key[:40])
        j = t.find('\n', i + 1)
        if t[i + 1 + len(r'\item '):j].lower() > key:
            return t[:i + 1] + entry + '\n\n' + t[i + 1:]
        pos = j


def main_text(t):
    t = _rep(t, r'''\paragraph{Economic takeaway.} When feedback is a large share of the budget, a halt chosen from prices misses the ceiling''',
             SECTION + r'''\paragraph{Economic takeaway.} When feedback is a large share of the budget, a halt chosen from prices misses the ceiling''')
    t = _rep(t, TAKEAWAY_OLD, TAKEAWAY_NEW)
    t = _rep(t, INTRO_OLD, INTRO_NEW)
    t = _rep(t, r'''Here the autoregressive coefficients are the kernel's lag coefficients (its taps), and their error does not depend on the spacing.''',
             r'''Here the autoregressive coefficients are, apart from the persistence term, $\kappa$ times the kernel's lag coefficients (its taps), and their error does not depend on the spacing.''')
    t = _rep(t, r'''$1.7 \times 10^{-12}$~nats about class composition''',
             r'''$1.7 \times 10^{-12}$~nats (Kullback--Leibler divergence in natural-log units) about class composition''')
    t = _rep(t, r'''under the reset contract of Theorem~\ref{n:cost}.''', r'''in the reset experiments of Theorem~\ref{n:cost}.''')
    for entry, _ in REFS:
        t = _insert_reference(t, entry)
    return t
