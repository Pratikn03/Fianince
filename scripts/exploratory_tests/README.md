# Exploratory public-data tests (December 2026)

Three tests of a cost-sensitivity prediction, run on public data with a plan and code frozen before the event-period
outcomes were downloaded. They are exploratory and not registered. By their frozen rules all three are
**uninformative**: the sign is the predicted one and the change is not significant. None can identify the netting
atom or a dormant strategy, because ordinary cost sensitivity predicts the same sign. The Online Supplement reports
each one, with the corrections made by a second reading.

| Folder | Event | Source |
|---|---|---|
| `taiwan_2018_dealer_tax/` | Taiwan, 28 April 2018: the halved day-trade tax is extended to securities firms' own trades | Taiwan Stock Exchange daily report T86 (data to 28 December 2018 only) |
| `china_close_today_fee/` | Zhengzhou Commodity Exchange close-today fee changes, 2018-2026; four index-futures fee cuts | Exchange daily files and fee notices |
| `polymarket_2026_fee/` | Polymarket fee change of 20 November 2026 | Polymarket public interfaces and public Polygon nodes |

In each folder `PLAN.md` is the frozen plan, `FREEZE.txt` holds the hashes and the time of the freeze, `analyze.py`
is the frozen analysis, `RESULT.md` the result, and `AMENDMENTS.md` what changed afterwards. `check/` holds the
second reader's own scripts. Raw downloads are not redistributed; the download scripts are included. The freeze
times are local file times, not an outside timestamp. In `polymarket_2026_fee/`, `lookup.py` was restored from the
command log after the run; its hash equals the frozen one.

Local folder paths in the shell scripts, in the listing inside `china_close_today_fee/FREEZE.txt` and in
`china_close_today_fee/check/indep.py` were shortened for publication; no hashed file was changed.
