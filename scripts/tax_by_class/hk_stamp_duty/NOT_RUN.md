# Hong Kong stamp duty, 1 August 2021 (0.10% to 0.13% a side) and 17 November 2023 (back to 0.10%): NOT RUN
Decision 2026-12-22, before any bar after 23 February 2021 was used (the loader discards later bars; the files are on disk unread).
Rule verified: Inland Revenue rate table (sd_stock_rates.pdf), Budget 2021-22 paragraph 176, Ordinance 29 of 2023; exchange-traded funds exempt since
13 Feb 2015 (Inland Revenue FAQ). No public record of trades by trader class was found without login, only products.
Design considered: turnover of low-volatility against high-volatility taxed shares, and taxed shares against exempt funds.
Precision from 75 placebo windows, Jan 2014-Feb 2021 (11 non-overlapping), two events averaged, 80% power (hk_design.py):
  low minus high volatility tercile, log turnover   detectable 0.63    expected 0.03 to 0.10 (assumption)
  taxed shares minus exempt funds, log turnover     detectable 0.61    expected about 0.13 (unit elasticity, 6 bp on 45 bp)
The test could not have found the predicted effect. Other limits: today's listings only, 5 to 15 exempt funds pass the filters.
