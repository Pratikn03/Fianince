# South Korea, securities transaction tax changes 2019 to 2026: NOT RUN
Decision 2026-12-22, before any table of trading by investor type after May 2019 was requested or opened. No plan was frozen and no verdict exists.
Exploratory work, not registered.

## Why
1. The India design needs trading by class in the taxed product AND in a product whose tax did not change. No free source without login has the second.
2. The one usable table covers KOSPI only, by month, with brokers' own trading merged into "institutions". It has no control product.
3. The fallback (KOSPI class share before and after, no control) could not see the effect; see Precision.

## Rule (National Law Information Center, law.go.kr; Enforcement Decree of the Securities Transaction Tax Act, Article 5, each version read)
Rates in bp of sale value. KOSPI sales also pay the special tax for rural development, 15 bp (Act on that tax, Article 5(1)5, current version read).
  transfers from   KOSPI  KOSPI with rural tax   KOSDAQ   KONEX   decree
  before            15     30                    30       30      27843 (in force 1 April 2017)
  3 June 2019       10     25                    25       10      29788
  1 Jan 2021         8     23                    23       10      31290
  1 Jan 2023         5     20                    20       10      33209
  1 Jan 2024         3     18                    18       10      33209
  1 Jan 2025         0     15                    15       10      31290 and 33209 (standing rate once the dated rates end)
  1 Jan 2026         5     20                    20       10      36001
- The total changed by the same amount in KOSPI and KOSDAQ every time, so neither market can be the control for the other.
- The date is that of transfer (settlement). In 2019 this meant trades from 30 May (press reports citing the exchange).
- Exemptions (Restriction of Special Taxation Act, Article 117, current version read): market makers in derivatives (hedging sales of the underlying
  shares) and in shares, on conditions; the postal service's and public funds' arbitrage sales. Past versions of Article 117 were not read.
- Short selling: banned from 16 March 2020; allowed again for KOSPI 200 and KOSDAQ 150 shares on 3 May 2021; banned for all shares from 6 November
  2023; fully allowed again from 31 March 2025 (Financial Services Commission releases). The cuts of 2021, 2024 and 2025 fall inside a ban.

## Data sources tried
- KRX data portal, trading by investor type: the server answers LOGOUT and its page says login or membership is required. Not pursued.
- Ministry of Finance bond-market site, bond futures by investor type (untaxed): the table is served by a KRX host that answered 403 Access Denied. Not pursued.
- KOFIA statistics (freesis.kofia.or.kr): connection timed out four times.
- Naver Finance and Daum Finance: robots.txt closes them to our kind of client. Not used.
- Public data portal, KOSIS, e-National Indicators: no table of trading by investor type for funds, futures or KOSDAQ was found.
  e-National Indicators has foreign investors only.
- Bank of Korea ECOS, table 901Y055 (source: KRX): USABLE. Monthly KOSPI purchases and sales by institutions, individuals, foreigners and other companies.
  All 867 entries of its table list were searched; tables 901Y057 and 901Y058 (index futures and options) have no split by investor.

## Precision (design.py; months January 2004 to May 2019 only, 185 months)
Statistic: log-odds of a class's share of KOSPI value, mean of n months after minus n months before; error from placebo dates as in the India test.
  class        n=3: SE, detectable (80% power)   n=6: SE, detectable    all six events pooled, n=3, detectable per 5 bp
  foreign      0.167  0.486                      0.208  0.627           0.278
  individuals  0.171  0.497                      0.212  0.639           0.285
  institutions 0.108  0.313                      0.120  0.361           0.180
Reference for a 5 bp change, ASSUMPTIONS written before the errors were computed: 0.047 (unit elasticity; other costs 10 bp for the low-margin class,
30 bp for the rest); at most 0.182 (the class pays only the tax and nobody else responds).
The pooled column assumes independent events and an effect proportional to the change; it is optimistic, and its best case only just reaches the
upper bound, for a class that mixes brokers' own trading with pension and mutual funds.
So the test would have been uninformative by construction for the central reference.

## Seen before the decision (disclosure)
Searches returned press lines on total turnover after the 2019 cut, the abstract listing of a study of that cut, and one article giving investor
shares in fund trading for 2019 and 2020. None was used. No post-May-2019 class table was opened.

## What would make it possible
KRX daily files by investor type for shares, exchange-traded funds and index futures, exported by a person who holds a KRX account and whose terms of
use allow it. A plan should be frozen before the files after 29 May 2019 are opened.
