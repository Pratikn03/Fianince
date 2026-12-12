# Data and code availability (Paper 1, "When Can Prices Guide Trading Restrictions?")

The empirical data are public.

| Data | Source | Used in |
|---|---|---|
| Taiwan Stock Exchange daily reports T86, MI_INDEX, FMTQIK, TWT49U | https://www.twse.com.tw | Main Section 8.3; Supplement, market evidence, barrier and registered test |
| CFTC Commitments of Traders reports | https://www.cftc.gov | Pre-specified tests (Technical Appendix) |
| Binance public futures data | https://data.binance.vision | Pre-specified tests (Technical Appendix) |
| GMX v2 Arbitrum execution logs | public Subsquid endpoint named in the Technical Appendix | Exploratory on-chain description |

Raw exchange files are not redistributed; the archive holds their SHA-256 manifests and the scripts that rebuild the panels.
Code, Lean 4 files, protocols, result files and the dated commit history are in the authors' public repository
(Apache License 2.0). `final_scientific_closure/REPRODUCTION.md` lists the commands.
