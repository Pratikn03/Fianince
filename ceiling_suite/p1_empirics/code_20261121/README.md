# The code of the P1M run of 21 November 2026

`results/p1m_results.json` (main Table 6 and Section 8.2) records the SHA-256 of the two scripts it ran:
`core_sha256` 50df914b54482eb3ffef2c26a4da1066fb08778a03f4caef052f116d8f0310aa and `executor_sha256`
8d8a70a36f412591c03dfeaec463a0cb949aa4df565fdad829b984462615b075 (also in `P1M_SHA256SUMS`). The scripts in the
parent folder were revised on 26 November 2026, so their hashes differ. The two files here are those versions,
taken from the repository history on 5 December 2026 (blind panel, defect R4-001), unchanged:

| File | Commit it was taken from | SHA-256 |
|---|---|---|
| `p1m_core.py` | `ec766390` (21 November 2026) | 50df914b54482eb3ffef2c26a4da1066fb08778a03f4caef052f116d8f0310aa |
| `p1t_executor.py` | `26915844` (8 November 2026) | 8d8a70a36f412591c03dfeaec463a0cb949aa4df565fdad829b984462615b075 |

`shasum -a 256 *.py` in this folder reproduces both values.
