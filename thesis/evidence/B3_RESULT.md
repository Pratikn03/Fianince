# Test B3: result (run once on 25 October 2026; committed on 3 December 2026)

**Result: void.** No candidate model passed the registered screen (Test B2's rule: at least 95% readable replies and a
right-way share of at least 0.6 in each of the six reports), so fewer than three models were available and, as
registered, B3 is void. No market was simulated and no primary was evaluated.

| Candidate (registered order) | Readable replies | Worst right-way share | Passes |
|---|---|---|---|
| Qwen/Qwen2.5-14B-Instruct | not recorded (first attempt) | 0.42 | no |
| microsoft/phi-4 | not recorded (first attempt) | 0.00 | no |
| allenai/OLMo-2-1124-13B-Instruct | 1.00 | 0.06 | no |
| Qwen/Qwen3-14B | 1.00 | 0.00 | no |
| mistralai/Mistral-Nemo-Instruct-2407 | 0.34 | 0.38 | no |

## How the run went (disclosed in full)

- The counter on Drive was set to 1 at 2026-10-25 18:33:19 UTC (registration commit `d3e9dbc6`, specification
  sha256 `65450003…`). It was opened once.
- The first attempt (registered cell 3, A100-SXM4-40GB) screened Qwen2.5-14B and Phi-4 and then ran out of disk.
  Their printed outcomes (worst right-way share 0.42 and 0.00, both failing) were carried over by hand; their readable
  share was not recorded. Both fail on the right-way criterion whatever their readable share.
- A continuation cell ("3R", not part of the registered notebook) screened the remaining candidates in the registered
  order, deleting each download after loading, and wrote `B3_screen.json` and `B3_results.json` at 20:44 UTC. It
  did not re-screen the first two models, so no model was drawn twice.
- The Mistral-Nemo tokenizer loaded with a known incorrect regex pattern (a warning from transformers); its low readable
  share (0.34) may partly reflect that. It fails on both criteria in any case.
- Cell 5 (save and push) was not run on 25 October, so the files stayed on Drive and the repository counter read 0
  until this commit. The files here are byte copies of the Drive files.

## Reading

None of the five open models screened responds to its own losses in the direction the screen requires in every
report. Under the registration this leaves the diversity question (P1–P3) untested. It is not evidence for or
against diversity protecting a market. Any rerun with other models would be a new test, needing its own registration.
