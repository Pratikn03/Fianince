# Amendments
A1 (2026-12-22, BEFORE the event estimate was computed). The first freeze commit (e23a2c8b) held an empty hash list because of a shell error. Hashes
were written and committed next; PLAN.md and all code are identical in both commits. run.py had been tried on a copy with 2018 dates only.
A2 (2026-12-22, AFTER the estimate was seen). No change to plan, code, windows or verdict rule; run.py was run once. The second implementation agrees
to 2e-16. Note only: the lead check passes narrowly (D -0.149, p 0.055), so the base period was itself unusual.
