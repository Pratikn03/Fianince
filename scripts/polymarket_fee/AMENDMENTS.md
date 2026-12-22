# Amendments and clarifications

1. 2026-12-22 03:38 UTC, before any trade of the sample was downloaded. The plan's split-half reliability uses "odd against
   even sampled markets (time order)". Two assets share each hour, so a joint time order would split BTC from ETH.
   The parity is therefore taken within each asset, in time order.
2. Same time. In the jump estimate the sign is "below minus above", as in the primary estimate, so the prediction is negative.
3. 2026-12-22 03:42 UTC, before any Step B trade was downloaded (metadata only). From 15 March 2026 hourly market
   addresses contain the year, so 278 of 672 Step B hourly markets of the real P window looked missing. The collector now also tries that form.
4. 2026-12-22 04:29 UTC, AFTER all estimates were seen. The plan takes the minimum detectable effect from Step A control markets only and
   says "Step B gets the same rule". The code computed the detectable effect and the reliability separately for Step B, from its own
   control E window (written before Step B outcomes). The two readings give different labels for Step B: UNINFORMATIVE with its own
   numbers (reliability 0.07), NULL with Step A's. Both are reported. Neither is SUPPORTS, and the headline (Step A) is unaffected.
5. Same time, AFTER results. posthoc.py was added: weekly means of the count and spread series, to show where the planned
   difference comes from. It is labelled post hoc and enters no verdict.
