# Amendments and deviations
No change was made to PLAN.md or to any frozen script. The main code was run once on the event sample, then members.py once and cffex.py once.
1. Order of runs: cffex.py was run while the Zhengzhou quotes were still downloading. It does not enter the verdict.
2. Detectable slope: PLAN.md says -0.28; the frozen mde.json says -0.288. The placebo draws depend on Python's string-hash order, so the figure
   moves by about 0.005 between runs. It is not used by the verdict code.
3. The code labels day windows by position in the trading calendar, as planned. No trading day was missing (2,175 days in both file sets).
4. posthoc.py was written AFTER the results were seen, to check whether the jump at the scheduled cuts is a life-cycle pattern. It is marked post hoc
   everywhere and does not change the verdict.
5. analyze.py was tried on synthetic data (a slope of -0.3 built in; it returned -0.294) before the freeze.
6. Plan count: "methanol 8 and glass 3" scheduled cuts. After the liquidity rule 7 remain (methanol 6, glass 1).
