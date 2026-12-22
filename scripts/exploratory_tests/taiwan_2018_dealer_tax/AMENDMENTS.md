# Amendments (written after the outcomes were seen)
- No change to the plan, the frozen code, the primary outcome or the verdict rule. Full mode was run once (results.json, run.log).
- second.py was written after the run. Its first version left out codes 9200-9999 by mistake and gave 0.1113; with the plan's code rule it gives 0.10969,
  equal to analyze.py. The frozen code was right and was not touched.
- PLAN section 0 says the post-cut dealer-volume step computed by the earlier project was not read. After the run I read the write-up of that
  test (supp_taiwan2017.tex and the Supplement section); it reports no dealer number. Its results file was not opened.
