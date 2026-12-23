What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design (v77)
====================================================================

Contents:
- tex/Paper1_Elevated_Adaptive_AI_Main.pdf (32 pages)
- tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.pdf (205 pages)
- tex/Paper1_Elevated_Adaptive_AI_Technical_Appendix.pdf (373 pages)
- tex/: Complete self-contained LaTeX sources and all vector figures for Main, Online Supplement and Technical Appendix
- scripts/: checks written for earlier versions (their theorem numbers refer to those versions); the scripts for the current paper are in ../scripts/

How to recompile from source (inside tex/): run these four lines three times
(the documents take cross-references from each other):
  pdflatex Paper1_Elevated_Adaptive_AI_Online_Supplement.tex
  pdflatex Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex
  pdflatex Paper1_Repository_Technical_Companion.tex
  pdflatex Paper1_Elevated_Adaptive_AI_Main.tex
