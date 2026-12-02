"""Pass of 2 December 2026 (second): closing the remaining on-paper steps (applied after evidence_1202.main_text in
make_short.py and after ssrn_1202.registers in build_short.py).

Static parts (do not depend on the Lean round 51-56):
- Theorem 7.4: the Lean proof does not use the duality equality or Lemma B at non-real points (Revisions 38-38f route:
  Lemma A by finite-dimensional separation; the separation in (ii) by an exact-root construction), stated in S18 and in
  the claims registers; the Brownian-motion description of h is a remark, not a step.
- Theorems 7.3 and 7.4: the values quoted in their numerical checks are certified by ball arithmetic
  (ceiling_suite/p1_theory/certify_numerics_1202.py); simulations and solver outputs are illustrations.
- Section 8.2: every number is checked by script against the saved result files (verify_taiwan_numbers.py).
The Lean-dependent parts are in LEAN_ROUND below and are switched on item by item after each file compiles.
"""


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'closure_1202b: expected {count} occurrence(s), found {n}: {old[:110]!r}')
    return t.replace(old, new)


# ------------------------------------------------------------------------------------------------ main text ---
VERIF_OLD = r'''A machine check certifies a formal statement, not its correspondence with the prose.'''
VERIF_NEW = (r'''Scripts check every number of the Taiwan evidence (Section~\ref{sec:taiwan}) against the saved result '''
             r'''files and every fact of the supervisory episodes (Section~\ref{sec:beyond}) against the official '''
             r'''documents, and ball arithmetic certifies the values quoted in the numerical checks of '''
             r'''Theorems~\ref{n:eqcut} and~\ref{n:exactrate}. ''' + VERIF_OLD)

EXACT_OLD = r'''The equivalence of that definition with the Brownian-motion description above is classical and is not formalized.'''
EXACT_NEW = (EXACT_OLD + r''' The Lean proof does not use two steps of the argument in Section~\ref{S-sec:exactrate} '''
             r'''that are proved on paper only, the duality equality and Lemma~B at non-real points.''')


def main_text(t):
    t = _rep(t, VERIF_OLD, VERIF_NEW)
    t = _rep(t, EXACT_OLD, EXACT_NEW)
    return t


# ----------------------------------------------------------------------------------------- supplement, S18 ---
LEMMA_A_OLD = (r'''Lemma~A is machine-checked, with $h$ given by the elliptic formula below, which Lean proves equal on '''
               r'''$(\bar r,1)$ to the harmonic measure defined above; the duality equality~\eqref{eq:exactdual} is '''
               r'''proved on paper only.''')
LEMMA_A_NEW = (r'''Lemma~A is machine-checked, with $h$ given by the elliptic formula below, which Lean proves equal on '''
               r'''$(\bar r,1)$ to the harmonic measure defined above. The Lean proof does not use the duality '''
               r'''equality~\eqref{eq:exactdual}: it proves the lower bound at every finite moment depth by '''
               r'''finite-dimensional separation, with the moment tail made at most $\delta^2$ by the choice of depth. '''
               r'''The equality itself, which the argument below uses, is proved on paper only.''')
LEMMA_B_OLD = (r'''For real compact $K \subset (\bar r, 1)$, with $h$ given by the elliptic formula below (equal there to '''
               r'''the harmonic measure), Lemma~B is machine-checked; for non-real $K$ it is proved on paper only.''')
LEMMA_B_NEW = (LEMMA_B_OLD + r''' The machine-checked proof of Main Theorem~\ref{M-n:exactrate} uses Lemma~B only at '''
               r'''real points: in (ii) it corrects the second population by two atoms so that its post-cut root stays '''
               r'''exactly at $z_0$, instead of bounding $G_\nu'$ near $z_0$ through Lemma~B at complex points as the '''
               r'''proof below does.''')
NUM74_OLD = r'''\paragraph{Numerical checks.} The script \texttt{exact\_rate\_check.py} in the replication archive computes the following.'''
NUM74_NEW = (r'''\paragraph{Numerical checks.} The proofs do not use these checks. Every value of $h$ and $\gamma$ '''
             r'''quoted in (a) and (b) is certified by ball arithmetic: the script '''
             r'''\texttt{certify\_numerics\_1202.py} writes $h$ as $F(\phi, m)/K(m)$, with incomplete and complete '''
             r'''elliptic integrals of the first kind, encloses it and $\gamma$ in intervals of width below '''
             r'''$10^{-50}$, and confirms that each printed value is the rounding of its whole interval. The '''
             r'''walk-on-spheres agreement, the cone program in (b) and the computations in (c) and (d) are '''
             r'''illustrations. The script \texttt{exact\_rate\_check.py} in the replication archive computes the '''
             r'''following.''')
NUM73_OLD = r'''\paragraph{Numerical checks.} (a) The formula of Main Theorem~\ref{M-n:eqcut}(i) equals the reduced-form budget'''
NUM73_NEW = (r'''\paragraph{Numerical checks.} The proofs do not use these checks. The values in (b) and (c) are '''
             r'''certified by ball arithmetic (\texttt{certify\_numerics\_1202.py}): every root is bracketed by a '''
             r'''certified sign change of $F$ on which $\partial_D F$ has a certified sign, so it is the only root in '''
             r'''its bracket, $F$ has a certified sign between brackets, and the principal root is the largest; the '''
             r'''budgets are evaluated on the root enclosures. Check (a) restates identities that Lean proves, and (d) '''
             r'''and (e) are illustrations. (a) The formula of Main Theorem~\ref{M-n:eqcut}(i) equals the reduced-form budget''')

# claims register rows (supplement Table tab:claims; Technical Appendix tab:claims_full)
R73_OLD = r'''(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & the numerical checks\\'''
R73_NEW = (r'''(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & none (the values '''
           r'''quoted in the numerical checks are certified by ball arithmetic; the simulations are illustrations)\\''')
R74_SUPP_OLD = (r'''equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real '''
                r'''$K$; the duality equality~\eqref{eq:exactdual}; the numerical checks\\''')
R74_TECH_OLD = (r'''equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real '''
                r'''$K$; the duality equality of Section~\ref{S-sec:exactrate}; the numerical checks\\''')
R74_NEW = (r'''none used by the Lean proof: the Brownian-motion description of $h$ is a classical remark; the duality '''
           r'''equality and Lemma~B at non-real points belong to the paper's own argument, which the Lean proof '''
           r'''replaces (Section~\ref{S-sec:exactrate}); the quoted values of $h$ and $\gamma$ are certified by ball '''
           r'''arithmetic\\''')
R74_SUPP_NEW = R74_NEW.replace(r'Section~\ref{S-sec:exactrate}', r'Section~\ref{sec:exactrate}')


def registers(doc, tech):
    doc = _rep(doc, LEMMA_A_OLD, LEMMA_A_NEW)
    doc = _rep(doc, LEMMA_B_OLD, LEMMA_B_NEW)
    doc = _rep(doc, NUM74_OLD, NUM74_NEW)
    doc = _rep(doc, NUM73_OLD, NUM73_NEW)
    doc = _rep(doc, R73_OLD, R73_NEW)
    tech = _rep(tech, R73_OLD, R73_NEW)
    doc = _rep(doc, R74_SUPP_OLD, R74_SUPP_NEW)
    tech = _rep(tech, R74_TECH_OLD, R74_NEW)
    for item in LEAN_ROUND:
        doc, tech = item(doc, tech)
    return doc, tech


LEAN_ROUND = []  # filled with one function per closed item of Lean round 51-56
