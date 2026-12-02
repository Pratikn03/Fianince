"""Pass of 2 December 2026 (second): closing the remaining on-paper steps (applied after evidence_1202.main_text in
make_short.py and after ssrn_1202.registers in build_short.py).

Static parts:
- Theorem 7.4: the Lean proof does not use the duality equality or Lemma B at non-real points (Revisions 38-38f route:
  Lemma A by finite-dimensional separation; the separation in (ii) by an exact-root construction), stated in S18 and in
  the claims registers; the Brownian-motion description of h is a remark, not a step.
- Theorems 7.3 and 7.4: the values quoted in their numerical checks are certified by ball arithmetic
  (ceiling_suite/p1_theory/certify_numerics_1202.py); simulations and solver outputs are illustrations.
- Section 8.2: every number is checked by script against the saved result files (verify_taiwan_numbers.py).
Lean round 51-57 (LEAN_MAIN, LEAN_ROUND, mapping_table): Revisions 51a-57b, compiled with warnings as errors, every
theorem with only propext, Classical.choice and Quot.sound (research_extension/paper1_publication_revision, one
correspondence note per file):
- 51a Theorem 4.1 for any law of (v, z) (no uniqueness of conditional expectations needed); 51b-51c Theorem 7.1(ii):
  one record law for both bounds, and the cutoff hard pair's margins uniform in the spacing;
- 52a total variation, Pinsker, Gaussian tails; 52b Proposition T1.1(ii)-(iii) and Corollary T1.2 end to end; 57
  Proposition T1.1(i); 52c-54d Theorem S9.5 (main Theorem 7.7(iv)) end to end; 52d Corollary S10.3 with both counts
  derived (needs an accuracy below one experiment's noise, now stated);
- 53a-53b Theorem S15.1 end to end; 53c Lemma S7.2;
- 54a-54c, 57b Theorem S9.4 and Proposition S11.2 (main Theorem 7.7(i)-(iii), (v)) with the Pinsker envelope,
  unbiasedness, the power envelopes and the Neyman-Pearson lemma proved;
- 55a Theorem S8.1(ii)-(iii) (the Taylor step at the fold); 55b Theorem S8.4 (the budget gap needs small spacings, now
  stated); 55c Corollary S8.2 (up to the stationary-record CLT); 56a Lemma S7.1; 56b Theorem S8.3 (exact order for
  one-signed kernel errors, now stated).
"""


from pathlib import Path

HERE = Path(__file__).resolve().parent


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


# Lean round 51-57 in the main text: the title-page scope note and the verification paragraph no longer except the
# testing inputs of Theorem 7.7 (Revisions 54a-54d, 57b); Theorem 7.1(ii)'s decision covers both hard pairs (51b-51c).
LEAN_MAIN = [
    (r'''probability bounds included except the testing inputs of Theorem~\ref{n:crowding};''',
     r'''probability bounds included;'''),
    (r'''Except for Theorem~\ref{n:crowding}, whose testing inputs are hypotheses of the formal statements, they include '''
     r'''the probability bounds and not only the deterministic steps.''',
     r'''They include the probability bounds, among them the testing inputs of Theorem~\ref{n:crowding}, and not only '''
     r'''the deterministic steps.'''),
    (r'''On the hard pair for halting the largest group, the two post-halt budgets stay a fixed distance apart for small '''
     r'''$\Delta\eta$, so the midpoint ceiling is decided at that length (machine-checked).''',
     r'''On either hard pair of Proposition~\ref{n:target}, the two post-restriction budgets stay a fixed distance apart '''
     r'''for small $\Delta\eta$, and on the cutoff pair every memory stays a fixed multiple of $\Delta\eta$ from the '''
     r'''cutoff, so the midpoint ceiling is decided at the second of these lengths (machine-checked).'''),
]


def main_text(t):
    t = _rep(t, VERIF_OLD, VERIF_NEW)
    t = _rep(t, EXACT_OLD, EXACT_NEW)
    for old, new in LEAN_MAIN:
        t = _rep(t, old, new)
    return t


# ----------------------------------------------------------------------------------------- supplement, S18 ---
LEMMA_A_OLD = (r'''Lemma~A is machine-checked, with $h$ given by the elliptic formula below, which Lean proves equal on '''
               r'''$(\bar r,1)$ to the harmonic measure defined above; the duality equality~\eqref{eq:exactdual} is '''
               r'''proved on paper only.''')
LEMMA_A_NEW = (r'''Lemma~A is machine-checked, with $h$ given by the elliptic formula below, which Lean proves equal on '''
               r'''$(\bar r,1)$ to the harmonic measure defined above; Lean uses finite-dimensional separation, not the '''
               r'''duality equality~\eqref{eq:exactdual} (proved on paper).''')
NUM74_OLD = r'''\paragraph{Numerical checks.} The script \texttt{exact\_rate\_check.py} in the replication archive computes the following.'''
NUM74_NEW = (r'''\paragraph{Numerical checks.} The proofs do not use them; the values of $h$ and $\gamma$ in (a) and (b) '''
             r'''are certified by ball arithmetic (\texttt{certify\_numerics\_1202.py}). The script '''
             r'''\texttt{exact\_rate\_check.py} in the replication archive computes the following.''')
NUM73_OLD = r'''\paragraph{Numerical checks.} (a) The formula of Main Theorem~\ref{M-n:eqcut}(i) equals the reduced-form budget'''
NUM73_NEW = (r'''\paragraph{Numerical checks.} The proofs do not use them; the values in (b) and (c) are certified by '''
             r'''ball arithmetic (\texttt{certify\_numerics\_1202.py}). (a) The formula of Main '''
             r'''Theorem~\ref{M-n:eqcut}(i) equals the reduced-form budget''')

# claims register rows (supplement Table tab:claims; Technical Appendix tab:claims_full)
R73_OLD = r'''(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & the numerical checks\\'''
R73_NEW = (r'''(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & none (quoted '''
           r'''values certified by ball arithmetic)\\''')
R74_SUPP_OLD = (r'''equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real '''
                r'''$K$; the duality equality~\eqref{eq:exactdual}; the numerical checks\\''')
R74_TECH_OLD = (r'''equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real '''
                r'''$K$; the duality equality of Section~\ref{S-sec:exactrate}; the numerical checks\\''')
R74_NEW = (r'''none used by the Lean proof (Section~\ref{S-sec:exactrate}); quoted values of $h$ and $\gamma$ '''
           r'''certified by ball arithmetic\\''')
R74_SUPP_NEW = R74_NEW.replace(r'Section~\ref{S-sec:exactrate}', r'Section~\ref{sec:exactrate}')


def registers(doc, tech):
    doc = _rep(doc, LEMMA_A_OLD, LEMMA_A_NEW)
    doc = _rep(doc, NUM74_OLD, NUM74_NEW)
    doc = _rep(doc, NUM73_OLD, NUM73_NEW)
    doc = _rep(doc, R73_OLD, R73_NEW)
    tech = _rep(tech, R73_OLD, R73_NEW)
    doc = _rep(doc, R74_SUPP_OLD, R74_SUPP_NEW)
    tech = _rep(tech, R74_TECH_OLD, R74_NEW)
    doc = _rep(doc, R74_NEWLEAN_OLD, R74_NEWLEAN_NEW)
    doc, tech = taiwan_fixes(doc, tech)
    for item in LEAN_ROUND:
        doc, tech = item(doc, tech)
    mapping_table()
    return doc, tech


# Table tab:newlean, Theorem 7.4 row (static, as the claims registers above)
R74_NEWLEAN_OLD = (r'''& equivalence of the Dirichlet and Brownian-motion definitions; Lemma~B for non-real $K$; the duality '''
                   r'''equality~\eqref{eq:exactdual} \\''')
R74_NEWLEAN_NEW = (r'''& none used by the Lean proof (the duality equality and Lemma~B at non-real points are steps of the '''
                   r'''paper's own argument; the Brownian-motion description of $h$ is a remark)\\''')


# ------------------------------------------------------------------------------------ Lean round 51-57 ---
def _tt(*names):
    """Declaration names as the registers print them."""
    return ', '.join(r'\texttt{' + n.replace('_', r'\_\allowbreak{}') + '}' for n in names)


def _pair(doc, tech, old, new_doc, new_tech, tech_old=None):
    """The same register tail in the supplement (without declaration names) and the Technical Appendix (with them)."""
    return _rep(doc, old, new_doc), _rep(tech, tech_old or old, new_tech)


# --- Theorem 4.1 (Revision 51a): any law of (v, z); conditional expectations are the same objects in the two games ---
SUFF_OLD = (r''' & --- & continuous-filtration uniqueness only (pathwise and $T$-horizon equilibrium invariance '''
            r'''checked)\\''')
SUFF_NEW = (r'''; for any law of $(v,z)$, equal public $\sigma$-algebras and conditional expectations, hence equal '''
            r'''equilibria under every concept defined from payoffs and the public history''')
SUFF_TEXT_OLD = (r'''are machine-checked as well (Table~\ref{tab:claims}); uniqueness under a continuous filtration is proved '''
                 r'''on paper.''')
SUFF_TEXT_NEW = (r'''are machine-checked as well (Table~\ref{tab:claims}), for any law of $(v,z)$: equal kernels give the same '''
                 r'''public $\sigma$-algebras and conditional expectations.''')
SUFF_SUPP_NEW = r'''; for any law of $(v,z)$, equal public $\sigma$-algebras and conditional expectations & --- & ---\\'''


SUFF_ROW_OLD = (r'''Thm.~\ref{M-n:suff} & kernel form of aggregate flow and converse; path-to-Nash equilibrium invariance '''
                r'''and unbounded merged moments''' + SUFF_OLD)
SUFF_ROW_NEW = (r'''Thm.~\ref{M-n:suff} & kernel form of aggregate flow and converse; equilibrium invariance for any law of '''
                r'''$(v,z)$; unbounded merged moments & --- & ---\\''')


def lean_suff(doc, tech):
    doc = _rep(doc, SUFF_TEXT_OLD, SUFF_TEXT_NEW)
    doc = _rep(doc, SUFF_ROW_OLD, SUFF_ROW_NEW)
    tech = _rep(tech, SUFF_OLD, SUFF_NEW + ' (' + _tt('thm_4_1_information_invariance',
                                                      'thm_4_1_information_invariance_linear',
                                                      'condExp_eq_of_kernel') + r''') & --- & ---\\''')
    return doc, tech


# --- Theorem 7.1(ii) (Revisions 51b-51c): one record law; both hard pairs, margins uniform in the spacing ---
SEP_SUPP_OLD = r'''and on the hard pair for the largest-group halt; (iii) the reset estimate'''
SEP_SUPP_NEW = r'''and on both hard pairs of Proposition~\ref{M-n:target}, for one record law; (iii) the reset estimate'''
SEP_TECH_OLD = (r'''and the plug-in decision at fixed margins, on the hard pair for the largest-group halt, and with a '''
                r'''$\log(1/\beta)$ confidence factor (''')
SEP_TECH_NEW = (r'''and the plug-in decision at fixed margins, on both hard pairs of Proposition~\ref{M-n:target}, with the '''
                r'''cutoff pair's margins uniform in $\Delta\eta$ and the lower and upper bounds for one record law ('''
                + _tt('thm_7_1_ii_horizon_hard_pair_decides', 'horizon_node_margin', 'recordLaw_eq_stationaryRecordLaw',
                      'thm_7_1_ii_one_law', 'thm_7_1_ii_horizon_one_law')
                + r'''), and with a $\log(1/\beta)$ confidence factor (''')
SEP_HYP_OLD = r'''; fixed decision margins; the lower and upper bounds are stated for two Lean forms of the stationary record law;'''
SEP_HYP_NEW = r'''; fixed decision margins; the second factor on the hard pairs;'''
SEP_PAPER_OLD = (r''' & (ii): a margin uniform in $\Delta\eta$ for the cutoff hard pair of '''
                 r'''Proposition~\ref{M-n:target}(iii)\\''')


def lean_separation(doc, tech):
    doc = _rep(doc, SEP_SUPP_OLD, SEP_SUPP_NEW)
    tech = _rep(tech, SEP_TECH_OLD, SEP_TECH_NEW)
    doc, tech = _rep(doc, SEP_HYP_OLD, SEP_HYP_NEW), _rep(tech, SEP_HYP_OLD, SEP_HYP_NEW)
    return _pair(doc, tech, SEP_PAPER_OLD, r''' & ---\\''', r''' & ---\\''')


# --- Theorem S8.1 (Revision 55a): the Taylor step at the fold and the square-root asymptotics of (ii)-(iii) ---
FRAG_OLD = (r''' & fold asymptotics: two-sided quadratic bounds on $\lambda_{\mathrm{crit}}-\lambda$ in $D-D_{\mathrm{crit}}$ '''
            r'''and a bound on $F_D$ & that $F_{DD}>0$ gives those bounds (Taylor expansion at the fold)\\''')
FRAG_NEW = (r'''; in (ii)--(iii), the quadratic bounds at the fold from $F_{DD}>0$ (Taylor expansion), $D-D_{\mathrm{crit}}$ and '''
            r'''the change in depth of order $\sqrt{\lambda_{\mathrm{crit}}-\lambda}$, and $d\kappa/d\lambda$ and '''
            r'''$dV/d\lambda$ of order $(\lambda_{\mathrm{crit}}-\lambda)^{-1/2}$''')
FRAG_TAIL = (r''' & $D_{\mathrm{crit}}$ maximizes $(1-D)/(\kappa_-S_M)$; a differentiable branch & the existence claims of (i), '''
             r'''of an interior maximizer and of the branch (implicit function theorem); $\Var(H_t)$ and its '''
             r'''derivative\\''')
FRAG_NEWLEAN_OLD = r''' & the step from $F_{DD}>0$ to the quadratic bounds the Lean fold statement assumes\\'''
FRAG_NEWLEAN_NEW = (r'''; the quadratic bounds at the fold from $F_{DD}>0$ and the asymptotics of (ii)--(iii) '''
                    r'''(Table~\ref{T-tab:claims_full}) & the existence claims of (i), of an interior maximizer and of the '''
                    r'''branch; $\Var(H_t)$ and its derivative\\''')
FRAG_SUPP_NEW = (r'''; the Taylor step at the fold and the asymptotics of (ii)--(iii) & $D_{\mathrm{crit}}$ a maximizer; a '''
                 r'''differentiable branch & existence in (i) and of the branch; $\Var(H_t)$ and its derivative\\''')
def lean_fragility(doc, tech):
    doc = _rep(doc, FRAG_NEWLEAN_OLD, FRAG_NEWLEAN_NEW)
    return _pair(doc, tech, FRAG_OLD, FRAG_SUPP_NEW,
                 FRAG_NEW + ' (' + _tt('fold_quadratic_bounds', 'fold_sqrt_asymptotics', 'thm_S8_1_ii_iii') + ')'
                 + FRAG_TAIL)


# --- Proposition T1.1 and Corollary T1.2 (Revisions 52a, 52b, 57) ---
INTERV_SUPP_OLD = r'''Prop.~\ref{T-n:interv} & (ii)--(iii) & --- & the definition of total variation\\'''
INTERV_SUPP_NEW = r'''Prop.~\ref{T-n:interv} & (i)--(iii), with total variation defined & --- & ---\\'''
INTERV_TECH_OLD = (r'''Prop.~\ref{n:interv} & (ii)--(iii) (\texttt{interv\_\allowbreak{}same}, \texttt{interv\_\allowbreak{}tv}) '''
                   r'''& --- & the definition of total variation\\''')
INTERV_TECH_NEW = (r'''Prop.~\ref{n:interv} & (i)--(iii), with total variation defined ('''
                   + _tt('interv_i_identified', 'interv_rule_same', 'interv_rule_tv', 'tvDist_le_sqrt_klDiv')
                   + r''') & --- & ---\\''')
INTERV_NEWLEAN_OLD = (r'''Prop.~\ref{T-n:interv} & (ii) and (iii): \texttt{interv\_same}, \texttt{interv\_tv} & the definition '''
                      r'''of total variation\\''')
INTERV_NEWLEAN_NEW = r'''Prop.~\ref{T-n:interv} & (i)--(iii), with total variation defined (Table~\ref{T-tab:claims_full}) & none\\'''
DLOSS_SUPP_OLD = r'''Cor.~\ref{T-n:decisionloss} & two-point loss bound and its divergence form & Pinsker; Gaussian tail & those inputs\\'''
DLOSS_SUPP_NEW = (r'''Cor.~\ref{T-n:decisionloss} & the whole corollary, Pinsker and the Gaussian tail included & two '''
                  r'''actions; the divergence bound (a premise) & ---\\''')
DLOSS_TECH_OLD = (r'''Cor.~\ref{n:decisionloss} & two-point loss bound and its divergence form '''
                  r'''(\texttt{decision\_\allowbreak{}loss\_\allowbreak{}tv}) & Pinsker; Gaussian tail & those inputs\\''')
DLOSS_TECH_NEW = (r'''Cor.~\ref{n:decisionloss} & the whole corollary: the two-point loss bound and its divergence form, the '''
                  r'''record length and the tagged loss, with Pinsker's inequality and the Gaussian tail proved ('''
                  + _tt('decision_loss_tv', 'decision_loss_chain', 'decision_record_length_kl', 'decision_tag_loss_lr',
                        'pinsker_tvDist', 'gaussian_tail_sharp')
                  + r''') & two actions; the divergence bound $\KL\le CT\Delta^{4K-2}$, the corollary's premise & ---\\''')
DLOSS_NEWLEAN_OLD = r''' & Pinsker's inequality and the Gaussian tail (hypotheses); total variation\\'''
DLOSS_NEWLEAN_NEW = r'''; with Pinsker's inequality and the Gaussian tail proved (Table~\ref{T-tab:claims_full}) & none\\'''


def lean_interv(doc, tech):
    doc = _rep(doc, INTERV_SUPP_OLD, INTERV_SUPP_NEW)
    doc = _rep(doc, INTERV_NEWLEAN_OLD, INTERV_NEWLEAN_NEW)
    tech = _rep(tech, INTERV_TECH_OLD, INTERV_TECH_NEW)
    doc = _rep(doc, DLOSS_SUPP_OLD, DLOSS_SUPP_NEW)
    doc = _rep(doc, DLOSS_NEWLEAN_OLD, DLOSS_NEWLEAN_NEW)
    tech = _rep(tech, DLOSS_TECH_OLD, DLOSS_TECH_NEW)
    return doc, tech


# --- Corollary S10.3 (Revision 52d): both counts derived; the accuracy must be below one experiment's noise ---
SEPC_STMT_OLD = (r'''Fix $K \ge 2$, accuracy $\epsilon > 0$, and any cheap functional $F_g$ satisfying '''
                 r'''Proposition~\ref{prop:parametric}.''')
SEPC_STMT_NEW = (r'''Fix $K \ge 2$, a cheap functional $F_g=\sum_ta_tk_t$ satisfying Proposition~\ref{prop:parametric}, and '''
                 r'''an accuracy $0<\epsilon\le\sigma\|a\|_2\sqrt{8\log(1/\alpha)}$, with $\alpha<1/2$.''')
SEPC_FRACTION_OLD = r'''needed to recover group weights within a fixed fraction of total weight'''
SEPC_FRACTION_NEW = r'''needed to recover group weights within a small fixed fraction of total weight'''
SEPC_SUPP_OLD = r'''Cor.~\ref{n:sep} & the ratio bound & the two input bounds & the input bounds\\'''
SEPC_SUPP_NEW = (r'''Cor.~\ref{n:sep} & the ratio bound, with both counts derived & small $\epsilon$ and recovery fraction; '''
                 r'''deterministic estimators & the passage to minimal counts\\''')
SEPC_TECH_OLD = (r'''Cor.~\ref{S-n:sep} & the ratio bound (\texttt{sep\_\allowbreak{}ratio}, \texttt{sep\_\allowbreak{}unbounded}) & '''
                 r'''the two input bounds & the input bounds\\''')
SEPC_TECH_NEW = (r'''Cor.~\ref{S-n:sep} & the ratio bound (\texttt{sep\_\allowbreak{}ratio}, \texttt{sep\_\allowbreak{}unbounded}), with '''
                 r'''both counts derived for the same tap experiment ('''
                 + _tt('sep_composed', 'sep_composed_parametric', 'certifies_parametric', 'weights_recovery_count')
                 + r'''); the hard pair lies in the class when $d\le c$, $c+d\le\bar r$ and $W\le\bar W$ ('''
                 + _tt('pair_taps_mem_envelope') + r''', not composed) & $\epsilon^2\le8\sigma^2\|a\|_2^2\log(1/\alpha)$; '''
                 r'''recovery within $\phi W$ with $\phi<(K-1)/4^{K-1}$; $\Delta\eta\le(1-c)/2$; an explicit certifying '''
                 r'''count; deterministic estimators & the passage to the minimal counts\\''')
SEPC_NEWLEAN_OLD = (r''' & the two input bounds, both in the tap-measurement experiment (the tap gap in the proof of '''
                    r'''Theorem~\ref{M-n:cost} and Proposition~\ref{prop:parametric})\\''')
SEPC_NEWLEAN_NEW = r'''; both input bounds, composed (Table~\ref{T-tab:claims_full}) & the passage to $N_{\rm cert}$\\'''


def lean_sep(doc, tech):
    doc = _rep(doc, SEPC_STMT_OLD, SEPC_STMT_NEW)
    doc = _rep(doc, SEPC_FRACTION_OLD, SEPC_FRACTION_NEW)
    doc = _rep(doc, SEPC_SUPP_OLD, SEPC_SUPP_NEW)
    doc = _rep(doc, SEPC_NEWLEAN_OLD, SEPC_NEWLEAN_NEW)
    tech = _rep(tech, SEPC_TECH_OLD, SEPC_TECH_NEW)
    return doc, tech


# --- Theorem S15.1 (Revisions 53a-53b): end to end ---
DUAL_SUPP_OLD = r'''Thm.~\ref{n:dual} & mismatch identity, $\Lambda > 1$ & one-step Gaussian divergence, chain rule, Pinsker & those inputs\\'''
DUAL_SUPP_NEW = (r'''Thm.~\ref{n:dual} & the whole theorem: excess forecast error, $\KL=\Lambda_T/2$, $\Lambda_T>1$, mixture '''
                 r'''regret & finite $V_t$ & ---\\''')
DUAL_TECH_OLD = (r''' (\texttt{forecast\_\allowbreak{}mismatch\_\allowbreak{}identity}, \texttt{errors\_\allowbreak{}need\_\allowbreak{}unit\_\allowbreak{}loss}) '''
                 r'''& one-step Gaussian divergence, chain rule, Pinsker & those inputs\\''')
DUAL_TECH_NEW = (r''' (\texttt{forecast\_\allowbreak{}mismatch\_\allowbreak{}identity}, \texttt{errors\_\allowbreak{}need\_\allowbreak{}unit\_\allowbreak{}loss}); '''
                 r'''the whole theorem, with the one-step Gaussian divergence, the chain rule and Pinsker's inequality '''
                 r'''proved (''' + _tt('thm_S15_1', 'thm_S15_1_ennreal', 'klDiv_newsLaw') + r''') & finite $V_t$ '''
                 r'''(bounded flow gaps suffice, ''' + _tt('thm_S15_1_bounded') + r''') & ---\\''')
DUAL_NEWLEAN_OLD = (r'''the whole theorem assembled from its three probability inputs (\texttt{dual\_end\_to\_end}) & the three '''
                    r'''inputs: one-step Gaussian KL, chain rule, Pinsker's inequality\\''')
DUAL_NEWLEAN_NEW = r'''the whole theorem with its three probability inputs proved (Table~\ref{T-tab:claims_full}) & none\\'''


def lean_dual(doc, tech):
    doc = _rep(doc, DUAL_SUPP_OLD, DUAL_SUPP_NEW)
    doc = _rep(doc, DUAL_NEWLEAN_OLD, DUAL_NEWLEAN_NEW)
    tech = _rep(tech, DUAL_TECH_OLD, DUAL_TECH_NEW)
    return doc, tech


# --- Theorem 7.7 / S9.4, S9.5, S11.2 (Revisions 52c, 54a-54d, 57b): the testing inputs are proved ---
PARA_SUPP_OLD = (r'''(Thm.~\ref{n:paradox}) & distortion comparisons and the bounds on the optimal spacing & Pinsker; '''
                 r'''unbiasedness; the power envelope & those inputs\\''')
PARA_SUPP_NEW = (r'''(Thm.~\ref{n:paradox}) & comparisons and bounds on the optimal spacing; the Pinsker envelope; the '''
                 r'''whole theorem for the one-sided Gaussian test, (i) and the crowding bound for the two-sided & integer '''
                 r'''$n\ge3$ for the Gaussian tests & ---\\''')
PARA_TECH_OLD = (r'''(\texttt{compare\_\allowbreak{}zero}, \texttt{compare\_\allowbreak{}double}) & Pinsker; the power envelope & '''
                 r'''those inputs\\''')
PARA_TECH_NEW = (r'''(\texttt{compare\_\allowbreak{}zero}, \texttt{compare\_\allowbreak{}double}); the Pinsker envelope for every '''
                 r'''test (''' + _tt('pinsker_envelope', 'pinsker_envelope_randomized') + r'''); with unbiasedness and the '''
                 r'''power envelopes proved, the whole theorem for the one-sided Gaussian test, and (i) and the bound '''
                 r'''$(\delta^*)^{n-1}\le2k\delta_0/(L\beta_2cN)$ for the two-sided test ('''
                 + _tt('oneSided_power_envelope', 'twoSided_power_envelope', 'paradox_oneSided', 'paradox_twoSided',
                       'paradox_oneSided_asymptotics')
                 + r''') & integer $n\ge3$ for the Gaussian tests & ---\\''')
PARA_NEWLEAN_OLD = r''' & Pinsker's inequality, unbiasedness and the power envelope (hypotheses)\\'''
PARA_NEWLEAN_NEW = (r'''; the whole theorem for the one-sided Gaussian test, and (i) and the crowding bound for the '''
                    r'''two-sided test, with the testing inputs proved (Table~\ref{T-tab:claims_full}) & none\\''')
PARA_PROOF_OLD = (r'''; Pinsker's inequality, unbiasedness and the power envelope enter there as hypotheses, and the rates in '''
                  r'''(iii) follow from the two bounds.''')
PARA_PROOF_NEW = (r''', with unbiasedness and the power envelope as hypotheses (proved for the one-sided Gaussian test); the '''
                  r'''rates in (iii) follow from the two bounds.''')
PARA_CHECK_OLD = (r'''Lean~4 checks the deterministic steps for every exponent $n\ge2$, with only Lean's standard axioms; '''
                  r'''Pinsker's inequality, unbiasedness and the power envelope enter as hypotheses.''')
PARA_CHECK_NEW = (r'''Lean~4 checks the deterministic steps for every exponent $n\ge2$, with only Lean's standard axioms, and '''
                  r'''the whole theorem for the one-sided Gaussian test (integer $n\ge3$).''')
ENDO_SUPP_OLD = (r'''& commitment collapse (final inequality); no pure equilibrium; every finitely supported equilibrium '''
                 r'''randomizes; existence if $C(\alpha_{\min}) \le C(\alpha)$; a counterexample with a cost jump at '''
                 r'''$\alpha_{\min}$; unique minimizer under high stakes; tag decoupling & $\bar\alpha < 1/2$; two normal '''
                 r'''tests; finite-support mixing & Neyman--Pearson; the power envelope; infinite-support equilibria\\''')
ENDO_SUPP_NEW = (r'''& commitment collapse; no pure equilibrium; finitely supported equilibria randomize; existence if '''
                 r'''$C(\alpha_{\min}) \le C(\alpha)$, and a counterexample otherwise; unique minimizer under high stakes; '''
                 r'''tag decoupling; the testing inputs & $\bar\alpha < 1/2$; two normal tests; finite-support mixing & ---\\''')
ENDO_TECH_OLD = (r''' & $J = cN\delta^n$ and the Gaussian power, as stipulated & equilibria with infinite support; uniqueness '''
                 r'''of the best response under low stakes\\''')
ENDO_TECH_NEW = (r'''; the Neyman--Pearson lemma and the power envelopes (''' + _tt('neyman_pearson', 'oneSided_most_powerful',
                                                                              'mpPower_eq')
                 + r'''), and the proposition for both tests with them proved ('''
                 + _tt('S11_2_i_oneSided', 'S11_2_i_twoSided', 'S11_2_i_lowStakes', 'S11_2_i_theMinimizer',
                       'S11_2_ii_commitment', 'S11_2_ii_simultaneous_oneSided', 'S11_2_ii_simultaneous_twoSided',
                       'S11_2_ii_jump_counterexample', 'tag_decoupling')
                 + r''') & $J = cN\delta^n$, as in the setting; finitely supported mixed strategies, as stated; low stakes '''
                 r'''for the one-sided test at a fixed $\alpha$, as stated & ---\\''')
ENDO_NEWLEAN_OLD = (r''' & Neyman--Pearson lemma and the power envelope; equilibria with infinite support; uniqueness of the '''
                    r'''minimizer under low stakes\\''')
ENDO_NEWLEAN_NEW = (r'''; the Neyman--Pearson lemma and the power envelopes, and the proposition with them proved '''
                    r'''(Table~\ref{T-tab:claims_full}) & none\\''')
RV_SUPP_OLD = (r'''& value of information on finite records; crowding divergence; record choice; the two-sided crowding and '''
               r'''value bounds & finite records; Pinsker's inequality & the integral form of Thm.~\ref{n:recordvalue}(i); '''
               r'''the crowding bound of Thm.~\ref{n:paradox}(ii)\\''')
RV_SUPP_NEW = (r'''& value of information on any record space; crowding divergence and record choice, with Pinsker and the '''
               r'''crowding bound; the two-sided bounds & $J=cN\delta^n$; integer $n\ge3$ at general $n$ & ---\\''')
RV_TECH_OLD = r''' & finite records; Pinsker's inequality & the integral form of (i)\\'''
RV_TECH_NEW = (r'''; (i) on any record space and (ii)--(iii) with the crowding bound and Pinsker's inequality proved ('''
               + _tt('record_value_le_tv', 'record_value_le_sqrt_kl', 'recordvalue_ii_general', 'recordvalue_ii_twoSided',
                     'recordvalue_iii', 'S9_5_ii_iii_gaussian')
               + r''') & $J=cN\delta^n$, as in the setting; integer $n\ge3$ for the one-sided bound at general $n$ & ---\\''')
RV_NEWLEAN_OLD = (r''' & the integral form of~(i), Pinsker's inequality, and the crowding bound of '''
                  r'''Theorem~\ref{n:paradox}(ii)\\''')
RV_NEWLEAN_NEW = (r'''; (i) on any record space and (ii)--(iii) with the crowding bound and Pinsker's inequality '''
                  r'''proved (Table~\ref{T-tab:claims_full}) & none\\''')
RV2_NEWLEAN_OLD = r''' & Pinsker's inequality (the value bound takes $\TV \le \sqrt{J^*/2}$ as given)\\'''
RV2_NEWLEAN_NEW = r'''; with Pinsker's inequality proved & none\\'''


def lean_crowding(doc, tech):
    for old, new in ((PARA_SUPP_OLD, PARA_SUPP_NEW), (PARA_NEWLEAN_OLD, PARA_NEWLEAN_NEW),
                     (PARA_PROOF_OLD, PARA_PROOF_NEW),
                     (PARA_CHECK_OLD, PARA_CHECK_NEW),
                     (ENDO_SUPP_OLD, ENDO_SUPP_NEW), (ENDO_NEWLEAN_OLD, ENDO_NEWLEAN_NEW),
                     (RV_SUPP_OLD, RV_SUPP_NEW), (RV_NEWLEAN_OLD, RV_NEWLEAN_NEW), (RV2_NEWLEAN_OLD, RV2_NEWLEAN_NEW)):
        doc = _rep(doc, old, new)
    for old, new in ((PARA_TECH_OLD, PARA_TECH_NEW), (ENDO_TECH_OLD, ENDO_TECH_NEW), (RV_TECH_OLD, RV_TECH_NEW)):
        tech = _rep(tech, old, new)
    return doc, tech


# --- Theorems S8.3 and S8.4 (Revisions 55b, 56b): two statements narrowed to what holds ---
# S8.3(iii): the first-order term can cancel for kernel errors of mixed sign, so "exact order epsilon" needs one sign
# (rents_exact_order). S8.4(iii): the post-halt budgets coincide at one spacing d = -(1-c)/(2-sigma), so their gap is of
# order one for small spacings (eqhalt_iii_budgets: at least 2W/(25(1-c)) when |d| <= (1-c)/4), not for every spacing.
RENTS_OLD = r'''The rent is therefore of exact order $\varepsilon$.'''
RENTS_NEW = r'''When the kernel error has one sign, the rent is therefore of exact order $\varepsilon$.'''
RENTS_SUM_OLD = (r'''A dealer that misjudges the aggregate response by $\varepsilon$ hands an insider with a committed schedule '''
                 r'''a rent of exact order $\varepsilon$, or charges it one.''')
RENTS_SUM_NEW = (r'''A dealer that misjudges the aggregate response by $\varepsilon$, with errors of one sign, hands an insider '''
                 r'''with a committed schedule a rent of exact order $\varepsilon$, or charges it one.''')
EQHALT_OLD = (r'''The post-halt responses therefore differ at order one, and so do the post-halt feedback budgets '''
              r'''$\sum_mk_m$.''')
EQHALT_NEW = (r'''The post-halt responses therefore differ at order one, and, for $|d|\le(1-c)/4$, so do the budgets '''
              r'''$\sum_mk_m$.''')


def lean_equilibrium_texts(doc, tech):
    doc = _rep(doc, RENTS_OLD, RENTS_NEW)
    doc = _rep(doc, RENTS_SUM_OLD, RENTS_SUM_NEW)
    doc = _rep(doc, EQHALT_OLD, EQHALT_NEW)
    return doc, tech


# --- Supplement results that were in no register: Lemmas S7.1-S7.2, Corollary S8.2, Theorems S8.3-S8.4 ---
CLAIMS_CAPTION_OLD = r'''\caption{Claims register (declaration names are in Table~\ref{T-tab:claims_full}):'''
CLAIMS_CAPTION_NEW = (r'''\caption{Claims register (declaration names, and rows for Lemmas~\ref{lem:cm}--\ref{lem:nongauss} and '''
                      r'''Results~\ref{cor:eqdisclosure}--\ref{thm:eqhalt}, are in Table~\ref{T-tab:claims_full}):''')
FULL_CAPTION_OLD = r'''\caption{Claims register: for every main-text result, what Lean~4 proves'''
FULL_CAPTION_NEW = (r'''\caption{Claims register: for every main-text result and for Supplement '''
                    r'''Lemmas~\ref{S-lem:cm}--\ref{S-lem:nongauss}, Corollary~\ref{S-cor:eqdisclosure} and '''
                    r'''Theorems~\ref{S-thm:rents}--\ref{S-thm:eqhalt}, what Lean~4 proves''')
FULL_LAST_OLD = (r'''Sec.~\ref{M-sec:taiwan} & halt effect of a geometric rule, relabeling, uniform cut, Whittle integrand, '''
                 r'''Pinsker record length & Whittle's formula; Pinsker & the estimates themselves\\''')
SUPPLEMENT_ROWS = (
    r'''Lemma~\ref{S-lem:cm} & the impulse response a nonnegative mixture of decaying exponentials with weights summing '''
    r'''to $\kappa$, completely monotone and nonincreasing with peak $\kappa$; price-only gain one ('''
    + _tt('lem_cm_positive_price_response', 'lem_cm_of_recursion') + r''') & memory rates in $(0,1)$ & ---\\''' + '\n'
    r'''Lemma~\ref{S-lem:nongauss} & the displayed bound, with the chain rule and the equality of second moments '''
    r'''proved; the transfer to tests in Pinsker form (''' + _tt('lemma_S7_2', 'lemma_S7_2_testing')
    + r''') & the initial state fixed (conditioned on) & the transfer to each specific passive bound\\''' + '\n'
    r'''Cor.~\ref{S-cor:eqdisclosure} & (i): the true-weight recursion, the stable closed loop with positive effective '''
    r'''weights, and exact recovery of each group's weight and memory from tagged reset records ('''
    + _tt('cor_eqdisclosure_i', 'eq_tagged_inversion') + r'''); (ii): the price-only lower bound on the hard pair, the '''
    r'''tagged sample sizes and the ratio arithmetic (''' + _tt('cor_eqdisclosure_ii_pair', 'eq_tagged_weight_sample_size',
                                                             'eq_tagged_rate_sample_size', 'eq_disclosure_factors')
    + r''') & a binomial-grid hard pair; $\kappa^*$ known to the tagged estimators & the stationary-record CLT of '''
    r'''Prop.~\ref{S-prop:tagged}; in~(ii), the reduction from recovery to the pair test, the composition of the '''
    r'''bounds into the ratio and the matching upper bounds\\''' + '\n'
    r'''Thm.~\ref{S-thm:rents} & (i)--(iv): the expected profit derived from the dealer rule, the unique optimum and '''
    r'''its value, the perturbation bound, the first-order term with an explicit remainder, exact order $\varepsilon$ '''
    r'''for one-signed kernel errors, and the $O_p(n^{-1/2})$ rent ('''
    + _tt('rents_part_i', 'rents_part_ii', 'rents_part_iii', 'rents_exact_order', 'rents_part_iv')
    + r''') & $\Sigma_0>0$; integrable noise & ---\\''' + '\n'
    r'''Thm.~\ref{S-thm:eqhalt} & (i) the kernel bounds; (ii) the price bound, and the values over schedules bounded '''
    r'''by $B$; (iii) the post-halt kernels, a response gap $\lambda^2W/4$ at every spacing and a budget gap of at '''
    r'''least $2W/\{25(1-c)\}$ for $|d|\le(1-c)/4$ ('''
    + _tt('kernels_agree_low', 'kernel_gap_le_all', 'kernel_gap_l1_le', 'eqhalt_ii_prices', 'eqhalt_ii_value_sup',
          'eqhalt_iii_budgets', 'eqhalt_iii_response')
    + r''') & (ii): $\lambda\|k-\hat k\|_1<1$; sup norms over dates; the insider's value given by the formula of '''
    r'''Theorem~\ref{S-thm:rents}(i) & (ii): that unconstrained optimal schedules exist and are bounded uniformly in '''
    r'''$d$\\''')


def lean_supplement_rows(doc, tech):
    # the supplement caption is left as it is: a longer caption moves Table tab:claims to the next page
    tech = _rep(tech, FULL_CAPTION_OLD, FULL_CAPTION_NEW)
    tech = _rep(tech, FULL_LAST_OLD, FULL_LAST_OLD + '\n' + SUPPLEMENT_ROWS)
    return doc, tech


# --- Section S23: the paragraph after the proof of Theorem S23.1 restated the theorem; what it adds joins the proof ---
MPV_PARA_START = (r'''Under discrete rounding $\mathcal{Q}(p) = \Delta_{\mathrm{tick}} \lfloor p / \Delta_{\mathrm{tick}} + 1/2 '''
                  r'''\rfloor$, two regimes arise in Theorem~\ref{thm:mpv}.''')
MPV_PROOF_II_OLD = (r'''For~(ii), data processing gives $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) \le \KL(P^A \| P^B)$; for '''
                    r'''every $\Delta_{\mathrm{tick}} > 0$, strictly positive Gaussian density renders each cell probability '''
                    r'''$C^2$-sensitive to mean shifts ($\mathcal{I}_{\mathcal{Q}} > 0$), preserving the $(\Delta\eta)^{4K-2}$ '''
                    r'''order on independent reset impulses with small-tick Sheppard limit $1 - '''
                    r'''\Delta_{\mathrm{tick}}^2/(12\sigma^2)$ and passive $\mathrm{AR}(1)$ double-quantization Whittle factor '''
                    r'''$1 - (1 - a^2)\Delta_{\mathrm{tick}}^2/(6\sigma^2)$.''')
MPV_PROOF_II_NEW = (r'''For~(ii), data processing gives $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) \le \KL(P^A \| P^B)$. Tick '''
                    r'''cell $m$ has probability $p_m(\mu_t) = \Phi(((m+\tfrac{1}{2})\Delta_{\mathrm{tick}} - \mu_t)/\sigma) - '''
                    r'''\Phi(((m-\tfrac{1}{2})\Delta_{\mathrm{tick}} - \mu_t)/\sigma)$, so a mean shift $\delta_t = '''
                    r'''O((\Delta\eta)^{2K-1})$ moves it by $\delta_t\,\partial_\mu p_m(\mu_t) + O(\delta_t^2)$, and '''
                    r'''$\mathcal{I}_{\mathcal{Q}}(\mu_t) = \sum_{m} (\partial_\mu p_m)^2 / p_m > 0$ for every '''
                    r'''$\Delta_{\mathrm{tick}} > 0$. This preserves the $(\Delta\eta)^{4K-2}$ order on independent reset '''
                    r'''impulses, with the small-tick Sheppard and Whittle factors of the statement; the zero of '''
                    r'''$1 - \Delta_{\mathrm{tick}}^2/(12\sigma^2)$ at $\Delta_{\mathrm{tick}} = 2\sqrt{3}\,\sigma$ is an '''
                    r'''expansion artifact.''')


def mpv_paragraph(doc, tech):
    doc = _rep(doc, MPV_PROOF_II_OLD, MPV_PROOF_II_NEW)
    if doc.count(MPV_PARA_START) != 1:
        raise SystemExit('closure_1202b: the S23 paragraph has changed upstream')
    a = doc.index(MPV_PARA_START)
    b = doc.index('\n', a)
    if not doc[a:b].endswith('alongside Markov-chain conditioning loss.') or doc[a - 2:a] != '\n\n':
        raise SystemExit('closure_1202b: the S23 paragraph has changed upstream')
    return doc[:a - 1] + doc[b + 1:], tech


# --- two sentences one word too long for their last line (the supplement is capped at 93 pages) ---
WIDOWS = [
    (r'''and Section~\ref{sec:p1t} documents the registered Taiwan test.''',
     r'''and Section~\ref{sec:p1t} has the registered Taiwan test.'''),
    (r'''and Table~\ref{tab:newlean} covers the remaining results.''',
     r'''and Table~\ref{tab:newlean} covers the rest.'''),
    (r'''For finite populations this argument is machine-checked, with the derivative bound $C_{2K-1}$ as a hypothesis.''',
     r'''For finite populations this is machine-checked, with the derivative bound $C_{2K-1}$ a hypothesis.'''),
    (r'''are machine-checked, its Brownian-motion description is not.''',
     r'''are machine-checked, its Brownian-motion form is not.'''),
    (r'''the prose statements above say where the two differ.''',
     r'''the statements above say where they differ.'''),
]


def widows(doc, tech):
    for old, new in WIDOWS:
        doc = _rep(doc, old, new)
    return doc, tech


LEAN_ROUND = [mpv_paragraph, widows, lean_suff, lean_separation, lean_fragility, lean_interv, lean_sep, lean_dual, lean_crowding,
              lean_equilibrium_texts, lean_supplement_rows]


# ---------------------------------------------------------------- archive table lean_mapping_table.tex ---
MAPPING = [
    (r'''(Revisions 34--48) & a $\Delta\eta$-uniform margin for the cutoff hard pair\\''',
     r'''(Revisions 34--48); the cutoff hard pair, with margins uniform in $\Delta\eta$, and one record law for both '''
     r'''bounds (\texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}horizon\_\allowbreak{}one\_\allowbreak{}law}, '''
     r'''\texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}one\_\allowbreak{}law}, Revision 51) & none\\'''),
    (r'''& existence for a general cost (false without a condition; counterexample checked); equilibria with infinite '''
     r'''support\\''',
     r'''& existence for a general cost (false without a condition; counterexample checked); the Neyman--Pearson lemma '''
     r'''and the power envelopes are checked in Revision 54\\'''),
]
MAPPING_ROWS = (
    r'''Revisions 51--57 (2 December 2026) & Theorem~4.1 for any law of $(v,z)$ (51a); Theorem~7.1(ii) for one record '''
    r'''law and both hard pairs (51b, 51c); total variation, Pinsker, Gaussian tails (52a); Proposition T1.1 and '''
    r'''Corollary T1.2 (52b, 57); Theorem S9.5 (52c, 54d); Corollary S10.3 (52d); the KL chain rule and Theorem S15.1 '''
    r'''(53a, 53b); Lemma S7.2 (53c); Theorem S9.4 and Proposition S11.2 with the testing inputs (54a--54c, 57b); '''
    r'''Theorem S8.1(ii)--(iii) (55a); Theorem S8.4 (55b); Corollary S8.2 (55c); Lemma S7.1 (56a); Theorem S8.3 (56b) '''
    r'''(\nolinkurl{PublicationRevision51a.lean}--\nolinkurl{PublicationRevision57b.lean}, each with a correspondence '''
    r'''note) & the existence claims of Theorem S8.1(i) and $\mathrm{Var}(H_t)$; the stationary-record CLT behind '''
    r'''Corollary S8.2 and the composition of its part (ii); the unconstrained values in Theorem S8.4(ii); the '''
    r'''passage to minimal counts in Corollary S10.3\\''')


def mapping_table():
    """The archive table lean_mapping_table.tex (rewritten by final_cut_1127 and changed by lean_closure_1201/1202)."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    for old, new in MAPPING:
        t = _rep(t, old, new)
    t = _rep(t, '\\bottomrule\n\\end{longtable}', MAPPING_ROWS + '\n\\bottomrule\n\\end{longtable}')
    p.write_text(t)


# ------------------------------------------------------------------------------------------ Taiwan text fixes ---
# Found by the complete data-to-text check of Supplement Sections sec:p1t and app:barrier (verify_taiwan_numbers.py with
# taiwan_numbers_supp_1202.json), 2 December 2026:
# - the last holdout request in manifest.jsonl (results/p1t_holdout_results.zip) is at 15:38:21 UTC (TWT49U/202312);
#   15:33 UTC is the last daily file;
# - the post hoc analyses were computed at 2026-11-27T04:52:57Z (p1_round3_sensitivity_results.json); other times in the
#   section are UTC;
# - EMPIRICAL_LEDGER.md rows E8-E16 and E20-E23 (the 13 Binance class-ratio tests) record 5 pass, 7 fail, 1 not
#   supported (the printed 7 + 8 + 1 summed to 16);
# - no saved file holds the -6.6% Nickell shift, so the number is removed; the order 1/T and the median of 900 days per
#   stock (p1m_results.json, records/median_stock_days) are kept.
TAIWAN_SUPP = [
    ('and last at 15:33 UTC.', 'and last at 15:38 UTC.'),
    ('Two analyses were run on 26 November 2026,', 'Two analyses were run on 27 November 2026 (UTC),'),
    (r'introduces a minor $-6.6\%$ relative Nickell shift on $1-\hat a$',
     r'introduces a small Nickell shift on $1-\hat a$, of order $1/T$ with a median of $900$ days per stock'),
    ('Binance class ratios (13 tests): 7 pass or hold, 8 fail and 1 is not supported',
     'Binance class ratios (13 tests): 5 pass, 7 fail and 1 is not supported'),
]
TAIWAN_TECH = [('7 pass or hold, 8 fail, 1 not supported (scorecard', '5 pass, 7 fail, 1 not supported (scorecard')]


def taiwan_fixes(doc, tech):
    for a, b in TAIWAN_SUPP:
        doc = _rep(doc, a, b)
    for a, b in TAIWAN_TECH:
        tech = _rep(tech, a, b)
    return doc, tech
