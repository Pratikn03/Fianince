"""Fifth pass of 3 December 2026 (applied in build_short.py after final_1203d.apply): Lean Revisions 68-73. Results
that were proved on paper only and are now machine-checked, and the statements that the check changed. Each block
updates the registers of the Online Supplement and the Technical Appendix and the archive table. Every replacement
is counted; a wrong count stops the build.

  68, 69  Theorem S10.1(iv): the duality formula for all positive measures on [0, rbar], with the minimax exchange
          from Mathlib's Sion theorem on the weak-* compact set of pairs of measures.
          STATEMENT CHANGED: omega_L(0) = 2 Wbar E_L(g) is false at depth L = 0 for g of one sign (the left side is
          Wbar R(g)); it now carries L >= 1, and part (ii), whose proof uses orthogonality to constants, carries
          T >= 1.
  70      Proposition S11.2(i): the low-stakes case for the two-sided test. Every other part was already checked for
          both tests; the register's scope note "for the one-sided test" goes.
  71      Lemma S7.2: the transfer for every pair of populations whose rescaled moments agree below a given order,
          and for the pair of Theorem S7.1(ii). Other passive bounds are not instantiated one by one; the register
          says so.
  72      Theorem S5.3(i): a price-only procedure that recovers the weights, and the two-sided ratio of the least
          counts. Part (ii) keeps its matching price-only upper bound for the rates on paper.
  73      Proposition S5.2: a finite-sample bound for the tagged estimator.
          STATEMENT CHANGED: the proposition gains statement (c), which Lean proves; statement (a), the limiting
          normal law, is labelled as resting on two quoted limit theorems. Corollary S8.2(i) cites (c).

The Brownian-motion description of h (main text, Section 7): h is now defined by the boundary-value problem and the
Brownian-motion description is attributed to Kakutani (1944), which is quoted and not formalized. No proof uses it.
"""
from pathlib import Path

import improve_1203 as base

_sub = base._sub
_tt = base._tt


def _names(*names):
    return ', '.join(_tt(n) for n in names)


# ------------------------------------------------------------------ Revisions 68, 69: Theorem S10.1(iv) ---
def rev68_69(supp, tech):
    who = 'rev68_69'
    # statement: T >= 1 in (ii), L >= 1 at delta = 0 in (iv)
    supp = _sub(supp, r"\item \emph{Truncation is necessary.} For every $T$ there are",
                r"\item \emph{Truncation is necessary.} For every $T\ge1$ there are", 1, who)
    supp = _sub(supp, r"and $\omega_L(0)=2\bar WE_L(g)$. If $N$ experiments certify",
                r"and $\omega_L(0)=2\bar WE_L(g)$ for $L\ge1$. If $N$ experiments certify", 1, who)
    # proof of (iv), the step at delta = 0
    supp = _sub(supp, r"At $\delta=0$ the same argument gives $\omega_L(0)=\inf_c\bar W\mathcal R(g-p_c)$; adding a "
                r"constant to $p_c$ makes $g-p_c$ change sign, where $\mathcal R$ is the oscillation, so the infimum "
                r"is $\bar W$ times the least oscillation of $g-p$ over polynomials of degree below $L$, which is "
                r"$2\bar WE_L(g)$.",
                r"At $\delta=0$ the same argument gives $\omega_L(0)=\inf_c\bar W\mathcal R(g-p_c)$. For every $h$, "
                r"$\mathcal R(h)\le2\|h\|_\infty$. For $L\ge1$ the constants are among the $p_c$, and subtracting the "
                r"midrange $m=(\sup h+\inf h)/2$ from $h=g-p_c$ gives a residual with "
                r"$2\|h-m\|_\infty=\sup h-\inf h\le\mathcal R(h)$. So the infimum is $2\bar WE_L(g)$. At $L=0$ there "
                r"is nothing to subtract and $\omega_0(0)=\bar W\mathcal R(g)$, which is smaller than $2\bar WE_0(g)$ "
                r"when $g$ has one sign.", 1, who)
    # machine-check paragraph
    supp = _sub(supp, r"; the exchange over infinite sets of measures rests on Sion's minimax theorem and is proved on "
                r"paper. The extended confidence range in (iii) is proved on paper.",
                r". The duality formula of (iv) is also machine-checked for all positive measures on $[0,\bar r]$ of "
                r"mass at most $\bar W$, at every $\delta>0$ and, for $L\ge1$, at $\delta=0$: the exchange is Sion's "
                r"minimax theorem as proved in Mathlib, applied on the weak-$*$ compact set of pairs of measures ("
                + _names('thm_questions_iv', 'thm_questions_iv_zero') + r"). The check showed that the formula at "
                r"$\delta=0$ needs $L\ge1$, and part (ii) needs $T\ge1$; both statements now say so. The extended "
                r"confidence range in (iii) is proved on paper.", 1, who)
    # claims register (supplement)
    supp = _sub(supp, r"Thm.~\ref{thm:questions} & tap identity, half-width modulus, Hahn--Banach strong minimax "
                r"duality, affine Gaussian coverage, quantitative $\ell^2$ converse & finite populations "
                r"(duality/converse); Gaussian tap noise & topological Sion minimax over infinite weak*-compact Radon "
                r"measure spaces\\",
                r"Thm.~\ref{thm:questions} & tap identity, half-width modulus, the duality formula of~(iv) for all "
                r"positive measures on $[0,\bar r]$ (Sion's minimax theorem on the weak-$*$ compact set of pairs of "
                r"measures), affine Gaussian coverage, quantitative $\ell^2$ converse & finite populations "
                r"(coverage/converse); Gaussian tap noise; $L\ge1$ at $\delta=0$ & the extended confidence range "
                r"in~(iii)\\", 1, who)
    # full register (Technical Appendix)
    tech = _sub(tech, r"quantitative $\ell^2$ converse (" + _tt('p1_parametric_converse_l2') + r") & finite populations "
                r"(duality/converse); Gaussian tap noise & topological Sion minimax over infinite weak*-compact Radon "
                r"measure spaces\\",
                r"quantitative $\ell^2$ converse (" + _tt('p1_parametric_converse_l2') + r"); the duality formula "
                r"of~(iv) for all positive measures on $[0,\bar r]$ of mass at most $\bar W$: the minimax exchange "
                r"(Sion's theorem on the weak-$*$ compact set of pairs of measures), the maximum and the dual minimum "
                r"attained for $\delta>0$, and $\omega_L(0)=2\bar WE_L(g)$ for $L\ge1$ ("
                + _names('exists_maximin_ge', 'norm_constraint_duality', 'weak_duality', 'strong_duality',
                         'modulus_isGreatest', 'dual_min_attained', 'modulus_eq_min', 'thm_questions_iv',
                         'thm_questions_iv_inf', 'iInf_posRange_eq', 'thm_questions_iv_zero')
                + r") & finite populations (coverage/converse); Gaussian tap noise; $L\ge1$ at $\delta=0$ & the "
                r"extended confidence range in~(iii)\\", 1, who)
    # table of further machine-checked steps (Technical Appendix)
    tech = _sub(tech, r"(" + _tt('impossible_divergence') + r") & topological Sion minimax over infinite weak*-compact "
                r"Radon measure spaces (Table~\ref{S-tab:claims})\\",
                r"(" + _tt('impossible_divergence') + r"); the duality formula of~(iv) for all positive measures on "
                r"$[0,\bar r]$ (" + _names('thm_questions_iv', 'thm_questions_iv_zero') + r") & the extended "
                r"confidence range in~(iii) (Table~\ref{S-tab:claims})\\", 1, who)
    return supp, tech


# ------------------------------------------------------------------ Revision 70: Proposition S11.2(i) ---
def rev70(supp, tech):
    who = 'rev70'
    tech = _sub(tech, _tt('S11_2_i_lowStakes') + r", " + _tt('S11_2_i_theMinimizer'),
                _tt('S11_2_i_lowStakes') + r", " + _tt('S11_2_i_lowStakes_twoSided') + r", "
                + _tt('twoSided_lowStakes') + r", " + _tt('S11_2_i_theMinimizer'), 1, who)
    tech = _sub(tech, r"finitely supported mixed strategies, as stated; low stakes for the one-sided test at a fixed "
                r"$\alpha$, as stated & ---\\",
                r"finitely supported mixed strategies, as stated; low stakes at a fixed $\alpha$, for both tests, as "
                r"stated & ---\\", 1, who)
    return supp, tech


# ------------------------------------------------------------------ Revision 71: Lemma S7.2 ---
def rev71(supp, tech):
    who = 'rev71'
    tech = _sub(tech, _tt('nongauss_passive_hard_pair_length') + r") & the initial state common and observed; "
                r"stability index $|a|+|\kappa|\,\|k\|_1<1$; a binomial-grid hard pair & the same transfer for the "
                r"other passive bounds, each from its kernel gap\\",
                _tt('nongauss_passive_hard_pair_length') + r"); the same bound and record length for every two "
                r"populations, with any numbers of groups, whose rescaled moments agree below an order $J$ (record "
                r"length of order $(\Delta\eta)^{-2J}$), which covers the three parts of Theorem~\ref{S-prop:passive}, "
                r"and for the pair of its part~(ii) by name, with record length of order "
                r"$\tau^{-2}(\Delta\eta)^{-6}$ ("
                + _names('nongauss_passive_moment_matched', 'nongauss_passive_moment_matched_length',
                         'nongauss_passive_tau_pair', 'nongauss_passive_tau_pair_length')
                + r") & the initial state common and observed; stability index $|a|+|\kappa|\,\|k\|_1<1$; a "
                r"binomial-grid hard pair & for passive bounds of other results, the substitution of each bound's "
                r"own order and moment gap into the general statement\\", 1, who)
    return supp, tech


# ------------------------------------------------------------------ Revision 72: Theorem S5.3(i) ---
def rev72(supp, tech):
    who = 'rev72'
    supp = _sub(supp, r"the price-only recovery bound & Gaussian noise on joint/reset records; a binomial-grid hard "
                r"pair & composing the bounds into the ratio; the limit theorems of Prop.~\ref{prop:tagged} (not used "
                r"here)\\",
                r"the price-only recovery bound; for the weights, part~(i): a price-only procedure that recovers them "
                r"from $C(\Delta\eta)^{-(4K-2)}$ experiments, and the two-sided ratio "
                r"$N_p/N_t\asymp(\Delta\eta)^{-(4K-2)}$ of the least counts & Gaussian noise on joint/reset records; "
                r"a binomial-grid hard pair; in the two-sided ratio, one tagged observation of each class's first "
                r"flow & (ii): the matching price-only upper bound for the rates\\", 1, who)
    tech = _sub(tech, r"the price-only bound for every procedure that recovers the weights ("
                + _tt('price_only_recovery_lower') + r") & Gaussian noise on joint/reset records; a binomial-grid "
                r"hard pair & composing the upper bounds into the two-sided ratio; in "
                r"Prop.~\ref{S-prop:tagged} (not used by the theorem), the limit theorems for stationary records\\",
                r"the price-only bound for every procedure that recovers the weights ("
                + _tt('price_only_recovery_lower') + r"); for the weights, part~(i): the lower bound for procedures "
                r"that need not be measurable, a price-only procedure that recovers the weights once "
                r"$N\ge C\sigma^2\log(2K/\alpha)(\Delta\eta)^{-(4K-2)}$, the least counts $N_p$ and $N_t$, and the "
                r"two-sided ratio, on a class that is shown to exist ("
                + _names('price_only_any_lower', 'price_only_recovers', 'thm_discvalue_i_price_two_sided',
                         'tagged_recovers_rf', 'minTaggedCountRF_spec', 'thm_discvalue_i_ratio',
                         'ratio_hypotheses_hold')
                + r"); in Prop.~\ref{S-prop:tagged}, the finite-sample bound~(c) ("
                + _names('prop_tagged_finite_sample', 'prop_tagged_finite_sample_explicit')
                + r") & Gaussian noise on joint/reset records; a binomial-grid hard pair; in the two-sided ratio, "
                r"one tagged observation of each class's first flow & (ii): the matching price-only upper bound for "
                r"the rates; in Prop.~\ref{S-prop:tagged}, the limiting law~(a), which rests on two quoted limit "
                r"theorems\\", 1, who)
    tech = _sub(tech, r"Theorem~\ref{S-thm:discvalue} & tagged coordinates determine weight and memory ("
                + _tt('tagged_inversion') + r") & composing the upper bounds into the two-sided ratio "
                r"(Table~\ref{S-tab:claims})\\",
                r"Theorem~\ref{S-thm:discvalue} & tagged coordinates determine weight and memory ("
                + _tt('tagged_inversion') + r"); for the weights, a price-only procedure and the two-sided ratio ("
                + _names('price_only_recovers', 'thm_discvalue_i_ratio') + r") & (ii): the matching price-only upper "
                r"bound for the rates (Table~\ref{S-tab:claims})\\", 1, who)
    return supp, tech


# ------------------------------------------------------------------ Revision 73: Proposition S5.2 ---
PROP_C = (
    r"Three conclusions are distinct: (a) for each admissible economy, $\hat\beta_i$ has the stated limiting normal "
    r"law; (b) on a uniformly stable family with stationary price variance at least $\gamma_{\min}>0$ and merged "
    r"weights at least $w_{\min}>0$, the limiting covariance $V_i$ is bounded by a constant that does not depend on "
    r"$|r_i-r_j|$; (c) at every sample size, conditionally on the price path $x_0,\dots,x_T$, let "
    r"$M_T=\sum_{t=1}^T(x_{t-1}^2+x_t^2)$, $A_1=\sum_{t=1}^Tx_{t-1}u_{i,t-1}$, $A_2=\sum_{t=1}^Tx_tu_{i,t-1}$ and "
    r"$\bar D_T=A_1\sum_{t=1}^Tx_t^2-A_2\sum_{t=1}^Tx_{t-1}x_t$, the determinant of the instrument matrix without "
    r"reporting noise, and for $\eta\in(0,1)$ put $\lambda_\eta=2\sigma_f(M_T/\eta)^{1/2}$. If $\bar D_T\ne0$ and "
    r"$4\lambda_\eta M_T\le|\bar D_T|$, then with probability at least $1-\eta$ the estimator computed from "
    r"$\tilde u_{i,0},\dots,\tilde u_{i,T}$ is defined and"
    "\n"
    r"\begin{equation}\label{eq:ivfinite}" "\n"
    r"|\hat r_i-r_i|\le\frac{4(1+r_i)\lambda_\eta M_T}{|\bar D_T|},\qquad "
    r"|\hat w_i-w_i|\le\frac{2(1+r_i)\lambda_\eta\bigl(|A_1|+|A_2|+2\lambda_\eta\bigr)}{|\bar D_T|}." "\n"
    r"\end{equation}" "\n"
    r"Statement (a) rests on two classical limit theorems, which are quoted. Statement (b) bounds the limit; it is not "
    r"a central limit theorem that holds uniformly over the family. Statement (c) uses no limit theorem and no "
    r"Gaussian assumption: it needs only that the reporting noise has second moment $\sigma_f^2$, is uncorrelated "
    r"across dates and is independent of the price path. No quantity in \eqref{eq:ivfinite} involves another group's "
    r"memory rate except through the price path. Along a stationary path, by the ergodic theorem, $M_T/T$, $A_1/T$ "
    r"and $A_2/T$ converge and $\bar D_T/T^2\to\det\Sigma_i>0$, so the condition holds for large $T$ and both bounds "
    r"are of order $(\eta T)^{-1/2}$.")

PROOF_C = (
    r" For (c), fix the price path and write $S_{12}=\sum_{t=1}^Tx_{t-1}x_t$, $S_{22}=\sum_{t=1}^Tx_t^2$, "
    r"$n_1=\sum_tx_{t-1}\varepsilon_{i,t-1}$, $n_2=\sum_tx_t\varepsilon_{i,t-1}$, "
    r"$p_1=\sum_tx_{t-1}\varepsilon_{i,t}$ and $p_2=\sum_tx_t\varepsilon_{i,t}$. The sample instrument matrix is "
    r"$\bigl(\begin{smallmatrix}A_1+n_1&S_{12}\\A_2+n_2&S_{22}\end{smallmatrix}\bigr)$, and the right side of the "
    r"normal equations is this matrix applied to $(r_i,w_i)^\top$ plus $(p_1-r_in_1,\,p_2-r_in_2)^\top$. Each of the "
    r"four sums is linear in the noise with squared coefficients that sum to at most $M_T$, so its second moment is "
    r"at most $\sigma_f^2M_T$, and by Chebyshev's inequality it exceeds $\lambda_\eta$ in absolute value with "
    r"probability at most $\eta/4$. On the complementary event the determinant differs from $\bar D_T$ by at most "
    r"$2\lambda_\eta M_T\le|\bar D_T|/2$, because $|S_{12}|\le M_T$ and $S_{22}\le M_T$, and Cramer's rule gives "
    r"\eqref{eq:ivfinite}.")


def rev73(supp, tech):
    who = 'rev73'
    supp = _sub(supp, r"Two conclusions are distinct: (a) for each admissible economy, $\hat\beta_i$ has the stated "
                r"limiting normal law; (b) on a uniformly stable family with stationary price variance at least "
                r"$\gamma_{\min}>0$ and merged weights at least $w_{\min}>0$, the limiting covariance $V_i$ is bounded "
                r"by a constant that does not depend on $|r_i-r_j|$. Statement (b) bounds the limit; it is not a "
                r"central limit theorem that holds uniformly over the family.", PROP_C, 1, who)
    supp = _sub(supp, r"\paragraph{Machine check.} Three pieces are machine-checked: the finite-sample "
                r"reset-experiment version,",
                r"\paragraph{Machine check.} Four pieces are machine-checked: statement (c), for every price path "
                r"and every sample size (" + _names('prop_tagged_finite_sample', 'prop_tagged_finite_sample_explicit')
                + r"); the finite-sample reset-experiment version,", 1, who)
    supp = _sub(supp, r"The stationary law of large numbers and the central limit theorem behind (a) are not "
                r"machine-checked.",
                r"Statement (a) rests on the ergodic theorem for stationary sequences and a martingale central limit "
                r"theorem, which are quoted and are not machine-checked; so does the order $(\eta T)^{-1/2}$ of the "
                r"bounds in (c) along a stationary path.", 1, who)
    supp = _sub(supp, r"we get $\det\Sigma_i\ge w_{\min}(1-\bar\lambda^2)\gamma_x(0)^2>0$ and $\|\Omega_i\|$ is "
                r"bounded, uniformly in the spacing.",
                r"we get $\det\Sigma_i\ge w_{\min}(1-\bar\lambda^2)\gamma_x(0)^2>0$ and $\|\Omega_i\|$ is "
                r"bounded, uniformly in the spacing." + PROOF_C, 1, who)
    # Corollary S8.2(i)
    supp = _sub(supp, r"So Proposition~\ref{prop:tagged} applies: tagged flow identifies each group's $(r_i,w_i)$, "
                r"with a limiting covariance that has no singularity as rates collide.",
                r"So Proposition~\ref{prop:tagged} applies: tagged flow identifies each group's $(r_i,w_i)$, "
                r"with a limiting covariance that has no singularity as rates collide, and with the finite-sample "
                r"bound of its statement~(c), read with the price series shifted by one date.", 1, who)
    tech = _sub(tech, r"& the stationary-record CLT of Prop.~\ref{S-prop:tagged}; in~(ii), the matching upper bounds "
                r"on the ratio\\",
                r"& in~(i), the limiting law of Prop.~\ref{S-prop:tagged}(a), which rests on two quoted limit "
                r"theorems; in~(ii), the matching upper bounds on the ratio\\", 1, who)
    return supp, tech


# ------------------------------------------------------------------ the Brownian-motion description of h ---
KAKUTANI_MAIN = (r"\item Kakutani, S., 1944. Two-dimensional Brownian motion and harmonic functions. "
                 r"\emph{Proceedings of the Imperial Academy} 20(10), 706--714.")


def brownian(main):
    who = 'brownian'
    main = _sub(main, r"Let $h(z)$ be the probability that a planar Brownian motion started at $z$ reaches the unit "
                r"circle before it reaches the segment $[0, \bar r]$. Equivalently, $h(z)$ is the harmonic measure of "
                r"the unit circle at $z$ in the slit disk $\{|w| < 1\} \setminus [0, \bar r]$.",
                r"Let $h(z)$ be the harmonic measure of the unit circle at $z$ in the slit disk "
                r"$\{|w| < 1\} \setminus [0, \bar r]$: the unique bounded harmonic function on the slit disk with "
                r"boundary limit $1$ at every point of the circle and $0$ at every point of the slit. By a classical "
                r"theorem (Kakutani, 1944), $h(z)$ is the probability that a planar Brownian motion started at $z$ "
                r"reaches the unit circle before it reaches the segment $[0, \bar r]$.", 1, who)
    main = _sub(main, r"In these checks $h$ is defined as the unique bounded harmonic function on the slit disk with "
                r"boundary limit $1$ at every point of the circle and $0$ at every point of the slit. Lean proves "
                r"that this function exists,",
                r"In these checks $h$ is defined by that boundary-value problem. Lean proves that this function "
                r"exists,", 1, who)
    main = _sub(main, r"The equivalence of that definition with the Brownian-motion description above is classical and "
                r"is not formalized.",
                r"The Brownian-motion description is Kakutani's theorem, which is quoted and not formalized; no proof "
                r"here uses it.", 1, who)
    main = _sub(main, r"\item Khandani, A.E., Lo, A.W., 2011.", KAKUTANI_MAIN + "\n\n" + r"\item Khandani, A.E., Lo, A.W., 2011.",
                1, who)
    return main


# ------------------------------------------------------------------ archive table lean_mapping_table.tex ---
MAPPING_OLD_51 = (r"each with a correspondence note) & the limit theorems for stationary records in Proposition "
                  r"S5.2; the matching upper bounds in Corollary S8.2(ii)\\")
MAPPING_NEW_51 = (r"each with a correspondence note) & the limiting normal law of Proposition S5.2(a), which rests on "
                  r"two quoted limit theorems; the matching upper bounds in Corollary S8.2(ii)\\")
MAPPING_OLD_62 = r"each with a correspondence note) & in Lemma S7.2, the same transfer for the other passive bounds\\"
MAPPING_NEW_62 = r"each with a correspondence note) & ---\\"
MAPPING_ROW_68 = (
    r"""Revisions 68--73 (3 December 2026) & Theorem S10.1(iv), the duality formula for all positive measures on """
    r"""$[0,\bar r]$, with the minimax exchange from Mathlib's Sion theorem (68, 69); Proposition S11.2(i), low """
    r"""stakes for the two-sided test (70); Lemma S7.2, the transfer for every moment-matched pair and the pair of """
    r"""Theorem S7.1(ii) (71); Theorem S5.3(i), a price-only procedure for the weights and the two-sided ratio of """
    r"""the least counts (72); Proposition S5.2(c), a finite-sample bound for the tagged estimator (73) """
    r"""(\nolinkurl{PublicationRevision68.lean}--\nolinkurl{PublicationRevision73.lean}, each with a """
    r"""correspondence note) & Theorem S5.3(ii), the matching price-only upper bound for the rates; in Lemma S7.2, """
    r"""the substitution for passive bounds of other results; the extended confidence range in Theorem """
    r"""S10.1(iii)\\""")


def mapping_table():
    """The archive table lean_mapping_table.tex (rewritten on every build by the earlier passes)."""
    p = Path(__file__).with_name('lean_mapping_table.tex')
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if (t.count(MAPPING_OLD_51) != 1 or t.count(MAPPING_OLD_62) != 1 or 'Revisions 68' in t or t.count(end) != 1):
        raise SystemExit('lean_1203e [mapping_table]: unexpected state of lean_mapping_table.tex')
    t = t.replace(MAPPING_OLD_51, MAPPING_NEW_51).replace(MAPPING_OLD_62, MAPPING_NEW_62)
    p.write_text(t.replace(end, MAPPING_ROW_68 + '\n' + end))


def apply(main, supp, tech, write_table=True):
    for block in (rev68_69, rev70, rev71, rev72, rev73):
        supp, tech = block(supp, tech)
    main = brownian(main)
    if write_table:
        mapping_table()
    return main, supp, tech
