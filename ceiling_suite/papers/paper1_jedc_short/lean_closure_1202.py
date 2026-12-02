"""Pass of 2 December 2026: wording that matches what Lean Revisions 46-49 prove.

Applies the 49 changes of the independent check of Revisions 46-49 (leanbuild/fresh/manuscript_changes_1202.md,
items 1-49; items 10 and 39 have two parts) to the main text, the Online Supplement, the Technical Appendix and the
archive table lean_mapping_table.tex. The anonymous copies are made from the main text and the supplement by
anonymize_1129 after this pass, so they carry the same changes.

* Revision 46: the slit map is onto, and h, the elliptic formula, equals the harmonic measure of the unit circle in
  the slit disk, defined by the Dirichlet problem (Theorem 7.4, Supplement S18; items 1-10, 40, 41, 47).
* Revision 47: the exact Chernoff exponent of the minimax error, and bounds uniform in tau for prop:passive(ii)
  (items 11-17, 37, 38, 45).
* Revision 48: the decision in Theorem 7.1(ii) at a fixed margin, the log-confidence version, Theorem 7.5(iii) from
  passive records (items 18-27, 39, 42, 46, 48).
* Revision 49: every finitely supported equilibrium randomizes monitoring, existence when the smallest positive
  monitoring level is the cheapest, the counterexample for a cost that jumps up, uniqueness of the group's minimizer
  under high stakes (items 28-34, 43, 44, 49).
* Items 35 and 36 correct general statements that the four revisions make stale.

Three items remove overstatements: 29 (the Limits paragraph asserted that an equilibrium exists), 18 (Theorem 7.1(ii)
claimed the decision without a margin) and 11 (prop:passive(ii) gave I >= c tau^2 (Delta eta)^6 with c free of tau,
which bound (1) of passive_tau_pair_uniform refutes near tau = q/2).

Items 6-9 are shortened from the changes file's wording (same content; item 9 leaves the declaration names to the full
claims register), and SUPP_CAP and breakable_names tighten existing Lean-scope wording and the typesetting of the two
Lean tables, so that the Online Supplement stays within its 93-page cap.

TECH_CITED adds to the full claims register the further declarations that the check names for the new statements, so
that each of them is cited and its statement is printed in the companion document (lean_statements.py collects the
names from the registers).

Every old string must occur exactly once at the point where it is replaced; otherwise the build stops.
Numbering in the comments: 6.1 = n:cost, 6.2 = n:passiveupper, 7.1 = n:separation, 7.4 = n:exactrate,
7.5 = n:pilot, 7.7 = n:crowding.
"""
import re
from pathlib import Path

from lean_closure_1201 import tt

HERE = Path(__file__).resolve().parent


def _rep(t, old, new, item):
    n = t.count(old)
    if n != 1:
        raise SystemExit(f'lean_closure_1202: item {item}: expected 1 occurrence, found {n}: {old[:90]!r}')
    return t.replace(old, new)


def _apply(t, items):
    for item, old, new in items:
        t = _rep(t, old, new, item)
    return t


# -------------------------------------------------------------------------------------- main text ---

MAIN = [
    # 1: Thm 7.4, paragraph after the theorem: h equals the harmonic measure (Rev. 46)
    ('1',
     r"""The identification of $h$ with harmonic measure is proved on paper.""",
     r"""Lean also proves that on $(\bar r,1)$ the elliptic formula equals the harmonic measure of the unit circle in the slit disk, with harmonic measure defined as the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit (existence and uniqueness are machine-checked). The equivalence of that definition with the Brownian-motion description above is classical and is not formalized."""),
    # 18: Thm 7.1(ii): the decision needs a margin (overstatement removed: "hence to decide")
    ('18',
     r"""a record of that length up to a logarithm suffices to recover the composition to any fixed accuracy, and hence to decide.""",
     r"""a record of that length up to a logarithm suffices to recover the composition to any fixed accuracy and to decide, with both error probabilities at most $1/4$, for every ceiling at a fixed distance from the post-restriction budget (for the cutoff rule, also with every memory at a fixed multiple of $\Delta\eta$ from the cutoff); for halting the largest group this covers the hard pair, at the midpoint ceiling, whose distance from both budgets does not shrink with $\Delta\eta$."""),
    # 19: appendix proof of Thm 7.1(ii): the plug-in decision
    ('19',
     r"""The matching upper bound is Theorem~\ref{n:passiveupper}(ii).""",
     r"""The matching upper bound is Theorem~\ref{n:passiveupper}(ii). For the decision, use the plug-in rule: compute the post-restriction budget of the Prony estimate and compare it with $\bar s$. If every recovered memory offset and weight is within $e\le(1-\bar r)/2$ of the truth, each contribution $w_i/(1-r_i)$ moves by at most $\Lambda e$, with $\Lambda=2/(1-\bar r)+2\bar W/(1-\bar r)^2$. The post-halt budget therefore moves by at most $\kappa(K+1)\Lambda e$ (the maximum is $1$-Lipschitz). When every memory is farther than $\Delta\eta\, e$ from the cutoff, the post-cutoff budget moves by at most $\kappa K\Lambda e$. The decision is then correct whenever the true budget is farther than that from $\bar s$. This step is machine-checked, with probability $1-2\beta$ and record length $L+BL\beta^{-1}(\Delta\eta)^{-(4K-2)}$, $L\le A(1+\log(1/\Delta\eta))$, or with $\beta^{-1}$ replaced by $\{1+\log(2(L^2+L)/\beta)\}^2$. On the hard pair for halting the largest group, the two post-halt budgets stay a fixed distance apart for small $\Delta\eta$, so the midpoint ceiling is decided at that length (machine-checked)."""),
    # 20: remark after Thm 6.2: sub-exponential tail and the log-confidence factor
    ('20',
     r"""Gaussian concentration for quadratic forms (Hanson--Wright) would replace it by a power of $\log(1/\beta)$.""",
     r"""A sub-exponential tail for Gaussian quadratic forms at the Frobenius scale (weaker than Hanson--Wright, and machine-checked) gives the displayed bound with probability at least $1-2(L^2+L)e^{-\ell}$ for every $\ell\ge0$, with $2\sqrt2/\sqrt{T\beta}$ replaced by $2(1+4\ell)/\sqrt T$ and the threshold by $8L(1+4\ell)\le m^2\sqrt T$. With $\ell=\log\{2(L^2+L)/\beta\}$, the record length for recovering and deciding in Theorem~\ref{n:separation}(ii) carries $\{1+\log(2(L^2+L)/\beta)\}^2$ instead of $\beta^{-1}$, at the price of a factor $(\log\log(1/\Delta\eta))^2$; parts (i) and (ii) as displayed keep $\beta^{-1}$."""),
    # 23: Thm 7.5(iii): also from passive records
    ('23',
     r"""\emph{Composition across the cut.} From tap records, on the compact classes""",
     r"""\emph{Composition across the cut.} From tap records, or from one passive record in each regime, on the compact classes"""),
    # 24: Thm 7.5(iii): the passive rate
    ('24',
     r"""each at the rate of Theorem~\ref{n:cost}(iii) for its own number of groups: the exponent""",
     r"""each at the rate of Theorem~\ref{n:cost}(iii) (from passive records, that of Theorem~\ref{n:passiveupper}(ii), with probability at least $1-4\beta$ and a factor $\beta^{-1}$ in the record length) for its own number of groups: the exponent"""),
    # 25: Thm 7.5(iii): the one-group clause is for tap records
    ('25',
     r"""With one group on each side of the cut and weights at least $w_{\min} > 0$,""",
     r"""From tap records, with one group on each side of the cut and weights at least $w_{\min} > 0$,"""),
    # 26: appendix proof of Thm 7.5(iii): passive records
    ('26',
     r"""whose taps are estimated with errors $O_P(\sigma N_1^{-1/2})$ and $O_P(\sigma (N_0^{-1/2} + N_1^{-1/2}))$.""",
     r"""whose taps are estimated with errors $O_P(\sigma N_1^{-1/2})$ and $O_P(\sigma (N_0^{-1/2} + N_1^{-1/2}))$. From one passive record in each regime, Theorem~\ref{n:passiveupper} bounds each record's tap error with probability $1-2\beta$, whatever the joint law of the two records; a union bound and the same deterministic step give probability $1-4\beta$ (machine-checked, with the pilot record the stationary record of the retained population)."""),
    # 28: Thm 7.7(iii): every equilibrium randomizes; existence under a cost condition
    ('28',
     r"""If it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, so any equilibrium randomizes monitoring (existence is not shown).""",
     r"""Under high stakes, if it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, and every equilibrium (in finitely supported mixed strategies) randomizes monitoring. If in addition the smallest positive monitoring level is the cheapest, as with binary monitoring, an equilibrium exists for large $N$: the supervisor monitors with probability strictly between $0$ and $1$, and the group mixes between crowding and separating. Without some such condition on the cost, an equilibrium need not exist."""),
    # 29: Limits paragraph (overstatement removed: it asserted existence)
    ('29',
     r"""high stakes give either Stackelberg collapse or mixed-strategy auditing""",
     r"""high stakes give Stackelberg collapse under commitment and, in the simultaneous game, randomized auditing in every equilibrium, with an equilibrium guaranteed when the smallest positive monitoring level is the cheapest"""),
    # 30: contributions: no implied existence
    ('30',
     r"""a supervisor that optimizes either stops monitoring or randomizes""",
     r"""a supervisor that optimizes either stops monitoring or, in any equilibrium of the simultaneous game, randomizes"""),
    # 35: title-page note: some asymptotic statements are machine-checked
    ('35',
     r"""Lean~4 formalizations check the deterministic steps and several finite-sample probability bounds; asymptotic steps are proved on paper (Table~\ref{S-tab:claims}).""",
     r"""Lean~4 formalizations check the deterministic steps, several finite-sample probability bounds and some asymptotic statements; the remaining asymptotic steps are proved on paper (Table~\ref{S-tab:claims})."""),
]

# ------------------------------------------------------------------------------ Online Supplement ---

SUPP = [
    # 2: S18 opening: definition of h by the Dirichlet problem
    ('2',
     r"""$h$ is the harmonic measure of the unit circle in $\Omega$, and for a finite signed measure""",
     r"""$h$ is the harmonic measure of the unit circle in $\Omega$, the unique bounded harmonic function on $\Omega$ with boundary limit $1$ at every point of the unit circle and $0$ at every point of the slit (classically, the probability that Brownian motion from $w$ leaves $\Omega$ through the circle), and for a finite signed measure"""),
    # 3: Lemma A statement
    ('3',
     r"""Lemma~A is machine-checked, with $h$ given by the elliptic formula below; the duality equality~\eqref{eq:exactdual} is proved on paper only.""",
     r"""Lemma~A is machine-checked, with $h$ given by the elliptic formula below, which Lean proves equal on $(\bar r,1)$ to the harmonic measure defined above; the duality equality~\eqref{eq:exactdual} is proved on paper only."""),
    # 4: Lemma A proof: 1 - h <= C(1 - |w|) on all of Omega
    ('4',
     r"""The function $h$ equals $1$ on the unit circle and extends harmonically across it by reflection, so $1 - h(w) \le C(1 - |w|)$ for $|w| \ge (1 + z)/2$;""",
     r"""The function $h$ equals $1$ on the unit circle and extends harmonically across it by reflection, so $1 - h(w) \le C(1 - |w|)$ for $|w| \ge (1 + z)/2$ (Lean proves this bound on all of $\Omega$ from the explicit conformal map; the comparison of $h_\rho$ with $h$ below is on paper);"""),
    # 5: Lemma B statement: non-real K on paper
    ('5',
     r"""For real compact $K \subset (\bar r, 1)$, with $h$ given by the elliptic formula below, Lemma~B is machine-checked.""",
     r"""For real compact $K \subset (\bar r, 1)$, with $h$ given by the elliptic formula below (equal there to the harmonic measure), Lemma~B is machine-checked; for non-real $K$ it is proved on paper only."""),
    # 6: Lemma B proof: the conformal map is onto; h = log(|Phi|/R)/log(1/R) on Omega (shortened from the changes file for the 93-page cap; same content)
    ('6',
     r"""Lean constructs $\Psi = \Phi^{-1}$ explicitly and proves injectivity and the boundary correspondence; surjectivity, and the identity for non-real $w$, are proved on paper only.""",
     r"""Lean constructs $\Psi = \Phi^{-1}$ explicitly and proves that it maps $\{R<|\zeta|<1\}$ bijectively onto $\Omega$, that $\Phi$ is holomorphic with $\Phi'\neq0$, $|\Phi|\to1$ at the unit circle and $|\Phi|\to R$ at the slit, and that $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$ at every $w\in\Omega$, real or not, for $h$ the harmonic measure of the Dirichlet problem (unique by a maximum principle proved in Lean). The analytic extension of $\Phi$ across the unit circle is proved on paper only; Lean uses instead that $\Psi$ is holomorphic on a larger annulus."""),
    # 7: after Lemma B: h > gamma for the harmonic measure (shortened from the changes file for the 93-page cap; same content)
    ('7',
     r"""the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus, for $z \in (\bar r, 1)$.""",
     r"""the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus, for $z \in (\bar r, 1)$ (machine-checked by a Phragm\'en--Lindel\"of argument on the explicit map)."""),
    # 8: elliptic-integral paragraph (shortened from the changes file for the 93-page cap; same content)
    ('8',
     r"""Lean takes $h$ to be this expression and proves it continuous, strictly increasing, in $(0,1)$, larger than $\gamma$, and equal to the annular coordinate of an explicit conformal map; its identification with the harmonic measure is proved on paper only.""",
     r"""Lean proves that this expression is continuous, strictly increasing, in $(0,1)$ and larger than $\gamma$, and that it equals $h$ on $(\bar r,1)$; existence and uniqueness of the solution of the Dirichlet problem are machine-checked, its Brownian-motion description is not."""),
    # 9: Table tab:newlean, Thm 7.4 row (shortened for the 93-page cap: the declaration names are in the full claims register, item 40)
    ('9',
     r"""Lemmas A and B for finite populations (Table~\ref{T-tab:claims_full}) & $h$ is the elliptic formula; its identification with harmonic measure is on paper; the duality equality~\eqref{eq:exactdual} \\""",
     r"""Lemmas A and B for finite populations, surjectivity of the conformal map, and $h$ equal to the harmonic measure (Dirichlet problem) on $(\bar r,1)$ (Table~\ref{T-tab:claims_full}) & equivalence of the Dirichlet and Brownian-motion definitions; Lemma~B for non-real $K$; the duality equality~\eqref{eq:exactdual} \\"""),
    # 10a: claims register tab:claims, Thm 7.4 row, Lean column
    ('10a',
     r"""the properties of $h$, including $h>\gamma$; the inversion, modulus, slit-distance, testing and root-error steps &""",
     r"""the properties of $h$, including $h>\gamma$; surjectivity of the conformal map; $h$ equals the harmonic measure (Dirichlet problem) on $(\bar r,1)$, and $h(w)=\log(|\Phi(w)|/R)/\log(1/R)$ on all of $\Omega$; the inversion, modulus, slit-distance, testing and root-error steps &"""),
    # 10b: claims register tab:claims, Thm 7.4 row, hypotheses and on-paper columns
    ('10b',
     r"""& $h$ is the elliptic formula; its identification with harmonic measure is on paper; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & identification of $h$ with harmonic measure; surjectivity of the conformal map; the duality equality~\eqref{eq:exactdual}; the numerical checks\\""",
     r"""& harmonic measure defined by the Dirichlet problem; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real $K$; the duality equality~\eqref{eq:exactdual}; the numerical checks\\"""),
    # 11: prop:passive(ii): tau-uniform two-sided bound (overstatement removed: c free of tau on (0,q/2))
    ('11',
     r"""$I=\Theta((\Delta\eta)^6)$ at fixed $\tau\ne0$ as $\Delta\eta\to0$, with $I\ge c\tau^2(\Delta\eta)^6$.""",
     r"""$c\,\tau^2(4p_-p_+)^2(\Delta\eta)^6\le I\le C\,\tau^2(4p_-p_+)^2(\Delta\eta)^6$, the upper bound for every $\Delta\eta$ and the lower bound once $\Delta\eta$ is below a threshold, with $c$, $C$ and the threshold independent of $\tau\in(0,q/2)$; in particular $I=\Theta(\tau^2(\Delta\eta)^6)$ uniformly for $\tau\le q/4$. The factor $(4p_-p_+)^2=(1-4\tau^2/q^2)^2$ cannot be dropped from the lower bound as $\tau\to q/2$."""),
    # 12: prop:passive: sample requirement uniform in tau
    ('12',
     r"""$T=\Omega((\Delta\eta)^{-6})$ (with constants depending on $\tau$)""",
     r"""$T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ (with a constant independent of $\tau\in(0,q/2)$)"""),
    # 13: prop:passive: exact Chernoff exponent of the minimax error (Rev. 47c)
    ('13',
     r"""and both errors decay at least at the Chernoff-information rate $C$, with $I/(2B(B+1)^2)\le C\le I$""",
     r"""and the minimax error $e_T^*$ (the smallest, over tests, of the larger of the two error probabilities) satisfies $-T^{-1}\log e_T^*\to C$, the Chernoff information (Chernoff's theorem): for every $\varepsilon>0$ and all large $T$, both errors of the likelihood-ratio test are at most $e^{-T(C-\varepsilon)}$ and every test has an error of at least $e^{-T(C+\varepsilon)}$, with $I/(2B(B+1)^2)\le C\le I$"""),
    # 14: prop:passive: uniformity in tau
    ('14',
     r"""In part (ii) $\tau$ is held fixed as $\Delta\eta\to0$.""",
     r"""In part (ii) the bounds are uniform in $\tau\in(0,q/2)$, the lower bound on $I$ in the form with the factor $(4p_-p_+)^2$."""),
    # 15: prop:passive: KL constant free of tau in (ii)
    ('15',
     r"""with $\varepsilon$ the leading moment gap ($\delta^2$, $\tau(\Delta\eta)^3$, $(\Delta\eta)^{2K-1}$); the lower bounds on $I$""",
     r"""with $\varepsilon$ the leading moment gap ($\delta^2$, $\tau(\Delta\eta)^3$, $(\Delta\eta)^{2K-1}$), and in part (ii) $C$ does not depend on $\tau$; the lower bounds on $I$"""),
    # 16: proof of prop:passive: tail uniform in tau
    ('16',
     r"""(in part (ii), fixed $\tau$)""",
     r"""(in part (ii) uniformly in $\tau$: every moment gap of the pair is at most $4\tau p_-p_+(\Delta\eta)^j$, so the tail is $O(\tau p_-p_+(\Delta\eta)^4)$)"""),
    # 17: proof of prop:passive: the converse
    ('17',
     r"""give the error exponents of the likelihood-ratio test, of the same order in the separation; that statement is pointwise in the pair.""",
     r"""give the error exponents of the likelihood-ratio test, of the same order in the separation. For the converse, whiten the pair to $\prod_i N(0,1)$ against $\prod_i N(0,v_i)$ and change measure through the tilted law $\prod_i N(0,v_i/\{(1-\lambda)v_i+\lambda\})$, at a grid value $\lambda\in(0,1)$ at which the tilted mean of the log-likelihood ratio is $o(T)$; every test then has an error of at least $\tfrac14\exp\{\Lambda_T(\lambda)-o(T)\}$, and $\Lambda_T(\lambda)/T\to-c(\lambda)\ge-C$. So $C$ is the exact exponent of the minimax error. That statement is pointwise in the pair."""),
    # 21: claims register tab:claims, Thm 7.1 row, Lean column
    ('21',
     r"""(ii) the lower bounds, and recovery of the composition from a record of length of order $\log(1/\Delta\eta)(\Delta\eta)^{-(4K-2)}$;""",
     r"""(ii) the lower bounds; recovery of the composition from a record of length of order $\log(1/\Delta\eta)(\Delta\eta)^{-(4K-2)}$; the plug-in decision for both rules at ceilings a fixed distance from the post-restriction budget (cutoff rule: memories a fixed multiple of $\Delta\eta$ from the cutoff), and on the hard pair for the largest-group halt;"""),
    # 22: claims register tab:claims, Thm 7.1 row, hypotheses and on-paper columns
    ('22',
     r"""(ii): a factor $\beta^{-1}$ in the record length; (iii): noise sub-Gaussian, independent across records and dates & (ii): the step from the recovered composition to the decision\\""",
     r"""(ii): a factor $\beta^{-1}$ in the record length, or $\{1+\log(2(L^2+L)/\beta)\}^2$ with $L\asymp\log(1/\Delta\eta)$; class centring and spacing known; fixed decision margins; the lower and upper bounds are stated for two Lean forms of the stationary record law; (iii): noise sub-Gaussian, independent across records and dates & (ii): a margin uniform in $\Delta\eta$ for the cutoff hard pair of Proposition~\ref{M-n:target}(iii)\\"""),
    # 27: claims register tab:claims, Thm 7.5 row
    ('27',
     r"""(iii) from tap records, one group per side and general group counts; (iv) the correction and the rate $(\log T)^{3/2}T^{-\gamma/2}$ & finite populations; Gaussian tap noise & ---\\""",
     r"""(iii) from tap records, one group per side and general group counts, and, for general group counts, from one passive record per regime; (iv) the correction and the rate $(\log T)^{3/2}T^{-\gamma/2}$ & finite populations; Gaussian tap noise; (iii) from passive records: probability $1-4\beta$, a factor $\beta^{-1}$ in the record length, the pilot record stationary for the retained population, each side's centring and spacing known & ---\\"""),
    # 31: prop:endogenous_supervisor(i): uniqueness under high stakes
    ('31',
     r"""Under high stakes $L(1 - \alpha) > k \delta_0^2$, the global minimizer for large $N$ obeys""",
     r"""Under high stakes $L(1 - \alpha) > k \delta_0^2$, the global minimizer is unique for large $N$ (uniformly over $\alpha\in[\alpha_{\min},\bar\alpha]$ when $L(1-\bar\alpha)>k\delta_0^2$) and obeys"""),
    # 32: prop:endogenous_supervisor(ii): randomization, existence, counterexample
    ('32',
     r"""In a simultaneous-move game with $V_{\mathrm{det}}(1 - \alpha_{\min}) > C(\alpha_{\min})$ ($V_{\mathrm{det}} > c_{\min}$), no pure-strategy Nash equilibrium exists for large $N$, so any equilibrium randomizes monitoring. Verified class tags""",
     r"""In a simultaneous-move game with $V_{\mathrm{det}}(1 - \alpha_{\min}) > C(\alpha_{\min})$ ($V_{\mathrm{det}} > c_{\min}$), no pure-strategy Nash equilibrium exists for large $N$, and in every mixed equilibrium (finitely supported; the group may also randomize) the supervisor's monitoring level is not degenerate. If moreover $C(\alpha_{\min})\le C(\alpha)$ on $[\alpha_{\min},\bar\alpha]$ (in particular with binary monitoring, $\alpha_{\min}=\bar\alpha$), then for large $N$ an equilibrium exists. In it the supervisor plays $\alpha_{\min}$ with probability $p^*\in(0,1)$ and $0$ otherwise, and the group mixes between a crowded distance and a strictly larger separated one, between which it is indifferent. Without such a condition existence can fail. Take $\alpha_{\min}<\bar\alpha$ and a cost that jumps up at $\alpha_{\min}$: $C(\alpha_{\min})=c_0+\gamma$ and $C(\alpha)=c_0+K(\alpha-\alpha_{\min})$ for $\alpha\in(\alpha_{\min},\bar\alpha]$, with $c_0,\gamma>0$, $c_0+\gamma<V_{\mathrm{det}}(1-\alpha_{\min})$ and $K=V_{\mathrm{det}}/\phi(z_{\alpha_{\min}/2})$ for the two-sided test. All the hypotheses above hold, yet for large $N$ there is no equilibrium in finitely supported mixed strategies. Verified class tags"""),
    # 33: proof of prop:endogenous_supervisor
    ('33',
     r"""hence no pure Nash equilibrium exists, and any equilibrium randomizes monitoring (existence is not shown).""",
     r"""hence no pure Nash equilibrium exists. The same comparison shows that any mixed equilibrium randomizes monitoring: against a point mass at $\alpha\ge\alpha_{\min}$ every best response of the group crowds and monitoring loses, and against a point mass at $0$ the group separates fully and $\alpha_{\min}$ pays. For existence when $C(\alpha_{\min})\le C(\alpha)$, let the supervisor play $\alpha_{\min}$ with probability $p$ and $0$ otherwise. The group then minimizes $f_p(\delta)=k(\delta_0-\delta)^2+Lp\,P_{\mathrm{d}}(\alpha_{\min},J(\delta))$, and the supervisor's gain from $\alpha_{\min}$ at $\delta$ is $G(\delta)=V_{\mathrm{det}}(P_{\mathrm{d}}(\alpha_{\min},J(\delta))-\alpha_{\min})-C(\alpha_{\min})$. The sets of $p\in[0,1]$ at which some minimizer of $f_p$ has $G\ge0$, respectively $G\le0$, are closed (projections of compact sets) and cover $[0,1]$. They contain $0$ and $1$ respectively, so by connectedness they meet at some $p^*$. For large $N$, $p^*\in(k\delta_0^2/(4L),1)$, and at $p^*$ there are a crowded minimizer $\delta_2$ with $G(\delta_2)\le-c_{\min}/2$ and a separated one $\delta_1>\delta_2$ with $G(\delta_1)\ge\{V_{\mathrm{det}}(1-\alpha_{\min})-C(\alpha_{\min})\}/2$. Putting weight $q=-G(\delta_2)/\{G(\delta_1)-G(\delta_2)\}\ge c_{\min}/(2V_{\mathrm{det}})$ on $\delta_1$ makes the supervisor indifferent between $0$ and $\alpha_{\min}$. The premium $P_{\mathrm{d}}(\alpha,\cdot)-\alpha$ grows in $\alpha$ at rate at most $\varepsilon$ at small signal, and the power grows at rate at most $\varepsilon$ at large signal, so a deviation to $\alpha\in(\alpha_{\min},\bar\alpha]$ changes the expected premium by at most $(\alpha-\alpha_{\min})(\varepsilon-q)\le0$. With $C(\alpha)\ge C(\alpha_{\min})$ the deviation does not pay. For the jump cost, the power is nondecreasing and $K/V_{\mathrm{det}}$-Lipschitz in $\alpha$, so against any group mixture the supervisor's payoff on $(\alpha_{\min},\bar\alpha]$ stays below its limit $F$ as $\alpha\downarrow\alpha_{\min}$, while $\alpha_{\min}$ itself pays $F-\gamma$. Every equilibrium therefore has the supervisor at $0$; the group then plays $\delta_0$, and $F>0$ for large $N$, a contradiction. These steps are machine-checked for finitely supported mixed strategies."""),
    # 34: Table tab:newlean, prop:endogenous_supervisor row
    ('34',
     r"""(\nolinkurl{PublicationRevision15.lean}; \nolinkurl{Paper1EndogenousSupervisor.lean}) & Neyman--Pearson lemma and the power envelope; an equilibrium in mixed strategies (not shown)\\""",
     r"""(\nolinkurl{PublicationRevision15.lean}; \nolinkurl{Paper1EndogenousSupervisor.lean}); for $\bar\alpha<1/2$ and both normal tests: no pure equilibrium, every finitely supported equilibrium randomizes monitoring, existence when $C(\alpha_{\min})\le C(\alpha)$ (binary monitoring included), the counterexample for a cost that jumps up at $\alpha_{\min}$, and uniqueness of the group's minimizer under high stakes (\nolinkurl{twoSided_simultaneous_game}, \nolinkurl{twoSided_mixed_equilibrium_binary}, \nolinkurl{jump_counterexample}, \nolinkurl{twoSided_theMinimizer}; \nolinkurl{PublicationRevision49.lean}) & Neyman--Pearson lemma and the power envelope; equilibria with infinite support; uniqueness of the minimizer under low stakes\\"""),
    # 36: verification paragraph: the revisions cited
    ('36',
     r"""among them the revisions that check Theorems~\ref{M-n:passiveupper}, \ref{M-n:exactrate} and~\ref{M-n:pilot};""",
     r"""among them the revisions that check Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation}, \ref{M-n:exactrate}, \ref{M-n:pilot} and~\ref{M-n:crowding}, Theorem~\ref{prop:passive} and Proposition~\ref{prop:endogenous_supervisor};"""),
]

# ----------------------------------------------------------------------------- Technical Appendix ---

TECH = [
    # 37: full claims register, Thm 6.1 row, prop:passive clause
    ('37',
     r"""Theorem~\ref{S-prop:passive}: divergence orders, $I\ge c\tau^2(\Delta\eta)^6$ in (ii), Stein exponent and $I/(2B(B+1)^2)\le C\le I$""",
     r"""Theorem~\ref{S-prop:passive}: divergence orders; in (ii) $c\tau^2(4p_-p_+)^2(\Delta\eta)^6\le I\le C\tau^2(4p_-p_+)^2(\Delta\eta)^6$ uniformly in $\tau$, the finite-record bound $\KL\le CT\tau^2(\Delta\eta)^6$ and $T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ uniformly in $\tau$ (\texttt{passive\_\allowbreak{}tau\_\allowbreak{}pair\_\allowbreak{}uniform}, \texttt{passive\_\allowbreak{}tau\_\allowbreak{}pair\_\allowbreak{}two\_\allowbreak{}sided}); Stein exponent, $I/(2B(B+1)^2)\le C\le I$, and Chernoff's theorem $-T^{-1}\log e_T^*\to C$ with the converse (\texttt{passive\_\allowbreak{}class\_\allowbreak{}chernoff\_\allowbreak{}exact}, \texttt{passive\_\allowbreak{}delta\_\allowbreak{}pair\_\allowbreak{}chernoff\_\allowbreak{}exact}, \texttt{passive\_\allowbreak{}tau\_\allowbreak{}pair\_\allowbreak{}chernoff\_\allowbreak{}exact})"""),
    # 38: full claims register, Thm 6.1 row, on-paper column
    ('38',
     r"""& the converse of the Chernoff bound (not claimed)\\""",
     r"""& the trade-off between the two error exponents, and uniformity of the exponents in the separation (not claimed)\\"""),
    # 39a: full claims register, Thm 7.1 row, hypotheses and on-paper columns (as item 22)
    ('39a',
     r"""(ii): a factor $\beta^{-1}$ in the record length; (iii): noise sub-Gaussian, independent across records and dates & (ii): the step from the recovered composition to the decision\\""",
     r"""(ii): a factor $\beta^{-1}$ in the record length, or $\{1+\log(2(L^2+L)/\beta)\}^2$ with $L\asymp\log(1/\Delta\eta)$; class centring and spacing known; fixed decision margins; the lower and upper bounds are stated for two Lean forms of the stationary record law; (iii): noise sub-Gaussian, independent across records and dates & (ii): a margin uniform in $\Delta\eta$ for the cutoff hard pair of Proposition~\ref{M-n:target}(iii)\\"""),
    # 39b: full claims register, Thm 7.1 row, the decision
    ('39b',
     r"""(\texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}upper\_\allowbreak{}log});""",
     r"""(\texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}upper\_\allowbreak{}log}), and the plug-in decision at fixed margins, on the hard pair for the largest-group halt, and with a $\log(1/\beta)$ confidence factor (\texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}decide}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}hard\_\allowbreak{}pair\_\allowbreak{}decides}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}decide\_\allowbreak{}logconf});"""),
    # 40: full claims register, Thm 7.4 row, Lean column
    ('40',
     r"""\texttt{hSlit\_\allowbreak{}Fr}); geometric inversion""",
     r"""\texttt{hSlit\_\allowbreak{}Fr}); the conformal map is onto and $h$ equals the harmonic measure (Dirichlet problem) on $(\bar r,1)$, with $h(w)=\log(|\Phi(w)|/R)/\log(1/R)$ on all of $\Omega$ (\texttt{slit\_\allowbreak{}map\_\allowbreak{}surjective}, \texttt{slitHarmonicMeasure\_\allowbreak{}existsUnique}, \texttt{slitHarmonicMeasure\_\allowbreak{}eq\_\allowbreak{}log\_\allowbreak{}conformal}, \texttt{slitHarmonicMeasure\_\allowbreak{}eq\_\allowbreak{}hSlit}); geometric inversion"""),
    # 41: full claims register, Thm 7.4 row, hypotheses and on-paper columns
    ('41',
     r"""& $h$ is the elliptic formula; its identification with harmonic measure is on paper; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & identification of $h$ with harmonic measure; surjectivity of the conformal map; the duality equality of Section~\ref{S-sec:exactrate}; the numerical checks\\""",
     r"""& harmonic measure defined by the Dirichlet problem; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure; Lemma~B for non-real $K$; the duality equality of Section~\ref{S-sec:exactrate}; the numerical checks\\"""),
    # 42: full claims register, Thm 7.5 row
    ('42',
     r"""(iii) general group counts from tap records (\texttt{thm\_\allowbreak{}7\_\allowbreak{}5\_\allowbreak{}iii\_\allowbreak{}general});""",
     r"""(iii) general group counts from tap records (\texttt{thm\_\allowbreak{}7\_\allowbreak{}5\_\allowbreak{}iii\_\allowbreak{}general}) and from one passive record per regime, with probability $1-4\beta$ and a factor $\beta^{-1}$ (\texttt{thm\_\allowbreak{}7\_\allowbreak{}5\_\allowbreak{}iii\_\allowbreak{}general\_\allowbreak{}passive});"""),
    # 43: full claims register, prop:endogenous_supervisor row, Lean column
    ('43',
     r"""the crowding rates for every best response, the Stackelberg collapse, and no pure-strategy equilibrium for large $N$""",
     r"""uniqueness of the best response under high stakes and its crowding rates, the Stackelberg collapse, no pure-strategy equilibrium for large $N$, randomized monitoring in every finitely supported equilibrium, existence when $C(\alpha_{\min})\le C(\alpha)$ (binary monitoring included), and a counterexample to existence for a cost that jumps up at $\alpha_{\min}$ (\texttt{twoSided\_\allowbreak{}theMinimizer}, \texttt{twoSided\_\allowbreak{}simultaneous\_\allowbreak{}game}, \texttt{twoSided\_\allowbreak{}mixed\_\allowbreak{}equilibrium\_\allowbreak{}binary}, \texttt{jump\_\allowbreak{}counterexample})"""),
    # 44: full claims register, prop:endogenous_supervisor row, on-paper column
    ('44',
     r"""& existence of an equilibrium in mixed strategies (not shown)\\""",
     r"""& equilibria with infinite support; uniqueness of the best response under low stakes\\"""),
]

# ----------------------------------------------------------- archive table lean_mapping_table.tex ---

MAPPING = [
    # 45: archive table, prop:passive row
    ('45',
     r"""The converse of the Chernoff bound (not claimed).""",
     r"""The converse of the Chernoff bound is checked in Revision 47 (\texttt{passive\_class\_chernoff\_exact}), with $\tau$-uniform bounds for (ii) (\texttt{passive\_tau\_pair\_uniform}, \texttt{passive\_tau\_pair\_two\_sided}); the trade-off between the two exponents is not claimed."""),
    # 46: archive table, Thm 7.1(ii) row (the space after the closing brace is dropped)
    ('46',
     r"""} (Revisions 34--45) & the step from the recovered composition to the decision\\""",
     r"""}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}decide}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}decide\_\allowbreak{}logconf}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}1\_\allowbreak{}ii\_\allowbreak{}hard\_\allowbreak{}pair\_\allowbreak{}decides} (Revisions 34--48) & a $\Delta\eta$-uniform margin for the cutoff hard pair\\"""),
    # 47: archive table, Thm 7.4 row
    ('47',
     r"""& $h$ is the elliptic formula; its identification with harmonic measure is on paper; the duality equality; surjectivity of the conformal map\\""",
     r"""& equivalence of the Dirichlet and Brownian-motion definitions of harmonic measure (Revision 46 proves surjectivity and $h=$ harmonic measure); the duality equality; Lemma~B for non-real $K$\\"""),
    # 48: archive table, Thm 7.5 row (the space after the closing brace is dropped)
    ('48',
     r"""} (Revisions 34--45) & (iii) from passive records (not claimed)\\""",
     r"""}, \texttt{thm\_\allowbreak{}7\_\allowbreak{}5\_\allowbreak{}iii\_\allowbreak{}general\_\allowbreak{}passive} (Revisions 34--48) & (iii) from passive records with a $\log(1/\beta)$ confidence factor\\"""),
    # 49: archive table, Thm 7.7(iii) row (the space after the closing brace is dropped)
    ('49',
     r"""} (Revisions 34--45) & existence of an equilibrium in mixed strategies (not shown)\\""",
     r"""}, \texttt{twoSided\_\allowbreak{}simultaneous\_\allowbreak{}game}, \texttt{twoSided\_\allowbreak{}mixed\_\allowbreak{}equilibrium\_\allowbreak{}binary}, \texttt{jump\_\allowbreak{}counterexample}, \texttt{twoSided\_\allowbreak{}theMinimizer} (Revisions 34--49) & existence for a general cost (false without a condition; counterexample checked); equilibria with infinite support\\"""),
]


# Further declarations named in the check (its "Lean:" lines) for statements made above, cited in the full claims
# register next to the ones the items cite.
TECH_CITED = [
    # Thm 6.1 row, prop:passive(ii): the moment-gap bound behind the tau-uniform tail (item 16)
    ('c37', tt('passive_tau_pair_uniform', 'passive_tau_pair_two_sided') + ')',
     tt('passive_tau_pair_uniform', 'passive_tau_pair_two_sided', 'tau_pair_moment_gap_le',
        'passive_class_bounds_of_moment_bound') + ')'),
    # Thm 6.1 row: Chernoff's theorem for continuous symbols (item 13)
    ('c37b', tt('passive_tau_pair_chernoff_exact') + ')',
     tt('passive_tau_pair_chernoff_exact', 'continuous_symbol_chernoff_exact') + ')'),
    # Thm 6.2 row: the sub-exponential tail of the remark after the theorem (item 20)
    ('c20', r'the displayed bound with probability $1-2\beta$ (' + tt('passive_record_rate') + ');',
     r'the displayed bound with probability $1-2\beta$ (' + tt('passive_record_rate') + r'), and with probability '
     r'$1-2(L^2+L)e^{-\ell}$ in the form of the remark after the theorem ('
     + tt('gaussian_quadratic_tail', 'passive_record_rate_exp') + ');'),
    # Thm 7.1 row: recovery with the log-confidence factor (item 20)
    ('c39', tt('thm_7_1_ii_decide_logconf') + ');',
     tt('thm_7_1_ii_decide_logconf') + '); recovery with the same factor (' + tt('thm_7_1_ii_upper_logconf') + ');'),
    # Thm 7.4 row: Dirichlet uniqueness, h > gamma and 1 - h <= C(1 - |w|) for the harmonic measure (items 4, 6, 7)
    ('c40', tt('slitHarmonicMeasure_eq_hSlit') + '); geometric inversion',
     tt('slitHarmonicMeasure_eq_hSlit') + r'), with uniqueness from a maximum principle ('
     + tt('harmonic_eqOn_of_tendsto') + r'), and $h>\gamma$ and $1-h(w)\le C(1-|w|)$ for the harmonic measure ('
     + tt('slitHarmonicMeasure_gt_gamma', 'slitHarmonicMeasure_one_sub_le') + '); geometric inversion'),
    # Thm 7.5 row: the other two passive statements (item 24)
    ('c42', tt('thm_7_5_iii_general_passive') + ');',
     tt('thm_7_5_iii_general_passive', 'thm_7_5_iii_passive_common_spacing', 'pilot_passive_composition') + ');'),
    # prop:endogenous_supervisor row: the general forms and the one-sided analogues (items 31-33); the two
    # parentheses of the row become one
    ('c43', tt('jump_counterexample') + ') (',
     tt('jump_counterexample', 'twoSided_existsUnique', 'twoSided_equilibrium_randomizes', 'twoSided_mixed_equilibrium',
        'twoSided_no_mixed_equilibrium_of_jump', 'oneSided_theMinimizer', 'oneSided_equilibrium_randomizes',
        'oneSided_mixed_equilibrium', 'oneSided_no_mixed_equilibrium_of_jump') + ', '),
]


# The items add about two pages to the Online Supplement, whose cap is 93 pages (test_jedc_audit_runner, check 38).
# Besides items 6-9 above, the following tighten existing Lean-scope wording and the typesetting of the two Lean
# tables; no statement about what is or is not machine-checked changes.
SUPP_CAP = [
    # the section opening said "The probabilistic steps are on paper", which the table itself contradicts
    ('s13', r"This section supplies the proof of Theorem~\ref{n:univ} and lists machine-checked steps. The deterministic steps of these results are machine-checked in Lean~4 against the same pinned Mathlib, with only Lean's three standard axioms. The probabilistic steps are on paper. Table~\ref{tab:newlean} gives the division.",
     r"This section supplies the proof of Theorem~\ref{n:univ}. Table~\ref{tab:newlean} lists, for it and the other results named there, what is machine-checked in Lean~4 and what is proved on paper only."),
    # verification paragraph: the first sentence describes the table that moved to the replication archive
    ('s20a', r"The table lists, for each main result, the Lean~4 declarations that check it and what is proved only on paper. The Lean project has",
     r"The Lean project has"),
    ('s20e', r"The tables also cite standalone modules that check results stated here,",
     r"The Lean tables also cite standalone modules that check results stated here,"),
    ('s20b', r"The modules still uncited are supporting lemmas of cited results (Pinsker's inequality for events, the Hammersley--Chapman--Robbins bound, Jackson's theorem, Prony steps) or arithmetic-only steps that are not used to credit any result.",
     r"Uncited modules hold supporting lemmas of cited results (Pinsker's inequality for events, the Hammersley--Chapman--Robbins bound, Jackson's theorem, Prony steps) or arithmetic steps that credit no result."),
    ('s20c', r"passed, together with the axiom audit below; the build receipt, which records the SHA-256 hash of every source file, is in the replication archive. An axiom audit of every named declaration finds only Lean's three standard axioms (\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}).",
     r"passed, and an axiom audit of every named declaration finds only Lean's three standard axioms (\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}); the build receipt, with the SHA-256 hash of every source file, is in the replication archive."),
    ('s20d', r"A machine check confirms the formal statement, not that it matches the prose. The prose statements above say where the two differ.",
     r"A machine check confirms the formal statement, not that it matches the prose; the prose statements above say where the two differ."),
    # Table tab:newlean, rows of Theorems 7.3 and 7.1(iii): shorter descriptions, every declaration kept
    ('nl73', r"(i) the post-cut budget and $\phi_0 = 1 + \bar a - D$ (", r"(i) the post-cut budget and $\phi_0$ ("),
    ('nl73b', r"(iv) the reconstruction formula, the error of the lag sum, the omitted coefficients and the exponents (",
     r"(iv) the reconstruction, the lag-sum error, the omitted coefficients and the exponents ("),
    ('nl71', r"the reset response solves the renewal equation and is at most $\kappa\rho_0^{-t}$, the summed response is $\kappa/(1 - S)$, the tail and the depth, and the record count $N \ge 128 L v \log(2/\beta)/(\kappa^2\epsilon^2)$ for sub-Gaussian noise of variance proxy $v$, assembled into $P(|\hat S - S| > \epsilon) \le \beta$",
     r"the renewal equation for the reset response and its bound $\kappa\rho_0^{-t}$, the summed response $\kappa/(1 - S)$, the tail and the depth, and $P(|\hat S - S| > \epsilon) \le \beta$ from $N \ge 128 L v \log(2/\beta)/(\kappa^2\epsilon^2)$ records with sub-Gaussian noise of variance proxy $v$"),
    # column widths: the declaration column of tab:newlean and the Lean column of tab:claims are the tall ones
    ('w-newlean', r"\begin{longtable}{>{\raggedright\arraybackslash}p{0.17\textwidth}>{\raggedright\arraybackslash}p{0.44\textwidth}>{\raggedright\arraybackslash}p{0.29\textwidth}}" + "\n" + r"\caption{Machine-checked steps",
     r"\begin{longtable}{>{\raggedright\arraybackslash}p{0.17\textwidth}>{\raggedright\arraybackslash}p{0.47\textwidth}>{\raggedright\arraybackslash}p{0.26\textwidth}}" + "\n" + r"\caption{Machine-checked steps"),
    ('w-claims', r"\begin{longtable}{>{\raggedright\arraybackslash}p{0.14\textwidth}>{\raggedright\arraybackslash}p{0.29\textwidth}>{\raggedright\arraybackslash}p{0.21\textwidth}>{\raggedright\arraybackslash}p{0.22\textwidth}}" + "\n" + r"\caption{Claims register",
     r"\begin{longtable}{>{\raggedright\arraybackslash}p{0.115\textwidth}>{\raggedright\arraybackslash}p{0.315\textwidth}>{\raggedright\arraybackslash}p{0.21\textwidth}>{\raggedright\arraybackslash}p{0.22\textwidth}}" + "\n" + r"\caption{Claims register"),
]

# Declaration names that the audit (checks 49 and 72) looks for with plain underscores; they stay in \nolinkurl.
RAW_NAMES = {'geometric_acov_inversion', 'geometric_acov_truncation', 'joukowski_slit_distance', 'post_cut_root_error',
             'modulus_tradeoff', 'bretagnolle_huber_one_twelfth', 'p1_minimax_partial_tags_strict_unique'}


def breakable_names(doc):
    """In Table tab:newlean, set declaration names given by \\nolinkurl with break points after underscores, as the
    full claims register does (tt), so that long names do not leave short lines."""
    a = doc.index(r'\label{tab:newlean}')
    b = doc.index(r'\end{longtable}', a)

    def sub(m):
        n = m.group(1)
        return m.group(0) if n in RAW_NAMES or '_' not in n else tt(n)
    return doc[:a] + re.sub(r'\\nolinkurl\{([A-Za-z][\w\']*)\}', sub, doc[a:b]) + doc[b:]


def main_text(t):
    """Main text (make_short.build, after lean_closure_1201.main_text)."""
    return _apply(t, MAIN)


def supplement(doc):
    """Online Supplement, after lean_closure_1201.registers (which writes the rows and paragraphs changed here)."""
    return breakable_names(_apply(_apply(doc, SUPP), SUPP_CAP))


def technical(tech):
    """Technical Appendix: the full claims register."""
    return _apply(_apply(tech, TECH), TECH_CITED)


def mapping_table():
    """The archive table lean_mapping_table.tex, written by final_cut_1127 and changed by lean_closure_1201."""
    p = HERE / 'lean_mapping_table.tex'
    p.write_text(_apply(p.read_text(), MAPPING))


def registers(doc, tech):
    doc = supplement(doc)
    tech = technical(tech)
    mapping_table()
    return doc, tech
