"""Fifth revision pass: the findings of the blind panel's fourth round (5 December 2026).

Seven AI review passes (not independent review) read Paper1_SSRN.pdf, the Technical Appendix and the Lean files of
commit 99cae983 line by line; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND4.md. Applied by
master_1204.apply after panel4_1205.apply and before signoff_1204.apply. Every replacement is counted. Text that plan
tests compare with a module was edited in the module (thm74_audit_1204: rows of Table T6 and its counts; master_1204:
the verification note of Theorem 7.4).
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
EMP = HERE.parents[1] / 'p1_empirics'
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel5_1205 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        n = e[3] if len(e) > 3 else 1
        t = _r(t, old, new, f'{doc} {who}', n)
    return t


def tt(name):
    return r'\texttt{' + name.replace('_', r'\_\allowbreak{}') + '}'


# ---------------------------------------------------------------------------------------------- main text ----------
MAIN = [
    # R3-001, R4-001, R2-001: Theorem 7.4(ii) states the Lean margin kappa_p
    (r"with positive margins ($\mu, \nu, \delta_1, \mathfrak{m} > 0$, so that its pre-cut principal root is simple)",
     r"with positive margins $\mu, \nu, \delta_1, \mathfrak{m} > 0$ and, for some $\kappa_p > 0$, $F(x; 1) \ge "
     r"\kappa_p(x - D)$ on $[D, 1]$ (its pre-cut principal root is simple)", 'R3-001 7.4(ii)'),
    # R3-002, R2-005: the inputs of the estimator of Theorem 7.4(iii)
    (r"the class bounds $\mu$, $\delta_1$, $W_{\min}$ and $\bar W$, has",
     r"the class bounds $\mu$, $\delta_1$, $W_{\min}$, $\bar W$, $\mathfrak{m}$ and $\bar r$, has", 'R3-002 7.4(iii)'),
    # R3-004, R5-004: the printed estimator projects the root estimate onto the search interval, as the code and Lean do
    (r"$\hat D = 1 + \bar a - \hat\phi_0$, and,", r"$\hat D$ the projection of $1 + \bar a - \hat\phi_0$ onto "
     r"$[\max(D_{\min},\bar r)+\mu,1]$, and,", 'R3-004 estimator'),
    # R7-033
    (r"Keep the setting of Theorem~\ref{n:eqcut}(iv), fix $0<\beta<1$,",
     r"Keep the setting of Theorem~\ref{n:eqcut}(iv), with $0<\beta<1$ in place of $\beta \in (0, 1/3)$,", 'R7-033'),
    # R3-009, R2-002: Proposition 7.2(ii) for small spacing, with a uniform stability margin
    (r"\emph{Targeted halt.} Halting the largest group does not. For every $K \ge 2$, there exist two $K$-group economies",
     r"\emph{Targeted halt.} Halting the largest group (the largest activity $q_i = w_i/(1 - r_i)$, so the largest "
     r"contribution $\kappa q_i$ to $S$) does not. For every $K \ge 2$ and all small $\Delta\eta$, there "
     r"exist two $K$-group economies, stable with a margin uniform in $\Delta\eta$,", 'R3-009 7.2(ii)'),
]

# ---------------------------------------------------------------------------------------------- supplement ---------
REV79 = tt('price_rate_equilibrium_variance') + ' and ' + tt('price_record_exact_rate_equilibrium_variance')
SUPP = [
    # R3-003, R3-005
    (r"(ii): memory rates not all equal to $\bar r$; (i), and (iii) from prices: innovation variance in a known band",
     r"(ii): memory rates not all equal to $\bar r$, positive class margins $\mu, \nu, \delta_1, \kappa_p, \mathfrak{m}$; (i), and (iii) from prices: "
     r"innovation variance in a band, derived from its equilibrium value by " + REV79 + r"; Lemma~A: a conformal-map "
     r"certificate, supplied by " + tt('slitAnnulusCert_exists'), 'R3-003 S9 7.4'),
    # R3-007
    (r"(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & none (quoted values "
     r"certified by ball arithmetic)",
     r"(iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & (iii): the derivative "
     r"bound, which Lean takes as a hypothesis; quoted values certified by ball arithmetic", 'R3-007 S9 7.3'),
    # R3-006
    (r"lists the declarations behind each row of Table~\ref{tab:claims}, and",
     r"lists the declarations behind each row of Table~\ref{tab:claims} except Theorem~\ref{M-n:instruments}, whose "
     r"declarations are in Table~\ref{T-tab:newlean}, and", 'R3-006 S19'),
    # R3-008, R3-009
    (r"Thm.~\ref{M-n:thm_eqreduced} (at the principal roots, Prop.~\ref{prop:principalbarrier}, on paper only); "
     r"Prop.~\ref{T-n:interv}; Prop.~\ref{M-n:target};",
     r"Thm.~\ref{M-n:thm_eqreduced}, at a root common to the two economies of~(iv), whose Schur stability is "
     + tt('p1_eq_stability_K') + r"; Prop.~\ref{T-n:interv};", 'R3-008 S9 full'),
]

# ---------------------------------------------------------------------------------------------- appendix -----------
TECH = [
    # R3-003, R3-005
    (r"(ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band",
     r"(ii): memory rates not all equal to $\bar r$, positive class margins $\mu, \nu, \delta_1, \kappa_p, \mathfrak{m}$; (i) and (iii) from prices: "
     r"innovation variance in a band, derived from its equilibrium value (" + REV79 + r"); Lemma~A: a conformal-map "
     r"certificate (" + tt('slitAnnulusCert_exists') + r")", 'R3-003 T5 7.4'),
    # R3-007
    (tt('p1_eqcut_perturbation') + r") & (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and "
     r"$\Delta\eta$ small & none (quoted values certified by ball arithmetic)",
     tt('p1_eqcut_perturbation') + r") & (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and "
     r"$\Delta\eta$ small & (iii): the derivative bound, which Lean takes as a hypothesis; quoted values certified by "
     r"ball arithmetic", 'R3-007 T5 7.3'),
    (tt('thm_7_5_iv_power_rate') + r") & finite populations; Gaussian tap noise & ---",
     tt('thm_7_5_iv_power_rate') + r") & finite populations; Gaussian tap noise; (iii) from passive records: "
     r"probability $1-4\beta$, a factor $\beta^{-1}$ in the record length, the pilot record stationary for the retained "
     r"population, each side's centring and spacing known & ---", 'R3-007 T5 7.5'),
    # R3-006, R4-018
    (r"\caption{Claims register: for every main-text result and for Supplement Lemmas~\ref{S-lem:cm}--"
     r"\ref{S-lem:nongauss}, Corollary~\ref{S-cor:eqdisclosure} and Theorems~\ref{S-thm:rents}--\ref{S-thm:eqhalt},",
     r"\caption{Claims register: for every main-text result except Main Theorem~\ref{M-n:instruments} (whose "
     r"declarations are in Table~\ref{tab:newlean}) and for the supplement and appendix results named in its rows,",
     'R3-006 T5 caption'),
]


# ------------------------------------------------------------------- round 4, batch B: R1, R2 and register items -----
MAIN_B = [
    # 29 -> 32 declarations (R3-003: the register row now cites the Revision 79 declarations and the Lemma A certificate)
    (r"Lean~4 proves 29 declarations for it", r"Lean~4 proves 32 declarations for it", 'R3-003 count'),
    (r"compiled the 29 Lean declarations cited for it", r"compiled the 32 Lean declarations cited for it", 'R3-003 count AI'),
    # R2-002: a stability margin uniform in the spacing
    (r"a ceiling $\bar s \in (a, 1)$ in a positive, stable market.",
     r"a ceiling $\bar s \in (a, 1)$ in a positive market whose feedback budget is at most $1 - \mathfrak{m}$ for a "
     r"fixed $\mathfrak{m} > 0$ free of $\Delta\eta$; the constants $c$ and $C$ below depend on $\mathfrak{m}$.",
     'R2-002 setting 7.1'),
    # R2-017: the largest group is the most active one
    (r"halting the largest group, and halting every group",
     r"halting the largest group (largest activity $q_i = w_i/(1 - r_i)$), and halting every group", 'R2-017 7.1'),
    # R2-003
    (r"uniformly in $\epsilon > 0$, so the exponent is unchanged",
     r"uniformly in $0 < \epsilon \le \epsilon_0$ while the common persistence $a(\epsilon)$ stays positive, so the "
     r"exponent is unchanged", 'R2-003 6.3'),
    # R2-004: the hypotheses govern the budget claim of 7.5(iv)
    (r"It therefore estimates the post-restriction effective budget directly, by the sum of its autoregressive "
     r"coefficients, at the rate of Theorem~\ref{n:passiveupper}(i), whatever the composition.",
     r"Under the hypotheses of Theorem~\ref{n:eqcut}(iv) at both roots (effective budget at most $1 - \mathfrak{m}$, "
     r"$D' \ge \max(D_{\min}, \bar r) + \mu$), it therefore estimates the post-restriction effective budget directly, by "
     r"the sum of its autoregressive coefficients, at the rate of Theorem~\ref{n:passiveupper}(i), whatever the "
     r"composition.", 'R2-004 7.5(iv)'),
    # R2-006
    (r"A two-sided test, whose power rises linearly in $J$, slows crowding: $\delta^* \lesssim N^{-1/(n-1)}$.",
     r"A two-sided test, whose power rises linearly in $J$, slows crowding: $\delta^* \lesssim N^{-1/(n-1)}$ (under the "
     r"two-sided power envelope and stakes condition of Theorem~\ref{S-n:recordvalue}(ii)).",
     'R2-006 7.7(ii)'),
    # R2-009
    (r"it holds for causal rules smooth in a type parameter,",
     r"it holds for causal rules smooth in a type parameter whose $(2K-1)$th type-derivative has a uniformly bounded "
     r"second moment along the record,", 'R2-009 6.4'),
    # R2-019
    (r"one that also values the distortion it deters, at $v_c$ per unit, monitors",
     r"one that also values each unit of deterred distance $\delta_0 - \delta^*$ at $v_c$ monitors", 'R2-019 7.7'),
    # R2-018: a class's contribution is impact times activity
    (r"With one impact for all classes a class's contribution to the budget is that impact times its weight, so tags "
     r"also settle the halt;",
     r"With one impact for all classes a class's contribution to the budget is that impact times $w_i/(1 - r_i)$, and "
     r"tags recover $w_i$ and $r_i$ to fixed accuracy at a cost that does not grow as $\Delta\eta \to 0$, so tags also "
     r"settle the halt;", 'R2-018 7.1'),
    # R1-007: what equilibrium prices identify
    (r"is in one-to-one correspondence with the primitive merged measure $M$ among populations with memory rates below "
     r"$D$. Thus $M$ remains",
     r"is in one-to-one correspondence with the primitive merged measure $M$ among populations with memory rates below "
     r"$D$, and given the dealer primitives prices identify $D = 1 + \bar a - \phi_0$, $a^* = \bar a/D$ and "
     r"$\kappa^* = \kappa_-(D)/D$. Thus $M$ remains", 'R1-007 5.4(iii)'),
    # R1-013: the effective total weight, and the order of quantifiers
    (r"With the center $r_c$, the half-width $\Delta\eta$ and the total merged weight $W$ of Theorem~\ref{n:cost} below, "
     r"and under its uniform stability condition $a^* + \kappa^* W / (1 - r_c - \Delta\eta) < 1$,",
     r"Given $(a^*, \kappa^*)$, the center $r_c$, the half-width $\Delta\eta$ and an effective total weight "
     r"$\tilde W = \tilde M([0,1])$ as in Theorem~\ref{n:cost} below, under its uniform stability condition "
     r"$a^* + \kappa^* \tilde W / (1 - r_c - \Delta\eta) < 1$ and with $\sigma_F > \kappa^*\sigma_\xi$,",
     'R1-013 R1-005 5.4(iv)'),
    # R1-006, R1-012: when the common root is principal; the hypotheses of Proposition S16.1
    (r"The proof covers a root common to the two economies, which in the realization of Section~\ref{S-sec:eqcut} is the "
     r"lower root; Proposition~\ref{S-prop:principalbarrier} gives the same order at the two principal roots whenever "
     r"$\partial_D F$, the slope of the left side $F$ of~\eqref{eq:Fcut}, is bounded below there ($0.29$ and $0.28$ in "
     r"that realization).",
     r"The pair shares a root $D$. Because $F$ of~\eqref{eq:Fcut} (Section~\ref{sec:eqcutsec}) is strictly convex "
     r"(Theorem~\ref{S-thm:fragility}), $D$ is the principal root of both economies when $\partial_D F > 0$ there in "
     r"both, as in a realization of Section~\ref{S-sec:eqcut}; in the realization of that section with $\Delta\eta = "
     r"0.1$ it is the lower root, and Proposition~\ref{S-prop:principalbarrier} gives the same order for reset "
     r"experiments at the two principal roots under margins stated there.", 'R1-006 5.4'),
    # R1-014
    (r"receives strictly less information", r"receives no more information", 'R1-014'),
    # R1-015
    (r"We do not prove the equilibrium comparative statics of Theorem~\ref{n:eqcut} for raw-return feedback.",
     r"We prove Theorems~\ref{n:thm_inventory}, \ref{n:thm_eqreduced} and~\ref{n:eqcut} only for feedback on $x_t$.",
     'R1-015'),
    # R1-016
    (r"Feedback groups update on a public signal $s_t = \mathcal{S}_t(p_0, \dots, p_t)$",
     r"Feedback groups update on a public signal $s_t = \mathcal{S}_t(p_0, \dots, p_t; F_0, \dots, F_t)$, which may "
     r"also depend on exogenous public variables such as the fundamental,", 'R1-016'),
    # R1-025
    (r"compare noiseless probe responses (Section~\ref{S-sec:suff}).",
     r"compare noiseless probe responses (Section~\ref{S-sec:model} and Theorem~\ref{S-thm:merged}).", 'R1-025a'),
    (r"Together, Theorems~\ref{n:suff} and~\ref{n:ident} establish that the feedback kernel",
     r"Together, Theorems~\ref{n:suff} and~\ref{n:ident} establish that, in model~\eqref{eq:baseline}, the feedback kernel",
     'R1-025b'),
    # R1-010: the layoff executes at the next price
    (r"while passive off-market capital absorbs $(1 - \bar{a})H_{t-1}$ at the start of date $t$.",
     r"while passive off-market capital absorbs $(1 - \bar{a})H_{t-1}$ at the start of date $t$, at the price of that "
     r"date, so dealers bear the price risk of their whole inventory $H_t$.", 'R1-010'),
    # R1-011
    (r"and the stable branch of equilibria lies in $(\max(D_{\min}, \max_i r_i), 1]$.",
     r"(for positive weights), and equilibria lie in the admissible interval $(\max(D_{\min}, \max_i r_i), 1]$, which "
     r"can hold two roots; the principal root is the largest.", 'R1-011'),
]

SUPP_B = [
    # R2-007: define the rate bound and show that it vanishes
    (r"The premium $P_{\mathrm{d}}(\alpha,\cdot)-\alpha$ grows in $\alpha$ at rate at most $\varepsilon$ at small signal, "
     r"and the power grows at rate at most $\varepsilon$ at large signal, so a deviation to $\alpha\in(\alpha_{\min},"
     r"\bar\alpha]$ changes the expected premium by at most $(\alpha-\alpha_{\min})(\varepsilon-q)\le0$.",
     r"Write $s=\sqrt{2J}$, so that $P_{\mathrm{d}}(\alpha,J)=\Phi(s-z_\alpha)$ and $\partial_\alpha P_{\mathrm{d}}="
     r"\phi(s-z_\alpha)/\phi(z_\alpha)$. At an interior minimizer $\delta$ of $f_p$ the first-order condition is "
     r"$2c_{\mathrm{d}}(\delta_0-\delta)\delta=\tfrac n2\mathcal{L}p\,s\,\phi(s-z_{\alpha_{\min}})$. Along $N\to\infty$, a "
     r"minimizer with $s$ bounded away from $0$ and $\infty$ has $\delta\le(s^2/(2cN))^{1/n}\to0$, so the left side "
     r"tends to $0$ while the right side, with $p\ge p^*>c_{\mathrm{d}}\delta_0^2/(4\mathcal{L})$, stays bounded below; so "
     r"$s\to0$ or $s\to\infty$ (a minimizer at $\delta_0$ has $s\to\infty$). Because $G\to-C(\alpha_{\min})<0$ as "
     r"$s\to0$ and $G\to V_{\mathrm{det}}(1-\alpha_{\min})-C(\alpha_{\min})>0$ as $s\to\infty$, $J(\delta_2)\to0$ and "
     r"$J(\delta_1)\to\infty$. Let $\varepsilon_N=\sup_{\alpha\in[\alpha_{\min},\bar\alpha]}\max\{\partial_\alpha"
     r"(P_{\mathrm{d}}(\alpha,J(\delta_2))-\alpha),\,\partial_\alpha P_{\mathrm{d}}(\alpha,J(\delta_1))\}$. Since "
     r"$z_\alpha$ is bounded on $[\alpha_{\min},\bar\alpha]$, $\phi(s-z_\alpha)/\phi(z_\alpha)-1\to0$ as $s\to0$ and "
     r"$\phi(s-z_\alpha)/\phi(z_\alpha)\to0$ as $s\to\infty$, uniformly in $\alpha$, so $\varepsilon_N\to0$; take $N$ "
     r"so large that $\varepsilon_N\le c_{\min}/(2V_{\mathrm{det}})\le q$. A deviation to $\alpha\in(\alpha_{\min},"
     r"\bar\alpha]$ then changes the expected premium by at most $(\alpha-\alpha_{\min})\{q(\varepsilon_N-1)+(1-q)"
     r"\varepsilon_N\}=(\alpha-\alpha_{\min})(\varepsilon_N-q)\le0$.", 'R2-007 S11.2'),
    # R2-016
    (r"\le \eta \equiv \frac{2\bar W C_{2K-1}}{(2K-2)!}(2\Delta\eta)^{2K-1}.",
     r"\le \varepsilon_S \equiv \frac{2\bar W C_{2K-1}}{(2K-1)!}(2\Delta\eta)^{2K-1}.", 'R2-016 R1-018'),
    (r"so $e = \sup_J |F_A - F_B| \le \eta/(2A\sigma_\xi^2)$.",
     r"so $e = \sup_J |F_A - F_B| \le \varepsilon_S/(2A\sigma_\xi^2)$.", 'R1-018 eta2'),
    # R2-010
    (r"has $a_t\equiv1$ and sits on the boundary of part~(iii);",
     r"has $a_t\equiv1$, so $|g(r)|\sqrt{1-r}=(1-r)^{-1/2}$ is unbounded and $\Phi$ lies inside the region of part~(iii): "
     r"it is not certifiable without a memory bound;", 'R2-010 S10'),
    # R2-020, R1-023: the weights solve the matching equations; rate 0 is the eta = 1 limit
    (r"groups at $0$ and $0.93$ with weights $0.0621$ and $0.000323$ share $D",
     r"groups at $0$ (the limit $\eta_i = 1$) and $0.93$ with weights $0.062054$ and $0.00032288$, which solve the two "
     r"matching equations for $S_M(D)$ and $S_M(1)$, share $D", 'R2-020 S16(c)'),
    # R1-001, R7-025: the normalization of the response gaps
    (r"and the equilibrium impulse responses by $6.5\,d^3$, $7.6\,d^3$, $8.2\,d^3$ in $\ell^2$.",
     r"and the equilibrium responses of $x_t$ to a unit innovation by $6.5(\Delta\eta)^3$, $7.6(\Delta\eta)^3$, "
     r"$8.2(\Delta\eta)^3$ in $\ell^2$ (to a unit flow shock $\xi$, the normalization of the numerical checks of Theorem~\ref{thm:eqreduced}, by "
     r"$4.1(\Delta\eta)^3$, $4.9(\Delta\eta)^3$, $5.3(\Delta\eta)^3$).", 'R1-001 S16'),
    (r"Their equilibrium impulse responses differ in $\ell_2$ by $1.22\,d^3$, $1.25\,d^3$ and $1.29\,d^3$ at $d=0.1$, "
     r"$0.05$ and $0.025$.",
     r"Their equilibrium responses to a unit flow shock differ in $\ell_2$ by $1.22(\Delta\eta)^3$, $1.25(\Delta\eta)^3$ "
     r"and $1.29(\Delta\eta)^3$ at $\Delta\eta=0.1$, $0.05$ and $0.025$.", 'R1-001 S8'),
    # R1-002: undefined symbols in the solver checks
    (r"\item \emph{Fragility.} The maximum of $\Psi_w$ reproduces the bisection thresholds of the solver to $10^{-12}$ "
     r"($A^*=0.2547$, $0.1297$, $0.0677$, $0.0342$ at $w=0.02$, $0.05$, $0.1$, $0.2$).",
     r"\item \emph{Fragility.} For one group at memory $0.7$, the largest $A$ at which an equilibrium exists on the "
     r"admissible interval is $A^*=0.2547$, $0.1297$, $0.0677$, $0.0342$ at $w=0.02$, $0.05$, $0.1$, $0.2$ (bisection "
     r"on $A$, checked against the maximum over $D$ of the $A$ that solves the equilibrium condition, to $10^{-12}$); at "
     r"$A=0.26$ and $w=0.02$ no equilibrium exists there.", 'R1-002 a, R1-019'),
    (r"\item $w\,A^*=0.006875$ at $w=1$ and $0.0068764$ at $w=10$, against $\Phi^*=0.0068764$.",
     r"\item $w\,A^*=0.006875$ at $w=1$ and $0.0068764$ at $w=10$: the threshold falls like $1/w$ for large weights.",
     'R1-002 b'),
    (r"\item The exact threshold $A^*$ lies below the part (iv) bound in all 15 cases, at 28\% to 86\% of it.",
     r"\item The exact threshold $A^*$ lies below the bound $\Lambda_0 > 0$ of Theorem~\ref{thm:fragility} (the largest "
     r"$A$ with $D_{\min} < 1$) in all 15 cases, at 28\% to 86\% of it.", 'R1-002 c'),
    # R1-003: the second equilibrium of the one-group economy
    (r"and $\kappa=(1-D)(D-r)/w$. A scan over $D$ therefore finds all of them.",
     r"and $\kappa=(1-D)(D-r)/w$. A scan over $D$ therefore finds all of them. For one group at $0.7$ with weight "
     r"$0.02$ it finds two: the principal root of the table and a second at $D=0.8180$ ($\kappa=1.0738$, "
     r"$\partial_DF=-2.42$).", 'R1-003'),
    # R1-005: the constructed impact is the low-impact root
    (r"\item any $\sigma_F^2,\sigma_\xi^2>0$, with $A=\kappa^*D(1-a^*)/(\sigma_F^2+\kappa^{*2}\sigma_\xi^2)$;",
     r"\item any $\sigma_F^2,\sigma_\xi^2>0$ with $\sigma_F>\kappa^*\sigma_\xi$, with $A=\kappa^*D(1-a^*)/(\sigma_F^2+"
     r"\kappa^{*2}\sigma_\xi^2)$ (then $\kappa=\kappa^*D$ is the low-impact root $\kappa_-(D)$; for $\sigma_F<\kappa^*"
     r"\sigma_\xi$ it is $\kappa_+(D)$);", 'R1-005'),
    # R1-008
    (r"Its constants are evaluated at the effective parameters.",
     r"Its constants are evaluated at the effective parameters. Lower bounds transfer directly. Upper bounds that take "
     r"$(a,\kappa)$ as known need $(a^*,\kappa^*)$, which depend on $D$; given the primitives they are Lipschitz "
     r"functions of $D=1+\bar a-\phi_0$ on $D\ge D_{\min}+\mu$, so an estimate of $\phi_0$ supplies them.", 'R1-008'),
    # R1-009
    (r"The dealer optimality condition $x_t = \E_t[x_{t+1}] - A V H_t$ must hold identically in $(H_t, \{u_{i,t+1}\})$.",
     r"The dealer optimality condition $x_t = \E_t[x_{t+1}] - A V H_t$ must hold identically in $(H_t, \{u_{i,t+1}\})$; "
     r"with distinct rates and nonzero weights (merge equal rates and drop null groups) the state is reachable from the "
     r"single shock, so its stationary law is nondegenerate and coefficients can be matched.", 'R1-009'),
    # R1-017
    (r"gives $z_t=Jz_{t-1}+bv_t$, where,", r"gives $z_t=Jz_{t-1}+bv_t+(b/\kappa)\varepsilon_t$, where,", 'R1-017'),
    # R1-020
    (r"For a single group at $\bar\eta$ against the symmetric pair at $\bar\eta\pm\delta$ with the same total weight,",
     r"For a single group at $\bar\eta$ against the symmetric pair at $\bar\eta\pm\delta$ with equal activity weights "
     r"$q/2$ each (so the zeroth moments agree and the first moments differ by $q\delta^2$),", 'R1-020'),
    # R1-021
    (r"With the primitives of Theorem~\ref{thm:eqreduced}(iv) ($\bar a = 0.4$,",
     r"With the primitives of the realization in the numerical checks of Theorem~\ref{thm:eqreduced} ($\Delta\eta = 0.1$, "
     r"$\bar a = 0.4$,", 'R1-021 R2-013'),
    # R1-022
    (r"with the dealer primitives of Main Theorem~\ref{M-n:thm_eqreduced}, and let",
     r"with dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ such that $\Lambda_0 > 0$, and let", 'R1-022a'),
    (r"depend only on $(\nu, \delta_1, \mu, \mathfrak{m}, W_{\min}, \bar W, K, g)$ and the dealer primitives.",
     r"depend only on $(\nu, \delta_1, \mu, \mathfrak{m}, W_{\min}, \bar W, K, g, \bar r)$ and the dealer primitives.",
     'R1-022b'),
    # R1-024
    (r"The insider's profit $\sum_{t<T}(v-p_t)X_t$ and the dealer's inventory $-\sum_{t<T}Y_t$",
     r"The insider's profit $\sum_{t\le T}(v-p_t)X_t$ and the dealer's inventory $-\sum_{t\le T}Y_t$", 'R1-024'),
    # R1-019: Corollary S8.5(i) at fixed (a, kappa); the existence threshold made explicit
    (r"Halting group $i^*$ removes $\kappa q_{i^*}$ at fixed dealer capacity $A$:",
     r"At fixed $(a,\kappa)$, halting group $i^*$ removes $\kappa q_{i^*}$:", 'R1-019a'),
    (r"if halting a multi-strategy firm simultaneously removes dealer risk-bearing capacity ($\Delta A > 0$), endogenous "
     r"impact can jump past $\lambda_{\mathrm{crit}}$, destroying linear equilibrium existence post-halt.",
     r"if halting a multi-strategy firm also removes dealer risk-bearing capacity, so that the post-halt $A$ exceeds the "
     r"existence threshold $A^*$ of the post-halt population, no linear equilibrium exists on the admissible interval "
     r"after the halt (for one group at memory $0.7$ with weight $0.02$, $A^* = 0.2547$, and $A = 0.26$ has none).",
     'R1-019b'),
]

TECH_B = [
    # R4-005: Table T6 also cites supporting declarations; their axioms
    (r"names the 32 declarations of that row and prints the axioms each",
     r"names the 32 declarations of that row and prints the axioms each", 'R4-005 anchor'),
]


def _span_delta(t):
    """R2-008: in Theorems S13.1-S13.2 and Section S14 the spread is Delta; the bounds wrote Delta-eta."""
    a = t.index(r'\label{n:univ}')
    a = t.rfind(r'\begin{theorem}', 0, a)
    b = t.index(r'\section{Intervention loss')
    s = t[a:b]
    n = s.count(r'\Delta\eta')
    if n != 19:
        raise SystemExit(f'panel5_1205 [R2-008]: expected 19 Delta-eta in S13-S14, found {n}')
    s = s.replace(r'\Delta\eta', r'\Delta')
    s = _r(s, r'For center $\theta_c$, spread $\Delta$ and total weight $W$,',
           r'For center $\theta_c$, spread $\Delta$ (for exponential memory in the rate, $\Delta = \Delta\eta$) and total '
           r'weight $W$,', 'supp R2-008 note')
    STATS['supp R2-008'] = n
    return t[:a] + s + t[b:]


# ------------------------------------------------------------------- round 4, batch C: the appendix and the registers --
TECH_C = [
    # R4-002: what Lean proves for the quasi-orthogonal rules, and what is argued on paper
    (r"The counting step in part~(iii) of the lemma is machine-checked, with its parts (i) and (ii) and the finiteness of "
     r"the level sets as hypotheses.",
     r"The counting step in part~(iii) of the lemma is machine-checked, with its parts (i) and (ii) and the finiteness of "
     r"the level sets as hypotheses. Exactness of quasi-orthogonal rules and finiteness of the level sets of a rational "
     r"function are proved in Lean in general (" + tt('p1_quasi_orthog_quadrature_exact') + ", " +
     tt('p1_rational_level_set_finite') + r"); that this construction meets their hypotheses (orthogonality from the "
     r"Legendre recurrence; a weight function that is not constant) is argued on paper.", 'R4-002 T1'),
    (r"& quasi-orthogonal exactness, Legendre recurrence, finite level sets (this construction); the proposition, by "
     r"another construction: none\\",
     r"& that this construction meets the hypotheses of the general quasi-orthogonal exactness and level-set "
     r"finiteness theorems (Legendre recurrence; a nonconstant weight function); the proposition, by another "
     r"construction: none\\", 'R4-002 T4'),
    # R4-003: the targeted-halt declarations belong to Proposition 7.2(ii)
    (r"Prop.~\ref{M-n:target}(iii) & the largest weights cannot agree on a whole family",
     r"Prop.~\ref{M-n:target}(ii), Lemma~\ref{lem:everyK}(iii) & the largest weights cannot agree on a whole family",
     'R4-003 T4'),
    (r"; (iii) \texttt{p1\_\allowbreak{}largest\_\allowbreak{}weight\_\allowbreak{}not\_\allowbreak{}constant}",
     r"; (ii), Lemma~\ref{lem:everyK}(iii): \texttt{p1\_\allowbreak{}largest\_\allowbreak{}weight\_\allowbreak{}not\_"
     r"\allowbreak{}constant}", 'R4-003 T5'),
    # R3-010: names that are not unique are tied to their file
    (r"(\texttt{passive\_\allowbreak{}prony\_\allowbreak{}recovery}, \texttt{passive\_\allowbreak{}prony\_\allowbreak{}"
     r"record\_\allowbreak{}length})",
     r"(\texttt{passive\_\allowbreak{}prony\_\allowbreak{}recovery}, \texttt{passive\_\allowbreak{}prony\_\allowbreak{}"
     r"record\_\allowbreak{}length}, both in \nolinkurl{PublicationRevision40d.lean})", 'R3-010 prony'),
    (r"worst case (\texttt{perm\_sum\_const}, \texttt{perm\_average\_budget}, \texttt{perm\_average\_policy}, "
     r"\texttt{minimax\_uniform},",
     r"worst case (\texttt{perm\_sum\_const}, \texttt{perm\_average\_budget}, \texttt{perm\_average\_policy}, "
     r"\texttt{minimax\_uniform}, in \nolinkurl{PublicationRevision12.lean}, which repeats \nolinkurl{PublicationRevision10.lean},", 'R3-010 perm'),
    # R4-006: exact counts
    # R4-007, R4-008, R4-009: Table T3
    (r"Noise injection (2 tests) & real BTC noise, synthetic groups & before data & Completed & price-only requirement "
     r"slope $-6.01$ for $K = 2$ (pass), $-9.81$ for $K = 3$ (holds)\\",
     r"Noise injection (1 test of 2 hypotheses; 1 descriptive) & real BTC noise, synthetic groups & before data & "
     r"Completed & price-only requirement slope $-6.01$ for $K = 2$ (pass); tagged requirement $256$ to $724$, max/min "
     r"$2.8$ (pass); descriptive: $-9.81$ for $K = 3$\\", 'R4-007'),
    (r"exploratory: 1 pass, 1 fail (scorecard: 9 of 21 class-report outcomes pass, 8 of 19 registered; 2 of the 19 were "
     r"registered after earlier results on the same data)\\",
     r"exploratory: 1 pass, 1 fail\\", 'R4-008 row'),
    (r"class positions pin down persistence prices leave open: pass 8/8 and 12/12; trend-following class: fail 4/8, pass "
     r"11/12; less persistent class: pass 6/8, fail 3/12; flows pin persistence: fail 3/8; second memory root: fail 2/8\\",
     r"class positions pin down persistence prices leave open: 8/8 and 12/12 (pass); trend-following class: 4/8 (fail), "
     r"11/12 (pass); less persistent class: 6/8 (pass), 3/12 (fail); flows pin persistence: 3/8 (fail); second memory "
     r"root: 2/8 (fail)\\", 'R4-009'),
    (r"The Status column was added on 4~December 2026, after the outcomes shown were known, and has three labels.",
     r"A count $k/n$ is the number of markets, of $n$, in which the registered prediction holds; pass or fail is the "
     r"registered rule's verdict. Across CFTC and Binance, $9$ of $21$ class-report outcomes pass and $8$ of $19$ "
     r"registered ones; $2$ of the $19$, both CFTC tests, were registered after earlier results on the same data. The "
     r"Status column was added on 4~December 2026, after the outcomes shown were known, and has three labels.",
     'R4-008 R4-010 caption'),
    (r"& Inconclusive / Underpowered & primary supportive; pre-specified reverse-causality check not supportive;",
     r"& Inconclusive / Underpowered & registered verdict supportive ($p = 0.000$), labeled underpowered because its "
     r"power against feedback of the calibrated size is about $10\%$ (Main Section~\ref{M-sec:taiwan}); pre-specified "
     r"reverse-causality check not supportive;", 'R4-010 row'),
    # R4-011: what Section T8 proves
    (r"\section{Detection, local-cluster recovery, and uniform log-loss}",
     r"\section{Detection and uniform log-loss}", 'R4-011 title'),
    (r"\raggedright Detection, local-cluster recovery, and uniform log-loss &",
     r"\raggedright Detection and uniform log-loss &", 'R4-011 row'),
    (r"This section states the forecasting benchmarks summarized in Section~\ref{n:irr_sec} and proves them, together "
     r"with Theorems~\ref{n:dual} and~\ref{S-n:shape}.",
     r"This section states the forecasting benchmarks and proves them, together with Theorem~\ref{n:dual}; "
     r"Theorem~\ref{S-n:shape} is proved in the Online Supplement.", 'R4-011 text'),
    # R4-012
    (r"& Gaussian score integration over tick cells, reset Sheppard expansion, AR(1)/ARMA Whittle Fisher loss, and "
     r"Markov-chain conditioning\\",
     r"& Gaussian score integration over tick cells (the Sheppard and Whittle expansions and the conditioning loss of "
     r"the remark after the proof are not proved)\\", 'R4-012'),
    # R4-013: the constants of Theorem T9.1(i); the crossing claim moves to the remark
    (r"from every half-tick boundary $(m + \tfrac{1}{2})\Delta_{\mathrm{tick}}$, then $\mathcal{Q}(p_t^A) = "
     r"\mathcal{Q}(p_t^B)$ pathwise, $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and $N = \infty$; bounded "
     r"continuous shocks crossing a half-tick boundary yield positive $\KL$.",
     r"from every half-tick boundary $(m + \tfrac{1}{2})\Delta_{\mathrm{tick}}$, then $\mathcal{Q}(p_t^A) = "
     r"\mathcal{Q}(p_t^B)$ pathwise, $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and $N = \infty$. Here "
     r"$C_{\mathrm{cl}}$ is $C$ under observer rounding and $C_k$ under tick clearing, and $\tilde x^A_t = "
     r"\mathcal{Q}(p^A_t) - p^A_t$ is the rounding error that tick clearing feeds back ($\tilde x^A = 0$ under "
     r"observer rounding).", 'R4-013a'),
    (r"we do not derive these expansions, nor the case of closed-loop tick clearing.",
     r"we do not derive these expansions, nor the case of closed-loop tick clearing, nor that shocks with a continuous "
     r"law that cross a half-tick boundary give a positive divergence.", 'R4-013b'),
    # R4-014, R4-015: the conjecture and the tie-breaking rule
    (r"\begin{conjecture}[Frequent batch auctions restore kernel sufficiency; stated without proof]",
     r"Parts~(i) and~(ii) below hold for a fixed batch on a fixed clearing branch, and their algebra is machine-checked "
     r"(Table~\ref{tab:newlean}). The conjecture is that kernel sufficiency survives the stochastic batch clocks and "
     r"continuous-time book dynamics, which we do not model."
     "\n\n" r"\begin{conjecture}[Frequent batch auctions restore kernel sufficiency]", 'R4-014 conj'),
    (r"marginal-only \citet{budish2015} uniform random tie-breaking (avoiding pro-rata order-padding incentives)",
     r"uniform random tie-breaking at the margin (a variant of the batch auction of \citet{budish2015}, chosen here to "
     r"avoid pro-rata order-padding incentives)", 'R4-015'),
    (r"Conjecture~\ref{thm:batch_restoration} & CDA arrival non-commutativity witness, fixed-price two-sided "
     r"cleared-volume and uniform-fill permutation invariance, order-split linearity, moment-matched batch convolution, "
     r"boundary snipe fraction algebra, joint Ho--Stoll carry reduction, and stressed-floor APC buffer bounds",
     r"Conjecture~\ref{thm:batch_restoration}, parts (i)--(ii) & CDA arrival non-commutativity witness, fixed-price "
     r"two-sided cleared-volume and uniform-fill permutation invariance, order-split linearity, moment-matched batch "
     r"convolution, boundary snipe fraction algebra; auxiliary algebra that no result of the paper uses (an inventory "
     r"carry reduction and margin-buffer bounds)", 'R4-014 row a'),
    (r"endogenous clearing-price monotonicity, Nyquist $\omega=\pi$ stability sign, and Huberman--Stanzl spread/fee "
     r"no-arbitrage bound",
     r"; endogenous clearing-price monotonicity; and, also unused, a stability sign at frequency $\pi$ and a round-trip "
     r"no-arbitrage bound with spreads and fees", 'R4-014 row b'),
    # R4-016: Section 31 fees; an operating periodic auction
    (r"the fee on all sales of securities under Section~31 of the U.S.\ Exchange Act (15~U.S.C.~78ee; 17~CFR~240.31), "
     r"paid by the exchanges and passed on to their members",
     r"the fee on covered sales of securities under Section~31 of the U.S.\ Exchange Act (15~U.S.C.~78ee(b)--(c); "
     r"17~CFR~240.31), paid by national securities exchanges and FINRA and passed on to their members", 'R4-016a'),
    (r"nearest in force, periodic call auctions in place of continuous trading \citep{budish2015}",
     r"nearest in force, periodic call auctions in place of continuous trading, as on the Taiwan Stock Exchange before "
     r"March 2020 (Main Section~\ref{M-sec:taiwan}); proposed as frequent batch auctions by \citet{budish2015}",
     'R4-016b'),
    # R4-019
    (r"(reducing $S$ by at most $\min_d u_d$ when $u_d \ge 0$, and raising $S$ when $\min_d u_d < 0$).",
     r"(the guaranteed reduction is $\min_d u_d$, attained when $\pi(c) \in \arg\min_d u_d$; in the worst case $S$ "
     r"rises if and only if $\min_d u_d < 0$).", 'R4-019'),
    # R4-020, R7-034
    (r"At the $K=2$, $\Delta\eta=0.10$ calibration, $R_R=0.532$, $R_G=0.569909$, and $\bar s=0.55$ has margin $0.018$;",
     r"At the $K=2$, $\Delta\eta=0.10$ calibration ($a=0.5$, $\kappa=0.8$, total weight $W=0.08$, $r_c=0.6$; "
     r"the saved record \nolinkurl{R_P1_targeted_intervention.json}), $R_R=0.532$, $R_G=0.570$, and $\bar s=0.55$ has margin $0.018$;", 'R4-020'),
    # R4-017: an appendix result is not a supplement result
    (r"Supp.\ Prop.~\ref{prop:choice} &", r"Prop.~\ref{prop:choice} &", 'R4-017 Supp. Prop.'),
    # R4-021
    (r"Thus a covariance discrepancy of order $(\Delta\eta)^{2K-1}$ preserves that order only under these uniform "
     r"conditions.",
     r"Thus a covariance discrepancy of order $(\Delta\eta)^{2K-1}$ preserves that order under these uniform conditions; "
     r"without them it need not (for example, under a discontinuous threshold rule).", 'R4-021'),
]

SUPP_C = [
    # R4-011: Theorem S13.2 is proved here, not in the appendix
    (r"of Theorem~\ref{n:univ} (Section~\ref{T-app:incoming})", r"of Theorem~\ref{n:univ}", 'R4-011 S13 pointer'),
    # R4-009 in Section S18.1
    (r"the trend-following class fails in 4 of 8 and passes in 11 of 12; the less persistent class passes in 6 of 8 and "
     r"fails in 3 of 12.",
     r"the trend-following prediction holds in 4 of 8 markets (fail) and 11 of 12 (pass); the less persistent prediction "
     r"holds in 6 of 8 (pass) and 3 of 12 (fail).", 'R4-009 S18'),
]

MAIN_C = [
    # R5-014, R7-027: the class-ordering tests are mixed, not mostly failed
    (r"but the registered tests of which class is more persistent mostly fail: the trend-following class in $4$ of $8$ "
     r"CFTC markets and the less persistent class in $3$ of $12$, and $6$ of the $11$ registered Binance tests ($1$ more "
     r"is not supported).",
     r"but the registered tests of which class is more persistent are mixed: of the four CFTC tests two pass (the "
     r"trend-following prediction holds in $11$ of $12$ markets, the less persistent one in $6$ of $8$) and two fail "
     r"($4$ of $8$; $3$ of $12$), and $6$ of the $11$ registered Binance tests fail ($1$ more is not supported).",
     'R5-014 R7-027'),
]

_MODULES = ('lucas_1204', 'aggregation_1204', 'stationarity_1204', 'enforcement_1204', 'noise_posthoc_1204',
            'hetimpact_1204', 'instruments_1204', 'status_1204', 'thm74_audit_1204')
_PREFIX = re.compile(r'(?<!Main )(?<!main-text )(?<!Main-text )\b(Theorems?|Propositions?|Corollar(?:y|ies)|Lemmas?|Remarks?|Sections?|Tables?|'
                     r'Figures?)~\\ref\{M-')


def _main_prefix(t, who):
    """R4-017, R7-014: references to the main text carry the prefix "Main" in running text (not in table rows, and
    not inside the sections that modules generate, which the plan tests compare with their modules)."""
    import importlib
    masks = []
    for name in _MODULES:
        try:
            m = importlib.import_module(name)
        except Exception:
            continue
        for fn in ('tex_section', 'newlean_row'):
            if hasattr(m, fn):
                s = getattr(m, fn)()
                if s and s in t:
                    masks.append(s)
        for attr in dir(m):  # the sentences a module inserts elsewhere, which the plan tests also look for
            v = getattr(m, attr)
            if attr.isupper() and isinstance(v, str) and len(v) > 40 and v in t:
                masks.append(v)
    masks.sort(key=len, reverse=True)
    for i, s in enumerate(masks):
        t = t.replace(s, '\x00MASK%d\x00' % i)
    t = t.replace('main-text Theorem~', 'Main Theorem~')
    out, n = [], 0
    for line in t.split('\n'):
        if ' & ' in line or line.rstrip().endswith('\\\\'):
            out.append(line)
            continue
        line, k = _PREFIX.subn(lambda m: 'Main ' + m.group(0), line)
        n += k
        out.append(line)
    t = '\n'.join(out)
    for i, s in enumerate(masks):
        t = t.replace('\x00MASK%d\x00' % i, s)
    STATS[who] = n
    return t


# ------------------------------------------------------------- round 4, batch D: economics, empirics, notation ---------
MAIN_D = [
    # R6-001, R7-002: the reversal on the lower root is not local; selection is assumed, not tested
    (r"The record estimates $D$ and $S_M$ on $[\bar r + \mu, 1]$ (Theorem~\ref{n:eqcut}(iv)), so whether a market is on "
     r"its largest root can be read from it, at a rate we do not state; the reversal is local (in Section~"
     r"\ref{S-sec:eqcut}(c) a $50\%$ cut removes the lower root).",
     r"The reversal is not local: in the realization of Section~\ref{S-sec:eqcut} a $50\%$ cut on the lower root raises "
     r"the budget from $0.755$ to $0.913$. We give no test of whether a market sits on its principal root, so the default "
     r"rests on that assumption.", 'R6-001 conclusion'),
    (r"the uniform cut lowers feedback in the equilibrium reached continuously from no feedback but can raise it in "
     r"another,",
     r"the uniform cut lowers feedback of algorithms that trade on an observed mispricing in the equilibrium reached "
     r"continuously from no feedback, which we assume and do not test, but can raise it in another,", 'R6-001 R6-005 abstract'),
    # R6-004: what the ceiling is, and what the default is
    (r"a market-wide cut is the natural default when targeting cannot be verified;",
     r"a market-wide cut is the only instrument whose compliance with a ceiling can be certified from prices when "
     r"targeting cannot be verified; we do not rank it against inaction or a halt under a welfare criterion;",
     'R6-004 default'),
    (r"\textbf{Which ceiling.} In equilibrium the binding limit is the fold of Theorem~\ref{S-thm:fragility}, where the "
     r"principal equilibrium disappears while $S^* < 1$;",
     r"\textbf{Which ceiling.} In equilibrium the binding limit is the fold of Theorem~\ref{S-thm:fragility}, where the "
     r"principal equilibrium disappears while $S^* < 1$, so Theorems~\ref{n:eqcut}--\ref{n:exactrate} learn an "
     r"effective-persistence statistic, not the distance to the fold;", 'R6-004 ceiling'),
    # R6-002: exposure versus flow, and what a charge on flow would do
    (r"the theorem maps the chosen scale into the model's weight as a reduced form and does not derive the price "
     r"recursion of a desk that trades the change of its exposure.",
     r"the theorem maps the chosen scale into the model's weight as a reduced form and does not derive the price "
     r"recursion of a desk that trades the change of its exposure. The memory dependence of the incidence comes from "
     r"levying the instrument on changes of exposure, whose variance depends on memory: a quadratic charge levied on the "
     r"flow $qy_t$ itself replaces $\nu\Sigma_\Delta$ by $\nu\Sigma_y$ and gives $q^1/q^0 = b/(b + \nu)$ at every memory, "
     r"an exact uniform cut. Desks that target holdings fall under the caveat of Section~\ref{sec:model}; which reading "
     r"fits a given desk we leave open.", 'R6-002'),
    # R6-003, R6-018: three tiers of incidence; the French tax exempted intraday round trips
    (r"\paragraph{Institutional mapping.} What sorts an instrument is whether its incidence is smooth, with "
     r"square-summable Taylor coefficients on $[0, \bar r]$. A charge on squared changes of position is; a proportional "
     r"levy under which every desk keeps trading need not be, and it also needs the pre-policy budget (Proposition~"
     r"\ref{S-thm:instruments}(i)). A tax under which some traders withdraw is the exit case: after France's tax of 2012, "
     r"holdings shifted from short-term to long-term investors",
     r"\paragraph{Institutional mapping.} What sorts an instrument is the shape of its incidence on $[0, \bar r]$, in "
     r"three tiers. Square-summable Taylor coefficients, as for a small charge on squared changes of position, give the "
     r"parametric rate (Proposition~\ref{S-prop:parametric}). An incidence analytic near $[0, \bar r]$ whose coefficients "
     r"are not square-summable, as for the uniform cut, $g = (1 - \theta)/(1 - r)$, and a proportional levy under which "
     r"every desk keeps trading, costs at most an extra logarithm given $\bar r < 1$ (Theorem~\ref{S-thm:questions}(i)); "
     r"the levy also needs the pre-policy budget (Proposition~\ref{S-thm:instruments}(i)). A kink at an interior memory "
     r"brings the spacing barrier. A tax under which some traders withdraw is the exit case. France's tax of 2012 "
     r"exempted intraday round trips, so it changed composition by holding horizon rather than by feedback memory: "
     r"holdings shifted from short-term to long-term investors", 'R6-003 R6-018'),
    # R7-009: the desk's variances are not the dealer root or the price variance
    (r"$(\beta_{\mathrm{d}} V - \tau \mathcal{T})q - \tfrac12(bV + \nu D)q^2$",
     r"$(\beta_{\mathrm{d}} \Sigma_y - \tau \mathcal{T})q - \tfrac12(b\Sigma_y + \nu \Sigma_\Delta)q^2$", 'R7-009a'),
    (r"Here $V$ and $D$ are the variances of its signal and of the signal's one-period change, $\mathcal{T} = "
     r"\sqrt{2D/\pi}$,",
     r"Here $\Sigma_y$ and $\Sigma_\Delta$ are the variances of its signal and of the signal's one-period change, "
     r"$\mathcal{T} = \sqrt{2\Sigma_\Delta/\pi}$,", 'R7-009b'),
    (r"$V$, $D$ and $\mathcal{T}$ are local to this subsection", r"$\mathcal{T}$ is local to this subsection",
     'R7-009c'),
    (r"If $\beta_{\mathrm{d}} V - \tau \mathcal{T}$ changes sign", r"If $\beta_{\mathrm{d}} \Sigma_y - \tau \mathcal{T}$ "
     r"changes sign", 'R7-009e'),
    # R6-006: the no-manipulation condition under transient impact
    (r"\footnote{Spreads or convex trading fees rule out round-trip manipulation (Huberman and Stanzl, 2004; Section~"
     r"\ref{S-sec:mixed_sign}).}",
     r"\footnote{Under transient impact such as that of~\eqref{eq:baseline}, round-trip manipulation is ruled out by a "
     r"positive-definite decay kernel (Gatheral, 2010; Alfonsi et al., 2012); spreads or convex fees add a margin "
     r"(Section~\ref{S-sec:mixed_sign}).}", 'R6-006'),
    # R6-007, R6-008: related literature
    (r"Chaboud et al.\ (2014) and Khandani and Lo (2011) document crowding among algorithmic and quantitative strategies, "
     r"and Stein (2009) analyzes it.",
     r"Chaboud et al.\ (2014) and Khandani and Lo (2011) document crowding among algorithmic and quantitative strategies, "
     r"Stein (2009) analyzes it, and Dan\'{\i}elsson et al.\ (2022) ask what supervisors can see of homogeneous "
     r"algorithms; Hong and Stein (1999) model momentum traders with fixed rules, and Greenwood et al.\ (2015) show that "
     r"fire-sale policy needs composition, not only the aggregate. In heterogeneous-agent models a transaction tax in "
     r"one market can destabilize another while a uniform tax stabilizes both (Westerhoff and Dieci, 2006), and price "
     r"limits can calm or amplify speculation (Westerhoff, 2003; He and Westerhoff, 2005).", 'R6-007 R6-008'),
    # R6-009: Maschler
    (r"When stakes are high and the record is long, as in inspection games (Maschler, 1966), a supervisor that is paid "
     r"for detection, not for the conduct it deters, either stops monitoring or randomizes",
     r"When stakes are high and the record is long, a supervisor that is paid for detection, not for the conduct it "
     r"deters, either stops monitoring or randomizes, unlike the inspector-leadership game (Maschler, 1966), where "
     r"commitment sustains deterrence; the mixed equilibrium of the simultaneous game is standard (Avenhaus et al., "
     r"2002)", 'R6-009'),
    # R6-010
    (r"so the barriers below are equilibrium properties, not artifacts of mechanical impact",
     r"so the identification barriers below are equilibrium properties, not artifacts of mechanical impact (the "
     r"halt-decision barrier is proved at fixed impact)", 'R6-010'),
    # R6-011: participant-level stopping tools exist
    (r"and prime-broker omnibus accounts constrain participant-specific halts, so we treat selective class halts as an "
     r"analyt",
     r"and prime-broker omnibus accounts constrain participant-specific halts; kill functionality (Delegated Regulation "
     r"(EU) 2017/589, Art.~12) and market-access controls (SEC Rule 15c3-5) stop a firm's orders, not a class, and a "
     r"class pilot would need an exemptive order like the Tick Size Pilot's. We therefore treat selective class halts "
     r"as an analyt", 'R6-011'),
    # R6-013: why supervisors do not read S_M off dealers
    (r"They know the feedback rules, hence $S_M$; we do not derive the equilibrium when dealers must estimate them.",
     r"They know the feedback rules, hence $S_M$; we do not derive the equilibrium when dealers must estimate them, nor "
     r"whether dealers' quotes would reveal $S_M$ to a supervisor.", 'R6-013'),
    # R6-014
    (r"high stakes give Stackelberg collapse (no monitoring) under commitment.",
     r"high stakes give Stackelberg collapse (no monitoring) under commitment for a supervisor paid for detection only; "
     r"one that values deterrence monitors (Proposition~\ref{T-prop:deterrence}).", 'R6-014'),
    # R6-016
    (r"verified class reports cut the sample needed for a $5\%$ error by six orders of magnitude.",
     r"verified class reports cut the sample needed for a $5\%$ error by six orders of magnitude if a report is as "
     r"precise as one response coordinate (two orders less for each tenfold increase in report noise).",
     'R6-016'),
    # R6-017, R5-009 (999 resamples)
    (r"a plug-in value at point estimates under a common impact that the data reject (about $2 \times 10^5$ to $3 \times "
     r"10^7$ across specifications and runs; $1.7 \times 10^5$ to $4.1 \times 10^7$ in a parameter bootstrap)",
     r"a plug-in value at point estimates under a common impact that the data reject (about $2 \times 10^5$ to $3 \times "
     r"10^7$ across specifications and runs; $1.8 \times 10^5$ to $3.3 \times 10^7$ in a parameter bootstrap), much of "
     r"which may reflect the small daily impact rather than the spacing of memories", 'R6-017 intro'),
    (r"A post hoc bootstrap over the estimated parameters on the development data ($199$ date-block resamples;",
     r"A post hoc bootstrap over the estimated parameters on the development data ($999$ date-block resamples;",
     'R5-009 B'),
    (r"puts it between $1.7 \times 10^{5}$ and $4.1 \times 10^{7}$ ($95\%$;",
     r"puts it between $1.8 \times 10^{5}$ and $3.3 \times 10^{7}$ ($95\%$;", 'R5-009 ci'),
    (r"with the bootstrap interval of the price rate, $4 \times 10^8$ to $6 \times 10^{11}$ years",
     r"with the bootstrap interval of the price rate, $5 \times 10^8$ to $6 \times 10^{11}$ years", 'R5-009 years'),
    # R5-010: the assumptions behind the panel bound
    (r"The whole tagged panel carries $0.22$~nats. By Pinsker's inequality,",
     r"The whole tagged panel carries $0.22$~nats, if stocks are independent and the asymptotic rate holds per "
     r"observation. By Pinsker's inequality,", 'R5-010'),
    # R5-011
    (r"telling the economies apart from one passive record needs about $7.2 \times 10^{8}$ observations",
     r"telling the economies apart from one passive record needs at least about $7.2 \times 10^{8}$ observations",
     'R5-011'),
    # R5-003: the decomposition
    (r"Raising the budget by scaling impact shortens the record by a factor of about $23$, mostly because feedback's "
     r"share of the budget rises; nearness to instability alone gains a factor of $1.35$ to $2.3$ (Table~"
     r"\ref{S-tab:years}).",
     r"Raising the budget by scaling impact shortens the record by a factor of about $23$. Holding feedback's share of "
     r"the budget at $40\%$ and raising the budget alone gives a factor of $10.3$; raising the share from $40\%$ to "
     r"$70\%$ at $S = 0.99$ gives a further $2.2$. Nearness to instability thus accounts for about three quarters of the "
     r"reduction, in logarithms, in this construction.", 'R5-003'),
    # R7-036
    (r"it exceeds the variance after the uniform cut by $1.5\%$ and $11.5\%$)",
     r"it exceeds the variance after the uniform cut by $1.5\%$ and $11.5\%$, from unrounded variances)", 'R7-036'),
    # R5-018
    (r"while Prony's method on pre-restriction taps alone has an error that grows with slope $-2.8$ until it saturates.",
     r"while Prony's method on pre-restriction taps alone has an error that grows as the spacing shrinks from $0.2$ to "
     r"$0.1$ (a two-point slope of $-2.8$) and is saturated below.", 'R5-018'),
    # R5-020
    (r"adverse to the calibration: the per-stock foreign persistence estimates lie outside $(-1, 1)$ for $286$ of $293$ "
     r"stocks (median $2.54$, interquartile range $[-5.54, 6.69]$),",
     r"uninformative about the calibration: the per-stock foreign persistence estimates lie outside $(-1, 1)$ for $286$ of "
     r"$293$ stocks (median $2.54$, interquartile range $[-5.54, 6.69]$), as they do in the fit period (median $1.32$), "
     r"which points to weak per-stock instruments rather than to an out-of-sample failure,", 'R5-020'),
    # R5-013: the amendments after the data
    (r"with later amendments, one of which, made after the outcome was known, moved the test out of the abstract;",
     r"with later amendments: one, made after the outcome was known, moved the test out of the abstract; one (A4) "
     r"changed the reading of an index-row label after the holdout files were in hand and before the statistic was "
     r"computed; and one (A3) altered the pre-specified check;", 'R5-013'),
    # R5-008, R5-017: when the calibration protocol was written, and which panel each number uses
    (r"\paragraph{Specification sensitivity.} The information gap survives",
     r"The calibration protocol was written on 21~November 2026, after the holdout readout of 8~November; the "
     r"equal-impact Wald test and the decoupled-memory check are not registered. Table~\ref{tab:taiwan} and the plug-in "
     r"ratio use that run's panel ($270{,}060$ stock-days), the bootstrap and Table~\ref{S-tab:p1m_sensitivity} the "
     r"panel re-extracted with the later code ($269{,}967$)."
     "\n\n" r"\paragraph{Specification sensitivity.} The information gap survives", 'R5-008 R5-017'),
    # R5-012
    (r"In the same simulation ($4$ panels per value) feedback $2.9$ times the estimate reproduces the observed gain, and "
     r"the check does not exclude feedback up to $8.4$ times it.",
     r"In the same simulation ($4$ panels per value) feedback $2.9$ times the estimate reproduces the observed gain. The "
     r"check's expected value levels off near $0.017$, just above the upper end of its $95\%$ interval ($0.0165$) and "
     r"below its $80\%$-power level ($0.031$) up to $10$ times the estimate, so it cannot reliably exclude any level of "
     r"feedback; the simulated loop also lacks the same-day impact that the check targets.", 'R5-012'),
    # R6-020
    (r"The theorem's point is the object it isolates: one population-level sequence, $k$, settles every equilibrium "
     r"concept at once.",
     r"The theorem is short, and Theorem~\ref{n:ident} is close to known results (Table~\ref{S-tab:known}); their point "
     r"is the object they isolate, one population-level sequence, $k$, that settles every equilibrium concept at once, "
     r"and what is new is its extension to the dealer equilibrium (Theorem~\ref{n:thm_eqreduced}).", 'R6-020'),
    # R6-021, R7-016: the three references cited only in the supplement are cited here where they belong
    (r"is a \emph{minimal identifying functional} of the trader population for prices.",
     r"is a \emph{minimal identifying functional} of the trader population for prices, a realization in the sense of "
     r"Kalman (1963) and Ho and Kalman (1966).", 'R6-021 Kalman'),
    # R7-001: the realization named by its spacing
    (r"with the primitives of the realization in Section~\ref{S-sec:eqcut}, both $D = 0.80$ and $D = 0.862$ are "
     r"equilibria.",
     r"with the primitives of the realization in Section~\ref{S-sec:eqcut} ($\Delta\eta = 0.1$), both $D = 0.80$ and "
     r"$D = 0.862$ are equilibria.", 'R7-001a'),
    (r"in the realization of Table~\ref{tab:returnsvserrors} (memory bound $\bar r = 0.63$,",
     r"in the realization of Table~\ref{tab:returnsvserrors} ($\Delta\eta = 0.05$, memory bound $\bar r = 0.63$,",
     'R7-001b'),
    (r"compares the two records in the realization of Section~\ref{S-sec:eqcut}, where",
     r"compares the two records in the realization of Section~\ref{S-sec:eqcut} with $\Delta\eta = 0.05$, where",
     'R7-001c'),
    # R7-021: the plotted points
    (r"$(\gamma, h)$ is $(0.12, 0.31)$ at $z = 0.73$, $(0.54, 0.70)$ at $z = 0.85$ and $(0.83, 0.89)$ at $z = 0.94$",
     r"$(\gamma, h)$ is $(0.19, 0.40)$ at $z = 0.75$, $(0.54, 0.70)$ at $z = 0.85$ and $(0.86, 0.91)$ at $z = 0.95$",
     'R7-021'),
    # R5-005, R2-011 context: the slopes against their benchmarks, with bootstrap intervals
    (r"We simulate the first example's principal equilibrium with the estimator exactly as defined (search interval "
     r"with $\mu = 0.2$; $200$ records per length; it never falls back). For a $50\%$ cut its median error falls with "
     r"fitted slopes $-0.46$ $[-0.62, -0.30]$, $-0.37$ $[-0.52, -0.23]$ and $-0.39$ $[-0.43, -0.36]$ in $\log T$ ($95\%$ "
     r"$t$-intervals, six record lengths from $2{,}000$ to $64{,}000$) at $\Delta\eta = 0.1$, $0.05$ and $0.025$, between "
     r"the exponent $\gamma/2$ that part~(iv) guarantees at the search floor ($0.32$, $0.30$, $0.29$) and the exact "
     r"exponent $h(D_\theta)/2 \approx 0.47$ of Theorem~\ref{n:exactrate}; the error does not grow as the spacing "
     r"shrinks.",
     r"We simulate the first example's principal equilibrium with the estimator as defined (search interval with "
     r"$\mu = 0.2$; $200$ records per length; it never falls back). For a $50\%$ cut its median error falls with fitted "
     r"slopes $-0.46$ $[-0.51, -0.41]$, $-0.37$ $[-0.42, -0.32]$ and $-0.39$ $[-0.45, -0.32]$ in $\log T$ ($95\%$ "
     r"intervals from a bootstrap over records; six record lengths from $2{,}000$ to $64{,}000$) at $\Delta\eta = 0.1$, "
     r"$0.05$ and $0.025$: steeper than the exponent $\gamma(\bar r + \mu)/2$ that part~(iv) guarantees ($0.32$, "
     r"$0.30$, $0.29$) and below $1/2$. The truncation exponent at the post-cut root, $\gamma(D_\theta)/2$ ($0.44$, "
     r"$0.45$, $0.45$), lies inside the interval at $\Delta\eta = 0.1$ only. A fixed two-group population is "
     r"finite-dimensional, so the minimax exponent $h(D_\theta)/2$ ($0.46$ to $0.47$) of Theorem~\ref{n:exactrate}, "
     r"whose populations grow with $T$, is not a benchmark for these slopes. The error does not grow as the spacing "
     r"shrinks.", 'R5-005'),
    # R7-022 and the intro extrapolation
    (r"while from raw returns an extrapolation from $20$ simulated records suggests of order $10^8$ to $10^9$ "
     r"observations",
     r"while from raw returns an extrapolation from $200$ simulated records per length suggests of order $10^8$ to "
     r"$10^9$ observations", 'R7-022 extrapolation'),
    # R7-028: the roadmap sentence is clarified where it stands
    (r"part~(iv), the correction in the dealer equilibrium, does not.",
     r"part~(iv), the correction in the dealer equilibrium, does not follow from Theorem~\ref{n:cost}(iii).", 'R7-028'),
    # R7-007: the loop transfer function is not the autoregression order
    (r"Write $L(e^{i\omega}) = e^{-i\omega}", r"Write $\Gamma(e^{i\omega}) = e^{-i\omega}", 'R7-007a'),
    (r"A sufficient small-gain test is $\sup_\omega |L(e^{i\omega})| < 1$.",
     r"A sufficient small-gain test is $\sup_\omega |\Gamma(e^{i\omega})| < 1$.", 'R7-007b'),
    (r"The Nyquist criterion for $L(e", r"The Nyquist criterion for $\Gamma(e", 'R7-007c'),
    # R7-008: constants of Theorem 6.2
    (r"$\mathsf A = 8\kappa\bar W/\{(1 - \bar r)\mathfrak{m}^2\}$ and $\mathsf B = \kappa\bar W/(1 - \bar r)$",
     r"$C_1 = 8\kappa\bar W/\{(1 - \bar r)\mathfrak{m}^2\}$ and $C_2 = \kappa\bar W/(1 - \bar r)$", 'R7-008a'),
    (r"(2/\ell)\log\{2(2\mathsf A/\ell + \mathsf B)/\epsilon\}", r"(2/\ell)\log\{2(2C_1/\ell + C_2)/\epsilon\}",
     'R7-008b'),
    # R7-011: the transfer G(z) is not used in the main text
    (r", transfer $G(z) = \sum_i w_i z/(z - r_i)$ \\", r" \\", 'R7-011a'),
    (r" (distinct from the transfer function $G(z)$ of Table~\ref{tab:notation})", r"", 'R7-011b'),
    # R7-017
    (r"no result here uses or cites it", r"no result here uses it", 'R7-017'),
]

MAIN_REFS_D = [
    r"\item Alfonsi, A., Schied, A., Slynko, A., 2012. Order book resilience, price manipulation, and the positive "
    r"portfolio problem. \emph{SIAM Journal on Financial Mathematics} 3(1), 511--533.",
    r"\item Dan\'{\i}elsson, J., Macrae, R., Uthemann, A., 2022. Artificial intelligence and systemic risk. "
    r"\emph{Journal of Banking and Finance} 140, 106290.",
    r"\item Gatheral, J., 2010. No-dynamic-arbitrage and market impact. \emph{Quantitative Finance} 10(7), 749--759.",
    r"\item Greenwood, R., Landier, A., Thesmar, D., 2015. Vulnerable banks. \emph{Journal of Financial Economics} "
    r"115(3), 471--485.",
    r"\item He, X.-Z., Westerhoff, F.H., 2005. Commodity markets, price limiters and speculative price dynamics. "
    r"\emph{Journal of Economic Dynamics and Control} 29(9), 1577--1596.",
    r"\item Hong, H., Stein, J.C., 1999. A unified theory of underreaction, momentum trading, and overreaction in asset "
    r"markets. \emph{Journal of Finance} 54(6), 2143--2184.",
    r"\item Westerhoff, F., 2003. Speculative markets and the effectiveness of price limits. \emph{Journal of Economic "
    r"Dynamics and Control} 28(3), 493--508.",
    r"\item Westerhoff, F., Dieci, R., 2006. The effectiveness of Keynes--Tobin transaction taxes when heterogeneous "
    r"agents can trade in different markets: a behavioral finance approach. \emph{Journal of Economic Dynamics and "
    r"Control} 30(2), 293--322.",
]


def _main_refs(t):
    """R6-006 to R6-008: the new references; R7-015: the list in alphabetical order."""
    a = t.index(r'\section*{References}')
    i = t.index('\n', t.index(r'\begin{list}', a)) + 1
    j = t.index(r'\end{list}', i)
    items = [e.strip() for e in re.split(r'\n\s*\n', t[i:j].strip()) if e.strip()]
    if not all(e.startswith(r'\item') for e in items):
        raise SystemExit('panel5_1205 [refs]: unexpected entry in the main reference list')
    drop = [e for e in items if e.startswith(r'\item Huberman, G., Stanzl, W., 2004.')]
    if len(drop) != 1:
        raise SystemExit('panel5_1205 [refs]: Huberman and Stanzl entry not found once')
    items.remove(drop[0])
    for e in MAIN_REFS_D:
        if e in items:
            raise SystemExit('panel5_1205 [refs]: reference already listed: ' + e[:60])
        items.append(e)

    def key(e):
        return re.sub(r'\\[a-zA-Z]+|[{}\\`\'"~]', '', e[len(r'\item'):]).strip().lower()
    s = sorted(items, key=key)
    STATS['main refs added'] = len(MAIN_REFS_D)
    STATS['main refs moved by sorting'] = sum(1 for x, y in zip(items, s) if x != y)
    return t[:i] + '\n' + '\n\n'.join(s) + '\n' + t[j:]


def _table3(t):
    """R2-013 to R2-015, R5-001, R5-007, R6-012, R7-023: Table 3 from the 200-record run of the estimators as defined."""
    import returns_table_1204 as rt
    a = t.index(r'\caption{Learning the uniform cut from pricing errors and from returns')
    a = t.rfind(r'\begin{table}', 0, a)
    b = t.index(r'\end{table}', a) + len(r'\end{table}')
    STATS['main R5-001 Table 3'] = 1
    return t[:a] + rt.table_as_defined() + t[b:]


# ------------------------------------------------------------------- round 4, batch E: supplement and appendix -------
MAIN_E = [
    # R6-021, R7-016: the testing reference is cited where the test is defined
    (r"the null that the two groups merge.", r"the null that the two groups merge (tests as in Lehmann and Romano, 2005).", 'R6-021 Lehmann'),
    # R3-015: the witness is a one-group population
    (r"for populations that meet its hypotheses, which Lean shows can all hold",
     r"for populations that meet its hypotheses, which Lean shows can all hold together (for a one-group population)",
     'R3-015 main'),
    # R7-020
    (r"while the uniform cut satisfies it in both economies.",
     r"while the uniform cut ($\theta = 1/3$, which keeps a third of feedback) satisfies it in both economies.",
     'R7-020'),
]

SUPP_E = [
    # R7-024: no revision-history language
    (r"both statements now say so.", r"both statements say so.", 'R7-024a'),
    (r"Figure~\ref{fig:supp_fragility} now labels its two branches", r"Figure~\ref{fig:supp_fragility} labels its two "
     r"branches", 'R7-024b'),
    # R5-001: the 20-record cells are superseded
    # R5-002, R7-003: one reported set of slopes
    (r"(e) The estimator of part~(iv), applied to simulated records of the principal equilibrium (40 replications per "
     r"cell, $L = \lceil\log T/(2\log(1/\bar r))\rceil$), has median absolute error falling with fitted slope $-0.35$, "
     r"$-0.30$, $-0.34$ in $\log T$ at $\Delta\eta = 0.1$, $0.05$ and $0.025$ over $T \in [2{,}000, 32{,}000]$; the "
     r"errors do not grow as the spacing shrinks.",
     r"(e) The estimator of part~(iv) as defined, applied to simulated records of the principal equilibrium: Main "
     r"Section~\ref{M-sec:eqcutsec} reports the run ($200$ records per length, six lengths from $2{,}000$ to $64{,}000$, "
     r"slopes with bootstrap intervals; saved file \nolinkurl{estimator_as_defined_1205b_results.json}). An earlier, "
     r"smaller run ($40$ records per cell, three lengths, the root search without the search interval) gave slopes "
     r"$-0.35$, $-0.30$, $-0.34$ and is superseded.", 'R5-002 R7-003'),
    # R7-026: one list of the results proved in Section S7.1
    (r"other than Theorems~\ref{M-n:suff}, \ref{M-thm:what-id}, \ref{M-n:passiveupper}, \ref{M-n:separation} "
     r"and~\ref{M-n:pilot}, which Section~\ref{app:headline} proves,",
     r"other than Theorems~\ref{M-n:suff}, \ref{M-thm:what-id}, \ref{M-n:passiveupper}, \ref{M-n:separation}(i)--(iii), "
     r"\ref{M-n:eqcut}(i)--(ii) and~\ref{M-n:pilot}, which Section~\ref{app:headline} proves,", 'R7-026'),
    # R7-030
    (r"the nonstructural zeros equalled the memory rates", r"the nonstructural zeros equaled the memory rates",
     'R7-030a'),
    (r"is the pilot's analogue of $\Psi$", r"is the pilot's analog of $\Psi$", 'R7-030b'),
    # R7-032: one paragraph on memory
    (r"\paragraph{Exponential memory.} The identification and cost results need memory to be a finite mixture of "
     r"exponentials. General completely monotone memory is not covered. This is the severe ill-posedness",
     r"\paragraph{Completely monotone memory.} Continuous mixtures, which the paragraph on memory above excludes, meet "
     r"the severe ill-posedness", 'R7-032'),
    # R6-010
    (r"\item \emph{A targeted halt in equilibrium} (Theorem~\ref{thm:eqhalt}).",
     r"\item \emph{A targeted halt with a fixed dealer pricing rule} (Theorem~\ref{thm:eqhalt}).", 'R6-010 list'),
    (r"\begin{theorem}[Targeted intervention in equilibrium]\label{thm:eqhalt}",
     r"\begin{theorem}[Targeted intervention with a fixed dealer pricing rule]\label{thm:eqhalt}", 'R6-010 title'),
    # R5-015: the restricted baseline values belong to the contribution columns
    (r"the last column gives $\phi_1$ for Foreign, Trust and Dealers (compared against restricted baseline estimates of "
     r"14, 4.2, $-$1.3, and 17).",
     r"the first four columns compare with the restricted baseline estimates of 14, 4.2, $-$1.3, and 17, and the last "
     r"column gives $\phi_1$ for Foreign, Trust and Dealers.", 'R5-015'),
    # R5-019: one measure of tails; the windows
    (r"their kurtosis is 19.4, against 3 for Gaussian noise.",
     r"their excess kurtosis is $16.4$ ($0$ for Gaussian noise). Windows are non-overlapping within each day, of the "
     r"length the estimator uses ($5$ changes for $K = 2$, $7$ for $K = 3$), about $6{,}000$ and $4{,}200$ windows in "
     r"all, and an average of $N$ windows draws them with replacement.", 'R5-019a'),
    (r"finite fourth moments ($\kappa_4 = 19.4$)", r"finite fourth moments (excess kurtosis $16.4$)", 'R5-019b'),
    # R7-021
    (r"from the elliptic formula of Section~\ref{sec:exactrate},", r"computed as in check~(a) of Section~"
     r"\ref{sec:exactrate},", 'R7-021 caption'),
    # R3-015
    (r"and a population meeting every hypothesis of (iv) (\texttt{thm73iv\_\allowbreak{}nonvacuous})",
     r"and a one-group population meeting every hypothesis of (iv) (\texttt{thm73iv\_\allowbreak{}nonvacuous})",
     'R3-015 S9'),
    # R7-018: no float inside the reference list
    (r"\begin{thebibliography}{99}", r"\clearpage" "\n" r"\begin{thebibliography}{99}", 'R7-018'),
    # R5-009: the bootstrap of the information ratio
    (r"\section{The barrier in a real market: protocol and sensitivity}\label{app:barrier}",
     r"\section{The barrier in a real market: protocol and sensitivity}\label{app:barrier}" "\n\n"
     r"\paragraph{A parameter bootstrap of the information ratio.} Post hoc and not registered (5~December 2026, "
     r"\nolinkurl{p1_ratio_interval_999_1205.py}): $999$ stationary date-block resamples of the development period "
     r"(mean block $20$ days, seed $20261207$). In each, the impact, the persistence and the class rules are "
     r"re-estimated and both divergence rates are recomputed with their closest single-memory comparators "
     r"re-optimized, while the tagged record's moments (filtered series, rows, residual covariance) are held at the "
     r"full sample, so the interval covers the uncertainty of the parameters, not of the record. The $95\%$ percentile "
     r"intervals are $[8.0 \times 10^{-15}, 1.0 \times 10^{-11}]$ for the price rate, $[1.7 \times 10^{-7}, 2.1 \times "
     r"10^{-6}]$ for the tag rate and $[1.8 \times 10^{5}, 3.3 \times 10^{7}]$ for their ratio, around point values "
     r"$1.7 \times 10^{-12}$, $7.9 \times 10^{-7}$ and $4.8 \times 10^{5}$ from the archived code on the re-extracted "
     r"panel ($242{,}141$ tagged rows). A first run with $199$ resamples gave $[1.7 \times 10^{5}, 4.1 \times 10^{7}]$.",
     'R5-009 S15'),
]

TECH_E = [
    # R7-004: what the appendix holds
    (r"It collects extensions that no argument of the main text needs,",
     r"It collects extensions, two steps that main results use (the proof of Supplement Proposition~"
     r"\ref{S-prop:nearcrit} in Section~\ref{app:nearcrit}, and the general-$K$ construction behind Main "
     r"Proposition~\ref{M-n:target}(ii) in Proposition~\ref{prop:targetK}),", 'R7-004'),
    # R7-024
    (r"(Revision~60, \texttt{tag\_welfare\_isGreatest}", r"(\nolinkurl{PublicationRevision60.lean}, "
     r"\texttt{tag\_welfare\_isGreatest}", 'R7-024 Rev60'),
    (r"\texttt{deterrence\_\allowbreak{}pays}, Revision~78,", r"\texttt{deterrence\_\allowbreak{}pays}, "
     r"\nolinkurl{PublicationRevision78.lean},", 'R7-024 Rev78'),
    (r"and cubic Taylor remainder are now checked in", r"and cubic Taylor remainder are checked in", 'R7-024 now'),
    # R7-006: the appendix's metadata
    (r"\hypersetup{pdftitle={Prices Reveal How Much, Not Who: Technical Appendix}}",
     r"\hypersetup{pdftitle={Prices Reveal How Much, Not Who: Technical Appendix}, pdfauthor={Pratik Niroula, Prashant "
     r"Niroula, Sujan Khatiwada}, pdfsubject={Technical Appendix}, pdfkeywords={algorithmic trading, feedback trading, "
     r"market supervision, identification, uniform cut}}", 'R7-006'),
]


# ------------------------------------------------------------------------- page budget: tighter wording, no loss -----
MAIN_F = [
    (r"A repeated version of the surveillance game, with a committed rule, is in Section~\ref{T-app:enforcement}; "
     r"reputation under incomplete information is left out.",
     r"Section~\ref{T-app:enforcement} treats a repeated version with a committed rule; reputation under incomplete "
     r"information is left out.", 'page conclusion c'),
    (r"Breach cascades and learning algorithms are treated in a companion note (Niroula et al., 2026c), and drifting "
     r"populations, hard position limits and saturating rules are outside this paper's results (the companion note "
     r"treats saturation and hard limits in part).",
     r"Drifting populations, hard position limits, saturating rules, breach cascades and learning algorithms are outside "
     r"this paper's results (a companion note, Niroula et al., 2026c, treats some of them).", 'page conclusion a'),
    (r"When the supervisor also chooses how hard to monitor (Proposition~\ref{S-prop:endogenous_supervisor}), high stakes "
     r"give Stackelberg collapse (no monitoring) under commitment for a supervisor paid for detection only; one that "
     r"values deterrence monitors (Proposition~\ref{T-prop:deterrence}). In the simultaneous game they give randomized "
     r"auditing in every equilibrium, with an equilibrium guaranteed when the smallest positive monitoring level is the "
     r"cheapest.",
     r"With an optimizing supervisor, high stakes give Stackelberg collapse (no monitoring) under commitment for a "
     r"supervisor paid for detection only (one that values deterrence monitors, Proposition~\ref{T-prop:deterrence}) and "
     r"randomized auditing in the simultaneous game (Proposition~\ref{S-prop:endogenous_supervisor}).",
     'page conclusion b'),
    (r"Stein (2009) analyzes it, and Dan\'{\i}elsson et al.\ (2022) ask what supervisors can see of homogeneous "
     r"algorithms; Hong and Stein (1999) model momentum traders with fixed rules, and Greenwood et al.\ (2015) show that "
     r"fire-sale policy needs composition, not only the aggregate. In heterogeneous-agent models a transaction tax in "
     r"one market can destabilize another while a uniform tax stabilizes both (Westerhoff and Dieci, 2006), and price "
     r"limits can calm or amplify speculation (Westerhoff, 2003; He and Westerhoff, 2005).",
     r"Stein (2009) analyzes it; Dan\'{\i}elsson et al.\ (2022) ask what supervisors see of homogeneous algorithms, Hong "
     r"and Stein (1999) model momentum traders with fixed rules, and Greenwood et al.\ (2015) show that fire-sale policy "
     r"needs composition. In heterogeneous-agent models a tax in one market can destabilize another while a uniform tax "
     r"stabilizes both (Westerhoff and Dieci, 2006), and price limits can calm or amplify speculation (Westerhoff, 2003; "
     r"He and Westerhoff, 2005).", 'page lit'),
    (r"The memory dependence of the incidence comes from levying the instrument on changes of exposure, whose variance "
     r"depends on memory: a quadratic charge levied on the flow $qy_t$ itself replaces $\nu\Sigma_\Delta$ by "
     r"$\nu\Sigma_y$ and gives $q^1/q^0 = b/(b + \nu)$ at every memory, an exact uniform cut. Desks that target holdings "
     r"fall under the caveat of Section~\ref{sec:model}; which reading fits a given desk we leave open.",
     r"The memory dependence of the incidence comes from levying the instrument on changes of exposure: a quadratic "
     r"charge on the flow $qy_t$ itself replaces $\nu\Sigma_\Delta$ by $\nu\Sigma_y$ and is an exact uniform cut, "
     r"$q^1/q^0 = b/(b + \nu)$ at every memory. Desks that target holdings fall under the caveat of "
     r"Section~\ref{sec:model}.", 'page R6-002'),
    (r"The truncation exponent at the post-cut root, $\gamma(D_\theta)/2$ ($0.44$, $0.45$, $0.45$), lies inside the "
     r"interval at $\Delta\eta = 0.1$ only. A fixed two-group population is finite-dimensional, so the minimax exponent "
     r"$h(D_\theta)/2$ ($0.46$ to $0.47$) of Theorem~\ref{n:exactrate}, whose populations grow with $T$, is not a "
     r"benchmark for these slopes.",
     r"Only at $\Delta\eta = 0.1$ does the interval contain $\gamma(D_\theta)/2$ ($0.44$ to $0.45$), the truncation "
     r"exponent at the post-cut root; the minimax exponent $h(D_\theta)/2$ ($0.46$ to $0.47$) concerns populations that "
     r"grow with $T$ and is no benchmark for a fixed two-group population.", 'page R5-005'),
]


# ----------------------------------------------------------------- round 4, batch G: the remaining minor findings -----
MAIN_G = [
    (r"is the analogue of data informativity", r"is the analog of data informativity", 'R7-030 main'),
    # R7-035: one colour for links in print
    (r"  linkcolor=black,", "  linkcolor=black,\n  filecolor=black,", 'R7-035 main'),
    # R6-015, R7-031: the limit variable
    (r"with an expected fine $\pi_F$ it tends to $V_A\min\{1, \pi_F/b_{\mathcal{H}}\}$",
     r"with an expected fine $\pi_F$ it tends to $V_A\min\{1, \pi_F/b_{\mathcal{H}}\}$ as $c_{\mathrm{R}} \to 0$",
     'R6-015'),
    # R7-017: the entry's date
    (r"Working paper, Minnesota State University, Mankato", r"Working paper, Minnesota State University, Mankato, 2026",
     'R7-017 date'),
    # R2-011: why the tap-error slope is shallower than -1/2
    (r"and fall like $T^{-0.42}$ (standard error $0.01$).",
     r"and fall like $T^{-0.42}$ (standard error $0.01$), shallower than $T^{-1/2}$ because the truncation bias "
     r"$8\sqrt L\rho_L/\mathfrak{m}^2$ of Theorem~\ref{n:passiveupper} is not negligible at the largest $T$ with "
     r"memories up to $0.8$ and $30$ lags.", 'R2-011'),
    # R7-022: the Fisher range the estimator needs
]

SUPP_G = [
    (r"\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}",
     r"\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black,"
     r"filecolor=blue!50!black]{hyperref}", 'R7-035 supp'),
    # R7-013: subsection numbers no longer collide with result numbers
    (r"\renewcommand{\thesection}{S\arabic{section}}",
     r"\renewcommand{\thesection}{S\arabic{section}}\renewcommand{\thesubsection}{\thesection(\alph{subsection})}",
     'R7-013 supp'),
    # R1-004: the rates of the two rows
    (r"Gauss pair, $0.01,0.01$ & 0.5759", r"Gauss pair, $0.01,0.01$ at $0.6\pm0.2/\sqrt3$ & 0.5759", 'R1-004a'),
    (r"Radau pair, $0.005,0.015$ & 0.5743", r"Radau pair, $0.005,0.015$ at $0.4, 0.667$ & 0.5743", 'R1-004b'),
    # R1-011
    (r"On the principal monotone branch $D \in (\max(D_{\min}, \max_i r_i), 1]$,",
     r"On the admissible interval $D \in (\max(D_{\min}, \max_i r_i), 1]$,", 'R1-011 S8.1'),
    # R1-018: individual kernels are not the impact
    (r"f_{j,t}=\sum_{m<t}\kappa^{(j)}_m\,s_{t-1-m},\qquad \kappa^{(j)}=(\kappa^{(j)}_0,\kappa^{(j)}_1,\ldots)\ "
     r"\text{arbitrary real sequences}," "\n" r"\]" "\n" r"and write $k=\sum_j\kappa^{(j)}$",
     r"f_{j,t}=\sum_{m<t}k^{(j)}_m\,s_{t-1-m},\qquad k^{(j)}=(k^{(j)}_0,k^{(j)}_1,\ldots)\ "
     r"\text{arbitrary real sequences}," "\n" r"\]" "\n" r"and write $k=\sum_jk^{(j)}$", 'R1-018 kernels'),
]

TECH_G = [
    (r"\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}",
     r"\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black,"
     r"filecolor=blue!50!black]{hyperref}", 'R7-035 tech'),
    (r"\renewcommand{\thesection}{T\arabic{section}}",
     r"\renewcommand{\thesection}{T\arabic{section}}\renewcommand{\thesubsection}{\thesection(\alph{subsection})}",
     'R7-013 tech'),
]


def _class_subscript(t):
    """R7-010: in Section 8.2 the tagged classes are indexed by j, so r_c and w_c no longer collide with the center."""
    i = t.index(r'\label{sec:taiwan}')
    j = t.index(r'\subsection{Class reports and supervisory episodes}')
    s = t[i:j]
    s = _r(s, r"In this section the subscript $c$ indexes the three tagged classes, so $r_c$ and $w_c$ are class "
              r"persistences and responses, not the center of Section~\ref{sec:cost},",
           r"In this section the subscript $j$ indexes the three tagged classes,", 'main R7-010 sentence')
    s, n = re.subn(r'(?<=[A-Za-z}])_c(?![A-Za-z0-9])', '_j', s)
    s, k = re.subn(r'_\{c,', '_{j,', s)
    n += k
    STATS['main R7-010 renamed'] = n
    return t[:i] + s + t[j:]


def _refs_two_columns(t):
    """Page budget (main text at most 40 pages): the reference list is set in two columns."""
    t = _r(t, "\\usepackage{tabularx}\n", "\\usepackage{tabularx}\n\\usepackage{multicol}\n", 'main multicol package')
    t = _r(t, "\\usepackage{caption}\n", "\\usepackage{caption}\n\\captionsetup{font=small}\n", 'main caption size')
    a = t.index(r'\section*{References}')
    i = t.index(r'\begin{list}', a)
    j = t.index(r'\end{list}', i) + len(r'\end{list}')
    t = t[:i] + t[i:j].replace(r'{\footnotesize\selectfont', r'{\footnotesize\linespread{0.95}\selectfont', 1) + t[j:]
    j = t.index(r'\end{list}', i) + len(r'\end{list}')
    return (t[:i] + "\\setlength{\\premulticols}{10pt}\\setlength{\\multicolsep}{4pt}\n\\begin{multicols}{2}\n"
            + t[i:j] + "\n\\end{multicols}" + t[j:])


def main_text(t):
    t = _apply(_apply(_apply(_apply(t, MAIN, 'main'), MAIN_B, 'main'), MAIN_C, 'main'), MAIN_D, 'main')
    t = _apply(_apply(_apply(t, MAIN_E, 'main'), MAIN_F, 'main'), MAIN_G, 'main')
    t = _class_subscript(t)
    return _refs_two_columns(_main_refs(_table3(t)))


def supplement(t):
    t = _span_delta(_apply(_apply(_apply(t, SUPP, 'supp'), SUPP_B, 'supp'), SUPP_C, 'supp'))
    t = _apply(_apply(t, SUPP_E, 'supp'), SUPP_G, 'supp')
    return _main_prefix(t, 'supp R7-014 Main prefix')


def technical(t):
    t = _apply(_apply(_apply(_apply(t, TECH, 'tech'), TECH_C, 'tech'), TECH_E, 'tech'), TECH_G, 'tech')
    return _main_prefix(t, 'tech R4-017 Main prefix')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
