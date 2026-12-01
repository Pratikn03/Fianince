"""Pass of 1 December 2026: wording that matches what the Lean closure (Revisions 35-45) proves.

Applies the 22 changes of the independent recheck (leanbuild/fresh/manuscript_changes_1201.md) to the main text,
the Online Supplement, the Technical Appendix registers and the archive table lean_mapping_table.tex.
Revisions 39h and 39i are superseded by 45a and 45b and are not cited.

Numbering in the comments: 5.4 = n:thm_eqreduced, 6.1 = n:cost, 6.2 = n:passiveupper, 7.1 = n:separation,
7.2 = n:target, 7.3 = n:eqcut, 7.4 = n:exactrate, 7.5 = n:pilot, 7.7 = n:crowding.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'lean_closure_1201: expected {count} occurrence(s), found {n}: {old[:90]!r}')
    return t.replace(old, new)


def _row(doc, label, prefix, new_row):
    """Replace the one row of the longtable labelled `label` whose line starts with `prefix`."""
    a = doc.find(r'\label{' + label + '}')
    if a < 0:
        raise SystemExit(f'lean_closure_1201: table {label} not found')
    b = doc.index(r'\end{longtable}', a)
    lines = doc[a:b].split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith(prefix)]
    if len(hits) != 1:
        raise SystemExit(f'lean_closure_1201: expected one row {prefix!r} in {label}, found {len(hits)}')
    lines[hits[0]] = new_row + r'\\'
    return doc[:a] + '\n'.join(lines) + doc[b:]


def _cell(doc, label, prefix, old, new):
    """Replace text inside the one row of table `label` that starts with `prefix`."""
    a = doc.find(r'\label{' + label + '}')
    b = doc.index(r'\end{longtable}', a)
    lines = doc[a:b].split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith(prefix)]
    if len(hits) != 1:
        raise SystemExit(f'lean_closure_1201: expected one row {prefix!r} in {label}, found {len(hits)}')
    lines[hits[0]] = _rep(lines[hits[0]], old, new)
    return doc[:a] + '\n'.join(lines) + doc[b:]


def tt(*names):
    """Declaration names in the claims_full style (break points after underscores)."""
    return ', '.join(r'\texttt{' + n.replace('_', r'\_\allowbreak{}') + '}' for n in names)


# ------------------------------------------------------------------------------------------------- main text ---

PASSIVEUPPER_PROOF_OLD = r"""(a) For a stationary Gaussian record each entry of $\hat\Gamma - \Gamma$ has variance at most $2 T^{-1} \sum_u \gamma(u)^2$, so $E\|\hat\Gamma - \Gamma\|_F^2 \le 2 L^2 \sigma^4 / (m^4 T)$; by Chebyshev's inequality $\|\hat\Gamma - \Gamma\|_{\mathrm{op}} \le \sigma^2/8$, hence $\|\hat\Gamma^{-1}\|_{\mathrm{op}} \le 8/\sigma^2$, with probability at least $1 - 128 L^2/(m^4 T) \ge 1 - \beta$. (b) $\varepsilon_t$ is independent of $(X_s, \varepsilon_s, X_t)$ for $s < t$, so $E\|T^{-1} \sum_t X_t \varepsilon_t\|^2 = L \gamma(0) \sigma^2 / T$, and this norm is at most $\sigma^2 \sqrt{L/(m^2 T \beta)}$ with probability at least $1 - \beta$. (c) $\operatorname{Var} \varrho_t \le \rho_L^2 \gamma(0)$ with $\rho_L \ge \sum_{j \ge L} \theta_j$, so $E\|T^{-1} \sum_t X_t \varrho_t\| \le \sqrt{L}\, \gamma(0) \rho_L$, and this norm is at most $\sqrt{L}\, \sigma^2 \rho_L / (m^2 \beta)$ with probability at least $1 - \beta$. On the intersection, $\|\hat\theta - \theta_{0:L-1}\|_2 \le 8\sqrt{L}\{(m\sqrt{T\beta})^{-1} + \rho_L/(m^2\beta)\}$, the displayed bound;"""

PASSIVEUPPER_PROOF_NEW = r"""(a) For a stationary Gaussian record each entry of $\hat\Gamma - \Gamma$ has variance at most $2 T^{-1} \sum_u \gamma(u)^2$, so $E\|\hat\Gamma - \Gamma\|_F^2 \le 2 L^2 \sigma^4 / (m^4 T)$; by Chebyshev's inequality $\|\hat\Gamma - \Gamma\|_{\mathrm{op}} \le \sigma^2/8$, hence $\|\hat\Gamma^{-1}\|_{\mathrm{op}} \le 8/\sigma^2$, with probability at least $1 - 128 L^2/(m^4 T) \ge 1 - \beta$. (b) Let $\zeta = T^{-1}\sum_t X_t(\varrho_t + \varepsilon_t)$ and $\bar\zeta = E\zeta = E X_t\varrho_t$. Each entry of $\zeta - \bar\zeta$ is a centred quadratic form in the Gaussian record, with a matrix of squared Frobenius norm at most $(1 + a + \sum_j\theta_j)^2/T \le 4/T$; the Gaussian second-moment identity bounds its variance by twice the squared operator norm of the record's covariance, at most $\sigma^4/m^4$, times that norm. Chebyshev's inequality gives $\|\zeta - \bar\zeta\| \le 2\sqrt2\,\sigma^2\sqrt L/(m^2\sqrt{T\beta})$ with probability at least $1 - \beta$. (c) Deterministically, $\|\bar\zeta\| \le \sqrt{L}\,\gamma(0)\sum_{j \ge L}\theta_j \le \sqrt{L}\,\sigma^2\rho_L/m^2$. On the intersection of (a) and (b), $\|\hat\theta - \theta_{0:L-1}\|_2 \le (8/\sigma^2)(\|\zeta - \bar\zeta\| + \|\bar\zeta\|) \le 8\sqrt{L}\{2\sqrt2/(m^2\sqrt{T\beta}) + \rho_L/m^2\}$, the displayed bound;"""

PASSIVEUPPER_I_OLD = r"""\emph{(i)} Take the least $L$ with $8 L \rho_L / (m^2 \beta) + \rho_L \le \epsilon/2$, of order $\log(1/(\epsilon\beta))$, and
\[ T \ge \max\{256 L^2 / (m^2 \beta \epsilon^2),\ 128 L^2/(m^4\beta)\}. \]"""

PASSIVEUPPER_I_NEW = r"""\emph{(i)} Since $\rho_L = B\bar r^L$ and $8L\rho_L/m^2 = AL\bar r^L$, the bound on $L$ gives $\rho_L(8L/m^2 + 1) = (AL + B)\bar r^L \le \epsilon/2$, and $T \ge 2048L^2/(m^4\beta\epsilon^2)$ gives $16\sqrt2\,L/(m^2\sqrt{T\beta}) \le \epsilon/2$. These are the two parts of $\kappa\sqrt L\,\|\hat k - k_{0:L-1}\|_2 + \rho_L$."""

PASSIVEUPPER_II_OLD = r"""Prony's method returns every weight to within $C_P \tau (\Delta\eta)^{-(2K-1)}$. Set $\epsilon_0 = c_0 C_P$ and $\tau = \epsilon (\Delta\eta)^{2K-1} / C_P$. On the class, rates are at most $\bar r = r_c + \Delta\eta_0 \max_{s,i} |s_i| < 1$ and total weight at most $K w_{\max}$. Take the least $L \ge 2K$ with $8\sqrt{L}\, \rho_L / (\kappa m^2 \beta) \le \tau/2$, of order $\log(1/(\epsilon\beta\Delta\eta))$, and
\[ T \ge \max\{256 L / (\kappa^2 m^2 \beta \tau^2),\ 128 L^2/(m^4\beta)\}, \]"""

PASSIVEUPPER_II_NEW = r"""Prony's method returns every memory offset and weight to within $C_P \tau (\Delta\eta)^{-(2K-1)}$. Set $\epsilon_0 = c_0 C_P$ and $\tau = \epsilon (\Delta\eta)^{2K-1} / C_P$. On the class, rates are at most $\bar r = r_c + \Delta\eta_0 \max_{s,i} |s_i| < 1$ and total weight at most $K w_{\max}$. Take the least $L \ge 2K$ with $8\sqrt{L}\, \rho_L / (\kappa m^2) \le \tau/2$, of order $\log(1/(\epsilon\Delta\eta))$, and
\[ T \ge \max\{2048 L / (\kappa^2 m^4 \beta \tau^2),\ 128 L^2/(m^4\beta)\}, \]"""


def main_text(t):
    # item 11: Theorem 6.1(i)
    t = _rep(t, r"whose Kullback--Leibler divergence per observation is of exact order $(\Delta\eta)^{4K-2}$.",
             r"whose Kullback--Leibler divergence rate per observation is of exact order $(\Delta\eta)^{4K-2}$ for small $\Delta\eta$, and whose divergence over $T$ observations is at most $CT(\Delta\eta)^{4K-2}$.")
    # item 8: Theorem 6.2, main display
    t = _rep(t, r"""For $\beta \in (0, 1/3)$ and $T \ge 128 L^2 / (m^4 \beta)$, with probability at least $1 - 3\beta$,
\[
  \|\hat k - (k_0, \dots, k_{L-1})\|_2 \le \frac{8\sqrt{L}}{\kappa}\Bigl(\frac{1}{m\sqrt{T\beta}} + \frac{\rho_L}{m^2 \beta}\Bigr),""",
             r"""For $\beta > 0$ and $T \ge 128 L^2 / (m^4 \beta)$, with probability at least $1 - 2\beta$,
\[
  \|\hat k - (k_0, \dots, k_{L-1})\|_2 \le \frac{8\sqrt{L}}{\kappa}\Bigl(\frac{2\sqrt2}{m^2\sqrt{T\beta}} + \frac{\rho_L}{m^2}\Bigr),""")
    # item 9: Theorem 6.2(i)
    t = _rep(t, r"""\emph{The budget.} With $L$ of order $\log(1/(\epsilon\beta))$, $|\hat S - S| \le \epsilon$ with probability at least $1 - 3\beta$ once $T \ge C \epsilon^{-2} \beta^{-1} \log^2(1/(\epsilon\beta))$, whatever the number of groups and the spacing of their memories.""",
             r"""\emph{The budget.} Let $\ell = \log(1/\bar r)$, $A = 8\kappa\bar W/\{(1 - \bar r)m^2\}$ and $B = \kappa\bar W/(1 - \bar r)$. With $L \ge (2/\ell)\log\{2(2A/\ell + B)/\epsilon\}$, $|\hat S - S| \le \epsilon$ with probability at least $1 - 2\beta$ once $T \ge \max\{128L^2/(m^4\beta),\ 2048L^2/(m^4\beta\epsilon^2)\}$, whatever the number of groups and the spacing of their memories.""")
    # item 10: Theorem 6.2(ii)
    t = _rep(t, r"""recovers every weight to accuracy $\epsilon \in (0, \epsilon_0]$ with probability at least $1 - 3\beta$ once $L$ is of order $\log(1/(\epsilon\beta\Delta\eta))$ and
  \[
    T \ge C \epsilon^{-2} \beta^{-1} (\Delta\eta)^{-(4K-2)} \log\frac{1}{\epsilon\beta\Delta\eta}.
  \]""",
             r"""recovers every memory offset and weight to accuracy $\epsilon \in (0, \epsilon_0]$ with probability at least $1 - 2\beta$ once $L$ is of order $\log(1/(\epsilon\Delta\eta))$ and
  \[
    T \ge C \epsilon^{-2} \beta^{-1} (\Delta\eta)^{-(4K-2)} \log\frac{1}{\epsilon\Delta\eta}.
  \]""")
    # item 8: the proof of Theorem 6.2 in Appendix A gives the constants above
    t = _rep(t, PASSIVEUPPER_PROOF_OLD, PASSIVEUPPER_PROOF_NEW)
    t = _rep(t, PASSIVEUPPER_I_OLD, PASSIVEUPPER_I_NEW)
    t = _rep(t, PASSIVEUPPER_II_OLD, PASSIVEUPPER_II_NEW)
    # item 8 (quoted bound): Theorem 7.1(i)
    t = _rep(t, r"the record estimates $S$ to accuracy $\epsilon$ with probability at least $1 - 3\beta$ once $T \ge C\epsilon^{-2}\beta^{-1}\log^2(1/(\epsilon\beta))$,",
             r"the record estimates $S$ to accuracy $\epsilon$ with probability at least $1 - 2\beta$ once $T \ge C\epsilon^{-2}\beta^{-1}\log^2(1/\epsilon)$,")
    # item 15: Theorem 7.1(ii), upper bound
    t = _rep(t, r"on the compact classes of Theorem~\ref{n:cost}(iii), a record of that length up to a logarithm suffices.",
             r"on the compact classes of Theorem~\ref{n:cost}(iii), a record of that length up to a logarithm suffices to recover the composition to any fixed accuracy, and hence to decide.")
    # item 7: Theorem 7.3(iv)
    t = _rep(t, r"in~(iv) the reconstruction formula and the deterministic error steps are machine-checked, and the bound on the estimated coefficients is proved on paper (Table~\ref{S-tab:claims}).",
             r"part~(iv) is machine-checked end to end for finite populations, from the stationary Gaussian law of the record (Table~\ref{S-tab:claims}).")
    # item 6: Theorem 7.4(ii)
    t = _rep(t, r"Suppose the population $M_0$ meets the hypotheses with strict inequalities, its pre-cut principal root is simple,",
             r"Suppose the population $M_0$ meets the hypotheses with strict inequalities, its memory rates are not all equal to $\bar r$, its pre-cut principal root is simple,")
    # item 5: the sentence after Theorem 7.4
    t = _rep(t, r"Lean checks the return-autocovariance inversion under geometric decay, the slit-distance and scalar optimization inequalities, the numerical testing constant, and the post-cut root error given a residual bound. The statistical rates are proved on paper.",
             r"For finite populations, part~(i) is machine-checked from the Gaussian law of the price record, with the rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, and parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record, with $h$ given by the elliptic formula of Section~\ref{S-sec:exactrate}; (iii) is checked for a grid version of the estimator, and for the price record with the innovation variance in a known band. The identification of $h$ with harmonic measure is proved on paper.")
    # item 17: Theorem 7.5(ii), passive version
    t = _rep(t, r"from $N_0 = N_1 = O(\sigma^2 \kappa^2 \epsilon^{-2} \log(1/\epsilon) \log(1/\beta))$ records, whatever the number of groups and their spacing.",
             r"from $N_0 = N_1 = O(\sigma^2 \kappa^2 \epsilon^{-2} \log(1/\epsilon) \log(1/\beta))$ records, or from one passive record in each regime at rate $O(\epsilon^{-2}\beta^{-1}\log^2(1/\epsilon))$, whatever the number of groups and their spacing.")
    # item 18: Theorem 7.5(iii) is for tap records
    t = _rep(t, r"\emph{Composition across the cut.} On the compact classes of Theorem~\ref{n:cost}(iii), $M_{\bar R}$ is recovered",
             r"\emph{Composition across the cut.} From tap records, on the compact classes of Theorem~\ref{n:cost}(iii), $M_{\bar R}$ is recovered")
    # item 19: Theorem 7.5(iv)
    t = _rep(t, r"so the rate is that of Theorem~\ref{n:eqcut}(iv) rather than parametric, but it does not depend on the spacing.",
             r"so the rate is $(\log T)^{3/2}T^{-\gamma/2}$, that of Theorem~\ref{n:eqcut}(iv) up to a factor $(\log T)^{1/2}$, rather than parametric, but it does not depend on the spacing.")
    # item 20: Theorem 7.7(iii)
    t = _rep(t, r"no pure-strategy equilibrium exists for large $N$, and monitoring is randomized.",
             r"no pure-strategy equilibrium exists for large $N$, so any equilibrium randomizes monitoring (existence is not shown).")
    return t


# ------------------------------------------------------------------------------------------------ supplement ---

def supplement(doc):
    """Online Supplement (after the split into supplement and Technical Appendix)."""
    # items 12-13: Theorem prop:passive
    doc = _rep(doc, r"\item For the moment-matched two-group economies $\theta_0,\theta_1$ defined below, holding $\tau\ne0$ fixed as $\Delta\eta\to0$, $I=\Theta(\tau^2(\Delta\eta)^6)$.",
               r"\item For the moment-matched two-group economies $\theta_0,\theta_1$ defined below, $I=\Theta((\Delta\eta)^6)$ at fixed $\tau\ne0$ as $\Delta\eta\to0$, with $I\ge c\tau^2(\Delta\eta)^6$.")
    doc = _rep(doc, r"needs $T=\Omega(\delta^{-4})$, $T=\Omega(\tau^{-2}(\Delta\eta)^{-6})$ and $T=\Omega((\Delta\eta)^{-(4K-2)})$ respectively,",
               r"needs $T=\Omega(\delta^{-4})$, $T=\Omega((\Delta\eta)^{-6})$ (with constants depending on $\tau$) and $T=\Omega((\Delta\eta)^{-(4K-2)})$ respectively,")
    doc = _rep(doc, r"and both errors decay at the Chernoff-information rate, which is of the same order in the separation.",
               r"and both errors decay at least at the Chernoff-information rate $C$, with $I/(2B(B+1)^2)\le C\le I$ for $B=((1+s)/(1-s))^2$ and $s<1$ the stability index of the family, so $C$ is of the same order in the separation.")
    # item 8: Step 1 of the proof of Theorem 7.3(iv)
    doc = _rep(doc, r"Hence, with probability at least $1 - 3\beta$ and for $T \ge 128L^2/(m^4\beta)$, $E_\phi = \|\hat\phi - \phi_{0:L-1}\|_2 \le 8\sqrt L\{(m\sqrt{T\beta})^{-1} + \rho_L/(m^2\beta)\}$",
               r"Hence, with probability at least $1 - 2\beta$ and for $T \ge 128L^2/(m^4\beta)$, $E_\phi = \|\hat\phi - \phi_{0:L-1}\|_2 \le 8\sqrt L\{2\sqrt2/(m^2\sqrt{T\beta}) + \rho_L/m^2\}$")
    # item 7: end of the proof of Theorem 7.3(iv)
    doc = _rep(doc, r"This last step is machine-checked for any estimate of $S_M$ within $\eta \le s_0/2$ of it on $J$; Step~1 and the Lipschitz bound of the map~\eqref{eq:SMfromphi} are proved here only.",
               r"For finite populations the whole of part~(iv) is machine-checked, from the stationary Gaussian law of the record.")
    # item 4: Lemma A is machine-checked; the duality equality is not
    doc = _rep(doc, r"\paragraph{Lemma A (lower bound on the modulus).} For real $z \in (\bar r, 1)$ there are $c, \delta_0 > 0$ with $\omega_z(\delta, B) \ge c\,B^{1 - h(z)}\{\delta/\log^{1/2}(B/\delta)\}^{h(z)}$ for $\delta \le \delta_0 B$.",
               r"\paragraph{Lemma A (lower bound on the modulus).} For real $z \in (\bar r, 1)$ there are $c, \delta_0 > 0$ with $\omega_z(\delta, B) \ge c\,B^{1 - h(z)}\{\delta/\log^{1/2}(B/\delta)\}^{h(z)}$ for $\delta \le \delta_0 B$. Lemma~A is machine-checked, with $h$ given by the elliptic formula below; the duality equality~\eqref{eq:exactdual} is proved on paper only.")
    # item 3: Lemma B, statement
    doc = _rep(doc, r"in particular $\omega_z(\delta, B)$ is at most the same bound.",
               r"in particular $\omega_z(\delta, B)$ is at most the same bound. For real compact $K \subset (\bar r, 1)$, with $h$ given by the elliptic formula below, Lemma~B is machine-checked.")
    # item 1: Lemma B, proof
    doc = _rep(doc, r"then $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection.",
               r"then $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection. Lean constructs $\Psi = \Phi^{-1}$ explicitly and proves injectivity and the boundary correspondence; surjectivity, and the identity for non-real $w$, are proved on paper only.")
    # item 2: the elliptic formula
    doc = _rep(doc, r"Since $x$ decreases strictly with $z$, $h$ increases strictly.",
               r"Since $x$ decreases strictly with $z$, $h$ increases strictly. Lean takes $h$ to be this expression and proves it continuous, strictly increasing, in $(0,1)$, larger than $\gamma$, and equal to the annular coordinate of an explicit conformal map; its identification with the harmonic measure is proved on paper only.")
    # item 20: Proposition prop:endogenous_supervisor
    doc = _rep(doc, r"monitoring size $\alpha \in \{0\} \cup [\alpha_{\min}, \bar{\alpha}]$ ($\alpha_{\min} > 0$)",
               r"monitoring size $\alpha \in \{0\} \cup [\alpha_{\min}, \bar{\alpha}]$ ($0 < \alpha_{\min} \le \bar\alpha < 1/2$)")
    doc = _rep(doc, r"a two-sided composite-null GLRT ($P_{\mathrm{d}}(J) - \alpha = c_2 J + O(J^2)$, $c_2 > 0$)",
               r"the two-sided normal test ($P_{\mathrm{d}}(J) - \alpha = c_2 J + O(J^2)$, $c_2 > 0$)")
    doc = _rep(doc, r"no pure-strategy Nash equilibrium exists for large $N$; equilibrium requires randomized monitoring ($p^* > 0$) leaving traders indifferent.",
               r"no pure-strategy Nash equilibrium exists for large $N$, so any equilibrium randomizes monitoring.")
    doc = _rep(doc, r"Under a two-sided $\chi^2$ GLRT, odd first-order terms cancel",
               r"Under the two-sided normal test, odd first-order terms cancel")
    doc = _rep(doc, r"hence no pure Nash equilibrium exists and randomized monitoring $p^* \in (0, 1)$ obtains.",
               r"hence no pure Nash equilibrium exists, and any equilibrium randomizes monitoring (existence is not shown).")
    return doc


# --------------------------------------------------------------------------------------------------- registers ---

EXACTRATE_OLD_NAMES = ('geometric_acov_inversion', 'geometric_acov_truncation', 'modulus_tradeoff',
                       'joukowski_slit_distance', 'bretagnolle_huber_one_twelfth', 'post_cut_root_error')
H_NOTE = r'$h$ is the elliptic formula; its identification with harmonic measure is on paper'

# (prefix of the row, supplement row, Technical Appendix row)
SUPP_ROWS = {
    r'Thm.~\ref{M-n:thm_eqreduced} &':
        r'Thm.~\ref{M-n:thm_eqreduced} & reduced form, realization, transmission zeros in~(ii), global measure bijection in~(iii), and the minimax lower bound in~(iv), for reset experiments and for one passive record & --- & ---',
    r'Thm.~\ref{M-n:cost} &':
        r'Thm.~\ref{M-n:cost} & Rodrigues/Rolle Gauss and Gauss--Radau rules for every $K\ge 2$, $(\Delta\eta)^{2K-1}$ lower gap, reset and passive finite-$T$ $(\Delta\eta)^{-(4K-2)}$ bounds, the stationary divergence rate and its exact order $(\Delta\eta)^{4K-2}$ for small $\Delta\eta$, the bound $CT(\Delta\eta)^{4K-2}$ over $T$ observations, Prony upper bound & stability index below one; sub-Gaussian, independent noise & ---',
    r'Thm.~\ref{M-n:passiveupper} &':
        r'Thm.~\ref{M-n:passiveupper} & the displayed bound with probability $1-2\beta$ and the record lengths in (i) and (ii), from the stationary Gaussian law of the record & memories in $[0, \bar r]$ & ---',
    r'Thm.~\ref{M-n:separation} &':
        r'Thm.~\ref{M-n:separation} & through its parts; (ii) the lower bounds, and recovery of the composition from a record of length of order $\log(1/\Delta\eta)(\Delta\eta)^{-(4K-2)}$; (iii) the reset estimate of the budget in full & (ii): a factor $\beta^{-1}$ in the record length; (iii): noise sub-Gaussian, independent across records and dates & (ii): the step from the recovered composition to the decision',
    r'Prop.~\ref{M-n:target} &':
        r'Prop.~\ref{M-n:target} & (i); (ii) and (iii) for every $K\ge 2$, from reset and from stationary passive records; (iii) with the constant $\kappa W/K^2$ on a Gauss--Legendre/Gauss--Radau pair & --- & ---',
    r'Thm.~\ref{M-n:eqcut} &':
        r'Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations; (iv) end to end for finite populations, from the stationary Gaussian law of the record & (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & the numerical checks',
    r'Thm.~\ref{M-n:exactrate} &':
        r'Thm.~\ref{M-n:exactrate} & for finite populations, (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, (ii) and (iii) from either record, (iii) for a grid version of the estimator; Lemma~A; Lemma~B for real $K$; the properties of $h$, including $h>\gamma$; the inversion, modulus, slit-distance, testing and root-error steps & ' + H_NOTE + r'; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & identification of $h$ with harmonic measure; surjectivity of the conformal map; the duality equality~\eqref{eq:exactdual}; the numerical checks',
    r'Thm.~\ref{M-n:pilot} &':
        r'Thm.~\ref{M-n:pilot} & (i) via Prop.~\ref{M-n:target}; before-minus-pilot taps; (ii) from tap records and from one passive record per regime; (iii) from tap records, one group per side and general group counts; (iv) the correction and the rate $(\log T)^{3/2}T^{-\gamma/2}$ & finite populations; Gaussian tap noise & ---',
}

TECH_ROWS = {
    r'Thm.~\ref{M-n:thm_eqreduced} &':
        r'Thm.~\ref{M-n:thm_eqreduced} & reduced form, realization, transmission zeros in~(ii), global measure bijection in~(iii), and uniform minimax lower bound in~(iv) (' + tt('p1_eq_realize_D', 'p1_eq_scaled_cohort', 'p1_eqreduced_transmission_zeros', 'p1_eqreduced_measure_bijection', 'p1_eqreduced_minimax_lower_bound_uniform') + r'); (iv) explicit, for reset experiments and one passive record (' + tt('eqreduced_iv_explicit') + r') & --- & ---',
    r'Thm.~\ref{M-n:cost} &':
        r'Thm.~\ref{M-n:cost} & Rodrigues/Rolle Gauss and Gauss--Radau rules for every $K\ge 2$ (' + tt('p1_gauss_radau_general_K_exists') + r'), $(\Delta\eta)^{2K-1}$ lower gap (' + tt('p1_kcohort_response_l2_lower_bound') + r'), reset and passive finite-$T$ $(\Delta\eta)^{-(4K-2)}$ bounds (' + tt('p1_thm_kcohort_gauss_radau_every_K', 'p1_thm_passive_cost_gauss_radau_every_K') + r'), Whittle integrand sandwich (' + tt('p1_whittle_kl_integrand_sandwich') + r'), the stationary divergence rate and its exact order $(\Delta\eta)^{4K-2}$ for small $\Delta\eta$ (' + tt('passive_gauss_radau_exact_order') + r'), the bound $CT(\Delta\eta)^{4K-2}$ over $T$ observations (' + tt('passive_class_record_kl_le') + r'), Prony upper bound (' + tt('p1_thm_prony_upper_bound') + r'); Theorem~\ref{S-prop:passive}: divergence orders, $I\ge c\tau^2(\Delta\eta)^6$ in (ii), Stein exponent and $I/(2B(B+1)^2)\le C\le I$ (' + tt('passive_tau_pair_exponents', 'stein_exponent_limit', 'passive_class_error_exponents') + r') & stability index below one; sub-Gaussian, independent noise & the converse of the Chernoff bound (not claimed)',
    r'Thm.~\ref{M-n:passiveupper} &':
        r'Thm.~\ref{M-n:passiveupper} & the displayed bound with probability $1-2\beta$ (' + tt('passive_record_rate') + r'); the record lengths in (i) (' + tt('passive_budget_record_length') + r') and (ii) (' + tt('passive_prony_recovery', 'passive_prony_record_length') + r'), all from the stationary Gaussian law of the record; earlier steps (' + tt('p1_symbol_bounds', 'p1_passive_budget_rate', 'p1_passive_taps_rate') + r') & memories in $[0, \bar r]$ & ---',
    r'Thm.~\ref{M-n:separation} &':
        r'Thm.~\ref{M-n:separation} & through its parts; (ii) recovery of the composition from a record of length of order $\log(1/\Delta\eta)(\Delta\eta)^{-(4K-2)}$ (' + tt('thm_7_1_ii_upper_log') + r'); (iii) the reset estimate of the budget in full (' + tt('p1_thm_reset_budget') + r'); passive finite-$T$ divergence and Whittle sandwich (' + tt('p1_thm_passive_cost_gauss_radau_every_K', 'p1_whittle_kl_integrand_sandwich') + r') & (ii): a factor $\beta^{-1}$ in the record length; (iii): noise sub-Gaussian, independent across records and dates & (ii): the step from the recovered composition to the decision',
    r'Prop.~\ref{M-n:target} &':
        r'Prop.~\ref{M-n:target} & (i) \texttt{target\_\allowbreak{}uniform\_\allowbreak{}iff}; (ii) \texttt{no\_\allowbreak{}common\_\allowbreak{}zero}, \texttt{node\_\allowbreak{}no\_\allowbreak{}recur}, \texttt{weight\_\allowbreak{}from\_\allowbreak{}lagrange}, quasi-orthogonal exactness and rational level-set finiteness (\texttt{p1\_\allowbreak{}quasi\_\allowbreak{}orthog\_\allowbreak{}quadrature\_\allowbreak{}exact}, \texttt{p1\_\allowbreak{}rational\_\allowbreak{}level\_\allowbreak{}set\_\allowbreak{}finite}); (iii) \texttt{p1\_\allowbreak{}largest\_\allowbreak{}weight\_\allowbreak{}not\_\allowbreak{}constant} and the separation of the post-halt budgets (\texttt{p1\_\allowbreak{}targetK\_\allowbreak{}budget\_\allowbreak{}gap}, \texttt{p1\_\allowbreak{}targetK\_\allowbreak{}separation}, \texttt{p1\_\allowbreak{}targetK\_\allowbreak{}margin\_\allowbreak{}eventually\_\allowbreak{}pos}); general-$K$ $(\Delta\eta)^{-(4K-2)}$ sample bounds (\texttt{p1\_\allowbreak{}thm\_\allowbreak{}kcohort\_\allowbreak{}gauss\_\allowbreak{}radau\_\allowbreak{}every\_\allowbreak{}K}, \texttt{p1\_\allowbreak{}thm\_\allowbreak{}passive\_\allowbreak{}cost\_\allowbreak{}gauss\_\allowbreak{}radau\_\allowbreak{}every\_\allowbreak{}K}); (ii) and (iii) for every $K$ from reset and stationary passive records (' + tt('prop_7_2_ii_halt_everyK', 'prop_7_2_ii_halt_everyK_stationary', 'prop_7_2_iii_horizon_stationary') + r'), (iii) with the constant $\kappa W/K^2$ on a Gauss--Legendre/Gauss--Radau pair (' + tt('prop_7_2_iii_horizon_gauss_paper') + r') & --- & ---',
    r'Thm.~\ref{M-n:eqcut} &':
        r'Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations (\texttt{p1\_\allowbreak{}eqcut\_\allowbreak{}budget}, \texttt{p1\_\allowbreak{}eqcut\_\allowbreak{}principal\_\allowbreak{}cut\_\allowbreak{}lowers\_\allowbreak{}budget}, \texttt{p1\_\allowbreak{}eqcut\_\allowbreak{}iii}); (iv) end to end for finite populations, from the stationary Gaussian law of the record (' + tt('uniform_finite_population_error_rate') + r'), with the reconstruction and Steps 2--3 (\texttt{p1\_\allowbreak{}reconstruction}, \texttt{p1\_\allowbreak{}psi\_\allowbreak{}error}, \texttt{p1\_\allowbreak{}eqcut\_\allowbreak{}perturbation}) & (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small & the numerical checks',
    r'Thm.~\ref{M-n:exactrate} &':
        r'Thm.~\ref{M-n:exactrate} & for finite populations: (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$ (' + tt('uniform_finite_population_price_rate') + r'); (ii) (' + tt('main_theorem_7_4_ii_unconditional', 'main_theorem_7_4_ii_example_unconditional') + r'); (iii) from either record, for a grid version of the estimator (' + tt('error_record_exact_rate_unconditional', 'price_record_exact_rate_unconditional') + r'); Lemma~A (' + tt('lemmaA_signed_measure') + r'); Lemma~B for real $K$ (' + tt('lemmaB_upper_modulus_unconditional') + r'); $h$ continuous, strictly increasing, in $(0,1)$, above $\gamma$, and the annular coordinate of an explicit conformal map (' + tt('hSlit_continuousOn', 'hSlit_strictMonoOn', 'hSlit_mem_Ioo', 'hSlit_gt_gamma', 'hSlit_Fr') + r'); geometric inversion and remainder (\nolinkurl{geometric_acov_inversion}, \nolinkurl{geometric_acov_truncation}), scalar modulus inequality (\nolinkurl{modulus_tradeoff}), slit distance (\nolinkurl{joukowski_slit_distance}), testing constant (\nolinkurl{bretagnolle_huber_one_twelfth}), root error given a residual bound (\nolinkurl{post_cut_root_error}) & ' + H_NOTE + r'; (ii): memory rates not all equal to $\bar r$; (iii) from prices: innovation variance in a known band & identification of $h$ with harmonic measure; surjectivity of the conformal map; the duality equality of Section~\ref{S-sec:exactrate}; the numerical checks',
    r'Thm.~\ref{M-n:pilot} &':
        r'Thm.~\ref{M-n:pilot} & before-minus-pilot taps; one-group recovery; correction in~(iv) (\texttt{pilot\_\allowbreak{}difference}, \texttt{one\_\allowbreak{}atom\_\allowbreak{}recovery}, \texttt{p1\_\allowbreak{}pilot\_\allowbreak{}equilibrium\_\allowbreak{}correction}); (i) lower bound via Prop.~\ref{M-n:target}; truncation tail and Gaussian affine tap tail (\texttt{p1\_\allowbreak{}log\_\allowbreak{}horizon\_\allowbreak{}tail\_\allowbreak{}bound}, \texttt{p1\_\allowbreak{}question\_\allowbreak{}affine\_\allowbreak{}gaussian\_\allowbreak{}coverage}); (ii) from one passive record per regime (' + tt('pilot_passive_effect_rate') + r'); (iii) general group counts from tap records (' + tt('thm_7_5_iii_general') + r'); (iv) the rate $(\log T)^{3/2}T^{-\gamma/2}$ (' + tt('thm_7_5_iv_power_rate') + r') & finite populations; Gaussian tap noise & ---',
}

ENDOGENOUS_ROW = (r'Prop.~\ref{S-prop:endogenous_supervisor} & for $\bar\alpha<1/2$ and the one- and two-sided normal tests: the crowding rates for every best response, the Stackelberg collapse, and no pure-strategy equilibrium for large $N$ ('
                  + tt('oneSided_crowding_asymptotics', 'twoSided_crowding_asymptotics', 'gaussian_commitment_selects_zero', 'gaussian_no_pure_equilibrium', 'twoSided_no_pure_equilibrium')
                  + r') & $J = cN\delta^n$ and the Gaussian power, as stipulated & existence of an equilibrium in mixed strategies (not shown)')


def _lean_status():
    p = HERE / 'lean_statements.json'
    return json.loads(p.read_text()) if p.exists() else {}


def verification_text(supp):
    """The verification paragraph of Section app:verification: no stale module counts or dates."""
    supp = _rep(supp, r"The table also cites 24 further modules that check results stated here; each was compared with the statement it checks, and the rows list every difference of scope.",
                r"The tables also cite standalone modules that check results stated here, among them the revisions that check Theorems~\ref{M-n:passiveupper}, \ref{M-n:exactrate} and~\ref{M-n:pilot}; each was compared with the statement it checks, and the rows list every difference of scope.")
    lst = _lean_status()
    pending = lst.get('source_only') or []
    old = r"Its complete rebuild and axiom scan are in the replication archive; every declaration cited here was elaborated again and depends only on the three standard axioms."
    if pending:
        new = (r"Its complete rebuild and axiom scan are in the replication archive. Every declaration cited here depends only on the three standard axioms according to the axiom receipts of its build; "
               + f"{len(pending)}" + r" of them, from the latest revisions, are printed in the companion document as written in their source files and have not yet been elaborated again.")
        if lst.get('not_elaborated'):
            new = new.replace(r"Every declaration cited here depends", r"Every declaration cited here with a recorded receipt depends") + (
                f" The receipts of {len(lst['not_elaborated'])} of them are not yet recorded.")
    else:
        new = r"Its complete rebuild and axiom scan are in the replication archive; every declaration cited here was elaborated again and depends only on the three standard axioms."
    supp = _rep(supp, old, new)
    supp = _rep(supp, r"A full build on 28 November 2026 (Lean 4.34.1 commit \texttt{5045d00}, Mathlib commit \texttt{d13f23b}) passed,",
                r"A full build of the Lean project (Lean 4.34.1 commit \texttt{5045d00}, Mathlib commit \texttt{d13f23b}) passed,")
    return supp


def registers(supp, tech):
    # items 14, 21, 22: the claims registers
    for prefix, row in SUPP_ROWS.items():
        supp = _row(supp, 'tab:claims', prefix, row)
    for prefix, row in TECH_ROWS.items():
        tech = _row(tech, 'tab:claims_full', prefix, row)
    tech = _row_insert_after(tech, 'tab:claims_full', r'Thm.~\ref{S-n:recordvalue} &', ENDOGENOUS_ROW)
    # the table of machine-checked steps in the supplement: the "on paper only" cells that the closure removed
    supp = _cell(supp, 'tab:newlean', r'Theorem~\ref{M-n:exactrate} &',
                 r' & covariance concentration, conformal approximation, Gaussian divergence and minimax separation',
                 r'; parts (i)--(iii), Lemmas A and B for finite populations (Table~\ref{T-tab:claims_full}) & ' + H_NOTE + r'; the duality equality~\eqref{eq:exactdual}')
    supp = _cell(supp, 'tab:newlean', r'Theorem~\ref{M-n:eqcut} &',
                 r'(iv): the error of the estimated coefficients (from Main Theorem~\ref{M-n:passiveupper}) and the Lipschitz bound of the reconstruction map',
                 r'(iv) is checked end to end (Table~\ref{T-tab:claims_full})')
    supp = _cell(supp, 'tab:newlean', r'Theorem~\ref{M-n:pilot}(iv) &', r'& the rate\\', r'& none; the rate is checked (Table~\ref{T-tab:claims_full})\\')
    supp = _cell(supp, 'tab:newlean', r'Theorem~\ref{M-n:pilot} &',
                 r'& Gaussian tap noise, truncation at logarithmic depth, and Theorem~\ref{M-n:cost}(iii) on each side\\',
                 r'& none (Table~\ref{T-tab:claims_full})\\')
    supp = _cell(supp, 'tab:newlean', r'Proposition~\ref{prop:endogenous_supervisor} &',
                 r' (the best-response argument is on paper)', '')
    supp = _cell(supp, 'tab:newlean', r'Proposition~\ref{prop:endogenous_supervisor} &',
                 r'& Neyman--Pearson lemma and Gaussian shift experiment power envelope\\',
                 r'& Neyman--Pearson lemma and the power envelope; an equilibrium in mixed strategies (not shown)\\')
    supp = _cell(supp, 'tab:newlean', r'Thms.~\ref{M-n:suff}',
                 r'& stationary ergodic Whittle integral limit (Thm.~\ref{M-n:cost}) for reduced-form passive records\\', r'& none\\')
    supp = _cell(supp, 'tab:newlean', r'Thms.~\ref{M-n:cost}',
                 r'& stationary ergodic Whittle limit ($M,T\to\infty$), topological Sion minimax over infinite weak*-compact Radon measures, two-sample ($N_0,N_1$) union bound in Thm.~\ref{M-n:pilot}, and stationary mixing CLT\\',
                 r'& topological Sion minimax over infinite weak*-compact Radon measures, and stationary mixing CLT\\')
    supp = _cell(supp, 'tab:newlean', r'Theorem~\ref{M-n:passiveupper} &',
                 _passiveupper_paper_cell(supp), r'& none (Table~\ref{T-tab:claims_full})\\')
    # Technical Appendix: the paragraph on Theorem prop:passive
    tech = _rep(tech, r"Lean checks the finite-sample consequence of parts (i) and (iii), not the divergence-rate statements. In the checked record the market starts from rest and runs for any number $M$ of warm-up periods before the $T$ recorded prices. The bound does not depend on $M$, but the passage to the stationary law ($M\to\infty$) is not checked.",
                r"For the stationary record Lean checks the divergence-rate orders, the finite-record bound and the error exponents (Table~\ref{tab:claims_full}, row of Theorem~\ref{M-n:cost}). Lean also checks the finite-sample consequence of parts (i) and (iii) for a record in which the market starts from rest and runs for any number $M$ of warm-up periods before the $T$ recorded prices; that bound does not depend on $M$.")
    supp = verification_text(supp)
    supp = exact_statements_text(supp)
    mapping_table()
    return supp, tech


def _passiveupper_paper_cell(supp):
    a = supp.index(r'\label{tab:newlean}')
    b = supp.index(r'\end{longtable}', a)
    line = [l for l in supp[a:b].split('\n') if l.startswith(r'Theorem~\ref{M-n:passiveupper} &')][0]
    i = line.rindex(' & ')
    return line[i + 1:]


def _row_insert_after(doc, label, prefix, new_row):
    a = doc.find(r'\label{' + label + '}')
    b = doc.index(r'\end{longtable}', a)
    lines = doc[a:b].split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith(prefix)]
    if len(hits) != 1:
        raise SystemExit(f'lean_closure_1201: expected one row {prefix!r} in {label}, found {len(hits)}')
    lines.insert(hits[0] + 1, new_row + r'\\')
    return doc[:a] + '\n'.join(lines) + doc[b:]


def exact_statements_text(supp):
    """The 'Exact statements' paragraph: the count and the axiom statement follow lean_statements.json."""
    import re
    lst = _lean_status()
    m = re.search(r'\\paragraph\{Exact statements\.\}[^\n]*', supp)
    if not m:
        raise SystemExit('lean_closure_1201: Exact statements paragraph not found')
    pending = lst.get('source_only') or []
    text = (r"\paragraph{Exact statements.} For every declaration in Table~\ref{T-tab:claims_full}, the statement, its file and its axioms are printed in the companion document \emph{Lean statements of the claims register}, available with the replication files. All "
            + f"{lst.get('cited', 0)}" + r" Lean declarations cited in the main text, this supplement, and the full claims register depend only on the three standard axioms"
            + (r", by the axiom receipts of their builds" if pending else '') + '.')
    if lst.get('not_elaborated'):
        text = text.replace(r"All " + f"{lst.get('cited', 0)}" + r" Lean declarations", f"All {lst.get('cited', 0) - len(lst['not_elaborated'])} of the {lst.get('cited', 0)}" + r" Lean declarations") + (
            f" The axiom receipts of the other {len(lst['not_elaborated'])} are not yet recorded.")
    return supp[:m.start()] + text + supp[m.end():]


def mapping_table():
    """The archive table lean_mapping_table.tex (written by final_cut_1127): rows that the closure changed."""
    p = HERE / 'lean_mapping_table.tex'
    t = p.read_text()
    t = _rep(t, r"& Parts (ii)--(iii), and part (iv) beyond the realization\\",
             r"& none: (ii)--(iv) are checked, (iv) explicitly in Revision 45 (\texttt{eqreduced\_iv\_explicit})\\")
    t = _rep(t, r"& The divergence-rate statements; the stationary limit; Gauss--Radau exactness for general $K$ enters as a hypothesis\\",
             r"& The converse of the Chernoff bound (not claimed). The stationary divergence rates, their orders and the error exponents are checked in Revisions 39 and 45 (\texttt{passive\_gauss\_radau\_exact\_order}, \texttt{passive\_tau\_pair\_exponents}, \texttt{passive\_class\_record\_kl\_le}, \texttt{stein\_exponent\_limit}, \texttt{passive\_class\_error\_exponents})\\")
    t = _rep(t, r"& Lemma~\ref{lem:everyK}(i)--(ii), the finiteness of the level sets, and all of Proposition~\ref{prop:targetK}\\",
             r"& Lemma~\ref{lem:everyK}(i)--(ii) and the finiteness of the level sets; Proposition~7.2(ii)--(iii) itself is checked for every $K$ in Revision 41 (\texttt{prop\_7\_2\_ii\_halt\_everyK}, \texttt{prop\_7\_2\_iii\_horizon\_gauss\_paper})\\")
    rows = [
        (r'Theorem~6.2 (one passive record)', tt('passive_record_rate', 'passive_budget_record_length', 'passive_prony_recovery', 'passive_prony_record_length'), 'none'),
        (r'Theorem~7.1(ii), upper bound', tt('thm_7_1_ii_upper_log'), 'the step from the recovered composition to the decision'),
        (r'Theorem~7.3(iv)', tt('uniform_finite_population_error_rate'), 'none'),
        (r'Theorem~7.4', tt('uniform_finite_population_price_rate', 'main_theorem_7_4_ii_unconditional', 'error_record_exact_rate_unconditional', 'price_record_exact_rate_unconditional', 'lemmaA_signed_measure', 'lemmaB_upper_modulus_unconditional', 'hSlit_continuousOn', 'hSlit_strictMonoOn', 'hSlit_mem_Ioo', 'hSlit_gt_gamma', 'hSlit_Fr'),
         H_NOTE + '; the duality equality; surjectivity of the conformal map'),
        (r'Theorem~7.5(ii)--(iv)', tt('pilot_passive_effect_rate', 'thm_7_5_iii_general', 'thm_7_5_iv_power_rate'), '(iii) from passive records (not claimed)'),
        (r'Theorem~7.7(iii) and Proposition~\ref{prop:endogenous_supervisor}', tt('gaussian_commitment_selects_zero', 'gaussian_no_pure_equilibrium', 'twoSided_no_pure_equilibrium'), 'existence of an equilibrium in mixed strategies (not shown)'),
    ]
    add = ''.join(f'{a} & {b} (Revisions 34--45) & {c}\\\\\n' for a, b, c in rows)
    t = _rep(t, '\\bottomrule\n\\end{longtable}', add + '\\bottomrule\n\\end{longtable}')
    p.write_text(t)
