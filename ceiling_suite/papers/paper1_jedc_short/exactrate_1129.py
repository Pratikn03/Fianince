"""Pass of 29 November 2026: the exact learning rate of the uniform cut, and calibration from prices alone.

Adds Main Theorem n:exactrate after Theorem n:eqcut, updates the observability remark, the summary table, the
contributions list and the abstract, and adds Supplement Section sec:exactrate (proofs and numerical checks) after
Section sec:eqcut, with rows in the claims registers and the Lean table.

Numbers come from ceiling_suite/p1_theory/exact_rate_check_results.json (written by exact_rate_check.py) and from the
standalone Lean file research_extension/paper1_publication_revision/PublicationRevision20.lean.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = json.loads((HERE.parents[1] / 'p1_theory/exact_rate_check_results.json').read_text())


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'exactrate_1129: expected {count} occurrence(s), found {n}: {old[:90]!r}')
    return t.replace(old, new)


def _h(rb, z):
    for r in RES['h_vs_gamma']:
        if abs(r['rbar'] - rb) < 1e-9 and abs(r['z'] - z) < 1e-9:
            return r['gamma'], r['h']
    raise KeyError((rb, z))


def _sim(T, key):
    for r in RES['returns_simulation']:
        if r['T'] == T:
            return r[key]
    raise KeyError(T)


def _numbers():
    re_ = RES['realization']
    fis = [f['variance_ratio_returns_over_x'] for f in RES['fisher']]
    g1, h1 = _h(0.7, 0.73)
    g2, h2 = _h(0.7, 0.85)
    g3, h3 = _h(0.7, 0.94)
    return dict(
        ratio_sd=1 / re_['sigma_e'], fis_lo=min(fis), fis_hi=max(fis),
        g1=g1, h1=h1, g2=g2, h2=h2, g3=g3, h3=h3,
        gD=re_['gamma_at_D_theta'], hD=re_['h_at_D_theta'], Dt=re_['D_theta'], rbar=re_['rbar'],
        dxi=re_['dXi_dD'],
        wh8=_sim(8000000, 'returns_whittle_median'), mo32=_sim(32000000, 'returns_moment_median'),
        mo32f=_sim(32000000, 'returns_moment_no_root_share'),
        x5=_sim(500000, 'x_record_median'),
        m75=RES['modulus']['0.75'], m85=RES['modulus']['0.85'])


def _sci(x):
    m, e = f'{x:.0e}'.split('e')
    return f'{m} \\times 10^{{{int(e)}}}'


def _fmt_int(x):
    return f'{int(round(x, -3)):,}'.replace(',', '{,}')


N = None


def _n():
    global N
    if N is None:
        N = _numbers()
    return N


def theorem_text():
    n = _n()
    return r'''
\textbf{How fast, and from what.} Theorem~\ref{n:eqcut}(iv) gives an upper bound from a record of pricing errors. The next result says what the record has to be and how fast any method can learn the cut. Let $h(z)$ be the probability that a planar Brownian motion started at $z$ reaches the unit circle before it reaches the segment $[0, \bar r]$; equivalently, the harmonic measure of the unit circle at $z$ in the slit disk $\{|w| < 1\} \setminus [0, \bar r]$. Write $\gamma(z) = \log(z/\bar r)/\log(1/\bar r)$, so that the exponent of Theorem~\ref{n:eqcut}(iv) is $\gamma(\bar r + \mu)$.

\begin{theorem}[How fast the uniform cut can be learned, and from prices alone]\label{n:exactrate}
Keep the setting of Theorem~\ref{n:eqcut}(iv) and let $\theta \in [0, 1)$, with post-cut principal root $D_\theta$. At $\theta=0$, the known budget is $\bar a$. Parts (ii) and (iii) concern $0<\theta<1$.
\begin{enumerate}
  \item[(i)] \emph{Prices suffice.} Suppose the supervisor sees only the prices $p_0, \dots, p_T$, with the fundamental unobserved. Let $\hat d_i$ be the sample autocovariance of returns $\Delta p_t$ at lag $i = 1, \dots, L'$, with $L' = \lceil C' \log T\rceil$, set $\hat c_h = -\sum_{i = h+1}^{L'} (i - h)\hat d_i$, and let $\hat\phi$ solve the Yule--Walker equations of order $L$ for $(\hat c_h)$. The estimator of Theorem~\ref{n:eqcut}(iv) built from this $\hat\phi$ satisfies, with probability at least $1 - \beta$ and for $T \ge T_0$,
  \[
    |\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^4\, T^{-\gamma(\bar r + \mu)/2}.
  \]
  \item[(ii)] \emph{No method is faster than $h(D_\theta)/2$.} Suppose the population $M_0$ meets the hypotheses with strict inequalities, its pre-cut principal root is simple, and $Q'(D_\theta) \ne 0$, where $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$, so that $S^*_\theta = 1 - \theta S_M(1) Q(D_\theta)$. Then for all large $T$ there are two finite populations, each within total variation $C(\log T)^{-4}$ of $M_0$, such that every estimator computed from the pricing-error record $x_0, \dots, x_T$, and so every estimator computed from prices, errs by at least $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with probability at least $1/12$ under one of them.
  \item[(iii)] \emph{The exponent $h(D_\theta)/2$ is attained.} An estimator computed from either record has $|\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^5\, T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$. Since $\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$, the truncation bound of Theorem~\ref{n:eqcut}(iv) has a strictly smaller exponent.
\end{enumerate}
The constants depend only on the quantities listed in Theorem~\ref{n:eqcut}(iv), and in~(ii) and~(iii) also on $M_0$ through $|Q'(D_\theta)|$ and the slack in the hypotheses.
\end{theorem}

We prove Theorem~\ref{n:exactrate} in Section~\ref{S-sec:exactrate}. Lean checks the finite inversion behind~(i) (\texttt{acov\_from\_return\_acov}) and the numerical testing constant in~(ii). The statistical rates are proved on paper.

Part~(i) removes, for the uniform cut, the assumption that the supervisor sees pricing errors. The fundamental is a random walk whose increments are white and independent of the pricing error, so returns at lags $i \ge 1$ have the autocovariances of $\Delta x_t$, and $\hat c_h$ undoes the second difference. The fundamental's news never enters $\hat c$. The double sum stays short because memories are bounded by $\bar r$ and the budget by $1 - m$, which makes the pricing error's autocovariances decay geometrically. The rate survives; the constants do not. In the realization of Section~\ref{S-sec:eqcut}, fundamental news has a standard deviation $''' + f'{n["ratio_sd"]:.1f}' + r'''$ times that of the pricing-error innovation, and returns carry $''' + _fmt_int(n['fis_lo']) + r'''$ to $''' + _fmt_int(n['fis_hi']) + r'''$ times less Fisher information about the truncated $S_M$ than pricing errors do. In simulation, a Whittle fit to $8$ million returns has median error $''' + f'{n["wh8"]:.3f}' + r'''$ in the post-cut budget, against $''' + f'{n["x5"]:.4f}' + r'''$ from $500{,}000$ pricing errors. In this calibration, a proxy for $x_t$ materially reduces the information cost (Remark~\ref{rem:obs}).

Parts~(ii) and~(iii) pin the exponent down. The record measures the population at the unit circle, the frequencies of a stationary record, while the cut asks about the Stieltjes transform at the post-cut root $D_\theta$, between the circle and the memories. The exponent $h(D_\theta)$ is the share of $D_\theta$'s view that the circle occupies: the closer the post-cut root lies to the memories, the more of the answer is carried by long memories that the record sees only in its far tail, and the slower the rate. Truncation treats the memory set as the whole disk $|w| \le \bar r$ and pays $\gamma(z)$, the same probability in the annulus $\bar r < |w| < 1$. At $\bar r = 0.7$, $(\gamma, h)$ is $(''' + f'{n["g1"]:.2f}, {n["h1"]:.2f}' + r''')$ at $z = 0.73$, $(''' + f'{n["g2"]:.2f}, {n["h2"]:.2f}' + r''')$ at $z = 0.85$ and $(''' + f'{n["g3"]:.2f}, {n["h3"]:.2f}' + r''')$ at $z = 0.94$; in the realization above ($\bar r = ''' + f'{n["rbar"]:.2f}' + r'''$, $D_\theta = ''' + f'{n["Dt"]:.3f}' + r'''$) it is $(''' + f'{n["gD"]:.2f}, {n["hD"]:.2f}' + r''')$. The optimal estimator replaces the truncation weights $z^{-(t+1)}$ by the coefficients of a polynomial approximation to $1/(z - r)$ on $[0, \bar r]$ that trades bias against variance; Section~\ref{S-sec:exactrate} constructs it, and computes as a convex program the worst-case error it attains. The lower bound uses populations whose number of groups grows with $T$. For a fixed number of groups at fixed spacing the model is finite-dimensional, and Theorem~\ref{n:cost} prices the spacing.
'''


SUPP_SECTION_HEAD = r'''
\section{The exact rate of the uniform cut, and calibration from prices}\label{sec:exactrate}

This section proves Main Theorem~\ref{M-n:exactrate}. Constants $c, C$ depend only on the quantities listed there. Throughout, $\Omega = \{|w| < 1\} \setminus [0, \bar r]$, $h$ is the harmonic measure of the unit circle in $\Omega$, and for a finite signed measure $\nu$ on $[0, \bar r]$ we write $k_t(\nu) = \int r^t\, d\nu$, $\|k(\nu)\|_2$ for the $\ell^2$ norm of $(k_t(\nu))_{t \ge 0}$, $|\nu|$ for its total variation, and $G_\nu(z) = \int (z - r)^{-1}\, d\nu$ for $z \notin [0, \bar r]$. For $c \in \ell^2$, $p_c(w) = \sum_t c_t w^t$ is analytic in the unit disk with $|p_c(w)| \le \|c\|_2(1 - |w|^2)^{-1/2}$.

\paragraph{The modulus.} For $z \in \Omega$, $\delta > 0$ and $B > 0$ let
\[
  \omega_z(\delta, B) = \sup\bigl\{|G_\nu(z)| : |\nu| \le B,\ \|k(\nu)\|_2 \le \delta\bigr\}.
\]
\emph{Duality.} For real $z \in (\bar r, 1)$,
\begin{equation}\label{eq:exactdual}
  \omega_z(\delta, B) = \inf_{c \in \ell^2}\Bigl\{\delta\|c\|_2 + B\sup_{r \in [0, \bar r]}\Bigl|\frac{1}{z - r} - p_c(r)\Bigr|\Bigr\},
\end{equation}
and for complex $z \in \Omega$ the right side is an upper bound for $\omega_z$. The upper bound is immediate: $G_\nu(z) = \int (g - p_c)\, d\nu + \sum_t c_t k_t(\nu)$ with $g(r) = 1/(z - r)$. For equality, let $L(\nu, c) = \int (g - p_c)\, d\nu + \delta\|c\|_2$ on $\{|\nu| \le B\} \times \ell^2$. It is linear and weak-$*$ continuous in $\nu$ (since $\bar r < 1$, $p_c$ is continuous on $[0, \bar r]$) and convex in $c$, and the ball of measures is weak-$*$ compact, so Sion's minimax theorem gives $\sup_\nu\inf_c L = \inf_c\sup_\nu L$. The inner infimum is $\int g\, d\nu$ if $\|k(\nu)\|_2 \le \delta$ and $-\infty$ otherwise, and the inner supremum is $B\sup_{[0, \bar r]}|g - p_c|$; replacing $\nu$ by $-\nu$ turns $\int g\,d\nu$ into $|G_\nu(z)|$. The supremum can be taken over finitely supported measures on $(0, \bar r]$, since these are weak-$*$ dense in the ball and $\nu \mapsto (G_\nu(z), k(\nu)) \in \mathbb C \times \ell^2$ is weak-$*$ continuous ($|k_t(\nu)| \le B\bar r^t$ controls the tail). To keep the moment constraint exact, multiply each atomic approximant by $\min(1,\delta/\|k\|_2)$ when $\|k\|_2>0$. These factors tend to one.

\paragraph{Lemma A (lower bound on the modulus).} For real $z \in (\bar r, 1)$ there are $c, \delta_0 > 0$ with $\omega_z(\delta, B) \ge c\,B^{1 - h(z)}\{\delta/\log^{1/2}(B/\delta)\}^{h(z)}$ for $\delta \le \delta_0 B$.

\emph{Proof.} By homogeneity it suffices to take $B=1$, since $\omega_z(\delta,B)=B\omega_z(\delta/B,1)$. Fix $c \in \ell^2$, write $A = \|c\|_2$ and $\epsilon = \sup_{[0, \bar r]}|g - p_c|$, and let $u(w) = 1 - (z - w)p_c(w)$, analytic in the unit disk with $u(z) = 1$. On $[0, \bar r]$, $|u| = |z - w||g - p_c| \le \epsilon$; on $|w| = \rho$, $|u| \le M_\rho = 1 + 2A(1 - \rho^2)^{-1/2}$. Let $h_\rho$ be the harmonic measure of $\{|w| = \rho\}$ in $\Omega_\rho = \{|w| < \rho\} \setminus [0, \bar r]$, $z < \rho < 1$. Since $\log|u|$ is subharmonic, the two-constants theorem gives $0 = \log|u(z)| \le h_\rho(z)\log M_\rho + \{1 - h_\rho(z)\}\log\epsilon$, so $\epsilon \ge M_\rho^{-q}$ with $q = h_\rho(z)/\{1 - h_\rho(z)\}$. Writing $\eta = \delta(1 - \rho^2)^{1/2}/2$ and $s = M_\rho \ge 1$,
\[
  \delta A + B\epsilon \ge \eta(s - 1) + Bs^{-q} \ge c_q\,\eta^{h_\rho(z)}B^{1 - h_\rho(z)}
\]
for $\eta \le B$: if $s \ge 2$, minimize $\eta s/2 + Bs^{-q}$ over $s$; if $s < 2$, $Bs^{-q} \ge 2^{-q}B$. By~\eqref{eq:exactdual}, $\omega_z(\delta, B) \ge c_q\eta^{h_\rho(z)}B^{1 - h_\rho(z)}$. It remains to compare $h_\rho$ with $h$. The function $h$ equals $1$ on the unit circle and extends harmonically across it by reflection, so $1 - h(w) \le C(1 - |w|)$ for $|w| \ge (1 + z)/2$; and $h_\rho - h$ is harmonic in $\Omega_\rho$, zero on the slit and equal to $1 - h \le C(1 - \rho)$ on $|w| = \rho$, so $0 \le h_\rho - h \le C(1 - \rho)$. With $1 - \rho = 1/\log(1/\delta)$, $\eta^{h_\rho(z)} \ge e^{-C}\eta^{h(z)}$ and $\eta \ge \delta/(2\log^{1/2}(1/\delta))$. \qed

\paragraph{Lemma B (approximants that attain it).} Let $K \subset \Omega$ be compact. There is $C$ such that for every $z \in K$, $B > 0$ and $0<\delta\le B/2$ there is $c = c(z) \in \ell^2$ with $\delta\|c\|_2 + B\sup_{[0, \bar r]}|g - p_c| \le C B^{1 - h(z)}\delta^{h(z)}\log^2(B/\delta)$; in particular $\omega_z(\delta, B)$ is at most the same bound.

\emph{Proof.} $\Omega$ is doubly connected, so there is a conformal map $\Phi$ of $\Omega$ onto an annulus $\{R < |\zeta| < 1\}$ taking the unit circle to $|\zeta| = 1$ and the slit to $|\zeta| = R$; then $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection. Let $t = |\Phi(z)| = R^{1 - h(z)}$, $n \ge 1$, $s = Re^{1/n}$, and $\gamma_s = \{|\Phi| = s\}$, an analytic Jordan curve around the slit; for large $n$, $s < \min_K|\Phi|$. Split $f = \Phi^n$ by Cauchy's formula: $f_{\rm out}(w) = (2\pi i)^{-1}\oint_{|\zeta| = 1} f(\zeta)(\zeta - w)^{-1}\, d\zeta$ is analytic in the unit disk, and $f = f_{\rm out} + f_{\rm in}$ between $\gamma_s$ and the circle, with $f_{\rm in}(w) = -(2\pi i)^{-1}\oint_{\gamma_s} f(\zeta)(\zeta - w)^{-1}\, d\zeta$. Center the slit at $[-a,a]$ by a disk automorphism and straighten its boundary with $J(v)=a(v+v^{-1})/2$, $|v|>1$. The induced annulus map and its inverse extend through the inner circle by reflection. Its bounded radial derivative gives $|v|-1\ge c/n$ on the pullback of $\gamma_s$. For $|u|=1$, the factorization
\[
 |J(v)-J(u)|=\frac{a}{2|v|}|v-u|\,|v-\bar u|\ge \frac{a}{2|v|}(|v|-1)^2
\]
gives distance at least $cn^{-2}$ from the slit after undoing the disk automorphism. The inverse map and $J$ have bounded derivatives on this collar, so the lengths of $\gamma_s$ are bounded uniformly. The compact set $K$ and the outer circle keep positive distance from $\gamma_s$. Hence $|f_{\rm in}| \le Cs^n$ on $K$ and on the circle, so $|f_{\rm out}| \le 2$ in the disk (maximum principle) and $|f_{\rm out}(z)| \ge t^n - Cs^n \ge t^n/2$; and for $w$ on the slit, Cauchy's theorem gives $f_{\rm out}(w) = (2\pi i)^{-1}\oint_{\gamma_s} f(\zeta)(\zeta - w)^{-1}\, d\zeta$, so $|f_{\rm out}(w)| \le Cn^2s^n$. Put $u = f_{\rm out}/f_{\rm out}(z)$ and $p = (1 - u)/(z - w)$, analytic in the disk. Then $\sup_{[0, \bar r]}|g - p| = \sup|u|/|z - w| \le Cn^2(R/t)^n$ and $\|p\|_{H^2} \le \sup_{|w| = 1}|p| \le Ct^{-n}$. Choose $n=\lceil\log(B/\delta)/\log(1/R)\rceil$, so $R\delta/B<R^n\le \delta/B$ and $t^{-n}\le C(B/\delta)^{1-h(z)}$. Both terms then have the desired bound since $n\le C\log(B/\delta)$. For bounded $B/\delta$, increasing $C$ allows the zero approximant \qed

Since the annulus $\{\bar r < |w| < 1\}$ lies in $\Omega$ and $h > 0$ on $\{|w| = \bar r\} \setminus \{\bar r\}$, the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus, for $z \in (\bar r, 1)$. For $c_t=z^{-(t+1)}$ at $t<n$ and zero otherwise, $\|c\|_2\asymp z^{-n}$ for $n\ge1$. The approximation error is maximized at $r=\bar r$ and equals $(\bar r/z)^n/(z-\bar r)$. For small $\delta/B$, choose $n$ so $\bar r^n\asymp \delta/B$ for the upper bound. For the lower bound, if $\bar r^n\le\delta/B$ use the coefficient norm, and otherwise use the approximation error. Thus the infimum of the deterministic criterion in~\eqref{eq:exactdual} over truncation depths is of order $B^{1-\gamma(z)}\delta^{\gamma(z)}$.

\paragraph{Elliptic-integral formula.} Set $b=\bar r$, $a=b/(1+\sqrt{1-b^2})$, $w=(z-a)/(1-az)$, $A=a+a^{-1}$, and $x=w+w^{-1}$. For $b<z<1$,
\[
 h(z)=\frac{\int_x^A[(t^2-4)(A^2-t^2)]^{-1/2}\,dt}
            {\int_2^A[(t^2-4)(A^2-t^2)]^{-1/2}\,dt}.
\]
Indeed, $w$ centers the slit, and $w+w^{-1}$ sends the upper half of the centered domain to the lower half-plane. It sends the circle to $[-2,2]$ and the slit to the rays outside $[-A,A]$. The real gaps carry a zero normal derivative by symmetry. The Schwarz--Christoffel differential for the four corners $-A,-2,2,A$ maps to a rectangle with Dirichlet data 0 and 1 on opposite sides and zero normal derivative on the other two. Its normalized linear potential restricts to the displayed formula on $(2,A)$. Since $x$ decreases strictly with $z$, $h$ increases strictly.
'''


SUPP_SECTION_PROOFS = r'''
\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(i).} Under the hypotheses, $x$ is the stationary autoregression of Section~\ref{sec:eqcut} driven by the flow shocks $\xi_t$, which are independent of the fundamental's increments. So $\Delta p_t = \Delta F_t + \Delta x_t$ with independent components, and for $i \ge 1$ the return autocovariance is $d_i = 2c_i - c_{i-1} - c_{i+1}$, with $c$ the autocovariance of $x$. \emph{Decay.} The coefficients are nonnegative with $\phi_j \le C\bar r^j$ and $\sum_j\phi_j \le 1 - m$, so $\Phi(w) = \sum_j\phi_jw^{j+1}$ satisfies $|\Phi(w)| \le \Phi(|w|) \le 1 - m + C(|w| - 1) < 1$ for $|w| \le R_0 = 1 + m/(2C)$. Hence $1 - \Phi$ has no zero in $|w| \le R_0$, and $|c_h| + |d_h| \le C\rho^h$ for some $\rho < 1$ fixed by $(m, \bar r, \bar W)$ and the dealer primitives. \emph{Inversion.} Summation by parts gives $c_h = -\sum_{i > h}(i - h)d_i$ (machine-checked for finitely supported $c$, \texttt{acov\_from\_return\_acov}; the general case follows by letting the support grow, using the decay). \emph{Sampling error.} $\Delta p$ is a stationary Gaussian process with spectral density at most $\sigma_F^2/(2\pi) + 4\sup f_x \le C$, so the Hanson--Wright inequality and a union bound over $i \le L'$ give $\max_{i \le L'}|\hat d_i - d_i| \le C\{\log(L'/\beta)/T\}^{1/2}$ with probability at least $1 - \beta$. With $L' = \lceil\log T/(2\log(1/\rho))\rceil$, $\max_{h \le L}|\hat c_h - c_h| \le L'^2\max_i|\hat d_i - d_i| + CL'\rho^{L'} \le C(\log T)^2\{\log(\log T/\beta)/T\}^{1/2}$. \emph{Yule--Walker.} The Toeplitz matrix $\Gamma_L$ of $(c_h)$ has smallest eigenvalue at least $2\pi\inf f_x \ge \sigma_e^2/4$, since $|1 - \Phi| \le 2$ on the circle, and $\|\hat\Gamma_L - \Gamma_L\| \le L\max_h|\hat c_h - c_h|$. The order-$L$ projection coefficients $\phi^{(L)} = \Gamma_L^{-1}c_{1:L}$ differ from $\phi_{0:L-1}$ by at most $C\sqrt L\sum_{j \ge L}\phi_j \le C\sqrt L\,T^{-1/2}$, because $\Gamma_L(\phi^{(L)} - \phi_{0:L-1})$ is the covariance of the lags with the omitted tail. Together, $E_\phi = \|\hat\phi - \phi_{0:L-1}\|_2 \le C(\log T)^3\{\log(\log T/\beta)/T\}^{1/2}$ for $T \ge T_0$. Steps~2 and~3 of the proof of Main Theorem~\ref{M-n:eqcut}(iv) use only $E_\phi$; they multiply it by $C\sqrt L\,T^{(1 - \gamma)/2}$, which gives the stated rate. \qed

\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(iii).} Let $\hat\phi$ come from either record, so that $E_\phi \le \delta_T = C(\log T)^3\{\log(\log T/\beta)/T\}^{1/2}$ with probability at least $1 - \beta/2$ (Step~1 of Section~\ref{sec:eqcut}, or part~(i)). Use the pre-cut plug-in $\hat D=1+\bar a-\hat\phi_0$ in the definitions of $a^*$ and $\kappa^*$ from Main Theorem~\ref{M-n:eqcut}(iv). Local smoothness and the positive denominator margin preserve the tap error order. The effective taps $\hat k_t$ ($\hat k_0 = (\hat\phi_0 - a^*)/\kappa^*$, $\hat k_t = \hat\phi_t/\kappa^*$) then satisfy $\|\hat k - k_{0:L-1}\|_2 \le C\delta_T$, and $\|k_{t \ge L}\|_2 \le CT^{-1/2}$. \emph{Stage 1.} The estimator of Main Theorem~\ref{M-n:eqcut}(iv), or of part~(i), gives $|\hat D^{(1)} - D_\theta| \le \tau_T/2$ with $\tau_T = C(\log T)^4T^{-\gamma/2}$. Use confidence $1-\beta/2$ for this pilot as well. \emph{Stage 2.} On a grid of mesh at most $T^{-1}$ in $W_T = [\hat D^{(1)} - \tau_T,\hat D^{(1)} + \tau_T]$, a compact subset of $\Omega$, set $\hat G(z) = \sum_{t < L}c_t(z)\hat k_t$ with $c(z)$ from Lemma~B at $\delta = \delta_T$ and a fixed class upper bound $B$ on $\tilde W$, truncated to $t < L$; interpolate linearly; form $\hat S_M$ from~\eqref{eq:SMfromphi}, which is affine in $G_{\tilde M}$; take the largest root of the estimated~\eqref{M-eq:Fcut} on $W_T$; and evaluate $1 - \theta\hat S_M(1)Q(\hat D_\theta)$. Use a fixed fallback output if the pilot leaves the admissible domain or the estimated residual has no root in the search interval. Since $G_{\tilde M}(z) - \sum_t c_tk_t = \int(g - p_c)\, d\tilde M$,
\[
  |\hat G(z) - G_{\tilde M}(z)| \le \|c(z)\|_2(C\delta_T + CT^{-1/2}) + \tilde W\sup_{[0, \bar r]}|g - p_{c(z)}| \le C\delta_T^{h(z)}\log^2 T,
\]
uniformly on the grid, and the interpolation adds $O(T^{-2})$ because $G_{\tilde M}$ has bounded second derivative on $W_T$. Let $\epsilon_T = (\log T)^5T^{-h(D_\theta)/2}$. Since $h$ is smooth and $W_T$ lies within $2\tau_T$ of $D_\theta$, the uniform residual error is at most $C\epsilon_T$ for fixed $\beta$ and $h(D_\theta)<1$. The true residual has derivative bounded below by $m>0$ on $W_T$ for all large $T$. At $D_\theta\pm 2C\epsilon_T/m$, the continuous estimated residual has opposite signs. Both points are in $W_T$ since $\epsilon_T=o(\tau_T)$. Every estimated root in $W_T$ has distance at most $C\epsilon_T/m$ by the same derivative bound and $S_M(1)$ is estimated by truncation at rate $C(\log T)^{7/2}T^{-1/2}$, its weights being all equal to one. Lipschitz continuity of $Q$ finishes the proof. \qed

\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(ii).} Write $D$ for the pre-cut root of $M_0$, $\tilde M_0 = h_DM_0$ for its effective measure, $z_0 = D_\theta(M_0)$, $h = h(z_0)$, and set $B = (\log T)^{-4}$ and $\delta = c_0T^{-1/2}$. \emph{The pair.} By Lemma~A and the duality there is a finitely supported $\nu$ on $(0, \bar r]$ with $|\nu| \le B$, $\|k(\nu)\|_2 \le \delta$ and $G_\nu(z_0) \ge c\,B^{1 - h}\{\delta/\log^{1/2}(B/\delta)\}^{h}$. Replacing $\nu$ by $\nu - k_0(\nu)\delta_{\bar r}$ makes $k_0(\nu) = 0$ at a cost of $C\delta$ in each of these quantities. Let $\alpha = 1 - k_0(\nu_-)/k_0(\tilde M_0) \in [1 - CB, 1]$, $\tilde M_\pm = \alpha\tilde M_0 + \nu_\pm$ and $M_\pm = \tilde M_\pm(D - r)/(D - \bar a)$. Both are positive, finitely supported and within total variation $CB$ of $\tilde M_0$ and $M_0$, and $\tilde M_+ - \tilde M_- = \nu$. Both have effective mass $k_0(\tilde M_0)$. Since $S_{M_\pm}(D) = k_0(\tilde M_\pm)/(D - \bar a)$, $D$ solves the pre-cut equilibrium equation for both, and because $D$ is a simple largest root for $M_0$ and $\sup_J|F_{M_\pm} - F_{M_0}| \le CB$, it is their principal root. For large $T$ both meet the hypotheses with the slack of $M_0$ halved. Their pricing-error autoregressions share $a^*$, $\kappa^*$ and the innovation variance and differ by $\Delta\phi_j = \kappa^*k_j(\nu)$, so $\|\Delta\phi\|_2 \le C\delta$.

\emph{Information.} Both records are stationary Gaussian with spectral densities $\sigma_e^2/(2\pi|1 - \Phi_\pm|^2)$, bounded above and below, whose $L^2$ distance is at most $C\|\Delta\phi\|_2$. The Kullback--Leibler divergence between the two laws of $(x_0, \dots, x_T)$ is therefore at most $C(T+1)\|\Delta\phi\|_2^2 \le 1$ for $c_0$ small. By data processing the same bound holds for prices, which are a function of $x$ and of an independent random walk with the same law under both. By the Bretagnolle--Huber inequality, every estimator has $\max_\pm P_\pm(|\hat S - S^*_\theta(M_\pm)| \ge \Delta/2) \ge e^{-1}/4 \ge 1/12$, where $\Delta = |S^*_\theta(M_+) - S^*_\theta(M_-)|$.

\emph{The separation.} On $J$, $F_+ - F_- = \theta\kappa_-(z)(D - z)G_\nu(z)/(D - \bar a)$. Write $F_s=F_-+s(F_+-F_-)$ for $0\le s\le1$. On a fixed interval about $z_0$, the strict branch margin and uniform $C^1$ perturbation bound give $F_s'\ge m>0$ and $|F_s(z_0)|\le C_F B$. At $z_0\pm 2C_F B/m$ the signs are opposite. Thus its simple root $D(s)$ lies within $2C_F B/m$ of $z_0$. The principal branch persists by the original derivative margin on $J$. With $L=\log(B/\delta)$, Cauchy's estimate on discs of radius $L^{-1}$ centered within this shrinking interval gives $|G'_\nu|\le C L^3\delta^h B^{1-h}$ throughout the interval. Indeed, $h$ varies there and on the discs by $O(L^{-1})$ because $B=o(L^{-1})$. Then
\[
  D_+ - D_- = -\int_0^1 \frac{\theta\kappa_-(D(s))\{D - D(s)\}G_\nu(D(s))}{(D - \bar a)\,\partial_DF_s(D(s))}\, ds,
\]
where every factor except $G_\nu$ is bounded and bounded away from zero with a fixed sign, since $D(s) > D$ for $\theta < 1$. Because $|G_\nu(D(s)) - G_\nu(z_0)| \le C B L^3\delta^h B^{1-h}$ and $B\log^{3 + h/2}(1/\delta) \to 0$, $G_\nu(D(s)) \ge G_\nu(z_0)/2$, so $|D_+ - D_-| \ge c\,G_\nu(z_0)$. Finally $S^*_\theta = 1 - \theta S_M(1)Q(D_\theta)$, the two values of $S_M(1)$ differ by $C|G_\nu(1)| \le C\sum_t|k_t(\nu)| \le C\delta\log^{1/2}(1/\delta)$, and $|Q'| \ge c$ near $z_0$, so $\Delta \ge c\,G_\nu(z_0) \ge c\,T^{-h/2}(\log T)^{-5}$, since $B^{1 - h}\log^{-h/2}(1/\delta) \ge c(\log T)^{-9/2}$. \qed
'''


def supp_numerics():
    n = _n()
    m75, m85 = n['m75'], n['m85']
    sl75 = ', '.join(f'{x:.3f}' for x in m75['modulus_local_slopes'])
    sl85 = ', '.join(f'{x:.3f}' for x in m85['modulus_local_slopes'])
    tr75 = ', '.join(f'{x:.3f}' for x in m75['truncation_local_slopes'])
    rows = ' '.join(f'$({r["rbar"]:.3g}, {r["z"]:.3g})$: ${r["gamma"]:.3f}$ and ${r["h"]:.3f}$;' for r in RES['h_vs_gamma'] if r['rbar'] in (0.5, 0.9))
    sims = RES['returns_simulation']
    simtxt = '; '.join(
        f'$T = {r["T"]:,}$'.replace(',', '{,}') + (f': Whittle ${r["returns_whittle_median"]:.3f}$' if r['returns_whittle_median'] is not None else ':')
        + f'{"," if r["returns_whittle_median"] is not None else ""} moment estimator ${r["returns_moment_median"]:.3f}$ (no post-cut root in ${100 * r["returns_moment_no_root_share"]:.0f}\\%$ of records)'
        + (f', pricing errors ${r["x_record_median"]:.4f}$' if r['x_record_median'] is not None else '') for r in sims)
    return r'''
\paragraph{Numerical checks.} The script \texttt{exact\_rate\_check.py} in the replication archive computes the following. (a) $h$ by a disk automorphism taking the slit to $[-a, a]$, the Joukowski map and a harmonic series fitted to the boundary values (maximal boundary residual $''' + _sci(max(x['boundary_residual'] for x in RES['h_vs_gamma'])) + r'''$); a Brownian walk-on-spheres simulation with $200{,}000$ paths agrees to within $''' + f'{max(abs(x["h_series"] - x["h_walk_on_spheres"]) for x in RES["walk_on_spheres"]):.4f}' + r'''$ at $\bar r = 0.7$ and $z \in \{0.75, 0.85, 0.95\}$. Pairs $(\gamma, h)$ at $(\bar r, z)$: ''' + rows + r''' $h$ exceeds $\gamma$ everywhere, most near the memories. (b) The modulus $\omega_z(\delta, 1)$ for $\bar r = 0.7$, solved as a second-order cone program over $700$ nodes and $160$ moments, has local slopes ''' + sl75 + r''' in $\log\delta$ at $z = 0.75$ ($h = ''' + f'{m75["h"]:.4f}' + r'''$, $\gamma = ''' + f'{m75["gamma"]:.4f}' + r'''$) and ''' + sl85 + r''' at $z = 0.85$ ($h = ''' + f'{m85["h"]:.4f}' + r'''$, $\gamma = ''' + f'{m85["gamma"]:.4f}' + r'''$), for $\delta$ from $10^{-3}$ to $10^{-8}$; the worst case of truncation at the best depth has slopes ''' + tr75 + r''' at $z = 0.75$, that is, $\gamma$. (c) On the realization of Section~\ref{sec:eqcut} ($\Delta\eta = 0.05$, $50\%$ cut, $D_\theta = ''' + f'{n["Dt"]:.4f}' + r'''$, $Q'(D_\theta) \ne 0$ with $\partial(1 - \theta S_M(1)Q)/\partial D = ''' + f'{n["dxi"]:.1f}' + r'''$), the Whittle information about $\sum_{j < L}\phi_jz^{-(j+1)}$ from returns is $''' + _fmt_int(n['fis_lo']) + r'''$ to $''' + _fmt_int(n['fis_hi']) + r'''$ times smaller than from pricing errors for $L \in \{8, 13, 20\}$ and $z \in \{D_\theta, 0.75\}$, growing with $L$. (d) Median absolute errors of the post-cut budget (20 records each): ''' + simtxt + r'''. The moment estimator of part~(i) is consistent but impractical at these lengths, because the double sum multiplies the sampling error of the return autocovariances, which is dominated by fundamental news, by about $L'^2/2$.
'''


def main_text(t):
    t = _rep(t, r'''Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, with $\mu$ the margin of the pre-cut root above the largest memory, and the error does not grow as the spacing shrinks.
''', r'''Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, with $\mu$ the margin of the pre-cut root above the largest memory, and the error does not grow as the spacing shrinks.
''' + theorem_text())
    t = _rep(t, r'''or a state-space model with known fundamental variance; we do not prove the upper bounds for that case.''',
             r'''or a state-space model with known fundamental variance. For the uniform cut in equilibrium, Theorem~\ref{n:exactrate}(i) shows that prices alone suffice at the same rate up to logarithms, with constants that make a proxy necessary in practice; we do not prove the other upper bounds for that case.''')
    t = _rep(t, r'''Uniform cut, dealer equilibrium & pre-cut reduced form & $(\log T)\,T^{-\gamma/2}$, free of the spacing (Theorem~\ref{n:eqcut}(iv)) & not needed''',
             r'''Uniform cut, dealer equilibrium & pre-cut reduced form, or prices alone & exponent exactly $h(D_\theta)/2$ up to logarithms; truncation gives $\gamma/2 < h/2$ (Theorems~\ref{n:eqcut}(iv), \ref{n:exactrate}) & not needed''')
    t = _rep(t, r'''and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}).''',
             r'''and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}). We find the exact rate: no method learns the post-cut budget faster than $T^{-h/2}$, where $h$ is a harmonic measure that says how much of the post-cut root's view the record's frequencies occupy, and this rate is attained, in principle even by a supervisor who sees only prices and never the fundamental (Theorem~\ref{n:exactrate}).''')
    t = _rep(t, r'''When dealer impact responds, the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one.''',
             r'''When dealer impact responds, the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one; we find the exact rate at which a record learns its effect, and show that prices alone attain it in principle.''')
    return t


def supplement(doc):
    """Insert the new section after Section sec:eqcut (before the Taiwan protocol section) and add register rows."""
    anchor = r'\section{The registered Taiwan test: protocol, timeline and every outcome}\label{sec:p1t}'
    doc = _rep(doc, anchor, SUPP_SECTION_HEAD + SUPP_SECTION_PROOFS + supp_numerics() + '\n' + anchor)
    return doc


CLAIM_ROW_S = (r'Thm.~\ref{M-n:exactrate} & (i): the inversion $c_h = -\sum_{i>h}(i-h)d_i$ for finitely supported $c$ & '
               r'none & (i): sampling and Yule--Walker bounds; (ii), (iii): the duality, Lemmas~A and~B, the two-point bound; '
               r'the numerical checks')
CLAIM_ROW_T = (r'Thm.~\ref{M-n:exactrate} & (i): the inversion for finitely supported autocovariances '
               r'(\texttt{acov\_\allowbreak{}from\_\allowbreak{}return\_\allowbreak{}acov}, \texttt{second\_\allowbreak{}difference\_\allowbreak{}sum}) & '
               r'none & (i): sampling and Yule--Walker bounds; (ii), (iii): duality, Lemmas~A and~B, the two-point bound; the numerical checks')
LEAN_ROW = (r'Theorem~\ref{M-n:exactrate} & (i) the return-autocovariance inversion $c_h = -\sum_{j<n}(j+1)d_{h+1+j}$ when $c$ vanishes from lag $h+n$ '
            r'(\texttt{acov\_from\_return\_acov}, \texttt{second\_difference\_sum}) & none')


def _row_after(doc, start_marker, new_row):
    i = doc.find(start_marker)
    if i < 0:
        raise SystemExit(f'exactrate_1129: row marker not found: {start_marker[:60]!r}')
    j = doc.find('\\\\', i)
    return doc[:j + 2] + '\n' + new_row + ' \\\\' + doc[j + 2:]


def registers(supp, tech):
    supp = _row_after(supp, r'Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations; in (iv)', CLAIM_ROW_S)
    supp = _row_after(supp, r'Theorem~\ref{M-n:eqcut} & (i) the post-cut budget', LEAN_ROW)
    tech = _row_after(tech, r'Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations (\texttt', CLAIM_ROW_T)
    return supp, tech
