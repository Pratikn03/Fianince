"""Pass of 29 November 2026: the exact learning rate of the uniform cut, and calibration from prices alone.

Adds Main Theorem n:exactrate after Theorem n:eqcut, updates the observability remark, the summary table, the
contributions list and the abstract, and adds Supplement Section sec:exactrate (proofs and numerical checks) after
Section sec:eqcut, with rows in the claims registers and the Lean table.

Numbers come from ceiling_suite/p1_theory/exact_rate_check_results.json (written by exact_rate_check.py) and from the
standalone Paper 1 Lean revision modules.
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
Keep the setting of Theorem~\ref{n:eqcut}(iv) and fix $\theta \in [0, 1)$, with post-cut principal root $D_\theta$. At $\theta=0$, the known budget is $\bar a$. Parts (ii) and (iii) concern $0<\theta<1$.
\begin{enumerate}
  \item[(i)] \emph{Prices suffice.} Suppose the supervisor sees only the prices $p_0, \dots, p_T$, with the fundamental unobserved. Let $\hat d_i = (T-i)^{-1}\sum_{t=i+1}^T \Delta p_t\Delta p_{t-i}$ for $1 \le i \le L'$, with $L' = \lceil C' \log T\rceil \ge L+1$ for large $T$. Set $\hat c_h = -\sum_{i = h+1}^{L'} (i - h)\hat d_i$, and let $\hat\phi$ solve the Yule--Walker equations of order $L$ for $(\hat c_h)$. The estimator of Theorem~\ref{n:eqcut}(iv) built from this $\hat\phi$ satisfies, with probability at least $1 - \beta$ and for $T \ge T_0$,
  \[
    |\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^4\, T^{-\gamma(\bar r + \mu)/2}.
  \]
  \item[(ii)] \emph{No method is faster than $h(D_\theta)/2$.} Suppose the population $M_0$ meets the hypotheses with strict inequalities, its pre-cut principal root is simple, and $Q'(D_\theta) \ne 0$, where $Q(D) = (1 - \bar a/D)\kappa_-(D)/(1 - D)$, so that $S^*_\theta = 1 - \theta S_M(1) Q(D_\theta)$. Then for all large $T$ there are two finite populations, each within total variation $C(\log T)^{-4}$ of $M_0$, such that every estimator computed from the pricing-error record $x_0, \dots, x_T$ or the price record $p_0, \dots, p_T$ errs by at least $c\,T^{-h(D_\theta)/2}(\log T)^{-5}$ with probability at least $1/12$ under one of them.
  \item[(iii)] \emph{The exponent $h(D_\theta)/2$ is attained.} An estimator computed from either record has $|\hat S^*_\theta - S^*_\theta| \le C\,(\log T)^5\, T^{-h(D_\theta)/2}$ with probability at least $1 - \beta$. Since $\gamma(z) < h(z)$ for every $z \in (\bar r, 1)$, the truncation bound of Theorem~\ref{n:eqcut}(iv) has a strictly smaller exponent.
\end{enumerate}
Fix $0<\beta<1$. The constants in~(i) and~(iii) depend on $\theta$ and the bounds and primitives listed in Theorem~\ref{n:eqcut}(iv). The constants in~(ii) may also depend on $M_0$.
\end{theorem}

We prove Theorem~\ref{n:exactrate} in Section~\ref{S-sec:exactrate}. Lean checks the return-autocovariance inversion under geometric decay, the slit-distance and scalar optimization inequalities, the numerical testing constant, and the post-cut root error given a residual bound. The statistical rates are proved on paper.

Part~(i) removes, for the uniform cut, the assumption that the supervisor sees pricing errors. The fundamental is a random walk whose increments are white and independent of the pricing error, so returns at lags $i \ge 1$ have the autocovariances of $\Delta x_t$, and $\hat c_h$ undoes the second difference. Fundamental news drops out of the population lags and still contributes to the sampling variance of $\hat c$. The double sum stays short because memories are bounded by $\bar r$ and the budget by $1 - m$, which makes the pricing error's autocovariances decay geometrically. The rate survives; the constants do not. In the realization of Section~\ref{S-sec:eqcut}, fundamental news has a standard deviation $''' + f'{n["ratio_sd"]:.1f}' + r'''$ times that of the pricing-error innovation, and returns carry $''' + _fmt_int(n['fis_lo']) + r'''$ to $''' + _fmt_int(n['fis_hi']) + r'''$ times less Fisher information about the truncated $S_M$ than pricing errors do. In simulation, a Whittle fit to $8$ million returns has median error $''' + f'{n["wh8"]:.3f}' + r'''$ in the post-cut budget, against $''' + f'{n["x5"]:.4f}' + r'''$ from $500{,}000$ pricing errors. In this calibration, a proxy for $x_t$ materially reduces the information cost (Remark~\ref{rem:obs}).

Parts~(ii) and~(iii) pin the exponent down. The record measures the population at the unit circle, the frequencies of a stationary record, while the cut asks about the Stieltjes transform at the post-cut root $D_\theta$, between the circle and the memories. The exponent $h(D_\theta)$ is the share of $D_\theta$'s view that the circle occupies: the closer the post-cut root lies to the memories, the more of the answer is carried by long memories that the record sees only in its far tail, and the slower the rate. Truncation treats the memory set as the whole disk $|w| \le \bar r$ and pays $\gamma(z)$, the same probability in the annulus $\bar r < |w| < 1$. At $\bar r = 0.7$, $(\gamma, h)$ is $(''' + f'{n["g1"]:.2f}, {n["h1"]:.2f}' + r''')$ at $z = 0.73$, $(''' + f'{n["g2"]:.2f}, {n["h2"]:.2f}' + r''')$ at $z = 0.85$ and $(''' + f'{n["g3"]:.2f}, {n["h3"]:.2f}' + r''')$ at $z = 0.94$; in the realization above ($\bar r = ''' + f'{n["rbar"]:.2f}' + r'''$, $D_\theta = ''' + f'{n["Dt"]:.3f}' + r'''$) it is $(''' + f'{n["gD"]:.2f}, {n["hD"]:.2f}' + r''')$. The optimal estimator replaces the truncation weights $z^{-(t+1)}$ by the coefficients of a polynomial approximation to $1/(z - r)$ on $[0, \bar r]$ that trades bias against variance; Section~\ref{S-sec:exactrate} constructs it. A discretized convex program illustrates the modulus that governs the rate. The lower bound allows the number of groups to grow with $T$. For a fixed number of groups at fixed spacing the model is finite-dimensional, and Theorem~\ref{n:cost} prices the spacing.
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

\emph{Proof.} By homogeneity it suffices to take $B=1$, since $\omega_z(\delta,B)=B\omega_z(\delta/B,1)$. Fix $c \in \ell^2$, write $A = \|c\|_2$ and $\epsilon = \sup_{[0, \bar r]}|g - p_c|$, and let $u(w) = 1 - (z - w)p_c(w)$, analytic in the unit disk with $u(z) = 1$. On $[0, \bar r]$, $|u| = |z - w||g - p_c| \le \epsilon$. The identity theorem gives $\epsilon>0$ since $u(z)=1$; on $|w| = \rho$, $|u| \le M_\rho = 1 + 2A(1 - \rho^2)^{-1/2}$. Let $h_\rho$ be the harmonic measure of $\{|w| = \rho\}$ in $\Omega_\rho = \{|w| < \rho\} \setminus [0, \bar r]$, $z < \rho < 1$. Since $\log|u|$ is subharmonic, the two-constants theorem gives $0 = \log|u(z)| \le h_\rho(z)\log M_\rho + \{1 - h_\rho(z)\}\log\epsilon$, so $\epsilon \ge M_\rho^{-q}$ with $q = h_\rho(z)/\{1 - h_\rho(z)\}$. Writing $\eta = \delta(1 - \rho^2)^{1/2}/2$ and $s = M_\rho \ge 1$,
\[
  \delta A + B\epsilon \ge \eta(s - 1) + Bs^{-q} \ge c_q\,\eta^{h_\rho(z)}B^{1 - h_\rho(z)}
\]
for $\eta \le B$. When $s\ge 2$, twice the left expression $\eta(s-1)+Bs^{-q}$ dominates $\eta s+Bs^{-q}$. The weighted arithmetic--geometric mean inequality with weight $h_\rho(z)$ cancels the power of $s$. When $s<2$, the term $Bs^{-q}\ge 2^{-q}B$ suffices. Thus $c_q=\min(1/2,2^{-q})$ works, uniformly for $\rho$ near one. By~\eqref{eq:exactdual}, $\omega_z(\delta, B) \ge c_q\eta^{h_\rho(z)}B^{1 - h_\rho(z)}$. It remains to compare $h_\rho$ with $h$. The function $h$ equals $1$ on the unit circle and extends harmonically across it by reflection, so $1 - h(w) \le C(1 - |w|)$ for $|w| \ge (1 + z)/2$; and $h_\rho - h$ is harmonic in $\Omega_\rho$, zero on the slit and equal to $1 - h \le C(1 - \rho)$ on $|w| = \rho$, so $0 \le h_\rho - h \le C(1 - \rho)$. With $1 - \rho = 1/\log(1/\delta)$, $\eta^{h_\rho(z)} \ge e^{-C}\eta^{h(z)}$ and $\eta \ge \delta/(2\log^{1/2}(1/\delta))$. \qed

\paragraph{Lemma B (approximants that attain it).} Let $K \subset \Omega$ be compact. There is $C$ such that for every $z \in K$, $B > 0$ and $0<\delta\le B/2$ there is $c = c(z) \in \ell^2$ with $\delta\|c\|_2 + B\sup_{[0, \bar r]}|g - p_c| \le C B^{1 - h(z)}\delta^{h(z)}\log^2(B/\delta)$; in particular $\omega_z(\delta, B)$ is at most the same bound.

\emph{Proof.} $\Omega$ is doubly connected, so there is a conformal map $\Phi$ of $\Omega$ onto an annulus $\{R < |\zeta| < 1\}$ taking the unit circle to $|\zeta| = 1$ and the slit to $|\zeta| = R$; then $h(w) = \log(|\Phi(w)|/R)/\log(1/R)$, and $\Phi$ extends analytically across the unit circle by reflection. Let $t = |\Phi(z)| = R^{1 - h(z)}$, $n \ge 1$, $s = Re^{1/n}$, and $\gamma_s = \{|\Phi| = s\}$, an analytic Jordan curve around the slit; for large $n$, $s < \min_K|\Phi|$. Split $f = \Phi^n$ by Cauchy's formula: $f_{\rm out}(w) = (2\pi i)^{-1}\oint_{|\zeta| = 1} f(\zeta)(\zeta - w)^{-1}\, d\zeta$ is analytic in the unit disk, and $f = f_{\rm out} + f_{\rm in}$ between $\gamma_s$ and the circle, with $f_{\rm in}(w) = -(2\pi i)^{-1}\oint_{\gamma_s} f(\zeta)(\zeta - w)^{-1}\, d\zeta$. Center the slit at $[-a,a]$ by a disk automorphism and straighten its boundary with $J(v)=a(v+v^{-1})/2$, $|v|>1$. The induced annulus map and its inverse extend through the inner circle by reflection. Its bounded radial derivative gives $|v|-1\ge c/n$ on the pullback of $\gamma_s$. For $|u|=1$, the factorization
\[
 |J(v)-J(u)|=\frac{a}{2|v|}|v-u|\,|v-\bar u|\ge \frac{a}{2|v|}(|v|-1)^2
\]
gives distance at least $cn^{-2}$ from the slit after undoing the disk automorphism. The inverse map and $J$ have bounded derivatives on this collar, so the lengths of $\gamma_s$ are bounded uniformly. The compact set $K$ and the outer circle keep positive distance from $\gamma_s$. Hence $|f_{\rm in}| \le Cs^n$ on $K$ and on the circle, so $|f_{\rm out}| \le 2$ in the disk (maximum principle) and $|f_{\rm out}(z)| \ge t^n - Cs^n \ge t^n/2$; and for $w$ on the slit, Cauchy's theorem gives $f_{\rm out}(w) = (2\pi i)^{-1}\oint_{\gamma_s} f(\zeta)(\zeta - w)^{-1}\, d\zeta$, so $|f_{\rm out}(w)| \le Cn^2s^n$. Put $u = f_{\rm out}/f_{\rm out}(z)$ and $p = (1 - u)/(z - w)$, analytic in the disk. Then $\sup_{[0, \bar r]}|g - p| = \sup|u|/|z - w| \le Cn^2(R/t)^n$ and $\|p\|_{H^2} \le \sup_{|w| = 1}|p| \le Ct^{-n}$. Choose $n=\lceil\log(B/\delta)/\log(1/R)\rceil$, so $R\delta/B<R^n\le \delta/B$ and $t^{-n}\le C(B/\delta)^{1-h(z)}$. Both terms then have the desired bound since $n\le C\log(B/\delta)$. For bounded $B/\delta$, increasing $C$ allows the zero approximant. For real $z$ take the real parts of the Taylor coefficients of $p$ so the approximation and coefficient norm bounds still hold. \qed

Since the annulus $\{\bar r < |w| < 1\}$ lies in $\Omega$ and $h > 0$ on $\{|w| = \bar r\} \setminus \{\bar r\}$, the maximum principle gives $h(z) > \gamma(z)$, the harmonic measure of the outer circle in that annulus, for $z \in (\bar r, 1)$. For $c_t=z^{-(t+1)}$ at $t<n$ and zero otherwise, $\|c\|_2\asymp z^{-n}$ for $n\ge1$. The approximation error is maximized at $r=\bar r$ and equals $(\bar r/z)^n/(z-\bar r)$. For small $\delta/B$, choose $n$ so $\bar r^n\asymp \delta/B$ for the upper bound. For the lower bound, if $\bar r^n\le\delta/B$ use the coefficient norm, and otherwise use the approximation error. Thus the infimum of the deterministic criterion in~\eqref{eq:exactdual} over truncation depths is of order $B^{1-\gamma(z)}\delta^{\gamma(z)}$.

\paragraph{Elliptic-integral formula.} Set $b=\bar r$, $a=b/(1+\sqrt{1-b^2})$, $w=(z-a)/(1-az)$, $A=a+a^{-1}$, and $x=w+w^{-1}$. For $b<z<1$,
\[
 h(z)=\frac{\int_x^A[(t^2-4)(A^2-t^2)]^{-1/2}\,dt}
            {\int_2^A[(t^2-4)(A^2-t^2)]^{-1/2}\,dt}.
\]
Indeed, $w$ centers the slit, and $w+w^{-1}$ sends the upper half of the centered domain to the lower half-plane. It sends the circle to $[-2,2]$ and the slit to the rays outside $[-A,A]$. The real gaps carry a zero normal derivative by symmetry. The Schwarz--Christoffel differential for the four corners $-A,-2,2,A$ maps to a rectangle with Dirichlet data 0 and 1 on opposite sides and zero normal derivative on the other two. Its normalized linear potential restricts to the displayed formula on $(2,A)$. Since $x$ decreases strictly with $z$, $h$ increases strictly.
'''


SUPP_SECTION_PROOFS = r'''
\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(i).} The pricing error $x$ is the stationary autoregression of Section~\ref{sec:eqcut} driven by flow shocks independent of the fundamental's increments. In $\Delta p_t = \Delta F_t + \Delta x_t$, fundamental news therefore contributes only at lag zero. At $i\ge1$ the autocovariance is $d_i = 2c_i - c_{i-1} - c_{i+1}$, with $c$ the autocovariance of $x$.

\emph{Decay and inversion.} The coefficients satisfy $0\le\phi_j\le C\bar r^j$ and $\sum_j\phi_j\le1-m$. For $\Phi(w)=\sum_j\phi_j w^{j+1}$, choose $1<R_0<1/\bar r$ close enough to one that $\Phi(R_0)\le1-m/2$. This is possible uniformly because $\sum_j(j+1)\phi_jR^{j}$ is bounded on any fixed $1\le R<1/\bar r$. Cauchy's estimate bounds the coefficients of $(1-\Phi)^{-1}$ by $2R_0^{-j}/m$. The covariance is the convolution of these coefficients with their lagged copy, so $|c_h|\le C\rho^h$ for $\rho=R_0^{-1}<1$. For $0\le h\le L'$, the finite second-difference identity yields
\[
  c_h+\sum_{i=h+1}^{L'}(i-h)d_i=(L'-h+1)c_{L'}-(L'-h)c_{L'+1}.
\]
Its right side is bounded by $C(L'+1)\rho^{L'}$ and vanishes as $L'$ grows, giving the stated inversion.

\emph{Sampling.} The returns are a centered stationary Gaussian vector with covariance operator norm bounded by a constant, since their spectral density is bounded by $\sigma_F^2/(2\pi)+4\sup f_x$. The quadratic form for $\hat d_i$ is unbiased and has a symmetric matrix with entries $1/[2(T-i)]$ on the diagonals at offsets $\pm i$. Its operator norm is at most $(T-i)^{-1}$ and its squared Frobenius norm is $1/[2(T-i)]$. After conjugation by the square root of the return covariance those bounds change by constants. Hanson--Wright and a union bound for $i\le L'=O(\log T)$ yield $\max_i|\hat d_i-d_i|\le C\{\log(L'/\beta)/T\}^{1/2}$. Choose $C'$ so that $L'\ge L+1$ and $\rho^{L'}\le T^{-1/2}$. The inversion then yields $E_c=\max_{0\le h\le L}|\hat c_h-c_h|\le C(\log T)^2\{\log(\log T/\beta)/T\}^{1/2}$ for large $T$.

\emph{Yule--Walker.} The true covariance matrix $\Gamma_L$ has smallest eigenvalue at least $2\pi\inf f_x\ge\sigma_e^2/4$, because $|1-\Phi|\le2$ on the unit circle. We have $\|\hat\Gamma_L-\Gamma_L\|\le LE_c$, so the inverse of $\hat\Gamma_L$ is bounded on the sampling event for large $T$. The omitted tail of the autoregression contributes a vector of norm at most $C\sqrt{L}\sum_{j\ge L}\phi_j$. Subtracting the normal equations for $\hat\phi$ and $\phi_{0:L-1}$ bounds $E_\phi=\|\hat\phi-\phi_{0:L-1}\|_2$ by $C(\sqrt L E_c+LE_c\|\phi_{0:L-1}\|_2+\sqrt L\sum_{j\ge L}\phi_j)$. Use $\|\phi_{0:L-1}\|_2\le1$ and $\bar r^L\le T^{-1/2}$ to get $E_\phi\le C(\log T)^3\{\log(\log T/\beta)/T\}^{1/2}$. If the sample matrix is singular, use a fixed fallback. Steps~2 and~3 of the proof of Main Theorem~\ref{M-n:eqcut}(iv) use only $E_\phi$ and amplify it by at most $C\sqrt L T^{(1-\gamma)/2}$. This gives the bound in~(i), and the same bound holds for the pilot root. \qed

\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(iii).} Let $\hat\phi$ come from either record, so that $E_\phi \le \delta_T = C(\log T)^3\{\log(\log T/\beta)/T\}^{1/2}$ with probability at least $1 - \beta/2$ (Step~1 of Section~\ref{sec:eqcut} with failure probability tuned to $\beta/2$, or part~(i)). Use the pre-cut plug-in $\hat D=1+\bar a-\hat\phi_0$ in the definitions of $a^*$ and $\kappa^*$ from Main Theorem~\ref{M-n:eqcut}(iv). Local smoothness and the positive denominator margin preserve the tap error order. The effective taps $\hat k_t$ ($\hat k_0 = (\hat\phi_0 - a^*)/\kappa^*$, $\hat k_t = \hat\phi_t/\kappa^*$) then satisfy $\|\hat k - k_{0:L-1}\|_2 \le C\delta_T$, and $\|k_{t \ge L}\|_2 \le CT^{-1/2}$. \emph{Stage 1.} The estimator of Main Theorem~\ref{M-n:eqcut}(iv), or of part~(i), gives $|\hat D^{(1)} - D_\theta| \le \tau_T/2$ with $\tau_T = C(\log T)^4T^{-\gamma/2}$. Use confidence $1-\beta/2$ for this pilot as well. \emph{Stage 2.} On a grid of mesh at most $T^{-1}$ in $W_T = [\hat D^{(1)} - \tau_T,\hat D^{(1)} + \tau_T]$, tested for inclusion in the real admissible interval $(\max(D_{\min},\bar r),1)$, set $\hat G(z) = \sum_{t < L}c_t(z)\hat k_t$ with $c(z)$ from Lemma~B at $\delta = \delta_T$ and a fixed class upper bound $B$ on $\tilde W$, truncated to $t < L$; interpolate linearly; form $\hat S_M$ from~\eqref{eq:SMfromphi}, which is affine in $G_{\tilde M}$; take the largest root of the estimated~\eqref{M-eq:Fcut} on $W_T$; and evaluate $1 - \theta\hat S_M(1)Q(\hat D_\theta)$. Use a fixed fallback output if the inclusion test fails or the estimated residual has no root in the search interval. Since $0<\theta<1$ and the population is positive, the true principal root lies strictly below one, and the inclusion test succeeds on the pilot event for large $T$. The bound $B$ is known from $\bar W$ and the pre-cut margin. Since $G_{\tilde M}(z) - \sum_t c_tk_t = \int(g - p_c)\, d\tilde M$,
\[
  |\hat G(z) - G_{\tilde M}(z)| \le \|c(z)\|_2(C\delta_T + CT^{-1/2}) + \tilde W\sup_{[0, \bar r]}|g - p_{c(z)}| \le C\delta_T^{h(z)}\log^2 T,
\]
uniformly on the grid, and the interpolation adds $O(T^{-2})$ because $G_{\tilde M}$ has bounded second derivative on $W_T$. Let $\epsilon_T = (\log T)^5T^{-h(D_\theta)/2}$. Since $h$ is smooth and $W_T$ lies within $2\tau_T$ of $D_\theta$, the uniform residual error is at most $C\epsilon_T$ for fixed $\beta$ and $h(D_\theta)<1$. The true residual has derivative bounded below by $m>0$ on $W_T$ for all large $T$. At $D_\theta\pm 2C\epsilon_T/m$, the continuous estimated residual has opposite signs. Both points are in $W_T$ since $h(D_\theta)>\gamma(D_\theta)\ge\gamma(\bar r+\mu)$ implies $\epsilon_T=o(\tau_T)$. Every estimated root in $W_T$ has distance at most $C\epsilon_T/m$ by the same derivative bound and $S_M(1)$ is estimated by truncation at rate $C(\log T)^{7/2}T^{-1/2}$, its weights being all equal to one. Lipschitz continuity of $Q$ finishes the proof. \qed

\paragraph{Proof of Main Theorem~\ref{M-n:exactrate}(ii).} Write $D$ for the pre-cut root of $M_0$, $\tilde M_0 = h_DM_0$ for its effective measure, $z_0 = D_\theta(M_0)$, $h = h(z_0)$, and set $B = (\log T)^{-4}$ and $\delta = c_0T^{-1/2}$. \emph{The pair.} By Lemma~A and the duality there is a finitely supported $\nu$ on $(0, \bar r]$ with $|\nu| \le B$, $\|k(\nu)\|_2 \le \delta$ and $G_\nu(z_0) \ge c\,B^{1 - h}\{\delta/\log^{1/2}(B/\delta)\}^{h}$. Replacing $\nu$ by $\nu - k_0(\nu)\delta_{\bar r}$ makes $k_0(\nu) = 0$ This increases total variation by at most $\delta$ and the moment norm by at most $\delta(1-\bar r^2)^{-1/2}$. It changes $G_\nu(z_0)$ by at most $\delta/(z_0-\bar r)$, which is negligible relative to the lower bound since $h<1$. Absorb these constant-factor changes in the bounds below. Let $\alpha = 1 - k_0(\nu_-)/k_0(\tilde M_0) \in [1 - CB, 1]$, $\tilde M_\pm = \alpha\tilde M_0 + \nu_\pm$ and $M_\pm = \tilde M_\pm(D - r)/(D - \bar a)$. Both are positive, finitely supported and within total variation $CB$ of $\tilde M_0$ and $M_0$, and $\tilde M_+ - \tilde M_- = \nu$. Both have effective mass $k_0(\tilde M_0)$. Since $S_{M_\pm}(D) = k_0(\tilde M_\pm)/(D - \bar a)$, $D$ solves the pre-cut equilibrium equation for both, and the pre-cut margin makes the perturbation of the pre-cut residual uniformly $O(B)$ in $C^1$ on $[D,1]$. At the simple largest root the derivative is positive. It stays positive on a fixed right neighborhood of $D$ for the perturbed residuals, and beyond that neighborhood the original residual has a strictly positive minimum on the remaining compact interval. Thus $D$ is still their largest root. For large $T$ both meet the hypotheses with the slack of $M_0$ halved. Their pricing-error autoregressions share $a^*$, $\kappa^*$ and the innovation variance and differ by $\Delta\phi_j = \kappa^*k_j(\nu)$, so $\|\Delta\phi\|_2 \le C\delta$.

\emph{Information.} Write $N=T+1$ and $\Sigma_\pm$ for the $N\times N$ Toeplitz covariances of the two stationary Gaussian pricing-error records. Their spectra are $f_\pm=\sigma_e^2/(2\pi |1-\Phi_\pm|^2)$. On the unit circle $|1-\Phi_\pm|$ lies in a fixed positive compact interval, so $\|f_+-f_-\|_{L^2}\le C\|\Phi_+-\Phi_-\|_{L^2}=C'\|\Delta\phi\|_2$ by Parseval. Counting entries on each diagonal and applying Parseval to the covariance coefficients gives $\|\Sigma_+-\Sigma_-\|_F^2\le C N\|\Delta\phi\|_2^2$. Uniform spectral lower and upper bounds imply that the eigenvalues $\lambda_i$ of $\Sigma_-^{-1/2}\Sigma_+\Sigma_-^{-1/2}$ stay in a positive compact interval. The Gaussian divergence is
\[
  \tfrac12\sum_{i=1}^N(\lambda_i-1-\log\lambda_i)
     \le C\|\Sigma_-^{-1/2}(\Sigma_+-\Sigma_-)\Sigma_-^{-1/2}\|_F^2
     \le C'(T+1)\delta^2.
\]
Take $c_0$ sufficiently small to make this at most one. The law of the fundamental is the same under both alternatives and is independent of the pricing errors. Adding it preserves divergence and mapping their joint record to prices can only decrease it. For $\Delta=|S^*_\theta(M_+)-S^*_\theta(M_-)|$, selecting the parameter value closer to an estimate makes any wrong decision imply estimation error at least $\Delta/2$. The Bretagnolle--Huber bound \citep[Lemma 2.6]{tsybakov2009} on the sum of testing errors gives $\max_\pm P_\pm(|\hat S-S^*_\theta(M_\pm)|\ge\Delta/2)\ge e^{-1}/4\ge1/12$.

\emph{The separation.} On $J$, $F_+ - F_- = \theta\kappa_-(z)(D - z)G_\nu(z)/(D - \bar a)$. Write $F_s=F_-+s(F_+-F_-)$ for $0\le s\le1$. On a fixed interval about $z_0$, the strict branch margin and uniform $C^1$ perturbation bound give $F_s'\ge m>0$ and $|F_s(z_0)|\le C_F B$. At $z_0\pm 2C_F B/m$ the signs are opposite. Thus its simple root $D(s)$ lies within $2C_F B/m$ of $z_0$. The principal branch persists by the original derivative margin on $J$. With $L=\log(B/\delta)$, Cauchy's estimate on discs of radius $L^{-1}$ centered within this shrinking interval gives $|G'_\nu|\le C L^3\delta^h B^{1-h}$ throughout the interval. Indeed, $h$ varies there and on the discs by $O(L^{-1})$ because $B=o(L^{-1})$. Then
\[
  D_+ - D_- = -\int_0^1 \frac{\theta\kappa_-(D(s))\{D - D(s)\}G_\nu(D(s))}{(D - \bar a)\,\partial_DF_s(D(s))}\, ds,
\]
where every factor except $G_\nu$ is bounded and bounded away from zero with a fixed sign, since $D(s) > D$ for $\theta < 1$. Because $|G_\nu(D(s)) - G_\nu(z_0)| \le C B L^3\delta^h B^{1-h}$ and $B\log^{3 + h/2}(1/\delta) \to 0$, $G_\nu(D(s)) \ge G_\nu(z_0)/2$, so $|D_+ - D_-| \ge c\,G_\nu(z_0)$. Finally $S^*_\theta = 1 - \theta S_M(1)Q(D_\theta)$, the reconstruction identity and the equal masses give $|S_{M_+}(1)-S_{M_-}(1)|\le C|G_\nu(1)|\le C\sum_t|k_t(\nu)|$. Splitting at $n=\lceil\log(B/\delta)/\log(1/\bar r)\rceil$, the first $n$ taps sum in absolute value to at most $C\sqrt n\,\delta$ by Cauchy--Schwarz and the remaining taps to at most $CB\bar r^n/(1-\bar r)\le C'\delta$. Hence the change in $S_M(1)$ is $O(\delta\sqrt{\log(B/\delta)})$, negligible relative to $G_\nu(z_0)$, and $|Q'| \ge c$ near $z_0$, so $\Delta \ge c\,G_\nu(z_0) \ge c\,T^{-h/2}(\log T)^{-5}$, since $B^{1 - h}\log^{-h/2}(1/\delta) \ge c(\log T)^{-9/2}$. \qed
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
\paragraph{Numerical checks.} The script \texttt{exact\_rate\_check.py} in the replication archive computes the following. (a) $h$ by a disk automorphism taking the slit to $[-a, a]$, the Joukowski map and a harmonic series fitted to the boundary values (maximal boundary residual $''' + _sci(max(x['boundary_residual'] for x in RES['h_vs_gamma'])) + r'''$); a Brownian walk-on-spheres simulation with $200{,}000$ paths agrees to within $''' + f'{max(abs(x["h_series"] - x["h_walk_on_spheres"]) for x in RES["walk_on_spheres"]):.4f}' + r'''$ at $\bar r = 0.7$ and $z \in \{0.75, 0.85, 0.95\}$. Pairs $(\gamma, h)$ at $(\bar r, z)$: ''' + rows + r''' $h$ exceeds $\gamma$ everywhere, most near the memories. (b) The modulus $\omega_z(\delta, 1)$ for $\bar r = 0.7$, solved as a second-order cone program over $700$ nodes and $160$ moments, has local slopes ''' + sl75 + r''' in $\log\delta$ at $z = 0.75$ ($h = ''' + f'{m75["h"]:.4f}' + r'''$, $\gamma = ''' + f'{m75["gamma"]:.4f}' + r'''$) and ''' + sl85 + r''' at $z = 0.85$ ($h = ''' + f'{m85["h"]:.4f}' + r'''$, $\gamma = ''' + f'{m85["gamma"]:.4f}' + r'''$), for $\delta$ from $10^{-3}$ to $10^{-8}$; the worst case of truncation at the best depth has slopes ''' + tr75 + r''' at $z = 0.75$, that is, $\gamma$. (c) On the realization of Section~\ref{sec:eqcut} ($\Delta\eta = 0.05$, $50\%$ cut, $D_\theta = ''' + f'{n["Dt"]:.4f}' + r'''$, $Q'(D_\theta) \ne 0$ with $\partial(1 - \theta S_M(1)Q)/\partial D = ''' + f'{n["dxi"]:.1f}' + r'''$), the Whittle information about $\sum_{j < L}\phi_jz^{-(j+1)}$ from returns is $''' + _fmt_int(n['fis_lo']) + r'''$ to $''' + _fmt_int(n['fis_hi']) + r'''$ times smaller than from pricing errors for $L \in \{8, 13, 20\}$ and $z \in \{D_\theta, 0.75\}$, growing with $L$. (d) Median absolute errors of the post-cut budget (20 records each): ''' + simtxt + r'''. The simulation uses the common-denominator FFT variant of the moment estimator of part~(i). At these record lengths fundamental news dominates sampling error, and the double sum amplifies that error by up to order $L'^2$.
'''


def main_text(t):
    t = _rep(t, r'''Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, with $\mu$ the margin of the pre-cut root above the largest memory, and the error does not grow as the spacing shrinks.
''', r'''Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, using the memory margin of the search interval, and the error does not grow as the spacing shrinks.
''' + theorem_text())
    t = _rep(t,
             r'primitive weight in $[W_{\min}, \bar W]$, and $\partial_D F',
             r'primitive weight in $[W_{\min}, \bar W]$, pre-cut root $D \ge \max(D_{\min},\bar r)+\mu$, and $\partial_D F')
    t = _rep(t,
             r'Since $F(1; \theta) > 0$,',
             r'For $\theta>0$, $F(1; \theta)>0$. Hence')
    t = _rep(t,
             r'Take the largest root of~\eqref{eq:Fcut} with $\hat S_M$ in place of $S_M$ and evaluate~(i).',
             r'Take the largest root of~\eqref{eq:Fcut} with $\hat S_M$ in place of $S_M$ on $[\max(D_{\min},\bar r)+\mu,1]$ and evaluate~(i). Use a fixed fallback if the plug-in is undefined or no root is found.')
    t = _rep(t, r'''or a state-space model with known fundamental variance; we do not prove the upper bounds for that case.''',
             r'''or a state-space model with known fundamental variance. For the uniform cut in equilibrium, Theorem~\ref{n:exactrate}(i) shows that prices alone suffice at the same rate up to logarithms, with a large information loss in the calibration. The other upper bounds still assume pricing errors are observed.''')
    t = _rep(t, r'''Uniform cut, dealer equilibrium & pre-cut reduced form & $(\log T)\,T^{-\gamma/2}$, free of the spacing (Theorem~\ref{n:eqcut}(iv)) & not needed''',
             r'''Uniform cut, dealer equilibrium & pre-cut reduced form, or prices alone & exponent exactly $h(D_\theta)/2$ up to logarithms; truncation gives $\gamma/2 < h/2$ (Theorems~\ref{n:eqcut}(iv), \ref{n:exactrate}) & not needed''')
    t = _rep(t, r'''and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}).''',
             r'''and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}). We find the local minimax exponent $h/2$ for the post-cut budget under the conditions of the theorem. Here $h$ is a harmonic measure that quantifies the effect of extrapolating from the record's frequencies to the post-cut root. The exponent is attained even when the supervisor sees only prices (Theorem~\ref{n:exactrate}).''')
    t = _rep(t, r'''When dealer impact responds, the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one.''',
             r'''When dealer impact responds, the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one; we identify its local minimax learning exponent under a branch margin and show that a record of prices attains it up to logarithmic factors.''')
    return t


def supplement(doc):
    """Insert the new section after Section sec:eqcut (before the Taiwan protocol section) and add register rows."""
    anchor = r'\section{The registered Taiwan test: protocol, timeline and every outcome}\label{sec:p1t}'
    doc = _rep(doc, anchor, SUPP_SECTION_HEAD + SUPP_SECTION_PROOFS + supp_numerics() + '\n' + anchor)
    return doc


S18_LEAN = (
    r'geometric inversion and remainder (\nolinkurl{geometric_acov_inversion}, \nolinkurl{geometric_acov_truncation}), '
    r'scalar modulus inequality (\nolinkurl{modulus_tradeoff}), slit distance (\nolinkurl{joukowski_slit_distance}), '
    r'testing constant (\nolinkurl{bretagnolle_huber_one_twelfth}), and root error given a residual bound '
    r'(\nolinkurl{post_cut_root_error})'
)
S18_PAPER = r'covariance concentration, conformal approximation, Gaussian divergence and minimax separation'
S18_INPUTS = r'geometric covariance decay, a divergence bound, and slope and residual bounds'
CLAIM_ROW_S = r'Thm.~\ref{M-n:exactrate} & ' + S18_LEAN + ' & ' + S18_INPUTS + ' & ' + S18_PAPER
CLAIM_ROW_T = CLAIM_ROW_S
LEAN_ROW = r'Theorem~\ref{M-n:exactrate} & ' + S18_LEAN + ' & ' + S18_PAPER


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
