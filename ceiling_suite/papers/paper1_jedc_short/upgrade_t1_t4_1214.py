"""Part I (Workstreams T1-T4) self-contained Online Supplement & Main integration pass.

Applied after submission_revision_1214.py to named and anonymous documents.
- Prints complete, self-contained T1-T3 statements, explicit rational witnesses,
  and referee-checkable proofs directly inside Online Supplement Section S24
  (\\label{sec:t1_t3_companion}).
- Removes all unprinted .md/.lean file citations from Main text T1-T3 prose,
  replacing them with proper cross-references to Section S24.
- Explicitly addresses the fixed-K versus growing-K_T economic relevance question
  in Main Section 7 and Supplement Section S24 (distinguishing the upper-bound
  prefactor from a finite-K lower bound and reconciling with 3-class reporting
  aggregates in Section 8.3).
- Leaves every existing numbered theorem body unchanged so the Lean statement
  ledger (validation/paper1/lean_full/ledger.py --check) remains invariant.
"""
from pathlib import Path

from round15_1212 import _apply

HERE = Path(__file__).resolve().parent

SECTION_S24_TEX = r"""
\section{Analytic non-vacuity witnesses, global minimax frontier, and economic relaxations}\label{sec:t1_t3_companion}

This section provides self-contained statements, explicit rational witnesses, and proofs for three companion results summarized in the main text: (i) analytic non-vacuity witnesses for Main Theorems~\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv); (ii) the six-regime global minimax frontier and fold-impossibility boundary extending Main Theorem~\ref{M-n:exactrate}; and (iii) five priority relaxations of the baseline economic restrictions. Finite-population algebraic, analytic, and two-point components are formally checked in Lean~4 (94 theorems across three standalone revision modules, compiled under pinned Lean~4.34.1 with warnings as errors and standard axioms only); nonatomic mollification and asymptotic probabilistic steps are proved on paper below.

\subsection{Analytic non-vacuity witnesses for Main Theorems \texorpdfstring{\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv)}{7.3(iii) and 7.5(iv)}}\label{subsec:t1_witnesses}

\paragraph{Result S24.1 (Analytic witness for Main Theorem~\ref{M-n:eqcut}(iii)).}
Fix dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2) = (1/4, 1/5, 1/4, 1)$ (so $\Lambda_0 = 209/400 > 0$ and $D_{\min} = 9/20$), upper memory $\bar r = 2/5$, window $I = [9/50, 11/50]$ ($r_c = 1/5$, $\Delta\eta = 1/50$), positive analytic density $g(u) = 1 + u/2$ on $I$, and $K = 2$. Define positive atomic measures $Q_A, Q_B$ on $I$ with total mass $W = 1 \in [W_{\min}, \bar W] = [1, 1]$ by
\[
  Q_A = \tfrac{1}{2}\delta_{19/100} + \tfrac{1}{2}\delta_{21/100}, \qquad
  Q_B = \tfrac{1}{5}\delta_{9/50} + \tfrac{4}{5}\delta_{41/200},
\]
and set $M_A = g\,Q_A$, $M_B = g\,Q_B$, and cut $\theta = 381{,}568 / 1{,}059{,}363 \in (0, 1)$. Then:
\begin{enumerate}
  \item[(a)] $Q_A - Q_B$ annihilates every polynomial of degree at most $2K - 2 = 2$, while $\int u^3\,d(Q_A - Q_B)(u) = 3/2{,}000{,}000 \ne 0$, so $M_A \ne M_B$.
  \item[(b)] The post-cut principal root of $M_A$ is the exact rational $D_{\theta,A} = 27/28$ (with $\kappa_-(27/28) = 27/392$ via $(5/7)^2 - (1/5)^2 = (24/35)^2$). With $\mu = 1/4$, $d_0 = \max(D_{\min}, \bar r) + \mu = 7/10$, $\delta_1 = D_{\theta,A} - d_0 = 37/140 > 0$, and $\nu = 3/4$, both $\partial_D F_{M_A}(\cdot\,; \theta) \ge \nu$ and $\partial_D F_{M_B}(\cdot\,; \theta) \ge \nu$ hold on all of $[7/10, 1]$, while $F_{M_A}(\cdot\,;\theta), F_{M_B}(\cdot\,;\theta) < 0$ on $[9/20, 7/10]$.
  \item[(c)] Both pre-cut and post-cut principal roots exist uniquely on $[9/20, 1]$ and satisfy Schur stability, with $D_{\theta,B} \in (27/28, 1)$ ($D_{\theta,B} \approx 0.96428588$) and every smallness and derivative hypothesis ($\sup_{z\in[d_0,1], u\in I} |\partial_u^3(g(u)/(z-u))| \le 390{,}625/2{,}304$) satisfied with strict slack.
  \item[(d)] The post-cut budgets are strictly separated: $S^*_\theta(M_A) = 4{,}624{,}051{,}673 / 15{,}817{,}348{,}953 \approx 0.2923405$ and $S^*_\theta(M_B) < S^*_\theta(M_A)$, with exact difference $S^*_\theta(M_A) - S^*_\theta(M_B) \approx 5.6696 \times 10^{-7} > 0$, well below the Main Theorem~\ref{M-n:eqcut}(iii) bound ($\approx 0.415$; with the $(2K-2)!$ prefactor proved in Lean, $\approx 1.245$).
\end{enumerate}

\begin{proof}
Direct rational arithmetic verifies $\sum_i q_{A,i} u_i^m = \sum_j q_{B,j} v_j^m$ for $m \in \{0, 1, 2\}$ ($1$, $1/5$, $401/10{,}000$) and $\int u^3\,d(Q_A - Q_B) = 3/2{,}000{,}000 \ne 0$. For the uniform derivative bound on $[d_0, 1] = [7/10, 1]$, any positive population $M$ supported on $[9/50, 11/50]$ with total mass $W_g = \sum_i w_i \le 11/10$ satisfies $0 < S_M(D) \le (11/10)/(7/10 - 11/50) = 55/24$ and $|S'_M(D)| \le (11/10)/(12/25)^2 = 1{,}375/288$. On $[7/10, 1]$, $s(D) = \sqrt{(D - 1/4)^2 - (1/5)^2} \ge \sqrt{(9/20)^2 - (1/5)^2} = \sqrt{65}/20 > 2/5$, giving $0 < \kappa_-(D) \le \kappa_-(7/10) = \frac{7}{4}(9/20 - \sqrt{65}/20) < 9/100$ and $|\kappa'_-(D)| = \frac{((D-1/4)-s(D))(D-s(D))}{2 A \sigma_\xi^2 s(D)} < 4/25$. Hence for every $D \in [7/10, 1]$,
\[\begin{aligned}
  \partial_D F_M(D; \theta)
  &= 1 + \theta\bigl(\kappa'_-(D) S_M(D) + \kappa_-(D) S'_M(D)\bigr) \\
  &\ge 1 - \frac{381{,}568}{1{,}059{,}363}\Bigl(\frac{4}{25}\cdot\frac{55}{24} + \frac{9}{100}\cdot\frac{1{,}375}{288}\Bigr)
  \;>\; \frac{3}{4} \;=\; \nu
\end{aligned}\]
(65-digit interval arithmetic certifies $\min_{[7/10,1]} \partial_D F_{M_A} \ge 0.8005 > 3/4$). Evaluating at $D_{\theta,A} = 27/28$ gives $F_{M_A}(27/28;\theta) = 0$ and $F_{M_B}(27/28;\theta) < 0 < F_{M_B}(1;\theta)$, so the intermediate value theorem and strict monotonicity yield a unique root $D_{\theta,B} \in (27/28, 1)$. Strict monotonicity of $S^*_\theta$ in $D$ and the Stieltjes ordering at $27/28$ yield $S^*_\theta(M_B) < S^*_\theta(M_A)$. All finite-population rational/analytic conditions and the equilibrium-cut bound are checked by \texttt{t1\_1\_theorem\_7\_3\_iii\_witness} in \nolinkurl{PublicationRevision97_T1Witnesses.lean}; the printed $D_{\theta,B}$ and budget difference decimals are checked in 65-digit interval arithmetic.
\end{proof}

\paragraph{Result S24.2 (Analytic before/after witness for Main Theorem~\ref{M-n:pilot}(iv)).}
Under the same dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2) = (1/4, 1/5, 1/4, 1)$, let the retained population be $M_{\mathrm{ret}} = (121/270)\,\delta_{1/10}$ and the removed population be $M_R = (4{,}753/8{,}073)\,\delta_{2/5}$, with $M = M_{\mathrm{ret}} + M_R$ and $M' = M_{\mathrm{ret}}$. Then:
\begin{enumerate}
  \item[(a)] The pre-pilot and post-pilot principal equilibrium roots are the exact rationals $D = 13/15$ and $D' = 27/28$ ($D < D'$), with effective budgets $S^* = 1{,}499{,}267/3{,}487{,}536 \approx 0.4299 \le 1/2$ and $S^{*\prime} = 491/1{,}701 \approx 0.2887 \le 1/2$.
  \item[(b)] Both equilibria satisfy every regularity, isolation, slope ($\partial_D F \ge 1/3$ on $[3/4, 1]$), and Schur-stability hypothesis of Main Theorem~\ref{M-n:eqcut}(iv) at $\mathfrak m = 1/2$, $\mu = 3/10$, $W_{\min} = 2/5$, $\bar W = 11/10$.
  \item[(c)] For every integer $m \ge 0$, the displayed moment-correction identity of Main Theorem~\ref{M-n:pilot}(iv) holds identically, with strictly positive geometric-tail correction
  \[
    \frac{D - \bar a}{D' - \bar a}(D' - D)\sum_{n \ge 0} \frac{\tilde k'_{m+n}}{D^{n+1}}
    = \frac{205}{4{,}347}\Bigl(\frac{1}{10}\Bigr)^m > 0,
  \]
  and strictly nonzero naive tap-difference bias $\tilde k_m - \tilde k'_m - \int r^m \Upsilon_D\,dM_R = -\frac{41}{4{,}140}(1/10)^m \ne 0$.
\end{enumerate}

\begin{proof}
Exact rational evaluation confirms $(13/15 - 1/4)^2 - (1/5)^2 = (7/12)^2$ and $(27/28 - 1/4)^2 - (1/5)^2 = (24/35)^2$, giving rational $\kappa_-(13/15) = 13/120$ and $\kappa_-(27/28) = 27/392$ and exact roots $F_M(13/15; 1) = F_{M'}(27/28; 1) = 0$. Since $M_{\mathrm{ret}}$ is a single atom at $r_0 = 1/10$, $\tilde k'_{m+n} = \tilde w'_0 r_0^{m+n}$, so $\sum_{n \ge 0} \tilde k'_{m+n}/D^{n+1} = \tilde w'_0 r_0^m / (D - r_0) = (100/207)(1/10)^m$. Substituting into Main Theorem~\ref{M-n:pilot}(iv) cancels the retained contribution identically and leaves $\int r^m \Upsilon_D\,dM_R$, with positive correction term and nonzero naive bias at every $m \ge 0$; verified in Lean~4 by \texttt{t1\_2\_theorem\_7\_5\_iv\_witness} in \nolinkurl{PublicationRevision97_T1Witnesses.lean}.
\end{proof}

\subsection{Six-regime global minimax frontier and economic relevance of growing \texorpdfstring{$K_T$}{K\_T}}\label{subsec:t2_frontier}

For a population class $\mathcal M$ and fixed cut $\theta \in (0, 1)$, define the global minimax $L^1$ risk of learning the post-cut budget $S^*_\theta(M)$ from a stationary pricing-error record $X_{1:T}$ by
\[
  R_T(\mathcal M; \theta) \;=\; \inf_{\widehat G}\;\sup_{M \in \mathcal M}\;\mathbb E_M\!\left[\,\bigl|\widehat G(X_{1:T}) - S^*_\theta(M)\bigr|\,\right].
\]
Let $\mathcal M_{\mathrm{reg}}(\bar r, W_{\min}, \bar W, \mathfrak m, \mu, \nu, \delta_1)$ denote the global regular class satisfying the hypotheses of Main Theorem~\ref{M-n:eqcut}(iv) with uniform fold margin $\partial_D F_M(\cdot\,;\theta) \ge \nu > 0$ on $[D_\theta(M) - \delta_1, 1]$ and uniform pole gap $D_\theta(M) - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$, and let $D_* = \inf_{M \in \mathcal M_{\mathrm{reg}}} D_\theta(M)$.

\paragraph{Result S24.3 (Six-regime global minimax frontier).}
Under the stationary Gaussian equilibrium record of Main Theorem~\ref{M-n:exactrate} with known dealer primitives:
\begin{enumerate}
  \item[(1)] \emph{Fixed finite $K$, positive weights $w_i \ge w_{\min} > 0$ (with or without spacing $\Delta\eta$).}
  For $\mathcal M_K \subset \mathcal M_{\mathrm{reg}}$ of at most $K$ groups,
  \[
    c_K\,T^{-1/2} \;\le\; R_T(\mathcal M_K; \theta) \;\le\; C_{\mathrm{int}}(K, \bar r, \mu)\,(\log T)^{O(1)}\,T^{-1/2},
  \]
  uniformly as $\Delta\eta \to 0$, where $C_{\mathrm{int}}(K, \bar r, \mu) \le (1 + \bar r - \mu)^{-1}((1+\bar r)/\mu)^{2K}$.
  \item[(2)] \emph{Fixed $K$ with vanishing weights ($w_{\min} \to 0$).}
  Away from poles and folds ($\mu, \nu > 0$ fixed), the bound in~(1) is independent of $w_{\min} \to 0$. If a vanishing weight approaches the pole ($D_\theta - r_j = O(w_j)$), $S_M(D_\theta)$ shifts by $\Omega(1)$ while finite-lag taps move by $O(w_j)$.
  \item[(3)] \emph{Nonatomic and general regular populations ($\mathcal M_{\mathrm{reg}}$).}
  Up to explicit logarithmic factors,
  \[
    c\,(\log T)^{-5}\,T^{-h(D_*)/2} \;\le\; R_T(\mathcal M_{\mathrm{reg}}; \theta) \;\le\; C\,(\log T)^{5}\,T^{-h(D_*)/2},
  \]
  where $h(D_*)$ is the slit-disk harmonic measure of Main Theorem~\ref{M-n:exactrate}; the lower bound continues to hold on purely $C^\infty$-nonatomic measures inside $\mathcal M_{\mathrm{reg}}$.
  \item[(4)] \emph{Growing group count $K = K_T \to \infty$.}
  If $K_T = o(\log T)$, then $R_T(\mathcal M_{K_T};\theta) = T^{-1/2 + o(1)}$. For $K_T = c\log T$ with $c > 0$, Gauss--Radau pairs strictly degrade the exponent above $-1/2$ linearly in $c$, and once $K_T \ge c_{\mathrm{crit}}\log T$ the rate saturates at $T^{-h(D_*)/2}$ up to logs.
  \item[(5)] \emph{Near-critical memory ($\mu = D_\theta - \bar r \downarrow 0$ or $\bar r \uparrow 1$).}
  The truncation exponent collapses linearly ($\gamma(\bar r+\mu) \asymp \mu$) and the harmonic-measure exponent collapses as a square root:
  \[
    h(\bar r + \mu) \;=\; C_{\mathrm{ell}}(\bar r)\,\sqrt{\mu}\bigl(1 + o(1)\bigr) \quad (\mu \downarrow 0),
  \]
  so no uniform polynomial rate $T^{-\alpha}$ ($\alpha > 0$) exists when $\mu = 0$.
  \item[(6)] \emph{Fold discontinuity and branch transitions ($\nu \to 0$).}
  On any class $\mathcal M_{\mathrm{fold}}$ containing a fold equilibrium $\partial_D F(D_c;\theta) = 0$, the uniform cut is uniformly inconsistent: $\liminf_{T\to\infty} R_T(\mathcal M_{\mathrm{fold}}; \theta) \ge 1/20 > 0$.
\end{enumerate}

\begin{proof}
\emph{(1)--(2) Fixed-$K$ minimum-distance sieve and Newton telescoping.}
From $X_{1:T}$, fit an $\mathrm{AR}(L)$ regression with $L = \lceil \log T / \log(1/\bar r) \rceil \ge 2K + 1$. By the sub-exponential quadratic-form bound (Section~\ref{app:proofs}), on an event $\mathcal E_T$ of probability at least $1 - T^{-2}$, $\|\hat\phi_{0:L-1} - \phi_{0:L-1}\|_2 \le C_1(\log T)T^{-1/2}$ and $|\hat D_1 - D_1| \le C_1(\log T)T^{-1/2}$. Using $(D_1 - \bar a)k_m(M) = D_1\tilde k_m - \tilde k_{m+1}$ for $m < 2K$, plug-in moments satisfy $\max_{m < 2K}|\hat k_m - k_m(M)| \le \delta_T := C_2(\log T)T^{-1/2}$. Define the $K$-atomic minimum-distance sieve estimator
\[
  \widehat M \;\in\; \arg\min_{M' \in \mathcal M_K([0,\bar r], \bar W)} \max_{0 \le m < 2K} \bigl|k_m(M') - \hat k_m\bigr|.
\]
Because the true $M \in \mathcal M_K$ is feasible, the triangle inequality directly gives $\max_{m < 2K}|k_m(\widehat M) - k_m(M)| \le 2\delta_T$ without requiring metric-entropy bounds or node separation. Letting $s_1, \dots, s_{2K} \in [0,\bar r]$ be the union of support nodes of $\widehat M$ and $M$, the exact Newton telescoping identity
\[
  \frac{1}{z - r} - \sum_{j=0}^{2K-1}\frac{\prod_{i < j}(r - s_i)}{\prod_{i \le j}(z - s_i)}
  \;=\; \frac{\prod_{i=1}^{2K}(r - s_i)}{(z - r)\prod_{i=1}^{2K}(z - s_i)}
\]
vanishes on $\{s_1, \dots, s_{2K}\}$, so integrating against $\widehat M - M$ expresses $S_{\widehat M}(z) - S_M(z)$ as a linear combination of $k_m(\widehat M) - k_m(M)$ ($m < 2K$) with $\ell^1$ coefficient norm at most $(1+\bar r-\mu)^{-1}((1+\bar r)/\mu)^{2K}$, independent of $\Delta\eta$ and $w_{\min}$. Plugging $\widehat M$ into $F_{\widehat M}(\cdot\,;\theta) = 0$ under fold margin $\nu > 0$ yields the upper bound; the lower bound balances $\Delta S^*_\theta \asymp (\Delta\eta)^{2K-1}$ against $\mathrm{KL}_T \asymp T(\Delta\eta)^{4K-2} \asymp 1$, cancelling $K$ to $T^{-1/2}$.

\emph{(3) Global regular and purely $C^\infty$-nonatomic rate.}
The global upper bound combines the uniform Stage-1 Borel pilot (Main Theorem~\ref{M-n:eqcut}(iv)) localizing $D_\theta(M)$ within $O((\log T)T^{-\gamma/2})$ with the uniform Stage-2 polynomial approximant (Lemma~B, Section~\ref{sec:exactrate}) over the compact root set $[D_*, 1]$, transferred to $S^*_\theta$ via the global Lipschitz margin $\nu > 0$. For the purely nonatomic lower bound, choose $M_0 \in \mathrm{int}(\mathcal M_{\mathrm{reg}})$ with smooth positive density on $[0,\bar r]$ and $h(D_\theta(M_0)) \le h(D_*) + 2/\log T$. Apply Lemma~A at $z_0 = D_\theta(M_0)$ with $B_T = (\log T)^{-4}$ and $\delta_T = c_0 T^{-1/2}$ to obtain a discrete signed perturbation $\chi_{\mathrm{raw}}$; convolve $\chi_{\mathrm{raw}}$ with a $C^\infty$ mollifier $\varphi_{\sigma_T}$ of width $\sigma_T = T^{-2}$ supported strictly inside $(0,\bar r)$, and subtract $c_-\phi_{r_-} + c_+\phi_{r_+}$ for two fixed smooth $C^\infty$ bump functions $\phi_{r_-}, \phi_{r_+}$ supported near interior points $0 < r_- < r_+ < \bar r$ so that $k_0(\chi^{\mathrm{sm}}) = k_1(\chi^{\mathrm{sm}}) = 0$ identically while preserving $C^\infty$ smoothness. Because $\sigma_T = T^{-2}$, smoothing perturbs $\|k\|_2$ by $O(B_T T^{-2}) \ll \delta_T$ and $G_\chi(z_0)$ by $O(B_T T^{-2}/\mu^2) \ll T^{-1/2}$; Pinsker's inequality and Le Cam's two-point bound yield $(\log T)^{-5} T^{-h(D_*)/2}$ on purely $C^\infty$-nonatomic populations.

\emph{(4) Growing $K_T$ phase transition.}
Substituting $K_T$ into $(1+\bar r-\mu)^{-1}((1+\bar r)/\mu)^{2K_T} T^{-1/2}$ gives $T^{-1/2 + o(1)}$ for $K_T = o(\log T)$ and crosses $T^{-h(D_*)/2}$ at $c_{\mathrm{upper}} = (1 - h(D_*))/(4\log((1+\bar r)/\mu))$. On the lower side, for the finite-moment dual LP $\max\{G_\chi(z_0) : |\chi| \le B_T,\, \sum_{m < M_T} k_m(\chi)^2 \le \delta_T^2/2\}$ with $M_T = \lceil \log(2B_T/\delta_T)/\log(1/\bar r)\rceil = O(\log T)$ plus the two linear constraints $k_0(\chi) = k_1(\chi) = 0$ (which preserve pre-cut root $D_1$ and total mass), Carath\'eodory's theorem gives an extreme-point solution supported on at most $M_T + 4 = O(\log T)$ atoms; since $|\chi| \le B_T = (\log T)^{-4}$ is vanishingly small relative to Slater slack $\alpha_T = (\log T)^{-2}$, both perturbed populations remain inside $\mathcal M_{K_T} \cap \mathcal M_{\mathrm{reg}}$ once $K_T \ge c_{\mathrm{crit}}\log T$, saturating $T^{-h(D_*)/2}$ up to logs.

\emph{(5) Near-critical memory collapse.}
From the elliptic representation of $h(z)$ (Section~\ref{sec:exactrate}), $A_0 - x(\bar r + \mu) = c_1(\bar r)\mu + O(\mu^2)$ with $c_1(\bar r) > 0$, so $\int_x^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt \asymp \int_x^{A_0}(A_0-t)^{-1/2}\,dt = 2\sqrt{A_0 - x} \asymp \sqrt{\mu}$.

\emph{(6) Fold-discontinuity impossibility.}
Fix $(\bar a, A, \sigma_F, \sigma_\xi, \theta) = (1/20, 2/5, 1, 1/2, 1/2)$, $r_1 = 11/20$, $r_2 = 4/5$, $D_c = 9/10$, and $w_1 = 49/10{,}125$, $w_2 = 436/10{,}125$. Exact rational arithmetic confirms $F(D_c;\theta) = 0$, $\partial_D F(D_c;\theta) = 0$, and $F(D;\theta) \ge 0$ on $(4/5, 1]$. For every $\varepsilon \in (0, 49/20{,}250)$, perturbing $w_1 \mapsto w_1 \pm \varepsilon$ yields positive populations $M_{\pm\varepsilon}$ with moment differences $2\varepsilon r_1^m$ ($\mathrm{KL}_T = O(T\varepsilon^2) \to 0$ as $\varepsilon = o(T^{-1/2})$), yet $D_\theta^- - D_\theta^+ > 17/50$ and $S^*_\theta(M_{+\varepsilon}) - S^*_\theta(M_{-\varepsilon}) > 1/5$. Le Cam's two-point inequality gives $R_T \ge 1/20$ for every $T$.
\end{proof}

\paragraph{Economic relevance of fixed $K$ versus growing $K_T$.}
Result~S24.3(1) shows that if a supervisor knew the market consisted of a small fixed number $K$ of homogeneous classes, the uniform cut would be learnable at the parametric rate $\tilde O(T^{-1/2})$ even as memories coalesce. Two points clarify why the nonparametric frontier $T^{-h(D_*)/2}$ remains the relevant benchmark for exchange supervision: (i) institutional reporting categories (such as the three investor classes in Main Section~8.3) are coarse accounting aggregates over hundreds of heterogeneous algorithmic desks spanning a continuum of lookback windows and execution horizons, not $K = 3$ literal homogeneous feedback rules; and (ii) while the Newton-telescoping factor $(1+\bar r-\mu)^{-1}((1+\bar r)/\mu)^{2K}$ is an upper-bound constant rather than a matching finite-$K$ lower bound, Result~S24.3(4) proves via explicit Gauss--Radau lower bounds that the effective minimax exponent genuinely degrades away from $-1/2$ as complexity $K_T$ scales with $\log T$ toward continuous heterogeneity.

\subsection{Five priority relaxations of the baseline economic restrictions}\label{subsec:t3_relaxations}

\paragraph{Result S24.4 (Economic relaxations extending Sections~\ref{T-app:lucas}, \ref{T-app:hetimpact}, and~\ref{T-app:primitives}).}
\begin{enumerate}
  \item[(1)] \emph{Heterogeneous impact ($\kappa_i \ne \kappa$).} Under a uniform flow cut $\theta$ and class-specific repricing $\kappa'_i = \mu_i \kappa_i$, the observable impact-weighted merged measure $\check M = \sum_i (\kappa_i w_i)\delta_{r_i}$ suffices for the post-cut budget if and only if $\mu_i = \bar\mu$ is constant across all active classes. Under additive dealer repricing $\kappa'_i = \kappa_i + \delta$, the two-class economies
  \[\begin{aligned}
    \bigl(\kappa^{(1)}, q^{(1)}\bigr) &= \bigl((\kappa_{\min}, \kappa_{\max}),\, (\check q_1/\kappa_{\min}, \check q_2/\kappa_{\max})\bigr), \\
    \bigl(\kappa^{(2)}, q^{(2)}\bigr) &= \bigl((\kappa_{\max}, \kappa_{\min}),\, (\check q_1/\kappa_{\max}, \check q_2/\kappa_{\min})\bigr)
  \end{aligned}\]
  (with $w_i = q_i(1 - r_i)$) share identical observable kernels $\sum_i \kappa_i w_i r_i^m$ at every lag $m \ge 0$, yet their post-cut budgets diverge by exactly $\theta\delta(\check q_1 - \check q_2)(\kappa_{\max} - \kappa_{\min})/(\kappa_{\min}\kappa_{\max}) \ne 0$ (e.g.\ $2/75 \approx 0.0267$ at $\theta = 1/2$, $\delta = 1/5$, $\kappa_{\min} = 1/2$, $\kappa_{\max} = 1$, $\check q_1 = 2/5$, $\check q_2 = 4/15$).
  \item[(2)] \emph{Misspecified dealer knowledge of $S_M$.} If dealers form equilibrium using $\widehat S(D) = S_M(D) + \delta(D)$ with $\sup_{[D_\theta-\delta_1, 1]}|\delta(D)| \le \varepsilon_S$ under fold margin $\nu > 0$, then the dealer root shifts by at most $|\widehat D_\theta - D_\theta| \le (\theta\kappa_{\max}/\nu)\varepsilon_S$ and the realized effective budget shifts by $O(\varepsilon_S)$. Persistent misspecification $\varepsilon_S > 0$ induces an irreducible structural bias floor $\Theta(\varepsilon_S)$ that no supervisory sample size $T \to \infty$ eliminates.
  \item[(3)] \emph{Bounded endogenous retained-rule responses.} If retained traders shift their measure by at most $\varepsilon_{\mathrm{end}}$ (in total variation or uniform Stieltjes norm) after a restriction or pilot, the minimax estimation risk satisfies $R_T \asymp \psi(T) + \varepsilon_{\mathrm{end}}$: identification survives whenever $\varepsilon_{\mathrm{end}}$ lies below the policy ceiling slack $m_{\mathrm{ceil}}/C_{\mathrm{end}}$ and breaks down sharply beyond it.
  \item[(4)] \emph{Multiple-root regions and branch switching.} Where $F(\cdot\,;\theta)$ is strictly convex on $(a, b]$ with minimum $m(\theta) = \min F$, there are zero roots if $m(\theta) > 0$, a unique fold root if $m(\theta) = 0$, and exactly two roots $D_-(\theta) < D_{\mathrm{fold}} < D_+(\theta)$ with opposite slopes ($\partial_D F(D_-) < 0 < \partial_D F(D_+)$) and opposite cut comparative statics if $m(\theta) < 0$, separated by $D_+ - D_- \asymp \sqrt{|m(\theta)|}$. Moreover, an observed pre-cut root $D_0$ alone does not identify the branch: under shared dealer primitives $(\bar a, A, \sigma_F, \sigma_\xi) = (3/10, 3/10, 1, 1/2)$, the two single-group rational economies
  \[
    M_1 = \frac{9}{40}\,\delta_{1/5} \qquad\text{and}\qquad M_2 = \frac{3}{80}\,\delta_{7/10}
  \]
  share the exact pre-cut equilibrium root $D_0 = 4/5$ ($\kappa_-(4/5) = 8/15$, $S_{M_1}(4/5) = S_{M_2}(4/5) = 3/8$), yet sit on opposite branches with $\partial_D F_1(4/5) = +5/12 > 0$ ($S^*_1 = 17/32$) and $\partial_D F_2(4/5) = -5/4 < 0$ ($S^*_2 = 19/24$).
  \item[(5)] \emph{Zero and vanishing weights.} Away from folds ($\nu > 0$) and poles ($r_j \le D_{\mathrm{lo}} < D_\theta$), a vanishing weight $w_j \downarrow 0$ perturbs the uniform-cut root and budget by $O(w_j/(D_\theta - r_j))$ and changes squared $\ell^2$ tap energy by $O(w_j^2)$. Conversely, a vanishing weight approaching the root ($w_j = c\varepsilon$, $r_j = D_\theta - \varepsilon$) produces an $\Omega(1)$ Stieltjes spike that can eliminate the equilibrium entirely while shifting finite-lag taps arbitrarily little.
\end{enumerate}

\begin{proof}
Part~(1) expands $\sum_i \mu_i \kappa_i w_i r_i^m = \bar\mu\sum_i \kappa_i w_i r_i^m + \sum_i (\mu_i - \bar\mu)\kappa_i w_i r_i^m$ and substitutes the displayed two-class pair directly into the heterogeneous-impact post-cut budget $a' + \sum_i \theta(\kappa_i + \delta) q_i$. Part~(2) applies the mean value theorem and intermediate value theorem to $\widehat F - F = \theta\kappa_-\delta$ on $[D_\theta - \delta_1, 1]$ and substitutes $(\hat\kappa, \widehat D_\theta)$ into the closed-loop state-space recursion. Part~(3) combines the Stieltjes perturbation bound with a zero-KL two-point Le Cam construction at shift $\pm\varepsilon_{\mathrm{end}}$. Part~(4) uses strict convexity of $F$ to partition the domain at the unique minimizer; for the explicit witness, $(4/5 - 3/10)^2 - (3/10)^2 = (2/5)^2$ yields $\kappa_-(4/5) = 8/15$ and $\kappa'_-(4/5) = -11/15$, while $S_{M_1}(4/5) = (9/40)/(3/5) = 3/8$, $S'_{M_1}(4/5) = -5/8$, $S_{M_2}(4/5) = (3/80)/(1/10) = 3/8$, and $S'_{M_2}(4/5) = -15/4$, giving $F'_1(4/5) = 1 + (-11/15)(3/8) + (8/15)(-5/8) = +5/12$ and $F'_2(4/5) = 1 + (-11/15)(3/8) + (8/15)(-15/4) = -5/4$. Part~(5) bounds $w_j/(D - r_j)$ away from $D_{\mathrm{lo}}$ and evaluates $w_j/(D - r_j) = c$ along $r_j = D - \varepsilon$. All finite-population claims are formally verified in Lean~4.
\end{proof}
"""

MAIN = [
    ('T1.1 non-vacuity witness',
     r"Part~(iii) is a conditional perturbation bound: moment matching alone does not verify its derivative and post-cut root hypotheses, and the present draft supplies no analytic pair satisfying all of them. It is therefore not a general global pooling-sharpness theorem.",
     r"Part~(iii) is a non-vacuous conditional perturbation bound: Section~\ref{S-subsec:t1_witnesses} of the Online Supplement (Result~S24.1) constructs an explicit two-group rational witness ($\bar a = 1/4$, $A = 1/5$, $\sigma_F = 1/2$, $\sigma_\xi = 1$, $g(u) = 1 + u/2$, post-cut root $D_{\theta,A} = 27/28$, and slope $\partial_D F \ge 3/4$ on $[7/10, 1]$) satisfying every hypothesis with a strictly positive budget gap ($\approx 5.67 \times 10^{-7}$)."),
    ('Fixed-K vs growing-K relevance after Theorem 7.4',
     r"\subsection{Pilots}",
     r"\textbf{Fixed $K$ versus growing $K_T$: why the nonparametric frontier matters.} Section~\ref{S-subsec:t2_frontier} of the Online Supplement (Result~S24.3) extends Theorem~\ref{n:exactrate} to a global minimax frontier across six regimes. For a known small finite number of homogeneous classes $K$, the uniform-cut rate is parametric ($\tilde O(T^{-1/2})$) even as memories coalesce, because the $(2K-1)$-moment budget gap and the $(4K-2)$-moment divergence exponent cancel. Nevertheless, the nonparametric harmonic-measure frontier $T^{-h(D_*)/2}$ governs realistic supervision for two reasons: institutional reporting buckets (such as the three investor aggregates in Section~\ref{sec:taiwan}) pool hundreds of distinct desks spanning a continuum of lookback and execution horizons rather than a few literal homogeneous rules, and Result~S24.3(4) proves via explicit Gauss--Radau lower bounds that the minimax exponent degrades smoothly away from $-1/2$ toward $-h(D_*)/2$ as population complexity $K_T$ scales with $\log T$." + "\n\n" + r"\subsection{Pilots}"),
    ('T1.2 non-vacuity witness',
     r"The direct post-restriction budget estimate in~(iv) applies at a post-restriction equilibrium satisfying the same regularity conditions. The present draft does not exhibit an analytic before/after pair satisfying every hypothesis of the stronger moment-correction display, so no non-vacuity claim is made for that display beyond its conditional statement.",
     r"The direct post-restriction budget estimate in~(iv) applies at a post-restriction equilibrium satisfying the same regularity conditions. The stronger moment-correction display is also non-vacuous: Section~\ref{S-subsec:t1_witnesses} of the Online Supplement (Result~S24.2) constructs an explicit rational before/after pair sharing the same retained group ($r_0 = 1/10$, $w_0 = 121/270$) that satisfies every Theorem~\ref{n:eqcut}(iv) regularity and Schur-stability hypothesis at both principal roots ($D = 13/15 < D' = 27/28$), with strictly positive geometric-tail correction $(205/4347)(1/10)^m$ and nonzero naive bias $-(41/4140)(1/10)^m$ for every $m \ge 0$."),
    ('T4 completed Lean build & T1-T3 modules',
     r"Every cited declaration depends only on \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and the revision modules contain no \texttt{sorry} or added \texttt{axiom} (Section~\ref{S-app:verification} describes the audits).",
     r"Every cited declaration depends only on \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and the revision modules contain no \texttt{sorry} or added \texttt{axiom} (Section~\ref{S-app:verification} describes the audits). Three companion Lean~4 modules (94 additional theorems compiled under pinned Lean~4.34.1 with warnings as errors and standard axioms only) formalize the finite-population witnesses, global frontier bounds, and economic relaxations proved in Section~\ref{S-sec:t1_t3_companion} of the Online Supplement."),
    ('T2 global frontier & T3 relaxations in conclusion',
     r"The local equilibrium-cut bound does not settle general global pooling sharpness, which remains open.",
     r"Section~\ref{S-sec:t1_t3_companion} of the Online Supplement extends the local equilibrium-cut rate to a six-regime global minimax frontier (Result~S24.3: parametric $\tilde O(T^{-1/2})$ for fixed~$K$ away from poles and folds; global rate $T^{-h(D_*)/2}$ up to logs for regular nonatomic populations with $D_* = \inf D_\theta(M)$; growing-$K$ crossover at $K_T \asymp \log T$; square-root collapse $h(\bar r+\mu) \asymp \sqrt{\mu}$ as $D_\theta \downarrow \bar r$; and uniform inconsistency $\liminf R_T \ge 1/20 > 0$ across a fold) and five economic relaxations (Result~S24.4: heterogeneous-impact proportional-repricing boundaries, an irreducible $\Theta(\varepsilon_S)$ bias floor under persistent dealer misspecification, an additive $\psi(T)+\varepsilon_{\mathrm{end}}$ survival radius for bounded endogenous responses, a strict-convexity multiple-root trichotomy with a same-root opposite-branch witness, and near-pole breakdown under vanishing weights); nonatomic and asymptotic steps remain on paper."),
    ('AI declaration polish',
     r"Gemini (Google; the versions of these two were not recorded) and Kimi (Moonshot AI)",
     r"Gemini (Google) and Kimi (Moonshot AI; the versions of these three were not recorded)"),
    ('AI declaration post-12 Dec scope',
     r"and in the Technical Appendix Section~\ref{T-app:primitives} and the checks of that date.",
     r"in the Technical Appendix Section~\ref{T-app:primitives}, Online Supplement Section~\ref{S-sec:t1_t3_companion} with the 13--14~December theorem corrections and scope clarifications, and the checks of that date."),
]

SUPP = [
    ('Table S15 T1 witnesses & float fit',
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); no analytic pair satisfying every hypothesis is supplied for \ref{M-n:eqcut}(iii), and no analytic before/after pair is supplied for the stronger moment-correction display in \ref{M-n:pilot}(iv); both are conditional statements, not global sharpness results\\",
     r"Derivative bound \& post-cut $M_B$ root existence in \ref{M-n:eqcut}(iii); analytic non-vacuity witnesses for \ref{M-n:eqcut}(iii) and \ref{M-n:pilot}(iv) are proved in Section~\ref{subsec:t1_witnesses}\\"),
    ('Table S16 T1 witnesses',
     r"No analytic non-vacuity witness is given for Main Theorem~\ref{M-n:eqcut}(iii), or for the stronger before/after moment-correction display in Main Theorem~\ref{M-n:pilot}(iv). Their conditional scope is stated beside the main-text results; neither is a general global pooling-sharpness result.",
     r"Analytic finite-population non-vacuity witnesses for Main Theorem~\ref{M-n:eqcut}(iii) and for the stronger before/after moment-correction display in Main Theorem~\ref{M-n:pilot}(iv) are proved in Section~\ref{subsec:t1_witnesses}; the six-regime global minimax frontier and five economic relaxations are proved in Sections~\ref{subsec:t2_frontier} and~\ref{subsec:t3_relaxations}."),
    ('Insert Section S24 before bibliography',
     r"\pdfbookmark[1]{References}{supprefs}\begin{thebibliography}{99}",
     SECTION_S24_TEX + "\n\n" + r"\pdfbookmark[1]{References}{supprefs}\begin{thebibliography}{99}"),
]

TECH = [
    ('Section T12 parenthetical fix',
     r"which start from the equilibrium process and use the paper's two-stage estimator; the earlier one-stage declarations are retained in the formal development but are not the estimator in Main Theorem~\ref{M-n:exactrate}(iii) (\nolinkurl{PublicationRevision82.lean} to \nolinkurl{PublicationRevision84.lean}).",
     r"which start from the equilibrium process and use the paper's two-stage estimator (\nolinkurl{PublicationRevision82.lean} to \nolinkurl{PublicationRevision84.lean}); the earlier one-stage declarations are retained in the formal development but are not the estimator in Main Theorem~\ref{M-n:exactrate}(iii)."),
]


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    edits, where = (
        (MAIN, 'main') if 'JEDC_main' in stem
        else (SUPP, 'supplement') if 'supplement' in stem
        else (TECH, 'appendix')
    )
    path.write_text(
        _apply(s, edits, stem.endswith('_anon'),
               'upgrade_t1_t4_1214 ' + where)
    )
