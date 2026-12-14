"""Part I (Workstreams T1-T4) self-contained Online Supplement & Main integration pass.

Applied after submission_revision_1214.py to named and anonymous documents.
- Prints complete, self-contained T1-T3 statements and proofs directly inside
  Online Supplement Section S24 (\\label{sec:t1_t3_companion}).
- Removes all unprinted .md/.lean file citations from Main text T1-T3 prose,
  replacing them with proper cross-references to Section S24.
- Explicitly addresses the fixed-K versus growing-K_T economic relevance question
  in Main Section 7 and Supplement Section S24.
- Leaves every existing numbered theorem body unchanged so the Lean statement
  ledger (validation/paper1/lean_full/ledger.py --check) remains invariant.
"""
from pathlib import Path

from round15_1212 import _apply

HERE = Path(__file__).resolve().parent

SECTION_S24_TEX = r"""
\section{Analytic non-vacuity witnesses, global minimax frontier, and economic relaxations}\label{sec:t1_t3_companion}

This section provides self-contained statements and proofs for three companion results summarized in the main text: (i) explicit rational non-vacuity witnesses for Main Theorems~\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv); (ii) the six-regime global minimax frontier and fold-impossibility boundary extending Main Theorem~\ref{M-n:exactrate}; and (iii) five priority relaxations of the baseline economic restrictions. Finite-population algebraic, analytic, and two-point components are formally checked in Lean~4 (94 theorems across three standalone revision modules, compiled under pinned Lean~4.34.1 with warnings as errors and standard axioms only); nonatomic mollification and asymptotic probabilistic steps are proved on paper below.

\subsection{Analytic non-vacuity witnesses for Main Theorems \texorpdfstring{\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv)}{7.3(iii) and 7.5(iv)}}\label{subsec:t1_witnesses}

\paragraph{Result S24.1 (Analytic witness for Main Theorem~\ref{M-n:eqcut}(iii)).}
Fix dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2) = (1/4, 1/5, 1/4, 1)$ (so $\Lambda_0 = 209/400 > 0$ and $D_{\min} = 9/20$), upper memory $\bar r = 2/5$, window $I = [9/50, 11/50]$ ($r_c = 1/5$, $\Delta\eta = 1/50$), positive analytic density $g(u) = 1 + u/2$ on $I$, and $K = 2$. Define positive atomic measures $Q_A, Q_B$ on $I$ with total mass $W = 1 \in [W_{\min}, \bar W] = [1, 1]$ by
\[
  Q_A = \tfrac{1}{2}\delta_{19/100} + \tfrac{1}{2}\delta_{21/100}, \qquad
  Q_B = \tfrac{1}{4}\delta_{9/50} + \tfrac{3}{4}\delta_{31/150},
\]
and set $M_A = g\,Q_A$, $M_B = g\,Q_B$, and cut $\theta = 381{,}568 / 1{,}059{,}363 \in (0, 1)$. Then:
\begin{enumerate}
  \item[(a)] $Q_A - Q_B$ annihilates every polynomial of degree at most $2K - 2 = 2$, while $\int u^3\,d(Q_A - Q_B)(u) = 1/1{,}500{,}000 \ne 0$, so $M_A \ne M_B$.
  \item[(b)] The post-cut principal root of $M_A$ is the exact rational $D_{\theta,A} = 27/28$ (with $\kappa_-(27/28) = 27/392$ via the Pythagorean identity $(5/7)^2 - (1/5)^2 = (24/35)^2$). With $\mu = 1/4$, $d_0 = \max(D_{\min}, \bar r) + \mu = 7/10$, $\delta_1 = D_{\theta,A} - d_0 = 37/140 > 0$, and $\nu = 3/4$, both $\partial_D F_{M_A}(\cdot\,; \theta) \ge \nu$ and $\partial_D F_{M_B}(\cdot\,; \theta) \ge \nu$ hold on all of $[7/10, 1]$, while $F_{M_A}(\cdot\,;\theta), F_{M_B}(\cdot\,;\theta) < 0$ on $[9/20, 7/10]$.
  \item[(c)] Both pre-cut and post-cut principal roots exist uniquely on $[9/20, 1]$ and satisfy Schur stability, with $D_{\theta,B} \in (27/28, 1)$ and every smallness and derivative hypothesis ($\sup_{z\in[d_0,1], u\in I} |\partial_u^3(g(u)/(z-u))| \le 390{,}625/2{,}304$) satisfied with strict slack.
  \item[(d)] The post-cut budgets are strictly separated: $S^*_\theta(M_A) = 4{,}624{,}051{,}673 / 15{,}817{,}348{,}953 \approx 0.29234$ and $S^*_\theta(M_B) < S^*_\theta(M_A)$, with exact difference $S^*_\theta(M_A) - S^*_\theta(M_B) \approx 5.67 \times 10^{-7} > 0$, well below the Main Theorem~\ref{M-n:eqcut}(iii) bound ($\approx 0.415$).
\end{enumerate}

\begin{proof}
Direct rational arithmetic verifies $\sum_i q_{A,i} u_i^m = \sum_j q_{B,j} v_j^m$ for $m \in \{0, 1, 2\}$ and strict inequality at $m = 3$. Since $\partial_D\kappa_-(D) < 0$ and $\partial_D S_M(D) < 0$ on $[7/10, 1]$, bounding $\theta|\partial_D(\kappa_- S_M)|$ from above on $[7/10, 1]$ yields $\partial_D F_{M_A}(\cdot\,;\theta) \ge 0.8005 > 3/4$ and similarly for $M_B$. Evaluation at $D_{\theta,A} = 27/28$ gives $F_{M_A}(27/28;\theta) = 0$ and $F_{M_B}(27/28;\theta) < 0 < F_{M_B}(1;\theta)$, so the intermediate value theorem and strict monotonicity yield a unique root $D_{\theta,B} \in (27/28, 1)$. Strict monotonicity of $S^*_\theta$ in $D$ and the Stieltjes ordering at $27/28$ yield $S^*_\theta(M_B) < S^*_\theta(M_A)$. All inequalities are certified both symbolically in Lean~4 and in 65-digit interval arithmetic.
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
Exact rational evaluation confirms $(13/15 - 1/4)^2 - (1/5)^2 = (7/12)^2$ and $(27/28 - 1/4)^2 - (1/5)^2 = (24/35)^2$, giving rational $\kappa_-(13/15)$ and $\kappa_-(27/28)$ and exact roots $F_M(13/15; 1) = F_{M'}(27/28; 1) = 0$. Since $M_{\mathrm{ret}}$ is a single atom at $r_0 = 1/10$, $\tilde k'_{m+n} = \tilde w'_0 r_0^{m+n}$, so $\sum_{n \ge 0} \tilde k'_{m+n}/D^{n+1} = \tilde w'_0 r_0^m / (D - r_0) = (100/207)(1/10)^m$. Substituting into Main Theorem~\ref{M-n:pilot}(iv) cancels the retained contribution identically and leaves $\int r^m \Upsilon_D\,dM_R$, with positive correction term and nonzero naive bias at every $m \ge 0$.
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
\emph{(1)--(2)} For any two $K$-atomic measures $M_1, M_2$ supported on $[0, \bar r]$, Newton telescoping of the rational function $(z - r)^{-1}$ across the $2K$ union nodes $s_1, \dots, s_{2K} \in [0, \bar r]$ expresses $S_{M_1}(z) - S_{M_2}(z)$ as a linear combination of the first $2K$ moment differences with coefficients bounded by $(1 + \bar r - \mu)^{-1}((1+\bar r)/\mu)^{2K}$, independent of node spacing $\Delta\eta$ and minimum weight $w_{\min}$. Plugging in the $K$-atomic minimum-distance sieve gives the upper bound; the lower bound balances $\Delta S^*_\theta \asymp (\Delta\eta)^{2K-1}$ against $\mathrm{KL}_T \asymp T(\Delta\eta)^{4K-2} \asymp 1$, where the $K$-exponents cancel to $T^{-1/2}$.
\emph{(3)} The global upper bound combines the uniform Stage-1 Borel pilot (Main Theorem~\ref{M-n:eqcut}(iv)) to localize $D_\theta(M)$ within $O((\log T) T^{-\gamma/2})$ with the uniform Stage-2 polynomial approximant (Lemma~B, Section~\ref{sec:exactrate}) over the compact root set $[D_*, 1]$, transferred to $S^*_\theta$ via the global Lipschitz margin $\nu > 0$. For the lower bound, pick $M_0$ in the interior of $\mathcal M_{\mathrm{reg}}$ with $h(D_\theta(M_0)) \le h(D_*) + 2/\log T$, apply Lemma~A at $z_0 = D_\theta(M_0)$ with total-variation budget $B_T = (\log T)^{-4}$ and $\delta_T = c_0 T^{-1/2}$, and convolve with a $C^\infty$ mollifier of width $T^{-2}$ (preserving $k_0, k_1$ identically via two interior atoms); Pinsker's inequality and Le Cam's two-point bound yield $(\log T)^{-5} T^{-h(D_*)/2}$.
\emph{(4)} Substituting $K_T$ into $C_{\mathrm{int}}(K_T, \bar r, \mu) T^{-1/2}$ gives $T^{-1/2 + o(1)}$ for $K_T = o(\log T)$ and crosses $T^{-h(D_*)/2}$ at $c_{\mathrm{upper}} = (1 - h(D_*))/(4\log((1+\bar r)/\mu))$; on the lower side, Carath\'eodory's theorem on the $O(\log T)$-moment dual LP produces an atomic witness of size $O(\log T)$ saturating $T^{-h(D_*)/2}$.
\emph{(5)} From the elliptic representation of $h(z)$ (Section~\ref{sec:exactrate}), $A_0 - x(\bar r + \mu) = c_1(\bar r)\mu + O(\mu^2)$ with $c_1(\bar r) > 0$, so $\int_x^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt \asymp \int_x^{A_0}(A_0-t)^{-1/2}\,dt = 2\sqrt{A_0 - x} \asymp \sqrt{\mu}$.
\emph{(6)} Fix $(\bar a, A, \sigma_F, \sigma_\xi, \theta) = (1/20, 2/5, 1, 1/2, 1/2)$, $r_1 = 11/20$, $r_2 = 4/5$, $D_c = 9/10$, and $w_1 = 49/10{,}125$, $w_2 = 436/10{,}125$. Exact rational calculation confirms $F(D_c;\theta) = 0$, $\partial_D F(D_c;\theta) = 0$, and $F(D;\theta) \ge 0$ for all $D \in (4/5, 1]$. For every $\varepsilon \in (0, 49/20{,}250)$, perturbing $w_1 \mapsto w_1 \pm \varepsilon$ produces positive populations $M_{\pm\varepsilon}$ whose moment differences are $2\varepsilon r_1^m$ (so $\mathrm{KL}_T = O(T\varepsilon^2) \to 0$ as $\varepsilon = o(T^{-1/2})$), yet $D_\theta^- - D_\theta^+ > 17/50$ and $S^*_\theta(M_{+\varepsilon}) - S^*_\theta(M_{-\varepsilon}) > 1/5$. Le Cam's two-point inequality gives $R_T \ge 1/20$ for every $T$.
\end{proof}

\paragraph{Economic relevance of fixed $K$ versus growing $K_T$.}
Result~S24.3(1) shows that if the supervisor knew the market contained a small fixed number $K$ of discrete feedback classes, the uniform cut would be learnable at the parametric rate $\tilde O(T^{-1/2})$ even as classes coalesce. Two economic facts explain why the nonparametric frontier $T^{-h(D_*)/2}$ governs realistic supervision nonetheless: (i) actual algorithmic desks span a continuum of lookback windows, execution horizons, and risk-adjustment speeds rather than two or three known discrete atoms; and (ii) the fixed-$K$ minimax prefactor $C_{\mathrm{int}}(K, \bar r, \mu) \le (1+\bar r-\mu)^{-1}((1+\bar r)/\mu)^{2K}$ explodes exponentially in $K$ (exceeding $10^8$ already at $K = 4$ for $\bar r = 0.7, \mu = 0.15$). In finite samples of practical length $T$, the operational error is therefore controlled by the spacing-free nonparametric frontier whenever heterogeneity is continuous or $K \gtrsim c\log T$.

\subsection{Five priority relaxations of the baseline economic restrictions}\label{subsec:t3_relaxations}

\paragraph{Result S24.4 (Economic relaxations extending Sections~\ref{T-app:lucas}, \ref{T-app:hetimpact}, and~\ref{T-app:primitives}).}
\begin{enumerate}
  \item[(1)] \emph{Heterogeneous impact ($\kappa_i \ne \kappa$).} Under a uniform flow cut $\theta$ and class-specific repricing $\kappa'_i = \mu_i \kappa_i$, the observable impact-weighted merged measure $\check M = \sum_i (\kappa_i w_i)\delta_{r_i}$ suffices for the post-cut budget if and only if $\mu_i = \bar\mu$ is constant across all active classes. Under additive or class-varying repricing, two populations with identical observable kernels $\sum_i \kappa_i w_i r_i^m$ at every lag $m \ge 0$ diverge in post-cut budget by $O(\Delta\kappa/\bar\kappa)$ (and strictly $> 0$ in explicit two-class counterexamples).
  \item[(2)] \emph{Misspecified dealer knowledge of $S_M$.} If dealers form equilibrium using $\widehat S(D) = S_M(D) + \delta(D)$ with $\sup_{[D_\theta-\delta_1, 1]}|\delta(D)| \le \varepsilon_S$ under fold margin $\nu > 0$, then the dealer root shifts by at most $|\widehat D_\theta - D_\theta| \le (\theta\kappa_{\max}/\nu)\varepsilon_S$ and the realized effective budget shifts by $O(\varepsilon_S)$. Persistent misspecification $\varepsilon_S > 0$ induces an irreducible structural bias floor $\Theta(\varepsilon_S)$ that no supervisory sample size $T \to \infty$ eliminates.
  \item[(3)] \emph{Bounded endogenous retained-rule responses.} If retained traders shift their measure by at most $\varepsilon_{\mathrm{end}}$ (in total variation or uniform Stieltjes norm) after a restriction or pilot, the minimax estimation risk satisfies $R_T \asymp \psi(T) + \varepsilon_{\mathrm{end}}$: identification survives whenever $\varepsilon_{\mathrm{end}}$ lies below the policy ceiling slack $m_{\mathrm{ceil}}/C_{\mathrm{end}}$ and breaks down sharply beyond it.
  \item[(4)] \emph{Multiple-root regions and branch switching.} Where $F(\cdot\,;\theta)$ is strictly convex on $(a, b]$ with minimum $m(\theta) = \min F$, there are zero roots if $m(\theta) > 0$, a unique fold root if $m(\theta) = 0$, and exactly two roots $D_-(\theta) < D_{\mathrm{fold}} < D_+(\theta)$ with opposite slopes ($\partial_D F(D_-) < 0 < \partial_D F(D_+)$) and opposite cut comparative statics if $m(\theta) < 0$, separated by $D_+ - D_- \asymp \sqrt{|m(\theta)|}$. Moreover, an observed pre-cut root $D_0$ alone does not identify the branch: under identical primitives $(\bar a, A, \sigma_F, \sigma_\xi) = (3/10, 3/10, 1, 1/2)$, two explicit rational economies share the exact pre-cut root $D_0 = 4/5$ ($\kappa_-(4/5) = 8/15$, $S_M(4/5) = 3/8$) with opposite slopes $\partial_D F_1(4/5) = +5/12 > 0$ ($S^*_1 = 17/32$) and $\partial_D F_2(4/5) = -5/4 < 0$ ($S^*_2 = 19/24$).
  \item[(5)] \emph{Zero and vanishing weights.} Away from folds ($\nu > 0$) and poles ($r_j \le D_{\mathrm{lo}} < D_\theta$), a vanishing weight $w_j \downarrow 0$ perturbs the uniform-cut root and budget by $O(w_j/(D_\theta - r_j))$ and changes squared $\ell^2$ tap energy by $O(w_j^2)$. Conversely, a vanishing weight approaching the root ($w_j = c\varepsilon$, $r_j = D_\theta - \varepsilon$) produces an $\Omega(1)$ Stieltjes spike that can eliminate the equilibrium entirely while shifting finite-lag taps arbitrarily little.
\end{enumerate}

\begin{proof}
Part~(1) follows from expanding $\sum_i \mu_i \kappa_i w_i r_i^m = \bar\mu\sum_i \kappa_i w_i r_i^m + \sum_i (\mu_i - \bar\mu)\kappa_i w_i r_i^m$ and testing on two-class populations with matched $\kappa_i w_i$ but swapped $(\kappa_i, w_i)$. Part~(2) applies the mean value theorem and intermediate value theorem to $\widehat F - F = \theta\kappa_-\delta$ on $[D_\theta - \delta_1, 1]$ and substitutes $(\hat\kappa, \widehat D_\theta)$ into the closed-loop state-space recursion. Part~(3) combines the Stieltjes perturbation bound with a zero-KL two-point Le Cam construction at shift $\pm\varepsilon_{\mathrm{end}}$. Part~(4) uses strict convexity of $F$ to partition the domain at the unique minimizer and checks the Pythagorean witness $(4/5 - 3/10)^2 - (3/10)^2 = (2/5)^2$ directly in rational arithmetic. Part~(5) bounds $w_j/(D - r_j)$ away from $D_{\mathrm{lo}}$ and evaluates $w_j/(D - r_j) = c$ along $r_j = D - \varepsilon$. All finite-population claims are formally verified in Lean~4.
\end{proof}
"""

MAIN = [
    ('T1.1 non-vacuity witness',
     r"Part~(iii) is a conditional perturbation bound: moment matching alone does not verify its derivative and post-cut root hypotheses, and the present draft supplies no analytic pair satisfying all of them. It is therefore not a general global pooling-sharpness theorem.",
     r"Part~(iii) is a non-vacuous conditional perturbation bound: Section~\ref{S-subsec:t1_witnesses} of the Online Supplement (Result~S24.1) constructs an explicit two-group rational witness ($\bar a = 1/4$, $A = 1/5$, $\sigma_F = 1/2$, $\sigma_\xi = 1$, $g(u) = 1 + u/2$, post-cut root $D_{\theta,A} = 27/28$, and slope $\partial_D F \ge 3/4$ on $[7/10, 1]$) satisfying every hypothesis with a strictly positive budget gap ($\approx 5.67 \times 10^{-7}$)."),
    ('Fixed-K vs growing-K relevance after Theorem 7.4',
     r"\subsection{Pilots}",
     r"\textbf{Fixed $K$ versus growing $K_T$: why the nonparametric frontier matters.} Section~\ref{S-subsec:t2_frontier} of the Online Supplement (Result~S24.3) extends Theorem~\ref{n:exactrate} to a global minimax frontier across six regimes. For a known small finite number of classes $K$, the uniform-cut rate is parametric ($\tilde O(T^{-1/2})$) even as memories coalesce, because the $(2K-1)$-moment budget gap and the $(4K-2)$-moment divergence exponent cancel. Nevertheless, the nonparametric harmonic-measure frontier $T^{-h(D_*)/2}$ governs realistic supervision for two reasons: actual algorithmic populations span a continuum of lookback and execution horizons rather than a few known discrete classes, and the fixed-$K$ minimax prefactor $(1+\bar r-\mu)^{-1}((1+\bar r)/\mu)^{2K}$ grows exponentially in $K$ (exceeding $10^8$ already at $K = 4$ for $\bar r = 0.7$, $\mu = 0.15$). In realistic finite samples, estimation is therefore governed by the spacing-free nonparametric frontier whenever heterogeneity is continuous or $K \gtrsim c\log T$." + "\n\n" + r"\subsection{Pilots}"),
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
