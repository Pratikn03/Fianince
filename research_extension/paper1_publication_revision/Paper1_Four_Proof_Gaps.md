# Paper 1 proof supplement

These arguments apply to the model and observation assumptions of Paper 1. The bounds on the observable price record use independent Gaussian fundamental increments and the stationary Gaussian pricing-error process. The numerical tests use simulated records from that model.

## 1. Stationary Gaussian KL and the Whittle limit

Use symbols $a_i(\omega)=2\pi f_i(\omega)$ and integration with $d\omega/(2\pi)$. Let $T_n(a)$ be the Toeplitz covariance section, with the lag-$k$ covariance given by the $k$th Fourier coefficient. Assume $0<m\le a_i\le M$ and continuous symbols. The bilinear Fourier representation gives $\|T_n(b)\|\le\|b\|_\infty$. Indeed, the two finite Fourier polynomials of the input vectors have $L^2$ norms equal to their Euclidean norms. Cauchy–Schwarz gives the bound. The quadratic representation gives spectrum in $[m,M]$ for a covariance section.

For trigonometric polynomials $b_1,\ldots,b_d$, expand $n^{-1}\operatorname{tr}\prod_jT_n(b_j)$ in offsets $k_1,\ldots,k_d$. Only tuples with $\sum_j k_j=0$ contribute. Put $s_0=0$, $s_j=\sum_{\ell\le j}k_\ell$ and $r=\max_j s_j-\min_j s_j$. The initial integer index must satisfy $0\le u+s_j<n$ for all $j$, leaving exactly $(n-r)_+$ choices. For each tuple the normalized weight tends to one with error at most $r/n$. The finite sum therefore converges to the zero Fourier coefficient of $\prod_j b_j$. Uniform trigonometric approximation extends this to continuous symbols. The error in the product is bounded by telescoping and $\|T_n(b)\|\le\|b\|_\infty$, independently of $n$, and $|\operatorname{tr} D|/n\le\|D\|$.

Approximate $x^{-1}$ and $\log x$ uniformly by real polynomials on $[m,M]$. By spectral calculus the matrix approximation errors are uniform in $n$. Apply the product trace limit to the polynomial terms and take the approximation error to zero:
$$
 n^{-1}\operatorname{tr}(T_n(a_0)^{-1}T_n(a_1))\to\int a_1/a_0,\qquad
 n^{-1}\log\det T_n(a_i)\to\int\log a_i.
$$
The exact Gaussian likelihood calculation in section 3 now gives
$$
 \lim_{n\to\infty}n^{-1}\mathrm{KL}(P_1^{(n)}\Vert P_0^{(n)})
 =\frac1{4\pi}\int_{-\pi}^{\pi}
       [f_1/f_0-1-\log(f_1/f_0)]\,d\omega.
$$
The same limit holds almost surely for the observed normalized log-likelihood under $P_1$. Its random part after centering is a Gaussian quadratic form with eigenvalues uniformly bounded and sum of squares $O(n)$ by the spectral bounds. Apply section 2 at deviations of order $n$ to get a summable exponential bound, then apply Borel–Cantelli to the nested record prefixes.

## 2. Sampling from the observable price record

Write $x_t=\sum_{j\ge0}\phi_jx_{t-j-1}+e_t$, with independent Gaussian $e_t$ of variance $\sigma_e^2>0$, $\sum|\phi_j|\le1-m$, and a uniform geometric tap bound. Choose $R>1$ close enough to one that $\sum|\phi_j|R^{j+1}\le1-m/2$. The transfer $H(w)=(1-\sum\phi_j w^{j+1})^{-1}$ has coefficients $|H_j|\le(2/m)R^{-j}$ by Cauchy's coefficient bound. The series $\sum_jH_je_{t-j}$ converges in $L^2$, solves the recursion, and is stationary Gaussian. Its covariance is $c_h=\sigma_e^2\sum_{j\ge0}H_jH_{j+|h|}$, so $|c_h|\le C R^{-|h|}$. Its symbol is $\sigma_e^2|H(e^{i\omega})|^2$, between $\sigma_e^2/4$ and $\sigma_e^2/m^2$.

For $Y_t=p_t-p_{t-1}$, independence of the Gaussian fundamental increments gives $d_i=2c_i-c_{i-1}-c_{i+1}$ for $i\ge1$. The return symbol is $\sigma_F^2+|1-e^{i\omega}|^2\sigma_e^2|H(e^{i\omega})|^2$, so the covariance norm of a return record is bounded by a constant $M_Y$. For $1\le i<T$, let $A_i$ have entries $1/[2(T-i)]$ on offsets $\pm i$ and zero elsewhere. The actual estimator is $\hat d_i=Y^\mathsf T A_iY$, with expectation $d_i$. The squared Frobenius norm is $1/[2(T-i)]$ and the operator norm is at most $1/(T-i)$ by the row-sum bound. Whitening and rotation express $\hat d_i-d_i$ in law as $\sum_j\lambda_j(Z_j^2-1)$ with independent standard normals. Here $\|\lambda\|_2^2\le M_Y^2/[2(T-i)]$ and $\|\lambda\|_\infty\le M_Y/(T-i)$.

The Gaussian integral gives $\mathbb E e^{s\lambda(Z^2-1)}=e^{-s\lambda}(1-2s\lambda)^{-1/2}$. For $2|s|\|\lambda\|_\infty\le1/2$, the inequality $-u-\log(1-u)\le2u^2$ gives log-MGF at most $4s^2\|\lambda\|_2^2$. Exponential Markov on both signs with $s=\min\{\sqrt{x}/(2\|\lambda\|_2),1/(4\|\lambda\|_\infty)\}$ gives a two-sided error probability at most $2e^{-x}$ at threshold $4\|\lambda\|_2\sqrt{x}+4\|\lambda\|_\infty x$. A zero eigenvalue vector gives zero error. Taking $x=\log(2L'/\beta)$ for $i\le L'\le T/2$ and using a union bound yields the simultaneous covariance error $C(\sqrt{x/T}+x/T)$ with probability at least $1-\beta$.

Summation by parts gives $c_h=-\sum_{i=h+1}^{L'}(i-h)d_i+(L'-h+1)c_{L'}-(L'-h)c_{L'+1}$. Consequently the simultaneous inversion error obeys
$$
 E_c\le CL'^2(\sqrt{x/T}+x/T)+CL'R^{-L'}.
$$
The Yule–Walker Gram error has norm at most $LE_c$, the right-hand-side error at most $\sqrt L E_c$, and the tail vector has norm at most $C\sqrt L\sum_{j\ge L}|\phi_j|$. The Gram floor is $\sigma_e^2/4$, and the empirical inverse has norm at most $8/\sigma_e^2$ when $LE_c\le\sigma_e^2/8$. Subtracting the equations gives
$$
 \|\hat\phi-\phi_{0:L-1}\|_2
 \le C[(\sqrt L+L\|\phi\|_2)E_c+\sqrt L\sum_{j\ge L}|\phi_j|].
$$
Choosing the paper's logarithmic depths yields $O((\log T)^3\sqrt{\log(\log T/\beta)/T})$ at fixed $\beta$.

For observed pricing errors, set $X_t=(x_{t-1},\ldots,x_{t-L})$ and $r_t=\sum_{j\ge L}\phi_jx_{t-j-1}$. The fourth Gaussian moment identity follows by differentiating $\exp(u^\mathsf T\Sigma u/2)$ four times at zero. Subtracting the product of means leaves two pairings, each bounded in summed absolute value over the lag by $\sum_h c_h^2$ using Cauchy–Schwarz. This gives $\mathbb E\|\hat\Gamma-\Gamma\|_F^2\le2L^2\sum_h c_h^2/T$. Score terms $X_te_t$ are orthogonal across dates by conditioning on the past of the later innovation, giving $\mathbb E\|T^{-1}\sum X_te_t\|^2=Lc_0\sigma_e^2/T$. The $L^2$ triangle inequality yields $\mathbb E r_t^2\le c_0(\sum_{j\ge L}|\phi_j|)^2$. Cauchy–Schwarz and the triangle inequality give $\mathbb E\|T^{-1}\sum X_tr_t\|\le\sqrt L c_0\sum_{j\ge L}|\phi_j|$. These are the inputs to the finite-sample regression bounds of Revision 23.

## 3. Conformal approximation and Gaussian information for Theorem 7.4

**Lower modulus.** For $g(w)=1/(z-w)$, $p\in H^2$ and $u=1-(z-w)p$, write $A=\|p\|_{H^2}$, $\epsilon=\sup|g-p|$ on the slit and $s=1+2A/\sqrt{1-\rho^2}$. Since $u(z)=1$, the two-constants bound for $\log|u|$ in the slit disk of radius $\rho$ implies $\epsilon\ge s^{-h_\rho/(1-h_\rho)}$. With $\eta=\delta\sqrt{1-\rho^2}/2\le B$, the dual objective is bounded below by $\eta(s-1)+Bs^{-h_\rho/(1-h_\rho)}$. For $s\ge2$, weighted AM–GM bounds this below by a constant times $\eta^{h_\rho}B^{1-h_\rho}$. For $s<2$, the second term suffices. Reflection at the outer circle and the maximum principle give $0\le h_\rho-h\le C(1-\rho)$. Set $\rho=1-1/\log(B/\delta)$ for small $\delta/B$. Then $(\eta/B)^{h_\rho-h}$ is bounded below by a positive constant. Sion duality gives $cB^{1-h}(\delta/\sqrt{\log(B/\delta)})^h$. Atomic approximation respects the constraints by the geometric moment tail and rescaling by $\min(1,\delta/\|k\|_2)$ when the moment norm is nonzero.

**Upper modulus.** Uniformize the slit disk by a map $\Phi$ to $R<|\Phi|<1$ and write $t=|\Phi(z)|=R^{1-h(z)}$. The contour $\gamma_n$ where $|\Phi|=Re^{1/n}$ has length $O(1)$ and distance $\gtrsim n^{-2}$ from the slit. To see both, first center the slit by a disk automorphism, then use the Joukowski inverse to straighten its doubled boundary to a circle. Reflection on the resulting analytic circles gives bounded derivatives on a compact collar for the map and its inverse, so the straightened contour has radial gap at least $c/n$ and bounded length. For $J(v)=a(v+v^{-1})/2$ and $|u|=1$, the factorization
$$
 |J(v)-J(u)|=\frac a{2|v|}|v-u||v-\bar u|
 \ge\frac a{2|v|}(|v|-1)^2
$$
then bounds the distance to the slit including its endpoints.

Split $\Phi^n$ by Cauchy's formula outside $\gamma_n$, and denote the outer Cauchy integral by $U_n$. On the evaluation compact set $|U_n-\Phi^n|\le CR^n$, on the unit circle $|U_n|\le1+CR^n$, and deformation to $\gamma_n$ gives $\sup_{\rm slit}|U_n|\le Cn^2R^n$. Thus $|U_n(z)|\ge t^n/2$ uniformly for large $n$. The approximant $p_{n,z}(w)=[1-U_n(w)/U_n(z)]/(z-w)$ has a removable pole at $z$, $H^2$ norm at most $Ct^{-n}$, and uniform slit error at most $Cn^2(R/t)^n$. Choose $n=\lceil\log(B/\delta)/\log(1/R)\rceil$ to get $CB^{1-h}\delta^h\log^2(B/\delta)$. For bounded $B/\delta$ the zero approximant suffices after enlarging $C$. For real $z$, real parts of coefficients preserve the estimates.

**Gaussian information.** For positive definite $\Sigma_\pm$, whitening by $\Sigma_-^{-1/2}$ and an orthogonal rotation carry the two measures to products of centered scalar Gaussian measures with variances $\lambda_j$ and $1$. The likelihood ratio in these coordinates factors, and its log is a sum. Integration gives the actual KL as $\frac12\sum_j(\lambda_j-1-\log\lambda_j)$. Invertibility preserves KL, yielding the finite-record formula used in section 1. The eigenvalue remainder on a fixed positive compact interval gives an upper bound $C\|\Sigma_+-\Sigma_-\|_F^2$. Counting each diagonal then gives
$$
 \|\Sigma_+-\Sigma_-\|_F^2
 =\sum_{|h|<n}(n-|h|)|c_h^+-c_h^-|^2
 \le n\sum_h|c_h^+-c_h^-|^2.
$$
Parseval and the Lipschitz bound for $z\mapsto|1-z|^{-2}$ on the stable transfer range bound the last lag sum by $C\|\phi_+-\phi_-\|_2^2$. The matched pre-cut pair has this squared coefficient difference at most $C\delta^2$. Taking $n=T+1$ and $\delta=c_0T^{-1/2}$ gives bounded KL, at most one for sufficiently small $c_0$. Adding an independent fundamental of common law preserves KL. Mapping to the summed price record cannot increase it.

The lower modulus supplies a witness for the paper's common-mass construction. The zero-mass correction costs $O(\delta)$ in evaluation and is negligible for $h<1$. The implicit root path stays in an $O(B)$ interval and its derivative is a fixed-sign multiplier times $G_\nu$. The upper modulus and Cauchy's estimate on disks of radius $1/\log(B/\delta)$ give variation at most $CB\log^3(B/\delta)\delta^hB^{1-h}$, which is $o(G_\nu(z))$ when $B=(\log T)^{-4}$. The change in evaluation at one is $O(\delta\sqrt{\log(B/\delta)})$ by splitting the tap series, also negligible. For $Q'(D_\theta)\ne0$ this gives budget separation at least $cT^{-h/2}(\log T)^{-5}$. Testing between these budgets gives the paper's constant-probability error bound. For the upper estimate, the root is uniformly separated from the outer circle. The cut equation gives $1-D_\theta=\theta\kappa_-(D_\theta)S_M(D_\theta)$. On the admissible root interval the principal impact is bounded below, and $S_M(D_\theta)\ge W_{\min}$ for positive memory weights. Thus for fixed $\theta>0$, $D_\theta$ stays in a fixed compact subinterval of $(\bar r,1)$. In particular $\sup h(D_\theta)<1$. The same compactness makes the exponent gap $h(D_\theta)-\gamma(\bar r+\mu)$ strictly positive.

Use the approximant on a window of radius twice the pilot error bound, and tune the pilot and coefficient events at $\beta/2$ each. The truncated coefficients yield evaluation error at most $C\delta_T^{h(z)}\log^2(B/\delta_T)$ by Cauchy–Schwarz on the estimated taps and the geometric true tail. The width is $o(1/\log T)$, so smoothness of $h$ keeps the power of $T$ comparable throughout the window. Since $\sup h<1$ on this compact interval, $$(\log T)^{3h+2}\{\log(\log T/\beta)\}^{h/2}\le C(\log T)^5.$$
The mesh-$T^{-1}$ interpolation error is $O(T^{-2})$ by the bounded second derivative of the true evaluation. Let $E$ bound the resulting uniform cut residual error. The true residual has derivative at least $\nu$, so it has opposite signs with magnitude at least $2E$ at $D_\theta\pm 2E/\nu$. The exponent gap places both points inside the pilot window for large $T$. The interpolated residual therefore has a root there, and any of its roots lies at distance at most $E/\nu$ by the same derivative bound. The expression $1-\theta S_M(1)Q(D_\theta)$ is Lipschitz on the compact interval, with the evaluation at one estimated by truncated summation. This proves the stated upper bound.

## 4. Uniform monitoring payoff asymptotics

Take $[\alpha_{\min},\bar\alpha]\subset(0,1/2)$ and positive $c,k,L,d_0$. Let $s_N(d)=\sqrt{2cN}\,d^{n/2}$, $n>2$. For the known-direction normal shift use $P_\alpha(s)=\Phi(s-z_\alpha)$, and for the two-sided normal statistic use $P_\alpha(s)=\Phi(s-z_{\alpha/2})+\Phi(-s-z_{\alpha/2})$. Both have $P_\alpha(0)=\alpha$, increase strictly for $s>0$, and tend to one uniformly in $\alpha$. Assume the strict uniform margin $L(1-\bar\alpha)>kd_0^2$.

For any $\epsilon>0$, choose $\eta>0$ with $L\eta<L(1-\bar\alpha)-kd_0^2$. For large $N$, every $d\ge\epsilon$ has power at least $1-\eta$ and higher loss than zero spacing. Thus every minimizing $d_N$ tends uniformly to zero. Comparison with zero gives
$$
 0\le P_\alpha(s_N(d_N))-\alpha
 \le k(2d_0d_N-d_N^2)/L
 \le 2kd_0d_N/L .
$$
For any $s_*>0$, the gap $P_\alpha(s_*)-\alpha$ has strictly positive minimum on the compact level set. Monotonicity gives $s_N(d_N)\to0$ uniformly. The premium near zero is $O(d^{n/2})$ or $O(d^n)$ for fixed $N$, while distortion drops linearly. Thus $d_N>0$, and for large $N$ uniform convergence excludes $d_0$. The first-order condition applies at every minimizer.

For the one-sided test $P'_\alpha(s)=\phi(z_\alpha)(1+o(1))$ uniformly and $\phi(z_\alpha)$ is bounded below. Substitution gives
$$
 d_N=\left(\frac{4kd_0}{nL\sqrt2\phi(z_\alpha)}\right)^{2/(n-2)}
          (cN)^{-1/(n-2)}(1+o(1)).
$$
For the two-sided test $P'_\alpha(s)=c_2s(1+o(1))$ uniformly with $c_2=2z_{\alpha/2}\phi(z_{\alpha/2})$, giving
$d_N=[2kd_0/(nLc_2cN)]^{1/(n-1)}(1+o(1))$. These imply the claimed orders of $J_N=cNd_N^n$. At strictly low stakes for fixed $\alpha$, a zero cluster point costs asymptotically at least $L\alpha+kd_0^2>L$, and an interior positive cluster point costs more than $L$, which is attained asymptotically at $d_0$. Hence minimizers converge to $d_0$.

Positive monitoring has supervisor surplus at most $-c_{\min}+o(1)$ uniformly at trader best responses. Commitment therefore selects zero. In simultaneous play positive monitoring cannot be part of a pure equilibrium because zero monitoring is a profitable deviation against any such trader best response. At zero monitoring the trader chooses $d_0$, against which the deviation to $\alpha_{\min}$ pays for large $N$ if $V_{\mathrm{det}}(1-\alpha_{\min})>C(\alpha_{\min})$. This establishes absence of a pure equilibrium. The existence and support of mixed equilibria require separate hypotheses and proof.

## Lean verification boundary

Twenty declarations in Revision 24 passed with Lean 4.34.1, with warnings treated as errors. The axiom audit used only the standard axioms. Six numerical tests passed.

| Result | Checked in Lean | Classical arguments used in the written proof |
|---|---|---|
| Stationary Whittle limit | Exact finite-section path counts and the weighted finite-path trace limit | Toeplitz matrix expansion and the continuous-symbol and matrix-function approximation steps |
| Statistical price-record bounds | Weighted error propagation, Gaussian square exponential moment, and its signed log remainder | Construction of the stationary process, finite-record diagonalization, joint concentration and the full estimator correspondence |
| Theorem 7.4 | Nonzero approximant normalization, exact KL for arbitrary finite independent Gaussian coordinates, KL invariance and observation data processing | Annulus uniformization, reflection, Cauchy construction, and identifying whitened full covariance laws with the coordinate measures |
| Monitoring | Loss comparison, uniform spacing exclusion from the power envelope, and eventual negative payoff | Uniform Gaussian power limits, derivatives and first-order asymptotic expansions |

## Reference

R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, 2006, Chapter 4. https://ee.stanford.edu/~gray/CIT006-journal.pdf
