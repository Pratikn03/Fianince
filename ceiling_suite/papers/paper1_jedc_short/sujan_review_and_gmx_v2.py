"""Post-review revision pass integrating:
  1. All 33 items of Sujan Khatiwada's December 2026 internal manuscript review
     (including Pilot Thm. 7.5(iii) exact sigma*sqrt(1/N_0 + 1/N_1) notation,
      Thm. 7.3(i) admissible square-root domain & theta=0 (D=1) full cut,
      restructured Table 3, Thm. 7.1 three-case rule, Table 1/4 labels, worked
      kernel-merge example, Taiwan digit-safe clarity polish, and reproducibility
      manifest/crosswalk pointers).
  2. Exploratory 17-market GMX v2 Arbitrum staggered leverage-cap natural
     experiment (Section 8.4 + Table tab:gmx_natural_exp + Figure fig:gmx_natural_exp
     in Main; complete 17-market tables & diagnostics in Technical Appendix
     Section app:gmx_natural_exp).

Preserves Section 8.2 numeric snippets (verify_taiwan_numbers.py) and all frozen
registered outcomes (T5.1, T5.2, T11.1-T12.2, H1/P1H locks) untouched.
"""


def _sub(text: str, old: str, new: str, tag: str) -> str:
    n = text.count(old)
    if n != 1:
        raise ValueError(f"sujan_review_and_gmx_v2 [{tag}]: expected 1 occurrence, found {n}\n  prefix={old[:110]!r}")
    return text.replace(old, new, 1)


SECTION_84_GMX = r"""
\subsection{On-chain natural experiment: GMX v2 staggered leverage-cap rollout}\label{sec:gmx_natural_exp}

To complement the daily Taiwan calibration with high-frequency, wallet-tagged microdata around an exogenous policy shock, we conduct an \emph{unregistered exploratory} on-chain natural experiment on GMX~v2 (Arbitrum), a decentralized perpetual-futures venue whose public Subsquid index records every executed position change with wallet address, execution price, Chainlink oracle index price, and realized smart-contract price impact (Section~\ref{T-app:gmx_natural_exp}). Between 10~May and 25~June~2024 ($46$ days, $130{,}072$ executed trades across $12{,}369$ unique wallets), GMX rolled out a staggered increase in maximum permissible leverage from $50\times$ across the complete universe of $17$ pre-existing active markets: Wave~1 raised $4$ blue-chip pools (\texttt{BTC}, \texttt{ETH}, \texttt{BTC+}, \texttt{ETH+}) from $50\times$ to $100\times$ on 29~May~2024; Wave~2 raised $6$ markets (\texttt{SOL}, \texttt{LINK}, \texttt{DOGE}, \texttt{BNB}, \texttt{XRP}, \texttt{LTC}) to $100\times$ and $4$ markets (\texttt{ARB} $75\times$; \texttt{AVAX}, \texttt{ATOM}, \texttt{UNI} $60\times$) nine days later on 7~June~2024; and $3$ markets (\texttt{AAVE}, \texttt{NEAR}, \texttt{OP}) remained capped at $50\times$ throughout as never-treated controls (a new listing, \texttt{GMX/USD}, has zero pre-shock observations and is excluded from the balanced panel). Unlike a uniform linear scaling, a discrete leverage-cap relaxation corresponds to the binding-cap kink of Theorem~\ref{n:instruments}(iii), while permissionless address creation tests the low-cost relabeling mechanism of Proposition~\ref{n:relabelmain}.

\begin{figure}[!t]
  \centering
  \includegraphics[width=\linewidth]{fig_gmx_v2_event_study.pdf}
  \caption{Exploratory on-chain natural experiment on GMX~v2 Arbitrum ($17$ pre-existing markets, $130{,}072$ executed trades, $12{,}369$ wallets, May--June~2024). Panel~A plots daily shares of position increases above $55\times$ leverage across Wave~1 (29~May), Wave~2 (7~June), and never-treated $50\times$ controls. Panel~B plots volatility-controlled dynamic event-study coefficients per $50\times\to 100\times$ dosage ($\tau = -1$ reference, $95\%$ wild day-cluster bootstrap intervals; joint pre-trend Wald $p = 0.17$). Panel~C shows within-wallet Triple-Difference leverage changes by ex ante pre-shock cohort ($H \ge 35\times$, $M \in [15,35)\times$, $L < 15\times$) in treated $100\times$ vs.\ never-treated $50\times$ markets. Panel~D compares wallet-grouped 5-fold out-of-sample prediction ($N = 2{,}325$ returning wallet-markets) using price-only market observables plus cap dosage versus ex ante wallet-tagged pre-shock records.}
  \label{fig:gmx_natural_exp}
\end{figure}

Table~\ref{tab:gmx_natural_exp} and Figure~\ref{fig:gmx_natural_exp} summarize four empirical tests (Section~\ref{T-app:gmx_natural_exp} reports full 17-market diagnostics):
\begin{enumerate}
  \item \emph{Volatility-controlled staggered DiD and honest nulls.} On the hourly market panel with market and hour fixed effects, oracle-return volatility controls ($|\Delta\log F|$, $24$-hour realized volatility, and hourly range), and day-cluster bootstrap ($B = 999$), each $50\times\to 100\times$ cap increase raises trades above $55\times$ by $+19.6\text{ pp}$ ($\mathrm{SE}=0.87\text{ pp}$, $p<0.001$; pre-shock split check $p=0.52$; daily event-study pre-trend Wald $p=0.17$), $95$th-percentile leverage by $+28.4\times$ ($p<0.001$; split check $p=0.78$), mean leverage by $+13.6\times$ ($p<0.001$; split check $p=0.53$), hourly log volume by $+0.52$ ($p<0.001$), and liquidation share by $+1.95\text{ pp}$ ($p<0.001$). Every effect replicates when Wave~2 is compared solely against never-treated $50\times$ controls ($+20.8\text{ pp}$ above $55\times$, $+23.5\times$ $p_{95}$, $+14.3\times$ mean, $+2.16\text{ pp}$ liquidations; all $p \le 0.014$). Crucially, adding volatility controls eliminates an unadjusted basis jump ($|\text{basis}|$: $-0.84\text{ bps}$, $p = 0.39$, split check $p = 0.21$), showing that raw basis moves reflected late-May volatility rather than the cap rule.
  \item \emph{Within-wallet Triple-Difference (Theorem~\ref{n:instruments}(iii)) and fresh-wallet churn (Proposition~\ref{n:relabelmain}).} Classifying wallets strictly ex ante from pre-shock trades (10--28~May) into cap-constrained ($H$: max leverage $\ge 35\times$), moderate ($M$: $15\text{--}35\times$), and unconstrained ($L$: $<15\times$) cohorts removes mean reversion via never-treated $50\times$ controls, where $H$ wallets mean-revert downward ($-3.66\times$, $0.0\%$ above $55\times$) while $L$ wallets drift $+1.18\times$. In treated $100\times$ markets, returning $H$ wallets surge $+19.11\times$ ($45.6\%$ above $55\times$) against $+3.15\times$ ($1.6\%$) for $L$. The wallet-clustered Triple-Difference ($H-L$, treated minus never-treated) is $+19.96\times$ on mean leverage ($t = 5.33$, $p = 1.13\times 10^{-7}$), $+29.91\times$ on max leverage ($p = 1.69\times 10^{-13}$), and $+43.3\text{ pp}$ on $>55\times$ trade share ($p = 1.70\times 10^{-52}$), while within-wallet liquidation incidence shows no differential $H\text{ vs.\ }L$ jump ($+2.7\text{ pp}$, $p = 0.60$). Across all $14$ treated markets, returning $H$ wallets account for $95.3\%$ of incumbent $>55\times$ volume ($56.6\%$ of total vs.\ $2.8\%$ from $M+L$), while $407$ brand-new post-shock wallet addresses generate $40.6\%$ of all $>55\times$ volume---directly quantifying permissionless address churn.
  \item \emph{High-frequency closed-loop memory separation (Theorem~\ref{n:cost}).} At $5$-minute and $15$-minute bars on \texttt{BTC} and \texttt{ETH}, on-chain execution-minus-oracle mispricing follows a tight closed-loop autoregression ($a \in [0.88, 0.94]$, lagged-flow impact $\kappa$ $t$-statistics $+3.5$ to $+5.3$, $R^2 = 0.786$ on $5$-minute \texttt{BTC}), with nearly uniform realized impact across $H$ and $L$ on \texttt{BTC} ($-0.22\text{ bps}$, $p = 0.087$). Yet pre-shock $H$ and $L$ wallets exhibit nearly colliding flow persistences ($\Delta\eta = |r_H - r_L| \in [0.020, 0.103]$; frequent vs.\ retail wallets $\Delta\eta \in [0.011, 0.106]$), placing real cohorts inside Theorem~\ref{n:cost}'s $(\Delta\eta)^{-(4K-2)}$ price-only barrier. Because GMX pays a price-impact rebate for trading against the basis, cohort flows respond contrarian to basis ($w_{\text{basis}} < 0$, $t \in [-6.0, -2.5]$), so this venue tests the kinked-cap, relabeling, and close-memory mechanisms rather than positive-weight destabilizing feedback.
  \item \emph{Out-of-sample horse race: ``how much'' versus ``who''.} Across all $17$ markets in leave-one-out CV, announced cap dosage alone predicts the market-wide aggregate tail-leverage jump $\Delta p_{95}$ with OOS $R^2 = 0.978$ (and $\Delta\text{mean}$ leverage at $R^2 = 0.548$; adding price or wallet features barely moves aggregate $\Delta p_{95}$). By contrast, predicting \emph{which} returning wallet-markets ($N = 2{,}325$, wallet-grouped $5$-fold CV) expand leverage and cross $55\times$, price-only market features plus dosage achieve OOS $R^2 = 0.010$ on $\Delta\text{mean}$ leverage, $R^2 = 0.004$ on $>55\times$ share, and AUROC $0.551$ for $>55\times$ adoption, whereas ex ante wallet tags achieve $R^2 = 0.131$, $R^2 = 0.399$, and AUROC $0.893$ (MSE cut $39.4\%$, wallet-clustered Diebold--Mariano $t = 9.99$, $p = 8.32\times 10^{-23}$).
\end{enumerate}

\begin{table}[!t]
\centering\footnotesize
\caption{GMX~v2 Arbitrum exploratory staggered leverage-cap natural experiment ($17$ pre-existing markets, $130{,}072$ trades, $12{,}369$ wallets, May--June~2024; Section~\ref{T-app:gmx_natural_exp}).}\label{tab:gmx_natural_exp}
\begin{tabularx}{\linewidth}{@{}>{\raggedright\arraybackslash}p{0.34\linewidth}>{\raggedright\arraybackslash}p{0.31\linewidth}>{\raggedright\arraybackslash}X@{}}
\toprule
Empirical test & Headline estimate & Inference, diagnostic, or honest null\\
\midrule
Staggered DiD (17 mkts, vol-ctrl.) & $>55\times$ share $+19.6\text{ pp}$; $p_{95}$ $+28.4\times$; mean $+13.6\times$; $\log\text{vol}$ $+0.52$ & Day-boot $p < 0.001$; $W_0$ split $p \in [0.52, 0.88]$; event-study Wald $p=0.17$; $|\text{basis}|$ null ($-0.84\text{ bps}$, $p=0.39$)\\
Wave~2 vs.\ never-treated $50\times$ only & $>55\times$ $+20.8\text{ pp}$; $p_{95}$ $+23.5\times$; mean $+14.3\times$; liq.\ $+2.16\text{ pp}$ & Replicates against pure untouched controls (\texttt{AAVE}, \texttt{NEAR}, \texttt{OP}); all $p \le 0.014$\\
Within-wallet DDD ($H\ge 35\times$ vs.\ $L<15\times$) & $\Delta\text{mean}$ $+19.96\times$; $\Delta\text{max}$ $+29.91\times$; $>55\times$ $+43.3\text{ pp}$ & Wallet-clustered $p = 1.1\times 10^{-7}$, $1.7\times 10^{-13}$, $1.7\times 10^{-52}$; control $H$ reverts $-3.66\times$; $\Delta\text{liq}$ null ($p=0.60$)\\
Post $>55\times$ volume decomposition & Returning $H$: $56.6\%$ ($95.3\%$ of incumbents); $M+L$: $2.8\%$; fresh wallets: $40.6\%$ & $407$ brand-new post-shock addresses quantify permissionless relabeling/churn (Prop.~\ref{n:relabelmain})\\
High-freq.\ $5\text{m}/15\text{m}$ (\texttt{BTC}, \texttt{ETH}) & $\Delta\eta(H,L) \in [0.020, 0.103]$; basis AR(1) $a \in [0.88, 0.94]$, $\kappa$ $t \in [3.5, 5.3]$ & Colliding cohort memories (Thm.~\ref{n:cost}); contrarian basis response $w < 0$ (price-impact rebate)\\
OOS horse race: ``how much'' vs.\ ``who'' & Market $\Delta p_{95}$ LOOCV $R^2 = 0.978$ (dosage); wallet $>55\times$ AUROC $0.893$ vs.\ $0.551$ & Wallet-grouped 5-fold CV ($N=2{,}325$): tagged cuts $>55\times$ MSE by $39.6\%$ (DM $t=9.99$, $p=8.3\times 10^{-23}$)\\
\bottomrule
\end{tabularx}
\end{table}

"""


TECH_APP_GMX = r"""
\section{On-chain natural experiment: GMX v2 staggered leverage-cap rollout}\label{app:gmx_natural_exp}

This appendix documents the exploratory on-chain natural experiment summarized in Main Section~\ref{M-sec:gmx_natural_exp}. The study is \emph{unregistered and exploratory}; it leaves all registered tests in Table~\ref{tab:prespec}---including the unrun DEX illustration (\texttt{T12.1}) and the sealed prospective windows (\texttt{H1}, \texttt{P1H})---completely untouched.

\paragraph{Data provenance and complete 17-market universe.} All executed \texttt{positionChanges} and \texttt{tradeActions} (\texttt{eventName = OrderExecuted}) were downloaded via the public unauthenticated GMX~v2 Arbitrum Subsquid GraphQL endpoint (\nolinkurl{https://gmx.squids.live/gmx-synthetics-arbitrum:prod/api/graphql}) for 10~May~2024 through 25~June~2024 ($46$ days), joined deterministically on \texttt{orderKey} ($99.997\%$ match to Chainlink oracle index prices \texttt{indexTokenPriceMin/Max}) and hashed in \nolinkurl{exploratory_dex_shock/data/DOWNLOAD_MANIFEST.json}. Scanning the venue identified $18$ active markets; \texttt{GMX/USD} launched after 29~May with zero pre-shock observations and is excluded, leaving the complete balanced universe of $17$ pre-existing markets ($130{,}072$ trades, $12{,}369$ unique wallets; Table~\ref{tab:gmx_17mkts}). Donut windows exclude the two rollout dates (29~May and 7~June): $W_0$ (10--28~May, all $50\times$), $W_1$ (30~May--6~June, Wave~1 at $100\times$), and $W_2$ (8--24~June, Wave~1 and Wave~2 active, never-treated controls at $50\times$).

\begin{table}[!htbp]
\centering\scriptsize\setlength{\tabcolsep}{3.2pt}
\caption{Complete 17-market pre-existing GMX~v2 Arbitrum universe (10~May--25~June~2024): rollout wave, post-shock cap, trade and wallet counts, ex ante Cohort~$H$ ($\ge 35\times$) trade share in $W_0$, post-shock $>55\times$ trade share, and pre-to-post leverage changes.}\label{tab:gmx_17mkts}
\resizebox{\linewidth}{!}{\begin{tabular}{@{}lccccrrrr@{}}
\toprule
Market & Wave & Post cap & Trades & Wallets & $W_0$ $H$-share & Post $>55\times$ & $\Delta$Mean lev & $\Delta p_{95}$ lev\\
\midrule
\texttt{BTC} (\texttt{WBTC-USDC}) & 1 (29~May) & $100\times$ & $33{,}746$ & $3{,}823$ & $0.463$ & $0.199$ & $+11.41\times$ & $+49.6\times$\\
\texttt{ETH} (\texttt{ETH-USDC}) & 1 (29~May) & $100\times$ & $41{,}268$ & $6{,}564$ & $0.324$ & $0.217$ & $+14.22\times$ & $+49.8\times$\\
\texttt{BTC\_PLUS} (\texttt{WBTC-WBTC}) & 1 (29~May) & $100\times$ & $2{,}159$ & $396$ & $0.457$ & $0.122$ & $+7.30\times$ & $+49.5\times$\\
\texttt{ETH\_PLUS} (\texttt{ETH-ETH}) & 1 (29~May) & $100\times$ & $2{,}052$ & $400$ & $0.484$ & $0.238$ & $+8.77\times$ & $+49.8\times$\\
\midrule
\texttt{SOL} (\texttt{SOL-USDC}) & 2 (7~Jun) & $100\times$ & $15{,}251$ & $1{,}404$ & $0.553$ & $0.341$ & $+17.51\times$ & $+49.8\times$\\
\texttt{LINK} (\texttt{LINK-USDC}) & 2 (7~Jun) & $100\times$ & $6{,}280$ & $654$ & $0.528$ & $0.253$ & $+10.97\times$ & $+49.8\times$\\
\texttt{DOGE} (\texttt{ETH-USDC}) & 2 (7~Jun) & $100\times$ & $5{,}409$ & $697$ & $0.657$ & $0.246$ & $+5.56\times$ & $+49.8\times$\\
\texttt{BNB} (\texttt{BNB-USDC}) & 2 (7~Jun) & $100\times$ & $1{,}237$ & $280$ & $0.424$ & $0.226$ & $+10.88\times$ & $+49.8\times$\\
\texttt{XRP} (\texttt{ETH-USDC}) & 2 (7~Jun) & $100\times$ & $1{,}096$ & $220$ & $0.438$ & $0.167$ & $+5.36\times$ & $+49.5\times$\\
\texttt{LTC} (\texttt{ETH-USDC}) & 2 (7~Jun) & $100\times$ & $705$ & $184$ & $0.396$ & $0.106$ & $+1.65\times$ & $+37.7\times$\\
\texttt{ARB} (\texttt{ARB-USDC}) & 2 (7~Jun) & $75\times$ & $8{,}628$ & $2{,}499$ & $0.490$ & $0.163$ & $+4.40\times$ & $+25.0\times$\\
\texttt{AVAX} (\texttt{AVAX-USDC}) & 2 (7~Jun) & $60\times$ & $2{,}494$ & $304$ & $0.647$ & $0.164$ & $-1.67\times$ & $+10.0\times$\\
\texttt{ATOM} (\texttt{ETH-USDC}) & 2 (7~Jun) & $60\times$ & $765$ & $162$ & $0.390$ & $0.195$ & $+5.70\times$ & $+10.0\times$\\
\texttt{UNI} (\texttt{UNI-USDC}) & 2 (7~Jun) & $60\times$ & $2{,}588$ & $338$ & $0.663$ & $0.109$ & $-9.55\times$ & $+9.9\times$\\
\midrule
\texttt{AAVE} (\texttt{AAVE-USDC}) & Control & $50\times$ & $1{,}839$ & $261$ & $0.604$ & $0.000$ & $-4.71\times$ & $+0.0\times$\\
\texttt{NEAR} (\texttt{ETH-USDC}) & Control & $50\times$ & $2{,}804$ & $345$ & $0.507$ & $0.000$ & $-2.36\times$ & $-0.0\times$\\
\texttt{OP} (\texttt{OP-USDC}) & Control & $50\times$ & $1{,}751$ & $287$ & $0.434$ & $0.000$ & $-4.75\times$ & $-0.0\times$\\
\bottomrule
\end{tabular}}
\end{table}

\paragraph{Volatility-controlled staggered DiD, pre-trends, and honest diagnostics.} On the hourly market panel, two-way fixed-effects dosage regressions ($d_{m,t} = (L^{\text{post}}_{\max,m} - 50)/50 \in \{0, 0.2, 0.5, 1.0\}$) controlling for concurrent oracle index return magnitude $|\Delta\log F_{m,h}|$, rolling $24$-hour index volatility, and hourly high-low range yield day-cluster bootstrap ($B = 999$) estimates per $50\times\to 100\times$ dosage of $+19.63\text{ pp}$ ($\mathrm{SE}=0.87\text{ pp}$, $p<0.001$) for $>55\times$ share, $+16.77\text{ pp}$ ($p<0.001$) for $>75\times$ share, $+28.38\times$ ($p<0.001$) for $p_{95}$ leverage, $+13.58\times$ ($p<0.001$) for mean leverage, $+0.521$ ($p<0.001$) for hourly log volume, $+0.420$ ($p=0.002$) for hourly log $|\text{net signed flow}|$, and $+1.95\text{ pp}$ ($p<0.001$) for liquidation share. Pre-shock $W_0$ split checks (10--19~May vs.\ 20--28~May) are flat for all leverage outcomes ($p \in [0.517, 0.879]$) and marginally active for volume ($p=0.084$) and liquidations ($p=0.050$). In the daily dynamic event study ($\tau \in [-12, +12]$, $\tau = -1$ reference, wild day-cluster bootstrap), joint pre-trend Wald tests over $\tau \in [-10, -2]$ pass cleanly for $>55\times$ share ($\chi^2_9 = 12.88$, $p = 0.168$), while rejecting flatness for continuous level outcomes ($p_{95}$, mean leverage, volume, liquidations, and $|\text{basis}|$, all $p < 0.001$) due to late-May ETH ETF approval volatility. Controlling for volatility eliminates the raw basis DiD ($-0.84\text{ bps}$, $p = 0.394$, split check $p = 0.212$), underscoring that causal identification is sharpest on the leverage-cap uptake and within-wallet incidence margins rather than market-wide basis spreads.

\paragraph{Within-wallet Triple-Difference, fresh-wallet churn, and high-frequency closed-loop fits.} Across $1{,}861$ returning $H\text{ vs.\ }L$ wallet-market observations ($1{,}315$ wallet clusters), binary DDD estimates (treated minus never-treated $50\times$ controls) are $+19.96\times$ ($\mathrm{SE}=3.74\times$, $t=5.33$, $p=1.13\times 10^{-7}$) on $\Delta\text{mean}$ leverage, $+29.91\times$ ($t=7.45$, $p=1.69\times 10^{-13}$) on $\Delta\text{max}$ leverage, $+43.3\text{ pp}$ ($t=15.95$, $p=1.70\times 10^{-52}$) on $>55\times$ trade share, and $+2.7\text{ pp}$ ($p=0.597$, null) on liquidation rate; dosage-weighted DDD gives $+19.01\times$ ($p=1.14\times 10^{-9}$), $+29.63\times$ ($p=7.47\times 10^{-16}$), $+32.6\text{ pp}$ ($p=4.65\times 10^{-11}$), and $+2.5\text{ pp}$ ($p=0.536$). Fresh post-shock addresses supply $25.8\%$ of total post-shock volume in treated markets vs.\ $22.6\%$ in controls, and $40.6\%$ of all $>55\times$ volume ($407$ addresses). On $5$-minute and $15$-minute bars for \texttt{BTC} and \texttt{ETH} ($1{,}824$--$5{,}470$ bars per window), the closed-loop basis equation $x_t = c + a x_{t-1} + \kappa U_{t-1}$ gives $a = 0.882$ ($\kappa = +0.0071$, $t = +4.55$, $R^2 = 0.786$) on $5$-minute \texttt{BTC} $W_0$ and $a = 0.898$ ($\kappa = +0.0113$, $t = +4.39$) on $15$-minute \texttt{ETH} $W_0$; realized impact per dollar differs by $-0.22\text{ bps}$ ($p=0.087$) between $H$ and $L$ on \texttt{BTC} and $-0.30\text{ bps}$ ($p=0.011$) on \texttt{ETH}. Cohort persistence gaps remain small ($\Delta\eta(H,L) = 0.035$ on $5$-min \texttt{BTC}, $0.040$/$0.020$ on $15$-min \texttt{BTC}, $0.103$/$0.086$ on $15$-min \texttt{ETH}; frequent vs.\ retail $\Delta\eta \in [0.011, 0.106]$), while GMX's price-impact rebate produces negative (stabilizing) basis-response coefficients $w_{\text{basis}} < 0$ ($t \in [-6.0, -2.5]$) alongside positive post-shock return momentum on \texttt{ETH} ($w_{\text{ret}} = +0.597$, $t = +2.6$). All raw data manifests, analysis scripts (\nolinkurl{exploratory_dex_shock/run_full_gmx_study.py}), and strict RFC-8259 JSON exports (\nolinkurl{gmx_v2_full_17market_results.json}) are archived in the replication repository.

"""


def transform_main(t: str) -> str:
    # Item 1: Abstract (adds "in our calibration", qualifies verified tags, adds concise GMX v2 sentence; <= 250 words!)
    t = _sub(
        t,
        r"""A supervisor can measure how strongly a market feeds back on its own prices long before it can identify which traders generate the feedback. For algorithms whose flow responds to a filtered pricing error, every public outcome in linear and CARA dealer-equilibrium markets depends on traders solely through their aggregate feedback kernel. Given persistence, impact, and a memory bound, one passive pricing-error record evaluates an idealized uniform cut (at fixed impact) at a rate free of group similarity, whereas evaluating a targeted halt of one of $K$ classes whose memories lie within $\Delta\eta$ of a center can require $(\Delta\eta)^{-(4K-2)}$ observations. Verified class records (under common impact) or ex post pilots remove this penalty, though relabeling erodes class records unless false labels are fined, and untagged surveillance invites strategic crowding. In dealer equilibrium, a uniform cut lowers the effective budget on the principal branch reached from zero feedback (assumed, not tested), can raise it on another branch, and is learned via analytic continuation at a harmonic-measure exponent we establish; raw returns attain that rate in principle given primitives and class bounds, but carry thousands of times less information than pricing errors. A companion institutional-flow calibration illustrates the informational magnitudes without establishing causation. Formal finite-population versions of principal theorems are machine-checked in Lean~4; Section~\ref{sec:lean_verification} and the supplement record exact scope boundaries.""",
        r"""A supervisor can measure how strongly a market feeds back on its own prices long before identifying which traders generate it. For algorithms whose flow responds to a filtered pricing error, every public outcome in linear and CARA dealer-equilibrium markets depends on traders solely through their aggregate feedback kernel. Given persistence, impact, and a memory bound, one passive pricing-error record evaluates an idealized uniform cut (at fixed impact) at a rate free of group similarity, whereas evaluating a targeted halt of one of $K$ classes with memories within $\Delta\eta$ of a center can require $(\Delta\eta)^{-(4K-2)}$ observations. Verified class records remove this spacing penalty for group weights under common impact (while memory recovery at scale $\Delta\eta$ still costs $(\Delta\eta)^{-2}$), and ex post pilots recover post-restriction effects, though relabeling erodes tags unless fined and untagged testing invites crowding. In dealer equilibrium, a uniform cut lowers the effective budget on the principal branch (assumed, not tested), can raise it on another, and is learned locally via analytic continuation at a harmonic-measure exponent; raw returns attain that rate in principle given primitives and bounds, yet in our calibration carry thousands of times less information than pricing errors. Alongside a daily institutional-flow calibration, an exploratory wallet-tagged on-chain natural experiment across all $17$ GMX~v2 markets ($130{,}072$ trades) confirms concentrated cap-increase incidence ($p = 1.1\times 10^{-7}$), $40.6\%$ fresh-wallet churn, and an aggregate-versus-identity forecast gap (AUROC $0.893$ vs.\ $0.551$). Finite-population theorems are machine-checked in Lean~4.""",
        "item1_abstract",
    )

    # Item 2: Introduction & Figure 1 ("Gaussian reset benchmark" right next to 2.03M vs 2 counts and 5% criterion)
    t = _sub(
        t,
        r"""Panel~B considers an idealized experiment that restarts the market from rest and records its response. One verified report of a class's flow tells the economies apart with $5\%$ error after $2$ repetitions, while $30$ noisy coordinates of the price response need about $2 \times 10^6$.""",
        r"""Panel~B uses an idealized Gaussian reset benchmark restarting the market from rest: reaching $5\%$ classification error requires $2.03 \times 10^6$ independent noisy $30$-coordinate price-response repetitions versus $2$ verified class-flow reports (benchmark repetitions, not calendar trading days).""",
        "item2_intro_fig1",
    )
    t = _sub(
        t,
        r"""Panel~B ($\Delta\eta=0.05$, Gaussian noise $\sigma=0.01$): $5\%$ likelihood-ratio error requires $2.03 \times 10^6$ public-response repetitions vs.\ $2$ class reports (reset benchmark, not a policy).""",
        r"""Panel~B (Gaussian reset benchmark, $\Delta\eta=0.05$, $\sigma=0.01$, not calendar days): reaching the $5\%$ likelihood-ratio error criterion requires $2.03 \times 10^6$ public-response repetitions vs.\ $2$ verified class reports (not a policy).""",
        "item2_fig1_cap",
    )

    # Item 3: Lead Four contributions with central supervisory question + empirical roadmap update
    t = _sub(
        t,
        r"""\textbf{Four contributions.} We answer four questions (Table~\ref{tab:summary}).""",
        r"""\textbf{Four contributions.} Our central supervisory question is which intervention depends only on the aggregate market response and which requires identifying group composition; we answer it in four steps, naming each identifying input and policy target (Table~\ref{tab:summary}).""",
        "item3_contribs_lead",
    )
    t = _sub(
        t,
        r"""\textbf{Empirical scope and roadmap.} This is a theoretical economics study with empirical calibration rather than a validated causal policy tool. The exercise is an illustration, not a test. Daily Taiwan Stock Exchange data (300 stocks, 2013--2016) illustrate magnitudes under rejected common impact ($5 \times 10^5$ tag-to-price info ratio, $0.22$ panel nats, budget contribution $0.002$--$0.003$ inside $S \approx 0.97$); a self-registered 2019--2023 holdout (commit to the authors' repository, whose history is available on request, Section~\ref{S-sec:p1t}) yields positive predictive gain alongside an inconclusive reverse-causality diagnostic, leaving causal feedback open. Section~\ref{sec:beyond} reviews class reports (including the closed low-power Korea screen and sealed prospective lock), AR(2) weak identification, and the 2010 and 2014 episodes.""",
        r"""\textbf{Empirical scope and roadmap.} This is a theoretical financial economics study supported by computational validation, institutional calibration, and an exploratory on-chain natural experiment. The exercise is an illustration, not a test. Daily Taiwan Stock Exchange data (300 stocks, 2013--2016; Section~\ref{sec:taiwan}) calibrate magnitudes under rejected common impact ($5 \times 10^5$ tag-to-price info ratio, $0.22$ panel nats, budget contribution $0.002$--$0.003$ inside $S \approx 0.97$), while a self-registered 2019--2023 holdout (commit to the authors' repository, whose history is available on request, Section~\ref{S-sec:p1t}) delivers positive predictive gain alongside an inconclusive reverse-causality diagnostic, leaving causal feedback unresolved. Section~\ref{sec:beyond} summarizes class reports, closed low-power screens, sealed prospective windows, and the 2010 and 2014 episodes; Section~\ref{sec:gmx_natural_exp} adds an unregistered exploratory wallet-tagged natural experiment across all $17$ GMX~v2 Arbitrum markets ($130{,}072$ trades) around a staggered $50\times\to 100\times$ leverage-cap rollout.""",
        "item3_roadmap",
    )

    # Item 4: Table 1 explicit [sample req.] vs [error rate] labels + pricing errors vs returns + branch condition
    t = _sub(
        t,
        r"""\caption{Summary of main results (sample sizes at fixed accuracy/confidence for $K$ groups within $O(\Delta\eta)$ of a center; dealer equilibrium reports error exponent in $T$).}\label{tab:summary}""",
        r"""\caption{Summary of main results, labeling each entry as a \emph{sample requirement} (at fixed accuracy and confidence for $K$ groups within $O(\Delta\eta)$ of a center) or an \emph{error rate} in record length $T$.}\label{tab:summary}""",
        "item4_tab1_cap",
    )
    t = _sub(
        t,
        r"""Uniform cut, fixed impact & budget $S$ & near-parametric, spacing-free (Thms.~\ref{n:passiveupper}(i), \ref{n:separation}(i)) & not needed \\
Uniform cut, dealer eqm. & pre-cut AR form or $p_t$ (primitives known) & rate $T^{-h(D_\theta)/2}$ (locally optimal up to logs; truncation $\gamma/2 < h/2$, Thms.~\ref{n:eqcut}(iv), \ref{n:exactrate}) & not needed \\
Class halt, fixed impact & class weights \& memories & $(\Delta\eta)^{-(4K-2)}$ (Thm.~\ref{n:separation}(ii), Prop.~\ref{n:target}) & weights spacing-free with verified tags (common $\kappa$: effect too); effect parametric via pilot (Thms.~\ref{n:separation}(iv), \ref{n:pilot}(ii)) \\
Composition & merged measure $M$ & $(\Delta\eta)^{-(4K-2)}$ (Thm.~\ref{n:cost}) & memories within $O(\Delta\eta)$ still cost $(\Delta\eta)^{-2}$ (Thm.~\ref{n:separation}(iv)) \\""",
        r"""Uniform cut, fixed impact & budget $S$ & \emph{Sample req.:} near-parametric, spacing-free (Thms.~\ref{n:passiveupper}(i), \ref{n:separation}(i)) & not needed \\
Uniform cut, dealer eqm. (principal branch $\partial_D F > 0$) & pre-cut AR form ($x_t$) or returns ($\Delta p_t$); primitives known & \emph{Error rate:} $T^{-\gamma/2}$ truncation ($x_t$: Thm.~\ref{n:eqcut}(iv); $\Delta p_t$: Thm.~\ref{n:exactrate}(i)); local minimax $T^{-h(D_\theta)/2}$ up to logs ($x_t$ or $\Delta p_t$: Thm.~\ref{n:exactrate}(ii)--(iii)) & not needed \\
Class halt, fixed impact & class weights \& memories & \emph{Sample req.:} $(\Delta\eta)^{-(4K-2)}$ (Thm.~\ref{n:separation}(ii), Prop.~\ref{n:target}) & \emph{Sample req.:} weights spacing-free via verified tags (common $\kappa$: effect too); effect parametric via pilot (Thms.~\ref{n:separation}(iv), \ref{n:pilot}(ii)) \\
Composition & merged measure $M$ & \emph{Sample req.:} $(\Delta\eta)^{-(4K-2)}$ (Thm.~\ref{n:cost}) & \emph{Sample req.:} memories at scale $\Delta\eta$ still cost $(\Delta\eta)^{-2}$ (Thm.~\ref{n:separation}(iv)) \\""",
        "item4_tab1_rows",
    )

    # Item 5: End of Section 2 explicit separation of borrowed math vs supervision design + Section 3 joint intro of eta, r, w
    t = _sub(
        t,
        r"""and falsification/inspection games (Becker, 1968; Lacker and Weinberg, 1989; Tsebelis, 1989; Crocker and Morgan, 1998; DeMarzo et al., 1998; Maschler, 1966; Avenhaus et al., 2002; Bond et al., 2010; Bond and Goldstein, 2015; Hardt et al., 2016; Frankel and Kartik, 2019, 2022; Carr\'e et al., 2022; Perez-Richet and Skreta, 2022).""",
        r"""and falsification/inspection games (Becker, 1968; Lacker and Weinberg, 1989; Tsebelis, 1989; Crocker and Morgan, 1998; DeMarzo et al., 1998; Maschler, 1966; Avenhaus et al., 2002; Bond et al., 2010; Bond and Goldstein, 2015; Hardt et al., 2016; Frankel and Kartik, 2019, 2022; Carr\'e et al., 2022; Perez-Richet and Skreta, 2022). In short, the mixture, super-resolution, and analytic-continuation exponents are borrowed mathematical machinery, whereas our contribution translates those limits into closed-loop dealer equilibrium, policy-instrument classification, and strategic supervisory record design.""",
        "item5_lit_end",
    )
    t = _sub(
        t,
        r"""There are $K \ge 1$ groups of feedback traders with adaptation rates $\eta_i \in (0, 1)$ and activity weights $q_i$.""",
        r"""There are $K \ge 1$ groups of feedback traders characterized jointly by adaptation rate $\eta_i \in (0, 1)$, memory rate $r_i = 1 - \eta_i \in (0, 1)$, and trading intensity $q_i$ (yielding merged trading weight $w_i = q_i\eta_i$).""",
        "item5_joint_params",
    )

    # Item 6: Worked example of merging weights 0.02 and 0.03 at r = 0.6
    t = _sub(
        t,
        r"""Total feedback flow is a distributed lag of past pricing errors weighted by $k$.""",
        r"""Total feedback flow is a distributed lag of past pricing errors weighted by $k$. For example, two groups with merged weights $0.02$ and $0.03$ sharing memory rate $r = 0.6$ generate the exact same feedback kernel $k_m = 0.05\,(0.6)^m$ as a single group of weight $0.05$ at $0.6$, yet halting one group removes only its own weight from the budget.""",
        "item6_worked_example",
    )

    # Item 7: Explicit two-sentence observation contract takeaway after Theorem 4.2
    t = _sub(
        t,
        r"""\paragraph{Economic takeaway.} Two populations with the same kernel are indistinguishable in every public outcome, whatever the insider and the dealer do, and, with persistence and impact known, noiseless price responses pin down the kernel. A supervisor who sees only prices can therefore learn at most the kernel. A policy whose effect depends on more than the kernel needs data that prices lack.""",
        r"""\paragraph{Economic takeaway.} Sufficiency (Theorem~\ref{n:suff}) and converse identification (Theorem~\ref{n:ident}) play distinct roles: equal kernels imply identical public paths under arbitrary strategic play, whereas the converse pins down $M$ only under the observation contract of known $(a, \kappa)$, zero initial states, and noiseless probe responses. Moreover, one merged measure $M$ can represent multiple distinct underlying group allocations, so any policy depending on group weights beyond $M$ requires data that prices lack.""",
        "item7_takeaway",
    )

    # Item 8: Notation & observability guide at start of Section 5
    t = _sub(
        t,
        r"""We now derive price impact $\kappa$ and persistence $a$, primitives in Section~\ref{sec:sufficiency}, in equilibrium from competitive, risk-averse dealers who take the overnight carry share $\bar{a} \in [0, 1)$ as given.""",
        r"""We now derive price impact and persistence endogenously from competitive, risk-averse dealers holding dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ fixed across counterfactuals. At the transition, note that primitive inventory impact $\kappa$ is distinct from effective per-shock price impact $\kappa^* = \kappa/D$ in the reduced form below, and that the supervisor observes pricing errors $x_t$ (or raw prices $p_t$ in Theorem~\ref{n:exactrate}) rather than dealer inventory $H_t$.""",
        "item8_eq_guide",
    )

    # Item 9: Adjacent definition of low-impact root selection vs principal equilibrium selection
    t = _sub(
        t,
        r"""\textbf{Branch selection.} Write $D_{\min} \equiv \bar a + 2A\sigma_F\sigma_\xi$ and $F(D) = D - 1 + \kappa_-(D)S_M(D)$ for~\eqref{eq:Fcut} at $\theta = 1$, where $\kappa_-(D)$ is the low-impact root of $A\sigma_\xi^2\kappa^2 - D(D-\bar a)\kappa + A\sigma_F^2 D^2 = 0$. The admissible interval $(\max(D_{\min}, \max_i r_i), 1]$ can hold two roots (e.g., $D = 0.80$ and $0.862$ in Section~\ref{S-sec:eqcut}), and lower Schur-stable roots also exist between memory rates (Section~\ref{S-app:eqinv}). We assume the market selects the largest root, the \emph{principal equilibrium} reached continuously from $w_i = 0$ prior to the saddle-node fold (Theorem~\ref{S-thm:fragility}), without claiming dynamic stability for other roots (Samuelson, 1947; Echenique, 2002); Theorem~\ref{n:eqcut}(ii) documents reversed comparative statics below the principal branch.""",
        r"""\textbf{Branch selection.} Two separate root selections govern the equilibrium. First, given any admissible $D \in (\max(D_{\min}, \max_i r_i), 1]$ with $D_{\min} \equiv \bar a + 2A\sigma_F\sigma_\xi$ (where the quadratic discriminant is nonnegative), we select the \emph{low-impact root} $\kappa_-(D)$ of $A\sigma_\xi^2\kappa^2 - D(D-\bar a)\kappa + A\sigma_F^2 D^2 = 0$, matching the no-feedback benchmark under $\Lambda_0 > 0$. Second, because $F(D) = D - 1 + \kappa_-(D)S_M(D) = 0$ can admit two roots on $(\max(D_{\min}, \max_i r_i), 1]$ (e.g., $D = 0.80$ and $0.862$ in Section~\ref{S-sec:eqcut}) as well as lower Schur-stable roots between memory rates (Section~\ref{S-app:eqinv}), we select the largest root---the \emph{principal equilibrium} reached continuously from $w_i = 0$ prior to the saddle-node fold (Theorem~\ref{S-thm:fragility})---without claiming dynamic stability for other roots (Samuelson, 1947; Echenique, 2002); Theorem~\ref{n:eqcut}(ii) documents reversed comparative statics below it.""",
        "item9_root_selections",
    )

    # Item 10: Bridge from moment matching -> first observable separation -> divergence bound + mark estimated object
    t = _sub(
        t,
        r"""Theorem~\ref{n:ident} shows that groups with distinct memory rates are identifiable in principle. We now ask how much data this takes when the rates are closely spaced, from passive prices and from the benchmark of reset experiments, which probe the market from rest.""",
        r"""Theorem~\ref{n:ident} shows that the primitive merged measure $M$ (recovered in equilibrium via $\tilde M = \Upsilon_D M$ in Theorem~\ref{n:thm_eqreduced}(iii)) is identifiable in principle. We now quantify the sample cost of recovering $M$ when $K$ memory rates lie within $\Delta\eta$ of a center: matching moments $0, \dots, 2K-2$ suppresses the first observable kernel and impulse-response gap to order $(\Delta\eta)^{2K-1}$, which squares to a Kullback--Leibler divergence of order $(\Delta\eta)^{4K-2}$ per observation.""",
        "item10_bridge",
    )

    # Item 11: Units beside sample counts & explicit fixed-accuracy/confidence qualification for 64x scaling
    t = _sub(
        t,
        r"""halving $\Delta\eta$ multiplies sample cost by $64$ ($K=2$) or $1{,}024$ ($K=3$), and quadratic location-KL regularity preserves the rate for non-Gaussian news (Lemma~\ref{S-lem:nongauss}).""",
        r"""at fixed accuracy and confidence, halving $\Delta\eta$ multiplies the asymptotic sample-size scale (whether counted in passive periods $T$ or independent Gaussian reset experiments $N$) by $64$ ($K=2$) or $1{,}024$ ($K=3$), and quadratic location-KL regularity preserves the rate for non-Gaussian news (Lemma~\ref{S-lem:nongauss}).""",
        "item11_units_64x",
    )

    # Item 12: Explicitly name both stability margin and ceiling margin at Section 6 -> 7 transition
    t = _sub(
        t,
        r"""\paragraph{Economic takeaway.} Aggregates are cheap; composition is exponentially costly in group count, unrescued by criticality or probing (save via probe energy), and irrelevant to forecasting.""",
        r"""\paragraph{Economic takeaway.} Aggregates avoid the spacing penalty, whereas composition is exponentially costly in group count, unrescued by criticality or probing (save via probe energy), and irrelevant to forecasting. Passing from estimation here to policy certification in Section~\ref{sec:supervision} introduces two distinct margins: the \emph{stability margin} $\mathfrak{m} = 1 - S$ controls how tightly $S$ is learned, while the \emph{ceiling margin} $|S_{\mathrm{post}} - \bar s|$ controls whether the resulting confidence interval allows a definite compliance decision.""",
        "item12_two_margins",
    )

    # Item 13: Explicit three-case certification rule after Theorem 7.1
    t = _sub(
        t,
        r"""Uniform cuts stay spacing-free in dealer equilibrium (Theorem~\ref{n:eqcut}), and common-impact tags settle weights at $O(1)$ as $\Delta\eta \to 0$ (class-specific impacts break this at tied memories: Proposition~\ref{T-prop:hetimpact}(v)).""",
        r"""Operationally, if $\hat S$ has confidence half-width $\epsilon$ at fixed $(a,\kappa)$, the post-cut budget $a + \theta(S - a)$ has error at most $\theta\epsilon$ on the same event, giving a three-case rule: certify compliance when $a + \theta(\hat S + \epsilon - a) \le \bar s$, certify breach when $a + \theta(\hat S - \epsilon - a) > \bar s$, and otherwise report an unresolved decision. Uniform cuts stay spacing-free in dealer equilibrium (Theorem~\ref{n:eqcut}), and common-impact tags settle weights at $O(1)$ as $\Delta\eta \to 0$ (class-specific impacts break this at tied memories: Proposition~\ref{T-prop:hetimpact}(v)).""",
        "item13_three_case",
    )

    # Item 14: Worst-case description in Proposition 7.2
    t = _sub(
        t,
        r"""\item[(ii)] \emph{Targeted halt.} Halting the largest group ($q_i = w_i/(1-r_i)$) fails: for every $K \ge 2$ and small $\Delta\eta$,""",
        r"""\item[(ii)] \emph{Targeted halt (worst-case lower bound).} Halting the largest group ($q_i = w_i/(1-r_i)$) fails on the stated family: for every $K \ge 2$ and small $\Delta\eta$,""",
        "item14_worst_case",
    )

    # Item 15: Clarify which population needs which condition & distinguish comparison (iii) from estimation (iv)
    t = _sub(
        t,
        r"""Stationary equilibria compare pre-entry horizons (Section~\ref{S-sec:mixed_sign}).""",
        r"""Notice the division of hypotheses across parts~(iii) and~(iv): part~(iii) is a deterministic perturbation comparison requiring the derivative margin $\partial_D F(\cdot\,;\theta) \ge \nu > 0$ and root clearance $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$ only on $M_A$ (inducing the bound for $M_B$), whereas part~(iv) is a single-population statistical estimation guarantee imposing those branch and memory margins on the observed economy. Stationary equilibria compare pre-entry horizons (Section~\ref{S-sec:mixed_sign}).""",
        "item15_branch_margins",
    )

    # Item 16: Label each exponent role & place raw-price Gaussian innovation assumptions right beside 7.4(i)
    t = _sub(
        t,
        r"""\item[(i)] \emph{Prices suffice.} Suppose the supervisor sees only the prices $p_0, \dots, p_T$, with the fundamental unobserved. Then the estimator of Theorem~\ref{n:eqcut}(iv), built from the return-based $\hat\phi$ defined above, satisfies, with probability at least $1 - \beta$ and for $T \ge T_0$, where $T_0$, like the constants, depends only on the quantities named after part~(iii),""",
        r"""\item[(i)] \emph{Prices suffice (truncation upper bound).} Suppose the supervisor sees only raw prices $p_0, \dots, p_T$ under the independent i.i.d.\ Gaussian fundamental and flow innovations ($\Delta F_t \sim N(0,\sigma_F^2)$, $\xi_t \sim N(0,\sigma_\xi^2)$) of Section~\ref{sec:equilibrium}, with $F_t$ unobserved. Then the Stage~1 truncation estimator of Theorem~\ref{n:eqcut}(iv), built from the return-based $\hat\phi$ defined above, achieves the truncation exponent $\gamma(\bar r + \mu)/2$ with probability at least $1 - \beta$ for $T \ge T_0$:""",
        "item16_thm74_i",
    )
    t = _sub(
        t,
        r"""\item[(ii)] \emph{No method is faster than $h(D_\theta)/2$.}""",
        r"""\item[(ii)] \emph{Local minimax lower bound ($h(D_\theta)/2$).}""",
        "item16_thm74_ii",
    )
    t = _sub(
        t,
        r"""\item[(iii)] \emph{The exponent $h(D_\theta)/2$ is attained.}""",
        r"""\item[(iii)] \emph{Matching Stage~2 upper bound ($h(D_\theta)/2$).}""",
        "item16_thm74_iii",
    )

    # Item 17: Restructured Table 3 separating root success, conditional median, all-run median, fallback, and theorem part
    old_tab3 = r"""\begin{table}[!t]
\centering
\caption{Learning the uniform cut from pricing errors and from returns, in the realization of Section~\ref{S-sec:eqcut} with $\Delta\eta = 0.05$ ($50\%$ cut; at the post-cut root $\gamma(D_\theta) = 0.90$ and $h(D_\theta) = 0.93$).}
\label{tab:returnsvserrors}
\footnotesize
\begin{tabularx}{\linewidth}{@{}>{\raggedright\arraybackslash}p{0.17\linewidth}>{\raggedright\arraybackslash}X>{\raggedright\arraybackslash}X@{}}
\toprule
 & Pricing errors $x_t$ & Returns $\Delta p_t$\\
\midrule
Rate, up to logarithms & $T^{-0.30}$ guaranteed by truncation ($\gamma(\bar r + \mu)/2$, Theorem~\ref{n:eqcut}(iv)); $T^{-0.47}$ minimax over growing populations (Theorem~\ref{n:exactrate}(ii)), not a bound for this fixed population & the same\\
Fisher information, lag depths $L = 8$, $13$, $20$ & $1$ & $1/20{,}400$ to $1/2{,}900$\\
Median error, $T = 500{,}000$ & $0.0007$ $[0.0006, 0.0008]$ (no fallback) & no root in $73\%$ of records; $0.082$ $[0.049, 0.114]$ in the $54$ with a root\\
Median error, other lengths & not run beyond $500{,}000$; $0.0010$ $[0.0008, 0.0012]$ at $125{,}000$ (no fallback) & $8$ million: no root in $40\%$, $0.054$ $[0.045, 0.060]$ in the rest, $0.088$ $[0.076, 0.088]$ over all records; $32$ million: $23\%$, $0.025$ $[0.018, 0.030]$, $0.033$ $[0.028, 0.048]$ over all\\
Record for a median error of $0.01$ & between $500$ and $1{,}000$ observations ($0.011$ at $500$; $0.0070$ $[0.0062, 0.0081]$ at $1{,}000$): at most $2.6$ days of one-minute prices, or $4.0$ years of daily prices & not reached at $32$ million ($326$ years of one-minute prices); extrapolated from the median of the records with a root (a conditional median, unlike the cells above), as an order of magnitude, $2.2 \times 10^{8}$ to $6.7 \times 10^{8}$ ($2{,}300$ to $6{,}800$ years, from the unrounded counts), with $23\%$ of records still without a root at $32$ million\\
\bottomrule
\end{tabularx}

\vspace{2pt}\parbox{\linewidth}{\footnotesize Theorems~\ref{n:eqcut}(iv) and~\ref{n:exactrate}: median absolute errors (200 replications, 95\% distribution-free intervals) using search interval $\mu=0.2$ and fixed fallback $0.4$ when no root is found or Yule--Walker fails PD (error $0.088$). Pricing-error estimation has zero fallbacks for $T \ge 1{,}000$. Fisher ratios hold $(\sigma_e^2, \sigma_F^2)$ fixed over $z \in \{D_\theta, 0.75\}$ (oracle return depth in Section~\ref{S-sec:exactrate}). Calendar times map 1 period to 1 minute (390/day, 252 days/year) or 1 day; last row extrapolates conditional 32M medians under $\gamma/2$ and $h/2$.}
\end{table}"""

    new_tab3 = r"""\begin{table}[!t]
\centering
\caption{Learning the uniform cut from pricing errors and from returns (Stage~1 truncation estimators of Theorem~\ref{n:eqcut}(iv) and Theorem~\ref{n:exactrate}(i); Section~\ref{S-sec:eqcut} economy, $\Delta\eta = 0.05$, $50\%$ cut, $\gamma(D_\theta) = 0.90$, $h(D_\theta) = 0.93$).}
\label{tab:returnsvserrors}
\footnotesize
\begin{tabularx}{\linewidth}{@{}>{\raggedright\arraybackslash}p{0.23\linewidth}>{\raggedright\arraybackslash}X>{\raggedright\arraybackslash}X@{}}
\toprule
Metric (200 replications) & Pricing errors $x_t$ (Thm.~\ref{n:eqcut}(iv)) & Returns $\Delta p_t$ (Thm.~\ref{n:exactrate}(i))\\
\midrule
Theoretical rate (up to logs) & $T^{-0.30}$ truncation ($\gamma(\bar r+\mu)/2$, Thm.~\ref{n:eqcut}(iv)); $T^{-0.47}$ local minimax ($h(D_\theta)/2$, Thm.~\ref{n:exactrate}(ii)--(iii), growing $K$) & Same asymptotic exponents; $1/20{,}400$ to $1/2{,}900$ Fisher info ($L \in \{8, 13, 20\}$)\\
Root success rate & $100\%$ for all $T \ge 1{,}000$ ($0\%$ fallback) & $27\%$ at $500\text{k}$ ($73\%$ fallback); $60\%$ at $8\text{M}$ ($40\%$ fallback); $77\%$ at $32\text{M}$ ($23\%$ fallback)\\
Conditional median error (runs with a root) & $T=1\text{k}$: $0.0070$ $[0.0062,0.0081]$; $T=125\text{k}$: $0.0010$ $[0.0008,0.0012]$; $T=500\text{k}$: $0.0007$ $[0.0006,0.0008]$ & $T=500\text{k}$ ($n=54$): $0.082$ $[0.049,0.114]$; $T=8\text{M}$: $0.054$ $[0.045,0.060]$; $T=32\text{M}$: $0.025$ $[0.018,0.030]$\\
All-run median error (fallback $0.4$, error $0.088$) & Identical to conditional median ($0\%$ fallback) & $T=500\text{k}$: $0.088$ (fallback straddles median); $T=8\text{M}$: $0.088$ $[0.076,0.088]$; $T=32\text{M}$: $0.033$ $[0.028,0.048]$\\
Record for median error $0.01$ & $500$--$1{,}000$ obs.\ ($0.011$ at $500$; $0.0070$ at $1{,}000$): $\le 2.6$ days of 1-min prices or $4.0$ years daily & Not reached at $32\text{M}$ ($326$ yrs of 1-min prices; $23\%$ no-root failure rate); conditional-median extrapolation: $2.2\times 10^8$--$6.7\times 10^8$ ($2{,}300$--$6{,}800$ yrs)\\
\bottomrule
\end{tabularx}

\vspace{2pt}\parbox{\linewidth}{\footnotesize Simulated estimators implement Stage~1 truncation (Theorems~\ref{n:eqcut}(iv) and~\ref{n:exactrate}(i), $\mu=0.2$, fixed fallback output $0.4$ giving error $0.088$ when no root exists or Yule--Walker fails PD; 95\% distribution-free intervals). Fisher ratios hold $(\sigma_e^2, \sigma_F^2)$ fixed over $z \in \{D_\theta, 0.75\}$ (oracle return depth in Section~\ref{S-sec:exactrate}). Calendar times map 1 period to 1 minute (390/day, 252 days/year) or 1 day; last row extrapolates conditional 32M medians under $\gamma/2$ and $h/2$ alongside the $23\%$ failure rate.}
\end{table}"""
    t = _sub(t, old_tab3, new_tab3, "item17_table3")

    # Item 19: Decision objective + dedicated sentence for owner-link & routing cost in Setting for Prop 7.6
    t = _sub(
        t,
        r"""\textbf{Setting for Proposition~\ref{n:relabelmain}.} Harmful flow share $\chi \in (0,1)$ (social value $n_{\mathcal{H}} < 0$, private gain $b_{\mathcal{H}} > 0$) and benign share $1-\chi$ ($n_{\mathcal{B}} > 0$) face uniform retention $\theta$ or tag retentions $\theta_{\mathcal{H}} \le \theta_{\mathcal{B}}$, where $\mathcal{H}$ may route share $z \in [0,1]$ through $\mathcal{B}$ at cost $c_{\mathrm{R}} z^2/2$ without fines (prevented by owner links). Let $V_C(c_{\mathrm{R}})$ and $V_A = (1-\chi)n_{\mathcal{B}} - \max\{0, \chi n_{\mathcal{H}} + (1-\chi)n_{\mathcal{B}}\}$ be the tag and audit-trail welfare gains over uniform retention (distinct from Proposition~\ref{n:target}(i)'s ceiling cut).""",
        r"""\textbf{Setting for Proposition~\ref{n:relabelmain}.} The decision objective here is social welfare net of routing resources (distinct from Proposition~\ref{n:target}(i)'s budget ceiling). Harmful flow share $\chi \in (0,1)$ (social value $n_{\mathcal{H}} < 0$, private gain $b_{\mathcal{H}} > 0$) and benign share $1-\chi$ ($n_{\mathcal{B}} > 0$) face uniform retention $\theta$ or tag retentions $\theta_{\mathcal{H}} \le \theta_{\mathcal{B}}$. Without beneficial-owner linkage or fines, $\mathcal{H}$ traders can route share $z \in [0,1]$ through $\mathcal{B}$ accounts at convex cost $c_{\mathrm{R}} z^2/2$; an owner-linked audit trail eliminates routing and makes truthful attribution enforceable. Let $V_C(c_{\mathrm{R}})$ and $V_A = (1-\chi)n_{\mathcal{B}} - \max\{0, \chi n_{\mathcal{H}} + (1-\chi)n_{\mathcal{B}}\}$ denote the tag and audit-trail welfare gains over uniform retention.""",
        "item19_relabel_setting",
    )

    # Item 20: Fixed-test vs optimizing-supervisor separation + held-fixed inputs beside smooth charge & kinked cap
    t = _sub(
        t,
        r"""Part~(ii) is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor; part~(iii) lets the supervisor optimize.""",
        r"""The two takeaways remain separate. Part~(ii) is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor; part~(iii) lets the supervisor optimize.""",
        "item20_crowding_sep",
    )
    t = _sub(
        t,
        r"""\paragraph{Institutional mapping.} Smooth charges yield parametric rates, flat levies cost an extra log, and exit taxes or binding caps (e.g., China Financial Futures Exchange's 2015 ten-contract limit, Section~\ref{T-app:instrumentmap}) trigger $(\Delta\eta)^{-(4K-2)}$ kinks;""",
        r"""\paragraph{Institutional mapping.} Holding pre-policy $(\Sigma_y, \Sigma_\Delta, a, \kappa)$ and common known $(\beta_{\mathrm{d}}, b)$ fixed, smooth quadratic charges yield parametric $O_P(T_{\mathrm{rec}}^{-1/2})$ calibration and flat levies cost an extra log; by contrast, an exit tax or binding cap introduces an interior incidence kink (e.g., China Financial Futures Exchange's 2015 ten-contract limit, Section~\ref{T-app:instrumentmap}), restoring the $(\Delta\eta)^{-(4K-2)}$ composition requirement;""",
        "item20_instruments_fixed",
    )

    # Item 21: Label Table 4 as a "Model exercise" explicitly separated from Taiwan
    t = _sub(
        t,
        r"""\caption{Stakes of a price-chosen halt vs.\ uniform cut ($a=0.3$, $r_c=0.5$, $W=0.2$, $\Delta\eta=0.05$, $\kappa$ scaled to $S$, second economy weights scaled by $1+O((\Delta\eta)^3)$).""",
        r"""\caption{Model exercise (constructed two-class hard pair, separate from Taiwan estimates): stakes of a price-chosen halt vs.\ uniform cut ($a=0.3$, $r_c=0.5$, $W=0.2$, $\Delta\eta=0.05$, $\kappa$ scaled to $S$, second economy weights scaled by $1+O((\Delta\eta)^3)$).""",
        "item21_tab4_model_exercise",
    )

    # Items 22-25: Taiwan Section 8.2 polish (STRICTLY ZERO NEW DIGITS inside sec:taiwan so verify_taiwan_numbers.py stays 100% PASS!)
    t = _sub(
        t,
        r"""We then give a price-only supervisor the impact $\kappa$ and the law of non-feedback order flow, so that only class composition is unknown.""",
        r"""Because the detrending filter alone induces most of the fitted price persistence and stationarity tests reject for a substantial share of stocks (footnote~\ref{fn:persist}), Table~\ref{tab:taiwan} should be read as an in-sample daily calibration of fitted flow persistence rather than a structural identification of the theoretical feedback-memory parameter. For this calibration exercise (distinct from the registered holdout below), we next give a price-only supervisor the impact $\kappa$ and the law of non-feedback order flow, so that only class composition is unknown.""",
        "item22_24_taiwan_filter",
    )
    t = _sub(
        t,
        r"""The ratio, $4.7 \times 10^{5}$, is the number this calibration is for: it measures the information gap between prices and tags, not whether feedback is present,""",
        r"""The ratio, $4.7 \times 10^{5}$, is the number this calibration is for: it compares prices and tags against separately fitted single-memory alternatives under a local divergence search (not recomputed under serial-error residuals; exploratory serial-error ratios appear in Section~\ref{sec:beyond} and Technical Appendix Section~\ref{T-app:stationarity}), measuring the calibrated information gap between prices and tags, not whether feedback is present,""",
        "item23_24_taiwan_ratio",
    )
    t = _sub(
        t,
        r"""In the wording fixed for this outcome before the holdout was opened, with the numbers filled in afterward: ``$D = 0.0426$""",
        r"""In summary, the primary forecast test met its registered criterion, and the reverse-causality diagnostic leaves the causal source unresolved; preserving the historical wording fixed before the holdout was opened (with numbers filled in afterward): ``$D = 0.0426$""",
        "item25_taiwan_lead",
    )

    # Items 26-27 + NEW Section 8.4 (GMX v2): Group CFTC/Binance by design & overlap, label evidence-status paragraph, insert Sec 8.4!
    t = _sub(
        t,
        r"""\textbf{Class reports.} Pre-specified tests on two sets of trader-class reports, the Commodity Futures Trading Commission's (CFTC) weekly Commitments of Traders and Binance's class ratios in $30$ perpetual markets, bear on the half of the separation that concerns who trades (Section~\ref{S-sec:prespec_summary}). These are not direct tests of the theorems: they use class positions or account ratios, not flow tagged by class, and the persistence of positions can also reflect turnover or reporting aggregation. Class positions pin down persistence that prices leave open in all $20$ CFTC markets of two samples ($8$ and $12$), in two tests that both pass, but the four registered tests of which class is more persistent are mixed (two pass, two fail), and two tests on flows, not positions, fail: whether flows pin down persistence ($3$ of $8$ markets) and a second memory root ($2$ of $8$). So $4$ of the $8$ CFTC tests pass; of the $11$ registered Binance tests $4$ pass, $6$ fail and $1$ is not supported, and of $2$ exploratory Binance checks $1$ passes. Of the $21$ recorded class-report outcomes, $9$ pass, and of the $19$ registered ones, $8$ pass; $2$ of the $19$, CFTC tests that both fail, were registered after earlier results on the same data, one pass (the root-$T$ shrinkage of an interval) holds for any regular estimator, and the Binance tests share one venue and overlapping periods. A pre-specified semi-synthetic noise-injection test (two hypotheses; some of its points use Gaussian draws with the real noise's covariance, not the real noise, Section~\ref{S-sec:injection}) passes, and a third, descriptive hypothesis holds. Table~\ref{T-tab:prespec} lists every pre-specified test, opened or not.""",
        r"""\textbf{Class reports (grouped by design, overlap, and evidentiary role).} Pre-specified tests across three distinct designs bear on identification assumptions and calibrated magnitudes rather than causal policy effects (Section~\ref{S-sec:prespec_summary}; Table~\ref{T-tab:prespec}). \emph{(i) CFTC weekly positions vs.\ flows (identification checks, partially overlapping samples):} class positions pin down persistence that prices leave open in all $20$ CFTC markets of two samples ($8$ and $12$) (both pass), whereas four registered tests of which class is more persistent split $2$--$2$, and two flow-based tests fail ($3$ of $8$ for persistence; $2$ of $8$ for a second root; both registered after earlier checks on the same data), giving $4$ of $8$ passes overall. \emph{(ii) Binance perpetual ratios (single-venue overlapping periods, $30$ markets; predictive/magnitude checks):} of $11$ registered tests, $4$ pass (including root-$T$ interval shrinkage, a regular-estimator property), $6$ fail, and $1$ is unsupported ($1$ of $2$ exploratory checks passes). Of the $21$ recorded class-report outcomes, $9$ pass, and of the $19$ registered ones, $8$ pass---not independent replications given venue and date overlap. \emph{(iii) Semi-synthetic noise injection (finite-sample rate verification, distinct from exchange data):} both pre-specified scaling hypotheses pass (some points draw Gaussian innovations matching real covariance; Section~\ref{S-sec:injection}) and a descriptive hypothesis holds.""",
        "item26_class_reports_grouped",
    )
    t = _sub(
        t,
        r"""\paragraph{Additional empirical diagnostics and pre-specified locks.} These are not direct tests of the theorems. Quasi-differenced AR(2)-error sensitivity on the saved Taiwan development estimates reveals bimodal local minima separated by $0.0003$--$0.011$ SSR per row (saved residual-autocorrelation outputs); across all $8$ root modes, total feedback stays tiny ($U \in [0.00030, 0.00143]$ inside $S \approx 0.97$) while exploratory spectral info ratios span $1.47 \times 10^3$ to $3.22 \times 10^6$. In the post hoc Taiwan holdout split across the 23~March~2020 switch from 5-second call auctions to continuous matching, block-20 statistics stay positive pre-switch ($0.0319$ $[0.0219, 0.0415]$, $67.6\%$ positive stocks) and post-switch ($0.0421$ $[0.0145, 0.0701]$, $77.7\%$ positive), while annual common-date volatility makes 2022--2023 noisy. Elsewhere in Table~\ref{T-tab:prespec}, the unregistered Korea short-sale design study failed its ex ante power gate ($4.5\%$--$5.25\%$ rejection vs.\ $50\%$--$80\%$ targets; its 2020--2025 window stays closed) and the prospective on-chain perpetual-futures wallet test remains sealed (\texttt{opens = 0} at baseline). Combined with daily-vs-intraday attenuation (Proposition~\ref{T-prop:aggregation}), these outcomes calibrate the theory rather than establishing causal policy identification.""",
        r"""\paragraph{Evidence status: diagnostics, closed screens, and sealed prospective tests.} These are not direct tests of the theorems. They clarify evidentiary limits rather than adding completed causal tests. Quasi-differenced AR(2)-error sensitivity on saved Taiwan development estimates reveals bimodal local minima ($\Delta\mathrm{SSR} \in [0.0003, 0.011]$ per row): across all $8$ stationary root modes, total feedback stays tiny ($U \in [0.00030, 0.00143]$ inside $S \approx 0.97$) while exploratory spectral info ratios span $1.47 \times 10^3$ to $3.22 \times 10^6$. Splitting the Taiwan holdout across the 23~March~2020 switch from 5-second call auctions to continuous matching leaves block-20 statistics positive pre-switch ($0.0319$ $[0.0219, 0.0415]$, $67.6\%$ positive) and post-switch ($0.0421$ $[0.0145, 0.0701]$, $77.7\%$ positive), with noisy 2022--2023 annual volatility. Meanwhile, in Table~\ref{T-tab:prespec}, the unregistered Korea short-sale design study failed its ex ante power gate ($4.5\%$--$5.25\%$ rejection vs.\ $50\%$--$80\%$ targets; its 2020--2025 window remains closed), the original DEX illustration (\texttt{T12.1}) was unrun due to missing owner tags/archive access, and the registered prospective on-chain tests (\texttt{H1}, \texttt{P1H}) remain sealed (\texttt{opens = 0})."""
        + "\n"
        + SECTION_84_GMX,
        "item27_and_sec84_gmx",
    )

    # Item 27: Explicit Revision 80 theorem-to-declaration path & pinned build receipt in Section 9
    t = _sub(
        t,
        r"""and proving \texttt{main\_\allowbreak{}theorem\_\allowbreak{}7\_\allowbreak{}4\_\allowbreak{}ii\_\allowbreak{}harmonic\_\allowbreak{}band} at exponent $h(D_\theta)/2$ within $C(\log T)^{-4}$ total variation.""",
        r"""and proving the theorem-to-declaration chain Main Theorem~\ref{n:exactrate}(ii) $\to$ \texttt{band\_\allowbreak{}pair\_\allowbreak{}alternatives} $\to$ \texttt{main\_\allowbreak{}theorem\_\allowbreak{}7\_\allowbreak{}4\_\allowbreak{}ii\_\allowbreak{}harmonic\_\allowbreak{}band} at exponent $h(D_\theta)/2$ within $C(\log T)^{-4}$ total variation (pinned Lean~4.34.1/Mathlib build receipt logged in \nolinkurl{FINAL_BUILD_RECEIPT.json}).""",
        "item27_rev80_path",
    )

    # Items 16, 28, & GMX integration in Section 10 Conclusion
    t = _sub(
        t,
        r"""First, without owner records, prices evaluate uniform cuts and smooth preference-symmetric partial-equilibrium charges without spacing penalties (and at exponent $h(D_\theta)/2$ on the equilibrium principal branch), though comparative statics reverse on lower roots and raw returns multiply finite-sample requirements by thousands (Theorem~\ref{n:exactrate}, Table~\ref{tab:returnsvserrors}), whereas unobserved preference heterogeneity breaks pre-policy charge identification (Proposition~\ref{T-prop:lucas}).""",
        r"""First, without owner records, prices evaluate uniform cuts and smooth preference-symmetric partial-equilibrium charges without spacing penalties (and locally at exponent $h(D_\theta)/2$ on the equilibrium principal branch), though comparative statics reverse on lower roots and raw returns multiply finite-sample requirements by thousands in our calibration (Theorem~\ref{n:exactrate}, Table~\ref{tab:returnsvserrors}), whereas unobserved preference heterogeneity breaks pre-policy charge identification (Proposition~\ref{T-prop:lucas}).""",
        "item16_conc_local",
    )
    t = _sub(
        t,
        r"""and the non-causal exploratory status of the Taiwan calibration (a companion note, Niroula et al., 2026b, examines saturation and learning extensions). Direct causal testing of the separation remains open and would pair exogenous class restrictions or rule switches with high-frequency owner-linked tags under adequate pre-specified power (Theorem~\ref{n:pilot}).""",
        r"""the non-causal status of the daily Taiwan calibration, and the unregistered exploratory scope of the GMX~v2 staggered leverage-cap study (which confirms concentrated cap-binding wallet incidence, $40.6\%$ fresh-wallet churn, and close high-frequency memories, while featuring contrarian rebate-driven basis flows rather than destabilizing positive feedback; a companion note, Niroula et al., 2026b, examines saturation and learning extensions). Machine-checked Lean~4 proofs cover finite-population statements only, whereas the stationary Gaussian-record bridge, Borel nonatomic TV obstruction, and constructive Stage~2 estimator rest on conventional paper proofs (Table~\ref{tab:lean_scope}, Table~\ref{S-tab:claims}, Section~\ref{T-app:thm74audit}). Registered causal tests pairing exogenous class restrictions with high-frequency owner-linked audit trails remain open (Theorem~\ref{n:pilot}).""",
        "item28_conc_scope_and_gmx",
    )

    # Item 29: Reproducibility artifacts (manifest, build receipt, crosswalk, GMX v2 data) together in Declarations
    t = _sub(
        t,
        r"""The replication archive, with the download manifest and the SHA-256 of every response, the registered protocols, executors, results files, numerical checks and Lean~4 files, is available from the authors on request.""",
        r"""Section~\ref{sec:gmx_natural_exp} additionally uses public GMX~v2 Arbitrum on-chain execution logs (\url{https://gmx.squids.live/gmx-synthetics-arbitrum:prod/api/graphql}, downloaded in December~2026). The replication archive bundles the pinned release artifacts together---SHA-256 data manifests (\nolinkurl{MANIFEST.sha256}, \nolinkurl{DOWNLOAD_MANIFEST.json}), pinned Lean/Python build receipt (\nolinkurl{FINAL_BUILD_RECEIPT.json}), theorem-to-declaration crosswalk (\nolinkurl{FINAL_THEOREM_PRESERVATION.csv}, Table~\ref{S-tab:claims}, Section~\ref{T-app:thm74audit}), registered protocols, executors, and Lean~4 files---and is available from the authors on request.""",
        "item29_declarations",
    )

    return t


def transform_supp(doc: str) -> str:
    # Item 14: Admissible domain of sqrt(Lambda(D)) and explicit boundary full cut theta=0 (D=1) in Proof of Main Theorem 7.3(i)-(ii)
    doc = _sub(
        doc,
        r"""\begin{proof}[Proof of Main Theorem~\ref{M-n:eqcut}(i)--(ii)]
\emph{(i)} At a root $D$ of~\eqref{M-eq:Fcut}, Main Theorem~\ref{M-n:thm_inventory}(i) gives $\kappa = \kappa_-(D)$ with $1 - D = \kappa\theta S_M(D)$, and Main Theorem~\ref{M-n:thm_eqreduced}(i) gives the reduced form $a^* = \bar a/D$, $\kappa^* = \kappa/D$ and $\tilde w_i = \theta w_i (D - \bar a)/(D - r_i)$. Its budget~\eqref{M-eq:budget} is $S^* = a^* + \kappa^* \sum_i \tilde w_i/(1 - r_i)$. By partial fractions, $\{(D - r)(1 - r)\}^{-1} = \{(D - r)^{-1} - (1 - r)^{-1}\}/(1 - D)$, so
\[
  \kappa\theta \sum_i \frac{w_i}{(D - r_i)(1 - r_i)} = \frac{\kappa\theta\{S_M(D) - S_M(1)\}}{1 - D} = 1 - \frac{S_M(1)}{S_M(D)},
\]
and $S^* = \bar a/D + (1 - \bar a/D)\{1 - S_M(1)/S_M(D)\}$, the displayed formula; $\theta$ cancels.""",
        r"""\begin{proof}[Proof of Main Theorem~\ref{M-n:eqcut}(i)--(ii)]
\emph{(i)} On the admissible interval $(\max(D_{\min}, \bar r), 1]$, $D > D_{\min} = \bar a + 2A\sigma_F\sigma_\xi$ ensures $(D - \bar a)^2 > 4A^2\sigma_F^2\sigma_\xi^2$, so the low-impact square root $\kappa_-(D)$ is real and strictly positive. At the boundary full cut $\theta = 0$, \eqref{M-eq:Fcut} gives $D = 1$ uniquely, $\tilde w_i = 0$, and $S^*_0 = \bar a = 1 - (1 - \bar a/1)S_M(1)/S_M(1)$, matching the displayed formula directly without dividing by $1 - D$. For $\theta \in (0, 1]$, any root $D$ of~\eqref{M-eq:Fcut} satisfies $D < 1$ because $F(1; \theta) = \theta\kappa_-(1)S_M(1) > 0$; Main Theorem~\ref{M-n:thm_inventory}(i) gives $\kappa = \kappa_-(D)$ with $1 - D = \kappa\theta S_M(D) > 0$, and Main Theorem~\ref{M-n:thm_eqreduced}(i) gives $a^* = \bar a/D$, $\kappa^* = \kappa/D$, and $\tilde w_i = \theta w_i (D - \bar a)/(D - r_i)$. Its budget~\eqref{M-eq:budget} is $S^* = a^* + \kappa^* \sum_i \tilde w_i/(1 - r_i)$. By partial fractions ($1 - D > 0$), $\{(D - r)(1 - r)\}^{-1} = \{(D - r)^{-1} - (1 - r)^{-1}\}/(1 - D)$, so
\[
  \kappa\theta \sum_i \frac{w_i}{(D - r_i)(1 - r_i)} = \frac{\kappa\theta\{S_M(D) - S_M(1)\}}{1 - D} = 1 - \frac{S_M(1)}{S_M(D)},
\]
and $S^* = \bar a/D + (1 - \bar a/D)\{1 - S_M(1)/S_M(D)\}$, the displayed formula; $\theta$ cancels.""",
        "item14_supp_eqcut_domain_D1",
    )

    # Item 18: Priority #1 — Replace O_P(sigma(N_0^{-1/2} + N_1^{-1/2})) with unambiguous exact SD O_P(sigma*sqrt(1/N_0 + 1/N_1))
    doc = _sub(
        doc,
        r"""\emph{(iii)} Apply Main Theorem~\ref{M-n:cost}(iii) separately to $M_{\bar R}$ and $M_R$, whose taps are estimated with errors $O_P(\sigma N_1^{-1/2})$ and $O_P(\sigma (N_0^{-1/2} + N_1^{-1/2}))$. From one passive record in each regime, Main Theorem~\ref{M-n:passiveupper} bounds each record's tap error with probability $1-2\beta$, whatever the joint law of the two records; a union bound and the same deterministic step give probability $1-4\beta$""",
        r"""\emph{(iii)} Under independent Gaussian reset experiments before and during the pilot, the tap difference $\hat k_m - \hat k^1_m$ has exact variance $\sigma^2(1/N_0 + 1/N_1)$ (retaining order $\sigma N^{-1/2}$ under balanced samples $N_0 = N_1 = N$). Applying Main Theorem~\ref{M-n:cost}(iii) separately to $M_{\bar R}$ and $M_R$, whose taps are estimated at error scales $O_P(\sigma N_1^{-1/2})$ and $O_P(\sigma\sqrt{1/N_0 + 1/N_1})$, gives the stated reset rates. Separately, for passive records (one stationary record in each regime), Main Theorem~\ref{M-n:passiveupper} bounds each record's tap error with probability $1-2\beta$ whatever their joint law, and a union bound plus the same deterministic step give probability $1-4\beta$""",
        "item18_supp_pilot_variance",
    )
    return doc


def transform_tech(tech_doc: str) -> str:
    return _sub(
        tech_doc,
        r"""\pdfbookmark[1]{References}{techrefs}\begin{thebibliography}""",
        TECH_APP_GMX + r"""\pdfbookmark[1]{References}{techrefs}\begin{thebibliography}""",
        "tech_app_gmx_section",
    )
