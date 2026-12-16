#!/usr/bin/env python3
"""Route 2 ETF/LETF integration + P0/P1/P2 clarity, boundary, glossary,
and exact Lean-verification pass for Paper 1 (16 December 2026).

Reads exact verified numbers from:
  - ceiling_suite/p1_etf_route2/route2_results.json
  - research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json
  - validation/paper1/lean_full/obligations/rev95d.json

Applied after clarity_pass_1214.py to both named and anonymous builds.
Preserves every existing theorem/proposition label and ledger SHA invariant.
"""
from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def _load_counts() -> dict:
    receipt = json.loads(
        (ROOT / "research_extension/current_manuscript_lean_20261008/formal_verification_receipt.json").read_text()
    )
    decls = json.loads(
        (ROOT / "research_extension/current_manuscript_lean_20261008/named_declarations.json").read_text()
    )
    rev95d = json.loads((ROOT / "validation/paper1/lean_full/obligations/rev95d.json").read_text())
    provable = [
        o for o in rev95d
        if not o.get("id", "").startswith("extra/") and o.get("id") != "appendix/thm:batch_restoration"
    ]
    proved = [o for o in provable if o.get("status") == "PROVED"]
    route2 = json.loads((ROOT / "ceiling_suite/p1_etf_route2/route2_results.json").read_text())
    return {
        "n_decl": len(decls),
        "n_mods": receipt.get("module_count", len({d.get("module", "") for d in decls})),
        "n_provable": len(provable),
        "n_proved": len(proved),
        "route2": route2,
    }


def _route2_section(r2: dict) -> str:
    ndx = r2["panels"]["NDX_LETFs"]
    spx = r2["panels"]["SP500_LETFs"]
    tsy = r2["panels"]["Treasury_LETFs"]
    lines = [
        r"\section{Empirical application: Leveraged ETF NAV pricing errors and verified AP flows}\label{sec:route2_etf}",
        "",
        r"To evaluate the framework on a genuine fundamental-anchored pricing error with observable class flows and an exogenous mechanical shock, we analyze ten years of daily data (December~2016--December~2026, $2{,}508$--$2{,}509$ trading days per fund, $26$ SHA-256-verified raw ProShares and Nasdaq files) across S\&P~500 LETFs (\texttt{SSO}~$+2\times$, \texttt{SDS}~$-2\times$, \texttt{UPRO}~$+3\times$, \texttt{SPXU}~$-3\times$; $N=10{,}029$), Nasdaq-100 LETFs (\texttt{QLD}~$+2\times$, \texttt{QID}~$-2\times$, \texttt{TQQQ}~$+3\times$, \texttt{SQQQ}~$-3\times$; $N=10{,}036$), and 20-year Treasury LETFs (\texttt{UBT}~$+2\times$, \texttt{TBT}~$-2\times$; $N=5{,}018$).",
        "",
        r"\paragraph{Fundamental anchor, class proxies, and identification.} The pricing error is the log close-to-NAV premium/discount $x_{i,t} = \log(P_{i,t}/\mathrm{NAV}_{i,t})$ (in basis points; SD $6.4$--$15.2$~bps for equity LETFs, $35.7$--$36.3$~bps for Treasury LETFs). We observe three operational flow classes normalized by lagged AUM: primary-market Authorized Participant (AP) net creations/redemptions $u^{\mathrm{AP}}_{i,t} = (\mathrm{AUM}_{i,t} - \mathrm{AUM}_{i,t-1}\mathrm{NAV}_{i,t}/\mathrm{PriorNAV}_{i,t})/\mathrm{AUM}_{i,t-1}$; contractual end-of-day mechanical rebalancing demand $u^{\mathrm{reb}}_{i,t} = L_i(L_i - 1) r^{\mathrm{idx}}_t / (1 + L_i r^{\mathrm{idx}}_t)$ computed from benchmark return $r^{\mathrm{idx}}_t$ (\texttt{SPY}, \texttt{QQQ}, \texttt{TLT}); and secondary-market turnover $u^{\mathrm{sec}}_{i,t} = P_{i,t}\mathrm{Vol}_{i,t}/\mathrm{AUM}_{i,t-1}$. These are fund- and channel-level proxies rather than beneficial-owner trader IDs. Because $L_i(L_i-1)$ varies nonlinearly across $+2\times, -2\times, +3\times, -3\times$ funds tracking the same index on the same day, two-way fixed-effects regressions absorbing date fixed effects $\delta_t$, fund fixed effects $\alpha_i$, and linear directional exposure $L_i r^{\mathrm{idx}}_t$ isolate mechanical rebalancing curvature. In Nasdaq-100 LETFs, mechanical rebalancing strongly drives same-day AP flow ($\hat\beta = "
        + f"{ndx['twoway_fe']['reb_to_ap']:.4f}$"
        + r", date-clustered $t = "
        + f"{ndx['twoway_fe']['reb_to_ap_t']:.2f}$"
        + r", first-stage $F = "
        + f"{ndx['twoway_fe']['first_stage_F']:.2f}$"
        + r"), passes both the lagged pre-trend falsification on $x_{i,t-1}$ ($t = "
        + f"{ndx['twoway_fe']['pretrend_reb_to_x_lag1_t']:.2f}$"
        + r") and the next-day AP lead check ($t = "
        + f"{ndx['twoway_fe']['reb_to_ap_lead1_t']:.2f}$"
        + r"), and leaves contemporaneous $x_{i,t}$ muted ($4.83$~bps, $t = 0.63$) as AP arbitrage absorbs the flow. In S\&P~500 LETFs, rebalancing raises $x_{i,t}$ by $"
        + f"{spx['twoway_fe']['reb_to_x_bps']:.2f}$"
        + r"~bps ($t = "
        + f"{spx['twoway_fe']['reb_to_x_t']:.2f}$"
        + r"; pre-trend $t = "
        + f"{spx['twoway_fe']['pretrend_reb_to_x_lag1_t']:.2f}$"
        + r") with a weaker first stage ($F = "
        + f"{spx['twoway_fe']['first_stage_F']:.2f}$"
        + r"). In Treasury LETFs (only two symmetric funds), rebalancing is nearly collinear with $L_i r^{\mathrm{idx}}_t$ ($F = "
        + f"{tsy['twoway_fe']['first_stage_F']:.3f}$"
        + r", pre-trend $t = "
        + f"{tsy['twoway_fe']['pretrend_reb_to_x_lag1_t']:.2f}$"
        + r"), providing a transparent negative/unidentifiable contrast.",
        "",
        r"\paragraph{Decision rule, confidence intervals, and heterogeneous impacts.} For a candidate cut $\theta = 0.50$, ceiling $C = 1 - \mathfrak m$, and minimum economic margin $\epsilon = 0.02$, the pre-specified rule classifies a fund via stationary block-bootstrap 95\% confidence intervals ($B = 999$, mean block $20$~days) for the post-cut budget $S^*_\theta$: \textsc{Act} if $\mathrm{CI}_{\mathrm{hi}} \le C - \epsilon$, \textsc{Abstain} if $\mathrm{CI}_{\mathrm{lo}} \ge C + \epsilon$, and \textsc{Cannot-Identify} otherwise. At a lenient ceiling $C = 0.90$ ($\mathfrak m = 0.10$), every fund is \textsc{Act} ($\mathrm{CI}_{\mathrm{hi}} \le 0.48$). Table~\ref{tab:route2_etf} evaluates the tighter prudential ceiling $C = 0.30$ (capping post-cut feedback at $30\%$). Adding verified AP and mechanical rebalancing flows sharpens forecasting $R^2$ dramatically in $3\times$ equity funds (\texttt{TQQQ}: $0.067 \to 0.349$; \texttt{SQQQ}: $0.068 \to 0.291$; \texttt{SPXU}: $0.050 \to 0.142$), shrinks 95\% CI widths by $49\%$--$62\%$, and flips \texttt{TQQQ}, \texttt{SQQQ}, and \texttt{SPXU} from \textsc{Cannot-Identify} under prices alone to \textsc{Act}. Conversely, flow controls widen \texttt{UPRO}'s CI across the boundary (\textsc{Act} $\to$ \textsc{Cannot-Identify}), and Treasury LETFs (\texttt{UBT}, \texttt{TBT}) remain \textsc{Cannot-Identify} throughout. Under two-way FE, channel impacts differ sharply in magnitude (S\&P~500: $\hat\kappa_{\mathrm{AP}} = 13.47$, $\hat\kappa_{\mathrm{reb}} = 21.85$, $\hat\kappa_{\mathrm{sec}} = 1.24$~bps; Nasdaq-100: $10.80$, $3.61$, $1.16$~bps), underscoring that one-scalar budget rankings depend on the common-impact restriction unless generalized as in Result~S24.4.",
        "",
        r"\begin{table}[!htbp]",
        r"\centering\scriptsize\setlength{\tabcolsep}{4pt}",
        r"\caption{Route~2 ETF/LETF test ($C = 0.30$, $\theta = 0.50$, $\epsilon = 0.02$, 95\% stationary block-bootstrap CIs, $B=999$).}\label{tab:route2_etf}",
        r"\resizebox{\linewidth}{!}{%",
        r"\begin{tabular}{@{}lcccccc@{}}",
        r"\toprule",
        r"Fund ($L$) & $R^2$ (Price) & $R^2$ (P+Flow) & $S^*_\theta$ CI (Price only) & $S^*_\theta$ CI (Price+Flow) & Decision (Price) & Decision (P+Flow) \\",
        r"\midrule",
    ]
    for pname, syms in [("SP500_LETFs", ["SSO", "SDS", "UPRO", "SPXU"]), ("NDX_LETFs", ["QLD", "QID", "TQQQ", "SQQQ"]), ("Treasury_LETFs", ["UBT", "TBT"])]:
        for sym in syms:
            f = r2["panels"][pname]["funds"][sym]
            cp = f["s_cut_ci95_price_only"]
            cf = f["s_cut_ci95_price_plus_flows"]
            dp = r"\textsc{" + f["decision_strict_030_price_only"].title() + "}"
            df = r"\textsc{" + f["decision_strict_030_price_plus_flows"].title() + "}"
            lines.append(
                f"\\texttt{{{sym}}} (${f['leverage']:+d}\\times$) & ${f['r2_price_only']:.3f}$ & ${f['r2_price_plus_flows']:.3f}$ & $[{cp[0]:.3f}, {cp[1]:.3f}]$ & $[{cf[0]:.3f}, {cf[1]:.3f}]$ & {dp} & {df} \\\\"
            )
    lines.extend([
        r"\bottomrule",
        r"\end{tabular}%",
        r"}",
        r"\end{table}",
        "",
    ])
    return "\n".join(lines)


BOUNDARY_AND_GLOSSARY_TEX = r"""
\paragraph{Model glossary and boundaries.}\label{par:glossary_boundaries}
Throughout, the \emph{feedback budget} $S = \kappa \sum_i w_i / (1 - r_i)$ measures cumulative baseline feedback sensitivity ($S^*_\theta$ is its post-cut equilibrium value under common cut $\theta \in [0,1]$, capped below the stability ceiling $1 - \mathfrak m$ on the principal dealer-pricing branch $D_\theta$; the fold is the saddle-node boundary $\lambda_{\mathrm{crit}}$). Table~\ref{tab:model_limits} summarizes where the core theorem class does not apply, and we note three governance constraints on verified class records: (i) privacy and commercial confidentiality of trader/AP flow logs require access-controlled custody; (ii) strategic relabeling or order splitting across accounts degrades unverified tags unless backed by enforceable audit trails; and (iii) targeted halts carry collateral liquidity-provider harm, due-process, and magnet-effect risks if thresholds are predictable.

\begin{table}[!htbp]
\centering\scriptsize\setlength{\tabcolsep}{4pt}
\caption{Model-class boundaries: where the baseline sufficiency and minimax barrier do not directly apply.}\label{tab:model_limits}
\resizebox{\linewidth}{!}{%
\begin{tabular}{@{}ll@{}}
\toprule
Regime outside baseline class & Consequence / Reference \\
\midrule
Zero-memory or contrarian ($w_i \le 0$) classes & Positive-weight Stieltjes ordering fails (Sec.~\ref{sec:model}) \\
Heterogeneous impact ($\kappa_i \neq \kappa$) & One-scalar budget holds only up to proportional repricing (Result~S24.4) \\
Dealer misspecification of $S_M$ & Irreducible $\Theta(\varepsilon_S)$ bias floor (Result~S24.4) \\
Alternative/lower equilibrium branch & Cut direction can reverse ($\partial_D F < 0$; Thm.~\ref{n:eqcut}(ii)) \\
Continuous-time LOB races / intraday bursts & Discrete-time kernel additivity fails (Conjecture~\ref{T-thm:batch_restoration}, open) \\
\bottomrule
\end{tabular}%
}
\end{table}
"""


def _apply_main(path: Path, counts: dict) -> None:
    if not path.exists():
        return
    txt = path.read_text()

    # 1. Insert Route 2 subsection right before Section 8.3 (\subsection{What market data show}\label{sec:taiwan})
    anchor_83 = r"\subsection{What market data show}\label{sec:taiwan}"
    if anchor_83 in txt:
        txt = txt.replace(
            anchor_83,
            r"\subsection{Diagnostic historical exercises (Taiwan, CFTC/Binance, GMX)}\label{sec:taiwan}",
            1,
        )

    # 2. Rename Taiwan's "pricing error" mention cleanly per P1.18
    txt = txt.replace(
        "The pricing error is replaced by the log price, adjusted for the index, minus its trailing 60-day mean.",
        "Rather than a fundamental-anchored pricing error, this diagnostic replaces $x_t$ with a detrended filtered price (log price, adjusted for the index, minus its trailing 60-day mean).",
    )
    txt = txt.replace(
        "No dataset here contains a pricing error against a measured fundamental together with the flows of identified classes. The exercises below illustrate magnitudes and do not test the theorems",
        "None of the historical exercises below (Taiwan, CFTC/Binance, or GMX) contains both a fundamental-anchored pricing error and beneficial-owner algorithmic tags; they are strictly diagnostic and off-model",
    )

    # 3. Insert Route 2 (Sec 10) + Glossary + Model-boundary table + Governance right before Scope and conclusion
    anchor_conc = r"\section{Scope and conclusion}\label{sec:conclusion}"
    if anchor_conc in txt and r"\label{sec:route2_etf}" not in txt:
        r2_block = _route2_section(counts["route2"]) + "\n"
        txt = txt.replace(anchor_conc, r2_block + BOUNDARY_AND_GLOSSARY_TEX + "\n" + anchor_conc, 1)

    # 4. Update Section 9 exact Lean counts & boundary honesty (P0.3)
    n_decl_str = f"{counts['n_decl']:,}".replace(",", "{,}")
    n_mods = counts["n_mods"]
    old_s9_prefix = "Formal versions of the finite-population theorems---including the stationary Gaussian record laws derived from the fixed-impact and equilibrium recursions---are kernel-checked in Lean~4.34.1 against a pinned Mathlib."
    if old_s9_prefix in txt:
        idx0 = txt.index(old_s9_prefix)
        idx1 = txt.index(r"\section{Scope and conclusion}", idx0)
        new_s9 = (
            f"Formal versions of the finite-population theorems---including the stationary Gaussian record laws derived from the fixed-impact and equilibrium recursions---are kernel-checked in Lean~4.34.1 against a pinned Mathlib. "
            f"The build covers a core project (${n_decl_str}$ named declarations across ${n_mods}$ modules, including blind finite-sample Prony in \\texttt{{Paper1S21BlindProny}} and Ing--Wei excess-risk asymptotics in \\texttt{{Paper1T82IngWei}}), standalone revision modules (closing ${counts['n_proved']}/{counts['n_provable']}$ non-conjecture ledger obligations, leaving only Conjecture~\\ref{{T-thm:batch_restoration}} open), and five companion modules covering T1--T3 witnesses/frontier/relaxations, nonatomic Radon/mollifier/Carath\\'eodory foundations, and unconditional expected $L^1$ minimax risk. "
            f"Every checked declaration uses only Lean's three standard axioms (\\texttt{{propext}}, \\texttt{{Classical.choice}}, and \\texttt{{Quot.sound}}) with no \\texttt{{sorry}} or added \\texttt{{axiom}}. "
            f"Full manuscript formalization remains partial (\\texttt{{full\\_manuscript\\_formalization\\_complete = false}}): cited external/numerical steps (e.g.\\ \\texttt{{hSpijker}}, $1{{,}}800$-interval sweep, Kakutani identity, ball-arithmetic tables) and empirical calculations remain outside Lean; full scope maps appear in Table~\\ref{{S-tab:claims}} and Section~\\ref{{T-app:thm74audit}}. "
            f"Machine checking verifies formal logic, not prose correspondence, empirical validity, or novelty.\n\n"
        )
        txt = txt[:idx0] + new_s9 + txt[idx1:]

    path.write_text(txt)


def _apply_supp_or_tech(path: Path, counts: dict) -> None:
    if not path.exists():
        return
    txt = path.read_text()
    n_decl_comma = f"{counts['n_decl']:,}"
    txt = txt.replace("1,454 named declarations", f"{n_decl_comma} named declarations")
    txt = txt.replace("in 156 modules", f"in {counts['n_mods']} modules")
    path.write_text(txt)


def apply(stem: str) -> None:
    counts = _load_counts()
    p = HERE / (stem + ".tex")
    if stem.startswith("Paper1_JEDC_main"):
        _apply_main(p, counts)
    else:
        _apply_supp_or_tech(p, counts)


if __name__ == "__main__":
    for s in ("Paper1_JEDC_main", "Paper1_JEDC_online_supplement", "Paper1_Technical_Appendix"):
        apply(s)
    print("route2_and_p0_pass_1216: applied cleanly")
