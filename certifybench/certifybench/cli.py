"""CLI entry point for CertifyBench v1.0."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict

from certifybench.tasks.b1_static_certification import run_b1
from certifybench.tasks.b2_adaptive_liquidity_fold import run_b2
from certifybench.tasks.b3_mechanism_leaderboard import run_b3
from certifybench.tasks.b4_structural_bridges import run_b4


DEFAULT_RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


def _render_latex_leaderboard(results: Dict[str, Any]) -> str:
    """Render a publication-ready LaTeX table for the CertifyBench v1.0 leaderboard."""
    b1 = results["tasks"]["B1"]["summary"]
    b2 = results["tasks"]["B2"]["summary"]
    b3_rows = results["tasks"]["B3"]["leaderboard"]
    b4 = results["tasks"]["B4"]["summary"]

    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{CertifyBench v1.0: Mechanism Leaderboard (Task B3) and Certification Summary (Tasks B1, B2, B4)}",
        r"\label{tab:certifybench_leaderboard}",
        r"\begin{tabular}{lrrrr}",
        r"\toprule",
        r"Policy (Task B3) & $\mathrm{Var}(\Delta p)$ & $\Delta \mathrm{Var}(\Delta p)$ (\%) & $\Lambda_{\mathrm{ret}}$ & $W_{2,\mathrm{end}}$ / PII (bits) \\",
        r"\midrule",
    ]
    for row in b3_rows:
        policy_tex = (
            row["policy"]
            .replace("Huber-L1", r"Huber-$L_1$")
            .replace("&", r"\&")
        )
        lines.append(
            f"{policy_tex} & {row['Var_dp']:.4f} & {row['Var_dp_pct_vs_baseline']:+.2f}\\% & "
            f"{row['Lambda_ret']:.4f} & {row['W_2_end']:.4f} / {row['PII_bits_disclosed']:.1f} \\\\"
        )

    lines.extend([
        r"\midrule",
        r"\multicolumn{5}{l}{\textbf{Suite Certification Checks (Seed = " + str(results["seed"]) + r")}} \\",
        r"\multicolumn{5}{l}{B1: $K=2,3$ Barrier Exponents $= "
        f"{b1['K2_empirical_exponent']:.2f}, {b1['K3_empirical_exponent']:.2f}$ "
        r"(Theory $-6, -10$); Fisher Collapse $= "
        f"{b1['fisher_collapse_min_x']:,.0f}$--${b1['fisher_collapse_max_x']:,.0f}\\times$" + r"} \\",
        r"\multicolumn{5}{l}{B2: $N_r=" + str(b2["N_r"]) + r"$ PDE Fold $T^* = "
        f"{b2['T_star_est']:.3f}$, Exponent $\\beta_\\Lambda = {b2['empirical_beta_Lambda']:.4f}$ "
        r"(Theory $2/3$); First VaR Breach $A_{\mathrm{eff}} = " + f"{b2['first_var_breach_A_eff']:.2f}$" + r"} \\",
        r"\multicolumn{5}{l}{B4: CAT Valid $=$ " + str(b4["cat_schema_valid"]) +
        f", ETF SSO/SDS Fisher $= {b4['sso_fisher_ratio']:,.0f}\\times / {b4['sds_fisher_ratio']:,.0f}\\times$, "
        f"GMX $\\hat{{a}} = {b4['gmx_a_hat']:.4f}$" + r"} \\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
        "",
    ])
    return "\n".join(lines)


def run_all(seed: int = 42, out_dir: Path = DEFAULT_RESULTS_DIR) -> Dict[str, Any]:
    """Run all CertifyBench v1.0 tasks (B1-B4) and write JSON + LaTeX outputs."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    b1 = run_b1(seed=seed)
    b2 = run_b2(seed=seed)
    b3 = run_b3(seed=seed)
    b4 = run_b4(seed=seed)

    all_passed = b1["passed"] and b2["passed"] and b3["passed"] and b4["passed"]
    results: Dict[str, Any] = {
        "benchmark": "CertifyBench",
        "version": "1.0.0",
        "seed": seed,
        "all_passed": bool(all_passed),
        "tasks": {
            "B1": b1,
            "B2": b2,
            "B3": b3,
            "B4": b4,
        },
    }

    json_path = out_dir / "certifybench_leaderboard.json"
    tex_path = out_dir / "certifybench_leaderboard.tex"
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    with open(tex_path, "w", encoding="utf-8") as f:
        f.write(_render_latex_leaderboard(results))

    return results


def _print_summary(results: Dict[str, Any], out_dir: Path) -> None:
    print(f"=== CertifyBench v{results['version']} (seed={results['seed']}) ===")
    print(f"All tasks passed: {results['all_passed']}")
    b1 = results["tasks"]["B1"]["summary"]
    b2 = results["tasks"]["B2"]["summary"]
    b3 = results["tasks"]["B3"]["leaderboard"]
    b4 = results["tasks"]["B4"]["summary"]

    print(
        f"[B1] PASSED={results['tasks']['B1']['passed']} | "
        f"K2 exp={b1['K2_empirical_exponent']:.3f} (theory -6), "
        f"K3 exp={b1['K3_empirical_exponent']:.3f} (theory -10) | "
        f"Spacing-free max rel err={b1['max_spacing_free_Lambda_rel_err']:.2e} | "
        f"Fisher collapse={b1['fisher_collapse_min_x']:,.0f}x-{b1['fisher_collapse_max_x']:,.0f}x"
    )
    print(
        f"[B2] PASSED={results['tasks']['B2']['passed']} | "
        f"N_r={b2['N_r']} PDE T*={b2['T_star_est']:.4f}, "
        f"beta_Lambda={b2['empirical_beta_Lambda']:.4f} (theory 0.6667) | "
        f"Kalman K*={b2['kalman_K_star']:.4f} | First VaR breach A_eff={b2['first_var_breach_A_eff']:.2f}"
    )
    print(f"[B3] PASSED={results['tasks']['B3']['passed']} | Mechanism Leaderboard:")
    for row in b3:
        print(
            f"     - {row['policy']:<50s} | Var(dp)={row['Var_dp']:.4f} ({row['Var_dp_pct_vs_baseline']:+.2f}%) | "
            f"Lambda_ret={row['Lambda_ret']:.4f} | W_2_end={row['W_2_end']:.4f} | PII_bits={row['PII_bits_disclosed']:.1f}"
        )
    print(
        f"[B4] PASSED={results['tasks']['B4']['passed']} | "
        f"CAT valid={b4['cat_schema_valid']} (err_a={b4['cat_abs_err_a']:.4f}) | "
        f"ETF ({b4['etf_source']}) SSO={b4['sso_fisher_ratio']:,.0f}x, SDS={b4['sds_fisher_ratio']:,.0f}x | "
        f"GMX a_hat={b4['gmx_a_hat']:.4f}, kappa_hat={b4['gmx_kappa_hat']:.4f}"
    )
    print(f"Saved JSON: {out_dir / 'certifybench_leaderboard.json'}")
    print(f"Saved TeX : {out_dir / 'certifybench_leaderboard.tex'}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="certifybench", description="CertifyBench v1.0 CLI")
    sub = parser.add_subparsers(dest="command", required=True)
    run_p = sub.add_parser("run", help="Run CertifyBench tasks")
    run_p.add_argument("--all", action="store_true", help="Run all tasks B1-B4")
    run_p.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed")
    run_p.add_argument("--out-dir", type=Path, default=DEFAULT_RESULTS_DIR, help="Output directory")

    args = parser.parse_args(argv)
    if args.command == "run":
        results = run_all(seed=args.seed, out_dir=args.out_dir)
        _print_summary(results, args.out_dir)
        return 0 if results["all_passed"] else 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
