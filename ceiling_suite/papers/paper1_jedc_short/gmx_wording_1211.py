"""Pass of 11 December 2026: wording of the GMX v2 study (abstract, Section 8.4, conclusion) and one table figure.

Applied in build_short.py after jedc_revision_v2.apply. Section 8.4 calls the GMX v2 study unregistered and
exploratory; the edits below make the claims match that status. No result is added or removed.

1. Abstract and conclusion: the study "confirms" nothing; both places now say "is consistent with". The abstract keeps
   one descriptive comparison (out-of-sample AUROC of wallet records against price-based features, Section 8.4,
   item 4) in place of the p-value and the new-address share; two words are dropped to keep its length.
2. New addresses: 40.6% of the volume above 55x comes from 407 addresses first seen after the change
   (results file: post_gt55x_decomposition_all_14_treated/NEW_fresh_wallet). A new address may be a new trader, so
   the share is an upper bound on relabeling, not a measure of it. The text said it "directly quantif[ied]" churn.
3. Triple difference: the cohorts are defined by pre-shock leverage, and only wallets near the old cap are bound by
   it, so a contrast of this sign is partly expected by construction. The text now says so.
4. Horse race: the wallet features are the wallet's own pre-shock maximum and mean leverage
   (run_full_gmx_study.py, tag_cols), which are close to the outcome predicted. The text now says so.
5. Table 6, last row: the Diebold-Mariano statistic t = 9.99 (p = 8.3e-23) belongs to the adoption outcome, whose
   MSE reduction is 39.43% (results file: test5_oos_horse_race/within_wallet_5fold_cv/post_adopted_gt55x); the row
   printed 39.6%, the figure of another outcome (post_gt55, t = 7.80). The row now prints 39.4%, as the text does.
"""
STATS = {}

EDITS = [
    # 1. abstract and conclusion
    (r"Alongside a daily institutional-flow calibration, an exploratory wallet-tagged on-chain natural experiment "
     r"across all $17$ GMX~v2 markets ($130{,}072$ trades) "
     r"confirms concentrated cap-increase incidence ($p = 1.1\times 10^{-7}$), $40.6\%$ fresh-wallet churn, and an "
     r"aggregate-versus-identity forecast gap (AUROC $0.893$ vs.\ $0.551$).",
     r"Alongside an institutional-flow calibration, an exploratory, unregistered on-chain study of a leverage-cap "
     r"increase across $17$ GMX~v2 markets ($130{,}072$ trades) is consistent with the aggregate-versus-identity "
     r"division: wallet records predict which wallets adopt higher leverage better than price-based features (AUROC "
     r"$0.893$ vs.\ $0.551$).",
     'abstract'),
    (r"the GMX~v2 staggered leverage-cap study (which confirms concentrated cap-binding wallet incidence, $40.6\%$ "
     r"fresh-wallet churn,",
     r"the GMX~v2 staggered leverage-cap study (which is consistent with concentrated cap-binding wallet incidence, "
     r"shows a $40.6\%$ share of high-leverage volume from new addresses,",
     'conclusion'),
    # 2. new addresses
    (r"while permissionless address creation tests the low-cost relabeling mechanism of "
     r"Proposition~\ref{n:relabelmain}.",
     r"while permissionless address creation makes the low-cost relabeling of Proposition~\ref{n:relabelmain} "
     r"possible.",
     'relabeling, opening paragraph'),
    (r"while $407$ brand-new post-shock wallet addresses generate $40.6\%$ of all $>55\times$ volume---directly "
     r"quantifying permissionless address churn.",
     r"while $407$ wallet addresses first seen after the change generate $40.6\%$ of all $>55\times$ volume. A new "
     r"address may belong to a new trader or to an existing one, and the data cannot tell them apart, so this share "
     r"is an upper bound on relabeling, not a measure of it.",
     'new addresses, text'),
    (r"$407$ brand-new post-shock addresses quantify permissionless relabeling/churn (Prop.~\ref{n:relabelmain})",
     r"$407$ addresses first seen after the change; an upper bound on relabeling (Prop.~\ref{n:relabelmain}), not a "
     r"measure of it",
     'new addresses, table'),
    # 3. triple difference
    (r"while within-wallet liquidation incidence shows no differential $H\text{ vs.\ }L$ jump ($+2.7\text{ pp}$, "
     r"$p = 0.60$).",
     r"while within-wallet liquidation incidence shows no differential $H\text{ vs.\ }L$ jump ($+2.7\text{ pp}$, "
     r"$p = 0.60$). Because the cohorts are defined by pre-shock leverage, and only wallets already near the old cap "
     r"are bound by it, a contrast of this sign is partly expected by construction; the estimate measures how "
     r"concentrated the response is.",
     'triple difference'),
    # 4. horse race
    (r"(MSE cut $39.4\%$, wallet-clustered Diebold--Mariano $t = 9.99$, $p = 8.32\times 10^{-23}$).",
     r"(MSE cut $39.4\%$, wallet-clustered Diebold--Mariano $t = 9.99$, $p = 8.32\times 10^{-23}$). The wallet "
     r"record is the wallet's own pre-shock leverage, which is close to the outcome it predicts, so the gap measures "
     r"what a wallet's own history adds to price-based features in one venue and one event.",
     'horse race'),
    # 5. table figure
    (r"tagged cuts $>55\times$ MSE by $39.6\%$ (DM $t=9.99$",
     r"tagged cuts $>55\times$-adoption MSE by $39.4\%$ (DM $t=9.99$",
     'table, MSE figure'),
]


def main_text(t):
    for old, new, who in EDITS:
        c = t.count(old)
        if c != 1:
            raise SystemExit(f'gmx_wording_1211 [{who}]: expected 1 of {old[:80]!r}, found {c}')
        t = t.replace(old, new)
        STATS[who] = 1
    return t
