"""Third pass of 3 December 2026 (applied in build_short.py after improve_1203b.apply): results that were proved on
paper only and are now machine-checked, one block per Lean revision. Each block updates the claims register of the
Online Supplement, the full register of the Technical Appendix and the archive table, and, where the paper's proof
used an argument that Lean replaces, the proof text. Every replacement is counted; a wrong count stops the build.

Revision 61: Theorem 5.1(iv), stability for weights of both signs. For fixed distinct rates, a bound on S_M over the
interval of part (iv) bounds the total variation of the weights (the partial fractions 1/(D - r_i) are linearly
independent), so the bound of Revision 59 applies. The paper's proof said "by continuity of eigenvalues"; it now gives
this argument. The threshold depends on the rates, and the registers say so.

Revisions 62-67 (supplement results that were on paper only):
  62  Corollary S10.3 for the minimal counts.
  63  Lemma S7.2: the passive bound under non-Gaussian news, on the hard pair, for records whose initial state is
      common and observed. The lemma's last clause now says "from such records".
  64  Corollary S8.2(ii): the reduction from recovery to the pair test and the composed ratio, weights and rates.
  65  Theorem S8.4(ii): the unconstrained values. The statement had no condition; the values exist when Q is positive
      definite, so it now assumes the condition of Theorem S8.3(ii) and gives the explicit bound.
  66  Theorem S8.1: the maximizer, part (i) and the differentiable branch.
  67  Theorem S8.1(iii): finite inventory variance. The paper asserted that dVar(H_t)/d lambda diverges without
      showing that the derivative of Var(H_t) in D is nonzero at the fold; the statement is now conditional on that,
      and Lean proves the conditional statement for any function of D.
Theorem S5.3: its register row attributed the stationary-record limit theorems of Proposition S5.2 to the theorem,
which works from reset experiments and does not use them. The row now says so.
"""
from pathlib import Path

import improve_1203 as base

_sub = base._sub
_tt = base._tt


def rev61(supp, tech):
    who = 'rev61'
    # proof of Theorem 5.1(iv)
    supp = _sub(supp, r"Stability holds by continuity of eigenvalues from $M = 0$.",
                r"Stability: the state dynamics are Schur stable whenever $\kappa\sum_i|w_i/(D-r_i)|/(1-r_i)<1$. For "
                r"positive weights this holds at every solution with rates below $D$. For weights of both signs, merge "
                r"groups with equal rates; the functions $D\mapsto1/(D-r_i)$ are then linearly independent, so for "
                r"fixed rates $\sum_i|w_i|\le C\sup_{|D-1|\le\delta}|S_M(D)|\le C\epsilon$, and the bound holds for "
                r"small $\epsilon$. The threshold then depends on the rates.", 1, who)
    # claims register (supplement)
    supp = _sub(supp, r"Schur stability for positive weights with rates below $D$, and for signed weights of small total "
                r"variation & --- & stability in~(iv) for signed weights that are small only in the norm of that part\\",
                r"Schur stability for positive weights with rates below $D$, and in~(iv) for weights of any sign & "
                r"(iv), weights of both signs: distinct rates and a threshold for $\epsilon$ that depends on them & ---\\",
                1, who)
    # full register (Technical Appendix)
    tech = _sub(tech, r"and for signed weights of small total variation (" + _tt('inventory_schur_stable_of_abs')
                + r") & --- & stability in~(iv) for signed weights that are small only in the norm of that part "
                r"(continuity of eigenvalues)\\",
                r"and for signed weights of small total variation (" + _tt('inventory_schur_stable_of_abs')
                + r"); in~(iv), for weights of any sign with $|S_M|$ small on the interval ("
                + _tt('weights_bounded_by_SM') + r", " + _tt('inventory_schur_stable_small_signed')
                + r") & (iv), weights of both signs: distinct rates and a threshold that depends on them & ---\\",
                1, who)
    return supp, tech


def rev62(supp, tech):
    who = 'rev62'
    supp = _sub(supp, r"Cor.~\ref{n:sep} & the ratio bound, with both counts derived & small $\epsilon$ and recovery "
                r"fraction; deterministic estimators & the passage to minimal counts\\",
                r"Cor.~\ref{n:sep} & the ratio bound, with both counts derived, for every recovering count and for "
                r"the minimal counts & small $\epsilon$ and recovery fraction; deterministic estimators & ---\\",
                1, who)
    tech = _sub(tech, r"both input bounds, composed (Table~\ref{tab:claims_full}) & the passage to $N_{\rm cert}$\\",
                r"both input bounds, composed, for every recovering count and for the minimal counts "
                r"(Table~\ref{tab:claims_full}) & ---\\", 1, who)
    tech = _sub(tech, r"not composed) & $\epsilon^2\le8\sigma^2\|a\|_2^2\log(1/\alpha)$; recovery within $\phi W$ with "
                r"$\phi<(K-1)/4^{K-1}$; $\Delta\eta\le(1-c)/2$; an explicit certifying count; deterministic estimators "
                r"& the passage to the minimal counts\\",
                r"not composed); the bound for every count at which recovery is possible, and for the least such "
                r"count against the least certifying count (" + _tt('sep_every_recovery_count') + r", "
                + _tt('sep_minimal_counts') + r", " + _tt('sep_minimal_counts_ext')
                + r") & $\epsilon^2\le8\sigma^2\|a\|_2^2\log(1/\alpha)$; recovery within $\phi W$ with "
                r"$\phi<(K-1)/4^{K-1}$; $\Delta\eta\le(1-c)/2$; deterministic estimators; the least certifying count "
                r"taken over positive counts & ---\\", 1, who)
    return supp, tech


def rev63(supp, tech):
    who = 'rev63'
    supp = _sub(supp, r"so every passive lower bound proved here for Gaussian news holds for $f$ with the constant "
                r"multiplied by $2\sigma^2C_f$.",
                r"so every passive lower bound proved here for Gaussian news from such records holds for $f$ with the "
                r"constant multiplied by $2\sigma^2C_f$.", 1, who)
    tech = _sub(tech, _tt('lemma_S7_2_testing') + r") & the initial state fixed (conditioned on) & the transfer to "
                r"each specific passive bound\\",
                _tt('lemma_S7_2_testing') + r"); the passive bound that results for any two closed loops with the same "
                r"$(a,\kappa)$, in terms of the $\ell^1$ distance of their kernels, and the record length of order "
                r"$(\Delta\eta)^{-(4K-2)}$ on the hard pair (" + _tt('lemma_S7_2_passive') + r", "
                + _tt('nongauss_passive_closed_loop') + r", " + _tt('nongauss_passive_hard_pair_length')
                + r") & the initial state common and observed; stability index $|a|+|\kappa|\,\|k\|_1<1$; a "
                r"binomial-grid hard pair & the same transfer for the other passive bounds, each from its kernel "
                r"gap\\", 1, who)
    return supp, tech


def rev64(supp, tech):
    who = 'rev64'
    # Corollary S8.2(ii)
    tech = _sub(tech, r") & a binomial-grid hard pair; $\kappa^*$ known to the tagged estimators & the "
                r"stationary-record CLT of Prop.~\ref{S-prop:tagged}; in~(ii), the reduction from recovery to the pair "
                r"test, the composition of the bounds into the ratio and the matching upper bounds\\",
                r"); in~(ii) also the hard pair as two equilibria with the same primitives, the reduction from "
                r"recovery to the pair test and the composed ratio against the least tagged count, for weights and "
                r"for rates (" + _tt('hardPair_exists') + r", " + _tt('price_only_recovery_lower') + r", "
                + _tt('cor_eqdisclosure_ii_weights') + r", " + _tt('cor_eqdisclosure_ii_rates')
                + r") & a binomial-grid hard pair; $\kappa^*$ known to the tagged estimators; deterministic "
                r"estimators; tagged estimates from each group's first flows & the stationary-record CLT of "
                r"Prop.~\ref{S-prop:tagged}; in~(ii), the matching upper bounds on the ratio\\", 1, who)
    # Theorem S5.3: the stationary-record limit theorems belong to Proposition S5.2, which the theorem does not use
    supp = _sub(supp, r"$(\Delta\eta)^{-2}$ two-point lower bound & Gaussian noise on joint/reset records & "
                r"stationary-record mixing CLT (Prop.~\ref{prop:tagged})\\",
                r"$(\Delta\eta)^{-2}$ two-point lower bound; the price-only recovery bound & "
                r"Gaussian noise on joint/reset records; a binomial-grid hard pair & composing the bounds into the "
                r"ratio; the limit theorems of Prop.~\ref{prop:tagged} (not used here)\\", 1, who)
    tech = _sub(tech, r") & Gaussian noise on joint/reset records & stationary-record mixing CLT "
                r"(Prop.~\ref{S-prop:tagged})\\",
                r"); the price-only bound for every procedure that recovers the weights ("
                + _tt('price_only_recovery_lower') + r") & Gaussian noise on joint/reset records; a binomial-grid "
                r"hard pair & composing the upper bounds into the two-sided ratio; in Prop.~\ref{S-prop:tagged} (not "
                r"used by the theorem), the limit theorems for stationary records\\", 1, who)
    tech = _sub(tech, r"& stationary-record mixing CLT (Prop.~\ref{S-prop:tagged}; Table~\ref{S-tab:claims})\\",
                r"& composing the upper bounds into the two-sided ratio (Table~\ref{S-tab:claims})\\", 1, who)
    return supp, tech


def rev65(supp, tech):
    who = 'rev65'
    supp = _sub(supp, r"which is $O(|d|^3)$. The insider's values differ by $O(|d|^3)$.",
                r"which is $O(|d|^3)$. If both economies satisfy the condition of Theorem~\ref{thm:rents}(ii), with "
                r"kernel errors $\varepsilon_G$ and $\varepsilon_R$, the insider's values differ by at most "
                r"$8\Sigma_0T^2W|d|^3/\{(1-\rho)^4(1-\lambda\varepsilon_G)(1-\lambda\varepsilon_R)\}$.", 1, who)
    tech = _sub(tech, r"(ii) the price bound, and the values over schedules bounded by $B$;",
                r"(ii) the price bound, the values over schedules bounded by $B$, and the unconstrained values with "
                r"the optimal schedules and their bound;", 1, who)
    tech = _sub(tech, _tt('eqhalt_ii_value_sup') + r", ",
                _tt('eqhalt_ii_value_sup') + r", " + _tt('eqhalt_ii_unconstrained') + r", "
                + _tt('optimal_schedule_bounded') + r", ", 1, who)
    tech = _sub(tech, r"& (ii): $\lambda\|k-\hat k\|_1<1$; sup norms over dates; the insider's value given by the "
                r"formula of Theorem~\ref{S-thm:rents}(i) & (ii): that unconstrained optimal schedules exist and are "
                r"bounded uniformly in $d$\\",
                r"& (ii): $\lambda\|k-\hat k\|_1<1$ for the prices, and the condition of "
                r"Theorem~\ref{S-thm:rents}(ii) for the values; sup norms over dates & ---\\", 1, who)
    return supp, tech


def rev66_67(supp, tech):
    who = 'rev66_67'
    # statement of Theorem S8.1(iii) and the last step of its proof
    supp = _sub(supp, r"while sensitivities $d\kappa/d\lambda$, $dV/d\lambda$, and $d\Var(H_t)/d\lambda$ diverge as "
                r"$(\lambda_{\mathrm{crit}} - \lambda)^{-1/2} \to +\infty$ as $\lambda \uparrow \lambda_{\mathrm{crit}}$.",
                r"while the sensitivities $d\kappa/d\lambda$ and $dV/d\lambda$ diverge as "
                r"$(\lambda_{\mathrm{crit}} - \lambda)^{-1/2} \to +\infty$ as $\lambda \uparrow \lambda_{\mathrm{crit}}$, "
                r"and so does $|d\Var(H_t)/d\lambda|$ if $d\Var(H_t)/dD$ exists near $D_{\mathrm{crit}}$ and is "
                r"continuous and nonzero there.", 1, who)
    supp = _sub(supp, r"and $d\kappa/d\lambda, dV/d\lambda, d\Var(H_t)/d\lambda \asymp (\lambda_{\mathrm{crit}} - "
                r"\lambda)^{-1/2} \to +\infty$.",
                r"and $d\kappa/d\lambda, dV/d\lambda \asymp (\lambda_{\mathrm{crit}} - \lambda)^{-1/2} \to +\infty$; "
                r"the conditional claim follows by the chain rule.", 1, who)
    # claims register (supplement)
    # (the phrase on the square-root asymptotics is dropped: "the asymptotics of (ii)--(iii)" already says it)
    supp = _sub(supp, r", and $\sqrt{\lambda_{\mathrm{crit}}-\lambda}$ fold asymptotics; the Taylor step at the fold "
                r"and the asymptotics of (ii)--(iii) & $D_{\mathrm{crit}}$ a "
                r"maximizer; a differentiable branch & existence in (i) and of the branch; $\Var(H_t)$ and its "
                r"derivative\\",
                r"; the Taylor step at the fold and the asymptotics of (ii)--(iii); the maximizer, part~(i) and "
                r"the branch; $\Var(H_t)<\infty$ & (iii): "
                r"$\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, $h$ the inventory response to a noise trade & ---\\",
                1, who)
    # full register and the table of new results (Technical Appendix)
    tech = _sub(tech, _tt('thm_S8_1_ii_iii') + r") & $D_{\mathrm{crit}}$ maximizes $(1-D)/(\kappa_-S_M)$; a "
                r"differentiable branch & the existence claims of (i), of an interior maximizer and of the branch "
                r"(implicit function theorem); $\Var(H_t)$ and its derivative\\",
                _tt('thm_S8_1_ii_iii') + r"); the interior maximizer $D_{\mathrm{crit}}$, part~(i) with stability, and "
                r"a differentiable branch through every point near the fold (" + _tt('fragPsi_maximizer') + r", "
                + _tt('thm_S8_1_i') + r", " + _tt('thm_S8_1_branch') + r", " + _tt('thm_S8_1_branch_asymptotics')
                + r"); in~(iii), $\Var(H_t)<\infty$ at the threshold and below it, and the rate "
                r"$(\lambda_{\mathrm{crit}}-\lambda)^{-1/2}$ for any function of $D$ with continuous nonzero "
                r"derivative at $D_{\mathrm{crit}}$ (" + _tt('thm_S8_1_variance_finite_at_fold') + r", "
                + _tt('thm_S8_1_variance_finite_below') + r", " + _tt('fold_sensitivity_of_deriv_ne_zero')
                + r") & (iii): $\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, with $h$ the response of inventory to a noise "
                r"trade & ---\\", 1, who)
    tech = _sub(tech, r"the quadratic bounds at the fold from $F_{DD}>0$ and the asymptotics of (ii)--(iii) "
                r"(Table~\ref{tab:claims_full}) & the existence claims of (i), of an interior maximizer and of the "
                r"branch; $\Var(H_t)$ and its derivative\\",
                r"the quadratic bounds at the fold from $F_{DD}>0$, the asymptotics of (ii)--(iii), the maximizer, "
                r"part~(i), the branch and $\Var(H_t)<\infty$ (Table~\ref{tab:claims_full}) & ---\\", 1, who)
    return supp, tech


MAPPING_OLD = (r"each with a correspondence note) & stability in Theorem~5.1(iv) for signed weights that are small only "
               r"in the norm of that part\\")
MAPPING_NEW = r"each with a correspondence note) & ---\\"
MAPPING_ROW = (
    r"""Revision 61 & Theorem~5.1(iv): Schur stability for weights of any sign, for fixed distinct rates and $|S_M|$ """
    r"""small on the interval of that part (\nolinkurl{PublicationRevision61.lean}, with a correspondence note) & ---\\""")


MAPPING_OLD_51 = (r"each with a correspondence note) & the existence claims of Theorem S8.1(i) and "
                  r"$\mathrm{Var}(H_t)$; the stationary-record CLT behind Corollary S8.2 and the composition of its "
                  r"part (ii); the unconstrained values in Theorem S8.4(ii); the passage to minimal counts in "
                  r"Corollary S10.3\\")
MAPPING_NEW_51 = (r"each with a correspondence note) & the limit theorems for stationary records in Proposition "
                  r"S5.2; the matching upper bounds in Corollary S8.2(ii)\\")
MAPPING_ROW_62 = (
    r"""Revisions 62--67 (3 December 2026) & Corollary S10.3 for the minimal counts (62); Lemma S7.2, the passive """
    r"""bound under non-Gaussian news on the hard pair (63); Corollary S8.2(ii), the reduction from recovery to the """
    r"""pair test and the composed ratio, for weights and rates (64); Theorem S8.4(ii), the unconstrained values and """
    r"""optimal schedules (65); Theorem S8.1, the maximizer, part (i) and the differentiable branch (66), and finite """
    r"""inventory variance (67) (\nolinkurl{PublicationRevision62.lean}--\nolinkurl{PublicationRevision67.lean}, """
    r"""each with a correspondence note) & in Lemma S7.2, the same transfer for the other passive bounds\\""")


def mapping_table():
    """The archive table lean_mapping_table.tex (rewritten on every build by the earlier passes)."""
    p = Path(__file__).with_name('lean_mapping_table.tex')
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if (t.count(MAPPING_OLD) != 1 or t.count(MAPPING_OLD_51) != 1 or 'Revision 61' in t or 'Revisions 62' in t
            or t.count(end) != 1):
        raise SystemExit('lean_1203c [mapping_table]: unexpected state of lean_mapping_table.tex')
    t = t.replace(MAPPING_OLD, MAPPING_NEW).replace(MAPPING_OLD_51, MAPPING_NEW_51)
    p.write_text(t.replace(end, MAPPING_ROW + '\n' + MAPPING_ROW_62 + '\n' + end))


def apply(main, supp, tech):
    supp, tech = rev61(supp, tech)
    for block in (rev62, rev63, rev64, rev65, rev66_67):
        supp, tech = block(supp, tech)
    mapping_table()
    return main, supp, tech
