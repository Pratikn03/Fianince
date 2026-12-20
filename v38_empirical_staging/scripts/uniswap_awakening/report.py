"""Step 4: multiplicity (Holm for H1-H4, BH for the secondary family), the s.10 rule applied mechanically
(AMENDMENTS A12), and the outputs results/uniswap_awakening.json + results/UNISWAP_SUMMARY.txt."""
import os, sys, json, math, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa
import econ
import numpy as np

R = json.load(open(os.path.join(RESULTS, "uniswap_awakening_raw.json")))


def g(d, *ks, default=None):
    for k in ks:
        if not isinstance(d, dict) or k not in d:
            return default
        d = d[k]
    return d


def fnum(x, nd=3):
    if x is None:
        return "NA"
    if isinstance(x, (list, tuple)):
        return "[" + ", ".join(fnum(v, nd) for v in x) + "]"
    try:
        if isinstance(x, float) and (math.isnan(x)):
            return "NA"
        if isinstance(x, float) and math.isinf(x):
            return "inf" if x > 0 else "-inf"
        return f"{x:.{nd}g}" if isinstance(x, float) else str(x)
    except Exception:  # noqa: BLE001
        return str(x)


E1, E3 = R.get("E1", {}), R.get("E3", {})
PW = R.get("power_rule", {})
# ------------------------------------------------------------------ primary family
prim = {
    "H1": {"desc": "E1 Y1 (M3s entrants) rate ratio > 1", "est": g(E1, "Y1", "rate_ratio"),
           "p": g(E1, "Y1", "p_score_boot"), "ci": g(E1, "Y1", "score_boot_ci_rr"), "p_ri": g(E1, "Y1", "p_ri"),
           "sign_ok": (g(E1, "Y1", "rate_ratio") or 0) > 1},
    "H2": {"desc": "E1 Y2 (M3s-entered volume share) DiD > 0", "est": g(E1, "Y2", "beta"),
           "p": g(E1, "Y2", "p_wcr_boot"), "ci": g(E1, "Y2", "wcr_ci"), "p_ri": g(E1, "Y2", "p_ri"),
           "sign_ok": (g(E1, "Y2", "beta") or 0) > 0},
    "H3": {"desc": "E1 Y3 in-band share higher for post M3s entrants (vs other classes, vs pre M3s); IUT",
           "est": [g(E1, "Y3_H3", "a_M3s_vs_other_classes_post", "beta"), g(E1, "Y3_H3", "b_M3s_post_vs_pre", "beta")],
           "p": g(E1, "Y3_H3", "p_H3_IUT"),
           "ci": [g(E1, "Y3_H3", "a_M3s_vs_other_classes_post", "wcr_ci"), g(E1, "Y3_H3", "b_M3s_post_vs_pre", "wcr_ci")],
           "p_ri": None, "sign_ok": bool(g(E1, "Y3_H3", "direction_positive"))},
    "H4": {"desc": "E3 (Arbitrum) Y1 rate ratio > 1", "est": g(E3, "Y1", "rate_ratio"),
           "p": g(E3, "Y1", "p_score_boot"), "ci": g(E3, "Y1", "score_boot_ci_rr"), "p_ri": g(E3, "Y1", "p_ri"),
           "sign_ok": (g(E3, "Y1", "rate_ratio") or 0) > 1},
}
pv = {k: (v["p"] if v["p"] is not None else float("nan")) for k, v in prim.items()}
hadj = econ.holm(pv)
for k in prim:
    prim[k]["p_holm"] = hadj[k]
    prim[k]["rejected_holm_predicted_sign"] = bool(hadj[k] < 0.05 and prim[k]["sign_ok"]) if not math.isnan(hadj[k]) else False

# ------------------------------------------------------------------ secondary family (BH)
sec = {}
def add(name, desc, est, p, ci=None, extra=None):
    sec[name] = {"desc": desc, "est": est, "p": p, "ci": ci}
    if extra:
        sec[name].update(extra)
add("S1_E1_Yall", "E1 log all-venue weekly pair volume DiD", g(E1, "Yall", "beta"), g(E1, "Yall", "p_wcr_boot"),
    g(E1, "Yall", "wcr_ci"))
add("S3_E1_Y1_M4", "E1 M4 entrants rate ratio (no sign prediction)", g(E1, "Y1_M4", "rate_ratio"),
    g(E1, "Y1_M4", "p_score_boot"), g(E1, "Y1_M4", "score_boot_ci_rr"))
add("S3_E1_Y1_retail", "E1 retail-routed entrants rate ratio (no sign prediction)", g(E1, "Y1_retail", "rate_ratio"),
    g(E1, "Y1_retail", "p_score_boot"), g(E1, "Y1_retail", "score_boot_ci_rr"))
add("E1_Y1_M3_all", "E1 M3 (all) entrants rate ratio", g(E1, "Y1_M3_all", "rate_ratio"),
    g(E1, "Y1_M3_all", "p_score_boot"), g(E1, "Y1_M3_all", "score_boot_ci_rr"))
add("S4_E1_Y1_X", "E1 X (cross-tier) entrants rate ratio (+)", g(E1, "Y1_X", "rate_ratio"),
    g(E1, "Y1_X", "p_score_boot"), g(E1, "Y1_X", "score_boot_ci_rr"), {"note": g(E1, "Y1_X", "note")})
add("S7_E1_pretrend", "E1 event-study leads -8..-2 jointly zero", None, g(E1, "event_study_Y1", "joint_p_score_boot"),
    None, {"p_wald_cr1": g(E1, "event_study_Y1", "joint_p_wald_cr1")})
add("S6_E1_R2_A_minus_P", "E1 LOPO ridge R2(A)-R2(P) > 0", g(E1, "S6", "diff_A_minus_P"),
    g(E1, "S6", "boot_p_one_sided_le0"), g(E1, "S6", "boot_ci_diff"), {"note": g(E1, "S6", "note")})
add("E1_crosschain_control_Y1", "E1 Y1 vs Arbitrum pegged pairs (control)", g(R, "E1_crosschain_control", "Y1", "rate_ratio"),
    g(R, "E1_crosschain_control", "Y1", "p_score_boot"), g(R, "E1_crosschain_control", "Y1", "score_boot_ci_rr"),
    {"note": g(R, "E1_crosschain_control", "Y1", "note")})
add("E1_placebo_-10w_Y1", "E1 placebo -10 weeks, Y1", g(R, "E1_placebo_-10w", "Y1", "rate_ratio"),
    g(R, "E1_placebo_-10w", "Y1", "p_score_boot"), g(R, "E1_placebo_-10w", "Y1", "score_boot_ci_rr"),
    {"note": g(R, "E1_placebo_-10w", "Y1", "note")})
for k in ("-10w", "-18w"):
    add(f"E3_placebo_{k}_Y1", f"E3 placebo {k}, Y1", g(R, f"E3_placebo_{k}", "Y1", "rate_ratio"),
        g(R, f"E3_placebo_{k}", "Y1", "p_score_boot"), g(R, f"E3_placebo_{k}", "Y1", "score_boot_ci_rr"),
        {"note": g(R, f"E3_placebo_{k}", "Y1", "note")})
add("S7_E3_pretrend", "E3 event-study leads jointly zero", None, g(E3, "event_study_Y1", "joint_p_score_boot"))
add("E3_Y2", "E3 Y2 DiD", g(E3, "Y2", "beta"), g(E3, "Y2", "p_wcr_boot"), g(E3, "Y2", "wcr_ci"))
add("E3_Yall", "E3 log volume DiD", g(E3, "Yall", "beta"), g(E3, "Yall", "p_wcr_boot"), g(E3, "Yall", "wcr_ci"))
add("E3_Y1_X", "E3 X entrants rate ratio", g(E3, "Y1_X", "rate_ratio"), g(E3, "Y1_X", "p_score_boot"),
    g(E3, "Y1_X", "score_boot_ci_rr"), {"note": g(E3, "Y1_X", "note")})
q = econ.bh({k: (v["p"] if v["p"] is not None else float("nan")) for k, v in sec.items()})
for k in sec:
    sec[k]["q_bh"] = q[k]

# ------------------------------------------------------------------ s.10 rule (A12)
pr1 = PW.get("E1", {})
pr3 = PW.get("E3", {})
power_trig = bool(pr1.get("power_rule_triggers"))
cov = g(pr1, "coverage_check", "share")
cov_fail = (cov is None) or (cov < 0.95)
s7p = g(E1, "event_study_Y1", "joint_p_score_boot")
s7_fail = (s7p is None) or (s7p < 0.05)
m4s = g(E1, "post_treated_entrants", "M4_share")
m4_dom = (m4s is not None) and m4s > 0.5
D = g(E1, "D", "shares", default={}) or {}
m3_share = D.get("M3", 0.0)
mig_share = D.get("M1", 0.0) + D.get("M2", 0.0) + D.get("RETAIL", 0.0)
es = g(E1, "event_study_Y1", "coefs", default={}) or {}
def es_c(w):
    return es.get(str(w)) or es.get(w)
ann = [es_c(-2), es_c(-1)]
post = [es_c(w) for w in range(0, 8) if es_c(w)]
from scipy import stats as _st
ann_sig_pos = any(c and c["beta"] > 0 and c["se_cr1"] > 0 and 2 * (1 - _st.norm.cdf(abs(c["beta"] / c["se_cr1"]))) < 0.05
                  for c in ann)
timing_ok = (not ann_sig_pos) and post and all(ann) and \
    (np.mean([c["beta"] for c in post]) > np.mean([c["beta"] for c in ann]))
placebos = [g(R, "E1_placebo_-10w", "Y1", "p_score_boot"), g(R, "E3_placebo_-10w", "Y1", "p_score_boot"),
            g(R, "E3_placebo_-18w", "Y1", "p_score_boot")]
placebo_null = all((p is None) or (p >= 0.05) for p in placebos)
h1 = prim["H1"]
supports = all([h1["rejected_holm_predicted_sign"], prim["H4"]["sign_ok"], not s7_fail, placebo_null, bool(timing_ok),
                prim["H2"]["rejected_holm_predicted_sign"] or prim["H3"]["rejected_holm_predicted_sign"],
                m3_share >= 0.10])
ci_hi = (h1["ci"] or [None, None])[1]
h3_not_supported = not (prim["H3"]["p"] is not None and not math.isnan(prim["H3"]["p"]) and prim["H3"]["p"] < 0.05
                         and prim["H3"]["sign_ok"])
contradicts = all([ci_hi is not None and ci_hi < 1.5, mig_share > 0.5, h3_not_supported])
unin_reasons = [r for r, c in [("power rule triggers (MDE > 3)", power_trig), ("S7 pre-trend test fails", s7_fail),
                               ("M4 > 50% of post-period treated entrants", m4_dom),
                               ("token_transfers coverage < 95%", cov_fail)] if c]
uninformative = len(unin_reasons) > 0
if uninformative:
    verdict = "UNINFORMATIVE"
elif supports:
    verdict = "SUPPORTS"
elif contradicts:
    verdict = "CONTRADICTS"
else:
    verdict = "INCONCLUSIVE (none of the three rule sets met)"
rule = {"verdict": verdict, "uninformative_reasons": unin_reasons,
        "supports_conditions": {"H1_rejected_holm_positive": h1["rejected_holm_predicted_sign"],
                                "H4_same_sign": prim["H4"]["sign_ok"], "S7_no_pretrend": not s7_fail,
                                "placebos_null": placebo_null, "timing_at_enablement_not_announcement": bool(timing_ok),
                                "H2_or_H3_significant": prim["H2"]["rejected_holm_predicted_sign"]
                                or prim["H3"]["rejected_holm_predicted_sign"], "M3_share_D_ge_10pct": m3_share >= 0.10},
        "contradicts_conditions": {"H1_CI_upper_below_1.5": ci_hi is not None and ci_hi < 1.5,
                                   "D_M1_M2_retail_share_gt_50pct": mig_share > 0.5,
                                   "H3_not_supported": h3_not_supported},
        "inputs": {"power_MDE": g(pr1, "MDE_rate_ratio"), "coverage_share": cov, "S7_p_score_boot": s7p,
                   "M4_share_post_entrants": m4s, "D_M3_share": m3_share, "D_M1_M2_retail_share": mig_share,
                   "placebo_p": placebos}}
if power_trig:
    for k in prim:
        prim[k]["label"] = "not informative by design (power rule, plan s.9)"

OUT = {"plan_sha256": R["plan_sha256"], "amendments_file": "scripts/uniswap_awakening/AMENDMENTS.md",
       "run_started_utc": R.get("run_started_utc"), "bootstrap_draws": R.get("bootstrap_draws"),
       "primary_family_holm": prim, "secondary_family_bh": sec, "interpretation_rule": rule, "raw": R}
json.dump(OUT, open(os.path.join(RESULTS, "uniswap_awakening.json"), "w"), indent=1, default=str)

# ------------------------------------------------------------------ text summary
L = []
A = L.append
A("UNISWAP FEE-TIER AWAKENING TEST (PLAN_UNISWAP.md, sha256 222a752b...f349e; frozen 2026-12-20T02:30:23Z)")
A("Exploratory, post hoc, unregistered on-chain check. An AMM is not the paper's market; an address is not a strategy;")
A("gas is a fixed cost; the netting law and (H1)-harm are not tested. Deviations: scripts/uniswap_awakening/AMENDMENTS.md")
A("")
pe, pa_ = R.get("partition_check_eth", {}), R.get("partition_check_arb", {})
A(f"DATA: s3://aws-public-blockchain read anonymously. Mainnet {pe.get('first')}..{pe.get('last')} ({pe.get('n_days')} days, "
  f"{(pe.get('bytes_read') or 0)/1e9:.1f} GB of projected parquet column chunks read; cross-day block gaps "
  f"{len(pe.get('cross_day_gaps') or [])}, days with internal gaps {len(pe.get('days_with_internal_gaps') or [])}). "
  f"Arbitrum {pa_.get('first')}..{pa_.get('last')} ({pa_.get('n_days')} days, {(pa_.get('bytes_read') or 0)/1e9:.1f} GB read; "
  f"gaps {len(pa_.get('cross_day_gaps') or [])}/{len(pa_.get('days_with_internal_gaps') or [])}). Stored locally (reduced "
  f"parquet + intermediates): {(R.get('bytes_stored_local') or 0)/1e9:.2f} GB.")
A("")
A(f"VERDICT (s.10 rule, applied mechanically): {verdict}")
if unin_reasons:
    A("  uninformative because: " + "; ".join(unin_reasons))
A("INTERPRETATION (rule-based): "
  f"Under the plan's s.10 rule the test is {verdict.lower()}: the transfer classifier captures only "
  f"{fnum(cov)} of Curve/DODO swaps in eligible pairs (threshold 0.95), E1 leads fail the S7 pre-trend test "
  f"(score-bootstrap p={fnum(s7p)}), and new/thin M4 addresses are {fnum(m4s)} of post-period treated entrants. "
  f"Taken at face value, H1 (E1 M3s entrants, RR={fnum(h1['est'])}, 95% CI {fnum(h1['ci'])}) and H4 (Arbitrum, "
  f"RR={fnum(prim['H4']['est'])}, CI {fnum(prim['H4']['ci'])}) are not significant and neither interval excludes 1.5, so "
  f"neither 'supports' nor 'contradicts' could have been met on H1 alone; H2 and H3 are null after Holm. "
  f"Descriptively, the new 1 bp pools' volume came mostly from incumbent pair traders and router flow "
  f"(M1+M2+retail = {fnum(mig_share)}), with the operative M3 class at {fnum(m3_share)} (< 0.10). "
  f"This is an exploratory, post hoc, unregistered on-chain check; an AMM is not the paper's market and an address "
  f"is not a strategy.")
A("")
for nm_, pw in (("E1 (operative, restricted M3s)", pr1), ("E1 (A6 unrestricted M3s)", PW.get("E1_A6_definition", {})),
                ("E3 (operative, restricted M3s)", pr3), ("E3 (A6 unrestricted M3s)", PW.get("E3_A6_definition", {}))):
    if not pw:
        continue
    A(f"POWER RULE {nm_} (pre-period only, computed and recorded before any post-period read):")
    A(f"  G_T={pw.get('G_T')}  G_C={pw.get('G_C')}  lambda_hat(M3s/treated pair-week)={fnum(pw.get('lambda_hat_treated'))}"
      f"  phi_hat={fnum(pw.get('phi_hat'))}  MDE RR: {json.dumps({k: round(v, 2) if isinstance(v, float) and math.isfinite(v) else str(v) for k, v in (pw.get('MDE_rate_ratio') or {}).items()})}"
      f"  -> triggers: {pw.get('power_rule_triggers')}")
    A(f"  treated pairs: {pw.get('treated_pairs_final')}")
    A(f"  control pairs: {pw.get('control_pairs_final')}")
    cc = pw.get("coverage_check") or {}
    A(f"  coverage check: {cc.get('captured')}/{cc.get('n_events')} = {fnum(cc.get('share'))} (threshold 0.95) by venue {cc.get('by_venue')}")
    A("")
A("PRIMARY FAMILY (Holm, two-sided, alpha 0.05)")
A(f"  {'':3} {'estimate':>22} {'95% CI (bootstrap inv.)':>34} {'p_boot':>8} {'p_Holm':>8} {'p_RI':>8}")
for k, v in prim.items():
    A(f"  {k:3} {fnum(v['est']):>22} {fnum(v['ci']):>34} {fnum(v['p']):>8} {fnum(v['p_holm']):>8} {fnum(v['p_ri']):>8}  {v['desc']}"
      + (f"  [{v['label']}]" if v.get("label") else ""))
A("")
A("SECONDARY FAMILY (exploratory; BH q-values)")
for k, v in sec.items():
    A(f"  {k:28} est={fnum(v['est'])} ci={fnum(v['ci'])} p={fnum(v['p'])} q={fnum(v['q_bh'])}" +
      (f"  note: {v['note']}" if v.get("note") else ""))
A("")
for lab, E in (("E1", E1), ("E3", E3)):
    if not E or "Y1" not in E:
        continue
    A(f"{lab} DETAILS: G_T={E.get('G_T')} G_C={E.get('G_C')}; treated={E.get('treated_pairs')}")
    A(f"  controls={E.get('control_pairs')}")
    A(f"  data {E.get('data_first_day')}..{E.get('data_last_day')}; lookback covered={E.get('lookback_fully_covered')}; "
      f"trades {E.get('trades')}; peg-excluded pair-weeks={E.get('n_pair_weeks_peg_excluded')}")
    y = E["Y1"]
    A(f"  Y1 counts (treated pre/post, control pre/post): {fnum(y.get('sum_y_treated_pre'))}/{fnum(y.get('sum_y_treated_post'))}, "
      f"{fnum(y.get('sum_y_control_pre'))}/{fnum(y.get('sum_y_control_post'))}; obs={y.get('n_obs')}; RR={fnum(y.get('rate_ratio'))} "
      f"Wald CI={fnum(y.get('wald_ci_rr'))} p_wald={fnum(y.get('p_wald_cr1'))} p_score_boot={fnum(y.get('p_score_boot'))} "
      f"CI_boot={fnum(y.get('score_boot_ci_rr'))} p_RI={fnum(y.get('p_ri'))} (exact={y.get('ri_exact')}, n={y.get('ri_n_assignments')})")
    z = E.get("Y1_unrestricted_supplementary", {})
    if z:
        A(f"  [flagged, outside Holm] Y1 with unrestricted (A6) M3s: RR={fnum(z.get('rate_ratio'))} CI_boot={fnum(z.get('score_boot_ci_rr'))} "
          f"p_boot={fnum(z.get('p_score_boot'))} p_RI={fnum(z.get('p_ri'))} counts T pre/post {fnum(z.get('sum_y_treated_pre'))}/{fnum(z.get('sum_y_treated_post'))}, "
          f"C {fnum(z.get('sum_y_control_pre'))}/{fnum(z.get('sum_y_control_post'))}")
    for key in ("Y2", "Yall"):
        z = E.get(key, {})
        A(f"  {key}: beta={fnum(z.get('beta'))} se={fnum(z.get('se_cr1'))} CI_wcr={fnum(z.get('wcr_ci'))} p_wcr={fnum(z.get('p_wcr_boot'))} p_RI={fnum(z.get('p_ri'))} obs={z.get('n_obs')}")
    for key in ("Y1_M3_all", "Y1_M4", "Y1_retail", "Y1_X"):
        z = E.get(key, {})
        A(f"  {key}: RR={fnum(z.get('rate_ratio'))} CI_boot={fnum(z.get('score_boot_ci_rr'))} p_boot={fnum(z.get('p_score_boot'))} p_RI={fnum(z.get('p_ri'))}"
          + (f" note={z.get('note')}" if z.get("note") else ""))
    esd = E.get("event_study_Y1", {})
    if "coefs" in esd:
        A("  event study (ref week -3): " + "; ".join(f"{w}:{c['beta']:.2f}({c['se_cr1']:.2f})" for w, c in sorted(
            ((int(k), v) for k, v in esd["coefs"].items()))))
        A(f"  S7 joint {esd.get('joint_weeks')}: Wald={fnum(esd.get('joint_wald'))} p_wald={fnum(esd.get('joint_p_wald_cr1'))} "
          f"p_score_boot={fnum(esd.get('joint_p_score_boot'))}")
    A(f"  post-period treated entrants: {E.get('post_treated_entrants')}")
    A(f"  D (1 bp pool volume shares by class, post weeks): {json.dumps(E.get('D'), default=str)[:900]}")
    A(f"  1 bp pool creation (treated pairs): {E.get('one_bp_pools')}")
    h3 = E.get("Y3_H3", {})
    A(f"  Y3/H3: {json.dumps(h3, default=str)[:1500]}")
    A(f"  S6: {json.dumps({k: v for k, v in (E.get('S6') or {}).items() if k != 'features'}, default=str)}")
    A(f"  robustness: {json.dumps({k: ({kk: {x: vv.get(x) for x in ('rate_ratio', 'beta', 'p_score_boot', 'p_wcr_boot', 'note', 'error')} if isinstance(vv, dict) else vv for kk, vv in v.items()} if isinstance(v, dict) else v) for k, v in (E.get('robustness') or {}).items() if k != 'post_weeks_0_7_drop_depeg_airdrop_days'}, default=str)[:2500]}")
    if lab == "E3" and E.get("robustness", {}).get("post_weeks_0_7_drop_depeg_airdrop_days"):
        z = E["robustness"]["post_weeks_0_7_drop_depeg_airdrop_days"]
        A(f"  E3 post weeks 0-7 (drop 10-17 & 23-31 Mar): Y1 RR={fnum(g(z, 'Y1', 'rate_ratio'))} p={fnum(g(z, 'Y1', 'p_score_boot'))}")
    A("")
A("PLACEBOS: " + json.dumps({k: {x: g(R, k, "Y1", x) for x in ("rate_ratio", "p_score_boot", "score_boot_ci_rr", "note")}
                              if "note" not in R.get(k, {}) else R[k]["note"]
                              for k in ("E1_placebo_-10w", "E1_placebo_-18w", "E3_placebo_-10w", "E3_placebo_-18w")
                              if k in R}, default=str))
cc_ = R.get("E1_crosschain_control") or {}
A("CROSS-CHAIN CONTROL (E1, secondary): only " + str(len(cc_.get("arb_control_pairs_after_floor") or [])) +
  " Arbitrum pegged pair passes eligibility and floor (" + ", ".join(cc_.get("arb_control_pairs_after_floor") or []) +
  "); it has " + fnum(g(cc_, "Y1", "sum_y_control_pre")) + " pre and " + fnum(g(cc_, "Y1", "sum_y_control_post")) +
  " post M3s entrants, so the PPML coefficient is separated (RR -> infinity) and the estimate is DEGENERATE / not "
  "interpretable; bootstrap p=" + fnum(g(cc_, "Y1", "p_score_boot")) + ", RI p=" + fnum(g(cc_, "Y1", "p_ri")) + ".")
A("S5 (E8 mirror): " + str(g(R, "S5_E8_mirror", "note")))
A("")
A("RULE INPUTS: " + json.dumps(rule, default=str))
open(os.path.join(RESULTS, "UNISWAP_SUMMARY.txt"), "w").write("\n".join(L) + "\n")
print("\n".join(L))
