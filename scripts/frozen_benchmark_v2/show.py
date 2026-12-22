import json,sys
from pathlib import Path
d=json.loads((Path(__file__).resolve().parent/"results.json").read_text())
def L(o): return f"{o['wakes']['0.01']}/{o['wakes']['0.05']}/{o['wakes']['0.1']} w={o['med_w']:.3f} pre={o['pre_max_w']:.3f} |dV|={o['abs_dvar']:.4f}[{o['abs_dvar_ci'][0]:.4f},{o['abs_dvar_ci'][1]:.4f}] dV={o['signed_dvar']:+.4f} +{o['n_dvar_positive']} dI={o['abs_diqr']:.4f}"
for k in('main_t4','endogenous_t5','endogenous_t4_50seeds'):
    print('##',k)
    for r,v in d[k].items():
        g=v['slow_unit_profit_A']
        print(f"{r:12s} VA={v['var_A']:.4f} IQR={v['iqr_A']:.4f} SD={v['sd_dx_A']:.4f} drop={v['fast_drop']:.3f} g={g['median']:+.4f} max{g['max']:+.4f} n+{g['n_positive']}",'alpha',v.get('alpha_median'))
        for l in('gradient','mwu','eps'): print('    ',l,L(v[l]),v[l].get('fisher_p_vs_none',''))
for k in('p_atom_sweep_t4','p_atom_sweep_t5'):
    print('##',k)
    for p,v in d[k].items():
        for t in v: print(p,t,L(v[t]),'share',round(v[t]['deadband_share'],4))
for k,v in d['copycat'].items():
    print('##',k)
    for c,o in v.items(): print(c,{a:(round(b,4) if isinstance(b,float) else b) for a,b in o.items() if a not in('breach_cp95',)})
print('## companion')
for r,v in d['companion_economy_20dec'].items(): print(r,round(v['var_A'],3),round(v['mean_fast_exposure'],2),{l:(v[l]['wakes'],round(v[l]['med_w'],3),round(v[l]['pre_max_w'],3),round(v[l]['signed_dvar'],4)) for l in('gradient','mwu','eps')})
