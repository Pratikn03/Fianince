from pathlib import Path
import json
import matplotlib.pyplot as plt
p=Path(__file__).resolve().parents[1];d=json.loads((p/'validation/independent_results.json').read_text());z=[x['z'] for x in d['harmonic']];h=[x['separate'] for x in d['harmonic']];r=[x['repository'] for x in d['harmonic']]
fig,ax=plt.subplots(figsize=(6.5,3.1));ax.plot(z,h,'o-',label='Separate quadrature');ax.plot(z,r,'x',ms=9,label='Stored repository values');ax.set(xlabel='Post-cut root z (memory bound 0.7)',ylabel='Harmonic measure',title='Selected numerical reproduction');ax.legend();fig.tight_layout();fig.savefig(p/'figures/independent_harmonic.pdf');plt.close(fig)
fig,ax=plt.subplots(figsize=(6.5,2.5));vals=[21,2,1,3];labels=['Pass','Fail','Not run','Other'];ax.barh(labels,vals);ax.invert_yaxis();ax.set(xlabel='Recorded test count',title='Master revision plan: 27 recorded statuses',xlim=(0,24));
for i,v in enumerate(vals):ax.text(v+.2,i,str(v),va='center')
fig.tight_layout();fig.savefig(p/'figures/recorded_tests.pdf');plt.close(fig)
