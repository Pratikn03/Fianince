import pandas as pd
d=pd.read_csv('out/episode_estimates.csv');s=d[(d.sched)&d.clean&d.y.notna()];m=s[s.p=='MA'];print(m.y.mean(),m.y.std(),s.months.tolist() if 'months' in s else '')
e=pd.read_csv('work/episodes.csv',dtype=str);print(e[e.sched=='True'][['e','x','months','clean','n_ctl']])
