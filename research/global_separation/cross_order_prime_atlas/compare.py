import json,math,cmath
from pathlib import Path
from collections import Counter
D=json.load(open('pilot_100000.json')); rows=D['rows']; hard=set(D['hard6_separate_metric']); summary=[]
for k in range(1,11):
 a=[r for r in rows if r['order']==k]; full=Counter(p for r in a for p in r['period_nonlift']);partial=Counter(p for r in a for p,_ in r['root_nonlift']);summary.append(dict(order=k,full=dict(full),partial=dict(partial),hard_overlap=sorted(hard&partial.keys()),exposure=sum(r['good_count'] for r in a)))
Path('comparison.json').write_text(json.dumps(summary,indent=2)+'\n');print([(r['order'],sum(r['full'].values()),len(r['partial']),r['hard_overlap']) for r in summary])
s=['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="500"><rect width="900" height="500" fill="white"/><text x="50" y="25" font-size="18">Root nonlift events by order and prime (log scale)</text>']
for r in summary:
 y=40+42*r['order'];s.append(f'<text x="10" y="{y}">{r["order"]}</text>')
 for p,c in r['partial'].items():
  x=55+790*math.log10(int(p))/5;s.append(f'<circle cx="{x}" cy="{y}" r="{2+math.sqrt(c)}" fill="#287d90" opacity=".55"/>')
s.append('</svg>');Path('prime_order_atlas.svg').write_text(''.join(s))
