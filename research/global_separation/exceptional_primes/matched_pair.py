import json
from pathlib import Path
from math import gcd
from sympy import n_order
D=json.load(open('population.json'));out=[]
for r in D['results']:
 if r['p'] not in (33547,34843):continue
 p,t,j=r['p'],r['period'],r['j'];out.append(dict(p=p,mod48=p%48,pminus1=r['pminus1'],pplus1=r['pplus1'],angular_orders=r['angular_orders'],scale_order=int(n_order(pow(65,24,p),p)),phase=j%t,period=t,phase_gcd=gcd(j,t),normalized_phase=(j%t)/t,normalized_digits=[x/p for x in r['digits']],carries=[x['carry'] for x in r['depth']],Fdigits=r['Fdigits']))
assert len(out)==2
Path('matched_pair.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
