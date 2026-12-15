import sys,json,csv
from pathlib import Path
from math import gcd
from sympy import factorint
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent))
from exceptional_three_gap import gp,readout
from angular_fermat import normone_base,CA,CB
source=json.loads((here.parent/'witt_population_search.json').read_text()); rows=[]
for r in source['results']:
 p,t,j=r['p'],r['period'],r['j']; m=p**24; e=(j%t)*p**46
 a=gp(normone_base((8,1),m),e,m);b=gp(normone_base((-4,7),m),e,m)
 x=(CA[0]*a[0]-CA[1]*a[1])*pow(2,-1,m)%m;y=(CB[0]*b[0]-CB[1]*b[1])*pow(2,-1,m)%m
 tau=lambda z:pow(z%p,p**23,m)
 v=[(x-tau(x))%m,(y-tau(y))%m,(tau(x)+tau(y)-tau(x+y))%m];carry=0;depth=[]
 for k in range(1,24):
  digits=[z//p**k%p for z in v];s=sum(digits)+carry;carry=s//p;depth.append(dict(k=k,digits=digits,residue=s%p,carry=carry))
 assert depth[0]['digits']==r['digits'] and depth[0]['carry']==r['carry']
 F=(pow((x+y)%m,p-1,m)-1)%m;assert F%p**2==0 and F%p**3!=0
 for k in range(3,24):
  q=p**k;j+=t*q*(-(readout(j,p*q)//q)*pow(48*t,-1,p)%p);assert readout(j,p*q)==0
 def order(z,bound):
  for q in factorint(bound):
   while bound%q==0 and gp(z,bound//q,p)==(1,0):bound//=q
  return bound
 bound=p+1 if p%4==3 else p-1
 rows.append(dict(**r,mod12=p%12,pminus1=factorint(p-1),pplus1=factorint(p+1),angular_orders=[order(gp(normone_base(z,p),r['j']%t,p),bound) for z in [(8,1),(-4,7)]],depth=depth,Fdigits=[F//p**k%p for k in range(24)],lift24=j))
(here/'population.json').write_text(json.dumps(dict(last_prime=source['last_prime'],results=rows),indent=2)+'\n')
with (here/'population.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','carry','mod12','x/p','y/p','c/p','angular_order1','angular_order2']);w.writerows([[r['p'],r['carry'],r['mod12'],*[v/r['p'] for v in r['digits']],*r['angular_orders']] for r in rows])
s=['<svg xmlns="http://www.w3.org/2000/svg" width="640" height="580" viewBox="0 0 640 580"><rect width="640" height="580" fill="white"/><text x="40" y="30" font-size="20">Normalized orbital defects</text><rect x="60" y="50" width="480" height="480" fill="#eef2f6"/><path d="M60 50 H540 V530 Z" fill="#d5eee4"/><path d="M60 50 L540 530" stroke="#555" stroke-dasharray="5 5"/>']
for r in rows:
 x=60+480*r['digits'][0]/r['p'];y=530-480*r['digits'][1]/r['p'];c='#087f5b' if r['carry']==2 else '#c2410c';s.append(f'<circle cx="{x}" cy="{y}" r="5" fill="{c}"/><text x="{x+7}" y="{y-7}" font-size="13">{r["p"]}</text>')
s.append('<text x="220" y="560">First orbit / p</text><text x="15" y="290" transform="rotate(-90 15 290)">Second orbit / p</text></svg>');(here/'geometry.svg').write_text(''.join(s));print('PASS',len(rows),'through',source['last_prime'])
