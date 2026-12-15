import json, math
from fractions import Fraction as Q
from pathlib import Path
D=json.load(open('population.json'));out=[]
for r in D['results']:
 p=r['p']; a=r['digits']; b=a if r['carry']==1 else [p-v for v in a];assert sum(b)==p
 x,y,z=[Q(v,p) for v in b];R=sum((v-Q(1,3))**2 for v in (x,y,z));S=x*y+y*z+z*x;P=x*y*z;assert R==Q(2,3)-2*S
 assert math.gcd(p,math.gcd(*b[:2]))==1
 out.append(dict(p=p,carry=r['carry'],folded=b,R2=str(R),radius=math.sqrt(float(R)),S=str(S),product=str(P),phase_fraction=str(Q(r['j']%r['period'],r['period'])),angle=math.atan2(float(y-z)/math.sqrt(2),float(2*x-y-z)/math.sqrt(6))))
Path('inverse_geometry.json').write_text(json.dumps(out,indent=2)+'\n');print([(r['p'],round(r['radius'],6)) for r in out]);print('distinct exact radii',len(set(r['R2'] for r in out)))
s=['<svg xmlns="http://www.w3.org/2000/svg" width="640" height="560" viewBox="0 0 640 560"><rect width="640" height="560" fill="white"/><path d="M320 30 L50 510 H590 Z" fill="#eef2f6" stroke="#555"/><circle cx="320" cy="350" r="5" fill="red"/>']
for r in out:
 a,b,c=r['folded'];p=r['p'];x=(320*a+50*b+590*c)/p;y=(30*a+510*(b+c))/p;s.append(f'<circle cx="{x}" cy="{y}" r="5" fill="#087f5b"/><text x="{x+7}" y="{y-7}" font-size="13">{p}</text>')
s.append('</svg>');Path('folded_geometry.svg').write_text(''.join(s))
