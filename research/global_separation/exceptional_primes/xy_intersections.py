import json,itertools,math
from fractions import Fraction as Q
from pathlib import Path
D=json.load(open('inverse_geometry.json')); pts={r['p']:tuple(Q(v,r['p']) for v in r['folded'][:2]) for r in D}
def line(a,b):
 x,y=a;u,v=b;return (y-v,u-x,x*v-u*y)
def cross(l,m):
 a,b,c=l;d,e,f=m;g=a*e-b*d
 return None if not g else ((b*f-c*e)/g,(c*d-a*f)/g)
def prime(n):
 from sympy import isprime
 return bool(isprime(n))
train=list(pts)[:7];test=list(pts)[7:]; lines=[(pair,line(*(pts[p] for p in pair))) for pair in itertools.combinations(train,2)]; hits=[];inside=0;total=0;near=[]
for (ab,l),(cd,m) in itertools.combinations(lines,2):
 if set(ab)&set(cd):continue
 total+=1;r=cross(l,m)
 if r is None:continue
 x,y=r
 if min(x,y,1-x-y)<0:continue
 inside+=1;den=math.lcm(x.denominator,y.denominator);hits.append(dict(pairs=[ab,cd],x=str(x),y=str(y),denominator=den,prime=prime(den)))
 for p in test:
  u,v=pts[p];near.append((float((x-u)**2+(y-v)**2),p,ab,cd))
col=[(p,ab) for p in test for ab,l in lines if sum(a*b for a,b in zip(l,(*pts[p],1)))==0]
res=dict(train=train,holdout=test,total_disjoint=total,inside=inside,prime_denominators=[h for h in hits if h['prime']],exact_holdout_collinear=col,nearest=sorted(near)[:5],intersections=hits)
Path('xy_intersections.json').write_text(json.dumps(res,indent=2)+'\n');print({k:v for k,v in res.items() if k not in ('intersections','prime_denominators')});print('prime denominators',len(res['prime_denominators']))
