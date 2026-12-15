import json,math
from pathlib import Path
from sympy import primerange
# Independent quadratic norm-one controls; exact Gaussian arithmetic.
def mul(a,b,m):return ((a[0]*b[0]-a[1]*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m)
def power(a,n,m):
 b=(1,0)
 while n:
  if n&1:b=mul(b,a,m)
  a=mul(a,a,m);n//=2
 return b
rows=[]
for a in range(2,12):
 for b in (1,2):
  N=a*a+b*b;events=[];good=0
  for p in primerange(3,10001):
   if N%p==0:continue
   good+=1;m=p*p;z=mul((a,b),(a,b),m);z=tuple(v*pow(N,-1,m)%m for v in z);T=p-1 if p%4==1 else p+1
   assert power(z,T,p)==(1,0)
   if power(z,T,m)==(1,0):events.append(p)
  rows.append(dict(a=a,b=b,good=good,events=events))
Path('quadratic_controls.json').write_text(json.dumps(rows,indent=2)+'\n');print('quadratic controls',len(rows),'events',sum(len(r['events']) for r in rows));print([(r['a'],r['b'],r['events']) for r in rows if r['events']])
