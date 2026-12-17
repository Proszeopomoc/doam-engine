from math import gcd,isqrt
def prime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))
def mul(a,b,p):return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def power(a,n,p):
 r=(1,0)
 while n:
  if n%2:r=mul(a,r,p)
  a=mul(a,a,p);n//=2
 return r
import json
from pathlib import Path
data=json.loads(Path('exceptional_primes/forced_support_replay.json').read_text())
R,L=int(data['R'],16),int(data['L'],16)
A,B=(8,1),(-4,7)
def f(x,p):
 a,b=power(A,x,p),power(B,x,p)
 return (4+68*a[0]+8*b[0]-2*b[1])%p
def factors(d):
 q=2
 while q*q<=d:
  while d%q==0:
   yield q
   d//=q
  q+=1
 if d>1:yield d
rows=[]
for p in range(1000001,1010000,4):
 if not prime(p):continue
 H=p-1
 assert L%H==0 and power(A,H,p)==power(B,H,p)==(1,0)
 d=H//gcd(H,240)
 x=R%H
 assert f(x,p)!=0 and gcd(x-4,H)==gcd(240,H)
 a,b=power(A,4,p),power(B,4,p)
 s,t=power(A,240,p),power(B,240,p)
 hits=[]
 for k in range(d):
  if (4+68*a[0]+8*b[0]-2*b[1])%p==0 and gcd(k,d)==1:
   y=(4+240*k)%H
   assert f(y,p)==0
   hits.append(y)
  a,b=mul(a,s,p),mul(b,t,p)
 m=1
 for q in factors(d):
  if all((y-x)%gcd(H,240*m) for y in hits):break
  m*=q
 assert all((y-x)%gcd(H,240*m) for y in hits)
 rows.append(dict(p=p,d=d,x=x,hits=hits,prefix=m,seven=bool(hits) and H%7==0 and all(y%7!=2 for y in hits)))
 if len(rows)==100:break
assert len(rows)==100
Path('phase_prefix.json').write_text(json.dumps(rows,indent=2))
print(sum(r['d'] for r in rows),[r for r in rows if r['hits']])
