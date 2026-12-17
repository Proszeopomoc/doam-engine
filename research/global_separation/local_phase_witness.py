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
p,q=1000357,1473391
assert prime(p) and prime(q) and p<q
n=4+240*p*q
H=p-1
def test(x):
 a,b=power((8,1),x,p),power((-4,7),x,p)
 return (4+68*a[0]+8*b[0]-2*b[1])%p
assert gcd(n-4,H)==gcd(240,H) and test(n)==test(n%H)==0
data=json.loads(Path('exceptional_primes/forced_support_replay.json').read_text())
R,L=int(data['R'],16),int(data['L'],16)
assert L%H==0 and test(R%H)!=0
print(n%H,R%H,test(R%H),gcd(R-4,H))

d=H//gcd(H,240)
hits=[(4+240*k)%H for k in range(d) if gcd(k,d)==1 and test(4+240*k)==0]
print(hits)
assert hits==[488176]
assert power((8,1),48,7)==power((-4,7),48,7)==(1,0)
a,b=power((8,1),4,7),power((-4,7),4,7)
assert (-68*a[0]-8*b[0]+2*b[1])%7==2
assert H%7==0 and hits[0]%7==3
# Independent iteration over every phase, including nonunits
A,B=(8,1),(-4,7)
a,b=power(A,4,p),power(B,4,p)
s,t=power(A,240,p),power(B,240,p)
assert power(A,H,p)==power(B,H,p)==(1,0)
count=0
for k in range(d):
 if (4+240*k)%7==2:
  count+=1
  assert (4+68*a[0]+8*b[0]-2*b[1])%p
 a,b=mul(a,s,p),mul(b,t,p)
print(count)
