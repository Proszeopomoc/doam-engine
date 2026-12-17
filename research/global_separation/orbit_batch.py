import sympy as s,math
from pathlib import Path
L=3500640
x=3271924
for m,r in [(1002856,978420),(1002857,80108)]:
 g=math.gcd(m,L)
 x+=L*((r-x)//g*pow(L//g,-1,m//g)%(m//g))
 L=math.lcm(m,L)
def power(a,b,n,p):
 u,v=1,0
 while n:
  if n&1:u,v=(u*a-v*b)%p,(v*a+u*b)%p
  a,b=(a*a-b*b)%p,2*a*b%p
  n//=2
 return u,v
S=[d+1 for d in s.divisors(L) if d%4==0 and s.isprime(d+1) and d+1 not in (5,13)]
T=[d+1 for d in s.divisors(L) if d%4==2 and L%(d*(d+2))==0 and s.isprime(d+1)]
M=math.prod(S+T)
a,_=power(8,1,x,M)
b,c=power(-4,7,x,M)
R=(-68*a-8*b+2*c)%M
print(L,x,len(S),len(T),T,max(S),sum(p>10**6 for p in S+T),M.bit_length(),math.gcd(M,R-4),math.gcd(M,L))

Y=next(y for y in (R,R+M,R+2*M) if y%9==1)
assert math.gcd(3*M,Y-4)==3
out=Path('exceptional_primes/lean_audit_20261216/BatchNumbers.lean')
out.write_text('import Std\nnamespace Batch\n'+f'def factors : List Nat := {sorted(S+T)}\ndef M : Nat := {M}\ndef R : Nat := {R}\ndef Y : Nat := {Y}\nend Batch\n')
print(3500640*1002856//math.gcd(3500640,1002856),x%math.lcm(3500640,1002856))
