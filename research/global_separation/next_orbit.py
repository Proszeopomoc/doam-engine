from orbit_batch import *
old=L
L*=7
x+=old*((Y-x)*pow(old,-1,7)%7)
print('mid',L,x)
x+=L*(((20-x)//32)%2)
L*=2
assert x%64==20
P=sorted([d+1 for d in s.divisors(L) if d%4==0 and s.isprime(d+1) and d+1 not in (5,13) and M%(d+1)]+[d+1 for d in s.divisors(L) if d%4==2 and L%(d*(d+2))==0 and s.isprime(d+1) and M%(d+1)])
N=math.prod(P)
a,_=power(8,1,x,N)
b,c=power(-4,7,x,N)
Z=(-68*a-8*b+2*c)%N
print(L,x,len(P),sum(p>10**6 for p in P),max(P),math.gcd(N,Z-4),193 in P)
assert math.gcd(N,Z-4)==1 and math.gcd(N,M)==1
Path('exceptional_primes/lean_audit_20261216/NextNumbers.lean').write_text(f'import Batch\nnamespace NextOrbit\ndef ps : List Nat := {P}\ndef N : Nat := {N}\ndef Z : Nat := {Z}\nend NextOrbit\n')
