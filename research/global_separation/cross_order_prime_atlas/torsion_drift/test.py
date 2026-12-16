import json,time,collections
from pathlib import Path
from math import lcm,gcd
from sympy import Poly, symbols, factor_list, factorint
x=symbols('x')
def coeff(d):return [2] if d==1 else [1]*d
def mul(a,b,c,m):
 d=len(c);s=[0]*(2*d-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):s[i+j]=(s[i+j]+u*v)%m
 for i in range(2*d-2,d-1,-1):
  for j,v in enumerate(c):s[i-d+j]=(s[i-d+j]+s[i]*v)%m
 return tuple(s[:d])
def pp(n,c,m):
 d=len(c);a=(c[0]%m,) if d==1 else (0,1)+(0,)*(d-2);r=(1,)+(0,)*(d-1)
 while n:
  if n&1:r=mul(r,a,c,m)
  a=mul(a,a,c,m);n//=2
 return r
def value(n,c,m):return pp(n,c,m)[-1]
def direct(N,c):
 d=len(c);v=[0]*(d-1)+[1]
 for _ in range(N):v=v[1:]+[sum(a*b for a,b in zip(c,v))]
 return v[0]
def period(c,p):
 d=len(c);P=Poly(x**d-sum(v*x**i for i,v in enumerate(c)),x,modulus=p);fs=factor_list(P)[1]
 if any(e!=1 for f,e in fs) or c[0]%p==0:return None
 T=lcm(*(p**f.degree()-1 for f,e in fs));one=(1,)+(0,)*(d-1);assert pp(T,c,p)==one
 for q in factorint(T):
  while T%q==0 and pp(T//q,c,p)==one:T//=q
 return T
# f_N(j)=j-N+b(j)-b(N). All cases constructed with exact known zero N, not unsolved examples.
# For phase r, lift exponent E=p^k with E=1 mod T; for j divisible p^h, b(j) agrees with b(rE) modulo p^(h+1).
rows=[];total=0;start=time.perf_counter()
for d in range(1,9):
 c=coeff(d)
 for p in (7,11,13,17,19):
  T=period(c,p)
  if T is None:continue
  # Two known-zero cases test both square and cube contacts. Same good-prime period.
  for h in (2,3):
   N=p**h;mod=p**(h+1);bN=direct(N,c);assert value(N,c,mod)==bN%mod
   # Euler exponent via factorization of T: order of p modulo T. E=p^(multiple), exponent divisible enough for lift.
   from sympy import n_order
   o=int(n_order(p,T)) if T>1 else 1;k=((h+o-1)//o)*o;E=p**k
   # Use modular matrix powering as independent direct recurrence check at phase-matched indices.
   def matmul(A,B):return [[sum(a*b for a,b in zip(row,col))%mod for col in zip(*B)] for row in A]
   M=[[int(j==i+1) for j in range(d)] for i in range(d-1)]+[c]
   def independent(n):
    a=M;r=[[int(i==j) for j in range(d)] for i in range(d)]
    while n:
     if n&1:r=matmul(r,a)
     a=matmul(a,a);n//=2
    return r[0][-1]
   phases=sorted({N%T,0,1%T,2%T,3%T, (T//2)%T,(T-1)%T})
   for r in phases:
    j0=r+T*((-r)*pow(T,-1,mod)%mod);D=(value(r*E,c,mod)-N-bN)%mod
    actual=(j0-N+independent(j0)-bN)%mod;assert D==actual
    # reconstruct unique j modulo T*p^(h+1) when the branch has contact at depth h.
    if D%p**h==0 and D!=0:
     j=(j0+T*p**h*((-D//p**h)*pow(T,-1,p)%p))%(T*mod)
     assert j%p**h==0 and j%mod!=0 and (j-N+independent(j)-bN)%mod==0
    if r==N%T:
     assert D%p**h==0 and D!=0 and (D+N)%mod==0 and j==N%(T*mod)
    total+=1
   rows.append(dict(order=d+2,oscillator_order=d,p=p,period=T,known_zero=N,valuation=h,phases_checked=len(phases),reconstructed=j if phases[-1]==N%T else N%(T*mod),modulus=T*mod))
 print('ORDER',d+2,'cases',sum(r['order']==d+2 for r in rows),flush=True)
report=dict(rows=rows,orders=sorted(set(r['order'] for r in rows)),cases=len(rows),phase_checks=total,elapsed=time.perf_counter()-start,scope='constructed exact zeros; tests general torsion plus linear drift, not common-radius single-contact reduction; not a new solution to unknown Skolem instances. Independent companion matrix check at phase-matched indices; no exhaustive phase search.')
Path('cross_order_prime_atlas/torsion_drift/results.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print({k:v for k,v in report.items() if k!='rows'})
