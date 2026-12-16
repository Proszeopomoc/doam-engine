import json, warnings, collections
from pathlib import Path
from math import lcm
from sympy import symbols,Poly,factor_list,factorint,primerange
warnings.filterwarnings('ignore')
x=symbols('x')
F=((0,1),(1,1));T=((0,1,0),(0,0,1),(1,1,1))
def mul(A,B,m):
 return tuple(tuple(sum(a*b for a,b in zip(row,col))%m for col in zip(*B)) for row in A)
def power(A,n,m):
 R=tuple(tuple(int(i==j) for j in range(len(A))) for i in range(len(A)))
 while n:
  if n&1:R=mul(R,A,m)
  A=mul(A,A,m);n//=2
 return R
def scalar(A):return A[0][0]!=0 and all(a==(A[0][0] if i==j else 0) for i,row in enumerate(A) for j,a in enumerate(row))
def read(A,n,v,m):return sum(a*b for a,b in zip(power(A,n,m)[0],v))%m
def vp(a,p):
 if not a:return None
 e=0
 while a%p==0:a//=p;e+=1
 return e
def period(A,f,p):
 fs=factor_list(Poly(f,x,modulus=p))[1]; assert all(e==1 for _,e in fs)
 # diagonalizable in finite field extension; order divides lcm(p^d-1).
 bound=lcm(*(p**q.degree()-1 for q,e in fs));R=bound
 assert scalar(power(A,R,p))
 for q in factorint(bound):
  while R%q==0 and scalar(power(A,R//q,p)):R//=q
 assert scalar(power(A,R,p));assert all(not scalar(power(A,R//q,p)) for q in factorint(R))
 return R,bound
rows=[]
for name,A,f,v,bad in [('Fibonacci',F,x*x-x-1,(0,1),{2,5}),('Tribonacci',T,x**3-x*x-x-1,(0,1,1),{2,11})]:
 for p in primerange(3,1001):
  if p in bad:continue
  R,b=period(A,f,p);m=p**8;a=read(A,R,v,m);e=vp(a,p);assert e is not None and e>=1
  if name=='Fibonacci':assert read(A,R,v,p)==0
  # exact simple-return law, test at large k by matrix powering
  tests=[]
  for k in (1,2,3,p,p*p,p**3,2*p**3):
   actual=vp(read(A,R*k,v,m),p);tests.append([k,actual]);
   if e==1 or name=='Fibonacci':assert actual==e+vp(k,p)
  rows.append(dict(name=name,p=p,projective_period=R,order_bound=b,return_valuation=e,tests=tests))
# A distinct modular zero need not be a projective return for order three.
for name,A,v in [('Fibonacci',F,(0,1)),('Tribonacci',T,(0,1,1))]:
 print(name,'hist',dict(collections.Counter(r['return_valuation'] for r in rows if r['name']==name)),'exceptions',[(r['p'],r['projective_period'],r['return_valuation']) for r in rows if r['name']==name and r['return_valuation']>1]);
for p in (3,5,7,13,19):
 r=next(r for r in rows if r['name']=='Tribonacci' and r['p']==p);P=r['projective_period'];z=[n for n in range(P) if read(T,n,(0,1,1),p)==0];r['zero_phases']=z;print('TRI',p,'P',P,'zero_phases',z)
report=dict(prime_limit=1000,rows=rows,scope='projective return at known exact zero n=0; not full Skolem solver; order by factor reduction not index enumeration, except explicitly labelled small phase controls; no Wall-Sun-Sun claim outside tested primes')
Path('cross_order_prime_atlas/return_operator/results.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print('PASS',len(rows),'prime-sequence pairs',sum(len(r['tests']) for r in rows),'tests')
