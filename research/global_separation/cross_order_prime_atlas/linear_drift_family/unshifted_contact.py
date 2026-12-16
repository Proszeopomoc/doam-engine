import json,collections
from pathlib import Path
from math import gcd,lcm,prod
from sympy import primerange,factorint
from local_global_obstruction import power,mul,hard_mod
A=(8,1);B=(-4,7);G=71282;H=185640
# n=2k, normalized rotations A^2/65, B^2/65. Exact torsion contact on k, not old j.
def bases(m):return [mul(power(z,2,m),(pow(65,-1,m),0),m) for z in (A,B)]
def order(z,p,d):
 assert power(z,d,p)==(1,0)
 for q in factorint(d):
  while d%q==0 and power(z,d//q,p)==(1,0):d//=q
 return d
def val(x,y,m):return (68*x[0]+8*y[0]-2*y[1])%m
def crt(a,m,b,n):
 g=gcd(m,n);assert (a-b)%g==0
 return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%lcm(m,n) if n//g>1 else a%m
import sys
limit=int(sys.argv[1]) if len(sys.argv)>1 else 1000
dest=Path("cross_order_prime_atlas/linear_drift_family/unshifted_contact.json")
previous=json.loads(dest.read_text()) if dest.exists() else None
rows=[r for r in previous["rows"] if r["p"]<=limit] if previous else []
start=max((r["p"] for r in rows),default=2)
for p in primerange(start+1,limit+1):
 if H%p==0:
  assert G%p!=0;rows.append(dict(p=p,cap=0,reason='archived gate'));continue
 x,y=bases(p);d=p-1 if p%4==1 else p+1;S=lcm(order(x,p,d),order(y,p,d));assert d%S==0
 live=[];xx=yy=(1,0)
 for r in range(S):
  if (r-G)%gcd(S,H)==0 and val(xx,yy,p)==0:
   e=1
   while True:
    m=p**(e+1);X,Y=bases(m);ex=r*p**(2*e);C=val(power(X,ex,m),power(Y,ex,m),m)
    assert C%p**e==0
    if C:break
    e+=1;assert e<=8
   # independently verify using original recurrence at a phase-matched k divisible by p^(e+1).
   k=crt(crt(r,S,G,H),lcm(S,H),0,m);assert k%m==0 and k%S==r
   direct=hard_mod(2*k,m);assert direct%p**e==0 and direct!=0
   live.append(dict(phase=r,e=e,contact_residue=C,direct_residue=direct))
  xx=mul(xx,x,p);yy=mul(yy,y,p)
 assert xx==yy==(1,0)
 rows.append(dict(p=p,period=S,cap=max((r['e'] for r in live),default=0),phases=live))
cap=collections.Counter(r['cap'] for r in rows);J=4*prod(r['p']**r['cap'] for r in rows)
report=dict(prime_limit=limit,gate_k=[G,H],rows=rows,cap_hist=dict(cap),smooth_n_bound_bits=J.bit_length(),scope='conditional on archived index gate and torsion lifting proof; prime factors of n itself not j; finite pilot, no global closure')
Path('cross_order_prime_atlas/linear_drift_family/unshifted_contact.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print('CAPS',dict(cap),'BOUND_BITS',J.bit_length(),'EXCEPTIONAL',[(r['p'],r['cap'],len(r.get('phases',[]))) for r in rows if r['cap']>=2]);print('PHASES',sum(len(r.get('phases',[])) for r in rows));print('23',next(r for r in rows if r['p']==23))
