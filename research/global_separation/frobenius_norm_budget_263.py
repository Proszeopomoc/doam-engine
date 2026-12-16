import json
from math import gcd,lcm
from pathlib import Path
from collections import Counter
from sympy import totient
from local_global_obstruction import hard_mod
p=263;M=1441;j=23893047670;d=M//gcd(M,j);m=lcm(4,d);degree=int(totient(m))//2;q=p**3
ks=[k for k in range(1,m,4) if gcd(k,m)==1]
assert len(ks)==degree and len({k*j%M for k in ks})==degree
assert pow(p,2,m)==1 and p%m!=1
# Verify original Gaussian bases have joint period dividing M modulo p.
from local_global_obstruction import power
assert power((8,1),48*M,p)==power((-4,7),48*M,p)==(1,0)
hist=Counter();positive=[]
for k in ks:
 r=k*j%M
 j0=r+M*((-r)*pow(M,-1,q)%q)
 assert j0%q==0 and j0%M==r
 c=hard_mod(4+48*j0,q)
 assert c!=0
 e=0
 while c%p==0:e+=1;c//=p
 hist[e]+=1
 if e:positive.append(dict(k=k,phase=r,valuation=e))
assert hist=={0:1296,1:3,2:1}
result=dict(p=p,period=M,phase_order=d,cyclotomic_order=m,fixed_field_degree=degree,histogram=dict(hist),norm_valuation=sum(e*n for e,n in hist.items()),positive=positive,method='direct original recurrence modulo p^3; mathematical norm identification not Lean formalized')
Path('frobenius_norm_budget_263.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8');print(json.dumps(result))
