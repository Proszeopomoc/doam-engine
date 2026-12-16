import json
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB
from local_global_obstruction import hard_mod
from math import gcd
s=json.load(open('exceptional_primes/split_inert_exposure.json'));out=[]
for r in s['population']:
 p=r['p'];j=r['j'];T=r['period']
 if p not in (101603,111667):continue
 m=p**24;e=(j%T)*p**46
 a=power(normone_base((8,1),m),e,m);b=power(normone_base((-4,7),m),e,m)
 x=mul(CA,a,m)[0]*pow(2,-1,m)%m;y=mul(CB,b,m)[0]*pow(2,-1,m)%m
 tau=lambda z:pow(z%p,p**23,m)
 defects=[(x-tau(x))%m,(y-tau(y))%m,(tau(x)+tau(y)-tau(x+y))%m];carry=0;depth=[]
 for k in range(1,24):
  digits=[v//p**k%p for v in defects];total=sum(digits)+carry;carry=total//p;depth.append(dict(k=k,digits=digits,residue=total%p,carry=carry))
 assert depth[0]['digits']==r['digits'] and depth[0]['carry']==r['carry'] and depth[1]['residue']!=0
 assert j%p**2==0 and j%p**3 and hard_mod(4+48*j,p**3)==0 and gcd(48*T,p)==1
 j_initial=j;der=[]
 for k in range(3,24):
  q=p**k;v=hard_mod(4+48*j,p*q);assert v%q==0
  d=-(v//q)*pow(48*T,-1,p)%p;j+=T*q*d;assert hard_mod(4+48*j,p*q)==0 and j%p**2==0 and j%p**3;der.append(d)
 row=dict(p=p,phase=j_initial%T,period=T,initial_j=j_initial,j_mod37=j_initial%37,depth=depth,lift24=j,correction_digits=der,valuation_j=2);out.append(row);print('CASE',p,row['phase'],'mod37',row['j_mod37'],'DEPTH',depth[:3],'lift24 PASS','j/p2 modp',j//p**2%p,flush=True)
assert len(out)==4
Path('exceptional_primes/carry_chain_audit.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
