import json
from pathlib import Path
from math import gcd,lcm
from collections import Counter
from sympy import factorint
from angular_fermat import normone_base,power

def order(a,p,bound):
 assert power(a,bound,p)==(1,0)
 for q in factorint(bound):
  while bound%q==0 and power(a,bound//q,p)==(1,0):bound//=q
 return bound

def ratio(a,b):
 g=gcd(a,b);return f'{a//g}:{b//g}'

def summary(c):
 return dict(total=sum(c.values()),equal=c['1:1'],allowed=sum(c[k] for k in ('1:1','1:3','3:1')),ratios=dict(c))

def main():
 s=json.load(open('witt_long_checkpoint.json')); target={r['p'] for r in s['results']}; matched=Counter(); other=Counter(); split=Counter(); cases=[]; per=[]; e2=Counter(); basemax=0; baseequal=0; nprimes=0
 for ps,classes in s['live'].items():
  p=int(ps)
  if not classes:continue
  b=p+1 if p%4==3 else p-1
  oa=order(normone_base((8,1),p),p,b);ob=order(normone_base((-4,7),p),p,b);os=order((pow(65,24,p),0),p,p-1)
  if p in target:
   nprimes+=1;baseequal+=oa==ob;basemax+=oa==ob==b//gcd(b,24) and os==(p-1)//gcd(p-1,24)
  local=Counter()
  for c in classes:
   j=c['class']; a=oa//gcd(oa,j);bb=ob//gcd(ob,j);r=ratio(a,bb)
   if c['e']==1:
    dest=split if p%4==1 else matched if p in target else other;dest[r]+=1
    if p in target:local[r]+=1
    if p%4==3 and r not in ('1:1','1:3','3:1') and len(cases)<12:cases.append(dict(p=p,j=j,ratio=r,orders=[a,bb],e=1,modulus=c['modulus']))
   elif c['e']==2:e2[r]+=1
  if p in target:per.append(dict(p=p,base_orders=[oa,ob,os],e1=summary(local)))
 out=dict(last_prime=s['last_prime'],target_primes=sorted(target),matched_e1=summary(matched),other_inert_e1=summary(other),split_e1=summary(split),ledger_e2=summary(e2),target_base_equal=baseequal,target_all_base_max=basemax,target_count=nprimes,counterexamples=cases,per_prime=per,scope='ascending propagated ledger only; original three selected cases may include earlier ledger differences; phase counts not independent')
 Path('exceptional_primes/orbit_ratio_controls.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n');print(json.dumps({k:v for k,v in out.items() if k not in ('per_prime','target_primes')},sort_keys=True),flush=True)
if __name__=='__main__':main()
