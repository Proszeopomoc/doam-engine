import json,time,collections
from pathlib import Path
from sympy import nextprime
from math import gcd
from polynomial_spectral_test import solve
from angular_fermat import GATES,angular_period,torsion_value
from local_global_obstruction import hard_mod
D=Path('exceptional_primes');p=140123;sample=[]
while len(sample)<128:
 p=int(nextprime(p))
 if p%4==3:sample.append(p)
plan=dict(start_exclusive=140123,primes=sample,criterion='raw gcd degree; gate compatibility separately, no joint propagation',control='same target e>=2; independent angle/scale lookup and torsion_value; direct recurrence residues at CRT indices',fixed_before_test=True)
(D/'polynomial_holdout_plan.json').write_text(json.dumps(plan,indent=2)+'\n',encoding='utf8',newline='\n')
def reference(p):
 S,angular=angular_period(p);R=pow(65,24,p);base=pow(R,S,p);lookup={};x=1
 while x not in lookup:lookup[x]=len(lookup);x=x*base%p
 G=len(lookup);T=S*G;scale=1;rows=[]
 for r,v in enumerate(angular):
  if v and (t:=lookup.get(-pow(v*scale%p,-1,p)%p)) is not None:
   D=torsion_value(p,r,2)
   if (pow(D,p-1,p*p)-1)%(p*p)==0:
    phase=r+S*t
    for e in range(2,9):
     m=p**(e+1);j0=phase+T*((-phase)*pow(T,-1,m)%m);f=hard_mod(4+48*j0,m);assert f%p**e==0
     if f:
      d=-(f//p**e)*pow(48*T,-1,p)%p;j=(j0+T*p**e*d)%(T*m);assert hard_mod(4+48*j,m)==0
      rows.append((phase,e,j,T*m));break
    else:raise ValueError('depth unresolved')
  scale=scale*R%p
 return sorted(rows)
rows=[];hist=collections.Counter();start=time.perf_counter()
for p in sample:
 r=solve(p,False);t=time.perf_counter();ref=reference(p);r['equal_task_reference_seconds']=time.perf_counter()-t
 assert ref==sorted((c['phase'],c['e'],c['j'],c['modulus']) for c in r['raw_phases'])
 for c in r['raw_phases']:c['gates_compatible']=all((c['j']-v)%gcd(c['modulus'],N)==0 for v,N in GATES)
 rows.append(r);hist[r['gcd_degree']]+=1
 if r['gcd_degree']:print('CONTACT',p,'degree',r['gcd_degree'],'phases',[(c['phase'],c['e'],c['gates_compatible']) for c in r['raw_phases']],flush=True)
 if len(rows)%16==0:print('PROGRESS',len(rows),dict(hist),flush=True)
summary=dict(primes=len(rows),first=sample[0],last=sample[-1],degree_hist=dict(hist),raw_phases=sum(r['gcd_degree'] for r in rows),gate_phases=sum(c['gates_compatible'] for r in rows for c in r['raw_phases']),higher=[(r['p'],c['e']) for r in rows for c in r['raw_phases'] if c['e']>=3],spectral_seconds=sum(r['spectral_seconds'] for r in rows),equal_task_reference_seconds=sum(r['equal_task_reference_seconds'] for r in rows),elapsed=time.perf_counter()-start)
(D/'polynomial_holdout_results.json').write_text(json.dumps(dict(plan=plan,summary=summary,rows=rows),indent=2)+'\n',encoding='utf8',newline='\n');print('SUMMARY',summary,flush=True)
