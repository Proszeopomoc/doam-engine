import json,time,collections
from pathlib import Path
from math import gcd
from angular_fermat import normone_base,power,mul,CA,CB
D=Path('exceptional_primes');r=json.load(open(D/'polynomial_population_audit.json'));h=json.load(open(D/'polynomial_holdout_results.json'));rows=r['rows']+r['controls']+h['rows'];start=time.perf_counter();out=[]
for row in rows:
 p,S,G=row['p'],row['S'],row['G'];m=p*p;assert (p-1)%G==0 and G%2==1 and gcd(S,G)==1;X,Y=[power(normone_base(z,m),p*p,m) for z in [(8,1),(-4,7)]];x=y=(1,0);inv2=pow(2,-1,m);roots=[]
 for k in range(S):
  d=(mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv2%m
  if pow(d,G,m)==m-1:roots.append(k)
  x=mul(x,X,m);y=mul(y,Y,m)
 expected=sorted(c['angular_r'] for c in row['raw_phases']);assert roots==expected
 out.append(dict(p=p,S=S,G=G,roots=roots))
print('ONE_CONGRUENCE_PASS',len(out),'phases',sum(len(r['roots']) for r in out),'positions',sum(r['S'] for r in out),'seconds',time.perf_counter()-start,flush=True)
(D/'single_contact_congruence.json').write_text(json.dumps(dict(rows=out,scope='all 182 previously tested inert primes; one modular power at each angular position; exact raw root set comparison; no new prime scan'),indent=2)+'\n',encoding='utf8',newline='\n')
