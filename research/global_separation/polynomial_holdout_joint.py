import json
from pathlib import Path
from sympy import factorint
from math import gcd
from angular_fermat import normone_base,power,mul,CA,CB
D=Path('exceptional_primes');r=json.load(open(D/'polynomial_holdout_results.json'));s=json.load(open('witt_long_checkpoint.json'));caps={int(k):v for k,v in s['caps'].items()};live={int(k):v for k,v in s['live'].items()};small=json.load(open('teich_joint_phase_results.json'));st={(v['p'],v['k']):v['classes'] for v in small['surviving_tables']};out=[]
for row in r['rows']:
 p=row['p'];T=row['T']
 for c in row['raw_phases']:
  if not c['gates_compatible']:continue
  j,L=c['j'],c['modulus'];reasons=[]
  for q,k in factorint(gcd(j,T)).items():
   assert q<=s['last_prime']
   if k>caps[q]:reasons.append(['cap',int(q),int(k)]);continue
   if q<=997 and q not in (2,5,13) and not any((j-x)%gcd(L,N)==0 for x,N,_ in st[q,k]):reasons.append(['small_phase',int(q),int(k)])
   if q>997 and not any(d['e']>=k and (j-d['class'])%gcd(L,d['modulus'])==0 for d in live.get(q,[])):reasons.append(['large_phase',int(q),int(k)])
  c['joint_rejections']=reasons;c['joint_compatible']=not reasons
  if not reasons:
   m=p**3;ex=(j%T)*p**4;x,y=[power(normone_base(z,m),ex,m) for z in [(8,1),(-4,7)]];a=mul(CA,x,m)[0]*pow(2,-1,m)%m;b=mul(CB,y,m)[0]*pow(2,-1,m)%m;tau=lambda z:pow(z%p,p*p,m);ds=[((a-tau(a))%m)//p%p,((b-tau(b))%m)//p%p,((tau(a)+tau(b)-tau(a+b))%m)//p%p];assert sum(ds)%p==0;out.append(dict(p=p,j=j,T=T,digits=ds,carry=sum(ds)//p,phase=c['phase'],e=c['e']))
r['joint_checkpoint']=s['last_prime'];r['new_joint_compatible']=out;(D/'polynomial_holdout_results.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf8',newline='\n');print(out)
