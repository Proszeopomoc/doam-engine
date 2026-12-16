import json,collections
from pathlib import Path
from math import gcd
from angular_fermat import torsion_value
from local_global_obstruction import hard_mod
D=Path('exceptional_primes');a=json.load(open(D/'polynomial_population_audit.json'));h=json.load(open(D/'polynomial_holdout_results.json'));rows=a['rows']+a['controls']+h['rows'];out=[]
for row in rows:
 p,G,T=row['p'],row['G'],row['T'];assert G%2==1 and gcd(12*G,p)==1
 for c in row['raw_phases']:
  e=c['e'];j=c['j'];m=p**(e+1);d=torsion_value(p,c['angular_r'],e+1);C=(pow(d,G,m)+1)%m;assert C%p**e==0 and C!=0 and (C+12*G*j)%m==0
  jj=(-C*pow(12*G,-1,m))%m;assert jj==j%m
  j2=c['phase']+T*((jj-c['phase'])*pow(T,-1,m)%m);assert j2==j and hard_mod(4+48*j2,m)==0
  out.append(dict(p=p,G=G,T=T,angular_r=c['angular_r'],phase=c['phase'],e=e,contact=C,j=j2,modulus=T*m))
assert len(out)==61
(D/'single_contact_exact_depth.json').write_text(json.dumps(dict(rows=out,scope='61 existing raw square contacts, smaller scalar exponent G; exact depth and CRT index reconstruction independently replayed; no global zero claimed'),indent=2)+'\n',encoding='utf8',newline='\n');print('EXACT_DEPTH_PASS',len(out))
# Construct zero-free controls with mixed-sign real roots, all 1 mod7. Exact separation proof independent of search.
D2=Path('cross_order_prime_atlas/torsion_drift');cases=[]
for d in range(1,9):
 roots=[1+7*((-1)**i)*(i+1) for i in range(d)];coeff=[(-1)**i*(i+1) for i in range(d)];assert len(set(roots))==d and 1 not in roots and 0 not in roots
 vals=[]
 for n in range(101):
  k=n+1;f=k+sum(c*(a**k-1) for a,c in zip(roots,coeff));assert f!=0
  def v(x):
   h=0
   while x%7==0:x//=7;h+=1
   return h
  assert v(f)==v(k)
  if n<6:vals.append(f)
 cases.append(dict(order=d+2,roots=roots,coefficients=coeff,initial=vals,checks=101))
(D2/'zero_free_controls.json').write_text(json.dumps(dict(cases=cases,checks=808,scope='constructed controls f(n)=n+1+sum c*(a^(n+1)-1), all a=1 mod7; global proof by p-adic separation, 808 sanity checks not proof'),indent=2)+'\n',encoding='utf8',newline='\n');print('ZERO_FREE_CONTROLS',len(cases),'SANITY_CHECKS',808)
