import json,collections
from pathlib import Path
from math import gcd,lcm,prod
from sympy import factorint
D=Path('cross_order_prime_atlas/linear_drift_family');s=json.load(open(D/'unshifted_contact.json'));old=json.load(open('witt_long_checkpoint.json'));jc={int(p):e for p,e in old['caps'].items()};live={int(p):v for p,v in old['live'].items()};G,H=s['gate_k'];out={};rejections=[]
def crt(a,m,b,n):
 g=gcd(m,n);assert (b-a)%g==0
 return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%lcm(m,n) if n//g>1 else a%m
for row in s['rows']:
 p=row['p'];keep=[]
 for r in row.get('phases',[]):
  S=row['period'];a=crt(crt(r['phase'],S,G,H),lcm(S,H),0,p);M=lcm(S,H,p);assert a%24==2 and M%24==0
  j=(a-2)//24;L=M//24;assert 0<=j<L
  why=None
  for q,e in factorint(gcd(a,M)).items():
   if q==2:assert e==1;continue
   if q==p:assert e==1;continue
   assert q<p
   if not any((a-v['k'])%gcd(M,v['modulus'])==0 and e<=v['e'] for v in out.get(q,[])):why=['n_support',int(q),int(e)];break
  if why is None:
   for q,e in factorint(gcd(j,L)).items():
    if q in jc and e>jc[q]:why=['j_cap',int(q),int(e)];break
    if q in live and not any(c['e']>=e and (j-c['class'])%gcd(L,c['modulus'])==0 for c in live[q]):why=['j_phase',int(q),int(e)];break
  v=dict(p=p,phase=r['phase'],e=r['e'],k=a,modulus=M,j=j,j_modulus=L)
  if why:rejections.append(dict(**v,reason=why))
  else:keep.append(v)
 out[p]=keep
ps=[p for p,v in out.items() if v];J=4*prod(p**max(r['e'] for r in out[p]) for p in ps)
report=dict(prime_limit=s['prime_limit'],gate_k=s['gate_k'],j_checkpoint=old['last_prime'],before_primes=sum(r['cap']>0 for r in s['rows']),before_phases=sum(len(r.get('phases',[])) for r in s['rows']),after_primes=len(ps),after_phases=sum(map(len,out.values())),smooth_n_bound_bits=J.bit_length(),survivors=[v for p in ps for v in out[p]],rejections=rejections,scope='Conditional on archived gates and j cap/phase tables, unshifted n cap lemma. Ascending propagation, not a global closure. No assumption that any of these primes divides a zero index.')
(D/'joint_n_j_support.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print({k:v for k,v in report.items() if k not in ('survivors','rejections')});print('REASONS',dict(collections.Counter(r['reason'][0] for r in rejections)));print('REJECTED',[(r['p'],r['phase'],r['reason']) for r in rejections]);print('ALLOWED',ps)
