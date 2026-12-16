import json,collections
from pathlib import Path
from math import gcd,prod
s=json.load(open('witt_long_checkpoint.json')); caps={int(p):e for p,e in s['caps'].items()}; rows=s['results']; groups=collections.defaultdict(list)
for r in rows:groups[r['p']].append(r)
assert {p for p,e in caps.items() if e==2}==set(groups) and max(caps.values())==2 and not s['higher']
for p,rs in groups.items():
 if p==263:continue
 assert {(r['j'],r['period']*p**3) for r in rs}=={(c['class'],c['modulus']) for c in s['live'][str(p)] if c['e']==2}
def compat(a,b):return a['p']!=b['p'] and (a['j']-b['j'])%gcd(a['period']*a['p']**3,b['period']*b['p']**3)==0
adj=[{k for k,b in enumerate(rows) if k!=i and compat(a,b)} for i,a in enumerate(rows)]
def weighted(limit):
 best=1;witness=[];nodes=0
 def visit(v,chosen,cs):
  nonlocal best,witness,nodes
  nodes+=1
  if v>best:best=v;witness=chosen[:]
  while cs:
   # count each prime only once in the optimistic bound
   if v*prod({rows[i]['p'] for i in cs})<=best:return
   i=cs.pop();visit(v*rows[i]['p'],chosen+[i],[k for k in cs if k in adj[i]])
 visit(1,[],[i for i,r in enumerate(rows) if r['p']<=limit]);return best,witness,nodes
# All admissible j with prime factors <= B divide the base product times a compatible product of square primes.
ps=sorted(caps); threshold=2**37767
base=1;baseline=None;prefix={}
for p in ps:
 if caps[p]:base*=p
 prefix[p]=base
 if 4+48*base*prod(q for q in groups if q<=p)<threshold:baseline=p
lo=0;hi=len(ps);checks=[]
while lo<hi:
 mid=(lo+hi)//2;p=ps[mid];w,wi,n=weighted(p);upper=4+48*prefix[p]*w;checks.append(dict(p=p,bits=upper.bit_length(),nodes=n))
 if upper<threshold:lo=mid+1
 else:hi=mid
p=ps[lo-1];w,wi,n=weighted(p);upper=4+48*prefix[p]*w;assert upper<threshold
if lo<len(ps):
 q=ps[lo];wq,_,_=weighted(q);assert 4+48*prefix[q]*wq>=threshold
# Check witness CRT as actual single residue, not just pairwise prime compatibility.
a=0;m=1
for i in wi:
 r=rows[i];b=r['j'];n0=r['period']*r['p']**3;g=gcd(m,n0);assert (b-a)%g==0;k=n0//g;a=(a+m*((b-a)//g*pow(m//g,-1,k)%k))%(m*k) if k>1 else a;m*=k
assert all((a-rows[i]['j'])%(rows[i]['period']*rows[i]['p']**3)==0 for i in wi)
conf=[]
for r in groups[101603]:
 t=groups[111667][0];g=gcd(r['period']*r['p']**3,t['period']*t['p']**3);conf.append(dict(phase=r['j']%r['period'],gcd=g,residueA=r['j']%g,residueB=t['j']%g));assert conf[-1]['residueA']!=conf[-1]['residueB']
report=dict(last_prime=s['last_prime'],phase_count=len(rows),prime_count=len(groups),baseline_cutoff=baseline,improved_cutoff=p,improved_upper_bits=upper.bit_length(),next_prime=ps[lo] if lo<len(ps) else None,square_witness=[rows[i]['p'] for i in wi],weighted_product=str(w),crt_witness_residue=str(a),crt_witness_modulus=str(m),checks=checks,conflicts_101603_111667=conf,scope='Conditional on archived lower bound and validity/completeness of recorded caps and phase classes including archived 263. Exact finite arithmetic, not end-to-end Lean proof. CRT witness is not a zero and does not guarantee factor support.')
print(json.dumps(report),flush=True);Path('exceptional_primes/weighted_support_bound.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
