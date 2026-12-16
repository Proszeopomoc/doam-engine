import json,collections
from pathlib import Path
from math import gcd,lcm,prod
from sympy import factorint
from angular_fermat import normone_base,power
from local_global_obstruction import hard_mod
s=json.load(open('witt_long_checkpoint.json')); rows=s['results']; groups=collections.defaultdict(list); out=[]
def order(a,p,b):
 assert power(a,b,p)==(1,0)
 for q in factorint(b):
  while b%q==0 and power(a,b//q,p)==(1,0):b//=q
 return b
for r in rows:
 p,j,T=r['p'],r['j'],r['period'];a=order(power(normone_base((8,1),p),j,p),p,p+1 if p%4==3 else p-1);b=order(power(normone_base((-4,7),p),j,p),p,p+1 if p%4==3 else p-1);R=order((pow(65,24*j,p),0),p,p-1);m=T*p**3;assert j%p**2==0 and j%p**3!=0 and hard_mod(4+48*j,p**3)==0 and hard_mod(4+48*r['j0'],p**3)==r['direct_cubic_residue'];g=gcd(a,b);x=dict(**r,orders=[a,b,R],ratio=f'{a//g}:{b//g}',modulus=m);out.append(x);groups[p].append(x)
P=sorted(groups);bad=[];n_pair=0;n_good=0
for i,p in enumerate(P):
 for q in P[i+1:]:
  k=sum((a['j']-b['j'])%gcd(a['modulus'],b['modulus'])==0 for a in groups[p] for b in groups[q]);n_pair+=1
  if k:n_good+=1
  else:bad.append([p,q])
# Exact phase clique, distinct primes, generalized CRT makes pairwise consistency sufficient.
N=len(out);adj=[set() for _ in out]
for i,a in enumerate(out):
 for k in range(i+1,N):
  b=out[k]
  if a['p']!=b['p'] and (a['j']-b['j'])%gcd(a['modulus'],b['modulus'])==0:adj[i].add(k);adj[k].add(i)
best=[];nodes=0
def visit(chosen,candidates):
 global best,nodes
 nodes+=1
 if len(chosen)>len(best):best=chosen[:]
 while candidates:
  if len(chosen)+len(candidates)<=len(best):return
  v=candidates.pop();visit(chosen+[v],[q for q in candidates if q in adj[v]])
visit([],list(range(N)));witness=[out[i]['p'] for i in best];J=1;cutoff=None;cutoffbits=None
for p,e in sorted((int(p),e) for p,e in s['caps'].items()):
 J*=p**e
 if 4+48*J<2**37767:cutoff=p;cutoffbits=(4+48*J).bit_length()
print('STATUS',s['last_prime'],len(rows),len(P),s['elapsed']);print('NEW_ORDERS',[(r['p'],r['carry'],r['orders'],r['ratio']) for r in out[27:]]);print('RATIOS',collections.Counter(r['ratio'] for r in out));print('PAIR',n_pair,n_good,'BAD',bad,'MAX_CLIQUE',len(best),witness,'NODES',nodes);print('SMOOTH_BITS',J.bit_length(),(4+48*J).bit_length(),'LOWER_BITS',37767,'CUTOFF',cutoff,cutoffbits)
report=dict(last_prime=s['last_prime'],elapsed=s['elapsed'],rows=out,higher=s['higher'],ratio_hist=dict(collections.Counter(r['ratio'] for r in out)),pairs=n_pair,compatible_pairs=n_good,incompatible_pairs=bad,maximum_simultaneous_square_count=len(best),witness_phase_indices=best,witness_primes=witness,clique_nodes=nodes,smooth_parameter_product_bits=J.bit_length(),smooth_index_upper_bits=(4+48*J).bit_length(),smooth_cutoff=cutoff,smooth_cutoff_bits=cutoffbits,scope='conditional CRT compatibility of recorded square phases only; cap product from existing ledger, not end-to-end Lean')
Path('exceptional_primes/orbital_support_snapshot.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
