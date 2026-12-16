import json,sys
from pathlib import Path
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from local_global_obstruction import hard_mod
from angular_fermat import power
N=5929; B=10000; primes=[7,11,19]; M=prod(p**3 for p in primes)
# Same characteristic roots as hard6; shift the constant only, in a separate control.
# f(4+48j)=u(4+48j)-u(4+48N), known zero at N by construction.
orig=list(range(B+1)); shifted=orig.copy(); trace=[]; squares=[]
for p in primes:
 q=p**3; c=hard_mod(4+48*N,q)
 orig=[j for j in orig if hard_mod(4+48*j,q)==0]
 shifted=[j for j in shifted if hard_mod(4+48*j,q)==c]
 trace.append(dict(p=p,modulus=q,original_count=len(orig),control_count=len(shifted),control_indices=shifted if len(shifted)<=10 else None,original_indices=orig if len(orig)<=10 else None))
 if N%p**2==0 and N%p**3!=0:
  # CRT choose an index with same phase mod p^2-1 and divisible by p^3.
  T=p*p-1;j0=N%T+T*((-(N%T))*pow(T,-1,q)%q)
  assert j0%q==0 and (j0-N)%T==0
  c0=(hard_mod(4+48*j0,q)-c)%q
  assert c0%p**2==0 and c0%q!=0
  squares.append(dict(p=p,j0=j0,residue=c0,valuation=2))
assert shifted==[N]
# Any order r>=2: same characteristic polynomial, opposite zero status, identical finite modular data.
# F=n-N+M*sum(a^n-a^N), G=n+M-N+M*sum(a^n), a=2..r-1.
# F is strictly increasing with F(N)=0; G positive on n>=0.
controls=[]
for r in range(2,11):
 roots=list(range(2,r));assert len(roots)+2==r
 for p in primes:
  q=p**3
  for n in (0,1,N-1,N,N+1,B):
   f=(n-N+M*sum(pow(a,n,q)-pow(a,N,q) for a in roots))%q
   g=(n+M-N+M*sum(pow(a,n,q) for a in roots))%q
   assert f==g
 controls.append(dict(order=r,roots=[1,1]+roots,known_zero=N,other_zero_free=True,same_all_modular_outputs=True))
result=dict(bound=B,known_j=N,known_n=4+48*N,moduli=[p**3 for p in primes],M=M,trace=trace,known_square_contacts=squares,controls=controls,limitations='Known-zero control constructed by shifting constant, not blind discovery; finite interval only; same-modulus theorem symbolic, samples are checks; original interval already excluded by archive.')
print(json.dumps(result));Path('cross_order_prime_atlas/zero_reconstruction/reconstruction_results.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
