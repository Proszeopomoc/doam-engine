import json,time,math
from pathlib import Path
from math import gcd,lcm,isqrt
from sympy import factorint
from angular_fermat import normone_base,power,mul,CA,CB,check_prime
from local_global_obstruction import hard_mod

def order(z,p,d):
 assert power(z,d,p)==(1,0)
 for q in factorint(d):
  while d%q==0 and power(z,d//q,p)==(1,0):d//=q
 return d

def scalar_log(base,target,p,G):
 step=isqrt(G)+1;table={};v=1
 for t in range(step):table.setdefault(v,t);v=v*base%p
 factor=pow(base,-step,p)
 for k in range(step+1):
  if target in table:
   t=(k*step+table[target])%G;return t
  target=target*factor%p
 raise ValueError('scalar log absent')

def solve(p,verify=True):
 start=time.perf_counter();assert p%4==3
 m=p*p;A=(8,1);B=(-4,7);a,b=[normone_base(z,p) for z in (A,B)];oa,ob=order(a,p,p+1),order(b,p,p+1);S=lcm(oa,ob)
 R=pow(65,24,p);base=pow(R,S,p);G=order((base,0),p,p-1);T=S*G
 g=(1,0)
 for q,e in factorint(S).items():
  z,o=next((z,o) for z,o in ((a,oa),(b,ob)) if o%(q**e)==0);g=mul(g,power(z,o//q**e,p),p)
 assert order(g,p,p+1)==S
 # Torsion lifts at p^2: raising the bases to p^2 preserves the residue and kills principal units.
 X,Y=[power(normone_base(z,m),p*p,m) for z in (A,B)];assert power(X,S,m)==power(Y,S,m)==(1,0)
 x=y=(1,0);z=(1,0);scale=1;H=[(1,0)];phases=[];wzeros=0;kzeros=0;zeros=[];inv2=pow(2,-1,m)
 for r in range(S):
  D=(mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv2%m;W=(pow(D,p,m)-D)%m;assert W%p==0
  K=(pow(scale*(D%p)%p,G,p)-pow(-1,G,p))%p
  wzeros+=W==0;kzeros+=K==0
  if W==0 and K==0:
   # Product of distinct common roots equals the monic gcd since z^S-1 is split and squarefree.
   zeros.append(z);neg=(-z[0]%p,-z[1]%p);L=[(0,0)]*(len(H)+1)
   for i,c in enumerate(H):
    e=mul(c,neg,p);L[i]=((L[i][0]+e[0])%p,(L[i][1]+e[1])%p);L[i+1]=((L[i+1][0]+c[0])%p,(L[i+1][1]+c[1])%p)
   H=L
   target=(-pow(scale*(D%p)%p,-1,p))%p;t=scalar_log(base,target,p,G);phase=r+S*t;assert (pow(R,phase,p)*(D%p)+1)%p==0
   # Recover full p-adic exponent from original scalar recurrence, independent of W evaluation.
   for e in range(2,9):
    mod=p**(e+1);j0=phase+T*((-phase)*pow(T,-1,mod)%mod);v=hard_mod(4+48*j0,mod);assert v%p**e==0
    if v:
     d=-(v//p**e)*pow(48*T,-1,p)%p;j=(j0+T*p**e*d)%(T*mod);assert j%p**e==0 and j%mod!=0 and hard_mod(4+48*j,mod)==0
     phases.append(dict(angular_r=r,phase=phase,e=e,j=j,modulus=T*mod,root=z));break
   else:raise ValueError('depth above audit limit')
  x=mul(x,X,m);y=mul(y,Y,m);z=mul(z,g,p);scale=scale*R%p
 assert x==y==z==(1,0) and len(H)-1==len(phases)
 # Direct evaluation certifies H root list, and a complete scan of the split roots certifies there are no other factors.
 def ev(f,z):
  v=(0,0)
  for c in f[::-1]:
   t=mul(v,z,p);v=((t[0]+c[0])%p,(t[1]+c[1])%p)
  return v
 assert all(ev(H,z)==(0,0) for z in zeros)
 elapsed=time.perf_counter()-start;reference_seconds=None
 if verify:
  start=time.perf_counter();ref=check_prime(p);ref2=[c for c in ref['classes'] if c['e']>=2];assert sorted((c['phase'],c['e'],c['class'],c['modulus']) for c in ref2)==sorted((c['phase'],c['e'],c['j'],c['modulus']) for c in phases)
  for c in phases:c['gates_compatible']=next(v['gates_compatible'] for v in ref2 if v['phase']==c['phase'])
  reference_seconds=time.perf_counter()-start
 return dict(p=p,S=S,G=G,T=T,g=g,orders=[oa,ob],gcd_degree=len(H)-1,gcd=H,W_roots=wzeros,K_roots=kzeros,raw_phases=phases,spectral_seconds=elapsed,reference_seconds=reference_seconds)

if __name__=='__main__':
 final=json.load(open('exceptional_primes/final_population_140123.json'));rows=[]
 for p in (101603,137363,137587,139747):
  r=solve(p);expected={x['j'] for x in final['population'] if x['p']==p};assert expected<={c['j'] for c in r['raw_phases']};rows.append(r);print(json.dumps(r),flush=True)
 Path('exceptional_primes/polynomial_spectral_test.json').write_text(json.dumps(dict(rows=rows,scope='exact spectral computation of monic gcd over split angular subgroup; enumerates S angular roots, not T full phase positions; raw contacts checked against scalar reference and final ledger; not uniform theorem or Lean proof'),indent=2)+'\n',encoding='utf8',newline='\n')
