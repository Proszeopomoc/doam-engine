from pathlib import Path
import math,json
from sympy.ntheory.modular import solve_congruence
base=6161168510199743040
r=3260746021623101524
out=Path('exceptional_primes/lean_audit_20261216')
def num(file,name):
 return int((out/file).read_text().split('def '+name+' : Nat := ')[1].splitlines()[0])
M=num('BatchNumbers.lean','M')
N=num('NextNumbers.lean','N')
R=int(json.loads(Path("exceptional_primes/forced_support_replay.json").read_text())["R"],16)

def pair(t,a,b,p):
 for i in range(244):
  if i==4:x=a
  a,b=b,(t*b-65*a)%p
 return x,a
for p in range(1002573,1010000,4):
 if any(p%i==0 for i in range(2,math.isqrt(p)+1)):continue
 d=(p-1)//math.gcd(240,p-1)
 a,c=pair(16,68,544,p)
 b,e=pair(-8,8,-46,p)
 def tr(t):
  a,b=2,t
  for i in range(240):a,b=b,(t*b-65*a)%p
  return a
 s,t,u=tr(16),tr(-8),pow(65,240,p)
 for k in range(d):
  if (4+a+b)%p==0 and math.gcd(k,d)==1:
   h=solve_congruence((k,d),(0,p),((r-4)//240,base//240),(657,749))
   if h:
    start,step=map(int,h)
    for j in range(5000):
     w=start+j*step
     if math.gcd(w,M*N)==1 and all(w%i for i in range(2,p)):
      print(p,d,k,w,(4+240*w)%(p-1),R%(p-1),[(q,R%q,(4+240*w)%q) for q in range(2,d+1) if d%q==0][:8])
      quit()
  a,c=c,(s*c-u*a)%p
  b,e=e,(t*e-u*b)%p
