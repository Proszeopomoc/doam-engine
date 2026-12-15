from exceptional_three_gap import *
from angular_fermat import check_prime,normone_base,CA,CB
from sympy import primerange
from math import gcd

def audit(p,t,j):
 m=p**3; r=j%t
 assert j%p**2==0 and j%m!=0 and readout(j,m)==0
 # Direct unnormalized orbit, no torsion lift: j0 divisible by p^3.
 j0=r+t*((-r)*pow(t,-1,m)%m)
 assert j0%m==0 and readout(j0,p**2)==0 and readout(j0,m)!=0
 # Independent scalar recurrence via polynomial reduction, no Gaussian arithmetic.
 def mulpoly(a,b):
  c=[0]*11
  for i,x in enumerate(a):
   for k,y in enumerate(b):c[i+k]=(c[i+k]+x*y)%m
  for i in range(10,5,-1):
   for k,v in enumerate(coef):c[i-6+k]=(c[i-6+k]-c[i]*v)%m
  return c[:6]
 
 coef=[1]
 for f in ([1,-2,1],[65,-16,1],[65,8,1]):
  c=[0]*(len(coef)+len(f)-1)
  for i,x in enumerate(coef):
   for k,y in enumerate(f):c[i+k]+=x*y
  coef=c
 coef=coef[:-1]
 def scalar(j):
  n=4+48*j; a=[1,0,0,0,0,0]; b=[0,1,0,0,0,0]
  while n:
   if n&1:a=mulpoly(a,b)
   b=mulpoly(b,b);n//=2
  return sum(x*y for x,y in zip(a,[76,499,4134,37393,228720,1799543]))%m
 assert scalar(j)==0 and scalar(j0)==readout(j0,m)
 exp=r*p**4
 a=gp(normone_base((8,1),m),exp,m); b=gp(normone_base((-4,7),m),exp,m)
 x=(CA[0]*a[0]-CA[1]*a[1])*pow(2,-1,m)%m; y=(CB[0]*b[0]-CB[1]*b[1])*pow(2,-1,m)%m
 tau=lambda z:pow(z%p,p**2,m)
 v=[(x-tau(x))%m,(y-tau(y))%m,(tau(x)+tau(y)-tau(x+y))%m]
 assert all(z%p==0 for z in v)
 return dict(p=p,period=t,j=j,j0=j0,direct_cubic_residue=scalar(j0),carry=sum(z//p%p for z in v)//p,digits=[z//p%p for z in v])
E=json.load(open('exceptional_three_gap_results.json')); out=[audit(p,t,j) for p,t,j in zip(P,T,E['square'])]; print(out,flush=True)
# Ascending propagation with existing ledger; stop at first new compatible carry-2 square.
D=json.load(open('angular_fermat_joint_results.json')); caps={int(p):e for p,e in D['remaining_caps'].items()}; live={r['p']:r['classes'] for r in D['survivors']}; small=json.load(open('teich_joint_phase_results.json')); st={(r['p'],r['k']):r['classes'] for r in small['surviving_tables']}
from sympy import factorint
import time,os
start=time.monotonic()
found=False
higher=[]
def checkpoint(p):
 data=dict(results=out,last_prime=p,higher=higher,caps=caps,live=live,elapsed=time.monotonic()-start)
 PathTmp="witt_long_checkpoint.tmp"
 with open(PathTmp,"w") as f:json.dump(data,f)
 os.replace(PathTmp,"witt_long_checkpoint.json")
for p in primerange(10001,1000001):
 if p>12000 and p%1000<30:print("PROGRESS",p,flush=True)
 row=check_prime(p); t=row['period']; good=[]
 for c in row['classes']:
  if not c['gates_compatible']:continue
  j,L=c['class'],c['modulus']; ok=True
  for q,k in factorint(gcd(j,t)).items():
   if k>caps[q]:ok=False;break
   if q<=997 and q not in (2,5,13) and not any((j-x)%gcd(L,N)==0 for x,N,_ in st[q,k]):ok=False;break
   if q>997 and not any(d['e']>=k and (j-d['class'])%gcd(L,d['modulus'])==0 for d in live.get(q,[])):ok=False;break
  if ok:good.append(c)
 live[p]=good;caps[p]=max((c['e'] for c in good),default=0)
 for c in good:
  if c['e']==2:
   a=audit(p,t,c['class']);out.append(a);print('NEW',a,flush=True)
   if p>40127:checkpoint(p)
  if c["e"]>=3:higher.append(dict(p=p,period=t,phase=c));print("HIGHER",p,c,flush=True)
 if p%1000<30 or time.monotonic()-start>=14400:checkpoint(p)
 if time.monotonic()-start>=14400:break
checkpoint(p)
print('FINISHED',p,len(out),len(higher),flush=True)
