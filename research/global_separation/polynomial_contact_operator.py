import json,math
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB,check_prime
from sympy import factorint
from math import gcd,lcm
# Coefficients in Z/p^2[i], cyclic polynomials; direct exact convolution.
def solve(p):
 m=p*p
 def order(z,d):
  for q in factorint(d):
   while d%q==0 and power(z,d//q,p)==(1,0):d//=q
  return d
 a,b=[normone_base(z,p) for z in [(8,1),(-4,7)]];s=lcm(order(a,p+1),order(b,p+1))
 # A generator of the common angular subgroup, not necessarily either base.
 g=(1,0)
 for q,e in factorint(s).items():
  v=next(v for v in (a,b) if order(v,p+1)%(q**e)==0);o=order(v,p+1);g=mul(g,power(v,o//q**e,p),p)
 assert order(g,p+1)==s
 # BSGS discrete logs, no angular orbit enumeration.
 step=math.isqrt(s)+1;table={};z=(1,0)
 for r in range(step):table[z]=r;z=mul(z,g,p)
 factor=power(g,(-step)%s,p)
 def log(y):
  for k in range(step+1):
   if y in table:return (k*step+table[y])%s
   y=mul(y,factor,p)
  raise ValueError('outside subgroup')
 u,v=log(a),log(b);scale=pow(65,24,p);G=p-1
 for q in factorint(G):
  while G%q==0 and pow(scale,s*(G//q),p)==1:G//=q
 w=log((pow(scale,G,p),0));assert pow(scale,s*G,p)==1
 def cv(x,y,mod):
  # Kronecker substitution: exact integer convolution, no floating point.
  nbytes=((s*(mod-1)**2).bit_length()+7)//8
  def enc(v):return int.from_bytes(b''.join(t.to_bytes(nbytes,'little') for t in v),'little')
  def prod(a,b):
   raw=(enc(a)*enc(b)).to_bytes(2*s*nbytes,'little');c=[int.from_bytes(raw[i:i+nbytes],'little') for i in range(0,len(raw),nbytes)];return [(c[i]+c[i+s])%mod for i in range(s)]
  ar,ai=zip(*x);br,bi=zip(*y);rr=prod(ar,br);ii=prod(ai,bi);ri=prod(ar,bi);ir=prod(ai,br)
  return [((a-b)%mod,(c+d)%mod) for a,b,c,d in zip(rr,ii,ri,ir)]
 def pp(a,n,mod):
  r=[(1,0)]+[(0,0)]*(s-1)
  while n:
   if n&1:r=cv(r,a,mod)
   a=cv(a,a,mod);n//=2
  return r
 D=[(0,0)]*s
 for k,(x,y) in [(u,CA),(-u,(CA[0],-CA[1])),(v,CB),(-v,(CB[0],-CB[1]))]:
  i=k%s;D[i]=((D[i][0]+x*pow(4,-1,m))%m,(D[i][1]+y*pow(4,-1,m))%m)
 F=pp(D,p,m);dif=[((x-a)%m,(y-b)%m) for (x,y),(a,b) in zip(F,D)];assert all(x%p==y%p==0 for x,y in dif);W=[(x//p,y//p) for x,y in dif]
 K0=pp([(x%p,y%p) for x,y in D],G,p);K=[K0[(i-w)%s] for i in range(s)];K[0]=((K[0][0]-pow(-1,G,p))%p,K[0][1])
 # Exact polynomial gcd in F_p[i][z].
 def trim(a):
  while a and a[-1]==(0,0):a.pop()
  return a
 def inv(a):
  x,y=a;t=pow((x*x+y*y)%p,-1,p);return (x*t%p,-y*t%p)
 def rem(a,b):
  a=a[:];ib=inv(b[-1]);d=len(b)
  while len(a)>=d:
   q=mul(a[-1],ib,p);k=len(a)-d
   for i,x in enumerate(b):
    z=mul(q,x,p);a[k+i]=((a[k+i][0]-z[0])%p,(a[k+i][1]-z[1])%p)
   trim(a)
  return a
 def pgcd(a,b):
  a=trim(a[:]);b=trim(b[:])
  while b:a,b=b,rem(a,b)
  t=inv(a[-1]);return [mul(x,t,p) for x in a]
 H=pgcd(pgcd([(p-1,0)]+[(0,0)]*(s-1)+[(1,0)],W),K)
 # Archived scalar operator used only as independent control, not to construct H.
 ref=check_prime(p);phases=[c for c in ref['classes'] if c['e']>=2];assert len(H)-1==len(phases)
 def ev(f,z):
  a=(0,0)
  for t in f[::-1]:
   x,y=mul(a,z,p);a=((x+t[0])%p,(y+t[1])%p)
  return a
 assert all(ev(H,power(g,c['angular_r'],p))==(0,0) for c in phases)
 return dict(p=p,S=s,G=G,g=g,exponents=[u,v,w],gcd_degree=len(H)-1,gcd=H,raw_exceptional_phases=phases)
rows=[]
for p in (263,1031,2411,3659,5387):
 r=solve(p);rows.append(r);print(p,'S',r['S'],'G',r['G'],'degree',r['gcd_degree'],'phases',[(c['phase'],c['e'],c['gates_compatible']) for c in r['raw_exceptional_phases']],flush=True)
Path('exceptional_primes/polynomial_contact_operator.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8',newline='\n')
