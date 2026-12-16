#!/usr/bin/env python3
"""Fixed-phase torsion removal; source fd627c5; no new root digits. Compare primitive Gaussian linear/quadratic polynomial norms."""
import json,re,math,sys
sys.set_int_max_str_digits(0)
from pathlib import Path
from fractions import Fraction
class K:
    def __init__(self,x=0,y=0):
        self.x=Fraction(x); self.y=Fraction(y)
    def __add__(a,b): return G(a.x+b.x,a.y+b.y)
    def __sub__(a,b): return G(a.x-b.x,a.y-b.y)
    def __neg__(a): return G(-a.x,-a.y)
    def __mul__(a,b): return G(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
    def __truediv__(a,b):
        d=b.x*b.x+b.y*b.y
        return G((a.x*b.x+a.y*b.y)/d,(a.y*b.x-a.x*b.y)/d)
    def __eq__(a,b): return isinstance(b,G) and a.x==b.x and a.y==b.y
    def __pow__(a,n):
        r=G(1)
        while n:
            if n&1:r=r*a
            a=a*a;n//=2
        return r
G=K
z0=K(0);one=K(1)
N=4
def mul(a,b,k=N):
    c=[z0]*(k+1)
    for i,x in enumerate(a[:k+1]):
        for j,y in enumerate(b[:k+1-i]):
            c[i+j]+=x*y
    return c
def series_pow(t,d,k):
    b=[one]+[z0]*k
    out=b.copy()
    for j in range(1,k+1):
        a=t[:k+1]+[z0]*max(0,k+1-len(t))
        a[0]-=K(j-1)
        b=[v/K(j) for v in mul(b,a,k)]
        for i in range(k-j+1):
            out[i+j]+=b[i]*d**j
    return out
a=K(8,-1);b=K(-4,7)
C=K(34)*a**4;D=K(4,1)*b**4
da=a**3-one;db=K(7,4)-one
def F(t,k):
    A=series_pow([K(16)*v for v in t],da,k);B=series_pow([K(48)*v for v in t],db,k)
    return [(K(4) if j==0 else z0)+K(48)*t[j]+C*A[j]+D*B[j] for j in range(k+1)]
t=[-(K(4)+C+D)/K(48)]+[z0]*N
for j in range(1,N+1):
    t[j]=-F(t,j)[j]/K(48)
assert all(x==z0 for x in F(t,N))
s=[K(48)*x for x in t];s[0]+=K(4)
def solve(A,b):
    M=[list(row)+[v] for row,v in zip(A,b)]
    n=len(M)
    for i in range(n):
        k=next((k for k in range(i,n) if M[k][i]!=z0),None)
        if k is None:return None
        M[i],M[k]=M[k],M[i]
        p=M[i][i];M[i]=[x/p for x in M[i]]
        for k in range(n):
            if k!=i:
                p=M[k][i]
                M[k]=[x-p*y for x,y in zip(M[k],M[i])]
    return [row[-1] for row in M]
def pade(m):
    q=solve([[s[i-j] for j in range(1,m+1)] for i in range(m+1,2*m+1)],[-s[i] for i in range(m+1,2*m+1)])
    if q is None:return None
    q=[one]+q
    prod=mul(q,s,2*m);p=prod[:m+1]
    assert all(v==z0 for v in prod[m+1:])
    return sum(p,z0),sum(q,z0)
def den(x):return math.lcm(int(x.x.denominator),int(x.y.denominator))
def integer(x):assert den(x)==1;return int(x.x),int(x.y)
def norm(x):return x[0]**2+x[1]**2
def gm(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def near(x,y):
    # nearest integer, ties chosen consistently; no floats
    return (2*x+y)//(2*y)
def gcdg(a,b):
    while b!=(0,0):
        c=gm(a,(b[0],-b[1]));d=norm(b)
        a,b=b,sub(a,gm((near(c[0],d),near(c[1],d)),b))
    return a
def gdiv(a,b):
    c=gm(a,(b[0],-b[1]));d=norm(b)
    assert c[0]%d==c[1]%d==0
    return c[0]//d,c[1]//d
prec=64;mod=13**prec
rfull=6335198226188708213672180942982231342240761597188380317044469304554936404
J=13063117561054770323558173214010801172072873769443485058542225617932325
r=rfull%mod
assert (J*J+1)%mod==0 and J%13==5 and rfull%48==4
assert (rfull+34*pow(8-J,rfull%(12*mod),mod)+(4+J)*pow(-4+7*J,rfull%(12*mod),mod))%mod==0
def ev(x):return (x[0]+x[1]*J)%mod
def val(x):
    x%=mod
    if not x:return prec
    k=0
    while x%13==0:k+=1;x//=13
    return k

assert (7+4*J)%13==1 and (8-J)%13==3
assert (7+4*J)%mod==(-J*(-4+7*J))%mod
assert pow(-J,48,mod)==1
def primitive(coeff):
    d=math.lcm(*(den(v) for v in coeff))
    q=[integer(v*K(d)) for v in coeff]
    g=(0,0)
    for x in q:g=gcdg(g,x)
    assert g!=(0,0)
    return [gdiv(x,g) for x in q]
def assess(coeff):
    q=primitive(coeff)
    h=val(sum(ev(x)*pow(r,j,mod) for j,x in enumerate(q)))
    H=max(map(norm,q))
    return dict(degree=len(q)-1,coefficients=[[str(z) for z in x] for x in q],residual_valuation=h,max_coefficient_norm_bits=H.bit_length(),useful_norm_bound=H<13**h)
rows=[]
for m in (1,2):
    p,q=pade(m)
    rows.append(dict(variant="Gaussian rotation",order=m,**assess([-p,q])))
# Quadratic extension Q(i,zeta), zeta^2+zeta+1=0.
G=K
class E:
    def __init__(self,x=0,y=0):
        self.u=x if isinstance(x,G) else G(x,y)
        self.v=G(0)
    @classmethod
    def uv(cls,u,v):
        x=cls(u);x.v=v;return x
    def __add__(a,b):return E.uv(a.u+b.u,a.v+b.v)
    def __sub__(a,b):return E.uv(a.u-b.u,a.v-b.v)
    def __neg__(a):return E.uv(-a.u,-a.v)
    def __mul__(a,b):
        w=a.v*b.v
        return E.uv(a.u*b.u-w,a.u*b.v+a.v*b.u-w)
    def conjugate(a):return E.uv(a.u-a.v,-a.v)
    def __truediv__(a,b):
        c=b.conjugate();d=b*c;assert d.v==G(0)
        e=a*c
        return E.uv(e.u/d.u,e.v/d.u)
    def __eq__(a,b):return isinstance(b,E) and a.u==b.u and a.v==b.v
    def __pow__(a,n):
        r=E(1)
        while n:
            if n&1:r=r*a
            a=a*a;n//=2
        return r
K=E;z0=K(0);one=K(1)
zeta=E.uv(G(0),G(1))
assert zeta**3==one
a=K(8,-1);b=K(-4,7)
C=K(34)*a**4;D=K(4,1)*b**4
da=a*zeta**2-one;db=K(7,4)-one
def F(t,k):
    A=series_pow([K(48)*v for v in t],da,k)
    B=series_pow([K(48)*v for v in t],db,k)
    return [(K(4) if j==0 else z0)+K(48)*t[j]+C*A[j]+D*B[j] for j in range(k+1)]
t=[-(K(4)+C+D)/K(48)]+[z0]*N
for j in range(1,N+1):t[j]=-F(t,j)[j]/K(48)
assert all(x==z0 for x in F(t,N))
s=[K(48)*x for x in t];s[0]+=K(4)
for m in (1,2):
    p,q=pade(m);pc=p.conjugate();qc=q.conjugate()
    # Norm of q*n-p from E to G, then primitive Gaussian coefficients.
    coeff=[p*pc,-(p*qc+pc*q),q*qc]
    assert all(x.v==G(0) for x in coeff)
    K=G
    row=assess([x.u for x in coeff])
    K=E
    rows.append(dict(variant="Cyclotomic normalization",order=m,**row))
report=dict(source_commit="fd627c5d04dacb1aabaac3364bd9b678c8183df7",scope="Fixed original constant, Gaussian rotation and cyclotomic norm; no new root digits, finite diagnostic only",archive_precision=prec,rows=rows,global_bound=False)
Path("torsion_norm_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps({**report,"rows":[{k:v for k,v in x.items() if k!="coefficients"} for x in rows]},indent=2))


