#!/usr/bin/env python3
"""Implicit-series Pade experiment for the actual split-13 root.
Exact Q(i) algebra. No new root digits or all-order height claim."""
import json,re,math,sys
sys.set_int_max_str_digits(0)
from pathlib import Path
from sympy.polys.domains import QQ_I as K
z0=K(0);one=K(1)
N=8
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
da=a**48-one;db=b**48-one
def F(t,k):
    A=series_pow(t,da,k);B=series_pow(t,db,k)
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
src=Path("ConcreteArchiveNative.lean").read_text(encoding="utf-8")
prec=2048;mod=13**prec
rfull=int(re.search(r'^def r : Nat := (\d+)',src,re.M).group(1))
J=int(re.search(r'^def J : Int := (\d+)',src,re.M).group(1))%mod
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
rows=[];pairs=[]
for m in range(1,5):
    pq=pade(m)
    assert pq is not None
    p,q=pq;d=math.lcm(den(p),den(q))
    A,B=integer(p*K(d)),integer(q*K(d))
    g=gcdg(A,B);A,B=gdiv(A,g),gdiv(B,g)
    assert B!=(0,0)
    k=val(ev(B)*r-ev(A));v=val(ev(B))
    H=max(norm(A),norm(B))
    pairs.append((A,B))
    rows.append(dict(order=m,formal_contact_order=2*m+1,
        numerator=[str(x) for x in A],denominator=[str(x) for x in B],
        numerator_norm_bits=norm(A).bit_length(),denominator_norm_bits=norm(B).bit_length(),
        residual_valuation=k,denominator_valuation=v,ratio_contact_lower_or_exact=k-v,
        useful_norm_bound=H<13**k,
        three_quarters_norm_budget=H**4<=13**(3*k)))
ind=[gm(A,D)!=gm(B,C) for (A,B),(C,D) in zip(pairs,pairs[1:])]
# Direct two-dimensional lattice on the already known rational residue.
# This is a finite rational reconstruction, NOT a uniform Pade theorem.
x=(mod,0);y=(r,1)
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
while True:
    if norm(x)>norm(y):x,y=y,x
    q=near(dot(x,y),norm(x))
    if q==0:break
    y=sub(y,(q*x[0],q*x[1]))
assert abs(x[0]*y[1]-x[1]*y[0])==mod
assert all((b*r-a)%mod==0 for a,b in (x,y))
H=max(map(abs,x+y))
limit=(mod-1)//H-1
assert H**4<=13**(3*prec)
report={"scope":"Finite Pade series test and finite rational lattice; no global bound",
 "implicit_series_order":N,"implicit_residual_coefficients_zero":True,
 "pade":rows,"adjacent_determinants_nonzero":ind,
 "rational_lattice":{"precision":prec,"pairs":[[str(i) for i in v] for v in (x,y)],"height_bits":H.bit_length(),"exclusion_limit_bits":limit.bit_length(),"exclusion_limit":str(limit),"archive_lower_bits_floor":37767},
 "limitation":"Gaussian Pade at z=1 is not the rational lattice construction. No asymptotic estimate. Finite lattice bound is below existing archive."}
Path("pade13_experiment_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps({"pade":[{k:v for k,v in row.items() if k not in ("numerator","denominator")} for row in rows],"adjacent_determinants_nonzero":ind,"rational_lattice":{k:v for k,v in report["rational_lattice"].items() if k not in ("pairs","exclusion_limit")}},indent=2))
