"""Targeted replay of three archived W triples; no new primes, no changed gates."""
import json
from pathlib import Path
from math import gcd
source="76b6916eef6018d5d56a274dd38c7b681d987c21"
samples=[(2731,683,455,(1824,540),[183]),(67307,5609,33653,(42211,25964),[4017]),(101603,8467,50801,(76985,14051),[3668,5448,6086])]
def rank(a,p):
    a=[list(r) for r in a];r=0
    for j in range(len(a[0])):
        k=next((k for k in range(r,len(a)) if a[k][j]%p),None)
        if k is None:continue
        a[r],a[k]=a[k],a[r]
        c=pow(a[r][j],-1,p);a[r]=[v*c%p for v in a[r]]
        for k in range(len(a)):
            if k!=r:
                c=a[k][j];a[k]=[(x-c*y)%p for x,y in zip(a[k],a[r])]
        r+=1
    return r
def mm(a,b,p):
    return [[sum(a[i][k]*b[k][j] for k in range(3))%p for j in range(3)] for i in range(3)]
def mp(a,n,p):
    r=[[int(i==j) for j in range(3)] for i in range(3)]
    while n:
        if n&1:r=mm(r,a,p)
        a=mm(a,a,p);n//=2
    return r
def run(p,S,G,g,expected):
    m=p*p
    def mul(a,b,M=m):return ((a[0]*b[0]-a[1]*b[1])%M,(a[0]*b[1]+a[1]*b[0])%M)
    def pw(a,n,M=m):
        r=(1,0)
        while n:
            if n&1:r=mul(r,a,M)
            a=mul(a,a,M);n//=2
        return r
    R=pow(65,24,m)
    def angle(v):
        a=mul(pw(v,48),(pow(R,-1,m),0))
        return pw(a,p*p)
    a=angle((8,1));b=angle((-4,7))
    assert pw(a,S)==pw(b,S)==(1,0)
    A=B=(1,0);rows=[]
    for j in range(S):
        d=(mul((126242,68544),A)[0]+mul((-11884,12737),B)[0])*pow(2,-1,m)%m
        if pow(d,p,m)==d:
            v=d%p;l=pow(v,(p-1)//2,p)
            rows.append(dict(r=j,D=v,lift=d,legendre=-1 if l==p-1 else l,scalar_power=pow(v,G,p),pass_scalar=pow(d,G,m)==m-1,root=pw(g,j,p)))
        A=mul(A,a);B=mul(B,b)
    assert len(rows)==3 and [v["r"] for v in rows if v["pass_scalar"]]==expected
    x,y,z=[v["D"] for v in rows];assert len({x,y,z})==3
    c0,c1,c2=(-x*y*z)%p,(x*y+x*z+y*z)%p,(-x-y-z)%p
    C=[[0,0,-c0%p],[1,0,-c1%p],[0,1,-c2%p]]
    M=mp(C,G,p)
    for i in range(3):M[i][i]=(M[i][i]+1)%p
    rr=rank(M,p)
    assert 3-rr==len(expected)
    product=x*y*z%p;disc=((x-y)*(x-z)*(y-z))**2%p
    return dict(p=p,S=S,G=G,rows=rows,scalar_cubic=[c0,c1,c2,1],product=product,product_character=pow(product,(p-1)//2,p),discriminant=disc,discriminant_character=pow(disc,(p-1)//2,p),matrix_rank=rr,kernel_dimension=3-rr)
out=dict(source_commit=source,scope="three archived prime controls, exact phase replay; no new prime scan or global separation",angular_positions=sum(s[1] for s in samples),results=[run(*s) for s in samples])
Path("multiphase_scalar_report.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps(out,indent=2))

