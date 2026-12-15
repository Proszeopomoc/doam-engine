#!/usr/bin/env python3
"""Construct explicit toric cut candidates, not a proof of Vojta.
The four mandatory line factors follow from infinite exact families;
the residual is constructed by exact polynomial interpolation.
Independent rational and Gaussian-integer holdouts may refute candidates.
No change to the original solver or recurrence.
"""
import json, math
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import sympy as sp
from decode_toric_cut import mandatory_points, normalize, radical_out
x,y=sp.symbols("x y")
P0=(x+1)*(x+68)*(y+1)*(y+68)
L=2**100

@lru_cache(maxsize=None)
def rad(n):
    return radical_out(n)

def mandatory(a,b,c,d):
    # x=a/b, y=c/d reduced, b,d positive.
    G=a*c+a*d+b*c+68*b*d
    if not a*c*G:return False
    H=max(abs(a),b)*max(abs(c),d)
    R=rad(abs(a*b*c*d*G))
    return H>=R*R

def outside_lines(a,b,c,d):
    return (a+b)*(a+68*b)*(c+d)*(c+68*d)!=0

def rat_holdout():
    vals=sorted({Fraction(a,b) for a in range(-12,13) if a for b in range(1,5)})
    for a in vals:
        for b in vals:
            p=(a.numerator,a.denominator,b.numerator,b.denominator)
            if mandatory(*p):yield p

def rankmod(rows,p=1000000007):
    basis={}
    for row in rows:
        a=[int(t)%p for t in row]
        for j in sorted(basis):
            if a[j]:
                c=a[j];a=[(u-c*v)%p for u,v in zip(a,basis[j])]
        j=next((k for k,v in enumerate(a) if v),None)
        if j is not None:
            c=pow(a[j],-1,p);basis[j]=[v*c%p for v in a]
    return len(basis)

def row_for(p,mons,d):
    a,b,c,e=p
    return [a**i*b**(d-i)*c**j*e**(d-j) for i,j in mons]

def construct(points,cap):
    # Exact nullspace; full rank modulo p proves no rational or Q(i)
    # solution at that degree. A rank deficiency alone proves nothing.
    audit=[]
    for d in range(cap+1):
        mons=[(i,k-i) for k in range(d+1) for i in range(k+1)]
        rows=[row_for(p,mons,d) for p in points]
        rank=rankmod(rows)
        audit.append(dict(total_degree=d,monomials=len(mons),modular_rank=rank))
        if rank==len(mons):continue
        ns=sp.Matrix(rows).nullspace()
        if not ns:continue
        candidates=[]
        for v in ns:
            denom=math.lcm(*(int(t.q) for t in v))
            ints=[int(t*denom) for t in v]
            g=math.gcd(*ints);ints=[t//g for t in ints]
            candidates.append((max(map(abs,ints)),sum(t!=0 for t in ints),ints))
        ints=min(candidates)[2]
        q=sp.Poly(sum(t*x**i*y**j for t,(i,j) in zip(ints,mons)),x,y,domain=sp.ZZ)
        assert not q.is_zero
        assert all(sum(a*b for a,b in zip(row,ints))==0 for row in rows)
        return q,audit
    return None,audit

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def norm(a):return a[0]*a[0]+a[1]*a[1]
def power(a,n):
    r=(1,0)
    for _ in range(n):r=mul(r,a)
    return r
def eval_gauss(poly,a,b):
    r=(0,0)
    for (i,j),c in poly.terms():r=add(r,mul((int(c),0),mul(power(a,i),power(b,j))))
    return r
def gaussian_holdout():
    # For Gaussian integers, h/2=(log N(x)+log N(y))/4.
    # Contact <= log rad_out(N(xyG)), hence sufficient Nx*Ny>=R^4.
    v=[(a,b) for a in range(-4,5) for b in range(-4,5) if a or b]
    for a in v:
        for b in v:
            if a[1]==b[1]==0:continue
            g=add(add(mul(a,b),add(a,b)),(68,0))
            if g==(0,0):continue
            R=rad(norm(a)*norm(b)*norm(g))
            if norm(a)*norm(b)>=R**4:yield a,b

def main():
    # Infinite families: x=-1 or -68 and y=2^k (k>=1), and swaps.
    # G=67 or -67*y; all contact primes are in S. h grows unboundedly.
    # Thus EVERY valid arithmetic cut contains these four lines, by
    # the univariate root bound. The residual may be searched separately.
    assert sp.expand((x*y+x+y+68).subs(x,-1))==67
    assert sp.expand((x*y+x+y+68).subs(x,-68))==-67*y
    train=[(p['x'],1,p['y'],1) for p in mandatory_points() if outside_lines(p['x'],1,p['y'],1)]
    assert len(train)==47
    q,audit=construct(train,12)
    assert q is not None
    P=sp.Poly(P0*q.as_expr(),x,y,domain=sp.ZZ)
    terms=[([0]*i+[1]*j,[(int(c),1)]) for (i,j),c in P.terms()]
    cut=[0,terms]
    checked=normalize(cut)
    assert not checked['missed_mandatory_points']
    assert checked['fits_sufficient_resultant_budget']
    hold=[p for p in rat_holdout() if p not in set(train)]
    misses=[]
    for a,b,c,d in hold:
        if sum(int(co)*a**i*b**(P.degree(x)-i)*c**j*d**(P.degree(y)-j)
               for (i,j),co in P.terms())!=0:misses.append([a,b,c,d])
    gh=list(gaussian_holdout())
    gm=[(a,b) for a,b in gh if eval_gauss(P,a,b)!=(0,0)]
    report=dict(scope="EXPLICIT CONSTRUCTION ONLY; NO GLOBAL VOJTA CERTIFICATE",
        mandatory_line_factors=["x+1","x+68","y+1","y+68"],
        training_residual_points=len(train),degree_audit=audit,
        residual=str(q.as_expr()),candidate=str(P.as_expr()),
        rational_holdout_count=len(hold),rational_holdout_misses=len(misses),
        rational_counterexamples=misses[:12],gaussian_holdout_count=len(gh),
        gaussian_holdout_misses=len(gm),gaussian_counterexamples=gm[:12],
        status="REFUTED" if misses or gm else "NOT_REFUTED_BUT_UNCERTIFIED",
        degree_sum=checked['degree_sum'],max_squared_norm_bits=checked['max_squared_norm_bits'])
    Path("direct_cut_candidate.json").write_text(json.dumps(cut,indent=2)+"\n")
    Path("direct_cut_report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
