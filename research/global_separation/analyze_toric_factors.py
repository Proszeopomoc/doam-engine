#!/usr/bin/env python3
"""Incidence/factor certificates for the EXISTING toric counterexample sets.

Bezout forces a line/conic factor if it contains > d*degree distinct
mandatory points of a nonzero polynomial of total degree <= d.
This is a rigorous conditional factor argument, not a global Vojta cut.
After stripping forced factors, full rank mod a split prime certifies
nonexistence at the remaining degree. No recurrence indices are searched.
"""
import json, math
from fractions import Fraction as F
from collections import defaultdict, Counter
from pathlib import Path
import numpy as np
from construct_toric_cut import (mandatory_points, rat_holdout, gaussian_holdout,
    outside_lines, construct, P0, x, y, eval_gauss)
from decode_toric_cut import normalize
import sympy as sp

Z=(F(0),F(0)); ONE=(F(1),F(0)); K=(F(68),F(0))
def q(a,b=0): return F(a),F(b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def div(a,b):
    n=b[0]**2+b[1]**2
    assert n
    return (a[0]*b[0]+a[1]*b[1])/n,(a[1]*b[0]-a[0]*b[1])/n
def sym(a):return sp.Rational(a[0].numerator,a[0].denominator)+sp.I*sp.Rational(a[1].numerator,a[1].denominator)
def show(a):return [str(t) for t in a]
def pointshow(p):return [show(a) for a in p]
def on_p0(p):return any(a in (q(-1),q(-68)) for a in p)
def values(p):
    a,b=p
    return {'x':a,'y':b,'sum':add(a,b),'difference':sub(a,b),
        'product':mul(a,b),'ratio':div(a,b),'G':add(add(mul(a,b),add(a,b)),K)}
def degree(f):return 2 if f[0] in ('product','G') else 1
def expr(f):
    kind,c=f;c=sym(c)
    return {'x':x-c,'y':y-c,'sum':x+y-c,'difference':x-y-c,
        'product':x*y-c,'ratio':x-c*y,'G':x*y+x+y+68-c}[kind]
def incidences(points):
    out=defaultdict(set)
    for p in points:
        for kind,c in values(p).items():
            # G-c=(x+1)(y+1) for c=67; this is reducible.
            # Product-c always irreducible here because x,y !=0.
            if kind=='G' and c==q(67):continue
            out[(kind,c)].add(p)
    return out
def key(f):return (f[0],f[1])
def describe(f,n):return dict(family=f[0],value=show(f[1]),degree=degree(f),points=n,polynomial=str(expr(f)))
PRIME=65521
assert sp.isprime(PRIME)
IROOT=next(k for k in range(PRIME) if k*k%PRIME==PRIME-1)
def mod(a):
    return sum(int(z.numerator)*pow(int(z.denominator),-1,PRIME)*w for z,w in zip(a,(1,IROOT)))%PRIME
def rank_certificate(points,d):
    if d<0:return dict(degree=d,reason="negative degree",full_rank=True)
    mons=[(i,k-i) for k in range(d+1) for i in range(k+1)]
    ps=sorted(points)
    if len(ps)<len(mons):return dict(degree=d,rows=len(ps),columns=len(mons),full_rank=False,reason="too few rows")
    # Denominators in these fixed samples are <=4. Reduction Q(i)->Fp
    # applies to the evaluation entries after clearing denominators.
    A=np.array([[pow(mod(a),i,PRIME)*pow(mod(b),j,PRIME)%PRIME for i,j in mons]
        for a,b in ps],dtype=np.int64)
    r=0; rowids=list(range(len(ps))); pivots=[]
    for c in range(len(mons)):
        nz=np.flatnonzero(A[r:,c])
        if not len(nz):continue
        k=r+int(nz[0])
        if k!=r:
            A[[r,k]]=A[[k,r]]
            rowids[r],rowids[k]=rowids[k],rowids[r]
        A[r]=(A[r]*pow(int(A[r,c]),-1,PRIME))%PRIME
        A[r+1:]=(A[r+1:]-A[r+1:,c,None]*A[r])%PRIME
        pivots.append(c);r+=1
        if r==len(ps):break
    return dict(degree=d,rows=len(ps),columns=len(mons),rank=r,prime=PRIME,i_root=IROOT,
        full_rank=r==len(mons),pivot_columns=pivots,
        independent_points=[pointshow(ps[i]) for i in rowids[:r]])

def peel(points,cap,groups):
    todo=set(points);d=cap;steps=[]
    while todo and d>=0:
        choices=[(f,len(s&todo)) for f,s in groups.items()]
        forced=[(f,n) for f,n in choices if n>d*degree(f)]
        if not forced:break
        f,n=min(forced,key=lambda t:(-F(t[1],degree(t[0])),key(t[0])))
        steps.append(dict(**describe(f,n),remaining_degree_before=d,bezout_limit=d*degree(f)))
        todo-=groups[f];d-=degree(f)
    cert=rank_certificate(todo,d)
    return dict(initial_residual_degree=cap,forced=steps,remaining_points=len(todo),
        remaining_degree=d,rank_certificate=cert,excluded=cert['full_rank'])

def main():
    train_raw=[(p['x'],1,p['y'],1) for p in mandatory_points() if outside_lines(p['x'],1,p['y'],1)]
    Q,_=construct(train_raw,12)
    assert Q is not None
    P=sp.Poly(P0*Q.as_expr(),x,y,domain=sp.ZZ)
    rat={(q(F(a,b)),q(F(c,d))) for a,b,c,d in rat_holdout()}
    gauss={(q(*a),q(*b)) for a,b in gaussian_holdout()}
    train={(q(a),q(c)) for a,b,c,d in train_raw}
    rm={p for p in rat if P.eval({x:sym(p[0]),y:sym(p[1])})!=0}
    gm={p for p in gauss if eval_gauss(P,tuple(map(int,p[0])),tuple(map(int,p[1])))!=(0,0)}
    assert len(rm)==308 and len(gm)==268
    allp=rat|gauss|train
    residual={p for p in allp if not on_p0(p)}
    assert all(p[0]!=Z and p[1]!=Z for p in residual)
    swap=sum((b,a) in residual for a,b in residual)
    conj=sum(((a[0],-a[1]),(b[0],-b[1])) in residual for a,b in residual)
    groups=incidences(residual)
    top=sorted(groups,key=lambda f:(-F(len(groups[f]),degree(f)),key(f)))[:30]
    # Do NOT interpolate another larger polynomial. Derive conditional
    # factor constraints and rigorous exclusions by Bezout and rank.
    caps=list(range(8,25))
    proofs=[peel(residual,d,groups) for d in caps]
    # Independent rank certificates are replayable from points and pivot cols.
    result=dict(scope="EXACT NECESSARY CONDITIONS; NO GLOBAL VOJTA CERTIFICATE",
        reproduced_counterexamples={'rational':len(rm),'gaussian':len(gm)},
        unique_mandatory_points=len(allp),residual_points=len(residual),
        symmetry={'swap_closed_count':swap,'conjugation_closed_count':conj},
        top_incidence=[describe(f,len(groups[f])) for f in top],degree_proofs=proofs,
        minimum_residual_total_degree_at_least=max([7]+[d for d,p in zip(caps,proofs) if p['excluded']])+1)
    Path("toric_factor_certificate.json").write_text(json.dumps(result,indent=2)+"\n")
    print("REPRODUCED",len(rm),len(gm),"UNIQUE",len(allp),"RESIDUAL",len(residual))
    print("SYMMETRY",swap,conj)
    for f in top[:12]:print("INCIDENCE",json.dumps(describe(f,len(groups[f]))))
    for p in proofs:
        c=p["rank_certificate"]
        print("DEGREE",p["initial_residual_degree"],"FORCED",len(p["forced"]),"RESIDUAL_DEGREE",p["remaining_degree"],"POINTS",p["remaining_points"],"RANK",c.get("rank"),"/",c.get("columns"),"EXCLUDED",p["excluded"])
    print("LOWER_BOUND_RESIDUAL_DEGREE",result["minimum_residual_total_degree_at_least"])
if __name__=="__main__":main()
