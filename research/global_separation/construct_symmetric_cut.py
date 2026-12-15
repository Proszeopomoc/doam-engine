#!/usr/bin/env python3
"""Symmetric quotient construction, not a global exceptional-cut proof.

All valid cuts can be symmetrized by multiplication with swapped and
coefficient-conjugated copies. This increases degree (at most fourfold);
it does not assert that a minimal cut is symmetric.
"""
import json
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import sympy as sp
from analyze_toric_factors import q,add,sub,mul,sym,show,on_p0
from construct_toric_cut import rat_holdout,gaussian_holdout,mandatory
from decode_toric_cut import mandatory_points
s,p=sp.symbols("s p")
x,y=sp.symbols("x y")
def conj(a):return a[0],-a[1]
def orbit(a,b):
    # swap already eliminated by elementary symmetric coordinates
    return min((a,b),(conj(a),conj(b)))
def invariant(a,b):return orbit(add(a,b),mul(a,b))
def realpoly(z,c):
    a,b=c
    return z-sym(c) if not b else (z-sym(c))*(z-sym(conj(c)))
def values(a,b):
    return {"s":a,"p":b,"G":add(add(a,b),q(68)),
            "discriminant":sub(mul(a,a),mul(q(4),b))}
exprs={"s":s,"p":p,"G":s+p+68,"discriminant":s*s-4*p}
weights={"s":1,"p":2,"G":2,"discriminant":2}
def main():
    rp={(q(F(a,b)),q(F(c,d))) for a,b,c,d in rat_holdout()}
    gp={(q(*a),q(*b)) for a,b in gaussian_holdout()}
    tp={(q(r["x"]),q(r["y"])) for r in mandatory_points()}
    allp=rp|gp|tp
    residual={z for z in allp if not on_p0(z)}
    assert len(residual)==623
    quotient={invariant(*z) for z in residual}
    # Exact inverse up to swap: roots of T^2-sT+p.
    for a,b in residual:
        ss,pp=add(a,b),mul(a,b)
        assert sub(add(mul(a,a),pp),mul(ss,a))==q(0)
        assert sub(add(mul(b,b),pp),mul(ss,b))==q(0)
    groups=defaultdict(set)
    for z in quotient:
        for k,v in values(*z).items():
            groups[(k,min(v,conj(v)))].add(z)
    # Construct via shared algebraic factors, not another dense fit.
    todo=set(quotient); chosen=[]
    while todo:
        best=None
        for (k,v),pts in groups.items():
            n=len(pts&todo)
            if not n:continue
            w=weights[k]*(2 if v[1] else 1)
            key=(-F(n,w),w,k,v)
            if best is None or key<best[0]:best=(key,k,v,n,w)
        _,k,v,n,w=best
        chosen.append((k,v,n,w))
        todo-=groups[(k,v)]
    factors=[sp.Poly(realpoly(exprs[k],v).expand(),s,p,domain=sp.QQ).clear_denoms()[1].primitive()[1] for k,v,n,w in chosen]
    # Keep factorized representation to avoid huge dense polynomial.
    assert all(any(min(v,conj(v))==c for k,c,_,_ in chosen for kk,v in values(*z).items() if kk==k) for z in quotient)
    weighted=sum(w for _,_,_,w in chosen)
    # P0=(p+s+1)(p+68*s+4624). Four known mandatory lines.
    assert sp.expand((p+s+1)*(p+68*s+4624)).subs({s:x+y,p:x*y}).expand()==sp.expand((x+1)*(x+68)*(y+1)*(y+68))
    # Independent reciprocal holdout: S contains all primes of 68.
    # G(68/x,68/y)=68*G(x,y)/(xy). Recheck the height condition,
    # do not assume it is invariant. Rational points only.
    G=lambda a,b:a*b+a+b+68
    misses=set(); hold=set()
    for (a0,_),(b0,_) in rp:
        a,b=68/a0,68/b0
        assert G(a,b)==68*G(a0,b0)/(a0*b0)
        pt=(q(a),q(b))
        if pt in allp or on_p0(pt):continue
        if not mandatory(a.numerator,a.denominator,b.numerator,b.denominator):continue
        hold.add(pt)
        z=invariant(*pt)
        if not any(min(v,conj(v))==c for k,c,_,_ in chosen for kk,v in values(*z).items() if kk==k):
            misses.add(pt)
    # Conservative coefficient bound via l1 product after substitution.
    l1=1
    for f in factors:
        poly=sp.Poly(f.as_expr().subs({s:x+y,p:x*y}),x,y,domain=sp.QQ)
        assert all(c.q==1 for c in poly.coeffs())
        l1*=sum(abs(int(c)) for c in poly.coeffs())
    l1*=70**2*69**2 # conservative bound on four linear factors
    assert 2*(weighted+4)<=2**100 and l1.bit_length()<=2**100
    report={"scope":"FINITE CONSTRUCTION ONLY; NO GLOBAL VOJTA CERTIFICATE",
        "original_residual_points":len(residual),"quotient_points":len(quotient),
        "reduction_ratio":len(residual)/len(quotient),"factor_count":len(chosen),
        "weighted_residual_degree":weighted,"total_degree_upper_bound":weighted+4,
        "log_height_upper_bound_bits":l1.bit_length(),
        "factors":[{"family":k,"value":show(v),"new_quotient_points":n,"weighted_degree":w,"polynomial":str(f.as_expr())} for (k,v,n,w),f in zip(chosen,factors)],
        "reciprocal_holdout_points":len(hold),"reciprocal_misses":len(misses),
        "counterexamples":[[show(a),show(b)] for a,b in sorted(misses)[:20]],
        "status":"REFUTED" if misses else "NOT_REFUTED_BUT_UNCERTIFIED"}
    Path("symmetric_cut_report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="factors"},indent=2))
    print("SHARED_FACTORS",json.dumps(report["factors"][:15]))
if __name__=="__main__":main()
