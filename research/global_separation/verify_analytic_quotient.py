#!/usr/bin/env python3
"""Analytic reciprocal quotient for the same toric problem.
Exact identities; no fit, no new recurrence search, no global cut claim.
"""
import json
from pathlib import Path
from fractions import Fraction as F
import sympy as sp
from analyze_toric_factors import q,add,sub,mul,div,neg,on_p0
from construct_toric_cut import rat_holdout,gaussian_holdout,mandatory
from construct_symmetric_cut import invariant,values,conj
from decode_toric_cut import mandatory_points

s,p,c,r,t=sp.symbols("s p c r t")
K=68
G=p+s+K
D=s*s-4*p
R=s/(p+K)
T=p/(p+K)**2
inv={s:K*s/p,p:K*K/p}
def same(a,b):
    assert sp.cancel(a-b)==0,(a,b)
def check(z,form,scale):
    pair=(z-c)*(z.subs(inv,simultaneous=True)-c)
    same(scale*pair,form.subs({r:R,t:T},simultaneous=True))
def power(a,n):
    b=q(1)
    while n:
        if n&1:b=mul(b,a)
        a=mul(a,a);n//=2
    return b
def real(a):
    assert a[1]==0
    return a[0]

def main():
    same(R.subs(inv,simultaneous=True),R)
    same(T.subs(inv,simultaneous=True),T)
    same(G**2/p,((1+r)**2/t).subs({r:R,t:T},simultaneous=True))
    same(G.subs(inv,simultaneous=True),K*G/p)
    check(s,K*r*r-c*r+c*c*t,T)
    check(p,(c+K)**2*t-c,T)
    check(G,K*(1+r)**2-c*(1+r)+c*c*t,T)
    check(D,K*K*(r*r-4*t)**2-c*(r*r-4*t)*(1-2*K*t)+c*c*t*t,T*T)
    P0=(p+s+1)*(p+K*s+K*K)
    same(T*P0/p,(1+69*r+68*r*r+4489*t).subs({r:R,t:T},simultaneous=True))
    # Exact inverse fibre relation: p solves this quadratic, and s=r(p+68).
    same((t*p*p+(136*t-1)*p+4624*t).subs(t,T),0)
    # Check orbit arithmetic exactly; identity holds for all even n by
    # homogeneous G_h=2(u(n)-n), |DE|^2=65^n and conjugation.
    for n in range(0,66,2):
        X=mul(q(8,2),power(q(2,-1),n))
        denX=power(q(2,1),n)
        Y=mul(q(8,-2),power(q(3,2),n))
        denY=power(q(3,-2),n)
        a,b=div(X,denX),div(Y,denY)
        pp,ss=mul(a,b),add(a,b)
        zz=add(pp,q(68))
        rr=real(div(ss,zz))
        tt=real(div(pp,mul(zz,zz)))
        assert tt>=F(1,272)
        assert mul(a,conj(a))==q(68) and mul(b,conj(b))==q(68)
        gn=add(add(pp,ss),q(68))
        j=real(div(mul(gn,gn),pp))
        U=68*power(q(8,1),n)[0]+2*mul(q(4,1),power(q(-4,7),n))[0]
        assert j==(1+rr)**2/tt==F(U*U,17*65**n)
    # Replay existing factor list, not new interpolation. Its reciprocal
    # closure is a theorem: if P(z)=0, P(z)P(I(z))=0 at z and I(z).
    source=Path(__file__).with_name("archived_symmetric_cut_49525822785.json")
    old=json.loads(source.read_text(encoding="utf-8"))
    chosen={(f["family"],tuple(F(a) for a in f["value"])) for f in old["factors"]}
    def hit(z):
        if on_p0(z):return True
        return any((k,min(v,conj(v))) in chosen for k,v in values(*invariant(*z)).items())
    def invert(z):return tuple(div(q(68),a) for a in z)
    rp={(q(F(a,b)),q(F(c,d))) for a,b,c,d in rat_holdout()}
    gp={(q(*a),q(*b)) for a,b in gaussian_holdout()}
    tp={(q(v["x"]),q(v["y"])) for v in mandatory_points()}
    allp=rp|gp|tp
    assert len(allp)==814 and all(hit(z) for z in allp)
    hold=set()
    for z in rp:
        w=invert(z)
        if w in allp or on_p0(w):continue
        a,b=w[0][0],w[1][0]
        if mandatory(a.numerator,a.denominator,b.numerator,b.denominator):hold.add(w)
    assert len(hold)==355
    before=sum(not hit(z) for z in hold)
    after=sum(not(hit(z) or hit(invert(z))) for z in hold)
    assert before==341 and after==0
    result=dict(scope="EXACT QUOTIENT IDENTITIES AND SYMMETRY CLOSURE ONLY; NOT GLOBAL CUT",
        symbolic_identities="PASS",even_orbit_readouts=33,
        old_candidate_total_degree_upper_bound=143,
        reciprocal_product_degree_upper_bound=3*143,
        original_covered_points=len(allp),reciprocal_points=len(hold),
        misses_before=before,misses_after=after,
        independent_validation=False,
        note="All reciprocal holdout points are images of previously covered points; closure is analytic, not independent evidence. Global arithmetic inequality and certified cut remain open.")
    Path("analytic_quotient_report.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8",newline="\n")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
