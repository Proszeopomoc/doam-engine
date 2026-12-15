#!/usr/bin/env python3
"""Exact trace/quotient identities; no fit or global Skolem proof."""
import json
from fractions import Fraction as F
from pathlib import Path
import sympy as sp

def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c
def pw(z,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,z)
        z=mul(z,z);n//=2
    return r
def main():
    a,b,d,e,k=sp.symbols("a b d e k",real=True)
    t=(a*a+b*b)/(272*a*a)
    r=d/(34*a)
    assert sp.cancel(272*t-1-b*b/(a*a))==0
    assert sp.cancel(1156*a*a*(4*t-r*r)-(17*(a*a+b*b)-d*d))==0
    assert sp.expand((d*d+e*e-17*(a*a+b*b)).subs(d,-34*a-k))==sp.expand(e*e-17*b*b+1139*a*a+68*a*k+k*k)
    # Use same conservative complex Matveev prefactor as resultant audit.
    assert 3*30**6*3**6 < 2**42
    # Field degree 2; 1+ln(2)<2; A1=16, A2=4.
    assert 2**42*4*2*16*4 < 2**52
    assert 2*2**52==2**53
    # Exact check of fixed-domain identities; not a new index search.
    for n in range(0,66,2):
        a,b=pw((8,1),n)
        d,e=mul((4,1),pw((-4,7),n))
        N=65**n
        assert a*a+b*b==N and d*d+e*e==17*N
        assert a!=0
        t=F(N,272*a*a);r=F(d,34*a)
        assert t>=F(1,272)
        assert 272*t-1==F(b*b,a*a)
        assert 4*t-r*r==F(e*e,1156*a*a)
        assert 17*t==F(65**(n//2),4*a)**2
        u=n+68*a+2*d
        assert (1+r)**2/t==F((u-n)**2,17*N)
    # Boundary point x=y=-1+i sqrt(67), in the allowed chart.
    x=-1+sp.I*sp.sqrt(67);p=sp.expand(x*x);s=2*x
    assert sp.simplify(x*sp.conjugate(x))==68
    assert sp.simplify(p+s+68)==0
    assert sp.simplify(p+68)!=0
    assert sp.simplify(s/(p+68))==-1
    assert sp.simplify(p/(p+68)**2)==sp.Rational(1,4)
    report=dict(scope="EXACT IDENTITIES AND ANALYTIC OBSTRUCTION; NO GLOBAL NONZERO PROOF",
        symbolic_checks="PASS",even_readouts=33,
        matveev_constant_majorant="2^52",log_t_upper_coefficient="2^53",
        boundary_witness={"r":-1,"t":"1/4"},
        proof_status="Classical Matveev bound conditional only on cited standard theorem; density argument in accompanying note; not Lean audited.")
    Path("analytic_trace_bounds_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
