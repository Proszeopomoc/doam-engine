#!/usr/bin/env python3
"""One-variable elimination on reciprocal quotient. Exact algebra checks.
Does not certify an exceptional cut or prove global nonvanishing."""
import json
from pathlib import Path
import sympy as sp

x,y,s,p,r,t,z,w=sp.symbols("x y s p r t z w")
K=68
L=2**100

def direct(H):
    # Work in translated coordinate z=1+r. Remove its exact powers.
    f=sp.Poly(H.subs(r,z-1),z,t,domain=sp.QQ_I)
    assert not f.is_zero
    k=min(i for (i,j),c in f.terms())
    q=sp.Poly.from_dict({(i-k,j):c for (i,j),c in f.terms()},(z,t),domain=sp.QQ_I)
    R=sp.Poly(q.as_expr().subs(z,0),t,domain=sp.QQ_I)
    assert not R.is_zero
    m=R.degree()
    W=sp.Poly(sum(c*w**j*(K*(1+w)**2)**(m-j) for (j,),c in R.terms()),w,domain=sp.QQ_I)
    assert not W.is_zero and W.degree()<=2*m
    assert sp.cancel(R.as_expr().subs(t,w/(K*(1+w)**2))-W.as_expr()/(K*(1+w)**2)**m)==0
    return k,q,R,W

def quotient_norm(P):
    S=sp.Poly(P*P.xreplace({x:y,y:x}),x,y,domain=sp.QQ_I)
    v=sp.symmetrize(S.as_expr(),[x,y],formal=True)
    sym,rem,mapping=v
    assert rem==0 and sym!=0
    S2=sym.subs({mapping[0][0]:s,mapping[1][0]:p})
    assert sp.expand(S2.subs({s:x+y,p:x*y},simultaneous=True)-S.as_expr())==0
    E=sp.expand(S2.subs(s,r*(p+K)))
    H=sp.resultant(E,t*p*p+(136*t-1)*p+4624*t,p)
    assert H!=0
    rv=(x+y)/(x*y+K); tv=x*y/(x*y+K)**2
    # Resultant must vanish on the original cut. Verify after clearing
    # denominators by exact division over Q(i).
    num=sp.fraction(sp.cancel(H.subs({r:rv,t:tv},simultaneous=True)))[0]
    assert sp.Poly(num,x,y,domain=sp.QQ_I).rem(sp.Poly(P,x,y,domain=sp.QQ_I)).is_zero
    return H

def main():
    Hs=[r+1, (r+1)**3*(t+2),r*r+2*r+t, (r+1)*((r+1)*t**3+2*t-7),
        (r+1)**2*(t**2+sp.I*t+2), 1+69*r+68*r*r+4489*t]
    data=[]
    for H in Hs:
        k,Q,R,W=direct(H)
        data.append({"H":str(H),"removed_boundary_power":k,"R":str(R.as_expr()),"W":str(W.as_expr())})
    inputs=[x+1, x*y+x+y+68, x-y, x+sp.I*y+2, (x+1)*(y+68)]
    lifts=[]
    for P in inputs:
        H=quotient_norm(P)
        k,Q,R,W=direct(H)
        lifts.append({"P":str(P),"H":str(H),"boundary_power":k,"W":str(W.as_expr())})
    # Explicit conservative integer budget for complex Matveev.
    # D<=4L, h(alpha)<5, h(root)<=20L, A1=32L,A2=128L^2.
    assert 3*30**6*3**6<2**42
    assert 4*L==2**102 and (4*L)**2==2**204
    assert 32*L==2**105 and 128*L**2==2**207
    assert 2**42*2**204*2**7*2**105*2**207==2**565
    assert (2*L)*2**566==2**667
    assert 2**667+6*L<2**668
    assert 2**53*(L+1)+4*L+1<2**156
    assert 2**671*(1024+4)<2**1024
    report={"scope":"CONDITIONAL QUOTIENT CUT ESCAPE, NOT A CERTIFIED CUT OR GLOBAL NONZERO",
        "direct_identity_checks":data,"quotient_norm_checks":lifts,
        "parameter_budget":"2^100","tail_start":"2^1024","matveev_prefactor":"2^565",
        "lower_log_R_coefficient":"2^668","upper_log_R_coefficient":"2^156",
        "symbolic_and_integer_checks":"PASS","lean_audit":"not performed"}
    Path("quotient_boundary_escape_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
    print(json.dumps({k:v for k,v in report.items() if not k.endswith("_checks")},indent=2))
    print("DIRECT",len(data),"NORM_LIFTS",len(lifts))
if __name__=="__main__":main()
