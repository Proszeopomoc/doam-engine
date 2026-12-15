#!/usr/bin/env python3
"""Check the actual joint-triangle obstruction at 7, no index search."""
import json
from pathlib import Path
import sympy as sp

def mul(a,b,p):
    return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def pw(a,n,p):
    z=(1,0)
    while n:
        if n&1:z=mul(z,a,p)
        a=mul(a,a,p);n//=2
    return z
def norm(a,p):return (a[0]**2+a[1]**2)%p
p=7
for a in [(2,-1),(3,2),(8,1),(-4,7)]:
    assert pw(a,48,p)==(1,0)
assert pow(5,48,p)==pow(13,48,p)==1
# All surviving indices have n=4 mod48, n=2 mod7.
n=100
U,V,A,B=[pw(a,n,p) for a in [(2,-1),(3,2),(8,1),(-4,7)]]
P=mul((34,0),A,p);Q=mul((4,1),B,p)
W13=((P[0]+Q[0])%p,(P[1]-Q[1])%p)
W5=((P[0]+Q[0])%p,(P[1]+Q[1])%p)
M,N=pow(5,n,p),pow(13,n,p)
q13=norm(W13,p)*pow(N,-1,p)%p
q5=norm(W5,p)*pow(M,-1,p)%p
D=(4624*M*q13-(1139*M+q13)**2)%p
squares=sorted({i*i%p for i in range(p)})
assert (n+2*(P[0]+Q[0]))%p==0
assert (N-M)%p==6 and 6 not in squares
assert D==2 and D in squares
assert q13==3 and q5==5 and q13*q5%p==1
# Exact Lagrange identity on the actual Gaussian vector, all n.
a,b=sp.symbols('a b', real=True)
C=34*(a+sp.I*b)+(4-sp.I)*(a-sp.I*b)
q=sp.expand(C*sp.conjugate(C))
M0=a*a+b*b
square=68*sp.im((4+sp.I)*(a+sp.I*b)**2)
assert sp.expand(4624*M0*q-(1139*M0+q)**2-square**2)==0
report={"scope":"Archived triangle identity and mod-7 compatibility; no new nonzero proof",
"gate":"n=4 mod48, n=2 mod7","representative":n,"U":U,"V":V,"A":A,"B":B,"P":P,"Q":Q,
"W13":W13,"W5":W5,"norm_5_power":M,"norm_13_power":N,"q13":q13,"q5":q5,
"norm_difference_mod7":(N-M)%p,"triangle_discriminant_mod7":D,"squares_mod7":squares,
"exact_lagrange_identity":"PASS","period_checks":"PASS","conclusion":"Artificial norm difference nonsquare does not imply actual triangle discriminant nonsquare. The actual reduced triangle discriminant is a square identically; reconstructed candidate q* remains an index-dependent test."}
Path("triangle_mod7_review.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps(report,indent=2))
