#!/usr/bin/env python3
"""Independent exact check of the toric Vojta candidate payload."""
from pathlib import Path
import json
import sympy as s
u,v,w,z,x,y=s.symbols('u v w z x y')
Z=[u,v,w,z]
B=u*z*(z+v+w+68*u)
assert s.Poly(B,*Z).total_degree()==3
assert s.expand(B.subs(dict(zip(Z,[1,x,y,x*y]))))==s.expand(x*y*(x*y+x+y+68))
a,b,c,d=s.symbols('a b c d')
S=[b*d,a*d,b*c,a*c]
assert s.expand(S[0]*S[3]-S[1]*S[2])==0
Bh=s.expand(B.subs(dict(zip(Z,S))))
assert s.expand(Bh-a*b*c*d*(a*c+a*d+b*c+68*b*d))==0
# Four coordinate corners avoid the (1,1) graph.
assert [(a*c+a*d+b*c+68*b*d).subs(dict(zip([a,b,c,d],p))) for p in [(1,0,1,0),(1,0,0,1),(0,1,1,0),(0,1,0,1)]]==[1,1,1,68]
assert 68-1==67
assert s.expand((x+1)*(x+68)*(y+1)*(y+68))==s.expand((x*x+69*x+68)*(y*y+69*y+68))
def mul(A,B):return (A[0]*B[0]-A[1]*B[1],A[0]*B[1]+A[1]*B[0])
def add(A,B):return A[0]+B[0],A[1]+B[1]
def pw(A,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,A)
        A=mul(A,A);n//=2
    return r
for n in range(0,129,2):
    X=mul((8,2),pw((2,-1),n));D=pw((2,1),n)
    Y=mul((8,-2),pw((3,2),n));E=pw((3,-2),n)
    seg=[mul(D,E),mul(X,E),mul(D,Y),mul(X,Y)]
    assert mul(seg[0],seg[3])==mul(seg[1],seg[2])
    G=add(add(seg[3],seg[1]),add(seg[2],mul((68,0),seg[0])))
    A=pw((8,1),n);BB=pw((-4,7),n)
    assert G==(136*A[0]+4*mul((4,1),BB)[0],0)
report={'scope':'syntactic candidate plus exact algebraic identities; NOT Problem.Encoded',
        'patches':1,'affine_arity':2,'segre_coordinates':4,'boundary_homogeneous_degree':3,
        'boundary_bidegree':[3,3],'log_canonical_bidegree':[1,1],
        'epsilon':[1,2],'relative_degree_bound':1,'prescribed_C':-1,
        'excluded_rational_primes':[2,5,13,17,67],
        'even_index_checks':65,'boundary_corner_values':[1,1,1,68],
        'trial_cut_validity':'false for C=-1; see negative control report'}
Path('toric_vojta_input_checks.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
