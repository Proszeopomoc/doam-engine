#!/usr/bin/env python3
"""Exact rational chart identities, independent of the Vojta solver."""
import json
from pathlib import Path
from math import gcd
import sympy as sp
t,s,x,y=sp.symbols('t s x y')
I=sp.I
C=8+2*I;D=8-2*I
F=38-t+s-30*t*s
X=C*(1+I*t)/(1-I*t);Y=D*(1+I*s)/(1-I*s)
assert sp.cancel((X*Y+X+Y+68)*(1-I*t)*(1-I*s)-4*F)==0
assert sp.cancel(-I*(X-C)/(X+C)-t)==0
assert sp.cancel(-I*(Y-D)/(Y+D)-s)==0
a,b,c,d=sp.symbols('a b c d')
q=[a*c,b*c,a*d,b*d]
B=sum(z*z for z in q)*(38*q[0]-q[1]+q[2]-30*q[3])
assert sp.expand(B-(a*a+b*b)*(c*c+d*d)*(38*a*c-b*c+a*d-30*b*d))==0
assert 38*(-30)-(-1)*1==-1139==-17*67
assert all(F.subs({t:u,s:v})!=0 for u in (I,-I) for v in (I,-I))
def mul(A,B):return (A[0]*B[0]-A[1]*B[1],A[0]*B[1]+A[1]*B[0])
def pw(A,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,A)
        A=mul(A,A);n//=2
    return r
for n in range(513):
    a,b=pw((2,-1),n);c,d=pw((3,2),n)
    assert a and c
    assert gcd(a,b)==gcd(c,d)==1
    z=[a*c,b*c,a*d,b*d]
    assert gcd(*z)==1
    assert sum(v*v for v in z)==65**n
    assert 4*max(abs(v) for v in z)**2>=65**n
    if n%2==0:
        A=pw((8,1),n);B=pw((-4,7),n)
        hard=n+68*A[0]+2*mul((4,1),B)[0]
        f=38*a*c-b*c+a*d-30*b*d
        assert hard==n+2*f
# Safe transformed cut budget log H' <= h + 2 log(L+1) + L log10.
L=2**97
assert L+2*(98)+3*L<2**100
# ln n<= n/2 for n>=2. h/2>n-1/2, RHS <69+n/2.
assert 2*256-1>138+256
report={'indices_checked':513,'even_readouts_checked':257,
        'base_field':'Q','relative_degree':1,'discriminant_term':0,
        'excluded_places':[],'C':64,'epsilon':[1,2],
        'homogeneous_boundary_degree':3,'graph_determinant':-1139,
        'safe_rational_cut_degree_and_log_height_exponent':97,
        'scope':'Exact identities and finite checks; no full Encoded, cut or global proof'}
Path('toric_rational_checks.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
