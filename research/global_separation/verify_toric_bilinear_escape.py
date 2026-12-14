#!/usr/bin/env python3
"""Replay homogeneous two-orbit identities and verify the algebraic elimination.
Finite tests only; general proof in TORIC_BILINEAR_ESCAPE.md."""
from pathlib import Path
import json
from itertools import product
import sympy as s
I=s.I
U=2-I;V=3+2*I;C=4+I
assert s.expand(U*V)==8+I
assert s.expand(-U*s.conjugate(V))==-4+7*I
a,b,c,d,X,D,Y,E=s.symbols('a b c d X D Y E')
G=(X+D)*Y+(X+68*D)*E
P=(a*X+c*D)*Y+(b*X+d*D)*E
Q=(a*X+c*D)*(X+68*D)-(X+D)*(b*X+d*D)
assert s.expand((a*X+c*D)*G-(X+D)*P-E*Q)==0
assert s.expand((1+I)*U-s.conjugate(U))==1
assert s.expand((4-I)*s.conjugate(U)-2*C)==1
def mul(z,w):
    return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def norm(z):return z[0]**2+z[1]**2
def pw(z,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,z)
        z=mul(z,z);n//=2
    return r
def conj(z):return z[0],-z[1]
def scale(z,m):return mul(z,(m,0))
for n in range(0,513,2):
    u,v=(2,-1),(3,2)
    x=mul((8,2),pw(u,n)); denx=pw(conj(u),n)
    y=mul((8,-2),pw(v,n)); deny=pw(conj(v),n)
    g=add(add(mul(x,y),mul(x,deny)),add(mul(denx,y),scale(mul(denx,deny),68)))
    aa=pw((8,1),n);bb=pw((-4,7),n)
    hard=n+68*aa[0]+2*mul((4,1),bb)[0]
    assert g==(2*(hard-n),0)
    assert (norm(x),norm(denx),norm(deny))==(68*5**n,5**n,13**n)
# Induction for k>=1024: 2208*(k+1)^2 < 2*2208*k^2.
assert 2208*1024**2<2**1024
assert 2*1024**2>1025**2
# Independent symbolic relation on the actual complex orbital radii:
# |x+68|^2=68|x+1|^2 whenever |x|^2=68.
r,t=s.symbols('r t',real=True)
assert s.expand((r+68)**2+t**2-68*((r+1)**2+t**2))==-67*(r*r+t*t-68)
report={'exact_symbolic_elimination':True,'homogeneous_readout_even_indices':257,
        'gaussian_bezout_seeds':2,'norm_cut_budget':'max N(a,b,c,d) <= 2^k, n=2k, k>=1024',
        'radius_identity':True,'scope':'Bilinear cuts only; no arithmetic height constant or global nonvanishing.'}
Path('toric_bilinear_escape_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
