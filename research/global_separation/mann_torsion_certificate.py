#!/usr/bin/env python3
"""All-order torsion nonvanishing: exact finite certificate after Mann.
The minimal-relation reduction is proved in GLOBAL_MANN_TORSION.md.
This script checks the original coefficients, the Phi_30 table,
the 625 integer obstructions, and an independent two-pair search.
"""
from itertools import product
from pathlib import Path
import json
import sympy as sp

# Use exact Gaussian integer pairs rather than floating-point complex.
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def pw(a,n):
    r=(1,0)
    for _ in range(n):r=mul(r,a)
    return r
CA=mul((34,0),pw((8,1),4))
CB=mul((4,1),pw((-4,7),4))
assert CA==(126242,68544) and CB==(-11884,12737)

phi=[1,1,0,-1,-1,-1,0,1,1]
def step(v):
    return [-v[7],v[0]-v[7],v[1],v[2]+v[7],v[3]+v[7],
            v[4]+v[7],v[5],v[6]-v[7]]
roots=[[1,0,0,0,0,0,0,0]]
for _ in range(29):roots.append(step(roots[-1]))
assert step(roots[-1])==roots[0]
x=sp.symbols('x')
f=sp.Poly(sp.cyclotomic_poly(30,x),x,domain=sp.ZZ)
assert list(map(int,f.all_coeffs()[::-1]))==phi
for k,r in enumerate(roots):
    rem=sp.Poly(x**k,x,domain=sp.ZZ).rem(f)
    assert r==[int(rem.nth(i)) for i in range(8)]
assert all(abs(z)<=1 for row in roots for z in row)
coefficients=[126242,68544,11884,12737]
sums=[(v,4+sum(c*y for c,y in zip(coefficients,v)))
      for v in product(range(-2,3),repeat=4)]
assert len(sums)==625 and all(value!=0 for _,value in sums)
zero=(0,)*8
def choices(a,b):
    return [zero]+[tuple(c*y for y in z) for c in (a,b) for z in roots]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
L={add(a,b) for a,b in product(choices(*coefficients[:2]),repeat=2)}
R={add(a,b) for a,b in product(choices(*coefficients[2:]),repeat=2)}
target=(-4,)+(0,)*7
assert not any(tuple(x-y for x,y in zip(target,a)) in R for a in L)
# Exact norm margin: 4+2*34*65^2+2*5*65^2<330000.
assert 4+2*34*65**2+2*5*65**2==329554<330000
assert 998**2>330000
report={'gaussian_coefficients':[CA,CB],'cyclotomic_30_low_first':phi,
        'root_coordinates':roots,'max_absolute_coordinate':1,
        'coefficient_combinations':len(sums),'zero_combinations':[],
        'min_absolute_nonzero_combination':min(abs(v) for _,v in sums),
        'distinct_pair_sums':[len(L),len(R)],'matching_pair_sums':0,
        'coefficient_norm_margin':329554,'norm_bound_base':330000,
        'all_order_mann_reduction':'See GLOBAL_MANN_TORSION.md; not a Lean theorem.'}
Path('mann_torsion_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({k:v for k,v in report.items() if k!='root_coordinates'},sort_keys=True))
