#!/usr/bin/env python3
"""Verify the polynomial exclusion using only standard Python integers."""
import json,re,sys
from pathlib import Path
sys.set_int_max_str_digits(0)
a=json.loads(Path('contact13_polynomial_lattice_results.json').read_text())
b=json.loads(Path('contact13_dual_certificate.json').read_text())
m=int(b['modulus']); r=int(b['residue']); D=b['degree_max']; d=D+1
assert D==16 and b['precision']==2048 and m==13**2048
assert int(a['residue'])==r and int(a['modulus'])==m
src=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8')
n=int(re.search(r'^def r : Nat := (\d+)',src,re.M).group(1))
I=int(re.search(r'^def J : Int := (\d+)',src,re.M).group(1))%m
assert n%48==4 and n%m==r and (I*I+1)%m==0 and I%13==5
assert (n+34*pow(8-I,n%(12*m),m)+(4+I)*pow(-4+7*I,n%(12*m),m))%m==0
R=[[int(x) for x in row] for row in a['reduced_basis']]
T=[[int(x) for x in row] for row in b['dual_matrix']]
assert len(R)==len(T)==d and all(len(row)==d for row in R+T)
for i in range(d):
    for j in range(d):
        assert sum(T[i][k]*R[k][j] for k in range(d))==(m if i==j else 0)
        assert (T[i][j]-pow(r,i,m)*T[0][j])%m==0
sums=[sum(abs(T[i][j]) for i in range(d)) for j in range(d)]
H=int(b['certified_coefficient_cap'])
assert sums==list(map(int,b['column_absolute_sums']))
assert H>=2**440 and H*max(sums)<m
# For row a with |a_i|<=H and sum a_i*r^i=0 mod m:
# each (a*T)_j is divisible by m and |(a*T)_j|<m, hence a*T=0;
# T*R=mI then gives a=0. All the finite premises were checked above.
print('PASS: pure integer dual identity, residue checks, and coefficient cap')
