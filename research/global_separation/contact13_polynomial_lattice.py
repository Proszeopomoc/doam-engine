#!/usr/bin/env python3
"""Exact exclusion of small polynomial relations at the archived 13-adic residue.
No extra root digits, no assumption of algebraicity or global nonvanishing.
"""
import json,re,sys
from pathlib import Path
from fractions import Fraction
from math import gcd
sys.set_int_max_str_digits(0)
sys.path.insert(0,r'D:\SKOLEM_NEW_HARD_DEPS')
from flint import fmpz_mat

P=13;PREC=2048;D=16;HEIGHT=2**256
M=P**PREC
src=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8')
r=int(re.search(r'^def r : Nat := (\d+)',src,re.M).group(1))%M
J=int(re.search(r'^def J : Int := (\d+)',src,re.M).group(1))%M
assert (J*J+1)%M==0 and J%13==5
assert r%13==6
n=int(re.search(r'^def r : Nat := (\d+)',src,re.M).group(1))
assert n%48==4
assert (n+34*pow(8-J,n%(12*M),M)+(4+J)*pow(-4+7*J,n%(12*M),M))%M==0

basis=[[M]+[0]*D]
for k in range(1,D+1):
    row=[-pow(r,k,M)]+[0]*D;row[k]=1;basis.append(row)
B=fmpz_mat(basis)
R=B.lll()
rows=[[int(R[i,j]) for j in range(D+1)] for i in range(D+1)]
assert abs(int(R.det()))==M
assert all(sum(c*pow(r,k,M) for k,c in enumerate(row))%M==0 for row in rows)
# Every nonzero vector has norm >= the smallest Gram-Schmidt norm
# (take the largest index with nonzero integer coordinate in this basis).
# Fraction-free Gram determinants via exact Flint matrices.
# det(G_k)/det(G_(k-1)) equals ||b_k^*||^2.
G=R*R.transpose()
dets=[1]
for k in range(1,D+2):
    dets.append(int(fmpz_mat([[G[i,j] for j in range(k)] for i in range(k)]).det()))
assert all(z>0 for z in dets)
assert dets[-1]==M*M
lower=min(Fraction(dets[k],dets[k-1]) for k in range(1,D+2))
upper=(D+1)*HEIGHT**2
assert lower>upper
report={'prime':P,'precision':PREC,'degree_max':D,'height_max':str(HEIGHT),
        'residue':str(r),'modulus':str(M),'reduced_basis':[[str(c) for c in row] for row in rows],
        'gram_determinants':[str(z) for z in dets],
        'lower_squared_norm_numerator':str(lower.numerator),
        'lower_squared_norm_denominator':str(lower.denominator),
        'upper_squared_norm':str(upper),
        'strict_margin_bits_floor':(lower.numerator//(lower.denominator*upper)).bit_length()-1,
        'scope':'Excludes a nonzero polynomial of degree <=16 and max coefficient <=2^256 annihilating the archived residue modulo 13^2048; not a proof of transcendence or global separation.'}
Path('contact13_polynomial_lattice_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({k:v for k,v in report.items() if k in ('prime','precision','degree_max','height_max','strict_margin_bits_floor','scope')},sort_keys=True))
