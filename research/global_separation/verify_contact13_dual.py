#!/usr/bin/env python3
"""Replay the lattice certificate with exact rational inversion.
Independent of LLL/Gram-Schmidt; uses only integer matrix identities.
"""
import json,sys,re
from pathlib import Path
sys.path.insert(0,r'D:\SKOLEM_NEW_HARD_DEPS')
from flint import fmpz_mat,fmpq_mat
sys.set_int_max_str_digits(0)
a=json.loads(Path('contact13_polynomial_lattice_results.json').read_text())
D=a['degree_max'];n=D+1;M=int(a['modulus']);r=int(a['residue'])
src=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8')
assert int(re.search(r'^def r : Nat := (\d+)',src,re.M).group(1))%M==r
rows=[[int(c) for c in row] for row in a['reduced_basis']]
R=fmpz_mat(rows)
assert abs(int(R.det()))==M
# With row coefficient vectors, dual = M R^{-1}.
Q=fmpq_mat(R).inv()*M
dual=[[int(Q[i,j]) for j in range(n)] for i in range(n)]
assert all(Q[i,j]==dual[i][j] for i in range(n) for j in range(n))
T=fmpz_mat(dual)
Id=fmpz_mat([[M if i==j else 0 for j in range(n)] for i in range(n)])
assert R*T==T*R==Id
# Each dual column is a multiple of the evaluation vector modulo M.
# This is a stand-alone certificate, no lattice reduction assumption.
powers=[pow(r,k,M) for k in range(n)]
assert all((dual[i][j]-powers[i]*dual[0][j])%M==0 for i in range(n) for j in range(n))
sums=[sum(abs(dual[i][j]) for i in range(n)) for j in range(n)]
H=(M-1)//max(sums)
assert H>=2**440
# For |a_i|<=H, P(r)=0 mod M implies every component of a*T is
# divisible by M and has absolute value <M. Hence a*T=0;
# multiplication by R gives M*a=0. Thus a=0.
report={'degree_max':D,'precision':a['precision'],'modulus':str(M),'residue':str(r),
        'dual_matrix':[[str(c) for c in row] for row in dual],
        'column_absolute_sums':[str(z) for z in sums],
        'certified_coefficient_cap':str(H),'cap_bits_floor':H.bit_length()-1,
        'round_power_cap':440,'scope':'No nonzero integer polynomial in the indicated coefficient box has P(r)=0 modulo M.'}
Path('contact13_dual_certificate.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print('PASS: independent dual certificate; degree <=',D,'precision',a['precision'],'coefficient floor bits',H.bit_length()-1,flush=True)
