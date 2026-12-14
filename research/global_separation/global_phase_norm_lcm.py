#!/usr/bin/env python3
"""Exact cyclotomic norm LCM for bounded joint phase order, any prime p.
Every tuple is enumerated. Two independent exact norm algorithms:
SymPy polynomial resultant and a Bareiss multiplication determinant
over an independently generated cyclotomic polynomial.
The p-adic implication is mathematical and separately documented;
this script does not purport to formalize that implication in Lean.
"""
import argparse
from functools import lru_cache
from itertools import product
from math import gcd,lcm
import hashlib
import json
from pathlib import Path
import sys
import sympy as sp

sys.set_int_max_str_digits(0)
COEFFS=((126242,68544),(126242,-68544),(-11884,12737),(-11884,-12737))
x=sp.symbols('x')

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def divide_monic(a,b):
    a=trim(list(a)); b=list(b)
    assert b[-1]==1 and len(a)>=len(b)
    q=[0]*(len(a)-len(b)+1)
    for k in range(len(q)-1,-1,-1):
        q[k]=a[k+len(b)-1]
        for j,v in enumerate(b):a[k+j]-=q[k]*v
    assert all(v==0 for v in a)
    return tuple(trim(q))

@lru_cache(None)
def cyclotomic(m):
    a=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0:a=list(divide_monic(a,cyclotomic(d)))
    return tuple(a)

def remainder(a,f):
    a=list(a); n=len(f)-1
    if len(a)<n:a += [0]*(n-len(a))
    for k in range(len(a)-1,n-1,-1):
        c=a[k]
        for j in range(n+1):a[k-n+j]-=c*f[j]
    return a[:n]

def determinant(A):
    A=[list(r) for r in A]; n=len(A)
    if n==0:return 1
    sign=1; prev=1
    for k in range(n-1):
        r=next((r for r in range(k,n) if A[r][k]),None)
        if r is None:return 0
        if r!=k:A[k],A[r]=A[r],A[k]; sign=-sign
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=A[i][j]*pivot-A[i][k]*A[k][j]
                assert num%prev==0
                A[i][j]=num//prev
            A[i][k]=0
        prev=pivot
    return sign*A[-1][-1]

def norm_by_matrix(a,f):
    n=len(f)-1
    cols=[remainder([0]*j+a,f) for j in range(n)]
    return determinant(list(zip(*cols)))

def polynomial(d,phase):
    m=lcm(4,d); a=[0]*m;a[0]=4
    for c,r in zip(COEFFS,phase):
        h=r*(m//d)
        a[h]+=c[0]
        a[(h+m//4)%m]+=c[1]
    return a

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def main(limit,output):
    assert limit>=1
    L=1; rows=[]; total=0; all_norms=set()
    for d in range(1,limit+1):
        m=lcm(4,d); f=cyclotomic(m)
        phi=sp.Poly(sp.cyclotomic_poly(m,x),x)
        assert tuple(map(int,phi.all_coeffs()))==f[::-1]
        cases=[]; norms=set(); zeros=0
        for r,s,t in product(range(d),repeat=3):
            phase=(r,s,t,(r+s-t)%d); a=polynomial(d,phase)
            N=abs(norm_by_matrix(a,f))
            N2=abs(int(sp.resultant(phi,sp.Poly.from_list(a[::-1],x))))
            assert N==N2,(d,phase,N,N2)
            total+=1
            cases.append({'phase':phase,'absolute_norm':str(N)})
            if N==0:
                zeros+=1
                continue
            norms.add(N); all_norms.add(N); L=lcm(L,N)
        rows.append({'d':d,'cyclotomic_index':m,'cyclotomic_coefficients_low_first':f,
                     'degree':len(f)-1,'cases':cases,'zero_norm_count':zeros,
                     'distinct_nonzero_norms':len(norms),
                     'cumulative_lcm_bits':L.bit_length()})
    replay=1
    for N in sorted(all_norms):replay=replay//gcd(replay,N)*N
    assert replay==L and all(L%N==0 for N in all_norms)
    inputs={}
    bounds={}
    for name,file in [('initial','teich_smooth_support_results.json'),('joint','teich_joint_phase_results.json')]:
        inputs[file]=sha(file)
        data=json.loads(Path(file).read_text())
        J=int(data['smooth_j_upper'])*L
        N=4+48*J
        bounds[name]={'j_upper':str(J),'n_upper':str(N),'j_bits':J.bit_length(),
                      'n_bits':N.bit_length(),'below_archived_power_floor':N<2**37767}
    report={'phase_order_limit':limit,'coefficients':COEFFS,
            'norm_comparisons':total,'distinct_nonzero_norms_total':len(all_norms),
            'lcm_absolute_norms':str(L),'lcm_bits':L.bit_length(),
            'input_sha256':inputs,'rows':rows,
            'conditional_bounds_if_all_large_prime_orders_le_limit':bounds,
            'archive_power_floor_exponent':37767,
            'trust':'Exact integer computations; p-adic implication and archive are separate proof obligations.'}
    Path(output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({'limit':limit,'comparisons':total,'distinct_norms':len(all_norms),
                      'lcm_bits':L.bit_length(),'zero_norm_counts':[r['zero_norm_count'] for r in rows],
                      'lcm_bits_by_order':[r['cumulative_lcm_bits'] for r in rows],
                      'bounds':{k:{'j_bits':v['j_bits'],'n_bits':v['n_bits'],
                                   'below_archive':v['below_archived_power_floor']} for k,v in bounds.items()}},
                     sort_keys=True))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=9)
    ap.add_argument('--output',default='global_phase_norm_lcm_results.json')
    args=ap.parse_args()
    main(args.limit,args.output)
