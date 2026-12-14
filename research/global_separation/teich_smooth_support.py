#!/usr/bin/env python3
"""Exact all-index prime-power phase certificates for the New Hard order-6.
No sampling of the index and no analytic Teichmuller/norm premise.
Two independent integer arithmetic representations: Gaussian and companion.
"""
import argparse
import json
from math import gcd, isqrt
from pathlib import Path


def primes(limit):
    return [p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))]


def gm(x,y,m):
    a,b=x; c,d=y
    return ((a*c-b*d)%m,(a*d+b*c)%m)


def gp(x,k,m):
    r=(1,0)
    while k:
        if k&1: r=gm(r,x,m)
        x=gm(x,x,m); k//=2
    return r


def cm(x,y,T,m):
    # Coordinates a+b*X in Z/m[X]/(X^2-T*X+65).
    a,b=x; c,d=y
    return ((a*c-65*b*d)%m,(a*d+b*c+T*b*d)%m)


def cp(k,T,m):
    r=(1,0); x=(0,1)
    while k:
        if k&1: r=cm(r,x,T,m)
        x=cm(x,x,T,m); k//=2
    return r


def trace_term(k,T,s0,s1,m):
    a,b=cp(k,T,m)
    return (a*s0+b*s1)%m


def audit(p,k):
    m=p**(k+1) if p==3 else p**k; step=48*p**k
    q=p-1 if p%4==1 else p*p-1
    L=q//gcd(q,48)
    A=(8,1); B=(-4,7)
    x=gp(A,4,m); y=gm((4,1),gp(B,4,m),m)
    a=gp(A,step,m); b=gp(B,step,m)
    assert gp(a,L,m)==gp(b,L,m)==(1,0)
    # Independently check the same period in two quadratic quotient rings.
    assert cp(step*L,16,m)==cp(step*L,-8,m)==(1,0)
    # Original readout: 34*(A^n+Abar^n) + weighted B trace.
    # Initial trace values are 68, 544 and 8, -46 respectively.
    sx=trace_term(4,16,68,544,m); sy=trace_term(4,-8,8,-46,m)
    nx=trace_term(4+step,16,68,544,m); ny=trace_term(4+step,-8,8,-46,m)
    tx=trace_term(step,16,2,16,m); ty=trace_term(step,-8,2,-8,m)
    z=pow(65,step,m)
    roots=[]
    for r in range(L):
        direct=(4+68*x[0]+2*y[0])%m
        independent=(4+sx+sy)%m
        assert direct==independent,(p,k,r,direct,independent)
        if direct==0: roots.append(r)
        x=gm(x,a,m); y=gm(y,b,m)
        sx,nx=nx,(tx*nx-z*sx)%m
        sy,ny=ny,(ty*ny-z*sy)%m
    return {'k':k,'modulus':m,'phase_length':L,'zero_phases':roots}


def main(limit,output):
    rows=[]; upper=5; checks=0
    for p in primes(limit):
        if p in (2,5,13): continue
        history=[]
        for k in range(1,9):
            record=audit(p,k); history.append(record); checks+=record['phase_length']
            if not record['zero_phases']: break
        else: raise RuntimeError(f'unresolved p={p}; no support bound claimed')
        e=k-1; upper*=p**e
        rows.append({'p':p,'max_exponent':e,'checks':history})
    # Existing verified gates: j odd, v5(j)=1, 13 does not divide j.
    # Existing archived lower threshold L has floor(log2 L)=37767.
    nmax=4+48*upper
    result={'limit':limit,'prime_count':len(rows),'phase_checks_per_method':checks,
            'excluded_primes':[r['p'] for r in rows if r['max_exponent']==0],
            'exponent_histogram':{str(k):sum(r['max_exponent']==k for r in rows) for k in range(8)},
            'smooth_j_upper':str(upper),'smooth_n_upper':str(nmax),
            'smooth_n_bit_length':nmax.bit_length(),'archived_lower_floor_log2':37767,
            'smooth_support_excluded_conditional_on_archived_lower':nmax < 2**37767,
            'rows':rows}
    Path(output).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('rows','smooth_j_upper','smooth_n_upper','excluded_primes')},sort_keys=True))

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--limit',type=int,default=997); ap.add_argument('--output',default='teich_smooth_support_results.json'); args=ap.parse_args()
    main(args.limit,args.output)
