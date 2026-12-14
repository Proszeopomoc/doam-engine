#!/usr/bin/env python3
"""Replay full phase coverage with unnormalized Gaussian powers.
Use an alternative CRT exponent to lift torsion phases.
"""
import json
from pathlib import Path
from math import gcd
from global_small_phase_orders import power,mul,A,B
from global_phase_reduced import primes_upto

a=json.loads(Path('angular_fermat_results.json').read_text())
assert [r['p'] for r in a['rows']]==[p for p in primes_upto(a['limit']) if p>997]
count=0
for row in a['rows']:
    p,S,M=row['p'],row['angular_period'],row['period']
    R0=pow(65,24,p);g=pow(R0,S,p)
    assert power(A,48*S,p)==power(B,48*S,p)==(g,0)
    lookup={};x=1
    while x not in lookup:
        lookup[x]=len(lookup);x=x*g%p
    assert x==1 and M==S*len(lookup)
    assert (p-1 if p%4==1 else p+1)%S==0
    assert gcd(M,p)==1
    Astep=power(A,48,p);Bstep=power(B,48,p)
    x=power(A,4,p);y=mul((4,1),power(B,4,p),p)
    got=[]
    for r in range(S):
        # Original exponentials, without the angular normalisation.
        v=(68*x[0]+2*y[0])%p
        if v:
            t=lookup.get((-4*pow(v,-1,p))%p)
            if t is not None:got.append((r,r+S*t))
        x=mul(x,Astep,p);y=mul(y,Bstep,p)
    assert got==[(c['angular_r'],c['phase']) for c in row['classes']]
    for c in row['classes']:
        r,phase,e=c['angular_r'],c['phase'],c['e']
        m=p**(e+1)
        # Exponent divisible by p^e, congruent 1 modulo p^2-1.
        E=p**e*pow(p**e,-1,p*p-1)
        assert E%p**e==0 and E%(p*p-1)==1
        z=r*E;R=pow(65,24*z,m)
        x=mul(power(A,4,m),power(A,48*z,m),m)
        y=mul((4,1),mul(power(B,4,m),power(B,48*z,m),m),m)
        D=(68*x[0]+2*y[0])*pow(4*R,-1,m)%m
        F=(pow(D,p-1,m)-1)%m
        assert F and F%p**e==0
        assert c['digit']==(-F*pow(12,-1,m))%m
        j,L=c['class'],c['modulus']
        assert L==M*m and 0<=j<L and j%M==phase and j%m==c['digit']
        assert c['gates_compatible']==all((j-v)%gcd(L,N)==0 for v,N in ((435,1300),(2,7),(12,17)))
        count+=1
print('PASS: independently reconstructed',len(a['rows']),'prime tables and',count,'phase/valuation classes')
