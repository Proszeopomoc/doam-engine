#!/usr/bin/env python3
"""Replay ascending-prime Hensel shifts for the EXACT New Hard sequence.
The universal mathematical argument is in TORIC_RATIONAL_REVIEW.md.
These examples are not a proof of nonvanishing or an extended prime sieve.
"""
import json
from pathlib import Path
from math import lcm
def mul(a,b,m):
    return ((a[0]*b[0]-a[1]*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m)
def pw(a,n,m):
    r=(1%m,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def u(n,m):
    a=pw((8,1),n,m);b=pw((-4,7),n,m)
    return (n+68*a[0]+2*(4*b[0]-b[1]))%m
def period(p,e):
    return 2**(e-1) if p==2 else (p*p-1)*p**(e-1)
def lift(factors,start):
    assert factors==sorted(factors) and len({p for p,e in factors})==len(factors)
    n=max(start,max(e for p,e in factors))
    W=1;periods=1
    for p,E in factors:
        for e in range(1,E+1):
            mod=W*p**e
            S=lcm(W,p**(e-1),periods,period(p,e))
            assert S%p**(e-1)==0 and S%p**e!=0
            v=u(n,mod)
            assert v%(W*p**(e-1))==0
            assert (u(n+S,mod)-v-S)%mod==0
            lam=(-(v//p**(e-1))*pow(S//p**(e-1),-1,p))%p
            n+=lam*S
            assert u(n,mod)==0
        W*=p**E
        periods=lcm(periods,period(p,E))
    # Arbitrarily many more solutions: same large period AND full modulus.
    S=lcm(W,periods)
    assert u(n+S,W)==u(n+123*S,W)==0
    return {'factors':factors,'modulus':str(W),'index':str(n),
            'repeat_stride':str(S),'verified':True}
cases=[[(2,12)],[(5,7),(13,8)],[(2,6),(3,4),(5,5),(7,6),(13,4),(17,3)],
       [(2,9),(5,10),(13,11),(263,2),(10007,2)]]
out=[lift(f,10**40) for f in cases]
Path('modular_certificate_obstruction_checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print('PASS: four composite-modulus lift replays; universal proof is mathematical, not Lean')
