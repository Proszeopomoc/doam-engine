#!/usr/bin/env python3
"""All-order scalar-phase branch: exact modular and Fermat-quotient audit.
No assumption that a hypothetical zero has scalar phases.
"""
import argparse,json,sys
from math import gcd,lcm,isqrt,prod
from pathlib import Path
from global_small_phase_orders import exact_order,power,mul,conj,readout,A,B,GATES,factors
from global_phase_reduced import primes_upto
sys.set_int_max_str_digits(0)

def ratio(z,p):
    return mul(mul(z,z,p),(pow(65,-1,p),0),p)

def scalar_period(p):
    # The norm-one group has order p-1 in the split case and p+1
    # in the inert case. Both ratio powers belong to this group.
    q=p-1 if p%4==1 else p+1
    fs=factors(q)
    oa=exact_order(power(ratio(A,p),48,p),p,q,fs)
    ob=exact_order(power(ratio(B,p),48,p),p,q,fs)
    return lcm(oa,ob)

def scalar_order(a,p):
    q=p-1
    for ell,e in factors(q):
        while q%ell==0 and pow(a,q//ell,p)==1:q//=ell
    assert pow(a,q,p)==1
    assert all(pow(a,q//ell,p)!=1 for ell,_ in factors(q))
    return q

def dlog(a,b,p,order):
    if b==0 or pow(b,order,p)!=1:return None
    h=isqrt(order)+1
    table={}
    z=1
    for i in range(h):
        table.setdefault(z,i); z=z*a%p
    inv=pow(pow(a,h,p),-1,p)
    z=b
    for k in range(h+1):
        if z in table:
            n=k*h+table[z]
            if n<order:
                assert pow(a,n,p)==b
                return n
        z=z*inv%p
    raise AssertionError((a,b,p,order))

def crt_coprime(x,M,y,N):
    assert gcd(M,N)==1
    return (x+M*((y-x)*pow(M,-1,N)%N))%(M*N)

def exact_e(C,p):
    e=1
    while pow(C,p-1,p**(e+1))==1:e+=1
    return e

def check(p,Jinitial,Jjoint):
    S=scalar_period(p)
    g=pow(65,24*S,p)
    sa=power(A,48*S,p);sb=power(B,48*S,p)
    assert sa[1]==sb[1]==0
    ea=sa[0]*pow(g,-1,p)%p
    eb=sb[0]*pow(g,-1,p)%p
    assert ea in (1,p-1) and eb in (1,p-1)
    ea=1 if ea==1 else -1
    eb=1 if eb==1 else -1
    order=scalar_order(g*g%p,p)
    classes=[]
    for parity in (0,1):
        C=63121*ea**parity-5942*eb**parity
        assert abs(C) in (57179,69063)
        if C%p==0:continue
        target=(-pow(C*g**parity,-1,p))%p
        k=dlog(g*g%p,target,p,order)
        if k is None:continue
        t=parity+2*k
        M=2*S*order
        r=S*t
        assert gcd(M,p)==1 and 0<=r<M
        assert readout(4+48*r,p,index=4)==0
        e=exact_e(C,p)
        m=p**(e+1)
        D=(pow(C,p-1,m)-1)%m
        digit=(-D*pow(12,-1,m))%m
        assert digit%p**e==0 and digit%m!=0
        j=crt_coprime(r,M,digit,m)
        assert j%p**e==0 and j%m!=0
        # The scalar phases lift at precision p^(e+1); signs are
        # unique because p is odd. Verify both independently.
        R=pow(65,24*j,m)
        a=power(A,48*j,m);b=power(B,48*j,m)
        assert a==((ea**parity*R)%m,0)
        assert b==((eb**parity*R)%m,0)
        assert (4+48*j+4*C*R)%m==0
        assert readout(4+48*j,m)==0
        assert readout(4+48*(j+M*p**e),m)!=0
        # Incompatible gates exclude entire scalar phase class.
        gates=all((j-v)%gcd(M*m,N)==0 for v,N in GATES)
        classes.append({'parity':parity,'coefficient':C,'phase_residue':r,'phase_modulus':M,
                        'valuation':e,'prime_power_modulus':m,'parameter_digit_residue':digit,
                        'parameter_class':j,'parameter_modulus':M*m,
                        'gates_compatible':gates})
    return {'p':p,'scalar_period':S,'scalar_signs_at_period':[ea,eb],
            'least_large_prime_compatible_initial':Jinitial%S==0,
            'least_large_prime_compatible_joint':Jjoint%S==0,
            'classes':classes}

def main(limit,output):
    assert limit>=998
    Jinitial=int(json.loads(Path('teich_smooth_support_results.json').read_text())['smooth_j_upper'])
    Jjoint=int(json.loads(Path('teich_joint_phase_results.json').read_text())['smooth_j_upper'])
    rows=[check(p,Jinitial,Jjoint) for p in primes_upto(limit) if p>997]
    candidates=[r for r in rows if any(c['gates_compatible'] for c in r['classes'])]
    report={'limit':limit,'tested_primes':len(rows),
            'scalar_local_classes':sum(len(r['classes']) for r in rows),
            'gate_compatible_primes':len(candidates),
            'least_large_prime_compatible_initial':[r['p'] for r in candidates if r['least_large_prime_compatible_initial']],
            'least_large_prime_compatible_joint':[r['p'] for r in candidates if r['least_large_prime_compatible_joint']],
            'max_valuation_in_classes':max((c['valuation'] for r in rows for c in r['classes']),default=0),
            'rows':rows}
    Path(output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in report.items() if k!='rows'},sort_keys=True))
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=100000)
    ap.add_argument('--output',default='scalar_phase_wieferich_results.json')
    a=ap.parse_args();main(a.limit,a.output)
