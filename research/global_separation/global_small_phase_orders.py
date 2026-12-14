#!/usr/bin/env python3
"""All-prime obstruction when the simultaneous Gaussian phase order <=4.
Exact integer norm witnesses, exact factorization verification, and
independent scalar-recurrence readouts. No finite cutoff on prime p.
SymPy discovers norm factors and independently computes resultants;
trial division independently certifies every factor used as prime.
"""
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod
import json
from pathlib import Path
import sympy as sp
from teich_smooth_support import trace_term

A=(8,1)
B=(-4,7)
GATES=((435,1300),(2,7),(12,17))

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def neg(a):
    return -a[0],-a[1]

def conj(a):
    return a[0],-a[1]

def mul(a,b,m=None):
    v=(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    return v if m is None else (v[0]%m,v[1]%m)

def power(a,k,m=None):
    r=(1,0)
    while k:
        if k&1:r=mul(r,a,m)
        a=mul(a,a,m)
        k//=2
    return r

def norm(a):
    return a[0]**2+a[1]**2

CA=mul((34,0),power(A,4))
CB=mul((4,1),power(B,4))
COEFFS=(CA,conj(CA),CB,conj(CB))

@lru_cache(None)
def prime_exact(p):
    if p<2:return False
    if p in (2,3):return True
    if p%2==0 or p%3==0:return False
    end=isqrt(p)
    for k in range(5,end+1,6):
        if p%k==0 or p%(k+2)==0:return False
    return True

@lru_cache(None)
def factors(n):
    assert n>0
    f=tuple(sorted((int(p),int(e)) for p,e in sp.factorint(n).items()))
    assert prod(p**e for p,e in f)==n
    assert all(e>0 and prime_exact(p) for p,e in f)
    return f

def exact_norm(d,phase):
    # Q(i) for d=1,2,4; Q(i,omega), omega^2+omega+1=0 for d=3.
    a,b=(4,0),(0,0)
    if d==3:
        for c,r in zip(COEFFS,phase):
            if r==0:a=add(a,c)
            elif r==1:b=add(b,c)
            else:a,b=add(a,neg(c)),add(b,neg(c))
        return norm(add(add(mul(a,a),neg(mul(a,b))),mul(b,b)))
    roots={1:((1,0),),2:((1,0),(-1,0)),
           4:((1,0),(0,1),(-1,0),(0,-1))}[d]
    for c,r in zip(COEFFS,phase):a=add(a,mul(c,roots[r]))
    return norm(a)

x=sp.symbols('x')
def resultant_norm(d,phase):
    m=lcm(4,d)
    f=sp.Poly(sp.cyclotomic_poly(m,x),x)
    g=4+sum(c[0]*x**(r*(m//d))+c[1]*x**((r*(m//d)+m//4)%m)
            for c,r in zip(COEFFS,phase))
    return abs(int(sp.resultant(f,sp.Poly(g,x))))

def q_factors(p):
    f=dict(factors(p-1))
    if p%4==3:
        for q,e in factors(p+1):f[q]=f.get(q,0)+e
    return sorted(f.items())

def exact_order(z,p,q,qs):
    assert power(z,q,p)==(1,0)
    r=q
    for ell,_ in qs:
        while r%ell==0 and power(z,r//ell,p)==(1,0):r//=ell
    assert power(z,r,p)==(1,0)
    assert all(power(z,r//ell,p)!=(1,0) for ell,_ in qs if r%ell==0)
    return r

def readout(n,m,index=None):
    if index is None:index=n
    direct=(index+68*power(A,n,m)[0]+2*mul((4,1),power(B,n,m),m)[0])%m
    independent=(index+trace_term(n,16,68,544,m)+trace_term(n,-8,8,-46,m))%m
    assert direct==independent
    return direct

def main():
    report={'definition':'d=ord((A^(48j),B^(48j))) in (Z[i]/p)^units squared',
            'p_min_exclusive':997,'coefficients':COEFFS,'gates':GATES,'orders':[]}
    survivors=[]
    for d in range(1,5):
        cases=[]; prime_set=set()
        for r,s,t in product(range(d),repeat=3):
            phase=(r,s,t,(r+s-t)%d)
            N=exact_norm(d,phase)
            assert N==resultant_norm(d,phase) and N>0,(d,phase,N)
            fac=factors(N)
            prime_set.update(p for p,_ in fac)
            cases.append({'phase':phase,'norm':str(N),'factors':fac})
        candidates=[]
        for p in sorted(prime_set):
            if p<=997:continue
            q=p-1 if p%4==1 else p*p-1
            if q%d:continue
            qs=q_factors(p)
            assert prod(l**e for l,e in qs)==q
            oa=exact_order(power(A,48,p),p,q,qs)
            ob=exact_order(power(B,48,p),p,q,qs)
            P=lcm(oa,ob); g=gcd(P,d)
            phases=[]
            for z in range(g):
                r=z*(P//g)
                exact_d=P//gcd(P,r)
                residue=readout(4+48*r,p,index=4)
                compatible=all((r-v)%gcd(P,m)==0 for v,m in GATES)
                phases.append({'j_mod_P':r,'actual_order':exact_d,
                               'residue_mod_p':residue,'gates_compatible':compatible})
                if exact_d==d and residue==0 and compatible:
                    # If p^2 divides j, t=j/p^2 lies in a single phase.
                    assert gcd(p,P)==1
                    m=p*p; step=48*m
                    t=r*pow(m,-1,P)%P
                    assert power(A,step*P,m)==power(B,step*P,m)==(1,0)
                    assert step*P%m==0
                    n=4+step*t
                    res2=readout(n,m)
                    survivors.append({'p':p,'d':d,'P':P,'j_mod_P':r,
                                      'square_t_mod_P':t,'square_modulus':m,
                                      'square_residue':res2,
                                      'max_exponent':1 if res2 else None})
            candidates.append({'p':p,'q':str(q),'q_factors':qs,
                               'order_A48':oa,'order_B48':ob,'P':P,'phases':phases})
        report['orders'].append({'d':d,'norm_cases':cases,
                                 'distinct_norms':len({c['norm'] for c in cases}),
                                 'norm_prime_count':len(prime_set),
                                 'large_compatible_candidates':candidates})
    assert survivors==[{'p':509689,'d':3,'P':21237,'j_mod_P':14158,
                        'square_t_mod_P':14158,'square_modulus':509689**2,
                        'square_residue':51861875128,'max_exponent':1}],survivors
    report['survivors']=survivors
    a=json.loads(Path('teich_smooth_support_results.json').read_text())
    b=json.loads(Path('teich_joint_phase_results.json').read_text())
    bounds={}
    for name,data in [('initial',a),('joint',b)]:
        J=int(data['smooth_j_upper'])*509689
        N=4+48*J
        assert N<2**37767
        bounds[name]={'j_upper':str(J),'n_upper':str(N),'j_bits':J.bit_length(),'n_bits':N.bit_length()}
    report['conditional_bounds_if_all_large_prime_orders_le_4']=bounds
    report['conclusion']='Subject to archived lower certificate and small-prime caps, any zero has p>997 dividing j with simultaneous phase order >=5.'
    Path('global_small_phase_orders_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({'cases':sum(len(z['norm_cases']) for z in report['orders']),
                      'norm_prime_counts':[z['norm_prime_count'] for z in report['orders']],
                      'large_candidates':[len(z['large_compatible_candidates']) for z in report['orders']],
                      'survivors':survivors,'bounds':{k:v['n_bits'] for k,v in bounds.items()}},sort_keys=True))

if __name__=='__main__':main()
