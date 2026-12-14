#!/usr/bin/env python3
"""All-phase angular/scale separation for New Hard order-six.
No bound on phase order in the mathematical identities. Finite diagnostic.
"""
import argparse,json
from math import gcd,lcm
from pathlib import Path
from global_small_phase_orders import power,mul,readout,A,B,GATES
from global_phase_reduced import primes_upto

CA=(126242,68544)
CB=(-11884,12737)

def normone_base(a,m):
    return mul(power(a,48,m),(pow(pow(65,24,m),-1,m),0),m)

def angular_value(x,y,m):
    return ((mul(CA,x,m)[0]+mul(CB,y,m)[0])*pow(2,-1,m))%m

def angular_period(p):
    a=normone_base(A,p);b=normone_base(B,p)
    x=y=(1,0);rows=[]
    while True:
        rows.append(angular_value(x,y,p))
        x=mul(x,a,p);y=mul(y,b,p)
        if x==y==(1,0):break
        assert len(rows)<=(p+1)
    S=len(rows)
    assert (p-1 if p%4==1 else p+1)%S==0
    return S,rows

def torsion_value(p,r,k):
    m=p**k
    # q=p^2 fixes every nonzero residue in the Gaussian ring.
    exponent=r*p**(2*(k-1))
    return angular_value(power(normone_base(A,m),exponent,m),
                         power(normone_base(B,m),exponent,m),m)

def check_prime(p,brute=False):
    S,angular=angular_period(p)
    R0=pow(65,24,p);g=pow(R0,S,p)
    lookup={};x=1
    while x not in lookup:
        lookup[x]=len(lookup);x=x*g%p
    assert x==1
    M=S*len(lookup)
    assert gcd(M,p)==1
    assert power(A,48*M,p)==power(B,48*M,p)==(1,0)
    assert pow(R0,M,p)==1
    records=[];local=[];steps=0
    scale=1
    for r,D in enumerate(angular):
        if D:
            target=(-pow(D*scale%p,-1,p))%p
            t=lookup.get(target)
            if t is not None:
                phase=r+S*t
                local.append(phase)
                assert readout(4+48*phase,p,index=4)==0
                e=1
                while True:
                    m=p**(e+1);Dlift=torsion_value(p,r,e+1)
                    assert Dlift%p==D
                    F=(pow(Dlift,p-1,m)-1)%m
                    steps+=1
                    assert F%p**e==0
                    if F:break
                    e+=1
                    if e>8:raise RuntimeError('unresolved valuation; no cap claimed')
                digit=(-F*pow(12,-1,m))%m
                j=phase+M*((digit-phase)*pow(M,-1,m)%m)
                assert j%p**e==0 and j%m!=0
                assert readout(4+48*j,m)==0
                assert readout(4+48*(j+M*p**e),m)!=0
                compat=all((j-v)%gcd(M*m,N)==0 for v,N in GATES)
                records.append({'angular_r':r,'phase':phase,'e':e,'digit':digit,
                                'class':j,'modulus':M*m,'gates_compatible':compat})
        scale=scale*R0%p
    if brute:
        direct=[]
        a=power(A,48,p);b=power(B,48,p)
        x=power(A,4,p);y=mul((4,1),power(B,4,p),p)
        for j in range(M):
            if (4+68*x[0]+2*y[0])%p==0:direct.append(j)
            x=mul(x,a,p);y=mul(y,b,p)
        assert sorted(local)==direct
    return {'p':p,'angular_period':S,'scale_period_after_angle':len(lookup),
            'period':M,'brute_verified':brute,'valuation_steps':steps,'classes':records}

def main(limit,brute_limit,output):
    rows=[check_prime(p,p<=brute_limit) for p in primes_upto(limit) if p>997]
    classes=[c for r in rows for c in r['classes']]
    hist={}
    for c in classes:hist[str(c['e'])]=hist.get(str(c['e']),0)+1
    report={'limit':limit,'brute_limit':brute_limit,'primes':len(rows),
            'angular_steps':sum(r['angular_period'] for r in rows),
            'scale_table_steps':sum(r['scale_period_after_angle'] for r in rows),
            'full_period_steps':sum(r['period'] for r in rows),
            'brute_primes':sum(r['brute_verified'] for r in rows),
            'brute_steps':sum(r['period'] for r in rows if r['brute_verified']),
            'local_classes':len(classes),'valuation_histogram':hist,
            'gate_compatible_classes':sum(c['gates_compatible'] for c in classes),
            'gate_compatible_primes':sum(any(c['gates_compatible'] for c in r['classes']) for r in rows),
            'rows':rows}
    Path(output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in report.items() if k!='rows'},sort_keys=True))
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=10000)
    ap.add_argument('--brute-limit',type=int,default=2000)
    ap.add_argument('--output',default='angular_fermat_results.json')
    a=ap.parse_args();main(a.limit,a.brute_limit,a.output)
