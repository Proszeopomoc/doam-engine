#!/usr/bin/env python3
"""Reduced cyclotomic norm envelope and exact local filtering.
Residual unfactored factors are retained in full, never assumed prime.
This is a mathematical/computational certificate, not a Lean theorem.
"""
import argparse,json,sys
from itertools import product
from math import gcd,lcm,isqrt,prod
from pathlib import Path
from global_phase_norm_lcm import polynomial,cyclotomic,remainder,norm_by_matrix
from global_small_phase_orders import exact_order,q_factors,power,readout,A,B,GATES
sys.set_int_max_str_digits(0)

def mul_mod(a,b,f):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return tuple(remainder(out,f))

def primes_upto(n):
    s=bytearray(b'\x01')*(n+1)
    s[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

def extract_factors(N,ps):
    remaining=N; factors=[]
    for i in range(0,len(ps),4096):
        chunk=ps[i:i+4096]
        D=gcd(remaining,prod(chunk))
        if D==1:continue
        for p in chunk:
            if D%p:continue
            e=0
            while remaining%p==0:remaining//=p;e+=1
            factors.append((p,e))
    assert remaining*prod(p**e for p,e in factors)==N
    return remaining,factors

def norm_table(limit):
    L=1; rows=[]
    for d in range(1,limit+1):
        m=lcm(4,d); f=cyclotomic(m); units=[k for k in range(m) if gcd(k,m)==1]
        seen=set(); records=[]; count=0
        for r,s,t in product(range(d),repeat=3):
            w=(r+s-t)%d
            if gcd(gcd(gcd(gcd(d,r),s),t),w)!=1:continue
            count+=1
            a=polynomial(d,(r,s,t,w)); canonical=tuple(remainder(a,f))
            if canonical in seen:continue
            orbit=set()
            for k in units:
                v=[0]*m
                for i,c in enumerate(a):v[i*k%m]+=c
                orbit.add(tuple(remainder(v,f)))
            seen.update(orbit)
            assert len(units)%len(orbit)==0
            h=len(units)//len(orbit)
            value=(1,)+(0,)*(len(f)-2)
            for c in sorted(orbit):value=mul_mod(value,c,f)
            assert all(x==0 for x in value[1:]) and value[0]!=0
            N=abs(value[0]); full=abs(norm_by_matrix(a,f))
            assert N**h==full
            records.append({'phase':[r,s,t,w],'orbit_size':len(orbit),'stabilizer_size':h,
                            'minimal_norm':str(N),'full_norm':str(full)})
            L=lcm(L,N)
        rows.append({'d':d,'exact_order_tuples':count,'orbits':records,
                     'cumulative_lcm_bits':L.bit_length()})
        print('order',d,'tuples',count,'orbits',len(records),'lcm_bits',L.bit_length(),flush=True)
    return L,rows

def cap_at_prime(p,e,limit):
    q=p-1 if p%4==1 else p*p-1
    qs=q_factors(p)
    assert prod(l**h for l,h in qs)==q
    P=lcm(exact_order(power(A,48,p),p,q,qs),exact_order(power(B,48,p),p,q,qs))
    assert gcd(p,P)==1
    rs=sorted({r*(P//d) for d in range(1,limit+1) if P%d==0
               for r in range(d) if gcd(r,d)==1
               and all((r*(P//d)-v)%gcd(P,m)==0 for v,m in GATES)})
    rows=[]; cap=0
    for k in range(1,e+1):
        m=p**k
        # The period is checked explicitly at each tested precision.
        step=48*m
        assert power(A,step*P,m)==power(B,step*P,m)==(1,0)
        vals=[(r,readout(4+step*(r*pow(m,-1,P)%P),m)) for r in rs]
        rows.append({'k':k,'residues':vals})
        rs=[r for r,z in vals if z==0]
        if not rs:break
        cap=k
    return {'p':p,'norm_exponent':e,'period':P,'q_factors':qs,'checks':rows,'cap':cap}

def main(limit,sieve,output):
    assert limit>=1 and sieve>=997
    L,rows=norm_table(limit)
    ps=primes_upto(sieve)
    Q,factors=extract_factors(L,ps)
    checked=[cap_at_prime(p,e,limit) for p,e in factors if p>997]
    U=Q*prod(r['p']**r['cap'] for r in checked)
    assert L%U==0
    bounds={}
    for name,file in [('initial','teich_smooth_support_results.json'),('joint','teich_joint_phase_results.json')]:
        J=int(json.loads(Path(file).read_text())['smooth_j_upper'])*U
        N=4+48*J
        bounds[name]={'j_upper':str(J),'n_upper':str(N),'n_bits':N.bit_length(),'below_archive':N<2**37767}
    report={'limit':limit,'sieve_limit':sieve,'sieve_prime_count':len(ps),'norm_rows':rows,
            'minimal_norm_lcm':str(L),'minimal_norm_lcm_bits':L.bit_length(),
            'extracted_factors':factors,'unfactored_residual':str(Q),'residual_bits':Q.bit_length(),
            'local_checks':checked,'envelope':str(U),'envelope_bits':U.bit_length(),'bounds':bounds}
    Path(output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({'limit':limit,'sieve':sieve,'extracted':len(checked),'retained':[(r['p'],r['cap']) for r in checked if r['cap']],
                      'residual_bits':Q.bit_length(),'envelope_bits':U.bit_length(),
                      'bounds':{k:[v['n_bits'],v['below_archive']] for k,v in bounds.items()}},sort_keys=True),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=10)
    ap.add_argument('--sieve',type=int,default=10000000)
    ap.add_argument('--output',default='global_phase_reduced_results.json')
    a=ap.parse_args();main(a.limit,a.sieve,a.output)
