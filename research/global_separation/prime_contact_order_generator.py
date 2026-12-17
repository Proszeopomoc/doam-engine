"""Generate prime support from prescribed base angular orders, not from primes.
Frozen S=1..512; no archive read during candidate construction.
"""
import json,sys,math,time
from pathlib import Path
from sympy import factorint,isprime
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
LIMIT=int(sys.argv[1]) if len(sys.argv)>1 else 512
assert LIMIT in (512,2048)
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def power(a,k):
    r=(1,0)
    while k:
        if k&1:r=mul(r,a)
        k//=2
        if k:a=mul(a,a)
    return r
def strip(n,z):
    while (g:=math.gcd(n,z))>1:n//=g
    return n
def proper_indices(d):
    return [d//int(q) for q in factorint(d)]
start=time.perf_counter();rows=[];Ls={};known=[];unresolved=[]
u=power((2,-1),24);v=power((3,2),24);x=y=(1,0)
for d in range(1,LIMIT+1):
    x=mul(x,u);y=mul(y,v)
    # Both imaginary-zero OR both real-zero; exact support and valuations
    # after removing primes 2,3,5,13.
    gminus=strip(math.gcd(abs(x[1]),abs(y[1])),2*3*5*13)
    gplus=strip(math.gcd(abs(x[0]),abs(y[0])),2*3*5*13)
    assert math.gcd(gminus,gplus)==1
    L=gminus*gplus
    z=mul(x,y);w=mul(x,(y[0],-y[1]))
    assert L==strip(math.gcd(abs(z[1]),abs(w[1])),2*3*5*13)
    Ls[d]=L;E=L
    # Remove all primes that already occur at a proper divisor of d.
    # A maximal proper divisor d/q suffices for every smaller order s|d.
    for e in proper_indices(d):E=strip(E,Ls[e])
    fac=factorint(E,limit=100000)
    assert math.prod(int(p)**int(e) for p,e in fac.items())==E
    pp=[];unknown=[]
    for p,e in fac.items():
        p,e=int(p),int(e)
        if p<2**64 and isprime(p):
            pp.append([p,e])
            known.append([d,p,e])
        else:
            unknown.append([str(p),e])
            unresolved.append([d,str(p),e])
    rows.append(dict(S=d,gminus=str(gminus),gplus=str(gplus),L=str(L),primitive=str(E),factors=pp,unresolved=unknown))
    if d%64==0:print('orders',d,'generated primes',len(known),'unresolved',len(unresolved),flush=True)
assert len({p for d,p,e in known})==len(known)
out=dict(scope='Prescribed order interval frozen before construction; no prime interval scan, no archive input; full angular base order, not actual phase order. Factorization exact replay, primes <2^64 only, unresolved factors retained.',limit=LIMIT,orders_with_candidates=sum(int(r['primitive'])>1 for r in rows),candidate_primes=len(known),unresolved_factors=len(unresolved),largest_certified_prime=max(p for d,p,e in known),max_primitive_bits=max(int(r['primitive']).bit_length() for r in rows),rows=rows,generated=known,unresolved=unresolved,seconds=time.perf_counter()-start)
(P/('prime_contact_order_generator.json' if LIMIT==512 else f'prime_contact_order_generator_{LIMIT}.json')).write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ('rows','generated','unresolved')},flush=True)
