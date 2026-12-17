"""Exact local caps for independently generated base angular orders <=512.
Both split and inert primes. No prime interval search.
"""
import json,sys,math,time,collections
from pathlib import Path
from sympy import factorint
from angular_fermat import normone_base,power,mul,CA,CB
from global_small_phase_orders import readout,prime_exact
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
LIMIT=int(sys.argv[1]) if len(sys.argv)>1 else 512
assert LIMIT in (512,2048)
generation=json.loads((P/('prime_contact_order_generator.json' if LIMIT==512 else f'prime_contact_order_generator_{LIMIT}.json')).read_text())
assert generation['limit']==LIMIT and not generation['unresolved']
def order_scalar(x,p):
    d=p-1
    for q in factorint(d):
        q=int(q)
        while d%q==0 and pow(x,d//q,p)==1:d//=q
    assert pow(x,d,p)==1
    assert all(pow(x,d//int(q),p)!=1 for q in factorint(d))
    return d
def scalar_log(g,z,p,d):
    t=math.isqrt(d)+1;tab={};x=1
    for j in range(t):tab.setdefault(x,j);x=x*g%p
    inv=pow(pow(g,t,p),-1,p)
    for i in range(t+1):
        if z in tab:return (i*t+tab[z])%d
        z=z*inv%p
    raise AssertionError('not in subgroup')
def seeds(p,h):
    m=p**h;E=p**(2*(h-1))
    X,Y=[power(normone_base(z,m),E,m) for z in [(8,1),(-4,7)]]
    return X,Y,pow(65,24*E,m)
def scalar_at(p,r,h,G):
    m=p**h;X,Y,R=seeds(p,h)
    D=(mul(CA,power(X,r,m),m)[0]+mul(CB,power(Y,r,m),m)[0])*pow(2,-1,m)%m
    w=D*pow(R,r,m)%m
    sign=(-1)**G
    F=(pow(w,G,m)-sign)%m
    return F,w
def caps(p,S):
    assert prime_exact(p) # independent trial division
    a,b=[normone_base(z,p) for z in [(8,1),(-4,7)]]
    assert power(a,S,p)==power(b,S,p)==(1,0)
    for q in factorint(S):
        d=S//int(q)
        assert power(a,d,p)!=(1,0) or power(b,d,p)!=(1,0)
    assert (p-(-1 if p%4==3 else 1))%S==0
    R0=pow(65,24,p);g=pow(R0,S,p);G=order_scalar(g,p);T=S*G
    assert math.gcd(T,p)==1
    m=p*p;X,Y,R=seeds(p,2);x=y=(1,0);scale=1
    inv2=pow(2,-1,m);sign=(-1)**G;hist=collections.Counter();gate_hist=collections.Counter();deep=[]
    N,J=154700,149935;h0=math.gcd(S,N);NN=N//h0;gg=math.gcd(G,NN)
    invS=pow(S//h0,-1,NN) if NN>1 else 0
    for r in range(S):
        D=(mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv2%m
        w=D*scale%m;F=(pow(w,G,m)-sign)%m
        ok=False
        if F%p==0 and math.gcd(p,N)==1 and (J-r)%h0==0:
            kk=((J-r)//h0*invS)%NN if NN>1 else 0
            target=(-pow(w%p,-1,p))%p
            ok=pow(target,G//gg,p)==pow(g,kk*(G//gg),p)
        if F%p:hist[0]+=1;e0=0
        elif F:hist[1]+=1;e0=1
        else:
            h=3
            while True:
                F2,w2=scalar_at(p,r,h,G)
                if F2:break
                h+=1
                if h>10:raise RuntimeError(('unresolved depth',p,r))
            e=h-1;assert F2%p**e==0
            mm=p**h
            k=scalar_log(g,(-pow(w%p,-1,p))%p,p,G)
            phase=r+S*k
            digit=(sign*F2*pow(12*G,-1,mm))%mm
            j=phase+T*((digit-phase)*pow(T,-1,mm)%mm)
            assert j%p**e==0 and j%mm!=0
            assert readout(4+48*j,mm)==0
            assert readout(4+48*(j+T*p**e),mm)!=0
            gate=(j-149935)%math.gcd(T*mm,154700)==0
            assert gate==ok
            deep.append(dict(p=p,S=S,G=G,r=r,phase=phase,e=e,j=str(j),gates=gate))
            hist[e]+=1;e0=e
        if ok:gate_hist[e0]+=1
        x=mul(x,X,m);y=mul(y,Y,m);scale=scale*R%m
    assert sum(hist.values())==S and x==y==(1,0)
    return dict(p=p,S=S,G=G,period=T,cap=max(hist),gate_cap=max(gate_hist,default=0),gate_hist={str(k):v for k,v in sorted(gate_hist.items())},hist={str(k):v for k,v in sorted(hist.items())},deep=deep)
start=time.perf_counter();rows=[];deep=[]
for i,(S,p,_) in enumerate(generation['generated']):
    r=caps(p,S);rows.append(r);deep+=r['deep']
    if (i+1)%200==0:print('checked',i+1,'generated candidates',flush=True)
# Archive is consulted AFTER independent construction and primary caps.
arc=json.loads((P/'prime_exact_gate_formula.json').read_text())
arch={(r['p'],c['phase']) for r in arc['rows'] for c in r['phases']}
arch_subset={(r['p'],c['phase']) for r in arc['rows'] if r['S']<=generation['limit'] for c in r['phases']}
got={(r['p'],r['phase']) for r in deep}
assert arch_subset<=got
old=json.loads(Path('angular_fermat_joint_results.json').read_text())
small={int(q):e for q,e in old['remaining_caps'].items()}
assert all(small[p]==(1 if p==5 else 0) for p in (2,3,5,13))
assert all(small.get(r['p'],0)<=r['gate_cap']<=r['cap'] for r in rows if r['p'] in small)
J=5*math.prod(r['p']**r['cap'] for r in rows)
upper=4+48*J
assert upper<2**37767
Jgate=5*math.prod(r['p']**r['gate_cap'] for r in rows)
assert Jgate<=J
high_power=37761-Jgate.bit_length()
out=dict(scope='Complete prescribed full normalized BASE angular orders, both split and inert except 2,3,5,13 handled by archived caps; raw max valuations, no gates needed for bound. Conditional zero exclusion within this class, not universal.',limit=LIMIT,primes=len(rows),angular_positions=sum(r['S'] for r in rows),cap_hist=dict(collections.Counter(r['cap'] for r in rows)),
    raw_deep_contacts=len(deep),raw_deep_distinct=len({r['p'] for r in deep}),archived_subset=len(arch_subset),unmatched_raw_contacts=[r for r in deep if (r['p'],r['phase']) not in arch],
    excluded_class_upper_bits=upper.bit_length(),lower_bits_exponent=37767,product_bits=J.bit_length(),product=str(J),gate_cap_hist=dict(collections.Counter(r['gate_cap'] for r in rows)),gate_product_bits=Jgate.bit_length(),gate_product=str(Jgate),gate_upper_bits=(4+48*Jgate).bit_length(),high_order_component_gt_power2=high_power,rows=rows,deep=deep,seconds=time.perf_counter()-start)
(P/('prime_contact_order_caps.json' if LIMIT==512 else f'prime_contact_order_caps_{LIMIT}.json')).write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ('rows','deep','product','gate_product')},flush=True)
