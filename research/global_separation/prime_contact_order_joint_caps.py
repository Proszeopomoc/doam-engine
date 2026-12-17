"""Descending-dependency support propagation for the independently generated S<=2048 envelope.
No new prime interval search or expansion of S.
"""
from pathlib import Path
import json,sys,math,re,time,collections
from sympy import factorint
from angular_fermat import normone_base,power,mul,CA,CB
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
data=json.loads((P/'prime_contact_order_caps_2048.json').read_text())
source=json.loads(Path('angular_fermat_joint_results.json').read_text())
old={int(p):e for p,e in source['remaining_caps'].items()}
txt=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8-sig')
def literal(k):return int(re.search(r'^def '+k+r' : Nat := ([0-9]+)$',txt,re.M)[1])
M=literal('M');r0=literal('r')
assert M==2**4096*3**2048*5**4096*7**2048*13**4096
assert (r0-4)%48==0 and M%48==0
N0=M//48;J0=(r0-4)//48
N1=154700;J1=149935
h=math.gcd(N0,N1);assert (J1-J0)%h==0
q=N1//h
J=J0+N0*((J1-J0)//h*pow(N0//h,-1,q)%q if q>1 else 0)
N=math.lcm(N0,N1)
assert J%N0==J0%N0 and J%N1==J1
def congruence_test(p,S,G,g,Q,v):
    # Q|T and r+S*k is the raw phase, z=g^k.
    h=math.gcd(S,Q);m=Q//h
    assert G%m==0
    inv=pow(S//h,-1,m) if m>1 else 0
    exp=G//m
    def test(r,z):
        if (v-r)%h:return False
        if m==1:return True
        k=((v-r)//h*inv)%m
        return pow(z,exp,p)==pow(g,k*exp,p)
    return test
def seeds(p):
    m=p*p;E=p*p
    a,b=[power(normone_base(x,m),E,m) for x in [(8,1),(-4,7)]]
    return a,b,pow(65,24*E,m)
# Start with the independently justified gate caps, intersect previous caps.
caps=old.copy()
for row in data['rows']:
    p=row['p'];caps[p]=min(caps.get(p,row['gate_cap']),row['gate_cap'])
assert all(caps[p]==(1 if p==5 else 0) for p in (2,3,5,13))
stats=[];removals=collections.Counter()
start=time.perf_counter()
for i,row in enumerate(sorted(data['rows'],key=lambda x:x['p'])):
    p,S,G,T=row['p'],row['S'],row['G'],row['period']
    initial=caps[p]
    if initial==0:
        stats.append(dict(p=p,S=S,initial=0,cap=0,reason='prior_zero_cap'));continue
    assert p>3 and T==S*G and math.gcd(T,p)==1
    R=pow(65,24,p);g=pow(R,S,p)
    fs=factorint(T);assert all(int(q)<p for q in fs)
    full=congruence_test(p,S,G,g,math.gcd(T,N),J)
    # Disallow forced powers beyond global caps of smaller primes.
    tests=[]
    for q,a in fs.items():
        q,a=int(q),int(a)
        if q in caps and caps[q]<a:
            Q=q**(caps[q]+1);tests.append((q,Q,congruence_test(p,S,G,g,Q,0)))
    if math.gcd(p,N)>1 and J%p!=0:
        caps[p]=0;stats.append(dict(p=p,S=S,initial=initial,cap=0,reason='p_forbidden_CRT'));continue
    m=p*p;A,B,Rt=seeds(p);x=y=(1,0);scale=1;inv2=pow(2,-1,m);sign=(-1)**G
    deep={v['r']:v['e'] for v in row['deep']}
    live=collections.Counter();local=collections.Counter();reject=collections.Counter()
    for r in range(S):
        D=(mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv2%m
        w=D*scale%m;F=(pow(w,G,m)-sign)%m
        if F%p==0:
            e=1 if F else deep[r]
            if e>initial:reject['prior_cap']+=1
            else:
                z=(-pow(w%p,-1,p))%p
                if not full(r,z):reject['full_CRT']+=1
                else:
                    local[e]+=1
                    for q,Q,test in tests:
                        if test(r,z):
                            reject['forced_cap']+=1;break
                    else:live[e]+=1
        x=mul(x,A,m);y=mul(y,B,m);scale=scale*Rt%m
    assert x==y==(1,0)
    cap=max(live,default=0);assert cap<=initial
    caps[p]=cap;removals.update(reject)
    stats.append(dict(p=p,S=S,initial=initial,cap=cap,full_crt_hist=dict(local),surviving_hist=dict(live),reject=dict(reject),
                      cap_tests=[[q,Q] for q,Q,_ in tests]))
    if (i+1)%500==0:print('checked',i+1,'generated rows',flush=True)
L=5*math.prod(p**caps[p] for p in (r['p'] for r in data['rows']))
assert L<=int(data['gate_product']) and (4+48*L)<2**37767
# For least high-order prime p, every prime factor of period T is smaller
# than p, hence must belong to low-order support if it divides j.
# Check archived deep contacts only (not all possible high-order primes).
arc=json.loads((P/'prime_exact_gate_formula.json').read_text())
audit=[]
for row in arc['rows']:
    p,S,G=row['p'],row['S'],row['G']
    if S<=2048:continue
    T=S*G;assert all(int(q)<p for q in factorint(T))
    for c in row['phases']:
        if not c['capzero']:continue
        phase=c['phase'];factor=math.gcd(T,phase);allowed=math.gcd(T,L)
        actual_order=T//factor;min_order=T//allowed
        ok=L%factor==0
        assert ok==(actual_order%min_order==0)
        audit.append(dict(p=p,S=S,phase=phase,forced_gcd=factor,allowed_gcd=allowed,
                          actual_normalized_order=actual_order,order_multiple=min_order,possible_least_high=ok))
out=dict(scope='Same S<=2048 generated support. Full archived CRT and ascending forced-cap tests; local-necessary filtering only. Least-high-order audit of archived selected deep phases, not all prime support.',primes=len(stats),
         cap_hist=dict(collections.Counter(r['cap'] for r in stats)),strengthened=sum(r['cap']<r['initial'] for r in stats),
         rejected_phase_hist=dict(removals),baseline_gate_product_bits=data['gate_product_bits'],
         low_product_bits=L.bit_length(),low_product=str(L),upper_bits=(4+48*L).bit_length(),
         high_component_gt_power2=37761-L.bit_length(),
         least_high_archive_tests=len(audit),least_high_archive_eliminated=sum(not r['possible_least_high'] for r in audit),
         least_high_audit=audit,stats=stats,seconds=time.perf_counter()-start)
(P/'prime_contact_order_joint_caps.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ('stats','least_high_audit','low_product')},flush=True)
