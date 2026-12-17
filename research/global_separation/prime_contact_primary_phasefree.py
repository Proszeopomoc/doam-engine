"""Phase-free, prime-free candidate extraction from a fixed angular chart and G.
Replays the same 228 charts, not new primes; input charts remain retrospective.
"""
import json,sys,time,math,collections
from pathlib import Path
from sympy import factorint,isprime
from polynomial_spectral_test import order
src=Path('prime_contact_primary_lattice.py').read_text()
exec(compile(src[:src.index('start=time.perf_counter();rows=[]')],'primary_defs','exec'))
start=time.perf_counter();results=[];fact_cache={};steps=0
def extract(l1,l2,S,G):
    global steps
    I,J=relation(*l1),relation(*l2)
    L=strip(math.gcd(I,J),2*3*5*13)
    L0=strip(math.gcd(L,(pow(65,24*G,L)-1)%L),2*S*G)
    if L0==1:return L0,[],0,0
    m=L0**2
    E=L0*pow(L0,-1,S) if S>1 else 0
    a,b=[power(normone_base(z,m),E,m) for z in [(8,1),(-4,7)]]
    assert power(a,S,m)==power(b,S,m)==(1,0)
    x=y=(1,0)
    inv2=pow(2,-1,m)
    candidates=[];hits=0;bad=0;cache={}
    for r in range(S):
        D=((mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv2)%m
        f=(pow(D,G,m)+1)%m
        v=math.gcd(f,m)
        h=math.gcd(v//math.gcd(v,L0),L0)
        if h>1:
            hits+=1
            if h not in fact_cache:fact_cache[h]=list(map(int,factorint(h)))
            for q in fact_cache[h]:
                # For a general non-squarefree L0 this extraction detects
                # v_q(f)>v_q(L0), not necessarily every depth-2 contact.
                if q%4!=3 or (q+1)%S or (q-1)%G:continue
                if q not in cache:
                    assert isprime(q)
                    X,Y=[normone_base(z,q) for z in [(8,1),(-4,7)]]
                    R=pow(65,24,q)
                    ok=(math.lcm(order(X,q,q+1),order(Y,q,q+1))==S and
                        order((R,0),q,q-1)==G)
                    table={}
                    if ok:
                        z=1
                        for k in range(G):table[z]=k;z=z*R%q
                    cache[q]=table
                table=cache[q]
                if not table:bad+=1;continue
                k=table[(-pow(D%q,-1,q))%q]
                j=(r+S*((k-r)*pow(S,-1,G)%G))%(S*G) if G>1 else r
                candidates.append([q,r,k,j])
        x=mul(x,a,m);y=mul(y,b,m);steps+=1
    assert x==y==(1,0)
    return L0,candidates,hits,bad
for i,row in enumerate(lat['rows']):
    p=row['p'];f=row['full'];ref=refs[p];S,G=ref['S'],ref['G']
    l1,l2=lattice(f['u'],f['v'],S)
    L0,got,hits,bad=extract(l1,l2,S,G)
    assert L0%p==0 and L0%(p*p)!=0 # check completeness premise, NOT used by extract
    expect=sorted([[p,q['r'],q['phase']%G,q['phase']] for q in ref['phases']])
    found=sorted(x for x in got if x[0]==p)
    assert found==expect,(p,found,expect)
    extra=[x for x in got if x[0]!=p]
    results.append(dict(p=p,S=S,G=G,L0=str(L0),contacts=got,extra=extra,hits=hits,bad_order=bad))
    if (i+1)%40==0:print('checked',i+1,'charts; angular steps',steps,flush=True)
out=dict(scope='Inverse candidate extraction: given only lattice basis and scalar order, construct composite L0 and test angular positions without p or phase. Archive p used afterward for verification; charts themselves derived from known p. No new prime interval search or global parameter bound. Complete depth2 recovery in this sample since v_p(L0)=1, not universally for non-squarefree L0.',
    charts=len(results),angular_steps=steps,raw_contacts=sum(len(x['contacts'])-len(x['extra']) for x in results),
    additional_contacts=sum(len(x['extra']) for x in results),unfiltered_angular_hits=sum(x['hits'] for x in results),
    distinct_small_gcd_values=len(fact_cache),rows=results,seconds=time.perf_counter()-start)
(P/'prime_contact_primary_phasefree.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k!='rows'},flush=True)
