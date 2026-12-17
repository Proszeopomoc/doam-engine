import json,math
from pathlib import Path
from sympy import factorint
from sympy.ntheory.modular import crt
from angular_fermat import normone_base,power,mul,CA,CB,GATES
from polynomial_spectral_test import order
P=Path('exceptional_primes')
N=math.lcm(*(n for _,n in GATES));J=int(crt([n for _,n in GATES],[a for a,_ in GATES])[0])
checkpoint=json.loads(Path(r'D:\DOAM_ENGINE\research\global_separation\witt_long_checkpoint.json').read_text())
caps={int(k):v for k,v in checkpoint['caps'].items()}
def setup(p):
    m=p*p;R=pow(65,24,p)
    X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
    S=math.lcm(order(X,p,p+1),order(Y,p,p+1));G=order((R,0),p,p-1)
    assert math.gcd(S,G)==1
    hs,hg=math.gcd(S,N),math.gcd(G,N)
    qs=[int(q) for q in factorint(S) if caps.get(q)==0]
    qg=[int(q) for q in factorint(G) if caps.get(q)==0]
    return p,m,R,X,Y,S,G,hs,hg,qs,qg
def D_at(ctx,r):
    p,m,R,X,Y,S,G,hs,hg,qs,qg=ctx
    return (mul(CA,power(X,r,m),m)[0]+mul(CB,power(Y,r,m),m)[0])*pow(2,-1,m)%m
def criteria(ctx,r,D):
    p,m,R,X,Y,S,G,hs,hg,qs,qg=ctx
    w=(pow(D,p,m)-D)%m==0
    base=(r-J)%hs==0 and pow(D,G//hg,p)==pow(-pow(R,-J,p),G//hg,p)
    cap=all(r%q for q in qs) and all(pow(D,G//q,p)!=pow(-1,G//q,p) for q in qg)
    return w and base,w and base and cap
a=json.loads((P/'polynomial_population_audit.json').read_text())
h=json.loads((P/'polynomial_holdout_results.json').read_text())
v=json.loads((P/'prime_predictor_iterations.json').read_text())
old=json.loads((P/'prime_predictor_analytic.json').read_text())
rows=a['rows']+a['controls']+h['rows']+old['verification']+v['verification']
result=[];targets=set()
for row in rows:
    p=row['p'];ctx=setup(p);S,G=ctx[5:7];T=S*G
    if 'S' in row:assert (S,G)==(row['S'],row['G'])
    phases=row.get('raw_phases',row.get('phases',[]));rr=[]
    for c in phases:
        r=c['angular_r'];D=D_at(ctx,r);base,cap=criteria(ctx,r,D)
        expected=all((c['j']-a)%math.gcd(c['modulus'],n)==0 for a,n in GATES)
        assert base==expected
        expected_cap=expected and all(caps.get(q)!=0 for q in factorint(math.gcd(c['j'],T)))
        assert cap==expected_cap
        if c.get('recorded'):assert cap
        rr.append(dict(r=r,phase=c['phase'],gates=base,capzero=cap,recorded=c.get('recorded')))
    result.append(dict(p=p,S=S,G=G,hs=ctx[7],hg=ctx[8],capzero_s=ctx[9],capzero_g=ctx[10],phases=rr))
# Independent computation from p alone on difficult positives and known controls.
sample=[263,41047,64591,134039,91691,91331,90803,101603,1031,2411,144407,146023]
direct=[]
for p in sample:
    ctx=setup(p);S=ctx[5];hs=ctx[7];r0=J%hs;m=ctx[1]
    X,Y=ctx[3:5];x,y=power(X,r0,m),power(Y,r0,m);dx,dy=power(X,hs,m),power(Y,hs,m)
    inv=pow(2,-1,m);gates=[];cap=[]
    for r in range(r0,S,hs):
        D=(mul(CA,x,m)[0]+mul(CB,y,m)[0])*inv%m
        b,c=criteria(ctx,r,D)
        if b:gates.append(r)
        if c:cap.append(r)
        x,y=mul(x,dx,m),mul(y,dy,m)
    ref=next(r for r in result if r['p']==p)
    assert gates==sorted(z['r'] for z in ref['phases'] if z['gates'])
    assert cap==sorted(z['r'] for z in ref['phases'] if z['capzero'])
    direct.append(dict(p=p,S=S,angular_checks=S//hs,gates=gates,capzero=cap))
    print(direct[-1],flush=True)
out=dict(scope='Exact formula for local depth>=2 plus original index gates and zero-cap exclusions for frozen checkpoint. Not full joint compatibility or prime generator. Archive-root replay plus independent angular evaluation on 12 already known cases, no new prime scan or ML.',N=N,J=J,checkpoint=checkpoint['last_prime'],rows=result,direct=direct)
(P/'prime_exact_gate_formula.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('TOTAL',len(result),sum(len(r['phases']) for r in result),sum(z['gates'] for r in result for z in r['phases']),sum(z['capzero'] for r in result for z in r['phases']),flush=True)
