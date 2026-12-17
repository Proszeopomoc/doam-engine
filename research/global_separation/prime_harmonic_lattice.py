import json,math,collections
from pathlib import Path
from sympy import factorint
from angular_fermat import normone_base,power,mul
from polynomial_spectral_test import order
P=Path('exceptional_primes');N=154700
data=json.loads((P/'prime_exact_gate_formula.json').read_text())
targets={r['p'] for r in data['rows'] if any(c['capzero'] for c in r['phases'])}
assert len(targets)==44
def lattice(u,v,d):
    g=math.gcd(u,d);m=d//g
    x=(-v*pow(u//g,-1,m))%m if m>1 else 0
    a=(m,0);b=(x,g)
    dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
    while True:
        if dot(b,b)<dot(a,a):a,b=b,a
        n=dot(a,a);r=(2*dot(a,b)+n)//(2*n)
        if r==0 or abs(2*dot(a,b))==n:break
        b=(b[0]-r*a[0],b[1]-r*a[1])
    assert abs(a[0]*b[1]-a[1]*b[0])==d
    assert all((u*x+v*y)%d==0 for x,y in [a,b])
    if a[0]<0 or (a[0]==0 and a[1]<0):a=(-a[0],-a[1])
    return a,b
def row(p,restrict):
    A,B=[normone_base(z,p) for z in [(8,1),(-4,7)]]
    S=math.lcm(order(A,p,p+1),order(B,p,p+1));h=math.gcd(S,N) if restrict else 1;d=S//h
    a,b=[power(z,h,p) for z in [A,B]]
    oa,ob=[order(z,p,p+1) for z in [a,b]]
    delta=(1,0)
    for q,e in factorint(d).items():
        z,o=next((z,o) for z,o in [(a,oa),(b,ob)] if o%q**e==0)
        delta=mul(delta,power(z,o//q**e,p),p)
    step=math.isqrt(d)+1;tab={};z=(1,0)
    for k in range(step):tab.setdefault(z,k);z=mul(z,delta,p)
    f=power(delta,(-step)%d,p)
    def log(z):
        for k in range(step+1):
            if z in tab:return (k*step+tab[z])%d
            z=mul(z,f,p)
        raise ValueError('log')
    u,v=log(a),log(b);l,basis=lattice(u,v,d);x,y=l
    assert mul(power(a,x%d,p),power(b,y%d,p),p)==(1,0)
    # Independent Gaussian-power identity, signed exponents via conjugation.
    a0=(8,1 if x>=0 else -1);b0=(-4,7 if y>=0 else -7)
    Z=mul(power(a0,abs(x),p),power(b0,abs(y),p),p)
    assert power(Z,24*h,p)[1]==0
    return dict(p=p,S=S,h=h,d=d,u=u,v=v,relation=list(l),norm2=x*x+y*y,normalized=(x*x+y*y)/d)
out={'scope':'No new prime scans; 228 archived primes, 44 selected, 184 other. Exact shortest two-frequency lattice relations, exploratory matched-by-period-scale only; not a new independent zero condition.','rows':[]}
for r in data['rows']:
    p=r['p'];out['rows'].append(dict(p=p,target=p in targets,full=row(p,False),restricted=row(p,True)))
for kind in ['full','restricted']:
    print(kind)
    for target in [True,False]:
        a=[r[kind] for r in out['rows'] if r['target']==target]
        c=collections.Counter(tuple(r['relation']) for r in a)
        z=sorted(r['normalized'] for r in a)
        print(target,len(a),'median',z[len(z)//2],'short<=8',sum(r['norm2']<=64 for r in a),'repeats',c.most_common(8),flush=True)
    for p in [263,41047,64591,101603,134039,146023]:
        print(next(r[kind] for r in out['rows'] if r['p']==p),flush=True)
(P/'prime_harmonic_lattice.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
