import json,math,sys,time
from pathlib import Path
from sympy import factorint,isprime
from angular_fermat import power,mul,CA,CB
P=Path('exceptional_primes')
sys.set_int_max_str_digits(0)
lat=json.loads((P/'prime_harmonic_lattice.json').read_text())
arc=json.loads((P/'prime_exact_gate_formula.json').read_text())
refs={r['p']:r for r in arc['rows']}
def gp(z,n):
    r=(1,0)
    while n:
        if n&1:r=gm(r,z)
        n//=2
        if n:z=gm(z,z)
    return r
def gm(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def relation(a,b,h=1):
    x=gp((8,1 if a>=0 else -1),abs(a))
    y=gp((-4,7 if b>=0 else -7),abs(b))
    return abs(gp(gm(x,y),24*h)[1])
def lattice(u,v,d):
    g=math.gcd(u,d);m=d//g
    x=(-v*pow(u//g,-1,m))%m if m>1 else 0
    a,b=(m,0),(x,g)
    dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
    while True:
        if dot(b,b)<dot(a,a):a,b=b,a
        n=dot(a,a);r=(2*dot(a,b)+n)//(2*n)
        if r==0 or abs(2*dot(a,b))==n:break
        b=(b[0]-r*a[0],b[1]-r*a[1])
    assert abs(a[0]*b[1]-a[1]*b[0])==d
    return a,b
def contact_mod(j,m):
    a=mul(CA,power((8,1),48*j,m),m)
    b=mul(CB,power((-4,7),48*j,m),m)
    return (2+a[0]+b[0])%m
def strip(n):
    for q in [2,3,5,13]:
        while n%q==0:n//=q
    return n
def summary(n):
    n=strip(n);f=factorint(n,limit=10000)
    return dict(value=str(n),digits=len(str(n)),prime_factors=[int(q) for q in f if isprime(q) and q%4==3],unfactored=[str(q) for q in f if not isprime(q)])
out={'scope':'Retrospective fixed harmonic relation and archived full phase j. GCD of two independent lattice basis relations and scalar contact numerator. Modular evaluation avoids enormous second integer. No new prime search, no claim of predicting unknown j or p.','rows':[]}
path=P/'prime_harmonic_contact_gcd.json'
for row in lat['rows']:
    if not row['target']:continue
    p=row['p'];k=row['full'];a,b=lattice(k['u'],k['v'],k['d'])
    I=relation(*a);II=relation(*b);assert I and II and I%p==II%p==0
    L=math.gcd(I,II)
    for c in refs[p]['phases']:
        if not c['capzero']:continue
        j=c['phase']
        C=math.gcd(I,contact_mod(j,I));K=math.gcd(L,contact_mod(j,L))
        assert C%p==K%p==0
        z=dict(p=p,phase=j,relation=list(a),second_relation=list(b),I_digits=len(str(I)),II_digits=len(str(II)),lattice_gcd=summary(L),contact_gcd=summary(C),combined_gcd=summary(K))
        out['rows'].append(z)
        print(p,j,'digits',z['I_digits'],'lattice',z['lattice_gcd']['prime_factors'],'contact',z['contact_gcd']['prime_factors'],'combined',z['combined_gcd']['prime_factors'],flush=True)
    path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('TOTAL',len(out['rows']), 'contact unique',sum(r['contact_gcd']['prime_factors']==[r['p']] and not r['contact_gcd']['unfactored'] for r in out['rows']),'combined unique',sum(r['combined_gcd']['prime_factors']==[r['p']] and not r['combined_gcd']['unfactored'] for r in out['rows']),flush=True)

# Phase-free reconstruction from the two input vectors only.
for r in out['rows']:
    a,b=r['relation'],r['second_relation']
    d=abs(a[0]*b[1]-a[1]*b[0])
    candidates=[q for q in r['lattice_gcd']['prime_factors'] if (q+1)%d==0]
    r['phase_free']=dict(determinant=d,candidates=candidates,complete_factorization=not r['lattice_gcd']['unfactored'])
    assert candidates==[r['p']] and r['phase_free']['complete_factorization']
out['phase_free_unique']=len(out['rows'])
out['combined_exact_after_strip']=sum(int(r['combined_gcd']['value'])==r['p'] for r in out['rows'])
path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
