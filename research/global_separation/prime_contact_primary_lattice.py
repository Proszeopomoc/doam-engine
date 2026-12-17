"""Prime-free (once lattice/phase/order are given) primary contact numerator.
No prime scan: replay fixed 228 archived charts and 63 raw contacts.
"""
import json,math,time,sys
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
lat=json.loads((P/'prime_harmonic_lattice.json').read_text())
arc=json.loads((P/'prime_exact_gate_formula.json').read_text())
refs={r['p']:r for r in arc['rows']}
gcdarc=json.loads((P/'prime_harmonic_contact_gcd.json').read_text())
gcdrefs={r['p']:int(r['lattice_gcd']['value']) for r in gcdarc['rows']}
def gm(a,b,m=None):
    z=a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
    return tuple(x%m for x in z) if m else z
def gp(z,n):
    r=(1,0)
    while n:
        if n&1:r=gm(r,z)
        n//=2
        if n:z=gm(z,z)
    return r
def relation(a,b):
    return abs(gp(gm(gp((8,1 if a>=0 else -1),abs(a)),
                     gp((-4,7 if b>=0 else -7),abs(b))),24)[1])
def lattice(u,v,d):
    g=math.gcd(u,d);m=d//g
    a,b=(m,0),((-v*pow(u//g,-1,m))%m if m>1 else 0,g)
    dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
    while True:
        if dot(b,b)<dot(a,a):a,b=b,a
        n=dot(a,a);r=(2*dot(a,b)+n)//(2*n)
        if r==0 or abs(2*dot(a,b))==n:break
        b=(b[0]-r*a[0],b[1]-r*a[1])
    assert abs(a[0]*b[1]-a[1]*b[0])==d
    return a,b
def strip(n,z):
    while (g:=math.gcd(n,z))>1:n//=g
    return n
def add(a,b,m):return ((a[0]+b[0])%m,(a[1]+b[1])%m)
def scale(a,k,m):return (a[0]*k%m,a[1]*k%m)
def neg(a,m):return scale(a,-1,m)
def spow(z,k,m):
    # norm-one z: conjugate gives inverse, only denominators powers of 65.
    return power(z if k>=0 else (z[0],-z[1]%m),abs(k),m)
def numerator(l1,l2,G,r,k,m,degree):
    a,b=l1;c,d=l2;D0=a*d-b*c;D=D0*G
    x,y=[normone_base(z,m) for z in [(8,1),(-4,7)]]
    R=pow(65,24,m)
    U=mul(spow(x,a,m),spow(y,b,m),m)
    V=mul(spow(x,c,m),spow(y,d,m),m)
    E1=((U[0]-1)%m,U[1]);E2=((V[0]-1)%m,V[1]);E0=((pow(R,G,m)-1)%m,0)
    if degree==3:
        # Twice truncated logarithm; no division.
        E1,E2,E0=[add(scale(z,2,m),neg(mul(z,z,m),m),m) for z in (E1,E2,E0)]
    W1=add(scale(add(scale(E1,d,m),scale(E2,-b,m),m),r*G,m),scale(E0,k*D0,m),m)
    W2=add(scale(add(scale(E1,-c,m),scale(E2,a,m),m),r*G,m),scale(E0,k*D0,m),m)
    if degree==2:
        K=D
        Z=[add((D%m,0),neg(w,m),m) for w in (W1,W2)]
    else:
        K=8*D*D
        Z=[add(add((K%m,0),scale(w,-4*D,m),m),mul(w,w,m),m) for w in (W1,W2)]
    raw=[scale(power(z,r,m),pow(R,k,m),m) for z in (x,y)]
    return (4*K+2*sum(mul(C,mul(z,q,m),m)[0] for C,z,q in zip((CA,CB),raw,Z)))%m,K
def composite_contact(L0,S,G,r,k,degree):
    # Simultaneous torsion lift modulo L0^degree, WITHOUT factoring L0.
    m=L0**degree;P=L0**(degree-1)
    def exponent(order):
        return P*pow(P,-1,order) if order>1 else 0
    x,y=[normone_base(z,m) for z in [(8,1),(-4,7)]]
    R=pow(65,24,m)
    assert power(x,S,L0)==power(y,S,L0)==(1,0) and pow(R,G,L0)==1
    E=exponent(S);F=exponent(G)
    X,Y=[power(z,r*E,m) for z in (x,y)]
    Rt=pow(R,k*F,m)
    assert power(X,S,m)==power(Y,S,m)==(1,0) and pow(Rt,G,m)==1
    return (4+2*Rt*(mul(CA,X,m)[0]+mul(CB,Y,m)[0]))%m
def raw_contact(r,k,m):
    X,Y=[power(normone_base(z,m),r,m) for z in [(8,1),(-4,7)]]
    return (4+2*pow(65,24*k,m)*(mul(CA,X,m)[0]+mul(CB,Y,m)[0]))%m
def direct(p,r,k,degree):
    m=p**degree;E=p**(2*(degree-1))
    X,Y=[power(normone_base(z,m),r*E,m) for z in [(8,1),(-4,7)]]
    R=pow(65,24*k*E,m)
    return (4+2*R*(mul(CA,X,m)[0]+mul(CB,Y,m)[0]))%m
def test(l1,l2,G,p,r,k):
    for degree in (2,3):
        m=p**degree;n,K=numerator(l1,l2,G,r,k,m,degree)
        assert math.gcd(K,p)==1
        assert n==K*direct(p,r,k,degree)%m
    return direct(p,r,k,3)
start=time.perf_counter();rows=[];basic_checks=0;raw_checks=0
for row in lat['rows']:
    p=row['p'];f=row['full'];ref=refs[p];S,G=ref['S'],ref['G']
    l1,l2=lattice(f['u'],f['v'],f['d']);D0=l1[0]*l2[1]-l1[1]*l2[0]
    assert S==abs(D0)
    # L0 computed WITHOUT prime p in its construction; p only audits.
    I,J=relation(*l1),relation(*l2);assert I and J
    L=strip(math.gcd(I,J),2*3*5*13)
    if p in gcdrefs:assert L==gcdrefs[p]
    L0=strip(math.gcd(L,(pow(65,24*G,L)-1)%L),2*D0*G)
    assert L0%p==0
    # Fixed control phases independent of labels; check both precisions.
    for r,k in ((0,0),(1%S,1%G),(S-1,G-1)):
        test(l1,l2,G,p,r,k)
        for depth in (2,3,4):
            assert composite_contact(L0,S,G,r,k,depth)%p**depth==direct(p,r,k,depth)
        basic_checks+=1
    for q in ref['phases']:
        r,k=q['r'],q['phase']%G;assert q['phase']%S==r
        c=test(l1,l2,G,p,r,k);assert c%(p*p)==0 and c%(p**3)!=0
        # The modular gcd evaluates the prime-independent rational numerator
        # after clearing its power-of-65 denominator, a unit modulo L0.
        n2,_=numerator(l1,l2,G,r,k,L0**2,2)
        n3,_=numerator(l1,l2,G,r,k,L0**3,3)
        g2=math.gcd(n2,L0**2);g3=math.gcd(n3,L0**3)
        gn=[math.gcd(composite_contact(L0,S,G,r,k,a),L0**a) for a in (2,3,4,5)]
        assert gn[:2]==[g2,g3]
        assert all(g%p**2==0 and g%p**3!=0 for g in gn[1:])
        gu=math.gcd(raw_contact(r,k,L0**2),L0**2)
        assert g2%p**2==0 and g3%p**2==0 and g3%p**3!=0
        rows.append(dict(p=p,basis=[l1,l2],S=S,G=G,r=r,k=k,L=str(L),L0=str(L0),
            uncorrected_gcd2=str(gu),gcd2=str(g2),gcd3=str(g3),composite_gcds=list(map(str,gn)),selected=q['capzero'],depth=2))
        raw_checks+=1
# Exhaustive cross-check of one existing small chart, not a prime search.
p=263;ref=refs[p];S,G=ref['S'],ref['G'];f=next(q['full'] for q in lat['rows'] if q['p']==p)
l1,l2=lattice(f['u'],f['v'],S);hist=[0]*4
for r in range(S):
    for k in range(G):
        c=test(l1,l2,G,p,r,k);e=0
        while e<3 and c%p==0:e+=1;c//=p
        hist[e]+=1
assert hist[2]==1 and hist[3]==0
out=dict(scope='Fixed charts, orders, phases from archive; no prime scan. Formula and gcd use no p in construction once chart is specified; validation does. Not independent chart selection or global support bound.',charts=len(lat['rows']),basic_phase_checks=basic_checks,raw_contact_checks=raw_checks,
    exact_prime_square_gcd2=sum(int(r['gcd2'])==r['p']**2 for r in rows),
    exact_prime_square_gcd3=sum(int(r['gcd3'])==r['p']**2 for r in rows),
    selected_exact_square_gcd3=sum(r['selected'] and int(r['gcd3'])==r['p']**2 for r in rows),
    uncorrected_exact_prime_square=sum(int(r['uncorrected_gcd2'])==r['p']**2 for r in rows),
    uncorrected_contains_prime_square=sum(int(r['uncorrected_gcd2'])%r['p']**2==0 for r in rows),
    composite_exact_square_all_four_precisions=sum(all(int(v)==r['p']**2 for v in r['composite_gcds']) for r in rows),
    exhaustive263_depth_hist=hist,rows=rows,seconds=time.perf_counter()-start)
(P/'prime_contact_primary_lattice.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k!='rows'},flush=True)
