"""Research: universal modular-root obstruction and norm separation.
Exact integer arithmetic; not a global zero-free certificate.
"""
import json,sys,math,random,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import EQ13,HARD,powg,mul,norm,value,factors,normalize

def closed_factors(M):
    fs=factors(M)
    todo=list(fs);done=set()
    while todo:
        q=todo.pop()
        if q in done:continue
        done.add(q)
        if q==2:continue
        for p,e in factors(q*q-1).items():
            fs[p]=max(fs.get(p,0),e)
            if p not in done:todo.append(p)
    return fs

def modular_witness(terms,M):
    terms=normalize(terms)
    assert type(M) is int and M>=2
    fs=closed_factors(M);T=2*max(fs.values())+4
    r,L=0,1
    for q,e in sorted(fs.items()):
        for j in range(1,e+1):
            m=q**j;mod=m//2 if q==2 else m
            assert all(powg(z,T+L,mod)==powg(z,T,mod) for c,z in terms)
            prev=q**(j-1);n0=r+max(0,(T-r+L-1)//L)*L
            v=value(terms,n0,m)
            assert v%prev==0 and math.gcd(L//prev,q)==1
            r=(n0+(-(v//prev)*pow(L//prev,-1,q)%q)*L)%(q*L)
            L*=q
            n1=r+max(0,(T-r+L-1)//L)*L
            assert value(terms,n1,m)==0
    n=r+max(0,(T-r+L-1)//L)*L
    assert L%M==0 and value(terms,n,L)==0
    # Explicit state return at modulus M guarantees infinitely many witnesses.
    mod=M//2 if M%2==0 else M
    # For even M, S(n) has an explicit factor 2.
    assert all(powg(z,n+L,mod)==powg(z,n,mod) for c,z in terms)
    assert all(value(terms,n+k*L,M)==0 for k in (0,1,2,11))
    return n,L,T,r

def small_exhaustive(terms,n,L,T,r):
    roots=[z for c,z in terms]
    w=[powg(z,T,L) for z in roots]
    hits=[]
    for j in range(T,T+L):
        if (j+2*sum(mul(c,a,L)[0] for (c,z),a in zip(terms,w)))%L==0:hits.append(j%L)
        w=[mul(a,z,L) for a,z in zip(w,roots)]
    assert hits==[r]

def conjugate(z):return z[0],-z[1]
def add(x,y):return x[0]+y[0],x[1]+y[1]

def dominant_norm_check(n):
    a=powg((2,-1),n);b=powg((3,2),n);sgn=(-1)**n
    D=add(mul((34,0),a),mul((4*sgn,-sgn),conjugate(a)))
    N=conjugate(D)
    S=add(mul(D,b),mul(N,conjugate(b)))
    assert S==(value(HARD,n)-n,0)
    assert norm(a)==5**n and norm(b)==13**n
    assert 0<841*norm(a)<=norm(N)<=1521*norm(a)
    if n>=8:assert norm(N)<norm(b)
    return S[0]

def prime_offset_bound(n,p):
    # For n even, odd p not dividing 65, j=n-p is odd.
    assert n%2==0 and p>2 and p%5 and p%13
    j=n-p;h=abs(j)
    assert h>=1 and h%2
    # If j<0 multiply u(n) modulo p by 65^h to clear inverses.
    v=j if j>0 else j*65**h
    for c,z in HARD:
        zq=z if p%4==1 else conjugate(z)
        v+=2*mul(c,mul(zq,powg(z if j>0 else conjugate(z),h)))[0]
    assert v%2==1 and abs(v)<=(h+693)*65**h
    assert v%p==value(HARD,n,p)*(1 if j>0 else pow(65,h,p))%p
    return v

def main():
    from doam import prime
    t=time.perf_counter();rng=random.Random(20261213)
    cases=[EQ13,HARD,(((1,0),(0,0)),),(((1,1),(3,4)),((-2,3),(5,5)))]
    for _ in range(36):
        cases.append(tuple(((rng.randrange(-9,10),rng.randrange(-9,10)),(rng.randrange(-12,13),rng.randrange(-12,13))) for _ in range(rng.randrange(1,5))))
    count=exhaust=0
    for terms in cases:
        for M in (2,3,4,5,7,8,9,13,16,24,31,97,1009,2**20,3**8,13**5,2**8*5**3*17**2):
            witness=modular_witness(terms,M);count+=1
            if witness[1]<=5000:
                small_exhaustive(terms,*witness);exhaust+=1
    S=[dominant_norm_check(n) for n in range(101)]
    assert all(S)
    offsets=0
    for n in range(2,202,2):
        for p in range(max(3,n-15),n+16):
            if prime(p) and p not in (2,5,13):
                prime_offset_bound(n,p);offsets+=1
    report={"scope":"tests supporting mathematical lemmas, not global solution",
       "modular_witness_tests":count,"full_closure_exhaustive_tests":exhaust,
       "dominant_norm_tests":len(S),"dominant_prefix_0_to_7":S[:8],
       "prime_offset_identity_tests":offsets,"seconds":time.perf_counter()-t}
    with open("upper_routes_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
