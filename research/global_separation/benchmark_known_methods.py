"""Audit known joint/termwise anchor criteria, not a new general theorem.
Exact local CRT residues, cyclotomic divisibility, independent certificate replay.
Run from repo root. Only the 2433 remaining UNKNOWN records are searched.
"""
import json,sys,time,math
from pathlib import Path
from functools import lru_cache
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,conj,norm,prime,value,factors,UNITS,phase_period,prefix,normalize
from benchmark import dataset
from sympy import cyclotomic_poly,Poly,symbols
T=64
P=10000
X=symbols("x")

@lru_cache(None)
def fac(n):return tuple(factors(n).items())

@lru_cache(None)
def state_period(roots,q,j):
    m=q**j;mod=m//2 if q==2 else m
    E=q**(j-1)*(phase_period(q) if q>2 else 1)
    assert all(powg(z,T,mod)==powg(z,T+E,mod) for z in roots),(q,j,roots)
    return m,mod,E

@lru_cache(120000)
def basis(roots,mod,n):
    return tuple(powg(z,n,mod) for z in roots)

class LocalClock:
    def __init__(self,t):
        self.t=t;self.roots=tuple(z for c,z in t);self.cache={};self.rescache={1:0}
    def res(self,M):
        if M in self.rescache:return self.rescache[M]
        r,L=0,1
        for q,j in fac(M):
            m=q**j
            r+=L*((self.nu(q,j)-r)*pow(L,-1,m)%m);L*=m
        assert L==M
        self.rescache[M]=r
        return r
    def nu(self,q,e):
        if q in self.cache:
            j,t=self.cache[q]
            if j>=e:return t%q**e
        else:j,t=0,0
        D=phase_period(q) if q>2 else 1
        r=self.res(D)
        while j<e:
            j+=1;m,mod,E=state_period(self.roots,q,j);prev=q**(j-1)
            n0=r if prev==1 else r+D*((t-r)*pow(D,-1,prev)%prev)
            n=T+(n0-T)%E
            s=sum(2*(c[0]*v[0]-c[1]*v[1]) for (c,z),v in zip(self.t,basis(self.roots,mod,n)))
            v=(t+s)%m
            assert v%prev==0
            t+=(-(v//prev)%q)*prev
            assert (t+s)%m==0
        self.cache[q]=(e,t)
        return t

@lru_cache(None)
def embed(p):
    return next(i for i in range(1,p) if (i*i+1)%p==0) if p%4==1 else None

@lru_cache(120000)
def phase(roots,p,r):
    I=embed(p)
    if I is not None:
        return tuple(pow((z[0]+I*z[1])%p,r,p) for a in roots for z in (a,conj(a)))
    a=[powg(z,r,p) for z in roots]
    return tuple(v for x in a for v in (x,(x[0],-x[1]%p)))

@lru_cache(512)
def phi(m):
    return Poly(cyclotomic_poly(m,X),X)

def exact_joint(t,p,r):
    roots=tuple(z for c,z in t);I=embed(p);D=phase_period(p)
    vs=phase(roots,p,r)
    cs=tuple(c for a,z in t for c in (a,conj(a)))
    if I is not None:
        times=lambda a,b:a*b%p
        power=lambda a,n:pow(a,n,p)
        one=1
        ph=lambda c:(c[0]+I*c[1])%p
        ss=[times(ph(c),v) for c,v in zip(cs,vs)]
        if sum(ss)%p:return None
        termwise=all((ss[i]+ss[i+1])%p==0 for i in (0,2))
    else:
        times=lambda a,b:mul(a,b,p)
        power=lambda a,n:powg(a,n,p)
        one=(1,0);I=(0,1)
        ss=[times(c,v) for c,v in zip(cs,vs)]
        if any(sum(s[i] for s in ss)%p for i in (0,1)):return None
        termwise=all(all((ss[i][j]+ss[i+1][j])%p==0 for j in (0,1)) for i in (0,2))
    # For all coefficients in this benchmark conjugate(c)/c is a unit.
    # Hence pairwise cancellation mod p gives exact root-of-unity cancellation.
    if termwise and all(any(mul(c,e)==conj(c) for e in UNITS) and norm(c)%p for c,z in t):
        return {"method":"TERM","anchor":p,"phase_residue":r}
    ratios=[times(v,power(vs[0],D-1)) for v in vs]+[I]
    orders=[]
    for v in ratios:
        o=D
        for q,e in fac(D):
            while o%q==0 and power(v,o//q)==one:o//=q
        assert power(v,o)==one
        orders.append(o)
    m=math.lcm(*orders)
    # Construct generator of exact order m using prime-power components.
    h=one
    for q,e in fac(m):
        j=next(j for j,o in enumerate(orders) if o%q**e==0)
        h=times(h,power(ratios[j],orders[j]//q**e))
    assert power(h,m)==one and all(power(h,m//q)!=one for q,e in fac(m))
    logs={};v=one
    for k in range(m):logs[v]=k;v=times(v,h)
    assert v==one and len(logs)==m
    coeffs=Counter()
    for c,v in zip(cs,ratios):
        k=logs[v];coeffs[k]+=c[0];coeffs[(k+logs[I])%m]+=c[1]
    P0=Poly.from_dict({(k,):a for k,a in coeffs.items() if a},X,domain="ZZ")
    if not P0.rem(phi(m)).is_zero:return None
    return {"method":"CYCLOTOMIC","anchor":p,"phase_residue":r,"order":m,
            "polynomial":dict(coeffs)}

def independent_residue(t,D):
    # Independently build the closed modulus and replay the old global clock.
    M=D
    while True:
        M2=math.lcm(M,*(phase_period(q) for q,e in fac(M) if q>2))
        if M2==M:break
        M=M2
    roots=tuple(z for c,z in t);r,L=0,1
    for q,e in fac(M):
        for j in range(1,e+1):
            m=q**j;mod=m//2 if q==2 else m
            assert all(powg(z,T+L,mod)==powg(z,T,mod) for z in roots)
            n=r+max(0,(T-r+L-1)//L)*L
            v=value(t,n,m);prev=q**(j-1)
            assert v%prev==0 and math.gcd(L//prev,q)==1
            r=(n+(-(v//prev)*pow(L//prev,-1,q)%q)*L)%(L*q)
            L*=q
    assert L==M
    return r%D

def verify(t,c):
    p=c["anchor"];D=phase_period(p)
    assert prime(p) and all(norm(z)%p for a,z in t)
    assert prefix(t,T) is None
    r=independent_residue(t,D)
    assert r==c["phase_residue"] and exact_joint(t,p,r)==c
    return True

def main():
    old=json.loads(Path("research/global_separation/benchmark_clock_997.json").read_text())
    base=json.loads(Path("benchmark_results_v11.json").read_text())
    seqs=dataset();assert all(normalize(t)==normalize(b["terms"]) for t,b in zip(seqs,base["records"]))
    pending=[r for r in old["records"] if r["status"]=="UNKNOWN"]
    assert len(pending)==2433
    ps=[p for p in range(3,P,2) if prime(p)]
    out=[];counts=Counter();newsmall=0;t0=time.perf_counter()
    for j,row in enumerate(pending,1):
        i=row["index"];t=seqs[i];roots=tuple(z for c,z in t);clock=LocalClock(t)
        prior=int(row["first_tail_candidate"]);hit=None
        assert prefix(t,T) is None
        for p in ps:
            if any(norm(z)%p==0 for z in roots):continue
            D=phase_period(p)
            if p<=997:
                # The previous clock includes p and D: exact modular zero
                # implies p divides index whenever the lifted correction vanishes.
                if prior%p:continue
                r=prior%D
            else:
                r=clock.res(D)
            c=exact_joint(t,p,r)
            if c is not None:
                assert verify(t,c)
                hit=c;break
        if hit:
            rec={"index":i,"status":"CERTIFIED","certificate":hit}
            counts[hit["method"]]+=1
            if hit["anchor"]<=997:newsmall+=1
        else:
            rec={"index":i,"status":"UNKNOWN"};counts["UNKNOWN"]+=1
        out.append(rec)
        if j%100==0:print("PROGRESS",j,len(pending),dict(counts),"same_limit_new",newsmall,"sec",round(time.perf_counter()-t0,2),flush=True)
    totalnew=counts["TERM"]+counts["CYCLOTOMIC"]
    report={"scope":"previous 2433 UNKNOWN; known reference criteria (PR18) with local CRT replay; per-certificate Lean verification not performed",
      "prime_limit_exclusive":P,"seconds":time.perf_counter()-t0,"new_counts":dict(counts),
      "same_limit_new":newsmall,"total_counts":{"CERTIFIED":2052+totalnew,"ZERO":366,"UNKNOWN":counts["UNKNOWN"]},
      "records":out}
    with open("research/global_separation/benchmark_known_methods_10000.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="records"},indent=2),flush=True)
if __name__=="__main__":main()
