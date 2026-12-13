"""DOAM Engine 1.0.0: exact, bounded certificate search for Gaussian LRS."""
from __future__ import annotations
from dataclasses import dataclass, asdict
from functools import lru_cache
from math import gcd, isqrt, lcm
import hashlib, json
VERSION = "1.0.0"
G = tuple[int, int]
Term = tuple[G, G]
UNITS = ((1,0),(0,1),(-1,0),(0,-1))
EQ13 = (((4,0),(8,1)),((2,0),(-4,7)))
HARD = (((4,1),(-4,7)),((34,0),(8,1)))

def mul(a,b,M=None):
    v=(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    return v if M is None else (v[0]%M,v[1]%M)

def conj(z): return z[0],-z[1]
def norm(z): return z[0]**2+z[1]**2
def powg(z,n,M=None):
    if n<0: raise ValueError("negative index")
    w=(1,0)
    while n:
        if n&1: w=mul(w,z,M)
        n//=2
        if n: z=mul(z,z,M)
    return w

@lru_cache(maxsize=2048)
def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def normalize(terms):
    if not isinstance(terms,(list,tuple)) or not 1<=len(terms)<=32:
        raise ValueError("expected 1..32 [coefficient,root] pairs")
    out=[]
    for t in terms:
        if not isinstance(t,(list,tuple)) or len(t)!=2: raise ValueError("invalid term")
        for z in t:
            if not isinstance(z,(list,tuple)) or len(z)!=2 or any(type(x) is not int or x.bit_length()>256 for x in z):
                raise ValueError("each Gaussian coordinate must be an integer of at most 256 bits")
        out.append((tuple(t[0]),tuple(t[1])))
    return tuple(out)

def fingerprint(terms):
    return hashlib.sha256(json.dumps(terms,separators=(",",":")).encode()).hexdigest()

def value(terms,n,M=None):
    if type(n) is not int or n<0 or (M is not None and (type(M) is not int or M<2)):
        raise ValueError("invalid index or modulus")
    return (n+sum(2*mul(c,powg(z,n,M),M)[0] for c,z in terms)) if M is None else (n+sum(2*mul(c,powg(z,n,M),M)[0] for c,z in terms))%M

def factors(n):
    d=2; out={}
    while d*d<=n:
        while n%d==0: out[d]=out.get(d,0)+1; n//=d
        d+=1
    if n>1: out[n]=1
    return out

def period_bound(M):
    return lcm(M,*((4*2**e if q==2 else q**(e-1)*(q*q-1)) for q,e in factors(M).items()))

def closure(D,limit):
    M=D
    while True:
        t=lcm(M,*(q*q-1 for q in factors(M) if q>2))
        if t==M:return M
        if t>limit:return D
        M=t

def phase_period(p): return p-1 if p%4==1 else p*p-1

@lru_cache(maxsize=64)
def phase_patterns(roots,p):
    """For split primes use a single embedding; for inert primes use F_p[i]."""
    D=phase_period(p)
    zs=tuple(w for z in roots for w in (z,conj(z)))
    if p%4==1:
        I=next(x for x in range(1,p) if (x*x+1)%p==0)
        phi=lambda z:(z[0]+I*z[1])%p
        zvals=tuple(map(phi,zs)); units=tuple(map(phi,UNITS)); one=1
        times=lambda a,b:a*b%p
    else:
        zvals=zs;units=UNITS;one=(1,0)
        times=lambda a,b:mul(a,b,p)
    w=(one,)*len(zvals); patterns=[];intern={}
    for _ in range(D):
        representatives=[]; pat=[]
        for v in w:
            hit=next(((j,k) for j,a in enumerate(representatives) for k,e in enumerate(units) if times(a,e)==v),None)
            if hit is None: hit=(len(representatives),0); representatives.append(v)
            pat.append(hit)
        pat=tuple(pat);patterns.append(intern.setdefault(pat,pat))
        w=tuple(times(a,b) for a,b in zip(w,zvals))
    if w!=(one,)*len(zvals): raise ArithmeticError("phase period failed")
    return tuple(patterns)

def cancellation_mask(terms,p):
    roots=tuple(z for c,z in terms)
    if any(norm(z)%p==0 for z in roots): return ()
    coefficients=tuple(w for c,z in terms for w in (c,conj(c)))
    cache={};out=[]
    for pattern in phase_patterns(roots,p):
        if pattern not in cache:
            sums=[(0,0)]*(max(g for g,k in pattern)+1)
            for c,(g,k) in zip(coefficients,pattern):
                a,b=sums[g];x,y=mul(c,UNITS[k]);sums[g]=(a+x,b+y)
            cache[pattern]=all(s==(0,0) for s in sums)
        out.append(cache[pattern])
    return tuple(out)

@lru_cache(maxsize=8)
def orbit(roots,M,start,L):
    w=tuple(powg(z,start,M) for z in roots);initial=w;rows=[]
    for _ in range(L):
        rows.append(w);w=tuple(mul(a,z,M) for a,z in zip(w,roots))
    return tuple(rows) if w==initial else None

@dataclass(frozen=True)
class Certificate:
    modulus:int
    start:int
    period:int
    primes:tuple[int,...]
    sequence_sha256:str

def limits(prime_limit,budget,start):
    if any(type(x) is not int for x in (prime_limit,budget,start)) or not 3<=prime_limit<=128 or not 1<=start<=256 or not start<=budget<=1_000_000:
        raise ValueError("limits: 3<=prime_limit<=128, 1<=start<=256, start<=budget<=1000000")

def prefix(terms,start):
    roots=tuple(z for c,z in terms);w=((1,0),)*len(roots)
    for n in range(start):
        if n+2*sum(c[0]*v[0]-c[1]*v[1] for (c,z),v in zip(terms,w))==0:return n
        w=tuple(mul(a,z) for a,z in zip(w,roots))
    return None

def result(status,**kwargs): return {"engine":VERSION,"status":status,**kwargs}

def verify(terms,cert,budget=100_000):
    terms=normalize(terms)
    if not isinstance(cert,Certificate): raise ValueError("invalid certificate")
    M,s,L,ps=cert.modulus,cert.start,cert.period,cert.primes
    limits(3,budget,s)
    if cert.sequence_sha256!=fingerprint(terms) or type(M) is not int or not 2<=M<=budget or type(L) is not int or not 1<=L<=budget-s or L%M:
        return result("UNKNOWN",reason="invalid certificate binding or period")
    if not isinstance(ps,tuple) or len(ps)>4 or len(set(ps))!=len(ps) or any(type(p) is not int or not 3<=p<128 or not prime(p) or L%phase_period(p) or any(norm(z)%p==0 for c,z in terms) for p in ps):
        return result("UNKNOWN",reason="invalid anchor prime")
    hit=prefix(terms,s)
    if hit is not None:return result("ZERO",index=hit)
    roots=tuple(z for c,z in terms)
    # Check actual full modular-state recurrence, not a heuristic period bound.
    w=tuple(powg(z,s,M) for z in roots);initial=w
    if tuple(powg(z,s+L,M) for z in roots)!=initial:return result("UNKNOWN",reason="full state does not repeat")
    masks=tuple(cancellation_mask(terms,p) for p in ps)
    covered=0
    for n in range(s,s+L):
        if (n+2*sum(c[0]*v[0]-c[1]*v[1] for (c,z),v in zip(terms,w)))%M==0:
            if not any(mask[n%len(mask)] for mask in masks):return result("UNKNOWN",reason="uncovered zero residue",index=n)
            covered+=1
        w=tuple(mul(a,z,M) for a,z in zip(w,roots))
    if w!=initial:return result("UNKNOWN",reason="period mismatch")
    return result("CERTIFIED_BY_CRITERION",certificate=asdict(cert),covered_tail_residues=covered,generalized_lean="UNVERIFIED")

def discover(terms,prime_limit=44,budget=100_000,start=64,gate_limit=20_000):
    """Budget counts modular tail rows scanned; not a wall-clock limit."""
    terms=normalize(terms);limits(prime_limit,budget,start)
    if type(gate_limit) is not int or not 2<=gate_limit<=1_000_000: raise ValueError("invalid gate_limit")
    hit=prefix(terms,start)
    if hit is not None:return result("ZERO",index=hit,work_units=start)
    roots=tuple(z for c,z in terms);used=start;seen=set()
    for ps in [()]+[(p,) for p in range(3,prime_limit,2) if prime(p) and all(norm(z)%p for z in roots)]:
        if ps:
            p=ps[0];D=phase_period(p);mask=cancellation_mask(terms,p)
            if not any(mask):continue
            gates=(closure(D,gate_limit),D,p+1,2*(p+1))
        else:D=1;mask=();gates=(2,3,4,5,7,8,11,13,16,24,48)
        for M in dict.fromkeys(gates):
            if M>gate_limit or (M,ps) in seen:continue
            seen.add((M,ps))
            L=lcm(period_bound(M),D)
            if L>gate_limit or used+L>budget:continue
            rows=orbit(roots,M,start,L)
            if rows is None:continue
            used+=L
            if any((n+2*sum(c[0]*v[0]-c[1]*v[1] for (c,z),v in zip(terms,w)))%M==0 and (not mask or not mask[n%D]) for n,w in enumerate(rows,start)):
                continue
            cert=Certificate(M,start,L,ps,fingerprint(terms))
            verified=verify(terms,cert,budget)
            if verified["status"]!="UNKNOWN":return dict(verified,work_units=used)
    return result("UNKNOWN",reason="bounded search exhausted",work_units=used)

def check_at(terms,n,p):
    """Exact per-index valuation residue; not by itself a universal proof."""
    terms=normalize(terms)
    if type(n) is not int or n<=0 or type(p) is not int or p>127 or p<3 or not prime(p):raise ValueError("invalid n or p")
    k=0;m=n
    while m%p==0:k+=1;m//=p
    M=p**(k+1)
    return {"index":n,"p":p,"valuation":k,"modulus":M,"residue":value(terms,n,M)}


def discover_many(sequences,prime_limit=44,budget=100_000,start=64,gate_limit=20_000):
    """Group identical root tuples and share modular trajectories across inputs.
    Each positive result is rechecked by the standalone verifier.
    """
    limits(prime_limit,budget,start)
    if type(gate_limit) is not int or not 2<=gate_limit<=1_000_000:raise ValueError("invalid gate_limit")
    seqs=[normalize(t) for t in sequences];out=[None]*len(seqs);groups={}
    for j,t in enumerate(seqs):
        groups.setdefault(tuple(z for c,z in t),[]).append(j)
    for roots,ids in groups.items():
        pending=set(ids);used={j:start for j in ids}
        for j in ids:
            hit=prefix(seqs[j],start)
            if hit is not None:
                out[j]=result("ZERO",index=hit,work_units=start);pending.remove(j)
        for ps in [()]+[(p,) for p in range(3,prime_limit,2) if prime(p) and all(norm(z)%p for z in roots)]:
            if not pending:break
            if ps:
                p=ps[0];D=phase_period(p)
                masks={j:cancellation_mask(seqs[j],p) for j in pending}
                masks={j:a for j,a in masks.items() if any(a)}
                gates=(closure(D,gate_limit),D,p+1,2*(p+1))
            else:D=1;masks={j:() for j in pending};gates=(2,3,4,5,7,8,11,13,16,24,48)
            for M in dict.fromkeys(gates):
                if M>gate_limit:continue
                L=lcm(period_bound(M),D)
                if L>gate_limit:continue
                active=[j for j in masks if j in pending and used[j]+L<=budget]
                if not active:continue
                rows=orbit(roots,M,start,L)
                if rows is None:continue
                for j in active:
                    t=seqs[j];mask=masks[j];used[j]+=L
                    if any((n+2*sum(c[0]*v[0]-c[1]*v[1] for (c,z),v in zip(t,w)))%M==0 and (not mask or not mask[n%D]) for n,w in enumerate(rows,start)):continue
                    cert=Certificate(M,start,L,ps,fingerprint(t))
                    v=verify(t,cert,budget)
                    if v["status"]!="UNKNOWN":
                        out[j]=dict(v,work_units=used[j]);pending.remove(j)
        for j in pending:out[j]=result("UNKNOWN",reason="bounded search exhausted",work_units=used[j])
        orbit.cache_clear()
        phase_patterns.cache_clear()
    return out
