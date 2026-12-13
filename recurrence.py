"""Exact import of a restricted Gaussian LRS family; generic modular fallback."""
from fractions import Fraction
from itertools import product
from math import gcd
import hashlib,json
from doam import normalize,mul,powg,value,discover,result

def validate(coefficients,initial):
    if not isinstance(coefficients,(list,tuple)) or not isinstance(initial,(list,tuple)) or not 1<=len(coefficients)<=32 or len(initial)!=len(coefficients):
        raise ValueError("order must be 1..32 and initial length must match")
    if any(type(x) is not int or x.bit_length()>256 for x in (*coefficients,*initial)):
        raise ValueError("integer coordinates up to 256 bits")
    return tuple(coefficients),tuple(initial)

def divide(poly,divisor):
    """Ascending coefficients, monic divisor. Return quotient, remainder."""
    a=list(poly);d=len(divisor)-1
    if len(a)<=d:return (),tuple(a)
    q=[0]*(len(a)-d)
    for i in range(len(q)-1,-1,-1):
        q[i]=a[i+d]
        for j,c in enumerate(divisor):a[i+j]-=q[i]*c
    return tuple(q),tuple(a[:d])

def solve_linear(A,b):
    n=len(A); rows=[[Fraction(x) for x in row]+[Fraction(y)] for row,y in zip(A,b)]
    for j in range(n):
        k=next((k for k in range(j,n) if rows[k][j]),None)
        if k is None:return None
        rows[j],rows[k]=rows[k],rows[j];v=rows[j][j];rows[j]=[x/v for x in rows[j]]
        for k in range(n):
            if k!=j and rows[k][j]:
                v=rows[k][j];rows[k]=[x-v*y for x,y in zip(rows[k],rows[j])]
    return [r[-1] for r in rows]

def decompose(coefficients,initial,root_bound=32):
    c,u=validate(coefficients,initial);d=len(c)
    if type(root_bound) is not int or not 1<=root_bound<=128:raise ValueError("root bound 1..128")
    if d<4 or d%2:return None
    poly=tuple(-x for x in c)+(1,)
    q,r=divide(poly,(1,-2,1))
    if any(r):return None
    roots=[]
    for x in range(-root_bound,root_bound+1):
        for y in range(1,root_bound+1):
            if len(q)==1:break
            f=(x*x+y*y,-2*x,1)
            if not f[0] or q[0]%f[0]:continue
            t,r=divide(q,f)
            if t and not any(r):
                roots.append((x,y));q=t
        if len(q)==1:break
    if q!=(1,) or 2+2*len(roots)!=d:return None
    # Basis includes n, 1, and 2 Re(c z^n). Engine requires slope 1, constant 0.
    A=[]
    for n in range(d):
        row=[n,1]
        for z in roots:
            a,b=powg(z,n);row.extend([2*a,-2*b])
        A.append(row)
    v=solve_linear(A,u)
    if v is None or v[:2]!=[1,0] or any(x.denominator!=1 for x in v):return None
    terms=normalize([((int(v[2+2*i]),int(v[3+2*i])),z) for i,z in enumerate(roots)])
    if any(value(terms,n)!=u[n] for n in range(d)):raise ArithmeticError("initial mismatch")
    return terms

def recurrence_hash(c,u):
    return hashlib.sha256(json.dumps([c,u],separators=(",",":")).encode()).hexdigest()

def step(c,state,M=None):
    v=sum(a*b for a,b in zip(c,state));return state[1:]+((v if M is None else v%M),)

def exact_prefix(c,u,start):
    state=u
    for n in range(start):
        if state[0]==0:return n
        state=step(c,state)
    return None

def verify_modular(coefficients,initial,cert,budget=100000):
    c,u=validate(coefficients,initial)
    if not isinstance(cert,dict):raise ValueError("expected certificate object")
    M,s,L=(cert.get(k) for k in ("modulus","start","period"))
    if cert.get("recurrence_sha256")!=recurrence_hash(c,u) or any(type(x) is not int for x in (M,s,L)) or not 2<=M<=100000 or not 0<=s<=256 or not 1<=L<=budget-s:
        return result("UNKNOWN",reason="invalid recurrence certificate")
    hit=exact_prefix(c,u,s)
    if hit is not None:return result("ZERO",index=hit)
    state=tuple(x%M for x in u)
    for _ in range(s):state=step(c,state,M)
    first=state
    for _ in range(L):
        if state[0]==0:return result("UNKNOWN",reason="modular gate contains zero")
        state=step(c,state,M)
    if state!=first:return result("UNKNOWN",reason="state not periodic")
    return result("CERTIFIED_BY_MODULAR_CYCLE",certificate=cert)

def solve_recurrence(coefficients,initial,root_bound=32,budget=100000):
    c,u=validate(coefficients,initial)
    if type(budget) is not int or not 64<=budget<=1000000:raise ValueError("budget 64..1000000")
    hit=exact_prefix(c,u,64)
    if hit is not None:return result("ZERO",index=hit,mode="recurrence")
    t=decompose(c,u,root_bound)
    if t is not None:
        r=discover(t,budget=budget)
        if r["status"]!="UNKNOWN":return dict(r,mode="gaussian_decomposition",terms=t)
    used=64
    for M in (2,3,4,5,7,8,9,11,13,16,24,32,48):
        state=tuple(x%M for x in u);seen={};n=0
        while used<budget and state not in seen and state[0]!=0:
            seen[state]=n;state=step(c,state,M);n+=1;used+=1
        if state in seen:
            s=seen[state];L=n-s
            if s<=256:
                cert={"modulus":M,"start":s,"period":L,"recurrence_sha256":recurrence_hash(c,u)}
                r=verify_modular(c,u,cert,budget)
                if r["status"]!="UNKNOWN":return dict(r,mode="modular_cycle",work_units=used)
    return result("UNKNOWN",reason="no supported decomposition or modular exclusion found",work_units=used)
