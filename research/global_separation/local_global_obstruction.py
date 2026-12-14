"""Exact finite diagnostics for the triangular modular-permutation argument.

The proof of the all-moduli claim is symbolic (see LOCAL_GLOBAL_OBSTRUCTION.md).
These tests neither assert zero-freeness nor prove an infinite statement.
Only integer arithmetic, no floating-point approximations.
"""
import math
import json


def mul(a,b,m):
    x,y=a
    u,v=b
    return ((x*u-y*v)%m,(x*v+y*u)%m)


def power(a,n,m):
    z=(1%m,0)
    a=(a[0]%m,a[1]%m)
    while n:
        if n&1:
            z=mul(z,a,m)
        a=mul(a,a,m)
        n//=2
    return z


def hard_mod(n,m):
    a=power((8,1),n,m)
    b=power((-4,7),n,m)
    return (n+68*a[0]+8*b[0]-2*b[1])%m


def primes(P):
    return [p for p in range(2,P+1)
            if all(p%d for d in range(2,math.isqrt(p)+1))]


def permutation_test(P):
    M=math.factorial(P)**3
    T=M
    a=power((8,1),T,M)
    b=power((-4,7),T,M)
    seen=bytearray(M)
    zero=None
    for r in range(M):
        v=(T+r+68*a[0]+8*b[0]-2*b[1])%M
        assert not seen[v], (P,r,v)
        seen[v]=1
        if v==0:
            zero=T+r
        a=mul(a,(8,1),M)
        b=mul(b,(-4,7),M)
    assert zero is not None and hard_mod(zero,M)==0
    return {"P":P,"M":M,"permutation":True,"modular_zero":zero}


def construct(P,N):
    """Solve modulo (P!)^3 by the exact triangular digit rule."""
    M=math.factorial(P)**3
    n=N+M
    L=1
    steps=0
    for p in primes(P):
        e=0
        while M%p**(e+1)==0:
            e+=1
        for j in range(1,e+1):
            q=p**j
            prev=p**(j-1)
            assert L%prev==0 and (L//prev)%p!=0
            assert p==2 or L%(p*p-1)==0
            v=hard_mod(n,q)
            assert v%prev==0
            t=(-(v//prev)*pow(L//prev,-1,p))%p
            old=n
            n+=t*L
            assert hard_mod(n,q)==0
            assert (hard_mod(n,q)-hard_mod(old,q)-(n-old))%q==0
            L*=p
            # One independent full residue check per prime (below).
            steps+=1
        assert hard_mod(n,L)==0
    assert L==M and n>=N and hard_mod(n,M)==0
    return {"P":P,"modulus_digits":len(str(M)),"steps":steps,
            "lower_threshold":str(N),"modular_zero":str(n)}


if __name__=="__main__":
    report={"status":"FINITE_DIAGNOSTICS_ONLY",
            "permutations":[permutation_test(P) for P in range(1,6)],
            "constructions":[construct(P,10**40) for P in (7,13,23,50,100)]}
    print(json.dumps(report,indent=2))
