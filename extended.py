"""Bounded multi-anchor / multiple modular gates search.
Uses the original independently recomputing verifier; no new proof criterion.
"""
from itertools import combinations
from math import lcm
from doam import *

def extend(terms,prime_limit=44,budget=100000,start=64,gate_limit=20000,previous=None,max_pairs=32):
    terms=normalize(terms);limits(prime_limit,budget,start)
    if type(gate_limit) is not int or not 2<=gate_limit<=1000000 or type(max_pairs) is not int or not 0<=max_pairs<=256:
        raise ValueError("invalid search limits")
    base=discover(terms,prime_limit,budget,start,gate_limit) if previous is None else previous
    if base["status"]!="UNKNOWN":return base
    used=base.get("work_units",start); roots=tuple(z for c,z in terms)
    masks={p:cancellation_mask(terms,p) for p in range(3,prime_limit,2) if prime(p) and all(norm(z)%p for z in roots)}
    masks={p:a for p,a in masks.items() if any(a)}
    pairs=sorted(combinations(masks,2),key=lambda ps:(lcm(*(len(masks[p]) for p in ps)),ps))[:max_pairs]
    for ps in pairs:
        D=lcm(*(len(masks[p]) for p in ps))
        if D>gate_limit:continue
        for M in dict.fromkeys((D,closure(D,gate_limit),lcm(*(p+1 for p in ps)),lcm(24,*(p+1 for p in ps)))):
            if M>gate_limit:continue
            L=lcm(period_bound(M),D)
            if L>gate_limit or used+L>budget:continue
            rows=orbit(roots,M,start,L)
            if rows is None:continue
            used+=L
            if any((n+2*sum(c[0]*v[0]-c[1]*v[1] for (c,z),v in zip(terms,w)))%M==0 and not any(masks[p][n%len(masks[p])] for p in ps) for n,w in enumerate(rows,start)):continue
            cert=Certificate(M,start,L,ps,fingerprint(terms));r=verify(terms,cert,budget)
            if r["status"]!="UNKNOWN":return dict(r,work_units=used,search="multi_anchor")
    return result("UNKNOWN",reason="bounded single and multi-anchor search exhausted",work_units=used)

def extend_many(sequences,prime_limit=44,budget=100000,start=64,gate_limit=20000,max_pairs=32):
    seqs=[normalize(t) for t in sequences]
    base=discover_many(seqs,prime_limit,budget,start,gate_limit)
    out=[]
    for t,r in zip(seqs,base):
        out.append(extend(t,prime_limit,budget,start,gate_limit,r,max_pairs) if r["status"]=="UNKNOWN" else r)
    return out
