#!/usr/bin/env python3
"""Exact coefficient budgets for the unconditional two-orbit strip theorem."""
import json
from pathlib import Path
from math import gcd
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def norm(a):return a[0]*a[0]+a[1]*a[1]
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
def bezprod(a,c,b,h,j):
    r,s=h;t,u=j
    return mul(r,t),add(add(mul(mul(r,a),u),mul(s,mul(t,c))),mul(mul(s,u),b))
def bezpow(a,b,h,n):
    r=((1,0),(0,0)); ap=(1,0)
    for _ in range(n):
        r=bezprod(ap,a,b,r,h);ap=mul(ap,a)
    assert add(mul(r[0],ap),mul(r[1],b))==(1,0)
    return r
def verify(a,b,h):assert add(mul(h[0],a),mul(h[1],b))==(1,0)
def both(a,b,h,n):
    r,s=bezpow(a,b,h,n)
    t,u=bezpow(b,pw(a,n),(s,r),n)
    return u,t
seeds=[((2,-1),(2,1),((1,1),(-1,0))),((8,2),(2,1),((-1,0),(4,-1))),
       ((3,2),(3,-2),((-5,2),(4,4))),((8,-2),(3,-2),((-5,0),(11,4)))]
for a,b,h in seeds:verify(a,b,h)
for n in (1,2,4,19,32,64):
    for (a,b,h),(c,_,j) in ((seeds[0],seeds[1]),(seeds[2],seeds[3])):
        B=pw(b,n); A=pw(a,n)
        h1=both(a,b,h,n)
        p,q=bezpow(b,c,(j[1],j[0]),n)
        h2=(q,p)
        w=bezprod(c,A,B,h2,h1)
        verify(mul(c,A),B,w)
def cap(n):return min(5**n-1,(13**n-1)//(138*5**n))
rows=[]
for n in (18,19,32,64,128,256,1024,2048):
    B=cap(n)
    assert B<5**n and 138*B*5**n<13**n
    assert (B+1>=5**n or 138*(B+1)*5**n>=13**n)
    rows.append({'n':n,'max_norm':str(B),'floor_log2_norm':B.bit_length()-1,'admits_2_to_n':2**n<=B})
assert 138*10**18>=13**18 and 138*10**19<13**19
assert 138*10**32<13**32
# For x-degree >=2 the crude norm estimate cannot beat 13^n.
assert 25>13
report={'rows':rows,'first_n_with_budget_2_to_n':19,'uniform_formal_base_n':32,
        'bezout_replays':12,'scope':'Exact coefficient budgets for x-degree <=1, arbitrary y-degree; no zero hypothesis. No Vojta constant or cut computed.'}
Path('toric_strip_escape_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({**report,'rows':[{k:v for k,v in row.items() if k!='max_norm'} for row in rows]},sort_keys=True))
