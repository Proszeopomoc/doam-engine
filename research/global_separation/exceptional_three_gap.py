"""Exact local compatibility audit for the existing three cap-2 primes."""
from itertools import product
from math import gcd,lcm
from pathlib import Path
import json

P=(263,3659,5387)
T=(1441,557845,1209157)
GATES=((435,1300),(2,7),(12,17))

def mul(a,b,m):
    return ((a[0]*b[0]-a[1]*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m)

def gp(a,n,m):
    r=(1%m,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m)
        n//=2
    return r

def readout(j,m):
    n=4+48*j
    a,b=gp((8,1),n,m),gp((-4,7),n,m)
    return (n+68*a[0]+2*(4*b[0]-b[1]))%m

def lift(p,t,r):
    x=r
    for e in range(3):
        q=p**e
        assert readout(x,q)==0
        d=-(readout(x,p*q)//q)*pow(48*t,-1,p)%p
        x+=t*q*d
        assert readout(x,p*q)==0
    return x

def crt(a,m,b,n):
    g=gcd(m,n)
    assert (b-a)%g==0
    k=((b-a)//g)*pow(m//g,-1,n//g)%(n//g) if n//g>1 else 0
    return (a+m*k)%lcm(m,n),lcm(m,n)

def main():
    # Recover the two large exceptional phases from the actual ledger.
    here=Path(__file__).parent
    ledger=json.loads((here/'angular_fermat_joint_results.json').read_text(encoding='utf-8'))
    small=json.loads((here/'teich_joint_phase_results.json').read_text(encoding='utf-8'))
    c263=next(x['classes'][0] for x in small['surviving_tables'] if x['p']==263 and x['k']==2)
    assert c263==[71313239,99672529,1031]
    square=[lift(263,1441,c263[0]%1441)]
    for p in P[1:]:
        cls=[c for x in ledger['survivors'] if x['p']==p for c in x['classes'] if c['e']==2]
        assert len(cls)==1
        square.append(cls[0]['class'])
    nonsquare=[lift(p,t,r) for p,t,r in zip(P,T,(1,5,1))]
    mod=[t*p**3 for p,t in zip(P,T)]
    for i,p in enumerate(P):
        assert square[i]%p**2==0 and square[i]%p**3!=0
        assert nonsquare[i]%p!=0
        assert gcd(square[i],T[i])==gcd(nonsquare[i],T[i])==(5 if p==3659 else 1)
        for a in ((8,1),(-4,7)):
            assert gp(a,48*mod[i],p**3)==(1,0)
        assert 48*mod[i]%p**3==0
    rows=[]
    for bits in product((0,1),repeat=3):
        j,M=0,1
        for a,m in GATES+tuple((square[i] if b else nonsquare[i],mod[i]) for i,b in enumerate(bits)):
            j,M=crt(j,M,a,m)
        assert all(j%m==a for a,m in GATES)
        assert all(readout(j,p**3)==0 and (j%p**2==0 and j%p**3!=0 if b else j%p!=0) for p,b in zip(P,bits))
        # M contains precisely one factor 13. At every exponent h>=1,
        # D=(M/13)*13^h is a multiple of M with exact valuation h.
        K=M//13
        assert M==13*K and K%13!=0
        assert all(M%m==0 for m in mod)
        for h in (1,2,52,100):
            D=K*13**h
            assert D%M==0 and D%13**(h+1)!=0
            assert all(readout(j+D,p**3)==0 for p in P)
        rows.append(dict(pattern=''.join(map(str,bits)),j=j,modulus=M))
    report=dict(primes=P,periods=T,square=square,nonsquare=nonsquare,moduli=mod,
                rows=rows,K=K,scope='local residues and symbolic gap only; not actual zeros')
    print(json.dumps(report,indent=2))
    (here/'exceptional_three_gap_results.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')

if __name__=='__main__':main()
