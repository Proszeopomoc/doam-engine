"""Exact rational LLL certificates for simultaneous homogeneous phase returns.
Not a certificate for distance to a moving Mobius target.
"""
from fractions import Fraction as F
import json,time,math
from pathlib import Path

def atan_interval(a,b,S):
    lo=hi=0;an=a;bn=b;k=0
    while True:
        t=S*an//(bn*(2*k+1))
        if not t:return F(lo-1,S),F(hi+1,S)
        if k%2:lo-=t+1;hi-=t
        else:lo+=t;hi+=t+1
        an*=a*a;bn*=b*b;k+=1

def phases(L,Q):
    S=10**(len(str(L))+len(str(Q))+32)
    al,ah=atan_interval(1,2,S);bl,bh=atan_interval(2,3,S)
    pl,ph=atan_interval(1,5,S);ql,qh=atan_interval(1,239,S)
    pi_lo=16*pl-4*qh;pi_hi=16*ph-4*ql
    out=[]
    for lo,hi in ((-L*ah/pi_lo,-L*al/pi_hi),(L*bl/pi_hi,L*bh/pi_lo)):
        a=math.floor(Q*lo+F(1,2));b=math.floor(Q*hi+F(1,2))
        assert a==b
        out.append(a%Q)
    return out

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gs(B):
    U=[];mu=[];norm=[]
    for row in B:
        u=list(map(F,row));m=[]
        for v,n in zip(U,norm):
            x=dot(row,v)/n;m.append(x);u=[a-x*b for a,b in zip(u,v)]
        U.append(u);mu.append(m);norm.append(dot(u,u))
    return mu,norm

def lll(B):
    B=[list(row) for row in B];k=1
    while k<len(B):
        for j in range(k-1,-1,-1):
            mu,_=gs(B);q=math.floor(mu[k][j]+F(1,2))
            B[k]=[x-q*y for x,y in zip(B[k],B[j])]
        mu,N=gs(B)
        if N[k]>=(F(3,4)-mu[k][k-1]**2)*N[k-1]:k+=1
        else:B[k],B[k-1]=B[k-1],B[k];k=max(k-1,1)
    return B

def det(B):
    a,b,c=B
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def main():
    data=json.loads(Path("hybrid_results.json").read_text())
    L=int(data["new_modulus"]);Q=10**96
    A,B=phases(L,Q)
    out=[]
    for d in (6,12,24,48):
        K=10**d
        # Try several integer weights; certify using exact Gram-Schmidt lower bound.
        found=None
        for extra in range(1,7):
            S=10**(96-3*d//2-extra)
            R=lll([[S,A,B],[0,Q,0],[0,0,Q]])
            assert abs(det(R))==S*Q*Q
            for x,y,z in R:
                assert x%S==0 and (y-(x//S)*A)%Q==0 and (z-(x//S)*B)%Q==0
            mu,N=gs(R)
            assert all(abs(x)<=F(1,2) for row in mu for x in row)
            assert all(N[i]>=(F(3,4)-mu[i][i-1]**2)*N[i-1] for i in (1,2))
            lower=min(N)
            # Every nonzero lattice vector has squared norm >= min GS norm^2.
            # If a true return has error <= eps in turns, rounding adds <= K/(2Q).
            for e in range(d//2+1,d//2+12):
                eps=F(1,10**e)
                if (S*K)**2+2*(Q*eps+F(K,2))**2<lower:
                    found={"K":str(K),"excluded_max_error_turns":str(eps),"weight":str(S),"basis":[list(map(str,v)) for v in R],"min_gs_norm_squared":str(lower)}
                    break
            if found:break
        assert found, d
        out.append(found)
    report={"scope":"homogeneous simultaneous returns on CRT progression; not a moving-target bound","phase_scale":str(Q),"rounded_phase_numerators":[str(A),str(B)],"results":out}
    with open("lll_returns.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps([{k:v for k,v in x.items() if k not in ("basis","min_gs_norm_squared")} for x in out],indent=2))

if __name__=="__main__":main()
