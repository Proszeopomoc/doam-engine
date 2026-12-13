"""Continued-fraction obstruction for the hard sequence (exact arithmetic).
Legendre's theorem makes convergent membership necessary for a zero n>=14.
"""
from fractions import Fraction
from pathlib import Path
import math,json,time,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import powg,mul,norm,HARD,value

def convergents(a,b):
    # b positive; Fraction normalizes signs before this call.
    p0,p1=0,1;q0,q1=1,0
    while b:
        d,r=divmod(a,b)
        p0,p1=p1,d*p1+p0;q0,q1=q1,d*q1+q0
        yield d,p1,q1
        a,b=b,r

def check(n):
    assert n>=14 and n%2==0
    a=powg((2,-1),n);b=powg((3,2),n)
    D=(38*a[0]-a[1],30*a[1]-a[0])
    x,y=D;u,v=b
    assert math.gcd(u,v)==1
    assert 0<norm(D)<=1521*5**n
    assert 3042*n*n*5**n<13**n
    if abs(u)>=abs(v):
        target=Fraction(v,u);p,q=x,y
        assert n*n*y*y<u*u
    else:
        target=Fraction(u,v);p,q=y,x
        assert n*n*x*x<v*v
    z=n+2*mul(D,b)[0]
    assert z==value(HARD,n)
    if q==0:
        assert z!=0
        return {"index":n,"status":"EXCLUDED_ZERO_DENOMINATOR"}
    slope=Fraction(p,q);found=False;after=None;max_a=0
    for d,pp,qq in convergents(target.numerator,target.denominator):
        if found:
            after=d;break
        max_a=max(max_a,abs(d))
        if (pp,qq)==(slope.numerator,slope.denominator):found=True
        if qq>slope.denominator:break
    if not found:assert z!=0
    if z==0:
        assert found and after is not None
        # Exact weak partial quotient lower bound: (a_next+2)*n*q >= 2*g*|target denominator|.
        g=math.gcd(p,q)
        assert (after+2)*n*slope.denominator>=2*g*target.denominator
    return {"index":n,"status":"CONVERGENT" if found else "EXCLUDED_NOT_CONVERGENT",
        "next_partial_quotient":after,"max_partial_quotient_before_target_denominator":max_a,
        "true_zero":z==0}

def main():
    t=time.perf_counter();ns=list(range(52,4805,48))
    out=[check(n) for n in ns]
    assert all(r["status"]!="CONVERGENT" for r in out)
    # Check threshold and monotonic induction constants exactly.
    assert 3042*14**2*5**14<13**14
    assert all((n+1)**2<=2*n*n for n in range(3,1000))
    report={"scope":"finite test of necessary CF condition; no global bound on partial quotients",
            "tested":len(out),"first":ns[0],"last":ns[-1],
            "matched_convergents":sum(x["status"]=="CONVERGENT" for x in out),
            "seconds":time.perf_counter()-t,"records":out}
    with open("cf_obstruction_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="records"},indent=2))
if __name__=="__main__":main()
