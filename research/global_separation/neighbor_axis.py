"""Neighbor and twin diagnostics for the centered joint-axis residue.
The lower digits obey a recurrence; the changing modulus has new high digits.
All identities are checked with exact integers and fractions.
"""
import json,sys,time,math
from pathlib import Path
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from critical_axis import axis_root
from doam import mul,powg,value,HARD

def center(x,M):
    x%=M
    return x if 2*x<=M else x-M

def make_rows(N):
    P,I=axis_root((2,-1),N);Q,J=axis_root((3,2),N)
    H=I+P*((J-I)*pow(P,-1,Q)%Q)
    M=P*Q
    assert (H*H+1)%M==0 and (H+8)%65==0
    a,b=(1,0);rows=[]
    for k in range(1,N//2+1):
        a,b=mul((a,b),(-33,56)) # (4+7i)^(2k)
        m=65**(2*k);h=H%m
        # The single embedding annihilates (8+i)^(2k).
        E=((4-h)*(a+h*b))%m
        r=center(-h*(k+E),m)
        if k<=16 or k%24==2:
            p,q=5**(2*k),13**(2*k)
            i,j=h%p,h%q
            assert (i*i+1)%p==0 and i%5==2
            assert (j*j+1)%q==0 and j%13==5
            assert E%q==0
            assert (r+i*(k+(4-i)*pow(4+7*i,2*k,p)))%p==0
            assert (r+j*k)%q==0
        rows.append((k,m,h,r))
    return rows

def maxima(rows):
    top=None;topc=None;topraw=None;up=down=0
    for (k,m,h,r),(l,M,H,s) in zip(rows,rows[1:]):
        x=Fraction(r,m);y=Fraction(s,M)
        delta=y-x;ad=abs(delta);circ=min(ad,1-ad)
        if top is None or ad>top[0]:top=(ad,2*k,2*l)
        if topc is None or circ>topc[0]:topc=(circ,2*k,2*l)
        # Compare growth after removing R=65^k from both.
        radial=abs(Fraction(s,65**l)-Fraction(r,65**k))
        if topraw is None or radial>topraw[0]:topraw=(radial,2*k,2*l)
        up+=abs(y)>abs(x);down+=abs(y)<abs(x)
    def packed(x):return {"from_n":x[1],"to_n":x[2],"approx":float(x[0])}
    return {"pairs":len(rows)-1,"max_linear_circle_jump":packed(top),
            "max_shortest_circle_jump":packed(topc),
            "max_radius_normalized_jump":{"from_n":topraw[1],"to_n":topraw[2],"numerator_digits":len(str(topraw[0].numerator)),"denominator_digits":len(str(topraw[0].denominator))},
            "abs_circle_coordinate_increases":up,"abs_circle_coordinate_decreases":down}

def main():
    if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
    t0=time.perf_counter();rows=make_rows(10000);rec=0;twins=0;signs=Counter()
    for window in zip(rows,rows[1:],rows[2:],rows[3:],rows[4:]):
        k,m,h,r=window[0];rr=[x[3] for x in window]
        assert all(x[2]%m==h for x in window)
        assert (rr[4]+64*rr[3]+4094*rr[2]-8384*rr[1]+4225*rr[0])%m==0
        assert (rr[1]+h*(k+1)-(-33+56*h)*(r+h*k))%m==0
        rec+=1
    # coefficient twins a=32,33,34,35,36 share r; their values need not
    # have a fixed order, since Re((8+i)^n) changes sign.
    for k,m,h,r in rows[:500]:
        n=2*k;A=powg((8,1),n);C=powg((4,7),n);B=mul((4,-1),C)
        assert (A[0]+h*A[1])%m==0
        for c in (32,33,34,35,36):
            W=(c*A[0]+B[0],c*A[1]+B[1])
            assert center(-h*(k+W[0]+h*W[1]),m)==r
            twins+=1
        assert A[0]!=0
        signs["increasing" if A[0]>0 else "decreasing"]+=1
        assert value(HARD,n)==2*k+2*(34*A[0]+B[0])
    report={"scope":"exact lower-digit recurrence and bounded jump scan, not global separation",
        "all_even_n_2_to_10000":maxima(rows),
        "gate_n_4_mod48":maxima([x for x in rows if x[0]%24==2]),
        "fourth_order_recurrence_checks":rec,"twin_checks":twins,
        "twin_value_order_at_500_indices":dict(signs),"seconds":time.perf_counter()-t0}
    p=Path("research/global_separation/neighbor_axis_results.json")
    with p.open("x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
from collections import Counter
if __name__=="__main__":main()
