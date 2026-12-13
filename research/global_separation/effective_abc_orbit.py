"""Apply the published EffectiveABC statement to the hard Gaussian orbit.
Exact integer comparisons, no attempt to allocate the explicit tower.
External theorem: MIT verification at commit 0a7d702ba75d (2026-12-12).
"""
import json,sys,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import powg,mul,norm,value,HARD
sys.set_int_max_str_digits(30000)

def orbit(n):
    assert n%2==0 and n>=8
    a=powg((2,-1),n);b=powg((3,2),n)
    D=(38*a[0]-a[1],30*a[1]-a[0])
    x,y=mul(D,b);C=x*x+y*y
    assert 2*x+n==value(HARD,n)
    assert C==norm(D)*13**n and 841*65**n<=C<=1521*65**n
    assert x!=0
    return x,y,C

def main():
    old=json.loads(Path("factor_structure.json").read_text())
    R=int(old["new_residue"])
    # eta = 1/10: wittLength=2^640000; wittLength^50=2^32000000.
    # digitCount=2^(2^32000000); heightThreshold=2^(2^(3*2^32000000)).
    exponent=640000*50
    assert exponent==32000000 and R.bit_length()<2**16
    assert 771147==13*39*1521
    assert 771147**10<2**220
    assert 2*5**20<65**8
    assert 2**220*1024**31<=2**1024 and 1025**31<2*1024**31
    # For all k>=1024: 2^220 k^31 <= 2^k by induction;
    # hence radical_upper^10 < primitive_c_lower^9 at a putative zero.
    checks=[]
    for n in (52,100,1000,2048,4096):
        x,y,C=orbit(n);k=n//2
        # exact symbolic phase identity |Y-T(X)|^2=4*x^2/C.
        # At zero the required squared phase distance would be n^2/C.
        actual_vs_zero_log10=math.log10(2*abs(x))-math.log10(n)
        row={"n":n,"actual_distance_log10":math.log10(2*abs(x))-math.log10(C)/2,
             "zero_distance_log10":math.log10(n)-math.log10(C)/2,
             "ratio_log10":actual_vs_zero_log10}
        if n>=2048:
            assert 771147**10*k**28*(5**20)**k<(65**8)**k
            assert 841*65**n>k*k*4**n
            row["hypothetical_zero_radical_gap"]=True
        checks.append(row)
    report={"scope":"application of externally verified EffectiveABC theorem; local arithmetic only",
            "source":"https://math.mit.edu/~drew/abc/",
            "source_commit":"0a7d702ba75d","eta":"1/10",
            "upper_bound_exclusive_symbolic":"2^(2^(3*2^32000000))",
            "lower_bound_digits":len(str(R)),"lower_bound_bit_length":R.bit_length(),
            "interval_closed":False,"phase_diagnostics":checks}
    with open("effective_abc_orbit_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
