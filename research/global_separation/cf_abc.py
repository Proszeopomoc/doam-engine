"""Exact continued-fraction cutoff diagnostic and conditional abc constants."""
import sys,json,time,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import powg,mul,norm,HARD,value
from cf_obstruction import convergents

def cf_check(n):
    b=powg((3,2),n);s,t=b
    if abs(s)<abs(t):s,t=t,s
    if s<0:s,t=-s,-t
    assert math.gcd(s,t)==1 and 2*s*s>=13**n
    cap=1521*5**n
    prevq=None;max_a=0;count=0
    for a,p,q in convergents(t,s):
        if prevq is not None and prevq*prevq<=cap:
            max_a=max(max_a,a);count+=1
        if q*q>cap:break
        prevq=q
    # Covers every possible reduced denominator in the norm ball for D,
    # regardless of the precise slope of the other orbit.
    excludes=(max_a+2)**2*1521*n*n*5**n<2*13**n
    return {"index":n,"max_next_partial_quotient":max_a,
            "convergents_checked":count,"excluded":excludes}

def main():
    t0=time.perf_counter()
    rows=[cf_check(n) for n in range(52,14405,48)]
    assert len(rows)==300 and all(x["excluded"] for x in rows)
    # abc: if C^10 <= A rad(abc)^11 for coprime a+b=c,
    # a zero n=2k implies (65^9/5^22)^k <= A*771147^11*k^31/841^10.
    assert 65**9>8*5**22
    assert 771147==13*1521*39 and 771147<2**20
    # For k>=1024: 2^220*k^31 <= 2^k, by base and ratio <= 2.
    assert 2**220*1024**31<=2**1024
    assert 1025**31<2*1024**31
    # The ratio ((k+1)/k)^31 is decreasing for positive k.
    # Hence A>2^(2k)=2^n for every zero n>=2048.
    report={"scope":"finite exact CF exclusions and conditional abc bound, not a proof of abc",
            "tested":len(rows),"first":rows[0]["index"],"last":rows[-1]["index"],
            "excluded":sum(x["excluded"] for x in rows),"largest_partial_quotient":max(x["max_next_partial_quotient"] for x in rows),
            "abc":{"epsilon":"1/10","constant_definition":"c^10 <= A * rad(abc)^11",
                   "implication":"zero n>=2048 implies A>2^n",
                   "conditional_upper_bound":"max(2047, ceil(log2(A)))"},
            "seconds":time.perf_counter()-t0,"records":rows}
    with open("cf_abc_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="records"},indent=2))
if __name__=="__main__":main()
