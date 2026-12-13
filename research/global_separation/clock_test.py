"""Exact modular clock and approximate joint phase returns.
Results are candidate classes, not zero-free certificates.
Run: python clock_test.py (from this directory).
"""
import sys, math, json, time, collections
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import EQ13,HARD,powg,value,prime
from benchmark import dataset,PAIRS
from crt_bound import factor_smooth

def schedule(roots,P):
    ps=[q for q in range(2,P+1) if prime(q)]
    M=math.lcm(*ps,*(q-1 if q%4==1 else q*q-1 for q in ps if q>2))
    fs=factor_smooth(M,ps)
    T=2*max(fs.values())+4
    L=1;steps=[]
    for q,e in sorted(fs.items()):
        for j in range(1,e+1):
            m=q**j;mod=m//2 if q==2 else m
            if not all(powg(z,T+L,mod)==powg(z,T,mod) for z in roots):
                raise ArithmeticError(("state return failed",roots,q,j))
            prev=q**(j-1)
            assert L%prev==0 and math.gcd(L//prev,q)==1
            steps.append((q,m,prev,L,pow(L//prev,-1,q)))
            L*=q
    assert L==M
    return T,M,steps

def clock(terms,sch):
    T,M,steps=sch;r=0
    for q,m,prev,L,inv in steps:
        n0=r+max(0,(T-r+L-1)//L)*L
        v=value(terms,n0,m)
        assert v%prev==0
        digit=(-(v//prev)*inv)%q
        r=(n0+digit*L)%(L*q)
        n1=r+max(0,(T-r+L*q-1)//(L*q))*(L*q)
        assert value(terms,n1,m)==0
    first=r+max(0,(T-r+M-1)//M)*M
    assert value(terms,first,M)==0
    zeros=[n for n in range(T) if value(terms,n)==0]
    return {"terms":terms,"threshold":T,"modulus":str(M),"residue":str(r),
            "first_tail_candidate":str(first),"prefix_zeros":zeros,"steps":len(steps)}

def brute_check(terms,sch,res):
    T,M,_=sch
    # Independent exhaustive residue scan of a full period.
    roots=tuple(z for c,z in terms)
    assert all(powg(z,T+M,M)==powg(z,T,M) for z in roots) or all(powg(z,T+M,M//2)==powg(z,T,M//2) for z in roots)
    actual=[n%M for n in range(T,T+M) if value(terms,n,M)==0]
    assert actual==[int(res["residue"])],(terms,actual,res)

def quasi(roots,step=48,K=100000):
    a,b=[2*math.atan2(z[1],z[0])*step/math.tau for z in roots]
    def err(k):
        return max(abs(math.remainder(k*a,1)),abs(math.remainder(k*b,1)))
    k=min(range(1,K+1),key=err)
    return {"roots":roots,"step":step,"tested":K,"best_shift":k*step,
            "max_phase_error_deg":360*err(k),"error_at_576_deg":360*err(12)}

def main():
    t0=time.perf_counter();seqs=dataset();small={};large={};out=[]
    for terms in seqs:
        roots=tuple(z for c,z in terms)
        if roots not in small:small[roots]=schedule(roots,3);large[roots]=schedule(roots,43)
        a=clock(terms,small[roots]);brute_check(terms,small[roots],a)
        out.append(clock(terms,large[roots]))
    examples=[]
    for name,terms in [("eq13",EQ13),("hard",HARD)]+[(str(i+1),t) for i,t in enumerate(seqs[::441])]:
        r=clock(terms,schedule(tuple(z for c,z in terms),997))
        examples.append({"name":name,**r,"candidate_digits":len(r["first_tail_candidate"])})
    zero_prefix=sum(bool(r["prefix_zeros"]) for r in out)
    digits=collections.Counter(len(r["first_tail_candidate"]) for r in out)
    report={"scope":"4851 structured Gaussian recurrence inputs; not arbitrary LRS",
            "small_clock_exhaustive_pass":len(out),"large_clock_P43_pass":len(out),
            "P43_modulus":out[0]["modulus"],"prefix_zero_sequences":zero_prefix,
            "candidate_digits_histogram":dict(sorted(digits.items())),
            "P997_examples":examples,"phase_returns":[quasi(((2,-1),(3,2)))]+[quasi(t) for t in PAIRS],
            "seconds":time.perf_counter()-t0,"records":out}
    with open("clock_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k not in ("records","P997_examples","phase_returns")},indent=2))
    print("P997",[(r["name"],r["candidate_digits"],r["prefix_zeros"]) for r in examples])
    print("Hard quasi",report["phase_returns"][0])
if __name__=="__main__":main()
