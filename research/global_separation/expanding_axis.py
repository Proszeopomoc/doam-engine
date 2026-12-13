"""Expanding-orbit axis: intersect the U and V modular projections.
Exact finite-index obstruction; no all-index nonvanishing claim.
"""
import json,sys,time,math
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,conj,norm,value,HARD
from benchmark import dataset,PAIRS
from benchmark_abc_structure import decomposition
from critical_axis import axis_root,project,centered

def two_axis(t,n,dec,C):
    A,B,U,V,e,flip=dec;k=n//2
    P,I=axis_root(U,n);Q,J=axis_root(V,n)
    assert math.gcd(P,Q)==1
    d=t[1][0]
    if flip:d=conj(d)
    f=lambda z:(z[0]+I*z[1])%P
    E=f(conj(d))*pow(f(mul(conj(e),mul(conj(U),V))),n,P)%P
    r=(-I*(k+E))%P
    s=(-k*J)%Q
    M=P*Q
    w=(r+P*((s-r)*pow(P,-1,Q)%Q))%M
    if 2*w>M:w-=M
    bound=C*(A*B)**k
    old=abs(centered(k,Q,J))>bound
    excluded=abs(w)>bound
    assert not old or excluded
    D,W,b=project(t,n,U,V,e,flip)
    assert (W[0]+I*W[1]-E)%P==0
    assert (W[0]+J*W[1])%Q==0
    actual=value(t,n)
    assert actual==n+2*W[0]
    if actual==0:
        assert not excluded
        if M>2*bound:assert W[1]==w
    return old,excluded,M>2*bound,actual==0

def main():
    start=time.perf_counter();hard=(HARD[1],HARD[0])
    dec=(5,13,(2,-1),(3,2),(-1,0),False)
    hardcounts=Counter();survivors=[]
    for n in range(4,10001,48):
        a,b,c,z=two_axis(hard,n,dec,39)
        hardcounts.update(tested=1,old_excluded=a,new_excluded=b,unique=c,zero=z)
        if not b:survivors.append(n)
    prior=json.loads(Path("research/global_separation/benchmark_known_methods_10000.json").read_text())
    ids=[r["index"] for r in prior["records"] if r["status"]=="UNKNOWN"]
    seqs=dataset();decs={p:decomposition(*p) for p in PAIRS}
    counts=Counter()
    for i in ids:
        t=seqs[i];dc=decs[tuple(z for c,z in t)]
        for n in range(2,129,2):
            a,b,c,z=two_axis(t,n,dc,12)
            counts.update(tested=1,old_excluded=a,new_excluded=b,unique=c,zero=z)
    controls=0
    base=json.loads(Path("benchmark_results_v11.json").read_text())
    for i,r in enumerate(base["records"]):
        if r["status"]=="ZERO" and r["index"]>0:
            t=seqs[i];a,b,c,z=two_axis(t,r["index"],decs[tuple(z for c,z in t)],12)
            assert z and not b;controls+=1
    report={"scope":"two-prime affine axis residue, exact finite tests only",
       "hard":dict(hardcounts),"hard_surviving_indices":survivors,
       "dataset":dict(counts),"unresolved_sequences":len(ids),"positive_zero_controls":controls,
       "seconds":time.perf_counter()-start}
    with open("research/global_separation/expanding_axis_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
