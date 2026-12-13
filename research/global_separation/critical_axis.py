"""Critical-line projection and exact Hensel lattice obstruction.
No claim of a connection with zeta zeros, nor a uniform nonvanishing proof.
"""
import sys,time,json,math
from pathlib import Path
from functools import lru_cache
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,conj,norm,value,HARD
from benchmark import dataset,PAIRS
from benchmark_abc_structure import decomposition

@lru_cache(maxsize=16384)
def axis_root(V,n):
    B=norm(V)
    assert n>=1 and B%2==1 and math.gcd(V[1],B)==1
    I=-V[0]*pow(V[1],-1,B)%B
    assert (I*I+1)%B==0
    j=1;M=B
    while j<n:
        j2=min(2*j,n);M2=B**j2
        I=(I-(I*I+1)*pow(2*I,-1,M2))%M2
        assert I%M==(-V[0]*pow(V[1],-1,B)%B) if j==1 else (I*I+1)%M==0
        assert (I*I+1)%M2==0
        j,M=j2,M2
    assert (V[0]+V[1]*I)%B==0
    return M,I

def centered(k,M,I):
    r=(-k*I)%M
    return r if 2*r<=M else r-M

def project(t,n,U,V,e,flip):
    (c,z),(d,w)=t
    if flip:d=conj(d)
    a=powg(U,n);b=powg(V,n)
    x=mul(c,a);y=conj(mul(d,mul(powg(e,n),a)))
    D=(x[0]+y[0],x[1]+y[1])
    W=mul(D,b)
    return D,W,b

def test(t,n,dec,C):
    A,B,U,V,e,flip=dec;k=n//2
    M,I=axis_root(V,n);w=centered(k,M,I)
    bound=C*(A*B)**k
    unique=M>2*bound
    # every candidate must have |w|<=bound; when unique, only this w is possible.
    excluded=abs(w)>bound
    D,W,b=project(t,n,U,V,e,flip)
    actual=value(t,n)
    assert actual==n+2*W[0]
    assert norm(D)<=C*C*A**n
    assert norm(W)==M*norm(D)
    assert (W[0]+I*W[1])%M==0
    if actual==0:
        assert not excluded
        if unique:assert W[1]==w
    if unique and not excluded:
        # exact axis-point inverse, should lie in Gaussian integer lattice.
        a=mul((-k,w),conj(b))
        assert not any(x%M for x in a)
        reconstructed=tuple(x//M for x in a)
        assert mul(reconstructed,b)==(-k,w)
        assert (D==reconstructed)==(actual==0)
    return excluded,unique,actual==0

def main():
    start=time.perf_counter()
    # Hard case: decomposition z=UV and w=-U conj V, bound |D|<=39 sqrt(5)^n.
    hard=(HARD[1],HARD[0]);dec=(5,13,(2,-1),(3,2),(-1,0),False)
    hardcounts=Counter();survivors=[]
    for n in range(4,10001,48):
        ex,un,zero=test(hard,n,dec,39)
        hardcounts["tested"]+=1;hardcounts["axis_excluded"]+=ex
        hardcounts["unique"]+=un;hardcounts["zeros"]+=zero
        if not ex:survivors.append(n)
    # Dataset: only current unresolved inputs, all even n up to 128.
    prior=json.loads(Path("research/global_separation/benchmark_known_methods_10000.json").read_text())
    seqs=dataset();ids=[r["index"] for r in prior["records"] if r["status"]=="UNKNOWN"]
    assert len(ids)==2270
    decs={p:decomposition(*p) for p in PAIRS}
    counts=Counter();by_pair={}
    for i in ids:
        t=seqs[i];roots=tuple(z for c,z in t);dec=decs[roots]
        row=by_pair.setdefault(str(roots),Counter())
        # Test all even indices, not just CRT residues; no claim of novelty over CRT.
        for n in range(2,129,2):
            ex,un,zero=test(t,n,dec,12)
            for x in (counts,row):
                x["tested"]+=1;x["axis_excluded"]+=ex;x["unique"]+=un;x["zeros"]+=zero
                x["unique_survivor"]+=un and not ex
    # Positive controls: all reference actual zeros at positive even indices.
    base=json.loads(Path("benchmark_results_v11.json").read_text())
    controls=Counter()
    for i,r in enumerate(base["records"]):
        if r["status"]!="ZERO":continue
        n=r["index"]
        if n==0:controls["n0"]+=1;continue
        assert n%2==0
        t=seqs[i];dec=decs[tuple(z for c,z in t)]
        ex,un,zero=test(t,n,dec,12)
        assert zero and not ex
        controls["positive_zero_retained"]+=1
    report={"scope":"exact necessary axis residue test, not a global proof; bounded diagnostics only",
       "hard":dict(hardcounts),"hard_surviving_indices":survivors,
       "unresolved_input_count":len(ids),"dataset_even_n_2_to_128":dict(counts),
       "by_root_pair":{k:dict(v) for k,v in by_pair.items()},"zero_controls":dict(controls),
       "seconds":time.perf_counter()-start}
    with open("research/global_separation/critical_axis_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="by_root_pair"},indent=2))
if __name__=="__main__":main()
