"""Generalize the EffectiveABC upper-bound arithmetic to the benchmark.
Ordinary proof in BENCHMARK_CLOCK_997.md; not a new Lean certificate.
"""
import json,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from benchmark import PAIRS,dataset
from doam import mul,powg,conj,norm,UNITS,value

def decomposition(z,w):
    candidates=[]
    for x in range(-20,21):
        for y in range(-20,21):
            U=(x,y);A=norm(U)
            if not 1<A<norm(z):continue
            v=mul(z,conj(U))
            if any(t%A for t in v):continue
            V=tuple(t//A for t in v);B=norm(V)
            for flip in (False,True):
                for e in UNITS:
                    if mul(e,mul(U,conj(V)))==(conj(w) if flip else w):
                        candidates.append((A,B,U,V,e,flip))
    return min(candidates)

def main():
    t0=time.perf_counter();pairs={}
    for z,w in PAIRS:
        A,B,U,V,e,flip=decomposition(z,w)
        assert mul(U,V)==z and mul(e,mul(U,conj(V)))==(conj(w) if flip else w)
        assert 13<=B<128 and A<B and 2*A**26<B**24
        pairs[(z,w)]=(A,B,U,V,e,flip)
    tests=0
    for (c,z),(d,w) in dataset():
        A,B,U,V,e,flip=pairs[(z,w)]
        assert norm(c)<=36 and norm(d)<=36
        if flip:d=conj(d)
        for n in (0,2,4,10,48,100):
            a=powg(U,n);b=powg(V,n)
            x=mul(c,a);y=conj(mul(d,mul(powg(e,n),a)))
            D=(x[0]+y[0],x[1]+y[1])
            W=mul(D,b)
            assert norm(D)<=144*A**n
            original_d=conj(d) if flip else d
            assert n+2*W[0]==value(((c,z),(original_d,w)),n)
            assert norm(W)==B**n*norm(D)
            tests+=1
    K=2**16
    assert 128**50*256**26==2**558
    assert 2**558*K**148<2**K
    assert (K+1)**148<2*K**148
    report={"scope":"all 4851 structured sequences; generalized effective upper bound, not a proof of nonvanishing or an end-to-end Lean check",
      "pairs":[{"roots":[z,w],"A":v[0],"B":v[1],"U":v[2],"V":v[3],"unit":v[4],"conjugate_second":v[5]} for (z,w),v in pairs.items()],
      "exact_identity_tests":tests,"eta":"1/50","threshold_n":2*K,
      "upper_bound":"max(131072,heightThreshold(1/50))","tower_parameter":160000000,
      "seconds":time.perf_counter()-t0}
    with open("research/global_separation/benchmark_abc_structure.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="pairs"},indent=2))
if __name__=="__main__":main()
