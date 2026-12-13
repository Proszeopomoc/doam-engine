"""Two-orbit vector obstruction and comparison against earlier axis test.
Finite tests only. No global proof or speed claim.
"""
import json,sys,time,math
from pathlib import Path
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,norm,value,HARD
from benchmark import dataset,PAIRS
from benchmark_abc_structure import decomposition
from expanding_axis import two_axis

@lru_cache(maxsize=16384)
def power(z,n):
    return powg(z,n)

def square(x):
    return x>=0 and math.isqrt(x)**2==x

def tests(t,n):
    (c,z),(d,w)=t;k=n//2
    P=mul(c,power(z,n));Q=mul(d,power(w,n))
    D1=norm(d)*norm(w)**n-(k+P[0])**2
    D2=norm(c)*norm(z)**n-(k+Q[0])**2
    z0= k+P[0]+Q[0]==0
    f1=not square(D1);f2=not square(D2)
    if z0:
        assert D1==Q[1]**2 and D2==P[1]**2 and not f1 and not f2
    return f1,f2,D1<0,D2<0,z0

def main():
    start=time.perf_counter();p=Path(__file__).resolve().parent
    hard=Counter()
    for n in range(4,10001,48):
        a,b,c,d,z=tests(HARD,n)
        hard.update(tested=1,first=a,second=b,union=a or b,negative=c or d,zero=z)
    prior=json.loads((p/"benchmark_known_methods_10000.json").read_text())
    ids=[r["index"] for r in prior["records"] if r["status"]=="UNKNOWN"]
    seqs=dataset();decs={roots:decomposition(*roots) for roots in PAIRS}
    counts=Counter();survivors=[]
    for i in ids:
        t=seqs[i];dc=decs[tuple(z for c,z in t)]
        for n in range(2,129,2):
            a,b,c,d,z=tests(t,n)
            _,old,_,z0=two_axis(t,n,dc,12)
            assert z==z0
            counts.update(tested=1,first=a,second=b,union=a or b,negative=c or d,axis=old,
                combined=old or a or b,extra=(not old and (a or b)),zero=z)
            if not (old or a or b):survivors.append([i,n])
    base=json.loads((p.parents[1]/"benchmark_results_v11.json").read_text())
    controls=0
    for i,r in enumerate(base["records"]):
        if r["status"]=="ZERO" and r["index"]>0:
            a,b,c,d,z=tests(seqs[i],r["index"])
            assert z and not a and not b
            controls+=1
    out={"scope":"exact vector square obstruction on finite indices; no newly solved entire sequences",
         "hard":dict(hard),"dataset":dict(counts),"unresolved_sequences":len(ids),
         "remaining_sample_indices":survivors,"positive_zero_controls":controls,
         "seconds":time.perf_counter()-start}
    with (p/"vector_results.json").open("x",encoding="utf-8") as f:json.dump(out,f,indent=2)
    print(json.dumps({k:v for k,v in out.items() if k!="remaining_sample_indices"},indent=2))
if __name__=="__main__":main()
