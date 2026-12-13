"""Research benchmark: exact CRT clock + p-adic phase cancellation.
No enumeration of large periods. Positive certificates independently replayed.
Run from repo root: python research/global_separation/benchmark_clock.py
"""
import sys,time,json,math
from pathlib import Path
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import normalize,mul,powg,conj,norm,prime,value,factors,UNITS,phase_period,prefix
from benchmark import dataset

P=997
PS=tuple(q for q in range(2,P+1) if prime(q))

@lru_cache(None)
def plan(roots, bound):
    qs=[q for q in PS if q<=bound]
    M=math.lcm(*qs,*(phase_period(q) for q in qs if q>2))
    fs={}
    t=M
    for q in qs:
        while t%q==0:fs[q]=fs.get(q,0)+1;t//=q
    assert t==1
    T=2*max(fs.values())+4
    L=1;rows=[]
    for q,e in sorted(fs.items()):
        for j in range(1,e+1):
            m=q**j;mod=m//2 if q==2 else m
            E=q**(j-1)*(phase_period(q) if q>2 else 1)
            assert L%E==0
            assert all(powg(z,T+E,mod)==powg(z,T,mod) for z in roots)
            prev=q**(j-1)
            assert math.gcd(L//prev,q)==1
            rows.append((q,m,mod,E,prev,L,pow(L//prev,-1,q)))
            L*=q
    assert L==M
    return T,M,tuple(rows)

def crt(terms,sch):
    T,M,rows=sch;r=0
    for q,m,mod,E,prev,L,inv in rows:
        n=T+(r-T)%E
        # The correction repeats with E, but the linear term uses r.
        s=sum(2*mul(c,powg(z,n,mod),mod)[0] for c,z in terms)
        v=(r+s)%m
        assert v%prev==0
        digit=(-(v//prev)*inv)%q
        r+=digit*L
        assert (r+s)%m==0
    assert 0<=r<M
    return r

@lru_cache(None)
def embed(p):
    return next(i for i in range(1,p) if (i*i+1)%p==0) if p%4==1 else None

def cancels(terms,p,r):
    # At a possible zero n, n=r mod D. Group exact coefficients by
    # equivalence of root powers up to a Gaussian unit in the residue field.
    D=phase_period(p);r%=D
    zs=tuple(w for c,z in terms for w in (z,conj(z)))
    cs=tuple(w for c,z in terms for w in (c,conj(c)))
    if any(norm(z)%p==0 for z in zs):return False
    I=embed(p)
    if I is None:
        w=[powg(z,r,p) for z in zs];units=UNITS
        times=lambda a,b:mul(a,b,p)
    else:
        phi=lambda z:(z[0]+I*z[1])%p
        w=[pow(phi(z),r,p) for z in zs];units=tuple(map(phi,UNITS))
        times=lambda a,b:a*b%p
    reps=[];sums=[]
    for c,v in zip(cs,w):
        hit=next(((j,k) for j,a in enumerate(reps) for k,e in enumerate(units) if times(a,e)==v),None)
        if hit is None:reps.append(v);sums.append(c)
        else:
            j,k=hit;x,y=mul(c,UNITS[k]);a,b=sums[j];sums[j]=(a+x,b+y)
    return all(s==(0,0) for s in sums)

def verify(terms,cert):
    # Independent replay with actual state returns along L, no E shortcut.
    roots=tuple(z for c,z in terms)
    T,M,rows=plan(roots,cert["bound"])
    if prefix(terms,T) is not None:return False
    r=0
    for q,m,mod,E,prev,L,inv in rows:
        assert all(powg(z,T+L,mod)==powg(z,T,mod) for z in roots)
        n0=r+max(0,(T-r+L-1)//L)*L
        v=value(terms,n0,m)
        assert v%prev==0
        r=(n0+(-(v//prev)*inv%q)*L)%(L*q)
    p=cert["anchor"]
    assert str(r)==cert["residue"] and str(M)==cert["modulus"]
    assert prime(p) and M%phase_period(p)==0
    assert cancels(terms,p,r)
    # Check the orbit phase groups via the direct residue field again,
    # including all roots being units and the phase period.
    assert all(norm(z)%p and powg(z,phase_period(p),p)==(1,0) for z in roots) if p%4==3 else all(norm(z)%p and powg(z,p-1,p)==(1,0) for z in roots)
    return True

def main():
    old=json.loads(Path("benchmark_results_v11.json").read_text(encoding="utf-8"))
    seqs=dataset();assert len(seqs)==len(old["records"])==4851
    assert all(normalize(b["terms"])==normalize(t) for b,t in zip(old["records"],seqs))
    out=[];t0=time.perf_counter();new=Counter()
    pending=[i for i,b in enumerate(old["records"]) if b["status"]=="UNKNOWN"]
    for ix,i in enumerate(pending,1):
        terms=seqs[i];roots=tuple(z for c,z in terms)
        T,M,rows=plan(roots,P);r=crt(terms,(T,M,rows))
        first=r+max(0,(T-r+M-1)//M)*M
        hit=prefix(terms,T)
        p=next((q for q in PS if q>2 and cancels(terms,q,r)),None)
        if hit is not None:
            assert value(terms,hit)==0
            record={"index":i,"status":"ZERO","zero_index":hit}
        elif p is not None:
            cert={"bound":P,"anchor":p,"residue":str(r),"modulus":str(M)}
            assert verify(terms,cert)
            record={"index":i,"status":"CERTIFIED_BY_CRT_PHASE","certificate":cert}
        else:
            record={"index":i,"status":"UNKNOWN","first_tail_candidate":str(first),"digits":len(str(first))}
        out.append(record);new[record["status"]]+=1
        if ix%250==0:print("PROGRESS",ix,len(pending),dict(new),round(time.perf_counter()-t0,2),flush=True)
    counts={"CERTIFIED":1758+new["CERTIFIED_BY_CRT_PHASE"],"ZERO":366+new["ZERO"],"UNKNOWN":new["UNKNOWN"]}
    assert sum(counts.values())==4851
    report={"scope":"2727 prior unknowns, CRT plus exact p-adic phase criterion; not Lean checked per certificate",
      "prime_limit_inclusive":P,"previous_counts":old["counts"],"new_counts":dict(new),
      "total_counts":counts,"seconds":time.perf_counter()-t0,
      "anchor_histogram":dict(Counter(r["certificate"]["anchor"] for r in out if "certificate" in r)),
      "records":out}
    with open("research/global_separation/benchmark_clock_997.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!="records"},indent=2),flush=True)
if __name__=="__main__":main()
