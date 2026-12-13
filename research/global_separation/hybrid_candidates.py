"""Independent recurrence check and exact new modular gates on CRT candidates."""
import sys,json,time,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import HARD,mul,powg,value,prime
C=(-4225,8970,-5267,532,-19,10)
U=tuple(value(HARD,n) for n in range(6))
def poly_mul(a,b,m):
    v=[0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]=(v[i+j]+x*y)%m
    for i in range(10,5,-1):
        for j,c in enumerate(C):v[i-6+j]=(v[i-6+j]+v[i]*c)%m
    return tuple(v[:6])
def poly_pow(n,m):
    a=(1,0,0,0,0,0);b=(0,1,0,0,0,0)
    while n:
        if n&1:a=poly_mul(a,b,m)
        n//=2
        if n:b=poly_mul(b,b,m)
    return a
def linear(a,m):
    return sum(x*y for x,y in zip(a,U))%m
def kitamasa(n,m):return linear(poly_pow(n,m),m)
def classical_batch(r,L,m,K):
    a=poly_pow(r,m);b=poly_pow(L,m);out=[]
    for _ in range(K):
        out.append(linear(a,m));a=poly_mul(a,b,m)
    return out
def orbital_batch(r,L,m,K):
    w=[powg(z,r,m) for c,z in HARD];h=[powg(z,L,m) for c,z in HARD]
    out=[];n=r%m
    for _ in range(K):
        out.append((n+2*sum(mul(c,a,m)[0] for (c,z),a in zip(HARD,w)))%m)
        w=[mul(a,b,m) for a,b in zip(w,h)];n=(n+L)%m
    return out
def main():
    old=json.loads(Path("crt_bound_997.json").read_text())
    r=int(old["residue"]);L=int(old["modulus"]);K=1000
    survivors=set(range(K));global_r=r;global_L=L;checks=[]
    for q in (1009,1013,1019,1021):
        assert prime(q) and global_L%q
        t=time.perf_counter();a=classical_batch(r,L,q,K);ct=time.perf_counter()-t
        t=time.perf_counter();b=orbital_batch(r,L,q,K);ot=time.perf_counter()-t
        assert a==b
        before=len(survivors);survivors={k for k in survivors if a[k]==0}
        # Verify exact orbital state return on this already restricted progression.
        # Independently verify the same correction states via the order-six LRS.
        assert all(powg(z,global_r+global_L,q)==powg(z,global_r,q) for c,z in HARD)
        assert all((kitamasa(global_r+global_L+j,q)-(global_r+global_L+j))%q==
                   (kitamasa(global_r+j,q)-(global_r+j))%q for j in range(6))
        v=kitamasa(global_r,q);assert v==value(HARD,global_r,q)
        digit=(-v*pow(global_L,-1,q))%q
        nr=global_r+digit*global_L;nl=global_L*q
        assert 0<=nr<nl and kitamasa(nr,q)==value(HARD,nr,q)==0
        # The previous congruence is preserved since nr is in the old class.
        checks.append({"prime":q,"classical_seconds":ct,"orbital_seconds":ot,
                       "matching_residues":K,"before":before,"remaining":len(survivors),
                       "original_k_zero_residues":[k for k,x in enumerate(a) if x==0],
                       "new_digit":digit,"new_residue":str(nr),"new_modulus":str(nl)})
        global_r,global_L=nr,nl
    assert not survivors
    assert value(HARD,global_r,global_L)==0
    report={"scope":"first 1000 CRT candidates; exact finite exclusions and global refinement, not a proof of nonvanishing",
            "initial_residue":str(r),"initial_modulus":str(L),
            "candidate_count":K,"last_tested_index":str(r+(K-1)*L),
            "exclusive_bound":str(r+K*L),"remaining":sorted(survivors),
            "checks":checks,"new_first_candidate":str(global_r),"new_modulus":str(global_L)}
    with open("hybrid_results.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({**report,"checks":[{k:v for k,v in c.items() if k not in ("new_residue","new_modulus")} for c in checks]},indent=2))
if __name__=="__main__":main()
