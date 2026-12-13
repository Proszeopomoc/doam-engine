"""Block Hensel clock: exact doubling of the exponent of an admitted prime.
Starting from the verified CRT progression, no per-index enumeration.
"""
import json,sys,time,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import HARD,powg,value
sys.set_int_max_str_digits(30000)

def lift(r,L,p,goal):
    assert 0<=r<L and r>20
    a=0;m=L
    while m%p==0:a+=1;m//=p
    assert a>=1
    assert value(HARD,r,p**a)==0
    steps=[];t0=time.perf_counter()
    while a<goal:
        b=min(2*a+1,goal);M=p**b;pa=p**a
        h=[powg(z,L,M) for c,z in HARD]
        # w^t = 1+t(w-1) mod M, as (w-1)^2=0 mod M.
        assert all((x-1)%(p*pa)==0 and y%(p*pa)==0 for x,y in h)
        assert 2*(a+1)>=b
        v=value(HARD,r,M)
        slope=(value(HARD,r+L,M)-v)%M
        assert v%pa==slope%pa==0 and math.gcd(slope//pa,p)==1
        mod=p**(b-a)
        digit=(-v//pa*pow(slope//pa,-1,mod))%mod
        nr=r+digit*L;nl=L*mod
        assert 0<=nr<nl and value(HARD,nr,M)==0
        # The old CRT restrictions hold automatically, since nr = r mod L.
        steps.append({"old_exponent":a,"new_exponent":b,"old_r":str(r),"old_L":str(L),
                      "state_jump":h,"value_mod":str(v),"slope_mod":str(slope),
                      "digit":str(digit),"new_r":str(nr),"new_L":str(nl)})
        r,L,a=nr,nl,b
    return {"prime":p,"exponent":a,"residue":str(r),"modulus":str(L),"candidate_digits":len(str(r)),
            "modulus_digits":len(str(L)),"steps":len(steps),"seconds":time.perf_counter()-t0,"chain":steps}

def main():
    old=json.loads(Path("hybrid_results.json").read_text())
    r=int(old["new_first_candidate"]);L=int(old["new_modulus"])
    assert value(HARD,r,L)==0
    report=lift(r,L,17,4096)
    rr=int(report["residue"]);LL=int(report["modulus"])
    assert value(HARD,rr,LL)==0
    assert report["candidate_digits"]>5000
    report["status"]="LOWER_BOUND_ONLY"
    with open("block_hensel_4096.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k not in ("residue","modulus","chain")},indent=2))
    print("first_candidate_prefix",report["residue"][:20])
if __name__=="__main__":main()
