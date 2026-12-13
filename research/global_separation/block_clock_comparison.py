"""Compare exact block lifts with a digit-at-a-time reference at modest precision."""
import json, math, time
from pathlib import Path
from block_hensel import lift, HARD, powg, value

def single(r,L,p,goal):
    a=0;m=L
    while m%p==0:a+=1;m//=p
    count=0;t=time.perf_counter()
    while a<goal:
        pa=p**a;M=pa*p
        assert all(powg(z,L,M)==(1,0) for c,z in HARD)
        v=value(HARD,r,M)
        assert v%pa==0
        digit=(-(v//pa)*pow(L//pa,-1,p))%p
        r+=digit*L;L*=p;a+=1;count+=1
        assert value(HARD,r,M)==0
    return r,L,count,time.perf_counter()-t

def main():
    old=json.loads(Path("hybrid_results.json").read_text())
    r=int(old["new_first_candidate"]);L=int(old["new_modulus"])
    out=[]
    for goal in (32,64):
        block=lift(r,L,17,goal)
        rr,ll,k,seconds=single(r,L,17,goal)
        assert rr==int(block["residue"]) and ll==int(block["modulus"])
        out.append({"target_exponent":goal,"block_steps":block["steps"],"single_steps":k,
                    "block_seconds":block["seconds"],"single_seconds":seconds,
                    "same_residue_and_modulus":True})
    with open("block_clock_comparison.json","x",encoding="utf-8") as f:json.dump(out,f,indent=2)
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
