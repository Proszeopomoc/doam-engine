"""Projection envelope for full archived p<=10000 support, no new prime scan."""
from pathlib import Path
from math import gcd,prod
import json,hashlib,itertools
base=Path("..")
def read(name):return json.loads((base/name).read_text(encoding="utf-8-sig"))
old=read("angular_fermat_joint_results.json"); small=read("teich_joint_phase_results.json")
caps={int(p):e for p,e in old["remaining_caps"].items() if e}
groups={p:[] for p in caps}
for row in old["survivors"]:
    groups[row["p"]]=[(c["class"],c["modulus"],c["e"]) for c in row["classes"]]
for row in small["surviving_tables"]:
    p=row["p"]
    if p in caps:groups[p].extend((a,m,row["k"]) for a,m,_ in row["classes"])
for p,e in caps.items():
    # Keep unrepresented small cases unconstrained; if a valuation level is missing, permit it.
    if p<=997:
        for k in range(1,e+1):
            if not any(t[2]==k for t in groups[p]):groups[p].append((0,1,k))
    assert max(t[2] for t in groups[p])==e
naive=prod(p**e for p,e in caps.items())
assert naive==int(old["smooth_j_upper"])
def project(M):
    weights=[1]*M
    for p,classes in groups.items():
        seen={(a%gcd(m,M),gcd(m,M),e) for a,m,e in classes}
        cap=[0]*M
        for a,g,e in seen:
            for r in range(a,M,g):
                if cap[r]<e:cap[r]=e
        for r,e in enumerate(cap):
            if e:weights[r]*=p**e
    # Fixed original gates can also restrict projection.
    gates=[(435,1300),(2,7),(12,17)]
    r=max((r for r in range(M) if all((r-a)%gcd(m,M)==0 for a,m in gates)),key=weights.__getitem__)
    return dict(M=M,residue=r,bound=str(weights[r]),bits=weights[r].bit_length())
def prime(x):return x>=2 and all(x%d for d in range(2,int(x**.5)+1))
mods=[q for q in range(2,212) if prime(q)]
mods += [4,8,9,16,25,27,49,121,125,169]
single=[project(M) for M in mods];single.sort(key=lambda x:int(x["bound"]))
chosen=[x["M"] for x in single[:8]]
pairs=sorted({a*b for a,b in itertools.combinations(chosen,2) if gcd(a,b)==1 and a*b<=10000})
joint=[project(M) for M in pairs]
allr=single+joint;best=min(allr,key=lambda x:int(x["bound"]))
out=dict(scope="Upper bound on p<=10000 part of hypothetical j; necessary archived caps/classes only; not global",source_commit="eb55b383fef4d8256e1d6f356dae80542d72fe02",sources={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in ["angular_fermat_joint_results.json","teich_joint_phase_results.json"]},groups=len(groups),classes=sum(map(len,groups.values())),naive_bits=naive.bit_length(),best=best,single=single,joint=joint,cofactor_min_power_of_two=37767-6-best["bits"])
Path("oco_support_projection_report.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps({**{k:v for k,v in out.items() if k not in ("single","joint","best")},"best":{k:v for k,v in best.items() if k!="bound"},"top_single":[{k:v for k,v in x.items() if k!="bound"} for x in single[:5]],"pairs":len(pairs)},indent=2))

