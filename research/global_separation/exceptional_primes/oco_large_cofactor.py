"""Reuse archived caps and sparse factorization; no new prime scan or factorization."""
from pathlib import Path
from math import gcd, prod
import json, hashlib
base=Path(__file__).resolve().parent.parent
def load(name):
    return json.loads((base/name).read_text(encoding="utf-8-sig"))
old=load("angular_fermat_joint_results.json")
small=load("teich_joint_phase_results.json")
sparse=load("cofactor_sparse_results.json")["sparse_j_equals_5_p_pow_e"]
caps={int(p):e for p,e in old["remaining_caps"].items()}
assert caps[5]==1 and caps[59]==1
assert all(e==0 for p,e in caps.items() if p<59 and p!=5)
# At a zero and p>997, j=p^e*t, v5(j)=1. Thus t=5 or t>=295.
M=sparse["gate_modulus"]; target=sparse["gate_residue"]
assert M==30940 and target==29987
assert target%260==87 and target%7==6 and target%17==16
units=[a for a in range(M) if gcd(a,M)==1]
assert all(pow(a,48,M)==1 for a in units)
assert target%4==3 and target%13==9
assert 9 not in {pow(a,3,13) for a in range(1,13)}
# Sparse case: t=5 -> e odd, 3 does not divide e, hence gcd(e,48)=1.
allowed={e:pow(target,pow(e,-1,48),M) for e in range(1,48) if gcd(e,48)==1}
assert len(set(allowed.values()))==4
known=sparse["known_prime_powers"]; R=int(sparse["unfactored_residual"])
F=abs(int(sparse["reflected_F5"]))
assert F==R*prod(p**e for p,e in known)
for p,_ in known:
    if p>997:
        assert gcd(p,M)==1 and all(pow(p,e,M)!=target for e in range(1,49))
assert gcd(R,M)==1 and pow(2,R-1,R)!=1
L=2**37767
# Frobenius descent and earlier cycle checks imply p|R for t=5.
assert 4+240*R**55<L
# e=57 excluded by cube obstruction modulo 13.
# e=59: find the exact smallest possible p by monotone integer bisection.
e=59
lo,hi=0,R+1
while lo+1<hi:
    mid=(lo+hi)//2
    if 4+240*mid**e>=L: hi=mid
    else: lo=mid
assert 4+240*(hi-1)**e<L<=4+240*hi**e
pmin=hi; cmax=R//pmin
pres=allowed[e%48]; cres=R*pow(pres,-1,M)%M
candidates=list(range(cres or M,cmax+1,M))
assert len(candidates)==323 and all(R%c for c in candidates)
# This is a finite exhaustive divisor-complement check, NOT a prime scan.
# Check the scope of the finite OCO projection: moduli contain no prime >10000.
rad=prod(caps)
mods={1,1300,7,17,3267}
mods.update(c["modulus"] for row in old["survivors"] for c in row["classes"])
mods.update(m for row in small["surviving_tables"] for _,m,_ in row["classes"])
for m in mods:
    q=m
    while q>1:
        g=gcd(q,rad)
        assert g>1,(m,q)
        q//=g
out=dict(scope="Necessary conditions only, conditional on archived cap and lower certificates; not end-to-end Lean",
    baseline="5d0d002",sources={name:hashlib.sha256((base/name).read_bytes()).hexdigest() for name in
    ["angular_fermat_joint_results.json","teich_joint_phase_results.json","cofactor_sparse_results.json"]},
    min_et_previous=255,min_et_new=295,nontrivial_cofactor_min=295,
    sparse_previous_min_e=53,sparse_new_min_e=61,sparse_p_residues=sorted(set(allowed.values())),
    sparse_R_bits=R.bit_length(),sparse_e55_n_upper_bits=(4+240*R**55).bit_length(),
    sparse_e59_p_min=str(pmin),sparse_e59_complement_max=cmax,sparse_e59_p_residue=pres,
    sparse_e59_complement_residue=cres,sparse_e59_complements_checked=len(candidates),
    sparse_e59_divisors_found=0,smooth_moduli_verified=len(mods),
    finite_filter_limitation="Any nonempty bounded-prime constraint fiber has arbitrary large rough prime extensions by Dirichlet; not actual zeros.")
p=Path(__file__).with_name("oco_large_cofactor_report.json")
p.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps(out,indent=2))
