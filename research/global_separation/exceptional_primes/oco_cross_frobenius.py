"""Cross-prime Frobenius collapse; no prime scan or new factorization."""
from pathlib import Path
from math import gcd,lcm,prod
import hashlib,json
base=Path(__file__).resolve().parent.parent
def load(name):
    return json.loads((base/name).read_text(encoding="utf-8-sig"))
def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def power(a,k):
    r=(1,0)
    while k:
        if k&1:r=mul(r,a)
        a=mul(a,a);k//=2
    return r
def conj(a):return (a[0],-a[1])
A,B=(8,1),(-4,7)
CA=mul((34,0),power(A,4));CB=mul((4,1),power(B,4))
assert CA==(126242,68544) and CB==(-11884,12737)
def trace(c,z,k):
    a,b=2*c[0],2*mul(c,z)[0]
    for _ in range(k):
        a,b=b,2*z[0]*b-65*a
    return a
def readout(s,sign,reflection):
    k=48*s
    # Positive exponent: no denominator. Negative: multiply by 65^k.
    a,b=(A,B) if sign*reflection==1 else (conj(A),conj(B))
    const=4 if sign==1 else 4*65**k
    x=const+2*mul(CA,power(a,k))[0]+2*mul(CB,power(b,k))[0]
    assert x==const+trace(CA,a,k)+trace(CB,b,k)
    return x
s=5
archive=load("angular_fermat_joint_results.json")
sparse=load("cofactor_sparse_results.json")["sparse_j_equals_5_p_pow_e"]
caps={int(p):e for p,e in archive["remaining_caps"].items()}
assert max(caps)==9973 and len(caps)==1229
rows=[]
for sign in (1,-1):
    for reflection in (1,-1):
        x=readout(s,sign,reflection)
        assert x!=0
        y=abs(x)
        removed=[]
        for p in caps:
            e=0
            while y%p==0:y//=p;e+=1
            if e:removed.append([p,e])
        assert abs(x)==y*prod(p**e for p,e in removed)
        rows.append(dict(sign=sign,reflection=reflection,value=str(x),bits=abs(x).bit_length(),
                         rough=str(y),rough_bits=y.bit_length(),removed=removed))
assert rows[1]["value"]==sparse["reflected_F5"]
N=lcm(*(int(r["rough"]) for r in rows))
assert all(N%int(r["rough"])==0 for r in rows)
pairs=[]
for i in range(4):
    for j in range(i):
        pairs.append(dict(i=i,j=j,gcd=str(gcd(int(rows[i]["rough"]),int(rows[j]["rough"])))))
L=2**37767;Jmin=2**37761
E=0
while 4+48*s*N**(E+1)<L:E+=1
assert 4+48*s*N**E<L<=4+48*s*N**(E+1)
bounds=[]
for e in range(1,E+1):
    C=N**e
    # At zero, j=s*C_actual*R_noncollapsed >=2^37761.
    # Since s*C_actual <= s*N^e <2^b, R_noncollapsed>2^(37761-b).
    b=(s*C).bit_length()
    bounds.append(dict(cap=e,collapsed_component_bits=C.bit_length(),
                       index_envelope_bits=(4+48*s*C).bit_length(),
                       remaining_min_power_of_two=37761-b))
# Positive-only collapse is a useful stronger restricted case.
Np=lcm(*(int(r["rough"]) for r in rows if r["sign"]==1))
Ep=0
while 4+48*s*Np**(Ep+1)<L:Ep+=1
report=dict(scope="Necessary conditional restriction; exact arithmetic; no new prime scan or Lean",
    baseline="914d8d5",s=s,cutoff=10000,rows=rows,rough_lcm=str(N),rough_lcm_bits=N.bit_length(),
    rough_pair_gcds=pairs,all_collapsed_exponent_caps_excluded_through=E,bounds=bounds,
    positive_only_lcm_bits=Np.bit_length(),positive_only_caps_excluded_through=Ep,
    sources={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in
             ["angular_fermat_joint_results.json","cofactor_sparse_results.json"]})
p=Path(__file__).with_name("oco_cross_frobenius_report.json")
p.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps({k:v for k,v in report.items() if k not in ("rows","rough_lcm")} |
    {"branches":[{k:v for k,v in row.items() if k not in ("value","rough")} for row in rows]},indent=2))
