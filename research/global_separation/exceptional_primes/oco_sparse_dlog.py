"""Direct all-exponent test for sparse j=5*p^e; bounded factor extraction."""
from pathlib import Path
from math import gcd,prod
import hashlib,json,re,sys,time
sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parent.parent
archive=base/"ConcreteArchiveNative.lean"
sparse=base/"cofactor_sparse_results.json"
txt=archive.read_text(encoding="utf-8-sig")
def literal(name):return int(re.search(r"^def "+name+r" : Nat := ([0-9]+)$",txt,re.M)[1])
r,M=literal("r"),literal("M")
assert (r-4)%240==0 and M%240==0
K=M//240;c=(r-4)//240
s=json.loads(sparse.read_text(encoding="utf-8-sig"))["sparse_j_equals_5_p_pow_e"]
N=int(s["unfactored_residual"])
assert gcd(c,K)==1 and N.bit_length()==664 and c%32==15
# If p==15 mod32, g=-p has exact order 2^(k-4) modulo 2^k.
# Recover the exponent one bit at a time; maintain g^x modulo 2^k.
def log2unit(g,h,k):
    m=1<<k
    g%=m;h%=m
    assert k>=5 and g%32==17 and h%16==1
    x=0;y=1;w=g
    # w=g^(2^b); w is 1+2^(b+4) modulo 2^(b+5).
    for b in range(k-4):
        bit=1<<(b+4)
        assert w%(bit*2)==1+bit
        if (y-h)%(bit*2):
            x|=1<<b;y=y*w%m
        assert y%(bit*2)==h%(bit*2)
        w=w*w%m
    assert y==h and pow(g,x,m)==h
    return x
# Full e upper bound is <4*p^2 from archived torsion argument.
# Because p^2 is much smaller than 2^4088, first use only enough
# precision to reconstruct e exactly; then test the full congruence.
def test_factor(p):
    p=int(p);assert N%p==0
    row=dict(p=str(p),bits=p.bit_length())
    if p<=997 or p%32!=15:
        return row|dict(status="excluded_gate")
    B=4*p*p; k=B.bit_length()+4
    assert k<=4092 and 2**(k-4)>B
    e=log2unit(-p,-c,k)
    row.update(exponent=str(e),precision_bits=k,upper_exclusive=str(B))
    if e>=B or e<65537 or gcd(e,390)!=1:
        return row|dict(status="excluded_exponent")
    if pow(p,e,K)!=c%K:
        return row|dict(status="excluded_full_crt")
    return row|dict(status="survives_necessary_conditions")
# Independent round-trip controls spanning 16..1334-bit exponents.
controls=[]
for p,k in [(47,32),(79,128),(2**663+15,1334),(N-(N-15)%32,1334)]:
    e=(1<<(k-5))+123 if k>16 else 5
    e%=1<<(k-4);h=pow(-p,e,1<<k)
    assert log2unit(-p,h,k)==e
    controls.append(dict(base_bits=p.bit_length(),precision_bits=k,pass_=True))
# All archived extracted large factors are already excluded by gates.
# New factor extraction: single fixed FLINT factor_smooth call, no full
# factorization and no unbounded retry. Use proven primality for returned pieces.
sys.path.insert(0,r"D:\SKOLEM_NEW_HARD_DEPS")
from flint import fmpz
t=time.perf_counter()
parts=[(int(p),int(e)) for p,e in fmpz(N).factor_smooth(bits=24,proved=1)]
elapsed=time.perf_counter()-t
assert prod(p**e for p,e in parts)==N
rows=[];unresolved=[]
for p,e in parts:
    if fmpz(p).is_prime():rows.append(test_factor(p)|dict(multiplicity=e,proven_prime=True))
    else:unresolved.append(dict(value=str(p),multiplicity=e,bits=p.bit_length()))
report=dict(baseline="e24f29a",scope="Sparse branch only; inherited Frobenius, CRT and norm premises; no global claim",
 algorithm="direct bit-lift exponent recovery; full CRT replay; finite bounded FLINT factor_smooth",
 factor_smooth_bits=24,factor_seconds=round(elapsed,3),controls=controls,
 checked_prime_factors=rows,unresolved_composite_parts=unresolved,
 sparse_branch_closed=not unresolved and all(x["status"]!="survives_necessary_conditions" for x in rows),
 sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (archive,sparse)})
Path(__file__).with_name("oco_sparse_dlog_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps(report,indent=2))
