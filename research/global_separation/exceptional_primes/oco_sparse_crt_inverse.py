"""Inverse power CRT on archived sparse branch, no prime scan/factorization."""
from pathlib import Path
from math import gcd,prod
import hashlib,json,re,sys,time
sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parent.parent
archive=base/"ConcreteArchiveNative.lean"
sparse_file=base/"cofactor_sparse_results.json"
txt=archive.read_text(encoding="utf-8-sig")
def literal(name):return int(re.search(r"^def "+name+r" : Nat := ([0-9]+)$",txt,re.M)[1])
r,M=literal("r"),literal("M")
assert M==2**4096*3**2048*5**4096*7**2048*13**4096
assert 0<=r<M and (r-4)%240==0 and M%240==0
K=M//240;c=(r-4)//240
assert gcd(c,K)==1 and c%4==3
s=json.loads(sparse_file.read_text(encoding="utf-8-sig"))["sparse_j_equals_5_p_pow_e"]
N=int(s["unfactored_residual"])
assert N.bit_length()==664 and pow(2,N-1,N)!=1
assert c%s["gate_modulus"]==s["gate_residue"] if K%s["gate_modulus"]==0 else True
# Exact power obstructions in the archived prime-power unit groups.
def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
moduli={q:q**val(K,q) for q in (2,3,5,7,13)}
forbidden={}
for q,m in moduli.items():
    phi=m//q*(q-1)
    for ell in (2,3,5,7,13):
        if phi%ell==0 and ell not in forbidden:
            if pow(c% m,phi//ell,m)!=1:
                forbidden[ell]=dict(modulus_prime=q,modulus_exponent=val(K,q),
                                    method="Euler power obstruction")
assert 2 in forbidden and 3 in forbidden
# Since p divides N and p<=N, its residue modulo 2^664 identifies p exactly.
b=N.bit_length();m=1<<b;lam=1<<(b-2);a=c%m
assert a%2==1 and pow(a,lam,m)==1
# Freeze search range; only exponent candidates, never a scan of primes.
limit=65536
t0=time.perf_counter();tested=0;range_rejected=0;divisibility_rejected=0;survivors=[]
# fixed-base exponentiation with 4-bit windows (avoid repeat squaring)
windows=[]
z=a
for _ in range((b-2+3)//4):
    row=[1]
    for _ in range(15):row.append(row[-1]*z%m)
    windows.append(row);z=pow(z,16,m)
def fixedpow(k):
    out=1
    for row in windows:
        out=out*row[k&15]%m
        k>>=4
        if not k:break
    return out
for e in range(1,limit+1):
    if any(e%ell==0 for ell in forbidden):continue
    assert e%2==1
    inv=pow(e,-1,lam)
    p=fixedpow(inv)
    # Independent built-in modular exponentiation for deterministic checkpoints.
    if tested%257==0:assert p==pow(a,inv,m) and pow(p,e,m)==a
    tested+=1
    if not 997<p<=N:range_rejected+=1;continue
    if N%p:divisibility_rejected+=1;continue
    # Retain exact divisor regardless of primality; full CRT is a stronger check.
    if pow(p,e,K)==c%K:survivors.append(dict(e=e,p=str(p)))
    else:raise AssertionError("candidate divides residual but fails full CRT: classify explicitly")
assert tested==range_rejected+divisibility_rejected+len(survivors)
assert not survivors
# For each actual p, odd e implies v2(p+1)=v2(c+1).
# The order of -p mod 2^4092 is exactly 2^(4092-v).
v=val(c+1,2);k=val(K,2);order_bits=k-v
assert 2<=v<k and order_bits>2*N.bit_length()+2
# Prior torsion norm bound e<4*phi(d)<=4*(p^2-1)<2^1330.
# Hence at most one possible e for each prime divisor of N (even outside range).
report=dict(scope="Sparse j=5*p^e, p>997 only; inherited CRT and torsion-norm premises; no global or Lean claim",
 baseline="0ecf1c3",crt_modulus_bits=K.bit_length(),inverse_modulus_bits=b,
 forbidden_exponent_prime_divisors=forbidden,exponent_limit=limit,exponents_tested=tested,
 excluded_by_power_obstructions=limit-tested,rejected_candidate_range=range_rejected,
 rejected_nondivisors=divisibility_rejected,survivors=survivors,elapsed_seconds=round(time.perf_counter()-t0,3),
 minimum_e=next(e for e in range(limit+1,limit+100) if all(e%ell for ell in forbidden)),
 v2_target_plus_one=v,full_2adic_exponent_period_power=order_bits,
 prior_torsion_exponent_upper_power=2*N.bit_length()+2,
 sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (archive,sparse_file)})
out=Path(__file__).with_name("oco_sparse_crt_inverse_report.json")
out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print(json.dumps(report,indent=2))
