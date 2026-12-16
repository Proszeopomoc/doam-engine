"""Direct exponent for an arbitrary fixed cofactor; no prime scan."""
from pathlib import Path
from math import gcd
import hashlib,json,re,sys,time
sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parent.parent
archive=base/"ConcreteArchiveNative.lean"
txt=archive.read_text(encoding="utf-8-sig")
def literal(name):return int(re.search(r"^def "+name+r" : Nat := ([0-9]+)$",txt,re.M)[1])
r,M=literal("r"),literal("M")
assert M==2**4096*3**2048*5**4096*7**2048*13**4096
assert (r-4)%240==0 and M%240==0
K=M//240;c=(r-4)//240
assert gcd(c,K)==1 and K%2**4092==0
def v2(x):
    assert x
    x=abs(x);return (x&-x).bit_length()-1
def direct(p,h,target=c):
    # j=5*h*p^e, p>997, p odd, fixed h coprime to K.
    # Prior torsion norm supplies 0<e<4*p^2 at a hypothetical zero.
    assert 997<p<2**1363 and p%2 and gcd(h,K)==1
    B=4*p*p; g=p if p%4==1 else -p
    v=v2(g-1); k=v+B.bit_length(); m=1<<k
    assert 2<=v<=1363 and k<=4092 and 2**(k-v)>B
    z=target*pow(h,-1,m)%m
    if p%4==1:
        if z%4!=1:return dict(status="incompatible_mod4")
        parity=None
    else:
        parity=0 if z%4==1 else 1
        z=(-z if parity else z)%m
    if z%(1<<v)!=1:return dict(status="incompatible_initial_unit",v=v,k=k)
    x=0;y=1;w=g%m
    for b in range(k-v):
        bit=1<<(v+b)
        assert w%(2*bit)==1+bit
        if (y-z)%(2*bit):
            x|=1<<b;y=y*w%m
        assert (y-z)%(2*bit)==0
        w=w*w%m
    assert pow(g,x,m)==z
    row=dict(exponent=str(x),v=v,k=k,upper_exclusive=str(B))
    if not 0<x<B or (parity is not None and x%2!=parity):
        return row|dict(status="incompatible_exponent_bound_or_parity")
    if pow(p,x,K)*(h%K)%K!=target%K:
        return row|dict(status="incompatible_full_crt")
    return row|dict(status="one_candidate")
# These are algebraic positive/negative controls, not recurrence zero tests.
# Construct h from a selected exponent, and use the ACTUAL archive target c.
controls=[]
for p,e in [(1009,1),(1031,17),(2**663+15,2**1200+17),
            (2**1360+1,2**2721+3),(2**1363-1,2**2726+1)]:
    assert e<4*p*p
    h=c*pow(pow(p,e,K),-1,K)%K
    if h%p==0:h+=K
    assert gcd(h,K)==1 and h%p!=0
    row=direct(p,h);assert row["status"]=="one_candidate" and int(row["exponent"])==e
    controls.append(dict(base_bits=p.bit_length(),exponent_bits=e.bit_length(),precision_bits=row["k"],status="PASS"))
# Explicit perturbation preserving lower 2-adic precision but failing full CRT.
p,e=1009,17;h=c*pow(pow(p,e,K),-1,K)%K
hbad=h+2**4092
assert gcd(hbad,2**4092)==1
# Instead vary the target by 2^4092, which leaves reconstruction unchanged,
# but violates full CRT; target is synthetic for this negative control.
bad=direct(p,h,c+2**4092)
assert bad["status"]=="incompatible_full_crt"
report=dict(baseline="e24f29a",scope="All p<2^1363, fixed cofactor h; conditional on archived CRT and prior torsion norm e<4p^2; no new zero exclusion",
 controls=controls,negative_control=bad,prime_upper_exclusive_power=1363,
 full_crt_modulus_bits=K.bit_length(),available_2adic_precision=4092,
 source_sha256=hashlib.sha256(archive.read_bytes()).hexdigest())
Path(__file__).with_name("oco_general_exponent_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps(report,indent=2))
