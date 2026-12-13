"""Projective quarter-turn charts and variable-modulus norm obstructions.

Full Gaussian powers in the small sample, only residues modulo k's odd
cofactor for the huge candidates. No claim of global nonvanishing.
"""
import json,sys,time,math,hashlib
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,norm,value,HARD
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)

def jacobi(a,n):
    assert n>0 and n%2==1
    a%=n;j=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):j=-j
        a,n=n,a
        if a%4==n%4==3:j=-j
        a%=n
    return j if n==1 else 0

def chart(z):
    x,y=z
    for j in range(4):
        if x>0 and abs(y)<=x:
            return j,x,y
        x,y=y,-x
    raise AssertionError("zero vector")

def unpack(j,x,y):
    for _ in range(j):x,y=-y,x
    return x,y

def coeff1(a,m=None):
    x,y=a
    z=(38*x-y,30*y-x)
    return z if m is None else tuple(x%m for x in z)

def coeff2(b,m=None):
    s,t=b
    z=(38*s+t,s+30*t)
    return z if m is None else tuple(x%m for x in z)

def square_quadratic(c,z):
    a,b=c;s,t=z
    return a*(s*s-t*t)-2*b*s*t

def fast_power(z,n,m):
    """Gaussian binary powering with optimized squaring."""
    x,y=1,0;a,b=z[0]%m,z[1]%m
    while n:
        if n&1:
            x,y=(x*a-y*b)%m,(x*b+y*a)%m
        n>>=1
        if n:
            a,b=((a+b)*(a-b))%m,(2*a*b)%m
    return x,y

def cofactor(k):
    m=k
    for p in (2,5,13):
        while m%p==0:m//=p
    return m

def main():
    start=time.perf_counter();p=Path(__file__).resolve().parent
    counts=Counter()
    for k in range(1,1001):
        a,b=powg((2,-1),k),powg((3,2),k)
        for z in (a,b):
            j,x,y=chart(z)
            assert x>0 and -x<=y<=x and unpack(j,x,y)==z
        A,B=coeff1(mul(a,a)),coeff2(mul(b,b))
        v=square_quadratic(A,b)+k
        assert square_quadratic(B,a)+k==v and 2*v==value(HARD,2*k)
        x,y=A;s,t=b
        assert (x*s-y*t)**2-norm(A)*t*t==x*(v-k)
        m=cofactor(k)
        assert k%m==0 and math.gcd(m,65)==1
        if m>1:
            a0=fast_power((2,-1),2*k,m);b0=fast_power((3,2),2*k,m)
            assert a0==powg((2,-1),2*k,m) and b0==powg((3,2),2*k,m)
            j1=jacobi(norm(coeff1(a0,m)),m)
            j2=jacobi(norm(coeff2(b0,m)),m)
            if v==0:assert j1!=-1 and j2!=-1
            counts.update(eligible=1,first=j1==-1,second=j2==-1,union=j1==-1 or j2==-1)
        counts["checked"]+=1
    print("SMALL",dict(counts),flush=True)
    data=json.loads((p/"factor_structure.json").read_text())
    r=int(data["new_residue"]);L=int(data["new_modulus"])
    rows=[]
    for j in range(2):
        t0=time.perf_counter();n=r+j*L;k=n//2;m=cofactor(k)
        assert n%48==4 and math.gcd(m,65)==1 and k%m==0
        a=fast_power((2,-1),n,m);D=coeff1(a,m);N=norm(D)%m
        s1=jacobi(N,m)
        print("HUGE",j,"modulus bits",m.bit_length(),"J1",s1,"sec",round(time.perf_counter()-t0,3),flush=True)
        b=fast_power((3,2),n,m);C=coeff2(b,m);N2=norm(C)%m
        s2=jacobi(N2,m)
        w=mul(D,b,m);res=(2*w[0])%m
        if not res:assert s1!=-1 and s2!=-1
        row={"j":j,"index_digits":len(str(n)),"modulus_bits":m.bit_length(),
          "modulus_sha256":hashlib.sha256(str(m).encode()).hexdigest(),
          "norm1_residue_sha256":hashlib.sha256(str(N).encode()).hexdigest(),
          "norm2_residue_sha256":hashlib.sha256(str(N2).encode()).hexdigest(),
          "jacobi1":s1,"jacobi2":s2,"jacobi_excluded":s1==-1 or s2==-1,
          "direct_modulus_excluded":res!=0,
          "direct_residue_sha256":hashlib.sha256(str(res).encode()).hexdigest(),
          "seconds":time.perf_counter()-t0}
        rows.append(row);print("HUGE_RESULT",json.dumps(row),flush=True)
    report={"scope":"exact quarter-turn charts, half-exponent quadratic form, self-index modulus; finite candidate tests only",
         "small":dict(counts),"huge_candidates":rows,"seconds":time.perf_counter()-start}
    with (p/"projective_square_results.json").open("x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print("DONE",flush=True)
if __name__=="__main__":main()
